/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `r2_ensure_excl_array` (`Runtime.Proofs.Containers.r2_ensure_excl_array`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem arr_ensure_fast_ok {rt a : BitVec 64} {st : RtC0State} {arrObj : LcnfObj}
    {childObjs : List LcnfObj} {expand : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hcanon : ArrCanon arrObj) (haddr : arrObj.addr = a) (hrc1 : arrObj.rc = 1#32)
    (hfast : expand = 0#64 ∨ arrObj.fields.length < arrObj.cap)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem arrObj ⋆ lcnfHeap childObjs ⋆ R) m)
    (hPost : ∀ (r : BitVec 64) (st' : RtC0State) (childObjs' : List LcnfObj) (m' : Mem 64),
      r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      (arrObj.rc = 1#32 → expand = 0#64 ∨ arrObj.fields.length < arrObj.cap → st' = st) →
      EnsureExclArrayOutcome arrObj expand r childObjs childObjs'
        (mkArrObj r 1#32 (arrEnsureCap arrObj.fields.length arrObj.cap expand) arrObj.fields)
        (if arrObj.rc = 1#32 then emp else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))) →
      (rtC0Inv rt st' ⋆
        lcnfObjMem (mkArrObj r 1#32 (arrEnsureCap arrObj.fields.length arrObj.cap expand)
          arrObj.fields) ⋆
        (if arrObj.rc = 1#32 then emp else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))) ⋆
        lcnfHeap childObjs' ⋆ R) m' →
      Q (r, ()) m') :
    Q (a, ()) m := by
  have hcapEq : arrEnsureCap arrObj.fields.length arrObj.cap expand = arrObj.cap :=
    (arrEnsureCap_eq_gen _ _ _).trans (ensureCapGen_of_fast hfast)
  have hhEq : (mkArrObj a 1#32 arrObj.cap arrObj.fields).header = arrObj.header := by
    dsimp only [mkArrObj, LcnfObj.header]
    rcases hcanon with ⟨_, _, _, hcs, hot, htag, _⟩
    rw [hcs, hot, htag, hrc1]
  have hcanNew : ArrCanon (mkArrObj a 1#32 arrObj.cap arrObj.fields) :=
    ⟨haddr ▸ hcanon.1, haddr ▸ hcanon.2.1, by dsimp only [mkArrObj]; decide,
      rfl, rfl, rfl, hcanon.2.2.2.2.2.2.1, hcanon.2.2.2.2.2.2.2⟩
  have hm' : (rtC0Inv rt st ⋆
      lcnfObjMem (mkArrObj a 1#32 (arrEnsureCap arrObj.fields.length arrObj.cap expand)
        arrObj.fields) ⋆
      (if arrObj.rc = 1#32 then emp
       else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))) ⋆
      lcnfHeap childObjs ⋆ R) m := by
    rw [hcapEq, ite_eq_left_of_eq_true _ _ (eq_true hrc1)]
    have hm0 : (lcnfObjMem arrObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap childObjs ⋆ R)) m :=
      sep_cast hm (by sep_perm)
    have helim := lcnfObjMem_array_elim hcanon hm0
    rw [haddr, ← hhEq] at helim
    have hm1 : (lcnfObjMem (mkArrObj a 1#32 arrObj.cap arrObj.fields) ⋆
        (rtC0Inv rt st ⋆ lcnfHeap childObjs ⋆ R)) m :=
      mkArrObj_mem_of_parts helim
    have hm2 : ((lcnfObjMem (mkArrObj a 1#32 arrObj.cap arrObj.fields) ⋆ emp) ⋆
        (rtC0Inv rt st ⋆ lcnfHeap childObjs ⋆ R)) m := by
      simpa [sep_emp] using hm1
    fperm hm2
  have hout : EnsureExclArrayOutcome arrObj expand a childObjs childObjs
      (mkArrObj a 1#32 (arrEnsureCap arrObj.fields.length arrObj.cap expand) arrObj.fields)
      (if arrObj.rc = 1#32 then emp
       else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))) := by
    dsimp only [EnsureExclArrayOutcome]
    rw [hcapEq]
    refine ⟨rfl, hcanNew, ?_, ?_, ?_, ?_⟩
    · intro hex
      rcases hfast with h0 | hlt
      · exact absurd h0 hex
      · exact hlt
    · intro _ _; exact haddr.symm
    · intro _; refine ⟨rfl, ite_eq_left_of_eq_true _ _ (eq_true hrc1)⟩
    · intro hne; exact absurd hrc1 hne
  exact hPost a st childObjs m (haddr ▸ hcanon.1) (haddr ▸ hcanon.2.1)
    (RtC0State.PreservesMeta.refl st) (Nat.le_refl _) (fun _ _ => rfl) hout hm'

private theorem arr_ensure_loop_init_mem {r rt : BitVec 64} {st1 : RtC0State} {arrObj : LcnfObj}
    {childObjs : List LcnfObj} {newCap : Nat} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm1 : (rtC0Inv rt st1 ⋆ cell64 r arrHeaderWord ⋆
      cell64 (r + 8#64) (BitVec.ofNat 64 arrObj.fields.length) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆ region (r + 24#64) (8 * newCap) ⋆
      (lcnfObjMem arrObj ⋆ lcnfHeap childObjs ⋆ R)) m1) :
    (array64 (r + 24#64) (arrObj.fields.take 0) ⋆
      region (r + 24#64 + BitVec.ofNat 64 (8 * 0)) (8 * (newCap - 0)) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 arrObj.fields.length) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ lcnfHeap childObjs ⋆ R) m1 := by
  simp only [List.take_zero, array64_nil, emp_sep, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
  fperm hm1

private theorem arr_ensure_step_focus_arr {r rt : BitVec 64} {st1 : RtC0State} {arrObj : LcnfObj}
    {curChilds : List LcnfObj} {i n newCap : Nat} {R : Mem 64 → Prop} {mL : Mem 64}
    (hmLoop : (array64 (r + 24#64) (arrObj.fields.take i) ⋆
      region (r + 24#64 + BitVec.ofNat 64 (8 * i)) (8 * (newCap - i)) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ lcnfHeap curChilds ⋆ R) mL) :
    (lcnfObjMem arrObj ⋆ (array64 (r + 24#64) (arrObj.fields.take i) ⋆
      region (r + 24#64 + BitVec.ofNat 64 (8 * i)) (8 * (newCap - i)) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfHeap curChilds ⋆ R)) mL :=
  sep_cast hmLoop (by sep_perm)

private theorem arr_ensure_step_focus_reg {r rt : BitVec 64} {st1 : RtC0State} {arrObj : LcnfObj}
    {curChilds : List LcnfObj} {i n newCap : Nat} {R : Mem 64 → Prop} {mL : Mem 64}
    (hmLoop : (array64 (r + 24#64) (arrObj.fields.take i) ⋆
      region (r + 24#64 + BitVec.ofNat 64 (8 * i)) (8 * (newCap - i)) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ lcnfHeap curChilds ⋆ R) mL) :
    (region (r + 24#64 + BitVec.ofNat 64 (8 * i)) (8 * (newCap - i)) ⋆
      (array64 (r + 24#64) (arrObj.fields.take i) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ lcnfHeap curChilds ⋆ R)) mL :=
  sep_cast hmLoop (by sep_perm)

private theorem arr_ensure_step_slot_cast {r rt wSlot : BitVec 64} {st1 : RtC0State}
    {arrObj : LcnfObj} {curChilds : List LcnfObj} {i n newCap : Nat} {R : Mem 64 → Prop}
    {mL : Mem 64}
    (hmSlot0 : ((cell64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) wSlot ⋆
        region (r + 24#64 + BitVec.ofNat 64 (8 * i) + 8#64) (8 * (newCap - i) - 8)) ⋆
      (array64 (r + 24#64) (arrObj.fields.take i) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ lcnfHeap curChilds ⋆ R)) mL) :
    (cell64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) wSlot ⋆
      (region (r + 24#64 + BitVec.ofNat 64 (8 * i) + 8#64) (8 * (newCap - i) - 8) ⋆
      array64 (r + 24#64) (arrObj.fields.take i) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ lcnfHeap curChilds ⋆ R)) mL :=
  sep_cast hmSlot0 (by sep_perm)

private theorem arr_ensure_step_store_finish {r rt : BitVec 64} {st1 : RtC0State}
    {arrObj : LcnfObj} {curChildsNext : List LcnfObj} {i n newCap : Nat} {R : Mem 64 → Prop}
    {mEnd : Mem 64} (hlt : i < arrObj.fields.length) (hlenLe : arrObj.fields.length ≤ newCap)
    (hcapMax : newCap ≤ arrMaxCap)
    (hmEnd : (cell64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) arrObj.fields[i] ⋆
      (region (r + 24#64 + BitVec.ofNat 64 (8 * i) + 8#64) (8 * (newCap - i) - 8) ⋆
        (array64 (r + 24#64) (arrObj.fields.take i) ⋆
          (cell64 r arrHeaderWord ⋆
            (cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
              (cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                (rtC0Inv rt st1 ⋆ (lcnfObjMem arrObj ⋆ (lcnfHeap curChildsNext ⋆ R))))))))) mEnd) :
    (array64 (r + 24#64) (arrObj.fields.take (i + 1)) ⋆
      region (r + 24#64 + BitVec.ofNat 64 (8 * (i + 1))) (8 * (newCap - (i + 1))) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ lcnfHeap curChildsNext ⋆ R) mEnd := by
  have hi64 : i < 2 ^ 64 := by unfold arrMaxCap at hcapMax; omega
  have hregAddr' : r + 24#64 + BitVec.ofNat 64 (8 * (i + 1)) =
      r + 24#64 + BitVec.ofNat 64 (8 * i) + 8#64 := by
    rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
  have hregSz' : 8 * (newCap - (i + 1)) = 8 * (newCap - i) - 8 := by omega
  have htake : arrObj.fields.take (i + 1) = arrObj.fields.take i ++ [arrObj.fields[i]] :=
    List.take_succ_eq_append_getElem hlt
  have hlenP : (arrObj.fields.take i).length = i := by simp [List.length_take]; omega
  have hs1 : array64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) [arrObj.fields[i]] =
      cell64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) arrObj.fields[i] := by
    simp [array64, sep_emp]
  rw [htake, array64_append, hlenP, hs1, hregAddr', hregSz']
  fperm hmEnd

private theorem arr_ensure_inc_focus {r rt wSlot : BitVec 64} {st1 : RtC0State}
    {arrObj : LcnfObj} {curChilds : List LcnfObj} {i n newCap j : Nat} {R : Mem 64 → Prop}
    {mL : Mem 64} (hjCur : j < curChilds.length)
    (hmSlot : (cell64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) wSlot ⋆
      (region (r + 24#64 + BitVec.ofNat 64 (8 * i) + 8#64) (8 * (newCap - i) - 8) ⋆
      array64 (r + 24#64) (arrObj.fields.take i) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ lcnfHeap curChilds ⋆ R)) mL) :
    (lcnfObjMem curChilds[j] ⋆ (lcnfHeap (curChilds.eraseIdx j) ⋆
      cell64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) wSlot ⋆
      region (r + 24#64 + BitVec.ofNat 64 (8 * i) + 8#64) (8 * (newCap - i) - 8) ⋆
      array64 (r + 24#64) (arrObj.fields.take i) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ R)) mL := by
  have hf := lcnfHeap_focus curChilds hjCur
  rw [← lcnfHeap_eraseIdx curChilds] at hf
  rw [hf] at hmSlot
  fperm hmSlot

private theorem arr_ensure_inc_unfocus {r rt wSlot : BitVec 64} {st1 : RtC0State}
    {arrObj : LcnfObj} {curChilds : List LcnfObj} {i n newCap j : Nat} {R : Mem 64 → Prop}
    {m3 : Mem 64} (hjCur : j < curChilds.length)
    (hm3 : (lcnfObjMem (curChilds[j].withRc (incRcVal curChilds[j].rc)) ⋆
      (lcnfHeap (curChilds.eraseIdx j) ⋆
      cell64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) wSlot ⋆
      region (r + 24#64 + BitVec.ofNat 64 (8 * i) + 8#64) (8 * (newCap - i) - 8) ⋆
      array64 (r + 24#64) (arrObj.fields.take i) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ R)) m3) :
    (lcnfHeap (curChilds.set j (curChilds[j].withRc (incRcVal curChilds[j].rc))) ⋆
      (cell64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) wSlot ⋆
      region (r + 24#64 + BitVec.ofNat 64 (8 * i) + 8#64) (8 * (newCap - i) - 8) ⋆
      array64 (r + 24#64) (arrObj.fields.take i) ⋆
      cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
      rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆ R)) m3 := by
  have hfn := lcnfHeap_focus (curChilds.set j (curChilds[j].withRc (incRcVal curChilds[j].rc)))
    (show j < (curChilds.set j _).length from by rw [List.length_set]; exact hjCur)
  rw [← lcnfHeap_eraseIdx _, List.getElem_set_self, eraseIdx_set_eq_self] at hfn
  rw [hfn]
  fperm hm3

/-- `Γ`-parametric WP soundness proof for `r2_ensure_excl_array` against
`r2EnsureExclArraySpec`. -/
public theorem r2_ensure_excl_array_wp (Γ : Env)
    (halloc : Γ.Has "r2_alloc_array" r2AllocArraySpec)
    (hinc : Γ.Has "r2_inc_obj" r2IncObjSpec)
    (hfree : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec) :
    ∀ xs m Q X,
      r2EnsureExclArraySpec xs m Q X → Func.wp Γ r2_ensure_excl_array_body xs m Q X := by
  intro ⟨rt, a, expand, ⟨⟩⟩ m Q X
    ⟨st, arrObj, childObjs, R, haddr, hcanon, hwfChild, hm, hchildOk, hPost⟩
  subst haddr
  have hwf := hcanon.wf
  have hlen64 := hcanon.len_lt_64
  have hlenMod : arrObj.fields.length % 2 ^ 64 = arrObj.fields.length := Nat.mod_eq_of_lt hlen64
  dsimp only [Func.wp, r2_ensure_excl_array_body]
  change LeanQbe.T.wp _ _ _ _ _
  have hmHdr : (lcnfObjMem arrObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap childObjs ⋆ R)) m :=
    sep_cast hm (by sep_perm)
  have hmElim := lcnfObjMem_array_elim hcanon hmHdr
  sym =>
    fsteps_nogrp
    tactic =>
      clear hmElim hmHdr
      refine ensureExclCore_wp (init := 4) (maxc := arrMaxCap) (by decide) (by decide) (by decide)
        hcanon.2.2.2.2.2.2.1 hcanon.2.2.2.2.2.2.2 (fun hrc hfast => by
          have hnp : ¬ (expand ≠ 0#64 ∧ arrObj.cap ≤ arrObj.fields.length ∧
                arrMaxCap ≤ arrObj.cap) := by
            rcases hfast with h | h
            · simp [h]
            · omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnp)] at hPost
          exact arr_ensure_fast_ok hcanon rfl (ba_rc_of_mask_eq1 hwf hrc) hfast hm hPost.2)
        (fun hp => by rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hPost; exact hPost)
        (fun hslow hpanic _ => by
          rw [ite_eq_right_of_eq_false _ _ (eq_false hpanic)] at hPost
          rcases hPost with ⟨hav, hpost⟩
          have hslowRc := hslow.imp_left (ba_rc_ne1_of_mask hwf)
          have hcapProps := ensureCapGen_props (init := 4) (maxc := arrMaxCap)
            (by decide) (by decide) hcanon.2.2.2.2.2.2.1 hcanon.2.2.2.2.2.2.2 hpanic
          rw [← arrEnsureCap_eq_gen] at hcapProps ⊢
          let newCap := arrEnsureCap arrObj.fields.length arrObj.cap expand
          have hlenLe : arrObj.fields.length ≤ newCap := hcapProps.1
          have hcapMax : newCap ≤ arrMaxCap := hcapProps.2.1
          have hcap64New : newCap < 2 ^ 64 := by unfold arrMaxCap at hcapMax; omega
          refine wp_call_of_spec _ _ (halloc _ _ _ _ ?_)
          dsimp only [r2AllocArraySpec, vals, Tup.map, Arg.val]
          have hszTo : (BitVec.ofNat 64 arrObj.fields.length).toNat = arrObj.fields.length := by
            rw [BitVec.toNat_ofNat, hlenMod]
          have hncTo : (BitVec.ofNat 64 newCap).toNat = newCap := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64New]
          have hvalidA : (BitVec.ofNat 64 arrObj.fields.length).toNat ≤
                (BitVec.ofNat 64 newCap).toNat ∧
              (BitVec.ofNat 64 newCap).toNat ≤ arrMaxCap := by
            rw [hszTo, hncTo]; exact ⟨hlenLe, hcapMax⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hvalidA)]
          refine ⟨st, lcnfObjMem arrObj ⋆ lcnfHeap childObjs ⋆ R, ?_, sep_cast hm (by sep_perm),
            fun r st1 m1 hr0 hr8 hpr1 hrem1 _ hm1 => ?_⟩
          · rw [hncTo]; exact hav hslowRc
          · rw [hncTo] at hm1
            let n := arrObj.fields.length
            let curChilds : Nat → List LcnfObj := fun i =>
              if arrObj.rc = 1#32 then childObjs
              else incChildrenObjs (arrObj.fields.take i) childObjs
            apply wp_loop_inv
              (Inv := fun (xs : Tup Val [i64]) mL => match xs with
                | (iv, PUnit.unit) => ∃ i, i ≤ n ∧ iv = BitVec.ofNat 64 i ∧
                  (array64 (r + 24#64) (arrObj.fields.take i) ⋆
                    region (r + 24#64 + BitVec.ofNat 64 (8 * i)) (8 * (newCap - i)) ⋆
                    cell64 r arrHeaderWord ⋆
                    cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
                    cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                    rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆
                    lcnfHeap (curChilds i) ⋆ R) mL)
              (μ := fun (xs : Tup Val [i64]) _ =>
                match xs with | (iv, PUnit.unit) => n - iv.toNat)
            · intro J hJ
              sym =>
                fsteps
                tactic =>
                  refine ⟨0, Nat.zero_le n, rfl, ?_⟩
                  dsimp only [curChilds, newCap, n] at hm1 ⊢
                  by_cases hrc1 : arrObj.rc = 1#32
                  · simp only [hrc1, ↓reduceIte]
                    exact arr_ensure_loop_init_mem hm1
                  · simp only [hrc1, ↓reduceIte]
                    rw [List.take_zero, incChildrenObjs_nil childObjs hwfChild]
                    exact arr_ensure_loop_init_mem hm1
            · intro _J ⟨iv, ⟨⟩⟩ mL ⟨i, hle, hiv, hmLoop⟩ hRec
              subst hiv
              have hi64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hle (by omega)
              have hiTo : (BitVec.ofNat 64 i).toNat = i := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
              dsimp only [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hcLt : i % 2 ^ 64 < arrObj.fields.length % 2 ^ 64 := by assumption
                    have hlt : i < n := by rwa [Nat.mod_eq_of_lt hi64, hlenMod] at hcLt
                    have hmArrMid := arr_ensure_step_focus_arr hmLoop
                    have hloadElem := arr_load_elem_mid hcanon (by rw [hiTo]; exact hlt) hmArrMid
                    simp only [hiTo] at hloadElem
                    let elem := arrObj.fields[i]
                    have hmReg := arr_ensure_step_focus_reg hmLoop
                    have hn8 : 8 ≤ 8 * (newCap - i) := by omega
                    have hfit8 : 8 * (newCap - i) ≤ 2 ^ 64 := by
                      unfold arrMaxCap at hcapMax; omega
                    obtain ⟨wSlot, hmSlot0⟩ := region_pop_cell64 hn8 hfit8 hmReg
                    have hmSlot := arr_ensure_step_slot_cast hmSlot0
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        try rw [bv64_8mul_eq_ofNat, Nat.mod_eq_of_lt hi64]
                        refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hloadElem ?_
                        refine wp_join_group
                          (P := fun (_ : Tup Val []) m3 =>
                            (cell64 (r + 24#64 + BitVec.ofNat 64 (8 * i)) wSlot ⋆
                              (region (r + 24#64 + BitVec.ofNat 64 (8 * i) + 8#64)
                                  (8 * (newCap - i) - 8) ⋆
                                array64 (r + 24#64) (arrObj.fields.take i) ⋆
                                cell64 r arrHeaderWord ⋆ cell64 (r + 8#64) (BitVec.ofNat 64 n) ⋆
                                cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                                rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆
                                lcnfHeap (curChilds (i + 1)) ⋆ R)) m3)
                          (fun _ ⟨⟩ m3 hm3 => by
                            have hbvAdd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) :=
                              (BitVec.ofNat_add i 1).symm
                            have hbvTo : (BitVec.ofNat 64 i + 1).toNat = i + 1 := by
                              change (BitVec.ofNat 64 i + 1#64).toNat = i + 1
                              rw [hbvAdd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            sym =>
                              fsteps
                              all_goals tactic =>
                                first
                                | (rw [hbvTo, hiTo]; omega)
                                | (rename_i mEnd hmEnd
                                   exact ⟨i + 1, hlt, hbvAdd,
                                     arr_ensure_step_store_finish hlt hlenLe hcapMax hmEnd⟩))
                          (fun Jinc hJinc => by
                            sym =>
                              fsteps
                              · tactic =>
                                  have hrcNe1 := ba_rc_ne1_of_mask hwf (by assumption)
                                  rcases hchildOk hrcNe1 with ⟨hclosed, hbound⟩
                                  have hcurNe1 :
                                      curChilds i = incChildrenObjs (arrObj.fields.take i)
                                        childObjs := by simp [curChilds, hrcNe1]
                                  have hnextNe1 : curChilds (i + 1) =
                                      incChildrenObjs (arrObj.fields.take (i + 1)) childObjs := by
                                    simp [curChilds, hrcNe1]
                                  refine wp_call_of_spec _ _ (hinc _ _ _ _ ?_)
                                  dsimp only [r2IncObjSpec, vals, Tup.map, Arg.val]
                                  by_cases hskip : elem = 0#64 ∨ (elem &&& 1#64) ≠ 0#64
                                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)]
                                    sym =>
                                      fsteps
                                      tactic =>
                                        rw [hnextNe1, incChildrenObjs_step_skip hwfChild hlt hskip,
                                          ← hcurNe1]
                                        exact hmSlot
                                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)]
                                    have he1 : (elem &&& 1#64) = 0#64 :=
                                      Classical.not_not.mp fun h => hskip (Or.inr h)
                                    obtain ⟨y, hyMem, hyAddr⟩ :=
                                      hclosed elem (List.getElem_mem hlt) he1
                                    obtain ⟨j, hjLen, hjEq⟩ := List.getElem_of_mem hyMem
                                    have hcurLen : (incChildrenObjs (arrObj.fields.take i)
                                        childObjs).length = childObjs.length := by
                                      simp [incChildrenObjs]
                                    have hjCur : j < (curChilds i).length := by
                                      rw [hcurNe1, hcurLen]; exact hjLen
                                    have hjInc : j < (incChildrenObjs (arrObj.fields.take i)
                                        childObjs).length := by rwa [← hcurNe1]
                                    have hcurMem : (curChilds i)[j].addr = elem := by
                                      simp only [hcurNe1, incChildrenObjs, List.getElem_map]
                                      split <;> simp [hjEq, hyAddr, LcnfObj.withRc]
                                    have hcurWf : (curChilds i)[j].Wf := by
                                      simp only [hcurNe1]
                                      exact incChildrenObjs_wf hwfChild hbound i _
                                        (List.getElem_mem hjInc)
                                    have hmInc := arr_ensure_inc_focus hjCur hmSlot
                                    have hnodup : (childObjs.map LcnfObj.addr).Nodup := by
                                      have hcf : (lcnfHeap childObjs ⋆
                                          (rtC0Inv rt st ⋆ lcnfObjMem arrObj ⋆ R)) _ :=
                                        sep_cast hm (by sep_perm)
                                      exact lcnfHeap_nodup_addrs hcf
                                    refine ⟨(curChilds i)[j], _, hcurMem, hcurWf, hmInc,
                                      fun m3 hm3 => ?_⟩
                                    sym =>
                                      fsteps
                                      tactic =>
                                        have hset : (curChilds i).set j ((curChilds i)[j].withRc
                                            (incRcVal (curChilds i)[j].rc)) =
                                            curChilds (i + 1) := by
                                          simp only [hcurNe1, hnextNe1]
                                          exact incChildrenObjs_step_hit hwfChild hnodup hbound
                                            hlt hjLen (hjEq ▸ hyAddr)
                                        have hm3' := arr_ensure_inc_unfocus hjCur hm3
                                        rw [hset] at hm3'
                                        fperm hm3'
                              · tactic =>
                                  have hrc1 := ba_rc_of_mask_eq1 hwf (by assumption)
                                  have hceq : curChilds (i + 1) = curChilds i := by
                                    simp [curChilds, hrc1]
                                  rw [hceq]
                                  exact hmSlot)
                · tactic =>
                    have hcGe : ¬ i % 2 ^ 64 < arrObj.fields.length % 2 ^ 64 := by assumption
                    have hiEq : i = n := by
                      rw [Nat.mod_eq_of_lt hi64, hlenMod] at hcGe
                      dsimp only [n] at *; omega
                    subst hiEq
                    have hcanNew : ArrCanon (mkArrObj r 1#32 newCap arrObj.fields) :=
                      mkArrObj_canon hr0 hr8 (by decide) hlenLe hcapMax
                    simp only [n, List.take_length] at hmLoop
                    have hparts : (cell64 r (mkArrObj r 1#32 newCap arrObj.fields).header ⋆
                        cell64 (r + 8#64) (BitVec.ofNat 64 arrObj.fields.length) ⋆
                        cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                        array64 (r + 24#64) arrObj.fields ⋆
                        region (r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.length))
                          (8 * (newCap - arrObj.fields.length)) ⋆
                        (rtC0Inv rt st1 ⋆ lcnfObjMem arrObj ⋆
                          lcnfHeap (curChilds n) ⋆ R)) mL := by
                      rw [mkArrObj_header, ← ptr_add_24_mul8]
                      fperm hmLoop
                    have hmNew := mkArrObj_mem_of_parts hparts
                    refine cowTail_wp (st := st1) hfree hwf
                      (F := lcnfObjMem (mkArrObj r 1#32 newCap arrObj.fields) ⋆
                        lcnfHeap (curChilds n) ⋆ R)
                      (sep_cast hmNew (by sep_perm)) fun st3 m3 hpr3 hrem3 hm3 => ?_
                    have hcur : curChilds n =
                        if arrObj.rc = 1#32 then childObjs
                        else incChildrenObjs arrObj.fields childObjs := by
                      simp only [curChilds, n, List.take_length]
                    rw [hcur] at hm3
                    refine hpost r st3
                      (if arrObj.rc = 1#32 then childObjs
                       else incChildrenObjs arrObj.fields childObjs)
                      m3 hr0 hr8 (hpr1.trans hpr3) (by omega)
                      (fun h1 h2 => (slow_not_fast hslowRc h1 h2).elim)
                      ⟨rfl, hcanNew, hcapProps.2.2,
                        fun h1 h2 => (slow_not_fast hslowRc h1 h2).elim,
                        fun h => ⟨ite_eq_left h, ite_eq_left h⟩,
                        fun h => ⟨ite_eq_right h, ite_eq_right h⟩⟩
                      (sep_cast hm3 (by sep_perm)))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
