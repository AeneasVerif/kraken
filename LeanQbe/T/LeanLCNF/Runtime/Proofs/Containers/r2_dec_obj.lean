/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_dec_ref_cold
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `r2_dec_obj` (`Runtime.Proofs.Containers.r2_dec_obj`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `r2_dec_obj` against `r2DecObjSpec`. -/
public theorem r2_dec_obj_wp (Γ : Env)
    (hlcnf_dec_ref_cold : Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec) :
    ∀ xs m Q X, r2DecObjSpec xs m Q X → Func.wp Γ r2_dec_obj_body xs m Q X := by
  intro ⟨rt, o, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2_dec_obj_body, r2DecObjSpec] at hPre ⊢
  by_cases hnull : o = 0#64 ∨ (o &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hnull] at hPre
    sym =>
      fsteps
      all_goals tactic =>
        (first | exact hPre | (exfalso; rcases hnull with h0 | h1 <;> contradiction))
  · rw [ite_eq_right hnull] at hPre
    rcases hPre with ⟨st, objs, R, ⟨obj, hmem, ha, h1pre⟩, hwf, hm, hk⟩
    have hnd := lcnfHeap_nodup_addrs
      (sep_cast hm (by ac_rfl) : (lcnfHeap objs ⋆ (rtC0Inv rt st ⋆ R)) m)
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨idx, hidx, rfl⟩ := hmem
    have hobjWf : objs[idx].Wf := hwf _ (List.getElem_mem hidx)
    obtain ⟨body, hbody, hbodyW⟩ := lcnfObjMem_header_body objs[idx]
    have hmHdr : (cell64 o objs[idx].header ⋆ body ⋆
        rtC0Inv rt st ⋆ lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1)) ⋆ R) m := by
      rw [lcnfHeap_focus objs hidx, hbody, ha] at hm
      exact sep_cast hm (by ac_rfl)
    obtain ⟨hmask, hrcLt2p31⟩ := obj_rc_mask_toNat objs[idx] hobjWf
    sym =>
      fsteps
      · ftactic =>
          have hc := ‹objs[idx].header &&& 4294967295 = 1›
          change (objs[idx].header &&& 4294967295#64) = 1#64 at hc
          have hrc1 : objs[idx].rc = 1#32 := BitVec.eq_of_toNat_eq (by rw [← hmask, hc]; rfl)
          obtain ⟨hwc, hcl, hrcS⟩ := h1pre hrc1
          have hand0 : (o &&& 1#64) = 0#64 := Classical.not_not.mp fun h => hnull (Or.inr h)
          refine LeanQbe.T.wp_call_of_spec _ _ (hlcnf_dec_ref_cold _ _ _ _ ?_)
          refine ⟨hand0, st, objs, R, hwc, hm, ⟨objs[idx], List.getElem_mem hidx, ha, hrc1⟩,
            hwf, hcl, hrcS, ?_⟩
          intro st' objs' m' hpr hrem hcold hm'
          dsimp only [Arg.val] at hcold hm'
          sym =>
            fsteps
            tactic =>
              have hrel : DecObjRel o objs objs' := by
                simp only [DecObjRel, ite_eq_right hnull]
                exact ⟨objs[idx], List.getElem_mem hidx, ha, by simp [hrc1, hcold]⟩
              exact hk st' objs' m' hpr hrem hrel hm'
      · tactic =>
          have hc := ‹BitVec.toNat 1 < (objs[idx].header &&& 4294967295).toNat›
          change 1 < (objs[idx].header &&& 4294967295#64).toNat at hc
          have hgt1 : 1 < objs[idx].rc.toNat := by rwa [hmask] at hc
          have hrcNe1 : objs[idx].rc ≠ 1#32 := fun h => by rw [h] at hgt1; simp at hgt1
          have hgtInt : 1 < objs[idx].rc.toInt := by
            rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          refine hk st
            (objs.map fun y => if y.addr = o then y.withRc (decNonExclRc y.rc) else y) _
            (RtC0State.PreservesMeta.refl st) rfl ?_ ?_
          · simp only [DecObjRel, ite_eq_right hnull]
            exact ⟨objs[idx], List.getElem_mem hidx, ha, by simp [hrcNe1]⟩
          · have hmap : objs.set idx (objs[idx].withRc (objs[idx].rc - 1#32)) =
                objs.map fun y => if y.addr = o then y.withRc (decNonExclRc y.rc) else y := by
              apply List.ext_getElem (by simp)
              intro j hj1 hj2
              have hjLen : j < objs.length := by simpa using hj2
              by_cases hji : j = idx
              · subst hji; simp [ha, decNonExclRc, hgtInt]
              · have hneA : objs[j].addr ≠ o := fun heq => by
                  rcases Nat.lt_or_gt_of_ne hji with h1 | h2
                  · exact lcnfHeap_addr_ne h1 hidx
                      (sep_cast hm (by ac_rfl) : (lcnfHeap objs ⋆ (rtC0Inv rt st ⋆ R)) m)
                      (heq.trans ha.symm)
                  · exact lcnfHeap_addr_ne h2 hjLen
                      (sep_cast hm (by ac_rfl) : (lcnfHeap objs ⋆ (rtC0Inv rt st ⋆ R)) m)
                      (ha.trans heq.symm)
                simp [List.getElem_set_ne (Ne.symm hji), hneA]
            rw [← hmap, lcnfHeap_set objs hidx]
            have hsub := (lcnfObjHeader_sub1 objs[idx] hobjWf hgt1).symm
            dsimp only [LcnfObj.withRc] at hsub ⊢
            rw [hbodyW (objs[idx].rc - 1#32), hsub, ha]
            framecalc using ‹(cell64 o (objs[idx].header - 1#64) ⋆ _) _›
      · tactic =>
          have hc := ‹¬ BitVec.toNat 1 < (objs[idx].header &&& 4294967295).toNat›
          have hne := ‹objs[idx].header &&& 4294967295 ≠ 1›
          change ¬ 1 < (objs[idx].header &&& 4294967295#64).toNat at hc
          change (objs[idx].header &&& 4294967295#64) ≠ 1#64 at hne
          rw [hmask] at hc
          have hrcNe1 : objs[idx].rc ≠ 1#32 :=
            fun h => hne (BitVec.eq_of_toNat_eq (by rw [hmask, h]; rfl))
          have hrc0 : objs[idx].rc = 0#32 := BitVec.eq_of_toNat_eq (by
            have hneN : objs[idx].rc.toNat ≠ 1 := fun h => hrcNe1 (BitVec.eq_of_toNat_eq h)
            simp; omega)
          have hmapEq : (objs.map fun y =>
              if y.addr = o then y.withRc (decNonExclRc y.rc) else y) = objs := by
            apply List.ext_getElem (by simp)
            intro j hj1 hj2
            simp only [List.getElem_map]
            split
            · rename_i heq
              have hy := nodup_addr_eq_of_mem hnd (List.getElem_mem (by simpa using hj2))
                (List.getElem_mem hidx) (heq.trans ha.symm)
              rw [hy, hrc0]
              simp only [decNonExclRc, show ¬ 1 < (0#32 : BitVec 32).toInt by decide, ↓reduceIte]
              rw [← hrc0]; cases objs[idx]; rfl
            · rfl
          refine hk st objs m (RtC0State.PreservesMeta.refl st) rfl ?_ hm
          simp only [DecObjRel, ite_eq_right hnull]
          exact ⟨objs[idx], List.getElem_mem hidx, ha, by simp [hrcNe1, hmapEq]⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
