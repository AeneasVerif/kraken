/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_swap
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_ensure_excl_array
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_array_swap` (`Runtime.Proofs.Containers.lcnf_array_swap`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_array_swap` against `lcnfArraySwapSpec`. -/
public theorem lcnf_array_swap_wp (Γ : Env)
    (hexcl : Γ.Has "r2_ensure_excl_array" r2EnsureExclArraySpec) :
    ∀ xs m Q X, lcnfArraySwapSpec xs m Q X → Func.wp Γ lcnf_array_swap_body xs m Q X := by
  intro ⟨rt, arr, i, j, check_bounds, ⟨⟩⟩ m Q X
    ⟨st, arrObj, childObjs, R, haddr, hcanon, hwfChild, hm, hPost⟩
  subst haddr
  have hlen64 := hcanon.len_lt_64
  have hlenMod : arrObj.fields.length % 2 ^ 64 = arrObj.fields.length := Nat.mod_eq_of_lt hlen64
  dsimp only [Func.wp, lcnf_array_swap_body, lcnfArraySwapSpec] at hPost ⊢
  have hmArr : (lcnfObjMem arrObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap childObjs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmElim := lcnfObjMem_array_elim hcanon hmArr
  let ui := (i >>> 1).toNat
  let uj := (j >>> 1).toNat
  by_cases hi : (i &&& 1#64) ≠ 0#64 ∧ (j &&& 1#64) ≠ 0#64 ∧
      ui < arrObj.fields.length ∧ uj < arrObj.fields.length
  · rw [dite_eq_left hi] at hPost
    rcases hPost with ⟨hchildOk, hk⟩
    rcases hi with ⟨hi1, hj1, hui, huj⟩
    sym =>
      fsteps
      tactic =>
          refine wp_call_of_spec _ _ (hexcl _ _ _ _ ?_)
          dsimp only [r2EnsureExclArraySpec, vals, Tup.map, Arg.val]
          have hnp0 : ¬ ((0 : BitVec 64) ≠ 0#64 ∧ arrObj.cap ≤ arrObj.fields.length ∧
              arrMaxCap ≤ arrObj.cap) := by simp
          have hcapEq : arrEnsureCap arrObj.fields.length arrObj.cap (0 : BitVec 64) =
              arrObj.cap := by simp [arrEnsureCap]
          refine ⟨st, arrObj, childObjs, R, rfl, hcanon, hwfChild, hm,
            fun hne => (hchildOk hne).2, ?_⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnp0), hcapEq]
          refine ⟨fun hneed => ?_, fun r st' childObjs' m1 hr0 hr8 hpr1 hrem1 hfp1 hout hm1 => ?_⟩
          · rcases hneed with hne | ⟨h0, _⟩
            · exact (hchildOk hne).1
            · exact absurd rfl h0
          · rcases hout with ⟨_, hcanPre, _, haddr1, hrc1Br, hrcNeBr⟩
            let rPre := mkArrObj r 1#32 arrObj.cap arrObj.fields
            let oldKeep := if arrObj.rc = 1#32 then emp
              else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))
            have hm1Pre : (lcnfObjMem rPre ⋆ (rtC0Inv rt st' ⋆ oldKeep ⋆
                lcnfHeap childObjs' ⋆ R)) m1 := by
              dsimp only [rPre, oldKeep]; exact sep_cast hm1 (by ac_rfl)
            have hm1S := lcnfObjMem_array_elim hcanPre hm1Pre
            dsimp only [rPre, mkArrObj] at hm1S
            clear hm1 hm1Pre
            have huiBv : (i >>> 1#64).toNat < arrObj.fields.length := hui
            have hujBv : (j >>> 1#64).toNat < arrObj.fields.length := huj
            have hmulI : 8#64 * (i >>> 1#64) = BitVec.ofNat 64 (8 * ui) := by
              rw [bv64_8mul_eq_ofNat]; rfl
            have hmulJ : 8#64 * (j >>> 1#64) = BitVec.ofNat 64 (8 * uj) := by
              rw [bv64_8mul_eq_ofNat]; rfl
            sym =>
              fsteps
              tactic =>
                let vi := arrObj.fields[ui]
                let vj := arrObj.fields[uj]
                let swapped := (arrObj.fields.set ui vj).set uj vi
                let rObj := mkArrObj r 1#32 arrObj.cap swapped
                have hlenSwap : swapped.length = arrObj.fields.length := by simp [swapped]
                have hcanNew : ArrCanon rObj :=
                  mkArrObj_canon hr0 hr8 (by decide)
                    (by rw [hlenSwap]; exact hcanon.2.2.2.2.2.2.1) hcanon.2.2.2.2.2.2.2
                refine hk r st' childObjs' _ hr0 hr8 hpr1 hrem1
                  (fun h1 => ⟨haddr1 h1 (Or.inl rfl), hfp1 h1 (Or.inl rfl)⟩)
                  hcanNew (fun h1 => (hrc1Br h1).1) (fun hne => (hrcNeBr hne).1) ?_
                rw [show (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R) =
                    (lcnfObjMem rObj ⋆ (rtC0Inv rt st' ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R)) by
                    ac_rfl]
                apply mkArrObj_mem_of_parts
                subst_vars
                have hcapMax : arrObj.fields.length ≤ arrMaxCap :=
                  Nat.le_trans hcanon.2.2.2.2.2.2.1 hcanon.2.2.2.2.2.2.2
                have h8ui : (8#64 * (i >>> 1)).toNat / 8 = ui := by
                  have hlt : 8 * ui < 2 ^ 64 := by
                    have hcm := hcapMax; unfold arrMaxCap at hcm; omega
                  have hiEq : (i >>> 1) = (i >>> 1#64) := rfl
                  rw [hiEq, hmulI, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
                have h8uj : (8#64 * (j >>> 1)).toNat / 8 = uj := by
                  have hlt : 8 * uj < 2 ^ 64 := by
                    have hcm := hcapMax; unfold arrMaxCap at hcm; omega
                  have hjEq : (j >>> 1) = (j >>> 1#64) := rfl
                  rw [hjEq, hmulJ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
                have hswEq : swapped =
                    (arrObj.fields.set ((8#64 * (i >>> 1)).toNat / 8)
                        arrObj.fields[(8#64 * (j >>> 1)).toNat / 8]).set
                      ((8#64 * (j >>> 1)).toNat / 8)
                      arrObj.fields[(8#64 * (i >>> 1)).toNat / 8] := by
                  have hgi : arrObj.fields[ui] =
                      arrObj.fields[(8#64 * (i >>> 1)).toNat / 8] := by simp only [h8ui]
                  have hgj : arrObj.fields[uj] =
                      arrObj.fields[(8#64 * (j >>> 1)).toNat / 8] := by simp only [h8uj]
                  dsimp only [swapped, vi, vj]
                  rw [hgi, hgj]
                  simp only [h8ui, h8uj]
                rw [hlenSwap, hswEq,
                  show (mkArrObj r 1#32 arrObj.cap
                      ((arrObj.fields.set ((8#64 * (i >>> 1)).toNat / 8)
                          arrObj.fields[(8#64 * (j >>> 1)).toNat / 8]).set
                        ((8#64 * (j >>> 1)).toNat / 8)
                        arrObj.fields[(8#64 * (i >>> 1)).toNat / 8])).header =
                    ({ addr := r, rc := 1#32, csSz := 0, other := 0, tag := arrayTag,
                       cap := arrObj.cap, fields := arrObj.fields } : LcnfObj).header from rfl]
                try framecalc
  · rw [dite_eq_right hi] at hPost
    by_cases hcb : check_bounds ≠ 0#64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcb)] at hPost
      sym =>
        fsteps
        all_goals tactic =>
          first
          | exact hPost
          | (have h0 : check_bounds = 0#64 := by assumption; exact absurd h0 hcb)
          | exact hi ⟨by assumption, by assumption,
              by have hle : ¬ arrObj.fields.length % 2 ^ 64 ≤ (i >>> 1).toNat := by assumption
                 rw [hlenMod] at hle; dsimp only [ui]; omega,
              by have hle : ¬ arrObj.fields.length % 2 ^ 64 ≤ (j >>> 1).toNat := by assumption
                 rw [hlenMod] at hle; dsimp only [uj]; omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcb)] at hPost
      sym =>
        fsteps
        all_goals tactic =>
          first
          | exact hPost
          | exact absurd ‹check_bounds ≠ 0› hcb
          | exact hi ⟨by assumption, by assumption,
              by have hle : ¬ arrObj.fields.length % 2 ^ 64 ≤ (i >>> 1).toNat := by assumption
                 rw [hlenMod] at hle; dsimp only [ui]; omega,
              by have hle : ¬ arrObj.fields.length % 2 ^ 64 ≤ (j >>> 1).toNat := by assumption
                 rw [hlenMod] at hle; dsimp only [uj]; omega⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
