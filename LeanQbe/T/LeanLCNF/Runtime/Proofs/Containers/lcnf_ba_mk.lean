/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_mk
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_sarray
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_ba_mk` (`Runtime.Proofs.Containers.lcnf_ba_mk`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_mk` against `lcnfBaMkSpec`. -/
public theorem lcnf_ba_mk_wp (Γ : Env)
    (hr2_alloc_sarray : Γ.Has "r2_alloc_sarray" r2AllocSarraySpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X, lcnfBaMkSpec xs m Q X → Func.wp Γ lcnf_ba_mk_body xs m Q X := by
  intro ⟨rt, arr, ⟨⟩⟩ m Q X
    ⟨st, arrObj, objs, R, harrMem, haddr, hcanon, hscal, hwfObjs, hrc1Ok, hav, hm, hk⟩
  obtain ⟨k, hklen, hobjk⟩ := List.getElem_of_mem harrMem
  subst hobjk
  let rest := lcnfHeap (objs.eraseIdx k)
  have hmSplit : (rtC0Inv rt st ⋆ lcnfObjMem objs[k] ⋆ (rest ⋆ R)) m := by
    have hf := lcnfHeap_focus objs hklen
    have he := lcnfHeap_eraseIdx objs (i := k)
    rw [hf, ← he] at hm
    exact sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, lcnf_ba_mk_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps_nogrp
    tactic =>
      have hloadSz := arr_load_sz_mid hcanon (R := rtC0Inv rt st ⋆ (rest ⋆ R))
        (sep_cast hmSplit (by ac_rfl))
      rw [haddr] at hloadSz
      refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hloadSz ?_
      let n := objs[k].fields.length
      have hnMax : n ≤ baMaxCap := by
        have := hcanon.2.2.2.2.2.2.1
        have := hcanon.2.2.2.2.2.2.2
        unfold baMaxCap arrMaxCap at *; omega
      have hn64 : n < 2 ^ 64 := by unfold baMaxCap at hnMax; omega
      have hnTo : (BitVec.ofNat 64 n).toNat = n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
      refine LeanQbe.T.wp_call_of_spec _ _ (hr2_alloc_sarray _ _ _ _ ?_)
      dsimp only [r2AllocSarraySpec, vals, Tup.map, Arg.val]
      have hnn : (BitVec.ofNat 64 n).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
          (BitVec.ofNat 64 n).toNat ≤ baMaxCap := by rw [hnTo]; exact ⟨Nat.le_refl _, hnMax⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hnn)]
      refine ⟨st, lcnfObjMem objs[k] ⋆ (rest ⋆ R), by rw [hnTo]; exact hav,
        sep_cast hmSplit (by ac_rfl), fun ba st1 m1 hba0 hba8 hpr1 hrem1 _ hm1 => ?_⟩
      rw [hnTo] at hm1
      change LeanQbe.T.wp _ _ _ _ _
      let Inv : Tup Val [i64] → Mem 64 → Prop := fun xs m' => match xs with
        | (iv, PUnit.unit) =>
          ∃ i : Nat, i ≤ n ∧ iv = BitVec.ofNat 64 i ∧
            (bytes (ba + 24#64)
                ((objs[k].fields.take i).map (fun elem => UInt8.ofNat (elem >>> 1#64).toNat)) ⋆
              region (ba + 24#64 + BitVec.ofNat 64 i) (baAllocBytes n - 24 - i) ⋆
              cell64 ba baHeaderWord ⋆
              cell64 (ba + 8#64) (BitVec.ofNat 64 n) ⋆
              cell64 (ba + 16#64) (BitVec.ofNat 64 n) ⋆
              rtC0Inv rt st1 ⋆ lcnfObjMem objs[k] ⋆ (rest ⋆ R)) m'
      let μ : Tup Val [i64] → Mem 64 → Nat := fun xs _ => match xs with
        | (iv, PUnit.unit) => n - iv.toNat
      apply wp_loop_inv Inv μ
      · intro J hJ
        apply hJ
        refine ⟨0, Nat.zero_le _, rfl, ?_⟩
        simp only [List.take_zero, List.map_nil, bytes_nil_eq, Std.ExtHashMap.emp_sep, Nat.sub_zero,
          show ba + 24#64 + BitVec.ofNat 64 0 = ba + 24#64 by simp]
        exact sep_cast hm1 (by ac_rfl)
      · intro J ⟨iv, ⟨⟩⟩ m' ⟨i, hle, hiv, hmLoop⟩ hRec
        subst hiv
        have hi64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hle hn64
        have hiTo : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
        by_cases hlt : i < n
        · sym =>
            fsteps
            tactic =>
              have hloadElem : loadVal m' i64 (arr + 24#64 + 8#64 * BitVec.ofNat 64 i) =
                  some objs[k].fields[i] := by
                have hl := arr_load_elem_mid hcanon (i := BitVec.ofNat 64 i)
                  (R := bytes (ba + 24#64)
                    ((objs[k].fields.take i).map (fun elem => UInt8.ofNat (elem >>> 1#64).toNat)) ⋆
                    region (ba + 24#64 + BitVec.ofNat 64 i) (baAllocBytes n - 24 - i) ⋆
                    cell64 ba baHeaderWord ⋆ cell64 (ba + 8#64) (BitVec.ofNat 64 n) ⋆
                    cell64 (ba + 16#64) (BitVec.ofNat 64 n) ⋆ rtC0Inv rt st1 ⋆ (rest ⋆ R))
                  (by rw [hiTo]; exact hlt) (sep_cast hmLoop (by ac_rfl))
                simpa [haddr, hiTo] using hl
              refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hloadElem ?_
              have hremPos : 0 < baAllocBytes n - 24 - i := by
                have := baAllocBytes_ge n; omega
              have hremFit : baAllocBytes n - 24 - i ≤ 2 ^ 64 := by
                unfold baMaxCap at hnMax; unfold baAllocBytes align8; omega
              have hmReg : (region (ba + 24#64 + BitVec.ofNat 64 i) (baAllocBytes n - 24 - i) ⋆
                  (bytes (ba + 24#64)
                    ((objs[k].fields.take i).map
                      (fun elem => UInt8.ofNat (elem >>> 1#64).toNat)) ⋆
                  cell64 ba baHeaderWord ⋆ cell64 (ba + 8#64) (BitVec.ofNat 64 n) ⋆
                  cell64 (ba + 16#64) (BitVec.ofNat 64 n) ⋆
                  rtC0Inv rt st1 ⋆ lcnfObjMem objs[k] ⋆ (rest ⋆ R))) m' := by
                have hregAc : ba + (BitVec.ofNat 64 i + 24#64) = ba + 24#64 + BitVec.ofNat 64 i :=
                  by ac_rfl
                exact sep_cast hmLoop (by rw [← hregAc]; ac_rfl)
              let elem := objs[k].fields[i]
              have hst := region_pop_store_byte
                (BitVec.truncate 8 (elem >>> 1#64)) hremPos hremFit hmReg
              clear hmLoop hmReg
              sym =>
                fsteps
                tactic =>
                  rw [wp_store]
                  refine ⟨hst.1, ?_⟩
                  have hm2 := hst.2
                  sym =>
                    fsteps
                    · tactic =>
                        have hbvAdd : BitVec.ofNat 64 i + (1 : BitVec 64) =
                            BitVec.ofNat 64 (i + 1) := by
                          apply BitVec.eq_of_toNat_eq; simp
                        dsimp only [μ]
                        have hi1 : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        rw [hbvAdd, hiTo, hi1]; omega
                    · tactic =>
                        have hbvAdd : BitVec.ofNat 64 i + (1 : BitVec 64) =
                            BitVec.ofNat 64 (i + 1) := by
                          apply BitVec.eq_of_toNat_eq; simp
                        refine ⟨i + 1, hlt, hbvAdd, ?_⟩
                        have htake : objs[k].fields.take (i + 1) =
                            objs[k].fields.take i ++ [elem] :=
                          List.take_succ_eq_append_getElem hlt
                        rw [htake, List.map_append, List.map_singleton]
                        rw [uint8_ofNat_truncate8] at hm2
                        have hlenP : ((objs[k].fields.take i).map
                            (fun elem => UInt8.ofNat (elem >>> 1#64).toNat)).length = i := by
                          simp [List.length_take]; omega
                        have hlenFit : ((objs[k].fields.take i).map
                            (fun elem => UInt8.ofNat (elem >>> 1#64).toNat)).length +
                            [UInt8.ofNat (elem >>> 1#64).toNat].length ≤ 2 ^ 64 := by
                          rw [hlenP]; simp; omega
                        rw [bytes_append (ba + 24#64) _ _ hlenFit, hlenP,
                          show baAllocBytes n - 24 - (i + 1) = baAllocBytes n - 24 - i - 1 by omega]
                        have ha2 : ba + 24#64 + BitVec.ofNat 64 i + 1#64 =
                            ba + 24#64 + BitVec.ofNat 64 (i + 1) := by
                          rw [BitVec.add_assoc, show (1#64 : BitVec 64) = (1 : BitVec 64) from rfl,
                            hbvAdd]
                        rw [ha2] at hm2
                        exact sep_cast hm2 (by ac_rfl)
        · have hiEq : i = n := by omega
          subst hiEq
          sym =>
            fsteps
            tactic =>
              let data := objs[k].fields.map (fun elem => UInt8.ofNat (elem >>> 1#64).toNat)
              let baObj := mkBaObj ba 1#32 n data
              have hlenD : data.length = n := by simp [data, n]
              have hmObj : (lcnfObjMem baObj ⋆ rtC0Inv rt st1 ⋆
                  lcnfObjMem objs[k] ⋆ (rest ⋆ R)) m' := by
                have hparts : (cell64 ba baHeaderWord ⋆
                    cell64 (ba + 8#64) (BitVec.ofNat 64 data.length) ⋆
                    cell64 (ba + 16#64) (BitVec.ofNat 64 n) ⋆
                    bytes (ba + 24#64) data ⋆
                    region (ba + 24#64 + BitVec.ofNat 64 data.length)
                      (baAllocBytes n - 24 - data.length) ⋆
                    (rtC0Inv rt st1 ⋆ lcnfObjMem objs[k] ⋆ (rest ⋆ R))) m' := by
                  dsimp only [data] at hmLoop ⊢
                  rw [hlenD, ← List.take_length (l := objs[k].fields)]
                  exact sep_cast hmLoop (by ac_rfl)
                exact sep_cast (mkBaObj_mem_of_parts hparts) (by ac_rfl)
              have hmDec : (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆ (lcnfObjMem baObj ⋆ R)) m' := by
                have hf := lcnfHeap_focus objs hklen
                have he := lcnfHeap_eraseIdx objs (i := k)
                rw [hf, ← he]
                exact sep_cast hmObj (by ac_rfl)
              refine LeanQbe.T.wp_call_of_spec _ _ (hr2_dec_obj _ _ _ _ ?_)
              dsimp only [r2DecObjSpec, vals, Tup.map, Arg.val]
              have hand0 : (arr &&& 1#64) = 0#64 := bv64_and1_zero_of_mod8 (haddr ▸ hcanon.2.1)
              have hnotOr : ¬ (arr = 0#64 ∨ (arr &&& 1#64) ≠ 0#64) := by
                simp [haddr ▸ hcanon.1, hand0]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnotOr)]
              refine ⟨st1, objs, lcnfObjMem baObj ⋆ R, ⟨objs[k], harrMem, haddr, fun h1 => ?_⟩,
                hwfObjs, hmDec, fun st2 objs' m2 hpr2 hrem2 hdec hm2 => ?_⟩
              · have := hrc1Ok h1
                rw [RtC0State.workCap_eq_of_preservesMeta hpr1]; exact this
              · sym =>
                  fsteps
                  tactic =>
                    have hbc : BaCanon baObj :=
                      mkBaObj_canon hba0 hba8 (by decide) (by rw [hlenD]; exact Nat.le_refl _) hnMax
                    exact hk ba st2 objs' m2 hba0 hba8 (hpr1.trans hpr2) (by omega) hbc hdec
                      (sep_cast hm2 (by ac_rfl))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
