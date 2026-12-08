/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_ba_data
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_array
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_ba_data` (`Runtime.Proofs.Strings.lcnf_ba_data`)

Proves the `Γ`-parametric contract `lcnf_ba_data_wp` against `lcnfBaDataSpec` over any
environment `Γ` supplying `r2_alloc_array` and `r2_dec_obj`.

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_data` against `lcnfBaDataSpec`. -/
public theorem lcnf_ba_data_wp (Γ : Env)
    (hr2_alloc_array : Γ.Has "r2_alloc_array" r2AllocArraySpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X, lcnfBaDataSpec xs m Q X → Func.wp Γ lcnf_ba_data_body xs m Q X := by
  intro ⟨rt, ba, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_ba_data_body, lcnfBaDataSpec] at hPre ⊢
  rcases hPre with ⟨st, baObj, objs, R, hmem, ha, hcan, hwfObjs, hrc1Ok, hm, hPost⟩
  let n := baObj.scalarData.length
  have hcapMax : baObj.cap ≤ 268435416 := by
    have := hcan.2.2.2.2.2.2.2.2; unfold baMaxCap at *; omega
  have hnLeCap : n ≤ baObj.cap := by
    have h1 := hcan.2.2.2.2.2.2.1; have h2 := hcan.2.2.2.2.2.2.2.1; omega
  have hn64 : n < 2 ^ 64 := by omega
  have hnTo : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  obtain ⟨kB, hkB, hobjB⟩ := List.getElem_of_mem hmem
  have hfocusB := lcnfHeap_focus_elem hkB hobjB
  have hloadSz : loadVal m i64 (ba + 8#64) = some (BitVec.ofNat 64 n) := by
    have hmB : (lcnfObjMem baObj ⋆ (lcnfHeap (objs.take kB) ⋆ lcnfHeap (objs.drop (kB + 1)) ⋆
        rtC0Inv rt st ⋆ R)) m := by
      rw [hfocusB] at hm
      framecalc [-FC.cell64_eq_bytes, -FC.region_open]
    rw [← ha]
    exact l4c_ba_load_sz hcan hmB
  sym =>
    fsteps
    tactic =>
      refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hloadSz ?_
      sym =>
        fsteps
        · tactic =>
            have hcmp : (33554428#64 : BitVec 64) < BitVec.ofNat 64 n := by bv_omega
            have h33 : (33554428#64 : BitVec 64).toNat = 33554428 := rfl
            rw [BitVec.lt_def, h33, hnTo] at hcmp
            have hgt : arrMaxCap < n := by unfold arrMaxCap; exact hcmp
            rw [ite_eq_left hgt] at hPost
            exact hPost
        · tactic =>
            have hcmpF : ¬ (33554428#64 : BitVec 64) < BitVec.ofNat 64 n := by bv_omega
            have hle : n ≤ arrMaxCap := by
              have h33 : (33554428#64 : BitVec 64).toNat = 33554428 := rfl
              rw [BitVec.lt_def, h33, hnTo] at hcmpF; unfold arrMaxCap; exact Nat.not_lt.mp hcmpF
            rw [ite_eq_right (Nat.not_lt.mpr hle)] at hPost
            rcases hPost with ⟨hav, hk⟩
            refine wp_call_of_spec _ _ (hr2_alloc_array _ _ _ _ ?_)
            dsimp only [r2AllocArraySpec, vals, Tup.map, Arg.val]
            rw [hnTo, ite_eq_left ⟨Nat.le_refl _, hle⟩]
            refine ⟨st, lcnfHeap objs ⋆ R, hav,
              (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
              fun arr st1 m1 harr0 harr8 hpr1 hrem1 _ hm1 => by {
    try dsimp only
    refine wp_loop_group
      (fun rem (xs : Tup Val [i64]) mL =>
        xs.1.toNat ≤ n ∧
        n - xs.1.toNat = rem ∧
        (rtC0Inv rt st1 ⋆ cell64 arr arrHeaderWord ⋆
          cell64 (arr + 8#64) (BitVec.ofNat 64 n) ⋆
          cell64 (arr + 16#64) (BitVec.ofNat 64 n) ⋆
          array64 (arr + 24#64)
            ((baObj.scalarData.take xs.1.toNat).map (fun b => boxNat b.toNat)) ⋆
          region (arr + 24#64 + BitVec.ofNat 64 (8 * xs.1.toNat)) (8 * (n - xs.1.toNat)) ⋆
          lcnfHeap objs ⋆ R) mL) ?_ ?_
    · intro J rem ⟨i, ⟨⟩⟩ mL hL ⟨hiLe, hremEq, hmL⟩
      by_cases hilt : i.toNat < n
      · have hcmpT : i < BitVec.ofNat 64 n := by rw [BitVec.lt_def, hnTo]; exact hilt
        have h8i64 : 8 * i.toNat < 2 ^ 64 := by unfold arrMaxCap at hle; omega
        have hmulEq : (8#64 : BitVec 64) * i = BitVec.ofNat 64 (8 * i.toNat) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (8#64 : BitVec 64).toNat = 8 from rfl]
        have h0 : (lcnfObjMem baObj ⋆
            (lcnfHeap (objs.take kB) ⋆ lcnfHeap (objs.drop (kB + 1)) ⋆
              rtC0Inv rt st1 ⋆ cell64 arr arrHeaderWord ⋆
              cell64 (arr + 8#64) (BitVec.ofNat 64 n) ⋆
              cell64 (arr + 16#64) (BitVec.ofNat 64 n) ⋆
              array64 (arr + 24#64)
                ((baObj.scalarData.take i.toNat).map (fun b => boxNat b.toNat)) ⋆
              region (arr + 24#64 + BitVec.ofNat 64 (8 * i.toNat)) (8 * (n - i.toNat)) ⋆
              R)) mL := by
          rw [hfocusB] at hmL
          framecalc [-FC.cell64_eq_bytes, -FC.region_open]
        rw [l4c_ba_sarray_bytes hcan, ha, sep_assoc] at h0
        have hloadB : loadVal mL i8 (ba + 24#64 + i) =
            some (BitVec.ofNat 8 baObj.scalarData[i.toNat].toNat) :=
          r2_load_bytes_bv h0 hilt (Nat.le_of_lt hn64)
        have hregFit : 8 * (n - i.toNat) ≤ 2 ^ 64 := by
          unfold arrMaxCap at hle; omega
        obtain ⟨w0, hmPop⟩ := region_pop_cell64 (by omega : 8 ≤ 8 * (n - i.toNat))
          hregFit (by framecalc [-FC.cell64_eq_bytes, -FC.region_open] :
            (region (arr + 24#64 + BitVec.ofNat 64 (8 * i.toNat)) (8 * (n - i.toNat)) ⋆
              (rtC0Inv rt st1 ⋆ cell64 arr arrHeaderWord ⋆
                cell64 (arr + 8#64) (BitVec.ofNat 64 n) ⋆
                cell64 (arr + 16#64) (BitVec.ofNat 64 n) ⋆
                array64 (arr + 24#64)
                  ((baObj.scalarData.take i.toNat).map (fun b => boxNat b.toNat)) ⋆
                lcnfHeap objs ⋆ R)) mL)
        have hmPop' : (cell64 (arr + 24#64 + 8#64 * i) w0 ⋆
            (region (arr + 24#64 + BitVec.ofNat 64 (8 * i.toNat) + 8#64)
              (8 * (n - i.toNat) - 8) ⋆
              rtC0Inv rt st1 ⋆ cell64 arr arrHeaderWord ⋆
              cell64 (arr + 8#64) (BitVec.ofNat 64 n) ⋆
              cell64 (arr + 16#64) (BitVec.ofNat 64 n) ⋆
              array64 (arr + 24#64)
                ((baObj.scalarData.take i.toNat).map (fun b => boxNat b.toNat)) ⋆
              lcnfHeap objs ⋆ R)) mL := by
          rw [hmulEq]
          framecalc [-FC.cell64_eq_bytes, -FC.region_open]
        clear h0 hmL hmPop
        sym =>
          fsteps
          tactic =>
            refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _
              (BitVec.ofNat 8 baObj.scalarData[i.toNat].toNat) ?_ ?_
            · simpa only [Arg.val_var, lift2,
                show (24 : BitVec 64) = 24#64 from rfl] using hloadB
            · sym =>
                fsteps
                tactic =>
                  rename_i m2 hm2
                  let bvVal := (BitVec.setWidth 64
                    (BitVec.ofNat 8 baObj.scalarData[i.toNat].toNat) <<<
                    (BitVec.signExtend 64 1#32)) ||| 1#64
                  have hi1To : (i + 1#64).toNat = i.toNat + 1 := by
                    simp only [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
                    rw [Nat.mod_eq_of_lt (by omega)]
                  have hboxEq : bvVal = boxNat baObj.scalarData[i.toNat].toNat :=
                    bv_box_u8_eq baObj.scalarData[i.toNat]
                  have hshVal : (BitVec.setWidth 64
                      (BitVec.ofNat 8 baObj.scalarData[i.toNat].toNat) <<< 1) ||| 1#64 =
                      boxNat baObj.scalarData[i.toNat].toNat := by
                    simpa [bvVal, bv64_sext1_toNat] using hboxEq
                  have htake : (baObj.scalarData.take (i + 1#64).toNat).map
                        (fun b => boxNat b.toNat) =
                      (baObj.scalarData.take i.toNat).map (fun b => boxNat b.toNat) ++
                        [boxNat baObj.scalarData[i.toNat].toNat] := by
                    rw [hi1To, List.take_succ_eq_append_getElem hilt, List.map_append,
                      List.map_cons, List.map_nil]
                  have hlenMap : ((baObj.scalarData.take i.toNat).map
                      (fun b => boxNat b.toNat)).length = i.toNat := by
                    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)]
                  have hApp := array64_append (arr + 24#64)
                    ((baObj.scalarData.take i.toNat).map (fun b => boxNat b.toNat))
                    [boxNat baObj.scalarData[i.toNat].toNat]
                  rw [hlenMap, ← hmulEq] at hApp
                  have hptrNext : arr + 24#64 + BitVec.ofNat 64 (8 * i.toNat) + 8#64 =
                      arr + 24#64 + BitVec.ofNat 64 (8 * (i + 1#64).toNat) := by
                    rw [hi1To]; apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                    omega
                  have hremNext : 8 * (n - i.toNat) - 8 = 8 * (n - (i + 1#64).toNat) := by
                    rw [hi1To]; omega
                  have hcell : cell64 (arr + 24#64 + 8#64 * i)
                      (boxNat baObj.scalarData[i.toNat].toNat) =
                      array64 (arr + 24#64 + 8#64 * i)
                        [boxNat baObj.scalarData[i.toNat].toNat] := by
                    simp [array64, sep_emp]
                  try rw [hshVal] at hm2
                  try rw [BitVec.or_comm 1#64] at hm2
                  try rw [hshVal] at hm2
                  rw [hptrNext, hremNext, hcell] at hm2
                  have hm2' : (rtC0Inv rt st1 ⋆ cell64 arr arrHeaderWord ⋆
                      cell64 (arr + 8#64) (BitVec.ofNat 64 n) ⋆
                      cell64 (arr + 16#64) (BitVec.ofNat 64 n) ⋆
                      array64 (arr + 24#64)
                        ((baObj.scalarData.take (i + 1#64).toNat).map (fun b => boxNat b.toNat)) ⋆
                      region (arr + 24#64 + BitVec.ofNat 64 (8 * (i + 1#64).toNat))
                        (8 * (n - (i + 1#64).toNat)) ⋆ lcnfHeap objs ⋆ R) m2 := by
                    rw [htake, hApp]
                    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                  exact hL (n - (i + 1#64).toNat) (i + 1#64, ()) m2
                    (by rw [hi1To, ← hremEq]; exact Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
                    ⟨by rw [hi1To]; exact hilt, rfl, hm2'⟩
      · dsimp only at hiLe
        have hiEq : i.toNat = n := Nat.le_antisymm hiLe (Nat.not_lt.mp hilt)
        have hcmpF' : ¬ i < BitVec.ofNat 64 n := by rw [BitVec.lt_def, hnTo]; exact hilt
        rw [hiEq, Nat.sub_self, Nat.mul_zero, region_zero, List.take_length] at hmL
        simp only [sep_emp] at hmL
        let elems := baObj.scalarData.map (fun b => boxNat b.toNat)
        let arrObj := mkArrObj arr 1#32 n elems
        have helens : elems.length = n := by simp [elems, n]
        have hcanArr : ArrCanon arrObj :=
          mkArrObj_canon harr0 harr8 (by decide) (by rw [helens]; exact Nat.le_refl _) hle
        have hmArr : (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆ lcnfObjMem arrObj ⋆ R) mL := by
          have hparts : (cell64 arr (mkArrObj arr 1#32 n elems).header ⋆
              cell64 (arr + 8#64) (BitVec.ofNat 64 elems.length) ⋆
              cell64 (arr + 16#64) (BitVec.ofNat 64 n) ⋆
              array64 (arr + 24#64) elems ⋆
              region (arr + BitVec.ofNat 64 (24 + 8 * elems.length))
                (8 * (n - elems.length)) ⋆
              (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆ R)) mL := by
            rw [helens, Nat.sub_self, Nat.mul_zero, region_zero, sep_emp, mkArrObj_header]
            framecalc [-FC.cell64_eq_bytes, -FC.region_open]
          have hmP := r2b_mkArrObj_mem_of_parts hparts
          framecalc [-FC.cell64_eq_bytes, -FC.region_open]
        sym =>
          fsteps
          tactic =>
            refine wp_call_of_spec _ _ (hr2_dec_obj _ _ _ _ ?_)
            dsimp only [r2DecObjSpec, vals, Tup.map, Arg.val]
            have hnotNull : ¬ (ba = 0#64 ∨ (ba &&& 1#64) ≠ 0#64) := by
              simp [ha ▸ hcan.1, ha ▸ bv64_and1_zero_of_mod8 hcan.2.1]
            rw [ite_eq_right hnotNull]
            refine ⟨st1, objs, lcnfObjMem arrObj ⋆ R, ⟨baObj, hmem, ha, fun hrc1 => ?_⟩,
              hwfObjs, (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
              fun st2 objs' m2 hpr2 hrem2 hdec hm2 => ?_⟩
            · rw [workCap_eq_of_preservesMeta hpr1]; exact hrc1Ok hrc1
            · sym =>
                fsteps
                tactic =>
                  exact hk arr st2 objs' m2 harr0 harr8 (hpr1.trans hpr2) (by omega) hcanArr hdec
                    (by framecalc [-FC.cell64_eq_bytes, -FC.region_open])
    · intro J hJ
      exact @hJ n (0#64, ()) m1
        ⟨by simp, by simp, (by
          simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero, Nat.mul_zero,
            List.take_zero, List.map_nil, array64, BitVec.add_zero]
          framecalc [-FC.cell64_eq_bytes, -FC.region_open])⟩ }⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
