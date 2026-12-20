/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryStep
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.MemLemmas

/-!
# Vibesat 5-Region `MemRel` Lifts (`Vibesat.DetReloc.BoundaryMem`)

Lifts 3-region Kissat `MemRel kissatRelocCfg` into 5-region `MemRel vibesatRelocCfg` for both
`carve = false` (`memRel_vibesat_false_of_kissat`) and `carve = true`
(`memRel_vibesat_true_of_post`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.DetReloc

/-! ## 0. Private Arithmetic, BitVec & Separation Helpers -/

private theorem lt_of_add_lt_right {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h
private theorem add_lt_of_le {a b c d : Nat} (h : a + c < d) (hle : b ≤ c) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hle a) h
private theorem add_sub_lt_of_lt {a b c : Nat} (hle : a ≤ b) (hlt : c < b - a) : a + c < b :=
  Nat.add_sub_of_le hle ▸ Nat.add_lt_add_left hlt a
private theorem nat_lt3_absurd {n : Nat} (h : n + 3 < 3) : False :=
  Nat.not_lt_of_le (Nat.le_add_left 3 n) h
private theorem nat_lt5_absurd {n : Nat} (h : n + 5 < 5) : False :=
  Nat.not_lt_of_le (Nat.le_add_left 5 n) h

private theorem lt3_eq {r : Nat} (hr : r < 3) : r = 0 ∨ r = 1 ∨ r = 2 :=
  match r with
  | 0 => .inl rfl | 1 => .inr (.inl rfl) | 2 => .inr (.inr rfl)
  | _ + 3 => absurd hr nat_lt3_absurd

private theorem r34_eq {r : Nat} (hr : r < 5) (hge : ¬r < 3) : r = 3 ∨ r = 4 :=
  match r with
  | 0 | 1 | 2 => absurd (by decide) hge
  | 3 => .inl rfl | 4 => .inr rfl | _ + 5 => absurd hr nat_lt5_absurd

private theorem vibesat_struct_r14 {r : Nat} {sd : StructDesc} (hr : r < 5)
    (hsd : vibesatRelocCfg.struct? r = some sd) :
    (r = 1 ∧ sd = fullM6HdrDesc) ∨ (r = 4 ∧ sd = vmCtxDesc) := by
  match r with
  | 0 | 2 | 3 => cases hsd
  | 1 => exact .inl ⟨rfl, Option.some.inj hsd.symm⟩
  | 4 => exact .inr ⟨rfl, Option.some.inj hsd.symm⟩
  | _ + 5 => exact absurd hr nat_lt5_absurd

private theorem vmCtx_slotKind_eq0 {q : Nat} (hq : vmCtxDesc.slotKind q ≠ .scal) : q = 0 :=
  match q with
  | 0 => rfl
  | 1 | 2 => absurd (by decide : vmCtxDesc.slotKind _ = .scal) hq
  | n + 3 => by
    have hno : ¬(8 * (n + 3) + 8 ≤ vmCtxDesc.size) :=
      Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 24 < 8 * 3 + 8)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_add_left 3 n)) 8))
    unfold StructDesc.slotKind at hq
    rw [ite_eq_right fun h => absurd h hno] at hq; exact absurd rfl hq

private theorem vmCtx_scalarByte_ge8 {o : Nat}
    (hsc : vibesatRelocCfg.isScalarByte 4 o = true) : 8 ≤ o := by
  unfold RelocCfg.isScalarByte at hsc
  rw [show vibesatRelocCfg.struct? 4 = some vmCtxDesc from rfl] at hsc; dsimp only at hsc
  by_cases hlt24 : o < vmCtxDesc.size
  · simp only [StructDesc.isScalarByte, hlt24, ↓reduceIte, StructDesc.isScalarSlot] at hsc
    exact Nat.le_of_not_lt fun hlt8 => by
      rw [Nat.div_eq_of_lt hlt8, show vmCtxDesc.slotKind 0 = .ptr 3 true by decide] at hsc
      cases hsc
  · exact Nat.le_trans (by decide : 8 ≤ 24) (Nat.le_of_not_lt hlt24)

private theorem sub_add_lt_sub {a b c d : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hd : d < c - b) :
    b - a + d < c - a := by
  have h1 : a + (b - a + d) < a + (c - a) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hab, Nat.add_sub_of_le (Nat.le_trans hab hbc)]
    exact add_sub_lt_of_lt hbc hd
  exact Nat.lt_of_add_lt_add_left h1

private theorem eq_of_lt3 {α : Type} {f g : Nat → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : ∀ r < 3, f r = g r
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | _ + 3, hr => absurd hr nat_lt3_absurd

private theorem bv64_toNat_add_ofNat {b : BitVec 64} {n : Nat} (h : b.toNat + n < 2 ^ 64) :
    (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_add_lt_right h),
    Nat.mod_eq_of_lt h]

private theorem interval_disj_contra {p1 l1 p2 l2 o1 o2 : Nat}
    (h1 : o1 < l1) (h2 : o2 < l2) (heq : p1 + o1 = p2 + o2)
    (hdj : l1 = 0 ∨ l2 = 0 ∨ p1 + l1 ≤ p2 ∨ p2 + l2 ≤ p1) : False := by
  rcases hdj with rfl | rfl | hle | hle
  · exact Nat.not_lt_zero _ h1
  · exact Nat.not_lt_zero _ h2
  · exact Nat.not_lt_of_le (Nat.le_trans hle (Nat.le_add_right p2 o2))
      (heq ▸ Nat.add_lt_add_left h1 p1)
  · exact Nat.not_lt_of_le (Nat.le_trans hle (Nat.le_add_right p1 o1))
      (heq.symm ▸ Nat.add_lt_add_left h2 p2)

private theorem not_mul8_add8_le3456 {q : Nat} (h : 432 ≤ q) : ¬(8 * q + 8 ≤ 3456) :=
  Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 3456 < 8 * 432 + 8)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 h) 8))

private theorem isKissatScalarOff_of_ge {off : Nat} (h : 3456 ≤ off) :
    isKissatScalarOff off = true := by
  unfold isKissatScalarOff
  rw [decide_eq_false (Nat.not_lt_of_le h), Bool.and_false]; rfl

private theorem sep_left_comm {P Q R : Mem 64 → Prop} : (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]

private theorem vibesat_fieldRanges_ok (ρ : Placement) (m : Mem 64)
    (r : Nat) (hr : r < 5) (sd : StructDesc)
    (hsd : vibesatRelocCfg.struct? r = some sd) : FieldRangeOk ρ r sd m := by
  intro fr hfr
  match r with
  | 0 | 2 | 3 => cases hsd
  | 1 =>
    rw [show vibesatRelocCfg.struct? 1 = some fullM6HdrDesc from rfl, Option.some.injEq] at hsd
    subst hsd; cases hfr
  | 4 =>
    rw [show vibesatRelocCfg.struct? 4 = some vmCtxDesc from rfl, Option.some.injEq] at hsd
    subst hsd; cases hfr
  | _ + 5 => exact absurd hr nat_lt5_absurd

private theorem kissat_fieldRanges_ok (ρ : Placement) (m : Mem 64)
    (r : Nat) (hr : r < 3) (sd : StructDesc)
    (hsd : kissatRelocCfg.struct? r = some sd) : FieldRangeOk ρ r sd m := by
  intro fr hfr
  match r with
  | 0 | 2 => cases hsd
  | 1 => have : sd = fullM6HdrDesc := Option.some.inj hsd.symm; subst this; cases hfr
  | _ + 3 => exact absurd hr nat_lt3_absurd

/-! ## 1. 5-Region `MemRel` Lifts for Carve = false and Carve = true -/

private theorem union_empty_right' (m : Mem 64) : m.union ∅ = m := by
  apply Std.ExtHashMap.ext_getElem?; intro a
  rw [union_eq, getElem?_union, Std.ExtHashMap.getElem?_empty]; rfl

private theorem memRel_empty (ρ₁ ρ₂ : Placement) : MemRel vibesatRelocCfg ρ₁ ρ₂ ∅ ∅ :=
  { dom₁ := fun _ hp => by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty] at hp; cases hp
    dom₂ := fun _ hp => by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty] at hp; cases hp
    mappedEq := fun _ _ _ _ => by
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
    scalarBytes := fun _ _ _ _ _ => by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
        Std.ExtHashMap.getElem?_empty, Std.ExtHashMap.getElem?_empty]
    ptrSlots := fun _ _ _ _ _ _ _ _ hl1 _ => by
      obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl1
      exact absurd (Mem.mem_of_loadBytes hbs (i := 0) (by decide)) (by simp)
    fieldRanges₁ := vibesat_fieldRanges_ok ρ₁ ∅
    fieldRanges₂ := vibesat_fieldRanges_ok ρ₂ ∅ }

public theorem memRel_vibesat_false_of_kissat
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {inLen wlen : Nat} {m₁ m₂ : Mem 64}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen wlen)
    (hdj₁ : DisjointBytes inPtr₁ inLen workPtr₁ wlen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen wlen)
    (hdj₂ : DisjointBytes inPtr₂ inLen workPtr₂ wlen)
    (hw3456 : 3456 ≤ wlen) (hrel : MemRel kissatRelocCfg
      (vibesatPlacementOfBuffers false inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers false inPtr₂ workPtr₂ inLen wlen) m₁ m₂) :
    MemRel vibesatRelocCfg
      (vibesatPlacementOfBuffers false inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers false inPtr₂ workPtr₂ inLen wlen) m₁ m₂ := by
  have hsh : VibesatCarveShape false wlen := ⟨hw3456, fun h => Bool.noConfusion h⟩
  have hV₁ := vibesatPlacementOfBuffers_valid hbuf₁ hdj₁ hsh
  have hV₂ := vibesatPlacementOfBuffers_valid hbuf₂ hdj₂ hsh
  have hsz := vibesatPlacementOfBuffers_sameSize false inPtr₁ workPtr₁ inPtr₂ workPtr₂ inLen wlen
  have hflt : ∀ ρ, (∅ : Mem 64).filter (fun p _ => !inDom012B ρ p) = ∅ := fun ρ => by
    apply Std.ExtHashMap.ext_getElem?; intro a
    simp only [Std.ExtHashMap.getElem?_filter, Std.ExtHashMap.getElem?_empty]; rfl
  have hmem := memRel_vibesat_unproject ⟨hV₁, hV₂, hsz⟩ (memRel_empty _ _) hrel
  dsimp only at hmem
  rwa [hflt, hflt, union_empty_right', union_empty_right'] at hmem

private theorem kissatScalarBytesEq_take_of_vibesat {w₁ w₂ : List UInt8} {ka : Nat}
    (h1m : 1048576 ≤ w₁.length) (hle : ka ≤ vibesatWasmMemOff w₁.length)
    (hvw : vibesatScalarBytesEq w₁ w₂) :
    kissatScalarBytesEq (w₁.take ka) (w₂.take ka) := by
  have hg := vibesatCarveGeom_of_ge h1m
  refine ⟨by rw [List.length_take, List.length_take, hvw.1], fun off hoff hsc => ?_⟩
  rw [List.length_take] at hoff
  have hoff_ka : off < ka := Nat.lt_of_lt_of_le hoff (Nat.min_le_left _ _)
  have hoff_w : off < w₁.length := Nat.lt_of_lt_of_le hoff (Nat.min_le_right _ _)
  rw [List.getElem?_take_of_lt hoff_ka, List.getElem?_take_of_lt hoff_ka]
  have hlt_vm : off < vibesatVmBaseOff w₁.length :=
    Nat.lt_of_lt_of_le hoff_ka (Nat.le_trans hle (Nat.le_trans (Nat.le_add_right _ _) hg.2.2))
  have hsc_v : isVibesatScalarOff w₁.length off = true := by
    unfold isVibesatScalarOff
    rw [hsc, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff]
    exact .inl (.inr (decide_eq_false (Nat.not_le_of_lt hlt_vm)))
  exact hvw.2 off hoff_w hsc_v

private theorem filter_inDom012B_union_canon_drop {inPtr workPtr : BitVec 64}
    {cnfBytes wInit wPre : List UInt8} {ka : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (h1m : 1048576 ≤ wInit.length) (hka : ka = vibesatWasmMemOff wInit.length)
    (hwpre : wPre.length = ka) (hsh : VibesatCarveShape true wInit.length) :
    let ρ := vibesatPlacementOfBuffers true inPtr workPtr cnfBytes.length wInit.length
    let rf := (cnfBytes.At inPtr).union (wPre.At workPtr)
    let m34 := (wInit.drop ka).At (workPtr + BitVec.ofNat 64 ka)
    (cnfBytes.At inPtr).union ((wPre ++ wInit.drop ka).At workPtr) = rf.union m34 ∧
    (∀ a ∈ rf, inDom012B ρ a = true) ∧
    (∀ a ∈ m34, inDom012B ρ a = false) := by
  intro ρ rf m34
  have hV := vibesatPlacementOfBuffers_valid hbuf hdj hsh
  have hs := hsh.2 rfl
  have hka_le : ka ≤ wInit.length :=
    hka ▸ Nat.le_trans hs.2.2
      (Nat.le_trans (Nat.le_add_right _ 32) (vibesatVmBaseOff_bounds h1m).2.2.1)
  have h3456_ka : 3456 ≤ ka := hka ▸ hs.2.1
  have hw_len : (wPre ++ wInit.drop ka).length = wInit.length := by
    rw [List.length_append, hwpre, List.length_drop, Nat.add_sub_of_le hka_le]
  have hw_sep : bytes workPtr (wPre ++ wInit.drop ka) =
      (bytes workPtr wPre ⋆ bytes (workPtr + BitVec.ofNat 64 ka) (wInit.drop ka)) :=
    bytes_append_sep_bnd hwpre (by
      rw [hwpre, List.length_drop, Nat.add_sub_of_le hka_le]
      exact Nat.le_of_lt (lt_of_add_lt_right hbuf.work_fit))
  have hdj_cw : (cnfBytes.At inPtr).inter ((wPre ++ wInit.drop ka).At workPtr) = ∅ :=
    bytes_At_inter_empty hbuf.in_fit (hw_len ▸ hbuf.work_fit) (hw_len ▸ hdj)
  have hm_re : ((bytes inPtr cnfBytes ⋆ bytes workPtr wPre) ⋆
      bytes (workPtr + BitVec.ofNat 64 ka) (wInit.drop ka))
      ((cnfBytes.At inPtr).union ((wPre ++ wInit.drop ka).At workPtr)) := by
    rw [sep_assoc, ← hw_sep]; exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  rcases sep_iff.mp hm_re with ⟨ma, _, hu, _, hma, rfl⟩
  rcases sep_iff.mp hma with ⟨_, _, hu_a, _, rfl, rfl⟩
  refine ⟨by rw [← hu_a] at hu; exact hu.symm, fun a ha => ?_, fun a ha => ?_⟩
  · apply (inDom012B_iff hV a).mpr
    dsimp only [rf] at ha
    rw [union_eq, Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.getElem?_union] at ha
    cases hc : (cnfBytes.At inPtr)[a]? with
    | some _ =>
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff cnfBytes inPtr a).mp
        (by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hc]; rfl)
      exact ⟨0, by decide, i, hi, rfl⟩
    | none =>
      rw [hc, Option.or_none] at ha
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff wPre workPtr a).mp
        (by rwa [Std.ExtHashMap.mem_iff_isSome_getElem?])
      by_cases hi1 : i < 3456
      · exact ⟨1, by decide, i, hi1, rfl⟩
      · have hge := Nat.le_of_not_lt hi1
        refine ⟨2, by decide, i - 3456, ?_, ?_⟩
        · change i - 3456 < vibesatWasmMemOff wInit.length - 3456
          rw [← hka]; exact Nat.sub_lt_sub_right hge (hwpre ▸ hi)
        · change _ = (workPtr + 3456#64) + BitVec.ofNat 64 (i - 3456)
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, Nat.add_sub_of_le hge]
  · rw [mem_At_iff, List.length_drop] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hka_i_lt : ka + i < wInit.length := add_sub_lt_of_lt hka_le hi
    have hka_nat : (workPtr + BitVec.ofNat 64 ka).toNat = workPtr.toNat + ka :=
      bv64_toNat_add_ofNat (add_lt_of_le hbuf.work_fit hka_le)
    have hkai_nat : (workPtr + BitVec.ofNat 64 ka + BitVec.ofNat 64 i).toNat =
        workPtr.toNat + (ka + i) := by
      rw [bv64_toNat_add_ofNat (by
        rw [hka_nat, Nat.add_assoc]; exact add_lt_of_le hbuf.work_fit (Nat.le_of_lt hka_i_lt)),
        hka_nat, Nat.add_assoc]
    by_cases hc : inDom012B ρ (workPtr + BitVec.ofNat 64 ka + BitVec.ofNat 64 i) = true
    · obtain ⟨r, hr, o, ho, heq⟩ := (inDom012B_iff hV _).mp hc
      have hnat := congrArg BitVec.toNat heq
      rw [hkai_nat] at hnat
      rcases lt3_eq hr with rfl | rfl | rfl
      · have ho0 : o < cnfBytes.length := ho
        rw [show ρ.base 0 = inPtr from rfl,
          bv64_toNat_add_ofNat (add_lt_of_le hbuf.in_fit (Nat.le_of_lt ho0))] at hnat
        exact False.elim (interval_disj_contra ho0 hka_i_lt hnat.symm hdj)
      · have ho1 : o < 3456 := ho
        rw [show ρ.base 1 = workPtr from rfl,
          bv64_toNat_add_ofNat (add_lt_of_le hbuf.work_fit
            (Nat.le_of_lt (Nat.lt_of_lt_of_le ho1 hsh.1)))] at hnat
        exact False.elim (Nat.not_lt_of_le (Nat.le_trans h3456_ka (Nat.le_add_right ka i))
          (Nat.add_left_cancel hnat ▸ ho1))
      · have h3o_lt : 3456 + o < ka := add_sub_lt_of_lt h3456_ka (hka.symm ▸ ho)
        have hb2_n : (workPtr + 3456#64).toNat = workPtr.toNat + 3456 :=
          bv64_toNat_add_ofNat (add_lt_of_le hbuf.work_fit hsh.1)
        rw [show ρ.base 2 = workPtr + 3456#64 from rfl,
          bv64_toNat_add_ofNat (by
            rw [hb2_n, Nat.add_assoc]
            exact add_lt_of_le hbuf.work_fit (Nat.le_trans (Nat.le_of_lt h3o_lt) hka_le)),
          hb2_n, Nat.add_assoc] at hnat
        exact False.elim (Nat.not_lt_of_le (Nat.le_add_right ka i)
          (Nat.add_left_cancel hnat ▸ h3o_lt))
    · exact Bool.eq_false_iff.mpr hc

private theorem fullM6HdrDesc_target_lt3 {r q target : Nat} {sd : StructDesc}
    (hr : r < 3) (hsd : kissatRelocCfg.struct? r = some sd)
    (ht : match sd.slotKind q with
      | .ptr rr _ | .ptrSlack rr _ | .optPtr rr _ => rr = target
      | .scal | .codePtr _ _ _ | .optCodePtr _ _ _ => False) : target < 3 := by
  match r with
  | 0 | 2 => cases hsd
  | 1 =>
    have : sd = fullM6HdrDesc := Option.some.inj hsd.symm; subst this
    have hq_lt : q < 432 := Nat.lt_of_not_le fun hge => by
      have hsc : fullM6HdrDesc.slotKind q = .scal := by
        unfold StructDesc.slotKind
        exact ite_eq_right fun h => absurd h (not_mul8_add8_le3456 hge)
      rw [hsc] at ht; exact ht
    have hall : (List.range 432).all (fun i =>
        match fullM6HdrDesc.slotKind i with
        | .ptr rr _ | .optPtr rr _ | .ptrSlack rr _ => decide (rr < 3)
        | .scal | .codePtr _ _ _ | .optCodePtr _ _ _ => true) = true := by t_kernel_rfl
    have hmem := List.all_eq_true.mp hall q (List.mem_range.mpr hq_lt)
    cases hsk : fullM6HdrDesc.slotKind q with
    | scal | codePtr _ _ _ | optCodePtr _ _ _ => rw [hsk] at ht; cases ht
    | ptr rr nn | ptrSlack rr nn | optPtr rr nn =>
      rw [hsk] at ht hmem; subst ht; exact decide_eq_true_eq.mp hmem
  | _ + 3 => exact absurd hr nat_lt3_absurd

private theorem fullM6HdrDesc_no_codePtr {r q : Nat} {sd : StructDesc}
    (hr : r < 3) (hsd : kissatRelocCfg.struct? r = some sd) :
    match sd.slotKind q with
    | .codePtr _ _ _ | .optCodePtr _ _ _ => False
    | _ => True := by
  match r with
  | 0 | 2 => cases hsd
  | 1 =>
    have : sd = fullM6HdrDesc := Option.some.inj hsd.symm; subst this
    by_cases hq_lt : q < 432
    · have hall : (List.range 432).all (fun i =>
          match fullM6HdrDesc.slotKind i with
          | .codePtr _ _ _ | .optCodePtr _ _ _ => false
          | _ => true) = true := by t_kernel_rfl
      have hmem := List.all_eq_true.mp hall q (List.mem_range.mpr hq_lt)
      cases hsk : fullM6HdrDesc.slotKind q with
      | codePtr _ _ _ | optCodePtr _ _ _ => rw [hsk] at hmem; cases hmem
      | _ => trivial
    · have hsc : fullM6HdrDesc.slotKind q = .scal := by
        unfold StructDesc.slotKind
        exact ite_eq_right fun h => absurd h (not_mul8_add8_le3456 (Nat.le_of_not_lt hq_lt))
      rw [hsc]; trivial
  | _ + 3 => exact absurd hr nat_lt3_absurd

public theorem memRel_kissat_lift_012 {ρ₁ ρ₂ p₁ p₂ : Placement} {m₁ m₂ : Mem 64}
    (hb1 : ∀ r < 3, p₁.base r = ρ₁.base r) (hb2 : ∀ r < 3, p₂.base r = ρ₂.base r)
    (hs1 : ∀ r < 3, p₁.size r = ρ₁.size r) (hs2 : ∀ r < 3, p₂.size r = ρ₂.size r)
    (hrel0 : MemRel kissatRelocCfg p₁ p₂ m₁ m₂) :
    MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂ :=
  { dom₁ := fun p hp => by
      obtain ⟨r, hr, o, ho, rfl⟩ := hrel0.dom₁ p hp
      exact ⟨r, hr, o, (hs1 r hr) ▸ ho, by rw [hb1 r hr]⟩
    dom₂ := fun p hp => by
      obtain ⟨r, hr, o, ho, rfl⟩ := hrel0.dom₂ p hp
      exact ⟨r, hr, o, (hs2 r hr) ▸ ho, by rw [hb2 r hr]⟩
    mappedEq := fun r hr o ho => by
      rw [← hb1 r hr, ← hb2 r hr]; exact hrel0.mappedEq r hr o ((hs1 r hr).symm ▸ ho)
    scalarBytes := fun r hr o ho hsc => by
      rw [← hb1 r hr, ← hb2 r hr]; exact hrel0.scalarBytes r hr o ((hs1 r hr).symm ▸ ho) hsc
    ptrSlots := fun r hr sd hsd q hq v1 v2 hl1 hl2 => by
      rw [← hb1 r hr] at hl1; rw [← hb2 r hr] at hl2
      have hv := hrel0.ptrSlots r hr sd hsd q hq v1 v2 hl1 hl2
      cases hk : sd.slotKind q with
      | scal => exact absurd hk hq
      | codePtr _ _ _ | optCodePtr _ _ _ =>
        have hnc := fullM6HdrDesc_no_codePtr (q := q) hr hsd
        rw [hk] at hnc; exact False.elim hnc
      | ptr target nn =>
        have ht := fullM6HdrDesc_target_lt3 hr hsd (by rw [hk])
        rw [hk] at hv
        cases nn
        · change target < 3 ∧ v2 = v1 + (p₂.base target - p₁.base target) at hv
          exact ⟨ht, by change v2 = v1 + (ρ₂.base target - ρ₁.base target)
                        rw [← hb1 target ht, ← hb2 target ht]; exact hv.2⟩
        · rcases hv with ⟨_, sl_le, off, hlo, hhi, h1, h2⟩
          exact ⟨ht, sl_le, off, hlo, (hs1 target ht) ▸ hhi,
            by rw [← hb1 target ht]; exact h1, by rw [← hb2 target ht]; exact h2⟩
      | ptrSlack target slack =>
        have ht := fullM6HdrDesc_target_lt3 hr hsd (by rw [hk])
        rw [hk] at hv
        rcases hv with ⟨_, h21, off, hlo, hhi, h1, h2⟩
        exact ⟨ht, h21, off, hlo, (hs1 target ht) ▸ hhi,
          by rw [← hb1 target ht]; exact h1, by rw [← hb2 target ht]; exact h2⟩
      | optPtr target nn =>
        have ht := fullM6HdrDesc_target_lt3 hr hsd (by rw [hk])
        rw [hk] at hv
        rcases hv with ⟨_, h0 | ⟨off, hhi, h1, h2⟩⟩
        · exact ⟨ht, Or.inl h0⟩
        · exact ⟨ht, Or.inr ⟨off, (hs1 target ht) ▸ hhi,
            by rw [← hb1 target ht]; exact h1, by rw [← hb2 target ht]; exact h2⟩⟩
    fieldRanges₁ := kissat_fieldRanges_ok ρ₁ m₁
    fieldRanges₂ := kissat_fieldRanges_ok ρ₂ m₂ }

private theorem load_vm_base_drop {workPtr : BitVec 64} {wP : List UInt8} {wlen : Nat}
    (hwP_l : wP.length = wlen) (hw_lt64 : wlen < 2 ^ 64)
    (hka_vm : vibesatWasmMemOff wlen ≤ vibesatVmBaseOff wlen)
    (hvm_le : vibesatVmBaseOff wlen ≤ wlen)
    (hvm_p : (wP.drop (vibesatVmBaseOff wlen)).take 24 =
      Int.toBytes 8 (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)).toInt ++
      Int.toBytes 8 (vibesatWasmBytes wlen) ++ Int.toBytes 8 (vibesatWasmBytes wlen)) :
    loadVal ((wP.drop (vibesatWasmMemOff wlen)).At
        (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)))
      i64 (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) + 0#64) =
      some (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) := by
  let ka := vibesatWasmMemOff wlen; let offV := vibesatVmBaseOff wlen
  let wD := wP.drop ka; let w1 := wD.take (offV - ka)
  let wVm0 := (wD.drop (offV - ka)).take 8; let wRest := wD.drop (offV - ka + 8)
  have hw1_l : w1.length = offV - ka := by
    dsimp only [w1, wD]
    rw [List.length_take, List.length_drop, hwP_l, Nat.min_eq_left (Nat.sub_le_sub_right hvm_le ka)]
  have hvm0_eq : wVm0 = Int.toBytes 8 (workPtr + BitVec.ofNat 64 ka).toInt := by
    have h8 : wVm0 = ((wP.drop offV).take 24).take 8 := by
      dsimp only [wVm0, wD]
      rw [List.drop_drop, Nat.add_sub_of_le hka_vm]
      symm; rw [List.take_take, Nat.min_eq_left (by decide)]
    rw [h8, hvm_p, List.append_assoc, List.take_left' (by rw [Int.toBytes_length])]
  have hvm0_l : wVm0.length = 8 := by rw [hvm0_eq, Int.toBytes_length]
  have hwD_app : w1 ++ wVm0 ++ wRest = wD := by
    have hdd : wRest = (wD.drop (offV - ka)).drop 8 := by
      simp only [wRest, wD, List.drop_drop, Nat.add_assoc]
    rw [hdd, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hwD_le64 : wD.length ≤ 2 ^ 64 := Nat.le_of_lt
    (Nat.lt_of_le_of_lt (by rw [List.length_drop, hwP_l]; exact Nat.sub_le _ _) hw_lt64)
  have hwD_len : w1.length + (wVm0.length + wRest.length) = wD.length := by
    rw [← hwD_app, List.length_append, List.length_append, Nat.add_assoc]
  have h0 := bytes_append_sep_bnd (b1 := workPtr + BitVec.ofNat 64 ka) hw1_l
    (by rw [List.length_append, hwD_len]; exact hwD_le64) (xs := w1) (ys := wVm0 ++ wRest)
  have h1 := bytes_append_sep_bnd (b1 := workPtr + BitVec.ofNat 64 offV) hvm0_l
    (Nat.le_trans (Nat.le_add_left _ w1.length) (hwD_len ▸ hwD_le64)) (xs := wVm0) (ys := wRest)
  rw [← List.append_assoc, hwD_app, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
    Nat.add_sub_of_le hka_vm] at h0
  rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at h1
  have hEq : bytes (workPtr + BitVec.ofNat 64 offV) wVm0 =
      cell64 (workPtr + BitVec.ofNat 64 offV) (workPtr + BitVec.ofNat 64 ka) := by
    rw [hvm0_eq]; rfl
  rw [h1, hEq] at h0
  have hsep_wD : (bytes (workPtr + BitVec.ofNat 64 ka) w1 ⋆
      (cell64 (workPtr + BitVec.ofNat 64 offV) (workPtr + BitVec.ofNat 64 ka) ⋆
        bytes (workPtr + BitVec.ofNat 64 (offV + 8)) wRest))
      (wD.At (workPtr + BitVec.ofNat 64 ka)) := by rw [← h0]; rfl
  rw [BitVec.add_zero]
  exact loadVal_cell64 (R := bytes (workPtr + BitVec.ofNat 64 ka) w1 ⋆
    bytes (workPtr + BitVec.ofNat 64 (offV + 8)) wRest) (sep_left_comm ▸ hsep_wD)

private theorem memRel_vibesat_34 {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {cnfBytes wPost₁ wPost₂ : List UInt8} {ka : Nat}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wPost₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wPost₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wPost₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wPost₂.length)
    (hw_len : wPost₁.length = wPost₂.length) (h1m : 1048576 ≤ wPost₁.length)
    (hka : ka = vibesatWasmMemOff wPost₁.length) (hsh : VibesatCarveShape true wPost₁.length)
    (hscal : vibesatScalarBytesEq wPost₁ wPost₂)
    (hvm1 : (wPost₁.drop (vibesatVmBaseOff wPost₁.length)).take 24 =
      Int.toBytes 8 (workPtr₁ + BitVec.ofNat 64 ka).toInt ++
      Int.toBytes 8 (vibesatWasmBytes wPost₁.length) ++
      Int.toBytes 8 (vibesatWasmBytes wPost₁.length))
    (hvm2 : (wPost₂.drop (vibesatVmBaseOff wPost₂.length)).take 24 =
      Int.toBytes 8 (workPtr₂ + BitVec.ofNat 64 ka).toInt ++
      Int.toBytes 8 (vibesatWasmBytes wPost₂.length) ++
      Int.toBytes 8 (vibesatWasmBytes wPost₂.length))
    (hm34_1 : ∀ a ∈ (wPost₁.drop ka).At (workPtr₁ + BitVec.ofNat 64 ka),
      inDom012B (vibesatPlacementOfBuffers true inPtr₁ workPtr₁ cnfBytes.length wPost₁.length) a =
        false)
    (hm34_2 : ∀ a ∈ (wPost₂.drop ka).At (workPtr₂ + BitVec.ofNat 64 ka),
      inDom012B (vibesatPlacementOfBuffers true inPtr₂ workPtr₂ cnfBytes.length wPost₁.length) a =
        false) :
    MemRel vibesatRelocCfg
      (vibesatPlacementOfBuffers true inPtr₁ workPtr₁ cnfBytes.length wPost₁.length)
      (vibesatPlacementOfBuffers true inPtr₂ workPtr₂ cnfBytes.length wPost₁.length)
      ((wPost₁.drop ka).At (workPtr₁ + BitVec.ofNat 64 ka))
      ((wPost₂.drop ka).At (workPtr₂ + BitVec.ofNat 64 ka)) := by
  subst hka
  let ka := vibesatWasmMemOff wPost₁.length; let offV := vibesatVmBaseOff wPost₁.length
  let ρ₁ := vibesatPlacementOfBuffers true inPtr₁ workPtr₁ cnfBytes.length wPost₁.length
  let ρ₂ := vibesatPlacementOfBuffers true inPtr₂ workPtr₂ cnfBytes.length wPost₁.length
  have hsh₂ : VibesatCarveShape true wPost₂.length := hw_len ▸ hsh
  have hs := hsh.2 rfl; have hvm := vibesatVmBaseOff_bounds h1m
  have hvm_le : offV ≤ wPost₁.length := Nat.le_trans (Nat.le_add_right _ 32) hvm.2.2.1
  have hka_le : ka ≤ wPost₁.length := Nat.le_trans hs.2.2 hvm_le
  have hw_lt64 : wPost₁.length < 2 ^ 64 := lt_of_add_lt_right hbuf₁.work_fit
  have hV₁ := vibesatPlacementOfBuffers_valid hbuf₁ hdj₁ hsh
  have hV₂ : ValidPlacement vibesatRelocCfg ρ₂ := by
    simpa only [ρ₂, ← hw_len] using vibesatPlacementOfBuffers_valid hbuf₂ hdj₂ hsh₂
  have hsz := vibesatPlacementOfBuffers_sameSize true inPtr₁ workPtr₁ inPtr₂ workPtr₂
    cnfBytes.length wPost₁.length
  let m34_1 := (wPost₁.drop ka).At (workPtr₁ + BitVec.ofNat 64 ka)
  let m34_2 := (wPost₂.drop ka).At (workPtr₂ + BitVec.ofNat 64 ka)
  have hloc : ∀ {workPtr : BitVec 64} {w : List UInt8} (hwl : w.length = wPost₁.length)
      (i : Nat) (hi : i < wPost₁.length - ka),
      ((w.drop ka).At (workPtr + BitVec.ofNat 64 ka)).get?
          (workPtr + BitVec.ofNat 64 (ka + i)) = w[ka + i]? := by
    intro workPtr w hwl i hi
    have hdl : (w.drop ka).length = wPost₁.length - ka := by rw [List.length_drop, hwl]
    have hdl_le : (w.drop ka).length ≤ 2 ^ 64 :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (hdl ▸ Nat.sub_le _ _) hw_lt64)
    rw [← LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr ka i,
      get?_At_idx (w.drop ka) _ i (Nat.lt_of_lt_of_le hi (hdl ▸ hdl_le)) hdl_le, List.getElem?_drop]
  have hn012 : ∀ r0 < 3, ∀ o < ρ₁.size r0,
      m34_1.get? (ρ₁.base r0 + BitVec.ofNat 64 o) = none ∧
      m34_2.get? (ρ₂.base r0 + BitVec.ofNat 64 o) = none := by
    have hn : ∀ {ρ : Placement} {m34 : Mem 64} (hV : ValidPlacement vibesatRelocCfg ρ)
        (hm34 : ∀ a ∈ m34, inDom012B ρ a = false) r0 (hr0 : r0 < 3) o (ho : o < ρ.size r0),
        m34.get? (ρ.base r0 + BitVec.ofNat 64 o) = none := fun hV hm34 r0 hr0 o ho => by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none]
      intro hm; have := (inDom012B_iff hV _).mpr ⟨r0, hr0, o, ho, rfl⟩
      rw [hm34 _ hm] at this; cases this
    intro r0 hr0 o ho
    exact ⟨hn hV₁ hm34_1 r0 hr0 o ho,
      hn hV₂ hm34_2 r0 hr0 o ((hsz r0 (Nat.lt_trans hr0 (by decide : 3 < 5))) ▸ ho)⟩
  have hget34 : ∀ r (hr : r = 3 ∨ r = 4) o (ho : o < ρ₁.size r),
      ∃ idx, idx < wPost₁.length ∧ (r = 3 → idx < offV ∧ ka ≤ idx) ∧
        (r = 4 → idx = offV + o) ∧
        m34_1.get? (ρ₁.base r + BitVec.ofNat 64 o) = wPost₁[idx]? ∧
        m34_2.get? (ρ₂.base r + BitVec.ofNat 64 o) = wPost₂[idx]? := by
    intro r hr o ho
    rcases hr with rfl | rfl
    · have ho_d : o < wPost₁.length - ka := Nat.lt_of_lt_of_le ho (Nat.sub_le_sub_right hvm_le ka)
      have hkao_vm : ka + o < offV := add_sub_lt_of_lt hs.2.2 ho
      refine ⟨ka + o, Nat.lt_of_lt_of_le hkao_vm hvm_le, fun _ => ⟨hkao_vm, Nat.le_add_right ka o⟩,
        fun h => absurd h (by decide), ?_, ?_⟩
      · change m34_1.get? (workPtr₁ + BitVec.ofNat 64 ka + BitVec.ofNat 64 o) = _
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, hloc rfl o ho_d]
      · change m34_2.get? (workPtr₂ + BitVec.ofNat 64 ka + BitVec.ofNat 64 o) = _
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, hloc hw_len.symm o ho_d]
    · have hsub_o : offV - ka + o < wPost₁.length - ka := sub_add_lt_sub hs.2.2 hvm_le ho
      have hka_eq : ka + (offV - ka + o) = offV + o := by
        rw [← Nat.add_assoc, Nat.add_sub_of_le hs.2.2]
      refine ⟨offV + o, add_sub_lt_of_lt hvm_le ho, fun h => absurd h (by decide), fun _ => rfl,
        ?_, ?_⟩
      · change m34_1.get? (workPtr₁ + BitVec.ofNat 64 offV + BitVec.ofNat 64 o) = _
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, ← hka_eq, hloc rfl _ hsub_o, hka_eq]
      · change m34_2.get? (workPtr₂ + BitVec.ofNat 64 offV + BitVec.ofNat 64 o) = _
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, ← hka_eq, hloc hw_len.symm _ hsub_o, hka_eq]
  have hdom : ∀ {workPtr : BitVec 64} {w : List UInt8} (hwl : w.length = wPost₁.length)
      (p : BitVec 64), (((w.drop ka).At (workPtr + BitVec.ofNat 64 ka)).get? p).isSome = true →
      ∃ r < vibesatRelocCfg.numRegions, ∃ o < ρ₁.size r,
        p = workPtr + BitVec.ofNat 64 (if r = 3 then ka else offV) + BitVec.ofNat 64 o ∧
        (r = 3 ∨ r = 4) := by
    intro workPtr w hwl p hp
    rw [Std.ExtHashMap.get?_eq_getElem?, Option.isSome_iff_exists] at hp
    rcases hp with ⟨v, hv⟩
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff (w.drop ka) (workPtr + BitVec.ofNat 64 ka) p).mp
      (by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hv]; rfl)
    rw [List.length_drop, hwl] at hi
    by_cases hlt : i < offV - ka
    · exact ⟨3, by decide, i, hlt, rfl, .inl rfl⟩
    · have hoffV_le : offV ≤ ka + i := by
        dsimp only [offV]; rw [← Nat.add_sub_of_le hs.2.2]
        exact Nat.add_le_add_left (Nat.le_of_not_lt hlt) ka
      refine ⟨4, by decide, ka + i - offV,
        Nat.sub_lt_sub_right hoffV_le (add_sub_lt_of_lt hka_le hi), ?_, .inr rfl⟩
      simp only [show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
        Nat.add_sub_of_le hoffV_le]
  refine
    { dom₁ := fun p hp => by
        obtain ⟨r, hr, o, ho, heq, hr34⟩ := hdom rfl p hp
        exact ⟨r, hr, o, ho, hr34.elim (fun h => h ▸ heq) (fun h => h ▸ heq)⟩
      dom₂ := fun p hp => by
        obtain ⟨r, hr, o, ho, heq, hr34⟩ := hdom hw_len.symm p hp
        exact ⟨r, hr, o, (hsz r hr) ▸ ho, hr34.elim (fun h => h ▸ heq) (fun h => h ▸ heq)⟩
      mappedEq := fun r hr o ho => by
        by_cases hr3 : r < 3
        · obtain ⟨h1, h2⟩ := hn012 r hr3 o ho; rw [h1, h2]
        · obtain ⟨idx, hlt, _, _, h1, h2⟩ := hget34 r (r34_eq hr hr3) o ho
          rw [h1, h2, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (hw_len ▸ hlt)]
          exact Iff.rfl
      scalarBytes := fun r hr o ho hsc => by
        by_cases hr3 : r < 3
        · obtain ⟨h1, h2⟩ := hn012 r hr3 o ho; rw [h1, h2]
        · rcases r34_eq hr hr3 with rfl | rfl
          · obtain ⟨idx, hlt, h3, _, h1, h2⟩ := hget34 3 (.inl rfl) o ho
            obtain ⟨hlt_v, hka_i⟩ := h3 rfl
            rw [h1, h2]; apply hscal.2 idx hlt
            unfold isVibesatScalarOff
            rw [isKissatScalarOff_of_ge (Nat.le_trans hs.2.1 hka_i),
              Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff]
            exact .inl (.inr (decide_eq_false (Nat.not_le_of_gt hlt_v)))
          · have hge8 : 8 ≤ o := vmCtx_scalarByte_ge8 hsc
            obtain ⟨idx, hlt, _, h4, h1, h2⟩ := hget34 4 (.inr rfl) o ho
            rw [h4 rfl] at hlt h1 h2
            rw [h1, h2]; apply hscal.2 (offV + o) hlt
            unfold isVibesatScalarOff
            rw [isKissatScalarOff_of_ge (Nat.le_trans hvm.1 (Nat.le_add_right offV o)),
              Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff]
            exact .inr (decide_eq_false (Nat.not_lt_of_ge (Nat.add_le_add_left hge8 offV)))
      ptrSlots := fun r hr sd hsd q hq v1 v2 hl1 hl2 => by
        rcases vibesat_struct_r14 hr hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hsz1 : fullM6HdrDesc.size ≤ 3456 := Nat.le_refl _
          obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl1
          obtain ⟨hlen_bs, hget_bs⟩ := loadBytes_eq_some_iff.mp hbs
          have hc0 := hget_bs 0 (by decide)
          have hq_lt : 8 * q < 3456 := Nat.lt_of_lt_of_le
            (Nat.lt_add_of_pos_right (by decide : 0 < 8))
            (Nat.le_trans (StructDesc.slotKind_ne_scal_bounds hq) hsz1)
          have hn0 := (hn012 1 (by decide) (8 * q) hq_lt).1
          rw [BitVec.add_zero, hn0, List.getElem?_eq_getElem (by rw [hlen_bs]; decide)] at hc0
          cases hc0
        · have hq0 : q = 0 := vmCtx_slotKind_eq0 hq; subst hq0
          rw [show vmCtxDesc.slotKind 0 = .ptr 3 true by decide]
          change loadVal ((wPost₁.drop ka).At (workPtr₁ + BitVec.ofNat 64 ka)) i64
            (workPtr₁ + BitVec.ofNat 64 offV + 0#64) = some v1 at hl1
          change loadVal ((wPost₂.drop ka).At (workPtr₂ + BitVec.ofNat 64 ka)) i64
            (workPtr₂ + BitVec.ofNat 64 offV + 0#64) = some v2 at hl2
          rw [load_vm_base_drop rfl hw_lt64 hs.2.2 hvm_le hvm1, Option.some.injEq] at hl1
          rw [load_vm_base_drop hw_len.symm hw_lt64 hs.2.2 hvm_le
              (by simpa only [← hw_len] using hvm2), Option.some.injEq] at hl2
          subst hl1; subst hl2
          exact ⟨by decide, by decide, 0, Nat.le_refl _, Nat.zero_le _,
            (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
      fieldRanges₁ := vibesat_fieldRanges_ok ρ₁ m34_1
      fieldRanges₂ := vibesat_fieldRanges_ok ρ₂ m34_2 }

public theorem memRel_vibesat_true_of_post
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {cnfBytes wPost₁ wPost₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wPost₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wPost₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wPost₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wPost₂.length)
    (hw_len : wPost₁.length = wPost₂.length) (h1m : 1048576 ≤ wPost₁.length)
    (hsh : VibesatCarveShape true wPost₁.length)
    (hscal : vibesatScalarBytesEq wPost₁ wPost₂)
    (hvm1 : (wPost₁.drop (vibesatVmBaseOff wPost₁.length)).take 24 =
      Int.toBytes 8 (workPtr₁ + BitVec.ofNat 64 (vibesatWasmMemOff wPost₁.length)).toInt ++
      Int.toBytes 8 (vibesatWasmBytes wPost₁.length) ++
      Int.toBytes 8 (vibesatWasmBytes wPost₁.length))
    (hvm2 : (wPost₂.drop (vibesatVmBaseOff wPost₂.length)).take 24 =
      Int.toBytes 8 (workPtr₂ + BitVec.ofNat 64 (vibesatWasmMemOff wPost₂.length)).toInt ++
      Int.toBytes 8 (vibesatWasmBytes wPost₂.length) ++
      Int.toBytes 8 (vibesatWasmBytes wPost₂.length)) :
    let ka := vibesatWasmMemOff wPost₁.length
    let ρ₁ := vibesatPlacementOfBuffers true inPtr₁ workPtr₁ cnfBytes.length wPost₁.length
    let ρ₂ := vibesatPlacementOfBuffers true inPtr₂ workPtr₂ cnfBytes.length wPost₂.length
    let wCanon₁ := canonWorkInit (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length ka)
      (wPost₁.take ka) ++ wPost₁.drop ka
    let wCanon₂ := canonWorkInit (placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length ka)
      (wPost₂.take ka) ++ wPost₂.drop ka
    MemRel vibesatRelocCfg ρ₁ ρ₂
      ((cnfBytes.At inPtr₁).union (wCanon₁.At workPtr₁))
      ((cnfBytes.At inPtr₂).union (wCanon₂.At workPtr₂)) := by
  intro ka ρ₁ ρ₂ wCanon₁ wCanon₂
  have hsh₂ : VibesatCarveShape true wPost₂.length := hw_len ▸ hsh
  have hs := hsh.2 rfl
  have hka_le₁ : ka ≤ wPost₁.length :=
    Nat.le_trans hs.2.2 (Nat.le_trans (Nat.le_add_right _ 32) (vibesatVmBaseOff_bounds h1m).2.2.1)
  have hka_le₂ : ka ≤ wPost₂.length := hw_len ▸ hka_le₁
  have hV₁ := vibesatPlacementOfBuffers_valid hbuf₁ hdj₁ hsh
  have hV₂ := vibesatPlacementOfBuffers_valid hbuf₂ hdj₂ hsh₂
  have hsz := vibesatPlacementOfBuffers_sameSize true inPtr₁ workPtr₁ inPtr₂ workPtr₂
    cnfBytes.length wPost₁.length
  have hsz_eq : ρ₂ = vibesatPlacementOfBuffers true inPtr₂ workPtr₂ cnfBytes.length wPost₁.length :=
    by dsimp only [ρ₂]; rw [hw_len]
  have mk_ka : ∀ {inPtr workPtr : BitVec 64} {wlen : Nat},
      DetBuffersFit inPtr workPtr cnfBytes.length wlen →
      DisjointBytes inPtr cnfBytes.length workPtr wlen → ka ≤ wlen →
      DetBuffersFit inPtr workPtr cnfBytes.length ka ∧
      DisjointBytes inPtr cnfBytes.length workPtr ka := by
    intro inPtr workPtr wlen hb hd hle
    refine ⟨⟨hb.inNe0, hb.workNe0, hb.workAlign64, hb.inHeadroom,
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hle _) _) hb.workHeadroom,
      add_lt_of_le hb.tot56 hle⟩, ?_⟩
    rcases hd with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (Nat.eq_zero_of_le_zero (h ▸ hle)))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (Nat.le_trans (Nat.add_le_add_left hle _) h)))
  obtain ⟨hbuf_ka₁, hdj_ka₁⟩ := mk_ka hbuf₁ hdj₁ hka_le₁
  obtain ⟨hbuf_ka₂, hdj_ka₂⟩ := mk_ka hbuf₂ hdj₂ hka_le₂
  have hwk₁ : ka = (wPost₁.take ka).length := (List.length_take_of_le hka_le₁).symm
  have hwk₂ : ka = (wPost₂.take ka).length := (List.length_take_of_le hka_le₂).symm
  have hrel0 := memRel_canonWorkInit (hwk₁ ▸ hbuf_ka₁) (hwk₂ ▸ hbuf_ka₂)
    (hwk₁ ▸ hdj_ka₁) (hwk₂ ▸ hdj_ka₂) (hwk₁.symm.trans hwk₂) (hwk₁ ▸ hs.2.1)
    (kissatScalarBytesEq_take_of_vibesat h1m (Nat.le_refl _) hscal)
  rw [← hwk₁, ← hwk₂] at hrel0
  let c₁ := canonWorkInit (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length ka) (wPost₁.take ka)
  let c₂ := canonWorkInit (placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length ka) (wPost₂.take ka)
  have hrel0' := memRel_kissat_lift_012
    (ρ₁ := ρ₁) (ρ₂ := vibesatPlacementOfBuffers true inPtr₂ workPtr₂ cnfBytes.length wPost₁.length)
    (p₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length ka)
    (p₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length ka)
    (eq_of_lt3 rfl rfl rfl) (eq_of_lt3 rfl rfl rfl)
    (eq_of_lt3 rfl rfl rfl) (eq_of_lt3 rfl rfl rfl) hrel0
  have hc1_len : c₁.length = ka := by rw [canonWorkInit_length, ← hwk₁]
  have hc2_len : c₂.length = ka := by rw [canonWorkInit_length, ← hwk₂]
  obtain ⟨hu₁, _, hm34_1⟩ := filter_inDom012B_union_canon_drop hbuf₁ hdj₁ h1m rfl hc1_len hsh
  obtain ⟨hu₂, _, hm34_2⟩ := filter_inDom012B_union_canon_drop hbuf₂ hdj₂
    (hw_len ▸ h1m) (by rw [← hw_len]) hc2_len hsh₂
  have hm34_rel := memRel_vibesat_34 hbuf₁ hdj₁ hbuf₂ hdj₂ hw_len h1m rfl hsh hscal hvm1
    (by simpa only [← hw_len] using hvm2) hm34_1 (by simpa only [← hw_len] using hm34_2)
  have hret := memRel_vibesat_unproject ⟨hV₁, hsz_eq ▸ hV₂, hsz⟩ hm34_rel hrel0'
  have hflt : ∀ {ρ : Placement} {m34 : Mem 64}, (∀ a ∈ m34, inDom012B ρ a = false) →
      (m34.filter fun p _ => !inDom012B ρ p) = m34 := by
    intro ρ m34 hm34
    apply Std.ExtHashMap.ext_getElem?; intro a
    simp only [Std.ExtHashMap.getElem?_filter, Std.ExtHashMap.getKey_eq]
    cases hc : m34[a]? with
    | none => rfl
    | some _ =>
      rw [hm34 a (by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hc]; rfl)]; rfl
  dsimp only at hret
  rw [hflt hm34_1, hflt (by simpa only [← hw_len] using hm34_2)] at hret
  dsimp only [c₁, c₂] at hu₁ hu₂
  rw [← hu₁, ← hu₂] at hret
  rw [hsz_eq]; exact hret

end LeanQbe.T.Examples.Vibesat.DetReloc
