/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryStep
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes

/-!
# Vibesat 5-Region `MemRel` Lifts (`Vibesat.DetReloc.BoundaryMem`)

Lifts 3-region Kissat `MemRel kissatRelocCfg` into 5-region `MemRel vibesatRelocCfg` for both
`carve = false` (`memRel_vibesat_false_of_kissat`) and `carve = true`
(`memRel_vibesat_true_of_post`).
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.DetReloc

/-! ## 1. 5-Region `MemRel` Lifts for Carve = false and Carve = true -/

private theorem union_empty_right' (m : Mem 64) : m.union ∅ = m := by
  apply Std.ExtHashMap.ext_getElem?; intro a; simp [union_eq, getElem?_union]

private theorem memRel_empty (ρ₁ ρ₂ : Placement) : MemRel vibesatRelocCfg ρ₁ ρ₂ ∅ ∅ :=
  have hfrAbs : ∀ r (hr : r < 5) sd (hsd : vibesatRelocCfg.struct? r = some sd) fr,
      fr ∈ sd.fieldRanges → False := fun r hr sd hsd fr hfr => by
    match r with
    | 0 | 2 | 3 => cases hsd
    | 1 => rw [show vibesatRelocCfg.struct? 1 = some fullM6HdrDesc from rfl,
        Option.some.injEq] at hsd; subst hsd; cases hfr
    | 4 => rw [show vibesatRelocCfg.struct? 4 = some vmCtxDesc from rfl,
        Option.some.injEq] at hsd; subst hsd; cases hfr
    | n + 5 => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 5 n))
  { dom₁ := fun _ hp => by simp at hp
    dom₂ := fun _ hp => by simp at hp
    mappedEq := fun _ _ _ _ => by simp
    scalarBytes := fun _ _ _ _ _ => by
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
    ptrSlots := fun _ _ _ _ _ _ _ _ hl1 _ => by
      obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl1
      exact absurd (Mem.mem_of_loadBytes hbs (i := 0) (by decide)) (by simp)
    fieldRanges₁ := fun r hr sd hsd fr hfr => absurd hfr (hfrAbs r hr sd hsd fr)
    fieldRanges₂ := fun r hr sd hsd fr hfr => absurd hfr (hfrAbs r hr sd hsd fr) }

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
    rw [Std.ExtHashMap.getElem?_filter]; simp
  have hmem := memRel_vibesat_unproject ⟨hV₁, hV₂, hsz⟩ (memRel_empty _ _) hrel
  dsimp only at hmem
  rwa [hflt, hflt, union_empty_right', union_empty_right'] at hmem

private theorem kissatScalarBytesEq_take_of_vibesat {w₁ w₂ : List UInt8} {ka : Nat}
    (h1m : 1048576 ≤ w₁.length) (hle : ka ≤ vibesatWasmMemOff w₁.length)
    (hvw : vibesatScalarBytesEq w₁ w₂) :
    kissatScalarBytesEq (w₁.take ka) (w₂.take ka) := by
  have hw_eq := hvw.1
  have hvm := vibesatVmBaseOff_bounds h1m
  have hg := vibesatCarveGeom_of_ge h1m
  have hwb := vibesatWasmBytes_bounds w₁.length
  refine ⟨by simp [List.length_take, hw_eq], fun off hoff hsc => ?_⟩
  rw [List.length_take] at hoff
  have hoff_ka : off < ka := Nat.lt_of_lt_of_le hoff (Nat.min_le_left _ _)
  have hoff_w : off < w₁.length := Nat.lt_of_lt_of_le hoff (Nat.min_le_right _ _)
  rw [List.getElem?_take_of_lt hoff_ka, List.getElem?_take_of_lt hoff_ka]
  have hle_b : vibesatWasmMemOff w₁.length ≤ vibesatVmBaseOff w₁.length := by
    have := hg.2.2; omega
  have hlt_vm : off < vibesatVmBaseOff w₁.length :=
    Nat.lt_of_lt_of_le hoff_ka (Nat.le_trans hle hle_b)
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
  have hvm := vibesatVmBaseOff_bounds hs.1
  have hw_len : (wPre ++ wInit.drop ka).length = wInit.length := by
    rw [List.length_append, hwpre, List.length_drop]; omega
  have hka_le : ka ≤ wInit.length := by rw [hka]; omega
  have hw_sep : bytes workPtr (wPre ++ wInit.drop ka) =
      (bytes workPtr wPre ⋆ bytes (workPtr + BitVec.ofNat 64 ka) (wInit.drop ka)) :=
    bytes_append_sep_bnd hwpre (by rw [hwpre, List.length_drop]; have := hbuf.work_fit; omega)
  have hdj_cw : (cnfBytes.At inPtr).inter ((wPre ++ wInit.drop ka).At workPtr) = ∅ :=
    bytes_At_inter_empty hbuf.in_fit (hw_len ▸ hbuf.work_fit) (hw_len ▸ hdj)
  have hm_w : (bytes inPtr cnfBytes ⋆ (bytes workPtr wPre ⋆
      bytes (workPtr + BitVec.ofNat 64 ka) (wInit.drop ka)))
      ((cnfBytes.At inPtr).union ((wPre ++ wInit.drop ka).At workPtr)) := by
    rw [← hw_sep]; exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  have hm_re : ((bytes inPtr cnfBytes ⋆ bytes workPtr wPre) ⋆
      bytes (workPtr + BitVec.ofNat 64 ka) (wInit.drop ka))
      ((cnfBytes.At inPtr).union ((wPre ++ wInit.drop ka).At workPtr)) := sep_cast hm_w (by ac_rfl)
  rcases sep_iff.mp hm_re with ⟨ma, _, hu, _, hma, rfl⟩
  rcases sep_iff.mp hma with ⟨_, _, hu_a, _, rfl, rfl⟩
  have hu_eq : (cnfBytes.At inPtr).union ((wPre ++ wInit.drop ka).At workPtr) = rf.union m34 := by
    rw [← hu_a] at hu; exact hu.symm
  refine ⟨hu_eq, fun a ha => ?_, fun a ha => ?_⟩
  · apply (inDom012B_iff hV a).mpr
    dsimp only [rf] at ha
    rw [union_eq, Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.getElem?_union] at ha
    cases hc : (cnfBytes.At inPtr)[a]? with
    | some _ =>
      have ha_c : a ∈ cnfBytes.At inPtr := by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hc]; rfl
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff cnfBytes inPtr a).mp ha_c
      exact ⟨0, by decide, i, hi, rfl⟩
    | none =>
      rw [hc, Option.or_none] at ha
      have ha_w : a ∈ wPre.At workPtr := by rwa [Std.ExtHashMap.mem_iff_isSome_getElem?]
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff wPre workPtr a).mp ha_w
      by_cases hi1 : i < 3456
      · exact ⟨1, by decide, i, by dsimp [ρ, vibesatPlacementOfBuffers]; omega, rfl⟩
      · refine ⟨2, by decide, i - 3456, ?_, ?_⟩
        · have hs2 : ρ.size 2 = ka - 3456 := by
            change vibesatWasmMemOff wInit.length - 3456 = ka - 3456; rw [← hka]
          rw [hs2]; omega
        · change _ = (workPtr + 3456#64) + BitVec.ofNat 64 (i - 3456)
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (i - 3456) = i by omega]
  · rw [mem_At_iff, List.length_drop] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hka_nat : (workPtr + BitVec.ofNat 64 ka).toNat = workPtr.toNat + ka := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega),
        Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
    have hb0 : ρ.base 0 = inPtr := rfl
    have hb1 : ρ.base 1 = workPtr := rfl
    have hb2 : ρ.base 2 = workPtr + 3456#64 := rfl
    have hs0 : ρ.size 0 = cnfBytes.length := rfl
    have hs1 : ρ.size 1 = 3456 := rfl
    have hs2 : ρ.size 2 = vibesatWasmMemOff wInit.length - 3456 := rfl
    by_cases hc : inDom012B ρ (workPtr + BitVec.ofNat 64 ka + BitVec.ofNat 64 i) = true
    · obtain ⟨r, hr, o, ho, heq⟩ := (inDom012B_iff hV _).mp hc
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hka_nat,
        Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega),
        Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)] at hnat
      have hrb : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
      rcases hrb with rfl | rfl | rfl
      · rw [hb0] at hnat; rw [hs0] at ho
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.in_fit; omega),
          Nat.mod_eq_of_lt (by have := hbuf.in_fit; omega)] at hnat
        rcases hdj with h | h | h | h <;> omega
      · rw [hb1] at hnat; rw [hs1] at ho
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)] at hnat
        omega
      · rw [hb2] at hnat; rw [hs2] at ho
        have hb2_n : (workPtr + 3456#64).toNat = workPtr.toNat + 3456 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 3456 < 2 ^ 64),
            Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb2_n,
          Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega),
          Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)] at hnat
        omega
    · exact Bool.eq_false_iff.mpr hc

private theorem fullM6HdrDesc_target_lt3 {r q target : Nat} {sd : StructDesc}
    (hr : r < 3) (hsd : kissatRelocCfg.struct? r = some sd)
    (ht : match sd.slotKind q with
      | .ptr rr _ | .ptrSlack rr _ | .optPtr rr _ => rr = target
      | .scal | .codePtr _ _ _ | .optCodePtr _ _ _ => False) : target < 3 := by
  match r with
  | 0 | 2 => cases hsd
  | 1 =>
    have : sd = fullM6HdrDesc := Option.some.inj hsd.symm
    subst this
    have hq_lt : q < 432 := Nat.lt_of_not_le fun hge => by
      have hno : ¬(8 * q + 8 ≤ fullM6HdrDesc.size) := by dsimp [fullM6HdrDesc]; omega
      unfold StructDesc.slotKind at ht; simp [hno] at ht
    have hall : (List.range 432).all (fun i =>
        match fullM6HdrDesc.slotKind i with
        | .ptr rr _ | .optPtr rr _ | .ptrSlack rr _ => decide (rr < 3)
        | .scal | .codePtr _ _ _ | .optCodePtr _ _ _ => true) = true := by t_kernel_rfl
    have hmem := List.all_eq_true.mp hall q (List.mem_range.mpr hq_lt)
    cases hsk : fullM6HdrDesc.slotKind q with
    | scal | codePtr _ _ _ | optCodePtr _ _ _ => rw [hsk] at ht; cases ht
    | ptr rr nn | ptrSlack rr nn | optPtr rr nn =>
      rw [hsk] at ht hmem; subst ht; exact decide_eq_true_eq.mp hmem
  | n + 3 => exact False.elim (by omega)

private theorem fullM6HdrDesc_no_codePtr {r q : Nat} {sd : StructDesc}
    (hr : r < 3) (hsd : kissatRelocCfg.struct? r = some sd) :
    match sd.slotKind q with
    | .codePtr _ _ _ | .optCodePtr _ _ _ => False
    | _ => True := by
  match r with
  | 0 | 2 => cases hsd
  | 1 =>
    have : sd = fullM6HdrDesc := Option.some.inj hsd.symm
    subst this
    by_cases hq_lt : q < 432
    · have hall : (List.range 432).all (fun i =>
          match fullM6HdrDesc.slotKind i with
          | .codePtr _ _ _ | .optCodePtr _ _ _ => false
          | _ => true) = true := by t_kernel_rfl
      have hmem := List.all_eq_true.mp hall q (List.mem_range.mpr hq_lt)
      cases hsk : fullM6HdrDesc.slotKind q with
      | codePtr _ _ _ | optCodePtr _ _ _ => rw [hsk] at hmem; cases hmem
      | _ => trivial
    · have hno : ¬(8 * q + 8 ≤ fullM6HdrDesc.size) := by dsimp [fullM6HdrDesc]; omega
      have hsc : fullM6HdrDesc.slotKind q = .scal := by unfold StructDesc.slotKind; simp [hno]
      rw [hsc]; trivial
  | n + 3 => exact False.elim (by omega)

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
      have ht_fn : ∀ target, (match sd.slotKind q with
          | .ptr rr _ | .ptrSlack rr _ | .optPtr rr _ => rr = target
          | .scal | .codePtr _ _ _ | .optCodePtr _ _ _ => False) →
          target < 3 := fun target h => fullM6HdrDesc_target_lt3 hr hsd h
      cases hk : sd.slotKind q with
      | scal => exact absurd hk hq
      | codePtr _ _ _ | optCodePtr _ _ _ =>
        exact False.elim (by simpa [hk] using fullM6HdrDesc_no_codePtr (q := q) hr hsd)
      | ptr target nn =>
        have ht := ht_fn target (by simp [hk])
        rw [hk] at hv
        cases nn <;>
          (dsimp only [RKind.ofCellKind, ValRel, PtrBndRel] at hv ⊢
           simp only [Placement.delta] at hv ⊢)
        · rw [← hb1 target ht, ← hb2 target ht]; exact ⟨ht, hv.2⟩
        · rcases hv with ⟨_, sl_le, off, hlo, hhi, h1, h2⟩
          exact ⟨ht, sl_le, off, hlo, (hs1 target ht) ▸ hhi,
            by rw [← hb1 target ht]; exact h1, by rw [← hb2 target ht]; exact h2⟩
      | ptrSlack target slack =>
        have ht := ht_fn target (by simp [hk])
        rw [hk] at hv; dsimp only [RKind.ofCellKind, ValRel, PtrBndRel] at hv ⊢
        rcases hv with ⟨_, h21, off, hlo, hhi, h1, h2⟩
        exact ⟨ht, h21, off, hlo, (hs1 target ht) ▸ hhi,
          by rw [← hb1 target ht]; exact h1, by rw [← hb2 target ht]; exact h2⟩
      | optPtr target nn =>
        have ht := ht_fn target (by simp [hk])
        rw [hk] at hv; dsimp only [RKind.ofCellKind, ValRel] at hv ⊢
        refine ⟨ht, ?_⟩
        rcases hv.2 with h0 | ⟨off, hhi, h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨off, (hs1 target ht) ▸ hhi,
            by rw [← hb1 target ht]; exact h1, by rw [← hb2 target ht]; exact h2⟩
    fieldRanges₁ := fun r hr sd hsd fr hfr => by
      have : kissatRelocCfg.struct? r = some sd := hsd
      match r with
      | 0 | 2 => cases this
      | 1 => have : sd = fullM6HdrDesc := Option.some.inj this.symm; subst this; cases hfr
      | n + 3 => exact absurd hr (by change ¬(n + 3 < 3); omega)
    fieldRanges₂ := fun r hr sd hsd fr hfr => by
      have : kissatRelocCfg.struct? r = some sd := hsd
      match r with
      | 0 | 2 => cases this
      | 1 => have : sd = fullM6HdrDesc := Option.some.inj this.symm; subst this; cases hfr
      | n + 3 => exact absurd hr (by change ¬(n + 3 < 3); omega) }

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
  let ka := vibesatWasmMemOff wPost₁.length
  let ρ₁ := vibesatPlacementOfBuffers true inPtr₁ workPtr₁ cnfBytes.length wPost₁.length
  let ρ₂ := vibesatPlacementOfBuffers true inPtr₂ workPtr₂ cnfBytes.length wPost₁.length
  have hsh₂ : VibesatCarveShape true wPost₂.length := hw_len ▸ hsh
  have hs := hsh.2 rfl
  have hvm := vibesatVmBaseOff_bounds hs.1
  have hwb := vibesatWasmBytes_bounds wPost₁.length
  have hV₁ := vibesatPlacementOfBuffers_valid hbuf₁ hdj₁ hsh
  have hV₂ : ValidPlacement vibesatRelocCfg ρ₂ := by
    simpa only [ρ₂, ← hw_len] using vibesatPlacementOfBuffers_valid hbuf₂ hdj₂ hsh₂
  have hsz := vibesatPlacementOfBuffers_sameSize true inPtr₁ workPtr₁ inPtr₂ workPtr₂
    cnfBytes.length wPost₁.length
  let m34_1 := (wPost₁.drop ka).At (workPtr₁ + BitVec.ofNat 64 ka)
  let m34_2 := (wPost₂.drop ka).At (workPtr₂ + BitVec.ofNat 64 ka)
  have mfit : ∀ {workPtr : BitVec 64} {w : List UInt8},
      w.length = wPost₁.length → workPtr.toNat + w.length < 2 ^ 64 →
      (workPtr + BitVec.ofNat 64 ka).toNat + (w.drop ka).length < 2 ^ 64 := by
    intro workPtr w hwl hwfit
    rw [List.length_drop, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hm34_1_fit := mfit rfl hbuf₁.work_fit
  have hm34_2_fit := mfit hw_len.symm hbuf₂.work_fit
  have hloc : ∀ {workPtr : BitVec 64} {w : List UInt8}
      (hwl : w.length = wPost₁.length)
      (hfit : (workPtr + BitVec.ofNat 64 ka).toNat + (w.drop ka).length < 2 ^ 64)
      (i : Nat) (hi : i < wPost₁.length - ka),
      ((w.drop ka).At (workPtr + BitVec.ofNat 64 ka)).get?
          (workPtr + BitVec.ofNat 64 (ka + i)) =
        some ((w.drop ka)[i]'(by rw [List.length_drop, hwl]; exact hi)) := by
    intro workPtr w hwl hfit i hi
    rw [← LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr ka i,
      get?_At_idx (w.drop ka) (workPtr + BitVec.ofNat 64 ka) i
        (by have := hbuf₁.work_fit; omega)
        (by rw [List.length_drop, hwl]; have := hbuf₁.work_fit; omega),
      List.getElem?_eq_getElem (by rw [List.length_drop, hwl]; exact hi)]
  have hn012 : ∀ r0, r0 < 3 → ∀ o, o < ρ₁.size r0 →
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
  have hdom : ∀ {workPtr : BitVec 64} {w : List UInt8} (hwl : w.length = wPost₁.length)
      (p : BitVec 64), (((w.drop ka).At (workPtr + BitVec.ofNat 64 ka)).get? p).isSome = true →
      ∃ r < vibesatRelocCfg.numRegions, ∃ o < ρ₁.size r,
        p = workPtr + BitVec.ofNat 64 (if r = 3 then ka else vibesatVmBaseOff wPost₁.length) +
          BitVec.ofNat 64 o ∧ (r = 3 ∨ r = 4) := by
    intro workPtr w hwl p hp
    rw [Std.ExtHashMap.get?_eq_getElem?, Option.isSome_iff_exists] at hp
    rcases hp with ⟨v, hv⟩
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff (w.drop ka) (workPtr + BitVec.ofNat 64 ka) p).mp
      (by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hv]; rfl)
    rw [List.length_drop, hwl] at hi
    by_cases hlt : i < vibesatVmBaseOff wPost₁.length - ka
    · exact ⟨3, by decide, i, hlt, rfl, .inl rfl⟩
    · refine ⟨4, by decide, ka + i - vibesatVmBaseOff wPost₁.length,
        by show _ < wPost₁.length - vibesatVmBaseOff wPost₁.length; omega, ?_, .inr rfl⟩
      simp only [show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc]
      congr 1; exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)
  have hfr_abs : ∀ r (hr : r < 5) sd (hsd : vibesatRelocCfg.struct? r = some sd) fr,
      fr ∈ sd.fieldRanges → False := fun r hr sd hsd fr hfr => by
    match r with
    | 0 | 2 | 3 => cases hsd
    | 1 => rw [show vibesatRelocCfg.struct? 1 = some fullM6HdrDesc from rfl,
        Option.some.injEq] at hsd; subst hsd; cases hfr
    | 4 => rw [show vibesatRelocCfg.struct? 4 = some vmCtxDesc from rfl,
        Option.some.injEq] at hsd; subst hsd; cases hfr
    | n + 5 => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 5 n))
  refine
    { dom₁ := fun p hp => by
        obtain ⟨r, hr, o, ho, heq, hr34⟩ := hdom rfl p hp
        refine ⟨r, hr, o, ho, ?_⟩
        rcases hr34 with rfl | rfl <;> exact heq
      dom₂ := fun p hp => by
        obtain ⟨r, hr, o, ho, heq, hr34⟩ := hdom hw_len.symm p hp
        refine ⟨r, hr, o, (hsz r hr) ▸ ho, ?_⟩
        rcases hr34 with rfl | rfl <;> exact heq
      mappedEq := fun r hr o ho => by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by
            change r < 5 at hr; omega) with rfl | rfl | rfl | rfl | rfl
        · obtain ⟨h1, h2⟩ := hn012 0 (by decide) o ho; rw [h1, h2]
        · obtain ⟨h1, h2⟩ := hn012 1 (by decide) o ho; rw [h1, h2]
        · obtain ⟨h1, h2⟩ := hn012 2 (by decide) o ho; rw [h1, h2]
        · have ho3 : o < vibesatVmBaseOff wPost₁.length - ka := ho
          change (m34_1.get? (workPtr₁ + BitVec.ofNat 64 ka + BitVec.ofNat 64 o)).isSome = true ↔
            (m34_2.get? (workPtr₂ + BitVec.ofNat 64 ka + BitVec.ofNat 64 o)).isSome = true
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
            hloc rfl hm34_1_fit o (by omega), hloc hw_len.symm hm34_2_fit o (by omega)]
          simp only [Option.isSome_some]
        · have ho4 : o < wPost₁.length - vibesatVmBaseOff wPost₁.length := ho
          change (m34_1.get? (workPtr₁ + BitVec.ofNat 64 (vibesatVmBaseOff wPost₁.length) +
              BitVec.ofNat 64 o)).isSome = true ↔
            (m34_2.get? (workPtr₂ + BitVec.ofNat 64 (vibesatVmBaseOff wPost₁.length) +
              BitVec.ofNat 64 o)).isSome = true
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
            show vibesatVmBaseOff wPost₁.length + o =
              ka + (vibesatVmBaseOff wPost₁.length - ka + o) by omega,
            hloc rfl hm34_1_fit _ (by omega), hloc hw_len.symm hm34_2_fit _ (by omega)]
          simp only [Option.isSome_some]
      scalarBytes := fun r hr o ho hsc => by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by
            change r < 5 at hr; omega) with rfl | rfl | rfl | rfl | rfl
        · obtain ⟨h1, h2⟩ := hn012 0 (by decide) o ho; rw [h1, h2]
        · obtain ⟨h1, h2⟩ := hn012 1 (by decide) o ho; rw [h1, h2]
        · obtain ⟨h1, h2⟩ := hn012 2 (by decide) o ho; rw [h1, h2]
        · have ho3 : o < vibesatVmBaseOff wPost₁.length - ka := ho
          change m34_1.get? (workPtr₁ + BitVec.ofNat 64 ka + BitVec.ofNat 64 o) =
            m34_2.get? (workPtr₂ + BitVec.ofNat 64 ka + BitVec.ofNat 64 o)
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
            hloc rfl hm34_1_fit o (by omega), hloc hw_len.symm hm34_2_fit o (by omega)]
          simp only [Option.some.injEq, List.getElem_drop]
          have hsc_v : isVibesatScalarOff wPost₁.length (ka + o) = true := by
            unfold isVibesatScalarOff
            have hk_o : isKissatScalarOff (ka + o) = true := by
              unfold isKissatScalarOff; simp [show ¬(ka + o < 3456) by omega]
            rw [hk_o, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff,
              Bool.and_eq_false_iff]
            exact .inl (.inr (decide_eq_false (by omega)))
          have hgt := hscal.2 (ka + o) (by omega) hsc_v
          rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
            Option.some.injEq] at hgt
        · have ho4 : o < wPost₁.length - vibesatVmBaseOff wPost₁.length := ho
          have hge8 : 8 ≤ o := by
            unfold RelocCfg.isScalarByte at hsc
            rw [show vibesatRelocCfg.struct? 4 = some vmCtxDesc from rfl] at hsc; dsimp only at hsc
            by_cases hlt24 : o < vmCtxDesc.size
            · simp only [StructDesc.isScalarByte, hlt24, ↓reduceIte,
                StructDesc.isScalarSlot] at hsc
              exact Nat.le_of_not_lt fun hlt8 => by
                have hq0 : o / 8 = 0 := by omega
                have hsk : vmCtxDesc.slotKind 0 = .ptr 3 true := by decide
                rw [hq0, hsk] at hsc; cases hsc
            · have : vmCtxDesc.size = 24 := rfl; omega
          change m34_1.get? (workPtr₁ + BitVec.ofNat 64 (vibesatVmBaseOff wPost₁.length) +
              BitVec.ofNat 64 o) =
            m34_2.get? (workPtr₂ + BitVec.ofNat 64 (vibesatVmBaseOff wPost₁.length) +
              BitVec.ofNat 64 o)
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
            show vibesatVmBaseOff wPost₁.length + o =
              ka + (vibesatVmBaseOff wPost₁.length - ka + o) by omega,
            hloc rfl hm34_1_fit _ (by omega), hloc hw_len.symm hm34_2_fit _ (by omega)]
          simp only [Option.some.injEq, List.getElem_drop,
            show ka + (vibesatVmBaseOff wPost₁.length - ka + o) =
              vibesatVmBaseOff wPost₁.length + o by omega]
          have hsc_v : isVibesatScalarOff wPost₁.length (vibesatVmBaseOff wPost₁.length + o) =
              true := by
            unfold isVibesatScalarOff
            have hk_o : isKissatScalarOff (vibesatVmBaseOff wPost₁.length + o) = true := by
              unfold isKissatScalarOff
              simp [show ¬(vibesatVmBaseOff wPost₁.length + o < 3456) by omega]
            rw [hk_o, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff]
            exact .inr (decide_eq_false (by omega))
          have hgt := hscal.2 (vibesatVmBaseOff wPost₁.length + o) (by omega) hsc_v
          rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
            Option.some.injEq] at hgt
      ptrSlots := fun r hr sd hsd q hq v1 v2 hl1 hl2 => by
        match r with
        | 0 | 2 | 3 => cases hsd
        | 1 =>
          have hsz1 : sd.size ≤ ρ₁.size 1 := hV₁.structSize 1 (by decide) sd hsd
          have hs1_sz : ρ₁.size 1 = 3456 := rfl
          rw [hs1_sz] at hsz1
          obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl1
          obtain ⟨hlen_bs, hget_bs⟩ := loadBytes_eq_some_iff.mp hbs
          have hc0 := hget_bs 0 (by decide)
          have hbd := StructDesc.slotKind_ne_scal_bounds hq
          have hn0 := (hn012 1 (by decide) (8 * q) (by show 8 * q < 3456; omega)).1
          rw [BitVec.add_zero, hn0, List.getElem?_eq_getElem (by rw [hlen_bs]; decide)] at hc0
          cases hc0
        | 4 =>
          have h4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
          rw [h4, Option.some.injEq] at hsd; subst hsd
          have hq0 : q = 0 := if h : q = 0 then h else False.elim (by
            have hbd := StructDesc.slotKind_ne_scal_bounds hq
            have hsz_vm : vmCtxDesc.size = 24 := rfl
            by_cases hlt3 : q < 3
            · rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl <;>
                exact absurd (by decide : vmCtxDesc.slotKind _ = .scal) hq
            · unfold StructDesc.slotKind at hq
              simp [vmCtxDesc, show ¬(8 * q + 8 ≤ 24) by omega] at hq)
          subst hq0
          have hsk0 : vmCtxDesc.slotKind 0 = .ptr 3 true := by decide
          rw [hsk0]
          have hload_base : ∀ (workPtr : BitVec 64) {wP : List UInt8}
              (hwP_l : wP.length = wPost₁.length)
              (hfit_w : workPtr.toNat + wP.length < 2 ^ 64)
              (hvm_p : (wP.drop (vibesatVmBaseOff wPost₁.length)).take 24 =
                Int.toBytes 8 (workPtr + BitVec.ofNat 64 ka).toInt ++
                Int.toBytes 8 (vibesatWasmBytes wPost₁.length) ++
                Int.toBytes 8 (vibesatWasmBytes wPost₁.length)),
              loadVal ((wP.drop ka).At (workPtr + BitVec.ofNat 64 ka)) i64
                (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wPost₁.length) + 0#64) =
                some (workPtr + BitVec.ofNat 64 ka) := by
            intro workPtr wP hwP_l hfit_w hvm_p
            let offV := vibesatVmBaseOff wPost₁.length
            let wD := wP.drop ka
            let w1 := wD.take (offV - ka)
            let wVm0 := (wD.drop (offV - ka)).take 8
            let wRest := wD.drop (offV - ka + 8)
            have hw1_l : w1.length = offV - ka := by
              dsimp only [w1, wD]; rw [List.length_take, List.length_drop]; omega
            have hvm0_eq : wVm0 = Int.toBytes 8 (workPtr + BitVec.ofNat 64 ka).toInt := by
              have h8 : wVm0 = ((wP.drop offV).take 24).take 8 := by
                dsimp only [wVm0, wD]
                rw [List.drop_drop, show ka + (offV - ka) = offV by omega]
                symm; rw [List.take_take, Nat.min_eq_left (by decide)]
              rw [h8, hvm_p, List.append_assoc, List.take_left' (by rw [Int.toBytes_length])]
            have hvm0_l : wVm0.length = 8 := by rw [hvm0_eq, Int.toBytes_length]
            have hwD_app : w1 ++ wVm0 ++ wRest = wD := by
              have hdd : wRest = (wD.drop (offV - ka)).drop 8 := by
                simp only [wRest, wD, List.drop_drop, Nat.add_assoc]
              rw [hdd, List.append_assoc, List.take_append_drop, List.take_append_drop]
            have hwD_fit : (workPtr + BitVec.ofNat 64 ka).toNat + wD.length ≤ 2 ^ 64 := by
              rw [List.length_drop, hwP_l, BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hwD_len : w1.length + (wVm0.length + wRest.length) = wD.length := by
              rw [← hwD_app, List.length_append, List.length_append]; omega
            have h0 := bytes_append_sep_bnd (b1 := workPtr + BitVec.ofNat 64 ka) hw1_l
              (by rw [List.length_append]; omega) (xs := w1) (ys := wVm0 ++ wRest)
            have h1 := bytes_append_sep_bnd (b1 := workPtr + BitVec.ofNat 64 offV) hvm0_l
              (by omega) (xs := wVm0) (ys := wRest)
            rw [← List.append_assoc, hwD_app, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
              show ka + (offV - ka) = offV by omega] at h0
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
              bytes (workPtr + BitVec.ofNat 64 (offV + 8)) wRest) (by framecalc using hsep_wD)
          change loadVal ((wPost₁.drop ka).At (workPtr₁ + BitVec.ofNat 64 ka)) i64
            (workPtr₁ + BitVec.ofNat 64 (vibesatVmBaseOff wPost₁.length) + 0#64) = some v1 at hl1
          change loadVal ((wPost₂.drop ka).At (workPtr₂ + BitVec.ofNat 64 ka)) i64
            (workPtr₂ + BitVec.ofNat 64 (vibesatVmBaseOff wPost₁.length) + 0#64) = some v2 at hl2
          rw [hload_base workPtr₁ rfl hbuf₁.work_fit hvm1, Option.some.injEq] at hl1
          rw [hload_base workPtr₂ hw_len.symm (hw_len ▸ hbuf₂.work_fit)
            (by simpa only [← hw_len] using hvm2), Option.some.injEq] at hl2
          subst hl1; subst hl2
          exact ⟨by decide, by decide, 0, Nat.le_refl _, Nat.zero_le _,
            (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
        | n + 5 => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 5 n))
      fieldRanges₁ := fun r hr sd hsd fr hfr => absurd hfr (hfr_abs r hr sd hsd fr)
      fieldRanges₂ := fun r hr sd hsd fr hfr => absurd hfr (hfr_abs r hr sd hsd fr) }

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
  have hvm := vibesatVmBaseOff_bounds hs.1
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
    have hwf_ka : workPtr.toNat + ka + 2 ^ 40 < 2 ^ 64 := by have := hb.workHeadroom; omega
    have hin_ka : cnfBytes.length + ka < 2 ^ 56 := by have := hb.tot56; omega
    refine ⟨⟨hb.inNe0, hb.workNe0, hb.workAlign64, hb.inHeadroom, hwf_ka, hin_ka⟩, ?_⟩
    rcases hd with h | h | h | h <;> first
      | exact .inl h | exact .inr (.inl (by omega))
      | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr (by omega)))
  obtain ⟨hbuf_ka₁, hdj_ka₁⟩ := mk_ka hbuf₁ hdj₁ (by omega)
  obtain ⟨hbuf_ka₂, hdj_ka₂⟩ := mk_ka hbuf₂ hdj₂ (by omega)
  have hwk₁ : ka = (wPost₁.take ka).length := (List.length_take_of_le (by omega)).symm
  have hwk₂ : ka = (wPost₂.take ka).length := (List.length_take_of_le (by omega)).symm
  have hrel0 := memRel_canonWorkInit (hwk₁ ▸ hbuf_ka₁) (hwk₂ ▸ hbuf_ka₂)
    (hwk₁ ▸ hdj_ka₁) (hwk₂ ▸ hdj_ka₂) (by rw [← hwk₁, ← hwk₂]) (by rw [← hwk₁]; exact hs.2.1)
    (kissatScalarBytesEq_take_of_vibesat h1m (Nat.le_refl _) hscal)
  have hp1 : placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length (wPost₁.take ka).length =
      placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length ka := by
    rw [List.length_take_of_le (by omega)]
  have hp2 : placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length (wPost₂.take ka).length =
      placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length ka := by
    rw [List.length_take_of_le (by omega)]
  rw [hp1, hp2] at hrel0
  change MemRel kissatRelocCfg
    (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length ka)
    (placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length ka)
    ((cnfBytes.At inPtr₁).union ((canonWorkInit (placementOfBuffers inPtr₁ workPtr₁
      cnfBytes.length ka) (wPost₁.take ka)).At workPtr₁))
    ((cnfBytes.At inPtr₂).union ((canonWorkInit (placementOfBuffers inPtr₂ workPtr₂
      cnfBytes.length ka) (wPost₂.take ka)).At workPtr₂)) at hrel0
  have hrel0' : MemRel kissatRelocCfg ρ₁
      (vibesatPlacementOfBuffers true inPtr₂ workPtr₂ cnfBytes.length wPost₁.length)
      ((cnfBytes.At inPtr₁).union ((canonWorkInit (placementOfBuffers inPtr₁ workPtr₁
        cnfBytes.length ka) (wPost₁.take ka)).At workPtr₁))
      ((cnfBytes.At inPtr₂).union ((canonWorkInit (placementOfBuffers inPtr₂ workPtr₂
        cnfBytes.length ka) (wPost₂.take ka)).At workPtr₂)) :=
    memRel_kissat_lift_012
      (p₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length ka)
      (p₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length ka)
      (fun r hr => match r with
        | 0 | 1 | 2 => rfl | n + 3 => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n)))
      (fun r hr => match r with
        | 0 | 1 | 2 => rfl | n + 3 => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n)))
      (fun r hr => match r with
        | 0 | 1 | 2 => rfl | n + 3 => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n)))
      (fun r hr => match r with
        | 0 | 1 | 2 => rfl | n + 3 => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n)))
      hrel0
  have hc1_len : (canonWorkInit (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length ka)
      (wPost₁.take ka)).length = ka := by
    rw [canonWorkInit_length, List.length_take_of_le (by omega)]
  have hc2_len : (canonWorkInit (placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length ka)
      (wPost₂.take ka)).length = ka := by
    rw [canonWorkInit_length, List.length_take_of_le (by omega)]
  obtain ⟨hu₁, _, hm34_1⟩ := filter_inDom012B_union_canon_drop hbuf₁ hdj₁ h1m rfl hc1_len hsh
  obtain ⟨hu₂, _, hm34_2⟩ := filter_inDom012B_union_canon_drop hbuf₂ hdj₂
    (by omega) (by rw [← hw_len]) hc2_len hsh₂
  have hm34_rel := memRel_vibesat_34 hbuf₁ hdj₁ hbuf₂ hdj₂ hw_len h1m rfl hsh hscal hvm1
    (by simpa only [← hw_len] using hvm2) hm34_1 (by simpa only [← hw_len] using hm34_2)
  have hret := memRel_vibesat_unproject ⟨hV₁, hsz_eq ▸ hV₂, hsz⟩ hm34_rel hrel0'
  have hflt : ∀ {inPtr workPtr : BitVec 64} {wPost : List UInt8}
      (hw_l : wPost.length = wPost₁.length)
      (hu : (cnfBytes.At inPtr).union ((canonWorkInit (placementOfBuffers inPtr workPtr
          cnfBytes.length ka) (wPost.take ka) ++ wPost.drop ka).At workPtr) =
        ((cnfBytes.At inPtr).union ((canonWorkInit (placementOfBuffers inPtr workPtr
          cnfBytes.length ka) (wPost.take ka)).At workPtr)).union
          ((wPost.drop ka).At (workPtr + BitVec.ofNat 64 ka)))
      (hm34 : ∀ a ∈ (wPost.drop ka).At (workPtr + BitVec.ofNat 64 ka),
        inDom012B (vibesatPlacementOfBuffers true inPtr workPtr cnfBytes.length wPost.length) a =
          false),
      ((cnfBytes.At inPtr).union ((canonWorkInit (placementOfBuffers inPtr workPtr
          cnfBytes.length ka) (wPost.take ka)).At workPtr)).union
        (((wPost.drop ka).At (workPtr + BitVec.ofNat 64 ka)).filter fun p _ =>
          !inDom012B
            (vibesatPlacementOfBuffers true inPtr workPtr cnfBytes.length wPost.length) p) =
      (cnfBytes.At inPtr).union ((canonWorkInit (placementOfBuffers inPtr workPtr
        cnfBytes.length ka) (wPost.take ka) ++ wPost.drop ka).At workPtr) := by
    intro inPtr workPtr wPost hw_l hu hm34
    let ρ := vibesatPlacementOfBuffers true inPtr workPtr cnfBytes.length wPost.length
    let m34 := (wPost.drop ka).At (workPtr + BitVec.ofNat 64 ka)
    have hflt_eq : (m34.filter fun p _ => !inDom012B ρ p) = m34 := by
      apply Std.ExtHashMap.ext_getElem?; intro a
      simp only [Std.ExtHashMap.getElem?_filter, Std.ExtHashMap.getKey_eq]
      cases hc : m34[a]? with
      | none => simp
      | some _ =>
        have ha : a ∈ m34 := by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hc]; rfl
        have hf : (!inDom012B ρ a) = true := by dsimp only [ρ]; simp [hm34 a ha]
        simp [hf]
    rw [hflt_eq, hu]
  have hf1 := hflt rfl hu₁ hm34_1
  have hf2 := hflt hw_len.symm hu₂ hm34_2
  rw [← hw_len] at hf2
  dsimp only at hret
  rw [hf1, hf2] at hret
  rw [hsz_eq]; exact hret

end LeanQbe.T.Examples.Vibesat.DetReloc
