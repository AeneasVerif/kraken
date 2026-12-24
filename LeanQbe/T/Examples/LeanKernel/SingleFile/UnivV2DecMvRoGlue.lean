/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 SingleFile `.rodata` `lk_sf_decode_mode_v_blob` Glue (`SingleFile/UnivV2DecMvRoGlue`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/
`abbrev .*Hyp`) core `.rodata`-disjoint lifting glue for **Gap 1 (`hDecMvRo`)**:
- Defines `drNotInRo`, `lkDecodeModelRo`, `wpNoBadStore`, and `drRoLiftedEnv`, and proves
  `dr_wp_and_noBad_to_wpRoInd`, `dr_sfCanonΓL1_has_of_sub_roLifted`,
  `dr_roLiftedEnv_decodeBaseSpecs`, and `dr_roLiftedEnv_decodeHelpers_and_modeV` (feeding
  `UnivV2DecMvRoTop.sfCanonΓL1_has_decode_mode_v_blob_ro`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoGlue

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open Core.Spec Env.Spec
open SingleFile.Decode SingleFile.Kernel SingleFile.FullWpCanon SingleFile.FullWpEmbed
open SingleFile.FullWpDecode
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp2 SingleFile.UnivDecodeHelpersWp3
open SingleFile.UnivDecodeHelpersWp4 SingleFile.UnivDecodeHelpersWp7 SingleFile.UnivDecodeHelpersWp8
open SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivDecodeBridgeWpBase SingleFile.UnivDecodeBridgeWpEnv
open SingleFile.UnivDecodeBridgeWpPin SingleFile.UnivDecodeBridgeWpSpecs
open SingleFile.UnivArenaDriverWpBase
open SingleFile.UnivV2DriverWpRo
open SingleFile.UnivV2DriverWpTopBase
open SingleFile.UnivV2CapstoneWireGates
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DecMvRoGlue leaked arch imports: {arch.toList}"

/-! ## 1. `Mem 64` Disjointness & RO-Lift Helpers -/

private theorem dr_mem_inter_empty_iff {m1 m2 : Mem 64} :
    m1.inter m2 = ∅ ↔ ∀ a, a ∈ m1 → a ∉ m2 := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  constructor
  · intro h a ha1 ha2
    have := h a
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at this
    exact this ⟨ha1, ha2⟩
  · intro h a ha
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
    exact h a ha.1 ha.2

private theorem dr_sep_split_ro {roMem m_mut : Mem 64} {P R : Mem 64 → Prop}
    (hdisj : m_mut.inter roMem = ∅)
    (hm : (P ⋆ R) (m_mut.union roMem))
    (hPdisj : ∀ mP, P mP → mP.inter roMem = ∅) :
    ∃ m_R m_R_mut : Mem 64,
      R m_R ∧ m_R_mut.inter roMem = ∅ ∧ m_R_mut.union roMem = m_R ∧
      (P ⋆ Eq m_R_mut) m_mut := by
  obtain ⟨mP, mR, hu, hdPR, hPm, hRm⟩ := sep_iff.mp hm
  have hP0 := hPdisj mP hPm
  let mRmut : Mem 64 := mR.filter fun k _ => decide (k ∉ roMem)
  have hRmutDisj : mRmut.inter roMem = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
    have hf := (ExtHashMap.mem_filter (m := mR) (f := fun k _ => decide (k ∉ roMem))).mp ha1
    rcases hf with ⟨_, hdec⟩
    simp [ha2] at hdec
  have hRmutUnion : mRmut.union roMem = mR := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hk : k ∈ roMem
    · have hkRm : k ∉ mRmut := fun h => dr_mem_inter_empty_iff.mp hRmutDisj k h hk
      have hkRmN : mRmut[k]? = none := ExtHashMap.getElem?_eq_none hkRm
      rw [hkRmN, Option.or_none]
      have hEqK : (mP.union mR)[k]? = (m_mut.union roMem)[k]? := congrArg (·[k]?) hu
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hEqK
      have hkP : mP[k]? = none := ExtHashMap.getElem?_eq_none
        (fun h => dr_mem_inter_empty_iff.mp hP0 k h hk)
      have hkM : m_mut[k]? = none := ExtHashMap.getElem?_eq_none
        (fun h => dr_mem_inter_empty_iff.mp hdisj k h hk)
      rw [hkP, hkM, Option.or_none, Option.or_none] at hEqK
      exact hEqK.symm
    · have hkRo : roMem[k]? = none := ExtHashMap.getElem?_eq_none hk
      rw [hkRo, Option.none_or]
      rw [ExtHashMap.getElem?_filter]
      by_cases hkm : k ∈ mR
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hkm)
        simp [hv, hk, ExtHashMap.getKey_eq]
      · simp [ExtHashMap.getElem?_eq_none hkm]
  have hdPRmut : mP.inter mRmut = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
    have h2 : a ∈ mR := by
      rw [← hRmutUnion, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha2
    exact dr_mem_inter_empty_iff.mp hdPR a ha1 h2
  have huMut : mP.union mRmut = m_mut := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hk : k ∈ roMem
    · have hkP : mP[k]? = none := ExtHashMap.getElem?_eq_none
        (fun h => dr_mem_inter_empty_iff.mp hP0 k h hk)
      have hkRm : mRmut[k]? = none := ExtHashMap.getElem?_eq_none
        (fun h => dr_mem_inter_empty_iff.mp hRmutDisj k h hk)
      have hkM : m_mut[k]? = none := ExtHashMap.getElem?_eq_none
        (fun h => dr_mem_inter_empty_iff.mp hdisj k h hk)
      rw [hkP, hkRm, hkM]; rfl
    · have hEqK : (mP.union mR)[k]? = (m_mut.union roMem)[k]? := congrArg (·[k]?) hu
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hEqK
      have hkRo : roMem[k]? = none := ExtHashMap.getElem?_eq_none hk
      rw [hkRo, Option.none_or] at hEqK
      have hRmEq : mRmut[k]? = mR[k]? := by
        rw [ExtHashMap.getElem?_filter]
        by_cases hkm : k ∈ mR
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hkm)
          simp [hv, hk, ExtHashMap.getKey_eq]
        · simp [ExtHashMap.getElem?_eq_none hkm]
      rw [hRmEq]; exact hEqK
  exact ⟨mR, mRmut, hRm, hRmutDisj, hRmutUnion, sep_iff.mpr ⟨mP, mRmut, huMut, hdPRmut, hPm, rfl⟩⟩

private theorem dr_sep_rejoin_ro {roMem m_mut' m_R m_R_mut : Mem 64} {P R : Mem 64 → Prop}
    (hdisj' : m_mut'.inter roMem = ∅) (hRm : R m_R)
    (hRmutUnion : m_R_mut.union roMem = m_R)
    (hm' : (P ⋆ Eq m_R_mut) m_mut') :
    ((fun m0 => P m0 ∧ m0.inter roMem = ∅) ⋆ R) (m_mut'.union roMem) := by
  obtain ⟨mP, m2, hu, hd, hPm, rfl⟩ := sep_iff.mp hm'
  have hPdisj : mP.inter roMem = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
    exact dr_mem_inter_empty_iff.mp hdisj' a
      (by rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha1) ha2
  have hdPR : mP.inter m_R = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
    rw [← hRmutUnion, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha2
    rcases ha2 with h1 | h2
    · exact dr_mem_inter_empty_iff.mp hd a ha1 h1
    · exact dr_mem_inter_empty_iff.mp hPdisj a ha1 h2
  have huAll : mP.union m_R = m_mut'.union roMem := by
    rw [← hRmutUnion, ← hu]
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union, Option.or_assoc]
  exact sep_iff.mpr ⟨mP, m_R, huAll, hdPR, ⟨hPm, hPdisj⟩, hRm⟩

private theorem dr_eq_cancel_right {m1 m2 r : Mem 64}
    (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅)
    (hu : m1.union r = m2.union r) : m1 = m2 := by
  apply ExtHashMap.ext_getElem?; intro k
  by_cases hk : k ∈ r
  · rw [ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp h1 k h hk),
        ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp h2 k h hk)]
  · have hEqK : (m1.union r)[k]? = (m2.union r)[k]? := congrArg (·[k]?) hu
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hk, Option.none_or, Option.none_or] at hEqK
    exact hEqK

/-- Byte-range disjointness predicate (`a + i ∉ roMem` for all `i < n`). -/
@[expose] public def drNotInRo (roMem : Mem 64) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, a + BitVec.ofNat 64 i ∉ roMem

/-- Extract `drNotInRo roMem a n` from `(region a n ⋆ R) m` when `m.inter roMem = ∅`. -/
public theorem dr_region_not_mem_ro {roMem m : Mem 64} {a : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} (hd : m.inter roMem = ∅) (hm : (region a n ⋆ R) m) :
    drNotInRo roMem a n := by
  obtain ⟨m1, m2, hu, _, ⟨bs, hlen, hEq⟩, _⟩ := sep_iff.mp hm
  intro i hi hro
  have hmem1 : a + BitVec.ofNat 64 i ∈ m1 := by
    rw [hEq, mem_At_iff]; exact ⟨i, hlen ▸ hi, rfl⟩
  have hmem : a + BitVec.ofNat 64 i ∈ m := by
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hmem1
  exact dr_mem_inter_empty_iff.mp hd _ hmem hro

private theorem dr_array64_not_mem_ro {roMem : Mem 64} :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64},
      m.inter roMem = ∅ → (array64 a xs ⋆ R) m → drNotInRo roMem a (xs.length * 8)
  | _, [], _, _, _, _, i, hi => by simp at hi
  | a, x :: xs, R, m, hd, hm, i, hi => by
    simp only [array64] at hm
    by_cases h8 : i < 8
    · have hreg : (region a 8 ⋆ (array64 (a + 8#64) xs ⋆ R)) m := by
        have h1 : (cell64 a x ⋆ (array64 (a + 8#64) xs ⋆ R)) m := by fperm hm
        exact sep_mono (fun _ hc => ⟨scalarToBytes i64 x,
          by simp [scalarToBytes, Int.toBytes_length]; rfl, hc.symm⟩) h1
      exact dr_region_not_mem_ro hd hreg i h8
    · have htl := dr_array64_not_mem_ro (a := a + 8#64) (xs := xs) hd
        (by fperm hm : (array64 (a + 8#64) xs ⋆ (cell64 a x ⋆ R)) m)
      have hsub : i - 8 < xs.length * 8 := by simp only [List.length_cons] at hi; omega
      have hEq : a + BitVec.ofNat 64 i = (a + 8#64) + BitVec.ofNat 64 (i - 8) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; omega
      rw [hEq]; exact htl (i - 8) hsub

private theorem dr_disj_of_region_notInRo {roMem m : Mem 64} {a : BitVec 64} {n : Nat}
    (h : drNotInRo roMem a n) (hm : region a n m) : m.inter roMem = ∅ := by
  rcases hm with ⟨bs, hlen, rfl⟩
  rw [dr_mem_inter_empty_iff]; intro k hk
  rw [mem_At_iff] at hk; rcases hk with ⟨i, hi, rfl⟩
  exact h i (hlen ▸ hi)

private theorem dr_disj_of_bytes_notInRo {roMem m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : drNotInRo roMem a bs.length) (hm : bytes a bs m) : m.inter roMem = ∅ :=
  dr_disj_of_region_notInRo h ⟨bs, rfl, hm.symm⟩

private theorem dr_disj_of_sep {roMem m : Mem 64} {P Q : Mem 64 → Prop}
    (hP : ∀ m1, P m1 → m1.inter roMem = ∅) (hQ : ∀ m2, Q m2 → m2.inter roMem = ∅)
    (hm : (P ⋆ Q) m) : m.inter roMem = ∅ := by
  obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hm
  rw [dr_mem_inter_empty_iff]; intro k hk
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
  exact hk.elim (dr_mem_inter_empty_iff.mp (hP m1 hm1) k) (dr_mem_inter_empty_iff.mp (hQ m2 hm2) k)

private theorem dr_disj_of_emp {roMem m : Mem 64} (hm : emp m) : m.inter roMem = ∅ := by
  have h0 : m = ∅ := emp_iff.mp hm; subst h0
  rw [dr_mem_inter_empty_iff]; intro k hk; simp at hk

/-- Shift a `drNotInRo` range `[a, a + len)` to sub-range `[a + off, a + off + n)`. -/
public theorem dr_notInRo_shift {roMem : Mem 64} {a : BitVec 64} {off n len : Nat}
    (h : drNotInRo roMem a len) (hle : off + n ≤ len) :
    drNotInRo roMem (a + BitVec.ofNat 64 off) n := by
  intro i hi
  have hEq : a + BitVec.ofNat 64 off + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hEq]; exact h (off + i) (by omega)

private theorem dr_disj_of_cell_notInRo {roMem m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : drNotInRo roMem a t.bytes) (hm : cell (t := t) a v m) : m.inter roMem = ∅ := by
  have hlen : (scalarToBytes t v).length = t.bytes := by
    cases t <;> simp [scalarToBytes, Ty.bytes, Int.toBytes_length]
  exact dr_disj_of_region_notInRo h ⟨scalarToBytes t v, hlen, hm.symm⟩

private theorem dr_disj_of_array64_notInRo {roMem : Mem 64} :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64},
      drNotInRo roMem a (xs.length * 8) → array64 a xs m → m.inter roMem = ∅
  | _, [], _, _, hm => dr_disj_of_emp hm
  | a, x :: xs, m, h, hm => by
    simp only [array64] at hm
    refine dr_disj_of_sep (fun m1 hm1 => dr_disj_of_cell_notInRo (t := i64) (v := x)
      (fun i hi => h i (by change i < 8 at hi; simp only [List.length_cons]; omega)) hm1)
      (fun m2 hm2 => dr_disj_of_array64_notInRo
        (dr_notInRo_shift (off := 8) (n := xs.length * 8) h
          (by simp only [List.length_cons]; omega)) hm2) hm

private theorem dr_disj_of_pinArray_notInRo {roMem : Mem 64} :
    ∀ {a : BitVec 64} {pes : List PinEntryTuple} {m : Mem 64},
      drNotInRo roMem a (pes.length * 32) → univPinArrayMem a pes m → m.inter roMem = ∅
  | _, [], _, _, hm => dr_disj_of_emp hm
  | a, pe :: pes, m, h, hm => by
    simp only [univPinArrayMem, univPinEntryMem] at hm
    have hc : ∀ (off : Nat) (t : Ty) (v : Val t), off + t.bytes ≤ 32 →
        ∀ m0, cell (t := t) (a + BitVec.ofNat 64 off) v m0 → m0.inter roMem = ∅ :=
      fun off t v hle m0 hm0 => dr_disj_of_cell_notInRo
        (dr_notInRo_shift (off := off) (n := t.bytes) h (by simp only [List.length_cons]; omega))
        hm0
    have h1 : ∀ m1, (cell64 a pe.1 ⋆ cell64 (a + 8#64) pe.2.1 ⋆ cell (t := i32) (a + 16#64) pe.2.2.1
        ⋆ cell (t := i32) (a + 20#64) pe.2.2.2.1 ⋆ cell64 (a + 24#64) pe.2.2.2.2) m1 →
        m1.inter roMem = ∅ :=
      fun _ hm1 => dr_disj_of_sep
        (fun _ => dr_disj_of_sep
          (fun _ => dr_disj_of_sep
            (fun _ => dr_disj_of_sep
              (fun _ hm0 => dr_disj_of_cell_notInRo (t := i64) (v := pe.1)
                (fun i hi => h i (by change i < 8 at hi; simp only [List.length_cons]; omega)) hm0)
              (hc 8 i64 _ (by decide)))
            (hc 16 i32 _ (by decide)))
          (hc 20 i32 _ (by decide)))
        (hc 24 i64 _ (by decide)) hm1
    exact dr_disj_of_sep h1 (fun m2 hm2 => dr_disj_of_pinArray_notInRo
      (dr_notInRo_shift (off := 32) (n := pes.length * 32) h
        (by simp only [List.length_cons]; omega)) hm2) hm

private theorem dr_disj_of_modeVSpec_notInRo {roMem m : Mem 64}
    {p rsl ev roH pm cw cs pins np : BitVec 64} {en pad : BitVec 32}
    (h : drNotInRo roMem p 72)
    (hm : sfModeVSpecMem p rsl ev roH pm cw cs pins np en pad m) : m.inter roMem = ∅ := by
  unfold sfModeVSpecMem at hm
  have hc : ∀ (off : Nat) (t : Ty) (v : Val t), off + t.bytes ≤ 72 →
      ∀ m0, cell (t := t) (p + BitVec.ofNat 64 off) v m0 → m0.inter roMem = ∅ :=
    fun off t v hle m0 hm0 => dr_disj_of_cell_notInRo
      (dr_notInRo_shift (off := off) (n := t.bytes) h hle) hm0
  exact dr_disj_of_sep
    (fun _ => dr_disj_of_sep
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep
          (fun _ => dr_disj_of_sep
            (fun _ => dr_disj_of_sep
              (fun _ => dr_disj_of_sep
                (fun _ => dr_disj_of_sep
                  (fun _ => dr_disj_of_sep
                    (fun _ hm0 => dr_disj_of_cell_notInRo (t := i64) (v := rsl)
                      (fun i hi => h i (by change i < 8 at hi; omega)) hm0)
                    (hc 8 i64 _ (by decide)))
                  (hc 16 i64 _ (by decide)))
                (hc 24 i64 _ (by decide)))
              (hc 32 i64 _ (by decide)))
            (hc 40 i64 _ (by decide)))
          (hc 48 i64 _ (by decide)))
        (hc 56 i64 _ (by decide)))
      (hc 64 i32 _ (by decide)))
    (hc 68 i32 _ (by decide)) hm

/-! ## 2. `lkDecodeModelRo` & `wp` + `wpNoBadStore` → `wpRoInd` Product Theorem -/

/-- `roMem`-disjoint wrapper of `lkDecodeModel` enforcing `m.inter roMem = ∅` on `inv` and
`rawSlack` (plus `drNotInRo roMem p sz` on `rawSlack`), keeping `rawLive := lkDecodeRawLive` so
`PreservesRoots` is definitionally equal to `lkDecodeModel.PreservesRoots`. -/
@[expose] public def lkDecodeModelRo (roMem : Mem 64) : DecodeModel where
  St := DecodeSt
  RawTok := Nat
  inv := fun rt st roots m => lkDecodeInv rt st roots m ∧ m.inter roMem = ∅
  rawLive := lkDecodeRawLive
  rawSlack := fun p sz cap m =>
    lkDecodeRawSlack p sz cap m ∧ m.inter roMem = ∅ ∧ drNotInRo roMem p sz
  den := lkDecodeDenNz
  den_ne_zero := lkDecodeDenNz_ne_zero
  den_bvar_lt := lkDecodeDenNz_bvar_lt
  den_level_depth := lkDecodeDenNz_level_depth
  scalar_intro := fun rt st roots p v R m hsc hm => by
    obtain ⟨m1, m2, hu, hd, ⟨hi, hdi⟩, hr⟩ := sep_iff.mp hm
    obtain ⟨st', hpr, hden, hm'⟩ := lkDecodeModel.scalar_intro rt st roots p v (Eq m2) m hsc
      (sep_iff.mpr ⟨m1, m2, hu, hd, hi, rfl⟩)
    obtain ⟨m1', m2', hu', hd', hi', rfl⟩ := sep_iff.mp hm'
    have hEq1 : m1' = m1 := dr_eq_cancel_right hd' hd (hu'.trans hu.symm)
    subst hEq1
    exact ⟨st', hpr, hden, sep_iff.mpr ⟨m1', m2, hu, hd, ⟨hi', hdi⟩, hr⟩⟩

/-- Extract `drNotInRo roMem p sz` from a separated `(lkDecodeModelRo roMem).rawSlack`. -/
public theorem dr_rawSlack_notInRo {roMem : Mem 64} {p : BitVec 64} {sz : Nat}
    {tok : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((lkDecodeModelRo roMem).rawSlack p sz tok ⋆ R) m) :
    drNotInRo roMem p sz := by
  obtain ⟨_, _, _, _, ⟨_, _, hn⟩, _⟩ := sep_iff.mp hm; exact hn

/-- Postcondition allocator range-disjointness guard carried across `drRoLiftedEnv` calls. -/
@[expose] public def drCallAllocGuard (roMem : Mem 64) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (r : Tup Val bs) : Prop :=
  (f = "c0_mheap_malloc" →
    ∀ (ha : as = [i64, i64]) (hb : bs = [i64]),
      let raw := (hb ▸ r).1; let sz := (ha ▸ xs).2.1
      raw = 0#64 ∨ drNotInRo roMem raw sz.toNat) ∧
  (f = "lk_alloc_string" →
    ∀ (ha : as = [i64, i64, i64, i64]) (hb : bs = [i64]),
      let s := (hb ▸ r).1; let sz := (ha ▸ xs).2.1
      s = 0#64 ∨ drNotInRo roMem (s + 32#64) sz.toNat) ∧
  (f = "lk_sf_alloc_zero_u64s" →
    ∀ (ha : as = [i64, i64]) (hb : bs = [i64]),
      let arr := (hb ▸ r).1; let cnt := (ha ▸ xs).2.1
      arr = 0#64 ∨ drNotInRo roMem arr (cnt.toNat * 8))

/-- Precondition pointer range-disjointness guard discharged at decoder call sites. -/
@[expose] public def drCallPreGuard (roMem : Mem 64) (f : Sym) (as : List Ty)
    (xs : Tup Val as) (m : Mem 64) : Prop :=
  ((f = "lk_sf_cur_u8" ∨ f = "lk_sf_cur_u32" ∨ f = "lk_sf_cur_u64") →
    ∀ h : as = [i64], drNotInRo roMem (h ▸ xs).1 32) ∧
  ((f = "lk_sf_dec_string" ∨ f = "lk_sf_dec_nat_limbs_expr" ∨ f = "lk_sf_dec_hints") →
    ∀ h : as = [i64, i64], drNotInRo roMem (h ▸ xs).2.1 32) ∧
  (f = "lk_sf_dec_idx_list" →
    ∀ h : as = [i64, i64, i64, i64], drNotInRo roMem (h ▸ xs).2.1 32) ∧
  (f = "lk_sf_dec_names" →
    ∀ h : as = [i64, i64, i64, i64],
      drNotInRo roMem (h ▸ xs).2.1 32 ∧
      drNotInRo roMem (h ▸ xs).2.2.1 ((h ▸ xs).2.2.2.1.toNat * 8)) ∧
  (f = "lk_sf_dec_levels" →
    ∀ h : as = [i64, i64, i64],
      let c := (h ▸ xs).2.1; let tbl := (h ▸ xs).2.2.1
      drNotInRo roMem c 32 ∧ drNotInRo roMem tbl 48 ∧
      ∀ lv nlv, loadVal m i64 (tbl + 16#64) = some lv →
        loadVal m i64 (tbl + 24#64) = some nlv → drNotInRo roMem lv (nlv.toNat * 8)) ∧
  (f = "lk_sf_dec_expr_one" →
    ∀ h : as = [i64, i64, i64, i64], drNotInRo roMem (h ▸ xs).2.1 32) ∧
  (f = "lk_sf_dec_exprs" →
    ∀ h : as = [i64, i64, i64],
      let c := (h ▸ xs).2.1; let tbl := (h ▸ xs).2.2.1
      drNotInRo roMem c 32 ∧ drNotInRo roMem tbl 48 ∧
      ∀ ex nex, loadVal m i64 (tbl + 32#64) = some ex →
        loadVal m i64 (tbl + 40#64) = some nex → drNotInRo roMem ex (nex.toNat * 8)) ∧
  (f = "lk_sf_dec_pin_one" →
    ∀ h : as = [i64, i64, i64, i64],
      drNotInRo roMem (h ▸ xs).2.1 32 ∧ drNotInRo roMem (h ▸ xs).2.2.2.1 32) ∧
  (f = "lk_sf_dec_mode_v_spec" →
    ∀ h : as = [i64, i64, i64, i64, i64],
      let c := (h ▸ xs).2.1; let tbl := (h ▸ xs).2.2.1; let mv := (h ▸ xs).2.2.2.1
      drNotInRo roMem c 32 ∧ drNotInRo roMem mv 72 ∧
      (∀ nm nn, loadVal m i64 tbl = some nm → loadVal m i64 (tbl + 8#64) = some nn →
        drNotInRo roMem nm (nn.toNat * 8)) ∧
      (∀ ex nex, loadVal m i64 (tbl + 32#64) = some ex → loadVal m i64 (tbl + 40#64) = some nex →
        drNotInRo roMem ex (nex.toNat * 8))) ∧
  (f = "lk_alloc_mpz_limbs" →
    ∀ h : as = [i64, i64, i64],
      drNotInRo roMem (h ▸ xs).2.1 ((h ▸ xs).2.2.1.toNat * 8)) ∧
  (f = "lk_sf_opt_table_get" →
    ∀ h : as = [i64, i64, i32, i64],
      drNotInRo roMem (h ▸ xs).1 ((h ▸ xs).2.1.toNat * 8) ∧
      drNotInRo roMem (h ▸ xs).2.2.2.1 4) ∧
  (f = "lk_sf_free_mode_v_spec" →
    ∀ h : as = [i64, i64], drNotInRo roMem (h ▸ xs).2.1 72)

/-- RO-framed lifted environment coupling `m_mut.union ro.mem` `Func.wp` calls to `Γ_L1` on
`m_mut` with automatic `ro.mem` disjointness and allocator guards. -/
@[expose] public def drRoLiftedEnv (ro : RoState) (Γ_L1 : Env) : Env :=
  fun g a b xs m_full Q _ =>
    drCallPreGuard ro.mem g a xs m_full →
    ∀ m_mut, m_full = m_mut.union ro.mem → m_mut.inter ro.mem = ∅ →
      Γ_L1 g a b xs m_mut
        (fun r m' => m'.inter ro.mem = ∅ ∧ drCallAllocGuard ro.mem g a b xs r ∧
          Q r (m'.union ro.mem))
        (fun _ _ _ _ => False)

mutual
/-- Pure no-bad-store predicate certifying that every `store` in an expression avoids `roMem`
and every `call` satisfies `drCallPreGuard`. -/
@[expose] public def wpNoBadStore (roMem : Mem 64) {rs : List Ty} : Expr Val Cont rs → Mem 64 → Prop
  | .let_ op k, m => op.wp fun r => wpNoBadStore roMem (k r) m
  | .roAddr _ _, _ => True
  | .fnAddr _ _, _ => True
  | .load t a k, m => ∀ v, loadVal m t a.val = some v → wpNoBadStore roMem (k v) m
  | .store (t := t) v a k, m =>
      (∀ i < t.bytes, a.val + BitVec.ofNat 64 i ∉ roMem) ∧
      wpNoBadStore roMem k (storeMem m t a.val v.val)
  | .call f (as := as) (bs := bs) args k _, m =>
      drCallPreGuard roMem f as (vals args) m ∧
      ∀ (r : Tup Val bs) (m' : Mem 64),
        (∀ (a : BitVec 64) (b : UInt8), roMem[a]? = some b → m'[a]? = some b) →
        drCallAllocGuard roMem f as bs (vals args) r →
        wpNoBadStore roMem (k r) m'
  | .callTable _ _ _ _, _ => False
  | .callInd _ _ _, _ => True
  | .stackalloc _ _ _ _, _ => False
  | .jnz c t e, m =>
      (c.val = true → wpNoBadStore roMem t m) ∧ (c.val = false → wpNoBadStore roMem e m)
  | .jump j args, m => j (vals args) m
  | .ret _, _ => True
  | .exit _ _, _ => True
  | .hlt, _ => True
  | .group bodies k, m =>
      ∃ Js, HoareNoBadStore roMem (bodies Js) Js ∧ wpNoBadStore roMem (k Js) m

/-- Hoare-style loop-invariant closure for `wpNoBadStore` (no termination proof needed). -/
@[expose] public def HoareNoBadStore (roMem : Mem 64) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks Val Cont rs sig → Tup Cont sig → Prop
  | [], .nil, () => True
  | _ :: _, .cons b bs, Js =>
      (∀ xs m, Js.1 xs m → wpNoBadStore roMem (b xs) m) ∧ HoareNoBadStore roMem bs Js.2
end

private def DrDiagV (G : Ctx Val Val) : Prop :=
  ∀ p ∈ G, p.2.1 = p.2.2

private theorem drDiagV_cons {G : Ctx Val Val} {t : Ty} {v : Val t} (hG : DrDiagV G) :
    DrDiagV (⟨t, v, v⟩ :: G) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | h'
  · rfl
  · exact hG p h'

private theorem drDiagV_zip_append {G : Ctx Val Val} {ts : List Ty} {xs : Tup Val ts}
    (hG : DrDiagV G) : DrDiagV (Tup.zip xs xs ++ G) := by
  induction ts with
  | nil => exact hG
  | cons t ts ih => exact drDiagV_cons (ih (xs := xs.2))

private theorem drDiagV_zip_self {ts : List Ty} (xs : Tup Val ts) : DrDiagV (Tup.zip xs xs) := by
  simpa using drDiagV_zip_append (G := []) (xs := xs) (fun _ h => nomatch h)

private theorem dr_argRel_eq {G : Ctx Val Val} (hG : DrDiagV G) {t : Ty} {a₁ a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : a₁.val = a₂.val := by
  cases h with
  | var hmem => exact hG _ hmem
  | imm => rfl

private theorem dr_trel_eq {G : Ctx Val Val} (hG : DrDiagV G) :
    ∀ {ts : List Ty} {as₁ as₂ : Tup (Arg Val) ts},
      TRel (ArgRel G) as₁ as₂ → vals as₁ = vals as₂
  | [], (), (), _ => rfl
  | _ :: _, (_, _), (_, _), .cons ha hr => Prod.ext (dr_argRel_eq hG ha) (dr_trel_eq hG hr)

private theorem dr_storeOk_of_union {m r : Mem 64} {t : Ty} {a : BitVec 64}
    (hok : storeOk (m.union r) t a)
    (hnot : ∀ i < t.bytes, a + BitVec.ofNat 64 i ∉ r) : storeOk m t a := by
  rcases hok with ⟨v, hv⟩
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hv
  rcases hv with ⟨bs, hbs, rfl⟩
  rw [mem_loadBytes_def] at hbs
  refine ⟨Int.ofBytes bs, ?_⟩
  rw [mem_loadInt_def, Option.map_eq_some_iff]
  refine ⟨bs, ?_, rfl⟩
  rw [mem_loadBytes_def]
  have hmap : List.map (fun i => (m.union r)[a + BitVec.ofNat 64 i]?) (List.range t.bytes) =
      List.map (fun i => m[a + BitVec.ofNat 64 i]?) (List.range t.bytes) := by
    apply List.map_congr_left; intro i hi
    have hnr := hnot i (List.mem_range.mp hi)
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hnr, Option.none_or]
  simp only [ExtHashMap.get?_eq_getElem?] at hbs ⊢
  rw [← hmap]; exact hbs

private theorem dr_ro_sub_union {m r : Mem 64} (hdisj : m.inter r = ∅) :
    ∀ (a : BitVec 64) (b : UInt8), r[a]? = some b → (m.union r)[a]? = some b := by
  intro a b hab
  have haR : a ∈ r := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hab]; rfl)
  have haM : m[a]? = none := ExtHashMap.getElem?_eq_none
    (fun h => dr_mem_inter_empty_iff.mp hdisj a h haR)
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, haM, Option.or_none]; exact hab

private def drWrapJs (roMem : Mem 64) :
    {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Tup Cont sig
  | [], (), () => ()
  | _ :: _, (J₂, Js₂), (J₃, Js₃) =>
      (fun xs m_full => ∀ m_mut, m_full = m_mut.union roMem → m_mut.inter roMem = ∅ →
        J₂ xs m_full → J₃ xs m_mut,
       drWrapJs roMem Js₂ Js₃)

private abbrev DrCont3 (ts : List Ty) : Type := Cont ts × Cont ts × Cont ts

private def drZipKey : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Tup Cont sig →
    Tup DrCont3 sig
  | [], (), (), () => ()
  | _ :: _, (a, as), (b, bs), (c, cs) => ((a, b, c), drZipKey as bs cs)

private def DrD1 (D : Ctx DrCont3 Cont) : Prop := ∀ p ∈ D, p.2.2 = p.2.1.1
private def DrD2 (D : Ctx DrCont3 Cont) : Prop := ∀ p ∈ D, p.2.2 = p.2.1.2.1
private def DrD3 (roMem : Mem 64) (D : Ctx DrCont3 Cont) : Prop :=
  ∀ p ∈ D, p.2.2 = p.2.1.2.2 ∧
    ∀ xs m_mut, m_mut.inter roMem = ∅ →
      p.2.1.1 xs (m_mut.union roMem) → p.2.1.2.1 xs (m_mut.union roMem) → p.2.2 xs m_mut

private theorem drD1_zip_append {D : Ctx DrCont3 Cont} (hD : DrD1 D) :
    ∀ {sig : List (List Ty)} (A B C : Tup Cont sig), DrD1 (Tup.zip (drZipKey A B C) A ++ D)
  | [], (), (), () => hD
  | _ :: _, (_, as), (_, bs), (_, cs) => fun p hp => by
      rcases List.mem_cons.mp hp with rfl | htl
      · rfl
      · exact drD1_zip_append hD as bs cs p htl

private theorem drD2_zip_append {D : Ctx DrCont3 Cont} (hD : DrD2 D) :
    ∀ {sig : List (List Ty)} (A B C : Tup Cont sig), DrD2 (Tup.zip (drZipKey A B C) B ++ D)
  | [], (), (), () => hD
  | _ :: _, (_, as), (_, bs), (_, cs) => fun p hp => by
      rcases List.mem_cons.mp hp with rfl | htl
      · rfl
      · exact drD2_zip_append hD as bs cs p htl

private theorem drD3_zip_append {roMem : Mem 64} {D : Ctx DrCont3 Cont} (hD : DrD3 roMem D) :
    ∀ {sig : List (List Ty)} (Js₂ Js₃ : Tup Cont sig),
      DrD3 roMem (Tup.zip (drZipKey (drWrapJs roMem Js₂ Js₃) Js₂ Js₃) Js₃ ++ D)
  | [], (), () => hD
  | _ :: _, (J₂, Js₂), (J₃, Js₃) => fun p hp => by
      rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨rfl, fun xs m_mut hd h1 h2 => h1 m_mut rfl hd h2⟩
      · exact drD3_zip_append hD Js₂ Js₃ p htl

private theorem dr_op_wp_conj {ts : List Ty} (op : Op Val ts) {P Q : Tup Val ts → Prop}
    (hp : op.wp P) (hq : op.wp Q) : op.wp (fun r => P r ∧ Q r) := by
  cases op with
  | mk code args => exact OpCode.wp_conj code (vals args) hp hq

private theorem dr_opRel_eq {G : Ctx Val Val} (hG : DrDiagV G) {ts : List Ty}
    {op₁ op₂ : Op Val ts} (h : OpRel G op₁ op₂) : op₁.wp = op₂.wp := by
  cases h with
  | mk code hargs =>
    funext P; dsimp only [Op.wp]; rw [dr_trel_eq hG hargs]

mutual
private theorem dr_wp_and_noBad_to_wpRo_aux {ro : RoState} {Γ_L1 : Env} {rs : List Ty} :
    ∀ {G : Ctx Val Val} {D₁ D₂ D₃ : Ctx DrCont3 Cont}
      {eK : Expr Val DrCont3 rs} {e₁ e₂ e₃ : Expr Val Cont rs},
      Wf G D₁ eK e₁ → Wf G D₂ eK e₂ → Wf G D₃ eK e₃ →
      DrDiagV G → DrD1 D₁ → DrD2 D₂ → DrD3 ro.mem D₃ →
      ∀ {Q : Post rs} {m_mut : Mem 64}, m_mut.inter ro.mem = ∅ →
        wp (drRoLiftedEnv ro Γ_L1) (fun v m' => (Q v ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
          e₁ (m_mut.union ro.mem) →
        wpNoBadStore ro.mem e₂ (m_mut.union ro.mem) →
        wpRo ro Γ_L1 (fun v m' => Q v m' ∧ m'.inter ro.mem = ∅)
          (fun _ _ _ _ => False) e₃ m_mut := by
  intro G D₁ D₂ D₃ eK e₁ e₂ e₃ h1 h2 h3 hG hD1 hD2 hD3 Q m_mut hd hwp1 hnb2
  cases h1 with
  | let_ hop1 hk1 =>
    cases h2 with | let_ hop2 hk2 =>
    cases h3 with | let_ hop3 hk3 =>
    have heq1 := dr_opRel_eq hG hop1
    have heq2 := dr_opRel_eq hG hop2
    have heq3 := dr_opRel_eq hG hop3
    dsimp only [wp] at hwp1; dsimp only [wpNoBadStore] at hnb2; dsimp only [wpRo]
    rw [← heq1] at hwp1; rw [← heq2] at hnb2; rw [← heq3]
    exact Op.wp_mono (fun r ⟨hw, hn⟩ => dr_wp_and_noBad_to_wpRo_aux
      (hk1 r r) (hk2 r r) (hk3 r r) (drDiagV_zip_append hG) hD1 hD2 hD3 hd hw hn)
      (dr_op_wp_conj _ hwp1 hnb2)
  | roAddr _ _ => exact False.elim hwp1
  | fnAddr _ _ => exact False.elim hwp1
  | load _ ha1 hk1 =>
    cases h2 with | load _ ha2 hk2 =>
    cases h3 with | load _ ha3 hk3 =>
    rcases hwp1 with ⟨v, hv, hkw1⟩
    rw [← dr_argRel_eq hG ha1] at hv
    have hnb' := hnb2 v (by rw [← dr_argRel_eq hG ha2]; exact hv)
    refine ⟨v, ?_, dr_wp_and_noBad_to_wpRo_aux (hk1 v v) (hk2 v v) (hk3 v v)
      (drDiagV_cons hG) hD1 hD2 hD3 hd hkw1 hnb'⟩
    rw [roLoadMem_comm_of_disjoint hd, ← dr_argRel_eq hG ha3]; exact hv
  | @store _ _ _ vK _ _ _ _ _ hv1 ha1 hk1 =>
    cases h2 with | store hv2 ha2 hk2 =>
    cases h3 with | store hv3 ha3 hk3 =>
    rcases hwp1 with ⟨hok1, hkw1⟩
    rcases hnb2 with ⟨hnot2, hnb'⟩
    have haEq1 := dr_argRel_eq hG ha1
    have haEq2 := dr_argRel_eq hG ha2
    have haEq3 := dr_argRel_eq hG ha3
    have hvEq1 := dr_argRel_eq hG hv1
    have hvEq2 := dr_argRel_eq hG hv2
    have hvEq3 := dr_argRel_eq hG hv3
    rw [← haEq1] at hok1; rw [← haEq2] at hnot2
    have hokM : storeOk m_mut _ _ := dr_storeOk_of_union hok1 hnot2
    have hd' := storeMem_inter_eq_empty_of_disjoint hd (v := vK.val) hokM
    have hu' := storeMem_union_of_disjoint hd (v := vK.val) hokM
    rw [← haEq1, ← hvEq1, ← hu'] at hkw1
    rw [← haEq2, ← hvEq2, ← hu'] at hnb'
    refine ⟨haEq3 ▸ hokM, ?_⟩
    rw [← haEq3, ← hvEq3]
    exact dr_wp_and_noBad_to_wpRo_aux hk1 hk2 hk3 hG hD1 hD2 hD3 hd' hkw1 hnb'
  | call f hargs1 hk1 =>
    cases h2 with | call _ hargs2 hk2 =>
    cases h3 with | call _ hargs3 hk3 =>
    rcases hwp1 with ⟨P₁, E₁, hG1, hP1, _⟩
    dsimp only [wpNoBadStore] at hnb2
    rcases hnb2 with ⟨hpre2, hnbk2⟩
    have hA1 := dr_trel_eq hG hargs1
    have hA2 := dr_trel_eq hG hargs2
    have hA3 := dr_trel_eq hG hargs3
    have hL1 := hG1 (hA1 ▸ hA2.symm ▸ hpre2) m_mut rfl hd
    rw [← hA1] at hL1
    refine ⟨fun r m' => m'.inter ro.mem = ∅ ∧ drCallAllocGuard ro.mem f _ _ (vals _) r ∧
        P₁ r (m'.union ro.mem), fun _ _ _ _ => False, hA3 ▸ hL1, ?_, fun _ _ _ _ hf => hf.elim⟩
    intro r m' ⟨hd', hguard, hp1⟩
    exact dr_wp_and_noBad_to_wpRo_aux (hk1 r r) (hk2 r r) (hk3 r r)
      (drDiagV_zip_append hG) hD1 hD2 hD3 hd' (hP1 r (m'.union ro.mem) hp1)
      (hnbk2 r (m'.union ro.mem) (dr_ro_sub_union hd') (hA2 ▸ hA3.symm ▸ hguard))
  | callTable _ _ _ _ =>
    cases h2 with | callTable _ _ _ _ => exact False.elim hnb2
  | callInd _ _ _ => exact False.elim hwp1
  | stackalloc _ _ _ =>
    cases h2 with | stackalloc _ _ _ => exact False.elim hnb2
  | jnz hc1 ht1 he1 =>
    cases h2 with | jnz hc2 ht2 he2 =>
    cases h3 with | jnz hc3 ht3 he3 =>
    have hcEq1 := dr_argRel_eq hG hc1
    have hcEq2 := dr_argRel_eq hG hc2
    have hcEq3 := dr_argRel_eq hG hc3
    exact ⟨fun c => dr_wp_and_noBad_to_wpRo_aux ht1 ht2 ht3 hG hD1 hD2 hD3 hd
        (hwp1.1 (hcEq1 ▸ hcEq3.symm ▸ c)) (hnb2.1 (hcEq2 ▸ hcEq3.symm ▸ c)),
      fun c => dr_wp_and_noBad_to_wpRo_aux he1 he2 he3 hG hD1 hD2 hD3 hd
        (hwp1.2 (hcEq1 ▸ hcEq3.symm ▸ c)) (hnb2.2 (hcEq2 ▸ hcEq3.symm ▸ c))⟩
  | jump hj1 hargs1 =>
    cases h2 with | jump hj2 hargs2 =>
    cases h3 with | jump hj3 hargs3 =>
    have h1eq := hD1 _ hj1
    have h2eq := hD2 _ hj2
    have ⟨h3eq, hrel⟩ := hD3 _ hj3
    dsimp only at h1eq h2eq h3eq hrel
    dsimp only [wp] at hwp1; dsimp only [wpNoBadStore] at hnb2; dsimp only [wpRo]
    rw [h1eq, ← dr_trel_eq hG hargs1] at hwp1
    rw [h2eq, ← dr_trel_eq hG hargs2] at hnb2
    rw [← dr_trel_eq hG hargs3]
    exact hrel _ m_mut hd hwp1 hnb2
  | ret hvs1 =>
    cases h2 with | ret _ =>
    cases h3 with | ret hvs3 =>
    dsimp only [wp] at hwp1; dsimp only [wpRo]
    rw [← dr_trel_eq hG hvs1] at hwp1
    rw [← dr_trel_eq hG hvs3]
    obtain ⟨m1, m2, hu, hd12, hq1, rfl⟩ := sep_iff.mp hwp1
    have hmEq : m1 = m_mut := dr_eq_cancel_right hd12 hd hu
    exact ⟨hmEq ▸ hq1, hd⟩
  | exit _ _ => exact False.elim hwp1
  | hlt => exact False.elim hwp1
  | group hbs1 hk1 =>
    cases h2 with | group hbs2 hk2 =>
    cases h3 with | group hbs3 hk3 =>
    intro Js₃ hCl₃
    rcases hnb2 with ⟨Js₂, hHoare₂, hkNb₂⟩
    let Js₁ := drWrapJs ro.mem Js₂ Js₃
    let JsK := drZipKey Js₁ Js₂ Js₃
    have hD1' := drD1_zip_append hD1 Js₁ Js₂ Js₃
    have hD2' := drD2_zip_append hD2 Js₁ Js₂ Js₃
    have hD3' := drD3_zip_append hD3 Js₂ Js₃
    have hCl₁ : Closed (drRoLiftedEnv ro Γ_L1) (fun v m' => (Q v ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) _ Js₁ :=
      dr_closed_wrap_aux (hbs1 JsK Js₁) (hbs2 JsK Js₂) (hbs3 JsK Js₃) hG hD1' hD2' hD3'
        hHoare₂ hCl₃
    exact dr_wp_and_noBad_to_wpRo_aux (hk1 JsK Js₁) (hk2 JsK Js₂) (hk3 JsK Js₃)
      hG hD1' hD2' hD3' hd (hwp1 Js₁ hCl₁) hkNb₂

private theorem dr_closed_wrap_aux {ro : RoState} {Γ_L1 : Env} {rs : List Ty} {Q : Post rs} :
    ∀ {G : Ctx Val Val} {D₁ D₂ D₃ : Ctx DrCont3 Cont} {sig : List (List Ty)}
      {bsK : Blocks Val DrCont3 rs sig} {bs₁ bs₂ bs₃ : Blocks Val Cont rs sig}
      {Js₂ Js₃ : Tup Cont sig},
      WfB G D₁ bsK bs₁ → WfB G D₂ bsK bs₂ → WfB G D₃ bsK bs₃ →
      DrDiagV G → DrD1 D₁ → DrD2 D₂ → DrD3 ro.mem D₃ →
      HoareNoBadStore ro.mem bs₂ Js₂ →
      ClosedRo ro Γ_L1 (fun v m' => Q v m' ∧ m'.inter ro.mem = ∅)
        (fun _ _ _ _ => False) bs₃ Js₃ →
      Closed (drRoLiftedEnv ro Γ_L1) (fun v m' => (Q v ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) bs₁ (drWrapJs ro.mem Js₂ Js₃) := by
  intro G D₁ D₂ D₃ sig bsK bs₁ bs₂ bs₃ Js₂ Js₃ hb1 hb2 hb3 hG hD1 hD2 hD3 hHoare hCl3
  cases hb1 with
  | nil => trivial
  | cons h1' hbs1' =>
    cases hb2 with | cons h2' hbs2' =>
    cases hb3 with | cons h3' hbs3' =>
    refine ⟨fun xs m_full hwp m_mut hmEq hd hj2 => ?_,
      dr_closed_wrap_aux hbs1' hbs2' hbs3' hG hD1 hD2 hD3 hHoare.2 hCl3.2⟩
    subst hmEq
    exact hCl3.1 xs m_mut (dr_wp_and_noBad_to_wpRo_aux (h1' xs xs) (h2' xs xs) (h3' xs xs)
      (drDiagV_zip_append hG) hD1 hD2 hD3 hd hwp (hHoare.1 xs (m_mut.union ro.mem) hj2))
end

/-- **Product Theorem (`wp` + `wpNoBadStore` → `Func.wpRo`):**
combines any `Func.wp (drRoLiftedEnv ro Γ_L1)` derivation on `m_mut.union ro.mem` with
`wpNoBadStore ro.mem` into `Func.wpRo ro Γ_L1` on `m_mut` preserving `m'.inter ro.mem = ∅`. -/
public theorem dr_wp_and_noBad_to_wpRo {ro : RoState} {Γ_L1 : Env} {as rs : List Ty}
    {f : Func as rs} (hwf : f.Wf) {xs : Tup Val as} {m_mut : Mem 64} {Q : Post rs}
    (hd : m_mut.inter ro.mem = ∅)
    (hwp : Func.wp (drRoLiftedEnv ro Γ_L1) f xs (m_mut.union ro.mem)
      (fun v m' => (Q v ⋆ Eq ro.mem) m') (fun _ _ _ _ => False))
    (hnb : wpNoBadStore ro.mem (f Val Cont xs) (m_mut.union ro.mem)) :
    Func.wpRo ro Γ_L1 f xs m_mut (fun v m' => Q v m' ∧ m'.inter ro.mem = ∅)
      (fun _ _ _ _ => False) :=
  dr_wp_and_noBad_to_wpRo_aux (hwf Val Val DrCont3 Cont xs xs) (hwf Val Val DrCont3 Cont xs xs)
    (hwf Val Val DrCont3 Cont xs xs) (drDiagV_zip_self xs)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hd hwp hnb

/-- **Product Theorem (`wp` + `wpNoBadStore` → `Func.wpRoInd`):**
lifts `dr_wp_and_noBad_to_wpRo` directly into `Func.wpRoInd ro Γ_L1 sfBotCodeSpec`. -/
public theorem dr_wp_and_noBad_to_wpRoInd {ro : RoState} {Γ_L1 : Env} {as rs : List Ty}
    {f : Func as rs} (hwf : f.Wf) {xs : Tup Val as} {m_mut : Mem 64} {Q : Post rs}
    (hd : m_mut.inter ro.mem = ∅)
    (hwp : Func.wp (drRoLiftedEnv ro Γ_L1) f xs (m_mut.union ro.mem)
      (fun v m' => (Q v ⋆ Eq ro.mem) m') (fun _ _ _ _ => False))
    (hnb : wpNoBadStore ro.mem (f Val Cont xs) (m_mut.union ro.mem)) :
    Func.wpRoInd ro Γ_L1 sfBotCodeSpec f xs m_mut (fun v m' => Q v m' ∧ m'.inter ro.mem = ∅)
      (fun _ _ _ _ => False) :=
  wpRo_to_wpRoInd _ m_mut (dr_wp_and_noBad_to_wpRo hwf hd hwp hnb)

/-! ## 3. `sfCanonΓL1` Incremental `wpRoInd` Lifting & `DecodeBaseSpecs` RO Lifting -/

mutual
private theorem dr_wpRoInd_callsOk_conseq_aux {ro : RoState} {Γ₁ Γ₂ : Env}
    {allowed : List SigEntry} {rs : List Ty}
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P (fun _ _ _ _ => False)) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → e₂.callsOk allowed [] →
      ∀ {Q : Post rs} {E : XPost} (m : Mem 64),
        wpRoInd ro Γ₁ sfBotCodeSpec Q E e₁ m →
        wpRoInd ro Γ₂ sfBotCodeSpec Q (fun _ _ _ _ => False) e₁ m := by
  intro G D e₁ e₂ hwf hc
  cases hwf with
  | let_ _ hk =>
    intro Q E m h
    exact Op.wp_mono (fun r => dr_wpRoInd_callsOk_conseq_aux hΓ (hk r (Tup.units _)) hc m) h
  | roAddr _ hk =>
    intro Q E m ⟨p, hp, h⟩
    exact ⟨p, hp, dr_wpRoInd_callsOk_conseq_aux hΓ (hk p ()) hc m h⟩
  | fnAddr _ hk =>
    intro Q E m ⟨p, hp, h⟩
    exact ⟨p, hp, dr_wpRoInd_callsOk_conseq_aux hΓ (hk p ()) hc m h⟩
  | load _ _ hk =>
    intro Q E m ⟨v, hv, h⟩
    exact ⟨v, hv, dr_wpRoInd_callsOk_conseq_aux hΓ (hk v ()) hc m h⟩
  | store _ _ hk =>
    intro Q E m ⟨hok, h⟩
    exact ⟨hok, dr_wpRoInd_callsOk_conseq_aux hΓ hk hc _ h⟩
  | call f _ hk =>
    intro Q E m ⟨P, Ex, hG, hP, _⟩
    exact ⟨P, fun _ _ _ _ => False, hΓ f _ _ hc.1 _ m P Ex hG,
      fun r m' hr => dr_wpRoInd_callsOk_conseq_aux hΓ (hk r (Tup.units _)) hc.2 m' (hP r m' hr),
      fun _ _ _ _ hf => hf.elim⟩
  | callTable tbl _ _ hk =>
    intro Q E m ⟨f, hget, P, Ex, hG, hP, _⟩
    exact ⟨f, hget, P, fun _ _ _ _ => False,
      hΓ f _ _ (hc.1 f (List.mem_of_getElem? hget)) _ m P Ex hG,
      fun r m' hr => dr_wpRoInd_callsOk_conseq_aux hΓ (hk r (Tup.units _)) hc.2 m' (hP r m' hr),
      fun _ _ _ _ hf => hf.elim⟩
  | callInd _ _ _ => intro _ _ _ ⟨_, _, h, _, _⟩; exact h.elim
  | @stackalloc _ _ _ _ _ _ _ k₁ _ hbody hk =>
    intro Q E m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p _) m_out ∧ wpRoInd ro Γ₁ sfBotCodeSpec Q E (k₁ res) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          dr_wpRoInd_callsOk_conseq_aux hΓ (hk res (Tup.units _)) hc.2 m' hkr⟩
    have hsub := dr_wpRoInd_callsOk_conseq_aux hΓ (hbody p () done ()) hc.1 m_all
      (h p bs hal hlen hdisj m_all hm done hdone0)
    exact wpRoInd_mono (fun _ _ hr => hr) (fun _ _ _ _ hf => hf.elim) _ m_all hsub
  | jnz _ ht he =>
    intro Q E m ⟨h1, h2⟩
    exact ⟨fun c => dr_wpRoInd_callsOk_conseq_aux hΓ ht hc.1 m (h1 c),
      fun c => dr_wpRoInd_callsOk_conseq_aux hΓ he hc.2 m (h2 c)⟩
  | jump _ _ | ret _ | hlt => intro _ _ _ h; exact h
  | exit _ _ => cases hc
  | group hbs hk =>
    intro Q E m h Js hcl
    exact dr_wpRoInd_callsOk_conseq_aux hΓ (hk Js (Tup.units _)) hc.2 m
      (h Js (dr_closedRoInd_callsOk_conseq_aux hΓ (hbs Js (Tup.units _)) hc.1 hcl))

private theorem dr_closedRoInd_callsOk_conseq_aux {ro : RoState} {Γ₁ Γ₂ : Env}
    {allowed : List SigEntry} {rs : List Ty}
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P (fun _ _ _ _ => False)) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → bs₂.callsOk allowed [] →
      ∀ {Q : Post rs} {E : XPost} {Js : Tup Cont sig},
        ClosedRoInd ro Γ₂ sfBotCodeSpec Q (fun _ _ _ _ => False) bs₁ Js →
        ClosedRoInd ro Γ₁ sfBotCodeSpec Q E bs₁ Js := by
  intro G D sig bs₁ bs₂ hwfb hcb Q E Js hcl
  cases hwfb with
  | nil => trivial
  | cons hb hbs =>
    exact ⟨fun xs m hwp =>
        hcl.1 xs m (dr_wpRoInd_callsOk_conseq_aux hΓ (hb xs (Tup.units _)) hcb.1 m hwp),
      dr_closedRoInd_callsOk_conseq_aux hΓ hbs hcb.2 hcl.2⟩
end

attribute [local irreducible] sfCanonΓL1

private theorem dr_sublist_prefix_of_nodup {pre post callees : List Fn} {f : Fn}
    (hnd : ((pre ++ f :: post).map Fn.name).Nodup)
    (hsub : List.Sublist (callees ++ [f]) (pre ++ f :: post)) :
    List.Sublist callees pre := by
  induction pre generalizing callees with
  | nil =>
    cases callees with
    | nil => exact .slnil
    | cons c cs =>
      simp only [List.nil_append, List.map_cons, List.nodup_cons] at hnd
      cases hsub with
      | cons _ hsub' =>
        have hfMem : f ∈ post := hsub'.subset (List.mem_append_right _ List.mem_cons_self)
        exact False.elim (hnd.1 (List.mem_map_of_mem hfMem))
      | cons_cons _ hsub' =>
        have hfMem : f ∈ post := hsub'.subset (List.mem_append_right _ List.mem_cons_self)
        exact False.elim (hnd.1 (List.mem_map_of_mem hfMem))
  | cons p ps ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd
    cases callees with
    | nil => exact List.nil_sublist _
    | cons c cs =>
      simp only [List.cons_append] at hsub
      cases hsub with
      | cons _ hsub' => exact .cons p (ih hnd.2 hsub')
      | cons_cons _ hsub' => exact .cons_cons p (ih hnd.2 hsub')

/-- Single-function `Func.wpRoInd` step rule into `sfCanonΓL1 lkSfRtLiveMod ro` from a prefix
sublist of callees. -/
public theorem dr_sfCanonΓL1_has_of_sub_wpRoInd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn}
    (hSub : List.Sublist (callees ++ [f]) lkSfRtLiveMod.fns)
    (hwf : f.Wf)
    (hcalls : f.callsOk (callees.map Fn.sig) [])
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (sfCanonΓL1 lkSfRtLiveMod ro) sfBotCodeSpec f.body xs m Q
        (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hfMem : f ∈ lkSfRtLiveMod.fns := hSub.subset (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfMem
  have hndSp : ((pre ++ f :: post).map Fn.name).Nodup := hsp ▸ hnd
  have hCalSub : List.Sublist callees pre := dr_sublist_prefix_of_nodup hndSp (hsp ▸ hSub)
  have hndApp : (pre.map Fn.name ++ f.name :: post.map Fn.name).Nodup := by
    simpa [List.map_append] using hndSp
  have hnotPost : f.name ∉ post.map Fn.name :=
    (List.nodup_cons.mp (List.nodup_append.mp hndApp).2.1).1
  have hPreDisj : ∀ nm ∈ pre.map Fn.name, nm ∉ (f :: post).map Fn.name := fun nm hnm hm =>
    (List.nodup_append.mp hndApp).2.2 nm hnm nm hm rfl
  intro xs m Q X hs
  have hwp0 := hwp xs m Q (hxf xs m Q X _ hs)
  unfold sfCanonΓL1 at hwp0 ⊢
  rw [hsp] at hwp0 ⊢
  rw [foldFnEnv_append ro sfBotCodeSpec (fun _ _ _ _ _ _ _ _ h => h.elim)] at hwp0 ⊢
  rw [foldFnEnv_cons, foldFnEnv_eq_of_not_mem hnotPost]
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, dr_wpRoInd_callsOk_conseq_aux ?_
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units f.as)) hcalls m hwp0⟩
  intro g a b hmem y m0 P E hG
  have hgPre : g ∈ pre.map Fn.name := by
    obtain ⟨fg, hfg, hsig⟩ := List.mem_map.mp hmem
    have hnm : fg.name = g := congrArg Prod.fst hsig
    exact hnm ▸ List.mem_map_of_mem (hCalSub.subset hfg)
  rw [foldFnEnv_eq_of_not_mem (hPreDisj g hgPre)] at hG
  exact hG

/-- Direct `lkSfV2RoDisjSpec ro.mem S` introduction into `sfCanonΓL1 lkSfRtLiveMod ro` via
`dr_wp_and_noBad_to_wpRoInd`. -/
public theorem dr_sfCanonΓL1_has_of_sub_roLifted (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn}
    (hSub : List.Sublist (callees ++ [f]) lkSfRtLiveMod.fns)
    (hwf : f.Wf)
    (hcalls : f.callsOk (callees.map Fn.sig) [])
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hstep : ∀ xs m_mut Q, m_mut.inter ro.mem = ∅ → S xs m_mut Q (fun _ _ _ _ => False) →
      Func.wp (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)) f.body xs (m_mut.union ro.mem)
        (fun v m' => (Q v ⋆ Eq ro.mem) m') (fun _ _ _ _ => False) ∧
      wpNoBadStore ro.mem (f.body Val Cont xs) (m_mut.union ro.mem)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (lkSfV2RoDisjSpec ro.mem S) :=
  dr_sfCanonΓL1_has_of_sub_wpRoInd ro hnd hSub hwf hcalls
    (fun _ _ _ _ _ ⟨hd, hs⟩ => ⟨hd, hxf _ _ _ _ _ hs⟩)
    fun xs m_mut Q ⟨hd, hs⟩ =>
      let ⟨h1, h2⟩ := hstep xs m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r m') hd hs
      wpRoInd_mono (fun _ _ ⟨hq, hd'⟩ => hq hd') (fun _ _ _ _ hf => hf.elim) _ m_mut
        (dr_wp_and_noBad_to_wpRoInd hwf hd h1 h2)

private theorem dr_L1_of_db (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hf : f ∈ lkDecodeBridgeMod.fns) (hlive : sfIsLiveName f.name = true)
    {S : Spec f.as f.rs} (hDb : lkDecodeBridgeEnv.Has f.name S) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  fun xs m Q X hs => sfCanonΓL1_embeds_decodeBridge ro hnd f hf hlive xs m Q X X (hDb xs m Q X hs)

private theorem dr_roLifted_of_L1_disj {ro : RoState} {g : Sym} {a b : List Ty}
    {xs : Tup Val a} {m_mut : Mem 64} {Q : Post b}
    (hnotM : g ≠ "c0_mheap_malloc") (hnotS : g ≠ "lk_alloc_string")
    (hnotA : g ≠ "lk_sf_alloc_zero_u64s")
    (hd : m_mut.inter ro.mem = ∅)
    (h : sfCanonΓL1 lkSfRtLiveMod ro g a b xs m_mut (fun r m' => Q r (m'.union ro.mem))
      (fun _ _ _ _ => False)) :
    sfCanonΓL1 lkSfRtLiveMod ro g a b xs m_mut
      (fun r m' => m'.inter ro.mem = ∅ ∧ drCallAllocGuard ro.mem g a b xs r ∧
        Q r (m'.union ro.mem)) (fun _ _ _ _ => False) := by
  have h1 := sfCanonΓL1_preserves_roDisj ro h hd
  have hM : ∀ {f0 a0 b0 x0 m0} {Q1 Q2 : Post b0} {X0},
      sfCanonΓL1 lkSfRtLiveMod ro f0 a0 b0 x0 m0 Q1 X0 → (∀ r m', Q1 r m' → Q2 r m') →
      sfCanonΓL1 lkSfRtLiveMod ro f0 a0 b0 x0 m0 Q2 X0 := by
    intro f0 a0 b0 x0 m0 Q1 Q2 X0 h0 himp
    unfold sfCanonΓL1 at h0 ⊢
    generalize lkSfRtLiveMod.fns = fns at h0 ⊢
    have aux : ∀ (fs : List Fn) (Γ : Env),
        (∀ g a b y m P1 P2 E, Γ g a b y m P1 E → (∀ r m', P1 r m' → P2 r m') → Γ g a b y m P2 E) →
        ∀ g a b y m P1 P2 E, foldFnEnv ro sfBotCodeSpec Γ fs g a b y m P1 E →
          (∀ r m', P1 r m' → P2 r m') → foldFnEnv ro sfBotCodeSpec Γ fs g a b y m P2 E := by
      intro fs; induction fs with
      | nil => intro Γ hΓ g a b y m P1 P2 E h0' imp; exact hΓ g a b y m P1 P2 _ h0' imp
      | cons fn rest ih =>
        intro Γ hΓ; apply ih
        intro g a b y m P1 P2 E h0' imp
        dsimp only [extendFnEnv] at h0' ⊢
        by_cases hg : g = fn.name
        · rw [ite_eq_left hg] at h0' ⊢
          rcases h0' with ⟨rfl, rfl, hwp⟩
          exact ⟨rfl, rfl, wpRoInd_mono imp (fun _ _ _ _ hx => hx) _ m hwp⟩
        · rw [ite_eq_right hg] at h0' ⊢
          exact hΓ g a b y m P1 P2 _ h0' imp
    exact aux fns _ (fun _ _ _ _ _ _ _ _ h0' _ => h0'.elim) f0 a0 b0 x0 m0 Q1 Q2 X0 h0 himp
  exact hM h1 fun r m' ⟨hq, hd'⟩ =>
    ⟨hd', ⟨fun h => absurd h hnotM, fun h => absurd h hnotS, fun h => absurd h hnotA⟩, hq⟩

/-! ## 4. Lifting `DecodeBaseSpecs`, `lk_sf_{free,alloc,opt}`, & `LiveRoSpec`s into
`drRoLiftedEnv` -/

private theorem dr_L1_mono_post {ro : RoState} {g : Sym} {a b : List Ty}
    {xs : Tup Val a} {m : Mem 64} {Q1 Q2 : Post b} {X : XPost}
    (h0 : sfCanonΓL1 lkSfRtLiveMod ro g a b xs m Q1 X) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    sfCanonΓL1 lkSfRtLiveMod ro g a b xs m Q2 X := by
  unfold sfCanonΓL1 at h0 ⊢
  generalize lkSfRtLiveMod.fns = fns at h0 ⊢
  have aux : ∀ (fs : List Fn) (Γ : Env),
      (∀ g a b y m P1 P2 E, Γ g a b y m P1 E → (∀ r m', P1 r m' → P2 r m') → Γ g a b y m P2 E) →
      ∀ g a b y m P1 P2 E, foldFnEnv ro sfBotCodeSpec Γ fs g a b y m P1 E →
        (∀ r m', P1 r m' → P2 r m') → foldFnEnv ro sfBotCodeSpec Γ fs g a b y m P2 E := by
    intro fs; induction fs with
    | nil => intro Γ hΓ g a b y m P1 P2 E h0' imp; exact hΓ g a b y m P1 P2 _ h0' imp
    | cons fn rest ih =>
      intro Γ hΓ; apply ih
      intro g a b y m P1 P2 E h0' imp
      dsimp only [extendFnEnv] at h0' ⊢
      by_cases hg : g = fn.name
      · rw [ite_eq_left hg] at h0' ⊢
        rcases h0' with ⟨rfl, rfl, hwp⟩
        exact ⟨rfl, rfl, wpRoInd_mono imp (fun _ _ _ _ hx => hx) _ m hwp⟩
      · rw [ite_eq_right hg] at h0' ⊢
        exact hΓ g a b y m P1 P2 _ h0' imp
  exact aux fns _ (fun _ _ _ _ _ _ _ _ h0' _ => h0'.elim) g a b xs m Q1 Q2 X h0 himp

private theorem dr_rejoin_inv {roMem m_mut' mR mRmut : Mem 64} {rt : BitVec 64}
    {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop}
    (hd' : m_mut'.inter roMem = ∅) (hRm : R mR) (huR : mRmut.union roMem = mR)
    (hm' : (lkDecodeInv rt st roots ⋆ Eq mRmut) m_mut') :
    ((lkDecodeModelRo roMem).inv rt st roots ⋆ R) (m_mut'.union roMem) :=
  dr_sep_rejoin_ro hd' hRm huR hm'

private theorem dr_preserves_ro_of_base {roMem : Mem 64} {st st' : DecodeSt} {roots : Bag}
    (h : lkDecodeModel.PreservesRoots st st' roots) :
    (lkDecodeModelRo roMem).PreservesRoots st st' roots := h

private theorem dr_preservesExcept_ro_of_base {roMem : Mem 64} {st st' : DecodeSt}
    {roots : Bag} {p : BitVec 64}
    (h : lkDecodeModel.PreservesRootsExcept st st' roots p) :
    (lkDecodeModelRo roMem).PreservesRootsExcept st st' roots p := h

private theorem dr_mem_dbExtra {f : Fn} (h : f ∈ lkDecodeBridgeExtraFns) :
    f ∈ lkDecodeBridgeMod.fns :=
  List.mem_append_right _ h

private theorem dr_lift_ctor1 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hfa : f.as = [i64, i64]) (hfr : f.rs = [i64])
    (hf : f ∈ lkDecodeBridgeMod.fns) (hlive : sfIsLiveName f.name = true)
    (hnotM : f.name ≠ "c0_mheap_malloc") (hnotS : f.name ≠ "lk_alloc_string")
    (hnotA : f.name ≠ "lk_sf_alloc_zero_u64s")
    {Rel : LkDecVal → LkDecVal → Prop}
    (hDb : lkDecodeBridgeEnv.Has f.name (lkCtor1ObjSpec lkDecodeModel Rel)) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has f.name
      (lkCtor1ObjSpec (lkDecodeModelRo ro.mem) Rel) := by
  rintro ⟨rt, a, ⟨⟩⟩ m_full Q _ ⟨st, rest, inV, outV, R, hrel, hden, hm, hoom, hok⟩ _ m_mut rfl hd
  obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ :=
    dr_sep_split_ro hd hm (fun _ h => h.2)
  have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (lkCtor1ObjSpec lkDecodeModel Rel) :=
    fun xs m P E hs => by
      cases f with | mk nm as rs body =>
      dsimp only at hfa hfr; subst hfa hfr
      exact dr_L1_of_db ro hnd hf hlive hDb xs m P E hs
  refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
    (hL1 (rt, a, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
      ⟨st, rest, inV, outV, Eq mRmut, hrel, hden,
        sep_mono (fun _ h => h.1) hmMut,
        fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
          (dr_rejoin_inv hd' hRm huR hm'),
        fun res st' m' hne hpr hden' hm' hd' => hok res st' (m'.union ro.mem) hne
          (dr_preserves_ro_of_base hpr) hden' (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
  intro r m' ⟨hq, hd'⟩
  exact ⟨hd', ⟨fun h => absurd h hnotM, fun h => absurd h hnotS, fun h => absurd h hnotA⟩, hq hd'⟩

private theorem dr_lift_ctor2 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hfa : f.as = [i64, i64, i64]) (hfr : f.rs = [i64])
    (hf : f ∈ lkDecodeBridgeMod.fns) (hlive : sfIsLiveName f.name = true)
    (hnotM : f.name ≠ "c0_mheap_malloc") (hnotS : f.name ≠ "lk_alloc_string")
    (hnotA : f.name ≠ "lk_sf_alloc_zero_u64s")
    {Rel : LkDecVal → LkDecVal → LkDecVal → Prop}
    (hDb : lkDecodeBridgeEnv.Has f.name (lkCtor2ObjSpec lkDecodeModel Rel)) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has f.name
      (lkCtor2ObjSpec (lkDecodeModelRo ro.mem) Rel) := by
  rintro ⟨rt, a, b, ⟨⟩⟩ m_full Q _ ⟨st, rest, v1, v2, outV, R, hrel, h1, h2, hm, hoom, hok⟩
    _ m_mut rfl hd
  obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
  have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (lkCtor2ObjSpec lkDecodeModel Rel) :=
    fun xs m P E hs => by
      cases f with | mk nm as rs body =>
      dsimp only at hfa hfr; subst hfa hfr
      exact dr_L1_of_db ro hnd hf hlive hDb xs m P E hs
  refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
    (hL1 (rt, a, b, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
      ⟨st, rest, v1, v2, outV, Eq mRmut, hrel, h1, h2, sep_mono (fun _ h => h.1) hmMut,
        fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
          (dr_rejoin_inv hd' hRm huR hm'),
        fun res st' m' hne hpr hden' hm' hd' => hok res st' (m'.union ro.mem) hne
          (dr_preserves_ro_of_base hpr) hden' (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
  intro r m' ⟨hq, hd'⟩
  exact ⟨hd', ⟨fun h => absurd h hnotM, fun h => absurd h hnotS, fun h => absurd h hnotA⟩, hq hd'⟩

private theorem dr_lift_ctor3 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hfa : f.as = [i64, i64, i64, i64]) (hfr : f.rs = [i64])
    (hf : f ∈ lkDecodeBridgeMod.fns) (hlive : sfIsLiveName f.name = true)
    (hnotM : f.name ≠ "c0_mheap_malloc") (hnotS : f.name ≠ "lk_alloc_string")
    (hnotA : f.name ≠ "lk_sf_alloc_zero_u64s")
    {Rel : LkDecVal → LkDecVal → LkDecVal → LkDecVal → Prop}
    (hDb : lkDecodeBridgeEnv.Has f.name (lkCtor3ObjSpec lkDecodeModel Rel)) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has f.name
      (lkCtor3ObjSpec (lkDecodeModelRo ro.mem) Rel) := by
  rintro ⟨rt, a, b, c, ⟨⟩⟩ m_full Q _ ⟨st, rest, v1, v2, v3, outV, R, hrel, h1, h2, h3, hm, hoom,
    hok⟩ _ m_mut rfl hd
  obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
  have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (lkCtor3ObjSpec lkDecodeModel Rel) :=
    fun xs m P E hs => by
      cases f with | mk nm as rs body =>
      dsimp only at hfa hfr; subst hfa hfr
      exact dr_L1_of_db ro hnd hf hlive hDb xs m P E hs
  refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
    (hL1 (rt, a, b, c, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
      ⟨st, rest, v1, v2, v3, outV, Eq mRmut, hrel, h1, h2, h3, sep_mono (fun _ h => h.1) hmMut,
        fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
          (dr_rejoin_inv hd' hRm huR hm'),
        fun res st' m' hne hpr hden' hm' hd' => hok res st' (m'.union ro.mem) hne
          (dr_preserves_ro_of_base hpr) hden' (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
  intro r m' ⟨hq, hd'⟩
  exact ⟨hd', ⟨fun h => absurd h hnotM, fun h => absurd h hnotS, fun h => absurd h hnotA⟩, hq hd'⟩

private theorem dr_lift_ctor1U32 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hfa : f.as = [i64, i64, i32]) (hfr : f.rs = [i64])
    (hf : f ∈ lkDecodeBridgeMod.fns) (hlive : sfIsLiveName f.name = true)
    (hnotM : f.name ≠ "c0_mheap_malloc") (hnotS : f.name ≠ "lk_alloc_string")
    (hnotA : f.name ≠ "lk_sf_alloc_zero_u64s")
    {Rel : LkDecVal → BitVec 32 → LkDecVal → Prop}
    (hDb : lkDecodeBridgeEnv.Has f.name (lkCtor1U32ObjSpec lkDecodeModel Rel)) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has f.name
      (lkCtor1U32ObjSpec (lkDecodeModelRo ro.mem) Rel) := by
  rintro ⟨rt, a, fl, ⟨⟩⟩ m_full Q _ ⟨st, rest, inV, outV, R, hrel, hden, hm, hoom, hok⟩
    _ m_mut rfl hd
  obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
  have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (lkCtor1U32ObjSpec lkDecodeModel Rel) :=
    fun xs m P E hs => by
      cases f with | mk nm as rs body =>
      dsimp only at hfa hfr; subst hfa hfr
      exact dr_L1_of_db ro hnd hf hlive hDb xs m P E hs
  refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
    (hL1 (rt, a, fl, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
      ⟨st, rest, inV, outV, Eq mRmut, hrel, hden, sep_mono (fun _ h => h.1) hmMut,
        fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
          (dr_rejoin_inv hd' hRm huR hm'),
        fun res st' m' hne hpr hden' hm' hd' => hok res st' (m'.union ro.mem) hne
          (dr_preserves_ro_of_base hpr) hden' (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
  intro r m' ⟨hq, hd'⟩
  exact ⟨hd', ⟨fun h => absurd h hnotM, fun h => absurd h hnotS, fun h => absurd h hnotA⟩, hq hd'⟩

private theorem dr_lift_ctor3U32 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hfa : f.as = [i64, i64, i64, i64, i32]) (hfr : f.rs = [i64])
    (hf : f ∈ lkDecodeBridgeMod.fns) (hlive : sfIsLiveName f.name = true)
    (hnotM : f.name ≠ "c0_mheap_malloc") (hnotS : f.name ≠ "lk_alloc_string")
    (hnotA : f.name ≠ "lk_sf_alloc_zero_u64s")
    {Rel : LkDecVal → LkDecVal → LkDecVal → BitVec 32 → LkDecVal → Prop}
    (hDb : lkDecodeBridgeEnv.Has f.name (lkCtor3U32ObjSpec lkDecodeModel Rel)) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has f.name
      (lkCtor3U32ObjSpec (lkDecodeModelRo ro.mem) Rel) := by
  rintro ⟨rt, a, b, c, fl, ⟨⟩⟩ m_full Q _ ⟨st, rest, v1, v2, v3, outV, R, hrel, h1, h2, h3, hm,
    hoom, hok⟩ _ m_mut rfl hd
  obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
  have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (lkCtor3U32ObjSpec lkDecodeModel Rel) :=
    fun xs m P E hs => by
      cases f with | mk nm as rs body =>
      dsimp only at hfa hfr; subst hfa hfr
      exact dr_L1_of_db ro hnd hf hlive hDb xs m P E hs
  refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
    (hL1 (rt, a, b, c, fl, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
      ⟨st, rest, v1, v2, v3, outV, Eq mRmut, hrel, h1, h2, h3, sep_mono (fun _ h => h.1) hmMut,
        fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
          (dr_rejoin_inv hd' hRm huR hm'),
        fun res st' m' hne hpr hden' hm' hd' => hok res st' (m'.union ro.mem) hne
          (dr_preserves_ro_of_base hpr) hden' (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
  intro r m' ⟨hq, hd'⟩
  exact ⟨hd', ⟨fun h => absurd h hnotM, fun h => absurd h hnotS, fun h => absurd h hnotA⟩, hq hd'⟩

private theorem dr_lift_ctor4U32 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hfa : f.as = [i64, i64, i64, i64, i64, i32]) (hfr : f.rs = [i64])
    (hf : f ∈ lkDecodeBridgeMod.fns) (hlive : sfIsLiveName f.name = true)
    (hnotM : f.name ≠ "c0_mheap_malloc") (hnotS : f.name ≠ "lk_alloc_string")
    (hnotA : f.name ≠ "lk_sf_alloc_zero_u64s")
    {Rel : LkDecVal → LkDecVal → LkDecVal → LkDecVal → BitVec 32 → LkDecVal → Prop}
    (hDb : lkDecodeBridgeEnv.Has f.name (lkCtor4U32ObjSpec lkDecodeModel Rel)) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has f.name
      (lkCtor4U32ObjSpec (lkDecodeModelRo ro.mem) Rel) := by
  rintro ⟨rt, a, b, c, d, fl, ⟨⟩⟩ m_full Q _ ⟨st, rest, v1, v2, v3, v4, outV, R, hrel, h1, h2, h3,
    h4, hm, hoom, hok⟩ _ m_mut rfl hd
  obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
  have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (lkCtor4U32ObjSpec lkDecodeModel Rel) :=
    fun xs m P E hs => by
      cases f with | mk nm as rs body =>
      dsimp only at hfa hfr; subst hfa hfr
      exact dr_L1_of_db ro hnd hf hlive hDb xs m P E hs
  refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
    (hL1 (rt, a, b, c, d, fl, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
      ⟨st, rest, v1, v2, v3, v4, outV, Eq mRmut, hrel, h1, h2, h3, h4,
        sep_mono (fun _ h => h.1) hmMut,
        fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
          (dr_rejoin_inv hd' hRm huR hm'),
        fun res st' m' hne hpr hden' hm' hd' => hok res st' (m'.union ro.mem) hne
          (dr_preserves_ro_of_base hpr) hden' (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
  intro r m' ⟨hq, hd'⟩
  exact ⟨hd', ⟨fun h => absurd h hnotM, fun h => absurd h hnotS, fun h => absurd h hnotA⟩, hq hd'⟩

private theorem dr_lift_constScalar (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hfa : f.as = []) (hfr : f.rs = [i64])
    (hf : f ∈ lkDecodeBridgeMod.fns) (hlive : sfIsLiveName f.name = true)
    (hnotM : f.name ≠ "c0_mheap_malloc") (hnotS : f.name ≠ "lk_alloc_string")
    (hnotA : f.name ≠ "lk_sf_alloc_zero_u64s") {v : BitVec 64}
    (hDb : lkDecodeBridgeEnv.Has f.name (lkConstScalarSpec v)) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has f.name (lkConstScalarSpec v) := by
  rintro ⟨⟩ m_full Q _ hq _ m_mut rfl hd
  have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (lkConstScalarSpec v) :=
    fun xs m P E hs => by
      cases f with | mk nm as rs body =>
      dsimp only at hfa hfr; subst hfa hfr
      exact dr_L1_of_db ro hnd hf hlive hDb xs m P E hs
  exact dr_roLifted_of_L1_disj hnotM hnotS hnotA hd (hL1 () m_mut _ _ hq)

private theorem dr_mem_cons_self {a : Fn} {as : List Fn} : a ∈ a :: as := List.mem_cons_self
private theorem dr_mem_cons_of_mem {a b : Fn} {as : List Fn} (h : a ∈ as) : a ∈ b :: as :=
  List.mem_cons_of_mem b h

meta partial def drBuildMemInList (targetNm : Lean.Name) (target : Lean.Expr)
    (listExpr : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e := listExpr.consumeMData
  if let .const nm _ := e then
    let some ci := (← Lean.getEnv).find? nm | throwError "dr_db_extra: unknown {nm}"
    let some val := ci.value? | throwError "dr_db_extra: opaque {nm}"
    return ← drBuildMemInList targetNm target val
  if let .letE _ _ v b _ := e then
    return ← drBuildMemInList targetNm target (b.instantiate1 v)
  match e.getAppFnArgs with
  | (``List.cons, #[_, hd, tl]) =>
    if hd.consumeMData.isConstOf targetNm then
      return Lean.mkApp2 (.const ``dr_mem_cons_self []) hd tl
    else
      let rest ← drBuildMemInList targetNm target tl
      return Lean.mkApp4 (.const ``dr_mem_cons_of_mem []) target hd tl rest
  | _ => throwError "dr_db_extra: {targetNm} not found in list (at {e.getAppFn})"

local elab "dr_db_extra" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let goalTy ← Lean.Meta.whnfR (← goal.getType)
  let args := goalTy.getAppArgs
  if !goalTy.isAppOf ``Membership.mem || args.size < 5 then
    throwError "dr_db_extra: expected Membership.mem goal, got {goalTy}"
  let target := args[4]!.consumeMData
  let some targetNm := target.constName?
    | throwError "dr_db_extra: expected const target, got {target}"
  let pf ← drBuildMemInList targetNm target (.const ``lkDecodeBridgeExtraFns [])
  goal.assign (Lean.mkApp2 (.const ``dr_mem_dbExtra []) target pf)

private def drNeededLiveNames : List String :=
  [ "c0_mheap_malloc", "c0_mheap_free", "lk_inc", "lk_dec", "lk_alloc_string"
  , "lk_nat_from_u64", "lk_alloc_mpz_limbs", "lk_list_nil", "lk_list_cons"
  , "lk_name_anon", "lk_name_mk_str", "lk_name_mk_num"
  , "lk_level_zero", "lk_level_mk_succ", "lk_level_mk_max_raw", "lk_level_mk_imax_raw"
  , "lk_level_mk_param", "lk_lit_mk_nat", "lk_lit_mk_str"
  , "lk_expr_mk_bvar", "lk_expr_mk_sort", "lk_expr_mk_const", "lk_expr_mk_app"
  , "lk_expr_mk_lam", "lk_expr_mk_forall", "lk_expr_mk_let", "lk_expr_mk_lit"
  , "lk_expr_mk_mdata", "lk_expr_mk_proj"
  , "lk_rh_opaque", "lk_rh_abbrev", "lk_rh_mk_regular", "lk_cval_mk", "lk_ax_val_mk"
  , "lk_defn_val_mk", "lk_thm_val_mk", "lk_ctor_decl_mk", "lk_indtype_mk"
  , "lk_decl_mk_ax", "lk_decl_mk_defn", "lk_decl_mk_thm", "lk_decl_quot", "lk_decl_mk_induct"
  , "lk_sf_alloc_zero_u64s", "lk_sf_opt_table_get"
  , "lk_quot_val_mk", "lk_cinfo_mk_defn", "lk_cinfo_mk_thm", "lk_cinfo_mk_quot"
  , "lk_cinfo_mk_induct", "lk_cinfo_mk_ctor"
  , "lk_induct_val_mk", "lk_induct_val_finish", "lk_ctor_val_mk", "lk_ctor_val_set_unsafe" ]

private theorem dr_neededLive_all : (drNeededLiveNames.all sfIsLiveName) = true := by t_kernel_rfl

private theorem dr_live_of_needed {nm : String} (h : drNeededLiveNames.contains nm = true) :
    sfIsLiveName nm = true :=
  List.all_eq_true.mp dr_neededLive_all nm (List.contains_iff_mem.mp h)

local macro "dr_is_live" : tactic =>
  `(tactic| exact dr_live_of_needed rfl)

/-- Full `43/43` `DecodeBaseSpecs (lkDecodeModelRo ro.mem)` discharge in
`drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)`. -/
public theorem dr_roLiftedEnv_decodeBaseSpecs (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    DecodeBaseSpecs (lkDecodeModelRo ro.mem) (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)) := by
  have hB := lkDecodeBaseSpecs
  have hMalMem : LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0_mheap_malloc ∈
      lkDecodeBridgeMod.fns := List.mem_append_left _ (by
    rw [LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0MultiHeapMod_fns]
    apply List.mem_append_right
    dsimp only [LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0_mheap_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hFreeMem : LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0_mheap_free ∈
      lkDecodeBridgeMod.fns := List.mem_append_left _ (by
    rw [LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0MultiHeapMod_fns]
    apply List.mem_append_right
    dsimp only [LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0_mheap_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMal : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "c0_mheap_malloc"
      (mheapMallocObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, sz, ⟨⟩⟩ m_full Q _ ⟨hpos, st, roots, R, hm, hoom, hok⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 := dr_L1_of_db ro hnd hMalMem (by dr_is_live) hB.hMal
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, sz, ()) m_mut
        (fun r m' => m'.inter ro.mem = ∅ →
          (r.1 = 0#64 ∨ drNotInRo ro.mem r.1 sz.toNat) ∧ Q r (m'.union ro.mem)) _
        ⟨hpos, st, roots, Eq mRmut, sep_mono (fun _ h => h.1) hmMut,
          fun st' m' hpr hm' hd' => ⟨Or.inl rfl, hoom st' (m'.union ro.mem)
            (dr_preserves_ro_of_base hpr) (dr_rejoin_inv hd' hRm huR hm')⟩,
          fun p st' tok m' hne hpr hrl hfresh hm' hd' => by
            dsimp only [lkDecodeModel] at hm'
            have hnotP : drNotInRo ro.mem p sz.toNat :=
              dr_region_not_mem_ro hd' (by fperm hm')
            have hmRej := dr_sep_rejoin_ro hd' hRm huR (by fperm hm' :
              ((lkDecodeInv rt st' roots ⋆ region p sz.toNat ⋆ lkDecodeRawSlack p sz.toNat tok) ⋆
                Eq mRmut) m')
            obtain ⟨mA, mR', huA, hdA, ⟨hmA, hdA0⟩, hRm'⟩ := sep_iff.mp hmRej
            obtain ⟨mIS, mSl, huIS, hdIS, hmIS, hSl⟩ := sep_iff.mp hmA
            obtain ⟨mI, mReg, huI, hdI, hI, hReg⟩ := sep_iff.mp hmIS
            have hdI0 : mI.inter ro.mem = ∅ := by
              rw [dr_mem_inter_empty_iff]; intro a ha
              exact dr_mem_inter_empty_iff.mp hdA0 a (by
                rw [← huIS, ← huI, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
                    ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (Or.inl ha))
            have hdSl0 : mSl.inter ro.mem = ∅ := by
              rw [dr_mem_inter_empty_iff]; intro a ha
              exact dr_mem_inter_empty_iff.mp hdA0 a (by
                rw [← huIS, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr ha)
            have hmFin : ((lkDecodeModelRo ro.mem).inv rt st' roots ⋆ region p sz.toNat ⋆
                (lkDecodeModelRo ro.mem).rawSlack p sz.toNat tok ⋆ R) (m'.union ro.mem) := by
              have h1 : (((lkDecodeModelRo ro.mem).inv rt st' roots ⋆ region p sz.toNat ⋆
                  (lkDecodeModelRo ro.mem).rawSlack p sz.toNat tok) ⋆ R) (m'.union ro.mem) :=
                sep_iff.mpr ⟨mA, mR', huA, hdA,
                  sep_iff.mpr ⟨mIS, mSl, huIS, hdIS,
                    sep_iff.mpr ⟨mI, mReg, huI, hdI, ⟨hI, hdI0⟩, hReg⟩, ⟨hSl, hdSl0, hnotP⟩⟩, hRm'⟩
              fperm h1
            exact ⟨Or.inr hnotP, hok p st' tok (m'.union ro.mem) hne hpr
              hrl hfresh hmFin⟩⟩) hd) ?_
    rintro ⟨r, ⟨⟩⟩ m' ⟨hq, hd'⟩
    obtain ⟨hguard, hq'⟩ := hq hd'
    exact ⟨hd', ⟨fun _ ha hb => by cases ha; cases hb; exact hguard,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, hq'⟩
  have hFree : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "c0_mheap_free"
      (mheapFreeObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, p, ⟨⟩⟩ m_full Q _ ⟨st, roots, sz, tok, R, hrl, hm, hk⟩ _ m_mut rfl hd
    have hnotP : drNotInRo ro.mem p sz :=
      dr_rawSlack_notInRo (tok := tok) (m := m_mut.union ro.mem) (by framecalc using hm)
    have hm1 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆ region p sz ⋆
        (lkDecodeModelRo ro.mem).rawSlack p sz tok) ⋆ R) (m_mut.union ro.mem) := by fperm hm
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm1 (fun _ h =>
      dr_disj_of_sep (fun _ h1 => dr_disj_of_sep (fun _ h2 => h2.2)
        (fun _ h3 => dr_disj_of_region_notInRo hnotP h3) h1) (fun _ h4 => h4.2.1) h)
    have hL1 := dr_L1_of_db ro hnd hFreeMem (by dr_is_live) hB.hFree
    have hmMut' : (lkDecodeInv rt st roots ⋆ region p sz ⋆ lkDecodeRawSlack p sz tok ⋆
        Eq mRmut) m_mut := by
      have h0 : ((lkDecodeInv rt st roots ⋆ region p sz ⋆ lkDecodeRawSlack p sz tok) ⋆
          Eq mRmut) m_mut :=
        sep_mono (fun _ h => sep_mono (fun _ h1 => sep_mono (fun _ h2 => h2.1) h1)
          (sep_mono_r (fun _ h4 => h4.1) h)) hmMut
      fperm h0
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, p, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨st, roots, sz, tok, Eq mRmut, hrl, hmMut',
          fun st' m' hpr hm' hd' => hk st' (m'.union ro.mem)
            (dr_preservesExcept_ro_of_base hpr) (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hInc : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_inc"
      (lkIncObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨o, ⟨⟩⟩ m_full Q _ ⟨rt, st, roots, R, hpos, hm, hk⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 := dr_L1_of_db ro hnd (f := Runtime.LeanObj.lk_inc) (by dr_db_extra)
      (by dr_is_live) hB.hInc
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (o, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨rt, st, roots, Eq mRmut, hpos, sep_mono (fun _ h => h.1) hmMut,
          fun st' m' hpr hm' hd' => hk st' (m'.union ro.mem)
            (dr_preserves_ro_of_base hpr) (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hDec : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_dec"
      (lkDecObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, o, ⟨⟩⟩ m_full Q _ ⟨st, rest, R, hm, hk⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 := dr_L1_of_db ro hnd (f := Runtime.LeanObj.lk_dec) (by dr_db_extra)
      (by dr_is_live) hB.hDec
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, o, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨st, rest, Eq mRmut, sep_mono (fun _ h => h.1) hmMut,
          fun rc st' ex m' hpr hm' hd' => hk rc st' ex (m'.union ro.mem)
            (dr_preserves_ro_of_base hpr) (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hAllocStr : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_alloc_string"
      (lkAllocStringObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, sz, cap, utf8Len, ⟨⟩⟩ m_full Q _ ⟨strBs, st, roots, R, hsz, hcap, hutf, hlen, hm,
      hoom, hok⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 := dr_L1_of_db ro hnd (f := Runtime.LeanObj.lk_alloc_string) (by dr_db_extra)
      (by dr_is_live) hB.hAllocStr
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, sz, cap, utf8Len, ()) m_mut
        (fun r m' => m'.inter ro.mem = ∅ →
          (r.1 = 0#64 ∨ drNotInRo ro.mem (r.1 + 32#64) sz.toNat) ∧ Q r (m'.union ro.mem)) _
        ⟨strBs, st, roots, Eq mRmut, hsz, hcap, hutf, hlen, sep_mono (fun _ h => h.1) hmMut,
          fun st' ex m' hpr hm' hd' => ⟨Or.inl rfl, hoom st' ex (m'.union ro.mem)
            (dr_preserves_ro_of_base hpr) (dr_rejoin_inv hd' hRm huR hm')⟩,
          fun s P m' hne hm' hfin hd' => by
            have hszNat : sz.toNat = strBs.length + 1 := by
              rw [hsz, BitVec.toNat_ofNat]; omega
            have hnotS : drNotInRo ro.mem (s + 32#64) sz.toNat :=
              hszNat ▸ dr_region_not_mem_ro hd' (by fperm hm')
            let P_ro : Mem 64 → Prop := fun mP => P mP ∧ mP.inter ro.mem = ∅
            have hmRej := dr_sep_rejoin_ro hd' hRm huR (by fperm hm' :
              ((region (s + 32#64) (strBs.length + 1) ⋆ P) ⋆ Eq mRmut) m')
            obtain ⟨mRP, mR', huRP, hdRP, ⟨hmRP, hdRP0⟩, hRm'⟩ := sep_iff.mp hmRej
            obtain ⟨mReg, mP, huReg, hdReg, hReg, hP⟩ := sep_iff.mp hmRP
            have hdP0 : mP.inter ro.mem = ∅ := by
              rw [dr_mem_inter_empty_iff]; intro a ha
              exact dr_mem_inter_empty_iff.mp hdRP0 a (by
                rw [← huReg, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr ha)
            have hm'Full :
                (region (s + 32#64) (strBs.length + 1) ⋆ P_ro ⋆ R) (m'.union ro.mem) := by
              have h1 : ((region (s + 32#64) (strBs.length + 1) ⋆ P_ro) ⋆ R) (m'.union ro.mem) :=
                sep_iff.mpr ⟨mRP, mR', huRP, hdRP,
                  sep_iff.mpr ⟨mReg, mP, huReg, hdReg, hReg, ⟨hP, hdP0⟩⟩, hRm'⟩
              fperm h1
            refine ⟨Or.inr hnotS, hok s P_ro (m'.union ro.mem) hne hm'Full ?_⟩
            intro R2 m'' hm''
            obtain ⟨mBP, mR2, hu2, hd2, hBP, hR2⟩ := sep_iff.mp (by fperm hm'' :
              ((bytes (s + 32#64) (strBs ++ [0]) ⋆ P_ro) ⋆ R2) m'')
            obtain ⟨mB, mP2, huB, hdB, hB2, ⟨hP2, hdP2⟩⟩ := sep_iff.mp hBP
            have hdB2 : mB.inter ro.mem = ∅ :=
              dr_disj_of_bytes_notInRo (by simpa [hszNat] using hnotS) hB2
            have hdBP : mBP.inter ro.mem = ∅ := by
              rw [dr_mem_inter_empty_iff]; intro a ha
              rw [← huB, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha
              exact ha.elim (dr_mem_inter_empty_iff.mp hdB2 a) (dr_mem_inter_empty_iff.mp hdP2 a)
            obtain ⟨st', hpr', hden', hmInv''⟩ := hfin (Eq mR2) m'' (by
              have h1 : ((bytes (s + 32#64) (strBs ++ [0]) ⋆ P) ⋆ Eq mR2) m'' :=
                sep_iff.mpr ⟨mBP, mR2, hu2, hd2,
                  sep_iff.mpr ⟨mB, mP2, huB, hdB, hB2, hP2⟩, rfl⟩
              fperm h1)
            obtain ⟨mI', mR2', huI', hdI', hI', rfl⟩ := sep_iff.mp hmInv''
            have hEqI : mI' = mBP := dr_eq_cancel_right hdI' hd2 (huI'.trans hu2.symm)
            subst hEqI
            exact ⟨st', dr_preserves_ro_of_base hpr', hden',
              sep_iff.mpr ⟨mI', mR2, hu2, hd2, ⟨hI', hdBP⟩, hR2⟩⟩⟩) hd) ?_
    rintro ⟨r, ⟨⟩⟩ m' ⟨hq, hd'⟩
    obtain ⟨hguard, hq'⟩ := hq hd'
    exact ⟨hd', ⟨fun h => absurd h (by decide),
      fun _ ha hb => by cases ha; cases hb; exact hguard, fun h => absurd h (by decide)⟩, hq'⟩
  have hNatU64 : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_nat_from_u64"
      (lkNatFromU64ObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, n, ⟨⟩⟩ m_full Q _ ⟨st, roots, R, hm, hoom, hok⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 := dr_L1_of_db ro hnd (f := Runtime.MpzBridge.lk_nat_from_u64) (by dr_db_extra)
      (by dr_is_live) hB.hNatU64
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, n, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨st, roots, Eq mRmut, sep_mono (fun _ h => h.1) hmMut,
          fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
            (dr_rejoin_inv hd' hRm huR hm'),
          fun res st' m' hne hpr hden hm' hd' => hok res st' (m'.union ro.mem) hne
            (dr_preserves_ro_of_base hpr) hden (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hMpzLimbs : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_alloc_mpz_limbs"
      (lkAllocMpzLimbsObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, src, nl, ⟨⟩⟩ m_full Q _ ⟨ws, st, roots, R, hlen, hpos, hle, hm, hoom, hok⟩
      hpre m_mut rfl hd
    have hnotSrc : drNotInRo ro.mem src (ws.length * 8) := hlen ▸ hpre.2.2.2.2.2.2.2.2.2.1 rfl rfl
    have hm1 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆ array64 src ws) ⋆ R)
        (m_mut.union ro.mem) := by fperm hm
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm1
      (fun _ => dr_disj_of_sep (fun _ h => h.2) (fun _ h => dr_disj_of_array64_notInRo hnotSrc h))
    have hL1 := dr_L1_of_db ro hnd (f := Runtime.MpzBridge.lk_alloc_mpz_limbs) (by dr_db_extra)
      (by dr_is_live) hB.hMpzLimbs
    have hmMut' : (lkDecodeInv rt st roots ⋆ array64 src ws ⋆ Eq mRmut) m_mut := by
      have h0 : ((lkDecodeInv rt st roots ⋆ array64 src ws) ⋆ Eq mRmut) m_mut :=
        sep_mono (fun _ h => sep_mono (fun _ h1 => h1.1) h) hmMut
      fperm h0
    have hRejArr : ∀ {st' : DecodeSt} {roots' : Bag} {m' : Mem 64}, m'.inter ro.mem = ∅ →
        (lkDecodeInv rt st' roots' ⋆ array64 src ws ⋆ Eq mRmut) m' →
        ((lkDecodeModelRo ro.mem).inv rt st' roots' ⋆ array64 src ws ⋆ R) (m'.union ro.mem) := by
      intro st' roots' m' hd' hm'
      have h1 := dr_sep_rejoin_ro hd' hRm huR (by fperm hm' :
        ((lkDecodeInv rt st' roots' ⋆ array64 src ws) ⋆ Eq mRmut) m')
      obtain ⟨mIA, mR', huIA, hdIA, ⟨hmIA, hdIA0⟩, hRm'⟩ := sep_iff.mp h1
      obtain ⟨mI, mA, huI, hdI, hI, hA⟩ := sep_iff.mp hmIA
      have hdI0 : mI.inter ro.mem = ∅ := by
        rw [dr_mem_inter_empty_iff]; intro a ha
        exact dr_mem_inter_empty_iff.mp hdIA0 a (by
          rw [← huI, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha)
      have h2 : (((lkDecodeModelRo ro.mem).inv rt st' roots' ⋆ array64 src ws) ⋆ R)
          (m'.union ro.mem) :=
        sep_iff.mpr ⟨mIA, mR', huIA, hdIA,
          sep_iff.mpr ⟨mI, mA, huI, hdI, ⟨hI, hdI0⟩, hA⟩, hRm'⟩
      fperm h2
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, src, nl, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨ws, st, roots, Eq mRmut, hlen, hpos, hle, hmMut',
          fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
            (hRejArr hd' hm'),
          fun res st' m' hne hpr hden hm' hd' => hok res st' (m'.union ro.mem) hne
            (dr_preserves_ro_of_base hpr) hden (hRejArr hd' hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hRhReg : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_rh_mk_regular"
      (lkRhRegularObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, hh, ⟨⟩⟩ m_full Q _ ⟨st, roots, R, hm, hoom, hok⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 := dr_L1_of_db ro hnd (f := Env.Decl.lk_rh_mk_regular) (by dr_db_extra)
      (by dr_is_live) hB.hRhRegular
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, hh, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨st, roots, Eq mRmut, sep_mono (fun _ h => h.1) hmMut,
          fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
            (dr_rejoin_inv hd' hRm huR hm'),
          fun res st' m' hne hpr hden hm' hd' => hok res st' (m'.union ro.mem) hne
            (dr_preserves_ro_of_base hpr) hden (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hDefnVal : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_defn_val_mk"
      (lkDefnValMkObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, cv, val, hints, saf, all, ⟨⟩⟩ m_full Q _
      ⟨st, rest, cvM, valM, hM, allM, R, h1, h2, h3, h4, hm, hoom, hok⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 := dr_L1_of_db ro hnd (f := Env.Decl.lk_defn_val_mk) (by dr_db_extra)
      (by dr_is_live) hB.hDefnValMk
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, cv, val, hints, saf, all, ()) m_mut
        (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨st, rest, cvM, valM, hM, allM, Eq mRmut, h1, h2, h3, h4, sep_mono (fun _ h => h.1) hmMut,
          fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
            (dr_rejoin_inv hd' hRm huR hm'),
          fun res st' m' hne hpr hden hm' hd' => hok res st' (m'.union ro.mem) hne
            (dr_preserves_ro_of_base hpr) hden (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  exact
    { hMal := hMal, hFree := hFree, hInc := hInc, hDec := hDec, hAllocStr := hAllocStr
      hNatU64 := hNatU64, hMpzLimbs := hMpzLimbs
      hListNil := dr_lift_constScalar ro hnd (f := Core.Level.lk_list_nil) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hListNil
      hListCons := dr_lift_ctor2 ro hnd (f := Core.Level.lk_list_cons) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hListCons
      hNameAnon := dr_lift_constScalar ro hnd (f := Core.Name.lk_name_anon) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hNameAnon
      hNameStr := dr_lift_ctor2 ro hnd (f := Core.Name.lk_name_mk_str) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hNameStr
      hNameNum := dr_lift_ctor2 ro hnd (f := Core.Name.lk_name_mk_num) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hNameNum
      hLvlZero := dr_lift_constScalar ro hnd (f := Core.Level.lk_level_zero) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hLvlZero
      hLvlSucc := dr_lift_ctor1 ro hnd (f := Core.Level.lk_level_mk_succ) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hLvlSucc
      hLvlMax := dr_lift_ctor2 ro hnd (f := Core.Level.lk_level_mk_max_raw) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hLvlMax
      hLvlImax := dr_lift_ctor2 ro hnd (f := Core.Level.lk_level_mk_imax_raw) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hLvlImax
      hLvlParam := dr_lift_ctor1 ro hnd (f := Core.Level.lk_level_mk_param) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hLvlParam
      hLitNat := dr_lift_ctor1 ro hnd (f := Core.Expr.lk_lit_mk_nat) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hLitNat
      hLitStr := dr_lift_ctor1 ro hnd (f := Core.Expr.lk_lit_mk_str) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hLitStr
      hExprBvar := dr_lift_ctor1 ro hnd (f := Core.Expr.lk_expr_mk_bvar) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprBvar
      hExprSort := dr_lift_ctor1 ro hnd (f := Core.Expr.lk_expr_mk_sort) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprSort
      hExprConst := dr_lift_ctor2 ro hnd (f := Core.Expr.lk_expr_mk_const) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprConst
      hExprApp := dr_lift_ctor2 ro hnd (f := Core.Expr.lk_expr_mk_app) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprApp
      hExprLam := dr_lift_ctor3U32 ro hnd (f := Core.Expr.lk_expr_mk_lam) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprLam
      hExprForall := dr_lift_ctor3U32 ro hnd (f := Core.Expr.lk_expr_mk_forall) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprForall
      hExprLet := dr_lift_ctor4U32 ro hnd (f := Core.Expr.lk_expr_mk_let) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprLet
      hExprLit := dr_lift_ctor1 ro hnd (f := Core.Expr.lk_expr_mk_lit) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprLit
      hExprMdata := dr_lift_ctor2 ro hnd (f := Core.Expr.lk_expr_mk_mdata) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprMdata
      hExprProj := dr_lift_ctor3 ro hnd (f := Core.Expr.lk_expr_mk_proj) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hExprProj
      hRhOpaque := dr_lift_constScalar ro hnd (f := Env.Decl.lk_rh_opaque) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hRhOpaque
      hRhAbbrev := dr_lift_constScalar ro hnd (f := Env.Decl.lk_rh_abbrev) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hRhAbbrev
      hRhRegular := hRhReg
      hCvalMk := dr_lift_ctor3 ro hnd (f := Env.Decl.lk_cval_mk) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hCvalMk
      hAxValMk := dr_lift_ctor1U32 ro hnd (f := Env.Decl.lk_ax_val_mk) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hAxValMk
      hDefnValMk := hDefnVal
      hThmValMk := dr_lift_ctor3 ro hnd (f := Env.Decl.lk_thm_val_mk) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hThmValMk
      hCtorDeclMk := dr_lift_ctor2 ro hnd (f := Env.Decl.lk_ctor_decl_mk) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hCtorDeclMk
      hIndtypeMk := dr_lift_ctor3 ro hnd (f := Env.Decl.lk_indtype_mk) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hIndtypeMk
      hDeclAx := dr_lift_ctor1 ro hnd (f := Env.Decl.lk_decl_mk_ax) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hDeclAx
      hDeclDefn := dr_lift_ctor1 ro hnd (f := Env.Decl.lk_decl_mk_defn) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hDeclDefn
      hDeclThm := dr_lift_ctor1 ro hnd (f := Env.Decl.lk_decl_mk_thm) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hDeclThm
      hDeclQuot := dr_lift_constScalar ro hnd (f := Env.Decl.lk_decl_quot) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hDeclQuot
      hDeclInduct := dr_lift_ctor3U32 ro hnd (f := Env.Decl.lk_decl_mk_induct) rfl rfl
        (by dr_db_extra) (by dr_is_live) (by decide) (by decide) (by decide) hB.hDeclInduct }

/-- `roMem`-disjoint linear `lk_induct_val_mk` spec on `lkDecodeModelRo roMem`. -/
@[expose] public def lkInductValMkLiveRoSpec (roMem : Mem 64) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cv, np, ni, all, cts, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (cvM : LkConstantVal) (npM niM : Nat)
      (allM ctsM : List LkName) (R : Mem 64 → Prop),
      lkDecodeDenNz st cv (.cval cvM) ∧ lkDecodeDenNz st np (.nat npM) ∧
      lkDecodeDenNz st ni (.nat niM) ∧ lkDecodeDenNz st all (.nameList allM) ∧
      lkDecodeDenNz st cts (.nameList ctsM) ∧
      ((lkDecodeModelRo roMem).inv rt st (bagAdd (bagSingle cv) (bagAdd (bagSingle np)
        (bagAdd (bagSingle ni) (bagAdd (bagSingle all) (bagAdd (bagSingle cts) rest))))) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        (lkDecodeModelRo roMem).PreservesRoots st st' rest →
        ((lkDecodeModelRo roMem).inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → (lkDecodeModelRo roMem).PreservesRoots st st' rest →
        LkInductValPartialLive st'.1 res cvM npM niM allM ctsM →
        ((lkDecodeModelRo roMem).inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

/-- `roMem`-disjoint linear `lk_induct_val_finish` spec on `lkDecodeModelRo roMem`. -/
@[expose] public def lkInductValFinishLiveRoSpec (roMem : Mem 64) :
    Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, o, nn, fl, ()) m Q _ =>
    if o = 0#64 then
      ∃ (st : DecodeSt) (rest : Bag) (R : Mem 64 → Prop),
        ((lkDecodeModelRo roMem).inv rt st (bagAdd (bagSingle nn) rest) ⋆ R) m ∧
        ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
          (lkDecodeModelRo roMem).PreservesRoots st st' rest →
          ((lkDecodeModelRo roMem).inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m'
    else
      ∃ (st : DecodeSt) (rest : Bag) (cv : LkConstantVal) (np ni nnM : Nat)
        (all cts : List LkName) (R : Mem 64 → Prop),
        LkInductValPartialLive st.1 o cv np ni all cts ∧
        lkDecodeDenNz st nn (.nat nnM) ∧
        ((lkDecodeModelRo roMem).inv rt st (bagAdd (bagSingle o) (bagAdd (bagSingle nn) rest)) ⋆
          R) m ∧
        ∀ (st' : DecodeSt) (m' : Mem 64),
          (lkDecodeModelRo roMem).PreservesRoots st st' rest →
          let f := fl.toNat
          let iv : LkInductiveVal :=
            { toConstantVal := cv, numParams := np, numIndices := ni, all := all, ctors := cts
            , numNested := nnM
            , isRec := (f &&& 1) != 0, isUnsafe := (f &&& 2) != 0
            , isImpredicative := (f &&& 4) != 0, isK := (f &&& 8) != 0
            , hasProjections := (f &&& 16) != 0, hasEta := (f &&& 32) != 0
            , hasLargeElim := (f &&& 64) != 0, isReflexive := false }
          lkDecodeDenNz st' o (.inductVal iv) →
          ((lkDecodeModelRo roMem).inv rt st' (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m'

/-- `roMem`-disjoint linear `lk_ctor_val_mk` spec on `lkDecodeModelRo roMem`. -/
@[expose] public def lkCtorValMkLiveRoSpec (roMem : Mem 64) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cv, ind, cidx, np, nf, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (cvM : LkConstantVal) (indM : LkName)
      (cidxM npM nfM : Nat) (R : Mem 64 → Prop),
      lkDecodeDenNz st cv (.cval cvM) ∧ lkDecodeDenNz st ind (.name indM) ∧
      lkDecodeDenNz st cidx (.nat cidxM) ∧ lkDecodeDenNz st np (.nat npM) ∧
      lkDecodeDenNz st nf (.nat nfM) ∧
      ((lkDecodeModelRo roMem).inv rt st (bagAdd (bagSingle cv) (bagAdd (bagSingle ind)
        (bagAdd (bagSingle cidx) (bagAdd (bagSingle np) (bagAdd (bagSingle nf) rest))))) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        (lkDecodeModelRo roMem).PreservesRoots st st' rest →
        ((lkDecodeModelRo roMem).inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → (lkDecodeModelRo roMem).PreservesRoots st st' rest →
        LkCtorValPartialLive st'.1 res cvM indM cidxM npM nfM →
        ((lkDecodeModelRo roMem).inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

/-- `roMem`-disjoint linear `lk_ctor_val_set_unsafe` spec on `lkDecodeModelRo roMem`. -/
@[expose] public def lkCtorValSetUnsafeLiveRoSpec (roMem : Mem 64) : Spec [i64, i32] [i64] :=
  fun (o, iu, ()) m Q _ =>
    if o = 0#64 then Q (0#64, ()) m
    else
      ∃ (rt : BitVec 64) (st : DecodeSt) (rest : Bag) (cv : LkConstantVal) (ind : LkName)
        (cidx np nf : Nat) (R : Mem 64 → Prop),
        LkCtorValPartialLive st.1 o cv ind cidx np nf ∧
        ((lkDecodeModelRo roMem).inv rt st (bagAdd (bagSingle o) rest) ⋆ R) m ∧
        ∀ (st' : DecodeSt) (m' : Mem 64),
          (lkDecodeModelRo roMem).PreservesRoots st st' rest →
          lkDecodeDenNz st' o (.ctorVal ⟨cv, ind, cidx, np, nf, iu ≠ 0#32⟩) →
          ((lkDecodeModelRo roMem).inv rt st' (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m'

private theorem dr_roLiftedEnv_induct_ctor (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    let Γ := drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)
    Γ.Has "lk_induct_val_mk" (lkInductValMkLiveRoSpec ro.mem) ∧
    Γ.Has "lk_induct_val_finish" (lkInductValFinishLiveRoSpec ro.mem) ∧
    Γ.Has "lk_ctor_val_mk" (lkCtorValMkLiveRoSpec ro.mem) ∧
    Γ.Has "lk_ctor_val_set_unsafe" (lkCtorValSetUnsafeLiveRoSpec ro.mem) := by
  have hMV := lkDecodeModeVLiveSpecs
  have hIndMk : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_induct_val_mk"
      (lkInductValMkLiveRoSpec ro.mem) := by
    rintro ⟨rt, cv, np, ni, all, cts, ⟨⟩⟩ m_full Q _
      ⟨st, rest, cvM, npM, niM, allM, ctsM, R, h1, h2, h3, h4, h5, hm, hoom, hok⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 := dr_L1_of_db ro hnd (f := Env.Decl.lk_induct_val_mk) (by dr_db_extra)
      (by dr_is_live) hMV.hInductValMk
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, cv, np, ni, all, cts, ()) m_mut
        (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨st, rest, cvM, npM, niM, allM, ctsM, Eq mRmut, h1, h2, h3, h4, h5,
          sep_mono (fun _ h => h.1) hmMut,
          fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
            (dr_rejoin_inv hd' hRm huR hm'),
          fun res st' m' hne hpr hpart hm' hd' => hok res st' (m'.union ro.mem) hne
            (dr_preserves_ro_of_base hpr) hpart (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hIndFin : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_induct_val_finish"
      (lkInductValFinishLiveRoSpec ro.mem) := by
    rintro ⟨rt, o, nn, fl, ⟨⟩⟩ m_full Q _ hsp _ m_mut rfl hd
    dsimp only [lkInductValFinishLiveRoSpec] at hsp
    have hL1 := dr_L1_of_db ro hnd (f := Env.Decl.lk_induct_val_finish) (by dr_db_extra)
      (by dr_is_live) hMV.hInductValFinish
    by_cases ho0 : o = 0#64
    · rw [ite_eq_left ho0] at hsp
      rcases hsp with ⟨st, rest, R, hm, hk⟩
      obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
      refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
        (hL1 (rt, o, nn, fl, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
          (by dsimp only [lkInductValFinishLiveSpec]; rw [ite_eq_left ho0]
              exact ⟨st, rest, Eq mRmut, sep_mono (fun _ h => h.1) hmMut,
                fun st' ex m' hpr hm' hd' => hk st' ex (m'.union ro.mem)
                  (dr_preserves_ro_of_base hpr) (dr_rejoin_inv hd' hRm huR hm')⟩)) hd) ?_
      intro r m' ⟨hq, hd'⟩
      exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, hq hd'⟩
    · rw [ite_eq_right ho0] at hsp
      rcases hsp with ⟨st, rest, cv, np, ni, nnM, all, cts, R, hpart, hnn, hm, hk⟩
      obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
      refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
        (hL1 (rt, o, nn, fl, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
          (by dsimp only [lkInductValFinishLiveSpec]; rw [ite_eq_right ho0]
              exact ⟨st, rest, cv, np, ni, nnM, all, cts, Eq mRmut, hpart, hnn,
                sep_mono (fun _ h => h.1) hmMut,
                fun st' m' hpr hden hm' hd' => hk st' (m'.union ro.mem)
                  (dr_preserves_ro_of_base hpr) hden (dr_rejoin_inv hd' hRm huR hm')⟩)) hd) ?_
      intro r m' ⟨hq, hd'⟩
      exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, hq hd'⟩
  have hCtorMk : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_ctor_val_mk"
      (lkCtorValMkLiveRoSpec ro.mem) := by
    rintro ⟨rt, cv, ind, cidx, np, nf, ⟨⟩⟩ m_full Q _
      ⟨st, rest, cvM, indM, cidxM, npM, nfM, R, h1, h2, h3, h4, h5, hm, hoom, hok⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 := dr_L1_of_db ro hnd (f := Env.Decl.lk_ctor_val_mk) (by dr_db_extra)
      (by dr_is_live) hMV.hCtorValMk
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, cv, ind, cidx, np, nf, ()) m_mut
        (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨st, rest, cvM, indM, cidxM, npM, nfM, Eq mRmut, h1, h2, h3, h4, h5,
          sep_mono (fun _ h => h.1) hmMut,
          fun st' ex m' hpr hm' hd' => hoom st' ex (m'.union ro.mem) (dr_preserves_ro_of_base hpr)
            (dr_rejoin_inv hd' hRm huR hm'),
          fun res st' m' hne hpr hpart hm' hd' => hok res st' (m'.union ro.mem) hne
            (dr_preserves_ro_of_base hpr) hpart (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hCtorUns : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_ctor_val_set_unsafe"
      (lkCtorValSetUnsafeLiveRoSpec ro.mem) := by
    rintro ⟨o, iu, ⟨⟩⟩ m_full Q _ hsp _ m_mut rfl hd
    dsimp only [lkCtorValSetUnsafeLiveRoSpec] at hsp
    have hL1 := dr_L1_of_db ro hnd (f := Env.Decl.lk_ctor_val_set_unsafe) (by dr_db_extra)
      (by dr_is_live) hMV.hCtorValSetUnsafe
    by_cases ho0 : o = 0#64
    · rw [ite_eq_left ho0] at hsp
      refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
        (hL1 (o, iu, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
          (by dsimp only [lkCtorValSetUnsafeLiveSpec]; rw [ite_eq_left ho0]; intro _; exact hsp))
        hd) ?_
      intro r m' ⟨hq, hd'⟩
      exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, hq hd'⟩
    · rw [ite_eq_right ho0] at hsp
      rcases hsp with ⟨rt, st, rest, cv, ind, cidx, np, nf, R, hpart, hm, hk⟩
      obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
      refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
        (hL1 (o, iu, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
          (by dsimp only [lkCtorValSetUnsafeLiveSpec]; rw [ite_eq_right ho0]
              exact ⟨rt, st, rest, cv, ind, cidx, np, nf, Eq mRmut, hpart,
                sep_mono (fun _ h => h.1) hmMut,
                fun st' m' hpr hden hm' hd' => hk st' (m'.union ro.mem)
                  (dr_preserves_ro_of_base hpr) hden (dr_rejoin_inv hd' hRm huR hm')⟩)) hd) ?_
      intro r m' ⟨hq, hd'⟩
      exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, hq hd'⟩
  exact ⟨hIndMk, hIndFin, hCtorMk, hCtorUns⟩

/-- Lift ALL `14` remaining non-cursor decoder helpers (`lk_sf_{free_obj_array,alloc_zero_u64s,
opt_table_get,free_mode_v_spec}`, `lk_quot_val_mk`, `lk_cinfo_mk_{defn,thm,quot,induct,ctor}`,
and the `4` linear Mode-V `LiveRoSpec`s) into `drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)`. -/
public theorem dr_roLiftedEnv_decodeHelpers_and_modeV (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    let Γ := drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)
    let M := lkDecodeModelRo ro.mem
    Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec M) ∧
    Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec M) ∧
    Γ.Has "lk_sf_opt_table_get" (univOptTableGetSpec M) ∧
    Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec M) ∧
    Γ.Has "lk_quot_val_mk" (lkCtor1U32ObjSpec M fun a qk out =>
      ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩) ∧
    Γ.Has "lk_cinfo_mk_defn" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .defnVal v ∧ out = .cinfo (.defnInfo v)) ∧
    Γ.Has "lk_cinfo_mk_thm" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .thmVal v ∧ out = .cinfo (.thmInfo v)) ∧
    Γ.Has "lk_cinfo_mk_quot" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .quotVal v ∧ out = .cinfo (.quotInfo v)) ∧
    Γ.Has "lk_cinfo_mk_induct" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .inductVal v ∧ out = .cinfo (.inductInfo v)) ∧
    Γ.Has "lk_cinfo_mk_ctor" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .ctorVal v ∧ out = .cinfo (.ctorInfo v)) ∧
    Γ.Has "lk_induct_val_mk" (lkInductValMkLiveRoSpec ro.mem) ∧
    Γ.Has "lk_induct_val_finish" (lkInductValFinishLiveRoSpec ro.mem) ∧
    Γ.Has "lk_ctor_val_mk" (lkCtorValMkLiveRoSpec ro.mem) ∧
    Γ.Has "lk_ctor_val_set_unsafe" (lkCtorValSetUnsafeLiveRoSpec ro.mem) := by
  have hMV := lkDecodeModeVLiveSpecs
  have hFreeArr : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_free_obj_array"
      (univFreeObjArraySpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, arr, len, ⟨⟩⟩ m_full Q _ ⟨hrt, hfit, st, xs, tok, rest, R, hlen, hm, hk⟩
      _ m_mut rfl hd
    have hm1 : (((lkDecodeModelRo ro.mem).inv rt st (bagAdd (bagOfNzList xs) rest) ⋆
        optRawArray64 (lkDecodeModelRo ro.mem) st arr xs tok) ⋆ R) (m_mut.union ro.mem) := by
      fperm hm
    have hOptDisj : ∀ mO, optRawArray64 (lkDecodeModelRo ro.mem) st arr xs tok mO →
        mO.inter ro.mem = ∅ := by
      intro mO hmO; unfold optRawArray64 at hmO
      by_cases hl0 : xs.length = 0
      · rw [ite_eq_left hl0] at hmO; exact dr_disj_of_emp hmO.2
      · rw [ite_eq_right hl0] at hmO
        cases tok with
        | none => exact hmO.elim
        | some t =>
          rcases hmO with ⟨_, _, hmA⟩
          obtain ⟨_, _, _, _, _, hS⟩ := sep_iff.mp hmA
          exact dr_disj_of_sep (fun _ hA => dr_disj_of_array64_notInRo hS.2.2 hA)
            (fun _ hS0 => hS0.2.1) hmA
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm1
      (fun _ => dr_disj_of_sep (fun _ h => h.2) hOptDisj)
    have hmMut' : (lkDecodeInv rt st (bagAdd (bagOfNzList xs) rest) ⋆
        optRawArray64 lkDecodeModel st arr xs tok ⋆ Eq mRmut) m_mut := by
      have hOptDrop : ∀ mO, optRawArray64 (lkDecodeModelRo ro.mem) st arr xs tok mO →
          optRawArray64 lkDecodeModel st arr xs tok mO := by
        intro mO hmO; unfold optRawArray64 at hmO ⊢
        by_cases hl0 : xs.length = 0
        · rw [ite_eq_left hl0] at hmO ⊢; exact hmO
        · rw [ite_eq_right hl0] at hmO ⊢
          cases tok with
          | none => exact hmO
          | some t =>
            rcases hmO with ⟨hne, hrl, hmA⟩
            exact ⟨hne, hrl, sep_mono_r (fun _ hS => hS.1) hmA⟩
      have h0 : ((lkDecodeInv rt st (bagAdd (bagOfNzList xs) rest) ⋆
          optRawArray64 lkDecodeModel st arr xs tok) ⋆ Eq mRmut) m_mut :=
        sep_mono (fun _ h => sep_mono (fun _ h1 => h1.1) (sep_mono_r hOptDrop h)) hmMut
      fperm h0
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (sfCanonΓL1_has_free_obj_array_univ ro hnd (rt, arr, len, ()) m_mut
        (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨hrt, hfit, st, xs, tok, rest, Eq mRmut, hlen, hmMut',
          fun st' ex m' hpr hz hm' hd' => hk st' ex (m'.union ro.mem)
            (dr_preservesExcept_ro_of_base hpr) hz (dr_rejoin_inv hd' hRm huR hm')⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hSpecsLen : lkDecodeBridgeExtraSpecs.length = 141 := rfl
  have hAllocZSpec : lkDecodeBridgeExtraSpecs[123]'(by rw [hSpecsLen]; decide) =
      ⟨"lk_sf_alloc_zero_u64s", [i64, i64], [i64], univAllocZeroU64sSpec lkDecodeModel, false⟩ :=
    rfl
  have hOptSpec : lkDecodeBridgeExtraSpecs[124]'(by rw [hSpecsLen]; decide) =
      ⟨"lk_sf_opt_table_get", [i64, i64, i32, i64], [i64], univOptTableGetSpec lkDecodeModel,
        false⟩ :=
    rfl
  have hAllocZ : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_alloc_zero_u64s"
      (univAllocZeroU64sSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, cnt, ⟨⟩⟩ m_full Q _ ⟨hfit, st, roots, R, hm, hoom, hok⟩ _ m_mut rfl hd
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm (fun _ h => h.2)
    have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_alloc_zero_u64s"
        (univAllocZeroU64sSpec lkDecodeModel) :=
      dr_L1_of_db ro hnd (f := lk_sf_alloc_zero_u64s) (by dr_db_extra) (by dr_is_live)
        (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
          (List.mem_append_right _ (hAllocZSpec ▸ List.getElem_mem _)) rfl)
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (rt, cnt, ()) m_mut
        (fun r m' => m'.inter ro.mem = ∅ →
          (r.1 = 0#64 ∨ drNotInRo ro.mem r.1 (cnt.toNat * 8)) ∧ Q r (m'.union ro.mem)) _
        ⟨hfit, st, roots, Eq mRmut, sep_mono (fun _ h => h.1) hmMut,
          fun st' m' hpr hm' hd' => ⟨Or.inl rfl, hoom st' (m'.union ro.mem)
            (dr_preserves_ro_of_base hpr) (dr_rejoin_inv hd' hRm huR hm')⟩,
          fun p st' tok m' hcnt0 hp0 hpr hrl hfresh hm' hd' => by
            have hcntNe0 : (List.replicate cnt.toNat 0#64).length ≠ 0 := by
              rw [List.length_replicate]; exact fun h => hcnt0 (BitVec.eq_of_toNat_eq h)
            have hmUnp : (lkDecodeInv rt st' roots ⋆
                array64 p (List.replicate cnt.toNat 0#64) ⋆
                lkDecodeRawSlack p (cnt.toNat * 8) tok ⋆ Eq mRmut) m' := by
              obtain ⟨mL, mR1, huL, hdL, hL, hR1⟩ := sep_iff.mp (by fperm hm' :
                (optRawArray64 lkDecodeModel st' p (List.replicate cnt.toNat 0#64) (some tok) ⋆
                  (lkDecodeModel.inv rt st' roots ⋆ Eq mRmut)) m')
              unfold optRawArray64 at hL; rw [ite_eq_right hcntNe0] at hL
              rcases hL with ⟨_, _, hmAS⟩
              simp only [List.length_replicate] at hmAS
              dsimp only [lkDecodeModel] at hmAS hR1
              have h1 : ((array64 p (List.replicate cnt.toNat 0#64) ⋆
                  lkDecodeRawSlack p (cnt.toNat * 8) tok) ⋆
                  (lkDecodeInv rt st' roots ⋆ Eq mRmut)) m' :=
                sep_iff.mpr ⟨mL, mR1, huL, hdL, hmAS, hR1⟩
              fperm h1
            have hnotP : drNotInRo ro.mem p (cnt.toNat * 8) := by
              simpa [List.length_replicate] using dr_array64_not_mem_ro hd' (by fperm hmUnp :
                (array64 p (List.replicate cnt.toNat 0#64) ⋆ _) m')
            have hmRej := dr_sep_rejoin_ro hd' hRm huR (by fperm hmUnp :
              ((lkDecodeInv rt st' roots ⋆ array64 p (List.replicate cnt.toNat 0#64) ⋆
                lkDecodeRawSlack p (cnt.toNat * 8) tok) ⋆ Eq mRmut) m')
            obtain ⟨mA, mR', huA, hdA, ⟨hmA, hdA0⟩, hRm'⟩ := sep_iff.mp hmRej
            obtain ⟨mIS, mSl, huIS, hdIS, hmIS, hSl⟩ := sep_iff.mp hmA
            obtain ⟨mI, mArr, huI, hdI, hI, hArr⟩ := sep_iff.mp hmIS
            have hdI0 : mI.inter ro.mem = ∅ := by
              rw [dr_mem_inter_empty_iff]; intro a ha
              exact dr_mem_inter_empty_iff.mp hdA0 a (by
                rw [← huIS, ← huI, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
                    ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (Or.inl ha))
            have hdSl0 : mSl.inter ro.mem = ∅ := by
              rw [dr_mem_inter_empty_iff]; intro a ha
              exact dr_mem_inter_empty_iff.mp hdA0 a (by
                rw [← huIS, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr ha)
            have hmOpt : ((lkDecodeModelRo ro.mem).inv rt st' roots ⋆
                optRawArray64 (lkDecodeModelRo ro.mem) st' p (List.replicate cnt.toNat 0#64)
                  (some tok) ⋆ R) (m'.union ro.mem) := by
              have h1 : ((lkDecodeModelRo ro.mem).inv rt st' roots ⋆
                  (array64 p (List.replicate cnt.toNat 0#64) ⋆
                    (lkDecodeModelRo ro.mem).rawSlack p (cnt.toNat * 8) tok) ⋆ R)
                  (m'.union ro.mem) := by
                have h2 : (((lkDecodeModelRo ro.mem).inv rt st' roots ⋆
                    array64 p (List.replicate cnt.toNat 0#64) ⋆
                    (lkDecodeModelRo ro.mem).rawSlack p (cnt.toNat * 8) tok) ⋆ R)
                    (m'.union ro.mem) :=
                  sep_iff.mpr ⟨mA, mR', huA, hdA,
                    sep_iff.mpr ⟨mIS, mSl, huIS, hdIS,
                      sep_iff.mpr ⟨mI, mArr, huI, hdI, ⟨hI, hdI0⟩, hArr⟩,
                      ⟨hSl, hdSl0, hnotP⟩⟩, hRm'⟩
                fperm h2
              have hWrap : ∀ m0, (array64 p (List.replicate cnt.toNat 0#64) ⋆
                  (lkDecodeModelRo ro.mem).rawSlack p (cnt.toNat * 8) tok) m0 →
                  optRawArray64 (lkDecodeModelRo ro.mem) st' p (List.replicate cnt.toNat 0#64)
                    (some tok) m0 := fun m0 hm0 => by
                unfold optRawArray64; rw [ite_eq_right hcntNe0]
                dsimp only [lkDecodeModel] at hrl
                refine ⟨hp0, ?_, ?_⟩
                · simpa [List.length_replicate, lkDecodeModelRo] using hrl
                · simpa [List.length_replicate] using hm0
              exact sep_mono (fun _ h0 => sep_mono_r hWrap h0) h1
            exact ⟨Or.inr hnotP, hok p st' tok (m'.union ro.mem) hcnt0 hp0
              hpr hrl hfresh hmOpt⟩⟩) hd) ?_
    rintro ⟨r, ⟨⟩⟩ m' ⟨hq, hd'⟩
    obtain ⟨hguard, hq'⟩ := hq hd'
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ ha hb => by cases ha; cases hb; exact hguard⟩, hq'⟩
  have hOpt : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_opt_table_get"
      (univOptTableGetSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨tbl, len, idx, errOut, ⟨⟩⟩ m_full Q _
      ⟨α, toVal, rt, st, ptrs, vals, roots, err, R, h1, h2, h3, h4, h5, hm, hk⟩ hpre m_mut rfl hd
    have ⟨hnotT0, hnotE⟩ := hpre.2.2.2.2.2.2.2.2.2.2.1 rfl rfl
    have hnotT : drNotInRo ro.mem tbl (ptrs.length * 8) := h1 ▸ hnotT0
    have hm1 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆ array64 tbl ptrs ⋆
        cell (t := i32) errOut err) ⋆ R) (m_mut.union ro.mem) := by fperm hm
    obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm1
      (fun _ => dr_disj_of_sep (fun _ => dr_disj_of_sep (fun _ h => h.2)
        (fun _ h => dr_disj_of_array64_notInRo hnotT h))
        (fun _ h => dr_disj_of_cell_notInRo (t := i32) hnotE h))
    have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_opt_table_get"
        (univOptTableGetSpec lkDecodeModel) :=
      dr_L1_of_db ro hnd (f := lk_sf_opt_table_get) (by dr_db_extra) (by dr_is_live)
        (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
          (List.mem_append_right _ (hOptSpec ▸ List.getElem_mem _)) rfl)
    have hmMut' : (lkDecodeInv rt st roots ⋆ array64 tbl ptrs ⋆ cell (t := i32) errOut err ⋆
        Eq mRmut) m_mut := by
      have h0 : ((lkDecodeInv rt st roots ⋆ array64 tbl ptrs ⋆ cell (t := i32) errOut err) ⋆
          Eq mRmut) m_mut :=
        sep_mono (fun _ h => sep_mono (fun _ h' => sep_mono (fun _ h'' => h''.1) h') h) hmMut
      fperm h0
    refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
      (hL1 (tbl, len, idx, errOut, ()) m_mut
        (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
        ⟨α, toVal, rt, st, ptrs, vals, roots, err, Eq mRmut, h1, h2, h3, h4, h5, hmMut',
          fun res st' err' ab m' hpr hm' hab hok hd' => by
            dsimp only [lkDecodeModel] at hm'
            have hmRej := dr_sep_rejoin_ro hd' hRm huR (by fperm hm' :
              ((lkDecodeInv rt st' (bagAdd ab roots) ⋆ array64 tbl ptrs ⋆
                cell (t := i32) errOut err') ⋆ Eq mRmut) m')
            obtain ⟨mA, mR', huA, hdA, ⟨hmA, hdA0⟩, hRm'⟩ := sep_iff.mp hmRej
            obtain ⟨mIA, mE, huIA, hdIA, hmIA, hE⟩ := sep_iff.mp hmA
            obtain ⟨mI, mArr, huI, hdI, hI, hArr⟩ := sep_iff.mp hmIA
            have hdI0 : mI.inter ro.mem = ∅ := by
              rw [dr_mem_inter_empty_iff]; intro a ha
              exact dr_mem_inter_empty_iff.mp hdA0 a (by
                rw [← huIA, ← huI, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
                    ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (Or.inl ha))
            have hmFin : ((lkDecodeModelRo ro.mem).inv rt st' (bagAdd ab roots) ⋆ array64 tbl ptrs ⋆
                cell (t := i32) errOut err' ⋆ R) (m'.union ro.mem) := by
              have h0 : (((lkDecodeModelRo ro.mem).inv rt st' (bagAdd ab roots) ⋆
                  array64 tbl ptrs ⋆ cell (t := i32) errOut err') ⋆ R) (m'.union ro.mem) :=
                sep_iff.mpr ⟨mA, mR', huA, hdA,
                  sep_iff.mpr ⟨mIA, mE, huIA, hdIA,
                    sep_iff.mpr ⟨mI, mArr, huI, hdI, ⟨hI, hdI0⟩, hArr⟩, hE⟩, hRm'⟩
              fperm h0
            exact hk res st' err' ab (m'.union ro.mem) (dr_preserves_ro_of_base hpr) hmFin
              hab hok⟩) hd) ?_
    intro r m' ⟨hq, hd'⟩
    exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hq hd'⟩
  have hFreeMv : (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_free_mode_v_spec"
      (univFreeModeVSpecSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt, mv, ⟨⟩⟩ m_full Q _ hsp hpre m_mut rfl hd
    dsimp only [univFreeModeVSpecSpec] at hsp
    by_cases hnull : rt = 0#64 ∨ mv = 0#64
    · rw [ite_eq_left hnull] at hsp
      refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
        (sfCanonΓL1_has_free_mode_v_spec_univ ro hnd (rt, mv, ()) m_mut
          (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
          (by dsimp only [univFreeModeVSpecSpec]; rw [ite_eq_left hnull]; intro _; exact hsp))
        hd) ?_
      intro r m' ⟨hq, hd'⟩
      exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, hq hd'⟩
    · rw [ite_eq_right hnull] at hsp
      rcases hsp with ⟨st, rsl, ev, roH, pm, cw, cs, pins, np, en, pad, pes, tokP, rest, R,
        hpins, hm, hk⟩
      have hnotMv : drNotInRo ro.mem mv 72 := hpre.2.2.2.2.2.2.2.2.2.2.2 rfl rfl
      have hPDisj : ∀ mP, (univPinArrayMem pins pes ⋆
          tokP.elim emp (fun t => (lkDecodeModelRo ro.mem).rawSlack pins (np.toNat * 32) t)) mP →
          mP.inter ro.mem = ∅ := by
        intro mP hmP
        by_cases hp0 : pins = 0#64
        · rw [ite_eq_left hp0] at hpins; rcases hpins with ⟨rfl, rfl⟩
          exact dr_disj_of_sep (fun _ h => dr_disj_of_emp h) (fun _ h => dr_disj_of_emp h) hmP
        · rw [ite_eq_right hp0] at hpins
          rcases hpins with ⟨hlen, _, t, rfl, _⟩
          obtain ⟨_, _, _, _, _, hS⟩ := sep_iff.mp hmP
          exact dr_disj_of_sep (fun _ h => dr_disj_of_pinArray_notInRo (hlen ▸ hS.2.2) h)
            (fun _ h => h.2.1) hmP
      have hm1 : ((((lkDecodeModelRo ro.mem).inv rt st (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
            (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
              (bagAdd (bagOfOpt cs)
                (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) rest))))))) ⋆
          sfModeVSpecMem mv rsl ev roH pm cw cs pins np en pad) ⋆
          (univPinArrayMem pins pes ⋆
            tokP.elim emp (fun t => (lkDecodeModelRo ro.mem).rawSlack pins (np.toNat * 32) t))) ⋆
          R) (m_mut.union ro.mem) := by fperm hm
      obtain ⟨mR, mRmut, hRm, _, huR, hmMut⟩ := dr_sep_split_ro hd hm1
        (fun _ => dr_disj_of_sep
          (fun _ => dr_disj_of_sep (fun _ h => h.2)
            (fun _ h => dr_disj_of_modeVSpec_notInRo hnotMv h))
          hPDisj)
      have hSlDrop : ∀ mS, tokP.elim emp (fun t => (lkDecodeModelRo ro.mem).rawSlack pins
            (np.toNat * 32) t) mS →
          tokP.elim emp (fun t => lkDecodeModel.rawSlack pins (np.toNat * 32) t) mS := by
        cases tokP with
        | none => intro _ h; exact h
        | some t => intro _ h; exact h.1
      have hmMut' : (lkDecodeModel.inv rt st (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
            (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
              (bagAdd (bagOfOpt cs)
                (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) rest))))))) ⋆
          sfModeVSpecMem mv rsl ev roH pm cw cs pins np en pad ⋆
          univPinArrayMem pins pes ⋆
          tokP.elim emp (fun t => lkDecodeModel.rawSlack pins (np.toNat * 32) t) ⋆ Eq mRmut)
          m_mut := by
        have h0 : (((lkDecodeModel.inv rt st (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
            (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
              (bagAdd (bagOfOpt cs)
                (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) rest))))))) ⋆
          sfModeVSpecMem mv rsl ev roH pm cw cs pins np en pad) ⋆
          (univPinArrayMem pins pes ⋆
            tokP.elim emp (fun t => lkDecodeModel.rawSlack pins (np.toNat * 32) t))) ⋆
          Eq mRmut) m_mut :=
          sep_mono (fun _ h => sep_mono (fun _ h1 => sep_mono (fun _ h2 => h2.1) h1)
            (sep_mono_r (fun _ h3 => sep_mono_r hSlDrop h3) h)) hmMut
        fperm h0
      have hpins' : if pins = 0#64 then pes = [] ∧ tokP = none
          else pes.length = np.toNat ∧ np.toNat * 32 < 2 ^ 64 ∧
            ∃ t, tokP = some t ∧ lkDecodeModel.rawLive st pins (np.toNat * 32) t := hpins
      refine dr_L1_mono_post (sfCanonΓL1_preserves_roDisj ro
        (sfCanonΓL1_has_free_mode_v_spec_univ ro hnd (rt, mv, ()) m_mut
          (fun r m' => m'.inter ro.mem = ∅ → Q r (m'.union ro.mem)) _
          (by
            dsimp only [univFreeModeVSpecSpec]; rw [ite_eq_right hnull]
            refine ⟨st, rsl, ev, roH, pm, cw, cs, pins, np, en, pad, pes, tokP, rest, Eq mRmut,
              hpins', hmMut', fun st' ex m' hpr hm' hd' => ?_⟩
            dsimp only [lkDecodeModel] at hm'
            have hmRej := dr_sep_rejoin_ro hd' hRm huR (by fperm hm' :
              ((lkDecodeInv rt st' (bagAdd ex rest) ⋆
                sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad) ⋆
                Eq mRmut) m')
            obtain ⟨mIM, mR', huIM, hdIM, ⟨hmIM, hdIM0⟩, hRm'⟩ := sep_iff.mp hmRej
            obtain ⟨mI, mM, huI, hdI, hI, hM⟩ := sep_iff.mp hmIM
            have hdI0 : mI.inter ro.mem = ∅ := by
              rw [dr_mem_inter_empty_iff]; intro a ha
              exact dr_mem_inter_empty_iff.mp hdIM0 a (by
                rw [← huI, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha)
            have hmFin : ((lkDecodeModelRo ro.mem).inv rt st' (bagAdd ex rest) ⋆
                sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad ⋆ R)
                (m'.union ro.mem) := by
              have h0 : (((lkDecodeModelRo ro.mem).inv rt st' (bagAdd ex rest) ⋆
                  sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad) ⋆ R)
                  (m'.union ro.mem) :=
                sep_iff.mpr ⟨mIM, mR', huIM, hdIM,
                  sep_iff.mpr ⟨mI, mM, huI, hdI, ⟨hI, hdI0⟩, hM⟩, hRm'⟩
              fperm h0
            have hpr' : if pins = 0#64 then (lkDecodeModelRo ro.mem).PreservesRoots st st' rest
                else (lkDecodeModelRo ro.mem).PreservesRootsExcept st st' rest pins := by
              by_cases hp0 : pins = 0#64
              · rw [ite_eq_left hp0] at hpr ⊢; exact dr_preserves_ro_of_base hpr
              · rw [ite_eq_right hp0] at hpr ⊢; exact dr_preservesExcept_ro_of_base hpr
            exact hk st' ex (m'.union ro.mem) hpr' hmFin)) hd) ?_
      intro r m' ⟨hq, hd'⟩
      exact ⟨hd', ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, hq hd'⟩
  obtain ⟨hIndMk, hIndFin, hCtorMk, hCtorUns⟩ := dr_roLiftedEnv_induct_ctor ro hnd
  exact ⟨hFreeArr, hAllocZ, hOpt, hFreeMv,
    dr_lift_ctor1U32 ro hnd (f := Env.Decl.lk_quot_val_mk) rfl rfl (by dr_db_extra)
      (by dr_is_live) (by decide) (by decide) (by decide) hMV.hQuotValMk,
    dr_lift_ctor1 ro hnd (f := Env.Decl.lk_cinfo_mk_defn) rfl rfl (by dr_db_extra)
      (by dr_is_live) (by decide) (by decide) (by decide) hMV.hCinfoDefn,
    dr_lift_ctor1 ro hnd (f := Env.Decl.lk_cinfo_mk_thm) rfl rfl (by dr_db_extra)
      (by dr_is_live) (by decide) (by decide) (by decide) hMV.hCinfoThm,
    dr_lift_ctor1 ro hnd (f := Env.Decl.lk_cinfo_mk_quot) rfl rfl (by dr_db_extra)
      (by dr_is_live) (by decide) (by decide) (by decide) hMV.hCinfoQuot,
    dr_lift_ctor1 ro hnd (f := Env.Decl.lk_cinfo_mk_induct) rfl rfl (by dr_db_extra)
      (by dr_is_live) (by decide) (by decide) (by decide) hMV.hCinfoInduct,
    dr_lift_ctor1 ro hnd (f := Env.Decl.lk_cinfo_mk_ctor) rfl rfl (by dr_db_extra)
      (by dr_is_live) (by decide) (by decide) (by decide) hMV.hCinfoCtor,
    hIndMk, hIndFin, hCtorMk, hCtorUns⟩

#assert_std3 drNotInRo
#assert_std3 dr_region_not_mem_ro
#assert_std3 dr_notInRo_shift
#assert_std3 dr_rawSlack_notInRo
#assert_std3 lkDecodeModelRo
#assert_std3 drCallAllocGuard
#assert_std3 drCallPreGuard
#assert_std3 drRoLiftedEnv
#assert_std3 wpNoBadStore
#assert_std3 HoareNoBadStore
#assert_std3 dr_wp_and_noBad_to_wpRo
#assert_std3 dr_wp_and_noBad_to_wpRoInd
#assert_std3 dr_sfCanonΓL1_has_of_sub_wpRoInd
#assert_std3 dr_sfCanonΓL1_has_of_sub_roLifted
#assert_std3 dr_roLiftedEnv_decodeBaseSpecs
#assert_std3 lkInductValMkLiveRoSpec
#assert_std3 lkInductValFinishLiveRoSpec
#assert_std3 lkCtorValMkLiveRoSpec
#assert_std3 lkCtorValSetUnsafeLiveRoSpec
#assert_std3 dr_roLiftedEnv_decodeHelpers_and_modeV

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoGlue
