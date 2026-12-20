/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKitten512
public import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack CEC v2 Placement, Flattening & Parse/Outer Relocation Bridges
(`SingleFile/UnivNativeBinSlabIndepCecMem`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`):
- Generic 4- and 5-region disjoint-union memory characterization (`zs_cec_sep4_get?_iff`,
  `zs_cec_sep5_get?_iff`), `CecCtx` word-slot loaders, and `CecBufs` arena data flattening
  (`zsCecDataBytes`, `zs_cecArenaData_eq_bytes`).
- Init-phase 4-region placement & `cec_parse_problem` lock-step chaining across `ρ₁ → ρm → ρ₂`
  via `zs_cecParseProblem_lockstep` + `zs_cecParseProblem_no_ub_of_sep`.
- Run-phase 4/5-region outer placement, `zsCecOuterRelocState`, `CecSeparatedSafe` lift, and
  mode-dispatched `ZSCecOuterInv` + `ZSMemRel` / `ZSCecPreKittenRel` builders.
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepCecMem leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecMem

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecOuterCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheckBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecNoUb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKitten512

/-! ## 1. Generic Multi-Region Disjoint-Union, `CecCtx` Slot, & `CecBufs` Flattening Helpers -/

private theorem zs_cec_disj_at {cfg : ZSCfg} {ρ : Placement} (hV : ZSValidPlacement cfg ρ)
    {r₁ r₂ : RegionId} (hr₁ : r₁ < cfg.numRegions) (hr₂ : r₂ < cfg.numRegions) (hne : r₁ ≠ r₂)
    {l₁ l₂ : List UInt8} (hl₁ : l₁.length = ρ.size r₁) (hl₂ : l₂.length = ρ.size r₂) :
    (l₁.At (ρ.base r₁)).inter (l₂.At (ρ.base r₂)) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at ha
  rcases ha with ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
  exact hV.disjoint r₁ hr₁ r₂ hr₂ hne a ⟨i, hl₁ ▸ hi, h1⟩ ⟨j, hl₂ ▸ hj, h2⟩

private theorem zs_cec_inter_union_l {a b c : Mem 64}
    (hac : a.inter c = ∅) (hbc : b.inter c = ∅) : (a.union b).inter c = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hac hbc ⊢
  intro x hx
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff] at hx
  rcases hx with ⟨ha | hb, hc⟩
  · exact hac x (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, hc⟩)
  · exact hbc x (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hb, hc⟩)

private theorem zs_cec_union_get?_disj {x y : Mem 64} (hxy : x.inter y = ∅) (a : BitVec 64) :
    (x.union y).get? a = match x.get? a with | some v => some v | none => y.get? a := by
  simp only [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  cases hx : x[a]? with
  | none => simp
  | some v =>
    have ha : a ∈ x := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hx]; rfl)
    have hna : a ∉ y := fun hy => by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hxy
      exact hxy a (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, hy⟩)
    simp [ExtHashMap.getElem?_eq_none hna]

private theorem zs_cec_at_get?_eq {bs : List UInt8} {p : BitVec 64}
    (hnw : p.toNat + bs.length < 2 ^ 64) {off : Nat} (hoff : off < bs.length) :
    (bs.At p).get? (p + BitVec.ofNat 64 off) = some (bs[off]'hoff) := by
  rw [get?_At_idx bs p off (by omega) (by omega), List.getElem?_eq_getElem hoff]

private theorem zs_cec_at_get?_none_of_disj {l₁ l₂ : List UInt8} {p₁ p₂ : BitVec 64}
    (hd : (l₁.At p₁).inter (l₂.At p₂) = ∅) {i : Nat} (hi : i < l₂.length) :
    (l₁.At p₁).get? (p₂ + BitVec.ofNat 64 i) = none := by
  rw [ExtHashMap.get?_eq_getElem?]
  apply ExtHashMap.getElem?_eq_none; intro hm1
  rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd
  exact hd _ (by
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
    exact ⟨hm1, (mem_At_iff l₂ p₂ _).mpr ⟨i, hi, rfl⟩⟩)

public theorem zs_cec_sep4_get?_iff {p0 p1 p2 p3 : BitVec 64} {l0 l1 l2 l3 : List UInt8}
    {m : Mem 64}
    (h0 : p0.toNat + l0.length < 2 ^ 64) (h1 : p1.toNat + l1.length < 2 ^ 64)
    (h2 : p2.toNat + l2.length < 2 ^ 64) (h3 : p3.toNat + l3.length < 2 ^ 64)
    (hm : (bytes p0 l0 ⋆ bytes p1 l1 ⋆ bytes p2 l2 ⋆ bytes p3 l3) m) :
    (∀ a, (m.get? a).isSome = true →
      (∃ i < l0.length, a = p0 + BitVec.ofNat 64 i) ∨
      (∃ i < l1.length, a = p1 + BitVec.ofNat 64 i) ∨
      (∃ i < l2.length, a = p2 + BitVec.ofNat 64 i) ∨
      (∃ i < l3.length, a = p3 + BitVec.ofNat 64 i)) ∧
    (∀ i (hi : i < l0.length), m.get? (p0 + BitVec.ofNat 64 i) = some (l0[i]'hi)) ∧
    (∀ i (hi : i < l1.length), m.get? (p1 + BitVec.ofNat 64 i) = some (l1[i]'hi)) ∧
    (∀ i (hi : i < l2.length), m.get? (p2 + BitVec.ofNat 64 i) = some (l2[i]'hi)) ∧
    (∀ i (hi : i < l3.length), m.get? (p3 + BitVec.ofNat 64 i) = some (l3[i]'hi)) := by
  rcases sep_iff.mp hm with ⟨m012, m3, hu3, hd3, hm012, hm3⟩
  subst hu3; dsimp only [bytes] at hm3; subst hm3
  obtain ⟨hd012, hg0, hg1, hg2⟩ := zs_sep3_get?_iff h0 h1 h2 hm012
  have hdisj_sub : ∀ {q : BitVec 64} {l : List UInt8},
      (∀ i (hi : i < l.length), m012.get? (q + BitVec.ofNat 64 i) = some (l[i]'hi)) →
      (l.At q).inter (l3.At p3) = ∅ := by
    intro q l hg
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff] at ha
    rcases ha with ⟨⟨i, hi, rfl⟩, ha3⟩
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd3
    exact hd3 _ (by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by
        rw [← ExtHashMap.get?_eq_getElem?, hg i hi]; rfl), ha3⟩)
  refine ⟨fun a ha => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hmem : a ∈ m012.union (l3.At p3) :=
      ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa [ExtHashMap.get?_eq_getElem?] using ha)
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hmem
    rcases hmem with h12 | h3'
    · rcases hd012 a (by
          rw [ExtHashMap.get?_eq_getElem?]
          exact ExtHashMap.mem_iff_isSome_getElem?.mp h12) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ((mem_At_iff l3 p3 a).mp h3')))
  · rw [zs_cec_union_get?_disj hd3, hg0 i hi]
  · rw [zs_cec_union_get?_disj hd3, hg1 i hi]
  · rw [zs_cec_union_get?_disj hd3, hg2 i hi]
  · have hnone : m012.get? (p3 + BitVec.ofNat 64 i) = none := by
      rw [ExtHashMap.get?_eq_getElem?]
      apply ExtHashMap.getElem?_eq_none; intro hm'
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd3
      exact hd3 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨hm', (mem_At_iff l3 p3 _).mpr ⟨i, hi, rfl⟩⟩)
    rw [zs_cec_union_get?_disj hd3, hnone, zs_cec_at_get?_eq h3 hi]

public theorem zs_cec_sep5_get?_iff {p0 p1 p2 p3 p4 : BitVec 64}
    {l0 l1 l2 l3 l4 : List UInt8} {m : Mem 64}
    (h0 : p0.toNat + l0.length < 2 ^ 64) (h1 : p1.toNat + l1.length < 2 ^ 64)
    (h2 : p2.toNat + l2.length < 2 ^ 64) (h3 : p3.toNat + l3.length < 2 ^ 64)
    (h4 : p4.toNat + l4.length < 2 ^ 64)
    (hm : (bytes p0 l0 ⋆ bytes p1 l1 ⋆ bytes p2 l2 ⋆ bytes p3 l3 ⋆ bytes p4 l4) m) :
    (∀ a, (m.get? a).isSome = true →
      (∃ i < l0.length, a = p0 + BitVec.ofNat 64 i) ∨
      (∃ i < l1.length, a = p1 + BitVec.ofNat 64 i) ∨
      (∃ i < l2.length, a = p2 + BitVec.ofNat 64 i) ∨
      (∃ i < l3.length, a = p3 + BitVec.ofNat 64 i) ∨
      (∃ i < l4.length, a = p4 + BitVec.ofNat 64 i)) ∧
    (∀ i (hi : i < l0.length), m.get? (p0 + BitVec.ofNat 64 i) = some (l0[i]'hi)) ∧
    (∀ i (hi : i < l1.length), m.get? (p1 + BitVec.ofNat 64 i) = some (l1[i]'hi)) ∧
    (∀ i (hi : i < l2.length), m.get? (p2 + BitVec.ofNat 64 i) = some (l2[i]'hi)) ∧
    (∀ i (hi : i < l3.length), m.get? (p3 + BitVec.ofNat 64 i) = some (l3[i]'hi)) ∧
    (∀ i (hi : i < l4.length), m.get? (p4 + BitVec.ofNat 64 i) = some (l4[i]'hi)) := by
  rcases sep_iff.mp hm with ⟨m0123, m4, hu4, hd4, hm0123, hm4⟩
  subst hu4; dsimp only [bytes] at hm4; subst hm4
  obtain ⟨hd0123, hg0, hg1, hg2, hg3⟩ := zs_cec_sep4_get?_iff h0 h1 h2 h3 hm0123
  refine ⟨fun a ha => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · have hmem : a ∈ m0123.union (l4.At p4) :=
      ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa [ExtHashMap.get?_eq_getElem?] using ha)
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hmem
    rcases hmem with h123 | h4'
    · rcases hd0123 a (by
          rw [ExtHashMap.get?_eq_getElem?]
          exact ExtHashMap.mem_iff_isSome_getElem?.mp h123) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((mem_At_iff l4 p4 a).mp h4'))))
  · rw [zs_cec_union_get?_disj hd4, hg0 i hi]
  · rw [zs_cec_union_get?_disj hd4, hg1 i hi]
  · rw [zs_cec_union_get?_disj hd4, hg2 i hi]
  · rw [zs_cec_union_get?_disj hd4, hg3 i hi]
  · have hnone : m0123.get? (p4 + BitVec.ofNat 64 i) = none := by
      rw [ExtHashMap.get?_eq_getElem?]
      apply ExtHashMap.getElem?_eq_none; intro hm'
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd4
      exact hd4 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨hm', (mem_At_iff l4 p4 _).mpr ⟨i, hi, rfl⟩⟩)
    rw [zs_cec_union_get?_disj hd4, hnone, zs_cec_at_get?_eq h4 hi]

public theorem zs_cec_mk_sep4 {cfg : ZSCfg} {ρ : Placement} (hV : ZSValidPlacement cfg ρ)
    (hnum : 4 ≤ cfg.numRegions) {l0 l1 l2 l3 : List UInt8}
    (hl0 : l0.length = ρ.size 0) (hl1 : l1.length = ρ.size 1)
    (hl2 : l2.length = ρ.size 2) (hl3 : l3.length = ρ.size 3) :
    ∃ m : Mem 64,
      (bytes (ρ.base 0) l0 ⋆ bytes (ρ.base 1) l1 ⋆
        bytes (ρ.base 2) l2 ⋆ bytes (ρ.base 3) l3) m := by
  have h0 : 0 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h1 : 1 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h2 : 2 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h3 : 3 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have d01 := zs_cec_disj_at hV h0 h1 (by decide) hl0 hl1
  have d02 := zs_cec_disj_at hV h0 h2 (by decide) hl0 hl2
  have d12 := zs_cec_disj_at hV h1 h2 (by decide) hl1 hl2
  have d03 := zs_cec_disj_at hV h0 h3 (by decide) hl0 hl3
  have d13 := zs_cec_disj_at hV h1 h3 (by decide) hl1 hl3
  have d23 := zs_cec_disj_at hV h2 h3 (by decide) hl2 hl3
  have d01_2 := zs_cec_inter_union_l d02 d12
  have d012_3 := zs_cec_inter_union_l (zs_cec_inter_union_l d03 d13) d23
  exact ⟨(((l0.At (ρ.base 0)).union (l1.At (ρ.base 1))).union (l2.At (ρ.base 2))).union
      (l3.At (ρ.base 3)),
    sep_iff.mpr ⟨_, _, rfl, d012_3,
      sep_iff.mpr ⟨_, _, rfl, d01_2, sep_iff.mpr ⟨_, _, rfl, d01, rfl, rfl⟩, rfl⟩, rfl⟩⟩

public theorem zs_cec_mk_sep5 {cfg : ZSCfg} {ρ : Placement} (hV : ZSValidPlacement cfg ρ)
    (hnum : 5 ≤ cfg.numRegions) {l0 l1 l2 l3 l4 : List UInt8}
    (hl0 : l0.length = ρ.size 0) (hl1 : l1.length = ρ.size 1)
    (hl2 : l2.length = ρ.size 2) (hl3 : l3.length = ρ.size 3) (hl4 : l4.length = ρ.size 4) :
    ∃ m : Mem 64,
      (bytes (ρ.base 0) l0 ⋆ bytes (ρ.base 1) l1 ⋆ bytes (ρ.base 2) l2 ⋆
        bytes (ρ.base 3) l3 ⋆ bytes (ρ.base 4) l4) m := by
  have h0 : 0 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h1 : 1 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h2 : 2 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h3 : 3 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h4 : 4 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  obtain ⟨m4, hm4⟩ := zs_cec_mk_sep4 hV (Nat.le_trans (by decide) hnum) hl0 hl1 hl2 hl3
  have d04 := zs_cec_disj_at hV h0 h4 (by decide) hl0 hl4
  have d14 := zs_cec_disj_at hV h1 h4 (by decide) hl1 hl4
  have d24 := zs_cec_disj_at hV h2 h4 (by decide) hl2 hl4
  have d34 := zs_cec_disj_at hV h3 h4 (by decide) hl3 hl4
  have hd : m4.inter (l4.At (ρ.base 4)) = ∅ := by
    obtain ⟨hd0123, _, _, _, _⟩ := zs_cec_sep4_get?_iff
      (by have := hV.fits 0 h0; omega) (by have := hV.fits 1 h1; omega)
      (by have := hV.fits 2 h2; omega) (by have := hV.fits 3 h3; omega) hm4
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
    rcases hd0123 a (by
        rw [ExtHashMap.get?_eq_getElem?]
        exact ExtHashMap.mem_iff_isSome_getElem?.mp ha.1) with
      ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp d04 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨(mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩, ha.2⟩)
    · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp d14 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨(mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩, ha.2⟩)
    · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp d24 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨(mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩, ha.2⟩)
    · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp d34 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨(mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩, ha.2⟩)
  exact ⟨m4.union (l4.At (ρ.base 4)), sep_iff.mpr ⟨m4, l4.At (ρ.base 4), rfl, hd, hm4, rfl⟩⟩

public theorem zs_cecCtx_load_u64 {cx : BitVec 64} {s : CecCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} (q : Nat) (hq : q < 23) (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + BitVec.ofNat 64 (8 * q)) = some (s.u64s[q]'hq) := by
  unfold cecCtxMem at hm; rw [sep_assoc] at hm
  exact loadVal_array64 hq hm

public theorem zs_cecCtx_load_u32 {cx : BitVec 64} {s : CecCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} (j : Nat) (hj : j < 14) (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + BitVec.ofNat 64 (184 + 4 * j)) = some (s.u32s[j]'hj) := by
  unfold cecCtxMem at hm
  have hm' : (array (t := i32) (cx + 184#64) s.u32s ⋆ (array64 cx s.u64s ⋆ R)) m := by fperm hm
  have hld := loadVal_array (t := i32) (by decide) hj hm'
  simpa only [show i32.bytes = 4 from rfl,
    show (184#64 : BitVec 64) = BitVec.ofNat 64 184 from rfl,
    BitVec.add_assoc, ← BitVec.ofNat_add] using hld

public theorem zs_cec_loadVal_u32_eq {m₁ m₂ : Mem 64} {p₁ p₂ : BitVec 64} {off : Nat}
    {v₁ v₂ : BitVec 32}
    (hget : ∀ j < 4, m₁.get? (p₁ + BitVec.ofNat 64 (off + j)) =
      m₂.get? (p₂ + BitVec.ofNat 64 (off + j)))
    (hl1 : loadVal m₁ i32 (p₁ + BitVec.ofNat 64 off) = some v₁)
    (hl2 : loadVal m₂ i32 (p₂ + BitVec.ofNat 64 off) = some v₂) : v₁ = v₂ := by
  have heq : loadVal m₁ i32 (p₁ + BitVec.ofNat 64 off) =
      loadVal m₂ i32 (p₂ + BitVec.ofNat 64 off) := by
    apply zs_loadVal_congr; intro j hj
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hget j (by change j < 4 at hj; exact hj)
  rw [hl1, hl2] at heq; exact Option.some.inj heq

public theorem zs_cec_loadVal_u64_eq {m₁ m₂ : Mem 64} {p₁ p₂ : BitVec 64} {off : Nat}
    {v₁ v₂ : BitVec 64}
    (hget : ∀ j < 8, m₁.get? (p₁ + BitVec.ofNat 64 (off + j)) =
      m₂.get? (p₂ + BitVec.ofNat 64 (off + j)))
    (hl1 : loadVal m₁ i64 (p₁ + BitVec.ofNat 64 off) = some v₁)
    (hl2 : loadVal m₂ i64 (p₂ + BitVec.ofNat 64 off) = some v₂) : v₁ = v₂ := by
  have heq : loadVal m₁ i64 (p₁ + BitVec.ofNat 64 off) =
      loadVal m₂ i64 (p₂ + BitVec.ofNat 64 off) := by
    apply zs_loadVal_congr; intro j hj
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hget j (by change j < 8 at hj; exact hj)
  rw [hl1, hl2] at heq; exact Option.some.inj heq

private theorem zs_cec_natOfBytes_le_3 {bs : List UInt8} (h : bs.length = 3) :
    Nat.ofBytes bs ≤ 16777215 := by
  match bs, h with
  | [b0, b1, b2], _ =>
    simp only [Nat.ofBytes, List.foldr_cons, List.foldr_nil]
    have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; omega

private theorem zs_cec_natOfBytes_zero_u32 {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (hld : loadVal m i32 a = some 0#32) (hbs : m.loadBytes a 4 = some bs) :
    Nat.ofBytes bs = 0 := by
  unfold loadVal at hld; rw [show i32.bytes = 4 from rfl, mem_loadInt_def, hbs] at hld
  simp only [Option.map_some, ofBits] at hld
  have hlen : bs.length = 4 := (zs_loadBytes_eq_some_iff.mp hbs).1
  match bs, hlen with
  | [b0, b1, b2, b3], _ =>
    have h0 := congrArg BitVec.toNat (Option.some.inj hld)
    simp only [Int.ofBytes, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofInt,
      show (0#32 : BitVec 32).toNat = 0 from rfl] at h0 ⊢
    have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt; omega

private theorem zs_cec_natOfBytes_zero_u64 {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (hld : loadVal m i64 a = some 0#64) (hbs : m.loadBytes a 8 = some bs) :
    Nat.ofBytes bs = 0 := by
  unfold loadVal at hld; rw [show i64.bytes = 8 from rfl, mem_loadInt_def, hbs] at hld
  simp only [Option.map_some, ofBits] at hld
  have hlen : bs.length = 8 := (zs_loadBytes_eq_some_iff.mp hbs).1
  match bs, hlen with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have h0 := congrArg BitVec.toNat (Option.some.inj hld)
    simp only [Int.ofBytes, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofInt,
      show (0#64 : BitVec 64).toNat = 0 from rfl] at h0 ⊢
    have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
    have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt; omega

public theorem zs_cec_interpFn_not_ub_of_ok {M : Module} {f₁ : Nat} {fn : Fn}
    {args : Tup Val fn.as} {m m' : Mem 64} {r : Tup Val fn.rs}
    (hok : interpFn M f₁ fn args m = .ok r m') : ∀ f₂, interpFn M f₂ fn args m ≠ .ub := by
  intro f₂ hub
  have heq := interpFn_det_result hok (by intro h; cases h) hub (by intro h; cases h)
  cases heq

/-- Flattened contiguous byte image of the 11 carved arena buffers (`orig_aig .. dimacs_buf`). -/
@[expose] public def zsCecDataBytes (b : CecBufs) : List UInt8 :=
  bytesOf (t := i64) b.origW ++
  bytesOf (t := i64) b.newW ++
  bytesOf (t := i32) b.sub ++
  b.subPad ++
  bytesOf (t := i32) b.ht ++
  bytesOf (t := i64) b.outW ++
  bytesOf (t := i32) b.n2l ++
  bytesOf (t := i32) b.l2n ++
  bytesOf (t := i32) b.cone ++
  bytesOf (t := i32) b.lits ++
  b.dimBs

public theorem zsCecDataBytes_length (b : CecBufs) :
    (zsCecDataBytes b).length =
      8 * b.origW.length + 8 * b.newW.length + 4 * b.sub.length + b.subPad.length +
      4 * b.ht.length + 8 * b.outW.length + 4 * b.n2l.length + 4 * b.l2n.length +
      4 * b.cone.length + 4 * b.lits.length + b.dimBs.length := by
  unfold zsCecDataBytes
  simp only [List.length_append, bytesOf_length, show i64.bytes = 8 from rfl,
    show i32.bytes = 4 from rfl]

/-- Relative-offset buffer layout (independent of `work_base` and `sub_work` placement!). -/
@[expose] public def zsCecDataLayout (s : CecCtxState) (b : CecBufs) : Prop :=
  s.new_aig = s.orig_aig + BitVec.ofNat 64 (8 * s.orig_len.toNat) ∧
  s.subst = s.new_aig + BitVec.ofNat 64 (8 * s.new_cap.toNat) ∧
  s.ht = s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat + b.subPad.length) ∧
  s.out_pairs = s.ht + BitVec.ofNat 64 (4 * s.ht_cap.toNat) ∧
  s.node_to_local = s.out_pairs + BitVec.ofNat 64 (8 * s.n_out.toNat) ∧
  s.local_to_node = s.node_to_local + BitVec.ofNat 64 (4 * s.new_cap.toNat) ∧
  s.cone_buf = s.local_to_node + BitVec.ofNat 64 (4 * s.new_cap.toNat) ∧
  s.lits_buf = s.cone_buf + BitVec.ofNat 64 (4 * s.new_cap.toNat) ∧
  s.dimacs_buf = s.lits_buf + 16#64 ∧
  b.origW.length = s.orig_len.toNat ∧ b.newW.length = s.new_cap.toNat ∧
  b.sub.length = s.orig_len.toNat ∧ b.ht.length = s.ht_cap.toNat ∧
  b.outW.length = s.n_out.toNat ∧ b.n2l.length = s.new_cap.toNat ∧
  b.l2n.length = s.new_cap.toNat ∧ b.cone.length = s.new_cap.toNat ∧
  b.lits.length = 4 ∧ b.dimBs.length = s.dimacs_cap.toNat

public theorem zs_cecArenaData_eq_bytes {s : CecCtxState} {b : CecBufs}
    (hfit : (zsCecDataBytes b).length ≤ 2 ^ 64) (hl : zsCecDataLayout s b) :
    (array64 s.orig_aig b.origW ⋆
      array64 s.new_aig b.newW ⋆
      array (t := i32) s.subst b.sub ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array (t := i32) s.ht b.ht ⋆
      array64 s.out_pairs b.outW ⋆
      array (t := i32) s.node_to_local b.n2l ⋆
      array (t := i32) s.local_to_node b.l2n ⋆
      array (t := i32) s.cone_buf b.cone ⋆
      array (t := i32) s.lits_buf b.lits ⋆
      bytesMem s.dimacs_buf b.dimBs) = bytes s.orig_aig (zsCecDataBytes b) := by
  rcases hl with ⟨hnew, hsub, hht, hout, hn2l, hl2n, hcone, hlits, hdim,
    lo, ln, lsu, lht, lout, ln2l, ll2n, lcone, llits, ldim⟩
  have hlen := zsCecDataBytes_length b
  have hb8 : i64.bytes = 8 := rfl
  have hb4 : i32.bytes = 4 := rfl
  rw [FC.RegionBytes.array64_eq_bytes _ _ (by omega),
    FC.RegionBytes.array64_eq_bytes _ _ (by omega),
    FC.RegionBytes.array_i32_eq_bytes _ _ (by omega),
    FC.RegionBytes.array_i32_eq_bytes _ _ (by omega),
    FC.RegionBytes.array64_eq_bytes _ _ (by omega),
    FC.RegionBytes.array_i32_eq_bytes _ _ (by omega),
    FC.RegionBytes.array_i32_eq_bytes _ _ (by omega),
    FC.RegionBytes.array_i32_eq_bytes _ _ (by omega),
    FC.RegionBytes.array_i32_eq_bytes _ _ (by omega),
    ← bytesMem_eq_bytes _ _ (by rw [bytesOf_length, hb8]; omega),
    ← bytesMem_eq_bytes _ _ (by rw [bytesOf_length, hb8]; omega),
    ← bytesMem_eq_bytes _ _ (by rw [bytesOf_length, hb4]; omega),
    ← bytesMem_eq_bytes _ _ (by rw [bytesOf_length, hb4]; omega),
    ← bytesMem_eq_bytes _ _ (by rw [bytesOf_length, hb8]; omega),
    ← bytesMem_eq_bytes _ _ (by rw [bytesOf_length, hb4]; omega),
    ← bytesMem_eq_bytes _ _ (by rw [bytesOf_length, hb4]; omega),
    ← bytesMem_eq_bytes _ _ (by rw [bytesOf_length, hb4]; omega),
    ← bytesMem_eq_bytes _ _ (by rw [bytesOf_length, hb4]; omega)]
  rw [← bytesMem_eq_bytes _ _ hfit]
  unfold zsCecDataBytes
  have h1 : bytesMem s.orig_aig (bytesOf (t := i64) b.origW ++
      (bytesOf (t := i64) b.newW ++ (bytesOf (t := i32) b.sub ++ (b.subPad ++
      (bytesOf (t := i32) b.ht ++ (bytesOf (t := i64) b.outW ++ (bytesOf (t := i32) b.n2l ++
      (bytesOf (t := i32) b.l2n ++ (bytesOf (t := i32) b.cone ++
      (bytesOf (t := i32) b.lits ++ b.dimBs)))))))))) =
      bytesMem s.orig_aig (bytesOf (t := i64) b.origW) ⋆
      bytesMem s.new_aig (bytesOf (t := i64) b.newW) ⋆
      bytesMem s.subst (bytesOf (t := i32) b.sub) ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      bytesMem s.ht (bytesOf (t := i32) b.ht) ⋆
      bytesMem s.out_pairs (bytesOf (t := i64) b.outW) ⋆
      bytesMem s.node_to_local (bytesOf (t := i32) b.n2l) ⋆
      bytesMem s.local_to_node (bytesOf (t := i32) b.l2n) ⋆
      bytesMem s.cone_buf (bytesOf (t := i32) b.cone) ⋆
      bytesMem s.lits_buf (bytesOf (t := i32) b.lits) ⋆
      bytesMem s.dimacs_buf b.dimBs := by
    rw [bytesMem_append, show s.orig_aig + BitVec.ofNat 64 (bytesOf (t := i64) b.origW).length =
        s.new_aig by rw [bytesOf_length, hb8, lo, hnew]]
    rw [bytesMem_append, show s.new_aig + BitVec.ofNat 64 (bytesOf (t := i64) b.newW).length =
        s.subst by rw [bytesOf_length, hb8, ln, hsub]]
    rw [bytesMem_append, show s.subst + BitVec.ofNat 64 (bytesOf (t := i32) b.sub).length =
        s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat) by rw [bytesOf_length, hb4, lsu]]
    rw [bytesMem_append, show s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat) +
        BitVec.ofNat 64 b.subPad.length = s.ht by rw [ptr_add_ofNat_assoc, hht]]
    rw [bytesMem_append, show s.ht + BitVec.ofNat 64 (bytesOf (t := i32) b.ht).length =
        s.out_pairs by rw [bytesOf_length, hb4, lht, hout]]
    rw [bytesMem_append, show s.out_pairs + BitVec.ofNat 64 (bytesOf (t := i64) b.outW).length =
        s.node_to_local by rw [bytesOf_length, hb8, lout, hn2l]]
    rw [bytesMem_append, show s.node_to_local + BitVec.ofNat 64 (bytesOf (t := i32) b.n2l).length =
        s.local_to_node by rw [bytesOf_length, hb4, ln2l, hl2n]]
    rw [bytesMem_append, show s.local_to_node + BitVec.ofNat 64 (bytesOf (t := i32) b.l2n).length =
        s.cone_buf by rw [bytesOf_length, hb4, ll2n, hcone]]
    rw [bytesMem_append, show s.cone_buf + BitVec.ofNat 64 (bytesOf (t := i32) b.cone).length =
        s.lits_buf by rw [bytesOf_length, hb4, lcone, hlits]]
    rw [bytesMem_append, show s.lits_buf + BitVec.ofNat 64 (bytesOf (t := i32) b.lits).length =
        s.dimacs_buf by rw [bytesOf_length, hb4, llits, hdim]]
    simp only [sep_assoc]
  simpa only [List.append_assoc] using h1.symm

/-! ## 2. Init-Phase 4-Region Placement & `cec_parse_problem` Lock-Step Relocation -/

@[expose] public def zsCecInitPlacement (q0 q1 q2 : BitVec 64)
    (s0 s1 workCap : Nat) : Placement where
  base
    | 0 => q0
    | 1 => q1
    | 2 => q2
    | 3 => q2 + 240#64
    | _ => 0#64
  size
    | 0 => s0
    | 1 => s1
    | 2 => 240
    | 3 => workCap - 240
    | _ => 0

private theorem zsCecInitPlacement_valid (wh : Bool) {q0 q1 q2 : BitVec 64} {s0 s1 workCap : Nat}
    (h240 : 240 ≤ workCap)
    (hV3 : ZSValidPlacement zsScalar3Cfg (zsCustom3Placement q0 q1 q2 s0 s1 workCap)) :
    ZSValidPlacement (zsCecInitCfg wh) (zsCecInitPlacement q0 q1 q2 s0 s1 workCap) := by
  have hf0 : q0.toNat + s0 < 2 ^ 64 := hV3.fits 0 (by decide)
  have hf1 : q1.toNat + s1 < 2 ^ 64 := hV3.fits 1 (by decide)
  have hf2 : q2.toNat + workCap < 2 ^ 64 := hV3.fits 2 (by decide)
  have hal2 : q2.toNat % 8 = 0 := hV3.aligned 2 (by decide) rfl
  have h240_tn : (q2 + 240#64).toNat = q2.toNat + 240 := by
    rw [BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have htot3 : s0 + s1 + workCap ≤ qbe3MaxBytes := by
    have ht := hV3.totalSize
    unfold zsTotalSize at ht
    simp only [zsScalar3Cfg, ZSCfg.numRegions, zsCustom3Placement, List.length_cons,
      List.length_nil, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at ht; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    match r with
    | 0 => exact hV3.nonnull 0 (by decide)
    | 1 => exact hV3.nonnull 1 (by decide)
    | 2 => exact hV3.nonnull 2 (by decide)
    | 3 =>
      intro hz; have hn := congrArg BitVec.toNat hz
      change (q2 + 240#64).toNat = 0 at hn; omega
    | _ + 4 => simp [zsCecInitCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr hal
    match r with
    | 0 | 1 => cases hal
    | 2 => exact hal2
    | 3 => change (q2 + 240#64).toNat % 8 = 0; omega
    | _ + 4 => simp [zsCecInitCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 3 => simp [zsCecInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 =>
      simp only [zsCecInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; exact Nat.le_refl 240
    | _ + 4 => simp [zsCecInitCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr
    match r with
    | 0 => exact hf0
    | 1 => exact hf1
    | 2 => change q2.toNat + 240 < 2 ^ 64; omega
    | 3 => change (q2 + 240#64).toNat + (workCap - 240) < 2 ^ 64; omega
    | _ + 4 => simp [zsCecInitCfg, ZSCfg.numRegions] at hr; omega
  · unfold zsTotalSize
    simp only [zsCecInitCfg, ZSCfg.numRegions, zsCecInitPlacement, List.length_cons,
      List.length_nil, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]; omega
  · intro r₁ hr₁ r₂ hr₂ hne p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩
    have hnum4 : (zsCecInitCfg wh).numRegions = 4 := rfl
    rw [hnum4] at hr₁ hr₂
    have to3 : ∀ r < 4, ∀ o < (zsCecInitPlacement q0 q1 q2 s0 s1 workCap).size r,
        p = (zsCecInitPlacement q0 q1 q2 s0 s1 workCap).base r + BitVec.ofNat 64 o →
        inRegion (zsCustom3Placement q0 q1 q2 s0 s1 workCap) (if r = 3 then 2 else r) p := by
      intro r hr o ho hp
      match r, hr with
      | 0, _ => exact ⟨o, ho, hp⟩
      | 1, _ => exact ⟨o, ho, hp⟩
      | 2, _ => exact ⟨o, by change o < 240 at ho; change o < workCap; omega, hp⟩
      | 3, _ =>
        have ho' : o < workCap - 240 := ho
        refine ⟨240 + o, by change 240 + o < workCap; omega, ?_⟩
        rw [hp]; change q2 + 240#64 + BitVec.ofNat 64 o = q2 + BitVec.ofNat 64 (240 + o)
        rw [show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl, ptr_add_ofNat_assoc]
      | n + 4, hr => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hr))
    have h1' := to3 r₁ hr₁ o₁ ho₁ h1
    have h2' := to3 r₂ hr₂ o₂ ho₂ h2
    by_cases h23 : (r₁ = 2 ∧ r₂ = 3) ∨ (r₁ = 3 ∧ r₂ = 2)
    · rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ho1' : o₁ < 240 := ho₁
        have ho2' : o₂ < workCap - 240 := ho₂
        have hn := congrArg BitVec.toNat (h1.symm.trans h2)
        change (q2 + BitVec.ofNat 64 o₁).toNat = ((q2 + 240#64) + BitVec.ofNat 64 o₂).toNat at hn
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hn
        conv at hn => rhs; rw [BitVec.toNat_add, h240_tn, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · have ho1' : o₁ < workCap - 240 := ho₁
        have ho2' : o₂ < 240 := ho₂
        have hn := congrArg BitVec.toNat (h1.symm.trans h2)
        change ((q2 + 240#64) + BitVec.ofNat 64 o₁).toNat = (q2 + BitVec.ofNat 64 o₂).toNat at hn
        conv at hn => lhs; rw [BitVec.toNat_add, h240_tn, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        conv at hn => rhs; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · exact hV3.disjoint (if r₁ = 3 then 2 else r₁)
        (by change _ < 3; split <;> omega)
        (if r₂ = 3 then 2 else r₂)
        (by change _ < 3; split <;> omega)
        (by split <;> split <;> omega) p h1' h2'

/-- Initial `CecCtxState` for any separated `zsCecInitCfg wh` placement `ρ` over pre-existing prefix
`s0` (`work_base = ρ.base 3 - 240#64`). -/
private def zsCecInitPlacementState (s0 : CecCtxState) (wh : Bool) (ρ : Placement)
    (nOps : BitVec 32) : CecCtxState :=
  { s0 with
    work_base := ρ.base 3 - 240#64
    work_end := ρ.base 3 + BitVec.ofNat 64 (ρ.size 3)
    prob_ptr := ρ.base 0
    pos_ptr := ρ.base 0
    prob_end := ρ.base 0 + BitVec.ofNat 64 (ρ.size 0)
    hints_ptr := if wh then ρ.base 1 else 0#64
    hints_pos := if wh then ρ.base 1 + 8#64 else 0#64
    hints_end := if wh then ρ.base 1 + BitVec.ofNat 64 (ρ.size 1) else 0#64
    vm_ctx := 0#64
    wasm_fuel := 0#64
    sat_fuel := 100000000#64
    n_ops := if wh then nOps else 0#32
    kitten_ok := 0#32
    kitten_max_v := 0#32 }

private theorem zsCecInitPlacementState_eq_init {s0 : CecCtxState} {q0 q1 q2 : BitVec 64}
    {l0 l1 workCap : Nat} {nOps : BitVec 32} (h240 : 240 ≤ workCap) :
    zsCecInitPlacementState s0 (l1 != 0) (zsCecInitPlacement q0 q1 q2 l0 l1 workCap) nOps =
      zsCecInitStateOf s0 q0 q1 q2 l0 l1 workCap nOps := by
  have hwb : (q2 + 240#64) - 240#64 = q2 := BitVec.add_sub_cancel q2 240#64
  have hwe : (q2 + 240#64) + BitVec.ofNat 64 (workCap - 240) = q2 + BitVec.ofNat 64 workCap := by
    rw [show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl, ptr_add_ofNat_assoc,
      show 240 + (workCap - 240) = workCap by omega]
  simp only [zsCecInitPlacementState, zsCecInitStateOf, zsCecInitPlacement]
  rw [hwb, hwe]
  by_cases h0 : l1 = 0
  · subst h0; rfl
  · have hne : (l1 != 0) = true := by simp [h0]
    have hbeq : (l1 == 0) = false := beq_false_of_ne h0
    simp only [hne, hbeq, ↓reduceIte, Bool.false_eq_true]

private theorem zs_toCecCtx_toBytes_eq_bytesOf (s : CecCtxState) :
    (toCecCtx s).toBytes = bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s := by
  have hb8 : i64.bytes = 8 := rfl
  have hb4 : i32.bytes = 4 := rfl
  have hlen1 : (bytesOf (t := i64) s.u64s).length = 184 := by
    rw [bytesOf_length, hb8, cecCtxState_u64s_len]
  have hlen2 : (bytesOf (t := i32) s.u32s).length = 56 := by
    rw [bytesOf_length, hb4, cecCtxState_u32s_len]
  have hlen : (bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s).length = 240 := by
    rw [List.length_append, hlen1, hlen2]
  have hmem : (bytes 0#64 (bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s))
      ((toCecCtx s).toBytes.At 0#64) := by
    have heq := cecCtxMem_eq_bytes 0#64 s
    unfold cecCtxMem at heq
    rw [FC.RegionBytes.array64_eq_bytes _ _ (by rw [cecCtxState_u64s_len]; decide),
      FC.RegionBytes.array_i32_eq_bytes _ _ (by rw [cecCtxState_u32s_len]; decide),
      ← bytesMem_eq_bytes _ _ (by rw [hlen1]; decide),
      ← bytesMem_eq_bytes _ _ (by rw [hlen2]; decide),
      bytesMem_join (by rw [hlen1]),
      bytesMem_eq_bytes _ _ (by rw [hlen]; decide)] at heq
    exact (congrFun heq _).mpr rfl
  have h1 : (Eq ((bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s).At 0#64) ⋆ emp)
      ((toCecCtx s).toBytes.At 0#64) := by rw [sep_emp]; exact hmem
  have h2 : (Eq ((toCecCtx s).toBytes.At 0#64) ⋆ emp) ((toCecCtx s).toBytes.At 0#64) := by
    rw [sep_emp]
  have hl1 := loadBytes_sep_At (by rw [hlen]; decide) h1
  have hl2 := loadBytes_sep_At (by rw [toCecCtx_toBytes_len]; decide) h2
  rw [hlen] at hl1; rw [show (toCecCtx s).toBytes.length = 240 from toCecCtx_toBytes_len s] at hl2
  rw [hl1, Option.some.injEq] at hl2
  exact hl2.symm

private theorem zs_drop_append_exact {α : Type _} {xs ys : List α} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  rw [List.drop_append, h, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by rw [h]; exact Nat.le_refl _), List.nil_append]

private theorem zs_cecInit_memRel {s0 : CecCtxState} {wh : Bool} {ρa ρb : Placement}
    (hvp : ZSValidPair (zsCecInitCfg wh) ρa ρb)
    (hsz2a : ρa.size 2 = 240)
    (hge240a : 240 < (ρa.base 3).toNat) (hge240b : 240 < (ρb.base 3).toNat)
    (h8h : wh = true → 8 ≤ ρa.size 1)
    {probBs hintsBs tailBs : List UInt8} {nOps : BitVec 32} {ma mb : Mem 64}
    (hl0 : probBs.length = ρa.size 0) (hl1 : hintsBs.length = ρa.size 1)
    (hl3 : tailBs.length = ρa.size 3)
    (hma : (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
      cecCtxMem (ρa.base 2) (zsCecInitPlacementState s0 wh ρa nOps) ⋆
      bytes (ρa.base 3) tailBs) ma)
    (hmb : (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
      cecCtxMem (ρb.base 2) (zsCecInitPlacementState s0 wh ρb nOps) ⋆
      bytes (ρb.base 3) tailBs) mb) :
    ZSMemRel (zsCecInitCfg wh) ρa ρb ma mb := by
  let sa := zsCecInitPlacementState s0 wh ρa nOps
  let sb := zsCecInitPlacementState s0 wh ρb nOps
  have hnum4 : (zsCecInitCfg wh).numRegions = 4 := rfl
  have h0_lt : 0 < (zsCecInitCfg wh).numRegions := by rw [hnum4]; decide
  have h1_lt : 1 < (zsCecInitCfg wh).numRegions := by rw [hnum4]; decide
  have h2_lt : 2 < (zsCecInitCfg wh).numRegions := by rw [hnum4]; decide
  have h3_lt : 3 < (zsCecInitCfg wh).numRegions := by rw [hnum4]; decide
  have hsz0 : ρb.size 0 = ρa.size 0 := (hvp.sameSize 0 h0_lt).symm
  have hsz1 : ρb.size 1 = ρa.size 1 := (hvp.sameSize 1 h1_lt).symm
  have hsz2b : ρb.size 2 = 240 := (hvp.sameSize 2 h2_lt).symm.trans hsz2a
  have hsz3 : ρb.size 3 = ρa.size 3 := (hvp.sameSize 3 h3_lt).symm
  have hma_b : (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
      bytes (ρa.base 2) (toCecCtx sa).toBytes ⋆ bytes (ρa.base 3) tailBs) ma := by
    rwa [cecCtxMem_eq_bytes] at hma
  have hmb_b : (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
      bytes (ρb.base 2) (toCecCtx sb).toBytes ⋆ bytes (ρb.base 3) tailBs) mb := by
    rwa [cecCtxMem_eq_bytes] at hmb
  have hlt2a : (toCecCtx sa).toBytes.length = 240 := toCecCtx_toBytes_len sa
  have hlt2b : (toCecCtx sb).toBytes.length = 240 := toCecCtx_toBytes_len sb
  obtain ⟨hda, ga0, ga1, ga2, ga3⟩ := zs_cec_sep4_get?_iff
    (by have := hvp.valid₁.fits 0 h0_lt; omega)
    (by have := hvp.valid₁.fits 1 h1_lt; omega)
    (by have := hvp.valid₁.fits 2 h2_lt; omega)
    (by have := hvp.valid₁.fits 3 h3_lt; omega) hma_b
  obtain ⟨hdb, gb0, gb1, gb2, gb3⟩ := zs_cec_sep4_get?_iff
    (by have := hvp.valid₂.fits 0 h0_lt; omega)
    (by have := hvp.valid₂.fits 1 h1_lt; omega)
    (by have := hvp.valid₂.fits 2 h2_lt; omega)
    (by have := hvp.valid₂.fits 3 h3_lt; omega) hmb_b
  have hctx_a : (cecCtxMem (ρa.base 2) sa ⋆
      (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆ bytes (ρa.base 3) tailBs)) ma := by
    fperm hma
  have hctx_b : (cecCtxMem (ρb.base 2) sb ⋆
      (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆ bytes (ρb.base 3) tailBs)) mb := by
    fperm hmb
  have hscal_ctx : ∀ o (ho : o < 240), (zsCecInitCtxDesc wh).isScalarByte o = true →
      (toCecCtx sa).toBytes[o]'(by omega) = (toCecCtx sb).toBytes[o]'(by omega) := by
    intro o ho hsc
    have hq_range : (wh = false ∧ 40 ≤ o ∧ o < 64) ∨ 152 ≤ o := by
      have hall : ∀ w : Bool, ((List.range 240).all fun k =>
          !(zsCecInitCtxDesc w).isScalarByte k ||
            (!w && decide (40 ≤ k ∧ k < 64)) || decide (152 ≤ k)) = true := by
        intro w; cases w <;> t_kernel_rfl
      have h1 := List.all_eq_true.mp (hall wh) o (List.mem_range.mpr ho)
      rw [hsc] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at h1
      exact h1
    have hdrop152 : (toCecCtx sa).toBytes.drop 152 = (toCecCtx sb).toBytes.drop 152 := by
      have hu : ∀ s : CecCtxState, (toCecCtx s).toBytes =
          bytesOf (t := i64) (s.u64s.take 19) ++
          (bytesOf (t := i64) (s.u64s.drop 19) ++ bytesOf (t := i32) s.u32s) := fun s => by
        have hba : bytesOf (t := i64) (s.u64s.take 19) ++ bytesOf (t := i64) (s.u64s.drop 19) =
            bytesOf (t := i64) s.u64s := by
          unfold bytesOf; rw [← List.flatMap_append, List.take_append_drop]
        rw [← List.append_assoc, hba, zs_toCecCtx_toBytes_eq_bytesOf]
      have hl19 : ∀ s : CecCtxState, (bytesOf (t := i64) (s.u64s.take 19)).length = 152 :=
        fun s => by simp [bytesOf_length, show i64.bytes = 8 from rfl]
      rw [hu sa, hu sb, zs_drop_append_exact (hl19 sa), zs_drop_append_exact (hl19 sb)]
      rfl
    rcases hq_range with ⟨hwhf, h40, h64⟩ | h152
    · subst hwhf
      have hslice : ∀ k < 3, ((toCecCtx sa).toBytes.drop (40 + 8 * k)).take 8 =
          ((toCecCtx sb).toBytes.drop (40 + 8 * k)).take 8 := fun k hk => by
        match k with
        | 0 =>
          rw [CecCtx.slice_hints_ptr, CecCtx.slice_hints_ptr]
          simp [sa, sb, zsCecInitPlacementState, toCecCtx]
        | 1 =>
          rw [CecCtx.slice_hints_pos, CecCtx.slice_hints_pos]
          simp [sa, sb, zsCecInitPlacementState, toCecCtx]
        | 2 =>
          rw [CecCtx.slice_hints_end, CecCtx.slice_hints_end]
          simp [sa, sb, zsCecInitPlacementState, toCecCtx]
        | _ + 3 => omega
      let k := (o - 40) / 8; let j := (o - 40) % 8
      have hk : k < 3 := by omega
      have hj : j < 8 := by omega
      have h1 := congrArg (fun l => l[j]?) (hslice k hk)
      rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj,
        List.getElem?_drop, List.getElem?_drop,
        show 40 + 8 * k + j = o by omega,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    · have h1 := congrArg (fun l => l[o - 152]?) hdrop152
      rw [List.getElem?_drop, List.getElem?_drop, show 152 + (o - 152) = o by omega,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hda p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, h0_lt, i, by omega, rfl⟩
    · exact ⟨1, h1_lt, i, by omega, rfl⟩
    · exact ⟨2, h2_lt, i, by omega, rfl⟩
    · exact ⟨3, h3_lt, i, by omega, rfl⟩
  · intro p hp
    rcases hdb p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, h0_lt, i, by omega, rfl⟩
    · exact ⟨1, h1_lt, i, by omega, rfl⟩
    · exact ⟨2, h2_lt, i, by omega, rfl⟩
    · exact ⟨3, h3_lt, i, by omega, rfl⟩
  · intro r hr off hoff
    match r with
    | 0 => rw [ga0 off (by omega), gb0 off (by omega)]
    | 1 => rw [ga1 off (by omega), gb1 off (by omega)]
    | 2 => rw [ga2 off (by omega), gb2 off (by omega)]; simp
    | 3 => rw [ga3 off (by omega), gb3 off (by omega)]
    | _ + 4 => rw [hnum4] at hr; omega
  · intro r hr off hoff hsc
    match r with
    | 0 => rw [ga0 off (by omega), gb0 off (by omega)]
    | 1 => rw [ga1 off (by omega), gb1 off (by omega)]
    | 2 =>
      rw [ga2 off (by omega), gb2 off (by omega)]
      exact congrArg some (hscal_ctx off (by omega) hsc)
    | 3 => rw [ga3 off (by omega), gb3 off (by omega)]
    | _ + 4 => rw [hnum4] at hr; omega
  · intro r hr sd hsd q hq v₁ v₂ hl1 hl2
    match r with
    | 0 | 1 | 3 =>
      simp [zsCecInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 =>
      simp only [zsCecInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd
      have hq19 : q < 19 := by
        by_cases h : q < 19; · exact h
        · exfalso; apply hq
          by_cases h30 : q < 30
          · have hall : ∀ w : Bool, ((List.range 11).all fun k =>
                (zsCecInitCtxDesc w).slotKind (19 + k) == .scal) = true := by
              intro w; cases w <;> t_kernel_rfl
            have h1 := List.all_eq_true.mp (hall wh) (q - 19) (List.mem_range.mpr (by omega))
            rw [show 19 + (q - 19) = q by omega] at h1; exact beq_iff_eq.mp h1
          · unfold ZSStructDesc.slotKind zsCecInitCtxDesc
            simp [show ¬ 8 * q + 8 ≤ 240 by omega]
      have hv1 := Option.some.inj (hl1.symm.trans (zs_cecCtx_load_u64 q (by omega) hctx_a))
      have hv2 := Option.some.inj (hl2.symm.trans (zs_cecCtx_load_u64 q (by omega) hctx_b))
      subst hv1; subst hv2
      match q with
      | 0 => exact ⟨h3_lt, hge240a, hge240b, rfl, rfl⟩
      | 1 =>
        exact ⟨h3_lt, ρa.size 3, Nat.zero_le _, Nat.le_refl _, rfl,
          by change ρb.base 3 + BitVec.ofNat 64 (ρb.size 3) = _; rw [hsz3]⟩
      | 2 | 3 =>
        exact ⟨h0_lt, 0, Nat.zero_le _, Nat.zero_le _,
          by change ρa.base 0 = ρa.base 0 + BitVec.ofNat 64 0; simp,
          by change ρb.base 0 = ρb.base 0 + BitVec.ofNat 64 0; simp⟩
      | 4 =>
        exact ⟨h0_lt, ρa.size 0, Nat.zero_le _, Nat.le_refl _, rfl,
          by change ρb.base 0 + BitVec.ofNat 64 (ρb.size 0) = _; rw [hsz0]⟩
      | 5 =>
        cases wh with
        | false => exact False.elim (hq rfl)
        | true =>
          exact ⟨h1_lt, 0, Nat.zero_le _, Nat.zero_le _,
            by change ρa.base 1 = ρa.base 1 + BitVec.ofNat 64 0; simp,
            by change ρb.base 1 = ρb.base 1 + BitVec.ofNat 64 0; simp⟩
      | 6 =>
        cases wh with
        | false => exact False.elim (hq rfl)
        | true =>
          have h8 := h8h rfl
          exact ⟨h1_lt, 8, Nat.zero_le _, h8, rfl, rfl⟩
      | 7 =>
        cases wh with
        | false => exact False.elim (hq rfl)
        | true =>
          exact ⟨h1_lt, ρa.size 1, Nat.zero_le _, Nat.le_refl _, rfl,
            by change ρb.base 1 + BitVec.ofNat 64 (ρb.size 1) = _; rw [hsz1]⟩
      | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
        exact ⟨h3_lt, Or.inl rfl⟩
      | _ + 19 => omega
    | _ + 4 => rw [hnum4] at hr; omega
  · intro r hr sd hsd fr hfr
    match r with
    | 0 | 1 | 3 => simp [zsCecInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 =>
      simp only [zsCecInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; cases hfr
    | _ + 4 => rw [hnum4] at hr; omega
  · intro r hr sd hsd fr hfr
    match r with
    | 0 | 1 | 3 => simp [zsCecInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 =>
      simp only [zsCecInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; cases hfr
    | _ + 4 => rw [hnum4] at hr; omega

/-- Chains `cec_parse_problem` across `ρ₁ → ρm → ρ₂` on `zsCecInitCfg wh` for arbitrary identical
buffers `(probBs, hintsBs, workBs)` and arbitrary two valid 8B-aligned placements! -/
public theorem zs_cecParseProblem_reloc_arb {probBs hintsBs workBs : List UInt8}
    {s0 : CecCtxState} {q0 q1 q2 p0 p1 p2 : BitVec 64} {mJ₁ mJ₂ : Mem 64}
    (hfit : probBs.length + hintsBs.length + workBs.length ≤ qbe3MaxBytes)
    (h240 : 240 ≤ workBs.length)
    (hV3_1 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement q0 q1 q2 probBs.length hintsBs.length workBs.length))
    (hV3_2 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement p0 p1 p2 probBs.length hintsBs.length workBs.length))
    (hhintsOk : hintsBs.length = 0 ∨
      (8 ≤ hintsBs.length ∧ (rd32At hintsBs 0).toBitVec = 843597123#32))
    (hmJ₁ : let nOps := if hintsBs.length = 0 then 0#32 else (rd32At hintsBs 4).toBitVec
      let sJ₁ := zsCecInitStateOf s0 q0 q1 q2 probBs.length hintsBs.length workBs.length nOps
      (cecCtxMem q2 sJ₁ ⋆ bytesMem (q2 + 240#64) (workBs.drop 240) ⋆
        bytesMem q0 probBs ⋆ bytesMem q1 hintsBs) mJ₁)
    (hmJ₂ : let nOps := if hintsBs.length = 0 then 0#32 else (rd32At hintsBs 4).toBitVec
      let sJ₂ := zsCecInitStateOf s0 p0 p1 p2 probBs.length hintsBs.length workBs.length nOps
      (cecCtxMem p2 sJ₂ ⋆ bytesMem (p2 + 240#64) (workBs.drop 240) ⋆
        bytesMem p0 probBs ⋆ bytesMem p1 hintsBs) mJ₂) :
    let wh := hintsBs.length != 0
    let ρ₁ := zsCecInitPlacement q0 q1 q2 probBs.length hintsBs.length workBs.length
    let ρ₂ := zsCecInitPlacement p0 p1 p2 probBs.length hintsBs.length workBs.length
    ∃ (okP : Bool) (fp₁ fp₂ : Nat) (mP₁ mP₂ : Mem 64),
      interpFn cecLinkedMod fp₁ zsCecFnParseProb (q2, ()) mJ₁ = .ok (okP, ()) mP₁ ∧
      interpFn cecLinkedMod fp₂ zsCecFnParseProb (p2, ()) mJ₂ = .ok (okP, ()) mP₂ ∧
      (∀ o < 240, (zsCecInitCtxDesc wh).isScalarByte o = true →
        mP₁.get? (ρ₁.base 2 + BitVec.ofNat 64 o) = mP₂.get? (ρ₂.base 2 + BitVec.ofNat 64 o)) ∧
      (∀ o < workBs.length - 240,
        mP₁.get? (ρ₁.base 3 + BitVec.ofNat 64 o) = mP₂.get? (ρ₂.base 3 + BitVec.ofNat 64 o)) ∧
      (∀ (sP₁ sP₂ : CecCtxState) {bP₁ bP₂ : CecBufs} {R1 R2 : Mem 64 → Prop},
        sP₁.work_base = q2 → sP₁.prob_ptr = q0 →
        sP₁.prob_end = q0 + BitVec.ofNat 64 probBs.length →
        (cecArenaMem sP₁ bP₁ ⋆ R1) mP₁ →
        sP₂.work_base = p2 → sP₂.prob_ptr = p0 →
        sP₂.prob_end = p0 + BitVec.ofNat 64 probBs.length →
        (cecArenaMem sP₂ bP₂ ⋆ R2) mP₂ →
        sP₁.pos_ptr.toNat - sP₁.prob_ptr.toNat = sP₂.pos_ptr.toNat - sP₂.prob_ptr.toNat ∧
        sP₁.prob_ptr.toNat ≤ sP₁.pos_ptr.toNat ∧ sP₁.pos_ptr.toNat ≤ sP₁.prob_end.toNat ∧
        sP₂.prob_ptr.toNat ≤ sP₂.pos_ptr.toNat) ∧
      (okP = true →
        let nOps := if hintsBs.length = 0 then 0#32 else (rd32At hintsBs 4).toBitVec
        let sJ₁ := zsCecInitStateOf s0 q0 q1 q2 probBs.length hintsBs.length workBs.length nOps
        let sJ₂ := zsCecInitStateOf s0 p0 p1 p2 probBs.length hintsBs.length workBs.length nOps
        ∃ sP₁ bP₁ orig₁ ng₁ outs₁ sP₂ bP₂ orig₂ ng₂ outs₂,
          sP₁.work_base = q2 ∧ sP₁.work_end = sJ₁.work_end ∧
          sP₁.prob_ptr = q0 ∧ sP₁.prob_end = sJ₁.prob_end ∧
          sP₁.hints_ptr = sJ₁.hints_ptr ∧ sP₁.hints_pos = sJ₁.hints_pos ∧
          sP₁.hints_end = sJ₁.hints_end ∧ sP₁.n_ops = nOps ∧
          sP₁.kissat_hdr = s0.kissat_hdr ∧ sP₁.kitten_ok = 0#32 ∧ sP₁.kitten_max_v = 0#32 ∧
          sP₁.out_ok = 0#32 ∧ sP₁.cex_found = 0#32 ∧ sP₁.sat_fuel = 100000000#64 ∧
          sP₁.vm_ctx = 0#64 ∧ sP₁.wasm_fuel = 0#64 ∧
          CecModelInv sP₁ bP₁ orig₁ ng₁ outs₁ ∧
          SubstOk orig₁ ng₁ (bP₁.sub.map UInt32.ofBitVec).toArray sP₁.cur.toNat ∧
          parseCecProb probBs = some ⟨orig₁, outs₁⟩ ∧
          sP₁.orig_len.toNat ≤ sP₁.new_cap.toNat ∧
          (cecArenaMem sP₁ bP₁ ⋆ bytesMem q0 probBs ⋆ bytesMem q1 hintsBs) mP₁ ∧
          sP₂.work_base = p2 ∧ sP₂.work_end = sJ₂.work_end ∧
          sP₂.prob_ptr = p0 ∧ sP₂.prob_end = sJ₂.prob_end ∧
          sP₂.hints_ptr = sJ₂.hints_ptr ∧ sP₂.hints_pos = sJ₂.hints_pos ∧
          sP₂.hints_end = sJ₂.hints_end ∧ sP₂.n_ops = nOps ∧
          sP₂.kissat_hdr = s0.kissat_hdr ∧ sP₂.kitten_ok = 0#32 ∧ sP₂.kitten_max_v = 0#32 ∧
          sP₂.out_ok = 0#32 ∧ sP₂.cex_found = 0#32 ∧ sP₂.sat_fuel = 100000000#64 ∧
          sP₂.vm_ctx = 0#64 ∧ sP₂.wasm_fuel = 0#64 ∧
          CecModelInv sP₂ bP₂ orig₂ ng₂ outs₂ ∧
          SubstOk orig₂ ng₂ (bP₂.sub.map UInt32.ofBitVec).toArray sP₂.cur.toNat ∧
          parseCecProb probBs = some ⟨orig₂, outs₂⟩ ∧
          sP₂.orig_len.toNat ≤ sP₂.new_cap.toNat ∧
          (cecArenaMem sP₂ bP₂ ⋆ bytesMem p0 probBs ⋆ bytesMem p1 hintsBs) mP₂) := by
  haveI : ModuleNoStackAlloc cecLinkedMod := ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
  let wh := hintsBs.length != 0
  let nOps := if hintsBs.length = 0 then 0#32 else (rd32At hintsBs 4).toBitVec
  let tailBs := workBs.drop 240
  let workCap := workBs.length
  let ρ₁ := zsCecInitPlacement q0 q1 q2 probBs.length hintsBs.length workCap
  let ρ₂ := zsCecInitPlacement p0 p1 p2 probBs.length hintsBs.length workCap
  have hV₁ := zsCecInitPlacement_valid wh h240 hV3_1
  have hV₂ := zsCecInitPlacement_valid wh h240 hV3_2
  have hnum4 : (zsCecInitCfg wh).numRegions = 4 := rfl
  have h0_lt : 0 < (zsCecInitCfg wh).numRegions := by rw [hnum4]; decide
  have h1_lt : 1 < (zsCecInitCfg wh).numRegions := by rw [hnum4]; decide
  have h2_lt : 2 < (zsCecInitCfg wh).numRegions := by rw [hnum4]; decide
  have h3_lt : 3 < (zsCecInitCfg wh).numRegions := by rw [hnum4]; decide
  have hsz12 : ∀ r < (zsCecInitCfg wh).numRegions, ρ₁.size r = ρ₂.size r := fun r hr => by
    match r with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => rw [hnum4] at hr; omega
  obtain ⟨ρm, hVm, hsz_m1, _, hge40, _, _, _, hG1, hG2⟩ :=
    ZSGoodPair.exists_mid (by rw [hnum4]; decide) hV₁ hV₂ hsz12
  have hsz_1m : ∀ r < 4, ρ₁.size r = ρm.size r :=
    fun r hr => (hsz_m1 r (by rw [hnum4]; exact hr)).symm
  have hlen0 : probBs.length = probBs.length := rfl
  have hlen1 : hintsBs.length = hintsBs.length := rfl
  have hlen3 : tailBs.length = workCap - 240 := List.length_drop
  have h8h : wh = true → 8 ≤ hintsBs.length := by
    intro hw
    rcases hhintsOk with hz | ⟨h8, _⟩
    · simp [wh, hz] at hw
    · exact h8
  let sJm := zsCecInitPlacementState s0 wh ρm nOps
  obtain ⟨mJm, hmJm⟩ := zs_cec_mk_sep4 hVm (by rw [hnum4]; decide)
    (l0 := probBs) (l1 := hintsBs) (l2 := (toCecCtx sJm).toBytes) (l3 := tailBs)
    (by rw [← hsz_1m 0 (by decide)]; exact hlen0)
    (by rw [← hsz_1m 1 (by decide)]; exact hlen1)
    (by rw [← hsz_1m 2 (by decide)]; exact toCecCtx_toBytes_len sJm)
    (by rw [← hsz_1m 3 (by decide)]; exact hlen3)
  have hmJm_ctx : (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
      cecCtxMem (ρm.base 2) sJm ⋆ bytes (ρm.base 3) tailBs) mJm := by
    rwa [cecCtxMem_eq_bytes]
  have hfit_all : probBs.length < 2 ^ 64 ∧ hintsBs.length < 2 ^ 64 ∧ workCap < 2 ^ 64 := by
    unfold qbe3MaxBytes at hfit; dsimp only [workCap]; omega
  have hmJ₁_b : (bytes (ρ₁.base 0) probBs ⋆ bytes (ρ₁.base 1) hintsBs ⋆
      cecCtxMem (ρ₁.base 2) (zsCecInitPlacementState s0 wh ρ₁ nOps) ⋆
      bytes (ρ₁.base 3) tailBs) mJ₁ := by
    dsimp only [ρ₁, wh]; rw [zsCecInitPlacementState_eq_init h240]
    dsimp only at hmJ₁
    rw [bytesMem_eq_bytes _ _ (by rw [List.length_drop]; omega),
      bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega)] at hmJ₁
    fperm hmJ₁
  have hmJ₂_b : (bytes (ρ₂.base 0) probBs ⋆ bytes (ρ₂.base 1) hintsBs ⋆
      cecCtxMem (ρ₂.base 2) (zsCecInitPlacementState s0 wh ρ₂ nOps) ⋆
      bytes (ρ₂.base 3) tailBs) mJ₂ := by
    dsimp only [ρ₂, wh]; rw [zsCecInitPlacementState_eq_init h240]
    dsimp only at hmJ₂
    rw [bytesMem_eq_bytes _ _ (by rw [List.length_drop]; omega),
      bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega)] at hmJ₂
    fperm hmJ₂
  have hge240_1 : 240 < (ρ₁.base 3).toNat := by
    change 240 < (q2 + 240#64).toNat
    have hf2 : q2.toNat + workCap < 2 ^ 64 := hV3_1.fits 2 (by decide)
    have hnn2 : q2 ≠ 0#64 := hV3_1.nonnull 2 (by decide)
    have hpos2 : 0 < q2.toNat := Nat.pos_of_ne_zero fun hz => hnn2 (BitVec.eq_of_toNat_eq hz)
    rw [BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hge240_2 : 240 < (ρ₂.base 3).toNat := by
    change 240 < (p2 + 240#64).toNat
    have hf2 : p2.toNat + workCap < 2 ^ 64 := hV3_2.fits 2 (by decide)
    have hnn2 : p2 ≠ 0#64 := hV3_2.nonnull 2 (by decide)
    have hpos2 : 0 < p2.toNat := Nat.pos_of_ne_zero fun hz => hnn2 (BitVec.eq_of_toNat_eq hz)
    rw [BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hge240_m : 240 < (ρm.base 3).toNat := Nat.lt_of_lt_of_le (by decide) (hge40 3 h3_lt)
  have hm_1m := zs_cecInit_memRel hG1.toValidPair rfl hge240_1 hge240_m h8h hlen0 hlen1 hlen3
    hmJ₁_b hmJm_ctx
  have hm_m2 := zs_cecInit_memRel hG2.toValidPair (hsz_m1 2 h2_lt) hge240_m hge240_2
    (by rw [hsz_m1 1 h1_lt]; exact h8h)
    (by rw [hsz_m1 0 h0_lt]; exact hlen0) (by rw [hsz_m1 1 h1_lt]; exact hlen1)
    (by rw [hsz_m1 3 h3_lt]; exact hlen3) hmJm_ctx hmJ₂_b
  -- Terminating spec-backed runs of `cec_parse_problem` on `mJ₁` and `mJ₂`.
  have hmem_pp : zsCecFnParseProb ∈ cecLinkedMod.fns :=
    List.mem_append_right _ (zs_mem_cecCore_drv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hhas_pp : ∀ xs m Q X, cecParseProblemSpec xs m Q X →
      zsCecLinkedOfMod "cec_parse_problem" [i64] [.bool] xs m Q X :=
    zs_cecLinked_row 31 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_drv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hrun_spec : ∀ (r0 r1 r2 : BitVec 64) (mJ : Mem 64)
      (hV3 : ZSValidPlacement zsScalar3Cfg
        (zsCustom3Placement r0 r1 r2 probBs.length hintsBs.length workCap))
      (hmJ : let sJ := zsCecInitStateOf s0 r0 r1 r2 probBs.length hintsBs.length workCap nOps
        (cecCtxMem r2 sJ ⋆ bytesMem (r2 + 240#64) tailBs ⋆
          bytesMem r0 probBs ⋆ bytesMem r1 hintsBs) mJ),
      let sJ := zsCecInitStateOf s0 r0 r1 r2 probBs.length hintsBs.length workCap nOps
      ∃ (okP : Bool) (fp : Nat) (mP : Mem 64),
        interpFn cecLinkedMod fp zsCecFnParseProb (r2, ()) mJ = .ok (okP, ()) mP ∧
        (okP = true → ∃ sP bP orig ng outs,
          sP.work_base = r2 ∧ sP.work_end = sJ.work_end ∧
          sP.prob_ptr = r0 ∧ sP.prob_end = sJ.prob_end ∧
          sP.hints_ptr = sJ.hints_ptr ∧ sP.hints_pos = sJ.hints_pos ∧
          sP.hints_end = sJ.hints_end ∧ sP.n_ops = nOps ∧
          sP.kissat_hdr = s0.kissat_hdr ∧ sP.kitten_ok = 0#32 ∧ sP.kitten_max_v = 0#32 ∧
          sP.out_ok = 0#32 ∧ sP.cex_found = 0#32 ∧ sP.sat_fuel = 100000000#64 ∧
          sP.vm_ctx = 0#64 ∧ sP.wasm_fuel = 0#64 ∧
          CecModelInv sP bP orig ng outs ∧
          SubstOk orig ng (bP.sub.map UInt32.ofBitVec).toArray sP.cur.toNat ∧
          parseCecProb probBs = some ⟨orig, outs⟩ ∧
          sP.orig_len.toNat ≤ sP.new_cap.toNat ∧
          (cecArenaMem sP bP ⋆ bytesMem r0 probBs ⋆ bytesMem r1 hintsBs) mP) := by
    intro r0 r1 r2 mJ hV3 hmJ sJ
    have hf0 : r0.toNat + probBs.length < 2 ^ 64 := hV3.fits 0 (by decide)
    have hf2 : r2.toNat + workCap < 2 ^ 64 := hV3.fits 2 (by decide)
    have hpe : sJ.prob_end.toNat = r0.toNat + probBs.length := by
      dsimp only [sJ, zsCecInitStateOf]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hwe : sJ.work_end.toNat = r2.toNat + 240 + tailBs.length := by
      dsimp only [sJ, zsCecInitStateOf]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), hlen3]; omega
    let Qp : Post [.bool] := fun (okP, ()) mP =>
      okP = true → ∃ sP bP orig ng outs,
        sP.work_base = r2 ∧ sP.work_end = sJ.work_end ∧
        sP.prob_ptr = r0 ∧ sP.prob_end = sJ.prob_end ∧
        sP.hints_ptr = sJ.hints_ptr ∧ sP.hints_pos = sJ.hints_pos ∧
        sP.hints_end = sJ.hints_end ∧ sP.n_ops = nOps ∧
        sP.kissat_hdr = s0.kissat_hdr ∧ sP.kitten_ok = 0#32 ∧ sP.kitten_max_v = 0#32 ∧
        sP.out_ok = 0#32 ∧ sP.cex_found = 0#32 ∧ sP.sat_fuel = 100000000#64 ∧
        sP.vm_ctx = 0#64 ∧ sP.wasm_fuel = 0#64 ∧
        CecModelInv sP bP orig ng outs ∧
        SubstOk orig ng (bP.sub.map UInt32.ofBitVec).toArray sP.cur.toNat ∧
        parseCecProb probBs = some ⟨orig, outs⟩ ∧
        sP.orig_len.toNat ≤ sP.new_cap.toNat ∧
        (cecArenaMem sP bP ⋆ bytesMem r0 probBs ⋆ bytesMem r1 hintsBs) mP
    have hmJ' : (cecCtxMem r2 sJ ⋆ bytesMem (r2 + 240#64) tailBs ⋆
        bytesMem sJ.prob_ptr probBs ⋆ bytesMem r1 hintsBs) mJ := hmJ
    have hwp := cecLinked_uninl_moduleOk.ofModule.wp_mem hmem_pp
      (hhas_pp (r2, ()) mJ Qp (fun _ _ _ _ => False)
        ⟨sJ, tailBs, probBs, bytesMem r1 hintsBs, rfl, hV3.aligned 2 (by decide) rfl,
          by change r2.toNat + 240 + tailBs.length = sJ.work_end.toNat; exact hwe.symm,
          ⟨Nat.le_refl _, by dsimp only [sJ, zsCecInitStateOf] at hpe ⊢; omega, hpe⟩, rfl, rfl,
          by fperm hmJ', fun ok s' b' m' hT _ => fun hok => by
            obtain ⟨hs', orig, ng, outs, hmi, hsok, hpr, hle, hma⟩ := hT hok
            refine ⟨s', b', orig, ng, outs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              ?_, ?_, ?_, ?_, ?_, hmi, hsok, hpr, hle, by fperm hma⟩
            all_goals
              rw [hs']
              try rfl
            dsimp only [sJ, zsCecInitStateOf]
            by_cases h0 : hintsBs.length = 0
            · simp [nOps, h0]
            · simp [nOps, h0, beq_false_of_ne h0]
        ⟩)
    obtain ⟨fp, ⟨okP, ⟨⟩⟩, mP, hrp, hpost⟩ :=
      interpFn_terminates_of_wp cecLinked_uninl_moduleOk rfl hmem_pp hwp
    exact ⟨okP, fp, mP, hrp, hpost⟩
  obtain ⟨okP₁, fp₁, mP₁, hrp₁, hpost₁⟩ := hrun_spec q0 q1 q2 mJ₁ hV3_1 hmJ₁
  obtain ⟨okP₂, fp₂, mP₂, hrp₂, hpost₂⟩ := hrun_spec p0 p1 p2 mJ₂ hV3_2 hmJ₂
  -- No-UB on separated `mJm` via `zs_cecParseProblem_no_ub_of_sep`.
  have hne_m : ∀ f, interpFn cecLinkedMod f zsCecFnParseProb (ρm.base 2, ()) mJm ≠ .ub := by
    have hwb_add : sJm.work_base + 240#64 = ρm.base 3 := by
      dsimp only [sJm, zsCecInitPlacementState]; exact BitVec.sub_add_cancel (ρm.base 3) 240#64
    have hwb_tn : sJm.work_base.toNat = (ρm.base 3).toNat - 240 := by
      dsimp only [sJm, zsCecInitPlacementState]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (240#64 : BitVec 64).toNat = 240 from rfl]; omega)),
        show (240#64 : BitVec 64).toNat = 240 from rfl]
    have hwb8 : sJm.work_base.toNat % 8 = 0 := by
      have := hVm.aligned 3 h3_lt rfl; omega
    have hwe_tn : sJm.work_end.toNat = (ρm.base 3).toNat + tailBs.length := by
      dsimp only [sJm, zsCecInitPlacementState]
      have hf3 := hVm.fits 3 h3_lt
      have hsz3_m : ρm.size 3 = workCap - 240 := hsz_m1 3 h3_lt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), hlen3, hsz3_m]
    have hpe_tn : sJm.prob_end.toNat = sJm.prob_ptr.toNat + probBs.length := by
      dsimp only [sJm, zsCecInitPlacementState]
      have hf0 := hVm.fits 0 h0_lt
      have hsz0_m : ρm.size 0 = probBs.length := hsz_m1 0 h0_lt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), hsz0_m]
    have hm_sep : (cecCtxMem (ρm.base 2) sJm ⋆ bytesMem (ρm.base 3) tailBs ⋆
        bytesMem sJm.prob_ptr probBs ⋆ bytesMem (ρm.base 1) hintsBs) mJm := by
      dsimp only [sJm, zsCecInitPlacementState]
      rw [← bytesMem_eq_bytes (ρm.base 0) probBs (by omega),
        ← bytesMem_eq_bytes (ρm.base 1) hintsBs (by omega),
        ← bytesMem_eq_bytes (ρm.base 3) tailBs (by omega)] at hmJm_ctx
      fperm hmJm_ctx
    exact zs_cecParseProblem_no_ub_of_sep hwb_add hwb8 (by omega)
      (by have := hVm.fits 2 h2_lt; rw [hsz_m1 2 h2_lt] at this; exact this)
      ⟨Nat.le_refl _, by dsimp only [sJm, zsCecInitPlacementState] at hpe_tn ⊢; omega, hpe_tn⟩
      rfl rfl hm_sep
  have hne_2 : ∀ f, interpFn cecLinkedMod f zsCecFnParseProb (ρ₂.base 2, ()) mJ₂ ≠ .ub :=
    zs_cec_interpFn_not_ub_of_ok hrp₂
  have harg_1m : ZSTupValRel (zsCecInitCfg wh) ρ₁ ρm [zsCecCxPtr] [i64]
      (ρ₁.base 2, ()) (ρm.base 2, ()) :=
    ⟨⟨h2_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩, trivial⟩
  have harg_m2 : ZSTupValRel (zsCecInitCfg wh) ρm ρ₂ [zsCecCxPtr] [i64]
      (ρm.base 2, ()) (ρ₂.base 2, ()) :=
    ⟨⟨h2_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩, trivial⟩
  obtain ⟨fpm, ⟨okPm, ⟨⟩⟩, mPm, hrpm, ⟨⟨hok_1m, _⟩, _⟩, hmP_1m⟩ :=
    zs_cecParseProblem_lockstep wh ρ₁ ρm hG1 fp₁ (ρ₁.base 2, ()) (ρm.base 2, ())
      mJ₁ mJm (okP₁, ()) mP₁ harg_1m hm_1m hrp₁ hne_m
  obtain ⟨fp2', ⟨okP2', ⟨⟩⟩, mP2', hrp2', ⟨⟨hok_m2, _⟩, _⟩, hmP_m2⟩ :=
    zs_cecParseProblem_lockstep wh ρm ρ₂ hG2 fpm (ρm.base 2, ()) (ρ₂.base 2, ())
      mJm mJ₂ (okPm, ()) mPm harg_m2 hm_m2 hrpm hne_2
  obtain ⟨heq_r2, hm2_eq⟩ := interpFn_ok_eq hrp₂ hrp2'
  have hok_eq : okP₁ = okP₂ := hok_1m.trans (hok_m2.trans (congrArg Prod.fst heq_r2).symm)
  subst hok_eq; subst hm2_eq
  refine ⟨okP₁, fp₁, fp₂, mP₁, mP₂, hrp₁, hrp₂, ?_, ?_, ?_, fun hok => ?_⟩
  · intro o ho hsc
    have h1 := hmP_1m.scalarBytes 2 h2_lt o ho hsc
    have h2 := hmP_m2.scalarBytes 2 h2_lt o (by rw [hsz_m1 2 h2_lt]; exact ho) hsc
    exact h1.trans h2
  · intro o ho
    have h1 := hmP_1m.scalarBytes 3 h3_lt o ho rfl
    have h2 := hmP_m2.scalarBytes 3 h3_lt o (by rw [hsz_m1 3 h3_lt]; exact ho) rfl
    exact h1.trans h2
  · intro sP₁ sP₂ bP₁ bP₂ R1 R2 h1wb h1pp h1pe hm1 h2wb h2pp h2pe hm2
    have hc1 := by
      unfold cecArenaMem at hm1; rw [h1wb] at hm1; repeat rw [sep_assoc] at hm1
      exact hm1
    have hc2 := by
      unfold cecArenaMem at hm2; rw [h2wb] at hm2; repeat rw [sep_assoc] at hm2
      exact hm2
    have hl1 : loadVal mP₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * 3)) = some sP₁.pos_ptr :=
      zs_cecCtx_load_u64 3 (by decide) hc1
    have hl2 : loadVal mP₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * 3)) = some sP₂.pos_ptr :=
      zs_cecCtx_load_u64 3 (by decide) hc2
    have hlm_ex : ∃ vm : BitVec 64,
        loadVal mPm i64 (ρm.base 2 + BitVec.ofNat 64 (8 * 3)) = some vm := by
      have hmap : ∀ j < 8, (mPm.get? (ρm.base 2 + BitVec.ofNat 64 (8 * 3) +
          BitVec.ofNat 64 j)).isSome = true := fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hm1_is : (mP₁.get? (ρ₁.base 2 + BitVec.ofNat 64 (8 * 3 + j))).isSome = true := by
          obtain ⟨bs, hbs⟩ := zs_loadVal_some_loadBytes hl1
          have hget := (zs_loadBytes_eq_some_iff.mp hbs).2 j hj
          have hlen : bs.length = 8 := (zs_loadBytes_eq_some_iff.mp hbs).1
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hget
          rw [hget, List.getElem?_eq_getElem (by omega)]; rfl
        exact (hmP_1m.mappedEq 2 h2_lt (8 * 3 + j) (by change 24 + j < 240; omega)).mp hm1_is
      obtain ⟨bsm, hbsm⟩ := Option.isSome_iff_exists.mp (zs_loadBytes_isSome_iff.mpr hmap)
      exact ⟨_, by unfold loadVal; rw [show i64.bytes = 8 from rfl, mem_loadInt_def, hbsm]; rfl⟩
    obtain ⟨vm, hlm⟩ := hlm_ex
    have hr1m := hmP_1m.ptrSlots 2 h2_lt (zsCecInitCtxDesc wh) rfl 3 (by cases wh <;> decide)
      sP₁.pos_ptr vm hl1 hlm
    have hrm2 := hmP_m2.ptrSlots 2 h2_lt (zsCecInitCtxDesc wh) rfl 3 (by cases wh <;> decide)
      vm sP₂.pos_ptr hlm hl2
    have hslot3 : (zsCecInitCtxDesc wh).slotKind 3 = .ptr 0 true := by cases wh <;> rfl
    rw [hslot3] at hr1m hrm2
    rcases hr1m with ⟨_, o1, _, ho1, h1eq, hmeq1⟩
    rcases hrm2 with ⟨_, o2, _, ho2, hmeq2, h2eq⟩
    have ho1' : o1 ≤ probBs.length := ho1
    have ho2' : o2 ≤ probBs.length := by rw [hsz_m1 0 h0_lt] at ho2; exact ho2
    have ho_eq : o1 = o2 := hVm.add_ofNat_inj h0_lt (by rw [hsz_m1 0 h0_lt]; exact ho1')
      (by rw [hsz_m1 0 h0_lt]; exact ho2') (hmeq1.symm.trans hmeq2)
    subst ho_eq
    have hf1_0 : q0.toNat + probBs.length < 2 ^ 64 := hV3_1.fits 0 (by decide)
    have hf2_0 : p0.toNat + probBs.length < 2 ^ 64 := hV3_2.fits 0 (by decide)
    have hp1_tn : sP₁.pos_ptr.toNat = q0.toNat + o1 := by
      rw [h1eq]; exact hV₁.add_ofNat_toNat h0_lt ho1'
    have hp2_tn : sP₂.pos_ptr.toNat = p0.toNat + o1 := by
      rw [h2eq]; exact hV₂.add_ofNat_toNat h0_lt ho1'
    have hpe1_tn : sP₁.prob_end.toNat = q0.toNat + probBs.length := by
      rw [h1pe, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [h1pp, h2pp, hp1_tn, hp2_tn, hpe1_tn]; omega
  · obtain ⟨sP₁, bP₁, orig₁, ng₁, outs₁,
      a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21⟩ := hpost₁ hok
    obtain ⟨sP₂, bP₂, orig₂, ng₂, outs₂,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
      c21⟩ := hpost₂ hok
    exact ⟨sP₁, bP₁, orig₁, ng₁, outs₁, sP₂, bP₂, orig₂, ng₂, outs₂,
      a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21⟩

/-- Chains `cec_parse_problem` across `ρ₁ → ρm → ρ₂` on `zsCecInitCfg wh` and relates post-parse
`CecModelInv` states and buffer bytes on both placements! -/
public theorem zs_cecParseProblem_reloc {b0 b1 : ByteArray} {workCap : Nat}
    {p0 p1 p2 : BitVec 64} {mJ₁ mJ₂ : Mem 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) (h240 : 240 ≤ workCap)
    (hV3_1 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1) b0.size b1.size workCap))
    (hV3_2 : ZSValidPlacement zsScalar3Cfg (zsCustom3Placement p0 p1 p2 b0.size b1.size workCap))
    (hhintsOk : b1.size = 0 ∨
      (8 ≤ b1.size ∧ (rd32At b1.data.toList 0).toBitVec = 843597123#32))
    (hmJ₁ : let nOps := if b1.size = 0 then 0#32 else (rd32At b1.data.toList 4).toBitVec
      let sJ₁ := zsCecInitState qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1) b0.size b1.size workCap nOps
      (cecCtxMem (qbe3P2 b0 b1) sJ₁ ⋆
        bytesMem (qbe3P2 b0 b1 + 240#64) (List.replicate (workCap - 240) 0) ⋆
        bytesMem qbe3P0 b0.data.toList ⋆ bytesMem (qbe3P1 b0) b1.data.toList) mJ₁)
    (hmJ₂ : let nOps := if b1.size = 0 then 0#32 else (rd32At b1.data.toList 4).toBitVec
      let sJ₂ := zsCecInitState p0 p1 p2 b0.size b1.size workCap nOps
      (cecCtxMem p2 sJ₂ ⋆ bytesMem (p2 + 240#64) (List.replicate (workCap - 240) 0) ⋆
        bytesMem p0 b0.data.toList ⋆ bytesMem p1 b1.data.toList) mJ₂) :
    let wh := b1.size != 0
    let ρ₁ := zsCecInitPlacement qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1) b0.size b1.size workCap
    let ρ₂ := zsCecInitPlacement p0 p1 p2 b0.size b1.size workCap
    ∃ (okP : Bool) (fp₁ fp₂ : Nat) (mP₁ mP₂ : Mem 64),
      interpFn cecLinkedMod fp₁ zsCecFnParseProb (qbe3P2 b0 b1, ()) mJ₁ = .ok (okP, ()) mP₁ ∧
      interpFn cecLinkedMod fp₂ zsCecFnParseProb (p2, ()) mJ₂ = .ok (okP, ()) mP₂ ∧
      (∀ o < 240, (zsCecInitCtxDesc wh).isScalarByte o = true →
        mP₁.get? (ρ₁.base 2 + BitVec.ofNat 64 o) = mP₂.get? (ρ₂.base 2 + BitVec.ofNat 64 o)) ∧
      (∀ o < workCap - 240,
        mP₁.get? (ρ₁.base 3 + BitVec.ofNat 64 o) = mP₂.get? (ρ₂.base 3 + BitVec.ofNat 64 o)) ∧
      (∀ (sP₁ sP₂ : CecCtxState) {bP₁ bP₂ : CecBufs} {R1 R2 : Mem 64 → Prop},
        sP₁.work_base = qbe3P2 b0 b1 → sP₁.prob_ptr = qbe3P0 →
        sP₁.prob_end = qbe3P0 + BitVec.ofNat 64 b0.size →
        (cecArenaMem sP₁ bP₁ ⋆ R1) mP₁ →
        sP₂.work_base = p2 → sP₂.prob_ptr = p0 →
        sP₂.prob_end = p0 + BitVec.ofNat 64 b0.size →
        (cecArenaMem sP₂ bP₂ ⋆ R2) mP₂ →
        sP₁.pos_ptr.toNat - sP₁.prob_ptr.toNat = sP₂.pos_ptr.toNat - sP₂.prob_ptr.toNat ∧
        sP₁.prob_ptr.toNat ≤ sP₁.pos_ptr.toNat ∧ sP₁.pos_ptr.toNat ≤ sP₁.prob_end.toNat ∧
        sP₂.prob_ptr.toNat ≤ sP₂.pos_ptr.toNat) ∧
      (okP = true →
        let nOps := if b1.size = 0 then 0#32 else (rd32At b1.data.toList 4).toBitVec
        let sJ₁ := zsCecInitState qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1) b0.size b1.size workCap nOps
        let sJ₂ := zsCecInitState p0 p1 p2 b0.size b1.size workCap nOps
        ∃ sP₁ bP₁ orig₁ ng₁ outs₁ sP₂ bP₂ orig₂ ng₂ outs₂,
          sP₁.work_base = qbe3P2 b0 b1 ∧ sP₁.work_end = sJ₁.work_end ∧
          sP₁.prob_ptr = qbe3P0 ∧ sP₁.prob_end = sJ₁.prob_end ∧
          sP₁.hints_ptr = sJ₁.hints_ptr ∧ sP₁.hints_pos = sJ₁.hints_pos ∧
          sP₁.hints_end = sJ₁.hints_end ∧ sP₁.n_ops = nOps ∧
          sP₁.kissat_hdr = 0#64 ∧ sP₁.kitten_ok = 0#32 ∧ sP₁.kitten_max_v = 0#32 ∧
          sP₁.out_ok = 0#32 ∧ sP₁.cex_found = 0#32 ∧ sP₁.sat_fuel = 100000000#64 ∧
          sP₁.vm_ctx = 0#64 ∧ sP₁.wasm_fuel = 0#64 ∧
          CecModelInv sP₁ bP₁ orig₁ ng₁ outs₁ ∧
          SubstOk orig₁ ng₁ (bP₁.sub.map UInt32.ofBitVec).toArray sP₁.cur.toNat ∧
          parseCecProb b0.data.toList = some ⟨orig₁, outs₁⟩ ∧
          sP₁.orig_len.toNat ≤ sP₁.new_cap.toNat ∧
          (cecArenaMem sP₁ bP₁ ⋆ bytesMem qbe3P0 b0.data.toList ⋆
            bytesMem (qbe3P1 b0) b1.data.toList) mP₁ ∧
          sP₂.work_base = p2 ∧ sP₂.work_end = sJ₂.work_end ∧
          sP₂.prob_ptr = p0 ∧ sP₂.prob_end = sJ₂.prob_end ∧
          sP₂.hints_ptr = sJ₂.hints_ptr ∧ sP₂.hints_pos = sJ₂.hints_pos ∧
          sP₂.hints_end = sJ₂.hints_end ∧ sP₂.n_ops = nOps ∧
          sP₂.kissat_hdr = 0#64 ∧ sP₂.kitten_ok = 0#32 ∧ sP₂.kitten_max_v = 0#32 ∧
          sP₂.out_ok = 0#32 ∧ sP₂.cex_found = 0#32 ∧ sP₂.sat_fuel = 100000000#64 ∧
          sP₂.vm_ctx = 0#64 ∧ sP₂.wasm_fuel = 0#64 ∧
          CecModelInv sP₂ bP₂ orig₂ ng₂ outs₂ ∧
          SubstOk orig₂ ng₂ (bP₂.sub.map UInt32.ofBitVec).toArray sP₂.cur.toNat ∧
          parseCecProb b0.data.toList = some ⟨orig₂, outs₂⟩ ∧
          sP₂.orig_len.toNat ≤ sP₂.new_cap.toNat ∧
          (cecArenaMem sP₂ bP₂ ⋆ bytesMem p0 b0.data.toList ⋆
            bytesMem p1 b1.data.toList) mP₂) := by
  have hl0 : b0.data.toList.length = b0.size := Array.length_toList
  have hl1 : b1.data.toList.length = b1.size := Array.length_toList
  have hl2 : (zeroByteArray workCap).data.toList.length = workCap := by
    rw [zeroByteArray_data_toList, List.length_replicate]
  have hdrop : (zeroByteArray workCap).data.toList.drop 240 = List.replicate (workCap - 240) 0 := by
    rw [zeroByteArray_data_toList, List.drop_replicate]
  let z0 : CecCtxState := zsCecInitState 0#64 0#64 0#64 0 0 0 0#32
  simpa only [hl0, hl1, hl2, hdrop, z0, zsCecInitStateOf, zsCecInitState] using
    zs_cecParseProblem_reloc_arb
    (probBs := b0.data.toList) (hintsBs := b1.data.toList)
    (workBs := (zeroByteArray workCap).data.toList) (s0 := z0)
    (q0 := qbe3P0) (q1 := qbe3P1 b0) (q2 := qbe3P2 b0 b1)
    (p0 := p0) (p1 := p1) (p2 := p2)
    (by omega) (by omega) (by simpa only [hl0, hl1, hl2] using hV3_1)
    (by simpa only [hl0, hl1, hl2] using hV3_2) (by simpa only [hl1] using hhintsOk)
    (by simpa only [hl0, hl1, hl2, hdrop, z0, zsCecInitStateOf, zsCecInitState] using hmJ₁)
    (by simpa only [hl0, hl1, hl2, hdrop, z0, zsCecInitStateOf, zsCecInitState] using hmJ₂)

/-! ## 3. Post-Parse Outer 4/5-Region Placement, `ZSCecOuterInv`, & Run-Phase Relocation -/

@[expose] public def zsCecOuterMode (subAvail : Nat) : ZSCecMode :=
  if subAvail < 3456 then .noKissat
  else if subAvail < 524288 then .kissatOnly
  else .withKitten

@[expose] public def zsCecOuterPlacement (mode : ZSCecMode) (q0 q1 q2 : BitVec 64)
    (s0 s1 workCap dataSz : Nat) : Placement where
  base
    | 0 => q0
    | 1 => q1
    | 2 => q2
    | 3 => q2 + 240#64
    | 4 => match mode with | .noKissat => 0#64 | _ => q2 + 240#64 + BitVec.ofNat 64 dataSz
    | _ => 0#64
  size
    | 0 => s0
    | 1 => s1
    | 2 => 240
    | 3 => match mode with | .noKissat => workCap - 240 | _ => dataSz
    | 4 => match mode with | .noKissat => 0 | _ => workCap - 240 - dataSz
    | _ => 0

public theorem zsCecOuterPlacement_valid (mode : ZSCecMode) (wh : Bool)
    {q0 q1 q2 : BitVec 64} {s0 s1 workCap dataSz : Nat}
    (h240 : 240 ≤ workCap) (hdata_le : dataSz ≤ workCap - 240)
    (hdata8 : dataSz % 8 = 0)
    (hmode_sz : match mode with | .noKissat => True | _ => 3456 ≤ workCap - 240 - dataSz)
    (hV3 : ZSValidPlacement zsScalar3Cfg (zsCustom3Placement q0 q1 q2 s0 s1 workCap)) :
    ZSValidPlacement (zsCecOuterCfg mode wh)
      (zsCecOuterPlacement mode q0 q1 q2 s0 s1 workCap dataSz) := by
  have hf0 : q0.toNat + s0 < 2 ^ 64 := hV3.fits 0 (by decide)
  have hf1 : q1.toNat + s1 < 2 ^ 64 := hV3.fits 1 (by decide)
  have hf2 : q2.toNat + workCap < 2 ^ 64 := hV3.fits 2 (by decide)
  have hal2 : q2.toNat % 8 = 0 := hV3.aligned 2 (by decide) rfl
  have h240_tn : (q2 + 240#64).toNat = q2.toNat + 240 := by
    rw [BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hsub_tn : (q2 + 240#64 + BitVec.ofNat 64 dataSz).toNat = q2.toNat + 240 + dataSz := by
    rw [BitVec.toNat_add, h240_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have htot3 : s0 + s1 + workCap ≤ qbe3MaxBytes := by
    have ht := hV3.totalSize
    unfold zsTotalSize at ht
    simp only [zsScalar3Cfg, ZSCfg.numRegions, zsCustom3Placement, List.length_cons,
      List.length_nil, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at ht; omega
  have hnum_le : (zsCecOuterCfg mode wh).numRegions =
      match mode with | .noKissat => 4 | _ => 5 := by cases mode <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    match r with
    | 0 => exact hV3.nonnull 0 (by decide)
    | 1 => exact hV3.nonnull 1 (by decide)
    | 2 => exact hV3.nonnull 2 (by decide)
    | 3 =>
      intro hz; have hn := congrArg BitVec.toNat hz
      change (q2 + 240#64).toNat = 0 at hn; omega
    | 4 =>
      cases mode with
      | noKissat => rw [hnum_le] at hr; dsimp only at hr; omega
      | kissatOnly | withKitten =>
        intro hz; have hn := congrArg BitVec.toNat hz
        change (q2 + 240#64 + BitVec.ofNat 64 dataSz).toNat = 0 at hn; omega
    | _ + 5 => rw [hnum_le] at hr; cases mode <;> (dsimp only at hr; omega)
  · intro r hr hal
    match r with
    | 0 | 1 => cases mode <;> cases hal
    | 2 => exact hal2
    | 3 => change (q2 + 240#64).toNat % 8 = 0; omega
    | 4 =>
      cases mode with
      | noKissat => rw [hnum_le] at hr; dsimp only at hr; omega
      | kissatOnly | withKitten =>
        change (q2 + 240#64 + BitVec.ofNat 64 dataSz).toNat % 8 = 0; omega
    | _ + 5 => rw [hnum_le] at hr; cases mode <;> (dsimp only at hr; omega)
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 3 =>
      cases mode <;>
        simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 =>
      cases mode <;> (
        simp only [zsCecOuterCfg, zsCecRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?,
          Option.getD_some, Option.some.injEq] at hsd
        subst hsd; exact Nat.le_refl 240)
    | 4 =>
      cases mode with
      | noKissat => rw [hnum_le] at hr; dsimp only at hr; omega
      | kissatOnly | withKitten =>
        simp only [zsCecOuterCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
          Option.some.injEq] at hsd
        subst hsd; exact hmode_sz
    | _ + 5 => rw [hnum_le] at hr; cases mode <;> (dsimp only at hr; omega)
  · intro r hr
    match r with
    | 0 => exact hf0
    | 1 => exact hf1
    | 2 => change q2.toNat + 240 < 2 ^ 64; omega
    | 3 =>
      cases mode with
      | noKissat => change (q2 + 240#64).toNat + (workCap - 240) < 2 ^ 64; rw [h240_tn]; omega
      | kissatOnly | withKitten =>
        change (q2 + 240#64).toNat + dataSz < 2 ^ 64; rw [h240_tn]; omega
    | 4 =>
      cases mode with
      | noKissat => rw [hnum_le] at hr; dsimp only at hr; omega
      | kissatOnly | withKitten =>
        change (q2 + 240#64 + BitVec.ofNat 64 dataSz).toNat + (workCap - 240 - dataSz) < 2 ^ 64
        omega
    | _ + 5 => rw [hnum_le] at hr; cases mode <;> (dsimp only at hr; omega)
  · unfold zsTotalSize
    cases mode <;> (
      simp only [zsCecOuterCfg, zsCecRunCfg, ZSCfg.numRegions, zsCecOuterPlacement,
        List.length_cons, List.length_nil, List.range, List.range.loop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]; omega)
  · intro r₁ hr₁ r₂ hr₂ hne p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩
    let ρ := zsCecOuterPlacement mode q0 q1 q2 s0 s1 workCap dataSz
    have to3 : ∀ r < (zsCecOuterCfg mode wh).numRegions, ∀ o < ρ.size r,
        p = ρ.base r + BitVec.ofNat 64 o →
        (r < 2 ∧ inRegion (zsCustom3Placement q0 q1 q2 s0 s1 workCap) r p) ∨
        (2 ≤ r ∧ ∃ k < workCap, p = q2 + BitVec.ofNat 64 k ∧
          (r = 2 → k < 240) ∧
          (r = 3 → 240 ≤ k ∧ (mode ≠ .noKissat → k < 240 + dataSz)) ∧
          (r = 4 → 240 + dataSz ≤ k)) := by
      intro r hr o ho hp
      match r, hr with
      | 0, _ => exact Or.inl ⟨by decide, o, ho, hp⟩
      | 1, _ => exact Or.inl ⟨by decide, o, ho, hp⟩
      | 2, _ =>
        have ho2 : o < 240 := ho
        exact Or.inr ⟨by decide, o, by omega, hp,
          fun _ => ho2, fun h => False.elim (by omega), fun h => False.elim (by omega)⟩
      | 3, _ =>
        cases mode with
        | noKissat =>
          have ho3 : o < workCap - 240 := ho
          refine Or.inr ⟨by decide, 240 + o, by omega, ?_, fun h => False.elim (by omega),
            fun _ => ⟨by omega, fun hnk => False.elim (hnk rfl)⟩, fun h => False.elim (by omega)⟩
          rw [hp]; change q2 + 240#64 + BitVec.ofNat 64 o = q2 + BitVec.ofNat 64 (240 + o)
          rw [show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl, ptr_add_ofNat_assoc]
        | kissatOnly | withKitten =>
          have ho3 : o < dataSz := ho
          refine Or.inr ⟨by decide, 240 + o, by omega, ?_, fun h => False.elim (by omega),
            fun _ => ⟨by omega, fun _ => by omega⟩, fun h => False.elim (by omega)⟩
          rw [hp]; change q2 + 240#64 + BitVec.ofNat 64 o = q2 + BitVec.ofNat 64 (240 + o)
          rw [show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl, ptr_add_ofNat_assoc]
      | 4, hr =>
        cases mode with
        | noKissat => rw [hnum_le] at hr; dsimp only at hr; omega
        | kissatOnly | withKitten =>
          have ho4 : o < workCap - 240 - dataSz := ho
          refine Or.inr ⟨by decide, 240 + dataSz + o, by omega, ?_,
            fun h => False.elim (by omega), fun h => False.elim (by omega), fun _ => by omega⟩
          rw [hp]
          change (q2 + 240#64 + BitVec.ofNat 64 dataSz) + BitVec.ofNat 64 o =
            q2 + BitVec.ofNat 64 (240 + dataSz + o)
          rw [show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl,
            ptr_add_ofNat_assoc (q2 + BitVec.ofNat 64 240), ptr_add_ofNat_assoc]
          congr 1; congr 1; omega
      | n + 5, hr => rw [hnum_le] at hr; cases mode <;> (dsimp only at hr; omega)
    rcases to3 r₁ hr₁ o₁ ho₁ h1 with ⟨hl1, hin1⟩ | ⟨hg1, k₁, hk1, hp1, ha1, hb1, hc1⟩ <;>
      rcases to3 r₂ hr₂ o₂ ho₂ h2 with ⟨hl2, hin2⟩ | ⟨hg2, k₂, hk2, hp2, ha2, hb2, hc2⟩
    · exact hV3.disjoint r₁ (by change r₁ < 3; omega) r₂ (by change r₂ < 3; omega) hne p hin1 hin2
    · exact hV3.disjoint r₁ (by change r₁ < 3; omega) 2 (by decide) (by omega) p hin1 ⟨k₂, hk2, hp2⟩
    · exact hV3.disjoint 2 (by decide) r₂ (by change r₂ < 3; omega) (by omega) p ⟨k₁, hk1, hp1⟩ hin2
    · have hk_eq : k₁ = k₂ := by
        have hn := congrArg BitVec.toNat (hp1.symm.trans hp2)
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn; omega
      subst hk_eq
      have hr1_lt : r₁ = 2 ∨ r₁ = 3 ∨ (r₁ = 4 ∧ mode ≠ .noKissat) := by
        rw [hnum_le] at hr₁; cases mode <;> (dsimp only at hr₁; try omega)
        · exact by
            have : r₁ = 2 ∨ r₁ = 3 ∨ r₁ = 4 := by omega
            rcases this with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨h, by intro hc; cases hc⟩)
        · exact by
            have : r₁ = 2 ∨ r₁ = 3 ∨ r₁ = 4 := by omega
            rcases this with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨h, by intro hc; cases hc⟩)
      have hr2_lt : r₂ = 2 ∨ r₂ = 3 ∨ (r₂ = 4 ∧ mode ≠ .noKissat) := by
        rw [hnum_le] at hr₂; cases mode <;> (dsimp only at hr₂; try omega)
        · exact by
            have : r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 := by omega
            rcases this with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨h, by intro hc; cases hc⟩)
        · exact by
            have : r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 := by omega
            rcases this with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨h, by intro hc; cases hc⟩)
      rcases hr1_lt with rfl | rfl | ⟨rfl, hnk⟩ <;> rcases hr2_lt with rfl | rfl | ⟨rfl, hnk2⟩
      · exact hne rfl
      · have := ha1 rfl; have := (hb2 rfl).1; omega
      · have := ha1 rfl; have := hc2 rfl; omega
      · have := (hb1 rfl).1; have := ha2 rfl; omega
      · exact hne rfl
      · have := (hb1 rfl).2 hnk2; have := hc2 rfl; omega
      · have := hc1 rfl; have := ha2 rfl; omega
      · have := hc1 rfl; have := (hb2 rfl).2 hnk; omega
      · exact hne rfl

/-- Relocates a post-parse `CecCtxState` `s₁` into any valid outer placement `ρ`. -/
@[expose] public def zsCecOuterRelocState (mode : ZSCecMode) (wh : Bool) (s₁ : CecCtxState)
    (ρ : Placement) (dataSz : Nat) : CecCtxState :=
  let oNew := 8 * s₁.orig_len.toNat
  let oSub := oNew + 8 * s₁.new_cap.toNat
  let oHt := oSub + 4 * s₁.orig_len.toNat + 4 * (s₁.orig_len.toNat % 2)
  let oOut := oHt + 4 * s₁.ht_cap.toNat
  let oN2l := oOut + 8 * s₁.n_out.toNat
  let oL2n := oN2l + 4 * s₁.new_cap.toNat
  let oCone := oL2n + 4 * s₁.new_cap.toNat
  let oLits := oCone + 4 * s₁.new_cap.toNat
  let oDim := oLits + 16
  { s₁ with
    work_base := ρ.base 2
    work_end := match mode with
      | .noKissat => ρ.base 3 + BitVec.ofNat 64 (ρ.size 3)
      | _ => ρ.base 4 + BitVec.ofNat 64 (ρ.size 4)
    prob_ptr := ρ.base 0
    pos_ptr := ρ.base 0 + BitVec.ofNat 64 (s₁.pos_ptr.toNat - s₁.prob_ptr.toNat)
    prob_end := ρ.base 0 + BitVec.ofNat 64 (ρ.size 0)
    hints_ptr := if wh then ρ.base 1 else 0#64
    hints_pos := if wh then ρ.base 1 + 8#64 else 0#64
    hints_end := if wh then ρ.base 1 + BitVec.ofNat 64 (ρ.size 1) else 0#64
    orig_aig := ρ.base 3
    new_aig := ρ.base 3 + BitVec.ofNat 64 oNew
    subst := ρ.base 3 + BitVec.ofNat 64 oSub
    ht := ρ.base 3 + BitVec.ofNat 64 oHt
    out_pairs := ρ.base 3 + BitVec.ofNat 64 oOut
    node_to_local := ρ.base 3 + BitVec.ofNat 64 oN2l
    local_to_node := ρ.base 3 + BitVec.ofNat 64 oL2n
    cone_buf := ρ.base 3 + BitVec.ofNat 64 oCone
    lits_buf := ρ.base 3 + BitVec.ofNat 64 oLits
    dimacs_buf := ρ.base 3 + BitVec.ofNat 64 oDim
    sub_work := match mode with
      | .noKissat => ρ.base 3 + BitVec.ofNat 64 dataSz
      | _ => ρ.base 4 }

public theorem zsCecOuterRelocState_dataLayout (mode : ZSCecMode) (wh : Bool)
    {s₁ : CecCtxState} {b₁ : CecBufs} {ρ : Placement} {dataSz : Nat}
    (hlay : CecLayoutInv s₁ b₁) :
    zsCecDataLayout (zsCecOuterRelocState mode wh s₁ ρ dataSz) b₁ := by
  rcases hlay with ⟨_, _, _, _, hpad, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    lo, ln, lsu, lht, lout, ln2l, ll2n, lcone, llits, ldim⟩
  unfold zsCecDataLayout zsCecOuterRelocState
  dsimp only
  refine ⟨rfl, by rw [ptr_add_ofNat_assoc],
    by rw [ptr_add_ofNat_assoc, hpad, Nat.add_assoc],
    by rw [ptr_add_ofNat_assoc], by rw [ptr_add_ofNat_assoc],
    by rw [ptr_add_ofNat_assoc], by rw [ptr_add_ofNat_assoc],
    by rw [ptr_add_ofNat_assoc],
    by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_ofNat_assoc],
    lo, ln, lsu, lht, lout, ln2l, ll2n, lcone, llits, ldim⟩

public theorem zsCecOuterRelocState_eq_self (mode : ZSCecMode) (wh : Bool)
    {s : CecCtxState} {b : CecBufs} {q0 q1 q2 : BitVec 64} {s0 s1 workCap dataSz : Nat}
    (h240 : 240 ≤ workCap) (hdata_le : dataSz ≤ workCap - 240)
    (hlay : CecLayoutInv s b)
    (hwb : s.work_base = q2) (hwe : s.work_end = q2 + BitVec.ofNat 64 workCap)
    (hpp : s.prob_ptr = q0) (hpos_le : s.prob_ptr.toNat ≤ s.pos_ptr.toNat)
    (hpe : s.prob_end = q0 + BitVec.ofNat 64 s0)
    (hhp : s.hints_ptr = if wh then q1 else 0#64)
    (hhpos : s.hints_pos = if wh then q1 + 8#64 else 0#64)
    (hhe : s.hints_end = if wh then q1 + BitVec.ofNat 64 s1 else 0#64)
    (hdata_eq : dataSz = 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
      b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat +
      16 + s.dimacs_cap.toNat) :
    zsCecOuterRelocState mode wh s (zsCecOuterPlacement mode q0 q1 q2 s0 s1 workCap dataSz)
      dataSz = s := by
  rcases hlay with ⟨_, _, _, _, hpad, horig, hnew, hsub, hht, hout, hn2l, hl2n, hcone, hlits,
    hdim, hsubw, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have h240_bv : BitVec.ofNat 64 cecCtxBytesNat = 240#64 := rfl
  have horig' : s.orig_aig = q2 + 240#64 := by rw [horig, hwb, h240_bv]
  have hnew' : s.new_aig = (q2 + 240#64) + BitVec.ofNat 64 (8 * s.orig_len.toNat) := by
    rw [hnew, horig']
  have hsub' : s.subst = (q2 + 240#64) +
      BitVec.ofNat 64 (8 * s.orig_len.toNat + 8 * s.new_cap.toNat) := by
    rw [hsub, hnew', ptr_add_ofNat_assoc]
  have hht' : s.ht = (q2 + 240#64) +
      BitVec.ofNat 64 (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)) := by
    rw [hht, hsub', ptr_add_ofNat_assoc, hpad]; congr 1; congr 1; omega
  have hout' : s.out_pairs = (q2 + 240#64) +
      BitVec.ofNat 64 (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat) := by
    rw [hout, hht', ptr_add_ofNat_assoc]
  have hn2l' : s.node_to_local = (q2 + 240#64) +
      BitVec.ofNat 64 (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat +
        8 * s.n_out.toNat) := by
    rw [hn2l, hout', ptr_add_ofNat_assoc]
  have hl2n' : s.local_to_node = (q2 + 240#64) +
      BitVec.ofNat 64 (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat +
        8 * s.n_out.toNat + 4 * s.new_cap.toNat) := by
    rw [hl2n, hn2l', ptr_add_ofNat_assoc]
  have hcone' : s.cone_buf = (q2 + 240#64) +
      BitVec.ofNat 64 (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat +
        8 * s.n_out.toNat + 4 * s.new_cap.toNat + 4 * s.new_cap.toNat) := by
    rw [hcone, hl2n', ptr_add_ofNat_assoc]
  have hlits' : s.lits_buf = (q2 + 240#64) +
      BitVec.ofNat 64 (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat +
        8 * s.n_out.toNat + 4 * s.new_cap.toNat + 4 * s.new_cap.toNat +
        4 * s.new_cap.toNat) := by
    rw [hlits, hcone', ptr_add_ofNat_assoc]
  have hdim' : s.dimacs_buf = (q2 + 240#64) +
      BitVec.ofNat 64 (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat +
        8 * s.n_out.toNat + 4 * s.new_cap.toNat + 4 * s.new_cap.toNat +
        4 * s.new_cap.toNat + 16) := by
    rw [hdim, hlits', show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_ofNat_assoc]
  have hsubw' : s.sub_work = (q2 + 240#64) + BitVec.ofNat 64 dataSz := by
    rw [hsubw, hdim', ptr_add_ofNat_assoc]
    congr 1; rw [hdata_eq, hpad]; congr 1; omega
  have hwe_eq : (match mode with
      | .noKissat => (q2 + 240#64) + BitVec.ofNat 64 (workCap - 240)
      | _ => (q2 + 240#64 + BitVec.ofNat 64 dataSz) + BitVec.ofNat 64 (workCap - 240 - dataSz)) =
      s.work_end := by
    rw [hwe]
    cases mode with
    | noKissat =>
      rw [show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl, ptr_add_ofNat_assoc,
        show 240 + (workCap - 240) = workCap by omega]
    | kissatOnly | withKitten =>
      dsimp only
      rw [show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl,
        ptr_add_ofNat_assoc (q2 + BitVec.ofNat 64 240), ptr_add_ofNat_assoc,
        show 240 + (dataSz + (workCap - 240 - dataSz)) = workCap by omega]
  have hpos_eq : q0 + BitVec.ofNat 64 (s.pos_ptr.toNat - s.prob_ptr.toNat) = s.pos_ptr := by
    rw [← hpp]; exact ptr_add_sub_cancel_toNat hpos_le
  have hmk : ∀ a b : CecCtxState, a.u64s = b.u64s → a.u32s = b.u32s → a = b := by
    intro a b h1 h2
    cases a; cases b
    simp only [CecCtxState.u64s, CecCtxState.u32s, List.cons.injEq, and_true] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  apply hmk
  · cases mode <;> (
      simp only [CecCtxState.u64s, zsCecOuterRelocState, zsCecOuterPlacement] at hwe_eq ⊢
      rw [hwe_eq, hpos_eq, ← hpe, ← hpp, ← hhe, ← hhpos, ← hhp, ← hnew',
        ← hsub', ← hht', ← hout', ← hn2l', ← hl2n', ← hcone', ← hlits', ← hdim', ← hsubw',
        ← horig', ← hwb])
  · rfl

/-- Builds `CecSeparatedSafe` on any relocated `ρ` from `CecModelInv` on `s₁`. -/
public theorem zsCecOuterRelocState_sepSafe (mode : ZSCecMode) (wh : Bool)
    {s₁ : CecCtxState} {b₁ : CecBufs} {probBs hintsBs : List UInt8}
    {orig₁ ng₁ : Aig} {outs₁ : List (UInt32 × UInt32)} {ρ : Placement} {dataSz : Nat}
    (hV : ZSValidPlacement (zsCecOuterCfg mode wh) ρ)
    (hsz1 : hintsBs.length = ρ.size 1)
    (hwh_emp : hintsBs.isEmpty = !wh)
    (h8h : wh = true → 8 ≤ ρ.size 1)
    (hdata_le_r3 : dataSz ≤ ρ.size 3)
    (hdata_eq : dataSz = 8 * s₁.orig_len.toNat + 8 * s₁.new_cap.toNat + 4 * s₁.orig_len.toNat +
      b₁.subPad.length + 4 * s₁.ht_cap.toNat + 8 * s₁.n_out.toNat + 12 * s₁.new_cap.toNat +
      16 + s₁.dimacs_cap.toNat)
    (hmi : CecModelInv s₁ b₁ orig₁ ng₁ outs₁)
    (hsok : SubstOk orig₁ ng₁ (b₁.sub.map UInt32.ofBitVec).toArray s₁.cur.toNat)
    (hole : s₁.orig_len.toNat ≤ s₁.new_cap.toNat) :
    CecSeparatedSafe (zsCecOuterRelocState mode wh s₁ ρ dataSz) b₁
      probBs hintsBs orig₁ ng₁ outs₁ := by
  rcases hmi with ⟨hlay, horig, hnew, hht, hsub, hout, hclr⟩
  rcases hlay with ⟨_, _, _, _, hpad, _, _, _, _, _, _, _, _, _, _, _, _, _, hdim_lo, _,
    _, _, _, _, _, _, ll2n, lcone, llits, ldim⟩
  have h3_lt : 3 < (zsCecOuterCfg mode wh).numRegions := by
    cases mode <;> cases wh <;> decide
  have hf3 := hV.fits 3 h3_lt
  let oDim := 8 * s₁.orig_len.toNat + 8 * s₁.new_cap.toNat + 4 * s₁.orig_len.toNat +
    4 * (s₁.orig_len.toNat % 2) + 4 * s₁.ht_cap.toNat + 8 * s₁.n_out.toNat +
    4 * s₁.new_cap.toNat + 4 * s₁.new_cap.toNat + 4 * s₁.new_cap.toNat + 16
  have hoDim_le : oDim + s₁.dimacs_cap.toNat = dataSz := by dsimp only [oDim]; omega
  have hdim_tn : ((zsCecOuterRelocState mode wh s₁ ρ dataSz).dimacs_buf).toNat =
      (ρ.base 3).toNat + oDim := by
    change (ρ.base 3 + BitVec.ofNat 64 oDim).toNat = (ρ.base 3).toNat + oDim
    exact hV.add_ofNat_toNat h3_lt (by omega)
  have hsub_le_we : (zsCecOuterRelocState mode wh s₁ ρ dataSz).sub_work.toNat ≤
      (zsCecOuterRelocState mode wh s₁ ρ dataSz).work_end.toNat := by
    cases mode with
    | noKissat =>
      change (ρ.base 3 + BitVec.ofNat 64 dataSz).toNat ≤
        (ρ.base 3 + BitVec.ofNat 64 (ρ.size 3)).toNat
      rw [hV.add_ofNat_toNat h3_lt hdata_le_r3, hV.add_ofNat_toNat h3_lt (Nat.le_refl _)]
      exact Nat.add_le_add_left hdata_le_r3 _
    | kissatOnly =>
      have h4_lt : 4 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
      change (ρ.base 4).toNat ≤ (ρ.base 4 + BitVec.ofNat 64 (ρ.size 4)).toNat
      rw [hV.add_ofNat_toNat h4_lt (Nat.le_refl _)]
      exact Nat.le_add_right _ _
    | withKitten =>
      have h4_lt : 4 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
      change (ρ.base 4).toNat ≤ (ρ.base 4 + BitVec.ofNat 64 (ρ.size 4)).toNat
      rw [hV.add_ofNat_toNat h4_lt (Nat.le_refl _)]
      exact Nat.le_add_right _ _
  have hdim_cap_eq : (zsCecOuterRelocState mode wh s₁ ρ dataSz).dimacs_cap = s₁.dimacs_cap := rfl
  refine ⟨horig, hnew, hht, hsub, hout, hclr,
    ⟨ll2n, lcone, llits, hdim_lo, by rw [hdim_tn, hdim_cap_eq]; omega, ldim, hsub_le_we⟩,
    hsok, ?_, hole⟩
  cases wh with
  | false =>
    simp only [hwh_emp, Bool.not_false, ↓reduceIte, zsCecOuterRelocState]; exact ⟨rfl, rfl⟩
  | true =>
    have h1_lt : 1 < (zsCecOuterCfg mode true).numRegions := by
      cases mode <;> (change 1 < _; decide)
    have hf1 := hV.fits 1 h1_lt
    have h8 := h8h rfl
    simp only [hwh_emp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zsCecOuterRelocState]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hV.add_ofNat_toNat h1_lt h8]
      omega
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hV.add_ofNat_toNat h1_lt h8,
        hV.add_ofNat_toNat h1_lt (Nat.le_refl _)]; omega
    · rw [hV.add_ofNat_toNat h1_lt (Nat.le_refl _), hsz1]

public theorem zs_cecOuter_fieldRangesOk (mode : ZSCecMode) (wh : Bool)
    {ρ : Placement} {s : CecCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hhp : wh = false → s.hints_ptr = 0#64 ∧ s.hints_pos = 0#64 ∧ s.hints_end = 0#64)
    (hkok : mode ≠ .withKitten → s.kitten_ok = 0#32)
    (hm : (cecCtxMem (ρ.base 2) s ⋆ R) m) :
    ZSFieldRangeOk ρ 2 (zsCecOuterCtxDesc mode wh) m := by
  intro fr hfr hle bs hbs
  have hlen : bs.length = fr.width := (zs_loadBytes_eq_some_iff.mp hbs).1
  unfold zsCecOuterCtxDesc at hfr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfr
  rcases hfr with (h1 | h2) | h3
  · rcases h1 with rfl | rfl <;> exact ⟨Nat.zero_le _, zs_cec_natOfBytes_le_3 hlen⟩
  · cases wh with
    | true => simp at h2
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h2
      obtain ⟨h5, h6, h7⟩ := hhp rfl
      rcases h2 with rfl | rfl | rfl
      · have hl := zs_cecCtx_load_u64 5 (by decide) hm
        change loadVal m i64 (ρ.base 2 + BitVec.ofNat 64 40) = some s.hints_ptr at hl
        rw [h5] at hl
        have hz := zs_cec_natOfBytes_zero_u64 hl hbs
        exact ⟨Nat.zero_le _, by rw [hz]; exact Nat.le_refl 0⟩
      · have hl := zs_cecCtx_load_u64 6 (by decide) hm
        change loadVal m i64 (ρ.base 2 + BitVec.ofNat 64 48) = some s.hints_pos at hl
        rw [h6] at hl
        have hz := zs_cec_natOfBytes_zero_u64 hl hbs
        exact ⟨Nat.zero_le _, by rw [hz]; exact Nat.le_refl 0⟩
      · have hl := zs_cecCtx_load_u64 7 (by decide) hm
        change loadVal m i64 (ρ.base 2 + BitVec.ofNat 64 56) = some s.hints_end at hl
        rw [h7] at hl
        have hz := zs_cec_natOfBytes_zero_u64 hl hbs
        exact ⟨Nat.zero_le _, by rw [hz]; exact Nat.le_refl 0⟩
  · cases mode with
    | withKitten => cases h3
    | noKissat | kissatOnly =>
      simp only [List.mem_singleton] at h3; subst h3
      have hl := zs_cecCtx_load_u32 10 (by decide) hm
      change loadVal m i32 (ρ.base 2 + BitVec.ofNat 64 224) = some s.kitten_ok at hl
      rw [hkok (by intro h; cases h)] at hl
      have hz := zs_cec_natOfBytes_zero_u32 hl hbs
      exact ⟨Nat.zero_le _, by rw [hz]; exact Nat.le_refl 0⟩

public theorem zs_cecOuter_ctx_scalarBytes (mode : ZSCecMode) (wh : Bool)
    {sa sb : CecCtxState}
    (hu32 : sa.u32s = sb.u32s)
    (hkh : mode ≠ .withKitten → sa.kissat_hdr = sb.kissat_hdr)
    (hvm : sa.vm_ctx = sb.vm_ctx ∧ sa.wasm_fuel = sb.wasm_fuel ∧ sa.sat_fuel = sb.sat_fuel)
    (hhp : wh = false → sa.hints_ptr = sb.hints_ptr ∧ sa.hints_pos = sb.hints_pos ∧
      sa.hints_end = sb.hints_end)
    {o : Nat} (ho : o < 240) (hsc : (zsCecOuterCtxDesc mode wh).isScalarByte o = true) :
    (toCecCtx sa).toBytes[o]'(by rw [toCecCtx_toBytes_len]; exact ho) =
      (toCecCtx sb).toBytes[o]'(by rw [toCecCtx_toBytes_len]; exact ho) := by
  have hrange : (wh = false ∧ 40 ≤ o ∧ o < 64) ∨ (mode ≠ .withKitten ∧ 152 ≤ o ∧ o < 160) ∨
      160 ≤ o := by
    have hall : ∀ m w, ((List.range 240).all fun k =>
        !(zsCecOuterCtxDesc m w).isScalarByte k ||
          (!w && decide (40 ≤ k ∧ k < 64)) ||
          ((m != .withKitten) && decide (152 ≤ k ∧ k < 160)) ||
          decide (160 ≤ k)) = true := by
      intro m w; cases m <;> cases w <;> t_kernel_rfl
    have h1 := List.all_eq_true.mp (hall mode wh) o (List.mem_range.mpr ho)
    rw [hsc] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      bne_iff_ne, decide_eq_true_eq] at h1
    rcases h1 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hu : ∀ s : CecCtxState, (toCecCtx s).toBytes =
      bytesOf (t := i64) (s.u64s.take 20) ++
      (bytesOf (t := i64) (s.u64s.drop 20) ++ bytesOf (t := i32) s.u32s) := fun s => by
    have hba : bytesOf (t := i64) (s.u64s.take 20) ++ bytesOf (t := i64) (s.u64s.drop 20) =
        bytesOf (t := i64) s.u64s := by
      unfold bytesOf; rw [← List.flatMap_append, List.take_append_drop]
    rw [← List.append_assoc, hba, zs_toCecCtx_toBytes_eq_bytesOf]
  rcases hrange with ⟨hwhf, h40, h64⟩ | ⟨hnwk, h152, h160⟩ | h160
  · obtain ⟨h5, h6, h7⟩ := hhp hwhf
    have hslice : ∀ k < 3, ((toCecCtx sa).toBytes.drop (40 + 8 * k)).take 8 =
        ((toCecCtx sb).toBytes.drop (40 + 8 * k)).take 8 := fun k hk => by
      match k with
      | 0 =>
        rw [CecCtx.slice_hints_ptr, CecCtx.slice_hints_ptr]
        exact congrArg _ (congrArg BitVec.toInt h5)
      | 1 =>
        rw [CecCtx.slice_hints_pos, CecCtx.slice_hints_pos]
        exact congrArg _ (congrArg BitVec.toInt h6)
      | 2 =>
        rw [CecCtx.slice_hints_end, CecCtx.slice_hints_end]
        exact congrArg _ (congrArg BitVec.toInt h7)
      | _ + 3 => omega
    let k := (o - 40) / 8; let j := (o - 40) % 8
    have h1 := congrArg (fun l => l[j]?) (hslice k (by omega))
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_drop, show 40 + 8 * k + j = o by omega,
      List.getElem?_eq_getElem (by rw [toCecCtx_toBytes_len]; exact ho),
      List.getElem?_eq_getElem (by rw [toCecCtx_toBytes_len]; exact ho)] at h1
    exact Option.some.inj h1
  · have hslice : ((toCecCtx sa).toBytes.drop 152).take 8 =
        ((toCecCtx sb).toBytes.drop 152).take 8 := by
      rw [CecCtx.slice_kissat_hdr, CecCtx.slice_kissat_hdr]
      exact congrArg _ (congrArg BitVec.toInt (hkh hnwk))
    have h1 := congrArg (fun l => l[o - 152]?) hslice
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_drop, show 152 + (o - 152) = o by omega,
      List.getElem?_eq_getElem (by rw [toCecCtx_toBytes_len]; exact ho),
      List.getElem?_eq_getElem (by rw [toCecCtx_toBytes_len]; exact ho)] at h1
    exact Option.some.inj h1
  · have hdrop160 : (toCecCtx sa).toBytes.drop 160 = (toCecCtx sb).toBytes.drop 160 := by
      have hl20 : ∀ s : CecCtxState, (bytesOf (t := i64) (s.u64s.take 20)).length = 160 :=
        fun s => by simp [bytesOf_length, show i64.bytes = 8 from rfl]
      rw [hu sa, hu sb, zs_drop_append_exact (hl20 sa), zs_drop_append_exact (hl20 sb)]
      have hd20 : sa.u64s.drop 20 = sb.u64s.drop 20 := by
        simp only [CecCtxState.u64s, List.drop_succ_cons, List.drop_zero, hvm.1, hvm.2.1, hvm.2.2]
      rw [hd20, hu32]
    have h1 := congrArg (fun l => l[o - 160]?) hdrop160
    rw [List.getElem?_drop, List.getElem?_drop, show 160 + (o - 160) = o by omega,
      List.getElem?_eq_getElem (by rw [toCecCtx_toBytes_len]; exact ho),
      List.getElem?_eq_getElem (by rw [toCecCtx_toBytes_len]; exact ho)] at h1
    exact Option.some.inj h1


#assert_std3 zs_cec_sep4_get?_iff
#assert_std3 zs_cec_sep5_get?_iff
#assert_std3 zs_cec_mk_sep4
#assert_std3 zs_cec_mk_sep5
#assert_std3 zs_cecCtx_load_u64
#assert_std3 zs_cecCtx_load_u32
#assert_std3 zs_cec_loadVal_u32_eq
#assert_std3 zs_cec_loadVal_u64_eq
#assert_std3 zs_cec_interpFn_not_ub_of_ok
#assert_std3 zsCecDataBytes
#assert_std3 zsCecDataBytes_length
#assert_std3 zsCecDataLayout
#assert_std3 zs_cecArenaData_eq_bytes
#assert_std3 zsCecInitPlacement
#assert_std3 zs_cecParseProblem_reloc_arb
#assert_std3 zs_cecParseProblem_reloc
#assert_std3 zsCecOuterMode
#assert_std3 zsCecOuterPlacement
#assert_std3 zsCecOuterPlacement_valid
#assert_std3 zsCecOuterRelocState
#assert_std3 zsCecOuterRelocState_dataLayout
#assert_std3 zsCecOuterRelocState_eq_self
#assert_std3 zsCecOuterRelocState_sepSafe
#assert_std3 zs_cecOuter_fieldRangesOk
#assert_std3 zs_cecOuter_ctx_scalarBytes

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecMem
