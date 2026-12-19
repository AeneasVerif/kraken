/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitWs
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.BoundaryKit
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Det.Frame
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Kissat Post-Init Phase Relocation (`SingleFile/UnivNativeBinSlabIndepKissatPhases`)

100% arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
1. `zs_reloc_m6_arrSet`, `zs_reloc_m6_arrSet_swp`, `zs_reloc_bytes_R0`, `zs_reloc_bytes_R2`.
2. Five post-init phase boundary steps from the canonical `hgap0`/`hgap2` anchor to any valid
   zero-slack 8B-aligned placement:
   - `zs_step_parse_dimacs_body`
   - `zs_step_preprocess`
   - `zs_step_search`
   - `zs_step_extend`
   - `zs_step_check_model` (using bounded `.ptr 2 (.bnd 0)` arg 4 via `t_kernel_rfl`).
3. Header scalar load/store & `values` pointer load helpers (`zs_hdr_load_scal_eq`,
   `zs_hdr_store_scal_rel`, `zs_hdr_load_values_ptr`).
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
    throwError "UnivNativeBinSlabIndepKissatPhases leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatPhases

open _root_.Std _root_.Std.ExtHashMap
open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Det
open LeanQbe.T.Native
open LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitExec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitWs

public section

/-! ## 1. `M6` Spatial Relocation Helpers & Bounded `kissat_check_model` Check -/

private theorem zs_subMem_union_l {a b : Mem 64} (hdj : a.inter b = ∅) :
    ZSSubMem a (a.union b) :=
  zs_subMem_of_sep (R := Eq b) (sep_iff.mpr ⟨a, b, rfl, hdj, rfl, rfl⟩)

private theorem zs_subMem_union_r {a b : Mem 64} (hdj : a.inter b = ∅) :
    ZSSubMem b (a.union b) := by
  have hdj' : b.inter a = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem] at hdj ⊢
    intro p hp; rw [inter_eq, mem_inter_iff] at hp
    exact hdj p (by rw [inter_eq, mem_inter_iff]; exact ⟨hp.2, hp.1⟩)
  rw [union_comm_of_disjoint _ _ hdj]
  exact zs_subMem_of_sep (R := Eq a) (sep_iff.mpr ⟨b, a, rfl, hdj', rfl, rfl⟩)

private theorem zs_subMem_trans {a b c : Mem 64} (h1 : ZSSubMem a b) (h2 : ZSSubMem b c) :
    ZSSubMem a c := fun p v hp => h2 p v (h1 p v hp)

private theorem zs_ext_in_R1_lo {ρ : Placement} {ext : List (BitVec 64)} (hext : ext.length = 288)
    {s : Mem 64} (hs : array64 (ρ.base 1) ext s) :
    ∀ p ∈ s, ∃ o < 2304, p = ρ.base 1 + BitVec.ofNat 64 o := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := (zs_array64_mem_iff hs).2 p hp
  exact ⟨i, by omega, rfl⟩

private theorem zs_hdr_in_R1_hi {ρ : Placement} {hd : FullHdr} {p : BitVec 64}
    (hp : p ∈ hd.At (ρ.base 1 + 2304#64)) :
    ∃ o, 2304 ≤ o ∧ o < 3456 ∧ p = ρ.base 1 + BitVec.ofNat 64 o := by
  have hp' : p ∈ hd.toBytes.At (ρ.base 1 + 2304#64) := hp
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp'
  rw [zs_fullHdr_toBytes_len hd] at hi
  refine ⟨2304 + i, by omega, by omega, ?_⟩
  rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add]

private theorem zs_bv64_shift_add (ρ₁ ρ₂ : Placement) (r : RegionId) (o : BitVec 64) :
    (ρ₁.base r + o) + ρ₁.delta ρ₂ r = ρ₂.base r + o := by
  unfold Placement.delta
  rw [BitVec.add_comm (ρ₁.base r) o, BitVec.add_assoc, BitVec.add_comm (ρ₁.base r) _,
    BitVec.sub_add_cancel, BitVec.add_comm]

private theorem zs_m6Geom_reloc {ρ : Placement} (hV : ZSValidPlacement kissatZSCfg ρ)
    {ext : List (BitVec 64)} (hlen : ext.length = 288) :
    M6Geom (ρ.base 1 + 2304#64) ext := by
  refine ⟨?_, hlen⟩
  have hf := hV.fits 1 (by decide)
  have hsz : 3456 ≤ ρ.size 1 := hV.structSize 1 (by decide) fullM6HdrDesc rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : (ρ.base 1).toNat + 2304 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]; omega

private theorem zs_ext_byte_isScalar {o : Nat} (ho : o < 2304) :
    kissatZSCfg.isScalarByte 1 o = true := by
  change fullM6HdrDesc.isScalarByte o = true
  unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
  have hlt : o < fullM6HdrDesc.size := by change o < 3456; omega
  simp only [hlt, ↓reduceIte]
  have hq : o / 8 < 288 := by omega
  have hfind : ∀ (qs : List Nat) (t : Trie ZSCellKind) (k : Nat), k < 288 →
      t.find? k = none →
      (qs.foldl (fun acc q => acc.insert (288 + q) (.ptr 2 true)) t).find? k = none := by
    intro qs; induction qs with
    | nil => intro t k _ ht; exact ht
    | cons x xs ih =>
      intro t k hk ht; simp only [List.foldl_cons]
      exact ih _ k hk (by rw [Trie.find?_insert_ne _ _ (by omega)]; exact ht)
  have hsk : fullM6HdrDesc.slotKind (o / 8) = .scal := by
    unfold fullM6HdrDesc ZSStructDesc.slotKind
    simp only [show 8 * (o / 8) + 8 ≤ 3456 by omega, ↓reduceIte]
    unfold fullM6HdrPtrCells
    rw [hfind zsFullHdrDataPtrQs (Trie.empty.insert 290 (.ptr 0 true)) (o / 8) hq
      (by rw [Trie.find?_insert_ne _ _ (by omega), Trie.find?_empty])]; rfl
  rw [hsk]

private theorem zs_reloc_m6_arrSet {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {ext : List (BitVec 64)} {as : List ArrayFieldTag} {vs : ArrVals}
    {R₁ : Mem 64 → Prop} (hext : ext.length = 288)
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ array64 (ρ₁.base 1) ext ⋆ ArrSet hd₁ as vs ⋆
      R₁) m₁) :
    let hd₂ := zsRelocFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ m_pm r₂ : Mem 64,
      (Eq (hd₂.At (ρ₂.base 1 + 2304#64)) ⋆ array64 (ρ₂.base 1) ext ⋆ ArrSet hd₂ as vs) m_pm ∧
      (Eq m_pm ⋆ Eq r₂) m₂ ∧
      (∀ p ∈ m_pm, inRegion ρ₂ 1 p ∨ inRegion ρ₂ 2 p) := by
  intro hd₂
  rcases sep_iff.mp h1 with ⟨m_m6, m_R, hu_all, hdj_all, hm_m6, _⟩
  rcases sep_iff.mp hm_m6 with ⟨m_he, m_arr, hu_m6, hdj_m6, hm_he, hm_arr⟩
  rcases sep_iff.mp hm_he with ⟨m_hd, m_ext, hu_he, hdj_he, hm_hd, hm_ext⟩
  subst hm_hd
  have h1_hdr : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m₁ := by
    rw [sep_assoc, sep_assoc] at h1; exact sep_mono_r (fun _ _ => trivial) h1
  obtain ⟨_, harrs, _, hhdr2⟩ := zs_memRel_fullHdr_extract hvp hm h1_hdr
  have hsub_hdr2 : ZSSubMem (hd₂.At (ρ₂.base 1 + 2304#64)) m₂ := zs_subMem_of_sep hhdr2
  have hsub_m6 : ZSSubMem m_m6 m₁ := hu_all ▸ zs_subMem_union_l hdj_all
  have hsub_he : ZSSubMem m_he m₁ := zs_subMem_trans (hu_m6 ▸ zs_subMem_union_l hdj_m6) hsub_m6
  have hsub_arr1 : ZSSubMem m_arr m₁ := zs_subMem_trans (hu_m6 ▸ zs_subMem_union_r hdj_m6) hsub_m6
  have hsub_ext1 : ZSSubMem m_ext m₁ := zs_subMem_trans (hu_he ▸ zs_subMem_union_r hdj_he) hsub_he
  have hdom_arr : ∀ p ∈ m_arr, inRegion ρ₁ 2 p :=
    zs_arrSet_in_R2 hgap2 hm.dom₁ harrs hsub_arr1 hm_arr
  have hdom_ext_lo := zs_ext_in_R1_lo hext hm_ext
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hsz1_2 : 3456 ≤ ρ₂.size 1 := hvp.valid₂.structSize 1 (by decide) fullM6HdrDesc rfl
  let m_ext2 := zsShiftRegMem ρ₁ ρ₂ 1 m_ext
  let m_arr2 := zsShiftRegMem ρ₁ ρ₂ 2 m_arr
  have hsub_ext2 : ZSSubMem m_ext2 m₂ :=
    zsShiftRegMem_subMem hvp hm (by decide) hsub_ext1 fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hdom_ext_lo p hp
      exact ⟨o, by omega, rfl, zs_ext_byte_isScalar ho⟩
  have hsub_arr2 : ZSSubMem m_arr2 m₂ :=
    zsShiftRegMem_subMem hvp hm (by decide) hsub_arr1 fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hdom_arr p hp; exact ⟨o, ho, rfl, rfl⟩
  have hext2 : array64 (ρ₂.base 1) ext m_ext2 := by
    have hshift := zsShiftRegMem_array64 (r := 1) hvp (by decide) hm_ext
      (fun p hp => by obtain ⟨o, ho, rfl⟩ := hdom_ext_lo p hp; exact ⟨o, by omega, rfl⟩)
    have hbase : ρ₁.base 1 + ρ₁.delta ρ₂ 1 = ρ₂.base 1 := Placement.base_add_delta ρ₁ ρ₂ 1
    rwa [hbase] at hshift
  have harr2 : ArrSet hd₂ as vs m_arr2 :=
    zsShiftRegMem_arrSet hvp (by decide) hd₁ as vs hm_arr hdom_arr
  have hdj_he2 : (hd₂.At (ρ₂.base 1 + 2304#64)).inter m_ext2 = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    obtain ⟨o1, ho1a, ho1b, h1_eq⟩ := zs_hdr_in_R1_hi hp.1
    obtain ⟨o2, ho2, h2_eq⟩ := zs_ext_in_R1_lo hext hext2 p hp.2
    have := hvp.valid₂.add_ofNat_inj (by decide) (by omega) (by omega) (h1_eq.symm.trans h2_eq)
    omega
  have hdj_ha2 : ((hd₂.At (ρ₂.base 1 + 2304#64)).union m_ext2).inter m_arr2 = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    have hin2 : inRegion ρ₂ 2 p := zsShiftRegMem_mem_inRegion hvp (by decide) m_arr hp.2
    have hin1 : inRegion ρ₂ 1 p := by
      have hm1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
      rw [union_eq, getElem?_union] at hm1
      cases he : m_ext2[p]? with
      | some _ =>
        exact zsShiftRegMem_mem_inRegion hvp (by decide) m_ext
          (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [he]; rfl))
      | none =>
        rw [he, Option.none_or] at hm1
        obtain ⟨o, _, ho, rfl⟩ := zs_hdr_in_R1_hi (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr hm1)
        exact ⟨o, by omega, rfl⟩
    exact hvp.valid₂.disjoint 1 (by decide) 2 (by decide) (by decide) p hin1 hin2
  obtain ⟨r₂, hr₂⟩ :=
    zs_subMem_exists_frame (zs_subMem_union (zs_subMem_union hsub_hdr2 hsub_ext2) hsub_arr2)
  refine ⟨((hd₂.At (ρ₂.base 1 + 2304#64)).union m_ext2).union m_arr2, r₂,
    sep_iff.mpr ⟨_, m_arr2, rfl, hdj_ha2, sep_iff.mpr ⟨_, m_ext2, rfl, hdj_he2, rfl, hext2⟩, harr2⟩,
    hr₂, fun p hp => ?_⟩
  have h1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp
  rw [union_eq, getElem?_union] at h1
  cases ha : m_arr2[p]? with
  | some _ =>
    exact Or.inr (zsShiftRegMem_mem_inRegion hvp (by decide) m_arr
      (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [ha]; rfl)))
  | none =>
    rw [ha, Option.none_or, union_eq, getElem?_union] at h1
    cases he : m_ext2[p]? with
    | some _ =>
      exact Or.inl (zsShiftRegMem_mem_inRegion hvp (by decide) m_ext
        (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [he]; rfl)))
    | none =>
      rw [he, Option.none_or] at h1
      obtain ⟨o, _, ho, rfl⟩ := zs_hdr_in_R1_hi (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr h1)
      exact Or.inl ⟨o, by omega, rfl⟩

private theorem zs_reloc_m6_arrSet_swp {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hsz1_eq : ρ₁.size 1 = 3456)
    (hadj : (ρ₁.base 1).toNat + ρ₁.size 1 = (ρ₁.base 2).toNat)
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {ext : List (BitVec 64)} {as : List ArrayFieldTag} {vs : ArrVals}
    {R₁ : Mem 64 → Prop} (hext : ext.length = 288) (hswp_le : swpSchedBytes hd₁ ≤ 2 ^ 64)
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ array64 (ρ₁.base 1) ext ⋆
      ArrSet hd₁ as vs ⋆ swpSchedRegion hd₁ ⋆ R₁) m₁) :
    let hd₂ := zsRelocFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ r₂ : Mem 64,
      (Eq (hd₂.At (ρ₂.base 1 + 2304#64)) ⋆ array64 (ρ₂.base 1) ext ⋆
        ArrSet hd₂ as vs ⋆ swpSchedRegion hd₂ ⋆ Eq r₂) m₂ := by
  intro hd₂
  rcases sep_iff.mp h1 with ⟨m_all, m_R, hu_top, hdj_top, hm_all, _⟩
  rcases sep_iff.mp hm_all with ⟨m_m6, m_swp, hu_all, hdj_all, hm_m6, hm_swp⟩
  rcases sep_iff.mp hm_m6 with ⟨m_he, m_arr, hu_m6, hdj_m6, hm_he, hm_arr⟩
  rcases sep_iff.mp hm_he with ⟨m_hd, m_ext, hu_he, hdj_he, hm_hd, hm_ext⟩
  subst hm_hd
  have h1_hdr : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m₁ := by
    rw [sep_assoc, sep_assoc, sep_assoc] at h1; exact sep_mono_r (fun _ _ => trivial) h1
  obtain ⟨_, harrs, _, hhdr2⟩ := zs_memRel_fullHdr_extract hvp hm h1_hdr
  have hsub_all : ZSSubMem m_all m₁ := hu_top ▸ zs_subMem_union_l hdj_top
  have hsub_m6 : ZSSubMem m_m6 m₁ := zs_subMem_trans (hu_all ▸ zs_subMem_union_l hdj_all) hsub_all
  have hsub_swp1 : ZSSubMem m_swp m₁ :=
      zs_subMem_trans (hu_all ▸ zs_subMem_union_r hdj_all) hsub_all
  have hsub_he : ZSSubMem m_he m₁ := zs_subMem_trans (hu_m6 ▸ zs_subMem_union_l hdj_m6) hsub_m6
  have hsub_arr1 : ZSSubMem m_arr m₁ := zs_subMem_trans (hu_m6 ▸ zs_subMem_union_r hdj_m6) hsub_m6
  have hsub_ext1 : ZSSubMem m_ext m₁ := zs_subMem_trans (hu_he ▸ zs_subMem_union_r hdj_he) hsub_he
  have hdom_arr : ∀ p ∈ m_arr, inRegion ρ₁ 2 p :=
    zs_arrSet_in_R2 hgap2 hm.dom₁ harrs hsub_arr1 hm_arr
  have hdom_swp : ∀ p ∈ m_swp, inRegion ρ₁ 2 p := by
    have hsub_hd_m6 : ZSSubMem (hd₁.At (ρ₁.base 1 + 2304#64)) m_m6 :=
      zs_subMem_trans (hu_he ▸ zs_subMem_union_l hdj_he) (hu_m6 ▸ zs_subMem_union_l hdj_m6)
    have hsub_ext_m6 : ZSSubMem m_ext m_m6 :=
      zs_subMem_trans (hu_he ▸ zs_subMem_union_r hdj_he) (hu_m6 ▸ zs_subMem_union_l hdj_m6)
    have hdj_of_sub : ∀ {s : Mem 64}, ZSSubMem s m_m6 → s.inter m_swp = ∅ := by
      intro s hsub
      rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
      rw [inter_eq, mem_inter_iff] at hp
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1)
      have hp_m6 : p ∈ m_m6 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hsub p b hb]; rfl)
      exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_all p
        (by rw [inter_eq, mem_inter_iff]; exact ⟨hp_m6, hp.2⟩)
    obtain ⟨off_ar, hoff_ar, har_eq⟩ := harrs .arena
    exact zs_swpSched_in_R2 hvp.valid₁ (by decide) hsz1_eq hadj hext hoff_ar har_eq rfl hm_ext
      hm_swp
      (hdj_of_sub hsub_hd_m6) (hdj_of_sub hsub_ext_m6)
  have hdom_ext_lo := zs_ext_in_R1_lo hext hm_ext
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hsz1_2 : 3456 ≤ ρ₂.size 1 := hvp.valid₂.structSize 1 (by decide) fullM6HdrDesc rfl
  let m_ext2 := zsShiftRegMem ρ₁ ρ₂ 1 m_ext
  let m_arr2 := zsShiftRegMem ρ₁ ρ₂ 2 m_arr
  let m_swp2 := zsShiftRegMem ρ₁ ρ₂ 2 m_swp
  have hsub_hdr2 : ZSSubMem (hd₂.At (ρ₂.base 1 + 2304#64)) m₂ := zs_subMem_of_sep hhdr2
  have hsub_ext2 : ZSSubMem m_ext2 m₂ :=
    zsShiftRegMem_subMem hvp hm (by decide) hsub_ext1 fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hdom_ext_lo p hp
      exact ⟨o, by omega, rfl, zs_ext_byte_isScalar ho⟩
  have hsub_arr2 : ZSSubMem m_arr2 m₂ :=
    zsShiftRegMem_subMem hvp hm (by decide) hsub_arr1 fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hdom_arr p hp; exact ⟨o, ho, rfl, rfl⟩
  have hsub_swp2 : ZSSubMem m_swp2 m₂ :=
    zsShiftRegMem_subMem hvp hm (by decide) hsub_swp1 fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hdom_swp p hp; exact ⟨o, ho, rfl, rfl⟩
  have hext2 : array64 (ρ₂.base 1) ext m_ext2 := by
    have hshift := zsShiftRegMem_array64 (r := 1) hvp (by decide) hm_ext
      (fun p hp => by obtain ⟨o, ho, rfl⟩ := hdom_ext_lo p hp; exact ⟨o, by omega, rfl⟩)
    have hbase : ρ₁.base 1 + ρ₁.delta ρ₂ 1 = ρ₂.base 1 := Placement.base_add_delta ρ₁ ρ₂ 1
    rwa [hbase] at hshift
  have harr2 : ArrSet hd₂ as vs m_arr2 :=
    zsShiftRegMem_arrSet hvp (by decide) hd₁ as vs hm_arr hdom_arr
  have hswp2 : swpSchedRegion hd₂ m_swp2 :=
    zsShiftRegMem_swpSched hvp (by decide) hd₁ hswp_le hm_swp hdom_swp
  have hdj_as1 : m_arr.inter m_swp = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    have hp_m6 : p ∈ m_m6 := by
      rw [← hu_m6]; exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
        rw [union_eq, getElem?_union]
        obtain ⟨b, hb⟩ :=
            Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1)
        rw [hb, Option.some_or]; rfl)
    exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_all p
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hp_m6, hp.2⟩)
  have hdj_as2 : m_arr2.inter m_swp2 = ∅ := zsShiftRegMem_disjoint hvp (by decide) hdj_as1
  have hdj_he2 : (hd₂.At (ρ₂.base 1 + 2304#64)).inter m_ext2 = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    obtain ⟨o1, ho1a, ho1b, h1_eq⟩ := zs_hdr_in_R1_hi hp.1
    obtain ⟨o2, ho2, h2_eq⟩ := zs_ext_in_R1_lo hext hext2 p hp.2
    have := hvp.valid₂.add_ofNat_inj (by decide) (by omega) (by omega) (h1_eq.symm.trans h2_eq)
    omega
  have hdj_r1_r2 : ∀ (s₂ : Mem 64), (∀ p ∈ s₂, inRegion ρ₂ 2 p) →
      ((hd₂.At (ρ₂.base 1 + 2304#64)).union m_ext2).inter s₂ = ∅ := by
    intro s₂ hs2
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    have hin1 : inRegion ρ₂ 1 p := by
      have hm1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
      rw [union_eq, getElem?_union] at hm1
      cases he : m_ext2[p]? with
      | some _ =>
        exact zsShiftRegMem_mem_inRegion hvp (by decide) m_ext
          (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [he]; rfl))
      | none =>
        rw [he, Option.none_or] at hm1
        obtain ⟨o, _, ho, rfl⟩ := zs_hdr_in_R1_hi (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr hm1)
        exact ⟨o, by omega, rfl⟩
    exact hvp.valid₂.disjoint 1 (by decide) 2 (by decide) (by decide) p hin1 (hs2 p hp.2)
  have hdj_ha2 := hdj_r1_r2 m_arr2 (fun p hp => zsShiftRegMem_mem_inRegion hvp (by decide) m_arr hp)
  have hdj_hs2 := hdj_r1_r2 m_swp2 (fun p hp => zsShiftRegMem_mem_inRegion hvp (by decide) m_swp hp)
  have hdj_m6_swp2 : (((hd₂.At (ρ₂.base 1 + 2304#64)).union m_ext2).union m_arr2).inter m_swp2 =
      ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    have hm1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
    rw [union_eq, getElem?_union] at hm1
    cases ha : m_arr2[p]? with
    | some _ =>
      exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_as2 p
        (by rw [inter_eq, mem_inter_iff]
            exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [ha]; rfl), hp.2⟩)
    | none =>
      rw [ha, Option.none_or] at hm1
      exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_hs2 p
        (by rw [inter_eq, mem_inter_iff]
            exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr hm1, hp.2⟩)
  obtain ⟨r₂, hr₂⟩ := zs_subMem_exists_frame
    (zs_subMem_union (zs_subMem_union (zs_subMem_union hsub_hdr2 hsub_ext2) hsub_arr2) hsub_swp2)
  refine ⟨r₂, ?_⟩
  rcases sep_iff.mp hr₂ with ⟨_, _, hu2, hdj_r2, rfl, rfl⟩
  exact sep_iff.mpr ⟨_, r₂, hu2, hdj_r2,
    sep_iff.mpr ⟨_, m_swp2, rfl, hdj_m6_swp2,
      sep_iff.mpr ⟨_, m_arr2, rfl, hdj_ha2,
        sep_iff.mpr ⟨_, m_ext2, rfl, hdj_he2, rfl, hext2⟩, harr2⟩, hswp2⟩, rfl⟩

private theorem zs_reloc_bytes_R0 {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hgap0_f : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 0 + BitVec.ofNat 64 (ρ₁.size 0)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {cnf_ptr₁ : BitVec 64} {bs : List UInt8} {off : Nat}
    (hptr : cnf_ptr₁ = ρ₁.base 0 + BitVec.ofNat 64 off)
    (hoff : off ≤ ρ₁.size 0) (hfit : cnf_ptr₁.toNat + bs.length < 2 ^ 64)
    (hsub : ZSSubMem (bs.At cnf_ptr₁) m₁) :
    off + bs.length ≤ ρ₁.size 0 ∧
    (∀ p ∈ bs.At cnf_ptr₁, inRegion ρ₁ 0 p) ∧
    ZSSubMem (bs.At (ρ₂.base 0 + BitVec.ofNat 64 off)) m₂ := by
  have hmapped : ∀ i < bs.length,
      (m₁.get? (ρ₁.base 0 + BitVec.ofNat 64 off + BitVec.ofNat 64 i)).isSome = true := by
    intro i hi
    have hga : (bs.At cnf_ptr₁)[cnf_ptr₁ + BitVec.ofNat 64 i]? = some (bs[i]'hi) := by
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx bs _ i (by omega) (by omega),
        List.getElem?_eq_getElem hi]
    rw [← hptr, ExtHashMap.get?_eq_getElem?, hsub _ _ hga]; rfl
  have hle : off + bs.length ≤ ρ₁.size 0 :=
    zs_contiguous_in_gap_fwd hgap0_f hm.dom₁ hoff hmapped
  have hin : ∀ p ∈ bs.At cnf_ptr₁, inRegion ρ₁ 0 p := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp
    refine ⟨off + i, by omega, ?_⟩
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsub2 : ZSSubMem (zsShiftRegMem ρ₁ ρ₂ 0 (bs.At cnf_ptr₁)) m₂ :=
    zsShiftRegMem_subMem hvp hm (by decide) hsub fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hin p hp; exact ⟨o, ho, rfl, rfl⟩
  have heq_shift : zsShiftRegMem ρ₁ ρ₂ 0 (bs.At cnf_ptr₁) =
      bs.At (ρ₂.base 0 + BitVec.ofNat 64 off) := by
    have hsh := zsShiftRegMem_bytes hvp (by decide) (a := cnf_ptr₁) (bs := bs) (by omega) rfl hin
    dsimp only [bytes] at hsh
    rw [hptr, zs_bv64_shift_add] at hsh
    rw [hptr]; exact hsh.symm
  exact ⟨hle, hin, heq_shift ▸ hsub2⟩

private theorem zs_reloc_bytes_R2 {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {p₁ : BitVec 64} {bs : List UInt8} {off : Nat}
    (hptr : p₁ = ρ₁.base 2 + BitVec.ofNat 64 off)
    (hoff : off ≤ ρ₁.size 2) (hlen : bs.length ≤ 2 ^ 64)
    (hsub : ZSSubMem (bs.At p₁) m₁) :
    off + bs.length ≤ ρ₁.size 2 ∧
    (∀ p ∈ bs.At p₁, inRegion ρ₁ 2 p) ∧
    ZSSubMem (bs.At (ρ₂.base 2 + BitVec.ofNat 64 off)) m₂ := by
  have hmapped : ∀ i < bs.length,
      (m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 off + BitVec.ofNat 64 i)).isSome = true := by
    intro i hi
    have hga : (bs.At p₁)[p₁ + BitVec.ofNat 64 i]? = some (bs[i]'hi) := by
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx bs _ i (by omega) hlen,
        List.getElem?_eq_getElem hi]
    rw [← hptr, ExtHashMap.get?_eq_getElem?, hsub _ _ hga]; rfl
  have hle : off + bs.length ≤ ρ₁.size 2 :=
    zs_contiguous_in_gap_fwd hgap2 hm.dom₁ hoff hmapped
  have hin : ∀ p ∈ bs.At p₁, inRegion ρ₁ 2 p := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp
    refine ⟨off + i, by omega, ?_⟩
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsub2 : ZSSubMem (zsShiftRegMem ρ₁ ρ₂ 2 (bs.At p₁)) m₂ :=
    zsShiftRegMem_subMem hvp hm (by decide) hsub fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hin p hp; exact ⟨o, ho, rfl, rfl⟩
  have heq_shift : zsShiftRegMem ρ₁ ρ₂ 2 (bs.At p₁) = bs.At (ρ₂.base 2 + BitVec.ofNat 64 off) := by
    have hsh := zsShiftRegMem_bytes hvp (by decide) (a := p₁) (bs := bs) hlen rfl hin
    dsimp only [bytes] at hsh
    rw [hptr, zs_bv64_shift_add] at hsh
    rw [hptr]; exact hsh.symm
  exact ⟨hle, hin, heq_shift ▸ hsub2⟩

@[expose] def fnCheckModelLit : Fn :=
  ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64], Src.Dimacs.kissat_check_model_body⟩

theorem zs_fnCheckModel_mem_lit : fnCheckModelLit ∈ kissatModule.fns := by
  have h : fnCheckModelLit ∈ Dimacs.fns := List.mem_of_getElem? (i := 7) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private def zsCheckModelBndSig : ZSSig :=
  zsKmkSig [zsKInPtr, zsKInPtr, zsKHdr, .ptr 2 (.bnd 0), zsKScal] [zsKScal]

private theorem zs_fnCheckModel_bnd_checked :
    zsFnRelocCheck kissatZSCfg (zsSigTableLookup kissatPhaseZSTbl) .empty
      zsCheckModelBndSig fnCheckModelLit = true := by
  t_kernel_rfl

private theorem zs_fnCheckModel_bnd_lockstep :
    ZSFnLockstepGood kissatZSCfg kissatModule fnCheckModelLit zsCheckModelBndSig :=
  zsFnRelocCheck_lockstep kissat_zsCalleeSpec zs_fnCheckModel_bnd_checked

/-! ## 2. Five Post-Init Phase Boundary Lemmas (`zs_step_*`) -/

theorem zs_fullSpecs_mem_parse {e : SpecEntry} (he : e ∈ Spec.Parse.specs) :
    e ∈ Proofs.Full.fullSpecs := by
  unfold Proofs.Full.fullSpecs Proofs.Full.fullLeafSpecs Proofs.FullLeaf.postPropLeafSpecs
  simp [he]

theorem zs_fullSpecs_mem_extend {e : SpecEntry} (he : e ∈ Spec.Extend.specs) :
    e ∈ Proofs.Full.fullSpecs := by
  unfold Proofs.Full.fullSpecs Proofs.Full.fullLeafSpecs Proofs.FullLeaf.postPropLeafSpecs
  simp [he]

theorem zs_fullSpecs_mem_search {e : SpecEntry} (he : e ∈ Spec.Search.dualSpecs) :
    e ∈ Proofs.Full.fullSpecs := by
  unfold Proofs.Full.fullSpecs; simp [he]

theorem zs_fnParseDimacsBody_mem_lit :
    (⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
      Src.Parse.kissat_parse_dimacs_body_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
      Src.Parse.kissat_parse_dimacs_body_body⟩ : Fn) ∈ Parse.fns :=
    List.mem_of_getElem? (i := 4) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zs_fnPreprocess_mem_lit :
    (⟨"kissat_preprocess", [i64], [i64], Src.Search.kissat_preprocess_body⟩ : Fn) ∈
      kissatModule.fns := by
  have h : (⟨"kissat_preprocess", [i64], [i64], Src.Search.kissat_preprocess_body⟩ : Fn) ∈
      Search.fns := List.mem_of_getElem? (i := 0) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zs_fnSearch_mem_lit :
    (⟨"kissat_search", [i64], [i64], Src.Search.kissat_search_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_search", [i64], [i64], Src.Search.kissat_search_body⟩ : Fn) ∈ Search.fns :=
    List.mem_of_getElem? (i := 2) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zs_fnExtend_mem_lit :
    (⟨"kissat_extend", [i64], [], Src.Extend.kissat_extend_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_extend", [i64], [], Src.Extend.kissat_extend_body⟩ : Fn) ∈ Extend.fns :=
    List.mem_of_getElem? (i := 4) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zs_fnSolveBytesSeeded_mem_lit :
    (⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
      Src.Search.kissat_solve_bytes_seeded_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
      Src.Search.kissat_solve_bytes_seeded_body⟩ : Fn) ∈ Search.fns :=
    List.mem_of_getElem? (i := 3) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zs_fnSolveBytes_mem_lit :
    (⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Src.Search.kissat_solve_bytes_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Src.Search.kissat_solve_bytes_body⟩ : Fn) ∈ Search.fns :=
    List.mem_of_getElem? (i := 4) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_phase_step {fn : Fn} (hfn : fn ∈ kissatModule.fns) {sig : ZSSig}
    (hlock : ZSFnLockstepGood kissatZSCfg kissatModule fn sig)
    (hShArg : ∀ k ∈ sig.argKinds, zsShOk k)
    (hCapArg : ∀ k ∈ sig.argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True)
    (hTrArg : ∀ k ∈ sig.argKinds, ZSRKind.isTransitive k = true)
    (hTrRet : ∀ k ∈ sig.retKinds, ZSRKind.isTransitive k = true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {xs₁ xs₂ : Tup Val fn.as} {m₁ m₂ : Mem 64} {Q₁ : Post fn.rs}
    (hΓ : fullEnv fn.name fn.as fn.rs xs₁ m₁ Q₁ (fun _ _ _ _ => False))
    (hargs : ZSTupValRel kissatZSCfg ρ₁ ρ₂ sig.argKinds fn.as xs₁ xs₂)
    (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    (hmid : ∀ (ρ_m : Placement) (_hvp_m : ZSValidPair kissatZSCfg ρ₁ ρ_m)
        (xs_m : Tup Val fn.as) (m_m : Mem 64),
        ZSTupValRel kissatZSCfg ρ₁ ρ_m sig.argKinds fn.as xs₁ xs_m →
        ZSMemRel kissatZSCfg ρ₁ ρ_m m₁ m_m →
        fullEnv fn.name fn.as fn.rs xs_m m_m (fun _ _ => True) (fun _ _ _ _ => False)) :
    ∃ f₁ r₁ m₁' r₂ m₂',
      interpFn kissatModule f₁ fn xs₁ m₁ = .ok r₁ m₁' ∧
      interpFn kissatModule f₁ fn xs₂ m₂ = .ok r₂ m₂' ∧
      Q₁ r₁ m₁' ∧
      ZSTupValRel kissatZSCfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂' := by
  have hwp1 :=
      full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hΓ⟩
  obtain ⟨f₁, r₁, m₁', hrun₁, hq₁⟩ := interpFn_terminates_of_wp full_moduleOk rfl hfn hwp1
  obtain ⟨r₂, m₂', hrun₂, hret, hm'⟩ :=
    hlock.to_validPair_mid (by decide) rfl (by t_kernel_rfl) zs_kissat_shOk hShArg hCapArg hTrArg
      hTrRet
      hvp hargs hm hrun₁ (fun ρ args m hV hsz ha hm_m =>
        zs_moduleOk_interpFn_not_ub full_moduleOk rfl hfn
          (hmid ρ ⟨hvp.valid₁, hV, hsz⟩ args m ha hm_m) f₁)
  exact ⟨f₁, r₁, m₁', r₂, m₂', hrun₁, hrun₂, hq₁, hret, hm'⟩

private theorem zs_fullEnv_has_parse_dimacs_body :
    fullEnv.Has "kissat_parse_dimacs_body" parseDimacsBodySpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64], parseDimacsBodySpec, true⟩)
    (zs_fullSpecs_mem_parse (by simp [Spec.Parse.specs])) (fun _ _ _ _ _ h => h)

private theorem zs_fullEnv_has_preprocess :
    fullEnv.Has "kissat_preprocess" preprocessSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_preprocess", [i64], [i64], preprocessSpec, true⟩)
    (zs_fullSpecs_mem_search (by simp [Spec.Search.dualSpecs])) (fun _ _ _ _ _ h => h)

private theorem zs_fullEnv_has_search :
    fullEnv.Has "kissat_search" searchSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_search", [i64], [i64], searchSpec, true⟩)
    (zs_fullSpecs_mem_search (by simp [Spec.Search.dualSpecs])) (fun _ _ _ _ _ h => h)

private theorem zs_fullEnv_has_extend :
    fullEnv.Has "kissat_extend" extendSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_extend", [i64], [], extendSpec, true⟩)
    (zs_fullSpecs_mem_extend (by simp [Spec.Extend.specs])) (fun _ _ _ _ _ h => h)

private theorem zs_fullEnv_has_check_model :
    fullEnv.Has "kissat_check_model" kissatCheckModelSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64], kissatCheckModelSpec, true⟩)
    (zs_fullSpecs_mem_dimacs (by simp [Spec.Dimacs.specs])) (fun _ _ _ _ _ h => h)

theorem zs_step_parse_dimacs_body
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hgap0_f : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 0 + BitVec.ofNat 64 (ρ₁.size 0)))
    (hgap0_b : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 0 - 1#64))
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {cend₁ cend₂ : BitVec 64} {Q₁ : Post [i64]}
    (hce : ZSValRel kissatZSCfg ρ₁ ρ₂ zsKInPtr i64 cend₁ cend₂)
    (hΓ : fullEnv "kissat_parse_dimacs_body" [i64, i64] [i64]
      (ρ₁.base 1 + 2304#64, cend₁, ()) m₁ Q₁ (fun _ _ _ _ => False)) :
    let fn : Fn := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
      Src.Parse.kissat_parse_dimacs_body_body⟩
    ∃ f r m₁' m₂',
      interpFn kissatModule f fn (ρ₁.base 1 + 2304#64, cend₁, ()) m₁ = .ok (r, ()) m₁' ∧
      interpFn kissatModule f fn (ρ₂.base 1 + 2304#64, cend₂, ()) m₂ = .ok (r, ()) m₂' ∧
      Q₁ (r, ()) m₁' ∧
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂' := by
  intro fn
  have hfn := zs_fnParseDimacsBody_mem_lit
  have hsig_mem : zsKmkSig [zsKHdr, zsKInPtr] [zsKScal] ∈
      zsSigTableLookup kissatPhaseZSTbl "kissat_parse_dimacs_body" := by decide
  have hlock := kissat_zsFnLockstepGood hfn hsig_mem
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hargs : ZSTupValRel kissatZSCfg ρ₁ ρ₂ [zsKHdr, zsKInPtr] [i64, i64]
      (ρ₁.base 1 + 2304#64, cend₁, ()) (ρ₂.base 1 + 2304#64, cend₂, ()) :=
    ⟨⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩, hce, trivial⟩
  have hshA : ∀ k ∈ (zsKmkSig [zsKHdr, zsKInPtr] [zsKScal]).argKinds, zsShOk k := by
    intro k hk; simp [zsKmkSig, zsKHdr, zsKInPtr] at hk; rcases hk with rfl | rfl <;> trivial
  have hcpA : ∀ k ∈ (zsKmkSig [zsKHdr, zsKInPtr] [zsKScal]).argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True := by
    intro k hk; simp [zsKmkSig, zsKHdr, zsKInPtr] at hk; rcases hk with rfl | rfl <;> trivial
  obtain ⟨f, ⟨r1, ⟨⟩⟩, m₁', ⟨r2, ⟨⟩⟩, m₂', hr1, hr2, hq1, ⟨⟨rfl, _⟩, _⟩, hm'⟩ :=
    zs_phase_step hfn hlock hshA hcpA (by decide) (by decide) hvp hΓ hargs hm
      (fun ρ_m hvp_m xs_m m_m ha_m hm_m => by
        rcases xs_m with ⟨hp_m, ce_m, ⟨⟩⟩
        rcases ha_m with ⟨hhp_m, hce_m, _⟩
        obtain ⟨_, rfl⟩ := zs_kHdr_eq hhp_m
        have hsp := zs_fullEnv_extract (nm := "kissat_parse_dimacs_body") (as := [i64, i64])
          (rs := [i64]) (S := parseDimacsBodySpec)
          (zs_fullSpecs_mem_parse (by simp [Spec.Parse.specs])) hΓ
        rcases hsp with ⟨cnf_ptr, cnfBytes, i0, h₁, ext, vs, R, hpre, hm1_sep, _⟩
        have hsub_in1 : ZSSubMem (cnfBytes.At cnf_ptr) m₁ := by
          rw [sep_assoc] at hm1_sep; exact zs_subMem_of_sep hm1_sep
        rcases hce_m with ⟨_, o_ce, _, ho_ce, hce1_eq, hce_m_eq⟩
        have hsub_off : cnfBytes.length ≤ o_ce := by
          have hce_add : cnf_ptr = (ρ₁.base 0 + BitVec.ofNat 64 o_ce) -
              BitVec.ofNat 64 cnfBytes.length := by
            have h1 := hpre.cend_eq.symm.trans hce1_eq
            have h2 := congrArg (· - BitVec.ofNat 64 cnfBytes.length) h1
            simpa only [BitVec.add_sub_cancel] using h2
          have hmapped : ∀ i < cnfBytes.length,
              (m₁.get? ((ρ₁.base 0 + BitVec.ofNat 64 o_ce) - BitVec.ofNat 64 cnfBytes.length +
                BitVec.ofNat 64 i)).isSome = true := by
            intro i hi
            rw [← hce_add]
            have hga : (cnfBytes.At cnf_ptr)[cnf_ptr + BitVec.ofNat 64 i]? =
                some (cnfBytes[i]'hi) := by
              have hfit_i := hpre.cnf_fit
              rw [← ExtHashMap.get?_eq_getElem?,
                get?_At_idx cnfBytes _ i (by omega) (by omega),
                List.getElem?_eq_getElem hi]
            rw [ExtHashMap.get?_eq_getElem?, hsub_in1 _ _ hga]; rfl
          exact zs_contiguous_in_gap_bwd hgap0_b hm_m.dom₁ hmapped
        have hptr_eq : cnf_ptr = ρ₁.base 0 + BitVec.ofNat 64 (o_ce - cnfBytes.length) := by
          have h1 := hpre.cend_eq.symm.trans hce1_eq
          have h2 : cnf_ptr + BitVec.ofNat 64 cnfBytes.length =
              (ρ₁.base 0 + BitVec.ofNat 64 (o_ce - cnfBytes.length)) +
                BitVec.ofNat 64 cnfBytes.length := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel hsub_off]; exact h1
          have h3 := congrArg (· - BitVec.ofNat 64 cnfBytes.length) h2
          simpa only [BitVec.add_sub_cancel] using h3
        obtain ⟨hle0, _, hsub_in_m⟩ :=
          zs_reloc_bytes_R0 hvp_m hgap0_f hm_m hptr_eq (by omega) hpre.cnf_fit hsub_in1
        have hm1_m6 : (Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆ array64 (ρ₁.base 1) ext ⋆
            ArrSet h₁ parseArrs vs ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m₁ := by
          have hp_sub : ρ₁.base 1 + 2304#64 - 2304#64 = ρ₁.base 1 := BitVec.add_sub_cancel _ _
          unfold ParseM6Mem at hm1_sep; rw [hp_sub] at hm1_sep
          have h1 : (bytes cnf_ptr cnfBytes ⋆ ((Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆
              array64 (ρ₁.base 1) ext ⋆ ArrSet h₁ parseArrs vs) ⋆ R)) m₁ := by
            rw [sep_assoc] at hm1_sep; exact hm1_sep
          have h2 : ((Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆ array64 (ρ₁.base 1) ext ⋆
              ArrSet h₁ parseArrs vs) ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m₁ := by
            rw [← sep_assoc] at h1
            have h1' := sep_mono (fun y hy => by rwa [sep_comm] at hy) h1
            rwa [sep_assoc] at h1'
          rw [sep_assoc, sep_assoc] at h2 ⊢; exact h2
        obtain ⟨m_pm, r_m6, hm_pm, hm_m6_sep, hpm_dom⟩ :=
          zs_reloc_m6_arrSet hvp_m hgap2 hm_m hpre.m6.len hm1_m6
        let h_m := zsRelocFullHdr h₁ (ρ₁.delta ρ_m 0) (ρ₁.delta ρ_m 2)
        have hsub_pm : ZSSubMem m_pm m_m := zs_subMem_of_sep hm_m6_sep
        have hdj_0pm :
            (cnfBytes.At (ρ_m.base 0 + BitVec.ofNat 64 (o_ce - cnfBytes.length))).inter m_pm = ∅ :=
              by
          rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
          rw [inter_eq, mem_inter_iff] at hp
          obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp hp.1
          have hin0_m : inRegion ρ_m 0 p :=
            ⟨o_ce - cnfBytes.length + i, by rw [← hvp_m.sameSize 0 (by decide)]; omega,
             by rw [hi_eq, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
          rcases hpm_dom p hp.2 with hin1 | hin2
          · exact hvp_m.valid₂.disjoint 0 (by decide) 1 (by decide) (by decide) p hin0_m hin1
          · exact hvp_m.valid₂.disjoint 0 (by decide) 2 (by decide) (by decide) p hin0_m hin2
        obtain ⟨r_fin, hr_fin⟩ := zs_subMem_exists_frame (zs_subMem_union hsub_in_m hsub_pm)
        have hpm_sep : (bytes (ρ_m.base 0 + BitVec.ofNat 64 (o_ce - cnfBytes.length)) cnfBytes ⋆
            ParseM6Mem (ρ_m.base 1 + 2304#64) h_m ext vs ⋆ Eq r_fin) m_m := by
          unfold ParseM6Mem
          rw [show ρ_m.base 1 + 2304#64 - 2304#64 = ρ_m.base 1 from BitVec.add_sub_cancel _ _]
          rcases sep_iff.mp hr_fin with ⟨_, _, hu_f, hdj_f, rfl, rfl⟩
          exact sep_iff.mpr ⟨_, r_fin, hu_f, hdj_f,
            sep_iff.mpr ⟨_, m_pm, rfl, hdj_0pm, rfl, hm_pm⟩, rfl⟩
        refine zs_fullEnv_has_parse_dimacs_body _ _ _ _
          ⟨ρ_m.base 0 + BitVec.ofNat 64 (o_ce - cnfBytes.length), cnfBytes, i0, h_m, ext, vs,
            Eq r_fin, ?_, hpm_sep, fun _ _ _ _ _ _ _ => trivial⟩
        refine
          { m6 := zs_m6Geom_reloc hvp_m.valid₂ hpre.m6.len
            bounds := ⟨zs_denseHdrBounds_reloc _ _ hpre.bounds.dense, hpre.bounds.mv_lt,
              hpre.bounds.mv_le_max, hpre.bounds.nc_lt, hpre.bounds.delayed_cap_lt,
              hpre.bounds.extend_cap_lt, hpre.bounds.extend_len_le, hpre.bounds.tmp_len_le⟩
            lens := zs_arrLensOk_reloc _ _ hpre.lens
            cend_eq := by
              rw [hce_m_eq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel hsub_off]
            cnf_fit := by
              have hf := hvp_m.valid₂.fits 0 (by decide)
              have hsz := hvp_m.sameSize 0 (by decide)
              rw [hvp_m.valid₂.add_ofNat_toNat (by decide) (by omega)]; omega
            i0_le := hpre.i0_le
            header_ok := hpre.header_ok
            cur_vars_eq := hpre.cur_vars_eq
            d_cur_eq := by
              change h₁.d.cur + ρ₁.delta ρ_m 0 = _
              rw [hpre.d_cur_eq, hptr_eq, BitVec.add_assoc (ρ₁.base 0),
                zs_bv64_shift_add, ← BitVec.add_assoc]
            cur_level_zero := hpre.cur_level_zero
            trail_end_zero := hpre.trail_end_zero
            propagated_zero := hpre.propagated_zero
            arena_len_zero := hpre.arena_len_zero
            oom_zero := hpre.oom_zero
            probing_zero := hpre.probing_zero
            inconsistent_zero := hpre.inconsistent_zero
            values_zero := hpre.values_zero
            wvec_zero := hpre.wvec_zero
            sparse := zs_parseSparseInv_reloc _ _ _ hpre.sparse })
  exact ⟨f, r1, m₁', m₂', hr1, hr2, hq1, hm'⟩

theorem zs_step_preprocess
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hsz1_eq : ρ₁.size 1 = 3456)
    (hadj : (ρ₁.base 1).toNat + ρ₁.size 1 = (ρ₁.base 2).toNat)
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂) {Q₁ : Post [i64]}
    (hΓ : fullEnv "kissat_preprocess" [i64] [i64] (ρ₁.base 1 + 2304#64, ()) m₁ Q₁
      (fun _ _ _ _ => False)) :
    let fn : Fn := ⟨"kissat_preprocess", [i64], [i64], Src.Search.kissat_preprocess_body⟩
    ∃ f r m₁' m₂',
      interpFn kissatModule f fn (ρ₁.base 1 + 2304#64, ()) m₁ = .ok (r, ()) m₁' ∧
      interpFn kissatModule f fn (ρ₂.base 1 + 2304#64, ()) m₂ = .ok (r, ()) m₂' ∧
      Q₁ (r, ()) m₁' ∧
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂' := by
  intro fn
  have hfn := zs_fnPreprocess_mem_lit
  have hsig_mem : zsKhdrScalSig 1 1 ∈ zsSigTableLookup kissatPhaseZSTbl "kissat_preprocess" := by
    decide
  have hlock := kissat_zsFnLockstepGood hfn hsig_mem
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hargs : ZSTupValRel kissatZSCfg ρ₁ ρ₂ [zsKHdr] [i64]
      (ρ₁.base 1 + 2304#64, ()) (ρ₂.base 1 + 2304#64, ()) :=
    ⟨⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩, trivial⟩
  have hshA : ∀ k ∈ (zsKhdrScalSig 1 1).argKinds, zsShOk k := by
    intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial
  have hcpA : ∀ k ∈ (zsKhdrScalSig 1 1).argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True := by
    intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial
  obtain ⟨f, ⟨r1, ⟨⟩⟩, m₁', ⟨r2, ⟨⟩⟩, m₂', hr1, hr2, hq1, ⟨⟨rfl, _⟩, _⟩, hm'⟩ :=
    zs_phase_step hfn hlock hshA hcpA (by decide) (by decide) hvp hΓ hargs hm
      (fun ρ_m hvp_m xs_m m_m ha_m hm_m => by
        rcases xs_m with ⟨hp_m, ⟨⟩⟩; rcases ha_m with ⟨hhp_m, _⟩
        obtain ⟨_, rfl⟩ := zs_kHdr_eq hhp_m
        have hsp := zs_fullEnv_extract (nm := "kissat_preprocess") (as := [i64]) (rs := [i64])
          (S := preprocessSpec) (zs_fullSpecs_mem_search (by simp [Spec.Search.dualSpecs])) hΓ
        rcases hsp with ⟨F0, h₁, ext, vs, R, hm6, hbnd, hlens, hsp_inv, hcl0, hm1_sep, _⟩
        have hp_sub : ρ₁.base 1 + 2304#64 - 2304#64 = ρ₁.base 1 := BitVec.add_sub_cancel _ _
        unfold SearchPrepMem at hm1_sep; rw [hp_sub] at hm1_sep
        obtain ⟨r_m, hm_m_sep⟩ :=
          zs_reloc_m6_arrSet_swp hvp_m hsz1_eq hadj hgap2 hm_m hm6.len
            (by
              unfold swpSchedBytes
              have := hbnd.dense.max_vars_lt; unfold dimacsBound at this; omega)
            hm1_sep
        have hp_sub_m : ρ_m.base 1 + 2304#64 - 2304#64 = ρ_m.base 1 := BitVec.add_sub_cancel _ _
        refine zs_fullEnv_has_preprocess _ _ _ _
          ⟨F0, zsRelocFullHdr h₁ (ρ₁.delta ρ_m 0) (ρ₁.delta ρ_m 2), ext, vs, Eq r_m,
            zs_m6Geom_reloc hvp_m.valid₂ hm6.len, zs_searchHdrBounds_reloc _ _ hbnd,
            zs_arrLensOk_reloc _ _ hlens, zs_searchSparseInv_reloc _ _ _ hsp_inv, hcl0,
            by unfold SearchPrepMem; rw [hp_sub_m]; exact hm_m_sep,
            fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩)
  exact ⟨f, r1, m₁', m₂', hr1, hr2, hq1, hm'⟩

theorem zs_step_search
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hsz1_eq : ρ₁.size 1 = 3456)
    (hadj : (ρ₁.base 1).toNat + ρ₁.size 1 = (ρ₁.base 2).toNat)
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂) {Q₁ : Post [i64]}
    (hΓ : fullEnv "kissat_search" [i64] [i64] (ρ₁.base 1 + 2304#64, ()) m₁ Q₁
      (fun _ _ _ _ => False)) :
    let fn : Fn := ⟨"kissat_search", [i64], [i64], Src.Search.kissat_search_body⟩
    ∃ f r m₁' m₂',
      interpFn kissatModule f fn (ρ₁.base 1 + 2304#64, ()) m₁ = .ok (r, ()) m₁' ∧
      interpFn kissatModule f fn (ρ₂.base 1 + 2304#64, ()) m₂ = .ok (r, ()) m₂' ∧
      Q₁ (r, ()) m₁' ∧
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂' := by
  intro fn
  have hfn := zs_fnSearch_mem_lit
  have hsig_mem : zsKhdrScalSig 1 1 ∈ zsSigTableLookup kissatPhaseZSTbl "kissat_search" := by decide
  have hlock := kissat_zsFnLockstepGood hfn hsig_mem
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hargs : ZSTupValRel kissatZSCfg ρ₁ ρ₂ [zsKHdr] [i64]
      (ρ₁.base 1 + 2304#64, ()) (ρ₂.base 1 + 2304#64, ()) :=
    ⟨⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩, trivial⟩
  have hshA : ∀ k ∈ (zsKhdrScalSig 1 1).argKinds, zsShOk k := by
    intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial
  have hcpA : ∀ k ∈ (zsKhdrScalSig 1 1).argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True := by
    intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial
  obtain ⟨f, ⟨r1, ⟨⟩⟩, m₁', ⟨r2, ⟨⟩⟩, m₂', hr1, hr2, hq1, ⟨⟨rfl, _⟩, _⟩, hm'⟩ :=
    zs_phase_step hfn hlock hshA hcpA (by decide) (by decide) hvp hΓ hargs hm
      (fun ρ_m hvp_m xs_m m_m ha_m hm_m => by
        rcases xs_m with ⟨hp_m, ⟨⟩⟩; rcases ha_m with ⟨hhp_m, _⟩
        obtain ⟨_, rfl⟩ := zs_kHdr_eq hhp_m
        have hsp := zs_fullEnv_extract (nm := "kissat_search") (as := [i64]) (rs := [i64])
          (S := searchSpec) (zs_fullSpecs_mem_search (by simp [Spec.Search.dualSpecs])) hΓ
        rcases hsp with ⟨F0, h₁, ext, vs, R, hm6, hbnd, hlens, hsp_inv, hcl0, hm1_sep, _⟩
        have hp_sub : ρ₁.base 1 + 2304#64 - 2304#64 = ρ₁.base 1 := BitVec.add_sub_cancel _ _
        unfold SearchMem at hm1_sep; rw [hp_sub] at hm1_sep
        obtain ⟨r_m, hm_m_sep⟩ :=
          zs_reloc_m6_arrSet_swp hvp_m hsz1_eq hadj hgap2 hm_m hm6.len
            (by
              unfold swpSchedBytes
              have := hbnd.dense.max_vars_lt; unfold dimacsBound at this; omega)
            hm1_sep
        have hp_sub_m : ρ_m.base 1 + 2304#64 - 2304#64 = ρ_m.base 1 := BitVec.add_sub_cancel _ _
        refine zs_fullEnv_has_search _ _ _ _
          ⟨F0, zsRelocFullHdr h₁ (ρ₁.delta ρ_m 0) (ρ₁.delta ρ_m 2), ext, vs, Eq r_m,
            zs_m6Geom_reloc hvp_m.valid₂ hm6.len, zs_searchHdrBounds_reloc _ _ hbnd,
            zs_arrLensOk_reloc _ _ hlens, zs_searchSparseInv_reloc _ _ _ hsp_inv, hcl0,
            by unfold SearchMem; rw [hp_sub_m]; exact hm_m_sep,
            fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩)
  exact ⟨f, r1, m₁', m₂', hr1, hr2, hq1, hm'⟩

theorem zs_step_extend
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂) {Q₁ : Post []}
    (hΓ : fullEnv "kissat_extend" [i64] [] (ρ₁.base 1 + 2304#64, ()) m₁ Q₁
      (fun _ _ _ _ => False)) :
    let fn : Fn := ⟨"kissat_extend", [i64], [], Src.Extend.kissat_extend_body⟩
    ∃ f m₁' m₂',
      interpFn kissatModule f fn (ρ₁.base 1 + 2304#64, ()) m₁ = .ok () m₁' ∧
      interpFn kissatModule f fn (ρ₂.base 1 + 2304#64, ()) m₂ = .ok () m₂' ∧
      Q₁ () m₁' ∧
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂' := by
  intro fn
  have hfn := zs_fnExtend_mem_lit
  have hsig_mem : zsKhdrScalSig 1 0 ∈ zsSigTableLookup kissatPhaseZSTbl "kissat_extend" := by decide
  have hlock := kissat_zsFnLockstepGood hfn hsig_mem
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hargs : ZSTupValRel kissatZSCfg ρ₁ ρ₂ [zsKHdr] [i64]
      (ρ₁.base 1 + 2304#64, ()) (ρ₂.base 1 + 2304#64, ()) :=
    ⟨⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩, trivial⟩
  have hshA : ∀ k ∈ (zsKhdrScalSig 1 0).argKinds, zsShOk k := by
    intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial
  have hcpA : ∀ k ∈ (zsKhdrScalSig 1 0).argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True := by
    intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial
  obtain ⟨f, ⟨⟩, m₁', ⟨⟩, m₂', hr1, hr2, hq1, _, hm'⟩ :=
    zs_phase_step hfn hlock hshA hcpA (by decide) (by decide) hvp hΓ hargs hm
      (fun ρ_m hvp_m xs_m m_m ha_m hm_m => by
        rcases xs_m with ⟨hp_m, ⟨⟩⟩; rcases ha_m with ⟨hhp_m, _⟩
        obtain ⟨_, rfl⟩ := zs_kHdr_eq hhp_m
        have hsp := zs_fullEnv_extract (nm := "kissat_extend") (as := [i64]) (rs := [])
          (S := extendSpec) (zs_fullSpecs_mem_extend (by simp [Spec.Extend.specs])) hΓ
        rcases hsp with ⟨h₁, vals, fl, ext, R, hok, hm1_sep, _⟩
        let vs : ArrVals := { ArrVals.empty with values := vals, flags := fl, extend_stk := ext }
        have hm1_arr : (Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆
            ArrSet h₁ [.values, .flags, .extend_stk] vs ⋆ R) m₁ := by
          simp only [ArrSet, ArrSet.sepL, arrAtom, List.map_cons, List.map_nil, vs, sep_emp,
            sep_assoc]
          simpa only [sep_assoc] using hm1_sep
        obtain ⟨r_m, hm_m_arr⟩ := zs_reloc_hdr_arrSet hvp_m hgap2 hm_m hm1_arr
        let h_m := zsRelocFullHdr h₁ (ρ₁.delta ρ_m 0) (ρ₁.delta ρ_m 2)
        have hm_m_sep : (Eq (h_m.At (ρ_m.base 1 + 2304#64)) ⋆ array (t := i8) h_m.values vals ⋆
            array (t := i32) h_m.flags fl ⋆ array (t := i32) h_m.extend_stk ext ⋆ Eq r_m) m_m := by
          simp only [ArrSet, ArrSet.sepL, arrAtom, List.map_cons, List.map_nil, vs, sep_emp,
            sep_assoc] at hm_m_arr
          simpa only [sep_assoc] using hm_m_arr
        exact zs_fullEnv_has_extend _ _ _ _
          ⟨h_m, vals, fl, ext, Eq r_m, zs_extendStackOk_reloc _ _ hok, hm_m_sep,
            fun _ _ _ _ => trivial⟩)
  exact ⟨f, m₁', m₂', hr1, hr2, hq1, hm'⟩

private theorem zs_dimacs_reloc_subMem {ρ₁ ρ_m : Placement} (hvp_m : ZSValidPair kissatZSCfg ρ₁ ρ_m)
    {m₁ m_m : Mem 64} (hm_m : ZSMemRel kissatZSCfg ρ₁ ρ_m m₁ m_m) {d₁ : KissatDimacs}
    (hsub_d1 : ZSSubMem (d₁.At (ρ₁.base 1 + 2304#64)) m₁) :
    ZSSubMem ((⟨d₁.mv, d₁.nc, d₁.cur + ρ₁.delta ρ_m 0, d₁.val⟩ : KissatDimacs).At
      (ρ_m.base 1 + 2304#64)) m_m := by
  let d_m : KissatDimacs := ⟨d₁.mv, d₁.nc, d₁.cur + ρ₁.delta ρ_m 0, d₁.val⟩
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp_m.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hlen_d : ∀ d : KissatDimacs, d.toBytes.length = 32 := fun d => by
    simp [KissatDimacs.toBytes, Int.toBytes_length]
  have hwl4 : ∀ ws : List (BitVec 64), (zsWordsToBytes ws).length = 8 * ws.length := fun ws => by
    induction ws with
    | nil => rfl
    | cons _ _ ih => simp only [zsWordsToBytes, List.flatMap_cons, List.length_append,
        Int.toBytes_length, List.length_cons] at ih ⊢; omega
  have hge_w : ∀ (ws : List (BitVec 64)) (idx : Nat) (hidx : idx < 8 * ws.length),
      (zsWordsToBytes ws)[idx]'(by rw [hwl4]; exact hidx) =
        (Int.toBytes 8 (ws[idx / 8]'(by omega)).toInt)[idx % 8]'(by
          rw [Int.toBytes_length]; omega) := by
    intro ws; induction ws with
    | nil => intro idx hidx; simp at hidx
    | cons w ws ih =>
      intro idx hidx; simp only [zsWordsToBytes, List.flatMap_cons]
      by_cases hlt : idx < 8
      · rw [List.getElem_append_left (by rw [Int.toBytes_length]; exact hlt)]
        simp only [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, List.getElem_cons_zero]
      · rw [List.getElem_append_right (by rw [Int.toBytes_length]; omega)]
        simp only [Int.toBytes_length]
        have hrec := ih (idx - 8) (by simp only [List.length_cons] at hidx; omega)
        have hd1 : idx / 8 = (idx - 8) / 8 + 1 := by omega
        have hm1 : (idx - 8) % 8 = idx % 8 := by omega
        simp only [hd1, hm1, List.getElem_cons_succ] at hrec ⊢; exact hrec
  have hdt_eq : ∀ d : KissatDimacs, d.toBytes = zsWordsToBytes [d.mv, d.nc, d.cur, d.val] :=
      fun d => by
    simp [KissatDimacs.toBytes, zsWordsToBytes, List.append_assoc]
  have hd_byte : ∀ (d : KissatDimacs) (i : Nat) (hi : i < 32),
      d.toBytes[i]'(by rw [hlen_d]; exact hi) =
        (Int.toBytes 8 ([d.mv, d.nc, d.cur, d.val][i / 8]'(by simp; omega)).toInt)[i % 8]'(by
          rw [Int.toBytes_length]; omega) := by
    intro d i hi
    have h1 : d.toBytes[i]'(by rw [hlen_d]; exact hi) =
        (zsWordsToBytes [d.mv, d.nc, d.cur, d.val])[i]'(by rw [hwl4]; simp; omega) := by
      simp only [hdt_eq]
    rw [h1, hge_w [d.mv, d.nc, d.cur, d.val] i (by simp; omega)]
  have hcur1 : loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * 290)) = some d₁.cur := by
    have hbs : m₁.loadBytes (ρ₁.base 1 + BitVec.ofNat 64 (8 * 290)) 8 =
        some (Int.toBytes 8 d₁.cur.toInt) := by
      rw [zs_loadBytes_eq_some_iff]; refine ⟨Int.toBytes_length _ _, fun i hi => ?_⟩
      have ha : ρ₁.base 1 + BitVec.ofNat 64 (8 * 290) + BitVec.ofNat 64 i =
          ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (16 + i) := by
        rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      have hga : (d₁.toBytes.At (ρ₁.base 1 + 2304#64))[ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (16 +
          i)]? =
          some (d₁.toBytes[16 + i]'(by rw [hlen_d]; omega)) := by
        rw [← ExtHashMap.get?_eq_getElem?,
          get?_At_idx d₁.toBytes _ (16 + i) (by omega) (by rw [hlen_d]; decide),
          List.getElem?_eq_getElem (by rw [hlen_d]; omega)]
      rw [ha, ExtHashMap.get?_eq_getElem?, hsub_d1 _ _ hga,
        List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hi), hd_byte d₁ (16 +
          i) (by omega)]
      simp only [show (16 + i) / 8 = 2 by omega, show (16 + i) % 8 = i by omega,
        List.getElem_cons_succ, List.getElem_cons_zero]
    rw [zs_loadVal_i64_of_loadBytes hbs, BitVec.ofInt_ofBytes_toBytes 64 8 rfl _]
  have hm_map : ∀ i < 32, (m_m.get? (ρ_m.base 1 + BitVec.ofNat 64 (2304 + i))).isSome = true := by
    intro i hi
    rw [← hm_m.mappedEq 1 (by decide) (2304 + i) (by omega)]
    have hga : (d₁.toBytes.At (ρ₁.base 1 + 2304#64))[ρ₁.base 1 + BitVec.ofNat 64 (2304 + i)]? =
        some (d₁.toBytes[i]'(by rw [hlen_d]; exact hi)) := by
      rw [show ρ₁.base 1 + BitVec.ofNat 64 (2304 + i) =
        ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 i from by
        rw [show (2304#64 : BitVec 64) =
          BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]]
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx d₁.toBytes _ i (by omega)
        (by rw [hlen_d]; decide), List.getElem?_eq_getElem (by rw [hlen_d]; exact hi)]
    rw [ExtHashMap.get?_eq_getElem?, hsub_d1 _ _ hga]; rfl
  have hcur2_ex : ∃ v2, loadVal m_m i64 (ρ_m.base 1 + BitVec.ofNat 64 (8 * 290)) = some v2 := by
    have hbs_is : (m_m.loadBytes (ρ_m.base 1 + BitVec.ofNat 64 (8 * 290)) 8).isSome = true := by
      rw [zs_loadBytes_isSome_iff]; intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * 290 + i = 2304 + (16 + i) by omega]
      exact hm_map (16 + i) (by omega)
    obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.mp hbs_is
    exact ⟨BitVec.ofInt 64 (Int.ofBytes bs2), zs_loadVal_i64_of_loadBytes hbs2⟩
  obtain ⟨v2, hv2⟩ := hcur2_ex
  have hsk290 : fullM6HdrDesc.slotKind 290 = .ptr 0 true := by decide
  have hptr_cur := hm_m.ptrSlots 1 (by decide) fullM6HdrDesc rfl 290 (by rw [hsk290]; decide)
    d₁.cur v2 hcur1 hv2
  rw [hsk290] at hptr_cur
  rcases hptr_cur with ⟨_, oc_d, _, _, hd1_cur, hv2_cur⟩
  have hv2_eq : v2 = d₁.cur + ρ₁.delta ρ_m 0 := by rw [hv2_cur, hd1_cur, zs_bv64_shift_add]
  subst hv2_eq
  intro p b hpb
  have hpm : p ∈ d_m.toBytes.At (ρ_m.base 1 + 2304#64) :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hpm
  rw [hlen_d] at hi
  rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx d_m.toBytes _ i (by omega)
    (by rw [hlen_d]; decide), List.getElem?_eq_getElem (by rw [hlen_d]; exact hi)] at hpb
  cases hpb
  have ha_m : ρ_m.base 1 + 2304#64 + BitVec.ofNat 64 i = ρ_m.base 1 + BitVec.ofNat 64 (2304 + i) :=
      by
    rw [show (2304#64 : BitVec 64) =
      BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha_1 : ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 i = ρ₁.base 1 + BitVec.ofNat 64 (2304 + i) := by
    rw [show (2304#64 : BitVec 64) =
      BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases h16 : 16 ≤ i ∧ i < 24
  · unfold loadVal at hv2; rw [mem_loadInt_def, show i64.bytes = 8 from rfl] at hv2
    cases hbs2 : m_m.loadBytes (ρ_m.base 1 + BitVec.ofNat 64 (8 * 290)) 8 with
    | none => rw [hbs2] at hv2; cases hv2
    | some bs2 =>
      rw [hbs2] at hv2
      simp only [Option.map_some, Option.bind_some, ofBits, Option.some.injEq] at hv2
      have hlen2 : bs2.length = 8 := (zs_loadBytes_eq_some_iff.mp hbs2).1
      have hbs2_eq : Int.toBytes 8 (d₁.cur + ρ₁.delta ρ_m 0).toInt = bs2 := by
        rw [← hv2, ← Int.toBytes_emod]
        have htake : (BitVec.ofInt 64 (Int.ofBytes bs2)).toInt.take (8 * 8) =
            (Int.ofBytes bs2).take (8 * 8) := by
          simp only [Int.take, BitVec.toInt_eq_msb_cond]
          have hpos : (0 : Int) < 2 ^ (8 * 8) := by decide
          have hx : ((BitVec.ofInt 64 (Int.ofBytes bs2)).toNat : Int) =
              (Int.ofBytes bs2) % (2 ^ (8 * 8) : Int) := by
            rw [BitVec.toNat_ofInt]
            exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
          rw [hx]
          cases (BitVec.ofInt 64 (Int.ofBytes bs2)).msb
          · simp
          · simp only [↓reduceIte]
            rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ (8 * 8) by decide,
              Int.sub_emod_right, Int.emod_emod]
        rw [htake, Int.toBytes_emod, ← hlen2, Int.toBytes_ofBytes_all]
      have hg := (zs_loadBytes_eq_some_iff.mp hbs2).2 (i - 16) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * 290 + (i - 16) = 2304 + i by omega,
        ← ha_m, ExtHashMap.get?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hg
      rw [hg]; apply congrArg some
      rw [hd_byte d_m i hi]
      simp only [d_m, show i / 8 = 2 by omega, show i % 8 = i - 16 by omega,
        List.getElem_cons_succ, List.getElem_cons_zero, hbs2_eq]
  · have hsc : kissatZSCfg.isScalarByte 1 (2304 + i) = true := by
      change fullM6HdrDesc.isScalarByte (2304 + i) = true
      unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
      have hlt : 2304 + i < fullM6HdrDesc.size := by change 2304 + i < 3456; omega
      simp only [hlt, ↓reduceIte]
      have hq : (2304 + i) / 8 = 288 ∨ (2304 + i) / 8 = 289 ∨ (2304 + i) / 8 = 291 := by omega
      rcases hq with hq | hq | hq <;> (rw [hq]; decide)
    have heq_b : d_m.toBytes[i]'(by rw [hlen_d]; exact hi) =
        d₁.toBytes[i]'(by rw [hlen_d]; exact hi) := by
      rw [hd_byte d_m i hi, hd_byte d₁ i hi]
      have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 3 := by omega
      rcases hq with hq | hq | hq <;> simp only [hq, d_m, List.getElem_cons_zero,
        List.getElem_cons_succ]
    have hga1 : (d₁.toBytes.At (ρ₁.base 1 + 2304#64))[ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 i]? =
        some (d₁.toBytes[i]'(by rw [hlen_d]; exact hi)) := by
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx d₁.toBytes _ i (by omega)
        (by rw [hlen_d]; decide), List.getElem?_eq_getElem (by rw [hlen_d]; exact hi)]
    have hm1_b := hsub_d1 _ _ hga1
    rw [ha_m, ← ExtHashMap.get?_eq_getElem?, ← hm_m.scalarBytes 1 (by decide) (2304 +
      i) (by omega) hsc,
      ← ha_1, ExtHashMap.get?_eq_getElem?, hm1_b, heq_b]

theorem zs_step_check_model
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hgap0_f : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 0 + BitVec.ofNat 64 (ρ₁.size 0)))
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {c₁ e₁ v₁ c₂ e₂ v₂ mv : BitVec 64} {Q₁ : Post [i64]}
    (hc : ZSValRel kissatZSCfg ρ₁ ρ₂ zsKInPtr i64 c₁ c₂)
    (he : ZSValRel kissatZSCfg ρ₁ ρ₂ zsKInPtr i64 e₁ e₂)
    (hv : ZSValRel kissatZSCfg ρ₁ ρ₂ (.ptr 2 (.bnd 0)) i64 v₁ v₂)
    (hΓ : fullEnv "kissat_check_model" [i64, i64, i64, i64, i64] [i64]
      (c₁, e₁, ρ₁.base 1 + 2304#64, v₁, mv, ()) m₁ Q₁ (fun _ _ _ _ => False)) :
    ∃ f r m₁' m₂',
      interpFn kissatModule f fnCheckModelLit (c₁, e₁, ρ₁.base 1 + 2304#64, v₁, mv, ()) m₁ =
        .ok (r, ()) m₁' ∧
      interpFn kissatModule f fnCheckModelLit (c₂, e₂, ρ₂.base 1 + 2304#64, v₂, mv, ()) m₂ =
        .ok (r, ()) m₂' ∧
      Q₁ (r, ()) m₁' ∧
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂' := by
  have hfn := zs_fnCheckModel_mem_lit
  have hlock := zs_fnCheckModel_bnd_lockstep
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hargs : ZSTupValRel kissatZSCfg ρ₁ ρ₂ zsCheckModelBndSig.argKinds [i64, i64, i64, i64, i64]
      (c₁, e₁, ρ₁.base 1 + 2304#64, v₁, mv, ()) (c₂, e₂, ρ₂.base 1 + 2304#64, v₂, mv, ()) :=
    ⟨hc, he, ⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩,
     hv, ⟨rfl, trivial⟩, trivial⟩
  have hshA : ∀ k ∈ zsCheckModelBndSig.argKinds, zsShOk k := by
    intro k hk; simp [zsCheckModelBndSig, zsKmkSig, zsKInPtr, zsKHdr, zsKScal] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> trivial
  have hcpA : ∀ k ∈ zsCheckModelBndSig.argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True := by
    intro k hk; simp [zsCheckModelBndSig, zsKmkSig, zsKInPtr, zsKHdr, zsKScal] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> trivial
  obtain ⟨f, ⟨r1, ⟨⟩⟩, m₁', ⟨r2, ⟨⟩⟩, m₂', hr1, hr2, hq1, ⟨⟨rfl, _⟩, _⟩, hm'⟩ :=
    zs_phase_step hfn hlock hshA hcpA (by decide) (by decide) hvp hΓ hargs hm
      (fun ρ_m hvp_m xs_m m_m ha_m hm_m => by
        rcases xs_m with ⟨c_m, e_m, hp_m, v_m, mv_m, ⟨⟩⟩
        rcases ha_m with ⟨hc_m, he_m, hhp_m, hv_m, ⟨rfl, _⟩, _⟩
        obtain ⟨_, rfl⟩ := zs_kHdr_eq hhp_m
        rcases hc_m with ⟨_, oc, _, hoc, hc1_eq, hcm_eq⟩
        rcases he_m with ⟨_, oe, _, hoe, he1_eq, hem_eq⟩
        rcases hv_m with ⟨_, ov, _, hov, hv1_eq, hvm_eq⟩
        have hsp := zs_fullEnv_extract (nm := "kissat_check_model")
          (as := [i64, i64, i64, i64, i64]) (rs := [i64]) (S := kissatCheckModelSpec)
          (zs_fullSpecs_mem_dimacs (by simp [Spec.Dimacs.specs])) hΓ
        rcases hsp with ⟨d₁, cnfBytes, valsBytes, R, hce_eq, hfit0, h2mv, hvlen, hm1_sep, _⟩
        rcases sep_iff.mp hm1_sep with ⟨m_3, m_R, hu_all, hdj_all, hm_3, _⟩
        rcases sep_iff.mp hm_3 with ⟨m_cd, m_v, hu_3, hdj_3, hm_cd, hm_v⟩
        rcases sep_iff.mp hm_cd with ⟨m_c, m_d, hu_cd, hdj_cd, hm_c, hm_d⟩
        dsimp only [bytes] at hm_c hm_v; subst hm_c; subst hm_d; subst hm_v
        have hsub_3 : ZSSubMem m_3 m₁ := hu_all ▸ zs_subMem_union_l hdj_all
        have hsub_cd : ZSSubMem m_cd m₁ := zs_subMem_trans (hu_3 ▸ zs_subMem_union_l hdj_3) hsub_3
        have hsub_in1 : ZSSubMem (cnfBytes.At c₁) m₁ :=
          zs_subMem_trans (hu_cd ▸ zs_subMem_union_l hdj_cd) hsub_cd
        have hsub_d1 : ZSSubMem (d₁.At (ρ₁.base 1 + 2304#64)) m₁ :=
          zs_subMem_trans (hu_cd ▸ zs_subMem_union_r hdj_cd) hsub_cd
        have hsub_v1 : ZSSubMem (valsBytes.At v₁) m₁ :=
          zs_subMem_trans (hu_3 ▸ zs_subMem_union_r hdj_3) hsub_3
        obtain ⟨hle0, _, hsub_in_m⟩ :=
          zs_reloc_bytes_R0 hvp_m hgap0_f hm_m hc1_eq hoc hfit0 hsub_in1
        obtain ⟨hlev, _, hsub_v_m⟩ :=
          zs_reloc_bytes_R2 hvp_m hgap2 hm_m hv1_eq hov hvlen hsub_v1
        let d_m : KissatDimacs := ⟨d₁.mv, d₁.nc, d₁.cur + ρ₁.delta ρ_m 0, d₁.val⟩
        have hsub_d_m : ZSSubMem (d_m.At (ρ_m.base 1 + 2304#64)) m_m :=
          zs_dimacs_reloc_subMem hvp_m hm_m hsub_d1
        have hdj_01 : (cnfBytes.At c_m).inter (d_m.At (ρ_m.base 1 + 2304#64)) = ∅ := by
          rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
          rw [inter_eq, mem_inter_iff] at hp
          obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp hp.1
          have hp_d : p ∈ d_m.toBytes.At (ρ_m.base 1 + 2304#64) := hp.2
          obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp hp_d
          have hld : d_m.toBytes.length = 32 := by simp [KissatDimacs.toBytes, Int.toBytes_length]
          have hsz1_m : 3456 ≤ ρ_m.size 1 := hvp_m.valid₂.structSize 1 (by decide) fullM6HdrDesc rfl
          exact hvp_m.valid₂.disjoint 0 (by decide) 1 (by decide) (by decide) p
            ⟨oc + i, by rw [← hvp_m.sameSize 0 (by decide)]; omega,
             by rw [hi_eq, hcm_eq, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
            ⟨2304 + j, by omega, by
              rw [hj_eq, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]⟩
        have hdj_01_2 : ((cnfBytes.At c_m).union (d_m.At (ρ_m.base 1 + 2304#64))).inter
            (valsBytes.At v_m) = ∅ := by
          rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
          rw [inter_eq, mem_inter_iff] at hp
          obtain ⟨k, hk, hk_eq⟩ := (mem_At_iff _ _ _).mp hp.2
          have hin2 : inRegion ρ_m 2 p :=
            ⟨ov + k, by rw [← hvp_m.sameSize 2 (by decide)]; omega,
             by rw [hk_eq, hvm_eq, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
          have h1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
          rw [union_eq, getElem?_union] at h1
          cases hd : (d_m.At (ρ_m.base 1 + 2304#64))[p]? with
          | some _ =>
            have hp_d : p ∈ d_m.toBytes.At (ρ_m.base 1 + 2304#64) :=
              Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hd]; rfl)
            obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp hp_d
            have hld : d_m.toBytes.length = 32 := by simp [KissatDimacs.toBytes, Int.toBytes_length]
            have hsz1_m : 3456 ≤ ρ_m.size 1 :=
                hvp_m.valid₂.structSize 1 (by decide) fullM6HdrDesc rfl
            exact hvp_m.valid₂.disjoint 1 (by decide) 2 (by decide) (by decide) p
              ⟨2304 + j, by omega, by
                rw [hj_eq, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
                  BitVec.add_assoc, ← BitVec.ofNat_add]⟩ hin2
          | none =>
            rw [hd, Option.none_or] at h1
            obtain ⟨i, hi, hi_eq⟩ :=
                (mem_At_iff _ _ _).mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr h1)
            exact hvp_m.valid₂.disjoint 0 (by decide) 2 (by decide) (by decide) p
              ⟨oc + i, by rw [← hvp_m.sameSize 0 (by decide)]; omega,
               by rw [hi_eq, hcm_eq, BitVec.add_assoc, ← BitVec.ofNat_add]⟩ hin2
        obtain ⟨r_fin, hr_fin⟩ := zs_subMem_exists_frame
          (zs_subMem_union (zs_subMem_union (hcm_eq ▸ hsub_in_m) hsub_d_m) (hvm_eq ▸ hsub_v_m))
        have hcm_sep : (bytes c_m cnfBytes ⋆ Eq (d_m.At (ρ_m.base 1 + 2304#64)) ⋆
            bytes v_m valsBytes ⋆ Eq r_fin) m_m := by
          rcases sep_iff.mp hr_fin with ⟨_, _, hu_f, hdj_f, rfl, rfl⟩
          exact sep_iff.mpr ⟨_, r_fin, hu_f, hdj_f,
            sep_iff.mpr ⟨_, _, rfl, hdj_01_2, sep_iff.mpr ⟨_, _, rfl, hdj_01, rfl, rfl⟩, rfl⟩, rfl⟩
        have hce_m_eq : e_m = c_m + BitVec.ofNat 64 cnfBytes.length := by
          have hoe_eq : oe = oc + cnfBytes.length := by
            have h1 := hce_eq.symm.trans he1_eq
            rw [hc1_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
            exact (hvp.valid₁.add_ofNat_inj (by decide) (by omega) hoe h1).symm
          rw [hem_eq, hcm_eq, hoe_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hfit0_m : c_m.toNat + cnfBytes.length < 2 ^ 64 := by
          have hf := hvp_m.valid₂.fits 0 (by decide); have hsz := hvp_m.sameSize 0 (by decide)
          rw [hcm_eq, hvp_m.valid₂.add_ofNat_toNat (by decide) (by omega)]; omega
        exact zs_fullEnv_has_check_model _ _ _ _
          ⟨d_m, cnfBytes, valsBytes, Eq r_fin, hce_m_eq, hfit0_m, h2mv, hvlen, hcm_sep,
            fun _ _ _ _ _ => trivial⟩)
  exact ⟨f, r1, m₁', m₂', hr1, hr2, hq1, hm'⟩

/-! ## 3. Header Scalar Load/Store & `values` Pointer Load Helpers -/

theorem zs_hdr_load_scal_eq {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {off : Nat} (hspan : zsCheckScalarSpan fullM6HdrDesc (2304 + off) (2304 + off) 8 = true)
    {v : BitVec 64} (hl1 : loadVal m₁ i64 (ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 off) = some v) :
    loadVal m₂ i64 (ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 off) = some v := by
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  obtain ⟨_, _, hhi_sz, hsc_all⟩ := zsCheckScalarSpan_sound hspan
  have hle : 2304 + off + 8 ≤ 3456 := hhi_sz
  have ha1 : ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 off = ρ₁.base 1 + BitVec.ofNat 64 (2304 + off) :=
      by
    rw [show (2304#64 : BitVec 64) =
      BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 off = ρ₂.base 1 + BitVec.ofNat 64 (2304 + off) :=
      by
    rw [show (2304#64 : BitVec 64) =
      BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1] at hl1; rw [ha2]
  have hcongr : loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (2304 + off)) =
      loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (2304 + off)) := by
    apply zs_loadVal_congr; intro i hi
    rw [show i64.bytes = 8 from rfl] at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm.scalarBytes 1 (by decide) (2304 + off + i) (by omega)
      (hsc_all (2304 + off + i) (by omega) (by omega)).2
  rw [← hcongr]; exact hl1

theorem zs_hdr_store_scal_rel {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {off : Nat} (hspan : zsCheckScalarSpan fullM6HdrDesc (2304 + off) (2304 + off) 8 = true)
    (v : BitVec 64)
    (hs1 : storeOk m₁ i64 (ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 off)) :
    storeOk m₂ i64 (ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 off) ∧
    ZSMemRel kissatZSCfg ρ₁ ρ₂
      (storeMem m₁ i64 (ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 off) v)
      (storeMem m₂ i64 (ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 off) v) := by
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  obtain ⟨_, _, hhi_sz, _⟩ := zsCheckScalarSpan_sound hspan
  have hle : 2304 + off + 8 ≤ 3456 := hhi_sz
  have ha1 : ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 off = ρ₁.base 1 + BitVec.ofNat 64 (2304 + off) :=
      by
    rw [show (2304#64 : BitVec 64) =
      BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 off = ρ₂.base 1 + BitVec.ofNat 64 (2304 + off) :=
      by
    rw [show (2304#64 : BitVec 64) =
      BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1] at hs1 ⊢; rw [ha2]
  have hchk : zsCheckStoreAddrHdr kissatZSCfg i64 zsKScal
      (.hdr 1 (2304 + off) (2304 + off) 0) = true := by
    unfold zsCheckStoreAddrHdr
    have hlt : (1 : RegionId) < kissatZSCfg.numRegions := by decide
    have hst : kissatZSCfg.struct? 1 = some fullM6HdrDesc := rfl
    simp only [hlt, hst, show i64.bytes = 8 from rfl, hspan, ↓reduceIte, ZSRKind.isScal]
    simp only [zsCheckFieldRangesOnStore, fullM6HdrDesc, List.all_nil, Bool.and_true]
  have ha_rel : ZSValRel kissatZSCfg ρ₁ ρ₂ (.hdr 1 (2304 + off) (2304 + off) 0) i64
      (ρ₁.base 1 + BitVec.ofNat 64 (2304 + off)) (ρ₂.base 1 + BitVec.ofNat 64 (2304 + off)) :=
    ⟨by decide, 2304 + off, Nat.le_refl _, Nat.le_refl _,
      by rw [Nat.sub_self]; exact Nat.dvd_zero 0, by omega, rfl, rfl⟩
  obtain ⟨i1, hi1⟩ := hs1
  obtain ⟨i2, hi2⟩ := zs_loadInt_hdr_isSome hvp hm hchk ha_rel hi1
  exact ⟨⟨i2, hi2⟩, zs_store_reloc_hdr_sound hvp hm hchk ⟨rfl, trivial⟩ ha_rel hi1 hi2⟩

theorem zs_hdr_load_values_ptr {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {v₁ : BitVec 64} (hl1 : loadVal m₁ i64 (ρ₁.base 1 + 2304#64 + 64#64) = some v₁) :
    ∃ v₂, loadVal m₂ i64 (ρ₂.base 1 + 2304#64 + 64#64) = some v₂ ∧
      ZSValRel kissatZSCfg ρ₁ ρ₂ (.ptr 2 (.bnd 0)) i64 v₁ v₂ := by
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have ha1 : ρ₁.base 1 + 2304#64 + 64#64 = ρ₁.base 1 + BitVec.ofNat 64 (8 * 296) := by
    rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
      show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : ρ₂.base 1 + 2304#64 + 64#64 = ρ₂.base 1 + BitVec.ofNat 64 (8 * 296) := by
    rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
      show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1] at hl1; rw [ha2]
  have hchk : zsCheckLoadAddrHdr kissatZSCfg i64 (.hdr 1 2368 2368 0) = some (.ptr 2 (.bnd 0)) := by
    t_kernel_rfl
  have ha_rel : ZSValRel kissatZSCfg ρ₁ ρ₂ (.hdr 1 2368 2368 0) i64
      (ρ₁.base 1 + BitVec.ofNat 64 (8 * 296)) (ρ₂.base 1 + BitVec.ofNat 64 (8 * 296)) :=
    ⟨by decide, 2368, Nat.le_refl _, Nat.le_refl _,
      by rw [Nat.sub_self]; exact Nat.dvd_zero 0, by omega, rfl, rfl⟩
  obtain ⟨v₂, hl2⟩ := zs_loadVal_hdr_isSome hvp hm hchk ha_rel hl1
  exact ⟨v₂, hl2, zs_load_reloc_hdr_sound hvp hm hchk ha_rel hl1 hl2⟩

end

#assert_std3 fnCheckModelLit
#assert_std3 zs_fnCheckModel_mem_lit
#assert_std3 zs_fullSpecs_mem_parse
#assert_std3 zs_fullSpecs_mem_extend
#assert_std3 zs_fullSpecs_mem_search
#assert_std3 zs_fnParseDimacsBody_mem_lit
#assert_std3 zs_fnPreprocess_mem_lit
#assert_std3 zs_fnSearch_mem_lit
#assert_std3 zs_fnExtend_mem_lit
#assert_std3 zs_fnSolveBytesSeeded_mem_lit
#assert_std3 zs_fnSolveBytes_mem_lit
#assert_std3 zs_step_parse_dimacs_body
#assert_std3 zs_step_preprocess
#assert_std3 zs_step_search
#assert_std3 zs_step_extend
#assert_std3 zs_step_check_model
#assert_std3 zs_hdr_load_scal_eq
#assert_std3 zs_hdr_store_scal_rel
#assert_std3 zs_hdr_load_values_ptr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatPhases
