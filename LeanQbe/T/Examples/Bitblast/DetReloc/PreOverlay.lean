/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.DetReloc.Exec
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation
import Kraken.Mem

/-!
# Bitblast Pre-Overlay Determinism & `bv_solve_bytes` Relocation (`Bitblast.DetReloc.PreOverlay`)

Combines `bv_init_workspace_carve_reloc`, `bv_eval_program_reloc`, `bv_coi_mark_reloc`, and
`bv_dimacs_write_reloc` with an abstract Kissat overlay hypothesis `BvKissatOverlayHyp` into:
- `bv_solve_bytes_reloc_of_overlay`: end-to-end relocation theorem for `bv_solve_bytes` across
  disjoint valid buffer pairs `(progPtr₁, workPtr₁)` and `(progPtr₂, workPtr₂)` in any supermodule
  `M` extending `bbCoreModule` with `bvSolveBytesFn`.
- `bv_solve_bytes_detOutcome_of_overlay`: `detOutcome` packaging for downstream `Bitblast.Det`.
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Sat Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

private theorem bv64_delta2_eq_delta1 {ρ₁ ρ₂ : Placement}
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2) :
    ρ₁.delta ρ₂ 2 = ρ₁.delta ρ₂ 1 := by
  rw [Placement.delta, Placement.delta, ← hwb1, ← hwb2, BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.add_comm (-(ρ₁.base 1)) (-128#64), BitVec.add_assoc (ρ₂.base 1) 128#64 _,
    ← BitVec.add_assoc 128#64 (-128#64), BitVec.add_right_neg, BitVec.zero_add]

private theorem loadWord64LE_append_left (xs ys : List UInt8) {off : Nat}
    (h : off + 8 ≤ xs.length) :
    loadWord64LE (xs ++ ys) off = loadWord64LE xs off := by
  unfold loadWord64LE
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem bvBlastMemAt_to_region_parts {ρ : Placement} (hV : ValidPlacement bvPreMarkCfg ρ)
    (hsz1 : ρ.size 1 = 128) {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {progBytes : List UInt8} {m : Mem 64}
    (hp_len : progBytes.length ≤ ρ.size 0)
    (hc_wb : cfg.work_base = ρ.base 1) (hc_av : cfg.avail = 128 + ρ.size 2)
    (hwb2 : ρ.base 1 + 128#64 = ρ.base 2) (hok : BVWorkspaceOkGen false cfg hdr ab so aw ht lp)
    (hm : (bytes (ρ.base 0) progBytes ⋆ bvBlastMemAt (ρ.base 1) cfg hdr ab so aw ht lp) m) :
    (bvHdrMem (ρ.base 1) hdr ⋆ (Eq (regionPart ρ 0 m) ⋆ Eq (regionPart ρ 2 m))) m := by
  have hN : bvPreMarkCfg.numRegions = 3 := rfl
  have hfit0 := hV.fits 0 (by rw [hN]; decide)
  have hfit2 := hV.fits 2 (by rw [hN]; decide)
  obtain ⟨m_p, m_b, hu, hd, hm_p, hm_b⟩ := sep_iff.mp hm
  obtain ⟨dataBs, hlen, hm_d⟩ := bvBlastMemAt_to_region_bytes hok hm_b
  have hm_3 : (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr ⋆
      bytes (ρ.base 2) dataBs) m := by
    rw [hc_wb, show (ρ.base 1 + 128 : BitVec 64) = ρ.base 2 from hwb2] at hm_d
    have h_f : (bytes (ρ.base 0) progBytes ⋆ (bvHdrMem (ρ.base 1) hdr ⋆
        bytes (ρ.base 2) dataBs)) m := sep_iff.mpr ⟨m_p, m_b, hu, hd, hm_p, hm_d⟩
    exact sep_cast h_f (by ac_rfl)
  have hsp := regionPart_3way_eq hV hN
    (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
    (fun _ h p hp => bvHdrMem_subset_inRegion (by omega) h p hp)
    (fun _ h p hp => bytes_subset_inRegion ⟨0, by rw [hc_av] at hlen; omega, by simp⟩ h p hp) hm_3
  obtain ⟨_, hH, _, hm_u, hm_d0, hm_d12⟩ := hsp
  have hm_u' : regionPart ρ 1 m ∪ (regionPart ρ 0 m ∪ regionPart ρ 2 m) = m := by
    have hperm : regionPart ρ 1 m ∪ (regionPart ρ 0 m ∪ regionPart ρ 2 m) =
        regionPart ρ 0 m ∪ (regionPart ρ 1 m ∪ regionPart ρ 2 m) := by
      apply ExtHashMap.ext_getElem?; intro p
      simp only [getElem?_union]
      cases h0 : (regionPart ρ 0 m)[p]? with
      | none =>
        cases h2 : (regionPart ρ 2 m)[p]? with
        | none => cases (regionPart ρ 1 m)[p]? <;> rfl
        | some _ =>
          have hp2 : p ∈ regionPart ρ 2 m :=
            Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h2]; rfl)
          have hp1 : p ∉ regionPart ρ 1 m := fun hp1 =>
            (eq_empty_iff_forall_not_mem.mp hm_d12 p) (mem_inter_iff.mpr ⟨hp1, hp2⟩)
          rw [Std.ExtHashMap.getElem?_eq_none hp1]
      | some _ =>
        have hp0 : p ∈ regionPart ρ 0 m :=
          Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h0]; rfl)
        have hp1 : p ∉ regionPart ρ 1 m := fun hp1 =>
          (eq_empty_iff_forall_not_mem.mp hm_d0 p)
            (mem_inter_iff.mpr ⟨hp0, mem_union_iff.mpr (Or.inl hp1)⟩)
        have hp2 : p ∉ regionPart ρ 2 m := fun hp2 =>
          (eq_empty_iff_forall_not_mem.mp hm_d0 p)
            (mem_inter_iff.mpr ⟨hp0, mem_union_iff.mpr (Or.inr hp2)⟩)
        rw [Std.ExtHashMap.getElem?_eq_none hp1, Std.ExtHashMap.getElem?_eq_none hp2]
        rfl
    exact hperm.trans hm_u.symm
  have hd_1_02 : regionPart ρ 1 m ∩ (regionPart ρ 0 m ∪ regionPart ρ 2 m) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro p hp
    rw [mem_inter_iff, mem_union_iff] at hp
    rcases hp with ⟨h1, h0 | h2⟩
    · exact (eq_empty_iff_forall_not_mem.mp hm_d0 p)
        (mem_inter_iff.mpr ⟨h0, mem_union_iff.mpr (Or.inl h1)⟩)
    · exact (eq_empty_iff_forall_not_mem.mp hm_d12 p) (mem_inter_iff.mpr ⟨h1, h2⟩)
  have hd_0_2 : regionPart ρ 0 m ∩ regionPart ρ 2 m = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro p hp
    rw [mem_inter_iff] at hp
    exact (eq_empty_iff_forall_not_mem.mp hm_d0 p)
      (mem_inter_iff.mpr ⟨hp.1, mem_union_iff.mpr (Or.inr hp.2)⟩)
  exact sep_iff.mpr ⟨regionPart ρ 1 m, regionPart ρ 0 m ∪ regionPart ρ 2 m, hm_u', hd_1_02, hH,
    sep_iff.mpr ⟨regionPart ρ 0 m, regionPart ρ 2 m, rfl, hd_0_2, rfl, rfl⟩⟩

private theorem bvBlastMemAt_store_marksPtr_reloc {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPreMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2)
    {progBytes : List UInt8} (hp_len : progBytes.length ≤ ρ₁.size 0)
    {m_ev₁ m_ev₂ : Mem 64} (hm_rel : MemRel bvPreMarkCfg ρ₁ ρ₂ m_ev₁ m_ev₂)
    {cfg₁ : BVWorkspaceCfg} {hdr₁ : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    (hc1_wb : cfg₁.work_base = ρ₁.base 1) (hc1_av : cfg₁.avail = 128 + ρ₁.size 2)
    (hok₁ : BVWorkspaceOkGen false cfg₁ hdr₁ ab so aw ht lp)
    (hok₂ : BVWorkspaceOkGen false (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
      (relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ab so aw ht lp)
    (hm₁ : (bytes (ρ₁.base 0) progBytes ⋆ bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁ ab so aw ht lp) m_ev₁)
    (hm₂ : (bytes (ρ₂.base 0) progBytes ⋆ bvBlastMemAt (ρ₂.base 1)
      (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
      (relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
      ab so aw ht lp) m_ev₂)
    {oM : Nat} (hoM_le : oM ≤ ρ₁.size 2)
    {marksPtr₁ : BitVec 64} (hmptr₁ : marksPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oM) :
    let δ₂ := ρ₁.delta ρ₂ 2
    let marksPtr₂ := marksPtr₁ + δ₂
    MemRel bvPostMarkCfg ρ₁ ρ₂
      (storeMem m_ev₁ i64 (ρ₁.base 1 + 64#64) marksPtr₁)
      (storeMem m_ev₂ i64 (ρ₂.base 1 + 64#64) marksPtr₂) := by
  intro δ₂ marksPtr₂
  have hN : bvPreMarkCfg.numRegions = 3 := rfl
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 (by rw [hN]; decide)).symm
  have hsz1_2 : ρ₂.size 1 = 128 := (hvp.sameSize 1 (by rw [hN]; decide)).symm.trans hsz1
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (by rw [hN]; decide)).symm
  have hd21 := bv64_delta2_eq_delta1 hwb1 hwb2
  have hc2_wb : (relocateBVWorkspaceCfg cfg₁ δ₂).work_base = ρ₂.base 1 := by
    dsimp only [relocateBVWorkspaceCfg, δ₂]; rw [hc1_wb, hd21, Placement.base_add_delta]
  have hm1_p := bvBlastMemAt_to_region_parts hvp.valid₁ hsz1 hp_len hc1_wb hc1_av hwb1 hok₁ hm₁
  have hm2_p := bvBlastMemAt_to_region_parts hvp.valid₂ hsz1_2 (by omega)
    hc2_wb (by dsimp only [relocateBVWorkspaceCfg]; omega) hwb2 hok₂ hm₂
  obtain ⟨hptrs_ev, _⟩ := memRel_bvHdr_extract (Or.inl rfl) hvp hsz1 hm_rel hm1_p
  let hdr₁' : BVHdrState := { hdr₁ with marks_ptr := marksPtr₁ }
  have hptrs_mp : BVHdrPtrsValid (.ptr 2 true) ρ₁ hdr₁' := {
    wb := hptrs_ev.wb, we := hptrs_ev.we, pp := hptrs_ev.pp, aig := hptrs_ev.aig,
    ht := hptrs_ev.ht, ab := hptrs_ev.ab, so := hptrs_ev.so, lp := hptrs_ev.lp,
    mp := Or.inr ⟨oM, hoM_le, hmptr₁⟩, ds := hptrs_ev.ds }
  obtain ⟨_, hm1'⟩ := store_hdr_marks_ptr marksPtr₁ hm1_p
  obtain ⟨_, hm2'⟩ := store_hdr_marks_ptr marksPtr₂ hm2_p
  have hmptr₁_ne : marksPtr₁ ≠ 0#64 := by
    rw [hmptr₁]; exact hvp.valid₁.add_ofNat_ne_zero (r := 2) (by rw [hN]; decide) (by omega)
  have hrel_hdr : relocateBVHdr hdr₁' (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2) =
      { relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2) with
        marks_ptr := marksPtr₂ } := by
    dsimp only [hdr₁', relocateBVHdr, marksPtr₂, δ₂]
    rw [beq_false_of_ne hmptr₁_ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hm1_r : (Eq (regionPart ρ₁ 0 m_ev₁) ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
      Eq (regionPart ρ₁ 2 m_ev₁)) (storeMem m_ev₁ i64 (ρ₁.base 1 + 64#64) marksPtr₁) := by
    dsimp only [hdr₁']; exact sep_cast hm1' (by ac_rfl)
  have hm2_r : (Eq (regionPart ρ₂ 0 m_ev₂) ⋆
      bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr₁' (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆
      Eq (regionPart ρ₂ 2 m_ev₂)) (storeMem m_ev₂ i64 (ρ₂.base 1 + 64#64) marksPtr₂) := by
    rw [hrel_hdr]
    exact sep_cast hm2' (by ac_rfl)
  exact memRel_bvHdr_replace (Or.inl rfl) (Or.inr rfl) hvp hsz1 hm_rel hptrs_mp hm1_p hm1_r hm2_r

private theorem join_kissat_work_dbs {w p ds kcap : BitVec 64}
    {progBytes kworkOut dbs : List UInt8} {R : Mem 64 → Prop} {m' : Mem 64}
    (hds_w : ds = w + kcap) (hkl : kworkOut.length = kcap.toNat)
    (hfit : kworkOut.length + dbs.length ≤ 2 ^ 64)
    (hm' : (bytes ds dbs ⋆ bytes w kworkOut ⋆ (bytes p progBytes ⋆ R)) m') :
    (bytes p progBytes ⋆ bytes w (kworkOut ++ dbs) ⋆ R) m' := by
  have h1 : (bytes w kworkOut ⋆ bytes (w + BitVec.ofNat 64 kworkOut.length) dbs ⋆
      (bytes p progBytes ⋆ R)) m' := by
    rw [hkl, show BitVec.ofNat 64 kcap.toNat = kcap from BitVec.eq_of_toNat_eq (by simp), ← hds_w]
    exact sep_cast hm' (by ac_rfl)
  have hj := bytes_append_join (a := w) (xs := kworkOut) (ys := dbs) hfit h1
  exact sep_cast hj (by ac_rfl)

private theorem bv_solve_bytes_reloc_dimacs_true {M : Module}
    (hnd : M.namesNodup) (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    (hSolveMem : bvSolveBytesFn ∈ M.fns)
    {ρ₁ ρ₂ : Placement} (hvp_pre : ValidPair bvPreMarkCfg ρ₁ ρ₂)
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2)
    (hp_ne₁ : ρ₁.base 0 ≠ 0#64) (hp_ne₂ : ρ₂.base 0 ≠ 0#64)
    (hw_ne₁ : ρ₁.base 1 ≠ 0#64) (hw_ne₂ : ρ₂.base 1 ≠ 0#64)
    (halign₁ : 64 ∣ (ρ₁.base 1).toNat) (halign₂ : 64 ∣ (ρ₂.base 1).toNat)
    {progBytes workInit preData dbs : List UInt8} {fuel : BitVec 64}
    (h128 : 128 ≤ workInit.length) (hinit_len : workInit.length = 128 + ρ₁.size 2)
    (hp_fit₁ : (ρ₁.base 0).toNat + progBytes.length < 2 ^ 64)
    (hp_fit₂ : (ρ₂.base 0).toNat + progBytes.length < 2 ^ 64)
    (hw_fit₁ : (ρ₁.base 1).toNat + workInit.length < 2 ^ 64)
    (hw_fit₂ : (ρ₂.base 1).toNat + workInit.length < 2 ^ 64)
    (hfuel : fuel ≠ 0#64) (hval : ValidBVP1 progBytes)
    {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ m_sub₁ m_sub₂ m_rest₁ m_rest₂ : Mem 64}
    (hm_sub₁ : (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1) workInit) m_sub₁)
    (hm_sub₂ : (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1) workInit) m_sub₂)
    (hF₁ : (Eq m_sub₁ ⋆ Eq m_rest₁) m₁) (hF₂ : (Eq m_sub₂ ⋆ Eq m_rest₂) m₂)
    (hm_rest₁ : R₁ m_rest₁) (hm_rest₂ : R₂ m_rest₂)
    {f_init₁ f_init₂ f_ev₁ f_ev₂ f_coi f_dim₁ f_dim₂ : Nat}
    {m_init_sub₁ m_init_sub₂ m_ev_sub₁ m_ev_sub₂ m_coi_sub₁ m_coi_sub₂
      m_dim_sub₁ m_dim_sub₂ : Mem 64}
    {cfg₁ : BVWorkspaceCfg} {hdr_ev₁ hdr_dim₁ : BVHdrState} {g' : Aig}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    (hinit₁ : interpFn bbCoreModule f_init₁ (Driver.fns[5])
      ⟨ρ₁.base 1, ρ₁.base 1, BitVec.ofNat 64 workInit.length, ρ₁.base 0, ()⟩ m_sub₁ =
      .ok (true, ()) m_init_sub₁)
    (hinit₂ : interpFn bbCoreModule f_init₂ (Driver.fns[5])
      ⟨ρ₂.base 1, ρ₂.base 1, BitVec.ofNat 64 workInit.length, ρ₂.base 0, ()⟩ m_sub₂ =
      .ok (true, ()) m_init_sub₂)
    (heval₁ : interpFn bbCoreModule f_ev₁ bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m_init_sub₁ =
      .ok (true, ()) m_ev_sub₁)
    (heval₂ : interpFn bbCoreModule f_ev₂ bvEvalProgramFn ⟨ρ₂.base 1, ()⟩ m_init_sub₂ =
      .ok (true, ()) m_ev_sub₂)
    (hc1_wb : cfg₁.work_base = ρ₁.base 1) (hc1_av : cfg₁.avail = workInit.length)
    (hok_ev₁ : BVWorkspaceOkGen false cfg₁ hdr_ev₁ ab so' aw' ht' lp')
    (hok_ev₂ : BVWorkspaceOkGen false (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
      (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ab so' aw' ht' lp')
    (haig₁ : AigInv hdr_ev₁ g' aw' ht')
    (hso_lt : hdr_ev₁.root_node.toNat < so'.length)
    (hne0 : so'.getD hdr_ev₁.root_node.toNat 0#32 ≠ 0#32)
    (hne1 : so'.getD hdr_ev₁.root_node.toNat 0#32 ≠ 1#32)
    (hm_ev₁ : (bytes (ρ₁.base 0) progBytes ⋆
      bvBlastMemAt (ρ₁.base 1) cfg₁ hdr_ev₁ ab so' aw' ht' lp') m_ev_sub₁)
    (hm_ev₂ : (bytes (ρ₂.base 0) progBytes ⋆
      bvBlastMemAt (ρ₂.base 1) (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
        (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
        ab so' aw' ht' lp') m_ev_sub₂)
    (hbd₁ : cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat + hdr_ev₁.aig_len.toNat ≤
      hdr_ev₁.work_end.toNat)
    (hbd₂ : (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2)).aig_ptr.toNat +
      8 * (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).aig_len.toNat +
      (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).aig_len.toNat ≤
      (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).work_end.toNat)
    (hcoi₁ : interpFn bbCoreModule f_coi (Tseitin.fns[0])
      ⟨ρ₁.base 1, so'.getD hdr_ev₁.root_node.toNat 0#32, ()⟩
      (storeMem m_ev_sub₁ i64 (ρ₁.base 1 + 64#64)
        (cfg₁.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev₁.aig_len.toNat))) = .ok () m_coi_sub₁)
    (hcoi₂ : interpFn bbCoreModule f_coi (Tseitin.fns[0])
      ⟨ρ₂.base 1, so'.getD hdr_ev₁.root_node.toNat 0#32, ()⟩
      (storeMem m_ev_sub₂ i64 (ρ₂.base 1 + 64#64)
        ((relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2)).aig_ptr +
          BitVec.ofNat 64 (8 * (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1)
            (ρ₁.delta ρ₂ 2)).aig_len.toNat))) = .ok () m_coi_sub₂)
    (hdim₁ : interpFn bbCoreModule f_dim₁ (Tseitin.fns[7])
      ⟨ρ₁.base 1, so'.getD hdr_ev₁.root_node.toNat 0#32, ()⟩ m_coi_sub₁ =
      .ok (true, ()) m_dim_sub₁)
    (hdim₂ : interpFn bbCoreModule f_dim₂ (Tseitin.fns[7])
      ⟨ρ₂.base 1, so'.getD hdr_ev₁.root_node.toNat 0#32, ()⟩ m_coi_sub₂ =
      .ok (true, ()) m_dim_sub₂)
    (hds1 : hdr_dim₁.dimacs_start.toNat + dbs.length = (ρ₁.base 2).toNat + ρ₁.size 2)
    (hds2 : (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1)
        (ρ₁.delta ρ₂ 2)).dimacs_start.toNat + dbs.length = (ρ₂.base 2).toNat + ρ₂.size 2)
    (hdlen1 : hdr_dim₁.dimacs_len.toNat = dbs.length)
    (hdlen2 : (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1)
        (ρ₁.delta ρ₂ 2)).dimacs_len.toNat = dbs.length)
    (hdge1 : (ρ₁.base 2).toNat ≤ hdr_dim₁.dimacs_start.toNat)
    (hdge2 : (ρ₂.base 2).toNat ≤
      (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).dimacs_start.toNat)
    (hpre1 : preData.length = hdr_dim₁.dimacs_start.toNat - (ρ₁.base 2).toNat)
    (hpre2 : preData.length =
      (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).dimacs_start.toNat -
        (ρ₂.base 2).toNat)
    (hm_dt1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr_dim₁ ⋆
      bytes (ρ₁.base 2) preData ⋆ bytes hdr_dim₁.dimacs_start dbs) m_dim_sub₁)
    (hm_dt2 : (bytes (ρ₂.base 0) progBytes ⋆
      bvHdrMem (ρ₂.base 1)
        (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆
      bytes (ρ₂.base 2) preData ⋆
      bytes (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).dimacs_start
        dbs) m_dim_sub₂)
    (hKissatOverlay :
      BvKissatOverlayHyp M (ρ₁.base 0) (ρ₂.base 0) (ρ₁.base 1) (ρ₂.base 1)
        progBytes workInit fuel R₁ R₂) :
    ∃ (f₁ f₂ : Nat) (rOut : BitVec 64) (m₁' m₂' : Mem 64),
      interpFn M f₁ bvSolveBytesFn
        ⟨ρ₁.base 0, BitVec.ofNat 64 progBytes.length, ρ₁.base 1,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₁ = .ok (rOut, ()) m₁' ∧
      interpFn M f₂ bvSolveBytesFn
        ⟨ρ₂.base 0, BitVec.ofNat 64 progBytes.length, ρ₂.base 1,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₂ = .ok (rOut, ()) m₂' ∧
      BvRelocPost (ρ₁.base 0) (ρ₂.base 0) (ρ₁.base 1) (ρ₂.base 1)
        progBytes workInit fuel R₁ R₂ rOut m₁' m₂' := by
  let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
  let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
  let hdr_ev₂ := relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂
  let hdr_dim₂ := relocateBVHdr hdr_dim₁ δ₀ δ₁ δ₂
  have hd21 := bv64_delta2_eq_delta1 hwb1 hwb2
  have hc2_wb : cfg₂.work_base = ρ₂.base 1 := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg, δ₂]; rw [hc1_wb, hd21, Placement.base_add_delta]
  have hc2_av : cfg₂.avail = workInit.length := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg]; exact hc1_av
  have hN : bvPreMarkCfg.numRegions = 3 := rfl
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp_pre.sameSize 2 (by rw [hN]; decide)).symm
  have hwb1_nat : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 128 := by
    rw [← hwb1, BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hwb2_nat : (ρ₂.base 2).toNat = (ρ₂.base 1).toNat + 128 := by
    rw [← hwb2, BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  let dstart₁ := hdr_dim₁.dimacs_start; let dstart₂ := hdr_dim₂.dimacs_start
  let kcap : BitVec 64 := dstart₁ - ρ₁.base 1
  have hd_end1 : dstart₁.toNat + dbs.length = (ρ₁.base 1).toNat + workInit.length := by
    dsimp only [dstart₁]; rw [hds1, hwb1_nat, hinit_len]; omega
  have hd_end2 : dstart₂.toNat + dbs.length = (ρ₂.base 1).toNat + workInit.length := by
    dsimp only [dstart₂, hdr_dim₂]; rw [hds2, hwb2_nat, hsz2, hinit_len]; omega
  have hds_ge1 : (ρ₁.base 1 + 128#64).toNat ≤ dstart₁.toNat := by rw [hwb1]; exact hdge1
  have hds_ge2 : (ρ₂.base 1 + 128#64).toNat ≤ dstart₂.toNat := by rw [hwb2]; exact hdge2
  have hkcap_toNat : kcap.toNat = 128 + preData.length := by
    dsimp only [kcap, dstart₁]
    have h1 : (ρ₁.base 1).toNat ≤ hdr_dim₁.dimacs_start.toNat := by omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]; omega
  have hkcap_eq2 : kcap = dstart₂ - ρ₂.base 1 := by
    apply BitVec.eq_of_toNat_eq
    have hdg2 : (ρ₂.base 2).toNat ≤ dstart₂.toNat := hdge2
    have h2 : (ρ₂.base 1).toNat ≤ dstart₂.toNat := by omega
    rw [hkcap_toNat, BitVec.toNat_sub_of_le (BitVec.le_def.mpr h2)]
    have hp2 : preData.length = dstart₂.toNat - (ρ₂.base 2).toNat := hpre2
    rw [hp2]; omega
  have hdstart1_eq : dstart₁ = ρ₁.base 1 + kcap := by
    dsimp only [kcap]; rw [BitVec.add_comm, bv64_sub_add_cancel]
  have hdstart2_eq : dstart₂ = ρ₂.base 1 + kcap := by
    rw [hkcap_eq2, BitVec.add_comm, bv64_sub_add_cancel]
  have hm_dt1' : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr_dim₁ ⋆
      bytes (ρ₁.base 1 + 128#64) preData ⋆ bytes dstart₁ dbs) m_dim_sub₁ := by
    rw [hwb1]; exact hm_dt1
  have hm_dt2' : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr_dim₂ ⋆
      bytes (ρ₂.base 1 + 128#64) preData ⋆ bytes dstart₂ dbs) m_dim_sub₂ := by
    rw [hwb2]; exact hm_dt2
  let m_k_sub₁ := storeMem m_dim_sub₁ i64 (ρ₁.base 1) 0#64
  let m_k_sub₂ := storeMem m_dim_sub₂ i64 (ρ₂.base 1) 0#64
  have hm_k_hdr1 : (bvHdrMem (ρ₁.base 1) hdr_dim₁ ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1 + 128#64) preData ⋆
       bytes dstart₁ dbs)) m_dim_sub₁ := sep_cast hm_dt1' (by ac_rfl)
  have hm_k_hdr2 : (bvHdrMem (ρ₂.base 1) hdr_dim₂ ⋆
      (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1 + 128#64) preData ⋆
       bytes dstart₂ dbs)) m_dim_sub₂ := sep_cast hm_dt2' (by ac_rfl)
  obtain ⟨_, hm_k1⟩ := store_hdr_work_base 0#64 hm_k_hdr1
  obtain ⟨_, hm_k2⟩ := store_hdr_work_base 0#64 hm_k_hdr2
  let hdr_k₁ := { hdr_dim₁ with work_base := 0#64 }
  let hdr_k₂ := { hdr_dim₂ with work_base := 0#64 }
  let kwork₁ := bvHdrBytes hdr_k₁ ++ preData
  let kwork₂ := bvHdrBytes hdr_k₂ ++ preData
  have hjoin_kw : ∀ {w p : BitVec 64} {hdr_k : BVHdrState} {ds : BitVec 64} {mk : Mem 64},
      w.toNat + workInit.length < 2 ^ 64 →
      (bvHdrMem w hdr_k ⋆
        (bytes p progBytes ⋆ bytes (w + 128#64) preData ⋆ bytes ds dbs)) mk →
      (bytes ds dbs ⋆ bytes w (bvHdrBytes hdr_k ++ preData) ⋆ bytes p progBytes) mk := by
    intro w p hdr_k ds mk hw_f hmk
    have hmk' : (bytes w (bvHdrBytes hdr_k) ⋆
        bytes (w + BitVec.ofNat 64 (bvHdrBytes hdr_k).length) preData ⋆
        (bytes ds dbs ⋆ bytes p progBytes)) mk := by
      rw [bvHdrBytes_length, show BitVec.ofNat 64 128 = 128#64 from rfl]
      have h1 := sep_mono (fun _ h => (bvHdrMem_iff_bytes w hdr_k _).mp h) hmk
      change (bytes w (bvHdrBytes hdr_k) ⋆
        (bytes p progBytes ⋆ bytes (w + 128#64) preData ⋆ bytes ds dbs)) mk at h1
      exact sep_cast h1 (by ac_rfl)
    have hj := bytes_append_join (a := w) (xs := bvHdrBytes hdr_k) (ys := preData)
      (by rw [bvHdrBytes_length]; omega) hmk'
    exact sep_cast hj (by ac_rfl)
  have hm_kw_sub₁ := hjoin_kw hw_fit₁ hm_k1
  have hm_kw_sub₂ := hjoin_kw hw_fit₂ hm_k2
  have hmk_disj : ∀ {w p : BitVec 64} {kwork : List UInt8} {ds : BitVec 64}
      {m_sub m_k_sub m_rest : Mem 64},
      kwork.length = kcap.toNat → kcap.toNat + dbs.length = workInit.length →
      ds = w + kcap → w.toNat + workInit.length < 2 ^ 64 →
      (bytes p progBytes ⋆ bytes w workInit) m_sub →
      (bytes ds dbs ⋆ bytes w kwork ⋆ bytes p progBytes) m_k_sub →
      (Eq m_sub ⋆ Eq m_rest) (m_sub ∪ m_rest) → m_k_sub ∩ m_rest = ∅ := by
    intro w p kwork ds m_sub m_k_sub m_rest hkl hkdl hds_w hwf hm_s hm_ks hF
    obtain ⟨_, _, _, hd, rfl, rfl⟩ := sep_iff.mp hF
    have hks' : (bytes w (kwork ++ dbs) ⋆ bytes p progBytes) m_k_sub := by
      have h1 : (bytes w kwork ⋆ bytes (w + BitVec.ofNat 64 kwork.length) dbs ⋆
          bytes p progBytes) m_k_sub := by
        rw [hkl, show BitVec.ofNat 64 kcap.toNat = kcap from BitVec.eq_of_toNat_eq (by simp),
          ← hds_w]
        exact sep_cast hm_ks (by ac_rfl)
      exact bytes_append_join (a := w) (xs := kwork) (ys := dbs) (by omega) h1
    have hm_s' : (bytes w workInit ⋆ bytes p progBytes) m_sub := sep_cast hm_s (by ac_rfl)
    exact bytes2_disjoint_of_init (by rw [List.length_append, hkl, hkdl]) rfl hm_s' hks' hd
  obtain ⟨_, _, hmu1, hmd1, rfl, rfl⟩ := sep_iff.mp hF₁
  obtain ⟨_, _, hmu2, hmd2, rfl, rfl⟩ := sep_iff.mp hF₂
  have hkdl_nat : kcap.toNat + dbs.length = workInit.length := by
    rw [hkcap_toNat]; dsimp only [dstart₁] at hd_end1; omega
  have hd_k1 := hmk_disj (w := ρ₁.base 1) (p := ρ₁.base 0) (kwork := kwork₁) (ds := dstart₁)
    (by rw [List.length_append, bvHdrBytes_length, hkcap_toNat])
    hkdl_nat hdstart1_eq hw_fit₁ hm_sub₁ hm_kw_sub₁
    (sep_iff.mpr ⟨m_sub₁, m_rest₁, rfl, hmd1, rfl, rfl⟩)
  have hd_k2 := hmk_disj (w := ρ₂.base 1) (p := ρ₂.base 0) (kwork := kwork₂) (ds := dstart₂)
    (by rw [List.length_append, bvHdrBytes_length, hkcap_toNat])
    hkdl_nat hdstart2_eq hw_fit₂ hm_sub₂ hm_kw_sub₂
    (sep_iff.mpr ⟨m_sub₂, m_rest₂, rfl, hmd2, rfl, rfl⟩)
  let m_k₁ := m_k_sub₁ ∪ m_rest₁
  let m_k₂ := m_k_sub₂ ∪ m_rest₂
  have hm_k₁_ov : (bytes dstart₁ dbs ⋆ bytes (ρ₁.base 1) kwork₁ ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ R₁)) m_k₁ := by
    have hF_k1 : (Eq m_k_sub₁ ⋆ Eq m_rest₁) m_k₁ :=
      sep_iff.mpr ⟨m_k_sub₁, m_rest₁, rfl, hd_k1, rfl, rfl⟩
    have h1 := eq_frame_extract hm_kw_sub₁ hF_k1
    have h1' : (bytes dstart₁ dbs ⋆ bytes (ρ₁.base 1) kwork₁ ⋆
        (bytes (ρ₁.base 0) progBytes ⋆ Eq m_rest₁)) m_k₁ := sep_cast h1 (by ac_rfl)
    exact sep_mono_r (fun _ h => by
      obtain ⟨m_a, m_b, hu, hd, hma, hmb⟩ := sep_iff.mp h
      subst hmb; exact sep_iff.mpr ⟨m_a, m_rest₁, hu, hd, hma, hm_rest₁⟩) h1'
  have hm_k₂_ov : (bytes dstart₂ dbs ⋆ bytes (ρ₂.base 1) kwork₂ ⋆
      (bytes (ρ₂.base 0) progBytes ⋆ R₂)) m_k₂ := by
    have hF_k2 : (Eq m_k_sub₂ ⋆ Eq m_rest₂) m_k₂ :=
      sep_iff.mpr ⟨m_k_sub₂, m_rest₂, rfl, hd_k2, rfl, rfl⟩
    have h2 := eq_frame_extract hm_kw_sub₂ hF_k2
    have h2' : (bytes dstart₂ dbs ⋆ bytes (ρ₂.base 1) kwork₂ ⋆
        (bytes (ρ₂.base 0) progBytes ⋆ Eq m_rest₂)) m_k₂ := sep_cast h2 (by ac_rfl)
    exact sep_mono_r (fun _ h => by
      obtain ⟨m_a, m_b, hu, hd, hma, hmb⟩ := sep_iff.mp h
      subst hmb; exact sep_iff.mpr ⟨m_a, m_rest₂, hu, hd, hma, hm_rest₂⟩) h2'
  have hkw_eq : ∀ off, 2304 ≤ off → off < kcap.toNat → kwork₁[off]? = kwork₂[off]? := by
    intro off hge hlt
    have hlen128_1 : (bvHdrBytes hdr_k₁).length = 128 := bvHdrBytes_length hdr_k₁
    have hlen128_2 : (bvHdrBytes hdr_k₂).length = 128 := bvHdrBytes_length hdr_k₂
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      hlen128_1, hlen128_2]
  obtain ⟨fuelK₁, fuelK₂, rK, kworkOut₁, kworkOut₂, m₁_fin, m₂_fin,
      hK_sig, hrunK₁, hrunK₂, hkwo1_len, hkwo2_len, hm_fin₁, hm_fin₂, hK_lt, hK_10⟩ :=
    hKissatOverlay dstart₁ dstart₂ (BitVec.ofNat 64 dbs.length) kcap dbs kwork₁ kwork₂ m_k₁ m_k₂
      rfl
      (by have : hdr_dim₁.dimacs_len.toNat < 2 ^ 32 := hdr_dim₁.dimacs_len.isLt
          have hdl : dbs.length = hdr_dim₁.dimacs_len.toNat := hdlen1.symm
          omega)
      (by rw [hkcap_toNat]; omega) hkdl_nat
      hdstart1_eq hdstart2_eq
      (by rw [List.length_append, bvHdrBytes_length, hkcap_toNat])
      (by rw [List.length_append, bvHdrBytes_length, hkcap_toNat])
      hkw_eq hm_k₁_ov hm_k₂_ov
  have hfit_fin1 : kworkOut₁.length + dbs.length ≤ 2 ^ 64 := by
    rw [hkwo1_len, hkdl_nat]
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hw_fit₁)
  have hfit_fin2 : kworkOut₂.length + dbs.length ≤ 2 ^ 64 := by
    rw [hkwo2_len, hkdl_nat]
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hw_fit₂)
  have hm_fin1_w := join_kissat_work_dbs hdstart1_eq hkwo1_len hfit_fin1 hm_fin₁
  have hm_fin2_w := join_kissat_work_dbs hdstart2_eq hkwo2_len hfit_fin2 hm_fin₂
  have hF₁_orig : (Eq m_sub₁ ⋆ Eq m_rest₁) m₁ :=
    sep_iff.mpr ⟨m_sub₁, m_rest₁, hmu1, hmd1, rfl, rfl⟩
  have hF₂_orig : (Eq m_sub₂ ⋆ Eq m_rest₂) m₂ :=
    sep_iff.mpr ⟨m_sub₂, m_rest₂, hmu2, hmd2, rfl, rfl⟩
  have hpre1' : preData.length = dstart₁.toNat - (ρ₁.base 1 + 128#64).toNat := by
    dsimp only [dstart₁]; rw [hwb1]; exact hpre1
  have hpre2' : preData.length = dstart₂.toNat - (ρ₂.base 1 + 128#64).toNat := by
    dsimp only [dstart₂, hdr_dim₂]; rw [hwb2]; exact hpre2
  obtain ⟨f₁, ⟨r₁, ⟨⟩⟩, m₁', hr₁, hrr₁, hm1'_eq⟩ :=
    bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₁ hw_ne₁ halign₁ h128
      hp_fit₁ hw_fit₁ hval hm_sub₁ hF₁_orig
      (Q := fun r m' => r.1 = rK ∧ m' = m₁_fin)
      (.coiPhase f_init₁ f_ev₁ m_init_sub₁ m_ev_sub₁ cfg₁ hdr_ev₁ g' ab so' aw' ht' lp'
        hinit₁ heval₁ hc1_wb hc1_av hok_ev₁ haig₁ haig₁.aig_len_eq hso_lt hne0 hne1 hm_ev₁
        (.kissatCall f_coi f_dim₁ fuelK₁ m_coi_sub₁ m_dim_sub₁ m₁_fin hdr_dim₁ preData dbs
          dstart₁ kcap rK hbd₁ hcoi₁ hdim₁ rfl rfl hdlen1 hd_end1 hds_ge1 hpre1' hm_dt1' hK_sig
          (fun mk hFk => by
            have huniq := eq_sep_eq_unique hFk
              (sep_iff.mpr ⟨m_k_sub₁, m_rest₁, rfl, hd_k1, rfl, rfl⟩)
            rw [union_eq] at huniq
            rw [← huniq]; exact hrunK₁)
          ⟨rfl, rfl⟩))
  have haig₂ : AigInv hdr_ev₂ g' aw' ht' := { haig₁ with }
  obtain ⟨f₂, ⟨r₂, ⟨⟩⟩, m₂', hr₂, hrr₂, hm2'_eq⟩ :=
    bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₂ hw_ne₂ halign₂ h128
      hp_fit₂ hw_fit₂ hval hm_sub₂ hF₂_orig
      (Q := fun r m' => r.1 = rK ∧ m' = m₂_fin)
      (.coiPhase f_init₂ f_ev₂ m_init_sub₂ m_ev_sub₂ cfg₂ hdr_ev₂ g' ab so' aw' ht' lp'
        hinit₂ heval₂ hc2_wb hc2_av hok_ev₂ haig₂ haig₂.aig_len_eq hso_lt hne0 hne1 hm_ev₂
        (.kissatCall f_coi f_dim₂ fuelK₂ m_coi_sub₂ m_dim_sub₂ m₂_fin hdr_dim₂ preData dbs
          dstart₂ kcap rK hbd₂ hcoi₂ hdim₂ rfl hkcap_eq2 hdlen2 hd_end2
          hds_ge2 hpre2' hm_dt2' hK_sig
          (fun mk hFk => by
            have huniq := eq_sep_eq_unique hFk
              (sep_iff.mpr ⟨m_k_sub₂, m_rest₂, rfl, hd_k2, rfl, rfl⟩)
            rw [union_eq] at huniq
            rw [← huniq]; exact hrunK₂)
          ⟨rfl, rfl⟩))
  dsimp only at hrr₁ hrr₂ hm1'_eq hm2'_eq
  rw [hrr₁, hm1'_eq] at hr₁
  rw [hrr₂, hm2'_eq] at hr₂
  refine ⟨f₁, f₂, rK, m₁_fin, m₂_fin, hr₁, hr₂, kworkOut₁ ++ dbs, kworkOut₂ ++ dbs,
    by rw [List.length_append, hkwo1_len]; exact hkdl_nat,
    by rw [List.length_append, hkwo2_len]; exact hkdl_nat,
    hm_fin1_w, hm_fin2_w, fun h0 => absurd h0 hfuel, fun h10 => ?_⟩
  have hk3456 : 3456 ≤ kcap.toNat := Classical.byContradiction fun hlt => by
    have hc := (hK_lt (by omega)).1
    rw [h10] at hc; cases hc
  obtain ⟨h_0_2304, h_2304_2312, h_3456_kcap, hlen_2376, hvals_ge, hvals⟩ := hK_10 h10
  have htake8 : (kworkOut₁ ++ dbs).take 8 = (kworkOut₂ ++ dbs).take 8 := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 8
    · simp only [List.getElem?_take, hi, ↓reduceIte,
        List.getElem?_append_left (by omega : i < kworkOut₁.length),
        List.getElem?_append_left (by omega : i < kworkOut₂.length)]
      exact h_0_2304 i (by omega)
    · simp only [List.getElem?_take, hi, ↓reduceIte]
  refine ⟨htake8, Or.inr ⟨kcap.toNat, dbs, hk3456, hkdl_nat, ?_, ?_, ?_, ?_,
    by rw [List.length_append, hkwo1_len]
       exact Nat.le_trans (by decide : 2376 ≤ 3456)
         (Nat.le_trans hk3456 (Nat.le_add_right _ _)), ?_, ?_⟩⟩
  · intro off hoff
    rw [List.getElem?_append_left (hkwo1_len ▸ Nat.lt_of_lt_of_le hoff
          (Nat.le_trans (by decide : 2304 ≤ 3456) hk3456)),
        List.getElem?_append_left (hkwo2_len ▸ Nat.lt_of_lt_of_le hoff
          (Nat.le_trans (by decide : 2304 ≤ 3456) hk3456))]
    exact h_0_2304 off hoff
  · intro off h1 h2
    rw [List.getElem?_append_left (hkwo1_len ▸ Nat.lt_of_lt_of_le h2
          (Nat.le_trans (by decide : 2312 ≤ 3456) hk3456)),
        List.getElem?_append_left (hkwo2_len ▸ Nat.lt_of_lt_of_le h2
          (Nat.le_trans (by decide : 2312 ≤ 3456) hk3456))]
    exact h_2304_2312 off h1 h2
  · intro off h1 h2
    rw [List.getElem?_append_left (hkwo1_len ▸ h2), List.getElem?_append_left (hkwo2_len ▸ h2)]
    exact h_3456_kcap off h1 h2
  · intro off h1 h2
    rw [List.getElem?_append_right (hkwo1_len ▸ h1),
      List.getElem?_append_right (hkwo2_len ▸ h1), hkwo1_len, hkwo2_len]
  · rw [loadWord64LE_append_left kworkOut₁ dbs
          (hkwo1_len ▸ Nat.le_trans (by decide : 2368 + 8 ≤ 3456) hk3456)]
    exact hvals_ge
  · rw [loadWord64LE_append_left kworkOut₁ dbs
          (hkwo1_len ▸ Nat.le_trans (by decide : 2368 + 8 ≤ 3456) hk3456),
        loadWord64LE_append_left kworkOut₂ dbs
          (hkwo2_len ▸ Nat.le_trans (by decide : 2368 + 8 ≤ 3456) hk3456)]
    exact hvals

private theorem bv_solve_bytes_reloc_coi_dimacs {M : Module}
    (hnd : M.namesNodup) (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    (hSolveMem : bvSolveBytesFn ∈ M.fns)
    {ρ₁ ρ₂ : Placement} (hvp_pre : ValidPair bvPreMarkCfg ρ₁ ρ₂)
    (hsz1 : ρ₁.size 1 = 128) (hfit_pre : RelocMidFit bvPreMarkCfg ρ₁)
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2)
    (hp_ne₁ : ρ₁.base 0 ≠ 0#64) (hp_ne₂ : ρ₂.base 0 ≠ 0#64)
    (hw_ne₁ : ρ₁.base 1 ≠ 0#64) (hw_ne₂ : ρ₂.base 1 ≠ 0#64)
    (halign₁ : 64 ∣ (ρ₁.base 1).toNat) (halign₂ : 64 ∣ (ρ₂.base 1).toNat)
    {progBytes workInit : List UInt8} {fuel : BitVec 64}
    (h128 : 128 ≤ workInit.length) (hinit_len : workInit.length = 128 + ρ₁.size 2)
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hp_fit₁ : (ρ₁.base 0).toNat + progBytes.length < 2 ^ 64)
    (hp_fit₂ : (ρ₂.base 0).toNat + progBytes.length < 2 ^ 64)
    (hw_fit₁ : (ρ₁.base 1).toNat + workInit.length < 2 ^ 64)
    (hw_fit₂ : (ρ₂.base 1).toNat + workInit.length < 2 ^ 64)
    (hfuel : fuel ≠ 0#64) (hval : ValidBVP1 progBytes)
    {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ m_sub₁ m_sub₂ m_rest₁ m_rest₂ : Mem 64}
    (hm_sub₁ : (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1) workInit) m_sub₁)
    (hm_sub₂ : (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1) workInit) m_sub₂)
    (hF₁ : (Eq m_sub₁ ⋆ Eq m_rest₁) m₁) (hF₂ : (Eq m_sub₂ ⋆ Eq m_rest₂) m₂)
    (hm_rest₁ : R₁ m_rest₁) (hm_rest₂ : R₂ m_rest₂)
    {f_init₁ f_init₂ f_ev₁ f_ev₂ : Nat}
    {m_init_sub₁ m_init_sub₂ m_ev_sub₁ m_ev_sub₂ : Mem 64}
    {cfg₁ : BVWorkspaceCfg} {hdr_ev₁ : BVHdrState} {g' : Aig}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    (hinit₁ : interpFn bbCoreModule f_init₁ (Driver.fns[5])
      ⟨ρ₁.base 1, ρ₁.base 1, BitVec.ofNat 64 workInit.length, ρ₁.base 0, ()⟩ m_sub₁ =
      .ok (true, ()) m_init_sub₁)
    (hinit₂ : interpFn bbCoreModule f_init₂ (Driver.fns[5])
      ⟨ρ₂.base 1, ρ₂.base 1, BitVec.ofNat 64 workInit.length, ρ₂.base 0, ()⟩ m_sub₂ =
      .ok (true, ()) m_init_sub₂)
    (heval₁ : interpFn bbCoreModule f_ev₁ bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m_init_sub₁ =
      .ok (true, ()) m_ev_sub₁)
    (heval₂ : interpFn bbCoreModule f_ev₂ bvEvalProgramFn ⟨ρ₂.base 1, ()⟩ m_init_sub₂ =
      .ok (true, ()) m_ev_sub₂)
    (hm_ev_rel : MemRel bvPreMarkCfg ρ₁ ρ₂ m_ev_sub₁ m_ev_sub₂)
    (hc1_wb : cfg₁.work_base = ρ₁.base 1) (hc1_av : cfg₁.avail = workInit.length)
    (hok_ev₁ : BVWorkspaceOkGen false cfg₁ hdr_ev₁ ab so' aw' ht' lp')
    (hok_ev₂ : BVWorkspaceOkGen false (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
      (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ab so' aw' ht' lp')
    (haig₁ : AigInv hdr_ev₁ g' aw' ht')
    (haig₂ : AigInv (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
      g' aw' ht')
    (hso_lt : hdr_ev₁.root_node.toNat < so'.length)
    (hne0 : so'.getD hdr_ev₁.root_node.toNat 0#32 ≠ 0#32)
    (hne1 : so'.getD hdr_ev₁.root_node.toNat 0#32 ≠ 1#32)
    (hroot_lt : ((so'.getD hdr_ev₁.root_node.toNat 0#32) >>> 1).toNat < hdr_ev₁.aig_len.toNat)
    (hm_ev₁ : (bytes (ρ₁.base 0) progBytes ⋆
      bvBlastMemAt (ρ₁.base 1) cfg₁ hdr_ev₁ ab so' aw' ht' lp') m_ev_sub₁)
    (hm_ev₂ : (bytes (ρ₂.base 0) progBytes ⋆
      bvBlastMemAt (ρ₂.base 1) (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
        (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
        ab so' aw' ht' lp') m_ev_sub₂)
    (hKissatOverlay :
      BvKissatOverlayHyp M (ρ₁.base 0) (ρ₂.base 0) (ρ₁.base 1) (ρ₂.base 1)
        progBytes workInit fuel R₁ R₂) :
    ∃ (f₁ f₂ : Nat) (rOut : BitVec 64) (m₁' m₂' : Mem 64),
      interpFn M f₁ bvSolveBytesFn
        ⟨ρ₁.base 0, BitVec.ofNat 64 progBytes.length, ρ₁.base 1,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₁ = .ok (rOut, ()) m₁' ∧
      interpFn M f₂ bvSolveBytesFn
        ⟨ρ₂.base 0, BitVec.ofNat 64 progBytes.length, ρ₂.base 1,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₂ = .ok (rOut, ()) m₂' ∧
      BvRelocPost (ρ₁.base 0) (ρ₂.base 0) (ρ₁.base 1) (ρ₂.base 1)
        progBytes workInit fuel R₁ R₂ rOut m₁' m₂' := by
  let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
  let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
  let hdr_ev₂ := relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂
  have hd21 := bv64_delta2_eq_delta1 hwb1 hwb2
  have hc2_wb : cfg₂.work_base = ρ₂.base 1 := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg, δ₂]; rw [hc1_wb, hd21, Placement.base_add_delta]
  have hc2_av : cfg₂.avail = workInit.length := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg]; exact hc1_av
  have hN : bvPreMarkCfg.numRegions = 3 := rfl
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp_pre.sameSize 2 (by rw [hN]; decide)).symm
  have hfit1_2 := hvp_pre.valid₁.fits 2 (by rw [hN]; decide)
  have hfit2_2 := hvp_pre.valid₂.fits 2 (by rw [hN]; decide)
  obtain ⟨_, _, haig1_nat, _, _, _, hwe1_nat⟩ :=
    bv_marksPtr_bounds hok_ev₁ haig₁ haig₁.aig_len_eq (hc1_wb ▸ hc1_av ▸ hw_fit₁)
  obtain ⟨_, _, haig2_nat, _, _, _, hwe2_nat⟩ :=
    bv_marksPtr_bounds hok_ev₂ haig₂ haig₂.aig_len_eq (hc2_wb ▸ hc2_av ▸ hw_fit₂)
  have hwb1_nat : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 128 := by
    rw [← hwb1, BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hwb2_nat : (ρ₂.base 2).toNat = (ρ₂.base 1).toNat + 128 := by
    rw [← hwb2, BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have haig1_ptr : cfg₁.aig_ptr.toNat = (ρ₁.base 2).toNat + cfg₁.atom_bytes + cfg₁.slice_bytes := by
    rw [haig1_nat, hc1_wb, hwb1_nat]
  have hwe1_end : hdr_ev₁.work_end.toNat = (ρ₁.base 2).toNat + ρ₁.size 2 := by
    rw [hwe1_nat, hc1_wb, hc1_av, hinit_len, hwb1_nat, Nat.add_assoc]
  have ho_diff : hdr_ev₂.work_end.toNat - (cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat) =
      hdr_ev₁.work_end.toNat - (cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat) := by
    dsimp only [cfg₂, hdr_ev₂, relocateBVWorkspaceCfg, relocateBVHdr] at *
    rw [hwe1_nat, haig1_nat, hwe2_nat, haig2_nat, hc1_av]; omega
  have hoom_iff : (hdr_ev₁.work_end.toNat < cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat ∨
      hdr_ev₁.work_end.toNat - (cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat) <
        hdr_ev₁.aig_len.toNat) ↔
      (hdr_ev₂.work_end.toNat < cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat ∨
      hdr_ev₂.work_end.toNat - (cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat) <
        hdr_ev₂.aig_len.toNat) := by
    dsimp only [cfg₂, hdr_ev₂, relocateBVWorkspaceCfg, relocateBVHdr] at *
    rw [hwe1_nat, haig1_nat, hwe2_nat, haig2_nat, hc1_av]; omega
  let Q₁ : Post [i64] := fun r m' =>
    r.1 = 0#64 ∧ ∃ workOut : List UInt8, workOut.length = workInit.length ∧
      (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1) workOut ⋆ R₁) m'
  let Q₂ : Post [i64] := fun r m' =>
    r.1 = 0#64 ∧ ∃ workOut : List UInt8, workOut.length = workInit.length ∧
      (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1) workOut ⋆ R₂) m'
  by_cases hoom : hdr_ev₁.work_end.toNat < cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat ∨
      hdr_ev₁.work_end.toNat - (cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat) <
        hdr_ev₁.aig_len.toNat
  · have hoom₂ := hoom_iff.mp hoom
    obtain ⟨f₁, ⟨r₁, ⟨⟩⟩, m₁', hr₁, hrr₁, workOut₁, hwo1_len, hwo1_m⟩ :=
      bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₁ hw_ne₁ halign₁ h128
        hp_fit₁ hw_fit₁ hval hm_sub₁ hF₁ (Q := Q₁)
        (.coiPhase f_init₁ f_ev₁ m_init_sub₁ m_ev_sub₁ cfg₁ hdr_ev₁ g' ab so' aw' ht' lp'
          hinit₁ heval₁ hc1_wb hc1_av hok_ev₁ haig₁ haig₁.aig_len_eq hso_lt hne0 hne1 hm_ev₁
          (.oom hoom fun wO m' hwl _ hm' => ⟨rfl, wO, hwl,
            sep_mono_r (fun _ h => by subst h; exact hm_rest₁) hm'⟩))
    obtain ⟨f₂, ⟨r₂, ⟨⟩⟩, m₂', hr₂, hrr₂, workOut₂, hwo2_len, hwo2_m⟩ :=
      bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₂ hw_ne₂ halign₂ h128
        hp_fit₂ hw_fit₂ hval hm_sub₂ hF₂ (Q := Q₂)
        (.coiPhase f_init₂ f_ev₂ m_init_sub₂ m_ev_sub₂ cfg₂ hdr_ev₂ g' ab so' aw' ht' lp'
          hinit₂ heval₂ hc2_wb hc2_av hok_ev₂ haig₂ haig₂.aig_len_eq hso_lt hne0 hne1 hm_ev₂
          (.oom hoom₂ fun wO m' hwl _ hm' => ⟨rfl, wO, hwl,
            sep_mono_r (fun _ h => by subst h; exact hm_rest₂) hm'⟩))
    dsimp only at hrr₁ hrr₂; subst hrr₁; subst hrr₂
    exact ⟨f₁, f₂, 0#64, m₁', m₂', hr₁, hr₂, workOut₁, workOut₂, hwo1_len, hwo2_len, hwo1_m, hwo2_m,
      fun h0 => absurd h0 hfuel, fun h10 => by cases h10⟩
  · have hbd₁ : cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat + hdr_ev₁.aig_len.toNat ≤
        hdr_ev₁.work_end.toNat := by omega
    have hbd₂ : cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat + hdr_ev₂.aig_len.toNat ≤
        hdr_ev₂.work_end.toNat := by omega
    let marksPtr₁ := cfg₁.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev₁.aig_len.toNat)
    let marksPtr₂ := marksPtr₁ + δ₂
    let oM := cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * hdr_ev₁.aig_len.toNat
    have hoM_le : oM ≤ ρ₁.size 2 := by omega
    have hmptr₁_off : marksPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oM := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [marksPtr₁, oM]
      rw [bv64_add_ofNat_toNat_local (by omega), bv64_add_ofNat_toNat_local (by omega),
        haig1_nat, hc1_wb, hwb1_nat]
      omega
    have hm_mp_rel := bvBlastMemAt_store_marksPtr_reloc hvp_pre hsz1 hwb1 hwb2 hp_len hm_ev_rel
      hc1_wb (by rw [hc1_av, hinit_len]) hok_ev₁ hok_ev₂ hm_ev₁ hm_ev₂ hoM_le hmptr₁_off
    let m_mp_sub₁ := storeMem m_ev_sub₁ i64 (ρ₁.base 1 + 64#64) marksPtr₁
    let m_mp_sub₂ := storeMem m_ev_sub₂ i64 (ρ₂.base 1 + 64#64) marksPtr₂
    have hm_ev1_hdr : (bvHdrMem (ρ₁.base 1) hdr_ev₁ ⋆
        (bytes (ρ₁.base 0) progBytes ⋆
         array (t := i32) (cfg₁.work_base + 128) ab ⋆
         region (cfg₁.work_base + BitVec.ofNat 64 (128 + 4 * cfg₁.n_vars))
           (cfg₁.atom_bytes - 4 * cfg₁.n_vars) ⋆
         array (t := i32) (cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes)) so' ⋆
         region (cfg₁.work_base +
           BitVec.ofNat 64 (128 + cfg₁.atom_bytes + 4 * cfg₁.n_nodes))
           (cfg₁.slice_bytes - 4 * cfg₁.n_nodes) ⋆
         array64 cfg₁.aig_ptr aw' ⋆ array (t := i32) cfg₁.ht_ptr ht' ⋆
         array (t := i32) cfg₁.lits_ptr lp' ⋆
         region (cfg₁.lits_ptr + BitVec.ofNat 64 (4 * cfg₁.lits_cap))
           (cfg₁.lits_bytes - 4 * cfg₁.lits_cap))) m_ev_sub₁ := by
      unfold bvBlastMemAt at hm_ev₁; exact sep_cast hm_ev₁ (by ac_rfl)
    obtain ⟨_, hm_mp_sub₁⟩ := store_hdr_marks_ptr marksPtr₁ hm_ev1_hdr
    let hdr_mp₁ : BVHdrState := { hdr_ev₁ with marks_ptr := marksPtr₁ }
    have hm_mp₁_b : (bytes (ρ₁.base 0) progBytes ⋆
        bvBlastMemAt (ρ₁.base 1) cfg₁ hdr_mp₁ ab so' aw' ht' lp') m_mp_sub₁ := by
      dsimp only [m_mp_sub₁, hdr_mp₁]; unfold bvBlastMemAt; exact sep_cast hm_mp_sub₁ (by ac_rfl)
    obtain ⟨m_p1, m_b1, hu1, hd1, hm_p1, hm_b1⟩ := sep_iff.mp hm_mp₁_b
    have hok_mp₁ : BVWorkspaceOkGen false cfg₁ hdr_mp₁ ab so' aw' ht' lp' := { hok_ev₁ with }
    have haig_le_cap : hdr_ev₁.aig_len.toNat ≤ cfg₁.aig_cap := by
      rw [← hok_ev₁.aig_len_eq, haig₁.aig_len_eq]; exact haig₁.aig_len_le_cap
    obtain ⟨marks0, hms_l, hm_coi0_b⟩ := bvBlastMemAt_to_coiMemDataAt hc1_wb
      (by rw [hc1_av, hinit_len]) hwb1 (by omega) hok_mp₁ haig_le_cap (by omega) hm_b1
    have hm_coi0 : (bytes (ρ₁.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) cfg₁.aig_ptr marksPtr₁ (ρ₁.size 2) hdr_mp₁
          (aw'.take hdr_ev₁.aig_len.toNat) marks0) m_mp_sub₁ :=
      sep_iff.mpr ⟨m_p1, m_b1, hu1, hd1, hm_p1, hm_coi0_b⟩
    have hvp_post : ValidPair bvPostMarkCfg ρ₁ ρ₂ :=
      ⟨(bvPreMarkCfg_validPlacement_iff ρ₁).mp hvp_pre.valid₁,
       (bvPreMarkCfg_validPlacement_iff ρ₂).mp hvp_pre.valid₂,
       fun r hr => hvp_pre.sameSize r hr⟩
    have hfit_post : RelocMidFit bvPostMarkCfg ρ₁ :=
      (bvPreMarkCfg_midFit_iff ρ₁).mp hfit_pre
    have hmptr₁_ne : marksPtr₁ ≠ 0#64 := by
      rw [hmptr₁_off]; exact hvp_post.valid₁.add_ofNat_ne_zero (r := 2) (by decide) (by omega)
    have haig_w := aigWordsMatch_take_local haig₁.words_match haig₁.aig_len_eq
      (haig₁.aig_len_eq ▸ haig₁.aig_len_le_cap)
    have haig_l : (aw'.take hdr_ev₁.aig_len.toNat).length = hdr_mp₁.aig_len.toNat := by
      rw [List.length_take, hok_ev₁.aig_len_eq]; exact Nat.min_eq_left haig_le_cap
    have hcoi_mp2 : marksPtr₁ = cfg₁.aig_ptr +
        BitVec.ofNat 64 (8 * (aw'.take hdr_ev₁.aig_len.toNat).length) := by
      rw [haig_l]
    obtain ⟨f_coi, m_coi_sub₁, m_coi_sub₂, marks1, hcoi₁, hcoi₂, hm_coi_rel, hm1_len, _,
        hm_coi₁, _⟩ :=
      bv_coi_mark_reloc hvp_post hsz1 hfit_post (hdr₁ := hdr_mp₁)
        (m₁ := m_mp_sub₁) (m₂ := m_mp_sub₂) hm_mp_rel hp_len
        (by rw [haig1_ptr]; omega) hcoi_mp2
        (by dsimp only [hdr_mp₁] at haig_l hms_l; rw [haig_l, hms_l, haig1_ptr]; omega)
        (show hdr_mp₁.aig_ptr = cfg₁.aig_ptr from hok_ev₁.hdr_aig) rfl
        haig₁.wf (show hdr_mp₁.num_atoms.toNat = g'.A from haig₁.num_atoms_eq)
        (show hdr_mp₁.aig_len.toNat = g'.A + 1 + g'.nodes.size from haig₁.aig_len_eq)
        (Nat.lt_of_le_of_lt haig_le_cap (hok_ev₁.aig_len_eq ▸ haig₁.aig_cap_lt))
        haig_w haig_l hms_l hmptr₁_ne hm_coi0
    have hwe₁_post : hdr_mp₁.work_end = ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2) := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [hdr_mp₁]
      rw [bv64_add_ofNat_toNat_local (by omega), hwe1_end]
    obtain ⟨f_dim₁, f_dim₂, ret_dim, m_dim_sub₁, m_dim_sub₂, hdr_dim₁, hdim₁, hdim₂, _,
        ht_dim, hf_dim⟩ :=
      bv_dimacs_write_reloc hvp_post hsz1 hm_coi_rel (hdr₁ := hdr_mp₁) hne0 hp_len hwe₁_post
        (show hdr_mp₁.aig_ptr = cfg₁.aig_ptr from hok_ev₁.hdr_aig) rfl
        (by rw [haig1_ptr]; omega) hcoi_mp2
        (by dsimp only [hdr_mp₁] at haig_l hm1_len; rw [haig_l, hm1_len, haig1_ptr]; omega)
        haig₁.wf (show hdr_mp₁.num_atoms.toNat = g'.A from haig₁.num_atoms_eq)
        (show hdr_mp₁.aig_len.toNat = g'.A + 1 + g'.nodes.size from haig₁.aig_len_eq)
        (Nat.lt_of_le_of_lt haig_le_cap (hok_ev₁.aig_len_eq ▸ haig₁.aig_cap_lt))
        haig_w haig_l hm1_len hroot_lt hmptr₁_ne hm_coi₁
    have hm_mp₂_eq : m_mp_sub₂ = storeMem m_ev_sub₂ i64 (ρ₂.base 1 + 64#64)
        (cfg₂.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev₂.aig_len.toNat)) := by
      dsimp only [m_mp_sub₂, marksPtr₂, marksPtr₁, cfg₂, relocateBVWorkspaceCfg, hdr_ev₂,
        relocateBVHdr, δ₂]
      rw [bv64_add_right_comm]
    have hcoi₂' : interpFn bbCoreModule f_coi (Tseitin.fns[0])
        ⟨ρ₂.base 1, so'.getD hdr_ev₂.root_node.toNat 0#32, ()⟩ m_mp_sub₂ = .ok () m_coi_sub₂ :=
      hcoi₂
    cases ret_dim
    · obtain ⟨hm_df₁, hm_df₂⟩ := hf_dim rfl
      have hm_df₁' : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr_dim₁ ⋆
          region (ρ₁.base 1 + 128#64) (workInit.length - 128)) m_dim_sub₁ := by
        rw [hwb1, show workInit.length - 128 = ρ₁.size 2 from by omega]; exact hm_df₁
      have hm_df₂' : (bytes (ρ₂.base 0) progBytes ⋆
          bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr_dim₁ δ₀ δ₁ δ₂) ⋆
          region (ρ₂.base 1 + 128#64) (workInit.length - 128)) m_dim_sub₂ := by
        rw [hwb2, show workInit.length - 128 = ρ₂.size 2 from by omega]; exact hm_df₂
      obtain ⟨f₁, ⟨r₁, ⟨⟩⟩, m₁', hr₁, hrr₁, workOut₁, hwo1_len, hwo1_m⟩ :=
        bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₁ hw_ne₁ halign₁ h128
          hp_fit₁ hw_fit₁ hval hm_sub₁ hF₁ (Q := Q₁)
          (.coiPhase f_init₁ f_ev₁ m_init_sub₁ m_ev_sub₁ cfg₁ hdr_ev₁ g' ab so' aw' ht' lp'
            hinit₁ heval₁ hc1_wb hc1_av hok_ev₁ haig₁ haig₁.aig_len_eq hso_lt hne0 hne1 hm_ev₁
            (.dimacsFail f_coi f_dim₁ m_coi_sub₁ m_dim_sub₁ hdr_dim₁ hbd₁ hcoi₁ hdim₁ hm_df₁'
              fun wO m' hwl _ hm' => ⟨rfl, wO, hwl,
                sep_mono_r (fun _ h => by subst h; exact hm_rest₁) hm'⟩))
      obtain ⟨f₂, ⟨r₂, ⟨⟩⟩, m₂', hr₂, hrr₂, workOut₂, hwo2_len, hwo2_m⟩ :=
        bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₂ hw_ne₂ halign₂ h128
          hp_fit₂ hw_fit₂ hval hm_sub₂ hF₂ (Q := Q₂)
          (.coiPhase f_init₂ f_ev₂ m_init_sub₂ m_ev_sub₂ cfg₂ hdr_ev₂ g' ab so' aw' ht' lp'
            hinit₂ heval₂ hc2_wb hc2_av hok_ev₂ haig₂ haig₂.aig_len_eq hso_lt hne0 hne1 hm_ev₂
            (.dimacsFail f_coi f_dim₂ m_coi_sub₂ m_dim_sub₂ (relocateBVHdr hdr_dim₁ δ₀ δ₁ δ₂)
              hbd₂ (hm_mp₂_eq ▸ hcoi₂') hdim₂ hm_df₂'
              fun wO m' hwl _ hm' => ⟨rfl, wO, hwl,
                sep_mono_r (fun _ h => by subst h; exact hm_rest₂) hm'⟩))
      dsimp only at hrr₁ hrr₂; subst hrr₁; subst hrr₂
      exact ⟨f₁, f₂, 0#64, m₁', m₂', hr₁, hr₂, workOut₁, workOut₂, hwo1_len, hwo2_len,
        hwo1_m, hwo2_m, fun h0 => absurd h0 hfuel, fun h10 => by cases h10⟩
    · obtain ⟨preData, _, hds1, hds2, hdlen1, hdlen2, hdge1, hdge2, hpre1, hpre2,
          hm_dt1, hm_dt2⟩ := ht_dim rfl
      exact bv_solve_bytes_reloc_dimacs_true hnd hCore hSolveMem hvp_pre hwb1 hwb2
        hp_ne₁ hp_ne₂ hw_ne₁ hw_ne₂ halign₁ halign₂ h128 hinit_len
        hp_fit₁ hp_fit₂ hw_fit₁ hw_fit₂ hfuel hval hm_sub₁ hm_sub₂ hF₁ hF₂ hm_rest₁ hm_rest₂
        hinit₁ hinit₂ heval₁ heval₂ hc1_wb hc1_av hok_ev₁ hok_ev₂ haig₁
        hso_lt hne0 hne1 hm_ev₁ hm_ev₂ hbd₁ hbd₂ hcoi₁ (hm_mp₂_eq ▸ hcoi₂')
        hdim₁ hdim₂ hds1 hds2 hdlen1 hdlen2 hdge1 hdge2 hpre1 hpre2 hm_dt1 hm_dt2
        hKissatOverlay

public section

/-- **End-to-End Relocation Theorem for `bv_solve_bytes` (Parameterized Over Abstract Kissat
Overlay `hKissatOverlay`):**
For any supermodule `M` extending `bbCoreModule` (`hnd`, `hCore`) with `bvSolveBytesFn ∈ M.fns`,
and any two disjoint aligned buffer pairs `(progPtr₁, workPtr₁)` and `(progPtr₂, workPtr₂)` with
`progLen + workLen < 2^56` and `relocSlack = 2^40` headroom, `bv_solve_bytes` terminates on both
placements with identical return code `rOut` and `BvRelocPost`:
- `fuel = 0#64` / `bv_validate` fail / `bv_init_workspace` fail / `bv_eval_program` fail /
  COI OOM / `bv_dimacs_write` fail (`0#64`),
- `root_lit == 0` (`20#64`), `root_lit == 1` (`10#64` + `BV_TRIVIAL_SAT_MAGIC`),
- `root_lit ≥ 2`: delegates `[dstart, dstart + dlen)` DIMACS + scalar `[work + 128, dstart)`
  buffer to `hKissatOverlay` with identical `(dlen, kcap)`. -/
theorem bv_solve_bytes_reloc_of_overlay {M : Module}
    (hnd : M.namesNodup) (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    (hSolveMem : bvSolveBytesFn ∈ M.fns)
    {progPtr₁ progPtr₂ workPtr₁ workPtr₂ fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hp_ne₁ : progPtr₁ ≠ 0#64) (hp_ne₂ : progPtr₂ ≠ 0#64)
    (hw_ne₁ : workPtr₁ ≠ 0#64) (hw_ne₂ : workPtr₂ ≠ 0#64)
    (halign₁ : 64 ∣ workPtr₁.toNat) (halign₂ : 64 ∣ workPtr₂.toNat)
    (h128 : 128 ≤ workInit.length)
    (hp_fit₁ : progPtr₁.toNat + progBytes.length + relocSlack < 2 ^ 64)
    (hp_fit₂ : progPtr₂.toNat + progBytes.length + relocSlack < 2 ^ 64)
    (hw_fit₁ : workPtr₁.toNat + workInit.length + relocSlack < 2 ^ 64)
    (hw_fit₂ : workPtr₂.toNat + workInit.length + relocSlack < 2 ^ 64)
    (htot56 : progBytes.length + workInit.length < 2 ^ 56)
    (hm₁ : (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workInit ⋆ R₁) m₁)
    (hm₂ : (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workInit ⋆ R₂) m₂)
    (hKissatOverlay :
      BvKissatOverlayHyp M progPtr₁ progPtr₂ workPtr₁ workPtr₂ progBytes workInit fuel R₁ R₂) :
    ∃ (f₁ f₂ : Nat) (rOut : BitVec 64) (m₁' m₂' : Mem 64),
      interpFn M f₁ bvSolveBytesFn
        ⟨progPtr₁, BitVec.ofNat 64 progBytes.length, workPtr₁,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₁ = .ok (rOut, ()) m₁' ∧
      interpFn M f₂ bvSolveBytesFn
        ⟨progPtr₂, BitVec.ofNat 64 progBytes.length, workPtr₂,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₂ = .ok (rOut, ()) m₂' ∧
      BvRelocPost progPtr₁ progPtr₂ workPtr₁ workPtr₂ progBytes workInit fuel R₁ R₂
        rOut m₁' m₂' := by
  have hreloc : relocSlack = 2 ^ 40 := rfl
  have hp_f1 : progPtr₁.toNat + progBytes.length < 2 ^ 64 := by omega
  have hp_f2 : progPtr₂.toNat + progBytes.length < 2 ^ 64 := by omega
  have hw_f1 : workPtr₁.toNat + workInit.length < 2 ^ 64 := by omega
  have hw_f2 : workPtr₂.toNat + workInit.length < 2 ^ 64 := by omega
  by_cases hfail : fuel = 0#64 ∨ ¬ ValidBVP1 progBytes ∨
      (ValidBVP1 progBytes ∧ ¬ bvInitFitsCond progBytes workInit.length)
  · obtain ⟨f₁, wO₁, m₁', hr₁, hwl₁, hw0₁, _, hm₁'⟩ :=
      bv_solve_bytes_exec_early hnd hCore hSolveMem hp_ne₁ hw_ne₁ halign₁ h128 hp_f1 hw_f1 hm₁ hfail
    obtain ⟨f₂, wO₂, m₂', hr₂, hwl₂, hw0₂, _, hm₂'⟩ :=
      bv_solve_bytes_exec_early hnd hCore hSolveMem hp_ne₂ hw_ne₂ halign₂ h128 hp_f2 hw_f2 hm₂ hfail
    exact ⟨f₁, f₂, 0#64, m₁', m₂', hr₁, hr₂, wO₁, wO₂, hwl₁, hwl₂, hm₁', hm₂',
      fun hf0 => ⟨rfl, hw0₁ hf0, hw0₂ hf0⟩, fun h10 => by cases h10⟩
  · have hfuel : fuel ≠ 0#64 := fun h => hfail (Or.inl h)
    have hval : ValidBVP1 progBytes := Classical.byContradiction fun hn =>
      hfail (Or.inr (Or.inl hn))
    have hinit_ok : bvInitFitsCond progBytes workInit.length := Classical.byContradiction fun hn =>
      hfail (Or.inr (Or.inr ⟨hval, hn⟩))
    obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hval
    have hm1_re : ((bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workInit) ⋆ R₁) m₁ :=
      sep_cast hm₁ (by ac_rfl)
    have hm2_re : ((bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workInit) ⋆ R₂) m₂ :=
      sep_cast hm₂ (by ac_rfl)
    obtain ⟨m_sub₁, m_rest₁, hF₁, hm_sub₁, hm_rest₁⟩ := sep_split_sub hm1_re
    obtain ⟨m_sub₂, m_rest₂, hF₂, hm_sub₂, hm_rest₂⟩ := sep_split_sub hm2_re
    let ρ₁ := mkBvPlacement progPtr₁ workPtr₁ progBytes.length workInit.length
    let ρ₂ := mkBvPlacement progPtr₂ workPtr₂ progBytes.length workInit.length
    have hmax_tot : relocMaxTotalSize = 2 ^ 61 := rfl
    have hV₁ := bvPlacement_valid (.optPtr 2 true) hp_ne₁ hw_ne₁ halign₁ h128
      hp_fit₁ hw_fit₁ (by omega) (bytes_disjoint_intervals hp_f1 hw_f1 hm₁)
    have hV₂ := bvPlacement_valid (.optPtr 2 true) hp_ne₂ hw_ne₂ halign₂ h128
      hp_fit₂ hw_fit₂ (by omega) (bytes_disjoint_intervals hp_f2 hw_f2 hm₂)
    have hsz : ∀ r < bvPreMarkCfg.numRegions, ρ₁.size r = ρ₂.size r :=
      mkBvPlacement_size_eq (.optPtr 2 true)
    have hvp_pre : ValidPair bvPreMarkCfg ρ₁ ρ₂ := ⟨hV₁, hV₂, hsz⟩
    have hfit_pre := bvPlacement_midFit (.optPtr 2 true) (progPtr := progPtr₁) (workPtr := workPtr₁)
      h128 htot56
    have hinit_len : workInit.length = 128 + ρ₁.size 2 := by
      change workInit.length = 128 + (workInit.length - 128); omega
    obtain ⟨f_i₁, f_i₂, ret_i, m_i₁, m_i₂, hi₁, hi₂, hiff_i, _, hok_i⟩ :=
      bv_init_workspace_carve_reloc hvp_pre rfl rfl rfl
        (by dsimp only [ρ₁, mkBvPlacement]; exact le_refl _) hinit_len hp hm_sub₁ hm_sub₂
    have hret_it : ret_i = true := hiff_i.mpr hinit_ok
    subst hret_it
    obtain ⟨hm_i_rel, cfg₁, hdr₁, ab, so, aw, ht, lp, hc1_wb, hc1_av, hoom₁, hc2_wb, hc2_av,
        _, hinv₁, _, hm_i₁, _⟩ := hok_i rfl
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
    obtain ⟨f_ev, ret_ev, m_ev₁, m_ev₂, hev₁, hev₂, hm_ev_rel, hdr_ev₁, g', so', aw', ht', lp',
        hok_ev₁, hok_ev₂, haig₁, haig₂, _, _, hret_ev_t, hm_ev₁, hm_ev₂⟩ :=
      bv_eval_program_reloc hvp_pre rfl hfit_pre hm_i_rel
        (by dsimp only [ρ₁, mkBvPlacement]; exact le_refl _)
        (by rw [hc1_wb]; rfl) (by rw [hc1_av]; exact h128)
        (by change cfg₁.avail - 128 ≤ workInit.length - 128; omega)
        hoom₁ hinv₁ hm_i₁
    cases ret_ev
    · obtain ⟨f₁, ⟨r₁, ⟨⟩⟩, m₁', hr₁, hrr₁, workOut₁, hwo1_len, hwo1_m⟩ :=
        bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₁ hw_ne₁ halign₁ h128
          hp_f1 hw_f1 hval hm_sub₁ hF₁
          (Q := fun r m' => r.1 = 0#64 ∧ ∃ workOut : List UInt8,
            workOut.length = workInit.length ∧
            (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workOut ⋆ R₁) m')
          (.evalFail f_i₁ f_ev m_i₁ m_ev₁ cfg₁ hdr_ev₁ ab so' aw' ht' lp'
            hi₁ hev₁ hc1_wb hc1_av hok_ev₁ hm_ev₁ fun wO m' hwl _ hm' => ⟨rfl, wO, hwl,
              sep_mono_r (fun _ h => by subst h; exact hm_rest₁) hm'⟩)
      obtain ⟨f₂, ⟨r₂, ⟨⟩⟩, m₂', hr₂, hrr₂, workOut₂, hwo2_len, hwo2_m⟩ :=
        bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₂ hw_ne₂ halign₂ h128
          hp_f2 hw_f2 hval hm_sub₂ hF₂
          (Q := fun r m' => r.1 = 0#64 ∧ ∃ workOut : List UInt8,
            workOut.length = workInit.length ∧
            (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workOut ⋆ R₂) m')
          (.evalFail f_i₂ f_ev m_i₂ m_ev₂ cfg₂ (relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂)
            ab so' aw' ht' lp' hi₂ hev₂ hc2_wb hc2_av hok_ev₂ hm_ev₂
            fun wO m' hwl _ hm' => ⟨rfl, wO, hwl,
              sep_mono_r (fun _ h => by subst h; exact hm_rest₂) hm'⟩)
      dsimp only at hrr₁ hrr₂; subst hrr₁; subst hrr₂
      exact ⟨f₁, f₂, 0#64, m₁', m₂', hr₁, hr₂, workOut₁, workOut₂, hwo1_len, hwo2_len,
        hwo1_m, hwo2_m, fun h0 => absurd h0 hfuel, fun h10 => by cases h10⟩
    · obtain ⟨hoom_ev₁, _, hinv_ev₁, _⟩ := hret_ev_t rfl
      have hso_lt : hdr_ev₁.root_node.toNat < so'.length := by
        rw [hok_ev₁.so_len, hinv_ev₁.nn_eq, hinv_ev₁.root_eq]; exact hval.root_lt
      have hnd_root := hinv_ev₁.prefix_ok hoom_ev₁ hdr_ev₁.root_node.toNat
        (by rw [hinv_ev₁.nn_eq, hinv_ev₁.root_eq]; exact hval.root_lt)
      dsimp only [NodeDenotes] at hnd_root
      rw [hinv_ev₁.root_eq, hp.root_get] at hnd_root
      have hroot_lt : ((so'.getD hdr_ev₁.root_node.toNat 0#32) >>> 1).toNat <
          hdr_ev₁.aig_len.toNat := by
        rw [haig₁.aig_len_eq, hinv_ev₁.root_eq]; exact hnd_root.1
      let rootLit := so'.getD hdr_ev₁.root_node.toNat 0#32
      by_cases h0 : rootLit = 0#32
      · obtain ⟨f₁, ⟨r₁, ⟨⟩⟩, m₁', hr₁, hrr₁, workOut₁, hwo1_len, hwo1_m⟩ :=
          bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₁ hw_ne₁ halign₁ h128
            hp_f1 hw_f1 hval hm_sub₁ hF₁
            (Q := fun r m' => r.1 = 20#64 ∧ ∃ workOut : List UInt8,
              workOut.length = workInit.length ∧
              (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workOut ⋆ R₁) m')
            (.trivialUnsat f_i₁ f_ev m_i₁ m_ev₁ cfg₁ hdr_ev₁ ab so' aw' ht' lp'
              hi₁ hev₁ hc1_wb hc1_av hok_ev₁ hso_lt h0 hm_ev₁ fun wO m' hwl hm' => ⟨rfl, wO, hwl,
                sep_mono_r (fun _ h => by subst h; exact hm_rest₁) hm'⟩)
        obtain ⟨f₂, ⟨r₂, ⟨⟩⟩, m₂', hr₂, hrr₂, workOut₂, hwo2_len, hwo2_m⟩ :=
          bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₂ hw_ne₂ halign₂ h128
            hp_f2 hw_f2 hval hm_sub₂ hF₂
            (Q := fun r m' => r.1 = 20#64 ∧ ∃ workOut : List UInt8,
              workOut.length = workInit.length ∧
              (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workOut ⋆ R₂) m')
            (.trivialUnsat f_i₂ f_ev m_i₂ m_ev₂ cfg₂ (relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂)
              ab so' aw' ht' lp' hi₂ hev₂ hc2_wb hc2_av hok_ev₂ hso_lt h0 hm_ev₂
              fun wO m' hwl hm' => ⟨rfl, wO, hwl,
                sep_mono_r (fun _ h => by subst h; exact hm_rest₂) hm'⟩)
        dsimp only at hrr₁ hrr₂; subst hrr₁; subst hrr₂
        exact ⟨f₁, f₂, 20#64, m₁', m₂', hr₁, hr₂, workOut₁, workOut₂, hwo1_len, hwo2_len,
          hwo1_m, hwo2_m, fun h0 => absurd h0 hfuel, fun h10 => by cases h10⟩
      · by_cases h1 : rootLit = 1#32
        · obtain ⟨f₁, ⟨r₁, ⟨⟩⟩, m₁', hr₁, hrr₁, workOut₁, hwo1_len, hwo1_take, hwo1_m⟩ :=
            bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₁ hw_ne₁ halign₁ h128
              hp_f1 hw_f1 hval hm_sub₁ hF₁
              (Q := fun r m' => r.1 = 10#64 ∧ ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                workOut.take 8 = Int.toBytes 8 bvTrivialSatMagic.toInt ∧
                (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workOut ⋆ R₁) m')
              (.trivialSat f_i₁ f_ev m_i₁ m_ev₁ cfg₁ hdr_ev₁ ab so' aw' ht' lp'
                hi₁ hev₁ hc1_wb hc1_av hok_ev₁ hso_lt h1 hm_ev₁
                fun wO m' hwl htk hm' => ⟨rfl, wO, hwl, htk,
                  sep_mono_r (fun _ h => by subst h; exact hm_rest₁) hm'⟩)
          obtain ⟨f₂, ⟨r₂, ⟨⟩⟩, m₂', hr₂, hrr₂, workOut₂, hwo2_len, hwo2_take, hwo2_m⟩ :=
            bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₂ hw_ne₂ halign₂ h128
              hp_f2 hw_f2 hval hm_sub₂ hF₂
              (Q := fun r m' => r.1 = 10#64 ∧ ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                workOut.take 8 = Int.toBytes 8 bvTrivialSatMagic.toInt ∧
                (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workOut ⋆ R₂) m')
              (.trivialSat f_i₂ f_ev m_i₂ m_ev₂ cfg₂ (relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂)
                ab so' aw' ht' lp' hi₂ hev₂ hc2_wb hc2_av hok_ev₂ hso_lt h1 hm_ev₂
                fun wO m' hwl htk hm' => ⟨rfl, wO, hwl, htk,
                  sep_mono_r (fun _ h => by subst h; exact hm_rest₂) hm'⟩)
          dsimp only at hrr₁ hrr₂; subst hrr₁; subst hrr₂
          exact ⟨f₁, f₂, 10#64, m₁', m₂', hr₁, hr₂, workOut₁, workOut₂, hwo1_len, hwo2_len,
            hwo1_m, hwo2_m, fun h0 => absurd h0 hfuel,
            fun _ => ⟨by rw [hwo1_take, hwo2_take], Or.inl ⟨hwo1_take, hwo2_take⟩⟩⟩
        · exact bv_solve_bytes_reloc_coi_dimacs hnd hCore hSolveMem hvp_pre rfl hfit_pre rfl rfl
            hp_ne₁ hp_ne₂ hw_ne₁ hw_ne₂ halign₁ halign₂ h128 hinit_len
            (by dsimp only [ρ₁, mkBvPlacement]; exact le_refl _)
            hp_f1 hp_f2 hw_f1 hw_f2 hfuel hval hm_sub₁ hm_sub₂ hF₁ hF₂ hm_rest₁ hm_rest₂
            hi₁ hi₂ hev₁ hev₂ hm_ev_rel hc1_wb hc1_av hok_ev₁ hok_ev₂ haig₁ haig₂
            hso_lt h0 h1 hroot_lt hm_ev₁ hm_ev₂ hKissatOverlay

private theorem interpFn_bvSolveBytes_to_lit {M : Module} {f : Nat}
    {fn : Fn} (hfn : fn = ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Driver.bv_solve_bytes_body⟩)
    {args : Tup Val fn.as} {r : Tup Val fn.rs} {m m' : Mem 64}
    (hr : interpFn M f fn args m = .ok r m') :
    ∀ (args' : Tup Val [i64, i64, i64, i64, i64]) (r' : Tup Val [i64]),
      HEq args args' → HEq r r' →
      interpFn M f ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args' m = .ok r' m' := by
  subst hfn; intro args' r' ha hreq
  cases ha; cases hreq; exact hr

/-- `detOutcome` packaging of `bv_solve_bytes_reloc_of_overlay` for downstream `Bitblast.Det`. -/
theorem bv_solve_bytes_detOutcome_of_overlay {M : Module}
    (hnd : M.namesNodup) (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    (hSolveMem : bvSolveBytesFn ∈ M.fns)
    {progPtr₁ progPtr₂ workPtr₁ workPtr₂ fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hp_ne₁ : progPtr₁ ≠ 0#64) (hp_ne₂ : progPtr₂ ≠ 0#64)
    (hw_ne₁ : workPtr₁ ≠ 0#64) (hw_ne₂ : workPtr₂ ≠ 0#64)
    (halign₁ : 64 ∣ workPtr₁.toNat) (halign₂ : 64 ∣ workPtr₂.toNat)
    (h128 : 128 ≤ workInit.length)
    (hp_fit₁ : progPtr₁.toNat + progBytes.length + relocSlack < 2 ^ 64)
    (hp_fit₂ : progPtr₂.toNat + progBytes.length + relocSlack < 2 ^ 64)
    (hw_fit₁ : workPtr₁.toNat + workInit.length + relocSlack < 2 ^ 64)
    (hw_fit₂ : workPtr₂.toNat + workInit.length + relocSlack < 2 ^ 64)
    (htot56 : progBytes.length + workInit.length < 2 ^ 56)
    (hm₁ : (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workInit ⋆ R₁) m₁)
    (hm₂ : (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workInit ⋆ R₂) m₂)
    (hKissatOverlay :
      BvKissatOverlayHyp M progPtr₁ progPtr₂ workPtr₁ workPtr₂ progBytes workInit fuel R₁ R₂) :
    let args₁ : Tup Val [i64, i64, i64, i64, i64] :=
      ⟨progPtr₁, BitVec.ofNat 64 progBytes.length, workPtr₁, BitVec.ofNat 64 workInit.length,
        fuel, ()⟩
    let args₂ : Tup Val [i64, i64, i64, i64, i64] :=
      ⟨progPtr₂, BitVec.ofNat 64 progBytes.length, workPtr₂, BitVec.ofNat 64 workInit.length,
        fuel, ()⟩
    (detOutcome M ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₁ m₁).1 =
      (detOutcome M ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₂ m₂).1 ∧
    BvRelocPost progPtr₁ progPtr₂ workPtr₁ workPtr₂ progBytes workInit fuel R₁ R₂
      (detOutcome M ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₁ m₁).1.1
      (detOutcome M ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₁ m₁).2
      (detOutcome M ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₂ m₂).2 := by
  obtain ⟨f₁, f₂, rOut, m₁', m₂', hrun₁, hrun₂, hpost⟩ :=
    bv_solve_bytes_reloc_of_overlay hnd hCore hSolveMem hp_ne₁ hp_ne₂ hw_ne₁ hw_ne₂
      halign₁ halign₂ h128 hp_fit₁ hp_fit₂ hw_fit₁ hw_fit₂ htot56 hm₁ hm₂ hKissatOverlay
  have hrun₁' := interpFn_bvSolveBytes_to_lit bvSolveBytesFn_eq hrun₁ _ _ HEq.rfl HEq.rfl
  have hrun₂' := interpFn_bvSolveBytes_to_lit bvSolveBytesFn_eq hrun₂ _ _ HEq.rfl HEq.rfl
  dsimp only
  rw [detOutcome_eq_of_interpFn (fn := ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Driver.bv_solve_bytes_body⟩) hrun₁',
    detOutcome_eq_of_interpFn (fn := ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Driver.bv_solve_bytes_body⟩) hrun₂']
  exact ⟨rfl, hpost⟩

end

end LeanQbe.T.Examples.Bitblast.DetReloc