/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.DetReloc.Exec
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Det.BoundaryKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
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

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Internal.Sat Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Driver LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

/-! ## 0. Pure `Nat`, `BitVec`, & Separation Micro-Kit -/

private theorem bv64_delta2_eq_delta1 {ρ₁ ρ₂ : Placement}
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2) :
    ρ₁.delta ρ₂ 2 = ρ₁.delta ρ₂ 1 := by
  rw [Placement.delta, Placement.delta, ← hwb1, ← hwb2, BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.add_comm (-(ρ₁.base 1)) (-128#64), BitVec.add_assoc (ρ₂.base 1) 128#64 _,
    ← BitVec.add_assoc 128#64 (-128#64), BitVec.add_right_neg, BitVec.zero_add]

private theorem bv64_add_128_toNat {b1 b2 : BitVec 64} {wlen : Nat}
    (hwb : b1 + 128#64 = b2) (h128 : 128 ≤ wlen) (hfit : b1.toNat + wlen < 2 ^ 64) :
    b2.toNat = b1.toNat + 128 := by
  rw [← hwb, BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left h128 _) hfit)]

private theorem nat_sub_eq_add128 {b1 b2 ds pre : Nat}
    (hwb : b2 = b1 + 128) (hge : b2 ≤ ds) (hpre : pre = ds - b2) :
    ds - b1 = 128 + pre := by
  have hle : b1 ≤ ds := Nat.le_trans (hwb ▸ Nat.le_add_right b1 128) hge
  apply Nat.add_left_cancel (n := b1)
  rw [Nat.add_sub_of_le hle, ← Nat.add_assoc, ← hwb, hpre, Nat.add_sub_of_le hge]

private theorem nat_add_le_of_not_oom {ap al we : Nat}
    (hnot : ¬ (we < ap + 8 * al ∨ we - (ap + 8 * al) < al)) :
    ap + 8 * al + al ≤ we := by
  have hge : ap + 8 * al ≤ we := Nat.le_of_not_lt fun h => hnot (Or.inl h)
  have hle : al ≤ we - (ap + 8 * al) := Nat.le_of_not_lt fun h => hnot (Or.inr h)
  rw [Nat.add_comm (ap + 8 * al)]
  exact Nat.add_le_of_le_sub hge hle

private theorem nat_oom_iff_shift {w1 w2 a x y : Nat} :
    (w1 + a < w1 + x ∨ w1 + a - (w1 + x) < y) ↔ (w2 + a < w2 + x ∨ w2 + a - (w2 + x) < y) := by
  rw [Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_left, Nat.add_sub_add_left, Nat.add_sub_add_left]

private theorem loadWord64LE_append_left (xs ys : List UInt8) {off : Nat}
    (h : off + 8 ≤ xs.length) : loadWord64LE (xs ++ ys) off = loadWord64LE xs off := by
  unfold loadWord64LE
  rw [List.drop_append_of_le_length (Nat.le_trans (Nat.le_add_right off 8) h),
    List.take_append_of_le_length (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h)]

private theorem sep_ins2 (H A B : Mem 64 → Prop) : (H ⋆ (A ⋆ B)) = (A ⋆ H ⋆ B) := by
  rw [sep_comm A H, sep_assoc]

private theorem sep_pull4_2 (P H A D : Mem 64 → Prop) :
    (P ⋆ H ⋆ A ⋆ D) = (H ⋆ (P ⋆ A ⋆ D)) := by
  simp only [sep_assoc]; rw [sep_comm_l P H]

private theorem sep_kw_prep (H P A D : Mem 64 → Prop) :
    (H ⋆ (P ⋆ A ⋆ D)) = (H ⋆ A ⋆ (D ⋆ P)) := by
  simp only [sep_assoc]; rw [sep_comm_l P A, sep_comm P D]

private theorem sep_pull9_hdr (P H A1 A2 A3 A4 A5 A6 A7 A8 : Mem 64 → Prop) :
    (P ⋆ (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8)) =
      (H ⋆ (P ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ A8))))))))) := by
  simp only [sep_assoc]; rw [sep_comm_l P H]

private theorem bvBlastMemAt_store_marksPtr {p hp mp : BitVec 64} {progBytes : List UInt8}
    {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {m : Mem 64}
    (hm : (bytes p progBytes ⋆ bvBlastMemAt hp cfg hdr ab so aw ht lp) m) :
    (bytes p progBytes ⋆ bvBlastMemAt hp cfg { hdr with marks_ptr := mp } ab so aw ht lp)
      (storeMem m i64 (hp + 64#64) mp) := by
  unfold bvBlastMemAt at hm ⊢
  exact (sep_pull9_hdr ..).symm ▸ (store_hdr_marks_ptr mp ((sep_pull9_hdr ..) ▸ hm)).2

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
  obtain ⟨m_p, m_b, hu, hd, hm_p, hm_b⟩ := sep_iff.mp hm
  obtain ⟨dataBs, hlen, hm_d⟩ := bvBlastMemAt_to_region_bytes hok hm_b
  have hlen2 : dataBs.length = ρ.size 2 := by rw [hlen, hc_av, Nat.add_sub_cancel_left]
  have hm_3 : (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr ⋆
      bytes (ρ.base 2) dataBs) m := by
    rw [hc_wb, show (ρ.base 1 + 128 : BitVec 64) = ρ.base 2 from hwb2] at hm_d
    rw [sep_assoc]
    exact sep_iff.mpr ⟨m_p, m_b, hu, hd, hm_p, hm_d⟩
  obtain ⟨_, hH, _, hm_u, hm_d0, hm_d12⟩ := regionPart_3way_eq hV hN
    (fun _ h p hp => bytes_subset_inRegion ⟨0, by rw [Nat.zero_add]; exact hp_len, by simp⟩ h p hp)
    (fun _ h p hp => bvHdrMem_subset_inRegion (Nat.le_of_eq hsz1.symm) h p hp)
    (fun _ h p hp => bytes_subset_inRegion
      ⟨0, by rw [Nat.zero_add]; exact Nat.le_of_eq hlen2, by simp⟩ h p hp) hm_3
  have habc : (Eq (regionPart ρ 0 m) ⋆ (bvHdrMem (ρ.base 1) hdr ⋆ Eq (regionPart ρ 2 m))) m :=
    sep_iff.mpr ⟨regionPart ρ 0 m, regionPart ρ 1 m ∪ regionPart ρ 2 m, hm_u.symm, hm_d0, rfl,
      sep_iff.mpr ⟨regionPart ρ 1 m, regionPart ρ 2 m, rfl, hm_d12, hH, rfl⟩⟩
  rw [sep_comm_l]
  exact habc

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
  have hm2_p := bvBlastMemAt_to_region_parts hvp.valid₂ hsz1_2 (hsz0.symm ▸ hp_len)
    hc2_wb (hsz2.symm ▸ hc1_av) hwb2 hok₂ hm₂
  obtain ⟨hptrs_ev, _⟩ := memRel_bvHdr_extract (Or.inl rfl) hvp hsz1 hm_rel hm1_p
  let hdr₁' : BVHdrState := { hdr₁ with marks_ptr := marksPtr₁ }
  have hptrs_mp : BVHdrPtrsValid (.ptr 2 true) ρ₁ hdr₁' := {
    wb := hptrs_ev.wb, we := hptrs_ev.we, pp := hptrs_ev.pp, aig := hptrs_ev.aig,
    ht := hptrs_ev.ht, ab := hptrs_ev.ab, so := hptrs_ev.so, lp := hptrs_ev.lp,
    mp := Or.inr ⟨oM, hoM_le, hmptr₁⟩, ds := hptrs_ev.ds }
  obtain ⟨_, hm1'⟩ := store_hdr_marks_ptr marksPtr₁ hm1_p
  obtain ⟨_, hm2'⟩ := store_hdr_marks_ptr marksPtr₂ hm2_p
  have hmptr₁_ne : marksPtr₁ ≠ 0#64 :=
    hmptr₁ ▸ hvp.valid₁.add_ofNat_ne_zero (r := 2) (by rw [hN]; decide)
      (Nat.le_trans hoM_le (Nat.le_add_right _ _))
  have hrel_hdr : relocateBVHdr hdr₁' (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2) =
      { relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2) with
        marks_ptr := marksPtr₂ } := by
    dsimp only [hdr₁', relocateBVHdr, marksPtr₂, δ₂]
    rw [beq_false_of_ne hmptr₁_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact memRel_bvHdr_replace (Or.inl rfl) (Or.inr rfl) hvp hsz1 hm_rel hptrs_mp hm1_p
    ((sep_ins2 ..) ▸ hm1') (hrel_hdr.symm ▸ (sep_ins2 ..) ▸ hm2')

private theorem join_kissat_work_dbs {w p ds kcap : BitVec 64}
    {progBytes kworkOut dbs : List UInt8} {R : Mem 64 → Prop} {m' : Mem 64}
    (hds_w : ds = w + kcap) (hkl : kworkOut.length = kcap.toNat)
    (hfit : kworkOut.length + dbs.length ≤ 2 ^ 64)
    (hm' : (bytes ds dbs ⋆ bytes w kworkOut ⋆ (bytes p progBytes ⋆ R)) m') :
    (bytes p progBytes ⋆ bytes w (kworkOut ++ dbs) ⋆ R) m' := by
  have h1 : (bytes w kworkOut ⋆ bytes (w + BitVec.ofNat 64 kworkOut.length) dbs ⋆
      (bytes p progBytes ⋆ R)) m' := by
    rw [hkl, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hds_w,
      sep_comm (bytes w kworkOut) (bytes ds dbs)]
    exact hm'
  exact (sep_ins2 ..) ▸ bytes_append_join (a := w) (xs := kworkOut) (ys := dbs) hfit h1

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
  have hc2_av : cfg₂.avail = workInit.length := hc1_av
  have hN : bvPreMarkCfg.numRegions = 3 := rfl
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp_pre.sameSize 2 (by rw [hN]; decide)).symm
  have hwb1_nat := bv64_add_128_toNat hwb1 h128 hw_fit₁
  have hwb2_nat := bv64_add_128_toNat hwb2 h128 hw_fit₂
  let dstart₁ := hdr_dim₁.dimacs_start; let dstart₂ := hdr_dim₂.dimacs_start
  let kcap : BitVec 64 := dstart₁ - ρ₁.base 1
  have hd_end1 : dstart₁.toNat + dbs.length = (ρ₁.base 1).toNat + workInit.length := by
    dsimp only [dstart₁]; rw [hds1, hwb1_nat, hinit_len, Nat.add_assoc]
  have hd_end2 : dstart₂.toNat + dbs.length = (ρ₂.base 1).toNat + workInit.length := by
    dsimp only [dstart₂, hdr_dim₂]; rw [hds2, hwb2_nat, hsz2, hinit_len, Nat.add_assoc]
  have hds_ge1 : (ρ₁.base 1 + 128#64).toNat ≤ dstart₁.toNat := hwb1.symm ▸ hdge1
  have hds_ge2 : (ρ₂.base 1 + 128#64).toNat ≤ dstart₂.toNat := hwb2.symm ▸ hdge2
  have h1_le_ds1 : (ρ₁.base 1).toNat ≤ dstart₁.toNat :=
    Nat.le_trans (hwb1_nat ▸ Nat.le_add_right _ 128) hdge1
  have hkcap_sub1 : kcap.toNat = dstart₁.toNat - (ρ₁.base 1).toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1_le_ds1)
  have hkcap_toNat : kcap.toNat = 128 + preData.length :=
    hkcap_sub1.trans (nat_sub_eq_add128 hwb1_nat hdge1 hpre1)
  have hkcap_eq2 : kcap = dstart₂ - ρ₂.base 1 := by
    apply BitVec.eq_of_toNat_eq
    have h2 : (ρ₂.base 1).toNat ≤ dstart₂.toNat :=
      Nat.le_trans (hwb2_nat ▸ Nat.le_add_right _ 128) hdge2
    rw [hkcap_toNat, BitVec.toNat_sub_of_le (BitVec.le_def.mpr h2),
      nat_sub_eq_add128 hwb2_nat hdge2 hpre2]
  have hdstart1_eq : dstart₁ = ρ₁.base 1 + kcap := by
    dsimp only [kcap]; rw [BitVec.add_comm, bv64_sub_add_cancel]
  have hdstart2_eq : dstart₂ = ρ₂.base 1 + kcap := by
    rw [hkcap_eq2, BitVec.add_comm, bv64_sub_add_cancel]
  have hkdl_nat : kcap.toNat + dbs.length = workInit.length :=
    Nat.add_left_cancel (n := (ρ₁.base 1).toNat) (by
      rw [← Nat.add_assoc, hkcap_sub1, Nat.add_sub_of_le h1_le_ds1, hd_end1])
  have hm_dt1' : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr_dim₁ ⋆
      bytes (ρ₁.base 1 + 128#64) preData ⋆ bytes dstart₁ dbs) m_dim_sub₁ := hwb1.symm ▸ hm_dt1
  have hm_dt2' : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr_dim₂ ⋆
      bytes (ρ₂.base 1 + 128#64) preData ⋆ bytes dstart₂ dbs) m_dim_sub₂ := hwb2.symm ▸ hm_dt2
  let m_k_sub₁ := storeMem m_dim_sub₁ i64 (ρ₁.base 1) 0#64
  let m_k_sub₂ := storeMem m_dim_sub₂ i64 (ρ₂.base 1) 0#64
  obtain ⟨_, hm_k1⟩ := store_hdr_work_base 0#64 ((sep_pull4_2 ..) ▸ hm_dt1')
  obtain ⟨_, hm_k2⟩ := store_hdr_work_base 0#64 ((sep_pull4_2 ..) ▸ hm_dt2')
  let hdr_k₁ := { hdr_dim₁ with work_base := 0#64 }
  let hdr_k₂ := { hdr_dim₂ with work_base := 0#64 }
  let kwork₁ := bvHdrBytes hdr_k₁ ++ preData
  let kwork₂ := bvHdrBytes hdr_k₂ ++ preData
  have hjoin_kw : ∀ {w p : BitVec 64} {hdr_k : BVHdrState} {ds : BitVec 64} {mk : Mem 64},
      (bvHdrMem w hdr_k ⋆
        (bytes p progBytes ⋆ bytes (w + 128#64) preData ⋆ bytes ds dbs)) mk →
      (bytes ds dbs ⋆ bytes w (bvHdrBytes hdr_k ++ preData) ⋆ bytes p progBytes) mk := by
    intro w p hdr_k ds mk hmk
    have hmk' : (bytes w (bvHdrBytes hdr_k) ⋆
        bytes (w + BitVec.ofNat 64 (bvHdrBytes hdr_k).length) preData ⋆
        (bytes ds dbs ⋆ bytes p progBytes)) mk := by
      rw [bvHdrBytes_length, show BitVec.ofNat 64 128 = 128#64 from rfl]
      exact (sep_kw_prep ..) ▸ sep_mono (fun _ h => (bvHdrMem_iff_bytes w hdr_k _).mp h) hmk
    have hj := bytes_append_join (a := w) (xs := bvHdrBytes hdr_k) (ys := preData)
      (by rw [bvHdrBytes_length, ← hkcap_toNat]; exact Nat.le_of_lt kcap.isLt) hmk'
    exact (sep_ins2 ..) ▸ hj
  have hm_kw_sub₁ := hjoin_kw hm_k1
  have hm_kw_sub₂ := hjoin_kw hm_k2
  have hmk_disj : ∀ {w p : BitVec 64} {kwork : List UInt8} {ds : BitVec 64}
      {m_sub m_k_sub m_rest : Mem 64},
      kwork.length = kcap.toNat → ds = w + kcap → w.toNat + workInit.length < 2 ^ 64 →
      (bytes p progBytes ⋆ bytes w workInit) m_sub →
      (bytes ds dbs ⋆ bytes w kwork ⋆ bytes p progBytes) m_k_sub →
      m_sub ∩ m_rest = ∅ → m_k_sub ∩ m_rest = ∅ := by
    intro w p kwork ds m_sub m_k_sub m_rest hkl hds_w hwf hm_s hm_ks hd
    have h1 : (bytes w kwork ⋆ bytes (w + BitVec.ofNat 64 kwork.length) dbs ⋆
        bytes p progBytes) m_k_sub := by
      rw [hkl, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hds_w,
        sep_comm (bytes w kwork) (bytes ds dbs)]
      exact hm_ks
    have hks' := bytes_append_join (a := w) (xs := kwork) (ys := dbs)
      (by rw [hkl, hkdl_nat]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwf)) h1
    exact bytes2_disjoint_of_init (by rw [List.length_append, hkl, hkdl_nat]) rfl
      ((sep_comm (bytes p progBytes) (bytes w workInit)) ▸ hm_s) hks' hd
  obtain ⟨_, _, hmu1, hmd1, rfl, rfl⟩ := sep_iff.mp hF₁
  obtain ⟨_, _, hmu2, hmd2, rfl, rfl⟩ := sep_iff.mp hF₂
  have hkw1_len : kwork₁.length = kcap.toNat := by
    rw [List.length_append, bvHdrBytes_length, hkcap_toNat]
  have hkw2_len : kwork₂.length = kcap.toNat := by
    rw [List.length_append, bvHdrBytes_length, hkcap_toNat]
  have hd_k1 := hmk_disj hkw1_len hdstart1_eq hw_fit₁ hm_sub₁ hm_kw_sub₁ hmd1
  have hd_k2 := hmk_disj hkw2_len hdstart2_eq hw_fit₂ hm_sub₂ hm_kw_sub₂ hmd2
  let m_k₁ := m_k_sub₁ ∪ m_rest₁; let m_k₂ := m_k_sub₂ ∪ m_rest₂
  have hmk_ov : ∀ {p w ds : BitVec 64} {kwork : List UInt8} {R : Mem 64 → Prop}
      {mk mr : Mem 64}, (bytes ds dbs ⋆ bytes w kwork ⋆ bytes p progBytes) mk →
      mk ∩ mr = ∅ → R mr →
      (bytes ds dbs ⋆ bytes w kwork ⋆ (bytes p progBytes ⋆ R)) (mk ∪ mr) :=
    fun hkw hd hr => by
      have h1 := eq_frame_extract hkw (sep_iff.mpr ⟨_, _, rfl, hd, rfl, rfl⟩)
      rw [sep_assoc] at h1
      exact sep_mono_r (fun _ h => by
        obtain ⟨m_a, m_b, hu, hd', hma, rfl⟩ := sep_iff.mp h
        exact sep_iff.mpr ⟨m_a, _, hu, hd', hma, hr⟩) h1
  have hm_k₁_ov := hmk_ov hm_kw_sub₁ hd_k1 hm_rest₁
  have hm_k₂_ov := hmk_ov hm_kw_sub₂ hd_k2 hm_rest₂
  have hkw_eq : ∀ off, 2304 ≤ off → off < kcap.toNat → kwork₁[off]? = kwork₂[off]? :=
      fun off hge _ => by
    have h128_1 := bvHdrBytes_length hdr_k₁; have h128_2 := bvHdrBytes_length hdr_k₂
    rw [List.getElem?_append_right (h128_1.symm ▸ Nat.le_trans (by decide : 128 ≤ 2304) hge),
      List.getElem?_append_right (h128_2.symm ▸ Nat.le_trans (by decide : 128 ≤ 2304) hge),
      h128_1, h128_2]
  obtain ⟨fuelK₁, fuelK₂, rK, kworkOut₁, kworkOut₂, m₁_fin, m₂_fin,
      hK_sig, hrunK₁, hrunK₂, hkwo1_len, hkwo2_len, hm_fin₁, hm_fin₂, hK_lt, hK_10⟩ :=
    hKissatOverlay dstart₁ dstart₂ (BitVec.ofNat 64 dbs.length) kcap dbs kwork₁ kwork₂ m_k₁ m_k₂
      rfl (Nat.le_of_lt_succ (hdlen1 ▸ hdr_dim₁.dimacs_len.isLt))
      (hkcap_toNat ▸ Nat.le_add_right 128 preData.length) hkdl_nat
      hdstart1_eq hdstart2_eq hkw1_len hkw2_len hkw_eq hm_k₁_ov hm_k₂_ov
  have hfit_fin1 : kworkOut₁.length + dbs.length ≤ 2 ^ 64 := by
    rw [hkwo1_len, hkdl_nat]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hw_fit₁)
  have hfit_fin2 : kworkOut₂.length + dbs.length ≤ 2 ^ 64 := by
    rw [hkwo2_len, hkdl_nat]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hw_fit₂)
  have hm_fin1_w := join_kissat_work_dbs hdstart1_eq hkwo1_len hfit_fin1 hm_fin₁
  have hm_fin2_w := join_kissat_work_dbs hdstart2_eq hkwo2_len hfit_fin2 hm_fin₂
  have hF₁_orig : (Eq m_sub₁ ⋆ Eq m_rest₁) m₁ := sep_iff.mpr ⟨m_sub₁, m_rest₁, hmu1, hmd1, rfl, rfl⟩
  have hF₂_orig : (Eq m_sub₂ ⋆ Eq m_rest₂) m₂ := sep_iff.mpr ⟨m_sub₂, m_rest₂, hmu2, hmd2, rfl, rfl⟩
  obtain ⟨f₁, ⟨r₁, ⟨⟩⟩, m₁', hr₁, hrr₁, hm1'_eq⟩ :=
    bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₁ hw_ne₁ halign₁ h128
      hp_fit₁ hw_fit₁ hval hm_sub₁ hF₁_orig (Q := fun r m' => r.1 = rK ∧ m' = m₁_fin)
      (.coiPhase f_init₁ f_ev₁ m_init_sub₁ m_ev_sub₁ cfg₁ hdr_ev₁ g' ab so' aw' ht' lp'
        hinit₁ heval₁ hc1_wb hc1_av hok_ev₁ haig₁ haig₁.aig_len_eq hso_lt hne0 hne1 hm_ev₁
        (.kissatCall f_coi f_dim₁ fuelK₁ m_coi_sub₁ m_dim_sub₁ m₁_fin hdr_dim₁ preData dbs
          dstart₁ kcap rK hbd₁ hcoi₁ hdim₁ rfl rfl hdlen1 hd_end1 hds_ge1 (hwb1.symm ▸ hpre1)
          hm_dt1' hK_sig (fun mk hFk => by
            have huniq := eq_sep_eq_unique hFk
              (sep_iff.mpr ⟨m_k_sub₁, m_rest₁, rfl, hd_k1, rfl, rfl⟩)
            rw [union_eq] at huniq; rwa [← huniq]) ⟨rfl, rfl⟩))
  have haig₂ : AigInv hdr_ev₂ g' aw' ht' := { haig₁ with }
  obtain ⟨f₂, ⟨r₂, ⟨⟩⟩, m₂', hr₂, hrr₂, hm2'_eq⟩ :=
    bv_solve_bytes_exec_post_init hnd hCore hSolveMem hfuel hp_ne₂ hw_ne₂ halign₂ h128
      hp_fit₂ hw_fit₂ hval hm_sub₂ hF₂_orig (Q := fun r m' => r.1 = rK ∧ m' = m₂_fin)
      (.coiPhase f_init₂ f_ev₂ m_init_sub₂ m_ev_sub₂ cfg₂ hdr_ev₂ g' ab so' aw' ht' lp'
        hinit₂ heval₂ hc2_wb hc2_av hok_ev₂ haig₂ haig₂.aig_len_eq hso_lt hne0 hne1 hm_ev₂
        (.kissatCall f_coi f_dim₂ fuelK₂ m_coi_sub₂ m_dim_sub₂ m₂_fin hdr_dim₂ preData dbs
          dstart₂ kcap rK hbd₂ hcoi₂ hdim₂ rfl hkcap_eq2 hdlen2 hd_end2 hds_ge2 (hwb2.symm ▸ hpre2)
          hm_dt2' hK_sig (fun mk hFk => by
            have huniq := eq_sep_eq_unique hFk
              (sep_iff.mpr ⟨m_k_sub₂, m_rest₂, rfl, hd_k2, rfl, rfl⟩)
            rw [union_eq] at huniq; rwa [← huniq]) ⟨rfl, rfl⟩))
  dsimp only at hrr₁ hrr₂ hm1'_eq hm2'_eq
  rw [hrr₁, hm1'_eq] at hr₁; rw [hrr₂, hm2'_eq] at hr₂
  refine ⟨f₁, f₂, rK, m₁_fin, m₂_fin, hr₁, hr₂, kworkOut₁ ++ dbs, kworkOut₂ ++ dbs,
    by rw [List.length_append, hkwo1_len]; exact hkdl_nat,
    by rw [List.length_append, hkwo2_len]; exact hkdl_nat,
    hm_fin1_w, hm_fin2_w, fun h0 => absurd h0 hfuel, fun h10 => ?_⟩
  have hk3456 : 3456 ≤ kcap.toNat := Classical.byContradiction fun hlt => by
    have hc := (hK_lt (Nat.lt_of_not_ge hlt)).1; rw [h10] at hc; cases hc
  obtain ⟨h_0_2304, h_2304_2312, h_3456_kcap, _, hvals_ge, hvals⟩ := hK_10 h10
  have htake8 : (kworkOut₁ ++ dbs).take 8 = (kworkOut₂ ++ dbs).take 8 := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < 8
    · have hi1 : i < kworkOut₁.length :=
        hkwo1_len ▸ Nat.lt_of_lt_of_le hi (Nat.le_trans (by decide : 8 ≤ 3456) hk3456)
      have hi2 : i < kworkOut₂.length :=
        hkwo2_len ▸ Nat.lt_of_lt_of_le hi (Nat.le_trans (by decide : 8 ≤ 3456) hk3456)
      simp only [List.getElem?_take, hi, ↓reduceIte,
        List.getElem?_append_left hi1, List.getElem?_append_left hi2]
      exact h_0_2304 i (Nat.lt_trans hi (by decide))
    · simp only [List.getElem?_take, hi, ↓reduceIte]
  refine ⟨htake8, Or.inr ⟨kcap.toNat, dbs, hk3456, hkdl_nat,
    fun off hoff => by
      rw [List.getElem?_append_left (hkwo1_len ▸ Nat.lt_of_lt_of_le hoff
            (Nat.le_trans (by decide : 2304 ≤ 3456) hk3456)),
          List.getElem?_append_left (hkwo2_len ▸ Nat.lt_of_lt_of_le hoff
            (Nat.le_trans (by decide : 2304 ≤ 3456) hk3456))]
      exact h_0_2304 off hoff,
    fun off h1 h2 => by
      rw [List.getElem?_append_left (hkwo1_len ▸ Nat.lt_of_lt_of_le h2
            (Nat.le_trans (by decide : 2312 ≤ 3456) hk3456)),
          List.getElem?_append_left (hkwo2_len ▸ Nat.lt_of_lt_of_le h2
            (Nat.le_trans (by decide : 2312 ≤ 3456) hk3456))]
      exact h_2304_2312 off h1 h2,
    fun off h1 h2 => by
      rw [List.getElem?_append_left (hkwo1_len ▸ h2), List.getElem?_append_left (hkwo2_len ▸ h2)]
      exact h_3456_kcap off h1 h2,
    fun off h1 _ => by
      rw [List.getElem?_append_right (hkwo1_len ▸ h1), List.getElem?_append_right (hkwo2_len ▸ h1),
        hkwo1_len, hkwo2_len],
    by rw [List.length_append, hkwo1_len]
       exact Nat.le_trans (by decide : 2376 ≤ 3456) (Nat.le_trans hk3456 (Nat.le_add_right _ _)),
    by rw [loadWord64LE_append_left kworkOut₁ dbs
          (hkwo1_len ▸ Nat.le_trans (by decide : 2368 + 8 ≤ 3456) hk3456)]; exact hvals_ge,
    by rw [loadWord64LE_append_left kworkOut₁ dbs
            (hkwo1_len ▸ Nat.le_trans (by decide : 2368 + 8 ≤ 3456) hk3456),
          loadWord64LE_append_left kworkOut₂ dbs
            (hkwo2_len ▸ Nat.le_trans (by decide : 2368 + 8 ≤ 3456) hk3456)]; exact hvals⟩⟩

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
  have hc2_av : cfg₂.avail = workInit.length := hc1_av
  have hN : bvPreMarkCfg.numRegions = 3 := rfl
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp_pre.sameSize 2 (by rw [hN]; decide)).symm
  have hfit1_2 : (ρ₁.base 2).toNat + ρ₁.size 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hvp_pre.valid₁.fits 2 (by rw [hN]; decide))
  obtain ⟨_, _, haig1_nat, _, _, _, hwe1_nat⟩ :=
    bv_marksPtr_bounds hok_ev₁ haig₁ haig₁.aig_len_eq (hc1_wb ▸ hc1_av ▸ hw_fit₁)
  obtain ⟨_, _, haig2_nat, _, _, _, hwe2_nat⟩ :=
    bv_marksPtr_bounds hok_ev₂ haig₂ haig₂.aig_len_eq (hc2_wb ▸ hc2_av ▸ hw_fit₂)
  have hwb1_nat := bv64_add_128_toNat hwb1 h128 hw_fit₁
  have haig1_ptr : cfg₁.aig_ptr.toNat = (ρ₁.base 2).toNat + cfg₁.atom_bytes + cfg₁.slice_bytes := by
    rw [haig1_nat, hc1_wb, hwb1_nat]
  have hwe1_end : hdr_ev₁.work_end.toNat = (ρ₁.base 2).toNat + ρ₁.size 2 := by
    rw [hwe1_nat, hc1_wb, hc1_av, hinit_len, hwb1_nat, Nat.add_assoc]
  have hoom_iff : (hdr_ev₁.work_end.toNat < cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat ∨
      hdr_ev₁.work_end.toNat - (cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat) <
        hdr_ev₁.aig_len.toNat) ↔
      (hdr_ev₂.work_end.toNat < cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat ∨
      hdr_ev₂.work_end.toNat - (cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat) <
        hdr_ev₂.aig_len.toNat) := by
    rw [hwe1_nat, haig1_nat, hwe2_nat, haig2_nat]
    dsimp only [cfg₂, hdr_ev₂, relocateBVWorkspaceCfg, relocateBVHdr]
    simp only [Nat.add_assoc]
    exact nat_oom_iff_shift
  let Q₁ : Post [i64] := fun r m' => r.1 = 0#64 ∧ ∃ workOut : List UInt8,
    workOut.length = workInit.length ∧
      (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1) workOut ⋆ R₁) m'
  let Q₂ : Post [i64] := fun r m' => r.1 = 0#64 ∧ ∃ workOut : List UInt8,
    workOut.length = workInit.length ∧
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
        hdr_ev₁.work_end.toNat := nat_add_le_of_not_oom hoom
    have hbd₂ : cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat + hdr_ev₂.aig_len.toNat ≤
        hdr_ev₂.work_end.toNat := nat_add_le_of_not_oom fun h => hoom (hoom_iff.mpr h)
    let marksPtr₁ := cfg₁.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev₁.aig_len.toNat)
    let marksPtr₂ := marksPtr₁ + δ₂
    let oM := cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * hdr_ev₁.aig_len.toNat
    have hoM_all : oM + hdr_ev₁.aig_len.toNat ≤ ρ₁.size 2 := by
      apply Nat.le_of_add_le_add_left (a := (ρ₁.base 2).toNat)
      have h1 := hbd₁; rw [haig1_ptr, hwe1_end] at h1
      simpa only [oM, Nat.add_assoc] using h1
    have hoM_le : oM ≤ ρ₁.size 2 := Nat.le_trans (Nat.le_add_right _ _) hoM_all
    have hmptr₁_off : marksPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oM := by
      apply BitVec.eq_of_toNat_eq; dsimp only [marksPtr₁, oM]
      have h1 : cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hbd₁) (hwe1_end ▸ hfit1_2)
      have h2 : (ρ₁.base 2).toNat + (cfg₁.atom_bytes + cfg₁.slice_bytes +
          8 * hdr_ev₁.aig_len.toNat) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hoM_le _) hfit1_2
      rw [bv64_add_ofNat_toNat_local h1, bv64_add_ofNat_toNat_local h2, haig1_ptr]
      simp only [Nat.add_assoc]
    have hm_mp_rel := bvBlastMemAt_store_marksPtr_reloc hvp_pre hsz1 hwb1 hwb2 hp_len hm_ev_rel
      hc1_wb (hc1_av.trans hinit_len) hok_ev₁ hok_ev₂ hm_ev₁ hm_ev₂ hoM_le hmptr₁_off
    let m_mp_sub₁ := storeMem m_ev_sub₁ i64 (ρ₁.base 1 + 64#64) marksPtr₁
    let m_mp_sub₂ := storeMem m_ev_sub₂ i64 (ρ₂.base 1 + 64#64) marksPtr₂
    let hdr_mp₁ : BVHdrState := { hdr_ev₁ with marks_ptr := marksPtr₁ }
    have hm_mp₁_b : (bytes (ρ₁.base 0) progBytes ⋆
        bvBlastMemAt (ρ₁.base 1) cfg₁ hdr_mp₁ ab so' aw' ht' lp') m_mp_sub₁ :=
      bvBlastMemAt_store_marksPtr hm_ev₁
    obtain ⟨m_p1, m_b1, hu1, hd1, hm_p1, hm_b1⟩ := sep_iff.mp hm_mp₁_b
    have hok_mp₁ : BVWorkspaceOkGen false cfg₁ hdr_mp₁ ab so' aw' ht' lp' := { hok_ev₁ with }
    have haig_le_cap : hdr_ev₁.aig_len.toNat ≤ cfg₁.aig_cap := by
      rw [← hok_ev₁.aig_len_eq, haig₁.aig_len_eq]; exact haig₁.aig_len_le_cap
    have hcoi_fit : 128 + cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * hdr_ev₁.aig_len.toNat +
        hdr_ev₁.aig_len.toNat ≤ cfg₁.avail := by
      rw [hc1_av, hinit_len]; simp only [Nat.add_assoc]
      exact Nat.add_le_add_left (by simpa only [oM, Nat.add_assoc] using hoM_all) 128
    obtain ⟨marks0, hms_l, hm_coi0_b⟩ := bvBlastMemAt_to_coiMemDataAt hc1_wb
      (hc1_av.trans hinit_len) hwb1 hfit1_2 hok_mp₁ haig_le_cap hcoi_fit hm_b1
    have hm_coi0 : (bytes (ρ₁.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) cfg₁.aig_ptr marksPtr₁ (ρ₁.size 2) hdr_mp₁
          (aw'.take hdr_ev₁.aig_len.toNat) marks0) m_mp_sub₁ :=
      sep_iff.mpr ⟨m_p1, m_b1, hu1, hd1, hm_p1, hm_coi0_b⟩
    have hvp_post : ValidPair bvPostMarkCfg ρ₁ ρ₂ :=
      ⟨(bvPreMarkCfg_validPlacement_iff ρ₁).mp hvp_pre.valid₁,
       (bvPreMarkCfg_validPlacement_iff ρ₂).mp hvp_pre.valid₂, fun r hr => hvp_pre.sameSize r hr⟩
    have hfit_post : RelocMidFit bvPostMarkCfg ρ₁ := (bvPreMarkCfg_midFit_iff ρ₁).mp hfit_pre
    have hmptr₁_ne : marksPtr₁ ≠ 0#64 :=
      hmptr₁_off ▸ hvp_post.valid₁.add_ofNat_ne_zero (r := 2) (by decide)
        (Nat.le_trans hoM_le (Nat.le_add_right _ _))
    have haig_w := aigWordsMatch_take_local haig₁.words_match haig₁.aig_len_eq
      (haig₁.aig_len_eq ▸ haig₁.aig_len_le_cap)
    have haig_l : (aw'.take hdr_ev₁.aig_len.toNat).length = hdr_mp₁.aig_len.toNat := by
      rw [List.length_take, hok_ev₁.aig_len_eq]; exact Nat.min_eq_left haig_le_cap
    have hcoi_mp2 : marksPtr₁ = cfg₁.aig_ptr +
        BitVec.ofNat 64 (8 * (aw'.take hdr_ev₁.aig_len.toNat).length) := by rw [haig_l]
    have haig_ge2 : (ρ₁.base 2).toNat ≤ cfg₁.aig_ptr.toNat := by
      rw [haig1_ptr, Nat.add_assoc]; exact Nat.le_add_right _ _
    obtain ⟨f_coi, m_coi_sub₁, m_coi_sub₂, marks1, hcoi₁, hcoi₂, hm_coi_rel, hm1_len, _,
        hm_coi₁, _⟩ :=
      bv_coi_mark_reloc hvp_post hsz1 hfit_post (hdr₁ := hdr_mp₁)
        (m₁ := m_mp_sub₁) (m₂ := m_mp_sub₂)
        hm_mp_rel hp_len haig_ge2 hcoi_mp2
        (by rw [haig_l, hms_l, ← hwe1_end]; exact hbd₁)
        (show hdr_mp₁.aig_ptr = cfg₁.aig_ptr from hok_ev₁.hdr_aig) rfl haig₁.wf
        (show hdr_mp₁.num_atoms.toNat = g'.A from haig₁.num_atoms_eq)
        (show hdr_mp₁.aig_len.toNat = g'.A + 1 + g'.nodes.size from haig₁.aig_len_eq)
        (Nat.lt_of_le_of_lt haig_le_cap (hok_ev₁.aig_len_eq ▸ haig₁.aig_cap_lt))
        haig_w haig_l hms_l hmptr₁_ne hm_coi0
    have hwe₁_post : hdr_mp₁.work_end = ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2) := by
      apply BitVec.eq_of_toNat_eq; dsimp only [hdr_mp₁]
      rw [bv64_add_ofNat_toNat_local hfit1_2, hwe1_end]
    obtain ⟨f_dim₁, f_dim₂, ret_dim, m_dim_sub₁, m_dim_sub₂, hdr_dim₁, hdim₁, hdim₂, _,
        ht_dim, hf_dim⟩ :=
      bv_dimacs_write_reloc hvp_post hsz1 hm_coi_rel (hdr₁ := hdr_mp₁) hne0 hp_len hwe₁_post
        (show hdr_mp₁.aig_ptr = cfg₁.aig_ptr from hok_ev₁.hdr_aig) rfl haig_ge2 hcoi_mp2
        (by rw [haig_l, hm1_len, ← hwe1_end]; exact hbd₁)
        haig₁.wf (show hdr_mp₁.num_atoms.toNat = g'.A from haig₁.num_atoms_eq)
        (show hdr_mp₁.aig_len.toNat = g'.A + 1 + g'.nodes.size from haig₁.aig_len_eq)
        (Nat.lt_of_le_of_lt haig_le_cap (hok_ev₁.aig_len_eq ▸ haig₁.aig_cap_lt))
        haig_w haig_l hm1_len hroot_lt hmptr₁_ne hm_coi₁
    have hm_mp₂_eq : m_mp_sub₂ = storeMem m_ev_sub₂ i64 (ρ₂.base 1 + 64#64)
        (cfg₂.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev₂.aig_len.toNat)) := by
      dsimp only [m_mp_sub₂, marksPtr₂, marksPtr₁, cfg₂, relocateBVWorkspaceCfg, hdr_ev₂,
        relocateBVHdr, δ₂]; rw [bv64_add_right_comm]
    have hcoi₂' : interpFn bbCoreModule f_coi (Tseitin.fns[0])
        ⟨ρ₂.base 1, so'.getD hdr_ev₂.root_node.toNat 0#32, ()⟩ m_mp_sub₂ = .ok () m_coi_sub₂ :=
      hcoi₂
    cases ret_dim
    · obtain ⟨hm_df₁, hm_df₂⟩ := hf_dim rfl
      have hsub1 : workInit.length - 128 = ρ₁.size 2 := by
        rw [hinit_len, Nat.add_sub_cancel_left]
      have hm_df₁' : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr_dim₁ ⋆
          region (ρ₁.base 1 + 128#64) (workInit.length - 128)) m_dim_sub₁ := by
        rw [hwb1, hsub1]; exact hm_df₁
      have hm_df₂' : (bytes (ρ₂.base 0) progBytes ⋆
          bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr_dim₁ δ₀ δ₁ δ₂) ⋆
          region (ρ₂.base 1 + 128#64) (workInit.length - 128)) m_dim_sub₂ := by
        rw [hwb2, hsub1, ← hsz2]; exact hm_df₂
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
  have hp_f1 : progPtr₁.toNat + progBytes.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hp_fit₁
  have hp_f2 : progPtr₂.toNat + progBytes.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hp_fit₂
  have hw_f1 : workPtr₁.toNat + workInit.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hw_fit₁
  have hw_f2 : workPtr₂.toNat + workInit.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hw_fit₂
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
    obtain ⟨m_sub₁, m_rest₁, hF₁, hm_sub₁, hm_rest₁⟩ := sep_split_sub hm₁
    obtain ⟨m_sub₂, m_rest₂, hF₂, hm_sub₂, hm_rest₂⟩ := sep_split_sub hm₂
    let ρ₁ := mkBvPlacement progPtr₁ workPtr₁ progBytes.length workInit.length
    let ρ₂ := mkBvPlacement progPtr₂ workPtr₂ progBytes.length workInit.length
    have htot_lt : progBytes.length + workInit.length < relocMaxTotalSize :=
      Nat.lt_trans htot56 (by decide)
    have hV₁ := bvPlacement_valid (.optPtr 2 true) hp_ne₁ hw_ne₁ halign₁ h128
      hp_fit₁ hw_fit₁ htot_lt (bytes_disjoint_intervals hp_f1 hw_f1 hm₁)
    have hV₂ := bvPlacement_valid (.optPtr 2 true) hp_ne₂ hw_ne₂ halign₂ h128
      hp_fit₂ hw_fit₂ htot_lt (bytes_disjoint_intervals hp_f2 hw_f2 hm₂)
    have hvp_pre : ValidPair bvPreMarkCfg ρ₁ ρ₂ :=
      ⟨hV₁, hV₂, mkBvPlacement_size_eq (.optPtr 2 true)⟩
    have hfit_pre := bvPlacement_midFit (.optPtr 2 true) (progPtr := progPtr₁) (workPtr := workPtr₁)
      h128 htot56
    have hinit_len : workInit.length = 128 + ρ₁.size 2 := (Nat.add_sub_of_le h128).symm
    obtain ⟨f_i₁, f_i₂, ret_i, m_i₁, m_i₂, hi₁, hi₂, hiff_i, _, hok_i⟩ :=
      bv_init_workspace_carve_reloc hvp_pre rfl rfl rfl (Nat.le_refl _) hinit_len hp hm_sub₁ hm_sub₂
    have hret_it : ret_i = true := hiff_i.mpr hinit_ok
    subst hret_it
    obtain ⟨hm_i_rel, cfg₁, hdr₁, ab, so, aw, ht, lp, hc1_wb, hc1_av, hoom₁, hc2_wb, hc2_av,
        _, hinv₁, _, hm_i₁, _⟩ := hok_i rfl
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
    obtain ⟨f_ev, ret_ev, m_ev₁, m_ev₂, hev₁, hev₂, hm_ev_rel, hdr_ev₁, g', so', aw', ht', lp',
        hok_ev₁, hok_ev₂, haig₁, haig₂, _, _, hret_ev_t, hm_ev₁, hm_ev₂⟩ :=
      bv_eval_program_reloc hvp_pre rfl hfit_pre hm_i_rel (Nat.le_refl _)
        (by rw [hc1_wb]; rfl) (by rw [hc1_av]; exact h128)
        (by change cfg₁.avail - 128 ≤ workInit.length - 128; rw [hc1_av]; exact Nat.le_refl _)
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
            hp_ne₁ hp_ne₂ hw_ne₁ hw_ne₂ halign₁ halign₂ h128 hinit_len (Nat.le_refl _)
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
