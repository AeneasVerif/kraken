/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocBoundary
public import LeanQbe.T.Examples.Bitblast.DetReloc.Cfg
public import LeanQbe.T.Examples.Bitblast.DetReloc.Check
public import LeanQbe.T.Examples.Bitblast.DetReloc.CoreEnv
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
public import LeanQbe.T.Examples.Bitblast.Spec.Aig
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dimacs_write
public import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace_bytes
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.FlatLemmas
import Kraken.Separation
import Kraken.Mem

/-!
# Bitblast 3-Region Placements & `BVHdr` Algebra (`Bitblast.DetReloc.Placement`)

Completes PR-3b Part 1 cleanly atop `leanqbe/main`:
1. `mkBvPlacement`, `bvPlacement_valid`, `bvPlacement_midFit`, `MemShift`, `relocateBVHdr`,
   `memRel_bvHdr_{extract,replace}`, `memRel_bvBlast_transfer`, `memRel_bvCoi_transfer`, and
   `memRel_upgrade_marksPtr`.
2. `bv_init_workspace_carve_reloc`: exact cross-region carve determinism for `bv_init_workspace`.
3. `bv_eval_program_{reloc,calleeBoundary}`, `bv_coi_mark_{reloc,calleeBoundary}`, and
   `bv_dimacs_write_{reloc,calleeBoundary}` (`root ≠ 0#32`).
4. `bv_solve_bytes_reloc_of_overlay`: end-to-end relocation theorem parameterized over an abstract
   Kissat overlay (`hKissatOverlay`, zero external proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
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

/-! ## 1. 3-Region Placements & `BVHdr` Algebra -/

@[expose] public section

def mkBvPlacement (progPtr workPtr : BitVec 64) (progLen workLen : Nat) : Placement :=
  { base := fun r => match r with
      | 0 => progPtr
      | 1 => workPtr
      | 2 => workPtr + 128#64
      | _ => 0#64
    size := fun r => match r with
      | 0 => progLen
      | 1 => 128
      | 2 => workLen - 128
      | _ => 0 }

def relocateBVHdr (s : BVHdrState) (δ₀ δ₁ δ₂ : BitVec 64) : BVHdrState :=
  { s with
    work_base := s.work_base + δ₁
    work_end := s.work_end + δ₂
    prog_ptr := s.prog_ptr + δ₀
    aig_ptr := s.aig_ptr + δ₂
    ht_ptr := s.ht_ptr + δ₂
    atom_base_ptr := s.atom_base_ptr + δ₂
    slice_off_ptr := s.slice_off_ptr + δ₂
    lits_ptr := s.lits_ptr + δ₂
    marks_ptr := if s.marks_ptr == 0#64 then 0#64 else s.marks_ptr + δ₂
    dimacs_start := if s.dimacs_start == 0#64 then 0#64 else s.dimacs_start + δ₂ }

def relocateBVWorkspaceCfg (cfg : BVWorkspaceCfg) (δ₂ : BitVec 64) : BVWorkspaceCfg :=
  { cfg with
    work_base := cfg.work_base + δ₂
    aig_ptr := cfg.aig_ptr + δ₂
    ht_ptr := cfg.ht_ptr + δ₂
    lits_ptr := cfg.lits_ptr + δ₂ }

def bvHdrBytes (s : BVHdrState) : List UInt8 :=
  bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s

def MemShift (δ : BitVec 64) (m₁ m₂ : Mem 64) : Prop :=
  ∀ p : BitVec 64, m₂.get? (p + δ) = m₁.get? p

def regionPart (ρ : Placement) (r : RegionId) (m : Mem 64) : Mem 64 :=
  m.filter fun k _ => decide ((k - ρ.base r).toNat < ρ.size r)

/-- All `10` pointer fields of `BVHdrState` fit cleanly within `ρ`'s regions (`sl = 0`). -/
structure BVHdrPtrsValid (mc : CellKind) (ρ : Placement) (s : BVHdrState) : Prop where
  wb : ∃ o ≤ ρ.size 1, s.work_base = ρ.base 1 + BitVec.ofNat 64 o
  we : ∃ o ≤ ρ.size 2, s.work_end = ρ.base 2 + BitVec.ofNat 64 o
  pp : ∃ o ≤ ρ.size 0, s.prog_ptr = ρ.base 0 + BitVec.ofNat 64 o
  aig : ∃ o ≤ ρ.size 2, s.aig_ptr = ρ.base 2 + BitVec.ofNat 64 o
  ht : ∃ o ≤ ρ.size 2, s.ht_ptr = ρ.base 2 + BitVec.ofNat 64 o
  ab : ∃ o ≤ ρ.size 2, s.atom_base_ptr = ρ.base 2 + BitVec.ofNat 64 o
  so : ∃ o ≤ ρ.size 2, s.slice_off_ptr = ρ.base 2 + BitVec.ofNat 64 o
  lp : ∃ o ≤ ρ.size 2, s.lits_ptr = ρ.base 2 + BitVec.ofNat 64 o
  mp : (mc = .optPtr 2 true ∧ s.marks_ptr = 0#64) ∨
       (∃ o ≤ ρ.size 2, s.marks_ptr = ρ.base 2 + BitVec.ofNat 64 o)
  ds : s.dimacs_start = 0#64 ∨ ∃ o ≤ ρ.size 2, s.dimacs_start = ρ.base 2 + BitVec.ofNat 64 o

end

public section

theorem bv64_add_right_comm (a b c : BitVec 64) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

theorem bv64_add_sub_cancel (a b : BitVec 64) : a + b - b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

theorem bv64_sub_add_cancel (a b : BitVec 64) : a - b + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]

theorem bv64_add_sub_cancel_left (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, bv64_add_sub_cancel]

theorem bv64_delta_sub_base (a b p : BitVec 64) : p + (b - a) - b = p - a := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.add_comm b (-a), ← BitVec.add_assoc p (-a) b, BitVec.add_assoc (p + -a) b (-b),
    BitVec.add_right_neg, BitVec.add_zero]

theorem bvPreMarkCfg_validPlacement_iff (ρ : Placement) :
    ValidPlacement bvPreMarkCfg ρ ↔ ValidPlacement bvPostMarkCfg ρ := by
  have hal : ∀ r, bvPreMarkCfg.alignLog2 r = bvPostMarkCfg.alignLog2 r := fun r => by
    match r with | 0 | 1 | 2 | _ + 3 => rfl
  constructor <;> intro hV <;> exact {
    nonnull := hV.nonnull
    alignBound := fun r hr => hal r ▸ hV.alignBound r hr
    aligned := fun r hr => hal r ▸ hV.aligned r hr
    structSize := fun r hr sd hsd => by
      match r with
      | 0 => cases hsd
      | 1 =>
        have h1 : _ := hV.structSize 1 hr _ rfl
        cases hsd; exact h1
      | 2 => cases hsd
    fits := hV.fits
    totalSize := hV.totalSize
    disjoint := hV.disjoint }

theorem bvPreMarkCfg_midFit_iff (ρ : Placement) :
    RelocMidFit bvPreMarkCfg ρ ↔ RelocMidFit bvPostMarkCfg ρ := by
  simp only [RelocMidFit, bvPreMarkCfg, bvPostMarkCfg, mkBvRelocCfg,
    RelocCfg.numRegions, RelocCfg.maxAlignLog2, totalRegionSize]
  rfl

theorem bytes_disjoint_intervals {a b : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (_hfitA : a.toNat + xs.length < 2 ^ 64) (_hfitB : b.toNat + ys.length < 2 ^ 64)
    (hm : (bytes a xs ⋆ bytes b ys ⋆ R) m) :
    ∀ p, (∃ o < xs.length, p = a + BitVec.ofNat 64 o) →
      ¬ (∃ o < ys.length, p = b + BitVec.ofNat 64 o) := by
  obtain ⟨m12, _, _, _, hm12, _⟩ := sep_iff.mp hm
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp hm12
  change xs.At a = m1 at h1; change ys.At b = m2 at h2
  subst h1; subst h2
  rintro p ⟨o1, ho1, rfl⟩ ⟨o2, ho2, heq⟩
  have hm1 : a + BitVec.ofNat 64 o1 ∈ xs.At a :=
    (mem_At_iff xs a _).mpr ⟨o1, ho1, rfl⟩
  have hm2 : a + BitVec.ofNat 64 o1 ∈ ys.At b := by
    rw [heq]; exact (mem_At_iff ys b _).mpr ⟨o2, ho2, rfl⟩
  have hbot := eq_empty_iff_forall_not_mem.mp hd12 (a + BitVec.ofNat 64 o1)
  rw [inter_eq, mem_inter_iff] at hbot
  exact hbot ⟨hm1, hm2⟩

private theorem bv64_add_128_ofNat (w : BitVec 64) (o : Nat) (ho : w.toNat + 128 + o < 2 ^ 64) :
    (w + 128#64) + BitVec.ofNat 64 o = w + BitVec.ofNat 64 (128 + o) := by
  apply BitVec.eq_of_toNat_eq
  have h128 : (128#64 : BitVec 64).toNat = 128 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, h128,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : w.toNat + 128 < 2 ^ 64),
    Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (by omega : 128 + o < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem bvPlacement_valid (mc : CellKind) {progPtr workPtr : BitVec 64} {progLen workLen : Nat}
    (hp_ne : progPtr ≠ 0#64) (hw_ne : workPtr ≠ 0#64) (halign : 64 ∣ workPtr.toNat)
    (h128 : 128 ≤ workLen)
    (hp_fit : progPtr.toNat + progLen + relocSlack < 2 ^ 64)
    (hw_fit : workPtr.toNat + workLen + relocSlack < 2 ^ 64)
    (htot : progLen + workLen < relocMaxTotalSize)
    (hdisj : ∀ p, (∃ o < progLen, p = progPtr + BitVec.ofNat 64 o) →
      ¬ (∃ o < workLen, p = workPtr + BitVec.ofNat 64 o)) :
    ValidPlacement (mkBvRelocCfg mc) (mkBvPlacement progPtr workPtr progLen workLen) := by
  have hw2_toNat : (workPtr + 128#64).toNat = workPtr.toNat + 128 := by
    rw [BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hw2_ne : workPtr + 128#64 ≠ 0#64 := fun h => by
    have h0 := congrArg BitVec.toNat h
    rw [hw2_toNat, BitVec.toNat_zero] at h0
    omega
  refine {
    nonnull := fun r hr => by
      match r with
      | 0 => exact hp_ne
      | 1 => exact hw_ne
      | 2 => exact hw2_ne
    alignBound := fun r hr => by
      match r with
      | 0 | 1 | 2 =>
        simp [mkBvRelocCfg, RelocCfg.alignLog2, RelocCfg.regionSpec, listGet?]
    aligned := fun r hr => by
      match r with
      | 0 => simp [mkBvRelocCfg, RelocCfg.alignLog2, RelocCfg.regionSpec, listGet?]
      | 1 => simpa [mkBvRelocCfg, RelocCfg.alignLog2, RelocCfg.regionSpec,
          mkBvPlacement, listGet?] using halign
      | 2 =>
        simp only [mkBvRelocCfg, RelocCfg.alignLog2, RelocCfg.regionSpec,
          mkBvPlacement, listGet?, Option.getD_some]
        rw [hw2_toNat]
        exact Nat.dvd_add halign (by decide)
    structSize := fun r hr sd hsd => by
      match r with
      | 0 => simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      | 1 =>
        simp only [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?,
          Option.getD_some, Option.some.injEq] at hsd
        subst hsd; simp [bvHdrDesc, mkBvPlacement]
      | 2 => simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
    fits := fun r hr => by
      match r with
      | 0 => exact hp_fit
      | 1 => simp only [mkBvPlacement]; omega
      | 2 => simp only [mkBvPlacement]; rw [hw2_toNat]; omega
    totalSize := by
      simp only [totalRegionSize, mkBvRelocCfg, RelocCfg.numRegions, List.length_cons,
        List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
        mkBvPlacement]
      omega
    disjoint := fun r₁ hr₁ r₂ hr₂ hne p hp1 hp2 => by
      have hk1 := hdisj p
      have hnum : (mkBvRelocCfg mc).numRegions = 3 := rfl
      rw [hnum] at hr₁ hr₂
      rcases (by omega : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2) with rfl | rfl | rfl <;>
        rcases (by omega : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2) with rfl | rfl | rfl
      · exact hne rfl
      · rcases hp1 with ⟨o1, ho1, rfl⟩; rcases hp2 with ⟨o2, ho2, heq⟩
        simp only [mkBvPlacement] at ho2 heq
        exact hk1 ⟨o1, ho1, rfl⟩ ⟨o2, by omega, heq⟩
      · rcases hp1 with ⟨o1, ho1, rfl⟩; rcases hp2 with ⟨o2, ho2, heq⟩
        simp only [mkBvPlacement] at ho2 heq
        have hlt2 : workPtr.toNat + 128 + o2 < 2 ^ 64 := by omega
        rw [bv64_add_128_ofNat workPtr o2 hlt2] at heq
        exact hk1 ⟨o1, ho1, rfl⟩ ⟨128 + o2, by omega, heq⟩
      · rcases hp1 with ⟨o1, ho1, rfl⟩; rcases hp2 with ⟨o2, ho2, heq⟩
        simp only [mkBvPlacement] at ho1 ho2 heq hk1
        exact hk1 ⟨o2, by omega, heq⟩ ⟨o1, by omega, rfl⟩
      · exact hne rfl
      · rcases hp1 with ⟨o1, ho1, rfl⟩; rcases hp2 with ⟨o2, ho2, heq⟩
        simp only [mkBvPlacement] at ho1 ho2 heq
        have hlt2 : workPtr.toNat + 128 + o2 < 2 ^ 64 := by omega
        rw [bv64_add_128_ofNat workPtr o2 hlt2] at heq
        have hto := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
        omega
      · rcases hp1 with ⟨o1, ho1, rfl⟩; rcases hp2 with ⟨o2, ho2, heq⟩
        simp only [mkBvPlacement] at ho1 ho2 heq hk1
        have hlt1 : workPtr.toNat + 128 + o1 < 2 ^ 64 := by omega
        exact hk1 ⟨o2, by omega, heq⟩ ⟨128 + o1, by omega,
          bv64_add_128_ofNat workPtr o1 hlt1⟩
      · rcases hp1 with ⟨o1, ho1, rfl⟩; rcases hp2 with ⟨o2, ho2, heq⟩
        simp only [mkBvPlacement] at ho1 ho2 heq
        have hlt1 : workPtr.toNat + 128 + o1 < 2 ^ 64 := by omega
        rw [bv64_add_128_ofNat workPtr o1 hlt1] at heq
        have hto := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
        omega
      · exact hne rfl }

theorem bvPlacement_midFit (mc : CellKind) {progPtr workPtr : BitVec 64} {progLen workLen : Nat}
    (h128 : 128 ≤ workLen) (htot56 : progLen + workLen < 2 ^ 56) :
    RelocMidFit (mkBvRelocCfg mc) (mkBvPlacement progPtr workPtr progLen workLen) := by
  dsimp only [RelocMidFit]
  have hN : (mkBvRelocCfg mc).numRegions = 3 := rfl
  have hA : 2 ^ (mkBvRelocCfg mc).maxAlignLog2 = 64 := rfl
  have hT : totalRegionSize (mkBvRelocCfg mc) (mkBvPlacement progPtr workPtr progLen workLen) =
      progLen + workLen := by
    simp only [totalRegionSize, mkBvRelocCfg, RelocCfg.numRegions, List.length_cons,
      List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, mkBvPlacement]
    omega
  rw [hN, hA, hT]
  have hreloc : relocSlack = 2 ^ 40 := rfl
  omega

/-! ## 2. `MemShift`, `BVHdr` Byte Extraction/Replacement, and Workspace Transfer -/

theorem mem_regionPart_iff {cfg : RelocCfg} {ρ : Placement} (hV : ValidPlacement cfg ρ)
    {r : RegionId} (hr : r < cfg.numRegions) {m : Mem 64} {k : BitVec 64} :
    k ∈ regionPart ρ r m ↔ inRegion ρ r k ∧ k ∈ m := by
  have hfit := hV.fits r hr
  simp only [regionPart, Std.ExtHashMap.mem_filter, Std.ExtHashMap.getKey_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hk, hlt⟩
    refine ⟨⟨(k - ρ.base r).toNat, hlt, ?_⟩, hk⟩
    rw [show BitVec.ofNat 64 (k - ρ.base r).toNat = k - ρ.base r from
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (k - ρ.base r).isLt])]
    rw [BitVec.add_comm, bv64_sub_add_cancel]
  · rintro ⟨⟨off, hoff, rfl⟩, hk⟩
    refine ⟨hk, ?_⟩
    rw [bv64_add_sub_cancel_left]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hoff

theorem memRel_regionPart_shift {mc : CellKind} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair (mkBvRelocCfg mc) ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel (mkBvRelocCfg mc) ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr_scal : r = 0 ∨ r = 2) :
    MemShift (ρ₁.delta ρ₂ r) (regionPart ρ₁ r m₁) (regionPart ρ₂ r m₂) := by
  have hr : r < (mkBvRelocCfg mc).numRegions := by
    rcases hr_scal with rfl | rfl <;> simp [mkBvRelocCfg, RelocCfg.numRegions]
  have hsc : ∀ off, (mkBvRelocCfg mc).isScalarByte r off = true := fun off => by
    rcases hr_scal with rfl | rfl <;> rfl
  intro p
  change (regionPart ρ₂ r m₂)[p + ρ₁.delta ρ₂ r]? = (regionPart ρ₁ r m₁)[p]?
  simp only [regionPart, Std.ExtHashMap.getElem?_filter, Std.ExtHashMap.getKey_eq]
  have hsz := hvp.sameSize r hr
  have heq : p + ρ₁.delta ρ₂ r - ρ₂.base r = p - ρ₁.base r :=
    bv64_delta_sub_base (ρ₁.base r) (ρ₂.base r) p
  rw [heq, ← hsz]
  by_cases hin : (p - ρ₁.base r).toNat < ρ₁.size r
  · let off := (p - ρ₁.base r).toNat
    have hp1 : p = ρ₁.base r + BitVec.ofNat 64 off := by
      dsimp only [off]
      rw [show BitVec.ofNat 64 (p - ρ₁.base r).toNat = p - ρ₁.base r from
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (p - ρ₁.base r).isLt]),
        BitVec.add_comm, bv64_sub_add_cancel]
    have hp2 : p + ρ₁.delta ρ₂ r = ρ₂.base r + BitVec.ofNat 64 off := by
      rw [hp1, bv64_add_right_comm, Placement.base_add_delta]
    have hs := hm.scalarBytes r hr off hin (hsc off)
    have hs' : m₁[ρ₁.base r + BitVec.ofNat 64 off]? = m₂[ρ₂.base r + BitVec.ofNat 64 off]? := hs
    rw [← hp1, ← hp2] at hs'
    simp only [hin, decide_true]
    cases hm2 : m₂[p + ρ₁.delta ρ₂ r]? <;> cases hm1 : m₁[p]? <;> simp_all
  · simp only [hin, decide_false]
    cases m₂[p + ρ₁.delta ρ₂ r]? <;> cases m₁[p]? <;> rfl

theorem MemShift.sep {δ : BitVec 64} {m₁ m₂ : Mem 64} (hsh : MemShift δ m₁ m₂)
    {P₁ Q₁ P₂ Q₂ : Mem 64 → Prop}
    (hP : ∀ a₁ a₂, MemShift δ a₁ a₂ → P₁ a₁ → P₂ a₂)
    (hQ : ∀ b₁ b₂, MemShift δ b₁ b₂ → Q₁ b₁ → Q₂ b₂)
    (hm : (P₁ ⋆ Q₁) m₁) : (P₂ ⋆ Q₂) m₂ := by
  obtain ⟨a₁, b₁, hu, hd, ha, hb⟩ := sep_iff.mp hm
  let a₂ : Mem 64 := m₂.filter fun k _ => decide (k - δ ∈ a₁)
  let b₂ : Mem 64 := m₂.filter fun k _ => decide (k - δ ∉ a₁)
  have hua : a₂.union b₂ = m₂ := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [union_eq, getElem?_union]
    simp only [a₂, b₂, getElem?_filter, getKey_eq]
    by_cases hk : k - δ ∈ a₁ <;> cases hm₂ : m₂[k]? <;> simp [hk]
  have hda : a₂.inter b₂ = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro k
    rw [inter_eq, mem_inter_iff]
    simp only [a₂, b₂, mem_filter, getKey_eq, decide_eq_true_eq]
    rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact h2 h1
  have hsha : MemShift δ a₁ a₂ := fun p => by
    change a₂[p + δ]? = a₁[p]?
    have hsp := hsh p
    change m₂[p + δ]? = m₁[p]? at hsp
    simp only [a₂, getElem?_filter, getKey_eq, bv64_add_sub_cancel]
    rw [hsp, ← hu]
    by_cases hp : p ∈ a₁
    · have hnb : p ∉ b₁ := fun hpb =>
        (eq_empty_iff_forall_not_mem.mp hd p) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp, hpb⟩)
      simp only [hp, decide_true, union_eq, getElem?_union, getElem?_eq_none hnb]
      cases a₁[p]? <;> rfl
    · simp only [hp, decide_false]
      rw [getElem?_eq_none hp]
      cases (a₁.union b₁)[p]? <;> rfl
  have hshb : MemShift δ b₁ b₂ := fun p => by
    change b₂[p + δ]? = b₁[p]?
    have hsp := hsh p
    change m₂[p + δ]? = m₁[p]? at hsp
    simp only [b₂, getElem?_filter, getKey_eq, bv64_add_sub_cancel]
    rw [hsp, ← hu]
    by_cases hp : p ∈ a₁
    · have hnb : p ∉ b₁ := fun hpb =>
        (eq_empty_iff_forall_not_mem.mp hd p) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp, hpb⟩)
      simp only [hp, not_true_eq_false, decide_false, getElem?_eq_none hnb]
      cases (a₁.union b₁)[p]? <;> rfl
    · simp only [hp, not_false_eq_true, decide_true, union_eq, getElem?_union,
        getElem?_eq_none hp]
      cases b₁[p]? <;> rfl
  exact sep_iff.mpr ⟨a₂, b₂, hua, hda, hP a₁ a₂ hsha ha, hQ b₁ b₂ hshb hb⟩

theorem MemShift.bytes_shift {δ a : BitVec 64} {bs : List UInt8} (hlen : bs.length ≤ 2 ^ 64)
    {m₁ m₂ : Mem 64} (hsh : MemShift δ m₁ m₂) (hm : bytes a bs m₁) :
    bytes (a + δ) bs m₂ := by
  change bs.At a = m₁ at hm; subst hm
  change bs.At (a + δ) = m₂
  symm
  apply Std.ExtHashMap.ext_getElem?; intro p
  have hsp := hsh (p - δ)
  rw [bv64_sub_add_cancel] at hsp
  change m₂[p]? = (bs.At a)[p - δ]? at hsp
  rw [hsp]
  by_cases hp : p ∈ bs.At (a + δ)
  · obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs (a + δ) p).mp hp
    have hsub : (a + δ) + BitVec.ofNat 64 i - δ = a + BitVec.ofNat 64 i := by
      rw [bv64_add_right_comm, bv64_add_sub_cancel]
    rw [hsub, ← get?_eq_getElem?, ← get?_eq_getElem?,
      get?_At_idx bs a i (Nat.lt_of_lt_of_le hi hlen) hlen,
      get?_At_idx bs (a + δ) i (Nat.lt_of_lt_of_le hi hlen) hlen]
  · have hnot : p - δ ∉ bs.At a := fun h => hp <| by
      obtain ⟨i, hi, heq⟩ := (mem_At_iff bs a (p - δ)).mp h
      refine (mem_At_iff bs (a + δ) p).mpr ⟨i, hi, ?_⟩
      rw [← bv64_sub_add_cancel p δ, heq, bv64_add_right_comm]
    rw [getElem?_eq_none hp, getElem?_eq_none hnot]

theorem MemShift.region {δ a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64)
    {m₁ m₂ : Mem 64} (hsh : MemShift δ m₁ m₂) (hm : region a n m₁) :
    region (a + δ) n m₂ := by
  obtain ⟨bs, rfl, hbs⟩ := hm
  exact ⟨bs, rfl, (hsh.bytes_shift hn hbs.symm).symm⟩

theorem MemShift.array {t : Ty} {δ a : BitVec 64} {xs : List (Val t)}
    (hn : t.bytes * xs.length ≤ 2 ^ 64)
    {m₁ m₂ : Mem 64} (hsh : MemShift δ m₁ m₂) (hm : array a xs m₁) :
    array (a + δ) xs m₂ := by
  have hb := array_eq_bytesOf a xs hn hm
  have hlen : (bytesOf xs).length ≤ 2 ^ 64 := by rw [bytesOf_length]; exact hn
  have h2 : bytes (a + δ) (bytesOf xs) m₂ := hsh.bytes_shift hlen hb.symm
  change (bytesOf xs).At (a + δ) = m₂ at h2
  rw [← h2]
  exact array_bytes (a + δ) xs hn

theorem MemShift.array64 {δ a : BitVec 64} {xs : List (BitVec 64)}
    (hn : 8 * xs.length ≤ 2 ^ 64)
    {m₁ m₂ : Mem 64} (hsh : MemShift δ m₁ m₂) (hm : array64 a xs m₁) :
    array64 (a + δ) xs m₂ := by
  rw [array64_eq_array] at hm ⊢
  exact hsh.array (t := i64) hn hm

theorem memShift_bytes_same {a b : BitVec 64} {bs : List UInt8} (hlen : bs.length ≤ 2 ^ 64) :
    MemShift (b - a) (bs.At a) (bs.At b) := fun p => by
  have hb : a + (b - a) = b := by rw [BitVec.add_comm, bv64_sub_add_cancel]
  by_cases hp : p ∈ bs.At a
  · obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs a p).mp hp
    have hi64 : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi hlen
    have hba : a + BitVec.ofNat 64 i + (b - a) = b + BitVec.ofNat 64 i := by
      rw [bv64_add_right_comm, hb]
    change (bs.At b).get? _ = (bs.At a).get? _
    rw [hba, get?_At_idx bs b i hi64 hlen, get?_At_idx bs a i hi64 hlen]
  · have hnp : p + (b - a) ∉ bs.At b := fun h => hp <| by
      obtain ⟨i, hi, heq⟩ := (mem_At_iff bs b _).mp h
      refine (mem_At_iff bs a p).mpr ⟨i, hi, ?_⟩
      have hba : p = b + BitVec.ofNat 64 i - (b - a) := by rw [← heq, bv64_add_sub_cancel]
      have hcancel : b + -(b - a) = a := by
        rw [BitVec.neg_sub, ← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]
      rw [hba, BitVec.sub_eq_add_neg, bv64_add_right_comm, hcancel]
    change (bs.At b).get? _ = (bs.At a).get? _
    rw [get?_eq_getElem?, get?_eq_getElem?,
      getElem?_eq_none hnp, getElem?_eq_none hp]

theorem bvHdrBytes_length (s : BVHdrState) : (bvHdrBytes s).length = 128 := by
  have hb64 : i64.bytes = 8 := rfl
  have hb32 : i32.bytes = 4 := rfl
  simp [bvHdrBytes, bytesOf_length, BVHdrState.u64s, BVHdrState.u32s, hb64, hb32]

theorem bvHdrMem_iff_bytes (h : BitVec 64) (s : BVHdrState) (m : Mem 64) :
    bvHdrMem h s m ↔ bytes h (bvHdrBytes s) m := by
  let u64b := bytesOf (t := i64) s.u64s
  let u32b := bytesOf (t := i32) s.u32s
  have hb64 : i64.bytes = 8 := rfl
  have hb32 : i32.bytes = 4 := rfl
  have h64 : u64b.length = 80 := by simp [u64b, bytesOf_length, BVHdrState.u64s, hb64]
  have h32 : u32b.length = 48 := by simp [u32b, bytesOf_length, BVHdrState.u32s, hb32]
  have h80 : (h + 80#64) = h + BitVec.ofNat 64 u64b.length := by rw [h64]
  have he := eq_append_At h u64b u32b (by omega)
  rw [← h80] at he
  constructor
  · intro hm
    rw [bvHdrMem, array64_eq_array] at hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    have hm1 := array_eq_bytesOf (t := i64) h s.u64s (by simp [BVHdrState.u64s, hb64]) h1
    have hm2 := array_eq_bytesOf (t := i32) (h + 80#64) s.u32s
      (by simp [BVHdrState.u32s, hb32]) h2
    have hsep : (Eq (u64b.At h) ⋆ Eq (u32b.At (h + 80#64))) (m1 ∪ m2) :=
      sep_iff.mpr ⟨m1, m2, rfl, hd, hm1.symm, hm2.symm⟩
    rw [← he] at hsep
    change (u64b ++ u32b).At h = m1 ∪ m2
    exact hsep
  · intro hm
    have hm' : Eq ((u64b ++ u32b).At h) m := hm
    rw [he] at hm'
    obtain ⟨m1, m2, rfl, hd, hm1, hm2⟩ := sep_iff.mp hm'
    rw [bvHdrMem, array64_eq_array]
    refine sep_iff.mpr ⟨m1, m2, rfl, hd, ?_, ?_⟩
    · change u64b.At h = m1 at hm1
      rw [← hm1]; exact array_bytes (t := i64) h s.u64s (by simp [BVHdrState.u64s, hb64])
    · change u32b.At (h + 80#64) = m2 at hm2
      rw [← hm2]; change array (t := i32) (h + 80#64) s.u32s (u32b.At (h + 80#64))
      exact array_bytes (t := i32) (h + 80#64) s.u32s (by simp [BVHdrState.u32s, hb32])

theorem relocateBVHdr_u32s (s : BVHdrState) (δ₀ δ₁ δ₂ : BitVec 64) :
    (relocateBVHdr s δ₀ δ₁ δ₂).u32s = s.u32s := rfl

private theorem bytesOf_i64_getElem? : ∀ (xs : List (BitVec 64)) (q j : Nat),
    (hq : q < xs.length) → j < 8 →
    (bytesOf (t := i64) xs)[8 * q + j]? = (Int.toBytes 8 (xs[q]'hq).toInt)[j]?
  | [], q, _, hq, _ => by simp at hq
  | x :: xs, 0, j, _, hj => by
    have hx : Int.toBytes i64.bytes ((toBits i64 x).setWidth (8 * i64.bytes)).toInt =
        Int.toBytes 8 x.toInt := rfl
    have h0 : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length 8 _
    simp only [bytesOf, List.flatMap_cons, hx, Nat.mul_zero, Nat.zero_add,
      List.getElem?_append_left (by omega : j < (Int.toBytes 8 x.toInt).length)]
    rfl
  | x :: xs, q + 1, j, hq, hj => by
    have hx : Int.toBytes i64.bytes ((toBits i64 x).setWidth (8 * i64.bytes)).toInt =
        Int.toBytes 8 x.toInt := rfl
    have h0 : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length 8 _
    simp only [bytesOf, List.flatMap_cons, hx]
    rw [List.getElem?_append_right (by omega)]
    rw [h0, show 8 * (q + 1) + j - 8 = 8 * q + j by omega]
    exact bytesOf_i64_getElem? xs q j (by simpa using hq) hj

theorem bvHdrBytes_getElem?_lt80 (s : BVHdrState) {off : Nat} (hoff : off < 80) :
    (bvHdrBytes s)[off]? = (Int.toBytes 8 (s.u64s[off / 8]'(by
      simp [BVHdrState.u64s]; omega)).toInt)[off % 8]? := by
  have hb64 : i64.bytes = 8 := rfl
  have h64 : (bytesOf (t := i64) s.u64s).length = 80 := by
    simp [bytesOf_length, BVHdrState.u64s, hb64]
  rw [bvHdrBytes, List.getElem?_append_left (by omega)]
  have hdiv : 8 * (off / 8) + off % 8 = off := Nat.div_add_mod off 8
  have := bytesOf_i64_getElem? s.u64s (off / 8) (off % 8) (by simp [BVHdrState.u64s]; omega)
    (Nat.mod_lt _ (by decide))
  simpa [hdiv] using this

theorem bvHdrBytes_getElem?_ge80 (s : BVHdrState) {off : Nat} (h1 : 80 ≤ off)
    (h2 : off < 128) :
    (bvHdrBytes s)[off]? = (bytesOf (t := i32) s.u32s)[off - 80]? := by
  have hb64 : i64.bytes = 8 := rfl
  have h64 : (bytesOf (t := i64) s.u64s).length = 80 := by
    simp [bytesOf_length, BVHdrState.u64s, hb64]
  rw [bvHdrBytes, List.getElem?_append_right (by omega), h64]

theorem mem_inRegion_of_inDom {cfg : RelocCfg} {ρ : Placement} (hV : ValidPlacement cfg ρ)
    (hN : cfg.numRegions = 3) {m : Mem 64} (hdom : ∀ p, (m.get? p).isSome → inDom cfg ρ p) :
    (m = regionPart ρ 0 m ∪ (regionPart ρ 1 m ∪ regionPart ρ 2 m)) ∧
    (regionPart ρ 0 m ∩ (regionPart ρ 1 m ∪ regionPart ρ 2 m) = ∅) ∧
    (regionPart ρ 1 m ∩ regionPart ρ 2 m = ∅) ∧
    (∀ r < 3, ∀ p ∈ regionPart ρ r m, inRegion ρ r p) := by
  have hin : ∀ r < 3, ∀ p ∈ regionPart ρ r m, inRegion ρ r p := fun r hr p hp => by
    simp only [regionPart, mem_filter, getKey_eq, decide_eq_true_eq] at hp
    refine ⟨(p - ρ.base r).toNat, hp.2, ?_⟩
    rw [show BitVec.ofNat 64 (p - ρ.base r).toNat = p - ρ.base r from
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (p - ρ.base r).isLt])]
    rw [BitVec.add_comm, bv64_sub_add_cancel]
  have hmem_in : ∀ r, (hr : r < 3) → ∀ p, p ∈ regionPart ρ r m ↔ inRegion ρ r p ∧ p ∈ m :=
    fun r hr p => mem_regionPart_iff hV (hN ▸ hr)
  refine ⟨?_, ?_, ?_, hin⟩
  · apply ExtHashMap.ext_getElem?; intro p
    rw [getElem?_union, getElem?_union]
    by_cases hp : p ∈ m
    · have hp_isSome : (m.get? p).isSome := by
        rw [get?_eq_getElem?]
        have : m[p]? = some (m[p]'hp) := by simp [hp]
        rw [this]; rfl
      obtain ⟨r, hr, hreg⟩ := hdom p hp_isSome
      rw [hN] at hr
      have hne_lt : ∀ r r', (hr : r < 3) → (hr' : r' < 3) → r ≠ r' → inRegion ρ r p →
          ¬ (p - ρ.base r').toNat < ρ.size r' := fun r r' hr hr' hne hreg hlt =>
        hV.disjoint r' (hN ▸ hr') r (hN ▸ hr) (Ne.symm hne) p
          ((hmem_in r' hr' p).mp (by
            simp only [regionPart, mem_filter, getKey_eq, decide_eq_true_eq]
            exact ⟨hp, hlt⟩)).1 hreg
      have hd_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hd_cases with rfl | rfl | rfl
      · have h0 := (mem_filter.mp ((hmem_in 0 (by decide) p).mpr ⟨hreg, hp⟩)).2
        have hn1 := hne_lt 0 1 (by decide) (by decide) (by decide) hreg
        have hn2 := hne_lt 0 2 (by decide) (by decide) (by decide) hreg
        simp only [getKey_eq, decide_eq_true_eq] at h0
        simp only [regionPart, getElem?_filter, getKey_eq, h0, hn1, hn2, decide_true,
          decide_false, Option.pfilter]
        cases m[p]? <;> rfl
      · have hn0 := hne_lt 1 0 (by decide) (by decide) (by decide) hreg
        have h1 := (mem_filter.mp ((hmem_in 1 (by decide) p).mpr ⟨hreg, hp⟩)).2
        have hn2 := hne_lt 1 2 (by decide) (by decide) (by decide) hreg
        simp only [getKey_eq, decide_eq_true_eq] at h1
        simp only [regionPart, getElem?_filter, getKey_eq, hn0, h1, hn2, decide_true,
          decide_false, Option.pfilter]
        cases m[p]? <;> rfl
      · have hn0 := hne_lt 2 0 (by decide) (by decide) (by decide) hreg
        have hn1 := hne_lt 2 1 (by decide) (by decide) (by decide) hreg
        have h2 := (mem_filter.mp ((hmem_in 2 (by decide) p).mpr ⟨hreg, hp⟩)).2
        simp only [getKey_eq, decide_eq_true_eq] at h2
        simp only [regionPart, getElem?_filter, getKey_eq, hn0, hn1, h2, decide_true,
          decide_false, Option.pfilter]
        cases m[p]? <;> rfl
    · simp only [regionPart, getElem?_filter, getKey_eq, getElem?_eq_none hp]
      cases decide ((p - ρ.base 0).toNat < ρ.size 0) <;>
        cases decide ((p - ρ.base 1).toNat < ρ.size 1) <;>
        cases decide ((p - ρ.base 2).toNat < ρ.size 2) <;> rfl
  · rw [eq_empty_iff_forall_not_mem]; intro p
    rw [mem_inter_iff, mem_union_iff]
    rintro ⟨hp0, hp1 | hp2⟩
    · exact hV.disjoint 0 (hN ▸ by decide) 1 (hN ▸ by decide) (by decide) p
        (hin 0 (by decide) p hp0) (hin 1 (by decide) p hp1)
    · exact hV.disjoint 0 (hN ▸ by decide) 2 (hN ▸ by decide) (by decide) p
        (hin 0 (by decide) p hp0) (hin 2 (by decide) p hp2)
  · rw [eq_empty_iff_forall_not_mem]; intro p
    rw [mem_inter_iff]
    rintro ⟨hp1, hp2⟩
    exact hV.disjoint 1 (hN ▸ by decide) 2 (hN ▸ by decide) (by decide) p
        (hin 1 (by decide) p hp1) (hin 2 (by decide) p hp2)

theorem loadVal64_of_bytes_get? {m : Mem 64} {a : BitVec 64}
    (hm : ∀ j < 8, (m.get? (a + BitVec.ofNat 64 j)).isSome) :
    ∃ v : BitVec 64, loadVal m i64 a = some v ∧
      ∀ j < 8, m.get? (a + BitVec.ofNat 64 j) = (Int.toBytes 8 v.toInt)[j]? := by
  let f : Nat → UInt8 := fun j =>
    if h : j < 8 then (m.get? (a + BitVec.ofNat 64 j)).get (hm j h) else 0
  let bs : List UInt8 := (List.range 8).map f
  have hlen : bs.length = 8 := by simp [bs]
  let x : Int := Int.ofBytes bs
  have hto : Int.toBytes 8 x = bs := by
    simpa [x, hlen] using Int.toBytes_ofBytes_all bs
  have hget_bs : ∀ j < 8, m.get? (a + BitVec.ofNat 64 j) = bs[j]? := fun j hj => by
    have hj_len : j < bs.length := by rw [hlen]; exact hj
    rw [List.getElem?_eq_getElem hj_len]
    simp only [bs, List.getElem_map, List.getElem_range, f, hj, ↓reduceDIte]
    exact (Option.some_get (hm j hj)).symm
  let m₁ : Mem 64 := bs.At a
  let m₂ : Mem 64 := m.filter (fun k _ => !(k ∈ m₁))
  have hun : m₁.union m₂ = m := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [union_eq, getElem?_union]
    by_cases hk : k ∈ m₁
    · obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hk
      rw [hlen] at hj
      have hn2 : m₂[a + BitVec.ofNat 64 j]? = none := by
        simp only [m₂, getElem?_filter, getKey_eq, hk, decide_true, Bool.not_true]
        cases m[a + BitVec.ofNat 64 j]? <;> rfl
      rw [hn2, Option.none_or, ← get?_eq_getElem?,
        get?_At_idx _ _ _ (by omega) (by rw [hlen]; decide), ← hget_bs j hj, get?_eq_getElem?]
    · have hk2 : m₁[k]? = none := getElem?_eq_none hk
      have hmk : m₂[k]? = m[k]? := by
        simp only [m₂, getElem?_filter, getKey_eq, hk, decide_false, Bool.not_false]
        cases m[k]? <;> rfl
      rw [hk2, Option.or_none, hmk]
  have hd : m₁.inter m₂ = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have h2 : (m₂[k]?).isSome := mem_iff_isSome_getElem?.mp hk.2
    have hn2 : m₂[k]? = none := by
      simp only [m₂, getElem?_filter, getKey_eq, hk.1, decide_true, Bool.not_true]
      cases m[k]? <;> rfl
    rw [hn2] at h2; cases h2
  have hsep : (Eq ((Int.toBytes (Ty.bits 64).bytes x).At a) ⋆ Eq m₂) m := by
    rw [show (Ty.bits 64).bytes = 8 from rfl, hto]
    exact sep_iff.mpr ⟨m₁, m₂, hun, hd, rfl, rfl⟩
  have hto_v : Int.toBytes 8 (BitVec.ofInt 64 x).toInt = bs := by
    rw [← Int.toBytes_emod, ← hto, ← Int.toBytes_emod (x := x)]
    congr 1
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    have hx_ge : 0 ≤ x := Int.ofBytes_ge_zero bs
    have hx_lt : x < (2 : Int) ^ 64 := by
      simpa [hlen] using Int.ofBytes_lt bs
    have hvn : ((BitVec.ofInt 64 x).toNat : Int) = x := by
      rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hx_ge (by exact_mod_cast hx_lt),
        Int.toNat_of_nonneg hx_ge]
    rw [hvn, show 8 * 8 = 64 from rfl]
    cases (BitVec.ofInt 64 x).msb
    · simp
    · simp only [↓reduceIte]
      rw [Int.natCast_pow, Int.cast_ofNat_Int, Int.sub_emod_right]
  refine ⟨BitVec.ofInt 64 x, loadVal_toBytes_bits (by decide) hsep, fun j hj => ?_⟩
  rw [hget_bs j hj, hto_v]

end

end LeanQbe.T.Examples.Bitblast.DetReloc
