/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.SolverSpec
public import LeanQbe.T.Det.DetTactics
public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryHelpers
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Det.Frame
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.FcFields
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# Kissat Placement Construction & Post-Memory Read-Back (`Kissat.DetReloc.PlacementHelpers`)

Provides:
- `DisjointBytes` & `placementOfBuffers`: constructs a 3-region `Placement` from caller
  `(inPtr, workPtr, inLen, workLen)` satisfying `DetBuffersOk`, discharging `ValidPlacement`,
  `RelocMidFit`, and entry `ScalRel` (`totalCap 0`, `regCap 0 0`).
- `canonWorkInit` & `memRel_canonWorkInit`: fills the `42` `FullHdr` pointer slots in
  `[2304, 3456)` with valid region bases to obtain `MemRel kissatRelocCfg ρ₁ ρ₂` at entry.
- Post-memory read-back: `readU64LE_eq_loadVal`, `extractSolverModel_eq_of_memRel`,
  `kissatScalarBytesEq_of_memRel`, `m6ExtBytes_eq_of_memRel`, and `maskKissatScalars`.

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 0. Private Arithmetic & BitVec Closure Helpers -/

private theorem lt_of_add_lt_left {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem lt_of_add_lt_right {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h
private theorem sub_lt_of_lt_add {a b c : Nat} (hlo : a ≤ b) (hhi : b < a + c) : b - a < c :=
  Nat.sub_lt_left_of_lt_add hlo (Nat.add_comm a c ▸ hhi)
private theorem add_sub_lt_of_lt {a b c : Nat} (hle : a ≤ b) (hlt : c < b - a) : a + c < b :=
  Nat.add_sub_of_le hle ▸ Nat.add_lt_add_left hlt a
private theorem nat_lt3_absurd {n : Nat} (h : n + 3 < 3) : False :=
  Nat.not_lt_of_le (Nat.le_add_left 3 n) h
private theorem headroom_add1 {a b : Nat} (h : a + b + 2 ^ 40 < 2 ^ 64) : a + b + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2 ^ 40) _) h

private theorem bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv64_toNat_add_ofNat {b : BitVec 64} {n : Nat} (h : b.toNat + n < 2 ^ 64) :
    (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_add_lt_right h),
    Nat.mod_eq_of_lt h]

private theorem bv64_work_add3456 {w : BitVec 64} {len : Nat} (hw : 3456 ≤ len)
    (hf : w.toNat + len < 2 ^ 64) : (w + 3456#64).toNat = w.toNat + 3456 :=
  bv64_toNat_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hw w.toNat) hf)

private theorem bv64_add3456_sub {p : BitVec 64} {off : Nat} (h : 3456 ≤ off) :
    (p + 3456#64) + BitVec.ofNat 64 (off - 3456) = p + BitVec.ofNat 64 off := by
  rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, Nat.add_sub_of_le h]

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

private theorem div8_add_lt {q k : Nat} (hk : k < 8) : (8 * q + k) / 8 = q := by
  rw [Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt hk, Nat.add_zero]

private theorem div8_bounds {idx q : Nat} (h : idx / 8 = q) :
    8 * q ≤ idx ∧ idx < 8 * q + 8 := by
  refine ⟨h ▸ Nat.mul_div_le idx 8, ?_⟩
  have hd := Nat.div_add_mod idx 8; rw [h] at hd; rw [← hd]
  exact Nat.add_lt_add_left (Nat.mod_lt idx (by decide : 0 < 8)) (8 * q)

private theorem div8_eq_of_bounds {idx q : Nat} (hlo : 8 * q ≤ idx) (hhi : idx < 8 * q + 8) :
    idx / 8 = q := by
  rw [← Nat.add_sub_of_le hlo, div8_add_lt (sub_lt_of_lt_add hlo hhi)]

private theorem sub2304_div8 {off : Nat} (h : 2304 ≤ off) : (off - 2304) / 8 = off / 8 - 288 := by
  conv => rhs; rw [← Nat.add_sub_of_le h]
  show (off - 2304) / 8 = (8 * 288 + (off - 2304)) / 8 - 288
  rw [Nat.mul_add_div (by decide : 0 < 8), Nat.add_sub_cancel_left]

private theorem ge2304_of_div8 {off : Nat} (h : 288 ≤ off / 8) : 2304 ≤ off :=
  Nat.le_trans (Nat.mul_le_mul_left 8 h) (Nat.mul_div_le off 8)
private theorem add_lt_of_div8_lt {q k n : Nat} (hq : 8 * q + 8 ≤ n) (hk : k < 8) :
    8 * q + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (8 * q)) hq
private theorem q_lt432_of_mul8 {q : Nat} (h : 8 * q + 8 ≤ 3456) : q < 432 :=
  Nat.le_of_mul_le_mul_left (Nat.mul_succ 8 q ▸ h : 8 * (q + 1) ≤ 8 * 432) (by decide : 0 < 8)
private theorem mul8_add8_le3456 {q : Nat} (h : q < 432) : 8 * q + 8 ≤ 3456 :=
  Nat.mul_succ 8 q ▸ Nat.mul_le_mul_left 8 h

private theorem isKissatScalarOff_of_ge {off : Nat} (h : 3456 ≤ off) :
    isKissatScalarOff off = true := by
  unfold isKissatScalarOff; rw [decide_eq_false (Nat.not_lt_of_le h), Bool.and_false]; rfl
private theorem isKissatScalarOff_of_lt {off : Nat} (h : off < 2304) :
    isKissatScalarOff off = true := by
  unfold isKissatScalarOff; rw [decide_eq_false (Nat.not_le_of_gt h), Bool.false_and]; rfl

private theorem kissatHdrPtrSlots_lt144 : ∀ x ∈ kissatHdrPtrSlots, x < 144 := by decide
private theorem fullHdrDataPtrQs_lt144 : ∀ x ∈ fullHdrDataPtrQs, x < 144 := by decide
private theorem fullHdrDataPtrQs_sub : ∀ x ∈ fullHdrDataPtrQs, x ∈ kissatHdrPtrSlots := by decide
private theorem fullHdrDataPtrQs_ne2 : ∀ x ∈ fullHdrDataPtrQs, x ≠ 2 := by decide
private theorem fullHdrDataPtrQs_nodup : fullHdrDataPtrQs.Nodup := by decide
private theorem kissatHdrPtrSlots_eq : kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs := by decide

private theorem region_lt3_cases {r : RegionId} (hr : r < kissatRelocCfg.numRegions) :
    r = 0 ∨ r = 1 ∨ r = 2 := by
  rw [kissatRelocCfg_numRegions] at hr
  match r with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr rfl)
  | _ + 3 => exact absurd hr nat_lt3_absurd

private theorem bv64_shift_cancel (vp1 w1 w2 c : BitVec 64) :
    vp1 + ((w2 + c) - (w1 + c)) - w2 = vp1 - w1 := by
  have hsub : (w2 + c) - (w1 + c) = w2 - w1 := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg (-w1),
      BitVec.add_assoc, BitVec.add_comm c, BitVec.add_assoc (-w1), BitVec.add_comm (-c),
      ← BitVec.sub_eq_add_neg c c, BitVec.sub_self, BitVec.add_zero, ← BitVec.sub_eq_add_neg]
  rw [hsub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.add_comm w2 (-w1), BitVec.add_assoc vp1, BitVec.add_assoc (-w1),
    ← BitVec.sub_eq_add_neg w2 w2, BitVec.sub_self, BitVec.add_zero]

@[expose] public section

/-! ## 1. Placement Construction from `DetBuffersOk` -/

/-- Caller-level disjointness between input buffer `[p1, p1 + len1)` and work buffer
`[p2, p2 + len2)`. -/
def DisjointBytes (p1 : BitVec 64) (len1 : Nat) (p2 : BitVec 64) (len2 : Nat) : Prop :=
  len1 = 0 ∨ len2 = 0 ∨ p1.toNat + len1 ≤ p2.toNat ∨ p2.toNat + len2 ≤ p1.toNat

/-- Minimal per-region placement admissibility (`inPtr + inLen + 2^40 < 2^64` and
`workPtr + workLen + 2^40 < 2^64`, without constraining `inPtr + workLen`). -/
def DetBuffersFit (inPtr workPtr : BitVec 64) (inLen workLen : Nat) : Prop :=
  inPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧ workPtr.toNat % 64 = 0 ∧
  inPtr.toNat + inLen + 2 ^ 40 < 2 ^ 64 ∧
  workPtr.toNat + workLen + 2 ^ 40 < 2 ^ 64 ∧
  inLen + workLen < 2 ^ 56

end

fc_fields DetBuffersFit => inNe0, workNe0, workAlign64, inHeadroom, workHeadroom, tot56

@[expose] public section

theorem DetBuffersFit.in_fit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersFit inPtr workPtr inLen workLen) :
    inPtr.toNat + inLen < 2 ^ 64 :=
  lt_of_add_lt_left h.inHeadroom

theorem DetBuffersFit.work_fit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersFit inPtr workPtr inLen workLen) :
    workPtr.toNat + workLen < 2 ^ 64 :=
  lt_of_add_lt_left h.workHeadroom

theorem DetBuffersOk.toFit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    DetBuffersFit inPtr workPtr inLen workLen :=
  ⟨h.in_ne, h.work_ne, h.work_align,
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right _ workLen) _) h.in_slack,
    Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.le_add_right workPtr.toNat inLen) workLen) _) h.work_slack,
    h.total_lt⟩

theorem DetBuffersOk.exists_canon {inLen workLen : Nat} (hfit : inLen + workLen < 2 ^ 56) :
    ∃ p : BitVec 64 × BitVec 64,
      DetBuffersOk p.1 p.2 inLen workLen ∧ DisjointBytes p.1 inLen p.2 workLen :=
  DetPlacementOk.exists_canon_twoBuf64 (mask := kissatScalarMask) hfit

/-- Canonical 3-region `Placement` for `(inPtr, workPtr, inLen, workLen)` with `workLen ≥ 3456`. -/
def placementOfBuffers (inPtr workPtr : BitVec 64) (inLen workLen : Nat) : Placement where
  base
    | 0 => inPtr
    | 1 => workPtr
    | _ => workPtr + 3456#64
  size
    | 0 => inLen
    | 1 => 3456
    | _ => workLen - 3456

private theorem kissat_totalRegionSize (inPtr workPtr : BitVec 64) (inLen workLen : Nat)
    (hw : 3456 ≤ workLen) :
    totalRegionSize kissatRelocCfg (placementOfBuffers inPtr workPtr inLen workLen) =
      inLen + workLen := by
  have hrange : List.range kissatRelocCfg.numRegions = [0, 1, 2] := rfl
  simp only [totalRegionSize, hrange, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change inLen + (3456 + ((workLen - 3456) + 0)) = inLen + workLen
  rw [Nat.add_zero, Nat.add_sub_of_le hw]

/-- Kernel-fast region size equality for two `placementOfBuffers` placements with equal buffer
lengths. Explicit `change` goals force `.size 0`/`.size 1` WHNF reduction without triggering slow
structural `Placement` comparison in Lean's kernel. -/
public theorem placementOfBuffers_size_eq {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen w₁ w₂ : Nat} (hw : w₁ = w₂) :
    ∀ r < kissatRelocCfg.numRegions,
      (placementOfBuffers inPtr₁ workPtr₁ inLen w₁).size r =
      (placementOfBuffers inPtr₂ workPtr₂ inLen w₂).size r := by
  intro r hr
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · change inLen = inLen; rfl
  · change 3456 = 3456; rfl
  · change w₁ - fullM6HdrBytes = w₂ - fullM6HdrBytes; rw [hw]

theorem placementOfBuffers_valid {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr inLen workLen)
    (hdj : DisjointBytes inPtr inLen workPtr workLen) (hw : 3456 ≤ workLen) :
    ValidPlacement kissatRelocCfg (placementOfBuffers inPtr workPtr inLen workLen) := by
  let ρ := placementOfBuffers inPtr workPtr inLen workLen
  have hbase2_nat := bv64_work_add3456 hw hbuf.work_fit
  have hsub_lt : (workPtr + 3456#64).toNat + (workLen - 3456) < 2 ^ 64 := by
    rw [hbase2_nat, Nat.add_assoc, Nat.add_sub_of_le hw]; exact hbuf.work_fit
  have hadd_in : ∀ o < inLen, (inPtr + BitVec.ofNat 64 o).toNat = inPtr.toNat + o := fun o ho =>
    bv64_toNat_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left ho _) hbuf.in_fit)
  have hadd_w : ∀ o < workLen, (workPtr + BitVec.ofNat 64 o).toNat = workPtr.toNat + o :=
    fun o ho => bv64_toNat_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left ho _) hbuf.work_fit)
  have hadd_w2 : ∀ o < workLen - 3456,
      (workPtr + 3456#64 + BitVec.ofNat 64 o).toNat = workPtr.toNat + (3456 + o) := fun o ho => by
    rw [bv64_toNat_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left ho _) hsub_lt),
      hbase2_nat, Nat.add_assoc]
  have hdisj_lt : ∀ r1 r2, r1 < r2 → r2 < kissatRelocCfg.numRegions →
      ∀ p, inRegion ρ r1 p → inRegion ρ r2 p → False := by
    intro r1 r2 hlt hr2 p ⟨o1, ho1, h1⟩ ⟨o2, ho2, h2⟩
    have hpeq_nat := congrArg BitVec.toNat (h1.symm.trans h2)
    have hr1 : r1 < kissatRelocCfg.numRegions := Nat.lt_trans hlt hr2
    rcases region_lt3_cases hr1 with rfl | rfl | rfl <;>
      rcases region_lt3_cases hr2 with rfl | rfl | rfl
    · exact Nat.lt_irrefl 0 hlt
    · change (inPtr + BitVec.ofNat 64 o1).toNat = (workPtr + BitVec.ofNat 64 o2).toNat at hpeq_nat
      have ho2' : o2 < workLen := Nat.lt_of_lt_of_le ho2 hw
      rw [hadd_in o1 ho1, hadd_w o2 ho2'] at hpeq_nat
      exact interval_disj_contra ho1 ho2' hpeq_nat hdj
    · change (inPtr + BitVec.ofNat 64 o1).toNat =
        (workPtr + 3456#64 + BitVec.ofNat 64 o2).toNat at hpeq_nat
      rw [hadd_in o1 ho1, hadd_w2 o2 ho2] at hpeq_nat
      exact interval_disj_contra ho1 (add_sub_lt_of_lt hw ho2) hpeq_nat hdj
    · exact absurd hlt (by decide)
    · exact Nat.lt_irrefl 1 hlt
    · change (workPtr + BitVec.ofNat 64 o1).toNat =
        (workPtr + 3456#64 + BitVec.ofNat 64 o2).toNat at hpeq_nat
      rw [hadd_w o1 (Nat.lt_of_lt_of_le ho1 hw), hadd_w2 o2 ho2] at hpeq_nat
      exact Nat.ne_of_lt
        (Nat.add_lt_add_left (Nat.lt_of_lt_of_le ho1 (Nat.le_add_right 3456 o2)) _) hpeq_nat
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact Nat.lt_irrefl 2 hlt
  refine
    { nonnull := fun _ hr => by
        rcases region_lt3_cases hr with rfl | rfl | rfl
        · exact hbuf.inNe0
        · exact hbuf.workNe0
        · intro h0; have h := congrArg BitVec.toNat h0
          change (workPtr + 3456#64).toNat = 0 at h; rw [hbase2_nat] at h
          exact Nat.succ_ne_zero _ h
      alignBound := fun _ hr => by rcases region_lt3_cases hr with rfl | rfl | rfl <;> decide
      aligned := fun _ hr => by
        rcases region_lt3_cases hr with rfl | rfl | rfl
        · exact Nat.one_dvd _
        · exact Nat.dvd_of_mod_eq_zero hbuf.workAlign64
        · change 64 ∣ (workPtr + 3456#64).toNat; rw [hbase2_nat]
          exact Nat.dvd_add (Nat.dvd_of_mod_eq_zero hbuf.workAlign64) (by decide)
      structSize := fun _ hr _ hsd => by
        rcases region_lt3_cases hr with rfl | rfl | rfl
        · cases hsd
        · have h1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [h1, Option.some.injEq] at hsd; subst hsd; exact Nat.le_refl 3456
        · cases hsd
      fits := fun _ hr => by
        rcases region_lt3_cases hr with rfl | rfl | rfl
        · exact hbuf.inHeadroom
        · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hw _) _)
            hbuf.workHeadroom
        · change (workPtr + 3456#64).toNat + (workLen - 3456) + 2 ^ 40 < 2 ^ 64
          rw [hbase2_nat, Nat.add_assoc workPtr.toNat, Nat.add_sub_of_le hw]
          exact hbuf.workHeadroom
      totalSize := by
        change totalRegionSize kissatRelocCfg ρ < 2 ^ 61
        rw [kissat_totalRegionSize inPtr workPtr inLen workLen hw]
        exact Nat.lt_trans hbuf.tot56 (by decide : 2 ^ 56 < 2 ^ 61)
      disjoint := fun r1 hr1 r2 hr2 hne p h1p h2p => by
        rcases Nat.lt_trichotomy r1 r2 with hlt | rfl | hgt
        · exact hdisj_lt r1 r2 hlt hr2 p h1p h2p
        · exact absurd rfl hne
        · exact hdisj_lt r2 r1 hgt hr1 p h2p h1p }

theorem placementOfBuffers_relocMidFit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr inLen workLen) (hw : 3456 ≤ workLen) :
    RelocMidFit kissatRelocCfg (placementOfBuffers inPtr workPtr inLen workLen) := by
  have hsum := kissat_totalRegionSize inPtr workPtr inLen workLen hw
  have hA : 2 ^ kissatRelocCfg.maxAlignLog2 = 64 := by decide
  have h56 := hbuf.tot56
  dsimp only [RelocMidFit]
  rw [hsum, hA, show kissatRelocCfg.numRegions = 3 from rfl, show relocSlack = 2 ^ 40 from rfl]
  refine ⟨Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add_right h56 _) _) (by decide), ?_⟩
  have hlhs : (4 * 3 * 3 + 3 * 3) * (2 * ((inLen + workLen) / 64 + 2)) ≤
      (4 * 3 * 3 + 3 * 3) * (2 * (2 ^ 56 / 64 + 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_of_lt h56)) 2))
  have hrhs : (2 ^ 64 - 2 ^ 56 - 2 ^ 40 - 1) / 64 ≤
      (2 ^ 64 - (inLen + workLen) - 2 ^ 40 - 1) / 64 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right
      (Nat.sub_le_sub_left (Nat.le_of_lt h56) _) _) _)
  exact Nat.lt_of_le_of_lt hlhs (Nat.lt_of_lt_of_le (by decide) hrhs)

theorem placementOfBuffers_scalRel_totalCap {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen workLen : Nat}
    (hbuf₁ : DetBuffersOk inPtr₁ workPtr₁ inLen workLen)
    (hbuf₂ : DetBuffersOk inPtr₂ workPtr₂ inLen workLen) (hw : 3456 ≤ workLen) :
    ScalRel kissatRelocCfg
      (placementOfBuffers inPtr₁ workPtr₁ inLen workLen)
      (placementOfBuffers inPtr₂ workPtr₂ inLen workLen)
      (.totalCap 0) i64 (BitVec.ofNat 64 workLen) := by
  have hvn := bv64_ofNat_toNat
    (Nat.lt_trans (lt_of_add_lt_right hbuf₁.total_lt) (by decide : 2 ^ 56 < 2 ^ 64))
  have hsum := kissat_totalRegionSize inPtr₁ workPtr₁ inLen workLen hw
  have hbound : ∀ (inP workP : BitVec 64) (hb : DetBuffersOk inP workP inLen workLen),
      ∀ r < kissatRelocCfg.numRegions,
        ((placementOfBuffers inP workP inLen workLen).base r).toNat + workLen + 1 < 2 ^ 64 := by
    intro inP workP hb r hr
    rcases region_lt3_cases hr with rfl | rfl | rfl
    · change inP.toNat + workLen + 1 < 2 ^ 64
      exact headroom_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.le_add_right inP.toNat inLen) workLen) _) hb.in_slack)
    · exact headroom_add1 hb.toFit.workHeadroom
    · change (workP + 3456#64).toNat + workLen + 1 < 2 ^ 64
      rw [bv64_work_add3456 hw hb.toFit.work_fit]
      have h1 : workP.toNat + 3456 + workLen + 1 ≤ workP.toNat + workLen + 2 ^ 40 := by
        rw [Nat.add_assoc workP.toNat 3456 workLen, Nat.add_comm 3456 workLen,
          ← Nat.add_assoc workP.toNat workLen 3456, Nat.add_assoc (workP.toNat + workLen)]
        exact Nat.add_le_add_left (by decide : 3456 + 1 ≤ 2 ^ 40) _
      exact Nat.lt_of_le_of_lt h1 hb.toFit.workHeadroom
  refine ⟨Nat.zero_le _, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hvn, hsum]; exact Nat.le_add_left workLen inLen
  · rw [hvn]; exact hbound inPtr₁ workPtr₁ hbuf₁ r hr
  · rw [hvn]; exact hbound inPtr₂ workPtr₂ hbuf₂ r hr

theorem placementOfBuffers_scalRel_baseCap1 {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen workLen : Nat}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen workLen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen workLen) (hw : 3456 ≤ workLen) :
    ScalRel kissatRelocCfg
      (placementOfBuffers inPtr₁ workPtr₁ inLen workLen)
      (placementOfBuffers inPtr₂ workPtr₂ inLen workLen)
      (.baseCap 1 0) i64 (BitVec.ofNat 64 workLen) := by
  have hvn := bv64_ofNat_toNat
    (Nat.lt_trans (lt_of_add_lt_right hbuf₁.tot56) (by decide : 2 ^ 56 < 2 ^ 64))
  have hsum := kissat_totalRegionSize inPtr₁ workPtr₁ inLen workLen hw
  refine ⟨by decide, Nat.zero_le _, ?_, ?_, ?_⟩
  · rw [hvn, hsum]; exact Nat.le_add_left workLen inLen
  · rw [hvn]; exact headroom_add1 hbuf₁.workHeadroom
  · rw [hvn]; exact headroom_add1 hbuf₂.workHeadroom

theorem placementOfBuffers_scalRel_regCap {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen workLen : Nat} (hbuf : DetBuffersFit inPtr₁ workPtr₁ inLen workLen) :
    ScalRel kissatRelocCfg
      (placementOfBuffers inPtr₁ workPtr₁ inLen workLen)
      (placementOfBuffers inPtr₂ workPtr₂ inLen workLen)
      (.regCap 0 0) i64 (BitVec.ofNat 64 inLen) := by
  have hvn := bv64_ofNat_toNat
    (Nat.lt_trans (lt_of_add_lt_left hbuf.tot56) (by decide : 2 ^ 56 < 2 ^ 64))
  refine ⟨by decide, Nat.zero_le _, ?_⟩
  rw [hvn]; exact Nat.le_refl _

theorem disjointBytes_of_bytes_sep {p1 p2 : BitVec 64} {bs1 bs2 : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : p1.toNat + bs1.length < 2 ^ 64) (h2 : p2.toNat + bs2.length < 2 ^ 64)
    (hm : (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ R) m) :
    DisjointBytes p1 bs1.length p2 bs2.length := by
  by_cases hlen1 : bs1.length = 0; · exact .inl hlen1
  by_cases hlen2 : bs2.length = 0; · exact .inr (.inl hlen2)
  right; right
  by_cases hdis : p1.toNat + bs1.length ≤ p2.toNat ∨ p2.toNat + bs2.length ≤ p1.toNat
  · exact hdis
  · exfalso
    rw [not_or] at hdis
    let k := max p1.toNat p2.toNat
    let a := BitVec.ofNat 64 k
    have hk1_lt : k < p1.toNat + bs1.length :=
      Nat.max_lt.mpr ⟨Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hlen1), Nat.lt_of_not_ge hdis.1⟩
    have hk2_lt : k < p2.toNat + bs2.length :=
      Nat.max_lt.mpr ⟨Nat.lt_of_not_ge hdis.2, Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hlen2)⟩
    have hmem : ∀ (p : BitVec 64) (bs : List UInt8), p.toNat + bs.length < 2 ^ 64 →
        p.toNat ≤ k → k < p.toNat + bs.length → a ∈ bs.At p := by
      intro p bs hf hle hlt
      refine (mem_At_iff bs p a).mpr ⟨k - p.toNat, sub_lt_of_lt_add hle hlt, ?_⟩
      apply BitVec.eq_of_toNat_eq
      have hklt : k < 2 ^ 64 := Nat.lt_trans hlt hf
      rw [bv64_ofNat_toNat hklt,
        bv64_toNat_add_ofNat (by rw [Nat.add_sub_of_le hle]; exact hklt), Nat.add_sub_of_le hle]
    rw [sep_iff] at hm; rcases hm with ⟨m12, _, _, _, hm12, _⟩
    rw [sep_iff] at hm12; rcases hm12 with ⟨m1, m2, _, hdj2, hm1, hm2⟩
    have hbot := eq_empty_iff_forall_not_mem.mp hdj2 a
    rw [inter_eq, mem_inter_iff] at hbot
    exact hbot ⟨hm1 ▸ hmem p1 bs1 h1 (Nat.le_max_left _ _) hk1_lt,
      hm2 ▸ hmem p2 bs2 h2 (Nat.le_max_right _ _) hk2_lt⟩

/-! ## 2. Canonical Slot-Completion & Entry `MemRel` -/

def writeU64Slot (bs : List UInt8) (off : Nat) (v : BitVec 64) : List UInt8 :=
  let vb := Int.toBytes 8 v.toInt
  bs.mapIdx fun i b =>
    if off ≤ i ∧ i < off + 8 then vb[i - off]?.getD b else b

private theorem writeU64Slot_length (bs : List UInt8) (off : Nat) (v : BitVec 64) :
    (writeU64Slot bs off v).length = bs.length := by
  unfold writeU64Slot; exact List.length_mapIdx

private theorem writeU64Slot_hit {bs : List UInt8} {q0 k : Nat} {v : BitVec 64}
    (hk : k < 8) (hlt : 8 * q0 + k < bs.length) :
    (writeU64Slot bs (8 * q0) v)[8 * q0 + k]? =
      (Int.toBytes 8 v.toInt)[k]? := by
  unfold writeU64Slot
  rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx]; exact hlt), List.getElem_mapIdx]
  have hcond : 8 * q0 ≤ 8 * q0 + k ∧ 8 * q0 + k < 8 * q0 + 8 :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩
  simp only [hcond, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]; rfl

private theorem writeU64Slot_miss {bs : List UInt8} {q0 idx : Nat} {v : BitVec 64}
    (hne : idx / 8 ≠ q0) :
    (writeU64Slot bs (8 * q0) v)[idx]? = bs[idx]? := by
  unfold writeU64Slot; rw [List.getElem?_mapIdx]
  have hcond : ¬(8 * q0 ≤ idx ∧ idx < 8 * q0 + 8) := fun ⟨hlo, hhi⟩ =>
    hne (div8_eq_of_bounds hlo hhi)
  cases bs[idx]? with
  | none => rfl
  | some _ => dsimp only [Option.map_some]; simp only [hcond, ↓reduceIte]

/-- Replace the `42` `FullHdr` pointer slots (`q = 290` + `fullHdrDataPtrQs`) inside `[2304, 3456)`
with valid `ρ.base 0` / `ρ.base 2` bytes so `MemRel kissatRelocCfg ρ₁ ρ₂` holds at entry. -/
def canonWorkInit (ρ : Placement) (w : List UInt8) : List UInt8 :=
  let w0 := writeU64Slot w (8 * 290) (ρ.base 0)
  fullHdrDataPtrQs.foldl (fun acc q => writeU64Slot acc (8 * (288 + q)) (ρ.base 2)) w0

theorem canonWorkInit_length (ρ : Placement) (w : List UInt8) :
    (canonWorkInit ρ w).length = w.length := by
  unfold canonWorkInit
  have hfold : ∀ (qs : List Nat) (bs : List UInt8),
      (qs.foldl (fun acc q => writeU64Slot acc (8 * (288 + q)) (ρ.base 2)) bs).length =
        bs.length := by
    intro qs; induction qs with
    | nil => intro _; rfl
    | cons x xs ih => intro bs; rw [List.foldl_cons, ih, writeU64Slot_length]
  rw [hfold, writeU64Slot_length]

private theorem foldl_writeU64_miss (ρ : Placement) {idx : Nat} :
    ∀ (qs : List Nat) (bs : List UInt8), (∀ q ∈ qs, idx / 8 ≠ 288 + q) →
      (qs.foldl (fun acc q => writeU64Slot acc (8 * (288 + q)) (ρ.base 2)) bs)[idx]? =
        bs[idx]? := by
  intro qs; induction qs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro bs hqs; rw [List.foldl_cons,
      ih _ (fun q hq => hqs q (List.mem_cons_of_mem x hq)),
      writeU64Slot_miss (hqs x List.mem_cons_self)]

theorem canonWorkInit_scalar (ρ : Placement) (w : List UInt8) {off : Nat}
    (hsc : isKissatScalarOff off = true) :
    (canonWorkInit ρ w)[off]? = w[off]? := by
  unfold isKissatScalarOff at hsc
  have hslot_ne : ∀ q ∈ kissatHdrPtrSlots, off / 8 ≠ 288 + q := by
    intro q hq heq
    obtain ⟨hlo, hhi⟩ := div8_bounds heq
    have h2304 : 2304 ≤ off := Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_add_right 288 q)) hlo
    have hlt3456 : off < 3456 := Nat.lt_of_lt_of_le hhi
      (mul8_add8_le3456 (Nat.add_lt_add_left (kissatHdrPtrSlots_lt144 q hq) 288))
    have hslot : (off - 2304) / 8 = q := by
      rw [sub2304_div8 h2304, heq, Nat.add_sub_cancel_left]
    simp only [decide_eq_true h2304, decide_eq_true hlt3456, Bool.and_self, ↓reduceIte,
      hslot, List.contains_iff_mem.mpr hq] at hsc
    cases hsc
  unfold canonWorkInit
  rw [foldl_writeU64_miss ρ fullHdrDataPtrQs _ (fun q hq => hslot_ne q (fullHdrDataPtrQs_sub q hq)),
    writeU64Slot_miss (hslot_ne 2 (by decide))]

private theorem trie_foldl_find? (qs : List Nat) (t : Trie CellKind) (k : Nat) :
    (qs.foldl (fun acc x => acc.insert (288 + x) (.ptr 2 false)) t).find? k =
      if qs.any (fun x => 288 + x == k) then some (.ptr 2 false) else t.find? k := by
  induction qs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.any_cons, ih]
    by_cases h1 : xs.any (fun x' => 288 + x' == k) = true
    · simp only [h1, Bool.or_true, ↓reduceIte]
    · rw [Bool.not_eq_true] at h1
      simp only [h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hq' : 288 + x = k
      · subst hq'; simp only [beq_self_eq_true, ↓reduceIte, Trie.find?_insert_self]
      · simp only [beq_false_of_ne hq', Bool.false_eq_true, ↓reduceIte]
        exact Trie.find?_insert_ne t (.ptr 2 false) (Ne.symm hq')

private theorem fullM6HdrDesc_slotKind_mem {q : Nat} (hq : fullM6HdrDesc.slotKind q ≠ .scal) :
    (q = 290 ∧ fullM6HdrDesc.slotKind q = .ptrSlack 0 8) ∨
    (288 ≤ q ∧ q < 432 ∧ q ≠ 290 ∧ (q - 288) ∈ fullHdrDataPtrQs ∧
      fullM6HdrDesc.slotKind q = .ptr 2 false) := by
  have hbd : 8 * q + 8 ≤ 3456 := StructDesc.slotKind_ne_scal_bounds hq
  have hlt : q < 432 := q_lt432_of_mul8 hbd
  unfold fullM6HdrDesc StructDesc.slotKind at hq ⊢
  simp only [hbd, ↓reduceIte] at hq ⊢
  cases hfd : fullM6HdrPtrCells.find? q with
  | none => rw [hfd] at hq; exact absurd rfl hq
  | some ck =>
    unfold fullM6HdrPtrCells at hfd; rw [trie_foldl_find?] at hfd
    by_cases hany : fullHdrDataPtrQs.any (fun x => 288 + x == q) = true
    · simp only [hany, ↓reduceIte] at hfd; cases hfd
      obtain ⟨x, hx_mem, hx_eq⟩ := List.any_eq_true.mp hany
      have hxeq : 288 + x = q := beq_iff_eq.mp hx_eq
      have hne290 : q ≠ 290 := fun h =>
        fullHdrDataPtrQs_ne2 x hx_mem (Nat.add_left_cancel (hxeq.trans h))
      exact .inr ⟨hxeq ▸ Nat.le_add_right 288 x, hlt, hne290,
        (hxeq ▸ Nat.add_sub_cancel_left 288 x) ▸ hx_mem, rfl⟩
    · simp only [hany] at hfd
      by_cases hq290 : q = 290
      · subst hq290; rw [Trie.find?_insert_self] at hfd; cases hfd; exact .inl ⟨rfl, rfl⟩
      · rw [Trie.find?_insert_ne Trie.empty (i := 290) (j := q)
          (CellKind.ptrSlack 0 8) hq290, Trie.find?_empty] at hfd
        cases hfd

private theorem canonWorkInit_slot (ρ : Placement) {w : List UInt8} (hw : 3456 ≤ w.length)
    {q : Nat} (hq : fullM6HdrDesc.slotKind q ≠ .scal) {k : Nat} (hk : k < 8) :
    (canonWorkInit ρ w)[8 * q + k]? =
      (Int.toBytes 8 (if q = 290 then ρ.base 0 else ρ.base 2).toInt)[k]? := by
  have hbd : 8 * q + 8 ≤ 3456 := StructDesc.slotKind_ne_scal_bounds hq
  have hq_lt : 8 * q + k < w.length := Nat.lt_of_lt_of_le (add_lt_of_div8_lt hbd hk) hw
  have hdiv : (8 * q + k) / 8 = q := div8_add_lt hk
  have hfold_hit : ∀ (qs : List Nat) (bs : List UInt8),
      qs.Nodup → (q - 288) ∈ qs → 288 ≤ q → 8 * q + k < bs.length →
      (qs.foldl (fun acc x => writeU64Slot acc (8 * (288 + x)) (ρ.base 2)) bs)[8 * q + k]? =
        (Int.toBytes 8 (ρ.base 2).toInt)[k]? := by
    intro qs; induction qs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro bs hqs hmem h288 hlen; rw [List.foldl_cons]
      rcases List.nodup_cons.mp hqs with ⟨hx_nmem, hxs_nd⟩
      rcases List.mem_cons.mp hmem with hqx | hq_xs
      · have hx_eq : 288 + x = q := by rw [← hqx, Nat.add_sub_of_le h288]
        subst hx_eq
        rw [foldl_writeU64_miss ρ xs _ (fun y hy heq => by
            rw [hdiv] at heq; exact hx_nmem (Nat.add_left_cancel heq ▸ hy)),
          writeU64Slot_hit hk hlen]
      · exact ih _ hxs_nd hq_xs h288 (by rw [writeU64Slot_length]; exact hlen)
  unfold canonWorkInit
  rcases fullM6HdrDesc_slotKind_mem hq with ⟨rfl, _⟩ | ⟨h288, _, hne, hmem_qs, _⟩
  · simp only [↓reduceIte]
    rw [foldl_writeU64_miss ρ fullHdrDataPtrQs _ (fun x hx h => by
        rw [hdiv] at h; exact fullHdrDataPtrQs_ne2 x hx (Nat.add_left_cancel h.symm)),
      writeU64Slot_hit hk hq_lt]
  · simp only [hne, ↓reduceIte]
    exact hfold_hit fullHdrDataPtrQs _ fullHdrDataPtrQs_nodup hmem_qs h288
      (by rw [writeU64Slot_length]; exact hq_lt)

private theorem fullM6HdrDesc_slotKind_of_dataQs {q : Nat} (hq : q ∈ fullHdrDataPtrQs) :
    fullM6HdrDesc.slotKind (288 + q) = .ptr 2 false := by
  have h8 := mul8_add8_le3456 (Nat.add_lt_add_left (fullHdrDataPtrQs_lt144 q hq) 288)
  unfold fullM6HdrDesc StructDesc.slotKind; simp only [h8, ↓reduceIte]
  unfold fullM6HdrPtrCells
  rw [trie_foldl_find?,
    (List.any_eq_true (p := fun x => 288 + x == 288 + q)).mpr ⟨q, hq, beq_self_eq_true _⟩]; rfl

theorem kissat_isScalarByte_iff {off : Nat} (h3456 : off < 3456) :
    kissatRelocCfg.isScalarByte 1 off = true ↔ isKissatScalarOff off = true := by
  unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot isKissatScalarOff
  rw [show kissatRelocCfg.struct? 1 = some fullM6HdrDesc from rfl]; dsimp only
  simp only [show off < fullM6HdrDesc.size from h3456, ↓reduceIte]
  by_cases hsc : fullM6HdrDesc.slotKind (off / 8) = .scal
  · have hno : ¬(2304 ≤ off ∧ (off - 2304) / 8 ∈ (2 :: fullHdrDataPtrQs)) := by
      rintro ⟨h2304, hmem⟩
      have hdiv_ge : 288 ≤ off / 8 := Nat.div_le_div_right (c := 8) h2304
      rcases List.mem_cons.mp hmem with h2 | hrest
      · have h290 : off / 8 = 290 := by
          rw [sub2304_div8 h2304] at h2
          have := congrArg (· + 288) h2; rwa [Nat.sub_add_cancel hdiv_ge] at this
        have hsk : fullM6HdrDesc.slotKind 290 = .ptrSlack 0 8 := rfl
        rw [← h290, hsc] at hsk; cases hsk
      · have heq := fullM6HdrDesc_slotKind_of_dataQs hrest
        rw [sub2304_div8 h2304, Nat.add_sub_of_le hdiv_ge, hsc] at heq; cases heq
    rw [hsc]
    by_cases h2304 : 2304 ≤ off
    · have hni : (2 :: fullHdrDataPtrQs).contains ((off - 2304) / 8) = false :=
        Bool.eq_false_iff.mpr fun hm => hno ⟨h2304, List.contains_iff_mem.mp hm⟩
      simp only [decide_eq_true h2304, decide_eq_true h3456, Bool.and_self, ↓reduceIte,
        kissatHdrPtrSlots_eq, hni, beq_self_eq_true, Bool.not_false]
    · simp only [decide_eq_false h2304, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true]
  · rcases fullM6HdrDesc_slotKind_mem hsc with ⟨hq, hsk⟩ | ⟨hlo, _, _, hmem_qs, hsk⟩
    · have h2304 : 2304 ≤ off := ge2304_of_div8 (hq ▸ (by decide : 288 ≤ 290))
      have hsub : (off - 2304) / 8 = 2 := by rw [sub2304_div8 h2304, hq]
      simp only [hsk, decide_eq_true h2304, decide_eq_true h3456, Bool.and_self, ↓reduceIte,
        kissatHdrPtrSlots_eq, hsub]; decide
    · have h2304 : 2304 ≤ off := ge2304_of_div8 hlo
      rw [← sub2304_div8 h2304] at hmem_qs
      have hmem : (2 :: fullHdrDataPtrQs).contains ((off - 2304) / 8) = true :=
        List.contains_iff_mem.mpr (List.mem_cons_of_mem 2 hmem_qs)
      simp only [hsk, decide_eq_true h2304, decide_eq_true h3456, Bool.and_self, ↓reduceIte,
        kissatHdrPtrSlots_eq, hmem, Bool.not_true]; decide

private theorem canonWorkInit_dom {inPtr workPtr : BitVec 64} {cnfBytes w : List UInt8}
    (p : BitVec 64) :
    let ρ := placementOfBuffers inPtr workPtr cnfBytes.length w.length
    (((cnfBytes.At inPtr).union ((canonWorkInit ρ w).At workPtr)).get? p).isSome →
    inDom kissatRelocCfg ρ p := by
  intro ρ hp
  rw [Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union] at hp
  by_cases h1 : (cnfBytes.At inPtr)[p]? = none
  · rw [h1, Option.or_none] at hp
    have hw_m : p ∈ (canonWorkInit ρ w).At workPtr :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr hp
    rw [mem_At_iff, canonWorkInit_length] at hw_m; rcases hw_m with ⟨i, hi, rfl⟩
    by_cases hi3456 : i < 3456
    · exact ⟨1, by decide, ⟨i, hi3456, rfl⟩⟩
    · have hge := Nat.le_of_not_lt hi3456
      exact ⟨2, by decide, ⟨i - 3456, Nat.sub_lt_sub_right hge hi, (bv64_add3456_sub hge).symm⟩⟩
  · have hc : p ∈ cnfBytes.At inPtr :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr h1)
    rw [mem_At_iff] at hc; rcases hc with ⟨i, hi, rfl⟩
    exact ⟨0, by decide, ⟨i, hi, rfl⟩⟩

private theorem canonWorkInit_get? {inPtr workPtr : BitVec 64} {cnfBytes w : List UInt8}
    (hb : DetBuffersFit inPtr workPtr cnfBytes.length w.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr w.length) (hw3 : 3456 ≤ w.length)
    {r : RegionId} (hr : r < kissatRelocCfg.numRegions) {off : Nat}
    (hoff : off < (placementOfBuffers inPtr workPtr cnfBytes.length w.length).size r) :
    let ρ := placementOfBuffers inPtr workPtr cnfBytes.length w.length
    ((cnfBytes.At inPtr).union ((canonWorkInit ρ w).At workPtr)).get?
      (ρ.base r + BitVec.ofNat 64 off) =
      if r = 0 then cnfBytes[off]?
      else if r = 1 then (canonWorkInit ρ w)[off]?
      else (canonWorkInit ρ w)[3456 + off]? := by
  intro ρ
  have hV := placementOfBuffers_valid hb hdj hw3
  have hfc_lt : cnfBytes.length < 2 ^ 64 := lt_of_add_lt_right hb.in_fit
  have hfw_lt : (canonWorkInit ρ w).length < 2 ^ 64 := by
    rw [canonWorkInit_length]; exact lt_of_add_lt_right hb.work_fit
  have hget_w : ∀ k, k < (canonWorkInit ρ w).length →
      (((canonWorkInit ρ w).At workPtr)[workPtr + BitVec.ofNat 64 k]?.or
        (cnfBytes.At inPtr)[workPtr + BitVec.ofNat 64 k]?) = (canonWorkInit ρ w)[k]? := by
    intro k hk
    have hm_w : ((canonWorkInit ρ w).At workPtr)[workPtr + BitVec.ofNat 64 k]? =
        (canonWorkInit ρ w)[k]? := by
      rw [← Std.ExtHashMap.get?_eq_getElem?]
      exact get?_At_idx _ workPtr k (Nat.lt_trans hk hfw_lt) (Nat.le_of_lt hfw_lt)
    rw [hm_w, List.getElem?_eq_getElem hk]
    cases (cnfBytes.At inPtr)[workPtr + BitVec.ofNat 64 k]? <;> rfl
  rw [Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union]
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · have hnot : ρ.base 0 + BitVec.ofNat 64 off ∉ (canonWorkInit ρ w).At workPtr := by
      intro hm_w; rw [mem_At_iff, canonWorkInit_length] at hm_w
      rcases hm_w with ⟨j, hj, hje⟩
      have h1in : inRegion ρ 0 (ρ.base 0 + BitVec.ofNat 64 off) := ⟨off, hoff, rfl⟩
      by_cases hj3 : j < 3456
      · exact hV.disjoint 0 (by decide) 1 (by decide) (by decide) _ h1in ⟨j, hj3, hje⟩
      · have hge := Nat.le_of_not_lt hj3
        exact hV.disjoint 0 (by decide) 2 (by decide) (by decide) _ h1in
          ⟨j - 3456, Nat.sub_lt_sub_right hge hj, hje.trans (bv64_add3456_sub hge).symm⟩
    rw [Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?]
    have hs0 : ρ.size 0 = cnfBytes.length := rfl; rw [hs0] at hoff
    exact get?_At_idx cnfBytes inPtr off (Nat.lt_trans hoff hfc_lt) (Nat.le_of_lt hfc_lt)
  · have hs1 : ρ.size 1 = 3456 := rfl; rw [hs1] at hoff
    exact hget_w off (by rw [canonWorkInit_length]; exact Nat.lt_of_lt_of_le hoff hw3)
  · have hs2 : ρ.size 2 = w.length - 3456 := rfl; rw [hs2] at hoff
    have hwa : ρ.base 2 + BitVec.ofNat 64 off = workPtr + BitVec.ofNat 64 (3456 + off) :=
      LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr 3456 off
    rw [hwa]
    exact hget_w (3456 + off) (by rw [canonWorkInit_length]; exact add_sub_lt_of_lt hw3 hoff)

private theorem canonWorkInit_load_slot {inPtr workPtr : BitVec 64} {cnfBytes w : List UInt8}
    (hb : DetBuffersFit inPtr workPtr cnfBytes.length w.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr w.length) (hw3 : 3456 ≤ w.length)
    {q : Nat} (hq : fullM6HdrDesc.slotKind q ≠ .scal) :
    let ρ := placementOfBuffers inPtr workPtr cnfBytes.length w.length
    let m := (cnfBytes.At inPtr).union ((canonWorkInit ρ w).At workPtr)
    loadVal m i64 (ρ.base 1 + BitVec.ofNat 64 (8 * q)) =
      some (if q = 290 then ρ.base 0 else ρ.base 2) := by
  intro ρ m
  have hq3456 : 8 * q + 8 ≤ 3456 := StructDesc.slotKind_ne_scal_bounds hq
  have hbs : Mem.loadBytes m (ρ.base 1 + BitVec.ofNat 64 (8 * q)) 8 =
      some (Int.toBytes 8 (if q = 290 then ρ.base 0 else ρ.base 2).toInt) := by
    rw [loadBytes_eq_some_iff]
    refine ⟨Int.toBytes_length _ _, fun k hk => ?_⟩
    rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
      canonWorkInit_get? hb hdj hw3 (by decide) (add_lt_of_div8_lt hq3456 hk)]
    exact canonWorkInit_slot ρ hw3 hq hk
  have hlv := loadVal_i64_of_loadBytes hbs
  rwa [BitVec.ofInt_ofBytes_toBytes 64 8 rfl _] at hlv

private theorem canonWorkInit_mappedEq {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {cnfBytes w₁ w₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length w₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length w₂.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ w₁.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ w₂.length)
    (hw_len : w₁.length = w₂.length) (hw3456 : 3456 ≤ w₁.length) :
    let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length w₁.length
    let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length w₂.length
    let m₁ := (cnfBytes.At inPtr₁).union ((canonWorkInit ρ₁ w₁).At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union ((canonWorkInit ρ₂ w₂).At workPtr₂)
    ∀ r < kissatRelocCfg.numRegions, ∀ off < ρ₁.size r,
      (m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)).isSome ↔
        (m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)).isSome := by
  intro ρ₁ ρ₂ m₁ m₂ r hr off hoff
  have hw2_3456 : 3456 ≤ w₂.length := hw_len ▸ hw3456
  have hoff₂ : off < ρ₂.size r := placementOfBuffers_size_eq hw_len r hr ▸ hoff
  rw [canonWorkInit_get? hbuf₁ hdj₁ hw3456 hr hoff,
    canonWorkInit_get? hbuf₂ hdj₂ hw2_3456 hr hoff₂]
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · simp only [↓reduceIte]
  · have hs1 : ρ₁.size 1 = 3456 := rfl; rw [hs1] at hoff
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h1 : off < (canonWorkInit ρ₁ w₁).length := by
      rw [canonWorkInit_length]; exact Nat.lt_of_lt_of_le hoff hw3456
    have h2 : off < (canonWorkInit ρ₂ w₂).length := by
      rw [canonWorkInit_length]; exact Nat.lt_of_lt_of_le hoff hw2_3456
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]; simp only [Option.isSome_some]
  · have hs2 : ρ₁.size 2 = w₁.length - 3456 := rfl; rw [hs2] at hoff
    have hs2' : ρ₂.size 2 = w₂.length - 3456 := rfl; rw [hs2'] at hoff₂
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h1 : 3456 + off < (canonWorkInit ρ₁ w₁).length := by
      rw [canonWorkInit_length]; exact add_sub_lt_of_lt hw3456 hoff
    have h2 : 3456 + off < (canonWorkInit ρ₂ w₂).length := by
      rw [canonWorkInit_length]; exact add_sub_lt_of_lt hw2_3456 hoff₂
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]; simp only [Option.isSome_some]

private theorem canonWorkInit_scalarBytes {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {cnfBytes w₁ w₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length w₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length w₂.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ w₁.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ w₂.length)
    (hw_len : w₁.length = w₂.length) (hw3456 : 3456 ≤ w₁.length)
    (hw_scal : kissatScalarBytesEq w₁ w₂) :
    let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length w₁.length
    let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length w₂.length
    let m₁ := (cnfBytes.At inPtr₁).union ((canonWorkInit ρ₁ w₁).At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union ((canonWorkInit ρ₂ w₂).At workPtr₂)
    ∀ r < kissatRelocCfg.numRegions, ∀ off < ρ₁.size r,
      kissatRelocCfg.isScalarByte r off = true →
      m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) =
        m₂.get? (ρ₂.base r + BitVec.ofNat 64 off) := by
  intro ρ₁ ρ₂ m₁ m₂ r hr off hoff hsc
  have hw2_3456 : 3456 ≤ w₂.length := hw_len ▸ hw3456
  have hoff₂ : off < ρ₂.size r := placementOfBuffers_size_eq hw_len r hr ▸ hoff
  rw [canonWorkInit_get? hbuf₁ hdj₁ hw3456 hr hoff,
    canonWorkInit_get? hbuf₂ hdj₂ hw2_3456 hr hoff₂]
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · simp only [↓reduceIte]
  · have hs1 : ρ₁.size 1 = 3456 := rfl; rw [hs1] at hoff
    have hsc' := (kissat_isScalarByte_iff hoff).mp hsc
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [canonWorkInit_scalar ρ₁ w₁ hsc', canonWorkInit_scalar ρ₂ w₂ hsc']
    exact hw_scal.2 off (Nat.lt_of_lt_of_le hoff hw3456) hsc'
  · have hs2 : ρ₁.size 2 = w₁.length - 3456 := rfl; rw [hs2] at hoff
    have hsc' := isKissatScalarOff_of_ge (Nat.le_add_right 3456 off)
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [canonWorkInit_scalar ρ₁ w₁ hsc', canonWorkInit_scalar ρ₂ w₂ hsc']
    exact hw_scal.2 (3456 + off) (add_sub_lt_of_lt hw3456 hoff) hsc'

private theorem canonWorkInit_ptrSlots {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {cnfBytes w₁ w₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length w₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length w₂.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ w₁.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ w₂.length)
    (hw_len : w₁.length = w₂.length) (hw3456 : 3456 ≤ w₁.length) :
    let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length w₁.length
    let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length w₂.length
    let m₁ := (cnfBytes.At inPtr₁).union ((canonWorkInit ρ₁ w₁).At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union ((canonWorkInit ρ₂ w₂).At workPtr₂)
    ∀ r < kissatRelocCfg.numRegions, ∀ sd, kissatRelocCfg.struct? r = some sd →
      ∀ q : Nat, sd.slotKind q ≠ .scal → ∀ v₁ v₂ : BitVec 64,
        loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some v₁ →
        loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some v₂ →
        ValRel kissatRelocCfg ρ₁ ρ₂ (RKind.ofCellKind (sd.slotKind q)) i64 v₁ v₂ := by
  intro ρ₁ ρ₂ m₁ m₂ r hr sd hsd q hq v₁ v₂ hl1 hl2
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · cases hsd
  · have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
    rw [hsd1, Option.some.injEq] at hsd; subst hsd
    rw [canonWorkInit_load_slot hbuf₁ hdj₁ hw3456 hq, Option.some.injEq] at hl1
    rw [canonWorkInit_load_slot hbuf₂ hdj₂ (hw_len ▸ hw3456) hq, Option.some.injEq] at hl2
    rcases fullM6HdrDesc_slotKind_mem hq with ⟨hq290, hsk⟩ | ⟨_, _, hne, _, hsk⟩
    · subst hq290; rw [hsk]; simp only [↓reduceIte] at hl1 hl2; subst hl1; subst hl2
      exact ⟨by decide, by decide, 0, Nat.le_refl 0, Nat.zero_le _,
        (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
    · rw [hsk]; simp only [hne, ↓reduceIte] at hl1 hl2; subst hl1; subst hl2
      exact ⟨by decide, by rw [Placement.delta, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  · cases hsd

private theorem canonWorkInit_fieldRanges (ρ : Placement) (m : Mem 64) :
    ∀ r < kissatRelocCfg.numRegions, ∀ sd, kissatRelocCfg.struct? r = some sd →
      FieldRangeOk ρ r sd m := by
  intro r hr sd hsd _ hfr
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · cases hsd
  · rw [show kissatRelocCfg.struct? 1 = some fullM6HdrDesc from rfl, Option.some.injEq] at hsd
    subst hsd; cases hfr
  · cases hsd

theorem memRel_canonWorkInit {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {cnfBytes w₁ w₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length w₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length w₂.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ w₁.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ w₂.length)
    (hw_len : w₁.length = w₂.length) (hw3456 : 3456 ≤ w₁.length)
    (hw_scal : kissatScalarBytesEq w₁ w₂) :
    let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length w₁.length
    let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length w₂.length
    let m₁ := (cnfBytes.At inPtr₁).union ((canonWorkInit ρ₁ w₁).At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union ((canonWorkInit ρ₂ w₂).At workPtr₂)
    MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂ :=
  { dom₁ := canonWorkInit_dom
    dom₂ := canonWorkInit_dom
    mappedEq := canonWorkInit_mappedEq hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456
    scalarBytes := canonWorkInit_scalarBytes hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456 hw_scal
    ptrSlots := canonWorkInit_ptrSlots hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456
    fieldRanges₁ := canonWorkInit_fieldRanges _ _
    fieldRanges₂ := canonWorkInit_fieldRanges _ _ }

/-! ## 3. Post-Memory Read-Back (`readU64LE`, `extractSolverModel`, `kissatScalarBytesEq`) -/

private theorem lor_shiftLeft_eq_add {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : k ≤ i
  · have ha0 : a / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hik))
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [show 2 ^ i = 2 ^ k * 2 ^ (i - k) by rw [← Nat.pow_add, Nat.add_sub_of_le hik],
        Nat.mul_comm b (2 ^ k), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha, Nat.zero_add]
    simp only [decide_eq_true hik, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow, ha0, hdiv]
    rfl
  · have hi_lt : i < k := Nat.lt_of_not_ge hik
    have hk_div : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [show 2 ^ k = 2 ^ i * 2 ^ (k - i) by
          rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi_lt)],
        Nat.mul_comm (2 ^ i) _, ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    have hk_even : b * 2 ^ (k - i) % 2 = 0 := by
      have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        conv => lhs; rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt hi_lt), Nat.pow_succ']
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_mod_right]
    simp only [decide_eq_false hik, Bool.false_and, Bool.or_false, Nat.testBit,
      Nat.shiftRight_eq_div_pow, hk_div]
    rw [Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
      Nat.add_mod, hk_even, Nat.add_zero, Nat.mod_mod]

private theorem lor8_step {x k : Nat} (hx : x < 2 ^ k) (b : UInt8) :
    x ||| (b.toNat <<< k) < 2 ^ (k + 8) := by
  rw [lor_shiftLeft_eq_add hx]
  have h1 : (b.toNat + 1) * 2 ^ k ≤ 256 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) b.toNat_lt
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : 256 * 2 ^ k = 2 ^ (k + 8) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, Nat.add_comm]
  rw [← h2, Nat.add_comm]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) h1

private theorem ofBytes_eq_natCast (bs : List UInt8) :
    Int.ofBytes bs = (Nat.ofBytes bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Int.ofBytes bs * 256 + b.toNat = ((Nat.ofBytes bs * 256 + b.toNat : Nat) : Int)
    rw [ih, Int.natCast_add, Int.natCast_mul]; rfl

private theorem rev8_add (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :
    a7 + a6 + a5 + a4 + a3 + a2 + a1 + a0 = a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 := by
  rw [Nat.add_comm _ a0, Nat.add_comm _ a1, ← Nat.add_assoc, Nat.add_comm _ a2, ← Nat.add_assoc,
    Nat.add_comm _ a3, ← Nat.add_assoc, Nat.add_comm _ a4, ← Nat.add_assoc,
    Nat.add_comm _ a5, ← Nat.add_assoc, Nat.add_comm a7 a6, ← Nat.add_assoc]

private theorem ofBytes8_eq_le (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (BitVec.ofInt 64 (Int.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7])).toNat =
      b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24) |||
        (b4.toNat <<< 32) ||| (b5.toNat <<< 40) ||| (b6.toNat <<< 48) ||| (b7.toNat <<< 56) := by
  have h0 : b0.toNat < 2 ^ 8 := b0.toNat_lt
  have h1 := lor8_step h0 b1; have h2 := lor8_step h1 b2; have h3 := lor8_step h2 b3
  have h4 := lor8_step h3 b4; have h5 := lor8_step h4 b5; have h6 := lor8_step h5 b6
  have h7 := lor8_step h6 b7
  have hlor : b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24) |||
        (b4.toNat <<< 32) ||| (b5.toNat <<< 40) ||| (b6.toNat <<< 48) ||| (b7.toNat <<< 56) =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
        b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
    rw [lor_shiftLeft_eq_add h6, lor_shiftLeft_eq_add h5, lor_shiftLeft_eq_add h4,
      lor_shiftLeft_eq_add h3, lor_shiftLeft_eq_add h2, lor_shiftLeft_eq_add h1,
      lor_shiftLeft_eq_add h0]
  have hnat : Nat.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7] =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
        b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
    dsimp only [Nat.ofBytes, List.foldr_cons, List.foldr_nil]
    rw [Nat.zero_mul, Nat.zero_add]; simp only [Nat.add_mul, Nat.mul_assoc]
    exact rev8_add b0.toNat (b1.toNat * 2 ^ 8) (b2.toNat * 2 ^ 16) (b3.toNat * 2 ^ 24)
      (b4.toNat * 2 ^ 32) (b5.toNat * 2 ^ 40) (b6.toNat * 2 ^ 48) (b7.toNat * 2 ^ 56)
  rw [ofBytes_eq_natCast, hnat, BitVec.toNat_ofInt,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (hlor ▸ h7)), Int.toNat_natCast,
    ← hlor]

theorem readU64LE_eq_loadVal {bs : List UInt8} {off : Nat} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) (hoff : off + 8 ≤ bs.length) :
    ∃ v : BitVec 64,
      loadVal m i64 (p + BitVec.ofNat 64 off) = some v ∧ readU64LE bs off = v := by
  have hlt : ∀ k < 8, off + k < bs.length := fun k hk =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hoff
  let ext := [bs[off]'(hlt 0 (by decide)), bs[off + 1]'(hlt 1 (by decide)),
    bs[off + 2]'(hlt 2 (by decide)), bs[off + 3]'(hlt 3 (by decide)),
    bs[off + 4]'(hlt 4 (by decide)), bs[off + 5]'(hlt 5 (by decide)),
    bs[off + 6]'(hlt 6 (by decide)), bs[off + 7]'(hlt 7 (by decide))]
  have hbs : Mem.loadBytes m (p + BitVec.ofNat 64 off) 8 = some ext := by
    rw [loadBytes_eq_some_iff]
    refine ⟨rfl, fun k hk => ?_⟩
    rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
      LeanQbe.T.DetGrind.bytesAt_get?_of_sep hlen hm (hlt k hk)]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 8 n))
  refine ⟨BitVec.ofInt 64 (Int.ofBytes ext), loadVal_i64_of_loadBytes hbs, ?_⟩
  apply BitVec.eq_of_toNat_eq; rw [ofBytes8_eq_le]; unfold readU64LE
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · dsimp only
    have hg : ∀ (k : Nat) (hk : k < 8), bs[off + k]?.getD 0 = bs[off + k]'(hlt k hk) := by
      intro k hk; rw [List.getElem?_eq_getElem (hlt k hk)]; rfl
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
      hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]; rfl
  · let u : Nat → UInt8 := fun k => bs[off + k]?.getD 0
    exact lor8_step (lor8_step (lor8_step (lor8_step (lor8_step (lor8_step
      (lor8_step (u 0).toNat_lt (u 1)) (u 2)) (u 3)) (u 4)) (u 5)) (u 6)) (u 7)

theorem kissatScalarBytesEq_of_memRel {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen workLen : Nat} {wOut₁ wOut₂ : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen workLen)
    (_hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen workLen)
    (hw3456 : 3456 ≤ workLen) (hl1 : wOut₁.length = workLen) (hl2 : wOut₂.length = workLen)
    (hm : MemRel kissatRelocCfg
      (placementOfBuffers inPtr₁ workPtr₁ inLen workLen)
      (placementOfBuffers inPtr₂ workPtr₂ inLen workLen) m₁ m₂)
    (hw1 : (bytes workPtr₁ wOut₁ ⋆ R₁) m₁) (hw2 : (bytes workPtr₂ wOut₂ ⋆ R₂) m₂) :
    kissatScalarBytesEq wOut₁ wOut₂ := by
  have _ := hw3456
  have hfit : workLen ≤ 2 ^ 64 := Nat.le_of_lt (lt_of_add_lt_right hbuf₁.work_fit)
  refine ⟨hl1.trans hl2.symm, fun off hoff hsc => ?_⟩
  have hoff2 : off < wOut₂.length := (hl1.trans hl2.symm) ▸ hoff
  have h1_eq : m₁.get? (workPtr₁ + BitVec.ofNat 64 off) = wOut₁[off]? := by
    rw [LeanQbe.T.DetGrind.bytesAt_get?_of_sep (hl1 ▸ hfit) hw1 hoff, List.getElem?_eq_getElem hoff]
  have h2_eq : m₂.get? (workPtr₂ + BitVec.ofNat 64 off) = wOut₂[off]? := by
    rw [LeanQbe.T.DetGrind.bytesAt_get?_of_sep (hl2 ▸ hfit) hw2 hoff2,
      List.getElem?_eq_getElem hoff2]
  rw [← h1_eq, ← h2_eq]
  by_cases h3 : off < 3456
  · exact hm.scalarBytes 1 (by decide) off h3 ((kissat_isScalarByte_iff h3).mpr hsc)
  · have hge := Nat.le_of_not_lt h3
    rw [← bv64_add3456_sub (p := workPtr₁) hge, ← bv64_add3456_sub (p := workPtr₂) hge]
    exact hm.scalarBytes 2 (by decide) (off - 3456) (Nat.sub_lt_sub_right hge (hl1 ▸ hoff)) rfl

theorem m6ExtBytes_eq_of_memRel {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen workLen : Nat} {wOut₁ wOut₂ : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen workLen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen workLen)
    (hw3456 : 3456 ≤ workLen) (hl1 : wOut₁.length = workLen) (hl2 : wOut₂.length = workLen)
    (hm : MemRel kissatRelocCfg
      (placementOfBuffers inPtr₁ workPtr₁ inLen workLen)
      (placementOfBuffers inPtr₂ workPtr₂ inLen workLen) m₁ m₂)
    (hw1 : (bytes workPtr₁ wOut₁ ⋆ R₁) m₁) (hw2 : (bytes workPtr₂ wOut₂ ⋆ R₂) m₂) :
    wOut₁.take 2304 = wOut₂.take 2304 := by
  have hsc := kissatScalarBytesEq_of_memRel hbuf₁ hbuf₂ hw3456 hl1 hl2 hm hw1 hw2
  apply List.ext_getElem?; intro off
  by_cases hoff : off < 2304
  · rw [List.getElem?_take, List.getElem?_take]; simp only [hoff, ↓reduceIte]
    exact hsc.2 off (hl1 ▸ Nat.lt_of_lt_of_le hoff (Nat.le_trans (by decide : 2304 ≤ 3456) hw3456))
      (isKissatScalarOff_of_lt hoff)
  · have hnone : ∀ w : List UInt8, (w.take 2304)[off]? = none := fun w =>
      List.getElem?_eq_none
        (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_not_lt hoff))
    rw [hnone, hnone]

theorem extractSolverModel_eq_of_memRel {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen workLen : Nat} {wOut₁ wOut₂ : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen workLen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen workLen)
    (hw3456 : 3456 ≤ workLen) (hl1 : wOut₁.length = workLen) (hl2 : wOut₂.length = workLen)
    (hm : MemRel kissatRelocCfg
      (placementOfBuffers inPtr₁ workPtr₁ inLen workLen)
      (placementOfBuffers inPtr₂ workPtr₂ inLen workLen) m₁ m₂)
    (hw1 : (bytes workPtr₁ wOut₁ ⋆ R₁) m₁) (hw2 : (bytes workPtr₂ wOut₂ ⋆ R₂) m₂)
    (hvals_ge : 3456 ≤ (readU64LE wOut₁ 2368 - workPtr₁).toNat) :
    extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂ := by
  have hfit1 : wOut₁.length ≤ 2 ^ 64 := hl1 ▸ Nat.le_of_lt (lt_of_add_lt_right hbuf₁.work_fit)
  have hfit2 : wOut₂.length ≤ 2 ^ 64 := hl2 ▸ Nat.le_of_lt (lt_of_add_lt_right hbuf₂.work_fit)
  have hscal := kissatScalarBytesEq_of_memRel hbuf₁ hbuf₂ hw3456 hl1 hl2 hm hw1 hw2
  have hmv : readU64LE wOut₁ 2304 = readU64LE wOut₂ 2304 := by
    apply readU64LE_congr; intro k hk
    have hlt3456 : 2304 + k < 3456 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk 2304) (by decide)
    have hsc_k : isKissatScalarOff (2304 + k) = true := by
      unfold isKissatScalarOff
      simp only [decide_eq_true (Nat.le_add_right 2304 k), decide_eq_true hlt3456, Bool.and_self,
        ↓reduceIte, Nat.add_sub_cancel_left, Nat.div_eq_of_lt hk]; decide
    exact hscal.2 (2304 + k) (hl1 ▸ Nat.lt_of_lt_of_le hlt3456 hw3456) hsc_k
  obtain ⟨vp1, hlv1, hv1_eq⟩ := readU64LE_eq_loadVal hfit1 hw1
    (hl1 ▸ Nat.le_trans (by decide) hw3456 : 2368 + 8 ≤ wOut₁.length)
  obtain ⟨vp2, hlv2, hv2_eq⟩ := readU64LE_eq_loadVal hfit2 hw2
    (hl2 ▸ Nat.le_trans (by decide) hw3456 : 2368 + 8 ≤ wOut₂.length)
  have hvrel := hm.ptrSlots 1 (by decide) fullM6HdrDesc rfl 296 (by decide) vp1 vp2 hlv1 hlv2
  rw [show fullM6HdrDesc.slotKind 296 = .ptr 2 false by decide] at hvrel
  have hvp_shift : vp2 - workPtr₂ = vp1 - workPtr₁ := by
    rcases hvrel with ⟨_, hv2⟩
    dsimp only [Placement.delta, placementOfBuffers] at hv2
    rw [hv2]; exact bv64_shift_cancel vp1 workPtr₁ workPtr₂ 3456#64
  unfold extractSolverModel; dsimp only; rw [hmv, hv1_eq, hv2_eq, hvp_shift]
  let s := (vp1 - workPtr₁).toNat
  let e := s + 2 * (readU64LE wOut₂ 2304).toNat
  have hlen_ext : (wOut₁.extract s e).length = (wOut₂.extract s e).length := by
    simp only [List.extract, List.length_take, List.length_drop, hl1, hl2]
  apply List.ext_getElem?; intro k
  by_cases hk : k < (wOut₁.extract s e).length
  · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlen_ext ▸ hk)]
    simp only [List.extract, List.getElem_take, List.getElem_drop]
    have hk_drop : k < wOut₁.length - s := by
      simp only [List.extract, List.length_take, List.length_drop] at hk
      exact Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
    have hs_le : s ≤ wOut₁.length :=
      Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.lt_of_le_of_lt (Nat.zero_le k) hk_drop))
    have hoff_lt : s + k < wOut₁.length := add_sub_lt_of_lt hs_le hk_drop
    have hge_s : 3456 ≤ s := by dsimp only [s]; rw [← hv1_eq]; exact hvals_ge
    have heq := hscal.2 _ hoff_lt
      (isKissatScalarOff_of_ge (Nat.le_trans hge_s (Nat.le_add_right s k)))
    rwa [List.getElem?_eq_getElem hoff_lt,
      List.getElem?_eq_getElem ((hl1.trans hl2.symm) ▸ hoff_lt)] at heq
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk),
      List.getElem?_eq_none (hlen_ext ▸ Nat.le_of_not_lt hk)]

/-- Canonical mask projecting a work buffer onto its scalar-byte equivalence class (`0` on pointer
slots in `[2304, 3456)`). -/
def maskKissatScalars (w : List UInt8) : List UInt8 :=
  w.mapIdx fun off b => if isKissatScalarOff off then b else 0

theorem maskKissatScalars_length (w : List UInt8) :
    (maskKissatScalars w).length = w.length := by
  unfold maskKissatScalars; exact List.length_mapIdx

theorem kissatScalarBytesEq_iff_mask {w1 w2 : List UInt8} :
    kissatScalarBytesEq w1 w2 ↔ maskKissatScalars w1 = maskKissatScalars w2 := by
  constructor
  · rintro ⟨hlen, hsc⟩
    apply List.ext_getElem?; intro i
    unfold maskKissatScalars; rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
    by_cases hi : i < w1.length
    · cases hc : isKissatScalarOff i
      · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]; rfl
      · rw [hsc i hi hc]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
        List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hi)]
  · intro heq
    have hlen : w1.length = w2.length := by
      have := congrArg List.length heq
      rwa [maskKissatScalars_length, maskKissatScalars_length] at this
    refine ⟨hlen, fun off _ hsc => ?_⟩
    have hget := congrArg (fun xs : List UInt8 => xs[off]?) heq
    unfold maskKissatScalars at hget
    rw [List.getElem?_mapIdx, List.getElem?_mapIdx] at hget
    simp only [hsc, ↓reduceIte, Option.map_id'] at hget; exact hget

theorem kissatScalarBytesEq_mask_self (w : List UInt8) :
    kissatScalarBytesEq w (maskKissatScalars w) := by
  rw [kissatScalarBytesEq_iff_mask]
  apply List.ext_getElem?; intro i
  unfold maskKissatScalars
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx, List.getElem?_mapIdx]
  cases w[i]? with
  | none => rfl
  | some _ => dsimp only [Option.map_some]; cases isKissatScalarOff i <;> rfl

end

end LeanQbe.T.Examples.Kissat.DetReloc
