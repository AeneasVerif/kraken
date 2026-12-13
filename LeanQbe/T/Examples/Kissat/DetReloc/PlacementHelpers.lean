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
    inPtr.toNat + inLen < 2 ^ 64 := by have := h.inHeadroom; omega

theorem DetBuffersFit.work_fit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersFit inPtr workPtr inLen workLen) :
    workPtr.toNat + workLen < 2 ^ 64 := by have := h.workHeadroom; omega

theorem DetBuffersOk.toFit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (h : DetBuffersOk inPtr workPtr inLen workLen) :
    DetBuffersFit inPtr workPtr inLen workLen :=
  ⟨h.in_ne, h.work_ne, h.work_align, by have := h.in_slack; omega,
    by have := h.work_slack; omega, h.total_lt⟩

theorem DetBuffersOk.exists_canon {inLen workLen : Nat} (hfit : inLen + workLen < 2 ^ 56) :
    ∃ p : BitVec 64 × BitVec 64,
      DetBuffersOk p.1 p.2 inLen workLen ∧ DisjointBytes p.1 inLen p.2 workLen := by
  obtain ⟨p, hok, hdj⟩ := DetPlacementOk.exists_canon_twoBuf64 (mask := kissatScalarMask) hfit
  exact ⟨p, hok, hdj⟩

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
  omega

/-- Kernel-fast region size equality for two `placementOfBuffers` placements with equal buffer
lengths. Explicit `change` goals force `.size 0`/`.size 1` WHNF reduction without triggering slow
structural `Placement` comparison in Lean's kernel. -/
public theorem placementOfBuffers_size_eq {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen w₁ w₂ : Nat} (hw : w₁ = w₂) :
    ∀ r < kissatRelocCfg.numRegions,
      (placementOfBuffers inPtr₁ workPtr₁ inLen w₁).size r =
      (placementOfBuffers inPtr₂ workPtr₂ inLen w₂).size r := by
  intro r hr; change r < 3 at hr
  match r with
  | 0 => change inLen = inLen; rfl
  | 1 => change 3456 = 3456; rfl
  | 2 => change w₁ - fullM6HdrBytes = w₂ - fullM6HdrBytes; rw [hw]
  | n + 3 => omega

theorem placementOfBuffers_valid {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr inLen workLen)
    (hdj : DisjointBytes inPtr inLen workPtr workLen) (hw : 3456 ≤ workLen) :
    ValidPlacement kissatRelocCfg (placementOfBuffers inPtr workPtr inLen workLen) := by
  let ρ := placementOfBuffers inPtr workPtr inLen workLen
  have hb0 : ρ.base 0 = inPtr := rfl
  have hb1 : ρ.base 1 = workPtr := rfl
  have hb2 : ρ.base 2 = workPtr + 3456#64 := rfl
  have hs0 : ρ.size 0 = inLen := rfl
  have hs1 : ρ.size 1 = 3456 := rfl
  have hs2 : ρ.size 2 = workLen - 3456 := rfl
  have hfit_in := hbuf.inHeadroom
  have hfit_w := hbuf.workHeadroom
  have hbase2_nat : (workPtr + 3456#64).toNat = workPtr.toNat + 3456 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (3456 : Nat) % 2 ^ 64 = 3456 := by decide
    rw [this, Nat.mod_eq_of_lt (by omega)]
  refine
    { nonnull := fun r hr => by
        rw [kissatRelocCfg_numRegions] at hr
        match r with
        | 0 => rw [hb0]; exact hbuf.inNe0
        | 1 => rw [hb1]; exact hbuf.workNe0
        | 2 =>
          rw [hb2]; intro h0
          have := congrArg BitVec.toNat h0
          rw [hbase2_nat] at this; change workPtr.toNat + 3456 = 0 at this; omega
        | n + 3 => omega
      alignBound := fun r hr => by
        rw [kissatRelocCfg_numRegions] at hr
        match r with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | n + 3 => omega
      aligned := fun r hr => by
        rw [kissatRelocCfg_numRegions] at hr
        match r with
        | 0 => exact Nat.one_dvd _
        | 1 => rw [hb1]; exact Nat.dvd_of_mod_eq_zero hbuf.workAlign64
        | 2 =>
          have hal2 : 2 ^ kissatRelocCfg.alignLog2 2 = 64 := rfl
          rw [hb2, hal2]
          exact Nat.dvd_of_mod_eq_zero (by rw [hbase2_nat]; have := hbuf.workAlign64; omega)
        | n + 3 => omega
      structSize := fun r hr sd hsd => by
        rw [kissatRelocCfg_numRegions] at hr
        match r with
        | 0 => cases hsd
        | 1 =>
          have h1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [h1, Option.some.injEq] at hsd; subst hsd; rw [hs1]
          dsimp [fullM6HdrDesc]; omega
        | 2 => cases hsd
        | n + 3 => omega
      fits := fun r hr => by
        rw [kissatRelocCfg_numRegions] at hr
        have hrs : relocSlack = 2 ^ 40 := rfl
        match r with
        | 0 => rw [hb0, hs0]; omega
        | 1 => rw [hb1, hs1]; omega
        | 2 => rw [hb2, hs2, hbase2_nat]; omega
        | n + 3 => omega
      totalSize := by
        change totalRegionSize kissatRelocCfg ρ < relocMaxTotalSize
        rw [kissat_totalRegionSize inPtr workPtr inLen workLen hw]
        have hmax : relocMaxTotalSize = 2 ^ 61 := rfl
        have h56 := hbuf.tot56; omega
      disjoint := fun r1 hr1 r2 hr2 hne p h1p h2p => by
        rw [kissatRelocCfg_numRegions] at hr1 hr2
        rcases h1p with ⟨o1, ho1, rfl⟩
        rcases h2p with ⟨o2, ho2, hpeq⟩
        have hadd : ∀ (b : BitVec 64) (sz o : Nat),
            b.toNat + sz < 2 ^ 64 → o < sz → (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
          intro b sz o hb ho
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have hpeq_nat := congrArg BitVec.toNat hpeq
        match r1, r2 with
        | 0, 0 => exact absurd rfl hne
        | 1, 1 => exact absurd rfl hne
        | 2, 2 => exact absurd rfl hne
        | 0, 1 =>
          rw [hb0, hb1] at hpeq_nat; rw [hs0] at ho1; rw [hs1] at ho2
          rw [hadd inPtr inLen o1 (by omega) ho1, hadd workPtr workLen o2 (by omega) (by omega)]
            at hpeq_nat
          rcases hdj with rfl | h0 | hlt | hlt <;> omega
        | 1, 0 =>
          rw [hb1, hb0] at hpeq_nat; rw [hs1] at ho1; rw [hs0] at ho2
          rw [hadd workPtr workLen o1 (by omega) (by omega), hadd inPtr inLen o2 (by omega) ho2]
            at hpeq_nat
          rcases hdj with h0 | h0 | hlt | hlt <;> omega
        | 0, 2 =>
          rw [hb0, hb2] at hpeq_nat; rw [hs0] at ho1; rw [hs2] at ho2
          rw [hadd inPtr inLen o1 (by omega) ho1,
            hadd (workPtr + 3456#64) (workLen - 3456) o2 (by rw [hbase2_nat]; omega) ho2,
            hbase2_nat] at hpeq_nat
          rcases hdj with rfl | h0 | hlt | hlt <;> omega
        | 2, 0 =>
          rw [hb2, hb0] at hpeq_nat; rw [hs2] at ho1; rw [hs0] at ho2
          rw [hadd (workPtr + 3456#64) (workLen - 3456) o1 (by rw [hbase2_nat]; omega) ho1,
            hadd inPtr inLen o2 (by omega) ho2, hbase2_nat] at hpeq_nat
          rcases hdj with h0 | h0 | hlt | hlt <;> omega
        | 1, 2 =>
          rw [hb1, hb2] at hpeq_nat; rw [hs1] at ho1; rw [hs2] at ho2
          rw [hadd workPtr workLen o1 (by omega) (by omega),
            hadd (workPtr + 3456#64) (workLen - 3456) o2 (by rw [hbase2_nat]; omega) ho2,
            hbase2_nat] at hpeq_nat
          omega
        | 2, 1 =>
          rw [hb2, hb1] at hpeq_nat; rw [hs2] at ho1; rw [hs1] at ho2
          rw [hadd (workPtr + 3456#64) (workLen - 3456) o1 (by rw [hbase2_nat]; omega) ho1,
            hadd workPtr workLen o2 (by omega) (by omega), hbase2_nat] at hpeq_nat
          omega
        | n + 3, _ => omega
        | _, n + 3 => omega }

theorem placementOfBuffers_relocMidFit {inPtr workPtr : BitVec 64} {inLen workLen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr inLen workLen) (hw : 3456 ≤ workLen) :
    RelocMidFit kissatRelocCfg (placementOfBuffers inPtr workPtr inLen workLen) := by
  have hsum := kissat_totalRegionSize inPtr workPtr inLen workLen hw
  have hA : 2 ^ kissatRelocCfg.maxAlignLog2 = 64 := by decide
  have hN : kissatRelocCfg.numRegions = 3 := rfl
  have hrs : relocSlack = 2 ^ 40 := rfl
  have h56 := hbuf.tot56
  dsimp only [RelocMidFit]
  rw [hsum, hA, hN, hrs]
  constructor <;> omega

theorem placementOfBuffers_scalRel_totalCap {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen workLen : Nat}
    (hbuf₁ : DetBuffersOk inPtr₁ workPtr₁ inLen workLen)
    (hbuf₂ : DetBuffersOk inPtr₂ workPtr₂ inLen workLen) (hw : 3456 ≤ workLen) :
    ScalRel kissatRelocCfg
      (placementOfBuffers inPtr₁ workPtr₁ inLen workLen)
      (placementOfBuffers inPtr₂ workPtr₂ inLen workLen)
      (.totalCap 0) i64 (BitVec.ofNat 64 workLen) := by
  have hwlt : workLen < 2 ^ 56 := by have := hbuf₁.total_lt; omega
  have hvn : (BitVec.ofNat 64 workLen).toNat = workLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum := kissat_totalRegionSize inPtr₁ workPtr₁ inLen workLen hw
  have hbound : ∀ (inP workP : BitVec 64) (hb : DetBuffersOk inP workP inLen workLen),
      ∀ r < kissatRelocCfg.numRegions,
        ((placementOfBuffers inP workP inLen workLen).base r).toNat + workLen + 1 < 2 ^ 64 := by
    intro inP workP hb r hr
    have hfit_in := hb.in_slack; have hfit_w := hb.work_slack
    have hbase2 : (workP + 3456#64).toNat = workP.toNat + 3456 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 3456 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [kissatRelocCfg_numRegions] at hr
    match r with
    | 0 => change inP.toNat + workLen + 1 < 2 ^ 64; omega
    | 1 => change workP.toNat + workLen + 1 < 2 ^ 64; omega
    | 2 => change (workP + 3456#64).toNat + workLen + 1 < 2 ^ 64; rw [hbase2]; omega
    | n + 3 => omega
  simp only [ScalRel, hvn, hsum]
  exact ⟨Nat.zero_le _, by omega, hbound inPtr₁ workPtr₁ hbuf₁, hbound inPtr₂ workPtr₂ hbuf₂⟩

theorem placementOfBuffers_scalRel_baseCap1 {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen workLen : Nat}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen workLen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen workLen) (hw : 3456 ≤ workLen) :
    ScalRel kissatRelocCfg
      (placementOfBuffers inPtr₁ workPtr₁ inLen workLen)
      (placementOfBuffers inPtr₂ workPtr₂ inLen workLen)
      (.baseCap 1 0) i64 (BitVec.ofNat 64 workLen) := by
  have hwlt : workLen < 2 ^ 56 := by have := hbuf₁.tot56; omega
  have hvn : (BitVec.ofNat 64 workLen).toNat = workLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum := kissat_totalRegionSize inPtr₁ workPtr₁ inLen workLen hw
  have hfit1 := hbuf₁.workHeadroom; have hfit2 := hbuf₂.workHeadroom
  simp only [ScalRel, hvn, hsum]
  exact ⟨by decide, Nat.zero_le _, by omega,
    by change workPtr₁.toNat + workLen + 1 < 2 ^ 64; omega,
    by change workPtr₂.toNat + workLen + 1 < 2 ^ 64; omega⟩

theorem placementOfBuffers_scalRel_regCap {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {inLen workLen : Nat} (hbuf : DetBuffersFit inPtr₁ workPtr₁ inLen workLen) :
    ScalRel kissatRelocCfg
      (placementOfBuffers inPtr₁ workPtr₁ inLen workLen)
      (placementOfBuffers inPtr₂ workPtr₂ inLen workLen)
      (.regCap 0 0) i64 (BitVec.ofNat 64 inLen) := by
  have hilt : inLen < 2 ^ 64 := by have := hbuf.tot56; omega
  have hvn : (BitVec.ofNat 64 inLen).toNat = inLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hilt]
  simp only [ScalRel, hvn]
  exact ⟨by decide, Nat.zero_le _, Nat.le_refl _⟩

theorem disjointBytes_of_bytes_sep {p1 p2 : BitVec 64} {bs1 bs2 : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : p1.toNat + bs1.length < 2 ^ 64) (h2 : p2.toNat + bs2.length < 2 ^ 64)
    (hm : (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ R) m) :
    DisjointBytes p1 bs1.length p2 bs2.length := by
  by_cases hlen1 : bs1.length = 0
  · exact .inl hlen1
  by_cases hlen2 : bs2.length = 0
  · exact .inr (.inl hlen2)
  right; right
  by_cases hdis : p1.toNat + bs1.length ≤ p2.toNat ∨ p2.toNat + bs2.length ≤ p1.toNat
  · exact hdis
  · exfalso
    rw [not_or] at hdis
    let k := max p1.toNat p2.toNat
    have hk1 : p1.toNat ≤ k ∧ k < p1.toNat + bs1.length := by omega
    have hk2 : p2.toNat ≤ k ∧ k < p2.toNat + bs2.length := by omega
    let a := BitVec.ofNat 64 k
    have ha1 : a = p1 + BitVec.ofNat 64 (k - p1.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have ha2 : a = p2 + BitVec.ofNat 64 (k - p2.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [sep_iff] at hm; rcases hm with ⟨m12, _, _, _, hm12, _⟩
    rw [sep_iff] at hm12; rcases hm12 with ⟨m1, m2, _, hdj2, hm1, hm2⟩
    have ha_m1 : a ∈ m1 := by
      rw [← hm1]; exact (mem_At_iff bs1 p1 a).mpr ⟨k - p1.toNat, by omega, ha1⟩
    have ha_m2 : a ∈ m2 := by
      rw [← hm2]; exact (mem_At_iff bs2 p2 a).mpr ⟨k - p2.toNat, by omega, ha2⟩
    have hbot := eq_empty_iff_forall_not_mem.mp hdj2 a
    rw [inter_eq, mem_inter_iff] at hbot
    exact hbot ⟨ha_m1, ha_m2⟩

/-! ## 2. Canonical Slot-Completion & Entry `MemRel` -/

def writeU64Slot (bs : List UInt8) (off : Nat) (v : BitVec 64) : List UInt8 :=
  let vb := Int.toBytes 8 v.toInt
  bs.mapIdx fun i b =>
    if off ≤ i ∧ i < off + 8 then vb[i - off]?.getD b else b

private theorem writeU64Slot_length (bs : List UInt8) (off : Nat) (v : BitVec 64) :
    (writeU64Slot bs off v).length = bs.length := by
  simp [writeU64Slot, List.length_mapIdx]

private theorem writeU64Slot_hit {bs : List UInt8} {q0 k : Nat} {v : BitVec 64}
    (hk : k < 8) (hlt : 8 * q0 + k < bs.length) :
    (writeU64Slot bs (8 * q0) v)[8 * q0 + k]? =
      (Int.toBytes 8 v.toInt)[k]? := by
  unfold writeU64Slot
  rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx]; exact hlt), List.getElem_mapIdx]
  have hcond : 8 * q0 ≤ 8 * q0 + k ∧ 8 * q0 + k < 8 * q0 + 8 := by omega
  simp only [hcond, and_self, ↓reduceIte, show 8 * q0 + k - 8 * q0 = k by omega]
  rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]
  rfl

private theorem writeU64Slot_miss {bs : List UInt8} {q0 idx : Nat} {v : BitVec 64}
    (hne : idx / 8 ≠ q0) :
    (writeU64Slot bs (8 * q0) v)[idx]? = bs[idx]? := by
  unfold writeU64Slot
  by_cases hlt : idx < bs.length
  · rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx]; exact hlt),
      List.getElem?_eq_getElem hlt, List.getElem_mapIdx]
    have hcond : ¬(8 * q0 ≤ idx ∧ idx < 8 * q0 + 8) := by omega
    simp [hcond]
  · rw [List.getElem?_eq_none (by rw [List.length_mapIdx]; omega),
      List.getElem?_eq_none (by omega)]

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
    | cons x xs ih => intro bs; simp only [List.foldl_cons]; rw [ih, writeU64Slot_length]
  rw [hfold, writeU64Slot_length]

theorem canonWorkInit_scalar (ρ : Placement) (w : List UInt8) {off : Nat}
    (hsc : isKissatScalarOff off = true) :
    (canonWorkInit ρ w)[off]? = w[off]? := by
  unfold isKissatScalarOff at hsc
  have hne290 : off / 8 ≠ 290 := by
    intro heq
    have h2304 : 2304 ≤ off ∧ off < 3456 := by omega
    have hslot : (off - 2304) / 8 = 2 := by omega
    simp only [decide_eq_true h2304.1, decide_eq_true h2304.2, Bool.and_self, ↓reduceIte,
      hslot] at hsc
    revert hsc; decide
  have hneq : ∀ q ∈ fullHdrDataPtrQs, off / 8 ≠ 288 + q := by
    intro q hq heq
    have hq_bd : q < 144 := by
      have : ∀ x ∈ fullHdrDataPtrQs, x < 144 := by decide
      exact this q hq
    have h2304 : 2304 ≤ off ∧ off < 3456 := by omega
    have hslot : (off - 2304) / 8 = q := by omega
    have hsub : ∀ x ∈ fullHdrDataPtrQs, x ∈ kissatHdrPtrSlots := by decide
    simp only [decide_eq_true h2304.1, decide_eq_true h2304.2, Bool.and_self, ↓reduceIte,
      hslot] at hsc
    have hmem_t : kissatHdrPtrSlots.contains q = true := List.contains_iff_mem.mpr (hsub q hq)
    rw [hmem_t] at hsc; cases hsc
  unfold canonWorkInit
  have hfold : ∀ (qs : List Nat) (bs : List UInt8), (∀ q ∈ qs, off / 8 ≠ 288 + q) →
      (qs.foldl (fun acc q => writeU64Slot acc (8 * (288 + q)) (ρ.base 2)) bs)[off]? =
        bs[off]? := by
    intro qs; induction qs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro bs hqs; simp only [List.foldl_cons]
      rw [ih _ (fun q hq => hqs q (List.mem_cons_of_mem x hq)),
        writeU64Slot_miss (hqs x List.mem_cons_self)]
  rw [hfold fullHdrDataPtrQs _ hneq, writeU64Slot_miss hne290]

private theorem fullM6HdrDesc_slotKind_mem {q : Nat} (hq : fullM6HdrDesc.slotKind q ≠ .scal) :
    (q = 290 ∧ fullM6HdrDesc.slotKind q = .ptrSlack 0 8) ∨
    (288 ≤ q ∧ q < 432 ∧ q ≠ 290 ∧ (q - 288) ∈ fullHdrDataPtrQs ∧
      fullM6HdrDesc.slotKind q = .ptr 2 false) := by
  have hbd := StructDesc.slotKind_ne_scal_bounds hq
  have hlt : q < 432 := by dsimp only [fullM6HdrDesc] at hbd; omega
  have hge288 : 288 ≤ q := by
    by_cases h288 : q < 288
    · exfalso
      unfold fullM6HdrDesc StructDesc.slotKind at hq
      have hq8 : 8 * q + 8 ≤ 3456 := by omega
      simp only [hq8, ↓reduceIte] at hq
      have hfind : ∀ (qs : List Nat) (t : Trie CellKind) (k : Nat), k < 288 →
          (qs.foldl (fun acc x => acc.insert (288 + x) (.ptr 2 false)) t).find? k =
            t.find? k := by
        intro qs; induction qs with
        | nil => intros; rfl
        | cons x xs ih =>
          intro t k hk; simp only [List.foldl_cons]
          rw [ih _ k hk, Trie.find?_insert_ne t (.ptr 2 false) (by omega)]
      have hnone : fullM6HdrPtrCells.find? q = none := by
        unfold fullM6HdrPtrCells
        rw [hfind _ _ q h288, Trie.find?_insert_ne Trie.empty (i := 290) (j := q)
          (CellKind.ptrSlack 0 8) (by omega), Trie.find?_empty]
      simp [hnone] at hq
    · omega
  unfold fullM6HdrDesc StructDesc.slotKind at hq ⊢
  have hq8 : 8 * q + 8 ≤ 3456 := by omega
  simp only [hq8, ↓reduceIte] at hq ⊢
  have hfind : ∀ (qs : List Nat) (t : Trie CellKind) (k : Nat),
      (qs.foldl (fun acc x => acc.insert (288 + x) (.ptr 2 false)) t).find? k =
        if qs.any (fun x => 288 + x == k) then some (.ptr 2 false) else t.find? k := by
    intro qs; induction qs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro t k; simp only [List.foldl_cons, List.any_cons]; rw [ih]
      by_cases h1 : xs.any (fun x' => 288 + x' == k) = true
      · simp [h1]
      · simp only [Bool.not_eq_true] at h1
        simp only [h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hq' : 288 + x = k
        · subst hq'; simp [Trie.find?_insert_self]
        · simp only [beq_false_of_ne hq', Bool.false_eq_true, ↓reduceIte]
          exact Trie.find?_insert_ne t (.ptr 2 false) (Ne.symm hq')
  have hmem2 : ∀ x ∈ fullHdrDataPtrQs, x ≠ 2 := by decide
  cases hfd : fullM6HdrPtrCells.find? q with
  | none => simp [hfd] at hq
  | some ck =>
    unfold fullM6HdrPtrCells at hfd; rw [hfind] at hfd
    split at hfd
    · next hany =>
      cases hfd
      obtain ⟨x, hx_mem, hx_eq⟩ := List.any_eq_true.mp hany
      simp only [beq_iff_eq] at hx_eq
      have hne2 : x ≠ 2 := hmem2 x hx_mem
      have hq_sub : q - 288 = x := by omega
      exact .inr ⟨hge288, hlt, by omega, hq_sub ▸ hx_mem, rfl⟩
    · by_cases hq290 : q = 290
      · subst hq290; rw [Trie.find?_insert_self] at hfd; cases hfd
        exact .inl ⟨rfl, rfl⟩
      · rw [Trie.find?_insert_ne Trie.empty (i := 290) (j := q)
          (CellKind.ptrSlack 0 8) (by omega), Trie.find?_empty] at hfd
        cases hfd

private theorem canonWorkInit_slot (ρ : Placement) {w : List UInt8} (hw : 3456 ≤ w.length)
    {q : Nat} (hq : fullM6HdrDesc.slotKind q ≠ .scal) {k : Nat} (hk : k < 8) :
    (canonWorkInit ρ w)[8 * q + k]? =
      (Int.toBytes 8 (if q = 290 then ρ.base 0 else ρ.base 2).toInt)[k]? := by
  have hq_lt : 8 * q + k < w.length := by
    have hbd := StructDesc.slotKind_ne_scal_bounds hq
    dsimp [fullM6HdrDesc] at hbd; omega
  have hdiv : (8 * q + k) / 8 = q := by omega
  have hmem2 : ∀ x ∈ fullHdrDataPtrQs, x ≠ 2 := by decide
  have hnd : fullHdrDataPtrQs.Nodup := by decide
  have hfold_miss : ∀ (qs : List Nat) (bs : List UInt8),
      (∀ x ∈ qs, q ≠ 288 + x) →
      (qs.foldl (fun acc x => writeU64Slot acc (8 * (288 + x)) (ρ.base 2)) bs)[8 * q + k]? =
        bs[8 * q + k]? := by
    intro qs; induction qs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro bs hqs; simp only [List.foldl_cons]
      have hne_x : (8 * q + k) / 8 ≠ 288 + x := by rw [hdiv]; exact hqs x List.mem_cons_self
      rw [ih _ (fun y hy => hqs y (List.mem_cons_of_mem x hy)), writeU64Slot_miss hne_x]
  have hfold_hit : ∀ (qs : List Nat) (bs : List UInt8),
      qs.Nodup → (q - 288) ∈ qs → 288 ≤ q → 8 * q + k < bs.length →
      (qs.foldl (fun acc x => writeU64Slot acc (8 * (288 + x)) (ρ.base 2)) bs)[8 * q + k]? =
        (Int.toBytes 8 (ρ.base 2).toInt)[k]? := by
    intro qs; induction qs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro bs hqs hmem h288 hlen
      simp only [List.foldl_cons]
      rcases List.nodup_cons.mp hqs with ⟨hx_nmem, hxs_nd⟩
      rcases List.mem_cons.mp hmem with hqx | hq_xs
      · have hx_eq : 288 + x = q := by omega
        subst hx_eq
        rw [hfold_miss xs _ (fun y hy heq => by
            have hxy : x = y := by omega
            subst hxy; exact hx_nmem hy),
          writeU64Slot_hit hk hlen]
      · exact ih _ hxs_nd hq_xs h288 (by rw [writeU64Slot_length]; exact hlen)
  unfold canonWorkInit
  rcases fullM6HdrDesc_slotKind_mem hq with ⟨rfl, _⟩ | ⟨h288, _, hne, hmem_qs, _⟩
  · simp only [↓reduceIte]
    rw [hfold_miss fullHdrDataPtrQs _ (fun x hx h => absurd (by omega : x = 2) (hmem2 x hx)),
      writeU64Slot_hit hk hq_lt]
  · simp only [hne, ↓reduceIte]
    exact hfold_hit fullHdrDataPtrQs _ hnd hmem_qs h288
      (by rw [writeU64Slot_length]; exact hq_lt)

private theorem fullM6HdrDesc_slotKind_of_dataQs {q : Nat} (hq : q ∈ fullHdrDataPtrQs) :
    fullM6HdrDesc.slotKind (288 + q) = .ptr 2 false := by
  have hq_bd : q < 144 := by
    have : ∀ x ∈ fullHdrDataPtrQs, x < 144 := by decide
    exact this q hq
  unfold fullM6HdrDesc StructDesc.slotKind
  have h8 : 8 * (288 + q) + 8 ≤ 3456 := by omega
  simp only [h8, ↓reduceIte]
  have hfind : ∀ (qs : List Nat) (t : Trie CellKind) (k : Nat),
      (qs.foldl (fun acc x => acc.insert (288 + x) (.ptr 2 false)) t).find? k =
        if qs.any (fun x => 288 + x == k) then some (.ptr 2 false) else t.find? k := by
    intro qs; induction qs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro t k; simp only [List.foldl_cons, List.any_cons]; rw [ih]
      by_cases h1 : xs.any (fun x' => 288 + x' == k) = true
      · simp [h1]
      · simp only [Bool.not_eq_true] at h1
        simp only [h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hq' : 288 + x = k
        · subst hq'; simp [Trie.find?_insert_self]
        · simp only [beq_false_of_ne hq', Bool.false_eq_true, ↓reduceIte]
          exact Trie.find?_insert_ne t (.ptr 2 false) (Ne.symm hq')
  have hany : fullHdrDataPtrQs.any (fun x => 288 + x == 288 + q) = true :=
    List.any_eq_true.mpr ⟨q, hq, by simp⟩
  unfold fullM6HdrPtrCells
  rw [hfind, hany]
  rfl

theorem kissat_isScalarByte_iff {off : Nat} (h3456 : off < 3456) :
    kissatRelocCfg.isScalarByte 1 off = true ↔ isKissatScalarOff off = true := by
  unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot isKissatScalarOff
  have hsd : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
  rw [hsd]; dsimp only
  have hlt : off < fullM6HdrDesc.size := by dsimp [fullM6HdrDesc]; exact h3456
  simp only [hlt, ↓reduceIte]
  have heq_slots : kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs := by decide
  by_cases hsc : fullM6HdrDesc.slotKind (off / 8) = .scal
  · have hno : ¬(2304 ≤ off ∧ (off - 2304) / 8 ∈ (2 :: fullHdrDataPtrQs)) := by
      rintro ⟨h2304, hmem⟩
      rcases List.mem_cons.mp hmem with h2 | hrest
      · have h290 : off / 8 = 290 := by omega
        have hsk : fullM6HdrDesc.slotKind 290 = .ptrSlack 0 8 := rfl
        rw [← h290, hsc] at hsk; cases hsk
      · have heq := fullM6HdrDesc_slotKind_of_dataQs hrest
        rw [show 288 + (off - 2304) / 8 = off / 8 by omega, hsc] at heq; cases heq
    by_cases h2304 : 2304 ≤ off
    · simp only [h2304, h3456, Bool.and_self, heq_slots]
      have hni : (off - 2304) / 8 ∉ (2 :: fullHdrDataPtrQs) := fun hm => hno ⟨h2304, hm⟩
      simp [hsc, hni]
    · simp [hsc, h2304]
  · rcases fullM6HdrDesc_slotKind_mem hsc with ⟨hq, hsk⟩ | ⟨hlo, _, _, hmem_qs, hsk⟩
    · have h2304 : 2304 ≤ off := by omega
      have hsub : (off - 2304) / 8 = 2 := by omega
      simp [hsk, h2304, h3456, heq_slots, hsub]
    · have h2304 : 2304 ≤ off := by omega
      have hsub : (off - 2304) / 8 = off / 8 - 288 := by omega
      simp [hsk, h2304, h3456, heq_slots, hsub, hmem_qs]

private theorem canonWorkInit_dom {inPtr workPtr : BitVec 64} {cnfBytes w : List UInt8}
    (hw3 : 3456 ≤ w.length) (p : BitVec 64) :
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
    · refine ⟨2, by decide, ⟨i - 3456, by change i - 3456 < w.length - 3456; omega, ?_⟩⟩
      change _ = (workPtr + 3456#64) + BitVec.ofNat 64 (i - 3456)
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (i - 3456) = i by omega]
  · have hsome : ((cnfBytes.At inPtr)[p]?).isSome = true := by
      cases hst : (cnfBytes.At inPtr)[p]?
      · exact absurd hst h1
      · rfl
    have hc : p ∈ cnfBytes.At inPtr := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr hsome
    rw [mem_At_iff] at hc; rcases hc with ⟨i, hi, rfl⟩
    exact ⟨0, by decide, ⟨i, hi, rfl⟩⟩

private theorem region_lt3_cases {r : RegionId} (hr : r < kissatRelocCfg.numRegions) :
    r = 0 ∨ r = 1 ∨ r = 2 := by
  rw [kissatRelocCfg_numRegions] at hr
  match r with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr rfl)
  | n + 3 => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n))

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
  have hfc : cnfBytes.length ≤ 2 ^ 64 := by have := hb.inHeadroom; omega
  have hfw : (canonWorkInit ρ w).length ≤ 2 ^ 64 := by
    rw [canonWorkInit_length]; have := hb.workHeadroom; omega
  rw [Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union]
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · have hnot : ρ.base 0 + BitVec.ofNat 64 off ∉ (canonWorkInit ρ w).At workPtr := by
      intro hm_w; rw [mem_At_iff, canonWorkInit_length] at hm_w
      rcases hm_w with ⟨j, hj, hje⟩
      have h1in : inRegion ρ 0 (ρ.base 0 + BitVec.ofNat 64 off) := ⟨off, hoff, rfl⟩
      by_cases hj3 : j < 3456
      · refine hV.disjoint 0 (by decide) 1 (by decide) (by decide) _ h1in ⟨j, hj3, ?_⟩
        change inPtr + BitVec.ofNat 64 off = workPtr + BitVec.ofNat 64 j
        exact hje
      · refine hV.disjoint 0 (by decide) 2 (by decide) (by decide) _ h1in
          ⟨j - 3456, by change j - 3456 < w.length - 3456; omega, ?_⟩
        change inPtr + BitVec.ofNat 64 off =
          (workPtr + 3456#64) + BitVec.ofNat 64 (j - 3456)
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (j - 3456) = j by omega]
        exact hje
    rw [Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or,
      ← Std.ExtHashMap.get?_eq_getElem?]
    exact get?_At_idx cnfBytes inPtr off (by change off < cnfBytes.length at hoff; omega) hfc
  · have hs1 : ρ.size 1 = 3456 := rfl
    have ho_lt : off < (canonWorkInit ρ w).length := by
      rw [canonWorkInit_length]; rw [hs1] at hoff; omega
    have hm_w : ((canonWorkInit ρ w).At workPtr)[workPtr + BitVec.ofNat 64 off]? =
        (canonWorkInit ρ w)[off]? := by
      rw [← Std.ExtHashMap.get?_eq_getElem?]
      exact get?_At_idx _ workPtr off (by omega) hfw
    have hwa : ρ.base 1 + BitVec.ofNat 64 off = workPtr + BitVec.ofNat 64 off := rfl
    rw [hwa, hm_w, List.getElem?_eq_getElem ho_lt]
    cases (cnfBytes.At inPtr)[workPtr + BitVec.ofNat 64 off]? <;> rfl
  · have hs2 : ρ.size 2 = w.length - 3456 := rfl
    have ho_lt : 3456 + off < (canonWorkInit ρ w).length := by
      rw [canonWorkInit_length]; rw [hs2] at hoff; omega
    have hwa : ρ.base 2 + BitVec.ofNat 64 off = workPtr + BitVec.ofNat 64 (3456 + off) := by
      change (workPtr + 3456#64) + BitVec.ofNat 64 off = _
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc]
    have hm_w : ((canonWorkInit ρ w).At workPtr)[workPtr + BitVec.ofNat 64 (3456 + off)]? =
        (canonWorkInit ρ w)[3456 + off]? := by
      rw [← Std.ExtHashMap.get?_eq_getElem?]
      exact get?_At_idx _ workPtr (3456 + off) (by omega) hfw
    rw [hwa, hm_w, List.getElem?_eq_getElem ho_lt]
    cases (cnfBytes.At inPtr)[workPtr + BitVec.ofNat 64 (3456 + off)]? <;> rfl

private theorem canonWorkInit_load_slot {inPtr workPtr : BitVec 64} {cnfBytes w : List UInt8}
    (hb : DetBuffersFit inPtr workPtr cnfBytes.length w.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr w.length) (hw3 : 3456 ≤ w.length)
    {q : Nat} (hq : fullM6HdrDesc.slotKind q ≠ .scal) :
    let ρ := placementOfBuffers inPtr workPtr cnfBytes.length w.length
    let m := (cnfBytes.At inPtr).union ((canonWorkInit ρ w).At workPtr)
    loadVal m i64 (ρ.base 1 + BitVec.ofNat 64 (8 * q)) =
      some (if q = 290 then ρ.base 0 else ρ.base 2) := by
  intro ρ m
  have hbd := StructDesc.slotKind_ne_scal_bounds hq
  have hsz_bd : fullM6HdrDesc.size = 3456 := rfl
  have hq3456 : 8 * q + 8 ≤ 3456 := hsz_bd ▸ hbd
  have hs1 : ρ.size 1 = 3456 := rfl
  have hbs : Mem.loadBytes m (ρ.base 1 + BitVec.ofNat 64 (8 * q)) 8 =
      some (Int.toBytes 8 (if q = 290 then ρ.base 0 else ρ.base 2).toInt) := by
    rw [loadBytes_eq_some_iff]
    refine ⟨Int.toBytes_length _ _, fun k hk => ?_⟩
    rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
      canonWorkInit_get? hb hdj hw3 (by decide) (by rw [hs1]; omega)]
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
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · have hs1 : ρ₁.size 0 = cnfBytes.length := rfl
    have hs2 : ρ₂.size 0 = cnfBytes.length := rfl
    have hoff₂ : off < ρ₂.size 0 := hs2.symm ▸ (hs1 ▸ hoff)
    rw [canonWorkInit_get? hbuf₁ hdj₁ hw3456 hr hoff,
      canonWorkInit_get? hbuf₂ hdj₂ hw2_3456 hr hoff₂]
    simp only [↓reduceIte]
  · have hs1 : ρ₁.size 1 = 3456 := rfl
    have hs2 : ρ₂.size 1 = 3456 := rfl
    have hoff₂ : off < ρ₂.size 1 := hs2.symm ▸ (hs1 ▸ hoff)
    rw [canonWorkInit_get? hbuf₁ hdj₁ hw3456 hr hoff,
      canonWorkInit_get? hbuf₂ hdj₂ hw2_3456 hr hoff₂]
    rw [hs1] at hoff
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [canonWorkInit_length]; omega),
      List.getElem?_eq_getElem (by rw [canonWorkInit_length]; omega)]
    simp only [Option.isSome_some]
  · have hoff₂ : off < ρ₂.size 2 := by
      change off < w₂.length - 3456; have : ρ₁.size 2 = w₁.length - 3456 := rfl; omega
    rw [canonWorkInit_get? hbuf₁ hdj₁ hw3456 hr hoff,
      canonWorkInit_get? hbuf₂ hdj₂ hw2_3456 hr hoff₂]
    have hs2 : ρ₁.size 2 = w₁.length - 3456 := rfl; rw [hs2] at hoff
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [canonWorkInit_length]; omega),
      List.getElem?_eq_getElem (by rw [canonWorkInit_length]; omega)]
    simp only [Option.isSome_some]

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
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · have hs1 : ρ₁.size 0 = cnfBytes.length := rfl
    have hs2 : ρ₂.size 0 = cnfBytes.length := rfl
    have hoff₂ : off < ρ₂.size 0 := hs2.symm ▸ (hs1 ▸ hoff)
    rw [canonWorkInit_get? hbuf₁ hdj₁ hw3456 hr hoff,
      canonWorkInit_get? hbuf₂ hdj₂ hw2_3456 hr hoff₂]
    simp only [↓reduceIte]
  · have hs1 : ρ₁.size 1 = 3456 := rfl
    have hs2 : ρ₂.size 1 = 3456 := rfl
    have hoff₂ : off < ρ₂.size 1 := hs2.symm ▸ (hs1 ▸ hoff)
    rw [canonWorkInit_get? hbuf₁ hdj₁ hw3456 hr hoff,
      canonWorkInit_get? hbuf₂ hdj₂ hw2_3456 hr hoff₂]
    rw [hs1] at hoff
    have hsc' := (kissat_isScalarByte_iff hoff).mp hsc
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [canonWorkInit_scalar ρ₁ w₁ hsc', canonWorkInit_scalar ρ₂ w₂ hsc']
    exact hw_scal.2 off (by omega) hsc'
  · have hoff₂ : off < ρ₂.size 2 := by
      change off < w₂.length - 3456; have : ρ₁.size 2 = w₁.length - 3456 := rfl; omega
    rw [canonWorkInit_get? hbuf₁ hdj₁ hw3456 hr hoff,
      canonWorkInit_get? hbuf₂ hdj₂ hw2_3456 hr hoff₂]
    have hs2 : ρ₁.size 2 = w₁.length - 3456 := rfl; rw [hs2] at hoff
    have hnot : (2304 ≤ 3456 + off && 3456 + off < 3456) = false := by
      rw [Bool.and_eq_false_iff]; right; exact decide_eq_false (by omega)
    have hsc' : isKissatScalarOff (3456 + off) = true := by simp [isKissatScalarOff, hnot]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [canonWorkInit_scalar ρ₁ w₁ hsc', canonWorkInit_scalar ρ₂ w₂ hsc']
    have := hw_len
    exact hw_scal.2 (3456 + off) (by omega) hsc'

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
  have hw2_3456 : 3456 ≤ w₂.length := hw_len ▸ hw3456
  have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
  have hr1_eq : r = 1 := by
    rcases region_lt3_cases hr with rfl | rfl | rfl
    · cases hsd
    · rfl
    · cases hsd
  subst hr1_eq
  rw [hsd1, Option.some.injEq] at hsd; subst hsd
  rw [canonWorkInit_load_slot hbuf₁ hdj₁ hw3456 hq, Option.some.injEq] at hl1
  rw [canonWorkInit_load_slot hbuf₂ hdj₂ hw2_3456 hq, Option.some.injEq] at hl2
  rcases fullM6HdrDesc_slotKind_mem hq with ⟨hq290, hsk⟩ | ⟨_, _, hne, _, hsk⟩
  · subst hq290; rw [hsk]
    simp only [↓reduceIte] at hl1 hl2; subst hl1; subst hl2
    have h0lt : 0 < kissatRelocCfg.numRegions := by decide
    have h8le : 8 ≤ relocSlack := by unfold relocSlack; omega
    exact ⟨h0lt, h8le, 0, Nat.le_refl 0, Nat.zero_le _,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
  · rw [hsk]; simp only [hne, ↓reduceIte] at hl1 hl2; subst hl1; subst hl2
    exact ⟨by decide, by rw [Placement.delta, BitVec.add_comm, BitVec.sub_add_cancel]⟩

private theorem canonWorkInit_fieldRanges (ρ : Placement) (m : Mem 64) :
    ∀ r < kissatRelocCfg.numRegions, ∀ sd, kissatRelocCfg.struct? r = some sd →
      FieldRangeOk ρ r sd m := by
  intro r hr sd hsd fr hfr
  have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
  rcases region_lt3_cases hr with rfl | rfl | rfl
  · cases hsd
  · rw [hsd1, Option.some.injEq] at hsd; subst hsd; cases hfr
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
  { dom₁ := canonWorkInit_dom hw3456
    dom₂ := canonWorkInit_dom (hw_len ▸ hw3456)
    mappedEq := canonWorkInit_mappedEq hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456
    scalarBytes := canonWorkInit_scalarBytes hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456 hw_scal
    ptrSlots := canonWorkInit_ptrSlots hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456
    fieldRanges₁ := canonWorkInit_fieldRanges _ _
    fieldRanges₂ := canonWorkInit_fieldRanges _ _ }

/-! ## 3. Post-Memory Read-Back (`readU64LE`, `extractSolverModel`, `kissatScalarBytesEq`) -/

private theorem lor_shiftLeft_eq_add {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : k ≤ i
  · have hlt_i : a < 2 ^ i :=
      Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hik)
    have ha0 : a / 2 ^ i = 0 := Nat.div_eq_of_lt hlt_i
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, show k + (i - k) = i by omega]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, Nat.mul_comm b (2 ^ k), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hge : decide (i ≥ k) = true := decide_eq_true hik
    simp only [hge, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow, ha0, hdiv]
    rfl
  · have hi_lt : i < k := by omega
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, show i + (k - i) = k by omega]
    have hk_div : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [hpow, Nat.mul_comm (2 ^ i) (2 ^ (k - i)), ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    have hk_even : b * 2 ^ (k - i) % 2 = 0 := by
      have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        conv => lhs; rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ']
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_mod_right]
    have hnge : decide (i ≥ k) = false := decide_eq_false (by omega)
    simp only [hnge, Bool.false_and, Bool.or_false, Nat.testBit, Nat.shiftRight_eq_div_pow, hk_div]
    rw [Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
      Nat.add_mod, hk_even, Nat.add_zero, Nat.mod_mod]

private theorem step_lor_lt {x k : Nat} (hx : x < 2 ^ k) (b : UInt8) :
    x + b.toNat * 2 ^ k < 2 ^ (k + 8) := by
  have h1 : (b.toNat + 1) * 2 ^ k ≤ 256 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) b.toNat_lt
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : 256 * 2 ^ k = 2 ^ (k + 8) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, Nat.add_comm]
  omega

private theorem lor8_step {x k : Nat} (hx : x < 2 ^ k) (b : UInt8) :
    x ||| (b.toNat <<< k) < 2 ^ (k + 8) := by
  rw [lor_shiftLeft_eq_add hx]; exact step_lor_lt hx b

private theorem ofBytes8_eq_le (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (BitVec.ofInt 64 (Int.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7])).toNat =
      b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24) |||
        (b4.toNat <<< 32) ||| (b5.toNat <<< 40) ||| (b6.toNat <<< 48) ||| (b7.toNat <<< 56) := by
  have hb0 : b0.toNat < 2 ^ 8 := b0.toNat_lt
  have h1 := lor_shiftLeft_eq_add (k := 8) hb0 (b := b1.toNat)
  have hb1 : b0.toNat ||| (b1.toNat <<< 8) < 2 ^ 16 := lor8_step hb0 b1
  have h2 := lor_shiftLeft_eq_add (k := 16) hb1 (b := b2.toNat)
  have hb2 := lor8_step hb1 b2
  have h3 := lor_shiftLeft_eq_add (k := 24) hb2 (b := b3.toNat)
  have hb3 := lor8_step hb2 b3
  have h4 := lor_shiftLeft_eq_add (k := 32) hb3 (b := b4.toNat)
  have hb4 := lor8_step hb3 b4
  have h5 := lor_shiftLeft_eq_add (k := 40) hb4 (b := b5.toNat)
  have hb5 := lor8_step hb4 b5
  have h6 := lor_shiftLeft_eq_add (k := 48) hb5 (b := b6.toNat)
  have hb6 := lor8_step hb5 b6
  have h7 := lor_shiftLeft_eq_add (k := 56) hb6 (b := b7.toNat)
  have hb7 := lor8_step hb6 b7
  rw [h7, h6, h5, h4, h3, h2, h1] at hb7 ⊢
  have hval : Int.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7] =
      ((b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
        b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 : Nat) :
        Int) := by
    simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil]
    omega
  rw [hval, BitVec.toNat_ofInt]
  have hn : (0 : Int) ≤ (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 : Nat) :=
    Int.natCast_nonneg _
  rw [Int.emod_eq_of_lt hn (by exact_mod_cast hb7), Int.toNat_natCast]

theorem readU64LE_eq_loadVal {bs : List UInt8} {off : Nat} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) (hoff : off + 8 ≤ bs.length) :
    ∃ v : BitVec 64,
      loadVal m i64 (p + BitVec.ofNat 64 off) = some v ∧ readU64LE bs off = v := by
  let ext := [bs[off]'(by omega), bs[off + 1]'(by omega), bs[off + 2]'(by omega),
    bs[off + 3]'(by omega), bs[off + 4]'(by omega), bs[off + 5]'(by omega),
    bs[off + 6]'(by omega), bs[off + 7]'(by omega)]
  have hbs : Mem.loadBytes m (p + BitVec.ofNat 64 off) 8 = some ext := by
    rw [loadBytes_eq_some_iff]
    refine ⟨rfl, fun k hk => ?_⟩
    rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
      LeanQbe.T.DetGrind.bytesAt_get?_of_sep hlen hm (by omega)]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨BitVec.ofInt 64 (Int.ofBytes ext), loadVal_i64_of_loadBytes hbs, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [ofBytes8_eq_le]
  unfold readU64LE
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · simp only [List.getElem?_eq_getElem (by omega : off + 0 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 1 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 2 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 3 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 4 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 5 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 6 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 7 < bs.length)]
    rfl
  · let u : Nat → UInt8 := fun k => bs[off + k]?.getD 0
    have h0 : (u 0).toNat < 2 ^ 8 := (u 0).toNat_lt
    exact lor8_step (lor8_step (lor8_step (lor8_step (lor8_step (lor8_step
      (lor8_step h0 (u 1)) (u 2)) (u 3)) (u 4)) (u 5)) (u 6)) (u 7)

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
  have hfit : workLen ≤ 2 ^ 64 := by have := hbuf₁.workHeadroom; omega
  refine ⟨hl1.trans hl2.symm, fun off hoff hsc => ?_⟩
  have h1_eq : m₁.get? (workPtr₁ + BitVec.ofNat 64 off) = wOut₁[off]? := by
    rw [LeanQbe.T.DetGrind.bytesAt_get?_of_sep (hl1 ▸ hfit) hw1 hoff, List.getElem?_eq_getElem hoff]
  have h2_eq : m₂.get? (workPtr₂ + BitVec.ofNat 64 off) = wOut₂[off]? := by
    rw [LeanQbe.T.DetGrind.bytesAt_get?_of_sep (hl2 ▸ hfit) hw2 (by omega),
      List.getElem?_eq_getElem (by omega)]
  rw [← h1_eq, ← h2_eq]
  by_cases h3 : off < 3456
  · have hsc' := (kissat_isScalarByte_iff h3).mpr hsc
    exact hm.scalarBytes 1 (by decide) off (by change off < 3456; exact h3) hsc'
  · have hsub : off - 3456 < (placementOfBuffers inPtr₁ workPtr₁ inLen workLen).size 2 := by
      change off - 3456 < workLen - 3456; omega
    have hsc2 : kissatRelocCfg.isScalarByte 2 (off - 3456) = true := rfl
    have ha1 : (placementOfBuffers inPtr₁ workPtr₁ inLen workLen).base 2 +
        BitVec.ofNat 64 (off - 3456) = workPtr₁ + BitVec.ofNat 64 off := by
      change (workPtr₁ + 3456#64) + BitVec.ofNat 64 (off - 3456) = _
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (off - 3456) = off by omega]
    have ha2 : (placementOfBuffers inPtr₂ workPtr₂ inLen workLen).base 2 +
        BitVec.ofNat 64 (off - 3456) = workPtr₂ + BitVec.ofNat 64 off := by
      change (workPtr₂ + 3456#64) + BitVec.ofNat 64 (off - 3456) = _
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (off - 3456) = off by omega]
    rw [← ha1, ← ha2]
    exact hm.scalarBytes 2 (by decide) (off - 3456) hsub hsc2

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
  apply List.ext_getElem?
  intro off
  by_cases hoff : off < 2304
  · rw [List.getElem?_take, List.getElem?_take]
    simp only [hoff, ↓reduceIte]
    have hnot : ¬(2304 ≤ off ∧ off < 3456) := by omega
    have hsc_i : isKissatScalarOff off = true := by simp [isKissatScalarOff, hnot]
    exact hsc.2 off (by omega) hsc_i
  · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
      List.getElem?_eq_none (by simp [List.length_take]; omega)]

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
  have hfit1 : wOut₁.length ≤ 2 ^ 64 := by have := hbuf₁.workHeadroom; omega
  have hfit2 : wOut₂.length ≤ 2 ^ 64 := by have := hbuf₂.workHeadroom; omega
  have hscal := kissatScalarBytesEq_of_memRel hbuf₁ hbuf₂ hw3456 hl1 hl2 hm hw1 hw2
  have hmv : readU64LE wOut₁ 2304 = readU64LE wOut₂ 2304 := by
    apply readU64LE_congr; intro k hk
    have hsc_k : isKissatScalarOff (2304 + k) = true := by
      unfold isKissatScalarOff
      have h1 : 2304 ≤ 2304 + k ∧ 2304 + k < 3456 := by omega
      have hsub : (2304 + k - 2304) / 8 = 0 := by omega
      simp only [h1.1, h1.2, Bool.and_self, hsub]
      decide
    exact hscal.2 (2304 + k) (by omega) hsc_k
  obtain ⟨vp1, hlv1, hv1_eq⟩ := readU64LE_eq_loadVal hfit1 hw1 (by omega : 2368 + 8 ≤ wOut₁.length)
  obtain ⟨vp2, hlv2, hv2_eq⟩ := readU64LE_eq_loadVal hfit2 hw2 (by omega : 2368 + 8 ≤ wOut₂.length)
  have hq296 : fullM6HdrDesc.slotKind 296 ≠ .scal := by decide
  have hvrel := hm.ptrSlots 1 (by decide) fullM6HdrDesc rfl 296 hq296 vp1 vp2 hlv1 hlv2
  have hsk296 : fullM6HdrDesc.slotKind 296 = .ptr 2 false := by decide
  rw [hsk296] at hvrel
  have hvp_shift : vp2 - workPtr₂ = vp1 - workPtr₁ := by
    rcases hvrel with ⟨_, hv2⟩
    dsimp only [Placement.delta, placementOfBuffers] at hv2
    rw [hv2]; bv_omega
  unfold extractSolverModel
  dsimp only
  rw [hmv, hv1_eq, hv2_eq, hvp_shift]
  have hlen_ext : (wOut₁.extract (vp1 - workPtr₁).toNat
        ((vp1 - workPtr₁).toNat + 2 * (readU64LE wOut₂ 2304).toNat)).length =
      (wOut₂.extract (vp1 - workPtr₁).toNat
        ((vp1 - workPtr₁).toNat + 2 * (readU64LE wOut₂ 2304).toNat)).length := by
    simp [List.extract, List.length_take, List.length_drop, hl1, hl2]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < (wOut₁.extract (vp1 - workPtr₁).toNat
      ((vp1 - workPtr₁).toNat + 2 * (readU64LE wOut₂ 2304).toNat)).length
  · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlen_ext ▸ hk)]
    simp only [List.extract, List.getElem_take, List.getElem_drop]
    have hoff_lt : (vp1 - workPtr₁).toNat + k < wOut₁.length := by
      simp only [List.extract, List.length_take, List.length_drop] at hk; omega
    have hge : 3456 ≤ (vp1 - workPtr₁).toNat + k := by rw [← hv1_eq]; omega
    have hsc_off : isKissatScalarOff ((vp1 - workPtr₁).toNat + k) = true := by
      simp only [isKissatScalarOff]
      split
      · simp_all only [Bool.and_eq_true, decide_eq_true_eq]; omega
      · rfl
    have heq := hscal.2 _ hoff_lt hsc_off
    rw [List.getElem?_eq_getElem hoff_lt, List.getElem?_eq_getElem (by omega)] at heq
    exact heq
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Canonical mask projecting a work buffer onto its scalar-byte equivalence class (`0` on pointer
slots in `[2304, 3456)`). -/
def maskKissatScalars (w : List UInt8) : List UInt8 :=
  w.mapIdx fun off b => if isKissatScalarOff off then b else 0

theorem maskKissatScalars_length (w : List UInt8) :
    (maskKissatScalars w).length = w.length := by
  simp [maskKissatScalars, List.length_mapIdx]

theorem kissatScalarBytesEq_iff_mask {w1 w2 : List UInt8} :
    kissatScalarBytesEq w1 w2 ↔ maskKissatScalars w1 = maskKissatScalars w2 := by
  constructor
  · rintro ⟨hlen, hsc⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < w1.length
    · rw [List.getElem?_eq_getElem (by rw [maskKissatScalars_length]; exact hi),
        List.getElem?_eq_getElem (by rw [maskKissatScalars_length]; omega)]
      simp only [maskKissatScalars, List.getElem_mapIdx]
      cases hc : isKissatScalarOff i
      · simp
      · simp only [↓reduceIte]
        have heq := hsc i hi hc
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at heq
        exact heq
    · rw [List.getElem?_eq_none (by rw [maskKissatScalars_length]; omega),
        List.getElem?_eq_none (by rw [maskKissatScalars_length]; omega)]
  · intro heq
    have hlen : w1.length = w2.length := by
      have := congrArg List.length heq
      rwa [maskKissatScalars_length, maskKissatScalars_length] at this
    refine ⟨hlen, fun off hoff hsc => ?_⟩
    have hget := congrArg (fun xs : List UInt8 => xs[off]?) heq
    rw [List.getElem?_eq_getElem (by rw [maskKissatScalars_length]; exact hoff),
      List.getElem?_eq_getElem (by rw [maskKissatScalars_length]; omega)] at hget
    simp only [maskKissatScalars, List.getElem_mapIdx, hsc, ↓reduceIte, Option.some.injEq] at hget
    rw [List.getElem?_eq_getElem hoff, List.getElem?_eq_getElem (by omega), hget]

theorem kissatScalarBytesEq_mask_self (w : List UInt8) :
    kissatScalarBytesEq w (maskKissatScalars w) := by
  rw [kissatScalarBytesEq_iff_mask]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · rw [List.getElem?_eq_getElem (by rw [maskKissatScalars_length]; exact hi),
      List.getElem?_eq_getElem
        (by rw [maskKissatScalars_length, maskKissatScalars_length]; exact hi)]
    simp only [maskKissatScalars, List.getElem_mapIdx]
    cases isKissatScalarOff i <;> simp
  · rw [List.getElem?_eq_none (by rw [maskKissatScalars_length]; omega),
      List.getElem?_eq_none (by rw [maskKissatScalars_length, maskKissatScalars_length]; omega)]

end

end LeanQbe.T.Examples.Kissat.DetReloc
