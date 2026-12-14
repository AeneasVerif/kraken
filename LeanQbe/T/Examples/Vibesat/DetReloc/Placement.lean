/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.BoundaryKit
public import LeanQbe.T.Examples.Vibesat.DetReloc.Check
public import LeanQbe.T.Examples.Vibesat.DetReloc.SolverSpec
public import LeanQbe.T.Examples.Kissat.DetReloc.PlacementHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Det.Frame
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# Vibesat 5-Region Placement Construction & Read-Back (`Vibesat.DetReloc.Placement`)

Constructs valid 5-region `Placement`s (`vibesatPlacementOfBuffers carve`) from
`(inPtr, workPtr, inLen, wlen)` satisfying `DetBuffersOk`:
- `carve = true` (`vibesatWasmCarveCond`): exact gapless partition of `[workPtr, workPtr + wlen)`
  into `R_HDR` (`3456`), `R_DATA` (`off_wasm - 3456`), `R_WASM` (`off_vm - off_wasm`), `R_VMCTX`
  (`wlen - off_vm`).
- `carve = false`: `R_HDR` (`3456`), `R_DATA` (`wlen - 3456`), plus 3-way pigeonhole disjoint
  unmapped `R_WASM` (`0` B) and `R_VMCTX` (`24` B) at `k * 2^57` (`k ∈ {1, 2, 3}`).
- Read-back lemmas: `vibesatScalarBytesEq_of_memRel`, `vibesat_extractSolverModel_eq_of_memRel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.DetReloc

@[expose] public section

/-! ## 1. Pure Scalar Wasm Carve Condition (`vibesatWasmCarveCond`) -/

/-- Wasm linear-memory size (`mem_bytes`) chosen by `vibesat_solve_bytes` for aligned `wlen`:
`(wlen / 4) & ~65535`, clamped to `[524288, 16777216]`. -/
def vibesatWasmBytes (wlen : Nat) : Nat :=
  min 16777216 (max 524288 (((wlen / 4) / 65536) * 65536))

/-- Offset of `wasm_mem` inside `[workPtr, workPtr + wlen)` when carving succeeds. -/
def vibesatWasmMemOff (wlen : Nat) : Nat :=
  ((vibesatVmBaseOff wlen - vibesatWasmBytes wlen) / 16) * 16

/-- Exact 100%-scalar predicate matching the Wasm carving check in `vibesat_solve_bytes` when
`workPtr % 64 = 0` (`pad = 0`, `avail = wlen`). -/
def vibesatWasmCarveCond (cnfBytes : List UInt8) (wlen : Nat) : Prop :=
  1048576 ≤ wlen ∧
  68992 + vibesatWasmBytes wlen < vibesatVmBaseOff wlen ∧
  68992 ≤ vibesatWasmMemOff wlen ∧
  vibesatWasmMemOff wlen + vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen ∧
  ∃ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) ∧
    Kissat.Spec.Internal.fullFixedBytes mv ≤ vibesatWasmMemOff wlen - 2304 ∧
    nc * 40 + 136 ≤ (vibesatWasmMemOff wlen - 2304) - Kissat.Spec.Internal.fullFixedBytes mv

theorem vibesatWasmBytes_bounds (wlen : Nat) :
    524288 ≤ vibesatWasmBytes wlen ∧ vibesatWasmBytes wlen ≤ 16777216 := by
  unfold vibesatWasmBytes; omega

theorem vibesatVmBaseOff_bounds {wlen : Nat} (h : 1048576 ≤ wlen) :
    3456 ≤ vibesatVmBaseOff wlen ∧
    wlen - 63 ≤ vibesatVmBaseOff wlen ∧
    vibesatVmBaseOff wlen + 32 ≤ wlen ∧
    vibesatVmBaseOff wlen % 32 = 0 := by
  unfold vibesatVmBaseOff
  refine ⟨by omega, by omega, by omega, Nat.mul_mod_left _ 32⟩

theorem vibesatWasmMemOff_mod16 (wlen : Nat) :
    vibesatWasmMemOff wlen % 16 = 0 := by
  unfold vibesatWasmMemOff; exact Nat.mul_mod_left _ 16

/-! ## 2. 3-Way Pigeonhole Non-Carve Dummy Base & `vibesatPlacementOfBuffers` -/

/-- Decidable check that interval `[a, a + 64)` is disjoint from `[p, p + len)`. -/
def slotDisjoint (a : Nat) (p : BitVec 64) (len : Nat) : Bool :=
  len == 0 || a + 64 ≤ p.toNat || p.toNat + len ≤ a

/-- Explicit 3-way pigeonhole dummy base (`1 * 2^57`, `2 * 2^57`, or `3 * 2^57`) disjoint from both
`[inPtr, +inLen)` and `[workPtr, +wlen)` whenever `inLen + wlen < 2^56`. -/
def noncarveDummyBase (inPtr workPtr : BitVec 64) (inLen wlen : Nat) : BitVec 64 :=
  let b1 := 1 * 2 ^ 57
  let b2 := 2 * 2 ^ 57
  let b3 := 3 * 2 ^ 57
  if slotDisjoint b1 inPtr inLen && slotDisjoint b1 workPtr wlen then BitVec.ofNat 64 b1
  else if slotDisjoint b2 inPtr inLen && slotDisjoint b2 workPtr wlen then BitVec.ofNat 64 b2
  else BitVec.ofNat 64 b3

private theorem interval_hits_at_most_one (p : BitVec 64) {len : Nat} (hlen : len < 2 ^ 56) :
    ¬(slotDisjoint (1 * 2 ^ 57) p len = false ∧ slotDisjoint (2 * 2 ^ 57) p len = false) ∧
    ¬(slotDisjoint (1 * 2 ^ 57) p len = false ∧ slotDisjoint (3 * 2 ^ 57) p len = false) ∧
    ¬(slotDisjoint (2 * 2 ^ 57) p len = false ∧ slotDisjoint (3 * 2 ^ 57) p len = false) := by
  simp only [slotDisjoint, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
  omega

private theorem noncarveDummyBase_spec {inPtr workPtr : BitVec 64} {inLen wlen : Nat}
    (h56 : inLen + wlen < 2 ^ 56) :
    let d := noncarveDummyBase inPtr workPtr inLen wlen
    (d.toNat = 1 * 2 ^ 57 ∨ d.toNat = 2 * 2 ^ 57 ∨ d.toNat = 3 * 2 ^ 57) ∧
    slotDisjoint d.toNat inPtr inLen = true ∧
    slotDisjoint d.toNat workPtr wlen = true := by
  have h1 : (1 * 2 ^ 57 : Nat) < 2 ^ 64 := by decide
  have h2 : (2 * 2 ^ 57 : Nat) < 2 ^ 64 := by decide
  have h3 : (3 * 2 ^ 57 : Nat) < 2 ^ 64 := by decide
  have ha1 := interval_hits_at_most_one inPtr (by omega : inLen < 2 ^ 56)
  have ha2 := interval_hits_at_most_one workPtr (by omega : wlen < 2 ^ 56)
  dsimp only [noncarveDummyBase]
  by_cases hc1 : (slotDisjoint (1 * 2 ^ 57) inPtr inLen &&
      slotDisjoint (1 * 2 ^ 57) workPtr wlen) = true
  · simp only [hc1, ↓reduceIte]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
    rw [Bool.and_eq_true] at hc1
    exact ⟨.inl rfl, hc1.1, hc1.2⟩
  · by_cases hc2 : (slotDisjoint (2 * 2 ^ 57) inPtr inLen &&
        slotDisjoint (2 * 2 ^ 57) workPtr wlen) = true
    · simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
      rw [Bool.and_eq_true] at hc2
      exact ⟨.inr (.inl rfl), hc2.1, hc2.2⟩
    · simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
      have hc1f : slotDisjoint (1 * 2 ^ 57) inPtr inLen = false ∨
          slotDisjoint (1 * 2 ^ 57) workPtr wlen = false := by
        cases h_a : slotDisjoint (1 * 2 ^ 57) inPtr inLen <;>
        cases h_b : slotDisjoint (1 * 2 ^ 57) workPtr wlen <;> simp_all
      have hc2f : slotDisjoint (2 * 2 ^ 57) inPtr inLen = false ∨
          slotDisjoint (2 * 2 ^ 57) workPtr wlen = false := by
        cases h_a : slotDisjoint (2 * 2 ^ 57) inPtr inLen <;>
        cases h_b : slotDisjoint (2 * 2 ^ 57) workPtr wlen <;> simp_all
      refine ⟨.inr (.inr rfl), ?_, ?_⟩
      · cases h : slotDisjoint (3 * 2 ^ 57) inPtr inLen with
        | true => rfl
        | false =>
          rcases hc1f with h1i | h1w
          · exact False.elim (ha1.2.1 ⟨h1i, h⟩)
          · rcases hc2f with h2i | h2w
            · exact False.elim (ha1.2.2 ⟨h2i, h⟩)
            · exact False.elim (ha2.1 ⟨h1w, h2w⟩)
      · cases h : slotDisjoint (3 * 2 ^ 57) workPtr wlen with
        | true => rfl
        | false =>
          rcases hc1f with h1i | h1w
          · rcases hc2f with h2i | h2w
            · exact False.elim (ha1.1 ⟨h1i, h2i⟩)
            · exact False.elim (ha2.2.2 ⟨h2w, h⟩)
          · exact False.elim (ha2.2.1 ⟨h1w, h⟩)

/-- Canonical 5-region Vibesat `Placement` parameterized by `carve : Bool`. -/
def vibesatPlacementOfBuffers (carve : Bool) (inPtr workPtr : BitVec 64)
    (inLen wlen : Nat) : Placement where
  base
    | 0 => inPtr
    | 1 => workPtr
    | 2 => workPtr + 3456#64
    | 3 => if carve then workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)
           else noncarveDummyBase inPtr workPtr inLen wlen
    | _ => if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)
           else noncarveDummyBase inPtr workPtr inLen wlen + 32#64
  size
    | 0 => inLen
    | 1 => 3456
    | 2 => if carve then vibesatWasmMemOff wlen - 3456 else wlen - 3456
    | 3 => if carve then vibesatVmBaseOff wlen - vibesatWasmMemOff wlen else 0
    | _ => if carve then wlen - vibesatVmBaseOff wlen else 24

/-- Side condition tying `carve = true` to clean partition arithmetic (`3456 ≤ off_wasm ≤ off_vm`
and `1048576 ≤ wlen`). -/
def VibesatCarveShape (carve : Bool) (wlen : Nat) : Prop :=
  3456 ≤ wlen ∧
  (carve = true →
    1048576 ≤ wlen ∧
    3456 ≤ vibesatWasmMemOff wlen ∧
    vibesatWasmMemOff wlen ≤ vibesatVmBaseOff wlen)

end

public section

theorem vibesatCarveShape_of_cond {cnfBytes : List UInt8} {wlen : Nat}
    (hc : vibesatWasmCarveCond cnfBytes wlen) : VibesatCarveShape true wlen := by
  refine ⟨by have := hc.1; omega, fun _ => ⟨hc.1, by have := hc.2.2.1; omega, ?_⟩⟩
  have := hc.2.2.2.1
  have := (vibesatWasmBytes_bounds wlen).1
  omega

theorem vibesatPlacementOfBuffers_sameSize (carve : Bool)
    (inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64) (inLen wlen : Nat) :
    ∀ r < vibesatRelocCfg.numRegions,
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen).size r =
        (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen).size r :=
  Det.BoundaryKit.placement_size_eq_5 vibesatRelocCfg_numRegions rfl rfl rfl rfl rfl

private theorem vibesat_totalRegionSize {carve : Bool} (inPtr workPtr : BitVec 64)
    {inLen wlen : Nat} (hsh : VibesatCarveShape carve wlen) :
    totalRegionSize vibesatRelocCfg (vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen) =
      if carve then inLen + wlen else inLen + wlen + 24 := by
  have hrange : List.range vibesatRelocCfg.numRegions = [0, 1, 2, 3, 4] := rfl
  simp only [totalRegionSize, hrange, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  cases carve
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change inLen + (3456 + ((wlen - 3456) + (0 + (24 + 0)))) = inLen + wlen + 24
    have := hsh.1; omega
  · simp only [↓reduceIte]
    have hs := hsh.2 rfl
    have hvm := vibesatVmBaseOff_bounds hs.1
    change inLen + (3456 + ((vibesatWasmMemOff wlen - 3456) +
      ((vibesatVmBaseOff wlen - vibesatWasmMemOff wlen) + ((wlen - vibesatVmBaseOff wlen) + 0)))) =
      inLen + wlen
    omega

theorem vibesatPlacementOfBuffers_valid {carve : Bool} {inPtr workPtr : BitVec 64}
    {inLen wlen : Nat} (hbuf : DetBuffersFit inPtr workPtr inLen wlen)
    (hdj : DisjointBytes inPtr inLen workPtr wlen) (hsh : VibesatCarveShape carve wlen) :
    ValidPlacement vibesatRelocCfg (vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen) := by
  let ρ := vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen
  have hfit_in := hbuf.inHeadroom
  have hfit_w := hbuf.workHeadroom
  have h56 := hbuf.tot56
  have hw3456 := hsh.1
  have hwp64 := hbuf.workAlign64
  have hbase2_nat : (workPtr + 3456#64).toNat = workPtr.toNat + 3456 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 3456 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hadd : ∀ (b : BitVec 64) (sz o : Nat),
      b.toNat + sz < 2 ^ 64 → o < sz → (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
    intro b sz o hb ho
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hds := noncarveDummyBase_spec (inPtr := inPtr) (workPtr := workPtr) h56
  let d := noncarveDummyBase inPtr workPtr inLen wlen
  have hd_val : d.toNat = 1 * 2 ^ 57 ∨ d.toNat = 2 * 2 ^ 57 ∨ d.toNat = 3 * 2 ^ 57 := hds.1
  have hd_fit : d.toNat + 64 + relocSlack < 2 ^ 64 := by
    have hrs : relocSlack = 2 ^ 40 := rfl; rcases hd_val with h | h | h <;> omega
  have hd32_nat : (d + 32#64).toNat = d.toNat + 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by rcases hd_val with h | h | h <;> omega)]
  have hadd_w_le : ∀ n : Nat, n ≤ wlen →
      (workPtr + BitVec.ofNat 64 n).toNat = workPtr.toNat + n := by
    intro n hn
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine
    { nonnull := fun r hr => by
        rw [vibesatRelocCfg_numRegions] at hr
        match r with
        | 0 => exact hbuf.inNe0
        | 1 => exact hbuf.workNe0
        | 2 =>
          change workPtr + 3456#64 ≠ 0#64; intro h0
          have := congrArg BitVec.toNat h0; rw [hbase2_nat] at this
          change workPtr.toNat + 3456 = 0 at this; omega
        | 3 =>
          cases carve
          · change d ≠ 0#64; intro h0; have := congrArg BitVec.toNat h0
            change d.toNat = 0 at this; rcases hd_val with h | h | h <;> omega
          · have hs := hsh.2 rfl
            have hvm := vibesatVmBaseOff_bounds hs.1
            change workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) ≠ 0#64; intro h0
            have := congrArg BitVec.toNat h0
            rw [hadd_w_le _ (by omega)] at this
            change workPtr.toNat + vibesatWasmMemOff wlen = 0 at this; omega
        | 4 =>
          cases carve
          · change d + 32#64 ≠ 0#64; intro h0; have := congrArg BitVec.toNat h0
            rw [hd32_nat] at this; change d.toNat + 32 = 0 at this
            rcases hd_val with h | h | h <;> omega
          · have hs := hsh.2 rfl
            have hvm := vibesatVmBaseOff_bounds hs.1
            change workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) ≠ 0#64; intro h0
            have := congrArg BitVec.toNat h0
            rw [hadd_w_le _ (by omega)] at this
            change workPtr.toNat + vibesatVmBaseOff wlen = 0 at this; omega
        | n + 5 => omega
      alignBound := fun r hr => by
        rw [vibesatRelocCfg_numRegions] at hr
        match r with
        | 0 | 1 | 2 | 3 | 4 => decide
        | n + 5 => omega
      aligned := fun r hr => by
        rw [vibesatRelocCfg_numRegions] at hr
        match r with
        | 0 => exact Nat.one_dvd _
        | 1 => exact Nat.dvd_of_mod_eq_zero hwp64
        | 2 =>
          change 2 ^ vibesatRelocCfg.alignLog2 2 ∣ (workPtr + 3456#64).toNat
          have hal2 : 2 ^ vibesatRelocCfg.alignLog2 2 = 64 := rfl
          rw [hal2, hbase2_nat]; exact Nat.dvd_of_mod_eq_zero (by omega)
        | 3 =>
          have hal3 : 2 ^ vibesatRelocCfg.alignLog2 3 = 16 := rfl
          rw [hal3]
          cases carve
          · change 16 ∣ d.toNat
            exact Nat.dvd_of_mod_eq_zero (by rcases hd_val with h | h | h <;> rw [h] <;> decide)
          · have hs := hsh.2 rfl
            have hvm := vibesatVmBaseOff_bounds hs.1
            have hm16 := vibesatWasmMemOff_mod16 wlen
            change 16 ∣ (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)).toNat
            rw [hadd_w_le _ (by omega)]
            exact Nat.dvd_of_mod_eq_zero (by omega)
        | 4 =>
          have hal4 : 2 ^ vibesatRelocCfg.alignLog2 4 = 32 := rfl
          rw [hal4]
          cases carve
          · change 32 ∣ (d + 32#64).toNat; rw [hd32_nat]
            exact Nat.dvd_of_mod_eq_zero (by rcases hd_val with h | h | h <;> rw [h] <;> decide)
          · have hs := hsh.2 rfl
            have hvm := vibesatVmBaseOff_bounds hs.1
            change 32 ∣ (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)).toNat
            rw [hadd_w_le _ (by omega)]
            exact Nat.dvd_of_mod_eq_zero (by have := hvm.2.2.2; omega)
        | n + 5 => omega
      structSize := fun r hr sd hsd => by
        rw [vibesatRelocCfg_numRegions] at hr
        match r with
        | 0 | 2 | 3 => cases hsd
        | 1 =>
          have h1 : vibesatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [h1, Option.some.injEq] at hsd; subst hsd
          change fullM6HdrDesc.size ≤ 3456; decide
        | 4 =>
          have h4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
          rw [h4, Option.some.injEq] at hsd; subst hsd
          cases carve
          · change vmCtxDesc.size ≤ 24; decide
          · have hs := hsh.2 rfl
            have hvm := vibesatVmBaseOff_bounds hs.1
            change 24 ≤ wlen - vibesatVmBaseOff wlen; omega
        | n + 5 => omega
      fits := fun r hr => by
        rw [vibesatRelocCfg_numRegions] at hr
        have hrs : relocSlack = 2 ^ 40 := rfl
        match r with
        | 0 => change inPtr.toNat + inLen + relocSlack < 2 ^ 64; omega
        | 1 => change workPtr.toNat + 3456 + relocSlack < 2 ^ 64; omega
        | 2 =>
          cases carve
          · change (workPtr + 3456#64).toNat + (wlen - 3456) + relocSlack < 2 ^ 64
            rw [hbase2_nat]; omega
          · have hs := hsh.2 rfl
            have hvm := vibesatVmBaseOff_bounds hs.1
            change (workPtr + 3456#64).toNat + (vibesatWasmMemOff wlen - 3456) + relocSlack < 2 ^ 64
            rw [hbase2_nat]; omega
        | 3 =>
          cases carve
          · change d.toNat + 0 + relocSlack < 2 ^ 64; omega
          · have hs := hsh.2 rfl
            have hvm := vibesatVmBaseOff_bounds hs.1
            change (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)).toNat +
              (vibesatVmBaseOff wlen - vibesatWasmMemOff wlen) + relocSlack < 2 ^ 64
            rw [hadd_w_le _ (by omega)]; omega
        | 4 =>
          cases carve
          · change (d + 32#64).toNat + 24 + relocSlack < 2 ^ 64; rw [hd32_nat]; omega
          · have hs := hsh.2 rfl
            have hvm := vibesatVmBaseOff_bounds hs.1
            change (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)).toNat +
              (wlen - vibesatVmBaseOff wlen) + relocSlack < 2 ^ 64
            rw [hadd_w_le _ (by omega)]; omega
        | n + 5 => omega
      totalSize := by
        change totalRegionSize vibesatRelocCfg ρ < relocMaxTotalSize
        rw [vibesat_totalRegionSize inPtr workPtr hsh]
        have hmax : relocMaxTotalSize = 2 ^ 61 := rfl
        cases carve <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      disjoint := fun r1 hr1 r2 hr2 hne p h1p h2p => by
        rw [vibesatRelocCfg_numRegions] at hr1 hr2
        rcases h1p with ⟨o1, ho1, rfl⟩
        rcases h2p with ⟨o2, ho2, hpeq⟩
        have hpeq_nat := congrArg BitVec.toNat hpeq
        have hb0_nat : ρ.base 0 = inPtr := rfl
        -- Compute (ρ.base r + BitVec.ofNat 64 o).toNat uniformly per carve/region
        have hloc_in : ∀ (o : Nat) (ho : o < ρ.size 0),
            (ρ.base 0 + BitVec.ofNat 64 o).toNat = inPtr.toNat + o := fun o ho =>
          hadd inPtr inLen o (by omega) ho
        have hloc_work : ∀ (r : Nat) (baseOff lenR : Nat)
            (hbr : ρ.base r = workPtr + BitVec.ofNat 64 baseOff)
            (hsr : ρ.size r = lenR) (hle : baseOff + lenR ≤ wlen)
            {o : Nat} (ho : o < ρ.size r),
            (ρ.base r + BitVec.ofNat 64 o).toNat = workPtr.toNat + baseOff + o := by
          intro r baseOff lenR hbr hsr hle o ho
          rw [hbr, hadd _ lenR o (by rw [hadd_w_le _ (by omega)]; omega) (hsr ▸ ho),
            hadd_w_le _ (by omega)]
        by_cases hc : carve = true
        · subst hc
          have hs := hsh.2 rfl
          have hvm := vibesatVmBaseOff_bounds hs.1
          -- Regions 1..4 map injectively inside [workPtr, workPtr + wlen) at disjoint offset bands
          have hband : ∀ r : Nat, r < 5 → ∀ (o : Nat), o < ρ.size r →
              (r = 0 ∧ (ρ.base 0 + BitVec.ofNat 64 o).toNat = inPtr.toNat + o ∧ o < inLen) ∨
              (1 ≤ r ∧ ∃ lo hi : Nat,
                ((r = 1 ∧ lo = 0 ∧ hi = 3456) ∨
                 (r = 2 ∧ lo = 3456 ∧ hi = vibesatWasmMemOff wlen) ∨
                 (r = 3 ∧ lo = vibesatWasmMemOff wlen ∧ hi = vibesatVmBaseOff wlen) ∨
                 (r = 4 ∧ lo = vibesatVmBaseOff wlen ∧ hi = wlen)) ∧
                (ρ.base r + BitVec.ofNat 64 o).toNat = workPtr.toNat + lo + o ∧ o < hi - lo) := by
            intro r hr o ho
            match r with
            | 0 => exact .inl ⟨rfl, hloc_in o ho, ho⟩
            | 1 =>
              refine .inr ⟨by decide, 0, 3456, .inl ⟨rfl, rfl, rfl⟩, ?_, ho⟩
              exact hadd workPtr 3456 o (by omega) ho
            | 2 =>
              refine .inr ⟨by decide, 3456, vibesatWasmMemOff wlen, .inr (.inl ⟨rfl, rfl, rfl⟩),
                hloc_work 2 3456 (vibesatWasmMemOff wlen - 3456) rfl rfl (by omega) ho, ho⟩
            | 3 =>
              refine .inr ⟨by decide, vibesatWasmMemOff wlen, vibesatVmBaseOff wlen,
                .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)),
                hloc_work 3 (vibesatWasmMemOff wlen)
                  (vibesatVmBaseOff wlen - vibesatWasmMemOff wlen) rfl rfl (by omega) ho, ho⟩
            | 4 =>
              refine .inr ⟨by decide, vibesatVmBaseOff wlen, wlen,
                .inr (.inr (.inr ⟨rfl, rfl, rfl⟩)),
                hloc_work 4 (vibesatVmBaseOff wlen) (wlen - vibesatVmBaseOff wlen)
                  rfl rfl (by omega) ho, ho⟩
            | n + 5 => omega
          rcases hband r1 hr1 o1 ho1 with ⟨rfl, hp1, ho1'⟩ | ⟨_, l1, hi1, hb1, hp1, ho1'⟩ <;>
          rcases hband r2 hr2 o2 ho2 with ⟨rfl, hp2, ho2'⟩ | ⟨_, l2, hi2, hb2, hp2, ho2'⟩
          · exact absurd rfl hne
          · rw [hp1, hp2] at hpeq_nat
            rcases hb2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
              rcases hdj with h0 | h0 | hlt | hlt <;> omega
          · rw [hp1, hp2] at hpeq_nat
            rcases hb1 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
              rcases hdj with h0 | h0 | hlt | hlt <;> omega
          · rw [hp1, hp2] at hpeq_nat
            rcases hb1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            <;> rcases hb2 with
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            first | exact absurd rfl hne | omega
        · have hcf : carve = false := Bool.eq_false_iff.mpr hc
          subst hcf
          have hdi : slotDisjoint d.toNat inPtr inLen = true := hds.2.1
          have hdw : slotDisjoint d.toNat workPtr wlen = true := hds.2.2
          simp only [slotDisjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdi hdw
          have h_iw : ∀ a b, a < inLen → b < wlen → inPtr.toNat + a ≠ workPtr.toNat + b := by
            intro a b ha hb; rcases hdj with h0 | h0 | hlt | hlt <;> omega
          have h_id : ∀ a b, a < inLen → b < 64 → inPtr.toNat + a ≠ d.toNat + b := by
            intro a b ha hb; rcases hdi with (h0 | hlt) | hlt <;> omega
          have h_wd : ∀ a b, a < wlen → b < 64 → workPtr.toNat + a ≠ d.toNat + b := by
            intro a b ha hb; rcases hdw with (h0 | hlt) | hlt <;> omega
          have hbandF : ∀ (r : Nat), r < 5 → ∀ (o : Nat),
              o < (vibesatPlacementOfBuffers false inPtr workPtr inLen wlen).size r →
              (r = 0 ∧ ((vibesatPlacementOfBuffers false inPtr workPtr inLen wlen).base 0 +
                BitVec.ofNat 64 o).toNat = inPtr.toNat + o ∧ o < inLen) ∨
              (r = 1 ∧ ((vibesatPlacementOfBuffers false inPtr workPtr inLen wlen).base 1 +
                BitVec.ofNat 64 o).toNat = workPtr.toNat + o ∧ o < 3456) ∨
              (r = 2 ∧ ((vibesatPlacementOfBuffers false inPtr workPtr inLen wlen).base 2 +
                BitVec.ofNat 64 o).toNat = workPtr.toNat + 3456 + o ∧ o < wlen - 3456) ∨
              (r = 4 ∧ ((vibesatPlacementOfBuffers false inPtr workPtr inLen wlen).base 4 +
                BitVec.ofNat 64 o).toNat = d.toNat + 32 + o ∧ o < 24) := by
            intro r hr o ho
            have h04 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
            rcases h04 with rfl | rfl | rfl | rfl | rfl
            · exact .inl ⟨rfl, hloc_in o ho, ho⟩
            · exact .inr (.inl ⟨rfl, hadd workPtr 3456 o (by omega) ho, ho⟩)
            · exact .inr (.inr (.inl ⟨rfl,
                hloc_work 2 3456 (wlen - 3456) rfl rfl (by omega) ho, ho⟩))
            · change o < 0 at ho; omega
            · exact .inr (.inr (.inr ⟨rfl,
                by rw [show (vibesatPlacementOfBuffers false inPtr workPtr inLen wlen).base 4 =
                    d + 32#64 from rfl,
                    hadd (d + 32#64) 24 o (by rw [hd32_nat]; omega) ho, hd32_nat], ho⟩))
          rcases hbandF r1 hr1 o1 ho1 with
            ⟨rfl, hp1, ho1'⟩ | ⟨rfl, hp1, ho1'⟩ | ⟨rfl, hp1, ho1'⟩ | ⟨rfl, hp1, ho1'⟩ <;>
          rcases hbandF r2 hr2 o2 ho2 with
            ⟨rfl, hp2, ho2'⟩ | ⟨rfl, hp2, ho2'⟩ | ⟨rfl, hp2, ho2'⟩ | ⟨rfl, hp2, ho2'⟩
          · exact absurd rfl hne
          · rw [hp1, hp2] at hpeq_nat; exact h_iw o1 o2 ho1' (by omega) hpeq_nat
          · rw [hp1, hp2] at hpeq_nat
            exact h_iw o1 (3456 + o2) ho1' (by omega) (by omega)
          · rw [hp1, hp2] at hpeq_nat
            exact h_id o1 (32 + o2) ho1' (by omega) (by omega)
          · rw [hp1, hp2] at hpeq_nat; exact h_iw o2 o1 ho2' (by omega) hpeq_nat.symm
          · exact absurd rfl hne
          · rw [hp1, hp2] at hpeq_nat; omega
          · rw [hp1, hp2] at hpeq_nat
            exact h_wd o1 (32 + o2) (by omega) (by omega) (by omega)
          · rw [hp1, hp2] at hpeq_nat
            exact h_iw o2 (3456 + o1) ho2' (by omega) (by omega)
          · rw [hp1, hp2] at hpeq_nat; omega
          · exact absurd rfl hne
          · rw [hp1, hp2] at hpeq_nat
            exact h_wd (3456 + o1) (32 + o2) (by omega) (by omega) (by omega)
          · rw [hp1, hp2] at hpeq_nat
            exact h_id o2 (32 + o1) ho2' (by omega) (by omega)
          · rw [hp1, hp2] at hpeq_nat
            exact h_wd o2 (32 + o1) (by omega) (by omega) (by omega)
          · rw [hp1, hp2] at hpeq_nat
            exact h_wd (3456 + o2) (32 + o1) (by omega) (by omega) (by omega)
          · exact absurd rfl hne }

theorem vibesatPlacementOfBuffers_relocMidFit {carve : Bool} {inPtr workPtr : BitVec 64}
    {inLen wlen : Nat} (hbuf : DetBuffersFit inPtr workPtr inLen wlen)
    (hsh : VibesatCarveShape carve wlen) :
    RelocMidFit vibesatRelocCfg (vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen) := by
  have hsum := vibesat_totalRegionSize (inLen := inLen) inPtr workPtr hsh
  have hA := vibesatRelocCfg_maxAlignLog2
  have hN : vibesatRelocCfg.numRegions = 5 := rfl
  have hrs : relocSlack = 2 ^ 40 := rfl
  have h56 := hbuf.tot56
  dsimp only [RelocMidFit]
  rw [hsum, hA, hN, hrs]
  cases carve <;> simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;> omega

theorem vibesatPlacementOfBuffers_scalRel_regCap {carve : Bool}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {inLen wlen : Nat}
    (hbuf : DetBuffersFit inPtr₁ workPtr₁ inLen wlen) :
    ScalRel vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen)
      (.regCap 0 0) i64 (BitVec.ofNat 64 inLen) := by
  have hilt : inLen < 2 ^ 64 := by have := hbuf.tot56; omega
  have hvn : (BitVec.ofNat 64 inLen).toNat = inLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hilt]
  simp only [ScalRel, hvn]
  exact ⟨vibesat_lt_numRegions (by decide), Nat.zero_le _, Nat.le_refl _⟩

theorem vibesatPlacementOfBuffers_scalRel_baseCap1 {carve : Bool}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {inLen wlen kissatAvail : Nat}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen wlen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen wlen)
    (hsh : VibesatCarveShape carve wlen) (hav_le : kissatAvail ≤ wlen) :
    ScalRel vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen)
      (.baseCap 1 0) i64 (BitVec.ofNat 64 kissatAvail) := by
  have hlt : kissatAvail < 2 ^ 56 := by have := hbuf₁.tot56; omega
  have hvn : (BitVec.ofNat 64 kissatAvail).toNat = kissatAvail := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum := vibesat_totalRegionSize (inLen := inLen) inPtr₁ workPtr₁ hsh
  have hfit1 := hbuf₁.workHeadroom; have hfit2 := hbuf₂.workHeadroom
  simp only [ScalRel, hvn, hsum]
  refine ⟨vibesat_lt_numRegions (by decide), Nat.zero_le _, ?_, ?_, ?_⟩
  · cases carve <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  · change workPtr₁.toNat + kissatAvail + 1 < 2 ^ 64; omega
  · change workPtr₂.toNat + kissatAvail + 1 < 2 ^ 64; omega

/-! ## 3. Canonical Read-Back (`vibesatScalarBytesEq`, `extractSolverModel`) -/

private theorem vibesat_isScalarByte_1_iff {off : Nat} (h3456 : off < 3456) :
    vibesatRelocCfg.isScalarByte 1 off = true ↔ isKissatScalarOff off = true := by
  have h1 : vibesatRelocCfg.struct? 1 = kissatRelocCfg.struct? 1 := rfl
  have h2 : vibesatRelocCfg.isScalarByte 1 off = kissatRelocCfg.isScalarByte 1 off := by
    simp only [RelocCfg.isScalarByte, h1]
  rw [h2]; exact kissat_isScalarByte_iff h3456

private theorem vibesat_isScalarByte_4 {off : Nat} (h8 : 8 ≤ off) :
    vibesatRelocCfg.isScalarByte 4 off = true := by
  unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot
  have h4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
  rw [h4]; dsimp only
  split
  · next hlt =>
    have h24 : off < 24 := by dsimp only [vmCtxDesc] at hlt; exact hlt
    have hq : off / 8 ≠ 0 := by omega
    unfold vmCtxDesc vmCtxPtrCells StructDesc.slotKind
    have h8lt : 8 * (off / 8) + 8 ≤ 24 := by omega
    simp only [h8lt, ↓reduceIte]
    rw [Trie.find?_insert_ne Trie.empty (i := 0) (j := off / 8) (CellKind.ptr 3 true) hq,
      Trie.find?_empty]
    rfl
  · rfl

theorem vibesatScalarBytesEq_of_memRel {carve : Bool}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {inLen wlen : Nat}
    {wOut₁ wOut₂ : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen wlen)
    (_hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen wlen)
    (hsh : VibesatCarveShape carve wlen)
    (hl1 : wOut₁.length = wlen) (hl2 : wOut₂.length = wlen)
    (hm : MemRel vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen) m₁ m₂)
    (hw1 : (bytes workPtr₁ wOut₁ ⋆ R₁) m₁) (hw2 : (bytes workPtr₂ wOut₂ ⋆ R₂) m₂) :
    vibesatScalarBytesEq wOut₁ wOut₂ := by
  have hfit : wlen ≤ 2 ^ 64 := by have := hbuf₁.workHeadroom; omega
  have hw3456 := hsh.1
  let ρ₁ := vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen
  let ρ₂ := vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen
  refine ⟨hl1.trans hl2.symm, fun off hoff hsc => ?_⟩
  have h1_eq : m₁.get? (workPtr₁ + BitVec.ofNat 64 off) = wOut₁[off]? := by
    rw [LeanQbe.T.DetGrind.bytesAt_get?_of_sep (hl1 ▸ hfit) hw1 hoff,
      List.getElem?_eq_getElem hoff]
  have h2_eq : m₂.get? (workPtr₂ + BitVec.ofNat 64 off) = wOut₂[off]? := by
    rw [LeanQbe.T.DetGrind.bytesAt_get?_of_sep (hl2 ▸ hfit) hw2 (by omega),
      List.getElem?_eq_getElem (by omega)]
  rw [← h1_eq, ← h2_eq]
  have hk_sc : isKissatScalarOff off = true := by
    unfold isVibesatScalarOff at hsc
    exact (Bool.and_eq_true _ _ |>.mp hsc).1
  by_cases h3 : off < 3456
  · have hsc1 := (vibesat_isScalarByte_1_iff h3).mpr hk_sc
    exact hm.scalarBytes 1 (vibesat_lt_numRegions (by decide)) off
      (by change off < 3456; exact h3) hsc1
  · by_cases hcarve : carve = true
    · subst hcarve
      have hs := hsh.2 rfl
      have hvm := vibesatVmBaseOff_bounds hs.1
      by_cases h_wasm : off < vibesatWasmMemOff wlen
      · have ha1 : ρ₁.base 2 + BitVec.ofNat 64 (off - 3456) = workPtr₁ + BitVec.ofNat 64 off := by
          change (workPtr₁ + 3456#64) + BitVec.ofNat 64 (off - 3456) = _
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (off - 3456) = off by omega]
        have ha2 : ρ₂.base 2 + BitVec.ofNat 64 (off - 3456) = workPtr₂ + BitVec.ofNat 64 off := by
          change (workPtr₂ + 3456#64) + BitVec.ofNat 64 (off - 3456) = _
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (off - 3456) = off by omega]
        rw [← ha1, ← ha2]
        exact hm.scalarBytes 2 (vibesat_lt_numRegions (by decide)) (off - 3456)
          (by change off - 3456 < vibesatWasmMemOff wlen - 3456; omega) rfl
      · by_cases h_vm : off < vibesatVmBaseOff wlen
        · have ha1 : ρ₁.base 3 + BitVec.ofNat 64 (off - vibesatWasmMemOff wlen) =
              workPtr₁ + BitVec.ofNat 64 off := by
            change (workPtr₁ + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) +
              BitVec.ofNat 64 (off - vibesatWasmMemOff wlen) = _
            rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show vibesatWasmMemOff wlen +
              (off - vibesatWasmMemOff wlen) = off by omega]
          have ha2 : ρ₂.base 3 + BitVec.ofNat 64 (off - vibesatWasmMemOff wlen) =
              workPtr₂ + BitVec.ofNat 64 off := by
            change (workPtr₂ + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) +
              BitVec.ofNat 64 (off - vibesatWasmMemOff wlen) = _
            rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show vibesatWasmMemOff wlen +
              (off - vibesatWasmMemOff wlen) = off by omega]
          rw [← ha1, ← ha2]
          exact hm.scalarBytes 3 (vibesat_lt_numRegions (by decide)) (off - vibesatWasmMemOff wlen)
            (by change off - vibesatWasmMemOff wlen <
              vibesatVmBaseOff wlen - vibesatWasmMemOff wlen; omega) rfl
        · have h_ge8 : vibesatVmBaseOff wlen + 8 ≤ off := by
            unfold isVibesatScalarOff at hsc
            rw [hl1] at hsc
            have h1m : (1048576 ≤ wlen) := hs.1
            exact Classical.byContradiction fun hlt8 => by
              have hband : (1048576 ≤ wlen && vibesatVmBaseOff wlen ≤ off &&
                  off < vibesatVmBaseOff wlen + 8) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
              simp [hband] at hsc
          have ha1 : ρ₁.base 4 + BitVec.ofNat 64 (off - vibesatVmBaseOff wlen) =
              workPtr₁ + BitVec.ofNat 64 off := by
            change (workPtr₁ + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) +
              BitVec.ofNat 64 (off - vibesatVmBaseOff wlen) = _
            rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show vibesatVmBaseOff wlen +
              (off - vibesatVmBaseOff wlen) = off by omega]
          have ha2 : ρ₂.base 4 + BitVec.ofNat 64 (off - vibesatVmBaseOff wlen) =
              workPtr₂ + BitVec.ofNat 64 off := by
            change (workPtr₂ + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) +
              BitVec.ofNat 64 (off - vibesatVmBaseOff wlen) = _
            rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show vibesatVmBaseOff wlen +
              (off - vibesatVmBaseOff wlen) = off by omega]
          rw [← ha1, ← ha2]
          exact hm.scalarBytes 4 (vibesat_lt_numRegions (by decide)) (off - vibesatVmBaseOff wlen)
            (by change off - vibesatVmBaseOff wlen < wlen - vibesatVmBaseOff wlen; omega)
            (vibesat_isScalarByte_4 (by omega))
    · have hcf : carve = false := Bool.eq_false_iff.mpr hcarve
      subst hcf
      have ha1 : ρ₁.base 2 + BitVec.ofNat 64 (off - 3456) = workPtr₁ + BitVec.ofNat 64 off := by
        change (workPtr₁ + 3456#64) + BitVec.ofNat 64 (off - 3456) = _
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (off - 3456) = off by omega]
      have ha2 : ρ₂.base 2 + BitVec.ofNat 64 (off - 3456) = workPtr₂ + BitVec.ofNat 64 off := by
        change (workPtr₂ + 3456#64) + BitVec.ofNat 64 (off - 3456) = _
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (off - 3456) = off by omega]
      rw [← ha1, ← ha2]
      exact hm.scalarBytes 2 (vibesat_lt_numRegions (by decide)) (off - 3456)
        (by change off - 3456 < wlen - 3456; omega) rfl

theorem vibesat_extractSolverModel_eq_of_memRel {carve : Bool}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {inLen wlen : Nat}
    {wOut₁ wOut₂ : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen wlen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen wlen)
    (hsh : VibesatCarveShape carve wlen)
    (hl1 : wOut₁.length = wlen) (hl2 : wOut₂.length = wlen)
    (hm : MemRel vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen) m₁ m₂)
    (hw1 : (bytes workPtr₁ wOut₁ ⋆ R₁) m₁) (hw2 : (bytes workPtr₂ wOut₂ ⋆ R₂) m₂)
    (hvals_ge : 3456 ≤ (readU64LE wOut₁ 2368 - workPtr₁).toNat)
    (hvals_hi : (readU64LE wOut₁ 2368 - workPtr₁).toNat + 2 * (readU64LE wOut₁ 2304).toNat ≤
      if carve then vibesatWasmMemOff wlen else wlen) :
    extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂ := by
  have hw3456 := hsh.1
  have hvmo_le : (if carve then vibesatWasmMemOff wlen else wlen) ≤ wlen := by
    cases hcarve : carve
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
    · simp only [↓reduceIte]
      have hs := hsh.2 hcarve
      have hvm := vibesatVmBaseOff_bounds hs.1
      omega
  have hfit1 : wOut₁.length ≤ 2 ^ 64 := by have := hbuf₁.workHeadroom; omega
  have hfit2 : wOut₂.length ≤ 2 ^ 64 := by have := hbuf₂.workHeadroom; omega
  have hmv : readU64LE wOut₁ 2304 = readU64LE wOut₂ 2304 := by
    apply readU64LE_congr; intro k hk
    have h1 : m₁.get? (workPtr₁ + BitVec.ofNat 64 (2304 + k)) =
        some (wOut₁[2304 + k]'(by omega)) :=
      LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit1 hw1 (by omega)
    have h2 : m₂.get? (workPtr₂ + BitVec.ofNat 64 (2304 + k)) =
        some (wOut₂[2304 + k]'(by omega)) :=
      LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit2 hw2 (by omega)
    have hsc1 : vibesatRelocCfg.isScalarByte 1 (2304 + k) = true := by
      rw [vibesat_isScalarByte_1_iff (by omega)]
      unfold isKissatScalarOff
      simp only [show 2304 ≤ 2304 + k by omega, show 2304 + k < 3456 by omega,
        Bool.and_self, show (2304 + k - 2304) / 8 = 0 by omega]
      decide
    have hm_eq := hm.scalarBytes 1 (vibesat_lt_numRegions (by decide)) (2304 + k)
      (by change 2304 + k < 3456; omega) hsc1
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    exact (h1.symm.trans hm_eq).trans h2
  obtain ⟨vp1, hlv1, hv1_eq⟩ := readU64LE_eq_loadVal hfit1 hw1 (by omega : 2368 + 8 ≤ wOut₁.length)
  obtain ⟨vp2, hlv2, hv2_eq⟩ := readU64LE_eq_loadVal hfit2 hw2 (by omega : 2368 + 8 ≤ wOut₂.length)
  have hsk296 : fullM6HdrDesc.slotKind 296 = .ptr 2 false := by decide
  have hq296 : fullM6HdrDesc.slotKind 296 ≠ .scal := by rw [hsk296]; decide
  have hvrel := hm.ptrSlots 1 (vibesat_lt_numRegions (by decide)) fullM6HdrDesc rfl 296 hq296
    vp1 vp2 hlv1 hlv2
  rw [hsk296] at hvrel
  have hvp_shift : vp2 - workPtr₂ = vp1 - workPtr₁ := by
    rcases hvrel with ⟨_, hv2⟩
    dsimp only [Placement.delta, vibesatPlacementOfBuffers] at hv2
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
    rw [hv1_eq, hmv] at hvals_hi
    have hk_ub : k < 2 * (readU64LE wOut₂ 2304).toNat := by
      simp only [List.extract, List.length_take, List.length_drop] at hk; omega
    have h1 : m₁.get? (workPtr₁ + BitVec.ofNat 64 ((vp1 - workPtr₁).toNat + k)) =
        some (wOut₁[(vp1 - workPtr₁).toNat + k]'hoff_lt) :=
      LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit1 hw1 hoff_lt
    have h2 : m₂.get? (workPtr₂ + BitVec.ofNat 64 ((vp1 - workPtr₁).toNat + k)) =
        some (wOut₂[(vp1 - workPtr₁).toNat + k]'(by omega)) :=
      LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit2 hw2 (by omega)
    have ha1 : (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen).base 2 +
        BitVec.ofNat 64 ((vp1 - workPtr₁).toNat + k - 3456) =
        workPtr₁ + BitVec.ofNat 64 ((vp1 - workPtr₁).toNat + k) := by
      change (workPtr₁ + 3456#64) + BitVec.ofNat 64 ((vp1 - workPtr₁).toNat + k - 3456) = _
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + ((vp1 - workPtr₁).toNat + k - 3456) =
        (vp1 - workPtr₁).toNat + k by omega]
    have ha2 : (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen).base 2 +
        BitVec.ofNat 64 ((vp1 - workPtr₁).toNat + k - 3456) =
        workPtr₂ + BitVec.ofNat 64 ((vp1 - workPtr₁).toNat + k) := by
      change (workPtr₂ + 3456#64) + BitVec.ofNat 64 ((vp1 - workPtr₁).toNat + k - 3456) = _
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + ((vp1 - workPtr₁).toNat + k - 3456) =
        (vp1 - workPtr₁).toNat + k by omega]
    have hsub2 : (vp1 - workPtr₁).toNat + k - 3456 <
        (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen).size 2 := by
      cases hcarve : carve <;> rw [hcarve] at hvals_hi <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hvals_hi
      · change (vp1 - workPtr₁).toNat + k - 3456 < wlen - 3456; omega
      · change (vp1 - workPtr₁).toNat + k - 3456 < vibesatWasmMemOff wlen - 3456; omega
    have hm_eq := hm.scalarBytes 2 (vibesat_lt_numRegions (by decide))
      ((vp1 - workPtr₁).toNat + k - 3456) hsub2 rfl
    rw [ha1, ha2] at hm_eq
    exact (h1.symm.trans hm_eq).trans h2
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Extend Kissat's canonical `canonWorkInit` to Vibesat's 5-region `MemRel` (writing
`vm[0] = ρ.base 3` at `vibesatVmBaseOff w.length` when `carve = true`). -/
@[expose] def vibesatCanonWorkInit (carve : Bool) (ρ : Placement) (w : List UInt8) : List UInt8 :=
  let wk := canonWorkInit ρ w
  if carve then writeU64Slot wk (vibesatVmBaseOff w.length) (ρ.base 3) else wk

theorem vibesatCanonWorkInit_length (carve : Bool) (ρ : Placement) (w : List UInt8) :
    (vibesatCanonWorkInit carve ρ w).length = w.length := by
  unfold vibesatCanonWorkInit
  cases carve
  · exact canonWorkInit_length ρ w
  · simp [writeU64Slot, List.length_mapIdx, canonWorkInit_length]

end

end LeanQbe.T.Examples.Vibesat.DetReloc
