/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryCanon
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Search.CarveStages
import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
import LeanQbe.T.Examples.Kissat.Proofs.Full
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0StepRules

/-!
# Vibesat Carve Geometry, Byte Splicing & Init/Wasm Helpers (`Vibesat.DetReloc.BoundaryCarve`)

Provides shared building blocks for `Vibesat.DetReloc.BoundaryStep` and `Boundary`:
- `vibesatCarveCondBool`, `vibesatCarveGeom_of_ge`, `carve_geom_bv64`
- `spliceBytes` and its byte/separation lemmas
- `vibesat_wasmMemInv_of_prefix` (arbitrary prefix `wPre ++ wInit.drop ka` -> `WasmMemInv`)
- `vibesat_solve_bytes_wasm_ne0_implies_init_ne0`, `vibesat_wasm_run_of_inv`,
  `fullEnv_has_fixed_bytes`
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full

public section

/-- Decidable scalar carve condition matching `vibesatWasmCarveCond` (`1048576 ≤ wlen` +
`parseHeader = some (mv, nc, _)` + `fixed + nc * 40 + 136 ≤ vibesatWasmMemOff wlen - 2304`). -/
@[expose] def vibesatCarveCondBool (cnfBytes : List UInt8) (wlen : Nat) : Bool :=
  decide (1048576 ≤ wlen) &&
  match Ref.parseHeader cnfBytes with
  | none => false
  | some (mv, nc, _) =>
    let bodyAvail := vibesatWasmMemOff wlen - 2304
    let f0 := Kissat.Spec.Internal.fullFixedBytes mv
    decide (f0 ≤ bodyAvail && nc * 40 + 136 ≤ bodyAvail - f0)

theorem vibesatCarveGeom_of_ge {wlen : Nat} (h1m : 1048576 ≤ wlen) :
    68992 + vibesatWasmBytes wlen < vibesatVmBaseOff wlen ∧
    68992 ≤ vibesatWasmMemOff wlen ∧
    vibesatWasmMemOff wlen + vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen := by
  have hvm := vibesatVmBaseOff_bounds h1m
  have hwb : vibesatWasmBytes wlen ≤ max 524288 (wlen / 4) := by
    unfold vibesatWasmBytes
    have hd : ((wlen / 4) / 65536) * 65536 ≤ wlen / 4 := by
      have := Nat.mul_div_le (wlen / 4) 65536; omega
    exact Nat.le_trans (Nat.min_le_right _ _)
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hd (Nat.le_max_right _ _)⟩)
  have h1 : 68992 + vibesatWasmBytes wlen < vibesatVmBaseOff wlen := by omega
  have h2 : 68992 ≤ vibesatWasmMemOff wlen := by
    unfold vibesatWasmMemOff
    have h68 : (68992 : Nat) = 4312 * 16 := by decide
    have hd : 4312 ≤ (vibesatVmBaseOff wlen - vibesatWasmBytes wlen) / 16 :=
      Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
    have hm := Nat.mul_le_mul_right 16 hd
    omega
  have h3 : vibesatWasmMemOff wlen + vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen := by
    unfold vibesatWasmMemOff
    have := Nat.mul_div_le (vibesatVmBaseOff wlen - vibesatWasmBytes wlen) 16
    omega
  exact ⟨h1, h2, h3⟩

theorem vibesatCarveCondBool_true_iff {cnfBytes : List UInt8} {wlen : Nat} :
    vibesatCarveCondBool cnfBytes wlen = true ↔ vibesatWasmCarveCond cnfBytes wlen := by
  unfold vibesatCarveCondBool vibesatWasmCarveCond
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1m, hmatch⟩
    have hg := vibesatCarveGeom_of_ge h1m
    cases hph : Ref.parseHeader cnfBytes with
    | none => rw [hph] at hmatch; simp at hmatch
    | some t =>
      rcases t with ⟨mv, nc, rest⟩
      rw [hph] at hmatch
      simp only [decide_eq_true_eq] at hmatch
      exact ⟨h1m, hg.1, hg.2.1, hg.2.2, mv, nc, rest, rfl, hmatch.1, hmatch.2⟩
  · rintro ⟨h1m, _, _, _, mv, nc, rest, hph, hf0, hnc⟩
    refine ⟨h1m, ?_⟩
    change (match Ref.parseHeader cnfBytes with
      | none => false
      | some (mv, nc, _) => decide (Kissat.Spec.Internal.fullFixedBytes mv ≤
          vibesatWasmMemOff wlen - 2304 &&
          nc * 40 + 136 ≤
            vibesatWasmMemOff wlen - 2304 - Kissat.Spec.Internal.fullFixedBytes mv)) = true
    rw [hph]
    dsimp only
    rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hf0, hnc⟩

theorem vibesatCarveShape_of_condBool {cnfBytes : List UInt8} {wlen : Nat}
    (hw3456 : 3456 ≤ wlen) :
    VibesatCarveShape (vibesatCarveCondBool cnfBytes wlen) wlen := by
  by_cases hc : vibesatCarveCondBool cnfBytes wlen = true
  · rw [hc]
    exact vibesatCarveShape_of_cond (vibesatCarveCondBool_true_iff.mp hc)
  · have hcf : vibesatCarveCondBool cnfBytes wlen = false := Bool.eq_false_iff.mpr hc
    rw [hcf]
    exact ⟨hw3456, fun h => Bool.noConfusion h⟩

private theorem testBit_pow2_sub_one (k i : Nat) :
    Nat.testBit (2 ^ k - 1) i = decide (i < k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hp : 2 ^ k ≥ 1 := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    rw [hpow]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      simp [Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ, show (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 by omega, ih i]
      simp [Nat.succ_lt_succ_iff]

private theorem bv64_and_not_pow2_sub_one {k : Nat} (_hk : k ≤ 16) (x : BitVec 64) :
    x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 ((x.toNat / 2 ^ k) * 2 ^ k) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  rw [decide_eq_true hi, Bool.true_and, testBit_pow2_sub_one]
  rw [show (x.toNat / 2 ^ k) * 2 ^ k = (x.toNat >>> k) <<< k by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  rw [Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · simp [hik, show ¬(k ≤ i) by omega]
  · have hki : k ≤ i := by omega
    simp [decide_eq_false hik, decide_eq_true hki, Nat.testBit_shiftRight, Nat.add_sub_of_le hki]
    rfl

theorem carve_geom_bv64 {workPtr : BitVec 64} {wlen : Nat}
    (hdiv64 : workPtr.toNat % 64 = 0) (hwfit : workPtr.toNat + wlen < 2 ^ 64)
    (h1m : 1048576 ≤ wlen) :
    let base := workPtr
    let avail := BitVec.ofNat 64 wlen
    let vmCtx := ((base + avail) - 32#64) &&& ~~~31#64
    let mem0 := (avail >>> BitVec.signExtend 64 2#32) &&& ~~~65535#64
    let wasmBytes :=
      if mem0 < 524288#64 then 524288#64
      else if 16777216#64 < mem0 then 16777216#64
      else mem0
    let wasmMem := (vmCtx - wasmBytes) &&& ~~~15#64
    vmCtx = workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) ∧
    wasmBytes = BitVec.ofNat 64 (vibesatWasmBytes wlen) ∧
    wasmMem = workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) := by
  intro base avail vmCtx mem0 wasmBytes wasmMem
  have hav : avail.toNat = wlen := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hba_lt : base.toNat + avail.toNat < 2 ^ 64 := by rw [hav]; exact hwfit
  have hba_nat : (base + avail).toNat = workPtr.toNat + wlen := by
    rw [BitVec.toNat_add, hav, Nat.mod_eq_of_lt hwfit]
  have hsub32 : ((base + avail) - 32#64).toNat = workPtr.toNat + (wlen - 32) := by
    have hle : (32#64 : BitVec 64) ≤ base + avail := by
      rw [BitVec.le_def, hba_nat, show (32#64 : BitVec 64).toNat = 32 from rfl]; omega
    rw [BitVec.toNat_sub_of_le hle, hba_nat, show (32#64 : BitVec 64).toNat = 32 from rfl]
    omega
  have hvm_eq : vmCtx = workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) := by
    have hm := bv64_and_not_pow2_sub_one (k := 5) (by decide) ((base + avail) - 32#64)
    rw [show (2 ^ 5 : Nat) = 32 by decide] at hm
    change vmCtx = _ at hm
    rw [hm, hsub32]
    have hdiv32 : (workPtr.toNat + (wlen - 32)) / 32 * 32 =
        workPtr.toNat + vibesatVmBaseOff wlen := by
      unfold vibesatVmBaseOff
      have hadd : workPtr.toNat + (wlen - 32) = 32 * (workPtr.toNat / 32) + (wlen - 32) := by omega
      rw [hadd, Nat.mul_add_div (by decide), Nat.add_mul, Nat.mul_comm _ 32]
      omega
    rw [hdiv32]
    apply BitVec.eq_of_toNat_eq
    have hvm_b := vibesatVmBaseOff_bounds h1m
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hshr : (avail >>> BitVec.signExtend 64 2#32).toNat = wlen / 4 := by
    rw [show (BitVec.signExtend 64 2#32 : BitVec 64) = 2#64 from by decide,
      show avail >>> (2#64 : BitVec 64) = avail >>> (2 : Nat) from rfl,
      BitVec.toNat_ushiftRight, hav, Nat.shiftRight_eq_div_pow]
  have hmem0_eq : mem0 = BitVec.ofNat 64 (((wlen / 4) / 65536) * 65536) := by
    have hm := bv64_and_not_pow2_sub_one (k := 16) (by decide)
      (avail >>> BitVec.signExtend 64 2#32)
    change mem0 = _ at hm
    rw [show (2 ^ 16 : Nat) = 65536 by decide, hshr] at hm
    exact hm
  have hmem0_nat : mem0.toNat = ((wlen / 4) / 65536) * 65536 := by
    rw [hmem0_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := Nat.mul_div_le (wlen / 4) 65536; omega)]
  have hwb_eq : wasmBytes = BitVec.ofNat 64 (vibesatWasmBytes wlen) := by
    dsimp only [wasmBytes]
    unfold vibesatWasmBytes
    by_cases h1 : mem0 < 524288#64
    · have h1' : ((wlen / 4) / 65536) * 65536 < 524288 := by
        rw [BitVec.lt_def, hmem0_nat, show (524288#64 : BitVec 64).toNat = 524288 from by decide]
          at h1
        exact h1
      simp only [h1, ↓reduceIte, show min 16777216 (max 524288 (((wlen / 4) / 65536) * 65536)) =
        524288 by omega]
    · have h1' : 524288 ≤ ((wlen / 4) / 65536) * 65536 := by
        rw [BitVec.lt_def, hmem0_nat, show (524288#64 : BitVec 64).toNat = 524288 from by decide]
          at h1
        omega
      simp only [h1, ↓reduceIte]
      by_cases h2 : 16777216#64 < mem0
      · have h2' : 16777216 < ((wlen / 4) / 65536) * 65536 := by
          rw [BitVec.lt_def, hmem0_nat,
            show (16777216#64 : BitVec 64).toNat = 16777216 from by decide] at h2
          exact h2
        simp only [h2, ↓reduceIte,
          show min 16777216 (max 524288 (((wlen / 4) / 65536) * 65536)) = 16777216 by omega]
      · have h2' : ((wlen / 4) / 65536) * 65536 ≤ 16777216 := by
          rw [BitVec.lt_def, hmem0_nat,
            show (16777216#64 : BitVec 64).toNat = 16777216 from by decide] at h2
          omega
        simp only [h2, ↓reduceIte,
          show min 16777216 (max 524288 (((wlen / 4) / 65536) * 65536)) =
            ((wlen / 4) / 65536) * 65536 by omega]
        exact hmem0_eq
  have hwm_eq : wasmMem = workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) := by
    have hm := bv64_and_not_pow2_sub_one (k := 4) (by decide) (vmCtx - wasmBytes)
    change wasmMem = _ at hm
    rw [show (2 ^ 4 : Nat) = 16 by decide] at hm
    have hvm_b := vibesatVmBaseOff_bounds h1m
    have hwb_b := vibesatWasmBytes_bounds wlen
    have hg := vibesatCarveGeom_of_ge h1m
    have hvm_nat : vmCtx.toNat = workPtr.toNat + vibesatVmBaseOff wlen := by
      rw [hvm_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hwb_nat : wasmBytes.toNat = vibesatWasmBytes wlen := by
      rw [hwb_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hle : wasmBytes ≤ vmCtx := by rw [BitVec.le_def, hwb_nat, hvm_nat]; omega
    have hsub_nat : (vmCtx - wasmBytes).toNat =
        workPtr.toNat + (vibesatVmBaseOff wlen - vibesatWasmBytes wlen) := by
      rw [BitVec.toNat_sub_of_le hle, hvm_nat, hwb_nat]; omega
    have hdiv16 : (workPtr.toNat + (vibesatVmBaseOff wlen - vibesatWasmBytes wlen)) / 16 * 16 =
        workPtr.toNat + vibesatWasmMemOff wlen := by
      unfold vibesatWasmMemOff
      have hadd : workPtr.toNat + (vibesatVmBaseOff wlen - vibesatWasmBytes wlen) =
          16 * (workPtr.toNat / 16) + (vibesatVmBaseOff wlen - vibesatWasmBytes wlen) := by omega
      rw [hadd, Nat.mul_add_div (by decide), Nat.add_mul, Nat.mul_comm _ 16]
      omega
    rw [hm, hsub_nat, hdiv16]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hvm_eq, hwb_eq, hwm_eq⟩

@[expose] def spliceBytes (xs : List UInt8) (off : Nat) (patch : List UInt8) : List UInt8 :=
  xs.take off ++ patch ++ xs.drop (off + patch.length)

theorem spliceBytes_length {xs patch : List UInt8} {off : Nat}
    (hle : off + patch.length ≤ xs.length) :
    (spliceBytes xs off patch).length = xs.length := by
  simp only [spliceBytes, List.length_append, List.length_take, List.length_drop]
  omega

theorem spliceBytes_get?_lt {xs patch : List UInt8} {off i : Nat}
    (ho : off ≤ xs.length) (hi : i < off) :
    (spliceBytes xs off patch)[i]? = xs[i]? := by
  have htk : (xs.take off).length = off := List.length_take_of_le ho
  dsimp only [spliceBytes]
  rw [List.getElem?_append_left (by rw [List.length_append, htk]; omega),
    List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]

theorem spliceBytes_get?_mid {xs patch : List UInt8} {off i : Nat}
    (ho : off ≤ xs.length) (h1 : off ≤ i) (h2 : i < off + patch.length) :
    (spliceBytes xs off patch)[i]? = patch[i - off]? := by
  have htk : (xs.take off).length = off := List.length_take_of_le ho
  dsimp only [spliceBytes]
  rw [List.getElem?_append_left (by rw [List.length_append, htk]; omega),
    List.getElem?_append_right (by omega), htk]

theorem spliceBytes_get?_ge {xs patch : List UInt8} {off i : Nat}
    (ho : off + patch.length ≤ xs.length) (hge : off + patch.length ≤ i) :
    (spliceBytes xs off patch)[i]? = xs[i]? := by
  have htk : (xs.take off).length = off := List.length_take_of_le (by omega)
  dsimp only [spliceBytes]
  rw [List.getElem?_append_right (by rw [List.length_append, htk]; omega),
    List.length_append, htk, List.getElem?_drop,
    show off + patch.length + (i - (off + patch.length)) = i by omega]

theorem bytes_append_sep_bnd {b1 : BitVec 64} {xs ys : List UInt8} {n : Nat}
    (hxs : xs.length = n) (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    bytes b1 (xs ++ ys) = (bytes b1 xs ⋆ bytes (b1 + BitVec.ofNat 64 n) ys) := by
  have hs := Mem.At_append_sep xs ys b1 hfit
  change Eq ((xs ++ ys).At b1) = (Eq (xs.At b1) ⋆ Eq (ys.At (b1 + BitVec.ofNat 64 n)))
  rw [← hxs]; exact hs

theorem spliceBytes_sep {b : BitVec 64} {xs patch : List UInt8} {off : Nat}
    (hfit : b.toNat + xs.length < 2 ^ 64) (hle : off + patch.length ≤ xs.length) :
    bytes b (spliceBytes xs off patch) =
      (bytes b (xs.take off) ⋆
        bytes (b + BitVec.ofNat 64 off) patch ⋆
        bytes (b + BitVec.ofNat 64 (off + patch.length)) (xs.drop (off + patch.length))) := by
  have h1 : (xs.take off).length = off := List.length_take_of_le (by omega)
  have h2 : (xs.take off ++ patch).length = off + patch.length := by
    rw [List.length_append, h1]
  have h3 : (xs.drop (off + patch.length)).length = xs.length - (off + patch.length) :=
    List.length_drop
  dsimp only [spliceBytes]
  rw [bytes_append_sep_bnd h2 (by omega), bytes_append_sep_bnd h1 (by omega), sep_assoc]

theorem vibesat_wasmMemInv_of_prefix {inPtr workPtr : BitVec 64}
    {cnfBytes wInit wPre : List UInt8} {ka : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (_h3456 : 3456 ≤ ka) (hle : ka ≤ wInit.length) (hwpre_l : wPre.length = ka)
    (hcarve_true : ∀ _hc : ka < wInit.length,
      VibesatCarveShape true wInit.length ∧ ka = vibesatWasmMemOff wInit.length ∧
      (wInit.drop ka).take 16384 = List.replicate 16384 0 ∧
      ((wInit.drop (vibesatVmBaseOff wInit.length)).take 24) =
        Int.toBytes 8 (workPtr + BitVec.ofNat 64 ka).toInt ++
        Int.toBytes 8 (vibesatWasmBytes wInit.length) ++
        Int.toBytes 8 (vibesatWasmBytes wInit.length)) :
    let carve := decide (ka < wInit.length)
    let wCanon := wPre ++ wInit.drop ka
    let m₂ := (cnfBytes.At inPtr).union (wCanon.At workPtr)
    if carve then
      WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length))
        (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length))
        (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
        (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wInit.length) ⋆
          (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) +
            BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
            (vibesatVmBaseOff wInit.length -
              (vibesatWasmMemOff wInit.length + vibesatWasmBytes wInit.length)) ⋆
          region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)) + 24#64)
            (wInit.length - (vibesatVmBaseOff wInit.length + 24)))) hm) m₂
    else
      WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes wInit.length ⋆ emp) hm) m₂ := by
  intro carve wCanon m₂
  have hwfit := hbuf.work_fit
  have hw_len : wCanon.length = wInit.length := by
    rw [show wCanon = _ from rfl, List.length_append, hwpre_l, List.length_drop]; omega
  have hdj_m : (cnfBytes.At inPtr).inter (wCanon.At workPtr) = ∅ :=
    bytes_At_inter_empty hbuf.in_fit (hw_len ▸ hwfit) (hw_len ▸ hdj)
  have hm_sep : (bytes inPtr cnfBytes ⋆ bytes workPtr wCanon) m₂ :=
    sep_iff.mpr ⟨_, _, rfl, hdj_m, rfl, rfl⟩
  cases hc : carve
  · simp only [Bool.false_eq_true, ↓reduceIte, WasmMemInv, sep_emp, Solver.solveBytesMem]
    exact sep_mono_r (fun _ h => ⟨wCanon, hw_len, h.symm⟩) hm_sep
  · have hlt : ka < wInit.length := by simpa [carve] using hc
    rcases hcarve_true hlt with ⟨hsh, hka_eq, hz_eq, hvm_eq⟩
    have hs := hsh.2 rfl
    have hg := vibesatCarveGeom_of_ge hs.1
    have hvm := vibesatVmBaseOff_bounds hs.1
    have hwb_b := vibesatWasmBytes_bounds wInit.length
    have hwo_le : vibesatWasmMemOff wInit.length + vibesatWasmBytes wInit.length ≤
        vibesatVmBaseOff wInit.length := hg.2.2
    simp only [↓reduceIte, WasmMemInv, Solver.solveBytesMem]
    refine ⟨Nat.le_refl _, ?_⟩
    let offW := vibesatWasmMemOff wInit.length
    let wb := vibesatWasmBytes wInit.length
    let offV := vibesatVmBaseOff wInit.length
    let b2 := workPtr + BitVec.ofNat 64 offW
    let b3 := b2 + BitVec.ofNat 64 wb
    let vmCtx := workPtr + BitVec.ofNat 64 offV
    have hdrop_eq : wCanon.drop offW = wInit.drop offW := by
      have hsub_l : wPre.length = offW := by rw [hwpre_l, hka_eq]
      dsimp only [wCanon]
      rw [← hsub_l, List.drop_append_of_le_length (Nat.le_refl _),
        List.drop_of_length_le (Nat.le_refl _), List.nil_append, show wPre.length = ka from hwpre_l]
    have hwa_len : (wCanon.take offW).length = offW :=
      List.length_take_of_le (by rw [hw_len]; omega)
    have hsplit_all : wCanon =
        wCanon.take offW ++
        (List.replicate 16384 0 ++
         ((wInit.drop (offW + 16384)).take (wb - 16384) ++
          ((wInit.drop (offW + wb)).take (offV - (offW + wb)) ++
           ((wInit.drop offV).take 24 ++
            wInit.drop (offV + 24))))) := by
      have hd16 : (wInit.drop offW).take 16384 = List.replicate 16384 0 := by
        rw [show offW = ka from hka_eq.symm]; exact hz_eq
      have e4 : (wInit.drop offV).take 24 ++ wInit.drop (offV + 24) = wInit.drop offV := by
        simpa [List.drop_drop] using List.take_append_drop 24 (wInit.drop offV)
      have e3 : (wInit.drop (offW + wb)).take (offV - (offW + wb)) ++ wInit.drop offV =
          wInit.drop (offW + wb) := by
        simpa [List.drop_drop, show offW + wb + (offV - (offW + wb)) = offV by omega] using
          List.take_append_drop (offV - (offW + wb)) (wInit.drop (offW + wb))
      have e2 : (wInit.drop (offW + 16384)).take (wb - 16384) ++ wInit.drop (offW + wb) =
          wInit.drop (offW + 16384) := by
        simpa [List.drop_drop, show offW + 16384 + (wb - 16384) = offW + wb by omega] using
          List.take_append_drop (wb - 16384) (wInit.drop (offW + 16384))
      have e1 : List.replicate 16384 0 ++ wInit.drop (offW + 16384) = wInit.drop offW := by
        rw [← hd16]; simpa [List.drop_drop] using List.take_append_drop 16384 (wInit.drop offW)
      have hfull := List.take_append_drop offW wCanon
      rw [hdrop_eq, ← e1, ← e2, ← e3, ← e4] at hfull
      exact hfull.symm
    have hsplit_len2 : (List.replicate 16384 (0 : UInt8)).length = 16384 := List.length_replicate
    have hsplit_len3 : ((wInit.drop (offW + 16384)).take (wb - 16384)).length = wb - 16384 :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    have hsplit_len4 : ((wInit.drop (offW + wb)).take (offV - (offW + wb))).length =
        offV - (offW + wb) :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    have hsplit_len5 : ((wInit.drop offV).take 24).length = 24 :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    rw [hsplit_all] at hm_sep
    rw [bytes_append_sep_bnd hwa_len (by
        simp only [List.length_append, hsplit_len2, hsplit_len3, hsplit_len4, hsplit_len5,
          List.length_drop]; omega)] at hm_sep
    rw [bytes_append_sep_bnd hsplit_len2 (by
        simp only [List.length_append, hsplit_len3, hsplit_len4, hsplit_len5,
          List.length_drop]; omega)] at hm_sep
    rw [bytes_append_sep_bnd hsplit_len3 (by
        simp only [List.length_append, hsplit_len4, hsplit_len5, List.length_drop]
        omega)] at hm_sep
    rw [bytes_append_sep_bnd hsplit_len4 (by
        simp only [List.length_append, hsplit_len5, List.length_drop]; omega)] at hm_sep
    rw [bytes_append_sep_bnd hsplit_len5 (by rw [List.length_drop]; omega)] at hm_sep
    simp only [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
      show offW + 16384 + (wb - 16384) = offW + wb by omega,
      show offW + wb + (offV - (offW + wb)) = offV by omega] at hm_sep
    have hreg_pre : region workPtr offW (wCanon.take offW |>.At workPtr) :=
      ⟨wCanon.take offW, hwa_len, rfl⟩
    have hreg_wb : region (b2 + 16384#64) (wb - 16384)
        (((wInit.drop (offW + 16384)).take (wb - 16384)).At
          (workPtr + BitVec.ofNat 64 (offW + 16384))) := by
      have ha : b2 + 16384#64 = workPtr + BitVec.ofNat 64 (offW + 16384) :=
        LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr offW 16384
      rw [ha]; exact ⟨_, hsplit_len3, rfl⟩
    have hreg_gap1 : region b3 (offV - (offW + wb))
        (((wInit.drop (offW + wb)).take (offV - (offW + wb))).At
          (workPtr + BitVec.ofNat 64 (offW + wb))) := by
      have ha : b3 = workPtr + BitVec.ofNat 64 (offW + wb) :=
        LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr offW wb
      rw [ha]; exact ⟨_, hsplit_len4, rfl⟩
    have hreg_tail : region (vmCtx + 24#64) (wInit.length - (offV + 24))
        ((wInit.drop (offV + 24)).At (workPtr + BitVec.ofNat 64 (offV + 24))) := by
      have ha : vmCtx + 24#64 = workPtr + BitVec.ofNat 64 (offV + 24) :=
        LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr offV 24
      rw [ha]; exact ⟨_, by rw [List.length_drop], rfl⟩
    have hvm_cells :
        Eq (((wInit.drop offV).take 24).At vmCtx) =
          (cell64 vmCtx b2 ⋆ cell64 (vmCtx + 8#64) (BitVec.ofNat 64 wb) ⋆
            cell64 (vmCtx + 16#64) (BitVec.ofNat 64 wb)) := by
      have hvm' : (wInit.drop offV).take 24 =
          Int.toBytes 8 b2.toInt ++ Int.toBytes 8 (BitVec.ofNat 64 wb).toInt ++
          Int.toBytes 8 (BitVec.ofNat 64 wb).toInt := by
        have hwb_toInt : (BitVec.ofNat 64 wb).toInt = (wb : Int) := by
          unfold BitVec.toInt
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          split <;> omega
        rw [hvm_eq, hka_eq, hwb_toInt]
      rw [hvm', Mem.At_append_sep _ _ vmCtx (by simp [Int.toBytes_length]),
        Mem.At_append_sep _ _ vmCtx (by simp [Int.toBytes_length])]
      simp only [List.length_append, Int.toBytes_length]
      rw [show vmCtx + BitVec.ofNat 64 (8 + 8) = vmCtx + 16#64 from rfl]
      rfl
    have h2 : (bytes inPtr cnfBytes ⋆
        (Eq ((wCanon.take offW).At workPtr) ⋆
         Eq ((List.replicate 16384 0).At b2) ⋆
         Eq (((wInit.drop (offW + 16384)).take (wb - 16384)).At (b2 + 16384#64)) ⋆
         Eq (((wInit.drop (offW + wb)).take (offV - (offW + wb))).At b3) ⋆
         Eq (((wInit.drop offV).take 24).At vmCtx) ⋆
         Eq ((wInit.drop (offV + 24)).At (vmCtx + 24#64)))) m₂ := by
      have hsub1 : workPtr + BitVec.ofNat 64 offW = b2 := rfl
      have hsub2 : workPtr + BitVec.ofNat 64 (offW + 16384) = b2 + 16384#64 :=
        (LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr offW 16384).symm
      have hsub3 : workPtr + BitVec.ofNat 64 (offW + wb) = b3 :=
        (LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr offW wb).symm
      have hsub4 : workPtr + BitVec.ofNat 64 offV = vmCtx := rfl
      have hsub5 : workPtr + BitVec.ofNat 64 (offV + 24) = vmCtx + 24#64 :=
        (LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr offV 24).symm
      rw [hsub1, hsub2, hsub3, hsub4, hsub5] at hm_sep
      framecalc using hm_sep
    rw [hvm_cells] at h2
    have h_wb_eq : (BitVec.ofNat 64 wb).toNat = wb := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hreg_all :
        (cell64 vmCtx b2 ⋆ cell64 (vmCtx + 8#64) (BitVec.ofNat 64 wb) ⋆
         cell64 (vmCtx + 16#64) (BitVec.ofNat 64 wb) ⋆
         region b2 16384 ⋆ region (b2 + 16384#64) (wb - 16384) ⋆
         bytes inPtr cnfBytes ⋆ region workPtr offW ⋆
         region b3 (offV - (offW + wb)) ⋆
         region (vmCtx + 24#64) (wInit.length - (offV + 24))) m₂ := by
      framecalc using h2
    have hsplit_wb : region b2 wb = (region b2 16384 ⋆ region (b2 + 16384#64) (wb - 16384)) := by
      have hr := region_split (a := b2) (n1 := 16384) (n2 := wb - 16384) (by
        have hb2_nat : b2.toNat = workPtr.toNat + offW := by
          dsimp only [b2]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega)
      rwa [show 16384 + (wb - 16384) = wb by omega] at hr
    rw [h_wb_eq, hsplit_wb]
    have hfun : (fun hm =>
        (bytes inPtr cnfBytes ⋆ region workPtr offW ⋆
          (region b3 (offV - (offW + wb)) ⋆
           region (vmCtx + 24#64) (wInit.length - (offV + 24)))) hm) =
        (bytes inPtr cnfBytes ⋆ region workPtr offW ⋆
          (region b3 (offV - (offW + wb)) ⋆
           region (vmCtx + 24#64) (wInit.length - (offV + 24)))) := rfl
    rw [hfun]
    framecalc using hreg_all

theorem fnMem_fixedBytes_bnd {topoMod : Module} :
    Src.Internal.fns[2] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (by unfold kissat40Fns; simp [List.getElem_mem])

private theorem fnInitWorkspace_mem_internal_c : fnInitWorkspace ∈ Src.Internal.fns := by
  have : fnInitWorkspace = Src.Internal.fns[11] := rfl
  rw [this]; exact List.getElem_mem _

theorem fnMem_initWorkspace_bnd {topoMod : Module} :
    fnInitWorkspace ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (by unfold kissat40Fns; simp [fnInitWorkspace_mem_internal_c])

theorem fullEnv_has_fixed_bytes :
    fullEnv.Has "kissat_fixed_bytes" Spec.Internal.kissatFixedBytesSpec :=
  Env.Sat.has fullEnv_sat_internal
    (e := ⟨"kissat_fixed_bytes", [i64], [i64], Spec.Internal.kissatFixedBytesSpec, true⟩)
    (by simp [Spec.Internal.fullSpecs]) Spec.Internal.kissatFixedBytesSpec_xfree

theorem fullEnv_has_parse_header :
    fullEnv.Has "kissat_parse_header" Kissat.Spec.Dimacs.kissatParseHeaderSpec := by
  have hSat : fullEnv.Sat Proofs.Full.fullSpecs := Env.Sat.ofTable fullSpecs_nodup (fun _ h => h)
  have hmem : (⟨"kissat_parse_header", [i64, i64, i64], [.bool],
      Kissat.Spec.Dimacs.kissatParseHeaderSpec, true⟩ : SpecEntry) ∈ Proofs.Full.fullSpecs := by
    simp only [Proofs.Full.fullSpecs, fullLeafSpecs,
      Kissat.Proofs.FullLeaf.prePropLeafSpecs, List.mem_append,
      Kissat.Spec.Dimacs.mem_kissat_parse_header, true_or, or_true]
  exact Env.Sat.has hSat hmem Kissat.Spec.Dimacs.kissatParseHeaderSpec_xfree

theorem vibesat_solve_bytes_wasm_ne0_implies_init_ne0 {wm : WModule} {topoMod : Module}
    {wf : WFunc} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel vmCtx : BitVec 64} {cnfBytes : List UInt8} {ka : Nat} {m : Mem 64}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length ka) (hka : 3456 ≤ ka) (hfl0 : fuel ≠ 0#64)
    (hret : (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
      m).1.1 ≠ 0#64) :
    (detOutcome kissatModule fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ())
      m).1.1 ≠ 0#64 := by
  have hModOk := runEnv_vibesat_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    hnd hops_g
  let argsW : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
  have hex : ∃ f_sb r_sb m_sb,
      interpFn (vibesatLinkedMod topoMod) f_sb fnVibesatSolveBytesWasm argsW m = .ok r_sb m_sb := by
    by_cases he : ∃ f_sb r_sb m_sb,
        interpFn (vibesatLinkedMod topoMod) f_sb fnVibesatSolveBytesWasm argsW m = .ok r_sb m_sb
    · exact he
    · exfalso; apply hret
      dsimp only [detOutcome]
      split
      · exact absurd ‹_› he
      · rfl
  obtain ⟨f_sb, r_sb, m_sb, hrun_sb⟩ := hex
  have hr_sb_eq : r_sb.1 =
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm argsW m).1.1 := by
    rw [detOutcome_eq_of_interpFn hrun_sb]
  have hwp_sb :
      Func.wp (Env.ofModule (vibesatLinkedMod topoMod) (runEnv (vibesatLinkedMod topoMod)))
      vibesat_solve_bytes_wasm_body
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m
      (fun r _ => r = r_sb) (fun _ _ _ _ => False) :=
    hModOk.ofModule.wp_mem (fnVibesatSolveBytesWasm_mem (topoMod := topoMod))
      (runEnv_vibesat_call_intro hModOk.nodup (fnVibesatSolveBytesWasm_mem (topoMod := topoMod))
        hrun_sb rfl)
  unfold Func.wp vibesat_solve_bytes_wasm_body at hwp_sb
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  have hf_ty : Ty.hasFloat i64 = false := rfl
  have h_if : ∀ {A : Prop}, (if false then False else A) = A := fun {_} => rfl
  have hfl_b : (fuel == 0#64) = false := beq_false_of_ne hfl0
  have hcb : (inPtr == 0#64) = false := beq_false_of_ne hbuf.inNe0
  have hwb : (workPtr == 0#64) = false := beq_false_of_ne hbuf.workNe0
  have hc_ov : ((~~~(0 : BitVec 64) - inPtr).ult (BitVec.ofNat 64 cnfBytes.length)) = false :=
    bv64_ugt_sub_allOnes_false inPtr _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit_c)
  have hw_ov : ((~~~(0 : BitVec 64) - workPtr).ult (BitVec.ofNat 64 ka)) = false :=
    bv64_ugt_sub_allOnes_false workPtr _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit_w)
  have hpad0 : (8 - (workPtr &&& 7)) &&& 7 = 0 :=
    bv64_mod8_0 (by have := hbuf.workAlign64; omega)
  have hka_lt : (BitVec.ofNat 64 ka).ult (0#64 + 3456#64) = false :=
    bv64_ult_const_false (by omega) (by decide : 3456 < 2 ^ 64) hka
  repeat (first
    | rw [LeanQbe.T.op1_eq_mk] at hwp_sb | rw [LeanQbe.T.op2_eq_mk] at hwp_sb
    | rw [LeanQbe.T.wp_let_cmp_eq] at hwp_sb | rw [LeanQbe.T.wp_let_not_eq] at hwp_sb
    | rw [LeanQbe.T.wp_let_sub_eq] at hwp_sb | rw [LeanQbe.T.wp_let_and_eq] at hwp_sb
    | rw [LeanQbe.T.wp_let_add_eq] at hwp_sb | rw [hf_ty, h_if] at hwp_sb | rw [cast_eq] at hwp_sb)
  dsimp only [LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.OpCode.wp, LeanQbe.T.vals_cons,
    LeanQbe.T.vals_nil, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Ty.hasFloat,
    Bool.false_eq_true, ite_false, LeanQbe.T.lift1, LeanQbe.T.lift2, LeanQbe.T.liftCmp,
    LeanQbe.T.CmpOp.evalBits] at hwp_sb
  have hwp_1 := hwp_sb.2 hfl_b
  have hwp_2 := hwp_1.2 hcb
  have hwp_3 := hwp_2.2 hwb
  have hwp_4 := hwp_3.2 hc_ov
  have hwp_5 := hwp_4.2 hw_ov
  have hlt_a : ((BitVec.ofNat 64 ka).ult ((8 - (workPtr &&& 7) &&& 7) + 3456)) = false := by
    rw [hpad0, show (0 : BitVec 64) + 3456 = 3456 from rfl]; exact hka_lt
  have hwp_6 := hwp_5.2 hlt_a
  rw [hpad0, show workPtr + (0 : BitVec 64) = workPtr from BitVec.add_zero _,
    show BitVec.ofNat 64 ka - (0 : BitVec 64) = BitVec.ofNat 64 ka from BitVec.sub_zero _] at hwp_6
  obtain ⟨_, _, hcall_iw, hcont_iw, _⟩ := hwp_6
  rcases hcall_iw with ⟨_, fn_iw, f_iw, res_iw, hlu, hrun_iw, hne_iw, hok_iw⟩
  have hlk_iw : lookupFn (vibesatLinkedMod topoMod) "kissat_init_workspace"
      [i64, i64, i64, i64, i64] [i64] = some fnInitWorkspace.body :=
    lookupFn_of_mem hModOk.nodup fnMem_initWorkspace_bnd
  rw [hlk_iw] at hlu
  cases hlu
  change interpFn (vibesatLinkedMod topoMod) f_iw fnInitWorkspace _ m = res_iw at hrun_iw
  cases res_iw with
  | outOfFuel => exact absurd rfl hne_iw
  | ub => exact False.elim hok_iw
  | exit sym eargs m' =>
    have hf_ok : (vibesatLinkedMod topoMod).fns.all
        (fun fn => (reifyFunc fn.body).noExit) = true :=
      List.all_eq_true.mpr (hModOk.fns_noExit rfl)
    exact False.elim (interpFlat_ne_exit (fun fn hfn => List.all_eq_true.mp hf_ok fn hfn)
      f_iw [] (pushTup _ []) (reifyFunc fnInitWorkspace.body) m
      (List.all_eq_true.mp hf_ok fnInitWorkspace fnMem_initWorkspace_bnd)
      (fun _ hp => nomatch hp) sym eargs m' hrun_iw)
  | ok r_iw m_iw =>
    have hiw_k := interpFn_vibesat_to_kissat40 hnd
      (by unfold kissat40Fns; simp [fnInitWorkspace_mem_internal_c])
      hrun_iw
    rw [detOutcome_eq_of_interpFn hiw_k]
    intro hr0
    have hr0' : r_iw = (0#64, ()) := Prod.ext hr0 rfl
    subst hr0'
    have hcont := hcont_iw (0#64, ()) m_iw hok_iw
    dsimp only [LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.OpCode.wp, LeanQbe.T.vals_cons,
      LeanQbe.T.vals_nil, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Ty.hasFloat,
      Bool.false_eq_true, ite_false, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits] at hcont
    have h0 := hcont.1 (by simp)
    change (0#64, ()) = r_sb at h0
    rw [← congrArg Prod.fst h0] at hr_sb_eq
    exact hret hr_sb_eq.symm

theorem vibesat_wasm_run_of_inv {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true)
    {carve : Bool} {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {m : Mem 64}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hsh : VibesatCarveShape carve wlen)
    (hm_inv : if carve then
      WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
        (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen))
        (BitVec.ofNat 64 (vibesatWasmBytes wlen)) (BitVec.ofNat 64 (vibesatWasmBytes wlen))
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wlen) ⋆
          (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
            BitVec.ofNat 64 (vibesatWasmBytes wlen))
            (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
          region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
            (wlen - (vibesatVmBaseOff wlen + 24)))) hm) m
    else
      WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes wlen ⋆ emp) hm) m) :
    let ka := if carve then vibesatWasmMemOff wlen else wlen
    let vmCtx := if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) else 0#64
    let resW := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m
    (∃ f_w, interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m =
      .ok resW.1 resW.2) ∧
    ∃ wOut : List UInt8, wOut.length = wlen ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) resW.2 := by
  intro ka vmCtx resW
  have hFull := vibesatFullModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  have hsb_mem : (⟨"vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64],
      vibesatSolveBytesWasmSpec, true⟩ : SpecEntry) ∈ vibesatHostTable :=
    List.mem_append_left _ (List.mem_append_right _ (by simp [Vibesat.Spec.Search.specs]))
  have hka_le : ka ≤ wlen := by
    cases hcarve : carve <;> simp only [ka, hcarve, Bool.false_eq_true, ↓reduceIte]
    · exact Nat.le_refl _
    · have hs := hsh.2 hcarve; have hvm := vibesatVmBaseOff_bounds hs.1; omega
  have hPre_ka : SolveBytesPre inPtr (BitVec.ofNat 64 cnfBytes.length) workPtr
      (BitVec.ofNat 64 ka) cnfBytes ka :=
    ⟨rfl, rfl, hbuf.in_fit, by have := hbuf.work_fit; omega⟩
  have hwp : vibesatFullEnv topoMod "vibesat_solve_bytes_wasm"
      [i64, i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m
      (fun _ m' => ∃ wOut : List UInt8, wOut.length = wlen ∧
        (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m')
      (fun _ _ _ _ => False) := by
    refine vibesatHostEnv_le_full topoMod _ _ _ _ _ _ _
      (Env.ofTable_of_mem hsb_mem vibesatHostTable_nodup ?_)
    cases hcarve : carve
    · simp only [ka, vmCtx, hcarve, Bool.false_eq_true, ↓reduceIte] at hm_inv hPre_ka ⊢
      exact ⟨cnfBytes, wlen, 0#64, 0#64, 0#64, emp, hPre_ka,
        by simp only [WasmMemInv, Bool.false_eq_true, ↓reduceIte] at hm_inv ⊢; exact hm_inv,
        fun _ memLen' m' _ _ hm' =>
          vibesat_wasmMemInv_recombine hbuf.work_fit (hcarve ▸ hsh) (carve := false)
            (memLen' := 0#64) (by simpa [WasmMemInv] using hm')⟩
    · simp only [ka, vmCtx, hcarve, ↓reduceIte] at hm_inv hPre_ka ⊢
      have hb : (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) != 0#64) = true := by
        have hs := hsh.2 hcarve; have hvm := vibesatVmBaseOff_bounds hs.1
        rw [bne_iff_ne]; intro h0
        have hn := congrArg BitVec.toNat h0
        have hwfit := hbuf.work_fit
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hn
        change _ = 0 at hn; omega
      exact ⟨cnfBytes, vibesatWasmMemOff wlen,
        workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen),
        BitVec.ofNat 64 (vibesatWasmBytes wlen), BitVec.ofNat 64 (vibesatWasmBytes wlen),
        region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
          BitVec.ofNat 64 (vibesatWasmBytes wlen))
          (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
        region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
          (wlen - (vibesatVmBaseOff wlen + 24)),
        hPre_ka, by dsimp only [WasmMemInv] at hm_inv ⊢; rw [hb]; exact hm_inv,
        fun _ memLen' m' _ _ hm' =>
          vibesat_wasmMemInv_recombine hbuf.work_fit (hcarve ▸ hsh) (carve := true)
            (by dsimp only [WasmMemInv] at hm' ⊢; rw [hb] at hm'; exact hm')⟩
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨hw, f_w, hrun⟩ :=
    detOutcome_spec hFull rfl (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hwp
  exact ⟨⟨f_w, hrun⟩, hw⟩

end

end LeanQbe.T.Examples.Vibesat.DetReloc
