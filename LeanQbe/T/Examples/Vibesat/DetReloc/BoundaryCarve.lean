/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryCanon
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Search.CarveStages
import LeanQbe.T.Examples.Kissat.Spec.Dimacs
import LeanQbe.T.Examples.Kissat.Spec.Internal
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

private theorem nat_mul_div_le_self (n d : Nat) : (n / d) * d ≤ n := by
  rw [Nat.mul_comm]; exact Nat.mul_div_le n d

private theorem mod_dvd_zero {a m n : Nat} (h : a % (m * n) = 0) : a % n = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left n m) (Nat.dvd_of_mod_eq_zero h))

private theorem div_mul_add_of_mod0 {a b d : Nat} (hd : 0 < d) (hm : a % d = 0) :
    ((a + b) / d) * d = a + (b / d) * d := by
  have ha : d * (a / d) = a := by
    have h := Nat.div_add_mod a d
    rw [hm, Nat.add_zero] at h; exact h
  calc ((a + b) / d) * d = ((d * (a / d) + b) / d) * d := by rw [ha]
    _ = (a / d + b / d) * d := by rw [Nat.mul_add_div hd]
    _ = a + (b / d) * d := by rw [Nat.add_mul, Nat.mul_comm (a / d) d, ha]

private theorem bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv64_add_ofNat_toNat {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h),
    Nat.mod_eq_of_lt h]

private theorem bv64_ofNat_add_eq {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    BitVec.ofNat 64 (a.toNat + n) = a + BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat h, bv64_add_ofNat_toNat h])

private theorem bv64_sub_toNat_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem bv64_ofNat_toInt {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  have hlt : n < 2 ^ 64 := Nat.lt_trans h (by decide)
  have h2 : 2 * n < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
  unfold BitVec.toInt
  rw [bv64_ofNat_toNat hlt, ite_eq_left h2]

private theorem bv64_ugt_sub_allOnes_of_fit {a : BitVec 64} {n : Nat}
    (h : a.toNat + n < 2 ^ 64) :
    (~~~(0 : BitVec 64) - a).ult (BitVec.ofNat 64 n) = false :=
  bv64_ugt_sub_allOnes_false a _
    (by rw [bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)]; exact h)

private theorem bv64_add_ofNat_ne_zero {a : BitVec 64} {n : Nat}
    (hpos : 0 < n) (hfit : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n != 0#64) = true := by
  rw [bne_iff_ne]; intro h0
  have hn := congrArg BitVec.toNat h0
  rw [bv64_add_ofNat_toNat hfit] at hn
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hpos (Nat.le_add_left _ _)) hn

private theorem bytes_drop_split {b : BitVec 64} {xs : List UInt8} {off n : Nat}
    (hle : off + n ≤ xs.length) (hfit : xs.length ≤ 2 ^ 64) :
    bytes b (xs.drop off) =
      (bytes b ((xs.drop off).take n) ⋆ bytes (b + BitVec.ofNat 64 n) (xs.drop (off + n))) := by
  have hlen : ((xs.drop off).take n).length = n :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hle)
  have hcat : (xs.drop off).take n ++ xs.drop (off + n) = xs.drop off := by
    rw [← List.drop_drop]; exact List.take_append_drop n (xs.drop off)
  have hmem := Mem.At_append_sep ((xs.drop off).take n) (xs.drop (off + n)) b (by
    rw [← List.length_append, hcat, List.length_drop]
    exact Nat.le_trans (Nat.sub_le _ _) hfit)
  calc bytes b (xs.drop off)
      = bytes b ((xs.drop off).take n ++ xs.drop (off + n)) := by rw [hcat]
    _ = (bytes b ((xs.drop off).take n) ⋆ bytes (b + BitVec.ofNat 64 n) (xs.drop (off + n))) := by
        change Eq (((xs.drop off).take n ++ xs.drop (off + n)).At b) = _
        rw [hmem, hlen]; rfl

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
    exact Nat.le_trans (Nat.min_le_right _ _)
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (nat_mul_div_le_self (wlen / 4) 65536) (Nat.le_max_right _ _)⟩)
  have hlt_max : 68992 + max 524288 (wlen / 4) + 63 < wlen := by
    by_cases hm : 524288 ≤ wlen / 4
    · rw [Nat.max_eq_right hm]
      have hq : 262144 ≤ wlen / 4 := Nat.div_le_div_right (c := 4) h1m
      have h3q : 69055 < 3 * (wlen / 4) :=
        Nat.lt_of_lt_of_le (by decide : 69055 < 3 * 262144) (Nat.mul_le_mul_left 3 hq)
      have h4q : 3 * (wlen / 4) + wlen / 4 ≤ wlen := by
        rw [← Nat.succ_mul]; exact Nat.mul_div_le wlen 4
      rw [Nat.add_right_comm]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h3q _) h4q
    · rw [Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hm))]
      exact Nat.lt_of_lt_of_le (by decide : 68992 + 524288 + 63 < 1048576) h1m
  have h1 : 68992 + vibesatWasmBytes wlen < vibesatVmBaseOff wlen :=
    Nat.lt_of_lt_of_le
      (Nat.lt_sub_of_add_lt
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hwb _) _) hlt_max))
      hvm.2.1
  have h2 : 68992 ≤ vibesatWasmMemOff wlen := by
    unfold vibesatWasmMemOff
    exact Nat.mul_le_mul_right 16
      ((Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
        (Nat.le_sub_of_add_le (a := 4312 * 16) (Nat.le_of_lt h1)))
  have h3 : vibesatWasmMemOff wlen + vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen :=
    Nat.add_le_of_le_sub (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt h1))
      (nat_mul_div_le_self (vibesatVmBaseOff wlen - vibesatWasmBytes wlen) 16)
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
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      calc 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1 + 1) - 1 := by
            rw [Nat.pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
        _ = 2 * (2 ^ k - 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]; rfl
    rw [hpow]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.add_mod, Nat.mul_mod_right]; rfl
    | succ i =>
      rw [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2), Nat.add_zero, ih i,
        decide_eq_decide.mpr Nat.succ_lt_succ_iff]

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
  · rw [decide_eq_true hik, decide_eq_false (Nat.not_le_of_gt hik),
      Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_false]
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    rw [decide_eq_false hik, decide_eq_true hki, Nat.testBit_shiftRight, Nat.add_sub_of_le hki,
      Bool.and_false, Bool.not_false, Bool.and_true, Bool.true_and, Bool.true_and]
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
  have hw_lt : wlen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwfit
  have hav : avail.toNat = wlen := bv64_ofNat_toNat hw_lt
  have hba_nat : (base + avail).toNat = workPtr.toNat + wlen := bv64_add_ofNat_toNat hwfit
  have h32_le : 32 ≤ wlen := Nat.le_trans (by decide : 32 ≤ 1048576) h1m
  have hsub32 : ((base + avail) - 32#64).toNat = workPtr.toNat + (wlen - 32) := by
    rw [bv64_sub_toNat_of_le (by rw [hba_nat]; exact Nat.le_trans h32_le (Nat.le_add_left _ _)),
      hba_nat]
    exact Nat.add_sub_assoc h32_le workPtr.toNat
  have hvm_b := vibesatVmBaseOff_bounds h1m
  have hvm_le_w : vibesatVmBaseOff wlen ≤ wlen := Nat.le_trans (Nat.le_add_right _ 32) hvm_b.2.2.1
  have hvm_fit : workPtr.toNat + vibesatVmBaseOff wlen < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hvm_le_w _) hwfit
  have hvm_eq : vmCtx = workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) := by
    have hm := bv64_and_not_pow2_sub_one (k := 5) (by decide) ((base + avail) - 32#64)
    rw [show (2 ^ 5 : Nat) = 32 by decide] at hm
    change vmCtx = _ at hm
    rw [hm, hsub32, div_mul_add_of_mod0 (by decide) (mod_dvd_zero (m := 2) (n := 32) hdiv64)]
    exact bv64_ofNat_add_eq hvm_fit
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
  have hmem0_le : ((wlen / 4) / 65536) * 65536 ≤ wlen :=
    Nat.le_trans (nat_mul_div_le_self (wlen / 4) 65536) (Nat.div_le_self wlen 4)
  have hmem0_nat : mem0.toNat = ((wlen / 4) / 65536) * 65536 := by
    rw [hmem0_eq]; exact bv64_ofNat_toNat (Nat.lt_of_le_of_lt hmem0_le hw_lt)
  have hwb_eq : wasmBytes = BitVec.ofNat 64 (vibesatWasmBytes wlen) := by
    dsimp only [wasmBytes]; unfold vibesatWasmBytes
    by_cases h1 : mem0 < 524288#64
    · have h1' : ((wlen / 4) / 65536) * 65536 < 524288 := by
        rw [BitVec.lt_def, hmem0_nat] at h1; exact h1
      rw [ite_eq_left h1, Nat.max_eq_left (Nat.le_of_lt h1'), Nat.min_eq_right (by decide)]
    · have h1' : 524288 ≤ ((wlen / 4) / 65536) * 65536 := by
        rw [BitVec.lt_def, hmem0_nat] at h1; exact Nat.le_of_not_lt h1
      rw [ite_eq_right h1, Nat.max_eq_right h1']
      by_cases h2 : 16777216#64 < mem0
      · have h2' : 16777216 < ((wlen / 4) / 65536) * 65536 := by
          rw [BitVec.lt_def, hmem0_nat] at h2; exact h2
        rw [ite_eq_left h2, Nat.min_eq_left (Nat.le_of_lt h2')]
      · have h2' : ((wlen / 4) / 65536) * 65536 ≤ 16777216 := by
          rw [BitVec.lt_def, hmem0_nat] at h2; exact Nat.le_of_not_lt h2
        rw [ite_eq_right h2, Nat.min_eq_right h2']; exact hmem0_eq
  have hwm_eq : wasmMem = workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) := by
    have hm := bv64_and_not_pow2_sub_one (k := 4) (by decide) (vmCtx - wasmBytes)
    change wasmMem = _ at hm
    rw [show (2 ^ 4 : Nat) = 16 by decide] at hm
    have hwb_b := vibesatWasmBytes_bounds wlen
    have hg := vibesatCarveGeom_of_ge h1m
    have hvm_nat : vmCtx.toNat = workPtr.toNat + vibesatVmBaseOff wlen := by
      rw [hvm_eq]; exact bv64_add_ofNat_toNat hvm_fit
    have hwb_le_vm : vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt hg.1)
    have hwb_nat : wasmBytes.toNat = vibesatWasmBytes wlen := by
      rw [hwb_eq]; exact bv64_ofNat_toNat (Nat.lt_of_le_of_lt hwb_b.2 (by decide))
    have hsub_nat : (vmCtx - wasmBytes).toNat =
        workPtr.toNat + (vibesatVmBaseOff wlen - vibesatWasmBytes wlen) := by
      rw [bv64_sub_toNat_of_le
        (by rw [hwb_nat, hvm_nat]; exact Nat.le_trans hwb_le_vm (Nat.le_add_left _ _)),
        hvm_nat, hwb_nat]
      exact Nat.add_sub_assoc hwb_le_vm workPtr.toNat
    have hwm_fit : workPtr.toNat + vibesatWasmMemOff wlen < 2 ^ 64 :=
      Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) hg.2.2) _) hvm_fit
    rw [hm, hsub_nat, div_mul_add_of_mod0 (by decide) (mod_dvd_zero (m := 4) (n := 16) hdiv64)]
    exact bv64_ofNat_add_eq hwm_fit
  exact ⟨hvm_eq, hwb_eq, hwm_eq⟩

@[expose] def spliceBytes (xs : List UInt8) (off : Nat) (patch : List UInt8) : List UInt8 :=
  xs.take off ++ patch ++ xs.drop (off + patch.length)

theorem spliceBytes_length {xs patch : List UInt8} {off : Nat}
    (hle : off + patch.length ≤ xs.length) :
    (spliceBytes xs off patch).length = xs.length := by
  have ho : off ≤ xs.length := Nat.le_trans (Nat.le_add_right _ _) hle
  simp only [spliceBytes, List.length_append, List.length_take_of_le ho, List.length_drop]
  exact Nat.add_sub_of_le hle

theorem spliceBytes_get?_lt {xs patch : List UInt8} {off i : Nat}
    (ho : off ≤ xs.length) (hi : i < off) :
    (spliceBytes xs off patch)[i]? = xs[i]? := by
  have htk : (xs.take off).length = off := List.length_take_of_le ho
  dsimp only [spliceBytes]
  rw [List.getElem?_append_left
    (by rw [List.length_append, htk]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)),
    List.getElem?_append_left (by rw [htk]; exact hi), List.getElem?_take_of_lt hi]

theorem spliceBytes_get?_mid {xs patch : List UInt8} {off i : Nat}
    (ho : off ≤ xs.length) (h1 : off ≤ i) (h2 : i < off + patch.length) :
    (spliceBytes xs off patch)[i]? = patch[i - off]? := by
  have htk : (xs.take off).length = off := List.length_take_of_le ho
  dsimp only [spliceBytes]
  rw [List.getElem?_append_left (by rw [List.length_append, htk]; exact h2),
    List.getElem?_append_right (by rw [htk]; exact h1), htk]

theorem spliceBytes_get?_ge {xs patch : List UInt8} {off i : Nat}
    (ho : off + patch.length ≤ xs.length) (hge : off + patch.length ≤ i) :
    (spliceBytes xs off patch)[i]? = xs[i]? := by
  have htk : (xs.take off).length = off :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) ho)
  dsimp only [spliceBytes]
  rw [List.getElem?_append_right (by rw [List.length_append, htk]; exact hge),
    List.length_append, htk, List.getElem?_drop, Nat.add_sub_of_le hge]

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
  have h1 : (xs.take off).length = off :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hle)
  have h2 : (xs.take off ++ patch).length = off + patch.length := by
    rw [List.length_append, h1]
  have hxs_le : xs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  dsimp only [spliceBytes]
  rw [bytes_append_sep_bnd h2 (by rw [h2, List.length_drop, Nat.add_sub_of_le hle]; exact hxs_le),
    bytes_append_sep_bnd h1 (by rw [h1]; exact Nat.le_trans hle hxs_le), sep_assoc]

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
    rw [show wCanon = _ from rfl, List.length_append, hwpre_l, List.length_drop]
    exact Nat.add_sub_of_le hle
  have hdj_m : (cnfBytes.At inPtr).inter (wCanon.At workPtr) = ∅ :=
    bytes_At_inter_empty hbuf.in_fit (hw_len ▸ hwfit) (hw_len ▸ hdj)
  have hm_sep : (bytes inPtr cnfBytes ⋆ bytes workPtr wCanon) m₂ :=
    sep_iff.mpr ⟨_, _, rfl, hdj_m, rfl, rfl⟩
  cases hc : carve
  · simp only [Bool.false_eq_true, ↓reduceIte, WasmMemInv, sep_emp, Solver.solveBytesMem]
    exact sep_mono_r (fun _ h => ⟨wCanon, hw_len, h.symm⟩) hm_sep
  · have hlt : ka < wInit.length := decide_eq_true_eq.mp hc
    rcases hcarve_true hlt with ⟨hsh, hka_eq, _, hvm_eq⟩
    have hs := hsh.2 rfl
    have hg := vibesatCarveGeom_of_ge hs.1
    have hvm := vibesatVmBaseOff_bounds hs.1
    have hwb_b := vibesatWasmBytes_bounds wInit.length
    simp only [↓reduceIte, WasmMemInv, Solver.solveBytesMem]
    refine ⟨Nat.le_refl _, ?_⟩
    let offW := vibesatWasmMemOff wInit.length
    let wb := vibesatWasmBytes wInit.length
    let offV := vibesatVmBaseOff wInit.length
    let b2 := workPtr + BitVec.ofNat 64 offW
    let b3 := b2 + BitVec.ofNat 64 wb
    let vmCtx := workPtr + BitVec.ofNat 64 offV
    have hwo_le : offW + wb ≤ offV := hg.2.2
    have hoffV24_le : offV + 24 ≤ wInit.length :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) offV) hvm.2.2.1
    have hoffV_le : offV ≤ wInit.length := Nat.le_trans (Nat.le_add_right _ _) hoffV24_le
    have hoffW_wb_le : offW + wb ≤ wInit.length := Nat.le_trans hwo_le hoffV_le
    have hw_le264 : wInit.length ≤ 2 ^ 64 :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwfit)
    have heq_v : offW + wb + (offV - (offW + wb)) = offV := Nat.add_sub_of_le hwo_le
    have hwpre_offW : wPre.length = offW := hwpre_l.trans hka_eq
    have hsplit1 : bytes workPtr wCanon = (bytes workPtr wPre ⋆ bytes b2 (wInit.drop offW)) := by
      dsimp only [wCanon, b2, offW]
      rw [← hka_eq]
      exact bytes_append_sep_bnd hwpre_l (by rw [← List.length_append, hw_len]; exact hw_le264)
    have hsplit2 : bytes b2 (wInit.drop offW) =
        (bytes b2 ((wInit.drop offW).take wb) ⋆ bytes b3 (wInit.drop (offW + wb))) :=
      bytes_drop_split hoffW_wb_le hw_le264
    have hb3_gap : b3 + BitVec.ofNat 64 (offV - (offW + wb)) = vmCtx := by
      dsimp only [b3, b2, vmCtx]
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
        ← Nat.add_assoc, heq_v]
    have hsplit3 : bytes b3 (wInit.drop (offW + wb)) =
        (bytes b3 ((wInit.drop (offW + wb)).take (offV - (offW + wb))) ⋆
         bytes vmCtx (wInit.drop offV)) := by
      have h := bytes_drop_split (b := b3) (xs := wInit) (off := offW + wb)
        (n := offV - (offW + wb)) (by rw [heq_v]; exact hoffV_le) hw_le264
      rw [hb3_gap, heq_v] at h; exact h
    have hsplit4 : bytes vmCtx (wInit.drop offV) =
        (bytes vmCtx ((wInit.drop offV).take 24) ⋆
          bytes (vmCtx + 24#64) (wInit.drop (offV + 24))) :=
      bytes_drop_split hoffV24_le hw_le264
    have hvm_cells :
        bytes vmCtx ((wInit.drop offV).take 24) =
          (cell64 vmCtx b2 ⋆ cell64 (vmCtx + 8#64) (BitVec.ofNat 64 wb) ⋆
            cell64 (vmCtx + 16#64) (BitVec.ofNat 64 wb)) := by
      have hwb_toInt : (BitVec.ofNat 64 wb).toInt = (wb : Int) :=
        bv64_ofNat_toInt (Nat.lt_of_le_of_lt hwb_b.2 (by decide))
      have hvm' : (wInit.drop offV).take 24 =
          Int.toBytes 8 b2.toInt ++ Int.toBytes 8 (BitVec.ofNat 64 wb).toInt ++
          Int.toBytes 8 (BitVec.ofNat 64 wb).toInt := by
        rw [hvm_eq, hka_eq, hwb_toInt]
      change Eq (((wInit.drop offV).take 24).At vmCtx) = _
      rw [hvm', Mem.At_append_sep _ _ vmCtx (by
          rw [List.length_append, Int.toBytes_length, Int.toBytes_length]; decide),
        Mem.At_append_sep _ _ vmCtx (by
          rw [Int.toBytes_length, Int.toBytes_length]; decide),
        List.length_append, Int.toBytes_length, Int.toBytes_length]
      rfl
    rw [hsplit1, hsplit2, hsplit3, hsplit4, hvm_cells] at hm_sep
    have hAt : ∀ {a : BitVec 64} {bs : List UInt8} {n : Nat},
        bs.length = n → ∀ {m}, bytes a bs m → region a n m :=
      fun hl _ h => ⟨_, hl, h.symm⟩
    have hlen_wb : ((wInit.drop offW).take wb).length = wb :=
      List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoffW_wb_le)
    have hlen_gap : ((wInit.drop (offW + wb)).take (offV - (offW + wb))).length =
        offV - (offW + wb) :=
      List.length_take_of_le
        (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' (heq_v.symm ▸ hoffV_le))
    fsep_apply [hAt hwpre_offW, hAt hlen_wb, hAt hlen_gap, hAt List.length_drop] at hm_sep
    rw [bv64_ofNat_toNat (Nat.lt_of_le_of_lt hwb_b.2 (by decide))]
    have hfun : (fun hm =>
        (bytes inPtr cnfBytes ⋆ region workPtr offW ⋆
          (region b3 (offV - (offW + wb)) ⋆
           region (vmCtx + 24#64) (wInit.length - (offV + 24)))) hm) =
        (bytes inPtr cnfBytes ⋆ region workPtr offW ⋆
          (region b3 (offV - (offW + wb)) ⋆
           region (vmCtx + 24#64) (wInit.length - (offV + 24)))) := rfl
    rw [hfun]; fperm! hm_sep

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
    (by simp [Spec.Internal.fullSpecs]) (fun _ _ _ _ _ h => h)

theorem fullEnv_has_parse_header :
    fullEnv.Has "kissat_parse_header" Kissat.Spec.Dimacs.kissatParseHeaderSpec := by
  have hSat : fullEnv.Sat Proofs.Full.fullSpecs := Env.Sat.ofTable fullSpecs_nodup (fun _ h => h)
  have hmem : (⟨"kissat_parse_header", [i64, i64, i64], [.bool],
      Kissat.Spec.Dimacs.kissatParseHeaderSpec, true⟩ : SpecEntry) ∈ Proofs.Full.fullSpecs := by
    simp only [Proofs.Full.fullSpecs, fullLeafSpecs,
      Kissat.Proofs.FullLeaf.prePropLeafSpecs, List.mem_append,
      List.mem_of_getElem? (rfl : Kissat.Spec.Dimacs.specs[5]? = some _), true_or, or_true]
  exact Env.Sat.has hSat hmem (fun _ _ _ _ _ h => h)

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
      rw [dite_eq_right he]; rfl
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
  dsimp only [Func.wp, vibesat_solve_bytes_wasm_body] at hwp_sb
  have hfl_b : (fuel == 0#64) = false := beq_false_of_ne hfl0
  have hcb : (inPtr == 0#64) = false := beq_false_of_ne hbuf.inNe0
  have hwb : (workPtr == 0#64) = false := beq_false_of_ne hbuf.workNe0
  have hc_ov : ((~~~(0 : BitVec 64) - inPtr).ult (BitVec.ofNat 64 cnfBytes.length)) = false :=
    bv64_ugt_sub_allOnes_of_fit hbuf.in_fit
  have hw_ov : ((~~~(0 : BitVec 64) - workPtr).ult (BitVec.ofNat 64 ka)) = false :=
    bv64_ugt_sub_allOnes_of_fit hbuf.work_fit
  have hpad0 : (8 - (workPtr &&& 7)) &&& 7 = 0 :=
    bv64_mod8_0 (mod_dvd_zero (m := 8) (n := 8) hbuf.workAlign64)
  have hka_lt : (BitVec.ofNat 64 ka).ult (0#64 + 3456#64) = false :=
    bv64_ult_const_false (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbuf.work_fit)
      (by decide : 3456 < 2 ^ 64) hka
  have hlt_a : ((BitVec.ofNat 64 ka).ult ((8 - (workPtr &&& 7) &&& 7) + 3456)) = false := by
    rw [hpad0, show (0 : BitVec 64) + 3456 = 3456 from rfl]; exact hka_lt
  have hwp_6 := (((((hwp_sb.2 hfl_b).2 hcb).2 hwb).2 hc_ov).2 hw_ov).2 hlt_a
  obtain ⟨_, _, hcall_iw, hcont_iw, _⟩ := hwp_6
  rcases hcall_iw with ⟨_, fn_iw, f_iw, res_iw, hlu, hrun_iw, hne_iw, hok_iw⟩
  have hlk_iw : lookupFn (vibesatLinkedMod topoMod) "kissat_init_workspace"
      [i64, i64, i64, i64, i64] [i64] = some fnInitWorkspace.body :=
    lookupFn_of_mem hModOk.nodup fnMem_initWorkspace_bnd
  rw [hlk_iw] at hlu
  cases hlu
  dsimp only [vals_cons, vals_nil, Arg.val, lift2, lift1] at hrun_iw
  rw [hpad0, show workPtr + (0 : BitVec 64) = workPtr from BitVec.add_zero _,
    show BitVec.ofNat 64 ka - (0 : BitVec 64) = BitVec.ofNat 64 ka
      from BitVec.sub_zero _] at hrun_iw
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
    have h0 : (0#64, ()) = r_sb := (hcont_iw (0#64, ()) m_iw hok_iw).1 rfl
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
    · have hs := hsh.2 hcarve; have hvm := vibesatVmBaseOff_bounds hs.1
      exact Nat.le_trans hs.2.2 (Nat.le_trans (Nat.le_add_right _ 32) hvm.2.2.1)
  have hPre_ka : SolveBytesPre inPtr (BitVec.ofNat 64 cnfBytes.length) workPtr
      (BitVec.ofNat 64 ka) cnfBytes ka :=
    ⟨rfl, rfl, hbuf.in_fit, Nat.lt_of_le_of_lt (Nat.add_le_add_left hka_le _) hbuf.work_fit⟩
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
        exact bv64_add_ofNat_ne_zero
          (Nat.lt_of_lt_of_le (by decide : 0 < 3456) hvm.1)
          (Nat.lt_of_le_of_lt
            (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 32) hvm.2.2.1) _)
            hbuf.work_fit)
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
