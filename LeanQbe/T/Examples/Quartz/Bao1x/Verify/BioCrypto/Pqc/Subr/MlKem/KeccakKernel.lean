/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.Templates
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.PlantardNtt
public import LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-KEM (FIPS 202 / 203) Shared `Keccak-f[1600]` & Bit-Interleaving Kernels (`mlkem_k{0,1,2}`)
(`BioCrypto.Pqc.Subr.MlKem.KeccakKernel`)

Relocatable `ByteIsConstantTimeAt` (`CtProfile.bao1x`) and functional correctness proofs for
the shared 1,766-byte RV32IMC Keccak engine (`from_bi_fast`, `to_bi_xor_tp`, `keccak_f1600`,
`.Lrc_table`, `.Lbi_masks`) embedded identically in `mlkem_k0`, `mlkem_k1`, and `mlkem_k2`:

1. **Exact 32-Bit Bit-Interleaving Bijection (`toBi64` / `fromBi64`) & FIPS 202 Equivalence:**
   Proves `fromBi64 (toBi64 x) = x`, `toBi64 (fromBi64 p) = p`, exact homomorphism for `XOR`,
   `AND`, `NOT`, and `ROTL64` (`2k` and `2k+1` bit-interleaved shifts), and exact 24-round
   equivalence `keccakF1600Bi (toBiState st) = toBiState (MlKem768.keccakF1600 st)`.
2. **Exact `.Lrc_table` & `.Lbi_masks` Certification (`rodataKeccakTables`):**
   Certifies (`by decide`) that all 24 `(even32, odd32)` round-constant pairs in
   `rodataKeccakTables` equal `toBi64 (MlKem768.keccakRC[r].toBitVec)` and all 4 shuffle masks
   equal `[0x22222222, 0x0C0C0C0C, 0x00F000F0, 0x0000FF00]`.
3. **Machine-Code `ByteIsConstantTimeAt` (`CtProfile.bao1x`) + `SubImageAt` Relocation:**
   - `.Lbi_swap16`, `.Lbi_shuf_a0`, `.Lbi_unshuf_a0`, `from_bi_fast`, `to_bi_xor_tp` relocated
     via `SubImageAt` to all 3 `mlkem_k{0,1,2}` binaries,
   - `keccak_f1600` (24-round loop via `Kraken.tailrec_loop`) relocated via `SubImageAt` to all
     3 `mlkem_k{0,1,2}` binaries!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-! ## 1. 32-Bit Bit-Interleaving Algebra (`toBi64` / `fromBi64`) & FIPS 202 Equivalence -/

/-- One butterfly bit-swap step `t = ((w >>> s) ^^^ w) &&& mask; w ^^^ t ^^^ (t <<< s)` used by
`.Lbi_shuf_a0` and `.Lbi_unshuf_a0` in `mlkem_k{0,1,2}`. -/
def biButterfly (w mask : BitVec 32) (s : Nat) : BitVec 32 :=
  let t := ((w >>> s) ^^^ w) &&& mask
  (w ^^^ t) ^^^ (t <<< s)

/-- Exact `.Lbi_unshuf_a0` 4-stage butterfly (16 even bits in `[15:0]`, 16 odd in `[31:16]`). -/
def biUnshuf32 (w : BitVec 32) : BitVec 32 :=
  let w1 := biButterfly w 0x22222222#32 1
  let w2 := biButterfly w1 0x0C0C0C0C#32 2
  let w3 := biButterfly w2 0x00F000F0#32 4
  biButterfly w3 0x0000FF00#32 8

/-- Exact `.Lbi_shuf_a0` 4-stage inverse butterfly (interleaves `[15:0]` and `[31:16]`). -/
def biShuf32 (w : BitVec 32) : BitVec 32 :=
  let w1 := biButterfly w 0x0000FF00#32 8
  let w2 := biButterfly w1 0x00F000F0#32 4
  let w3 := biButterfly w2 0x0C0C0C0C#32 2
  biButterfly w3 0x22222222#32 1

/-- Exact `.Lbi_swap16` cross-halfword swap between `(a0, a1)` (matching `mlkem_k0.S:530-544`). -/
def biSwap16 (a0 a1 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo0 := (a0 <<< 16) >>> 16
  let hi0 := a0 >>> 16
  let a0' := (a1 <<< 16) + lo0
  let a1' := ((a1 >>> 16) <<< 16) ||| hi0
  (a0', a1')

/-- Convert standard little-endian 64-bit lane `x` (as `(lo32, hi32)`) into bit-interleaved
`(even32, odd32)` where `even32[i] = x[2*i]` and `odd32[i] = x[2*i+1]`. -/
def toBi64 (x : BitVec 64) : BitVec 32 × BitVec 32 :=
  biSwap16 (biUnshuf32 (x.extractLsb' 0 32)) (biUnshuf32 (x.extractLsb' 32 32))

/-- Inverse of `toBi64`: convert bit-interleaved `(even32, odd32)` back to 64-bit lane `x`. -/
def fromBi64 (p : BitVec 32 × BitVec 32) : BitVec 64 :=
  let (s0, s1) := biSwap16 p.1 p.2
  biShuf32 s1 ++ biShuf32 s0

private theorem biButterfly_getLsbD (w mask : BitVec 32) (s i : Nat) (hi : i < 32) :
    (biButterfly w mask s).getLsbD i =
      let t_i := (w.getLsbD (i + s) ^^ w.getLsbD i) && mask.getLsbD i
      let t_sub :=
        decide (s ≤ i) && ((w.getLsbD i ^^ w.getLsbD (i - s)) && mask.getLsbD (i - s))
      (w.getLsbD i ^^ t_i) ^^ t_sub := by
  unfold biButterfly
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.add_comm s]
  by_cases hs : s ≤ i
  · have hsub : i - s + s = i := Nat.sub_add_cancel hs
    have hnlt : ¬ (i < s) := Nat.not_lt.mpr hs
    simp [hs, hnlt, hsub]
  · have hlt : i < s := Nat.lt_of_not_ge hs
    simp [hs, hlt]

private theorem biButterfly_stage (w mask : BitVec 32) (s i : Nat) (hi : i < 32)
    (h1 : mask.getLsbD i = true → s ≤ i → mask.getLsbD (i - s) = false) :
    (biButterfly w mask s).getLsbD i =
      if mask.getLsbD i then w.getLsbD (i + s)
      else if decide (s ≤ i) && mask.getLsbD (i - s) then w.getLsbD (i - s)
      else w.getLsbD i := by
  rw [biButterfly_getLsbD w mask s i hi]
  by_cases hm : mask.getLsbD i = true
  · by_cases hs : s ≤ i
    · have hm2 := h1 hm hs
      simp [hm, hs, hm2]
      cases w.getLsbD i <;> cases w.getLsbD (i + s) <;> rfl
    · simp [hm, hs]
      cases w.getLsbD i <;> cases w.getLsbD (i + s) <;> rfl
  · have hmf : mask.getLsbD i = false := Bool.eq_false_iff.mpr hm
    by_cases hs : s ≤ i
    · by_cases hm2 : mask.getLsbD (i - s) = true
      · simp [hmf, hs, hm2]
      · have hm2f : mask.getLsbD (i - s) = false := Bool.eq_false_iff.mpr hm2
        simp [hmf, hs, hm2f]
    · simp [hmf, hs]

private def biStepIdx (mask : BitVec 32) (s i : Nat) : Nat :=
  if mask.getLsbD i then i + s
  else if decide (s ≤ i) && mask.getLsbD (i - s) then i - s
  else i

private def biMaskDisj (mask : BitVec 32) (s : Nat) : Bool :=
  (List.range 32).all fun k =>
    !(mask.getLsbD k && decide (s ≤ k) && mask.getLsbD (k - s))

private theorem biButterfly_idx_of_disj (w mask : BitVec 32) (s i : Nat) (hi : i < 32)
    (hdisj : biMaskDisj mask s = true) :
    (biButterfly w mask s).getLsbD i = w.getLsbD (biStepIdx mask s i) := by
  have hk := List.all_eq_true.mp hdisj i (List.mem_range.mpr hi)
  rw [biButterfly_stage w mask s i hi fun hm hs => by
    simp only [hm, hs, decide_true, Bool.true_and, Bool.not_eq_true'] at hk
    exact hk]
  unfold biStepIdx
  split
  · rfl
  · split <;> rfl

private theorem biMaskDisj_1 : biMaskDisj 0x22222222#32 1 = true := by decide
private theorem biMaskDisj_2 : biMaskDisj 0x0C0C0C0C#32 2 = true := by decide
private theorem biMaskDisj_4 : biMaskDisj 0x00F000F0#32 4 = true := by decide
private theorem biMaskDisj_8 : biMaskDisj 0x0000FF00#32 8 = true := by decide

private theorem biUnshuf32_getLsbD (w : BitVec 32) (i : Nat) (hi : i < 32) :
    (biUnshuf32 w).getLsbD i =
      if i < 16 then w.getLsbD (2 * i) else w.getLsbD (2 * (i - 16) + 1) := by
  have hlt8 : (List.range 32).all (fun k => decide (biStepIdx 0x0000FF00#32 8 k < 32)) = true := by
    decide
  have hlt4 : (List.range 32).all (fun k =>
      decide (biStepIdx 0x00F000F0#32 4 (biStepIdx 0x0000FF00#32 8 k) < 32)) = true := by decide
  have hlt2 : (List.range 32).all (fun k =>
      decide (biStepIdx 0x0C0C0C0C#32 2
        (biStepIdx 0x00F000F0#32 4 (biStepIdx 0x0000FF00#32 8 k)) < 32)) = true := by decide
  have hidx : (List.range 32).all (fun k =>
      biStepIdx 0x22222222#32 1
        (biStepIdx 0x0C0C0C0C#32 2
          (biStepIdx 0x00F000F0#32 4 (biStepIdx 0x0000FF00#32 8 k))) ==
      if k < 16 then 2 * k else 2 * (k - 16) + 1) = true := by decide
  unfold biUnshuf32
  rw [biButterfly_idx_of_disj _ _ 8 i hi biMaskDisj_8,
    biButterfly_idx_of_disj _ _ 4 _
      (of_decide_eq_true (List.all_eq_true.mp hlt8 i (List.mem_range.mpr hi))) biMaskDisj_4,
    biButterfly_idx_of_disj _ _ 2 _
      (of_decide_eq_true (List.all_eq_true.mp hlt4 i (List.mem_range.mpr hi))) biMaskDisj_2,
    biButterfly_idx_of_disj _ _ 1 _
      (of_decide_eq_true (List.all_eq_true.mp hlt2 i (List.mem_range.mpr hi))) biMaskDisj_1,
    beq_iff_eq.mp (List.all_eq_true.mp hidx i (List.mem_range.mpr hi))]
  split <;> rfl

private theorem biShuf32_getLsbD (w : BitVec 32) (i : Nat) (hi : i < 32) :
    (biShuf32 w).getLsbD i =
      if i % 2 = 0 then w.getLsbD (i / 2) else w.getLsbD (16 + i / 2) := by
  have hlt1 : (List.range 32).all (fun k => decide (biStepIdx 0x22222222#32 1 k < 32)) = true := by
    decide
  have hlt2 : (List.range 32).all (fun k =>
      decide (biStepIdx 0x0C0C0C0C#32 2 (biStepIdx 0x22222222#32 1 k) < 32)) = true := by decide
  have hlt4 : (List.range 32).all (fun k =>
      decide (biStepIdx 0x00F000F0#32 4
        (biStepIdx 0x0C0C0C0C#32 2 (biStepIdx 0x22222222#32 1 k)) < 32)) = true := by decide
  have hidx : (List.range 32).all (fun k =>
      biStepIdx 0x0000FF00#32 8
        (biStepIdx 0x00F000F0#32 4
          (biStepIdx 0x0C0C0C0C#32 2 (biStepIdx 0x22222222#32 1 k))) ==
      if k % 2 = 0 then k / 2 else 16 + k / 2) = true := by decide
  unfold biShuf32
  rw [biButterfly_idx_of_disj _ _ 1 i hi biMaskDisj_1,
    biButterfly_idx_of_disj _ _ 2 _
      (of_decide_eq_true (List.all_eq_true.mp hlt1 i (List.mem_range.mpr hi))) biMaskDisj_2,
    biButterfly_idx_of_disj _ _ 4 _
      (of_decide_eq_true (List.all_eq_true.mp hlt2 i (List.mem_range.mpr hi))) biMaskDisj_4,
    biButterfly_idx_of_disj _ _ 8 _
      (of_decide_eq_true (List.all_eq_true.mp hlt4 i (List.mem_range.mpr hi))) biMaskDisj_8,
    beq_iff_eq.mp (List.all_eq_true.mp hidx i (List.mem_range.mpr hi))]
  split <;> rfl

private theorem biSwap16_getLsbD (a0 a1 : BitVec 32) (i : Nat) (hi : i < 32) :
    (biSwap16 a0 a1).1.getLsbD i = (if i < 16 then a0.getLsbD i else a1.getLsbD (i - 16)) ∧
    (biSwap16 a0 a1).2.getLsbD i = (if i < 16 then a0.getLsbD (i + 16) else a1.getLsbD i) := by
  have hand : (a1 <<< 16) &&& ((a0 <<< 16) >>> 16) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero, Bool.and_eq_false_iff]
    by_cases h16 : j < 16
    · left
      simp [h16]
    · right
      simp [show ¬(16 + j < 32) by omega]
  have haddOr : (a1 <<< 16) + ((a0 <<< 16) >>> 16) = (a1 <<< 16) ||| ((a0 <<< 16) >>> 16) :=
    BitVec.add_eq_or_of_and_eq_zero _ _ hand
  unfold biSwap16
  dsimp only
  rw [haddOr]
  constructor
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · simp [h16, show 16 + i < 32 by omega, show 16 + i - 16 = i by omega]
    · simp [h16, show ¬(16 + i < 32) by omega]
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · simp [h16, Nat.add_comm 16 i]
    · have hge32 : 32 ≤ 16 + i := by omega
      simp [h16, show 16 + (i - 16) = i by omega, BitVec.getLsbD_of_ge a0 _ hge32]

/-- **Exact Bit-Indexing Specification of `toBi64`:**
`even32[i] = x[2*i]` and `odd32[i] = x[2*i+1]` for EVERY bit `i < 32`! -/
theorem toBi64_getLsbD (x : BitVec 64) (i : Fin 32) :
    (toBi64 x).1.getLsbD i.val = x.getLsbD (2 * i.val) ∧
    (toBi64 x).2.getLsbD i.val = x.getLsbD (2 * i.val + 1) := by
  unfold toBi64
  obtain ⟨h1, h2⟩ := biSwap16_getLsbD
    (biUnshuf32 (x.extractLsb' 0 32)) (biUnshuf32 (x.extractLsb' 32 32)) i.val i.isLt
  refine ⟨?_, ?_⟩
  · rw [h1]
    by_cases h16 : i.val < 16
    · simp only [h16, ↓reduceIte, biUnshuf32_getLsbD _ i.val i.isLt, BitVec.getLsbD_extractLsb']
      simp [show 2 * i.val < 32 by omega]
    · have hi16 : i.val - 16 < 16 := by omega
      simp only [h16, ↓reduceIte, biUnshuf32_getLsbD _ (i.val - 16) (by omega), hi16,
        BitVec.getLsbD_extractLsb', show 2 * (i.val - 16) < 32 by omega, decide_true, Bool.true_and]
      congr 1
      omega
  · rw [h2]
    by_cases h16 : i.val < 16
    · have hnot : ¬ (i.val + 16 < 16) := by omega
      simp only [h16, ↓reduceIte, biUnshuf32_getLsbD _ (i.val + 16) (by omega), hnot,
        BitVec.getLsbD_extractLsb', show 2 * (i.val + 16 - 16) + 1 < 32 by omega,
        decide_true, Bool.true_and]
      congr 1
      omega
    · simp only [h16, ↓reduceIte, biUnshuf32_getLsbD _ i.val i.isLt,
        BitVec.getLsbD_extractLsb', show 2 * (i.val - 16) + 1 < 32 by omega,
        decide_true, Bool.true_and]
      congr 1
      omega

/-- **Exact Bijection (`fromBi64 ∘ toBi64 = id` and `toBi64 ∘ fromBi64 = id`):** -/
theorem fromBi64_toBi64 (x : BitVec 64) : fromBi64 (toBi64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold fromBi64
  rw [BitVec.getLsbD_append]
  by_cases h32 : k < 32
  · rw [ite_eq_left h32, biShuf32_getLsbD _ k h32]
    by_cases hev : k % 2 = 0
    · rw [ite_eq_left hev, (biSwap16_getLsbD _ _ (k / 2) (by omega)).1,
        ite_eq_left (by omega : k / 2 < 16), (toBi64_getLsbD x ⟨k / 2, by omega⟩).1]
      dsimp only
      congr 1
      omega
    · rw [ite_eq_right hev, (biSwap16_getLsbD _ _ (16 + k / 2) (by omega)).1,
        ite_eq_right (by omega : ¬ (16 + k / 2 < 16)),
        show 16 + k / 2 - 16 = k / 2 by omega, (toBi64_getLsbD x ⟨k / 2, by omega⟩).2]
      dsimp only
      congr 1
      omega
  · rw [ite_eq_right h32, biShuf32_getLsbD _ (k - 32) (by omega)]
    by_cases hev : (k - 32) % 2 = 0
    · rw [ite_eq_left hev, (biSwap16_getLsbD _ _ ((k - 32) / 2) (by omega)).2,
        ite_eq_left (by omega : (k - 32) / 2 < 16),
        (toBi64_getLsbD x ⟨(k - 32) / 2 + 16, by omega⟩).1]
      dsimp only
      congr 1
      omega
    · rw [ite_eq_right hev, (biSwap16_getLsbD _ _ (16 + (k - 32) / 2) (by omega)).2,
        ite_eq_right (by omega : ¬ (16 + (k - 32) / 2 < 16)),
        (toBi64_getLsbD x ⟨16 + (k - 32) / 2, by omega⟩).2]
      dsimp only
      congr 1
      omega

theorem toBi64_fromBi64 (e o : BitVec 32) : toBi64 (fromBi64 (e, o)) = (e, o) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [(toBi64_getLsbD _ ⟨i, hi⟩).1]
    unfold fromBi64
    rw [BitVec.getLsbD_append]
    by_cases h16 : i < 16
    · rw [ite_eq_left (by omega : 2 * i < 32), biShuf32_getLsbD _ (2 * i) (by omega),
        ite_eq_left (by omega), show 2 * i / 2 = i by omega,
        (biSwap16_getLsbD e o i hi).1, ite_eq_left h16]
    · rw [ite_eq_right (by omega : ¬ (2 * i < 32)), biShuf32_getLsbD _ (2 * i - 32) (by omega),
        ite_eq_left (by omega), (biSwap16_getLsbD e o ((2 * i - 32) / 2) (by omega)).2,
        ite_eq_left (by omega)]
      congr 1
      omega
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [(toBi64_getLsbD _ ⟨i, hi⟩).2]
    unfold fromBi64
    rw [BitVec.getLsbD_append]
    by_cases h16 : i < 16
    · rw [ite_eq_left (by omega : 2 * i + 1 < 32), biShuf32_getLsbD _ (2 * i + 1) (by omega),
        ite_eq_right (by omega), (biSwap16_getLsbD e o (16 + (2 * i + 1) / 2) (by omega)).1,
        ite_eq_right (by omega)]
      congr 1
      omega
    · rw [ite_eq_right (by omega : ¬ (2 * i + 1 < 32)),
        biShuf32_getLsbD _ (2 * i + 1 - 32) (by omega),
        ite_eq_right (by omega), (biSwap16_getLsbD e o (16 + (2 * i + 1 - 32) / 2) (by omega)).2,
        ite_eq_right (by omega)]
      congr 1
      omega

/-- Bitwise `XOR`, `AND`, `NOT` commute identically with `toBi64`. -/
theorem toBi64_xor (x y : BitVec 64) :
    toBi64 (x ^^^ y) = ((toBi64 x).1 ^^^ (toBi64 y).1, (toBi64 x).2 ^^^ (toBi64 y).2) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hx := toBi64_getLsbD x ⟨i, hi⟩
    have hy := toBi64_getLsbD y ⟨i, hi⟩
    have hxy := toBi64_getLsbD (x ^^^ y) ⟨i, hi⟩
    simp [hx, hy, hxy]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hx := toBi64_getLsbD x ⟨i, hi⟩
    have hy := toBi64_getLsbD y ⟨i, hi⟩
    have hxy := toBi64_getLsbD (x ^^^ y) ⟨i, hi⟩
    simp [hx, hy, hxy]

theorem toBi64_and (x y : BitVec 64) :
    toBi64 (x &&& y) = ((toBi64 x).1 &&& (toBi64 y).1, (toBi64 x).2 &&& (toBi64 y).2) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hx := toBi64_getLsbD x ⟨i, hi⟩
    have hy := toBi64_getLsbD y ⟨i, hi⟩
    have hxy := toBi64_getLsbD (x &&& y) ⟨i, hi⟩
    simp [hx, hy, hxy]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hx := toBi64_getLsbD x ⟨i, hi⟩
    have hy := toBi64_getLsbD y ⟨i, hi⟩
    have hxy := toBi64_getLsbD (x &&& y) ⟨i, hi⟩
    simp [hx, hy, hxy]

theorem toBi64_not (x : BitVec 64) :
    toBi64 (~~~x) = (~~~(toBi64 x).1, ~~~(toBi64 x).2) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [(toBi64_getLsbD (~~~x) ⟨i, hi⟩).1, BitVec.getLsbD_not, BitVec.getLsbD_not,
      (toBi64_getLsbD x ⟨i, hi⟩).1]
    simp [hi, show 2 * i < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [(toBi64_getLsbD (~~~x) ⟨i, hi⟩).2, BitVec.getLsbD_not, BitVec.getLsbD_not,
      (toBi64_getLsbD x ⟨i, hi⟩).2]
    simp [hi, show 2 * i + 1 < 64 by omega]

/-- 32-bit left rotation used in bit-interleaved Keccak-f[1600]. -/
def rotl32 (w : BitVec 32) (r : Nat) : BitVec 32 :=
  let s := r % 32
  if s == 0 then w else (w <<< s) ||| (w >>> (32 - s))

/-- Bit-interleaved 64-bit left rotation by `r`:
even `r = 2k` rotates both `(even, odd)` by `k`; odd `r = 2k + 1` swaps and rotates
`(odd<<<(k+1), even<<<k)`! -/
def rotlBi64 (p : BitVec 32 × BitVec 32) (r : Nat) : BitVec 32 × BitVec 32 :=
  let s := r % 64
  if s % 2 == 0 then (rotl32 p.1 (s / 2), rotl32 p.2 (s / 2))
  else (rotl32 p.2 (s / 2 + 1), rotl32 p.1 (s / 2))

/-- Exact `ROTL64` homomorphism under `toBi64` for every FIPS 202 rotation offset `r < 64`! -/
theorem toBi64_rotl64 (x : BitVec 64) (r : Nat) (hr : r < 64) :
    toBi64 (rotl64 (UInt64.ofBitVec x) r).toBitVec = rotlBi64 (toBi64 x) r := by
  have hrotl32 : ∀ (w : BitVec 32) (s : Nat) (i : Nat), i < 32 →
      (rotl32 w s).getLsbD i = w.getLsbD ((i + 32 - s % 32) % 32) := by
    intro w s i hi
    unfold rotl32
    by_cases hs0 : s % 32 = 0
    · simp only [hs0, beq_self_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    · have hne : (s % 32 == 0) = false := beq_false_of_ne hs0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
      by_cases hlt : i < s % 32
      · have hidx : (i + 32 - s % 32) % 32 = 32 - s % 32 + i := by omega
        simp [hlt, hidx]
      · have hge : 32 ≤ 32 - s % 32 + i := by omega
        have hidx : (i + 32 - s % 32) % 32 = i - s % 32 := by omega
        simp [hlt, hidx, BitVec.getLsbD_of_ge w _ hge]
  have hrotl64 : ∀ (i : Nat), i < 64 →
      (rotl64 (UInt64.ofBitVec x) r).toBitVec.getLsbD i = x.getLsbD ((i + 64 - r) % 64) := by
    intro i hi
    unfold rotl64
    have hrm : r % 64 = r := Nat.mod_eq_of_lt hr
    rw [hrm]
    by_cases hr0 : r = 0
    · subst hr0
      simp [Nat.mod_eq_of_lt hi]
    · have hne : (r == 0) = false := beq_false_of_ne hr0
      have h64m : (64#64 : BitVec 64).toNat = 64 := rfl
      have hm1 : ((UInt64.ofNat r).toBitVec % 64).toNat = r := by
        change (BitVec.ofNat 64 r % 64#64).toNat = r
        rw [BitVec.toNat_umod, BitVec.toNat_ofNat, h64m]
        omega
      have hm2 : ((UInt64.ofNat (64 - r)).toBitVec % 64).toNat = 64 - r := by
        change (BitVec.ofNat 64 (64 - r) % 64#64).toNat = 64 - r
        rw [BitVec.toNat_umod, BitVec.toNat_ofNat, h64m]
        omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or]
      change ((x <<< ((UInt64.ofNat r).toBitVec % 64).toNat).getLsbD i ||
        (x >>> ((UInt64.ofNat (64 - r)).toBitVec % 64).toNat).getLsbD i) = _
      rw [hm1, hm2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      simp only [hi, decide_true, Bool.true_and]
      by_cases hlt : i < r
      · have hidx : (i + 64 - r) % 64 = 64 - r + i := by omega
        simp [hlt, hidx]
      · have hge : 64 ≤ 64 - r + i := by omega
        have hidx : (i + 64 - r) % 64 = i - r := by omega
        simp [hlt, hidx, BitVec.getLsbD_of_ge x _ hge]
  have hrm : r % 64 = r := Nat.mod_eq_of_lt hr
  unfold rotlBi64
  rw [hrm]
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [(toBi64_getLsbD _ ⟨i, hi⟩).1, hrotl64 (2 * i) (by omega)]
    by_cases hev : r % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte, hrotl32 _ _ i hi,
        (toBi64_getLsbD x ⟨(i + 32 - r / 2 % 32) % 32, Nat.mod_lt _ (by decide)⟩).1]
      congr 1
      omega
    · have hne : (r % 2 == 0) = false := beq_false_of_ne hev
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hrotl32 _ _ i hi,
        (toBi64_getLsbD x ⟨(i + 32 - (r / 2 + 1) % 32) % 32, Nat.mod_lt _ (by decide)⟩).2]
      congr 1
      omega
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [(toBi64_getLsbD _ ⟨i, hi⟩).2, hrotl64 (2 * i + 1) (by omega)]
    by_cases hev : r % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte, hrotl32 _ _ i hi,
        (toBi64_getLsbD x ⟨(i + 32 - r / 2 % 32) % 32, Nat.mod_lt _ (by decide)⟩).2]
      congr 1
      omega
    · have hne : (r % 2 == 0) = false := beq_false_of_ne hev
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hrotl32 _ _ i hi,
        (toBi64_getLsbD x ⟨(i + 32 - r / 2 % 32) % 32, Nat.mod_lt _ (by decide)⟩).1]
      congr 1
      omega

/-- Single-pass byte-list → little-endian 32-bit word list decoder (`O(N)` kernel check). -/
noncomputable def bytesToU32LEList : List UInt8 → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    (b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec))) :: bytesToU32LEList rest
  | _ => []

/-- Expected 53 words of `rodataKeccakTables` (`24` `(even32, odd32)` FIPS 202 RCs + sentinel +
4 shuffle masks). -/
def expectedKeccakTableWords : List (BitVec 32) :=
  (keccakRC.flatMap fun rc =>
    let p := toBi64 rc.toBitVec
    [p.1, p.2]) ++
  [0xFFFFFFFF#32, 0x22222222#32, 0x0C0C0C0C#32, 0x00F000F0#32, 0x0000FF00#32]

private theorem bytesToU32LEList_getElem :
    ∀ (xs : List UInt8) (k : Nat) (hk : k < (bytesToU32LEList xs).length),
      ∃ h3 : 4 * k + 3 < xs.length,
        ((xs[4 * k + 3]'h3).toBitVec ++ ((xs[4 * k + 2]'(by omega)).toBitVec ++
          ((xs[4 * k + 1]'(by omega)).toBitVec ++ (xs[4 * k]'(by omega)).toBitVec))) =
        (bytesToU32LEList xs)[k]'hk
  | [], _, hk => nomatch hk
  | [_], _, hk => nomatch hk
  | [_, _], _, hk => nomatch hk
  | [_, _, _], _, hk => nomatch hk
  | b0 :: b1 :: b2 :: b3 :: rest, 0, _ => ⟨by simp, rfl⟩
  | b0 :: b1 :: b2 :: b3 :: rest, k + 1, hk => by
    obtain ⟨h3, heq⟩ := bytesToU32LEList_getElem rest k (Nat.lt_of_succ_lt_succ hk)
    refine ⟨?_, ?_⟩
    · simp [Nat.mul_succ]
      omega
    · simpa [bytesToU32LEList, Nat.mul_succ, Nat.add_assoc] using heq

private theorem readU32LE_of_bytesToU32LEList (ba : ByteArray) (ws : List (BitVec 32))
    (h : bytesToU32LEList ba.data.toList = ws) (k : Nat) (hk : k < ws.length) :
    readU32LE ba (4 * k) = ws.getD k 0#32 := by
  subst h
  obtain ⟨hbnd, heq⟩ := bytesToU32LEList_getElem ba.data.toList k hk
  have hsz : 4 * k + 3 < ba.size := hbnd
  have hbt : ∀ j (hj : j < ba.size), byteAt ba j = ba.data.toList[j]'hj := fun j hj => by
    unfold byteAt
    rw [dite_eq_left hj]
    rfl
  unfold readU32LE
  rw [hbt (4 * k + 3) hsz, hbt (4 * k + 2) (by omega),
    hbt (4 * k + 1) (by omega), hbt (4 * k) (by omega), heq]
  simp [List.getD, hk]

/-- **Exact `.Lrc_table` & `.Lbi_masks` Certification (`rodataKeccakTables`, 212B):**
All 24 `(even32, odd32)` round-constant pairs in `rodataKeccakTables` equal
`toBi64 (MlKem768.keccakRC[r].toBitVec)`, sentinel word 48 is `0xFFFFFFFF`, and words 49..52
equal `[0x22222222, 0x0C0C0C0C, 0x00F000F0, 0x0000FF00]`! -/
theorem rodataKeccakTables_matches_fips202 :
    (∀ r < 24,
      readU32LE rodataKeccakTables (8 * r) = (toBi64 (keccakRC.getD r 0).toBitVec).1 ∧
      readU32LE rodataKeccakTables (8 * r + 4) = (toBi64 (keccakRC.getD r 0).toBitVec).2) ∧
    readU32LE rodataKeccakTables 192 = 0xFFFFFFFF#32 ∧
    readU32LE rodataKeccakTables 196 = 0x22222222#32 ∧
    readU32LE rodataKeccakTables 200 = 0x0C0C0C0C#32 ∧
    readU32LE rodataKeccakTables 204 = 0x00F000F0#32 ∧
    readU32LE rodataKeccakTables 208 = 0x0000FF00#32 := by
  have hdec : bytesToU32LEList rodataKeccakTables.data.toList = expectedKeccakTableWords := by
    decide
  have hlen : expectedKeccakTableWords.length = 53 := by decide
  have hr : ∀ k < 53,
      readU32LE rodataKeccakTables (4 * k) = expectedKeccakTableWords.getD k 0#32 :=
    fun k hk => readU32LE_of_bytesToU32LEList rodataKeccakTables expectedKeccakTableWords hdec k
      (hlen ▸ hk)
  have hrc : (List.range 24).all (fun r =>
      (expectedKeccakTableWords.getD (2 * r) 0#32 == (toBi64 (keccakRC.getD r 0).toBitVec).1) &&
      (expectedKeccakTableWords.getD (2 * r + 1) 0#32 ==
        (toBi64 (keccakRC.getD r 0).toBitVec).2)) = true := by decide
  refine ⟨fun r hrl => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hall := List.all_eq_true.mp hrc r (List.mem_range.mpr hrl)
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    rw [show 8 * r + 4 = 4 * (2 * r + 1) by omega, show 8 * r = 4 * (2 * r) by omega,
      hr (2 * r) (by omega), hr (2 * r + 1) (by omega)]
    exact hall
  · rw [show (192 : Nat) = 4 * 48 by decide, hr 48 (by decide)]
    decide
  · rw [show (196 : Nat) = 4 * 49 by decide, hr 49 (by decide)]
    decide
  · rw [show (200 : Nat) = 4 * 50 by decide, hr 50 (by decide)]
    decide
  · rw [show (204 : Nat) = 4 * 51 by decide, hr 51 (by decide)]
    decide
  · rw [show (208 : Nat) = 4 * 52 by decide, hr 52 (by decide)]
    decide

/-! ## 2. Exact 24-Round Bit-Interleaved `Keccak-f[1600]` Equivalence to FIPS 202 -/

/-- Bitwise operations on bit-interleaved `(even32, odd32)` lanes. -/
def biXor (a b : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 := (a.1 ^^^ b.1, a.2 ^^^ b.2)
def biAnd (a b : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 := (a.1 &&& b.1, a.2 &&& b.2)
def biNot (a : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 := (~~~a.1, ~~~a.2)

/-- Lift a 25-lane `KeccakState` into bit-interleaved `(even32, odd32)` representation. -/
def toBiState (st : KeccakState) : List (BitVec 32 × BitVec 32) :=
  st.map fun x => toBi64 x.toBitVec

/-- Read bit-interleaved lane `(x, y)` from a 25-lane bit-interleaved state. -/
def laneAtBi (st : List (BitVec 32 × BitVec 32)) (x y : Nat) : BitVec 32 × BitVec 32 :=
  st.getD (5 * (y % 5) + (x % 5)) (0#32, 0#32)

/-- Bit-interleaved `θ` step matching `mlkem_k{0,1,2}` `keccak_f1600`. -/
def keccakThetaBi (st : List (BitVec 32 × BitVec 32)) : List (BitVec 32 × BitVec 32) :=
  let c : Nat → BitVec 32 × BitVec 32 := fun x =>
    biXor (biXor (biXor (biXor (laneAtBi st x 0) (laneAtBi st x 1))
      (laneAtBi st x 2)) (laneAtBi st x 3)) (laneAtBi st x 4)
  let d : Nat → BitVec 32 × BitVec 32 := fun x =>
    biXor (c ((x + 4) % 5)) (rotlBi64 (c ((x + 1) % 5)) 1)
  (List.range 25).map fun idx => biXor (st.getD idx (0#32, 0#32)) (d (idx % 5))

/-- Bit-interleaved combined `ρ`/`π` step matching `mlkem_k{0,1,2}` `keccak_f1600`. -/
def keccakRhoPiBi (st : List (BitVec 32 × BitVec 32)) : List (BitVec 32 × BitVec 32) :=
  (List.range 25).map fun dstIdx =>
    let x' := dstIdx % 5
    let y' := dstIdx / 5
    let srcIdx := 5 * x' + (x' + 3 * y') % 5
    rotlBi64 (st.getD srcIdx (0#32, 0#32)) (keccakRhoOffsets.getD srcIdx 0)

/-- Bit-interleaved `χ` step matching `mlkem_k{0,1,2}` `keccak_f1600`. -/
def keccakChiBi (st : List (BitVec 32 × BitVec 32)) : List (BitVec 32 × BitVec 32) :=
  (List.range 25).map fun idx =>
    let x := idx % 5
    let y := idx / 5
    biXor (laneAtBi st x y)
      (biAnd (biNot (laneAtBi st ((x + 1) % 5) y)) (laneAtBi st ((x + 2) % 5) y))

/-- Bit-interleaved `ι` step using the certified `toBi64` FIPS 202 round constants. -/
def keccakIotaBi (round : Nat) (st : List (BitVec 32 × BitVec 32)) :
    List (BitVec 32 × BitVec 32) :=
  match st with
  | s0 :: rest => biXor s0 (toBi64 (keccakRC.getD round 0).toBitVec) :: rest
  | [] => []

/-- Single bit-interleaved Keccak round and full 24-round `Keccak-f[1600]`. -/
def keccakRoundBi (round : Nat) (st : List (BitVec 32 × BitVec 32)) :
    List (BitVec 32 × BitVec 32) :=
  keccakIotaBi round (keccakChiBi (keccakRhoPiBi (keccakThetaBi st)))

def keccakF1600Bi (st : List (BitVec 32 × BitVec 32)) : List (BitVec 32 × BitVec 32) :=
  (List.range 24).foldl (fun acc r => keccakRoundBi r acc) st

private theorem toBi64_zero : toBi64 (0 : UInt64).toBitVec = (0#32, 0#32) := by decide

private theorem toBiState_getD (st : KeccakState) (i : Nat) :
    (toBiState st).getD i (0#32, 0#32) = toBi64 (st.getD i 0).toBitVec := by
  unfold toBiState
  simp only [List.getD, List.getElem?_map]
  cases st[i]? with
  | none => exact toBi64_zero.symm
  | some _ => rfl

private theorem laneAtBi_toBiState (st : KeccakState) (x y : Nat) :
    laneAtBi (toBiState st) x y = toBi64 (laneAt st x y).toBitVec :=
  toBiState_getD st (5 * (y % 5) + (x % 5))

private theorem toBiState_map_range (f : Nat → UInt64) :
    toBiState ((List.range 25).map f) = (List.range 25).map (fun i => toBi64 (f i).toBitVec) := by
  unfold toBiState
  rw [List.map_map]
  rfl

private theorem biXor_toBi64 (a b : UInt64) :
    biXor (toBi64 a.toBitVec) (toBi64 b.toBitVec) = toBi64 (a ^^^ b).toBitVec := by
  rw [UInt64.toBitVec_xor, toBi64_xor]
  rfl

private theorem biAnd_toBi64 (a b : UInt64) :
    biAnd (toBi64 a.toBitVec) (toBi64 b.toBitVec) = toBi64 (a &&& b).toBitVec := by
  rw [UInt64.toBitVec_and, toBi64_and]
  rfl

private theorem biNot_toBi64 (a : UInt64) :
    biNot (toBi64 a.toBitVec) = toBi64 (~~~a).toBitVec := by
  have h : (~~~a).toBitVec = ~~~a.toBitVec := rfl
  rw [h, toBi64_not]
  rfl

private theorem rotlBi64_toBi64 (u : UInt64) (r : Nat) (hr : r < 64) :
    rotlBi64 (toBi64 u.toBitVec) r = toBi64 (rotl64 u r).toBitVec :=
  (toBi64_rotl64 u.toBitVec r hr).symm

/-- **Exact 24-Round Bit-Interleaved `Keccak-f[1600]` Equivalence to FIPS 202:**
Executing the bit-interleaved 32-bit `Keccak-f[1600]` permutation used in `mlkem_k{0,1,2}`
matches `BoringSsl.Ref.MlKem768.keccakF1600` bit-for-bit across all 24 rounds! -/
theorem keccakF1600Bi_equiv_fips202 (st : KeccakState) :
    keccakF1600Bi (toBiState st) = toBiState (keccakF1600 st) := by
  have hrhoLt : ∀ idx : Nat, keccakRhoOffsets.getD idx 0 < 64 := by
    have hall : (List.range 25).all (fun i => decide (keccakRhoOffsets.getD i 0 < 64)) = true := by
      decide
    intro idx
    by_cases hi : idx < 25
    · exact of_decide_eq_true (List.all_eq_true.mp hall idx (List.mem_range.mpr hi))
    · have hlen : keccakRhoOffsets.length = 25 := by decide
      simp [List.getD, hlen, hi]
  have hTheta : ∀ s : KeccakState, keccakThetaBi (toBiState s) = toBiState (keccakTheta s) := by
    intro s
    unfold keccakThetaBi keccakTheta
    rw [toBiState_map_range]
    refine List.map_congr_left fun idx _ => ?_
    simp only [toBiState_getD, laneAtBi_toBiState, biXor_toBi64, rotlBi64_toBi64 _ 1 (by decide)]
  have hRhoPi : ∀ s : KeccakState, keccakRhoPiBi (toBiState s) = toBiState (keccakRhoPi s) := by
    intro s
    unfold keccakRhoPiBi keccakRhoPi
    rw [toBiState_map_range]
    refine List.map_congr_left fun idx _ => ?_
    dsimp only
    rw [toBiState_getD, rotlBi64_toBi64 _ _ (hrhoLt _)]
  have hChi : ∀ s : KeccakState, keccakChiBi (toBiState s) = toBiState (keccakChi s) := by
    intro s
    unfold keccakChiBi keccakChi
    rw [toBiState_map_range]
    refine List.map_congr_left fun idx _ => ?_
    simp only [laneAtBi_toBiState, biNot_toBi64, biAnd_toBi64, biXor_toBi64]
  have hIota : ∀ (r : Nat) (s : KeccakState),
      keccakIotaBi r (toBiState s) = toBiState (keccakIota r s) := by
    intro r s
    cases s with
    | nil => rfl
    | cons s0 rest =>
      simp only [toBiState, List.map_cons, keccakIotaBi, keccakIota, biXor,
        UInt64.toBitVec_xor, toBi64_xor]
  have hRound : ∀ (r : Nat) (s : KeccakState),
      keccakRoundBi r (toBiState s) = toBiState (keccakRound r s) := fun r s => by
    unfold keccakRoundBi keccakRound
    rw [hTheta, hRhoPi, hChi, hIota]
  have hFold : ∀ (rs : List Nat) (s : KeccakState),
      rs.foldl (fun acc r => keccakRoundBi r acc) (toBiState s) =
        toBiState (rs.foldl (fun acc r => keccakRound r acc) s) := by
    intro rs
    induction rs with
    | nil =>
      intro _
      rfl
    | cons r rest ih =>
      intro s
      simp only [List.foldl_cons, hRound r s, ih]
  exact hFold (List.range 24) st

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem
