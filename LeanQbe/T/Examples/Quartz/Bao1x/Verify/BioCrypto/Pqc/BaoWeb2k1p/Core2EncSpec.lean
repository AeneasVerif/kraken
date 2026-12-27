/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrCodec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CodecMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdNttPolyOp
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 `.Lcmd_enc_comp` (`Compress_d` + `ByteEncode_d` / CT Compare) (`Core2CmdEnc`)

Full streaming `Core2StreamExec` + FIPS 203 `Compress_d`/`ByteEncode_d` equivalence +
constant-time compare (`12(sp)`) specification for `.Lcmd_enc_comp` (`0x598 → 0x06c`/`0x070`)
of `baoweb_2k1p_768_c2`:
1. Universal `d`-bit LSB bit-writer invariant (`BitWriterInv`, `bitWriter_step_lt`,
   `bitWriter_step_emit`) + `u32ListToBytesLE_eq_byteEncode` bridge.
2. Core 2 compression table helpers (`core2EncMulK`, `core2EncAddK`, `core2EncCoeff`) and exact
   equivalence to `BoringSsl.Ref.MlKem768.compressPoly` (`d ∈ {1, 4, 10}`) / identity (`d = 12`).
3. Full `.Lcmd_enc_comp` streaming theorem `core2_cmd_enc_exec` covering BOTH emit mode
   (`cmpMode = false`, emits `8 * d` words to `FIFO2`, exits to `0x06c`) and CT compare mode
   (`cmpMode = true`, pops `8 * d` expected words from `FIFO2`, ORs XOR diffs into `st[3]`,
   exits to `0x070`), with 100% secret-independent PC trace `c2CmdEncPcs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Universal `d`-Bit LSB Stream Bit-Writer Invariant -/

/-- Number of full 32-bit words emitted before encoding coefficient `i` of width `d`. -/
def bitWriterWords (d i : Nat) : Nat := (d * i) / 32

/-- Number of partial bits currently buffered in `acc` before encoding coefficient `i`. -/
def bitWriterNbits (d i : Nat) : Nat := (d * i) % 32

/-- Whether encoding coefficient `i` of width `d` completes and flushes one 32-bit word. -/
def bitWriterEmits (d i : Nat) : Bool := decide (32 ≤ bitWriterNbits d i + d)

theorem bitWriterNbits_lt32 (d i : Nat) : bitWriterNbits d i < 32 := Nat.mod_lt _ (by decide)

theorem bitWriterWords_256 (d : Nat) : bitWriterWords d 256 = 8 * d := by
  unfold bitWriterWords; omega

theorem bitWriterWords_succ (d i : Nat) (hd : d ≤ 12) :
    bitWriterWords d (i + 1) =
      bitWriterWords d i + (if bitWriterEmits d i then 1 else 0) := by
  simp only [bitWriterEmits, bitWriterNbits, bitWriterWords]
  rw [Nat.mul_add, Nat.mul_one]
  have haux : ∀ x : Nat, (x + d) / 32 =
      x / 32 + if decide (32 ≤ x % 32 + d) = true then 1 else 0 := fun x => by
    by_cases h : 32 ≤ x % 32 + d <;> simp [h] <;> omega
  exact haux (d * i)

theorem bitWriterNbits_succ (d i : Nat) (hd : d ≤ 12) :
    bitWriterNbits d (i + 1) =
      if bitWriterEmits d i then bitWriterNbits d i + d - 32 else bitWriterNbits d i + d := by
  simp only [bitWriterEmits, bitWriterNbits]
  rw [Nat.mul_add, Nat.mul_one]
  have haux : ∀ x : Nat, (x + d) % 32 =
      if decide (32 ≤ x % 32 + d) = true then x % 32 + d - 32 else x % 32 + d := fun x => by
    by_cases h : 32 ≤ x % 32 + d <;> simp [h] <;> omega
  exact haux (d * i)

/-- Bit-writer invariant: `acc` holds bits `0 .. bitWriterNbits d i - 1` of the next word
`bitWriterWords d i` of `ByteEncode_d g`, with all higher bits cleared. -/
def BitWriterInv (d : Nat) (g : Poly) (i : Nat) (acc : BitVec 32) : Prop :=
  (∀ b < bitWriterNbits d i, acc.getLsbD b = polyBitAt d g (32 * bitWriterWords d i + b)) ∧
  (∀ b, bitWriterNbits d i ≤ b → b < 32 → acc.getLsbD b = false)

theorem bitWriterInv_zero (d : Nat) (g : Poly) : BitWriterInv d g 0 0#32 :=
  ⟨fun b hb => by unfold bitWriterNbits at hb; simp at hb, fun _ _ _ => by simp⟩

private theorem foldl_bv32_spec (m : Nat) (h : Nat → Bool) :
    ((List.range m).foldl (fun acc t => acc + (h t).toNat * 2 ^ t) 0) < 2 ^ m ∧
    ∀ t < m, (((List.range m).foldl (fun acc t => acc + (h t).toNat * 2 ^ t) 0) / 2 ^ t) % 2 =
      (h t).toNat := by
  induction m with
  | zero => exact ⟨by simp, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨hlt, hget⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range r).foldl (fun acc t => acc + (h t).toNat * 2 ^ t) 0 = acc at hlt hget ⊢
    have hmulLe : (h r).toNat * 2 ^ r ≤ 2 ^ r := by cases h r <;> simp
    refine ⟨by rw [Nat.pow_succ]; omega, fun t ht => ?_⟩
    by_cases htr : t < r
    · have hpow : 2 ^ r = 2 ^ t * 2 ^ (r - t) := by
        rw [← Nat.pow_add, show t + (r - t) = r by omega]
      have hmul : (h r).toNat * 2 ^ r = 2 ^ t * ((h r).toNat * 2 ^ (r - t)) := by
        rw [hpow]; ac_rfl
      have hdiv : (acc + (h r).toNat * 2 ^ r) / 2 ^ t = acc / 2 ^ t + (h r).toNat * 2 ^ (r - t) :=
        by
        rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
      have heven : ((h r).toNat * 2 ^ (r - t)) % 2 = 0 := by
        have h2 : 2 ^ (r - t) = 2 ^ (r - t - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [h2, show (h r).toNat * (2 ^ (r - t - 1) * 2) =
          2 * ((h r).toNat * 2 ^ (r - t - 1)) by ac_rfl,
          Nat.mul_mod_right]
      rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod, hget t htr]
    · have hteq : t = r := by omega
      subst hteq
      rw [Nat.mul_comm (h t).toNat, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t),
        Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt (by cases h t <;> decide)]

/-- Exact `w`-th 32-bit little-endian word of `ByteEncode_d g`. -/
noncomputable def byteEncodeWord (d : Nat) (g : Poly) (w : Nat) : BitVec 32 :=
  BitVec.ofNat 32
    ((List.range 32).foldl (fun acc b => acc + (polyBitAt d g (32 * w + b)).toNat * 2 ^ b) 0)

theorem byteEncodeWord_getLsbD (d : Nat) (g : Poly) (w r : Nat) (hr : r < 32) :
    (byteEncodeWord d g w).getLsbD r = polyBitAt d g (32 * w + r) := by
  unfold byteEncodeWord
  have hs := foldl_bv32_spec 32 (fun b => polyBitAt d g (32 * w + b))
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs.1,
    Nat.testBit_eq_decide_div_mod_eq, hs.2 r hr]
  cases polyBitAt d g (32 * w + r) <;> rfl

/-- Exact 32-bit word stream of `ByteEncode_d g` (length `8 * d`). -/
noncomputable def byteEncodeWords (d : Nat) (g : Poly) : List (BitVec 32) :=
  (List.range (8 * d)).map (byteEncodeWord d g)

theorem byteEncodeWords_length (d : Nat) (g : Poly) : (byteEncodeWords d g).length = 8 * d := by
  simp [byteEncodeWords]

theorem u32ListToBytesLE_byteEncodeWords (d : Nat) (g : Poly) (hd : 0 < d) :
    u32ListToBytesLE (byteEncodeWords d g) = byteEncode d g := by
  refine u32ListToBytesLE_eq_byteEncode hd (byteEncodeWords_length d g) fun w hw r hr => ?_
  unfold byteEncodeWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw]
  exact byteEncodeWord_getLsbD d g w r hr

private theorem bv_getLsbD_eq_polyBitAt {d i : Nat} {g : Poly} {v : BitVec 32}
    (hd : 1 ≤ d) (hv : v.toNat = g.getD i 0) (_hlt : v.toNat < 2 ^ d) (j : Nat) (hj : j < d) :
    v.getLsbD j = polyBitAt d g (d * i + j) := by
  unfold polyBitAt
  have hdiv : (d * i + j) / d = i := by
    rw [Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (d * i + j) % d = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod, ← hv, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

/-- Bit-writer step when `nbits + d < 32` (no word flush). -/
theorem bitWriter_step_lt {d i : Nat} {g : Poly} {acc v : BitVec 32}
    (hd1 : 1 ≤ d) (hd12 : d ≤ 12) (hinv : BitWriterInv d g i acc)
    (hv : v.toNat = g.getD i 0) (hvLt : v.toNat < 2 ^ d)
    (hlt : bitWriterNbits d i + d < 32) :
    BitWriterInv d g (i + 1) (acc ||| (v <<< bitWriterNbits d i)) := by
  have hne : bitWriterEmits d i = false := by unfold bitWriterEmits; simp [Nat.not_le.mpr hlt]
  have hw' : bitWriterWords d (i + 1) = bitWriterWords d i := by
    rw [bitWriterWords_succ d i hd12, hne]; simp
  have hnb' : bitWriterNbits d (i + 1) = bitWriterNbits d i + d := by
    rw [bitWriterNbits_succ d i hd12, hne]; rfl
  have hpos : 32 * bitWriterWords d i + bitWriterNbits d i = d * i := by
    unfold bitWriterWords bitWriterNbits; omega
  refine ⟨fun b hb => ?_, fun b hb1 hb2 => ?_⟩
  · rw [hnb'] at hb; rw [hw']
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hbn : b < bitWriterNbits d i
    · simp only [hbn, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
      exact hinv.1 b hbn
    · have h0 : acc.getLsbD b = false := hinv.2 b (by omega) (by omega)
      simp only [h0, Bool.false_or, hbn, decide_false, Bool.not_false, Bool.true_and,
        show b < 32 by omega, decide_true]
      rw [bv_getLsbD_eq_polyBitAt hd1 hv hvLt (b - bitWriterNbits d i) (by omega)]
      congr 1; omega
  · rw [hnb'] at hb1
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have h0 : acc.getLsbD b = false := hinv.2 b (by omega) hb2
    have hge : d ≤ b - bitWriterNbits d i := by omega
    have hv0 : v.getLsbD (b - bitWriterNbits d i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hvLt (Nat.pow_le_pow_right (by decide) hge))
    simp [h0, hv0]

/-- Bit-writer step when `nbits + d ≥ 32` (flushes `byteEncodeWord d g (bitWriterWords d i)`). -/
theorem bitWriter_step_emit {d i : Nat} {g : Poly} {acc v : BitVec 32}
    (hd1 : 1 ≤ d) (hd12 : d ≤ 12) (hinv : BitWriterInv d g i acc)
    (hv : v.toNat = g.getD i 0) (hvLt : v.toNat < 2 ^ d)
    (hge : 32 ≤ bitWriterNbits d i + d) :
    acc ||| (v <<< bitWriterNbits d i) = byteEncodeWord d g (bitWriterWords d i) ∧
    BitWriterInv d g (i + 1) (v >>> (32 - bitWriterNbits d i)) := by
  have hem : bitWriterEmits d i = true := by unfold bitWriterEmits; simp [hge]
  have hw' : bitWriterWords d (i + 1) = bitWriterWords d i + 1 := by
    rw [bitWriterWords_succ d i hd12, hem]; rfl
  have hnb' : bitWriterNbits d (i + 1) = bitWriterNbits d i + d - 32 := by
    rw [bitWriterNbits_succ d i hd12, hem]; rfl
  have hnb32 : bitWriterNbits d i < 32 := bitWriterNbits_lt32 d i
  have hpos : 32 * bitWriterWords d i + bitWriterNbits d i = d * i := by
    unfold bitWriterWords bitWriterNbits; omega
  refine ⟨BitVec.eq_of_getLsbD_eq fun b hb32 => ?_, fun b hb => ?_, fun b hb1 hb2 => ?_⟩
  · rw [byteEncodeWord_getLsbD d g (bitWriterWords d i) b hb32,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hbn : b < bitWriterNbits d i
    · simp only [hbn, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
      exact hinv.1 b hbn
    · have h0 : acc.getLsbD b = false := hinv.2 b (by omega) hb32
      simp only [h0, Bool.false_or, hbn, decide_false, Bool.not_false, Bool.true_and, hb32,
        decide_true]
      rw [bv_getLsbD_eq_polyBitAt hd1 hv hvLt (b - bitWriterNbits d i) (by omega)]
      congr 1; omega
  · rw [hnb'] at hb; rw [hw']
    rw [BitVec.getLsbD_ushiftRight,
      bv_getLsbD_eq_polyBitAt hd1 hv hvLt (32 - bitWriterNbits d i + b) (by omega)]
    congr 1; omega
  · rw [hnb'] at hb1
    rw [BitVec.getLsbD_ushiftRight]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hvLt (Nat.pow_le_pow_right (by decide) (by omega)))

/-! ## 2. Compression Table Lookup & Exact `Compress_d` Soundness -/

/-- Exact multiplier `mulK` loaded from `4(ctbl)` for `kind : Fin 4` (`0` iff `d = 12`). -/
def core2EncMulK (kind : Fin 4) : BitVec 32 :=
  core2RodataWords.getD (12 + 4 * kind.val + 1) 0#32

/-- Exact rounding bias `addK` loaded from `8(ctbl)` / `12(ctbl)` for `kind : Fin 4`. -/
def core2EncAddK (kind : Fin 4) (biasMode : Bool) : BitVec 32 :=
  if kind.val = 3 then 0#32
  else core2RodataWords.getD (12 + 4 * kind.val + if biasMode then 3 else 2) 0#32

/-- Exact compressed/raw coefficient computed by `.Lenc_loop` for one 16-bit lane `x`. -/
noncomputable def core2EncCoeff (kind : Fin 4) (biasMode : Bool) (x : BitVec 32) : BitVec 32 :=
  if kind.val = 3 then x
  else (x * core2EncMulK kind + core2EncAddK kind biasMode) >>> (32 - core2KindD kind)

/-- 256-entry encoded polynomial produced by `.Lcmd_enc_comp` from buffer `buf` of `st`. -/
noncomputable def core2EncPoly (kind : Fin 4) (biasMode : Bool) (buf : Bool)
    (st : Fin 392 → BitVec 32) : Poly :=
  (List.range mlkemN).map fun i =>
    (core2EncCoeff kind biasMode (BitVec.ofNat 32 ((c2Poly st buf).getD i 0))).toNat

theorem core2EncPoly_length (kind : Fin 4) (biasMode buf : Bool) (st : Fin 392 → BitVec 32) :
    (core2EncPoly kind biasMode buf st).length = mlkemN := by
  simp [core2EncPoly]

/-- Exact equivalence of `core2EncPoly` to `BoringSsl.Ref.MlKem768.compressPoly` (`d ∈ {1,4,10}`)
or identity (`d = 12`) in canonical mode (`biasMode = false`) and `+2`-biased mode (`biasMode =
  true`). -/
theorem core2EncPoly_eq_ref (kind : Fin 4) (biasMode buf : Bool) (st : Fin 392 → BitVec 32)
    (hBound : ∀ i < mlkemN,
      if biasMode = false then (c2Poly st buf).getD i 0 < mlkemQ
      else if kind.val = 2 then (c2Poly st buf).getD i 0 ≤ 3332
      else if kind.val = 3 then (c2Poly st buf).getD i 0 < mlkemQ
      else (c2Poly st buf).getD i 0 ≤ 4997) :
    (∀ i < mlkemN, (core2EncPoly kind biasMode buf st).getD i 0 < 2 ^ core2KindD kind) ∧
    (kind.val = 3 → core2EncPoly kind biasMode buf st = c2Poly st buf) ∧
    (kind.val ≠ 3 → biasMode = false →
      core2EncPoly kind biasMode buf st = (c2Poly st buf).map (compress (core2KindD kind))) ∧
    (kind.val ≠ 3 → biasMode = true →
      core2EncPoly kind biasMode buf st =
        ((c2Poly st buf).map fun x => (x + 3327) % mlkemQ).map (compress (core2KindD kind))) := by
  have hAff : ∀ (d : Nat) (mulK addK : BitVec 32) (x : Nat), x < 65536 →
      ((BitVec.ofNat 32 x * mulK + addK) >>> (32 - d)).toNat =
        compressAffine32 d mulK.toNat addK.toNat x := by
    intro d mulK addK x hx
    unfold compressAffine32
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x < 2 ^ 32), Nat.shiftRight_eq_div_pow,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hCoeff : ∀ i (hi : i < mlkemN),
      let x := (c2Poly st buf).getD i 0
      (core2EncPoly kind biasMode buf st).getD i 0 =
        if kind.val = 3 then x
        else if biasMode then compress (core2KindD kind) ((x + 3327) % mlkemQ)
        else compress (core2KindD kind) x := by
    intro i hi
    have hb := hBound i hi
    have hxLt : (c2Poly st buf).getD i 0 < 65536 := by
      dsimp only [c2Poly]; exact polyOfWords128_getD_lt _ hi
    have hGet : (core2EncPoly kind biasMode buf st).getD i 0 =
        (core2EncCoeff kind biasMode (BitVec.ofNat 32 ((c2Poly st buf).getD i 0))).toNat := by
      unfold core2EncPoly; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi]; rfl
    rw [hGet]; unfold core2EncCoeff
    rcases kind with ⟨kv, hkv⟩
    have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp only [show (0 : Nat) ≠ 3 by decide, ↓reduceIte, core2EncMulK, core2EncAddK, core2KindD]
      cases biasMode
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
        rw [hAff 1 _ _ _ hxLt]
        have hm : (core2RodataWords.getD 13 0#32).toNat = 0x0013afb3 := by decide
        have ha : (core2RodataWords.getD 14 0#32).toNat = 0x40001ca6 := by decide
        rw [hm, ha]; exact (core2_compressAffine_all_eq.1 _ hb).1
      · simp only [↓reduceIte, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
          Bool.true_eq_false] at hb ⊢
        rw [hAff 1 _ _ _ hxLt]
        have hm : (core2RodataWords.getD 13 0#32).toNat = 0x0013afb3 := by decide
        have ha : (core2RodataWords.getD 15 0#32).toNat = 0x3fd8bd40 := by decide
        rw [hm, ha]; exact (core2_compressAffine_all_eq.2.2 _ hb).1
    · simp only [show (1 : Nat) ≠ 3 by decide, ↓reduceIte, core2EncMulK, core2EncAddK, core2KindD]
      cases biasMode
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
        rw [hAff 4 _ _ _ hxLt]
        have hm : (core2RodataWords.getD 17 0#32).toNat = 0x0013afb3 := by decide
        have ha : (core2RodataWords.getD 18 0#32).toNat = 0x0800394c := by decide
        rw [hm, ha]; exact (core2_compressAffine_all_eq.1 _ hb).2.1
      · simp only [↓reduceIte, show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide,
          Bool.true_eq_false] at hb ⊢
        rw [hAff 4 _ _ _ hxLt]
        have hm : (core2RodataWords.getD 17 0#32).toNat = 0x0013afb3 := by decide
        have ha : (core2RodataWords.getD 19 0#32).toNat = 0x07d8d9e6 := by decide
        rw [hm, ha]; exact (core2_compressAffine_all_eq.2.2 _ hb).2
    · simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, core2EncMulK, core2EncAddK, core2KindD]
      cases biasMode
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
        rw [hAff 10 _ _ _ hxLt]
        have hm : (core2RodataWords.getD 21 0#32).toNat = 0x0013afb6 := by decide
        have ha : (core2RodataWords.getD 22 0#32).toNat = 0x00200924 := by decide
        rw [hm, ha]; exact (core2_compressAffine_all_eq.1 _ hb).2.2
      · simp only [↓reduceIte, Bool.true_eq_false] at hb ⊢
        rw [hAff 10 _ _ _ hxLt]
        have hm : (core2RodataWords.getD 21 0#32).toNat = 0x0013afb6 := by decide
        have ha : (core2RodataWords.getD 23 0#32).toNat = 0xfff8a9b8 := by decide
        rw [hm, ha]; exact core2_compressAffine_all_eq.2.1 _ hb
    · simp only [↓reduceIte, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hLenPoly : (c2Poly st buf).length = mlkemN := by unfold c2Poly; exact polyOfWords128_length _
  refine ⟨fun i hi => ?_, fun h3 => ?_, fun hne hbf => ?_, fun hne hbt => ?_⟩
  · rw [hCoeff i hi]
    by_cases h3 : kind.val = 3
    · simp only [h3, ↓reduceIte]
      have hb := hBound i hi
      have hltQ : (c2Poly st buf).getD i 0 < mlkemQ := by
        cases biasMode <;> simp [h3] at hb <;> exact hb
      have hd12 : core2KindD kind = 12 := by unfold core2KindD; simp [h3]
      rw [hd12]; dsimp only [mlkemQ] at hltQ; omega
    · simp only [h3, ↓reduceIte]
      cases biasMode <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · apply List.ext_getElem (by rw [core2EncPoly_length, hLenPoly])
    intro i hi1 hi2
    have hiN : i < mlkemN := by rw [core2EncPoly_length] at hi1; exact hi1
    have h1 := hCoeff i hiN; simp only [h3, ↓reduceIte] at h1
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some] using h1
  · subst hbf
    apply List.ext_getElem (by rw [core2EncPoly_length, List.length_map, hLenPoly])
    intro i hi1 hi2
    have hiN : i < mlkemN := by rw [core2EncPoly_length] at hi1; exact hi1
    have h1 := hCoeff i hiN; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
    rw [List.getElem_map]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem (by omega : i < (c2Poly st buf).length), Option.getD_some] using h1
  · subst hbt
    apply List.ext_getElem (by rw [core2EncPoly_length, List.length_map, List.length_map, hLenPoly])
    intro i hi1 hi2
    have hiN : i < mlkemN := by rw [core2EncPoly_length] at hi1; exact hi1
    have h1 := hCoeff i hiN; simp only [hne, ↓reduceIte] at h1
    rw [List.getElem_map, List.getElem_map]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem (by omega : i < (c2Poly st buf).length), Option.getD_some] using h1

/-! ## 3. Full `.Lcmd_enc_comp` (`0x598 → 0x06c`/`0x070`) `Core2StreamExec` Spec -/

/-- Exact secret-independent PC trace of `.Lcmd_enc_comp` (`0x598 → 0x06c`/`0x070`). -/
noncomputable def c2CmdEncPcs (kind : Fin 4) (buf cmpMode clrFlag biasMode : Bool) :
    List (BitVec 32) :=
  let d := core2KindD kind
  [0x598#32, 0x59c#32] ++ (if clrFlag then [0x5a0#32] else []) ++
  [0x5a4#32, 0x5a8#32, 0x5ac#32] ++ fetchPcsOfLeak (c2GetBufPtrLeak buf 0x5b0#32) ++
  [0x5b0#32] ++ fetchPcsOfLeak (c2GetCtblLeak kind 0x5b4#32) ++
  [0x5b4#32, 0x5b8#32] ++
  (if kind.val = 3 then []
   else [0x5bc#32, 0x5c0#32, 0x5c4#32] ++ (if biasMode then [0x5c8#32] else [])) ++
  [0x5cc#32, 0x5d0#32, 0x5d4#32, 0x5d8#32, 0x5dc#32, 0x5e0#32, 0x5e4#32, 0x5e6#32] ++
  ((List.range 256).map fun i =>
    [0x5e8#32, 0x5ec#32, 0x5f0#32] ++
    (if kind.val = 3 then [] else [0x5f4#32, 0x5f8#32, 0x5fc#32]) ++
    [0x600#32, 0x604#32, 0x606#32, 0x608#32, 0x60c#32] ++
    (if bitWriterEmits d i then
      [0x610#32] ++
      (if cmpMode then [0x614#32, 0x616#32, 0x618#32, 0x61a#32, 0x61c#32, 0x61e#32]
       else [0x620#32]) ++
      [0x624#32, 0x628#32, 0x62c#32]
     else []) ++
    [0x630#32]).flatten ++
  [0x634#32] ++ (if cmpMode then [] else [0x638#32])

/-- CT compare accumulator over expected words `expWs` vs encoded words `encWs`. -/
def c2CmpFlagFold (initFlag : BitVec 32) (encWs expWs : List (BitVec 32)) : BitVec 32 :=
  (List.range encWs.length).foldl
    (fun acc w => acc ||| (expWs.getD w 0#32 ^^^ encWs.getD w 0#32)) initFlag

/-- Exact constant-time equality characterization of `c2CmpFlagFold`. -/
theorem c2CmpFlagFold_eq_zero_iff {encWs expWs : List (BitVec 32)}
    (hlen : expWs.length = encWs.length) :
    c2CmpFlagFold 0#32 encWs expWs = 0#32 ↔ encWs = expWs := by
  have hgo : ∀ m ≤ encWs.length,
      ((List.range m).foldl (fun acc w => acc ||| (expWs.getD w 0#32 ^^^ encWs.getD w 0#32)) 0#32 =
        0#32) ↔
      (∀ w < m, encWs.getD w 0#32 = expWs.getD w 0#32) := by
    intro m hm; induction m with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · intro h0 w hw
        have hor : ∀ a b : BitVec 32, (a ||| b) = 0#32 → a = 0#32 ∧ b = 0#32 := by
          intro a b h
          refine ⟨BitVec.eq_of_getLsbD_eq fun k _ => ?_, BitVec.eq_of_getLsbD_eq fun k _ => ?_⟩
          · have hk := congrArg (fun x : BitVec 32 => x.getLsbD k) h
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hk
            rw [BitVec.getLsbD_zero]; exact hk.1
          · have hk := congrArg (fun x : BitVec 32 => x.getLsbD k) h
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hk
            rw [BitVec.getLsbD_zero]; exact hk.2
        have ⟨hL, hR⟩ := hor _ _ h0
        by_cases hwr : w < r
        · exact (ih (by omega)).mp hL w hwr
        · have heq : w = r := by omega
          subst heq
          have hxor : ∀ a b : BitVec 32, (a ^^^ b) = 0#32 → b = a := fun a b h =>
            BitVec.eq_of_getLsbD_eq fun k _ => by
              have hk := congrArg (fun x : BitVec 32 => x.getLsbD k) h
              simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, bne_eq_false_iff_eq] at hk
              exact hk.symm
          exact hxor _ _ hR
      · intro hall
        rw [(ih (by omega)).mpr (fun w hw => hall w (by omega)), hall r (by omega),
          BitVec.xor_self, BitVec.or_zero]
  rw [c2CmpFlagFold, hgo encWs.length (Nat.le_refl _)]
  constructor
  · intro hall
    apply List.ext_getElem hlen.symm
    intro i hi1 hi2
    have h1 := hall i hi1
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some] using h1
  · intro heq w _; rw [heq]

/-- Pure `C2Reach` spec for `.Lcmd_enc_comp` prologue (`0x598 → 0x5e8`). -/
theorem c2_enc_prologue_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {arg : BitVec 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hx12 : regs.get .x12 = arg) (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
    let buf := ((arg >>> 2) &&& 1#32) != 0#32
    let cmpMode := (arg &&& 8#32) != 0#32
    let clrFlag := (arg &&& 16#32) != 0#32
    let biasMode := (arg &&& 128#32) != 0#32
    let st1 := if clrFlag then c2StackSet st ⟨3, by decide⟩ 0#32 else st
    ∃ regs' lk,
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x598⟩
        ⟨⟨regs', mkCore2Mem st1, csrs⟩, Int64.ofNat 0x5e8⟩ lk ∧
      C2LeakSafe lk ∧
      fetchPcsOfLeak lk =
        [0x598#32, 0x59c#32] ++ (if clrFlag then [0x5a0#32] else []) ++
        [0x5a4#32, 0x5a8#32, 0x5ac#32] ++ fetchPcsOfLeak (c2GetBufPtrLeak buf 0x5b0#32) ++
        [0x5b0#32] ++ fetchPcsOfLeak (c2GetCtblLeak kind 0x5b4#32) ++
        [0x5b4#32, 0x5b8#32] ++
        (if kind.val = 3 then []
         else [0x5bc#32, 0x5c0#32, 0x5c4#32] ++ (if biasMode then [0x5c8#32] else [])) ++
        [0x5cc#32, 0x5d0#32, 0x5d4#32, 0x5d8#32, 0x5dc#32, 0x5e0#32, 0x5e4#32, 0x5e6#32] ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 ∧
      regs'.get .x4 = BitVec.ofNat 32 (32 - core2KindD kind) ∧
      regs'.get .x5 = BitVec.ofNat 32 (core2KindD kind) ∧
      regs'.get .x6 = core2EncMulK kind ∧
      (kind.val ≠ 3 → regs'.get .x7 = core2EncAddK kind biasMode) ∧
      regs'.get .x8 = 0#32 ∧ regs'.get .x9 = 0#32 ∧
      regs'.get .x10 = polyBufAddr buf ∧
      regs'.get .x11 = polyBufAddr buf + 512#32 ∧
      (regs'.get .x27 == 0#32) = !cmpMode := by
  intro kind buf cmpMode clrFlag biasMode st1
  -- `0x598..0x5a4`: optional clear of `12(sp) = st[3]`
  have s0 := c2_step_imm (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x13) (v := arg &&& 16#32)
    (by decide) (c2_fd 0x598 4 ⟨.ANDI .x13 .x12 (.int64 16)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 16, rfl, by rw [hx12]; rfl⟩)))))
  let r1 := regs.set .x13 (arg &&& 16#32)
  have hbeqClr : (r1.get .x13 == r1.get .x0) = !clrFlag := by
    dsimp only [r1, clrFlag]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; simp [bne]
  have s1 := c2_step_branch (d := ⟨r1, mkCore2Mem st, csrs⟩) (tgt := 0x5a4) (taken := !clrFlag)
    (by decide) (by decide) (by decide)
    (c2_fd 0x59c 4 ⟨.BEQ .x13 .x0 (.int64 8)⟩ (by decide +kernel))
    (Or.inl ⟨.x13, .x0, rfl, hbeqClr⟩) (by decide)
  have hClr : ∃ lkC, C2Reach ⟨⟨r1, mkCore2Mem st, csrs⟩,
    Int64.ofNat (if !clrFlag then 0x5a4 else 0x5a0)⟩
      ⟨⟨r1, mkCore2Mem st1, csrs⟩, Int64.ofNat 0x5a4⟩ lkC ∧
      C2LeakSafe lkC ∧ fetchPcsOfLeak lkC = (if clrFlag then [0x5a0#32] else []) := by
    by_cases hC : clrFlag = true
    · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, st1]
      have sc := c2_step_sw_stack (regs := r1) (st := st) (csrs := csrs) (idx := ⟨3, by decide⟩)
        (by decide) (c2_fd 0x5a0 4 ⟨.SW .x0
          { base := .x2, offset := .int64 12 }⟩ (by decide +kernel))
        (by dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide), hx2]; decide)
      rw [RegFile.get_x0] at sc
      exact ⟨_, sc, c2LeakSafe_check_events _ (by decide +kernel), by decide⟩
    · have hCF : clrFlag = false := by cases h : clrFlag <;> simp_all
      simp only [hCF, Bool.not_false, Bool.false_eq_true, ↓reduceIte, st1]
      exact ⟨[], C2Reach.refl _, c2LeakSafe_nil, rfl⟩
  rcases hClr with ⟨lkC, hClrR, hClrS, hClrPcs⟩
  have hst1_4 : st1 ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st1]; cases clrFlag
    · exact hst4
    · rw [ite_eq_left rfl, c2StackSet_ne _ (by decide), hst4]
  -- `0x5a4..0x5b4`: `get_buf_ptr` + `.Lget_ctbl`
  have s2 := c2_step_imm (d := ⟨r1, mkCore2Mem st1, csrs⟩) (rd := .x10) (v := arg >>> 2)
    (by decide) (c2_fd 0x5a4 4 ⟨.SRLI .x10 .x12 2⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x12, 2, rfl, by decide, by
      dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide), hx12]; rfl⟩))))))
  let r2 := r1.set .x10 (arg >>> 2)
  have hBufBv : ((arg >>> 2) &&& 1#32) = if buf then 1#32 else 0#32 := by
    have haux : ∀ y : BitVec 32, (y &&& 1#32) = if ((y &&& 1#32) != 0#32) then 1#32 else 0#32 :=
      fun y => by
      have hlt : (y &&& 1#32).toNat < 2 := by wnf_omega
      by_cases h0 : (y &&& 1#32) = 0#32
      · simp [h0]
      · have h1 : (y &&& 1#32) = 1#32 := by
          apply BitVec.eq_of_toNat_eq
          have hne : (y &&& 1#32).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
          simp only [BitVec.toNat_ofNat]
          omega
        simp [h1]
    exact haux (arg >>> 2)
  have s3 := c2_step_imm (d := ⟨r2, mkCore2Mem st1, csrs⟩) (rd := .x10)
    (v := if buf then 1#32 else 0#32) (by decide)
    (c2_fd 0x5a8 4 ⟨.ANDI .x10 .x10 (.int64 1)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x10, 1, rfl, by
      dsimp only [r2]; rw [RegFile.get_set_same _ (by decide)]; exact hBufBv.symm⟩)))))
  let r3 := r2.set .x10 (if buf then 1#32 else 0#32)
  have s4 := c2_step_jal (d := ⟨r3, mkCore2Mem st1, csrs⟩) (tgt := 0x0e4) (by decide) (by decide)
    (by decide) (c2_fd 0x5ac 4 ⟨.JAL .x26 (.int64 (-1224))⟩ (by decide +kernel)) (by decide)
  let r4 := r3.set .x26 0x5b0#32
  have hBuf := c2_get_buf_ptr_spec (regs := r4) (st := st1) (csrs := csrs) (buf := buf)
    (ra := 0x5b0#32)
    (by dsimp only [r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hx2])
    (by dsimp only [r4]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
    (RegFile.get_set_same _ (by decide) _) (by decide)
  let r5 := r4.set .x10 (polyBufAddr buf)
  have s5 := c2_step_jal (d := ⟨r5, mkCore2Mem st1, csrs⟩) (tgt := 0x0f0) (by decide) (by decide)
    (by decide) (c2_fd 0x5b0 4 ⟨.JAL .x26 (.int64 (-1216))⟩ (by decide +kernel)) (by decide)
  let r6 := r5.set .x26 0x5b4#32
  obtain ⟨r7, hCtbl, hr7_5, hr7_14, hr7Pres⟩ := c2_get_ctbl_spec (regs := r6) (st := st1)
    (csrs := csrs) (arg := arg) (ra := 0x5b4#32)
    (by dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hx2])
    (by dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hx12])
    (RegFile.get_set_same _ (by decide) _) (by decide) hst1_4
  -- `0x5b4..0x5cc`: load `mulK` (`x6`) and optional `addK` (`x7`)
  have s6 := c2_step_lw_rodata (regs := r7) (st := st1) (csrs := csrs)
    (idx := ⟨12 + 4 * kind.val + 1, by have := kind.isLt; omega⟩) (by decide)
    (c2_fd 0x5b4 4 ⟨.LW .x6 { base := .x14, offset := .int64 4 }⟩ (by decide +kernel))
    (by rw [hr7_14]; exact (show ∀ k : Fin 4,
      0x0758#32 + BitVec.ofNat 32 (4 * (12 + 4 * k.val)) + (4 : Int64).toBitVec.setWidth 32 =
        0x0758#32 + BitVec.ofNat 32 (4 * (12 + 4 * k.val + 1)) by decide) kind)
  let r8 := r7.set .x6 (core2EncMulK kind)
  have hMulZero : (core2EncMulK kind == 0#32) = decide (kind.val = 3) := by
    have hfin : ∀ k : Fin 4, (core2EncMulK k == 0#32) = decide (k.val = 3) := by decide
    exact hfin kind
  have s7 := c2_step_branch (d := ⟨r8, mkCore2Mem st1, csrs⟩) (tgt := 0x5cc)
    (taken := decide (kind.val = 3)) (by decide) (by decide) (by decide)
    (c2_fd 0x5b8 4 ⟨.BEQ .x6 .x0 (.int64 20)⟩ (by decide +kernel))
    (Or.inl ⟨.x6, .x0, rfl, by
      dsimp only [r8]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0, hMulZero]⟩)
    (by decide)
  have hAddK : ∃ rM lkM,
      C2Reach ⟨⟨r8, mkCore2Mem st1, csrs⟩,
        Int64.ofNat (if decide (kind.val = 3) then 0x5cc else 0x5bc)⟩
        ⟨⟨rM, mkCore2Mem st1, csrs⟩, Int64.ofNat 0x5cc⟩ lkM ∧
      C2LeakSafe lkM ∧
      fetchPcsOfLeak lkM = (if kind.val = 3 then []
        else [0x5bc#32, 0x5c0#32, 0x5c4#32] ++ (if biasMode then [0x5c8#32] else [])) ∧
      (kind.val ≠ 3 → rM.get .x7 = core2EncAddK kind biasMode) ∧
      (∀ r, r ≠ .x7 → r ≠ .x15 → rM.get r = r8.get r) := by
    by_cases h3 : kind.val = 3
    · simp only [h3, decide_true, ↓reduceIte]
      exact ⟨r8, [], C2Reach.refl _, c2LeakSafe_nil, rfl, fun hn => absurd rfl hn, fun _ _ _ => rfl⟩
    · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hkLt3 : kind.val < 3 := by have := kind.isLt; omega
      have m0 := c2_step_lw_rodata (regs := r8) (st := st1) (csrs := csrs)
        (idx := ⟨12 + 4 * kind.val + 2, by omega⟩) (by decide)
        (c2_fd 0x5bc 4 ⟨.LW .x7 { base := .x14, offset := .int64 8 }⟩ (by decide +kernel))
        (by dsimp only [r8]; rw [RegFile.get_set_of_ne _ (by decide), hr7_14]
            exact (show ∀ k : Fin 4,
              0x0758#32 + BitVec.ofNat 32 (4 * (12 + 4 * k.val)) +
                (8 : Int64).toBitVec.setWidth 32 =
                0x0758#32 + BitVec.ofNat 32 (4 * (12 + 4 * k.val + 2)) by decide) kind)
      let rm1 := r8.set .x7 (core2RodataWords.getD (12 + 4 * kind.val + 2) 0#32)
      have hrm1_12 : rm1.get .x12 = arg := by
        dsimp only [rm1, r8]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hr7Pres .x12 (by decide) (by decide) (by decide)]
        dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hx12]
      have m1 := c2_step_imm (d := ⟨rm1, mkCore2Mem st1, csrs⟩) (rd := .x15) (v := arg &&& 128#32)
        (by decide) (c2_fd 0x5c0 4 ⟨.ANDI .x15 .x12 (.int64 128)⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 128, rfl, by rw [hrm1_12]; rfl⟩)))))
      let rm2 := rm1.set .x15 (arg &&& 128#32)
      have hbeqB : (rm2.get .x15 == rm2.get .x0) = !biasMode := by
        dsimp only [rm2, biasMode]; rw [RegFile.get_set_same _ (by decide),
                                                                     RegFile.get_x0]; simp [bne]
      have m2 := c2_step_branch (d := ⟨rm2, mkCore2Mem st1, csrs⟩) (tgt := 0x5cc)
        (taken := !biasMode) (by decide) (by decide) (by decide)
        (c2_fd 0x5c4 4 ⟨.BEQ .x15 .x0 (.int64 8)⟩ (by decide +kernel))
        (Or.inl ⟨.x15, .x0, rfl, hbeqB⟩) (by decide)
      by_cases hB : biasMode = true
      · simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at m2 ⊢
        have m3 := c2_step_lw_rodata (regs := rm2) (st := st1) (csrs := csrs)
          (idx := ⟨12 + 4 * kind.val + 3, by omega⟩) (by decide)
          (c2_fd 0x5c8 4 ⟨.LW .x7 { base := .x14, offset := .int64 12 }⟩ (by decide +kernel))
          (by dsimp only [rm2, rm1, r8]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr7_14]
              exact (show ∀ k : Fin 4,
                0x0758#32 + BitVec.ofNat 32 (4 * (12 + 4 * k.val)) +
                  (12 : Int64).toBitVec.setWidth 32 =
                  0x0758#32 + BitVec.ofNat 32 (4 * (12 + 4 * k.val + 3)) by decide) kind)
        let rm3 := rm2.set .x7 (core2RodataWords.getD (12 + 4 * kind.val + 3) 0#32)
        refine ⟨rm3, _, ((m0.trans m1).trans m2).trans m3,
          c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                  (c2LeakSafe_cons trivial
                    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                      (c2LeakSafe_cons trivial c2LeakSafe_nil)))))),
          by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append],
          fun _ => by rw [RegFile.get_set_same _ (by decide)]; unfold core2EncAddK; simp [h3],
          fun r h7 h15 => by
            dsimp only [rm3, rm2, rm1]; rw [RegFile.get_set_of_ne _ h7.symm,
              RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h7.symm]⟩
      · have hBF : biasMode = false := by cases h : biasMode <;> simp_all
        simp only [hBF, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.append_nil] at m2 ⊢
        refine ⟨rm2, _, (m0.trans m1).trans m2,
          c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                  (c2LeakSafe_cons trivial c2LeakSafe_nil)))),
          by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append],
          fun _ => by
            dsimp only [rm2, rm1]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide)]; unfold core2EncAddK; simp [h3],
          fun r h7 h15 => by
            dsimp only [rm2, rm1]; rw [RegFile.get_set_of_ne _ h15.symm,
              RegFile.get_set_of_ne _ h7.symm]⟩
  rcases hAddK with ⟨rM, lkM, hMR, hMS, hMPcs, hrM7, hrMPres⟩
  -- `0x5cc..0x5e6 → 0x5e8`
  have hrM12 : rM.get .x12 = arg := by
    rw [hrMPres .x12 (by decide) (by decide)]; dsimp only [r8]
    rw [RegFile.get_set_of_ne _ (by decide), hr7Pres .x12 (by decide) (by decide) (by decide)]
    dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hx12]
  have hrM5 : rM.get .x5 = BitVec.ofNat 32 (core2KindD kind) := by
    rw [hrMPres .x5 (by decide) (by decide)]; dsimp only [r8]
    rw [RegFile.get_set_of_ne _ (by decide), hr7_5]
  have hrM10 : rM.get .x10 = polyBufAddr buf := by
    rw [hrMPres .x10 (by decide) (by decide)]; dsimp only [r8]
    rw [RegFile.get_set_of_ne _ (by decide), hr7Pres .x10 (by decide) (by decide) (by decide)]
    dsimp only [r6, r5]; rw [RegFile.get_set_of_ne _ (by decide),
                                                           RegFile.get_set_same _ (by decide)]
  have e0 := c2_step_imm (d := ⟨rM, mkCore2Mem st1, csrs⟩) (rd := .x15) (v := 32#32) (by decide)
    (c2_fd 0x5cc 4 ⟨.ADDI .x15 .x0 (.int64 32)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 32, rfl, by rw [RegFile.get_x0]; decide⟩)
  let re1 := rM.set .x15 32#32
  have hSubD : 32#32 - BitVec.ofNat 32 (core2KindD kind) =
    BitVec.ofNat 32 (32 - core2KindD kind) := by
    have hfin : ∀ k : Fin 4, 32#32 - BitVec.ofNat 32 (core2KindD k) =
        BitVec.ofNat 32 (32 - core2KindD k) := by decide
    exact hfin kind
  have e1 := c2_step_alu3 (d := ⟨re1, mkCore2Mem st1, csrs⟩) (rd := .x4)
    (v := BitVec.ofNat 32 (32 - core2KindD kind)) (by decide)
    (c2_fd 0x5d0 4 ⟨.SUB .x4 .x15 .x5⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x15, .x5, rfl, by
      dsimp only [re1]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hrM5, hSubD]⟩))
  let re2 := re1.set .x4 (BitVec.ofNat 32 (32 - core2KindD kind))
  have e2 := c2_step_imm (d := ⟨re2, mkCore2Mem st1, csrs⟩) (rd := .x27) (v := arg &&& 8#32)
    (by decide) (c2_fd 0x5d4 4 ⟨.ANDI .x27 .x12 (.int64 8)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 8, rfl, by
      dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hrM12]; rfl⟩)))))
  let re3 := re2.set .x27 (arg &&& 8#32)
  have e3 := c2_step_imm (d := ⟨re3, mkCore2Mem st1, csrs⟩) (rd := .x26) (v := arg >>> 5)
    (by decide) (c2_fd 0x5d8 4 ⟨.SRLI .x26 .x12 5⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x12, 5, rfl, by decide, by
      dsimp only [re3, re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hrM12]; rfl⟩))))))
  let re4 := re3.set .x26 (arg >>> 5)
  have e4 := c2_step_imm (d := ⟨re4, mkCore2Mem st1, csrs⟩) (rd := .x26)
    (v := (arg >>> 5) &&& 3#32) (by decide)
    (c2_fd 0x5dc 4 ⟨.ANDI .x26 .x26 (.int64 3)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x26, 3, rfl, by
      dsimp only [re4]; rw [RegFile.get_set_same _ (by decide)]; rfl⟩)))))
  let re5 := re4.set .x26 ((arg >>> 5) &&& 3#32)
  have e5 := c2_step_imm (d := ⟨re5, mkCore2Mem st1, csrs⟩) (rd := .x11)
    (v := polyBufAddr buf + 512#32) (by decide)
    (c2_fd 0x5e0 4 ⟨.ADDI .x11 .x10 (.int64 512)⟩ (by decide +kernel))
    (Or.inl ⟨.x10, 512, rfl, by
      dsimp only [re5, re4, re3, re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hrM10]; rfl⟩)
  let re6 := re5.set .x11 (polyBufAddr buf + 512#32)
  have e6 := c2_step_imm (d := ⟨re6, mkCore2Mem st1, csrs⟩) (rd := .x8) (v := 0#32) (by decide)
    (c2_fd 0x5e4 2 ⟨.ADDI .x8 .x0 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
  let re7 := re6.set .x8 0#32
  have e7 := c2_step_imm (d := ⟨re7, mkCore2Mem st1, csrs⟩) (rd := .x9) (v := 0#32) (by decide)
    (c2_fd 0x5e6 2 ⟨.ADDI .x9 .x0 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
  let re8 := re7.set .x9 0#32
  have hre8Pres : ∀ r, r ≠ .x4 → r ≠ .x8 → r ≠ .x9 → r ≠ .x11 → r ≠ .x15 → r ≠ .x26 → r ≠ .x27 →
      re8.get r = rM.get r := by
    intro r h4 h8 h9 h11 h15 h26 h27
    dsimp only [re8, re7, re6, re5, re4, re3, re2, re1]
    rw [RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h8.symm,
      RegFile.get_set_of_ne _ h11.symm, RegFile.get_set_of_ne _ h26.symm,
      RegFile.get_set_of_ne _ h26.symm, RegFile.get_set_of_ne _ h27.symm,
      RegFile.get_set_of_ne _ h4.symm, RegFile.get_set_of_ne _ h15.symm]
  have hPre1 := (s0.trans s1).trans hClrR
  have hPre2 := (((s2.trans s3).trans s4).trans hBuf).trans (s5.trans hCtbl)
  have hPre3 := s6.trans s7
  have hEnd := ((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7
  refine ⟨re8, _, (((hPre1.trans hPre2).trans hPre3).trans hMR).trans hEnd,
    c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append
      (c2LeakSafe_append (by cases clrFlag <;> exact c2LeakSafe_check_events _
                               (by decide +kernel)) hClrS)
      (c2LeakSafe_append
        (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
          (c2GetBufPtrLeak_safe buf 0x5b0#32))
        (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
          (c2GetCtblLeak_safe kind 0x5b4#32))))
      (c2LeakSafe_append
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons trivial c2LeakSafe_nil))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons trivial c2LeakSafe_nil))))
      hMS) (c2LeakSafe_check_events _ (by decide +kernel)),
    by simp only [fetchPcsOfLeak_append, hClrPcs, hMPcs, fetchPcsOfLeak, List.cons_append,
        List.nil_append, List.append_assoc]; rfl,
    by rw [hre8Pres .x2 (by decide) (by decide) (by decide) (by
                                                               decide)
                                                                 (by decide) (by decide)
                                                                       (by decide),
        hrMPres .x2 (by decide) (by decide)]; dsimp only [r8]
       rw [RegFile.get_set_of_ne _ (by decide), hr7Pres .x2 (by decide) (by decide) (by decide)]
       dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), hx2],
    by rw [hre8Pres .x3 (by decide) (by decide) (by decide) (by
                                                               decide)
                                                                 (by decide) (by decide)
                                                                       (by decide),
        hrMPres .x3 (by decide) (by decide)]; dsimp only [r8]
       rw [RegFile.get_set_of_ne _ (by decide), hr7Pres .x3 (by decide) (by decide) (by decide)]
       dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), hx3],
    by dsimp only [re8, re7, re6, re5, re4, re3, re2]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    by rw [hre8Pres .x5 (by decide) (by decide) (by decide) (by
                                                               decide)
                                                                 (by decide) (by decide)
                                                                       (by decide), hrM5],
    by rw [hre8Pres .x6 (by decide) (by decide) (by decide) (by
                                                               decide)
                                                                 (by decide) (by decide)
                                                                       (by decide),
        hrMPres .x6 (by decide) (by decide)]; exact RegFile.get_set_same _ (by decide) _,
    fun hn => by rw [hre8Pres .x7 (by decide) (by decide) (by
                                                             decide)
                                                               (by decide) (by decide) (by decide)
                                                                     (by decide),
        hrM7 hn],
    by dsimp only [re8, re7]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_same _ (by decide)],
    RegFile.get_set_same _ (by decide) _,
    by rw [hre8Pres .x10 (by decide) (by decide) (by decide) (by
                                                                decide)
                                                                  (by decide) (by decide)
                                                                        (by decide), hrM10],
    by dsimp only [re8, re7, re6]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    by dsimp only [re8, re7, re6, re5, re4, re3, cmpMode]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; simp [bne]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
