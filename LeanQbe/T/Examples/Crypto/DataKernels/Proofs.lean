/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.DataKernels.Spec
public import LeanQbe.T.Examples.Crypto.DataKernels.Program
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.Bytes
import Kraken.ToBytes
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.FastInterp.WordBitLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Functional Correctness Proofs (`<= std3`) for High-Speed SWAR Data Kernels (`DataKernels.Proofs`)

Proves end-to-end separation-logic `Func.wp` and `ModuleOk` (`<= std3`, `0` sorry, `0` `bv_decide`,
`0` `native_decide`) for all four verified data-processing kernels against `DataKernels.Spec`:
1. `memchrSwar_wp`: Mycroft 8-byte SWAR zero-byte search `(v - 0x0101...) & ~v & 0x8080...` + `ctz`
   returns `BitVec.ofNat 64 (memchrSpec bs needle)`.
2. `popcntBuf_wp` & `popcntBufHw_wp`: both the dual-arch 4×-unrolled (32 B/iter) Carry-Save Adder
   + SWAR `popcnt_buf` and the 4×-unrolled hardware `popcnt` `popcnt_buf_hw` return
   `BitVec.ofNat 64 (popcntBufSpec bs)`.
3. `utf8Validate_wp`: unaligned 16-byte + 8-byte SWAR ASCII fast-skip + RFC 3629 §4 multibyte
   validator returns `1#64` iff `utf8ValidSpec bs = true` (`↔ Utf8Valid bs`), else `0#64`.
4. `dataKernelsModule_ok` & `popcntHwModule_ok`: closed `ModuleOk` certificates ready for dual-arch
   `x86-64` and `AArch64` `Realization byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.DataKernels

open Std.ExtHashMap LeanQbe.T
open scoped LeanQbe.T

@[expose] public section

/-! ## 1. Separation-Logic Contracts & Module Environments -/

/-- Contract for `memchr_swar(buf, len, needle) -> idx`. -/
def memchrSwarContract : Spec [i64, i64, i64] [i64] := fun (buf, len, needle, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    (bytes buf bs ⋆ R) m ∧
    len.toNat = bs.length ∧
    bs.length < 2 ^ 60 ∧
    Q (BitVec.ofNat 64 (memchrSpec bs (UInt8.ofNat (needle.toNat % 256))), ()) m

/-- Contract for `popcnt_buf(buf, len) -> count` (and `popcnt_buf_hw`). -/
def popcntBufContract : Spec [i64, i64] [i64] := fun (buf, len, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    (bytes buf bs ⋆ R) m ∧
    len.toNat = bs.length ∧
    bs.length < 2 ^ 60 ∧
    Q (BitVec.ofNat 64 (popcntBufSpec bs), ()) m

/-- Contract for `utf8_validate(buf, len) -> valid_01`. -/
def utf8ValidateContract : Spec [i64, i64] [i64] := fun (buf, len, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    (bytes buf bs ⋆ R) m ∧
    len.toNat = bs.length ∧
    bs.length < 2 ^ 60 ∧
    Q (if utf8ValidSpec bs then 1#64 else 0#64, ()) m

/-- Closed specification environment for `dataKernelsModule`. -/
def dataKernelsEnv : Env
  | "memchr_swar",   [.bits 64, .bits 64, .bits 64], [.bits 64] => memchrSwarContract
  | "popcnt_buf",    [.bits 64, .bits 64],           [.bits 64] => popcntBufContract
  | "utf8_validate", [.bits 64, .bits 64],           [.bits 64] => utf8ValidateContract
  | _, _, _ => fun _ _ _ _ => False

/-- Closed specification environment for `popcntHwModule`. -/
def popcntHwEnv : Env
  | "popcnt_buf_hw", [.bits 64, .bits 64], [.bits 64] => popcntBufContract
  | _, _, _ => fun _ _ _ _ => False

/-- Little-endian `Nat` value of a byte slice. -/
def packBytesLE : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * packBytesLE rest

/-- Little-endian 64-bit word packed from an 8-byte slice. -/
def pack8LE (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (packBytesLE bs)

end

public section

/-! ## 2. Unaligned 8-Byte Word Packing & Byte-Slice Memory Load Lemmas -/

theorem packBytesLE_lt : ∀ (bs : List UInt8), packBytesLE bs < 256 ^ bs.length
  | [] => by simp [packBytesLE]
  | b :: rest => by
    simp only [packBytesLE, List.length_cons, Nat.pow_succ]
    have hb := b.toNat_lt
    have hr := packBytesLE_lt rest
    omega

theorem pack8LE_toNat {bs : List UInt8} (h8 : bs.length = 8) :
    (pack8LE bs).toNat = packBytesLE bs := by
  have hlt : packBytesLE bs < 2 ^ 64 := by
    have h := packBytesLE_lt bs
    rw [h8, show (256 : Nat) ^ 8 = 2 ^ 64 by decide] at h
    exact h
  dsimp only [pack8LE]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem int_ofBytes_eq_packBytesLE :
    ∀ (bs : List UInt8), Int.ofBytes bs = (packBytesLE bs : Int)
  | [] => rfl
  | b :: rest => by
    simp only [Int.ofBytes_cons, packBytesLE, int_ofBytes_eq_packBytesLE rest,
      Int.natCast_add, Int.natCast_mul]
    omega

private theorem int_toBytes8_packBytesLE {bs : List UInt8} (h8 : bs.length = 8) :
    Int.toBytes 8 (packBytesLE bs : Int) = bs := by
  rw [← int_ofBytes_eq_packBytesLE bs]
  have htb := Int.toBytes_ofBytes_all bs
  rwa [h8] at htb

theorem load64_bytes_at {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 off) = some (pack8LE ((bs.drop off).take 8)) := by
  let sl := (bs.drop off).take 8
  have hsl_len : sl.length = 8 := by
    dsimp only [sl]
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have htb : Int.toBytes 8 ((pack8LE sl).toNat : Int) = sl := by
    rw [pack8LE_toNat hsl_len]
    exact int_toBytes8_packBytesLE hsl_len
  have hslice := LeanQbe.T.FC.bytes_slice base bs off 8 hoff hlen
  have hm' :
      (Eq ((Int.toBytes 8 ((pack8LE sl).toNat : Int)).At (base + BitVec.ofNat 64 off)) ⋆
        ((bytes base (bs.take off) ⋆
          bytes (base + BitVec.ofNat 64 (off + 8)) (bs.drop (off + 8))) ⋆ R)) m := by
    rw [hslice] at hm
    rw [htb]
    change (bytes (base + BitVec.ofNat 64 off) sl ⋆ _) m
    exact sep_cast hm (by ac_rfl)
  simpa [sl] using loadVal_toBytes_bits (n := 64) (by decide) hm'

private theorem testBit_add_mul_256 (a b i : Nat) (hb : b < 256) :
    (b + 256 * a).testBit i = if i < 8 then b.testBit i else a.testBit (i - 8) := by
  by_cases hi : i < 8
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have h256 : 256 = 2 ^ i * 2 ^ (8 - i) := by
      rw [← Nat.pow_add, show i + (8 - i) = 8 by omega]
    have hdiv : (b + 256 * a) / 2 ^ i = b / 2 ^ i + 2 * (2 ^ (7 - i) * a) := by
      have hsub : 2 ^ (8 - i) = 2 * 2 ^ (7 - i) := by
        rw [show 8 - i = 1 + (7 - i) by omega, Nat.pow_add, Nat.pow_one]
      rw [h256, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
          hsub, Nat.mul_assoc]
    have hmod2 : (1 &&& (b / 2 ^ i + 2 * (2 ^ (7 - i) * a))) = (1 &&& (b / 2 ^ i)) := by
      rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod,
          Nat.add_mul_mod_self_left]
    rw [hdiv, hmod2]
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
      have hsum : 8 + (i - 8) = i := by omega
      conv => lhs; rw [← hsum, Nat.pow_add, show (2 : Nat) ^ 8 = 256 by decide]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem nat_and_pow256_split (a b c d : Nat) (hb : b < 256) (hd : d < 256) :
    (b + 256 * a) &&& (d + 256 * c) = (b &&& d) + 256 * (a &&& c) := by
  have hbd : b &&& d < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hb
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_add_mul_256 a b i hb, testBit_add_mul_256 c d i hd,
      testBit_add_mul_256 (a &&& c) (b &&& d) i hbd]
  by_cases hi : i < 8 <;> simp [hi, Nat.testBit_and]

private theorem nat_xor_pow256_split (a b c d : Nat) (hb : b < 256) (hd : d < 256) :
    (b + 256 * a) ^^^ (d + 256 * c) = (b ^^^ d) + 256 * (a ^^^ c) := by
  have hbd : b ^^^ d < 256 := by
    have hu : ((UInt8.ofNat b) ^^^ (UInt8.ofNat d)).toNat < 256 := UInt8.toNat_lt _
    simpa [UInt8.toNat_xor, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] using hu
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_add_mul_256 a b i hb, testBit_add_mul_256 c d i hd,
      testBit_add_mul_256 (a ^^^ c) (b ^^^ d) i hbd]
  by_cases hi : i < 8 <;> simp [hi, Nat.testBit_xor]

/-! ## 3. Mycroft SWAR Zero-Byte Algebra & `ctz` Soundness (`memchr_swar`) -/

private def onesNat : Nat → Nat
  | 0 => 0
  | m + 1 => 1 + 256 * onesNat m

private def highsNat : Nat → Nat
  | 0 => 0
  | m + 1 => 128 + 256 * highsNat m

private theorem onesNat_lt : ∀ m, onesNat m < 256 ^ m
  | 0 => by simp [onesNat]
  | m + 1 => by simp only [onesNat, Nat.pow_succ]; have := onesNat_lt m; omega

private theorem highsNat_lt : ∀ m, highsNat m < 256 ^ m
  | 0 => by simp [highsNat]
  | m + 1 => by simp only [highsNat, Nat.pow_succ]; have := highsNat_lt m; omega

private theorem byte_swar_nonzero_chk0 :
    ((List.range 64).all fun k =>
      let v := k + 1
      (((v - 1) &&& (255 - v)) &&& 128) == 0) = true := by decide

private theorem byte_swar_nonzero_chk1 :
    ((List.range 64).all fun k =>
      let v := 65 + k
      (((v - 1) &&& (255 - v)) &&& 128) == 0) = true := by decide

private theorem byte_swar_nonzero_chk2 :
    ((List.range 64).all fun k =>
      let v := 129 + k
      (((v - 1) &&& (255 - v)) &&& 128) == 0) = true := by decide

private theorem byte_swar_nonzero_chk3 :
    ((List.range 63).all fun k =>
      let v := 193 + k
      (((v - 1) &&& (255 - v)) &&& 128) == 0) = true := by decide

private theorem byte_swar_nonzero {v : Nat} (h1 : 1 ≤ v) (h255 : v < 256) :
    (((v - 1) &&& (255 - v)) &&& 128) = 0 := by
  by_cases c0 : v ≤ 64
  · have hm := List.all_eq_true.mp byte_swar_nonzero_chk0 (v - 1) (List.mem_range.mpr (by omega))
    rw [show v - 1 + 1 = v by omega, beq_iff_eq] at hm; exact hm
  · by_cases c1 : v ≤ 128
    · have hm := List.all_eq_true.mp byte_swar_nonzero_chk1 (v - 65) (List.mem_range.mpr (by omega))
      rw [show 65 + (v - 65) = v by omega, beq_iff_eq] at hm; exact hm
    · by_cases c2 : v ≤ 192
      · have hm := List.all_eq_true.mp byte_swar_nonzero_chk2 (v - 129)
          (List.mem_range.mpr (by omega))
        rw [show 129 + (v - 129) = v by omega, beq_iff_eq] at hm; exact hm
      · have hm := List.all_eq_true.mp byte_swar_nonzero_chk3 (v - 193)
          (List.mem_range.mpr (by omega))
        rw [show 193 + (v - 193) = v by omega, beq_iff_eq] at hm; exact hm

private def swarMaskNat (m V : Nat) : Nat :=
  (((V + 256 ^ m - onesNat m) % 256 ^ m) &&& ((256 ^ m - 1) - V)) &&& highsNat m

private theorem swarMaskNat_step_nonzero {m : Nat} {b : UInt8} {V : Nat}
    (hb : b ≠ 0) (hV : V < 256 ^ m) :
    swarMaskNat (m + 1) (b.toNat + 256 * V) = 256 * swarMaskNat m V := by
  have hb0 : 1 ≤ b.toNat := by
    have : b.toNat ≠ 0 := fun h => hb (UInt8.toNat.inj h)
    omega
  have hb256 := b.toNat_lt
  have hones := onesNat_lt m
  dsimp only [swarMaskNat, onesNat, highsNat]
  have hsub :
      (b.toNat + 256 * V + 256 ^ (m + 1) - (1 + 256 * onesNat m)) % 256 ^ (m + 1) =
        (b.toNat - 1) + 256 * ((V + 256 ^ m - onesNat m) % 256 ^ m) := by
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ m) 256]
    by_cases hle : onesNat m ≤ V
    · have heq1 : b.toNat + 256 * V + 256 * 256 ^ m - (1 + 256 * onesNat m) =
          ((b.toNat - 1) + 256 * (V - onesNat m)) + 256 * 256 ^ m := by omega
      have hlt1 : (b.toNat - 1) + 256 * (V - onesNat m) < 256 * 256 ^ m := by omega
      have heq2 : V + 256 ^ m - onesNat m = (V - onesNat m) + 256 ^ m := by omega
      have hlt2 : V - onesNat m < 256 ^ m := by omega
      rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
          heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    · have heq1 : b.toNat + 256 * V + 256 * 256 ^ m - (1 + 256 * onesNat m) =
          (b.toNat - 1) + 256 * (V + 256 ^ m - onesNat m) := by omega
      have hlt2 : V + 256 ^ m - onesNat m < 256 ^ m := by omega
      have hlt1 : (b.toNat - 1) + 256 * (V + 256 ^ m - onesNat m) < 256 * 256 ^ m := by omega
      rw [heq1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hnot : (256 ^ (m + 1) - 1) - (b.toNat + 256 * V) =
      (255 - b.toNat) + 256 * ((256 ^ m - 1) - V) := by
    rw [Nat.pow_succ]; omega
  rw [hsub, hnot,
    nat_and_pow256_split _ _ _ _ (by omega) (by omega),
    nat_and_pow256_split _ _ _ _ (Nat.lt_of_le_of_lt Nat.and_le_left (by omega)) (by omega),
    byte_swar_nonzero hb0 hb256, Nat.zero_add]

private theorem swarMaskNat_step_zero {m V : Nat} (_hV : V < 256 ^ m) :
    swarMaskNat (m + 1) (256 * V) % 256 = 128 := by
  have hones := onesNat_lt m
  dsimp only [swarMaskNat, onesNat, highsNat]
  let S := (256 * V + 256 ^ (m + 1) - (1 + 256 * onesNat m)) % 256 ^ (m + 1)
  have hsub_mod : S % 256 = 255 := by
    dsimp only [S]
    have hdvd : 256 ∣ 256 ^ (m + 1) := ⟨256 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have hq : 256 * V + 256 ^ (m + 1) - (1 + 256 * onesNat m) =
        255 + 256 * (V + 256 ^ m - 1 - onesNat m) := by
      rw [Nat.pow_succ]; omega
    rw [hq, Nat.add_mul_mod_self_left]
  have hnot : (256 ^ (m + 1) - 1) - 256 * V = 255 + 256 * ((256 ^ m - 1) - V) := by
    rw [Nat.pow_succ]; omega
  have hS : S = 255 + 256 * (S / 256) := by
    have hd := (Nat.div_add_mod S 256).symm
    omega
  change ((S &&& ((256 ^ (m + 1) - 1) - 256 * V)) &&& (128 + 256 * highsNat m)) % 256 = 128
  rw [hS, hnot,
    nat_and_pow256_split _ _ _ _ (by decide) (by decide),
    nat_and_pow256_split _ _ _ _ (by decide) (by decide)]
  have hlo : ((255 &&& 255) &&& 128) = 128 := by decide
  rw [hlo, Nat.add_mul_mod_self_left]

private theorem swarMaskNat_spec :
    ∀ (vs : List UInt8),
      let m := vs.length
      let mask := swarMaskNat m (packBytesLE vs)
      if memchrSpec vs 0 < m then
        let k := memchrSpec vs 0
        mask ≠ 0 ∧
        mask.testBit (8 * k + 7) = true ∧
        ∀ j < 8 * k + 7, mask.testBit j = false
      else
        mask = 0
  | [] => by simp [memchrSpec, swarMaskNat, onesNat, highsNat, packBytesLE]
  | b :: rest => by
    have hrest_lt := packBytesLE_lt rest
    by_cases hb0 : b = 0
    · subst hb0
      have hmc : memchrSpec ((0 : UInt8) :: rest) 0 = 0 := by simp [memchrSpec]
      dsimp only
      rw [hmc]
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, packBytesLE,
        show (0 : UInt8).toNat = 0 from rfl, Nat.zero_add, Nat.mul_zero]
      have hmod := swarMaskNat_step_zero hrest_lt
      let M := swarMaskNat (rest.length + 1) (256 * packBytesLE rest)
      have hM_decomp : M = 128 + 256 * (M / 256) := by
        have hd := (Nat.div_add_mod M 256).symm
        dsimp only [M] at hd ⊢
        omega
      change M ≠ 0 ∧ M.testBit 7 = true ∧ ∀ j < 7, M.testBit j = false
      refine ⟨by omega, ?_, ?_⟩
      · rw [hM_decomp, testBit_add_mul_256 (M / 256) 128 7 (by decide)]
        simp only [show 7 < 8 by decide, ↓reduceIte]
        decide
      · intro j hj
        rw [hM_decomp, testBit_add_mul_256 (M / 256) 128 j (by decide)]
        have hj8 : j < 8 := by omega
        simp only [hj8, ↓reduceIte]
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hbnf : (b == 0) = false := beq_false_of_ne hb0
      have hmc : memchrSpec (b :: rest) 0 = memchrSpec rest 0 + 1 := by simp [memchrSpec, hbnf]
      have hstep := swarMaskNat_step_nonzero hb0 hrest_lt
      have ih := swarMaskNat_spec rest
      dsimp only at ih ⊢
      simp only [List.length_cons, packBytesLE, hstep, hmc]
      by_cases hhit : memchrSpec rest 0 < rest.length
      · simp only [hhit, ↓reduceIte] at ih
        have hhit' : memchrSpec rest 0 + 1 < rest.length + 1 := by omega
        simp only [hhit', ↓reduceIte]
        rcases ih with ⟨hne, hbit, hlow⟩
        let M' := swarMaskNat rest.length (packBytesLE rest)
        have h0M : 256 * M' = 0 + 256 * M' := (Nat.zero_add _).symm
        change 256 * M' ≠ 0 ∧ (256 * M').testBit (8 * (memchrSpec rest 0 + 1) + 7) = true ∧
          ∀ j < 8 * (memchrSpec rest 0 + 1) + 7, (256 * M').testBit j = false
        refine ⟨by dsimp only [M'] at *; omega, ?_, ?_⟩
        · rw [h0M, testBit_add_mul_256 M' 0 (8 * (memchrSpec rest 0 + 1) + 7) (by decide)]
          have hge8 : ¬ (8 * (memchrSpec rest 0 + 1) + 7 < 8) := by omega
          simp only [hge8, ↓reduceIte,
            show 8 * (memchrSpec rest 0 + 1) + 7 - 8 = 8 * memchrSpec rest 0 + 7 by omega]
          exact hbit
        · intro j hj
          rw [h0M, testBit_add_mul_256 M' 0 j (by decide)]
          by_cases hj8 : j < 8
          · simp [hj8]
          · simp only [hj8, ↓reduceIte]
            exact hlow (j - 8) (by omega)
      · simp only [hhit, ↓reduceIte] at ih
        have hnhit' : ¬ (memchrSpec rest 0 + 1 < rest.length + 1) := by omega
        simp [hnhit', ih]

private theorem clzAuxRec_of_msb {y : BitVec 64} {m₀ : Nat} (_hm₀ : m₀ < 64)
    (ht : y.getLsbD m₀ = true) (hhi : ∀ i, m₀ < i → i < 64 → y.getLsbD i = false) :
    ∀ k, m₀ ≤ k → k < 64 → y.clzAuxRec k = BitVec.ofNat 64 (63 - m₀) := by
  intro k hmk hk64
  induction k with
  | zero =>
    have : m₀ = 0 := by omega
    subst this
    rw [BitVec.clzAuxRec_zero]
    simp [ht]
  | succ k' ih =>
    by_cases heq : m₀ = k' + 1
    · subst heq
      rw [BitVec.clzAuxRec_succ]
      simp [ht]
    · rw [BitVec.clzAuxRec_succ]
      have hf : y.getLsbD (k' + 1) = false := hhi (k' + 1) (by omega) hk64
      simp [hf, ih (by omega) (by omega)]

private theorem ctz64_of_lowest_bit {x : BitVec 64} {p : Nat} (hp : p < 64)
    (ht : x.getLsbD p = true) (hlo : ∀ j < p, x.getLsbD j = false) :
    x.reverse.clz = BitVec.ofNat 64 p := by
  rw [BitVec.clz_eq_clzAuxRec]
  have hrev_t : x.reverse.getLsbD (63 - p) = true := by
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD]
    have hlt : 63 - p < 64 := by omega
    have hidx : 64 - 1 - (63 - p) = p := by omega
    simp [hlt, hidx, ht]
  have hrev_hi : ∀ i, 63 - p < i → i < 64 → x.reverse.getLsbD i = false := by
    intro i hgt hlt
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD]
    simpa [hlt] using hlo (64 - 1 - i) (by omega)
  have hrec := clzAuxRec_of_msb (m₀ := 63 - p) (by omega) hrev_t hrev_hi 63 (by omega) (by decide)
  simpa [show 64 - 1 = 63 from rfl, show 63 - (63 - p) = p by omega] using hrec

private theorem packBytesLE_replicate8 (needle : UInt8) :
    packBytesLE (List.replicate 8 needle) = needle.toNat * swarOnes.toNat := by
  simp only [List.replicate, packBytesLE]
  have h1 : swarOnes.toNat = 72340172838076673 := by decide
  rw [h1]
  omega

private theorem packBytesLE_xor_replicate :
    ∀ (bs : List UInt8) (needle : UInt8),
      packBytesLE bs ^^^ packBytesLE (List.replicate bs.length needle) =
        packBytesLE (bs.map (· ^^^ needle))
  | [], _ => by simp [packBytesLE]
  | b :: rest, needle => by
    simp only [List.length_cons, List.replicate_succ, List.map_cons, packBytesLE]
    rw [nat_xor_pow256_split _ _ _ _ b.toNat_lt needle.toNat_lt,
        packBytesLE_xor_replicate rest needle, UInt8.toNat_xor]

private theorem memchrSpec_xor_zero :
    ∀ (bs : List UInt8) (needle : UInt8),
      memchrSpec (bs.map (· ^^^ needle)) 0 = memchrSpec bs needle
  | [], _ => rfl
  | b :: rest, needle => by
    simp only [List.map_cons, memchrSpec]
    have hiff : ((b ^^^ needle) == 0) = (b == needle) := by
      by_cases h : b = needle
      · subst h
        have hz : b ^^^ b = 0 := UInt8.toNat.inj (by rw [UInt8.toNat_xor, Nat.xor_self]; rfl)
        simp [hz]
      · have hnz : b ^^^ needle ≠ 0 := by
          intro hz
          apply h
          apply UInt8.toNat.inj
          have hz' : b.toNat ^^^ needle.toNat = 0 := by
            have := congrArg UInt8.toNat hz; simpa [UInt8.toNat_xor] using this
          exact Nat.eq_of_testBit_eq fun i => by
            have := congrArg (fun n => n.testBit i) hz'
            simpa [Nat.testBit_xor] using this
        simp [beq_false_of_ne h, beq_false_of_ne hnz]
    rw [hiff, memchrSpec_xor_zero rest needle]

private theorem swar_word_step {bs8 : List UInt8} (h8 : bs8.length = 8) (needle : UInt8) :
    let w := pack8LE bs8
    let bcast := BitVec.ofNat 64 needle.toNat * swarOnes
    let v := w ^^^ bcast
    let mask := ((v - swarOnes) &&& (~~~v)) &&& swarHighs
    if memchrSpec bs8 needle < 8 then
      mask ≠ 0#64 ∧ (mask.reverse.clz >>> 3).toNat = memchrSpec bs8 needle
    else
      mask = 0#64 := by
  dsimp only
  let vs := bs8.map (· ^^^ needle)
  have hvs_len : vs.length = 8 := by simp [vs, h8]
  have hbcast_nat : (BitVec.ofNat 64 needle.toNat * swarOnes).toNat =
      packBytesLE (List.replicate 8 needle) := by
    have hlt : needle.toNat * swarOnes.toNat < 2 ^ 64 := by
      rw [← packBytesLE_replicate8 needle]
      have := packBytesLE_lt (List.replicate 8 needle)
      simpa [show (256 : Nat) ^ 8 = 2 ^ 64 by decide] using this
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans needle.toNat_lt (by decide)),
      Nat.mod_eq_of_lt hlt, packBytesLE_replicate8]
  have hv_nat : (pack8LE bs8 ^^^ (BitVec.ofNat 64 needle.toNat * swarOnes)).toNat =
      packBytesLE vs := by
    rw [BitVec.toNat_xor, pack8LE_toNat h8, hbcast_nat, ← h8, packBytesLE_xor_replicate]
  let v := pack8LE bs8 ^^^ (BitVec.ofNat 64 needle.toNat * swarOnes)
  let mask := ((v - swarOnes) &&& (~~~v)) &&& swarHighs
  have hmask_nat : mask.toNat = swarMaskNat 8 (packBytesLE vs) := by
    dsimp only [mask, v, swarMaskNat]
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_not, hv_nat]
    have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    have ho : swarOnes.toNat = onesNat 8 := by decide
    have hh : swarHighs.toNat = highsNat 8 := by decide
    have hones8 := onesNat_lt 8
    rw [hpow] at hones8 ⊢
    rw [ho, hh]
    have hsub_eq : 2 ^ 64 - onesNat 8 + packBytesLE vs =
        packBytesLE vs + 2 ^ 64 - onesNat 8 := by omega
    rw [hsub_eq]
  have hspec := swarMaskNat_spec vs
  dsimp only at hspec
  rw [hvs_len, memchrSpec_xor_zero] at hspec
  change if memchrSpec bs8 needle < 8 then
      mask ≠ 0#64 ∧ (mask.reverse.clz >>> 3).toNat = memchrSpec bs8 needle
    else mask = 0#64
  by_cases hhit : memchrSpec bs8 needle < 8
  · simp only [hhit, ↓reduceIte] at hspec ⊢
    rcases hspec with ⟨hne, hbit, hlow⟩
    have hmask_ne : mask ≠ 0#64 := fun h0 => hne (by rw [← hmask_nat, h0]; rfl)
    have hctz : mask.reverse.clz = BitVec.ofNat 64 (8 * memchrSpec bs8 needle + 7) := by
      refine ctz64_of_lowest_bit (by omega) ?_ ?_
      · simp [BitVec.getLsbD, hmask_nat, hbit]
      · intro j hj
        simp [BitVec.getLsbD, hmask_nat, hlow j hj]
    refine ⟨hmask_ne, ?_⟩
    rw [hctz, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * memchrSpec bs8 needle + 7 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 by decide]
    omega
  · simp only [hhit, ↓reduceIte] at hspec ⊢
    exact BitVec.eq_of_toNat_eq (by rw [hmask_nat, hspec]; rfl)

/-! ## 4. Carry-Save Adder & SWAR `popcnt64` Algebra (`popcnt_buf` & `popcnt_buf_hw`) -/

private theorem cpopNatRec_gen :
    ∀ {w : Nat} (x : BitVec w) (k acc : Nat), x.cpopNatRec k acc = acc + x.cpopNatRec k 0
  | _, _, 0, acc => by simp [BitVec.cpopNatRec]
  | _, x, k + 1, acc => by
    simp only [BitVec.cpopNatRec]
    rw [cpopNatRec_gen x k (acc + (x.getLsbD k).toNat),
        cpopNatRec_gen x k (0 + (x.getLsbD k).toNat)]
    omega

private theorem cpopNatRec_le_gen :
    ∀ {w : Nat} (x : BitVec w) (k acc : Nat), x.cpopNatRec k acc ≤ acc + k
  | _, _, 0, acc => by simp [BitVec.cpopNatRec]
  | _, x, k + 1, acc => by
    simp only [BitVec.cpopNatRec]
    have ih := cpopNatRec_le_gen x k (acc + (x.getLsbD k).toNat)
    have hb : (x.getLsbD k).toNat ≤ 1 := by cases x.getLsbD k <;> decide
    omega

private theorem cpop64_le (x : BitVec 64) : x.cpop.toNat ≤ 64 := by
  dsimp only [BitVec.cpop]
  have hle := cpopNatRec_le_gen x 64 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.cpopNatRec 64 0 < 2 ^ 64)]
  omega

private theorem cpop64_toNat_eq_rec (x : BitVec 64) : x.cpop.toNat = x.cpopNatRec 64 0 := by
  dsimp only [BitVec.cpop]
  have hle := cpopNatRec_le_gen x 64 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.cpopNatRec 64 0 < 2 ^ 64)]

private theorem bool_csa4_eq (b0 b1 b2 b3 : Bool) :
    b0.toNat + b1.toNat + b2.toNat + b3.toNat =
      (((b0 ^^ b1) ^^ b2) ^^ b3).toNat +
        2 * (((b0 && b1) || ((b0 ^^ b1) && b2)).toNat + (((b0 ^^ b1) ^^ b2) && b3).toNat) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem csa4_rec_eq (w0 w1 w2 w3 : BitVec 64) :
    let t := w0 ^^^ w1
    let s1 := t ^^^ w2
    let c1 := (w0 &&& w1) ||| (t &&& w2)
    let ones := s1 ^^^ w3
    let c2 := s1 &&& w3
    ∀ k ≤ 64,
      w0.cpopNatRec k 0 + w1.cpopNatRec k 0 + w2.cpopNatRec k 0 + w3.cpopNatRec k 0 =
        ones.cpopNatRec k 0 + 2 * (c1.cpopNatRec k 0 + c2.cpopNatRec k 0) := by
  dsimp only
  let ones := ((w0 ^^^ w1) ^^^ w2) ^^^ w3
  let c1 := (w0 &&& w1) ||| ((w0 ^^^ w1) &&& w2)
  let c2 := ((w0 ^^^ w1) ^^^ w2) &&& w3
  change ∀ k ≤ 64,
    w0.cpopNatRec k 0 + w1.cpopNatRec k 0 + w2.cpopNatRec k 0 + w3.cpopNatRec k 0 =
      ones.cpopNatRec k 0 + 2 * (c1.cpopNatRec k 0 + c2.cpopNatRec k 0)
  intro k _
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [BitVec.cpopNatRec]
    rw [cpopNatRec_gen w0 k' (0 + _), cpopNatRec_gen w1 k' (0 + _),
        cpopNatRec_gen w2 k' (0 + _), cpopNatRec_gen w3 k' (0 + _),
        cpopNatRec_gen ones k' (0 + _), cpopNatRec_gen c1 k' (0 + _),
        cpopNatRec_gen c2 k' (0 + _)]
    have hb := bool_csa4_eq (w0.getLsbD k') (w1.getLsbD k') (w2.getLsbD k') (w3.getLsbD k')
    have hones_b : ones.getLsbD k' =
        (((w0.getLsbD k' ^^ w1.getLsbD k') ^^ w2.getLsbD k') ^^ w3.getLsbD k') := by
      simp [ones]
    have hc1_b : c1.getLsbD k' =
        ((w0.getLsbD k' && w1.getLsbD k') ||
         ((w0.getLsbD k' ^^ w1.getLsbD k') && w2.getLsbD k')) := by
      simp [c1]
    have hc2_b : c2.getLsbD k' =
        (((w0.getLsbD k' ^^ w1.getLsbD k') ^^ w2.getLsbD k') && w3.getLsbD k') := by
      simp [c2]
    rw [hones_b, hc1_b, hc2_b]
    have hih := ih (by omega)
    omega

private theorem csa4_cpop_eq (w0 w1 w2 w3 : BitVec 64) :
    let t := w0 ^^^ w1
    let s1 := t ^^^ w2
    let c1 := (w0 &&& w1) ||| (t &&& w2)
    let ones := s1 ^^^ w3
    let c2 := s1 &&& w3
    w0.cpop.toNat + w1.cpop.toNat + w2.cpop.toNat + w3.cpop.toNat =
      ones.cpop.toNat + 2 * (c1.cpop.toNat + c2.cpop.toNat) := by
  dsimp only
  repeat rw [cpop64_toNat_eq_rec]
  exact csa4_rec_eq w0 w1 w2 w3 64 (Nat.le_refl 64)

private theorem popcntAux_eq_cpopNatRec (x : BitVec 64) :
    ∀ k ≤ 64, (FastInterp.popcntAux k (UInt64.ofBitVec x)).toNat = x.cpopNatRec k 0
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [FastInterp.popcntAux, BitVec.cpopNatRec]
    rw [cpopNatRec_gen x k (0 + _)]
    have hlo : ((UInt64.ofBitVec x) &&& (1 : UInt64)).toNat = (x.getLsbD 0).toNat := by
      simp only [UInt64.toNat_and, UInt64.toNat_ofBitVec, show (1 : UInt64).toNat = 1 from rfl,
        Nat.and_one_is_mod, BitVec.getLsbD, Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one x.toNat with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    have hshr : (UInt64.ofBitVec x) >>> (1 : UInt64) = UInt64.ofBitVec (x >>> 1) := rfl
    have hrec_shr : ∀ m, (x >>> 1).cpopNatRec m 0 + (x.getLsbD 0).toNat =
        x.cpopNatRec (m + 1) 0 := by
      intro m
      induction m with
      | zero => simp [BitVec.cpopNatRec]
      | succ m' ihm =>
        conv => rhs; rw [BitVec.cpopNatRec, cpopNatRec_gen x (m' + 1) (0 + _)]
        rw [← ihm]
        conv => lhs; rw [BitVec.cpopNatRec, cpopNatRec_gen (x >>> 1) m' (0 + _)]
        have hbit : (x >>> 1).getLsbD m' = x.getLsbD (m' + 1) := by
          simp [BitVec.getLsbD_ushiftRight, Nat.add_comm]
        rw [hbit]
        omega
    have hle : (FastInterp.popcntAux k (UInt64.ofBitVec (x >>> 1))).toNat ≤ k := by
      rw [popcntAux_eq_cpopNatRec (x >>> 1) k (by omega)]
      simpa using cpopNatRec_le_gen (x >>> 1) k 0
    have hlo_le : ((UInt64.ofBitVec x) &&& (1 : UInt64)).toNat ≤ 1 := by
      rw [hlo]; cases x.getLsbD 0 <;> decide
    rw [hshr, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), hlo,
        popcntAux_eq_cpopNatRec (x >>> 1) k (by omega)]
    have hr := hrec_shr k
    simp only [BitVec.cpopNatRec, cpopNatRec_gen x k (0 + (x.getLsbD k).toNat)] at hr
    omega

private theorem swarPopcnt64_val_eq_cpop (x : BitVec 64) :
    let x1 := x - ((x >>> 1) &&& swarM55)
    let x2 := (x1 &&& swarM33) + ((x1 >>> 2) &&& swarM33)
    let x3 := (x2 + (x2 >>> 4)) &&& swarM0F
    ((x3 * swarOnes) >>> 56) = x.cpop := by
  dsimp only
  have hfi := FastInterp.popcnt64_eq_popcntAux (n := 64) (by decide) (Nat.le_refl 64) x
  have henc : FastInterp.enc (.bits 64) x = UInt64.ofBitVec x := by
    apply UInt64.toNat.inj
    rw [FastInterp.enc_bits_toNat (Nat.le_refl 64), UInt64.toNat_ofBitVec]
  have hmask : (FastInterp.mask64 64).toNat = 2 ^ 64 - 1 := by decide
  rw [henc] at hfi
  have hand_all : ∀ u : UInt64, u &&& FastInterp.mask64 64 = u := by
    intro u
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt u.toNat_lt_size]
  rw [hand_all] at hfi
  have htoNat := congrArg UInt64.toNat hfi
  rw [popcntAux_eq_cpopNatRec x 64 (Nat.le_refl 64), ← cpop64_toNat_eq_rec x] at htoNat
  exact BitVec.eq_of_toNat_eq htoNat

private theorem cpopNatRec_byte_diff (w : BitVec 64) (off : Nat) (_hoff : off + 8 ≤ 64) :
    w.cpopNatRec (off + 8) 0 - w.cpopNatRec off 0 =
      bytePopcnt (UInt8.ofNat ((w.toNat / 2 ^ off) % 256)) := by
  have hexp : ∀ m, w.cpopNatRec (off + m) 0 =
      w.cpopNatRec off 0 +
        ((List.range m).map (fun i => (w.getLsbD (off + i)).toNat)).sum := by
    intro m
    induction m with
    | zero => simp
    | succ m' ihm =>
      rw [show off + (m' + 1) = (off + m') + 1 by omega,
          BitVec.cpopNatRec, cpopNatRec_gen w (off + m') (0 + _), ihm,
          List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  rw [hexp 8, Nat.add_sub_cancel_left, bytePopcnt_eq_sum_bits,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hbit : ∀ i < 8, (w.getLsbD (off + i)).toNat =
      (((w.toNat / 2 ^ off) % 256) / 2 ^ i) % 2 := by
    intro i _
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have h256 : (256 : Nat) = 2 ^ i * 2 ^ (8 - i) := by
      rw [← Nat.pow_add, show i + (8 - i) = 8 by omega]
    have hm1 : ((w.toNat / 2 ^ off) % 256) / 2 ^ i =
        ((w.toNat / 2 ^ off) / 2 ^ i) % 2 ^ (8 - i) := by
      rw [h256, Nat.mul_comm (2 ^ i), Nat.mod_mul_left_div_self]
    have hm2 : (((w.toNat / 2 ^ off) / 2 ^ i) % 2 ^ (8 - i)) % 2 =
        ((w.toNat / 2 ^ off) / 2 ^ i) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨2 ^ (7 - i), by
        rw [show (2 : Nat) ^ (8 - i) = 2 * 2 ^ (7 - i) by
          rw [show 8 - i = 1 + (7 - i) by omega, Nat.pow_add, Nat.pow_one]]⟩
    rw [hm1, hm2]
    cases Nat.mod_two_eq_zero_or_one ((w.toNat / 2 ^ off) / 2 ^ i) with
    | inl h0 => simp [h0]
    | inr h1 => simp [h1]
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil,
    hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide),
    hbit 4 (by decide), hbit 5 (by decide), hbit 6 (by decide), hbit 7 (by decide),
    Nat.pow_zero, Nat.div_one, Nat.pow_one,
    show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ 3 = 8 by decide,
    show (2 : Nat) ^ 4 = 16 by decide, show (2 : Nat) ^ 5 = 32 by decide,
    show (2 : Nat) ^ 6 = 64 by decide, show (2 : Nat) ^ 7 = 128 by decide]
  omega

private theorem cpop_pack8LE_eq_spec {bs8 : List UInt8} (h8 : bs8.length = 8) :
    (pack8LE bs8).cpop.toNat = popcntBufSpec bs8 := by
  match bs8, h8 with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have hw_nat := pack8LE_toNat (bs := [b0, b1, b2, b3, b4, b5, b6, b7]) rfl
    let w := pack8LE [b0, b1, b2, b3, b4, b5, b6, b7]
    have hmono : ∀ a b, a ≤ b → w.cpopNatRec a 0 ≤ w.cpopNatRec b 0 := by
      intro a b hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        exact Nat.le_of_eq (congrArg (fun k => w.cpopNatRec k 0) ha0)
      | succ b' ihb =>
        by_cases he : a = b' + 1
        · exact Nat.le_of_eq (congrArg (fun k => w.cpopNatRec k 0) he)
        · rw [BitVec.cpopNatRec, cpopNatRec_gen w b' (0 + _)]
          have := ihb (by omega); omega
    have d0 := cpopNatRec_byte_diff w 0 (by decide)
    have d1 := cpopNatRec_byte_diff w 8 (by decide)
    have d2 := cpopNatRec_byte_diff w 16 (by decide)
    have d3 := cpopNatRec_byte_diff w 24 (by decide)
    have d4 := cpopNatRec_byte_diff w 32 (by decide)
    have d5 := cpopNatRec_byte_diff w 40 (by decide)
    have d6 := cpopNatRec_byte_diff w 48 (by decide)
    have d7 := cpopNatRec_byte_diff w 56 (by decide)
    have m1 := hmono 0 8 (by decide); have m2 := hmono 8 16 (by decide)
    have m3 := hmono 16 24 (by decide); have m4 := hmono 24 32 (by decide)
    have m5 := hmono 32 40 (by decide); have m6 := hmono 40 48 (by decide)
    have m7 := hmono 48 56 (by decide); have m8 := hmono 56 64 (by decide)
    have hb0_lt := b0.toNat_lt; have hb1_lt := b1.toNat_lt
    have hb2_lt := b2.toNat_lt; have hb3_lt := b3.toNat_lt
    have hb4_lt := b4.toNat_lt; have hb5_lt := b5.toNat_lt
    have hb6_lt := b6.toNat_lt; have hb7_lt := b7.toNat_lt
    have e0 : UInt8.ofNat ((w.toNat / 2 ^ 0) % 256) = b0 := by
      apply UInt8.toNat.inj; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        hw_nat]; simp only [packBytesLE]; omega
    have e1 : UInt8.ofNat ((w.toNat / 2 ^ 8) % 256) = b1 := by
      apply UInt8.toNat.inj; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        hw_nat, show (2 : Nat) ^ 8 = 256 by decide]; simp only [packBytesLE]; omega
    have e2 : UInt8.ofNat ((w.toNat / 2 ^ 16) % 256) = b2 := by
      apply UInt8.toNat.inj; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        hw_nat, show (2 : Nat) ^ 16 = 65536 by decide]; simp only [packBytesLE]; omega
    have e3 : UInt8.ofNat ((w.toNat / 2 ^ 24) % 256) = b3 := by
      apply UInt8.toNat.inj; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        hw_nat, show (2 : Nat) ^ 24 = 16777216 by decide]; simp only [packBytesLE]; omega
    have e4 : UInt8.ofNat ((w.toNat / 2 ^ 32) % 256) = b4 := by
      apply UInt8.toNat.inj; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        hw_nat, show (2 : Nat) ^ 32 = 4294967296 by decide]; simp only [packBytesLE]; omega
    have e5 : UInt8.ofNat ((w.toNat / 2 ^ 40) % 256) = b5 := by
      apply UInt8.toNat.inj; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        hw_nat, show (2 : Nat) ^ 40 = 1099511627776 by decide]; simp only [packBytesLE]; omega
    have e6 : UInt8.ofNat ((w.toNat / 2 ^ 48) % 256) = b6 := by
      apply UInt8.toNat.inj; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        hw_nat, show (2 : Nat) ^ 48 = 281474976710656 by decide]; simp only [packBytesLE]; omega
    have e7 : UInt8.ofNat ((w.toNat / 2 ^ 56) % 256) = b7 := by
      apply UInt8.toNat.inj; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        hw_nat, show (2 : Nat) ^ 56 = 72057594037927936 by decide]; simp only [packBytesLE]; omega
    rw [e0] at d0; rw [e1] at d1; rw [e2] at d2; rw [e3] at d3
    rw [e4] at d4; rw [e5] at d5; rw [e6] at d6; rw [e7] at d7
    have hz : w.cpopNatRec 0 0 = 0 := rfl
    change w.cpop.toNat = popcntBufSpec [b0, b1, b2, b3, b4, b5, b6, b7]
    rw [cpop64_toNat_eq_rec w]
    simp only [Nat.reduceAdd] at d0 d1 d2 d3 d4 d5 d6 d7
    dsimp only [w] at d0 d1 d2 d3 d4 d5 d6 d7 m1 m2 m3 m4 m5 m6 m7 m8 hz ⊢
    simp only [popcntBufSpec]
    omega

private theorem cpop_zext_byte (b : UInt8) :
    ((BitVec.ofNat 8 b.toNat).setWidth 64).cpop.toNat = bytePopcnt b := by
  have hb_eq : (BitVec.ofNat 8 b.toNat : BitVec 8) = b.toBitVec :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt]; rfl)
  rw [hb_eq, cpop64_toNat_eq_rec]
  have hsplit : ∀ k, 8 ≤ k → k ≤ 64 →
      (b.toBitVec.setWidth 64).cpopNatRec k 0 = (b.toBitVec.setWidth 64).cpopNatRec 8 0 := by
    intro k hk8 hk64
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases he : k' + 1 = 8
      · rw [he]
      · rw [BitVec.cpopNatRec, cpopNatRec_gen _ k' (0 + _), ih (by omega) (by omega)]
        have hf : (b.toBitVec.setWidth 64).getLsbD k' = false := by
          rw [BitVec.getLsbD_setWidth]
          have hfalse : b.toBitVec.getLsbD k' = false := by
            simp only [BitVec.getLsbD, UInt8.toNat_toBitVec]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt
              (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hfalse]
        simp [hf]
  rw [hsplit 64 (by decide) (by decide)]
  have h8 : ∀ k ≤ 8, (b.toBitVec.setWidth 64).cpopNatRec k 0 = b.toBitVec.cpopNatRec k 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k' ih =>
      rw [BitVec.cpopNatRec, cpopNatRec_gen _ k' (0 + _), ih (by omega),
          BitVec.cpopNatRec, cpopNatRec_gen _ k' (0 + _)]
      have hbit : (b.toBitVec.setWidth 64).getLsbD k' = b.toBitVec.getLsbD k' := by
        rw [BitVec.getLsbD_setWidth]; simp [show k' < 64 by omega]
      rw [hbit]
  rw [h8 8 (Nat.le_refl 8)]
  dsimp only [bytePopcnt, BitVec.cpop]
  have hle := cpopNatRec_le_gen b.toBitVec 8 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toBitVec.cpopNatRec 8 0 < 2 ^ 8)]

/-! ## 5. SWAR High-Bit ASCII Check Algebra (`utf8_validate`) -/

private theorem ascii_of_highsNat_zero :
    ∀ (m : Nat) (bs : List UInt8),
      bs.length = m → packBytesLE bs &&& highsNat m = 0 → ∀ b ∈ bs, b.toNat < 0x80
  | 0, bs, hlen, _ => by rw [List.eq_nil_of_length_eq_zero hlen]; intro _ hm; nomatch hm
  | m + 1, [], hlen, _ => by cases hlen
  | m + 1, b :: rest, hlen, hz => by
    simp only [packBytesLE, highsNat] at hz
    rw [nat_and_pow256_split _ _ _ _ b.toNat_lt (by decide)] at hz
    have hlo : b.toNat &&& 128 = 0 := by omega
    have hhi : packBytesLE rest &&& highsNat m = 0 := by omega
    have hb_lt : b.toNat < 0x80 := by
      have hb256 := b.toNat_lt
      by_cases hlt : b.toNat < 128
      · exact hlt
      · have ht7 : (b.toNat &&& 128).testBit 7 = true := by
          rw [Nat.testBit_and]
          have h1 : b.toNat.testBit 7 = true := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 7 = 128 by decide,
              show b.toNat / 128 = 1 by omega]
          rw [h1]; decide
        rw [hlo] at ht7; cases ht7
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hb_lt
    · exact ascii_of_highsNat_zero m rest (by rw [List.length_cons] at hlen; omega) hhi x hm

private theorem pack8LE_ascii_of_and_swarHighs {bs8 : List UInt8} (h8 : bs8.length = 8)
    (hz : pack8LE bs8 &&& swarHighs = 0#64) : ∀ b ∈ bs8, b.toNat < 0x80 := by
  have hnat : (pack8LE bs8 &&& swarHighs).toNat = 0 := by rw [hz]; rfl
  rw [BitVec.toNat_and, pack8LE_toNat h8, show swarHighs.toNat = highsNat 8 by decide] at hnat
  exact ascii_of_highsNat_zero 8 bs8 h8 hnat

private theorem or_and_swarHighs_zero {w0 w1 : BitVec 64}
    (hz : (w0 ||| w1) &&& swarHighs = 0#64) :
    w0 &&& swarHighs = 0#64 ∧ w1 &&& swarHighs = 0#64 := by
  have hz0 : (0#64 : BitVec 64).toNat = 0 := rfl
  constructor <;> apply BitVec.eq_of_toNat_eq <;> apply Nat.eq_of_testBit_eq <;> intro i
  · have h := congrArg (fun v => v.toNat.testBit i) hz
    simp only [BitVec.toNat_and, BitVec.toNat_or, hz0,
      Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h ⊢
    revert h
    cases w0.toNat.testBit i <;> cases w1.toNat.testBit i <;>
      cases swarHighs.toNat.testBit i <;> decide
  · have h := congrArg (fun v => v.toNat.testBit i) hz
    simp only [BitVec.toNat_and, BitVec.toNat_or, hz0,
      Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h ⊢
    revert h
    cases w0.toNat.testBit i <;> cases w1.toNat.testBit i <;>
      cases swarHighs.toNat.testBit i <;> decide

/-! ## 6. Well-Formedness & `Func.wp` Correctness Proofs -/

theorem memchrSwar_wf   : Fn.Wf memchrSwarFn   := by t_wf_reify
theorem popcntBuf_wf    : Fn.Wf popcntBufFn    := by t_wf_reify
theorem popcntBufHw_wf  : Fn.Wf popcntBufHwFn  := by t_wf_reify
theorem utf8Validate_wf : Fn.Wf utf8ValidateFn := by t_wf_reify

private theorem bv64_toNat_ofNat {a : Nat} (h : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem zext8_toNat (b : UInt8) :
    ((BitVec.ofNat 8 b.toNat).setWidth 64).toNat = b.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt b.toNat_lt, Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide))]

private theorem bv64_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, bv64_toNat_ofNat (by omega), bv64_toNat_ofNat (by omega),
        bv64_toNat_ofNat h, Nat.mod_eq_of_lt h])

private theorem uge_sub_iff {len idx : BitVec 64} {k : Nat}
    (hle : idx.toNat ≤ len.toNat) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k).ule (len - idx) = decide (idx.toNat + k ≤ len.toNat) := by
  have hsub : (len - idx).toNat = len.toNat - idx.toNat := BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def]; exact hle)
  simp only [BitVec.ule, hsub, bv64_toNat_ofNat hk]
  by_cases h : idx.toNat + k ≤ len.toNat
  · have hl : k ≤ len.toNat - idx.toNat := by omega
    simp [h, hl]
  · have hnl : ¬ (k ≤ len.toNat - idx.toNat) := by omega
    simp [h, hnl]

private theorem list_drop_split {α : Type} (bs : List α) (off k : Nat)
    (_hk : off + k ≤ bs.length) :
    bs.drop off = (bs.drop off).take k ++ bs.drop (off + k) := by
  conv => lhs; rw [← List.take_append_drop k (bs.drop off)]
  rw [List.drop_drop]

/-- **Kernel 1 (`memchr_swar`) `Func.wp` Soundness (`<= std3`)**. -/
theorem memchrSwar_wp (Γ : Env) :
    ∀ xs m Q X, memchrSwarContract xs m Q X → Func.wp Γ memchrSwar xs m Q X := by
  rintro ⟨buf, len, needle, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen_eq, hlen_lt, hQ⟩
  let n8 : UInt8 := UInt8.ofNat (needle.toNat % 256)
  have hn8_bv : (needle &&& (255 : BitVec 64)) = BitVec.ofNat 64 n8.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 8 = 256 by decide]
    dsimp only [n8]
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
      bv64_toNat_ofNat (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have hlen64 : bs.length < 2 ^ 64 := Nat.lt_trans hlen_lt (by decide)
  dsimp only [Func.wp, memchrSwar]
  refine wp_loop_break_group
    (fun (idxTail, ()) m' =>
      m' = m ∧ idxTail.toNat ≤ bs.length ∧ bs.length < idxTail.toNat + 8 ∧
      (∀ b ∈ bs.take idxTail.toNat, b ≠ n8))
    (fun r (idx, ()) m' =>
      m' = m ∧ idx.toNat ≤ bs.length ∧ r = bs.length - idx.toNat ∧
      (∀ b ∈ bs.take idx.toNat, b ≠ n8))
    ?_ ?_ ?_
  · intro _ ⟨idxTail, ⟨⟩⟩ m1 ⟨hm1, hidx_le, _, hmiss0⟩
    subst m1
    dsimp only [Blocks.get_here]
    refine wp_loop_group
      (fun r (i, ()) m' =>
        m' = m ∧ i.toNat ≤ bs.length ∧ r = bs.length - i.toNat ∧
        (∀ b ∈ bs.take i.toNat, b ≠ n8))
      ?_ ?_
    · intro J r ⟨i, ⟨⟩⟩ m' hJ ⟨hm', hi_le, _, hmiss⟩
      subst m'
      dsimp only [Blocks.get_here]
      wp_unfold
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hi_lt : i.toNat < bs.length := by
          simp only [BitVec.ult, hlen_eq] at hmore
          exact of_decide_eq_true (by simpa using hmore)
        refine ⟨BitVec.ofNat 8 bs[i.toNat].toNat,
          by rw [show buf + i = buf + BitVec.ofNat 64 i.toNat by simp];
             exact load_bytes_at hi_lt (by omega) hm,
          ?_, ?_⟩
        · intro heq
          rw [hn8_bv] at heq
          have hb_eq : bs[i.toNat] = n8 := by
            apply UInt8.toNat.inj
            have h1 := congrArg BitVec.toNat heq
            rw [zext8_toNat,
                bv64_toNat_ofNat (Nat.lt_trans n8.toNat_lt (by decide : 2 ^ 8 < 2 ^ 64))] at h1
            exact h1
          have hmc_eq : memchrSpec bs n8 = i.toNat := by
            conv => lhs; rw [← List.take_append_drop i.toNat bs]
            rw [memchrSpec_append_miss _ hmiss, List.length_take_of_le (Nat.le_of_lt hi_lt),
                List.drop_eq_getElem_cons hi_lt, hb_eq]
            simp [memchrSpec]
          have hi_bv : i = BitVec.ofNat 64 (memchrSpec bs n8) :=
            BitVec.eq_of_toNat_eq (by rw [hmc_eq, bv64_toNat_ofNat (by omega)])
          rw [hi_bv]
          exact hQ
        · intro hne
          rw [hn8_bv] at hne
          have hb_ne : bs[i.toNat] ≠ n8 := fun he => hne (by
            apply BitVec.eq_of_toNat_eq
            rw [zext8_toNat, he,
                bv64_toNat_ofNat (Nat.lt_trans n8.toNat_lt (by decide : 2 ^ 8 < 2 ^ 64))])
          have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine hJ (bs.length - (i.toNat + 1)) (i + 1, ()) m (by omega)
            ⟨rfl, by rw [hi1]; omega, by rw [hi1], ?_⟩
          rw [hi1, List.take_succ_eq_append_getElem hi_lt]
          intro x hx
          rcases List.mem_append.mp hx with hpre | hlast
          · exact hmiss x hpre
          · rcases List.mem_singleton.mp hlast with rfl
            exact hb_ne
      · have hi_ge : bs.length ≤ i.toNat := by
          simp only [BitVec.ult, hlen_eq] at hdone
          have : ¬ (i.toNat < bs.length) := decide_eq_false_iff_not.mp hdone
          omega
        have hi_eq : i.toNat = bs.length := by omega
        have hall_miss : ∀ b ∈ bs, b ≠ n8 := by
          simpa [hi_eq, List.take_length] using hmiss
        have hmc_eq : memchrSpec bs n8 = bs.length :=
          (memchrSpec_eq_length_iff bs n8).mpr hall_miss
        have hlen_bv : len = BitVec.ofNat 64 (memchrSpec bs n8) :=
          BitVec.eq_of_toNat_eq (by rw [hmc_eq, hlen_eq, bv64_toNat_ofNat hlen64])
        rw [hlen_bv]
        exact hQ
    · intro J hJ
      exact hJ (bs.length - idxTail.toNat) (idxTail, ()) m ⟨rfl, hidx_le, rfl, hmiss0⟩
  · intro B L r ⟨idx, ⟨⟩⟩ m' hB hL ⟨hm', hidx_le, _, hmiss⟩
    subst m'
    dsimp only [Blocks.get_here]
    wp_unfold
    have hcond := uge_sub_iff (len := len) (idx := idx) (k := 8) (by omega) (by decide)
    rw [hlen_eq] at hcond
    refine ⟨fun hcan => ?_, fun hncan => ?_⟩
    · have hoff8 : idx.toNat + 8 ≤ bs.length :=
        of_decide_eq_true (by rw [← hcond]; exact hcan)
      let sl := (bs.drop idx.toNat).take 8
      have hsl_len : sl.length = 8 := by
        dsimp only [sl]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
      refine ⟨pack8LE sl,
        by rw [show buf + idx = buf + BitVec.ofNat 64 idx.toNat by simp];
           exact load64_bytes_at hoff8 (by omega) hm,
        ?_, ?_⟩
      · intro hhit_b
        rw [hn8_bv] at hhit_b ⊢
        have hsw := swar_word_step hsl_len n8
        dsimp only at hsw
        by_cases hlt8 : memchrSpec sl n8 < 8
        · simp only [hlt8, ↓reduceIte] at hsw
          have hmc_total : memchrSpec bs n8 = idx.toNat + memchrSpec sl n8 := by
            conv => lhs; rw [← List.take_append_drop idx.toNat bs,
              list_drop_split bs idx.toNat 8 hoff8]
            rw [memchrSpec_append_miss _ hmiss,
              List.length_take_of_le (by omega : idx.toNat ≤ bs.length),
              memchrSpec_append_hit _ (by dsimp only [sl] at hlt8; rw [hsl_len]; exact hlt8)]
          have hans_eq :
              idx + ((((((pack8LE sl ^^^ (BitVec.ofNat 64 n8.toNat * swarOnes)) - swarOnes) &&&
                ~~~(pack8LE sl ^^^ (BitVec.ofNat 64 n8.toNat * swarOnes))) &&&
                swarHighs).reverse.clz) >>> 3) =
                BitVec.ofNat 64 (memchrSpec bs n8) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hsw.2,
              Nat.mod_eq_of_lt (by omega), hmc_total,
              bv64_toNat_ofNat (by omega)]
          rw [hans_eq]
          exact hQ
        · simp only [hlt8, ↓reduceIte] at hsw
          exact False.elim (hhit_b hsw)
      · intro hmiss_b
        rw [hn8_bv] at hmiss_b
        have hsw := swar_word_step hsl_len n8
        dsimp only at hsw
        have hge8 : ¬ (memchrSpec sl n8 < 8) := by
          intro hlt8
          simp only [hlt8, ↓reduceIte] at hsw
          exact hsw.1 hmiss_b
        have hsl_miss : ∀ b ∈ sl, b ≠ n8 := by
          apply (memchrSpec_eq_length_iff sl n8).mp
          have hle8 := memchrSpec_le_length sl n8
          omega
        have hidx1 : (idx + (8 : BitVec 64)).toNat = idx.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 by decide,
            Nat.mod_eq_of_lt (by omega)]
        refine hL (bs.length - (idx.toNat + 8)) (idx + 8, ()) m (by omega)
          ⟨rfl, by rw [hidx1]; exact hoff8, by rw [hidx1], ?_⟩
        rw [hidx1]
        have htake_split : bs.take (idx.toNat + 8) = bs.take idx.toNat ++ sl := by
          dsimp only [sl]
          rw [← List.take_add]
        rw [htake_split]
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hmiss x h1
        · exact hsl_miss x h2
    · have hlt8 : bs.length < idx.toNat + 8 := by
        have hfalse : decide (idx.toNat + 8 ≤ bs.length) = false := by
          rw [← hcond]; exact hncan
        have := decide_eq_false_iff_not.mp hfalse
        omega
      exact hB (idx, ()) m ⟨rfl, hidx_le, hlt8, hmiss⟩
  · intro _ L _ hL
    exact hL bs.length (0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.sub_zero _, by simp⟩

/-- **Kernel 2A (`popcnt_buf`, dual-arch CSA+SWAR) `Func.wp` Soundness (`<= std3`)**. -/
theorem popcntBuf_wp (Γ : Env) :
    ∀ xs m Q X, popcntBufContract xs m Q X → Func.wp Γ popcntBuf xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen_eq, hlen_lt, hQ⟩
  have hlen64 : bs.length < 2 ^ 64 := Nat.lt_trans hlen_lt (by decide)
  have hmax_cnt : 8 * bs.length < 2 ^ 64 := by omega
  dsimp only [Func.wp, popcntBuf, csa3K, swarPopcnt64K]
  refine wp_loop_break_group
    (fun (idx1, acc1, ()) m' =>
      m' = m ∧ idx1.toNat ≤ bs.length ∧
      acc1 = BitVec.ofNat 64 (popcntBufSpec (bs.take idx1.toNat)))
    (fun r (idx, acc, ()) m' =>
      m' = m ∧ idx.toNat ≤ bs.length ∧ r = bs.length - idx.toNat ∧
      acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat)))
    ?_ ?_ ?_
  · intro _ ⟨idx1, acc1, ⟨⟩⟩ m1 ⟨hm1, hidx1_le, hacc1⟩
    subst m1
    dsimp only [Blocks.get_here]
    refine wp_loop_break_group
      (fun (idx2, acc2, ()) m' =>
        m' = m ∧ idx2.toNat ≤ bs.length ∧
        acc2 = BitVec.ofNat 64 (popcntBufSpec (bs.take idx2.toNat)))
      (fun r (i, a, ()) m' =>
        m' = m ∧ i.toNat ≤ bs.length ∧ r = bs.length - i.toNat ∧
        a = BitVec.ofNat 64 (popcntBufSpec (bs.take i.toNat)))
      ?_ ?_ ?_
    · intro _ ⟨idx2, acc2, ⟨⟩⟩ m2 ⟨hm2, hidx2_le, hacc2⟩
      subst m2
      dsimp only [Blocks.get_here]
      refine wp_loop_group
        (fun r (j, s, ()) m' =>
          m' = m ∧ j.toNat ≤ bs.length ∧ r = bs.length - j.toNat ∧
          s = BitVec.ofNat 64 (popcntBufSpec (bs.take j.toNat)))
        ?_ ?_
      · intro J r ⟨j, s, ⟨⟩⟩ m' hJ ⟨hm', hj_le, _, hs_eq⟩
        subst m'
        dsimp only [Blocks.get_here]
        wp_unfold
        refine ⟨fun hmore => ?_, fun hdone => ?_⟩
        · have hj_lt : j.toNat < bs.length := by
            simp only [BitVec.ult, hlen_eq] at hmore
            exact of_decide_eq_true hmore
          refine ⟨BitVec.ofNat 8 bs[j.toNat].toNat,
            by rw [show buf + j = buf + BitVec.ofNat 64 j.toNat by simp];
               exact load_bytes_at hj_lt (by omega) hm,
            ?_⟩
          have hsw := swarPopcnt64_val_eq_cpop ((BitVec.ofNat 8 bs[j.toNat].toNat).setWidth 64)
          dsimp only at hsw
          have hcb : ((BitVec.ofNat 8 bs[j.toNat].toNat).setWidth 64).cpop =
              BitVec.ofNat 64 (bytePopcnt bs[j.toNat]) := by
            apply BitVec.eq_of_toNat_eq
            rw [cpop_zext_byte, bv64_toNat_ofNat
              (Nat.lt_of_le_of_lt (bytePopcnt_le _) (by decide))]
          have hj1 : (j + (1 : BitVec 64)).toNat = j.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine hJ (bs.length - (j.toNat + 1)) (j + 1, _, ()) m (by omega)
            ⟨rfl, by rw [hj1]; omega, by rw [hj1], ?_⟩
          rw [hsw, hs_eq, hcb, hj1, List.take_succ_eq_append_getElem hj_lt,
              popcntBufSpec_append, popcntBufSpec, popcntBufSpec, Nat.add_zero]
          have hbnd := popcntBufSpec_le (bs.take (j.toNat + 1))
          rw [List.length_take_of_le (by omega), List.take_succ_eq_append_getElem hj_lt,
              popcntBufSpec_append, popcntBufSpec, popcntBufSpec, Nat.add_zero] at hbnd
          exact bv64_add_ofNat (by omega)
        · have hj_ge : bs.length ≤ j.toNat := by
            simp only [BitVec.ult, hlen_eq] at hdone
            have := decide_eq_false_iff_not.mp hdone
            omega
          have hj_eq : j.toNat = bs.length := by omega
          simpa [hs_eq, hj_eq, List.take_length] using hQ
      · intro J hJ
        exact hJ (bs.length - idx2.toNat) (idx2, acc2, ()) m ⟨rfl, hidx2_le, rfl, hacc2⟩
    · intro B L r ⟨i, a, ⟨⟩⟩ m' hB hL ⟨hm', hi_le, _, ha_eq⟩
      subst m'
      dsimp only [Blocks.get_here]
      wp_unfold
      have hcond := uge_sub_iff (len := len) (idx := i) (k := 8) (by omega) (by decide)
      rw [hlen_eq] at hcond
      refine ⟨fun hcan => ?_, fun _ => hB (i, a, ()) m ⟨rfl, hi_le, ha_eq⟩⟩
      have hoff8 : i.toNat + 8 ≤ bs.length :=
        of_decide_eq_true (by rw [← hcond]; exact hcan)
      let sl := (bs.drop i.toNat).take 8
      have hsl_len : sl.length = 8 := by
        dsimp only [sl]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
      refine ⟨pack8LE sl,
        by rw [show buf + i = buf + BitVec.ofNat 64 i.toNat by simp];
           exact load64_bytes_at hoff8 (by omega) hm,
        ?_⟩
      have hsw := swarPopcnt64_val_eq_cpop (pack8LE sl)
      dsimp only at hsw
      have hcw : (pack8LE sl).cpop = BitVec.ofNat 64 (popcntBufSpec sl) :=
        BitVec.eq_of_toNat_eq (by
          rw [cpop_pack8LE_eq_spec hsl_len,
              bv64_toNat_ofNat (Nat.lt_of_le_of_lt (popcntBufSpec_le sl)
                (by rw [hsl_len]; decide))])
      have hi8 : (i + (8 : BitVec 64)).toNat = i.toNat + 8 := by
        rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 by decide,
          Nat.mod_eq_of_lt (by omega)]
      refine hL (bs.length - (i.toNat + 8)) (i + 8, _, ()) m (by omega)
        ⟨rfl, by rw [hi8]; exact hoff8, by rw [hi8], ?_⟩
      have htake8 : bs.take (i.toNat + 8) = bs.take i.toNat ++ sl := by
        dsimp only [sl]; rw [← List.take_add]
      have hbnd := popcntBufSpec_le (bs.take (i.toNat + 8))
      rw [List.length_take_of_le hoff8, htake8, popcntBufSpec_append] at hbnd
      rw [hsw, ha_eq, hcw, hi8, htake8, popcntBufSpec_append, bv64_add_ofNat (by omega)]
    · intro _ L _ hL
      exact hL (bs.length - idx1.toNat) (idx1, acc1, ()) m ⟨rfl, hidx1_le, rfl, hacc1⟩
  · intro B L r ⟨idx, acc, ⟨⟩⟩ m' hB hL ⟨hm', hidx_le, _, hacc_eq⟩
    subst m'
    dsimp only [Blocks.get_here]
    wp_unfold
    have hcond := uge_sub_iff (len := len) (idx := idx) (k := 32) (by omega) (by decide)
    rw [hlen_eq] at hcond
    refine ⟨fun hcan => ?_, fun _ => hB (idx, acc, ()) m ⟨rfl, hidx_le, hacc_eq⟩⟩
    have hoff32 : idx.toNat + 32 ≤ bs.length :=
      of_decide_eq_true (by rw [← hcond]; exact hcan)
    let sl0 := (bs.drop idx.toNat).take 8
    let sl1 := (bs.drop (idx.toNat + 8)).take 8
    let sl2 := (bs.drop (idx.toNat + 16)).take 8
    let sl3 := (bs.drop (idx.toNat + 24)).take 8
    have hl0 : sl0.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
    have hl1 : sl1.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
    have hl2 : sl2.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
    have hl3 : sl3.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
    have hp0 : buf + idx = buf + BitVec.ofNat 64 idx.toNat := by simp
    have hp1 : buf + idx + 8#64 = buf + BitVec.ofNat 64 (idx.toNat + 8) := by
      rw [hp0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    have hp2 : buf + idx + 16#64 = buf + BitVec.ofNat 64 (idx.toNat + 16) := by
      rw [hp0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    have hp3 : buf + idx + 24#64 = buf + BitVec.ofNat 64 (idx.toNat + 24) := by
      rw [hp0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    refine ⟨pack8LE sl0, hp0 ▸ load64_bytes_at (by omega) (by omega) hm,
            pack8LE sl1, hp1 ▸ load64_bytes_at (by omega) (by omega) hm,
            pack8LE sl2, hp2 ▸ load64_bytes_at (by omega) (by omega) hm,
            pack8LE sl3, hp3 ▸ load64_bytes_at (by omega) (by omega) hm, ?_⟩
    let w0 := pack8LE sl0; let w1 := pack8LE sl1
    let w2 := pack8LE sl2; let w3 := pack8LE sl3
    let ones := ((w0 ^^^ w1) ^^^ w2) ^^^ w3
    let c1 := (w0 &&& w1) ||| ((w0 ^^^ w1) &&& w2)
    let c2 := ((w0 ^^^ w1) ^^^ w2) &&& w3
    have hsw1 := swarPopcnt64_val_eq_cpop ones
    have hsw2 := swarPopcnt64_val_eq_cpop c1
    have hsw3 := swarPopcnt64_val_eq_cpop c2
    dsimp only at hsw1 hsw2 hsw3
    have hcsa := csa4_cpop_eq w0 w1 w2 w3
    dsimp only at hcsa
    have h32 : (idx + (32 : BitVec 64)).toNat = idx.toNat + 32 := by
      rw [BitVec.toNat_add, show (32 : BitVec 64).toNat = 32 by decide,
        Nat.mod_eq_of_lt (by omega)]
    refine hL (bs.length - (idx.toNat + 32)) (idx + 32, _, ()) m (by omega)
      ⟨rfl, by rw [h32]; exact hoff32, by rw [h32], ?_⟩
    rw [hsw1, hsw2, hsw3]
    have htake32 : bs.take (idx.toNat + 32) =
        bs.take idx.toNat ++ sl0 ++ sl1 ++ sl2 ++ sl3 := by
      dsimp only [sl0, sl1, sl2, sl3]
      rw [← List.take_add, ← List.take_add, ← List.take_add, ← List.take_add]
    have hspec32 : popcntBufSpec (bs.take (idx.toNat + 32)) =
        popcntBufSpec (bs.take idx.toNat) +
          (w0.cpop.toNat + w1.cpop.toNat + w2.cpop.toNat + w3.cpop.toNat) := by
      rw [htake32]
      repeat rw [popcntBufSpec_append]
      rw [← cpop_pack8LE_eq_spec hl0, ← cpop_pack8LE_eq_spec hl1,
          ← cpop_pack8LE_eq_spec hl2, ← cpop_pack8LE_eq_spec hl3]
      dsimp only [w0, w1, w2, w3]; omega
    have hbnd32 := popcntBufSpec_le (bs.take (idx.toNat + 32))
    rw [List.length_take_of_le hoff32] at hbnd32
    have hc1_le := cpop64_le c1
    have hc2_le := cpop64_le c2
    have hones_le := cpop64_le ones
    apply BitVec.eq_of_toNat_eq
    rw [h32, hacc_eq, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        BitVec.toNat_add,
        Nat.shiftLeft_eq, show (2 : Nat) ^ 1 = 2 by decide,
        Nat.mod_eq_of_lt (by omega : c1.cpop.toNat + c2.cpop.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (c1.cpop.toNat + c2.cpop.toNat) * 2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega :
          ones.cpop.toNat + (c1.cpop.toNat + c2.cpop.toNat) * 2 < 2 ^ 64),
        bv64_toNat_ofNat (by omega : popcntBufSpec (bs.take idx.toNat) < 2 ^ 64),
        bv64_toNat_ofNat (by omega : popcntBufSpec (bs.take (idx.toNat + 32)) < 2 ^ 64),
        hspec32, hcsa, Nat.mul_comm _ 2,
        Nat.mod_eq_of_lt (by omega)]
  · intro _ L _ hL
    exact hL bs.length (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.sub_zero _, rfl⟩

/-- **Kernel 2B (`popcnt_buf_hw`, 4× hardware `popcnt`) `Func.wp` Soundness (`<= std3`)**. -/
theorem popcntBufHw_wp (Γ : Env) :
    ∀ xs m Q X, popcntBufContract xs m Q X → Func.wp Γ popcntBufHw xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen_eq, hlen_lt, hQ⟩
  have hlen64 : bs.length < 2 ^ 64 := Nat.lt_trans hlen_lt (by decide)
  have hmax_cnt : 8 * bs.length < 2 ^ 64 := by omega
  dsimp only [Func.wp, popcntBufHw]
  refine wp_loop_break_group
    (fun (idx1, acc1, ()) m' =>
      m' = m ∧ idx1.toNat ≤ bs.length ∧
      acc1 = BitVec.ofNat 64 (popcntBufSpec (bs.take idx1.toNat)))
    (fun r (idx, acc, ()) m' =>
      m' = m ∧ idx.toNat ≤ bs.length ∧ r = bs.length - idx.toNat ∧
      acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat)))
    ?_ ?_ ?_
  · intro _ ⟨idx1, acc1, ⟨⟩⟩ m1 ⟨hm1, hidx1_le, hacc1⟩
    subst m1
    dsimp only [Blocks.get_here]
    refine wp_loop_break_group
      (fun (idx2, acc2, ()) m' =>
        m' = m ∧ idx2.toNat ≤ bs.length ∧
        acc2 = BitVec.ofNat 64 (popcntBufSpec (bs.take idx2.toNat)))
      (fun r (i, a, ()) m' =>
        m' = m ∧ i.toNat ≤ bs.length ∧ r = bs.length - i.toNat ∧
        a = BitVec.ofNat 64 (popcntBufSpec (bs.take i.toNat)))
      ?_ ?_ ?_
    · intro _ ⟨idx2, acc2, ⟨⟩⟩ m2 ⟨hm2, hidx2_le, hacc2⟩
      subst m2
      dsimp only [Blocks.get_here]
      refine wp_loop_group
        (fun r (j, s, ()) m' =>
          m' = m ∧ j.toNat ≤ bs.length ∧ r = bs.length - j.toNat ∧
          s = BitVec.ofNat 64 (popcntBufSpec (bs.take j.toNat)))
        ?_ ?_
      · intro J r ⟨j, s, ⟨⟩⟩ m' hJ ⟨hm', hj_le, _, hs_eq⟩
        subst m'
        dsimp only [Blocks.get_here]
        wp_unfold
        refine ⟨fun hmore => ?_, fun hdone => ?_⟩
        · have hj_lt : j.toNat < bs.length := by
            simp only [BitVec.ult, hlen_eq] at hmore
            exact of_decide_eq_true hmore
          refine ⟨BitVec.ofNat 8 bs[j.toNat].toNat,
            by rw [show buf + j = buf + BitVec.ofNat 64 j.toNat by simp];
               exact load_bytes_at hj_lt (by omega) hm,
            ?_⟩
          have hcb : ((BitVec.ofNat 8 bs[j.toNat].toNat).setWidth 64).cpop =
              BitVec.ofNat 64 (bytePopcnt bs[j.toNat]) :=
            BitVec.eq_of_toNat_eq (by
              rw [cpop_zext_byte,
                  bv64_toNat_ofNat (Nat.lt_of_le_of_lt (bytePopcnt_le _) (by decide))])
          have hj1 : (j + (1 : BitVec 64)).toNat = j.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine hJ (bs.length - (j.toNat + 1)) (j + 1, _, ()) m (by omega)
            ⟨rfl, by rw [hj1]; omega, by rw [hj1], ?_⟩
          rw [hs_eq, hcb, hj1, List.take_succ_eq_append_getElem hj_lt,
              popcntBufSpec_append, popcntBufSpec, popcntBufSpec, Nat.add_zero]
          have hbnd := popcntBufSpec_le (bs.take (j.toNat + 1))
          rw [List.length_take_of_le (by omega), List.take_succ_eq_append_getElem hj_lt,
              popcntBufSpec_append, popcntBufSpec, popcntBufSpec, Nat.add_zero] at hbnd
          exact bv64_add_ofNat (by omega)
        · have hj_ge : bs.length ≤ j.toNat := by
            simp only [BitVec.ult, hlen_eq] at hdone
            have := decide_eq_false_iff_not.mp hdone
            omega
          have hj_eq : j.toNat = bs.length := by omega
          simpa [hs_eq, hj_eq, List.take_length] using hQ
      · intro J hJ
        exact hJ (bs.length - idx2.toNat) (idx2, acc2, ()) m ⟨rfl, hidx2_le, rfl, hacc2⟩
    · intro B L r ⟨i, a, ⟨⟩⟩ m' hB hL ⟨hm', hi_le, _, ha_eq⟩
      subst m'
      dsimp only [Blocks.get_here]
      wp_unfold
      have hcond := uge_sub_iff (len := len) (idx := i) (k := 8) (by omega) (by decide)
      rw [hlen_eq] at hcond
      refine ⟨fun hcan => ?_, fun _ => hB (i, a, ()) m ⟨rfl, hi_le, ha_eq⟩⟩
      have hoff8 : i.toNat + 8 ≤ bs.length :=
        of_decide_eq_true (by rw [← hcond]; exact hcan)
      let sl := (bs.drop i.toNat).take 8
      have hsl_len : sl.length = 8 := by
        dsimp only [sl]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
      refine ⟨pack8LE sl,
        by rw [show buf + i = buf + BitVec.ofNat 64 i.toNat by simp];
           exact load64_bytes_at hoff8 (by omega) hm,
        ?_⟩
      have hcw : (pack8LE sl).cpop = BitVec.ofNat 64 (popcntBufSpec sl) :=
        BitVec.eq_of_toNat_eq (by
          rw [cpop_pack8LE_eq_spec hsl_len,
              bv64_toNat_ofNat (Nat.lt_of_le_of_lt (popcntBufSpec_le sl)
                (by rw [hsl_len]; decide))])
      have hi8 : (i + (8 : BitVec 64)).toNat = i.toNat + 8 := by
        rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 by decide,
          Nat.mod_eq_of_lt (by omega)]
      refine hL (bs.length - (i.toNat + 8)) (i + 8, _, ()) m (by omega)
        ⟨rfl, by rw [hi8]; exact hoff8, by rw [hi8], ?_⟩
      have htake8 : bs.take (i.toNat + 8) = bs.take i.toNat ++ sl := by
        dsimp only [sl]; rw [← List.take_add]
      have hbnd := popcntBufSpec_le (bs.take (i.toNat + 8))
      rw [List.length_take_of_le hoff8, htake8, popcntBufSpec_append] at hbnd
      rw [ha_eq, hcw, hi8, htake8, popcntBufSpec_append, bv64_add_ofNat (by omega)]
    · intro _ L _ hL
      exact hL (bs.length - idx1.toNat) (idx1, acc1, ()) m ⟨rfl, hidx1_le, rfl, hacc1⟩
  · intro B L r ⟨idx, acc, ⟨⟩⟩ m' hB hL ⟨hm', hidx_le, _, hacc_eq⟩
    subst m'
    dsimp only [Blocks.get_here]
    wp_unfold
    have hcond := uge_sub_iff (len := len) (idx := idx) (k := 32) (by omega) (by decide)
    rw [hlen_eq] at hcond
    refine ⟨fun hcan => ?_, fun _ => hB (idx, acc, ()) m ⟨rfl, hidx_le, hacc_eq⟩⟩
    have hoff32 : idx.toNat + 32 ≤ bs.length :=
      of_decide_eq_true (by rw [← hcond]; exact hcan)
    let sl0 := (bs.drop idx.toNat).take 8
    let sl1 := (bs.drop (idx.toNat + 8)).take 8
    let sl2 := (bs.drop (idx.toNat + 16)).take 8
    let sl3 := (bs.drop (idx.toNat + 24)).take 8
    have hl0 : sl0.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
    have hl1 : sl1.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
    have hl2 : sl2.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
    have hl3 : sl3.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
    have hp0 : buf + idx = buf + BitVec.ofNat 64 idx.toNat := by simp
    have hp1 : buf + idx + 8#64 = buf + BitVec.ofNat 64 (idx.toNat + 8) := by
      rw [hp0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    have hp2 : buf + idx + 16#64 = buf + BitVec.ofNat 64 (idx.toNat + 16) := by
      rw [hp0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    have hp3 : buf + idx + 24#64 = buf + BitVec.ofNat 64 (idx.toNat + 24) := by
      rw [hp0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    refine ⟨pack8LE sl0, hp0 ▸ load64_bytes_at (by omega) (by omega) hm,
            pack8LE sl1, hp1 ▸ load64_bytes_at (by omega) (by omega) hm,
            pack8LE sl2, hp2 ▸ load64_bytes_at (by omega) (by omega) hm,
            pack8LE sl3, hp3 ▸ load64_bytes_at (by omega) (by omega) hm, ?_⟩
    let w0 := pack8LE sl0; let w1 := pack8LE sl1
    let w2 := pack8LE sl2; let w3 := pack8LE sl3
    have h32 : (idx + (32 : BitVec 64)).toNat = idx.toNat + 32 := by
      rw [BitVec.toNat_add, show (32 : BitVec 64).toNat = 32 by decide,
        Nat.mod_eq_of_lt (by omega)]
    refine hL (bs.length - (idx.toNat + 32)) (idx + 32, _, ()) m (by omega)
      ⟨rfl, by rw [h32]; exact hoff32, by rw [h32], ?_⟩
    have htake32 : bs.take (idx.toNat + 32) =
        bs.take idx.toNat ++ sl0 ++ sl1 ++ sl2 ++ sl3 := by
      dsimp only [sl0, sl1, sl2, sl3]
      rw [← List.take_add, ← List.take_add, ← List.take_add, ← List.take_add]
    have hspec32 : popcntBufSpec (bs.take (idx.toNat + 32)) =
        popcntBufSpec (bs.take idx.toNat) +
          ((w0.cpop.toNat + w1.cpop.toNat) + (w2.cpop.toNat + w3.cpop.toNat)) := by
      rw [htake32]
      repeat rw [popcntBufSpec_append]
      rw [← cpop_pack8LE_eq_spec hl0, ← cpop_pack8LE_eq_spec hl1,
          ← cpop_pack8LE_eq_spec hl2, ← cpop_pack8LE_eq_spec hl3]
      dsimp only [w0, w1, w2, w3]; omega
    have hbnd32 := popcntBufSpec_le (bs.take (idx.toNat + 32))
    rw [List.length_take_of_le hoff32] at hbnd32
    have hw0_le := cpop64_le w0; have hw1_le := cpop64_le w1
    have hw2_le := cpop64_le w2; have hw3_le := cpop64_le w3
    apply BitVec.eq_of_toNat_eq
    rw [h32, hacc_eq, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        Nat.mod_eq_of_lt (by omega : w0.cpop.toNat + w1.cpop.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : w2.cpop.toNat + w3.cpop.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega :
          (w0.cpop.toNat + w1.cpop.toNat) + (w2.cpop.toNat + w3.cpop.toNat) < 2 ^ 64),
        bv64_toNat_ofNat (by omega : popcntBufSpec (bs.take idx.toNat) < 2 ^ 64),
        bv64_toNat_ofNat (by omega : popcntBufSpec (bs.take (idx.toNat + 32)) < 2 ^ 64),
        hspec32, Nat.mod_eq_of_lt (by omega)]
  · intro _ L _ hL
    exact hL bs.length (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.sub_zero _, rfl⟩

/-! ## 7. `utf8_validate` Branch Helpers & `Func.wp` Soundness -/

private theorem ule_sub_range {b : UInt8} (lo span : Nat)
    (hlo : lo < 256) (hhi : lo + span < 256) :
    ((BitVec.ofNat 8 b.toNat).setWidth 64 - BitVec.ofNat 64 lo).ule (BitVec.ofNat 64 span) =
      decide (lo ≤ b.toNat ∧ b.toNat ≤ lo + span) := by
  have hb := b.toNat_lt
  let x : BitVec 64 := (BitVec.ofNat 8 b.toNat).setWidth 64
  have hx : x.toNat = b.toNat := zext8_toNat b
  simp only [BitVec.ule, bv64_toNat_ofNat (Nat.lt_trans (by omega : span < 256) (by decide))]
  by_cases hge : lo ≤ b.toNat
  · have hsub : (x - BitVec.ofNat 64 lo).toNat = b.toNat - lo := by
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, hx, bv64_toNat_ofNat (Nat.lt_trans hlo (by decide))]; exact hge),
        hx, bv64_toNat_ofNat (Nat.lt_trans hlo (by decide))]
    rw [hsub]
    by_cases hle : b.toNat ≤ lo + span
    · have hl : b.toNat - lo ≤ span := by omega
      simp [hge, hle, hl]
    · have hnl : ¬ (b.toNat - lo ≤ span) := by omega
      simp [hge, hle, hnl]
  · have hsub : (x - BitVec.ofNat 64 lo).toNat = b.toNat + 2 ^ 64 - lo := by
      rw [BitVec.toNat_sub, hx, bv64_toNat_ofNat (Nat.lt_trans hlo (by decide))]
      have hlt : b.toNat + (2 ^ 64 - lo) < 2 ^ 64 := by omega
      rw [show 2 ^ 64 - lo + b.toNat = b.toNat + (2 ^ 64 - lo) by omega,
          Nat.mod_eq_of_lt hlt]
      omega
    rw [hsub]
    have hnl : ¬ (b.toNat + 2 ^ 64 - lo ≤ span) := by omega
    simp [hge, hnl]

private theorem cont_check_bv (b : UInt8) :
    decide ((BitVec.ofNat 8 b.toNat).setWidth 64 &&& (192 : BitVec 64) = (128 : BitVec 64)) =
      isUtf8Cont b := by
  have h1 : ((BitVec.ofNat 8 b.toNat).setWidth 64 &&& (192 : BitVec 64)).toNat =
      (b &&& 0xC0).toNat := by
    rw [BitVec.toNat_and, zext8_toNat, UInt8.toNat_and]
    rfl
  by_cases hc : isUtf8Cont b = true
  · have he : (b &&& 0xC0).toNat = 128 := by
      have := beq_iff_eq.mp hc
      rw [this]; rfl
    have hbv : (BitVec.ofNat 8 b.toNat).setWidth 64 &&& (192 : BitVec 64) = (128 : BitVec 64) :=
      BitVec.eq_of_toNat_eq (by rw [h1, he]; rfl)
    rw [hc, decide_eq_true hbv]
  · have hcf : isUtf8Cont b = false := Bool.eq_false_iff.mpr hc
    have hne : (b &&& 0xC0).toNat ≠ 128 := fun he => by
      have : b &&& 0xC0 = 0x80 := UInt8.toNat.inj he
      have : isUtf8Cont b = true := beq_iff_eq.mpr this
      rw [hcf] at this; cases this
    have hbv_ne : (BitVec.ofNat 8 b.toNat).setWidth 64 &&& (192 : BitVec 64) ≠ (128 : BitVec 64) :=
      fun he => hne (by rw [← h1, he]; rfl)
    rw [hcf, decide_eq_false hbv_ne]

/-- 3-byte RFC 3629 Table 3-7 validation step helper (keeps `utf8Validate_wp` < 200 lines). -/
private theorem utf8_3byte_step {buf len idx2 : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {Jcp : Cont [i64]}
    (hm : (bytes buf bs ⋆ R) m) (hlen_eq : len.toNat = bs.length) (_hlen64 : bs.length < 2 ^ 64)
    (hidx2_lt : idx2.toNat < bs.length)
    (hspec2 : utf8ValidSpec bs = utf8ValidSpec (bs.drop idx2.toNat))
    (hQ : Q (if utf8ValidSpec bs then 1#64 else 0#64, ()) m)
    (hJcp : ∀ n' ys m', n' < bs.length - idx2.toNat →
      (m' = m ∧ ys.1.toNat ≤ bs.length ∧ n' = bs.length - ys.1.toNat ∧
        utf8ValidSpec bs = utf8ValidSpec (bs.drop ys.1.toNat)) → Jcp ys m')
    (hb0_nasc : ¬ (bs[idx2.toNat].toNat < 0x80))
    (hb0_n2 : ¬ (0xC2 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xDF))
    (hb0_3 : 0xE0 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xEF) :
    let b0bv := (BitVec.ofNat 8 bs[idx2.toNat].toNat).setWidth 64
    (((3 : BitVec 64).ule (len - idx2) = true →
      ∃ b1v, loadVal m i8 (buf + idx2 + 1) = some b1v ∧
      ∃ b2v, loadVal m i8 (buf + idx2 + 2) = some b2v ∧
      let b1 := b1v.setWidth 64
      let b2 := b2v.setWidth 64
      (((decide (b1 &&& 192 = 128) && decide (b2 &&& 192 = 128)) = true →
        (((decide (b0bv = 224) && b1.ult 160) = true → Q (0, ()) m) ∧
         ((decide (b0bv = 224) && b1.ult 160) = false →
          (((decide (b0bv = 237) && (160 : BitVec 64).ule b1) = true → Q (0, ()) m) ∧
           ((decide (b0bv = 237) && (160 : BitVec 64).ule b1) = false →
            Jcp (idx2 + 3, ()) m))))) ∧
       ((decide (b1 &&& 192 = 128) && decide (b2 &&& 192 = 128)) = false →
        Q (0, ()) m))) ∧
    ((3 : BitVec 64).ule (len - idx2) = false → Q (0, ()) m)) := by
  dsimp only
  let b0 := bs[idx2.toNat]
  have hdrop0 : bs.drop idx2.toNat = b0 :: bs.drop (idx2.toNat + 1) :=
    List.drop_eq_getElem_cons hidx2_lt
  have hpb0 : buf + idx2 = buf + BitVec.ofNat 64 idx2.toNat := by simp
  have hcond3 := uge_sub_iff (len := len) (idx := idx2) (k := 3) (by omega) (by decide)
  rw [hlen_eq] at hcond3
  refine ⟨fun hhas3 => ?_, fun hnhas3 => ?_⟩
  · have hoff3 : idx2.toNat + 3 ≤ bs.length := of_decide_eq_true (by rw [← hcond3]; exact hhas3)
    let b1 := bs[idx2.toNat + 1]
    let b2 := bs[idx2.toNat + 2]
    have hdrop12 : bs.drop (idx2.toNat + 1) = b1 :: b2 :: bs.drop (idx2.toNat + 3) := by
      rw [List.drop_eq_getElem_cons (by omega),
          show idx2.toNat + 1 + 1 = idx2.toNat + 2 by omega,
          List.drop_eq_getElem_cons (by omega)]
    have hpb1 : buf + idx2 + (1 : BitVec 64) = buf + BitVec.ofNat 64 (idx2.toNat + 1) := by
      change buf + idx2 + BitVec.ofNat 64 1 = _
      rw [hpb0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    have hpb2 : buf + idx2 + (2 : BitVec 64) = buf + BitVec.ofNat 64 (idx2.toNat + 2) := by
      change buf + idx2 + BitVec.ofNat 64 2 = _
      rw [hpb0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    refine ⟨BitVec.ofNat 8 b1.toNat, by rw [hpb1]; exact load_bytes_at (by omega) (by omega) hm,
            BitVec.ofNat 8 b2.toNat, by rw [hpb2]; exact load_bytes_at (by omega) (by omega) hm,
            ?_, ?_⟩
    · intro hcc
      rw [cont_check_bv b1, cont_check_bv b2] at hcc
      simp only [Bool.and_eq_true] at hcc
      rcases hcc with ⟨hc1, hc2⟩
      refine ⟨fun hover => ?_, fun hnover => ?_⟩
      · have hover' : b0.toNat = 0xE0 ∧ b1.toNat < 0xA0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.ult, zext8_toNat,
            show (160 : BitVec 64).toNat = 0xA0 by decide] at hover
          exact ⟨by have := congrArg BitVec.toNat hover.1; simpa [zext8_toNat] using this,
                 hover.2⟩
        have hinv : utf8ValidSpec bs = false := by
          rw [hspec2, hdrop0, hdrop12]; unfold utf8ValidSpec
          dsimp only [b0] at hover' ⊢
          simp [hover'.1, hover'.2, hc1, hc2]
        simpa [hinv] using hQ
      · have hnover' : decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) = false :=
          decide_eq_false fun ⟨he0, hlt⟩ => by
            have hbv0 : (BitVec.ofNat 8 bs[idx2.toNat].toNat).setWidth 64 = (224 : BitVec 64) :=
              BitVec.eq_of_toNat_eq (by rw [zext8_toNat]; exact he0)
            have hult : ((BitVec.ofNat 8 b1.toNat).setWidth 64).ult 160 = true := by
              simp only [BitVec.ult, zext8_toNat]
              exact decide_eq_true hlt
            rw [hbv0, hult] at hnover
            simp at hnover
        refine ⟨fun hsurr => ?_, fun hnsurr => ?_⟩
        · have hsurr' : b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.ule, zext8_toNat,
              show (160 : BitVec 64).toNat = 0xA0 by decide] at hsurr
            exact ⟨by have := congrArg BitVec.toNat hsurr.1; simpa [zext8_toNat] using this,
                   hsurr.2⟩
          have hinv : utf8ValidSpec bs = false := by
            rw [hspec2, hdrop0, hdrop12]; unfold utf8ValidSpec
            dsimp only [b0] at hsurr' ⊢
            simp [hsurr'.1, hsurr'.2, hc1, hc2]
          simpa [hinv] using hQ
        · have hnsurr' : decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) = false :=
            decide_eq_false fun ⟨hed, hge⟩ => by
              have hbv0 : (BitVec.ofNat 8 bs[idx2.toNat].toNat).setWidth 64 = (237 : BitVec 64) :=
                BitVec.eq_of_toNat_eq (by rw [zext8_toNat]; exact hed)
              have hule : (160 : BitVec 64).ule ((BitVec.ofNat 8 b1.toNat).setWidth 64) = true := by
                simp only [BitVec.ule, zext8_toNat]
                exact decide_eq_true hge
              rw [hbv0, hule] at hnsurr
              simp at hnsurr
          have hnxt3 : (idx2 + (3 : BitVec 64)).toNat = idx2.toNat + 3 := by
            rw [BitVec.toNat_add, show (3 : BitVec 64).toNat = 3 by decide,
              Nat.mod_eq_of_lt (by omega)]
          refine hJcp (bs.length - (idx2.toNat + 3)) (idx2 + 3, ()) m (by omega)
            ⟨rfl, by rw [hnxt3]; exact hoff3, by rw [hnxt3], ?_⟩
          rw [hnxt3, hspec2, hdrop0, hdrop12]
          conv => lhs; unfold utf8ValidSpec
          dsimp only [b0] at hnover' hnsurr' ⊢
          simp only [hb0_nasc, hb0_n2, hb0_3, and_self, ↓reduceIte, hc1, hc2, hnover', hnsurr',
            Bool.not_false, Bool.true_and]
    · intro hcc_f
      rw [cont_check_bv b1, cont_check_bv b2] at hcc_f
      have hinv : utf8ValidSpec bs = false := by
        rw [hspec2, hdrop0, hdrop12]; unfold utf8ValidSpec
        dsimp only [b0]
        cases hc1 : isUtf8Cont b1 <;> cases hc2 : isUtf8Cont b2
        · simp only [hb0_nasc, hb0_n2, hb0_3, and_self, ↓reduceIte, Bool.false_and]
        · simp only [hb0_nasc, hb0_n2, hb0_3, and_self, ↓reduceIte, Bool.false_and]
        · simp only [hb0_nasc, hb0_n2, hb0_3, and_self, ↓reduceIte, Bool.and_false, Bool.false_and]
        · rw [hc1, hc2] at hcc_f; cases hcc_f
      simpa [hinv] using hQ
  · have hshort : bs.length - (idx2.toNat + 1) < 2 := by
      have hf : decide (idx2.toNat + 3 ≤ bs.length) = false := by rw [← hcond3]; exact hnhas3
      have := decide_eq_false_iff_not.mp hf
      omega
    have hlen_rem : (bs.drop (idx2.toNat + 1)).length < 2 := by
      rw [List.length_drop]; exact hshort
    have hinv : utf8ValidSpec bs = false := by
      rw [hspec2, hdrop0]
      cases hrem : bs.drop (idx2.toNat + 1) with
      | nil =>
        unfold utf8ValidSpec; dsimp only [b0]
        simp only [hb0_nasc, hb0_n2, hb0_3, and_self, ↓reduceIte]
      | cons x1 tail1 =>
        cases tail1 with
        | nil =>
          unfold utf8ValidSpec; dsimp only [b0]
          simp only [hb0_nasc, hb0_n2, hb0_3, and_self, ↓reduceIte]
        | cons x2 tail2 =>
          rw [hrem] at hlen_rem
          simp only [List.length_cons] at hlen_rem
          omega
    simpa [hinv] using hQ

/-- 4-byte RFC 3629 Table 3-7 validation step helper (keeps `utf8Validate_wp` < 200 lines). -/
private theorem utf8_4byte_step {buf len idx2 : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {Jcp : Cont [i64]}
    (hm : (bytes buf bs ⋆ R) m) (hlen_eq : len.toNat = bs.length) (_hlen64 : bs.length < 2 ^ 64)
    (hidx2_lt : idx2.toNat < bs.length)
    (hspec2 : utf8ValidSpec bs = utf8ValidSpec (bs.drop idx2.toNat))
    (hQ : Q (if utf8ValidSpec bs then 1#64 else 0#64, ()) m)
    (hJcp : ∀ n' ys m', n' < bs.length - idx2.toNat →
      (m' = m ∧ ys.1.toNat ≤ bs.length ∧ n' = bs.length - ys.1.toNat ∧
        utf8ValidSpec bs = utf8ValidSpec (bs.drop ys.1.toNat)) → Jcp ys m')
    (hb0_nasc : ¬ (bs[idx2.toNat].toNat < 0x80))
    (hb0_n2 : ¬ (0xC2 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xDF))
    (hb0_n3 : ¬ (0xE0 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xEF))
    (hb0_4 : 0xF0 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xF4) :
    let b0bv := (BitVec.ofNat 8 bs[idx2.toNat].toNat).setWidth 64
    (((4 : BitVec 64).ule (len - idx2) = true →
      ∃ b1v, loadVal m i8 (buf + idx2 + 1) = some b1v ∧
      ∃ b2v, loadVal m i8 (buf + idx2 + 2) = some b2v ∧
      ∃ b3v, loadVal m i8 (buf + idx2 + 3) = some b3v ∧
      let b1 := b1v.setWidth 64
      let b2 := b2v.setWidth 64
      let b3 := b3v.setWidth 64
      ((((decide (b1 &&& 192 = 128) && decide (b2 &&& 192 = 128)) &&
          decide (b3 &&& 192 = 128)) = true →
        (((decide (b0bv = 240) && b1.ult 144) = true → Q (0, ()) m) ∧
         ((decide (b0bv = 240) && b1.ult 144) = false →
          (((decide (b0bv = 244) && (144 : BitVec 64).ule b1) = true → Q (0, ()) m) ∧
           ((decide (b0bv = 244) && (144 : BitVec 64).ule b1) = false →
            Jcp (idx2 + 4, ()) m))))) ∧
       (((decide (b1 &&& 192 = 128) && decide (b2 &&& 192 = 128)) &&
          decide (b3 &&& 192 = 128)) = false →
        Q (0, ()) m))) ∧
    ((4 : BitVec 64).ule (len - idx2) = false → Q (0, ()) m)) := by
  dsimp only
  let b0 := bs[idx2.toNat]
  have hdrop0 : bs.drop idx2.toNat = b0 :: bs.drop (idx2.toNat + 1) :=
    List.drop_eq_getElem_cons hidx2_lt
  have hpb0 : buf + idx2 = buf + BitVec.ofNat 64 idx2.toNat := by simp
  have hcond4 := uge_sub_iff (len := len) (idx := idx2) (k := 4) (by omega) (by decide)
  rw [hlen_eq] at hcond4
  refine ⟨fun hhas4 => ?_, fun hnhas4 => ?_⟩
  · have hoff4 : idx2.toNat + 4 ≤ bs.length := of_decide_eq_true (by rw [← hcond4]; exact hhas4)
    let b1 := bs[idx2.toNat + 1]
    let b2 := bs[idx2.toNat + 2]
    let b3 := bs[idx2.toNat + 3]
    have hdrop123 : bs.drop (idx2.toNat + 1) = b1 :: b2 :: b3 :: bs.drop (idx2.toNat + 4) := by
      rw [List.drop_eq_getElem_cons (by omega),
          show idx2.toNat + 1 + 1 = idx2.toNat + 2 by omega,
          List.drop_eq_getElem_cons (by omega),
          show idx2.toNat + 2 + 1 = idx2.toNat + 3 by omega,
          List.drop_eq_getElem_cons (by omega)]
    have hpb1 : buf + idx2 + (1 : BitVec 64) = buf + BitVec.ofNat 64 (idx2.toNat + 1) := by
      change buf + idx2 + BitVec.ofNat 64 1 = _
      rw [hpb0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    have hpb2 : buf + idx2 + (2 : BitVec 64) = buf + BitVec.ofNat 64 (idx2.toNat + 2) := by
      change buf + idx2 + BitVec.ofNat 64 2 = _
      rw [hpb0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    have hpb3 : buf + idx2 + (3 : BitVec 64) = buf + BitVec.ofNat 64 (idx2.toNat + 3) := by
      change buf + idx2 + BitVec.ofNat 64 3 = _
      rw [hpb0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
    refine ⟨BitVec.ofNat 8 b1.toNat, by rw [hpb1]; exact load_bytes_at (by omega) (by omega) hm,
            BitVec.ofNat 8 b2.toNat, by rw [hpb2]; exact load_bytes_at (by omega) (by omega) hm,
            BitVec.ofNat 8 b3.toNat, by rw [hpb3]; exact load_bytes_at (by omega) (by omega) hm,
            ?_, ?_⟩
    · intro hccc
      rw [cont_check_bv b1, cont_check_bv b2, cont_check_bv b3] at hccc
      simp only [Bool.and_eq_true] at hccc
      rcases hccc with ⟨⟨hc1, hc2⟩, hc3⟩
      refine ⟨fun hover => ?_, fun hnover => ?_⟩
      · have hover' : b0.toNat = 0xF0 ∧ b1.toNat < 0x90 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.ult, zext8_toNat,
            show (144 : BitVec 64).toNat = 0x90 by decide] at hover
          exact ⟨by have := congrArg BitVec.toNat hover.1; simpa [zext8_toNat] using this,
                 hover.2⟩
        have hinv : utf8ValidSpec bs = false := by
          rw [hspec2, hdrop0, hdrop123]; unfold utf8ValidSpec
          dsimp only [b0] at hover' ⊢
          simp [hover'.1, hover'.2, hc1, hc2, hc3]
        simpa [hinv] using hQ
      · have hnover' : decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) = false :=
          decide_eq_false fun ⟨hf0, hlt⟩ => by
            have hbv0 : (BitVec.ofNat 8 bs[idx2.toNat].toNat).setWidth 64 = (240 : BitVec 64) :=
              BitVec.eq_of_toNat_eq (by rw [zext8_toNat]; exact hf0)
            have hult : ((BitVec.ofNat 8 b1.toNat).setWidth 64).ult 144 = true := by
              simp only [BitVec.ult, zext8_toNat]
              exact decide_eq_true hlt
            rw [hbv0, hult] at hnover
            simp at hnover
        refine ⟨fun hoob => ?_, fun hnoob => ?_⟩
        · have hoob' : b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.ule, zext8_toNat,
              show (144 : BitVec 64).toNat = 0x90 by decide] at hoob
            exact ⟨by have := congrArg BitVec.toNat hoob.1; simpa [zext8_toNat] using this,
                   hoob.2⟩
          have hinv : utf8ValidSpec bs = false := by
            rw [hspec2, hdrop0, hdrop123]; unfold utf8ValidSpec
            dsimp only [b0] at hoob' ⊢
            simp [hoob'.1, hoob'.2, hc1, hc2, hc3]
          simpa [hinv] using hQ
        · have hnoob' : decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) = false :=
            decide_eq_false fun ⟨hf4, hge⟩ => by
              have hbv0 : (BitVec.ofNat 8 bs[idx2.toNat].toNat).setWidth 64 = (244 : BitVec 64) :=
                BitVec.eq_of_toNat_eq (by rw [zext8_toNat]; exact hf4)
              have hule : (144 : BitVec 64).ule ((BitVec.ofNat 8 b1.toNat).setWidth 64) = true := by
                simp only [BitVec.ule, zext8_toNat]
                exact decide_eq_true hge
              rw [hbv0, hule] at hnoob
              simp at hnoob
          have hnxt4 : (idx2 + (4 : BitVec 64)).toNat = idx2.toNat + 4 := by
            rw [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 by decide,
              Nat.mod_eq_of_lt (by omega)]
          refine hJcp (bs.length - (idx2.toNat + 4)) (idx2 + 4, ()) m (by omega)
            ⟨rfl, by rw [hnxt4]; exact hoff4, by rw [hnxt4], ?_⟩
          rw [hnxt4, hspec2, hdrop0, hdrop123]
          conv => lhs; unfold utf8ValidSpec
          dsimp only [b0] at hnover' hnoob' ⊢
          simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte, hc1, hc2, hc3,
            hnover', hnoob', Bool.not_false, Bool.true_and]
    · intro hccc_f
      rw [cont_check_bv b1, cont_check_bv b2, cont_check_bv b3] at hccc_f
      have hinv : utf8ValidSpec bs = false := by
        rw [hspec2, hdrop0, hdrop123]; unfold utf8ValidSpec
        dsimp only [b0]
        cases hc1 : isUtf8Cont b1 <;> cases hc2 : isUtf8Cont b2 <;> cases hc3 : isUtf8Cont b3
        · simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte, Bool.false_and]
        · simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte, Bool.false_and]
        · simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte, Bool.false_and]
        · simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte, Bool.false_and]
        · simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte,
            Bool.and_false, Bool.false_and]
        · simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte,
            Bool.and_false, Bool.false_and]
        · simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte,
            Bool.and_false, Bool.false_and]
        · rw [hc1, hc2, hc3] at hccc_f; cases hccc_f
      simpa [hinv] using hQ
  · have hshort : bs.length - (idx2.toNat + 1) < 3 := by
      have hf : decide (idx2.toNat + 4 ≤ bs.length) = false := by rw [← hcond4]; exact hnhas4
      have := decide_eq_false_iff_not.mp hf
      omega
    have hlen_rem : (bs.drop (idx2.toNat + 1)).length < 3 := by
      rw [List.length_drop]; exact hshort
    have hinv : utf8ValidSpec bs = false := by
      rw [hspec2, hdrop0]
      cases hrem : bs.drop (idx2.toNat + 1) with
      | nil =>
        unfold utf8ValidSpec; dsimp only [b0]
        simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte]
      | cons x1 t1 =>
        cases t1 with
        | nil =>
          unfold utf8ValidSpec; dsimp only [b0]
          simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte]
        | cons x2 t2 =>
          cases t2 with
          | nil =>
            unfold utf8ValidSpec; dsimp only [b0]
            simp only [hb0_nasc, hb0_n2, hb0_n3, hb0_4, and_self, ↓reduceIte]
          | cons x3 t3 =>
            rw [hrem] at hlen_rem
            simp only [List.length_cons] at hlen_rem
            omega
    simpa [hinv] using hQ

/-- **Kernel 3 (`utf8_validate`) `Func.wp` Soundness (`<= std3`)**. -/
theorem utf8Validate_wp (Γ : Env) :
    ∀ xs m Q X, utf8ValidateContract xs m Q X → Func.wp Γ utf8Validate xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen_eq, hlen_lt, hQ⟩
  have hlen64 : bs.length < 2 ^ 64 := Nat.lt_trans hlen_lt (by decide)
  dsimp only [Func.wp, utf8Validate]
  refine wp_loop_group
    (fun r (idx0, ()) m' =>
      m' = m ∧ idx0.toNat ≤ bs.length ∧ r = bs.length - idx0.toNat ∧
      utf8ValidSpec bs = utf8ValidSpec (bs.drop idx0.toNat))
    ?_ ?_
  · intro Jcp r0 ⟨idx0, ⟨⟩⟩ m0 hJcp ⟨hm0, hidx0_le, hr0, hspec0⟩
    subst m0
    dsimp only [Blocks.get_here]
    refine wp_loop_break_group
      (fun (idx1, ()) m' =>
        m' = m ∧ idx0.toNat ≤ idx1.toNat ∧ idx1.toNat ≤ bs.length ∧
        utf8ValidSpec bs = utf8ValidSpec (bs.drop idx1.toNat))
      (fun r (i, ()) m' =>
        m' = m ∧ idx0.toNat ≤ i.toNat ∧ i.toNat ≤ bs.length ∧ r = bs.length - i.toNat ∧
        utf8ValidSpec bs = utf8ValidSpec (bs.drop i.toNat))
      ?_ ?_ ?_
    · intro _ ⟨idx1, ⟨⟩⟩ m1 ⟨hm1, h01, hidx1_le, hspec1⟩
      subst m1
      dsimp only [Blocks.get_here]
      refine wp_loop_break_group
        (fun (idx2, ()) m' =>
          m' = m ∧ idx0.toNat ≤ idx2.toNat ∧ idx2.toNat ≤ bs.length ∧
          utf8ValidSpec bs = utf8ValidSpec (bs.drop idx2.toNat))
        (fun r (j, ()) m' =>
          m' = m ∧ idx0.toNat ≤ j.toNat ∧ j.toNat ≤ bs.length ∧ r = bs.length - j.toNat ∧
          utf8ValidSpec bs = utf8ValidSpec (bs.drop j.toNat))
        ?_ ?_ ?_
      · intro _ ⟨idx2, ⟨⟩⟩ m2 ⟨hm2, h02, hidx2_le, hspec2⟩
        subst m2
        dsimp only [Blocks.get_here]
        wp_unfold
        refine ⟨fun hdone => ?_, fun hndone => ?_⟩
        · have heq : idx2.toNat = bs.length := by
            rw [hdone, hlen_eq]
          have hvalid : utf8ValidSpec bs = true := by
            rw [hspec2, heq, List.drop_length]; rfl
          simpa [hvalid] using hQ
        · have hidx2_lt : idx2.toNat < bs.length := by
            have hne : idx2.toNat ≠ bs.length := fun he => hndone
              (BitVec.eq_of_toNat_eq (by rw [he, hlen_eq]))
            omega
          let b0 := bs[idx2.toNat]
          have hdrop0 : bs.drop idx2.toNat = b0 :: bs.drop (idx2.toNat + 1) :=
            List.drop_eq_getElem_cons hidx2_lt
          have hpb0 : buf + idx2 = buf + BitVec.ofNat 64 idx2.toNat := by simp
          refine ⟨BitVec.ofNat 8 b0.toNat,
            by rw [hpb0]; exact load_bytes_at hidx2_lt (by omega) hm,
            ?_, ?_⟩
          · intro hasc
            have hb0_asc : b0.toNat < 0x80 := by
              simp only [BitVec.ult, zext8_toNat] at hasc
              exact of_decide_eq_true hasc
            have hnxt1 : (idx2 + (1 : BitVec 64)).toNat = idx2.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine hJcp (bs.length - (idx2.toNat + 1)) (idx2 + 1, ()) m (by omega)
              ⟨rfl, by rw [hnxt1]; omega, by rw [hnxt1], ?_⟩
            rw [hnxt1, hspec2, hdrop0]
            conv => lhs; unfold utf8ValidSpec
            simp [hb0_asc]
          · intro hnasc
            have hb0_nasc : ¬ (b0.toNat < 0x80) := by
              simp only [BitVec.ult, zext8_toNat] at hnasc
              exact decide_eq_false_iff_not.mp hnasc
            have hr2 := ule_sub_range (b := b0) 194 29 (by decide) (by decide)
            refine ⟨fun his2 => ?_, fun hnis2 => ?_⟩
            · have hb0_2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF :=
                of_decide_eq_true (by rw [← hr2]; exact his2)
              have hcond2 := uge_sub_iff (len := len) (idx := idx2) (k := 2) (by omega) (by decide)
              rw [hlen_eq] at hcond2
              refine ⟨fun hhas2 => ?_, fun hnhas2 => ?_⟩
              · have hoff2 : idx2.toNat + 2 ≤ bs.length :=
                  of_decide_eq_true (by rw [← hcond2]; exact hhas2)
                let b1 := bs[idx2.toNat + 1]
                have hdrop1 : bs.drop (idx2.toNat + 1) = b1 :: bs.drop (idx2.toNat + 2) :=
                  List.drop_eq_getElem_cons (by omega)
                have hpb1 : buf + idx2 + (1 : BitVec 64) =
                    buf + BitVec.ofNat 64 (idx2.toNat + 1) := by
                  change buf + idx2 + BitVec.ofNat 64 1 = _
                  rw [hpb0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
                refine ⟨BitVec.ofNat 8 b1.toNat,
                  by rw [hpb1]; exact load_bytes_at (by omega) (by omega) hm,
                  ?_, ?_⟩
                · intro hc1
                  have hb1_c : isUtf8Cont b1 = true := by
                    rw [← cont_check_bv b1]; exact decide_eq_true hc1
                  have hnxt2 : (idx2 + (2 : BitVec 64)).toNat = idx2.toNat + 2 := by
                    rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 by decide,
                      Nat.mod_eq_of_lt (by omega)]
                  refine hJcp (bs.length - (idx2.toNat + 2)) (idx2 + 2, ()) m (by omega)
                    ⟨rfl, by rw [hnxt2]; exact hoff2, by rw [hnxt2], ?_⟩
                  rw [hnxt2, hspec2, hdrop0, hdrop1]
                  conv => lhs; unfold utf8ValidSpec
                  simp [hb0_nasc, hb0_2, hb1_c]
                · intro hnc1
                  have hb1_nc : isUtf8Cont b1 = false := by
                    rw [← cont_check_bv b1]; exact decide_eq_false hnc1
                  have hinv : utf8ValidSpec bs = false := by
                    rw [hspec2, hdrop0, hdrop1]; unfold utf8ValidSpec
                    simp [hb0_nasc, hb0_2, hb1_nc]
                  simpa [hinv] using hQ
              · have hrem1 : idx2.toNat + 1 = bs.length := by
                  have hf : decide (idx2.toNat + 2 ≤ bs.length) = false := by
                    rw [← hcond2]; exact hnhas2
                  have := decide_eq_false_iff_not.mp hf
                  omega
                have hinv : utf8ValidSpec bs = false := by
                  rw [hspec2, hdrop0, hrem1, List.drop_length]; unfold utf8ValidSpec
                  simp [hb0_nasc, hb0_2]
                simpa [hinv] using hQ
            · have hb0_n2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by
                have hf : decide (194 ≤ b0.toNat ∧ b0.toNat ≤ 194 + 29) = false := by
                  rw [← hr2]; exact hnis2
                exact decide_eq_false_iff_not.mp hf
              have hr3 := ule_sub_range (b := b0) 224 15 (by decide) (by decide)
              refine ⟨fun his3 => ?_, fun hnis3 => ?_⟩
              · have hb0_3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF :=
                  of_decide_eq_true (by rw [← hr3]; exact his3)
                exact utf8_3byte_step hm hlen_eq hlen64 hidx2_lt hspec2 hQ
                  (fun n' ys m' hlt hinv => hJcp n' ys m' (by omega) hinv)
                  hb0_nasc hb0_n2 hb0_3
              · have hb0_n3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) := by
                  have hf : decide (224 ≤ b0.toNat ∧ b0.toNat ≤ 224 + 15) = false := by
                    rw [← hr3]; exact hnis3
                  exact decide_eq_false_iff_not.mp hf
                have hr4 := ule_sub_range (b := b0) 240 4 (by decide) (by decide)
                refine ⟨fun his4 => ?_, fun hnis4 => ?_⟩
                · have hb0_4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 :=
                    of_decide_eq_true (by rw [← hr4]; exact his4)
                  exact utf8_4byte_step hm hlen_eq hlen64 hidx2_lt hspec2 hQ
                    (fun n' ys m' hlt hinv => hJcp n' ys m' (by omega) hinv)
                    hb0_nasc hb0_n2 hb0_n3 hb0_4
                · have hb0_n4 : ¬ (0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) := by
                    have hf : decide (240 ≤ b0.toNat ∧ b0.toNat ≤ 240 + 4) = false := by
                      rw [← hr4]; exact hnis4
                    exact decide_eq_false_iff_not.mp hf
                  have hinv : utf8ValidSpec bs = false := by
                    rw [hspec2, hdrop0]; unfold utf8ValidSpec
                    simp [hb0_nasc, hb0_n2, hb0_n3, hb0_n4]
                  simpa [hinv] using hQ
      · intro B L r ⟨j, ⟨⟩⟩ m' hB hL ⟨hm', h0j, hj_le, _, hspecj⟩
        subst m'
        dsimp only [Blocks.get_here]
        wp_unfold
        have hcond := uge_sub_iff (len := len) (idx := j) (k := 8) (by omega) (by decide)
        rw [hlen_eq] at hcond
        refine ⟨fun hcan => ?_, fun _ => hB (j, ()) m ⟨rfl, h0j, hj_le, hspecj⟩⟩
        have hoff8 : j.toNat + 8 ≤ bs.length :=
          of_decide_eq_true (by rw [← hcond]; exact hcan)
        let sl := (bs.drop j.toNat).take 8
        have hsl_len : sl.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
        refine ⟨pack8LE sl,
          by rw [show buf + j = buf + BitVec.ofNat 64 j.toNat by simp];
             exact load64_bytes_at hoff8 (by omega) hm,
          ?_, fun _ => hB (j, ()) m ⟨rfl, h0j, hj_le, hspecj⟩⟩
        intro hok8
        have hasc := pack8LE_ascii_of_and_swarHighs hsl_len hok8
        have hj8 : (j + (8 : BitVec 64)).toNat = j.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 by decide,
            Nat.mod_eq_of_lt (by omega)]
        refine hL (bs.length - (j.toNat + 8)) (j + 8, ()) m (by omega)
          ⟨rfl, by rw [hj8]; omega, by rw [hj8]; exact hoff8, by rw [hj8], ?_⟩
        rw [hj8, hspecj, list_drop_split bs j.toNat 8 hoff8,
            utf8ValidSpec_ascii_prefix _ hasc]
      · intro _ L _ hL
        exact hL (bs.length - idx1.toNat) (idx1, ()) m ⟨rfl, h01, hidx1_le, rfl, hspec1⟩
    · intro B L r ⟨i, ⟨⟩⟩ m' hB hL ⟨hm', h0i, hi_le, _, hspeci⟩
      subst m'
      dsimp only [Blocks.get_here]
      wp_unfold
      have hcond := uge_sub_iff (len := len) (idx := i) (k := 16) (by omega) (by decide)
      rw [hlen_eq] at hcond
      refine ⟨fun hcan => ?_, fun _ => hB (i, ()) m ⟨rfl, h0i, hi_le, hspeci⟩⟩
      have hoff16 : i.toNat + 16 ≤ bs.length :=
        of_decide_eq_true (by rw [← hcond]; exact hcan)
      let sl0 := (bs.drop i.toNat).take 8
      let sl1 := (bs.drop (i.toNat + 8)).take 8
      have hl0 : sl0.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
      have hl1 : sl1.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
      have hp0 : buf + i = buf + BitVec.ofNat 64 i.toNat := by simp
      have hp1 : buf + i + (8 : BitVec 64) = buf + BitVec.ofNat 64 (i.toNat + 8) := by
        change buf + i + BitVec.ofNat 64 8 = _
        rw [hp0, BitVec.add_assoc, bv64_add_ofNat (by omega)]
      refine ⟨pack8LE sl0, hp0 ▸ load64_bytes_at (by omega) (by omega) hm,
              pack8LE sl1, hp1 ▸ load64_bytes_at (by omega) (by omega) hm,
              ?_, fun _ => hB (i, ()) m ⟨rfl, h0i, hi_le, hspeci⟩⟩
      intro hok16
      rcases or_and_swarHighs_zero hok16 with ⟨hz0, hz1⟩
      have hasc0 := pack8LE_ascii_of_and_swarHighs hl0 hz0
      have hasc1 := pack8LE_ascii_of_and_swarHighs hl1 hz1
      have hi16 : (i + (16 : BitVec 64)).toNat = i.toNat + 16 := by
        rw [BitVec.toNat_add, show (16 : BitVec 64).toNat = 16 by decide,
          Nat.mod_eq_of_lt (by omega)]
      refine hL (bs.length - (i.toNat + 16)) (i + 16, ()) m (by omega)
        ⟨rfl, by rw [hi16]; omega, by rw [hi16]; exact hoff16, by rw [hi16], ?_⟩
      rw [hi16, hspeci, list_drop_split bs i.toNat 8 (by omega),
          utf8ValidSpec_ascii_prefix _ hasc0,
          list_drop_split bs (i.toNat + 8) 8 (by omega),
          utf8ValidSpec_ascii_prefix _ hasc1]
    · intro _ L _ hL
      exact hL (bs.length - idx0.toNat) (idx0, ()) m ⟨rfl, Nat.le_refl _, hidx0_le, rfl, hspec0⟩
  · intro Jcp hJcp
    exact hJcp bs.length (0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.sub_zero _, rfl⟩

/-! ## 8. Closed `ModuleOk` Certificates -/

/-- Closed `ModuleOk` for `dataKernelsModule` (`memchr_swar`, `popcnt_buf`, `utf8_validate`). -/
theorem dataKernelsModule_ok : ModuleOk dataKernelsEnv dataKernelsModule := by
  refine ⟨by simp [Module.namesNodup, Module.names, dataKernelsModule,
    memchrSwarFn, popcntBufFn, utf8ValidateFn], fun pre fn post hsplit => ?_⟩
  rcases pre with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, pre⟩⟩⟩ <;>
    simp [dataKernelsModule, memchrSwarFn, popcntBufFn, utf8ValidateFn] at hsplit
  · rcases hsplit with ⟨rfl, rfl⟩
    exact ⟨memchrSwar_wf, Fn.callsOk_of_checkCallsOk (by decide),
      memchrSwar_wp dataKernelsEnv⟩
  · rcases hsplit with ⟨rfl, rfl, rfl⟩
    exact ⟨popcntBuf_wf, Fn.callsOk_of_checkCallsOk (by decide),
      popcntBuf_wp dataKernelsEnv⟩
  · rcases hsplit with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨utf8Validate_wf, Fn.callsOk_of_checkCallsOk (by decide),
      utf8Validate_wp dataKernelsEnv⟩

/-- Closed `ModuleOk` for `popcntHwModule` (`popcnt_buf_hw`). -/
theorem popcntHwModule_ok : ModuleOk popcntHwEnv popcntHwModule := by
  refine ⟨by simp [Module.namesNodup, Module.names, popcntHwModule, popcntBufHwFn],
    fun pre fn post hsplit => ?_⟩
  rcases pre with _ | ⟨a0, pre⟩ <;> simp [popcntHwModule, popcntBufHwFn] at hsplit
  rcases hsplit with ⟨rfl, rfl⟩
  exact ⟨popcntBufHw_wf, Fn.callsOk_of_checkCallsOk (by decide),
    popcntBufHw_wp popcntHwEnv⟩

end

end LeanQbe.T.Examples.Crypto.DataKernels
