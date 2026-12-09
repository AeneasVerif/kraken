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
import LeanQbe.T.Logic.C0Grind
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
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Crypto.DataKernels

open Std.ExtHashMap LeanQbe.T
open scoped LeanQbe.T LeanQbe.T.C0Grind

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

end

public section

/-- Little-endian `Nat` value of a byte slice. -/
private def packBytesLE : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * packBytesLE rest

/-- Little-endian 64-bit word packed from an 8-byte slice. -/
private def pack8LE (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (packBytesLE bs)

/-! ## 2. Unaligned 8-Byte Word Packing & Byte-Slice Memory Load Lemmas -/

private theorem pow256_pos (m : Nat) : 0 < 256 ^ m := Nat.pow_pos (Nat.succ_pos 255)
private theorem pow256_lt_pow64 : 256 < 2 ^ 64 := by decide
private theorem lt_pow64_of_lt256 {k : Nat} (hk : k < 256) : k < 2 ^ 64 :=
  Nat.lt_trans hk pow256_lt_pow64
private theorem pow256_8_eq : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
private theorem lt64_lt_pow64 : 64 < 2 ^ 64 := by decide
private theorem pow256_le_pow256 {m n : Nat} (h : m ≤ n) : 256 ^ m ≤ 256 ^ n :=
  Nat.pow_le_pow_right (by decide : 1 ≤ 256) h

private theorem add256_lt {a b p : Nat} (ha : a < 256) (hb : b < p) : a + 256 * b < 256 * p :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (256 * b))
    (by rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left 256 hb)

private theorem packBytesLE_lt : ∀ (bs : List UInt8), packBytesLE bs < 256 ^ bs.length
  | [] => by decide
  | b :: rest => by
    simp only [packBytesLE, List.length_cons, Nat.pow_succ]
    exact Nat.mul_comm (256 ^ rest.length) 256 ▸ add256_lt b.toNat_lt (packBytesLE_lt rest)

private theorem pack8LE_toNat {bs : List UInt8} (h8 : bs.length = 8) :
    (pack8LE bs).toNat = packBytesLE bs := by
  have hlt : packBytesLE bs < 2 ^ 64 := by
    have h := packBytesLE_lt bs; rw [h8, pow256_8_eq] at h; exact h
  dsimp only [pack8LE]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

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

private theorem load64_bytes_at {base : BitVec 64} {bs : List UInt8} {off : Nat}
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
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have h256 : 256 = 2 ^ i * (2 * 2 ^ (7 - i)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add, show i + (7 - i + 1) = 8 by omega]
    rw [h256, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
      Nat.mul_assoc 2, Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, show 8 + (i - 8) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem nat_and_pow256_split (a b c d : Nat) (hb : b < 256) (hd : d < 256) :
    (b + 256 * a) &&& (d + 256 * c) = (b &&& d) + 256 * (a &&& c) := by
  have hbd : b &&& d < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hb
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, testBit_add_mul_256 a b i hb, testBit_add_mul_256 c d i hd,
      testBit_add_mul_256 (a &&& c) (b &&& d) i hbd]
  by_cases hi : i < 8 <;> simp [hi, Nat.testBit_and]

private theorem nat_xor_pow256_split (a b c d : Nat) (hb : b < 256) (hd : d < 256) :
    (b + 256 * a) ^^^ (d + 256 * c) = (b ^^^ d) + 256 * (a ^^^ c) := by
  have hbd : b ^^^ d < 256 := by
    have hu := ((UInt8.ofNat b) ^^^ (UInt8.ofNat d)).toNat_lt
    simpa [UInt8.toNat_xor, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] using hu
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, testBit_add_mul_256 a b i hb, testBit_add_mul_256 c d i hd,
      testBit_add_mul_256 (a ^^^ c) (b ^^^ d) i hbd]
  by_cases hi : i < 8 <;> simp [hi, Nat.testBit_xor]

/-! ## 3. Mycroft SWAR Zero-Byte Algebra & `ctz` Soundness (`memchr_swar`) -/

private def onesNat : Nat → Nat | 0 => 0 | m + 1 => 1 + 256 * onesNat m
private def highsNat : Nat → Nat | 0 => 0 | m + 1 => 128 + 256 * highsNat m

private theorem onesNat_8_eq : swarOnes.toNat = onesNat 8 := by decide
private theorem highsNat_8_eq : swarHighs.toNat = highsNat 8 := by decide

private theorem onesNat_lt : ∀ m, onesNat m < 256 ^ m
  | 0 => by decide
  | m + 1 => by
    simp only [onesNat, Nat.pow_succ]
    exact Nat.mul_comm (256 ^ m) 256 ▸ add256_lt (by decide : 1 < 256) (onesNat_lt m)

private theorem byte_swar_nonzero {v : Nat} (h1 : 1 ≤ v) (h255 : v < 256) :
    (((v - 1) &&& (255 - v)) &&& 128) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow,
    Nat.zero_testBit]
  by_cases hi : 7 = i
  · subst hi; simp only [decide_true, Bool.and_true]
    by_cases hv : v < 128
    · rw [Nat.testBit_lt_two_pow (by omega : v - 1 < 2 ^ 7)]; rfl
    · rw [Nat.testBit_lt_two_pow (by omega : 255 - v < 2 ^ 7)]; simp
  · simp [hi]

private theorem swar_sub_mod_step {b V O P : Nat}
    (hb1 : 1 ≤ b) (hb256 : b < 256) (hV : V < P) (hO : O < P) :
    (b + 256 * V + 256 * P - (1 + 256 * O)) % (256 * P) =
      (b - 1) + 256 * ((V + P - O) % P) := by
  have hP := Nat.zero_lt_of_lt hV
  have hb1_lt : b - 1 < 256 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb256
  have hb_eq : b = (b - 1) + 1 := (Nat.sub_add_cancel hb1).symm
  by_cases hle : O ≤ V
  · have hvo_lt : V - O < P := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hV
    have h1 : b + 256 * V + 256 * P = (1 + 256 * O) + (((b - 1) + 256 * (V - O)) + 256 * P) := by
      calc b + 256 * V + 256 * P
          = ((b - 1) + 1) + 256 * (O + (V - O)) + 256 * P := by
            rw [← hb_eq, Nat.add_sub_cancel' hle]
        _ = (1 + 256 * O) + (((b - 1) + 256 * (V - O)) + 256 * P) := by
            rw [Nat.mul_add]; ac_rfl
    have h2 : V + P - O = (V - O) + P := Nat.sub_add_comm hle
    rw [h1, Nat.add_sub_cancel_left, Nat.add_mod_right,
      Nat.mod_eq_of_lt (add256_lt hb1_lt hvo_lt),
      h2, Nat.add_mod_right, Nat.mod_eq_of_lt hvo_lt]
  · have hlt : V < O := Nat.lt_of_not_le hle
    have hle_vp : O ≤ V + P := Nat.le_trans (Nat.le_of_lt hO) (Nat.le_add_left _ _)
    have hvpo_lt : V + P - O < P :=
      Nat.sub_lt_left_of_lt_add hle_vp (Nat.add_lt_add_right hlt P)
    have h1 : b + 256 * V + 256 * P = (1 + 256 * O) + ((b - 1) + 256 * (V + P - O)) := by
      calc b + 256 * V + 256 * P
          = ((b - 1) + 1) + 256 * (V + P) := by rw [← hb_eq, Nat.mul_add, Nat.add_assoc]
        _ = ((b - 1) + 1) + 256 * (O + (V + P - O)) := by rw [Nat.add_sub_cancel' hle_vp]
        _ = (1 + 256 * O) + ((b - 1) + 256 * (V + P - O)) := by rw [Nat.mul_add]; ac_rfl
    rw [h1, Nat.add_sub_cancel_left,
      Nat.mod_eq_of_lt (add256_lt hb1_lt hvpo_lt),
      Nat.mod_eq_of_lt hvpo_lt]

private theorem swar_not_step {b V P : Nat} (hb : b < 256) (hV : V < P) :
    (256 * P - 1) - (b + 256 * V) = (255 - b) + 256 * ((P - 1) - V) := by
  cases P with
  | zero => cases hV
  | succ P' =>
    have hvp : V ≤ P' := Nat.le_of_lt_succ hV
    have hbp : b ≤ 255 := Nat.le_of_lt_succ hb
    rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_assoc (by decide : 1 ≤ 256),
      show (256 : Nat) - 1 = 255 from rfl]
    have hrhs : 256 * P' + 255 = (b + 256 * V) + ((255 - b) + 256 * (P' - V)) := by
      calc 256 * P' + 255
          = 256 * (V + (P' - V)) + (b + (255 - b)) := by
            rw [Nat.add_sub_cancel' hvp, Nat.add_sub_cancel' hbp]
        _ = (b + 256 * V) + ((255 - b) + 256 * (P' - V)) := by rw [Nat.mul_add]; ac_rfl
    rw [hrhs, Nat.add_sub_cancel_left]

private theorem swar_zero_mod_step {V O P : Nat} (hO : O < P) (_hV : V < P) :
    (256 * V + 256 * P - (1 + 256 * O)) % 256 = 255 := by
  cases P with
  | zero => cases hO
  | succ P' =>
    have hop : O ≤ P' := Nat.le_of_lt_succ hO
    have hdecomp : 256 * V + 256 * (P' + 1) = (1 + 256 * O) + (255 + 256 * (V + (P' - O))) := by
      calc 256 * V + 256 * (P' + 1)
          = 256 * V + (256 * (O + (P' - O)) + 256) := by
            rw [Nat.mul_succ, Nat.add_sub_cancel' hop]
        _ = (1 + 256 * O) + (255 + 256 * (V + (P' - O))) := by
            rw [Nat.mul_add, Nat.mul_add, show (256 : Nat) = 1 + 255 from rfl]; ac_rfl
    rw [hdecomp, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left]

private def swarMaskNat (m V : Nat) : Nat :=
  (((V + 256 ^ m - onesNat m) % 256 ^ m) &&& ((256 ^ m - 1) - V)) &&& highsNat m

private theorem swarMaskNat_step_nonzero {m : Nat} {b : UInt8} {V : Nat}
    (hb : b ≠ 0) (hV : V < 256 ^ m) :
    swarMaskNat (m + 1) (b.toNat + 256 * V) = 256 * swarMaskNat m V := by
  have hb0 : 1 ≤ b.toNat := Nat.pos_of_ne_zero fun h => hb (UInt8.toNat.inj h)
  have hb256 := b.toNat_lt
  dsimp only [swarMaskNat, onesNat, highsNat]
  rw [Nat.pow_succ, Nat.mul_comm (256 ^ m) 256,
    swar_sub_mod_step hb0 hb256 hV (onesNat_lt m),
    swar_not_step hb256 hV,
    nat_and_pow256_split _ _ _ _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb256)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide : 255 < 256)),
    nat_and_pow256_split _ _ _ _
      (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb256))
      (by decide : 128 < 256),
    byte_swar_nonzero hb0 hb256, Nat.zero_add]

private theorem swarMaskNat_step_zero {m V : Nat} (hV : V < 256 ^ m) :
    swarMaskNat (m + 1) (256 * V) % 256 = 128 := by
  dsimp only [swarMaskNat, onesNat, highsNat]
  let S := (256 * V + 256 ^ (m + 1) - (1 + 256 * onesNat m)) % 256 ^ (m + 1)
  have hsub_mod : S % 256 = 255 := by
    dsimp only [S]
    rw [Nat.mod_mod_of_dvd _ ⟨256 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩,
      Nat.pow_succ, Nat.mul_comm (256 ^ m) 256, swar_zero_mod_step (onesNat_lt m) hV]
  have hnot : (256 ^ (m + 1) - 1) - 256 * V = 255 + 256 * ((256 ^ m - 1) - V) := by
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ m) 256]
    have h := swar_not_step (by decide : 0 < 256) hV
    rw [Nat.zero_add] at h; exact h
  have hS : S = 255 + 256 * (S / 256) := by
    conv => lhs; rw [← Nat.div_add_mod S 256, hsub_mod, Nat.add_comm]
  change ((S &&& ((256 ^ (m + 1) - 1) - 256 * V)) &&& (128 + 256 * highsNat m)) % 256 = 128
  rw [hS, hnot, nat_and_pow256_split _ _ _ _ (by decide) (by decide),
    nat_and_pow256_split _ _ _ _ (by decide) (by decide),
    show ((255 &&& 255) &&& 128) = 128 by decide, Nat.add_mul_mod_self_left]

private theorem swarMaskNat_spec :
    ∀ (vs : List UInt8),
      let m := vs.length
      let mask := swarMaskNat m (packBytesLE vs)
      if memchrSpec vs 0 < m then
        let k := memchrSpec vs 0
        mask ≠ 0 ∧ mask.testBit (8 * k + 7) = true ∧ ∀ j < 8 * k + 7, mask.testBit j = false
      else mask = 0
  | [] => by simp [memchrSpec, swarMaskNat, onesNat, highsNat, packBytesLE]
  | b :: rest => by
    have hrest_lt := packBytesLE_lt rest
    by_cases hb0 : b = 0
    · subst hb0
      have hmc : memchrSpec ((0 : UInt8) :: rest) 0 = 0 := by simp [memchrSpec]
      dsimp only; rw [hmc]
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, packBytesLE,
        show (0 : UInt8).toNat = 0 from rfl, Nat.zero_add, Nat.mul_zero]
      have hmod := swarMaskNat_step_zero hrest_lt
      let M := swarMaskNat (rest.length + 1) (256 * packBytesLE rest)
      have hM : M = 128 + 256 * (M / 256) := by have := (Nat.div_add_mod M 256).symm; omega
      change M ≠ 0 ∧ M.testBit 7 = true ∧ ∀ j < 7, M.testBit j = false
      refine ⟨by omega, ?_, ?_⟩
      · rw [hM, testBit_add_mul_256 (M / 256) 128 7 (by decide)]; simp; decide
      · intro j hj
        rw [hM, testBit_add_mul_256 (M / 256) 128 j (by decide),
          ite_eq_left (by omega : j < 8), show (128 : Nat) = 2 ^ 7 from rfl,
          Nat.testBit_two_pow]; simp [show 7 ≠ j by omega]
    · have hmc : memchrSpec (b :: rest) 0 = memchrSpec rest 0 + 1 := by
        simp [memchrSpec, beq_false_of_ne hb0]
      have hstep := swarMaskNat_step_nonzero hb0 hrest_lt
      have ih := swarMaskNat_spec rest
      dsimp only at ih ⊢; simp only [List.length_cons, packBytesLE, hstep, hmc]
      by_cases hhit : memchrSpec rest 0 < rest.length
      · simp only [hhit, ↓reduceIte] at ih
        simp only [show memchrSpec rest 0 + 1 < rest.length + 1 by omega, ↓reduceIte]
        rcases ih with ⟨hne, hbit, hlow⟩
        let M' := swarMaskNat rest.length (packBytesLE rest)
        have h0M : 256 * M' = 0 + 256 * M' := (Nat.zero_add _).symm
        refine ⟨by omega, ?_, ?_⟩
        · rw [h0M, testBit_add_mul_256 M' 0 _ (by decide),
            ite_eq_right (by omega : ¬ (8 * (memchrSpec rest 0 + 1) + 7 < 8)),
            show 8 * (memchrSpec rest 0 + 1) + 7 - 8 = 8 * memchrSpec rest 0 + 7 by omega]
          exact hbit
        · intro j hj
          rw [h0M, testBit_add_mul_256 M' 0 j (by decide)]
          by_cases hj8 : j < 8
          · simp [hj8]
          · simp only [hj8, ↓reduceIte]; exact hlow (j - 8) (by omega)
      · simp only [hhit, ↓reduceIte] at ih
        simp [show ¬ (memchrSpec rest 0 + 1 < rest.length + 1) by omega, ih]

private theorem clzAuxRec_of_msb {y : BitVec 64} {m₀ : Nat} (_hm₀ : m₀ < 64)
    (ht : y.getLsbD m₀ = true) (hhi : ∀ i, m₀ < i → i < 64 → y.getLsbD i = false) :
    ∀ k, m₀ ≤ k → k < 64 → y.clzAuxRec k = BitVec.ofNat 64 (63 - m₀) := by
  intro k hmk hk64
  induction k with
  | zero =>
    have hm0 : m₀ = 0 := by omega
    rw [hm0] at ht ⊢; simp [BitVec.clzAuxRec_zero, ht]
  | succ k' ih =>
    rw [BitVec.clzAuxRec_succ]
    by_cases heq : m₀ = k' + 1
    · subst heq; simp [ht]
    · simp [hhi (k' + 1) (by omega) hk64, ih (by omega) (by omega)]

private theorem ctz64_of_lowest_bit {x : BitVec 64} {p : Nat} (hp : p < 64)
    (ht : x.getLsbD p = true) (hlo : ∀ j < p, x.getLsbD j = false) :
    x.reverse.clz = BitVec.ofNat 64 p := by
  rw [BitVec.clz_eq_clzAuxRec]
  have hrev_t : x.reverse.getLsbD (63 - p) = true := by
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD]
    simp [show 63 - p < 64 by omega, show 64 - 1 - (63 - p) = p by omega, ht]
  have hrev_hi : ∀ i, 63 - p < i → i < 64 → x.reverse.getLsbD i = false := fun i hgt hlt => by
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD]; simpa [hlt] using hlo (64 - 1 - i) (by omega)
  simpa [show 64 - 1 = 63 from rfl, show 63 - (63 - p) = p by omega] using
    clzAuxRec_of_msb (m₀ := 63 - p) (by omega) hrev_t hrev_hi 63 (by omega) (by decide)

private theorem packBytesLE_replicate8 (needle : UInt8) :
    packBytesLE (List.replicate 8 needle) = needle.toNat * swarOnes.toNat := by
  simp only [List.replicate, packBytesLE, show swarOnes.toNat = 72340172838076673 by decide]; omega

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
      · have hnz : b ^^^ needle ≠ 0 := fun hz =>
          h (UInt8.toNat.inj (Nat.eq_of_testBit_eq fun i => by
          have := congrArg (fun u : UInt8 => u.toNat.testBit i) hz
          simpa [UInt8.toNat_xor, Nat.testBit_xor] using this))
        simp [beq_false_of_ne h, beq_false_of_ne hnz]
    rw [hiff, memchrSpec_xor_zero rest needle]

private theorem swar_word_step {bs8 : List UInt8} (h8 : bs8.length = 8) (needle : UInt8) :
    let w := pack8LE bs8
    let bcast := BitVec.ofNat 64 needle.toNat * swarOnes
    let v := w ^^^ bcast
    let mask := ((v - swarOnes) &&& (~~~v)) &&& swarHighs
    if memchrSpec bs8 needle < 8 then
      mask ≠ 0#64 ∧ (mask.reverse.clz >>> 3).toNat = memchrSpec bs8 needle
    else mask = 0#64 := by
  dsimp only
  let vs := bs8.map (· ^^^ needle)
  have hvs_len : vs.length = 8 := by simp [vs, h8]
  have hbcast_nat : (BitVec.ofNat 64 needle.toNat * swarOnes).toNat =
      packBytesLE (List.replicate 8 needle) := by
    have hlt : needle.toNat * swarOnes.toNat < 2 ^ 64 := by
      rw [← packBytesLE_replicate8 needle]
      exact pow256_8_eq ▸ packBytesLE_lt (List.replicate 8 needle)
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_pow64_of_lt256 needle.toNat_lt),
      Nat.mod_eq_of_lt hlt, packBytesLE_replicate8]
  have hv_nat : (pack8LE bs8 ^^^ (BitVec.ofNat 64 needle.toNat * swarOnes)).toNat =
      packBytesLE vs := by
    rw [BitVec.toNat_xor, pack8LE_toNat h8, hbcast_nat, ← h8, packBytesLE_xor_replicate]
  let v := pack8LE bs8 ^^^ (BitVec.ofNat 64 needle.toNat * swarOnes)
  let mask := ((v - swarOnes) &&& (~~~v)) &&& swarHighs
  have hmask_nat : mask.toNat = swarMaskNat 8 (packBytesLE vs) := by
    dsimp only [mask, v, swarMaskNat]
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_not, hv_nat,
      pow256_8_eq, onesNat_8_eq, highsNat_8_eq]
    have h8lt : onesNat 8 < 2 ^ 64 := pow256_8_eq ▸ onesNat_lt 8
    rw [Nat.add_comm (2 ^ 64 - onesNat 8), ← Nat.add_sub_assoc (Nat.le_of_lt h8lt)]
  have hspec := swarMaskNat_spec vs
  dsimp only at hspec; rw [hvs_len, memchrSpec_xor_zero] at hspec
  by_cases hhit : memchrSpec bs8 needle < 8
  · simp only [hhit, ↓reduceIte] at hspec ⊢
    rcases hspec with ⟨hne, hbit, hlow⟩
    have hlt64 : 8 * memchrSpec bs8 needle + 7 < 64 := by omega
    have hctz : mask.reverse.clz = BitVec.ofNat 64 (8 * memchrSpec bs8 needle + 7) :=
      ctz64_of_lowest_bit hlt64 (by simp [BitVec.getLsbD, hmask_nat, hbit])
        (fun j hj => by simp [BitVec.getLsbD, hmask_nat, hlow j hj])
    refine ⟨fun h0 => hne (by change mask = 0#64 at h0; rw [← hmask_nat, h0]; rfl), ?_⟩
    rw [hctz, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hlt64 lt64_lt_pow64),
      Nat.shiftRight_eq_div_pow]; omega
  · simp only [hhit, ↓reduceIte] at hspec ⊢
    exact BitVec.eq_of_toNat_eq (by rw [hmask_nat, hspec]; rfl)

/-! ## 4. Carry-Save Adder & SWAR `popcnt64` Algebra (`popcnt_buf` & `popcnt_buf_hw`) -/

private theorem cpopNatRec_gen :
    ∀ {w : Nat} (x : BitVec w) (k acc : Nat), x.cpopNatRec k acc = acc + x.cpopNatRec k 0
  | _, _, 0, _ => by simp [BitVec.cpopNatRec]
  | _, x, k + 1, acc => by
    simp only [BitVec.cpopNatRec]
    rw [cpopNatRec_gen x k (acc + _), cpopNatRec_gen x k (0 + _)]; omega

private theorem cpopNatRec_le_gen :
    ∀ {w : Nat} (x : BitVec w) (k acc : Nat), x.cpopNatRec k acc ≤ acc + k
  | _, _, 0, _ => by simp [BitVec.cpopNatRec]
  | _, x, k + 1, acc => by
    simp only [BitVec.cpopNatRec]
    exact Nat.le_trans (cpopNatRec_le_gen x k (acc + (x.getLsbD k).toNat))
      (by have := (x.getLsbD k).toNat_le; omega)

private theorem cpop64_toNat_eq_rec (x : BitVec 64) : x.cpop.toNat = x.cpopNatRec 64 0 := by
  dsimp only [BitVec.cpop]
  have hle := Nat.zero_add 64 ▸ cpopNatRec_le_gen x 64 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle lt64_lt_pow64)]

private theorem cpop64_le (x : BitVec 64) : x.cpop.toNat ≤ 64 := by
  rw [cpop64_toNat_eq_rec]; have h := cpopNatRec_le_gen x 64 0; rw [Nat.zero_add] at h; exact h

private theorem cpopNatRec_eq_of_bits {w₁ w₂ : Nat} (x : BitVec w₁) (y : BitVec w₂) :
    ∀ k, (∀ i < k, x.getLsbD i = y.getLsbD i) → x.cpopNatRec k 0 = y.cpopNatRec k 0
  | 0, _ => rfl
  | k + 1, h => by
    simp only [BitVec.cpopNatRec]
    rw [cpopNatRec_gen x k _, cpopNatRec_gen y k _, h k (Nat.lt_succ_self k),
      cpopNatRec_eq_of_bits x y k (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private theorem csa4_bit_eq (b0 b1 b2 b3 : Bool) :
    b0.toNat + b1.toNat + b2.toNat + b3.toNat =
      (((b0 ^^ b1) ^^ b2) ^^ b3).toNat +
        2 * (((b0 && b1) || ((b0 ^^ b1) && b2)).toNat + (((b0 ^^ b1) ^^ b2) && b3).toNat) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem csa4_nat_step {A0 A1 A2 A3 S C1 C2 a0 a1 a2 a3 s c1 c2 : Nat}
    (ih : A0 + A1 + A2 + A3 = S + 2 * (C1 + C2))
    (hb : a0 + a1 + a2 + a3 = s + 2 * (c1 + c2)) :
    (0 + a0 + A0) + (0 + a1 + A1) + (0 + a2 + A2) + (0 + a3 + A3) =
      (0 + s + S) + 2 * ((0 + c1 + C1) + (0 + c2 + C2)) := by
  omega

private theorem csa4_cpop_eq (w0 w1 w2 w3 : BitVec 64) :
    let t := w0 ^^^ w1; let s1 := t ^^^ w2
    let c1 := (w0 &&& w1) ||| (t &&& w2); let ones := s1 ^^^ w3; let c2 := s1 &&& w3
    w0.cpop.toNat + w1.cpop.toNat + w2.cpop.toNat + w3.cpop.toNat =
      ones.cpop.toNat + 2 * (c1.cpop.toNat + c2.cpop.toNat) := by
  dsimp only; repeat rw [cpop64_toNat_eq_rec]
  suffices ∀ k, w0.cpopNatRec k 0 + w1.cpopNatRec k 0 + w2.cpopNatRec k 0 + w3.cpopNatRec k 0 =
      (((w0 ^^^ w1) ^^^ w2) ^^^ w3).cpopNatRec k 0 +
      2 * (((w0 &&& w1) ||| ((w0 ^^^ w1) &&& w2)).cpopNatRec k 0 +
           (((w0 ^^^ w1) ^^^ w2) &&& w3).cpopNatRec k 0) from this 64
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    simp only [BitVec.cpopNatRec]
    rw [cpopNatRec_gen w0 k _, cpopNatRec_gen w1 k _, cpopNatRec_gen w2 k _, cpopNatRec_gen w3 k _,
      cpopNatRec_gen (((w0 ^^^ w1) ^^^ w2) ^^^ w3) k _,
      cpopNatRec_gen ((w0 &&& w1) ||| ((w0 ^^^ w1) &&& w2)) k _,
      cpopNatRec_gen (((w0 ^^^ w1) ^^^ w2) &&& w3) k _]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    exact csa4_nat_step ih (csa4_bit_eq (w0.getLsbD k) (w1.getLsbD k) (w2.getLsbD k) (w3.getLsbD k))

private theorem popcntAux_eq_cpopNatRec (x : BitVec 64) :
    ∀ k ≤ 64, (FastInterp.popcntAux k (UInt64.ofBitVec x)).toNat = x.cpopNatRec k 0
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [FastInterp.popcntAux, BitVec.cpopNatRec]
    rw [cpopNatRec_gen x k _]
    have hlo : ((UInt64.ofBitVec x) &&& (1 : UInt64)).toNat = (x.getLsbD 0).toNat := by
      simp only [UInt64.toNat_and, UInt64.toNat_ofBitVec, show (1 : UInt64).toNat = 1 from rfl,
        Nat.and_one_is_mod, BitVec.getLsbD, Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one x.toNat <;> simp [*]
    have hrec_shr : ∀ m, (x >>> 1).cpopNatRec m 0 + (x.getLsbD 0).toNat =
        x.cpopNatRec (m + 1) 0 := by
      intro m; induction m with
      | zero => simp [BitVec.cpopNatRec]
      | succ m ih =>
        conv => rhs; rw [BitVec.cpopNatRec, cpopNatRec_gen x (m + 1) _]
        rw [← ih]; conv => lhs; rw [BitVec.cpopNatRec, cpopNatRec_gen (x >>> 1) m _]
        rw [BitVec.getLsbD_ushiftRight, Nat.add_comm 1 m]; omega
    have hshr : (UInt64.ofBitVec x) >>> (1 : UInt64) = UInt64.ofBitVec (x >>> 1) := rfl
    have hle : (FastInterp.popcntAux k (UInt64.ofBitVec (x >>> 1))).toNat ≤ k := by
      rw [popcntAux_eq_cpopNatRec (x >>> 1) k (by omega)]
      simpa using cpopNatRec_le_gen (x >>> 1) k 0
    have : (x.getLsbD 0).toNat ≤ 1 := by cases x.getLsbD 0 <;> decide
    rw [hshr, UInt64.toNat_add, hlo, Nat.mod_eq_of_lt (by omega),
        popcntAux_eq_cpopNatRec (x >>> 1) k (by omega)]
    have hr := hrec_shr k
    rw [BitVec.cpopNatRec, cpopNatRec_gen x k (0 + (x.getLsbD k).toNat)] at hr; omega

private theorem swarPopcnt64_val_eq_cpop (x : BitVec 64) :
    let x1 := x - ((x >>> 1) &&& swarM55)
    let x2 := (x1 &&& swarM33) + ((x1 >>> 2) &&& swarM33)
    let x3 := (x2 + (x2 >>> 4)) &&& swarM0F
    ((x3 * swarOnes) >>> 56) = x.cpop := by
  dsimp only
  have hfi := FastInterp.popcnt64_eq_popcntAux (n := 64) (by decide) (Nat.le_refl 64) x
  have henc : FastInterp.enc (.bits 64) x = UInt64.ofBitVec x :=
    UInt64.toNat.inj (by rw [FastInterp.enc_bits_toNat (Nat.le_refl 64), UInt64.toNat_ofBitVec])
  have hand_all : ∀ u : UInt64, u &&& FastInterp.mask64 64 = u := fun u => UInt64.toNat.inj (by
    rw [UInt64.toNat_and, show (FastInterp.mask64 64).toNat = 2 ^ 64 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt u.toNat_lt_size])
  rw [henc, hand_all] at hfi
  have htoNat := congrArg UInt64.toNat hfi
  rw [popcntAux_eq_cpopNatRec x 64 (Nat.le_refl 64), ← cpop64_toNat_eq_rec x] at htoNat
  exact BitVec.eq_of_toNat_eq htoNat

private theorem bytePopcnt_eq_rec (b : UInt8) : bytePopcnt b = b.toBitVec.cpopNatRec 8 0 := by
  dsimp only [bytePopcnt, BitVec.cpop]
  have := cpopNatRec_le_gen b.toBitVec 8 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toBitVec.cpopNatRec 8 0 < 2 ^ 8)]

private theorem cpopNatRec_add_mul256 (b : UInt8) (a : Nat) (hlt : b.toNat + 256 * a < 2 ^ 64) :
    ∀ k, 8 + k ≤ 64 →
      (BitVec.ofNat 64 (b.toNat + 256 * a)).cpopNatRec (8 + k) 0 =
        bytePopcnt b + (BitVec.ofNat 64 a).cpopNatRec k 0
  | 0, _ => by
    rw [bytePopcnt_eq_rec]; simp only [Nat.add_zero, BitVec.cpopNatRec]
    exact cpopNatRec_eq_of_bits _ _ 8 fun i hi => by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        UInt8.toNat_toBitVec, testBit_add_mul_256 a b.toNat i b.toNat_lt, hi, ↓reduceIte]
  | k + 1, hk => by
    rw [show 8 + (k + 1) = (8 + k) + 1 by omega]
    simp only [BitVec.cpopNatRec]
    rw [cpopNatRec_gen _ (8 + k) _, cpopNatRec_gen _ k _,
      cpopNatRec_add_mul256 b a hlt k (by omega)]
    have hbit : (BitVec.ofNat 64 (b.toNat + 256 * a)).getLsbD (8 + k) =
        (BitVec.ofNat 64 a).getLsbD k := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), testBit_add_mul_256 a b.toNat _ b.toNat_lt,
        show ¬ (8 + k < 8) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hbit]; omega

private theorem cpop_packBytesLE :
    ∀ (bs : List UInt8), bs.length ≤ 8 →
      (pack8LE bs).cpopNatRec (8 * bs.length) 0 = popcntBufSpec bs
  | [], _ => rfl
  | b :: rest, hlen => by
    simp only [List.length_cons] at hlen
    have hlt : b.toNat + 256 * packBytesLE rest < 2 ^ 64 := by
      have h := packBytesLE_lt (b :: rest)
      have hpow : 256 ^ (rest.length + 1) ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hlen
      simp only [packBytesLE, List.length_cons] at h
      exact Nat.lt_of_lt_of_le h (by simpa [show (256 : Nat) ^ 8 = 2 ^ 64 by decide] using hpow)
    simp only [pack8LE, packBytesLE, List.length_cons, popcntBufSpec]
    rw [show 8 * (rest.length + 1) = 8 + 8 * rest.length by omega,
      cpopNatRec_add_mul256 b (packBytesLE rest) hlt (8 * rest.length) (by omega)]
    have ih := cpop_packBytesLE rest (by omega)
    dsimp only [pack8LE] at ih; rw [ih]

private theorem cpop_pack8LE_eq_spec {bs8 : List UInt8} (h8 : bs8.length = 8) :
    (pack8LE bs8).cpop.toNat = popcntBufSpec bs8 := by
  rw [cpop64_toNat_eq_rec]
  have h := cpop_packBytesLE bs8 (by omega); rwa [h8] at h

private theorem cpop_zext_byte (b : UInt8) :
    ((BitVec.ofNat 8 b.toNat).setWidth 64).cpop.toNat = bytePopcnt b := by
  have heq : (BitVec.ofNat 8 b.toNat).setWidth 64 = BitVec.ofNat 64 (b.toNat + 256 * 0) :=
    BitVec.eq_of_toNat_eq (by
      have := b.toNat_lt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)])
  rw [heq, cpop64_toNat_eq_rec, show (64 : Nat) = 8 + 56 by decide,
    cpopNatRec_add_mul256 b 0 (by have := b.toNat_lt; omega) 56 (by decide)]
  have hz : ∀ k, (0#64 : BitVec 64).cpopNatRec k 0 = 0 := fun k => by
    induction k with | zero => rfl | succ k ih => simp [BitVec.cpopNatRec, ih]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, hz 56, Nat.add_zero]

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
    have hb_lt : b.toNat < 0x80 := by
      have := b.toNat_lt
      by_cases hlt : b.toNat < 128
      · exact hlt
      · have ht7 := congrArg (fun n => n.testBit 7) hlo
        rw [Nat.testBit_and, Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 7 = 128 by decide,
          show b.toNat / 128 = 1 by omega] at ht7; simp at ht7; exact absurd ht7 (by decide)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hb_lt
    · exact ascii_of_highsNat_zero m rest (by simp at hlen; omega) (by omega) x hm

private theorem bv64_toNat_ofNat {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem zext8_toNat (b : UInt8) :
    ((BitVec.ofNat 8 b.toNat).setWidth 64).toNat = b.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt,
    Nat.mod_eq_of_lt (lt_pow64_of_lt256 b.toNat_lt)]

private theorem bv64_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, bv64_toNat_ofNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h),
      bv64_toNat_ofNat (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h), Nat.mod_eq_of_lt h,
      bv64_toNat_ofNat h])

private theorem bool_or_and_false {a b c : Bool} (h : ((a || b) && c) = false) :
    (a && c) = false ∧ (b && c) = false := by
  cases a <;> cases b <;> cases c <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

private theorem pack8LE_ascii_of_and_swarHighs {bs8 : List UInt8} (h8 : bs8.length = 8)
    (hz : pack8LE bs8 &&& swarHighs = 0#64) : ∀ b ∈ bs8, b.toNat < 0x80 := by
  have hnat : (pack8LE bs8 &&& swarHighs).toNat = 0 := by rw [hz]; rfl
  rw [BitVec.toNat_and, pack8LE_toNat h8, highsNat_8_eq] at hnat
  exact ascii_of_highsNat_zero 8 bs8 h8 hnat

private theorem or_and_swarHighs_zero {w0 w1 : BitVec 64}
    (hz : (w0 ||| w1) &&& swarHighs = 0#64) :
    w0 &&& swarHighs = 0#64 ∧ w1 &&& swarHighs = 0#64 := by
  have hb : ∀ i < 64, (w0.getLsbD i && swarHighs.getLsbD i) = false ∧
      (w1.getLsbD i && swarHighs.getLsbD i) = false := fun i _ => by
    have hzi := congrArg (·.getLsbD i) hz
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hzi
    exact bool_or_and_false hzi
  exact ⟨BitVec.eq_of_getLsbD_eq fun i hi => by simp [BitVec.getLsbD_and, (hb i hi).1],
         BitVec.eq_of_getLsbD_eq fun i hi => by simp [BitVec.getLsbD_and, (hb i hi).2]⟩

/-! ## 6. Well-Formedness & `Func.wp` Correctness Proofs -/

private theorem memchrSwar_wf   : Fn.Wf memchrSwarFn   := by t_wf_reify
private theorem popcntBuf_wf    : Fn.Wf popcntBufFn    := by t_wf_reify
private theorem popcntBufHw_wf  : Fn.Wf popcntBufHwFn  := by t_wf_reify
private theorem utf8Validate_wf : Fn.Wf utf8ValidateFn := by t_wf_reify

private theorem bv64_add_nat {x c : BitVec 64} {k : Nat}
    (h : x.toNat + k < 2 ^ 64) (hc : c.toNat = k := by rfl) :
    (x + c).toNat = x.toNat + k := by
  rw [BitVec.toNat_add, hc, Nat.mod_eq_of_lt h]

private theorem bv64_add_of_le {idx : BitVec 64} (k : Nat) {c : BitVec 64} {bsLen : Nat}
    (hle : idx.toNat + k ≤ bsLen) (hbs : bsLen < 2 ^ 64) (hc : c.toNat = k := by rfl) :
    (idx + c).toNat = idx.toNat + k :=
  bv64_add_nat (Nat.lt_of_le_of_lt hle hbs) hc

private theorem ptr_add_idx_k (buf idx c : BitVec 64) {k : Nat}
    (h : idx.toNat + k < 2 ^ 64) (hc : c.toNat = k := by rfl) :
    buf + idx + c = buf + BitVec.ofNat 64 (idx.toNat + k) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem uge_sub_iff {len idx : BitVec 64} {k : Nat}
    (hle : idx.toNat ≤ len.toNat) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k).ule (len - idx) = decide (idx.toNat + k ≤ len.toNat) := by
  have hsub : (len - idx).toNat = len.toNat - idx.toNat :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle)
  simp only [BitVec.ule, hsub, bv64_toNat_ofNat hk]
  by_cases h : idx.toNat + k ≤ len.toNat <;>
    simp [h, show k ≤ len.toNat - idx.toNat ↔ idx.toNat + k ≤ len.toNat by omega]

private theorem le_of_ule_sub {len idx : BitVec 64} {n : Nat} (k : Nat)
    (hle : idx.toNat ≤ n) (hlen : len.toNat = n) (hk : k < 256 := by decide)
    {c : BitVec 64} (hc : c = BitVec.ofNat 64 k := by rfl)
    (hcan : c.ule (len - idx) = true) :
    idx.toNat + k ≤ n := by
  have hcond := uge_sub_iff (len := len) (idx := idx) (k := k) (hlen ▸ hle) (lt_pow64_of_lt256 hk)
  rw [hlen, ← hc] at hcond; exact of_decide_eq_true (hcond ▸ hcan)

private theorem lt_of_not_ule_sub {len idx : BitVec 64} {n : Nat} (k : Nat)
    (hle : idx.toNat ≤ n) (hlen : len.toNat = n) (hk : k < 256 := by decide)
    {c : BitVec 64} (hc : c = BitVec.ofNat 64 k := by rfl)
    (hncan : c.ule (len - idx) = false) :
    n < idx.toNat + k := by
  have hcond := uge_sub_iff (len := len) (idx := idx) (k := k) (hlen ▸ hle) (lt_pow64_of_lt256 hk)
  rw [hlen, ← hc] at hcond
  exact Nat.lt_of_not_le (decide_eq_false_iff_not.mp (hcond ▸ hncan))

private theorem ult_lt_of_true {j len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n) (h : j.ult len = true) : j.toNat < n := by
  simp only [BitVec.ult, hlen] at h; exact of_decide_eq_true h

private theorem eq_of_not_ult {j len : BitVec 64} {n : Nat}
    (hle : j.toNat ≤ n) (hlen : len.toNat = n) (h : j.ult len = false) : j.toNat = n := by
  simp only [BitVec.ult, hlen] at h
  exact Nat.le_antisymm hle (Nat.le_of_not_lt (decide_eq_false_iff_not.mp h))

private theorem list_drop_split {α : Type} (bs : List α) (off k : Nat)
    (_hk : off + k ≤ bs.length) :
    bs.drop off = (bs.drop off).take k ++ bs.drop (off + k) := by
  conv => lhs; rw [← List.take_append_drop k (bs.drop off)]
  rw [List.drop_drop]

private theorem take_add_slice {bs : List UInt8} {off k : Nat} :
    bs.take (off + k) = bs.take off ++ (bs.drop off).take k := by
  rw [← List.take_add]

private theorem load64_at_idx {buf idx : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hoff : idx.toNat + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes buf bs ⋆ R) m) :
    loadVal m i64 (buf + idx) = some (pack8LE ((bs.drop idx.toNat).take 8)) := by
  rw [show buf + idx = buf + BitVec.ofNat 64 idx.toNat by simp]
  exact load64_bytes_at hoff hlen hm

private theorem load64_at_add {buf idx c : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Nat} (hoff : idx.toNat + k + 8 ≤ bs.length) (hlen : bs.length < 2 ^ 64)
    (hm : (bytes buf bs ⋆ R) m) (hc : c.toNat = k := by rfl) :
    loadVal m i64 (buf + idx + c) = some (pack8LE ((bs.drop (idx.toNat + k)).take 8)) :=
  ptr_add_idx_k buf idx c (k := k)
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 8) hoff) hlen) hc ▸
    load64_bytes_at hoff (Nat.le_of_lt hlen) hm

private theorem load8_at_idx {buf idx : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hlt : idx.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes buf bs ⋆ R) m) :
    loadVal m i8 (buf + idx) = some (BitVec.ofNat 8 bs[idx.toNat].toNat) := by
  rw [show buf + idx = buf + BitVec.ofNat 64 idx.toNat by simp]
  exact load_bytes_at hlt hlen hm

private theorem load8_at_add {buf idx c : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Nat} (hlt : idx.toNat + k < bs.length) (hlen : bs.length < 2 ^ 64)
    (hm : (bytes buf bs ⋆ R) m) (hc : c.toNat = k := by rfl) :
    loadVal m i8 (buf + idx + c) = some (BitVec.ofNat 8 bs[idx.toNat + k].toNat) :=
  ptr_add_idx_k buf idx c (k := k) (Nat.lt_trans hlt hlen) hc ▸
    load_bytes_at hlt (Nat.le_of_lt hlen) hm

private theorem popcnt_acc_step1 {bs : List UInt8} {j : BitVec 64}
    (hj : j.toNat < bs.length) (hmax : 8 * bs.length < 2 ^ 64) :
    BitVec.ofNat 64 (popcntBufSpec (bs.take j.toNat)) +
      ((BitVec.ofNat 8 bs[j.toNat].toNat).setWidth 64).cpop =
    BitVec.ofNat 64 (popcntBufSpec (bs.take (j.toNat + 1))) := by
  have hcb : ((BitVec.ofNat 8 bs[j.toNat].toNat).setWidth 64).cpop =
      BitVec.ofNat 64 (bytePopcnt bs[j.toNat]) :=
    BitVec.eq_of_toNat_eq (by
      rw [cpop_zext_byte, bv64_toNat_ofNat
        (lt_pow64_of_lt256 (Nat.lt_of_le_of_lt (bytePopcnt_le _) (by decide)))])
  have hbnd := popcntBufSpec_le (bs.take (j.toNat + 1))
  rw [List.length_take_of_le hj] at hbnd
  rw [List.take_succ_eq_append_getElem hj, popcntBufSpec_append, popcntBufSpec, popcntBufSpec,
    Nat.add_zero] at hbnd ⊢
  rw [hcb, bv64_add_ofNat (Nat.lt_of_le_of_lt hbnd (by omega))]

private theorem popcnt_acc_step8 {bs : List UInt8} {i : BitVec 64}
    (hoff : i.toNat + 8 ≤ bs.length) (hmax : 8 * bs.length < 2 ^ 64) :
    BitVec.ofNat 64 (popcntBufSpec (bs.take i.toNat)) +
      (pack8LE ((bs.drop i.toNat).take 8)).cpop =
    BitVec.ofNat 64 (popcntBufSpec (bs.take (i.toNat + 8))) := by
  have hsl : ((bs.drop i.toNat).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hcw : (pack8LE ((bs.drop i.toNat).take 8)).cpop =
      BitVec.ofNat 64 (popcntBufSpec ((bs.drop i.toNat).take 8)) :=
    BitVec.eq_of_toNat_eq (by
      rw [cpop_pack8LE_eq_spec hsl,
        bv64_toNat_ofNat (lt_pow64_of_lt256
          (Nat.lt_of_le_of_lt (popcntBufSpec_le _) (by rw [hsl]; decide)))])
  have hbnd := popcntBufSpec_le (bs.take (i.toNat + 8))
  rw [List.length_take_of_le hoff] at hbnd
  rw [take_add_slice, popcntBufSpec_append] at hbnd ⊢
  rw [hcw, bv64_add_ofNat (Nat.lt_of_le_of_lt hbnd (by omega))]

private theorem popcnt_spec32 {bs : List UInt8} {off : Nat} (hoff : off + 32 ≤ bs.length) :
    popcntBufSpec (bs.take (off + 32)) =
      popcntBufSpec (bs.take off) +
        ((pack8LE ((bs.drop off).take 8)).cpop.toNat +
         (pack8LE ((bs.drop (off + 8)).take 8)).cpop.toNat +
         (pack8LE ((bs.drop (off + 16)).take 8)).cpop.toNat +
         (pack8LE ((bs.drop (off + 24)).take 8)).cpop.toNat) := by
  have hl : ∀ d, d + 8 ≤ 32 → ((bs.drop (off + d)).take 8).length = 8 := fun d hd =>
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have htake : bs.take (off + 32) =
      bs.take off ++ (bs.drop off).take 8 ++ (bs.drop (off + 8)).take 8 ++
      (bs.drop (off + 16)).take 8 ++ (bs.drop (off + 24)).take 8 := by
    rw [show off + 32 = (((off + 8) + 8) + 8) + 8 by omega,
      ← List.take_add, ← List.take_add, ← List.take_add, ← List.take_add,
      show off + 8 + 8 = off + 16 by omega, show off + 16 + 8 = off + 24 by omega]
  rw [htake]; repeat rw [popcntBufSpec_append]
  have h0 : ((bs.drop off).take 8).length = 8 := by simpa using hl 0 (by decide)
  rw [← cpop_pack8LE_eq_spec h0,
    ← cpop_pack8LE_eq_spec (hl 8 (by decide)), ← cpop_pack8LE_eq_spec (hl 16 (by decide)),
    ← cpop_pack8LE_eq_spec (hl 24 (by decide))]
  omega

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
      bv64_toNat_ofNat (lt_pow64_of_lt256 (Nat.mod_lt _ (by decide)))]
  have hlen64 : bs.length < 2 ^ 64 := Nat.lt_trans hlen_lt (by decide)
  dsimp only [Func.wp, memchrSwar]
  refine wp_loop_break_group
    (fun (idxTail, ()) m' => m' = m ∧ idxTail.toNat ≤ bs.length ∧ bs.length < idxTail.toNat + 8 ∧
      (∀ b ∈ bs.take idxTail.toNat, b ≠ n8))
    (fun r (idx, ()) m' => m' = m ∧ idx.toNat ≤ bs.length ∧ r = bs.length - idx.toNat ∧
      (∀ b ∈ bs.take idx.toNat, b ≠ n8))
    ?_ ?_ ?_
  · intro _ ⟨idxTail, ⟨⟩⟩ m1 ⟨hm1, hidx_le, _, hmiss0⟩
    subst m1; dsimp only [Blocks.get_here]
    refine wp_loop_group
      (fun r (i, ()) m' => m' = m ∧ i.toNat ≤ bs.length ∧ r = bs.length - i.toNat ∧
        (∀ b ∈ bs.take i.toNat, b ≠ n8))
      ?_ (fun J hJ => hJ (bs.length - idxTail.toNat) (idxTail, ()) m ⟨rfl, hidx_le, rfl, hmiss0⟩)
    intro J r ⟨i, ⟨⟩⟩ m' hJ ⟨hm', hi_le, _, hmiss⟩
    subst m'; dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hi_lt := ult_lt_of_true hlen_eq hmore
      refine ⟨_, load8_at_idx hi_lt (Nat.le_of_lt hlen64) hm, fun heq => ?_, fun hne => ?_⟩
      · rw [hn8_bv] at heq
        have hb_eq : bs[i.toNat] = n8 := UInt8.toNat.inj (by
          have h1 := congrArg BitVec.toNat heq
          rw [zext8_toNat, bv64_toNat_ofNat (lt_pow64_of_lt256 n8.toNat_lt)] at h1; exact h1)
        have hmc : memchrSpec bs n8 = i.toNat := by
          conv => lhs; rw [← List.take_append_drop i.toNat bs]
          rw [memchrSpec_append_miss _ hmiss, List.length_take_of_le (Nat.le_of_lt hi_lt),
            List.drop_eq_getElem_cons hi_lt, hb_eq]; simp [memchrSpec]
        rwa [show i = BitVec.ofNat 64 (memchrSpec bs n8) from
          BitVec.eq_of_toNat_eq (by rw [hmc, bv64_toNat_ofNat (Nat.lt_trans hi_lt hlen64)])]
      · rw [hn8_bv] at hne
        have hb_ne : bs[i.toNat] ≠ n8 := fun he => hne (BitVec.eq_of_toNat_eq (by
          rw [zext8_toNat, he, bv64_toNat_ofNat (lt_pow64_of_lt256 n8.toNat_lt)]))
        have hi1 := bv64_add_of_le 1 (c := 1) hi_lt hlen64
        refine hJ (bs.length - (i.toNat + 1)) (i + 1, ()) m (by omega)
          ⟨rfl, hi1 ▸ hi_lt, hi1 ▸ rfl, ?_⟩
        rw [hi1, List.take_succ_eq_append_getElem hi_lt]
        intro x hx; rcases List.mem_append.mp hx with hpre | hlast
        · exact hmiss x hpre
        · rcases List.mem_singleton.mp hlast with rfl; exact hb_ne
    · have hi_eq := eq_of_not_ult hi_le hlen_eq hdone
      have hmc : memchrSpec bs n8 = bs.length :=
        (memchrSpec_eq_length_iff bs n8).mpr (by rw [hi_eq, List.take_length] at hmiss; exact hmiss)
      rwa [show len = BitVec.ofNat 64 (memchrSpec bs n8) from
        BitVec.eq_of_toNat_eq (by rw [hmc, hlen_eq, bv64_toNat_ofNat hlen64])]
  · intro B L r ⟨idx, ⟨⟩⟩ m' hB hL ⟨hm', hidx_le, _, hmiss⟩
    subst m'; dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hcan => ?_, fun hncan =>
      hB (idx, ()) m
        ⟨rfl, hidx_le, lt_of_not_ule_sub 8 hidx_le hlen_eq (by decide) rfl hncan, hmiss⟩⟩
    have hoff8 := le_of_ule_sub 8 hidx_le hlen_eq (by decide) rfl hcan
    let sl := (bs.drop idx.toNat).take 8
    have hsl_len : sl.length = 8 := List.length_take_of_le (by rw [List.length_drop]; omega)
    refine ⟨pack8LE sl, load64_at_idx hoff8 (Nat.le_of_lt hlen64) hm,
      fun hhit_b => ?_, fun hmiss_b => ?_⟩
    · rw [hn8_bv] at hhit_b ⊢
      have hsw := swar_word_step hsl_len n8; dsimp only at hsw
      by_cases hlt8 : memchrSpec sl n8 < 8
      · simp only [hlt8, ↓reduceIte] at hsw
        have hmc : memchrSpec bs n8 = idx.toNat + memchrSpec sl n8 := by
          conv => lhs; rw [← List.take_append_drop idx.toNat bs,
            list_drop_split bs idx.toNat 8 hoff8]
          rw [memchrSpec_append_miss _ hmiss, List.length_take_of_le hidx_le,
            memchrSpec_append_hit _ (by rw [hsl_len]; exact hlt8)]
        have hans : idx + ((((((pack8LE sl ^^^ (BitVec.ofNat 64 n8.toNat * swarOnes)) -
            swarOnes) &&& ~~~(pack8LE sl ^^^ (BitVec.ofNat 64 n8.toNat * swarOnes))) &&&
            swarHighs).reverse.clz) >>> 3) = BitVec.ofNat 64 (memchrSpec bs n8) :=
          BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_add, hsw.2, Nat.mod_eq_of_lt (by omega), hmc,
              bv64_toNat_ofNat (by omega)])
        rwa [hans]
      · simp only [hlt8, ↓reduceIte] at hsw; exact False.elim (hhit_b hsw)
    · rw [hn8_bv] at hmiss_b
      have hsw := swar_word_step hsl_len n8; dsimp only at hsw
      have hge8 : ¬ (memchrSpec sl n8 < 8) := fun hlt8 => by
        simp only [hlt8, ↓reduceIte] at hsw; exact hsw.1 hmiss_b
      have hsl_miss : ∀ b ∈ sl, b ≠ n8 :=
        (memchrSpec_eq_length_iff sl n8).mp
          (Nat.le_antisymm (memchrSpec_le_length sl n8) (hsl_len ▸ Nat.le_of_not_lt hge8))
      have hidx1 := bv64_add_of_le 8 (c := 8) hoff8 hlen64
      refine hL (bs.length - (idx.toNat + 8)) (idx + 8, ()) m (by omega)
        ⟨rfl, hidx1 ▸ hoff8, hidx1 ▸ rfl, ?_⟩
      rw [hidx1, take_add_slice]
      intro x hx; rcases List.mem_append.mp hx with h1 | h2
      · exact hmiss x h1
      · exact hsl_miss x h2
  · intro _ L _ hL
    exact hL bs.length (0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.sub_zero _, by simp⟩

private abbrev PopcntKont :=
  Val i64 → (Val i64 → Expr Val Cont [i64]) → Expr Val Cont [i64]

private def hwPopFn : PopcntKont := fun x k =>
  tqbe {
    %c:l = popcnt %x
    ⟨k c⟩
  }

private def popcntTailsExpr (buf len idx1 acc1 : Val i64) (popFn : PopcntKont) :
    Expr Val Cont [i64] :=
  tqbe {
    %idx2:l, %acc2:l <- loop @w_lp(%i:l = %idx1, %a:l = %acc1) {
      %rem8:l = sub %len, %i
      %can8:b = cugel %rem8, 8
      jnz %can8, {
        %pw:l = add %buf, %i
        %w:l  = load %pw
        %cw:l <- popFn(%w)
        %aN:l = add %a, %cw
        %iN:l = add %i, 8
        continue @w_lp(%iN, %aN)
      }, {
        break(%i, %a)
      }
    }
    loop @b_lp(%j:l = %idx2, %s:l = %acc2) {
      %more:b = cultl %j, %len
      jnz %more, {
        %pb:l  = add %buf, %j
        %b8:i8 = load %pb
        %b64:l = zext %b8
        %cb:l  <- popFn(%b64)
        %sN:l  = add %s, %cb
        %jN:l  = add %j, 1
        continue @b_lp(%jN, %sN)
      }, {
        ret %s
      }
    }
  }

private theorem popcnt_tails_wp {Γ : Env} {buf len : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (bytes buf bs ⋆ R) m) (hlen_eq : len.toNat = bs.length) (hmax : 8 * bs.length < 2 ^ 64)
    (hQ : Q (BitVec.ofNat 64 (popcntBufSpec bs), ()) m)
    (popFn : PopcntKont)
    (hpop : ∀ (x : BitVec 64) (k : Val i64 → Expr Val Cont [i64]) (P : Post [i64]) (m' : Mem 64),
      wp Γ P X (k x.cpop) m' → wp Γ P X (popFn x k) m')
    {Brk : BitVec 64 × BitVec 64 × Unit → Mem 64 → Prop}
    (hBrk : Brk = fun (idx, acc, ()) m' => m' = m ∧ idx.toNat ≤ bs.length ∧
      acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat))) :
    ∀ (_ : Cont [i64, i64]) (xs : Tup Val [i64, i64]) (m' : Mem 64), Brk xs m' →
      wp Γ Q X ((Blocks.cons (ts := [i64, i64]) (fun p =>
        popcntTailsExpr buf len p.1 p.2.1 popFn) Blocks.nil).get Member.here xs) m' := by
  have hlen64 : bs.length < 2 ^ 64 := by omega
  subst hBrk
  intro _ ⟨idx1, acc1, ⟨⟩⟩ m1 ⟨hm1, hidx1_le, hacc1⟩
  subst m1; dsimp only [Blocks.get_here, popcntTailsExpr]
  refine wp_loop_break_group
    (fun (idx, acc, ()) m' => m' = m ∧ idx.toNat ≤ bs.length ∧
      acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat)))
    (fun r (idx, acc, ()) m' => m' = m ∧ idx.toNat ≤ bs.length ∧
      r = bs.length - idx.toNat ∧ acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat)))
    ?_ ?_
    (fun _ L _ hL => hL (bs.length - idx1.toNat) (idx1, acc1, ()) _ ⟨rfl, hidx1_le, rfl, hacc1⟩)
  · intro _ ⟨idx2, acc2, ⟨⟩⟩ m2 ⟨hm2, hidx2_le, hacc2⟩
    subst m2; dsimp only [Blocks.get_here]
    refine wp_loop_group
      (fun r (idx, acc, ()) m' => m' = m ∧ idx.toNat ≤ bs.length ∧
        r = bs.length - idx.toNat ∧ acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat)))
      ?_ (fun J hJ => hJ (bs.length - idx2.toNat) (idx2, acc2, ()) _ ⟨rfl, hidx2_le, rfl, hacc2⟩)
    intro J r ⟨j, s, ⟨⟩⟩ m' hJ ⟨hm', hj_le, _, hs_eq⟩
    subst m'; dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hj_lt := ult_lt_of_true hlen_eq hmore
      refine ⟨_, load8_at_idx hj_lt (Nat.le_of_lt hlen64) hm, ?_⟩
      refine hpop _ _ _ _ ?_; wp_unfold
      have hj1 := bv64_add_of_le 1 (c := 1) hj_lt hlen64
      refine hJ (bs.length - (j.toNat + 1)) (j + 1, _, ()) _ (by omega)
        ⟨rfl, hj1 ▸ hj_lt, hj1 ▸ rfl, ?_⟩
      rw [hs_eq, hj1]; exact popcnt_acc_step1 hj_lt hmax
    · have hj_eq := eq_of_not_ult hj_le hlen_eq hdone
      rw [hs_eq, hj_eq, List.take_length]; exact hQ
  · intro B L r ⟨i, a, ⟨⟩⟩ m' hB hL ⟨hm', hi_le, _, ha_eq⟩
    subst m'; dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hcan => ?_, fun _ => hB (i, a, ()) _ ⟨rfl, hi_le, ha_eq⟩⟩
    have hoff8 := le_of_ule_sub 8 hi_le hlen_eq (by decide) rfl hcan
    refine ⟨_, load64_at_idx hoff8 (Nat.le_of_lt hlen64) hm, ?_⟩
    refine hpop _ _ _ _ ?_; wp_unfold
    have hi8 := bv64_add_of_le 8 (c := 8) hoff8 hlen64
    refine hL (bs.length - (i.toNat + 8)) (i + 8, _, ()) _ (by omega)
      ⟨rfl, hi8 ▸ hoff8, hi8 ▸ rfl, ?_⟩
    rw [ha_eq, hi8]; exact popcnt_acc_step8 hoff8 hmax

private theorem swarPopcnt64K_wp (Γ : Env) (X : XPost)
    (x : BitVec 64) (k : Val i64 → Expr Val Cont [i64]) (P : Post [i64]) (m : Mem 64)
    (h : wp Γ P X (k x.cpop) m) :
    wp Γ P X (swarPopcnt64K x k) m := by
  dsimp only [swarPopcnt64K]; wp_unfold; rw [swarPopcnt64_val_eq_cpop]; exact h

private theorem popcnt_u4_csa_eq {bs : List UInt8} {off : Nat}
    (hoff32 : off + 32 ≤ bs.length) (hmax : 8 * bs.length < 2 ^ 64) :
    let w0 := pack8LE ((bs.drop off).take 8)
    let w1 := pack8LE ((bs.drop (off + 8)).take 8)
    let w2 := pack8LE ((bs.drop (off + 16)).take 8)
    let w3 := pack8LE ((bs.drop (off + 24)).take 8)
    let ones := ((w0 ^^^ w1) ^^^ w2) ^^^ w3
    let c1 := (w0 &&& w1) ||| ((w0 ^^^ w1) &&& w2)
    let c2 := ((w0 ^^^ w1) ^^^ w2) &&& w3
    BitVec.ofNat 64 (popcntBufSpec (bs.take off)) + (ones.cpop + ((c1.cpop + c2.cpop) <<< 1)) =
      BitVec.ofNat 64 (popcntBufSpec (bs.take (off + 32))) := by
  dsimp only
  let w0 := pack8LE ((bs.drop off).take 8)
  let w1 := pack8LE ((bs.drop (off + 8)).take 8)
  let w2 := pack8LE ((bs.drop (off + 16)).take 8)
  let w3 := pack8LE ((bs.drop (off + 24)).take 8)
  let ones := ((w0 ^^^ w1) ^^^ w2) ^^^ w3
  let c1 := (w0 &&& w1) ||| ((w0 ^^^ w1) &&& w2)
  let c2 := ((w0 ^^^ w1) ^^^ w2) &&& w3
  have hcsa := csa4_cpop_eq w0 w1 w2 w3; dsimp only at hcsa
  have hspec32 := popcnt_spec32 hoff32
  have hbnd := popcntBufSpec_le (bs.take (off + 32))
  rw [List.length_take_of_le hoff32] at hbnd
  have hc1 := cpop64_le c1; have hc2 := cpop64_le c2; have hones := cpop64_le ones
  have h12 : c1.cpop.toNat + c2.cpop.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega : c1.cpop.toNat + c2.cpop.toNat ≤ 128) (by decide)
  have h24 : (c1.cpop.toNat + c2.cpop.toNat) * 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega : (c1.cpop.toNat + c2.cpop.toNat) * 2 ≤ 256) (by decide)
  have h123 : ones.cpop.toNat + (c1.cpop.toNat + c2.cpop.toNat) * 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (by omega : ones.cpop.toNat + (c1.cpop.toNat + c2.cpop.toNat) * 2 ≤ 320) (by decide)
  have hboff : popcntBufSpec (bs.take off) ≤ 8 * off := by
    have h := popcntBufSpec_le (bs.take off)
    rw [List.length_take_of_le (by omega)] at h; exact h
  have hb_lt : popcntBufSpec (bs.take off) < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 1 = 2 by decide,
    Nat.mod_eq_of_lt h12, Nat.mod_eq_of_lt h24, Nat.mod_eq_of_lt h123,
    bv64_toNat_ofNat hb_lt, Nat.mul_comm _ 2, ← hcsa, ← hspec32,
    Nat.mod_eq_of_lt (by omega : popcntBufSpec (bs.take (off + 32)) < 2 ^ 64),
    bv64_toNat_ofNat (by omega)]

private theorem popcnt_u4_hw_eq {bs : List UInt8} {off : Nat}
    (hoff32 : off + 32 ≤ bs.length) (hmax : 8 * bs.length < 2 ^ 64) :
    let w0 := pack8LE ((bs.drop off).take 8)
    let w1 := pack8LE ((bs.drop (off + 8)).take 8)
    let w2 := pack8LE ((bs.drop (off + 16)).take 8)
    let w3 := pack8LE ((bs.drop (off + 24)).take 8)
    BitVec.ofNat 64 (popcntBufSpec (bs.take off)) + ((w0.cpop + w1.cpop) + (w2.cpop + w3.cpop)) =
      BitVec.ofNat 64 (popcntBufSpec (bs.take (off + 32))) := by
  dsimp only
  let w0 := pack8LE ((bs.drop off).take 8)
  let w1 := pack8LE ((bs.drop (off + 8)).take 8)
  let w2 := pack8LE ((bs.drop (off + 16)).take 8)
  let w3 := pack8LE ((bs.drop (off + 24)).take 8)
  have hspec32 := popcnt_spec32 hoff32
  have hbnd := popcntBufSpec_le (bs.take (off + 32))
  rw [List.length_take_of_le hoff32] at hbnd
  have hw0 := cpop64_le w0; have hw1 := cpop64_le w1
  have hw2 := cpop64_le w2; have hw3 := cpop64_le w3
  have h01 : w0.cpop.toNat + w1.cpop.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega : w0.cpop.toNat + w1.cpop.toNat ≤ 128) (by decide)
  have h23 : w2.cpop.toNat + w3.cpop.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega : w2.cpop.toNat + w3.cpop.toNat ≤ 128) (by decide)
  have h0123 : (w0.cpop.toNat + w1.cpop.toNat) + (w2.cpop.toNat + w3.cpop.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (by omega : (w0.cpop.toNat + w1.cpop.toNat) + (w2.cpop.toNat + w3.cpop.toNat) ≤ 256)
      (by decide)
  have hboff : popcntBufSpec (bs.take off) ≤ 8 * off := by
    have h := popcntBufSpec_le (bs.take off)
    rw [List.length_take_of_le (by omega)] at h; exact h
  have hb_lt : popcntBufSpec (bs.take off) < 2 ^ 64 := by omega
  have htot : popcntBufSpec (bs.take off) +
      ((w0.cpop.toNat + w1.cpop.toNat) + (w2.cpop.toNat + w3.cpop.toNat)) < 2 ^ 64 := by omega
  have hspec32_lt : popcntBufSpec (bs.take (off + 32)) < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    Nat.mod_eq_of_lt h01, Nat.mod_eq_of_lt h23, Nat.mod_eq_of_lt h0123,
    bv64_toNat_ofNat hb_lt, Nat.mod_eq_of_lt htot, bv64_toNat_ofNat hspec32_lt, hspec32,
    Nat.add_assoc (w0.cpop.toNat + w1.cpop.toNat)]

/-- **Kernel 2A (`popcnt_buf`, dual-arch CSA+SWAR) `Func.wp` Soundness (`<= std3`)**. -/
theorem popcntBuf_wp (Γ : Env) :
    ∀ xs m Q X, popcntBufContract xs m Q X → Func.wp Γ popcntBuf xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen_eq, hlen_lt, hQ⟩
  have hmax : 8 * bs.length < 2 ^ 64 := by omega
  have hlen64 : bs.length < 2 ^ 64 := by omega
  let Inv : Nat → BitVec 64 × BitVec 64 × Unit → Mem 64 → Prop :=
    fun r (idx, acc, ()) m' => m' = m ∧ idx.toNat ≤ bs.length ∧
      r = bs.length - idx.toNat ∧ acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat))
  let Brk : BitVec 64 × BitVec 64 × Unit → Mem 64 → Prop :=
    fun (idx, acc, ()) m' => m' = m ∧ idx.toNat ≤ bs.length ∧
      acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat))
  dsimp only [Func.wp, popcntBuf, csa3K]
  refine wp_loop_break_group Brk Inv ?_ ?_
    (fun _ L _ hL => hL bs.length (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.sub_zero _, rfl⟩)
  · exact popcnt_tails_wp hm hlen_eq hmax hQ
      (@swarPopcnt64K Val Cont [i64]) (swarPopcnt64K_wp Γ X) rfl
  · intro B L r ⟨idx, acc, ⟨⟩⟩ m' hB hL ⟨hm', hidx_le, _, hacc_eq⟩
    subst m'; dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hcan => ?_, fun _ => hB (idx, acc, ()) m ⟨rfl, hidx_le, hacc_eq⟩⟩
    have hoff32 := le_of_ule_sub 32 hidx_le hlen_eq (by decide) rfl hcan
    refine ⟨_, load64_at_idx (by omega) (Nat.le_of_lt hlen64) hm,
            _, load64_at_add (k := 8) (by omega) hlen64 hm,
            _, load64_at_add (k := 16) (by omega) hlen64 hm,
            _, load64_at_add (k := 24) (by omega) hlen64 hm, ?_⟩
    refine swarPopcnt64K_wp _ _ _ _ _ _
      (swarPopcnt64K_wp _ _ _ _ _ _ (swarPopcnt64K_wp _ _ _ _ _ _ ?_))
    wp_unfold
    have h32 := bv64_add_of_le 32 (c := 32) hoff32 hlen64
    refine hL (bs.length - (idx.toNat + 32)) (idx + 32, _, ()) m (by omega)
      ⟨rfl, h32 ▸ hoff32, h32 ▸ rfl, ?_⟩
    rw [h32, hacc_eq]; exact popcnt_u4_csa_eq hoff32 hmax

/-- **Kernel 2B (`popcnt_buf_hw`, 4× hardware `popcnt`) `Func.wp` Soundness (`<= std3`)**. -/
theorem popcntBufHw_wp (Γ : Env) :
    ∀ xs m Q X, popcntBufContract xs m Q X → Func.wp Γ popcntBufHw xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen_eq, hlen_lt, hQ⟩
  have hmax : 8 * bs.length < 2 ^ 64 := by omega
  have hlen64 : bs.length < 2 ^ 64 := by omega
  let Inv : Nat → BitVec 64 × BitVec 64 × Unit → Mem 64 → Prop :=
    fun r (idx, acc, ()) m' => m' = m ∧ idx.toNat ≤ bs.length ∧
      r = bs.length - idx.toNat ∧ acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat))
  let Brk : BitVec 64 × BitVec 64 × Unit → Mem 64 → Prop :=
    fun (idx, acc, ()) m' => m' = m ∧ idx.toNat ≤ bs.length ∧
      acc = BitVec.ofNat 64 (popcntBufSpec (bs.take idx.toNat))
  dsimp only [Func.wp, popcntBufHw]
  refine wp_loop_break_group Brk Inv ?_ ?_
    (fun _ L _ hL => hL bs.length (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.sub_zero _, rfl⟩)
  · exact popcnt_tails_wp hm hlen_eq hmax hQ hwPopFn
      (fun x k P' m' h => by dsimp only [hwPopFn]; wp_unfold; exact h) rfl
  · intro B L r ⟨idx, acc, ⟨⟩⟩ m' hB hL ⟨hm', hidx_le, _, hacc_eq⟩
    subst m'; dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hcan => ?_, fun _ => hB (idx, acc, ()) m ⟨rfl, hidx_le, hacc_eq⟩⟩
    have hoff32 := le_of_ule_sub 32 hidx_le hlen_eq (by decide) rfl hcan
    refine ⟨_, load64_at_idx (by omega) (Nat.le_of_lt hlen64) hm,
            _, load64_at_add (k := 8) (by omega) hlen64 hm,
            _, load64_at_add (k := 16) (by omega) hlen64 hm,
            _, load64_at_add (k := 24) (by omega) hlen64 hm, ?_⟩
    have h32 := bv64_add_of_le 32 (c := 32) hoff32 hlen64
    refine hL (bs.length - (idx.toNat + 32)) (idx + 32, _, ()) m (by omega)
      ⟨rfl, h32 ▸ hoff32, h32 ▸ rfl, ?_⟩
    rw [h32, hacc_eq]; exact popcnt_u4_hw_eq hoff32 hmax

/-! ## 7. `utf8_validate` Branch Helpers & `Func.wp` Soundness -/

private theorem ule_sub_range {b : UInt8} (lo span : Nat)
    (hlo : lo < 256) (hhi : lo + span < 256) :
    ((BitVec.ofNat 8 b.toNat).setWidth 64 - BitVec.ofNat 64 lo).ule (BitVec.ofNat 64 span) =
      decide (lo ≤ b.toNat ∧ b.toNat ≤ lo + span) := by
  have hb := b.toNat_lt
  have hx := zext8_toNat b
  have hsp64 : span < 2 ^ 64 := lt_pow64_of_lt256 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hhi)
  have hlo64 : lo < 2 ^ 64 := lt_pow64_of_lt256 hlo
  simp only [BitVec.ule, bv64_toNat_ofNat hsp64]
  by_cases hge : lo ≤ b.toNat
  · have hsub : ((BitVec.ofNat 8 b.toNat).setWidth 64 - BitVec.ofNat 64 lo).toNat =
        b.toNat - lo := by
      rw [BitVec.toNat_sub_of_le
          (by rw [BitVec.le_def, hx, bv64_toNat_ofNat hlo64]; exact hge),
        hx, bv64_toNat_ofNat hlo64]
    rw [hsub]
    by_cases hle : b.toNat ≤ lo + span
    · simp only [hge, hle, and_self, decide_true]
      exact decide_eq_true (Nat.sub_le_iff_le_add'.mpr hle)
    · simp only [hge, hle, and_false, decide_false]
      exact decide_eq_false fun hs => hle (Nat.sub_le_iff_le_add'.mp hs)
  · have hlt : b.toNat < lo := Nat.lt_of_not_le hge
    have hsub_lt : 2 ^ 64 - lo + b.toNat < 2 ^ 64 := by
      rw [← Nat.sub_add_comm (Nat.le_of_lt hlo64)]
      exact Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_of_lt hlo64) (Nat.le_add_right _ _))
        (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hlt (2 ^ 64)) (Nat.add_comm (2 ^ 64) lo))
    have hsub : ((BitVec.ofNat 8 b.toNat).setWidth 64 - BitVec.ofNat 64 lo).toNat =
        2 ^ 64 - lo + b.toNat := by
      rw [BitVec.toNat_sub, hx, bv64_toNat_ofNat hlo64, Nat.mod_eq_of_lt hsub_lt]
    have hnot : ¬ (2 ^ 64 - lo + b.toNat ≤ span) := fun hs =>
      Nat.not_lt_of_le (Nat.sub_le_iff_le_add'.mp (Nat.le_trans (Nat.le_add_right _ _) hs))
        (lt_pow64_of_lt256 hhi)
    rw [hsub, decide_eq_false hnot]; simp [hge]

private theorem of_ule_range {b : UInt8} (lo span : Nat)
    (hlo : lo < 256) (hhi : lo + span < 256)
    (h : ((BitVec.ofNat 8 b.toNat).setWidth 64 - BitVec.ofNat 64 lo).ule
      (BitVec.ofNat 64 span) = true) :
    lo ≤ b.toNat ∧ b.toNat ≤ lo + span :=
  of_decide_eq_true (ule_sub_range lo span hlo hhi ▸ h)

private theorem not_of_ule_range {b : UInt8} (lo span : Nat)
    (hlo : lo < 256) (hhi : lo + span < 256)
    (h : ((BitVec.ofNat 8 b.toNat).setWidth 64 - BitVec.ofNat 64 lo).ule
      (BitVec.ofNat 64 span) = false) :
    ¬ (lo ≤ b.toNat ∧ b.toNat ≤ lo + span) :=
  decide_eq_false_iff_not.mp (ule_sub_range lo span hlo hhi ▸ h)

private theorem cont_check_bv (b : UInt8) :
    decide ((BitVec.ofNat 8 b.toNat).setWidth 64 &&& (192 : BitVec 64) = (128 : BitVec 64)) =
      isUtf8Cont b := by
  have h1 : ((BitVec.ofNat 8 b.toNat).setWidth 64 &&& (192 : BitVec 64)).toNat =
      (b &&& 0xC0).toNat := by rw [BitVec.toNat_and, zext8_toNat, UInt8.toNat_and]; rfl
  by_cases hc : isUtf8Cont b = true
  · have he : (b &&& 0xC0).toNat = 128 := by rw [beq_iff_eq.mp hc]; rfl
    rw [hc, decide_eq_true (BitVec.eq_of_toNat_eq (by rw [h1, he]; rfl))]
  · have hcf := Bool.eq_false_iff.mpr hc
    rw [hcf, decide_eq_false fun he => by
      have : isUtf8Cont b = true := beq_iff_eq.mpr (UInt8.toNat.inj (by rw [← h1, he]; rfl))
      rw [hcf] at this; cases this]

private theorem zext8_eq_decide (b0 : UInt8) (c0 : BitVec 64) :
    decide ((BitVec.ofNat 8 b0.toNat).setWidth 64 = c0) = decide (b0.toNat = c0.toNat) := by
  by_cases h : b0.toNat = c0.toNat
  · rw [decide_eq_true h, decide_eq_true (BitVec.eq_of_toNat_eq (by rw [zext8_toNat, h]))]
  · rw [decide_eq_false h, decide_eq_false fun hb => h (by
      have := congrArg BitVec.toNat hb; rwa [zext8_toNat] at this)]

private theorem bv_eq_and_ult_iff (b0 b1 : UInt8) (c0 c1 : BitVec 64) :
    (decide ((BitVec.ofNat 8 b0.toNat).setWidth 64 = c0) &&
      ((BitVec.ofNat 8 b1.toNat).setWidth 64).ult c1) =
    decide (b0.toNat = c0.toNat ∧ b1.toNat < c1.toNat) := by
  rw [zext8_eq_decide, BitVec.ult, zext8_toNat]; by_cases h1 : b0.toNat = c0.toNat <;> simp [h1]

private theorem bv_eq_and_ule_iff (b0 b1 : UInt8) (c0 c1 : BitVec 64) :
    (decide ((BitVec.ofNat 8 b0.toNat).setWidth 64 = c0) &&
      c1.ule ((BitVec.ofNat 8 b1.toNat).setWidth 64)) =
    decide (b0.toNat = c0.toNat ∧ c1.toNat ≤ b1.toNat) := by
  rw [zext8_eq_decide, BitVec.ule, zext8_toNat]; by_cases h1 : b0.toNat = c0.toNat <;> simp [h1]

private theorem utf8_fail_post {bs : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hQ : Q (if utf8ValidSpec bs then 1#64 else 0#64, ()) m)
    (hinv : utf8ValidSpec bs = false) : Q (0, ()) m := by
  rw [hinv] at hQ; exact hQ

private theorem bool_and2_false {a b d e f : Bool} (h : (a && b) = false) :
    (a && b && d && e && f) = false := by
  cases a <;> cases b <;> first | exact Bool.noConfusion h | rfl

private theorem bool_and3_false {a b c d e f : Bool} (h : ((a && b) && c) = false) :
    (a && b && c && d && e && f) = false := by
  cases a <;> cases b <;> cases c <;> first | exact Bool.noConfusion h | rfl

private theorem utf8ValidList_ascii {b0 : UInt8} {rest : List UInt8}
    (h0 : b0.toNat < 0x80) :
    Frontend.Bare.utf8ValidList (b0 :: rest) = Frontend.Bare.utf8ValidList rest := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [h0, ↓reduceIte]

private theorem utf8ValidList_two_nil {b0 : UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (h2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) :
    Frontend.Bare.utf8ValidList [b0] = false := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, h2, and_self, ↓reduceIte]

private theorem utf8ValidList_two_cons {b0 b1 : UInt8} {t : List UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (h2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) :
    Frontend.Bare.utf8ValidList (b0 :: b1 :: t) =
      (isUtf8Cont b1 && Frontend.Bare.utf8ValidList t) := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, h2, and_self, ↓reduceIte]

private theorem utf8ValidList_three_nil {b0 : UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) :
    Frontend.Bare.utf8ValidList [b0] = false := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, hn2, h3, and_self, ↓reduceIte]

private theorem utf8ValidList_three_one {b0 b1 : UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) :
    Frontend.Bare.utf8ValidList [b0, b1] = false := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, hn2, h3, and_self, ↓reduceIte]

private theorem utf8ValidList_three_cons {b0 b1 b2 : UInt8} {t : List UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) :
    Frontend.Bare.utf8ValidList (b0 :: b1 :: b2 :: t) =
      (isUtf8Cont b1 && isUtf8Cont b2 &&
        !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
        !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) &&
        Frontend.Bare.utf8ValidList t) := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, hn2, h3, and_self, ↓reduceIte]

private theorem utf8ValidList_four_nil {b0 : UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (hn3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)) (h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    Frontend.Bare.utf8ValidList [b0] = false := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, hn2, hn3, h4, and_self, ↓reduceIte]

private theorem utf8ValidList_four_one {b0 b1 : UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (hn3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)) (h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    Frontend.Bare.utf8ValidList [b0, b1] = false := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, hn2, hn3, h4, and_self, ↓reduceIte]

private theorem utf8ValidList_four_two {b0 b1 b2 : UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (hn3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)) (h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    Frontend.Bare.utf8ValidList [b0, b1, b2] = false := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, hn2, hn3, h4, and_self, ↓reduceIte]

private theorem utf8ValidList_four_cons {b0 b1 b2 b3 : UInt8} {t : List UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (hn3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)) (h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    Frontend.Bare.utf8ValidList (b0 :: b1 :: b2 :: b3 :: t) =
      (isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
        !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
        !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) &&
        Frontend.Bare.utf8ValidList t) := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, hn2, hn3, h4, and_self, ↓reduceIte]

private theorem utf8ValidList_bad {b0 : UInt8} {rest : List UInt8}
    (hn0 : ¬ b0.toNat < 0x80) (hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (hn3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)) (hn4 : ¬ (0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4)) :
    Frontend.Bare.utf8ValidList (b0 :: rest) = false := by
  conv => lhs; unfold Frontend.Bare.utf8ValidList
  simp only [hn0, hn2, hn3, hn4, ↓reduceIte]

/-- 2-byte UTF-8 validation step helper. -/
private theorem utf8_2byte_step {buf len idx2 : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {Jcp : Cont [i64]}
    (hm : (bytes buf bs ⋆ R) m) (hlen_eq : len.toNat = bs.length) (hlen64 : bs.length < 2 ^ 64)
    (hidx2_lt : idx2.toNat < bs.length)
    (hspec2 : utf8ValidSpec bs = utf8ValidSpec (bs.drop idx2.toNat))
    (hQ : Q (if utf8ValidSpec bs then 1#64 else 0#64, ()) m)
    (hJcp : ∀ ys m', ys.1.toNat ≤ bs.length → idx2.toNat < ys.1.toNat →
      (m' = m ∧ utf8ValidSpec bs = utf8ValidSpec (bs.drop ys.1.toNat)) → Jcp ys m')
    (hb0_nasc : ¬ (bs[idx2.toNat].toNat < 0x80))
    (hb0_2 : 0xC2 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xDF) :
    (((2 : BitVec 64).ule (len - idx2) = true →
      ∃ b1v, loadVal m i8 (buf + idx2 + 1) = some b1v ∧
      let b1 := b1v.setWidth 64
      ((b1 &&& 192 = 128 → Jcp (idx2 + 2, ()) m) ∧
       (b1 &&& 192 ≠ 128 → Q (0, ()) m))) ∧
     ((2 : BitVec 64).ule (len - idx2) = false → Q (0, ()) m)) := by
  let b0 := bs[idx2.toNat]
  have hdrop0 : bs.drop idx2.toNat = b0 :: bs.drop (idx2.toNat + 1) :=
    List.drop_eq_getElem_cons hidx2_lt
  refine ⟨fun hhas2 => ?_, fun hnhas2 => ?_⟩
  · have hoff2 := le_of_ule_sub 2 (Nat.le_of_lt hidx2_lt) hlen_eq (by decide) rfl hhas2
    let b1 := bs[idx2.toNat + 1]
    have hdrop1 : bs.drop (idx2.toNat + 1) = b1 :: bs.drop (idx2.toNat + 2) :=
      List.drop_eq_getElem_cons (by omega)
    refine ⟨_, load8_at_add (k := 1) (by omega) hlen64 hm, fun hc1 => ?_, fun hnc1 => ?_⟩
    · have hb1_c : isUtf8Cont b1 = true := by rw [← cont_check_bv b1]; exact decide_eq_true hc1
      have hnxt2 := bv64_add_of_le 2 (c := 2) hoff2 hlen64
      refine hJcp (idx2 + 2, ()) m (hnxt2 ▸ hoff2) (by rw [hnxt2]; omega) ⟨rfl, ?_⟩
      rw [hnxt2, hspec2, hdrop0, hdrop1]; dsimp only [utf8ValidSpec]
      rw [utf8ValidList_two_cons hb0_nasc hb0_2, hb1_c, Bool.true_and]
    · have hb1_nc : isUtf8Cont b1 = false := by rw [← cont_check_bv b1]; exact decide_eq_false hnc1
      refine utf8_fail_post hQ ?_
      rw [hspec2, hdrop0, hdrop1]; dsimp only [utf8ValidSpec]
      rw [utf8ValidList_two_cons hb0_nasc hb0_2, hb1_nc, Bool.false_and]
  · have hrem1 : idx2.toNat + 1 = bs.length := by
      have := lt_of_not_ule_sub 2 (Nat.le_of_lt hidx2_lt) hlen_eq (by decide) rfl hnhas2; omega
    refine utf8_fail_post hQ ?_
    rw [hspec2, hdrop0, hrem1, List.drop_length]; dsimp only [utf8ValidSpec]
    rw [utf8ValidList_two_nil hb0_nasc hb0_2]

/-- 3-byte RFC 3629 Table 3-7 validation step helper. -/
private theorem utf8_3byte_step {buf len idx2 : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {Jcp : Cont [i64]}
    (hm : (bytes buf bs ⋆ R) m) (hlen_eq : len.toNat = bs.length) (hlen64 : bs.length < 2 ^ 64)
    (hidx2_lt : idx2.toNat < bs.length)
    (hspec2 : utf8ValidSpec bs = utf8ValidSpec (bs.drop idx2.toNat))
    (hQ : Q (if utf8ValidSpec bs then 1#64 else 0#64, ()) m)
    (hJcp : ∀ ys m', ys.1.toNat ≤ bs.length → idx2.toNat < ys.1.toNat →
      (m' = m ∧ utf8ValidSpec bs = utf8ValidSpec (bs.drop ys.1.toNat)) → Jcp ys m')
    (hb0_nasc : ¬ (bs[idx2.toNat].toNat < 0x80))
    (hb0_n2 : ¬ (0xC2 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xDF))
    (hb0_3 : 0xE0 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xEF) :
    let b0bv := (BitVec.ofNat 8 bs[idx2.toNat].toNat).setWidth 64
    (((3 : BitVec 64).ule (len - idx2) = true →
      ∃ b1v, loadVal m i8 (buf + idx2 + 1) = some b1v ∧
      ∃ b2v, loadVal m i8 (buf + idx2 + 2) = some b2v ∧
      let b1 := b1v.setWidth 64; let b2 := b2v.setWidth 64
      (((decide (b1 &&& 192 = 128) && decide (b2 &&& 192 = 128)) = true →
        (((decide (b0bv = 224) && b1.ult 160) = true → Q (0, ()) m) ∧
         ((decide (b0bv = 224) && b1.ult 160) = false →
          (((decide (b0bv = 237) && (160 : BitVec 64).ule b1) = true → Q (0, ()) m) ∧
           ((decide (b0bv = 237) && (160 : BitVec 64).ule b1) = false → Jcp (idx2 + 3, ()) m))))) ∧
       ((decide (b1 &&& 192 = 128) && decide (b2 &&& 192 = 128)) = false → Q (0, ()) m))) ∧
    ((3 : BitVec 64).ule (len - idx2) = false → Q (0, ()) m)) := by
  dsimp only
  let b0 := bs[idx2.toNat]
  have hdrop0 : bs.drop idx2.toNat = b0 :: bs.drop (idx2.toNat + 1) :=
    List.drop_eq_getElem_cons hidx2_lt
  refine ⟨fun hhas3 => ?_, fun hnhas3 => ?_⟩
  · have hoff3 := le_of_ule_sub 3 (Nat.le_of_lt hidx2_lt) hlen_eq (by decide) rfl hhas3
    let b1 := bs[idx2.toNat + 1]; let b2 := bs[idx2.toNat + 2]
    have hdrop12 : bs.drop (idx2.toNat + 1) = b1 :: b2 :: bs.drop (idx2.toNat + 3) := by
      rw [List.drop_eq_getElem_cons (by omega), show idx2.toNat + 1 + 1 = idx2.toNat + 2 by omega,
        List.drop_eq_getElem_cons (by omega)]
    refine ⟨_, load8_at_add (k := 1) (by omega) hlen64 hm,
            _, load8_at_add (k := 2) (by omega) hlen64 hm,
            fun hcc => ?_, fun hcc_f => ?_⟩
    · rw [cont_check_bv b1, cont_check_bv b2, Bool.and_eq_true] at hcc
      rcases hcc with ⟨hc1, hc2⟩
      have he0 : _ = decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) := bv_eq_and_ult_iff b0 b1 224 160
      have hed : _ = decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) := bv_eq_and_ule_iff b0 b1 237 160
      refine ⟨fun hover => ?_, fun hnover => ⟨fun hsurr => ?_, fun hnsurr => ?_⟩⟩
      · rw [he0] at hover
        refine utf8_fail_post hQ ?_
        rw [hspec2, hdrop0, hdrop12]; dsimp only [utf8ValidSpec]
        rw [utf8ValidList_three_cons hb0_nasc hb0_n2 hb0_3]; dsimp only [b0] at hover ⊢
        simp only [hc1, hc2, hover, Bool.not_true, Bool.and_false, Bool.false_and]
      · rw [hed] at hsurr
        refine utf8_fail_post hQ ?_
        rw [hspec2, hdrop0, hdrop12]; dsimp only [utf8ValidSpec]
        rw [utf8ValidList_three_cons hb0_nasc hb0_n2 hb0_3]; dsimp only [b0] at hsurr ⊢
        simp only [hc1, hc2, hsurr, Bool.not_true, Bool.and_false, Bool.false_and]
      · rw [he0] at hnover; rw [hed] at hnsurr
        have hnxt3 := bv64_add_of_le 3 (c := 3) hoff3 hlen64
        refine hJcp (idx2 + 3, ()) m (hnxt3 ▸ hoff3) (by rw [hnxt3]; omega) ⟨rfl, ?_⟩
        rw [hnxt3, hspec2, hdrop0, hdrop12]; dsimp only [utf8ValidSpec]
        rw [utf8ValidList_three_cons hb0_nasc hb0_n2 hb0_3]; dsimp only [b0] at hnover hnsurr ⊢
        simp only [hc1, hc2, hnover, hnsurr, Bool.not_false, Bool.true_and]
    · rw [cont_check_bv b1, cont_check_bv b2] at hcc_f
      refine utf8_fail_post hQ ?_
      rw [hspec2, hdrop0, hdrop12]; dsimp only [utf8ValidSpec]
      rw [utf8ValidList_three_cons hb0_nasc hb0_n2 hb0_3]
      exact bool_and2_false hcc_f
  · have hlen_rem : (bs.drop (idx2.toNat + 1)).length < 2 := by
      have := lt_of_not_ule_sub 3 (Nat.le_of_lt hidx2_lt) hlen_eq (by decide) rfl hnhas3
      rw [List.length_drop]; omega
    refine utf8_fail_post hQ ?_
    rw [hspec2, hdrop0]; dsimp only [utf8ValidSpec]
    rcases hrem : bs.drop (idx2.toNat + 1) with _ | ⟨x1, _ | ⟨x2, t2⟩⟩
    · exact utf8ValidList_three_nil hb0_nasc hb0_n2 hb0_3
    · exact utf8ValidList_three_one hb0_nasc hb0_n2 hb0_3
    · rw [hrem] at hlen_rem; simp at hlen_rem; omega

/-- 4-byte RFC 3629 Table 3-7 validation step helper. -/
private theorem utf8_4byte_step {buf len idx2 : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {Jcp : Cont [i64]}
    (hm : (bytes buf bs ⋆ R) m) (hlen_eq : len.toNat = bs.length) (hlen64 : bs.length < 2 ^ 64)
    (hidx2_lt : idx2.toNat < bs.length)
    (hspec2 : utf8ValidSpec bs = utf8ValidSpec (bs.drop idx2.toNat))
    (hQ : Q (if utf8ValidSpec bs then 1#64 else 0#64, ()) m)
    (hJcp : ∀ ys m', ys.1.toNat ≤ bs.length → idx2.toNat < ys.1.toNat →
      (m' = m ∧ utf8ValidSpec bs = utf8ValidSpec (bs.drop ys.1.toNat)) → Jcp ys m')
    (hb0_nasc : ¬ (bs[idx2.toNat].toNat < 0x80))
    (hb0_n2 : ¬ (0xC2 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xDF))
    (hb0_n3 : ¬ (0xE0 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xEF))
    (hb0_4 : 0xF0 ≤ bs[idx2.toNat].toNat ∧ bs[idx2.toNat].toNat ≤ 0xF4) :
    let b0bv := (BitVec.ofNat 8 bs[idx2.toNat].toNat).setWidth 64
    (((4 : BitVec 64).ule (len - idx2) = true →
      ∃ b1v, loadVal m i8 (buf + idx2 + 1) = some b1v ∧
      ∃ b2v, loadVal m i8 (buf + idx2 + 2) = some b2v ∧
      ∃ b3v, loadVal m i8 (buf + idx2 + 3) = some b3v ∧
      let b1 := b1v.setWidth 64; let b2 := b2v.setWidth 64; let b3 := b3v.setWidth 64
      ((((decide (b1 &&& 192 = 128) && decide (b2 &&& 192 = 128)) &&
          decide (b3 &&& 192 = 128)) = true →
        (((decide (b0bv = 240) && b1.ult 144) = true → Q (0, ()) m) ∧
         ((decide (b0bv = 240) && b1.ult 144) = false →
          (((decide (b0bv = 244) && (144 : BitVec 64).ule b1) = true → Q (0, ()) m) ∧
           ((decide (b0bv = 244) && (144 : BitVec 64).ule b1) = false → Jcp (idx2 + 4, ()) m))))) ∧
       (((decide (b1 &&& 192 = 128) && decide (b2 &&& 192 = 128)) &&
          decide (b3 &&& 192 = 128)) = false → Q (0, ()) m))) ∧
    ((4 : BitVec 64).ule (len - idx2) = false → Q (0, ()) m)) := by
  dsimp only
  let b0 := bs[idx2.toNat]
  have hdrop0 : bs.drop idx2.toNat = b0 :: bs.drop (idx2.toNat + 1) :=
    List.drop_eq_getElem_cons hidx2_lt
  refine ⟨fun hhas4 => ?_, fun hnhas4 => ?_⟩
  · have hoff4 := le_of_ule_sub 4 (Nat.le_of_lt hidx2_lt) hlen_eq (by decide) rfl hhas4
    let b1 := bs[idx2.toNat + 1]; let b2 := bs[idx2.toNat + 2]; let b3 := bs[idx2.toNat + 3]
    have hdrop123 : bs.drop (idx2.toNat + 1) = b1 :: b2 :: b3 :: bs.drop (idx2.toNat + 4) := by
      rw [List.drop_eq_getElem_cons (by omega), show idx2.toNat + 1 + 1 = idx2.toNat + 2 by omega,
        List.drop_eq_getElem_cons (by omega), show idx2.toNat + 2 + 1 = idx2.toNat + 3 by omega,
        List.drop_eq_getElem_cons (by omega)]
    refine ⟨_, load8_at_add (k := 1) (by omega) hlen64 hm,
            _, load8_at_add (k := 2) (by omega) hlen64 hm,
            _, load8_at_add (k := 3) (by omega) hlen64 hm,
            fun hccc => ?_, fun hccc_f => ?_⟩
    · rw [cont_check_bv b1, cont_check_bv b2, cont_check_bv b3,
        Bool.and_eq_true, Bool.and_eq_true] at hccc
      rcases hccc with ⟨⟨hc1, hc2⟩, hc3⟩
      have hf0 : _ = decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) := bv_eq_and_ult_iff b0 b1 240 144
      have hf4 : _ = decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) := bv_eq_and_ule_iff b0 b1 244 144
      refine ⟨fun hover => ?_, fun hnover => ⟨fun hoob => ?_, fun hnoob => ?_⟩⟩
      · rw [hf0] at hover
        refine utf8_fail_post hQ ?_
        rw [hspec2, hdrop0, hdrop123]; dsimp only [utf8ValidSpec]
        rw [utf8ValidList_four_cons hb0_nasc hb0_n2 hb0_n3 hb0_4]; dsimp only [b0] at hover ⊢
        simp only [hc1, hc2, hc3, hover, Bool.not_true, Bool.and_false, Bool.false_and]
      · rw [hf4] at hoob
        refine utf8_fail_post hQ ?_
        rw [hspec2, hdrop0, hdrop123]; dsimp only [utf8ValidSpec]
        rw [utf8ValidList_four_cons hb0_nasc hb0_n2 hb0_n3 hb0_4]; dsimp only [b0] at hoob ⊢
        simp only [hc1, hc2, hc3, hoob, Bool.not_true, Bool.and_false, Bool.false_and]
      · rw [hf0] at hnover; rw [hf4] at hnoob
        have hnxt4 := bv64_add_of_le 4 (c := 4) hoff4 hlen64
        refine hJcp (idx2 + 4, ()) m (hnxt4 ▸ hoff4) (by rw [hnxt4]; omega) ⟨rfl, ?_⟩
        rw [hnxt4, hspec2, hdrop0, hdrop123]; dsimp only [utf8ValidSpec]
        rw [utf8ValidList_four_cons hb0_nasc hb0_n2 hb0_n3 hb0_4]; dsimp only [b0] at hnover hnoob ⊢
        simp only [hc1, hc2, hc3, hnover, hnoob, Bool.not_false, Bool.true_and]
    · rw [cont_check_bv b1, cont_check_bv b2, cont_check_bv b3] at hccc_f
      refine utf8_fail_post hQ ?_
      rw [hspec2, hdrop0, hdrop123]; dsimp only [utf8ValidSpec]
      rw [utf8ValidList_four_cons hb0_nasc hb0_n2 hb0_n3 hb0_4]
      exact bool_and3_false hccc_f
  · have hlen_rem : (bs.drop (idx2.toNat + 1)).length < 3 := by
      have := lt_of_not_ule_sub 4 (Nat.le_of_lt hidx2_lt) hlen_eq (by decide) rfl hnhas4
      rw [List.length_drop]; omega
    refine utf8_fail_post hQ ?_
    rw [hspec2, hdrop0]; dsimp only [utf8ValidSpec]
    rcases hrem : bs.drop (idx2.toNat + 1) with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, t3⟩⟩⟩
    · exact utf8ValidList_four_nil hb0_nasc hb0_n2 hb0_n3 hb0_4
    · exact utf8ValidList_four_one hb0_nasc hb0_n2 hb0_n3 hb0_4
    · exact utf8ValidList_four_two hb0_nasc hb0_n2 hb0_n3 hb0_4
    · rw [hrem] at hlen_rem; simp at hlen_rem; omega

/-- **Kernel 3 (`utf8_validate`) `Func.wp` Soundness (`<= std3`)**. -/
theorem utf8Validate_wp (Γ : Env) :
    ∀ xs m Q X, utf8ValidateContract xs m Q X → Func.wp Γ utf8Validate xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen_eq, hlen_lt, hQ⟩
  have hlen64 : bs.length < 2 ^ 64 := Nat.lt_trans hlen_lt (by decide)
  dsimp only [Func.wp, utf8Validate]
  refine wp_loop_group
    (fun r (idx0, ()) m' => m' = m ∧ idx0.toNat ≤ bs.length ∧ r = bs.length - idx0.toNat ∧
      utf8ValidSpec bs = utf8ValidSpec (bs.drop idx0.toNat))
    ?_ (fun Jcp hJcp => hJcp bs.length (0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.sub_zero _, rfl⟩)
  intro Jcp r0 ⟨idx0, ⟨⟩⟩ m0 hJcp ⟨hm0, hidx0_le, hr0, hspec0⟩
  subst m0; dsimp only [Blocks.get_here]
  let Brk : BitVec 64 × Unit → Mem 64 → Prop :=
    fun (idx, ()) m' => m' = m ∧ idx0.toNat ≤ idx.toNat ∧ idx.toNat ≤ bs.length ∧
      utf8ValidSpec bs = utf8ValidSpec (bs.drop idx.toNat)
  let Inv : Nat → BitVec 64 × Unit → Mem 64 → Prop :=
    fun r (i, ()) m' => m' = m ∧ idx0.toNat ≤ i.toNat ∧ i.toNat ≤ bs.length ∧
      r = bs.length - i.toNat ∧ utf8ValidSpec bs = utf8ValidSpec (bs.drop i.toNat)
  refine wp_loop_break_group Brk Inv ?_ ?_
    (fun _ L _ hL =>
      hL (bs.length - idx0.toNat) (idx0, ()) m ⟨rfl, Nat.le_refl _, hidx0_le, rfl, hspec0⟩)
  · intro _ ⟨idx1, ⟨⟩⟩ m1 ⟨hm1, h01, hidx1_le, hspec1⟩
    subst m1; dsimp only [Blocks.get_here]
    refine wp_loop_break_group Brk Inv ?_ ?_
      (fun _ L _ hL => hL (bs.length - idx1.toNat) (idx1, ()) m ⟨rfl, h01, hidx1_le, rfl, hspec1⟩)
    · intro _ ⟨idx2, ⟨⟩⟩ m2 ⟨hm2, h02, hidx2_le, hspec2⟩
      subst m2; dsimp only [Blocks.get_here]; wp_unfold
      have hstep : ∀ ys m', ys.1.toNat ≤ bs.length → idx2.toNat < ys.1.toNat →
          (m' = m ∧ utf8ValidSpec bs = utf8ValidSpec (bs.drop ys.1.toNat)) → Jcp ys m' :=
        fun ys m' hle hlt ⟨hm', hsp⟩ => hJcp (bs.length - ys.1.toNat) ys m' (by omega)
          ⟨hm', hle, rfl, hsp⟩
      refine ⟨fun hdone => ?_, fun hndone => ?_⟩
      · have hvalid : utf8ValidSpec bs = true := by
          rw [hspec2, show idx2.toNat = bs.length by rw [hdone, hlen_eq], List.drop_length]; rfl
        rw [hvalid] at hQ; exact hQ
      · have hidx2_lt : idx2.toNat < bs.length :=
          Nat.lt_of_le_of_ne hidx2_le fun he => hndone (BitVec.eq_of_toNat_eq (by rw [he, hlen_eq]))
        let b0 := bs[idx2.toNat]
        have hdrop0 : bs.drop idx2.toNat = b0 :: bs.drop (idx2.toNat + 1) :=
          List.drop_eq_getElem_cons hidx2_lt
        refine ⟨_, load8_at_idx hidx2_lt (Nat.le_of_lt hlen64) hm, fun hasc => ?_, fun hnasc => ?_⟩
        · have hb0_asc : b0.toNat < 0x80 := by
            simp only [BitVec.ult, zext8_toNat] at hasc; exact of_decide_eq_true hasc
          have hnxt1 := bv64_add_of_le 1 (c := 1) hidx2_lt hlen64
          refine hstep (idx2 + 1, ()) m (hnxt1 ▸ hidx2_lt) (by rw [hnxt1]; omega) ⟨rfl, ?_⟩
          rw [hnxt1, hspec2, hdrop0]; dsimp only [utf8ValidSpec]; rw [utf8ValidList_ascii hb0_asc]
        · have hb0_nasc : ¬ (b0.toNat < 0x80) := by
            simp only [BitVec.ult, zext8_toNat] at hnasc; exact decide_eq_false_iff_not.mp hnasc
          refine ⟨fun his2 =>
              utf8_2byte_step hm hlen_eq hlen64 hidx2_lt hspec2 hQ hstep hb0_nasc
                (of_ule_range 194 29 (by decide) (by decide) his2),
            fun hnis2 => ?_⟩
          have hb0_n2 := not_of_ule_range 194 29 (by decide) (by decide) hnis2
          refine ⟨fun his3 =>
              utf8_3byte_step hm hlen_eq hlen64 hidx2_lt hspec2 hQ hstep hb0_nasc hb0_n2
                (of_ule_range 224 15 (by decide) (by decide) his3),
            fun hnis3 => ?_⟩
          have hb0_n3 := not_of_ule_range 224 15 (by decide) (by decide) hnis3
          refine ⟨fun his4 =>
              utf8_4byte_step hm hlen_eq hlen64 hidx2_lt hspec2 hQ hstep hb0_nasc hb0_n2 hb0_n3
                (of_ule_range 240 4 (by decide) (by decide) his4),
            fun hnis4 => utf8_fail_post hQ (by
              have hb0_n4 := not_of_ule_range 240 4 (by decide) (by decide) hnis4
              rw [hspec2, hdrop0]; dsimp only [utf8ValidSpec]
              rw [utf8ValidList_bad hb0_nasc hb0_n2 hb0_n3 hb0_n4])⟩
    · intro B L r ⟨j, ⟨⟩⟩ m' hB hL ⟨hm', h0j, hj_le, _, hspecj⟩
      subst m'; dsimp only [Blocks.get_here]; wp_unfold
      refine ⟨fun hcan => ?_, fun _ => hB (j, ()) m ⟨rfl, h0j, hj_le, hspecj⟩⟩
      have hoff8 := le_of_ule_sub 8 hj_le hlen_eq (by decide) rfl hcan
      have hsl : ((bs.drop j.toNat).take 8).length = 8 :=
        List.length_take_of_le (by rw [List.length_drop]; omega)
      refine ⟨_, load64_at_idx hoff8 (Nat.le_of_lt hlen64) hm, fun hok8 => ?_,
        fun _ => hB (j, ()) m ⟨rfl, h0j, hj_le, hspecj⟩⟩
      have hj8 := bv64_add_of_le 8 (c := 8) hoff8 hlen64
      refine hL (bs.length - (j.toNat + 8)) (j + 8, ()) m (by omega)
        ⟨rfl, hj8 ▸ Nat.le_trans h0j (Nat.le_add_right _ 8), hj8 ▸ hoff8, hj8 ▸ rfl, ?_⟩
      rw [hj8, hspecj, list_drop_split bs j.toNat 8 hoff8,
        utf8ValidSpec_ascii_prefix _ (pack8LE_ascii_of_and_swarHighs hsl hok8)]
  · intro B L r ⟨i, ⟨⟩⟩ m' hB hL ⟨hm', h0i, hi_le, _, hspeci⟩
    subst m'; dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hcan => ?_, fun _ => hB (i, ()) m ⟨rfl, h0i, hi_le, hspeci⟩⟩
    have hoff16 := le_of_ule_sub 16 hi_le hlen_eq (by decide) rfl hcan
    have hl0 : ((bs.drop i.toNat).take 8).length = 8 :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    have hl1 : ((bs.drop (i.toNat + 8)).take 8).length = 8 :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    refine ⟨_, load64_at_idx (by omega) (Nat.le_of_lt hlen64) hm,
            _, load64_at_add (k := 8) hoff16 hlen64 hm,
            fun hok16 => ?_, fun _ => hB (i, ()) m ⟨rfl, h0i, hi_le, hspeci⟩⟩
    rcases or_and_swarHighs_zero hok16 with ⟨hz0, hz1⟩
    have hi16 := bv64_add_of_le 16 (c := 16) hoff16 hlen64
    refine hL (bs.length - (i.toNat + 16)) (i + 16, ()) m (by omega)
      ⟨rfl, hi16 ▸ Nat.le_trans h0i (Nat.le_add_right _ 16), hi16 ▸ hoff16, hi16 ▸ rfl, ?_⟩
    rw [hi16, hspeci, list_drop_split bs i.toNat 8 (by omega),
      utf8ValidSpec_ascii_prefix _ (pack8LE_ascii_of_and_swarHighs hl0 hz0),
      list_drop_split bs (i.toNat + 8) 8 (by omega),
      utf8ValidSpec_ascii_prefix _ (pack8LE_ascii_of_and_swarHighs hl1 hz1)]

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
