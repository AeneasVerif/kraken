/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemcpy

/-!
# Combinators & `from_bytes` Machine-Code Proof for `CompressedEdwardsY::decompress`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` building blocks for `CompressedEdwardsY::decompress` (`0x6001_1232..0x6001_16ec`):
1. Pure algebraic / bitvector bridges (`fePow252m3_of_pow250m1_pow2k_mul`,
   `u8_bit0_of_leBytesToNat`, `u8_srli7_eq`, `choice_or_and255`, `slot_valid`,
   `frame184_split`, `frame184_glue`).
2. Zero-assumption `CurveAt` framed call combinators (`aluStepA0_curveAt`, `dc_mul`, `dc_sq_red`,
   `dc_memcpy`, `dc_memcpy40`, `dc_sub_assign`, `dc_neg`, `dc_ct_assign`, `dc_ct_eq`,
   `dc_pow22501`, `dc_pow2k`, `dc_subtle_bb`, `dc_to_bytes_parity`, `dc_unaligned_rt`).
3. Machine-code proof `dc_from_bytes_reduce` (`0x6001_1232..0x6001_13a8`): prologue, 122-insn
   `FieldElement2625::from_bytes`, and initial `fe2625_reduce_tight_v2`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Pure BitVec/Nat Bridges & 184-Word Frame Slot Algebra -/

theorem fe2625TightBound_lt26 {w : Nat → BitVec 32} (h : Fe2625TightBound (fun i => w i.val)) :
    Fe2625Bnd (2 ^ 26) w := by
  intro i hi; have h1 := h ⟨i, hi⟩; dsimp only at h1
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he] at h1; exact h1
  · rw [ite_eq_right he] at h1; omega

theorem fe2625TightBound_lt27 {w : Nat → BitVec 32} (h : Fe2625TightBound (fun i => w i.val)) :
    Fe2625Bnd (2 ^ 27) w := fun i hi => Nat.lt_trans (fe2625TightBound_lt26 h i hi) (by decide)

theorem feBnd_lt27_of_lt26 {w : Nat → BitVec 32} (h : Fe2625Bnd (2 ^ 26) w) :
    Fe2625Bnd (2 ^ 27) w := fun i hi => Nat.lt_trans (h i hi) (by decide)

theorem fePow252m3_of_pow250m1_pow2k_mul (z a b c : Nat)
    (ha : a % p25519 = fePow250m1 z)
    (hb : b % p25519 = a ^ (2 ^ 2) % p25519)
    (hc : c % p25519 = (z * b) % p25519) :
    c % p25519 = fePow252m3 z := by
  have hSqr2 : feSqrN 2 (fePow250m1 z) = (fePow250m1 z) ^ 4 % p25519 := by
    rw [feSqrN, feSqrN, feSqrN]; unfold feSqr
    rw [show (fePow250m1 z) ^ 4 = ((fePow250m1 z * fePow250m1 z) *
          (fePow250m1 z * fePow250m1 z)) by
          rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]]
    have hM : ∀ x : Nat,
        ((x % p25519 * (x % p25519)) % p25519 * ((x % p25519 * (x % p25519)) % p25519)) % p25519 =
        (x * x * (x * x)) % p25519 := fun x => by
      rw [← Nat.mul_mod x x, ← Nat.mul_mod (x * x) (x * x)]
    exact hM (fePow250m1 z)
  have hb' : b % p25519 = feSqrN 2 (fePow250m1 z) := by
    rw [hb, show 2 ^ 2 = 4 from rfl, Nat.pow_mod, ha]; exact hSqr2.symm
  unfold fePow252m3 feMul; dsimp only
  rw [hc, Nat.mul_mod, hb', Nat.mul_comm (z % p25519)]

theorem u8_bit0_of_leBytesToNat (b : Nat → UInt8) (v : Nat)
    (h : leBytesToNat ((List.range 32).map b) = v) :
    ((b 0).toBitVec.zeroExtend 32 &&& 1#32) = if v % 2 = 1 then 1#32 else 0#32 := by
  have hMod : (b 0).toNat % 2 = v % 2 := by
    have hR : List.range 32 = 0 :: (List.range 31).map (· + 1) := by decide
    rw [hR, List.map_cons, leBytesToNat] at h
    rw [← h, show (256 : Nat) = 2 * 128 from rfl, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have hAnd : ((b 0).toBitVec.zeroExtend 32 &&& 1#32).toNat = (b 0).toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    change ((b 0).toBitVec.setWidth 32).toNat % 2 = (b 0).toNat % 2
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (b 0).toBitVec.isLt (by decide))]
    rfl
  apply BitVec.eq_of_toNat_eq; rw [hAnd, hMod]
  have h2 := Nat.mod_lt v (by decide : 0 < 2)
  by_cases hv : v % 2 = 1
  · rw [ite_eq_left hv, hv]; rfl
  · rw [ite_eq_right hv, show v % 2 = 0 by omega]; rfl

theorem u8_srli7_eq (b : UInt8) :
    (b.toBitVec.zeroExtend 32).ushiftRight 7 = if b.toNat / 128 = 1 then 1#32 else 0#32 := by
  have hNat : ((b.toBitVec.zeroExtend 32).ushiftRight 7).toNat = b.toNat / 128 := by
    change ((b.toBitVec.zeroExtend 32) >>> 7).toNat = b.toNat / 128
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 7 = 128 from rfl]
    change ((b.toBitVec.setWidth 32).toNat) / 128 = b.toNat / 128
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.toBitVec.isLt (by decide))]; rfl
  apply BitVec.eq_of_toNat_eq; rw [hNat]
  have hlt := b.toNat_lt
  by_cases h1 : b.toNat / 128 = 1
  · rw [ite_eq_left h1, h1]; rfl
  · rw [ite_eq_right h1, show b.toNat / 128 = 0 by omega]; rfl

theorem choice_or_and255 (b1 b2 : Bool) :
    ((if b1 then 1#32 else 0#32) ||| (if b2 then 1#32 else 0#32)) &&& 255#32 =
      if (b1 || b2) then 1#32 else 0#32 := by
  cases b1 <;> cases b2 <;> rfl

theorem choice_and255 (b : Bool) :
    (if b then 1#32 else 0#32) &&& 255#32 = if b then 1#32 else 0#32 := by
  cases b <;> rfl

theorem u64Lo_zext32_dc (x : BitVec 32) : u64Lo (x.zeroExtend 64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 0 32).getLsbD i = x.getLsbD i
  simp [hi, show i < 64 by omega]

theorem u64Hi_zext32_dc (x : BitVec 32) : u64Hi (x.zeroExtend 64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 32 32).getLsbD i = (0#32).getLsbD i
  simp [hi]

theorem slot_valid {spBase : BitVec 32} (hSpAl : spBase.toNat % 4 = 0)
    (hSpWrap : spBase.toNat + 2448 < 2 ^ 32) (off n : Nat) (w : Nat → BitVec 32)
    (hOffAl : off % 4 = 0) (hEnd : off + 4 * n ≤ 736) :
    let spF := spBase + 1712#32
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 off) n w).Valid ∧
    (spF + BitVec.ofNat 32 off).toNat % 4 = 0 ∧
    (spF + BitVec.ofNat 32 off).toNat + 4 * n < 2 ^ 32 := by
  intro spF
  have hF : spF.toNat = spBase.toNat + 1712 := by
    dsimp only [spF]; rw [BitVec.toNat_add, show (1712#32 : BitVec 32).toNat = 1712 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hA : (spF + BitVec.ofNat 32 off).toNat = spBase.toNat + 1712 + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), hF,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 1712 + off < 2 ^ 32)]
  exact ⟨⟨by rw [hA]; omega, by rw [hA]; omega⟩, by rw [hA]; omega, by rw [hA]; omega⟩

theorem word20_split10 (b : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word b 20 w).asSep =
      (CryptoRegionV2.word b 10 w).asSep ⋆
      (CryptoRegionV2.word (b + 40#32) 10 (fun i => w (10 + i))).asSep := by
  rw [wordRegionV2_split_at b 10 10 w (by decide)]

theorem word20_glue10 (b : BitVec 32) (w0 w1 : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word b 10 w0).asSep ⋆ (CryptoRegionV2.word (b + 40#32) 10 w1).asSep =
        (CryptoRegionV2.word b 20 w).asSep :=
  glue2 (b := b) (n1 := 10) (n2 := 10) w0 w1 (by decide)

theorem word11_glue_10_1 (b : BitVec 32) (w0 w1 : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word b 10 w0).asSep ⋆ (CryptoRegionV2.word (b + 40#32) 1 w1).asSep =
        (CryptoRegionV2.word b 11 w).asSep :=
  glue2 (b := b) (n1 := 10) (n2 := 1) w0 w1 (by decide)

theorem word11_split_10_1 (b : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word b 11 w).asSep =
      (CryptoRegionV2.word b 10 w).asSep ⋆
      (CryptoRegionV2.word (b + 40#32) 1 (fun i => w (10 + i))).asSep := by
  rw [wordRegionV2_split_at b 10 1 w (by decide)]

theorem word10_split_b32_2 (b : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word b 10 w).asSep =
      (CryptoRegionV2.byte b 32 (wordBytes w)).asSep ⋆
      (CryptoRegionV2.word (b + 32#32) 2 (fun i => w (8 + i))).asSep := by
  rw [wordRegionV2_split_at b 8 2 w (by decide), wordRegionV2_eq_byteRegionV2 b 8 w]

theorem word10_glue_b32_2 (b : BitVec 32) (bs : Nat → UInt8) (w2 : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.byte b 32 bs).asSep ⋆ (CryptoRegionV2.word (b + 32#32) 2 w2).asSep =
        (CryptoRegionV2.word b 10 w).asSep := by
  rw [byteRegionV2_eq_wordRegionV2 b 8 bs]
  exact glue2 (b := b) (n1 := 8) (n2 := 2) (bytesWord bs) w2 (by decide)

theorem ext40_glue (b : BitVec 32) (xW yW zW tW : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      ExtPointRegion b xW yW zW tW = (CryptoRegionV2.word b 40 w).asSep ∧
      (∀ i < 10, w i = xW i ∧ w (10 + i) = yW i ∧ w (20 + i) = zW i ∧ w (30 + i) = tW i) := by
  let w : Nat → BitVec 32 := fun i =>
    if i < 10 then xW i else if i < 20 then yW (i - 10)
    else if i < 30 then zW (i - 20) else tW (i - 30)
  refine ⟨w, ?_, fun i hi => by
    dsimp only [w]
    simp only [hi, show ¬(10 + i < 10) by omega, show 10 + i < 20 by omega,
               show ¬(20 + i < 10) by omega, show ¬(20 + i < 20) by omega,
               show 20 + i < 30 by omega, show ¬(30 + i < 10) by omega,
               show ¬(30 + i < 20) by omega, show ¬(30 + i < 30) by omega,
               ↓reduceIte, show 10 + i - 10 = i by omega, show 20 + i - 20 = i by omega,
               show 30 + i - 30 = i by omega]; exact ⟨trivial, trivial, trivial, trivial⟩⟩
  rw [word40_eq_extPointRegion b w]; unfold ExtPointRegion
  rw [wordRegionV2_congr b 10 w xW (fun i hi => by dsimp only [w]; simp [hi]),
      wordRegionV2_congr (b + 40#32) 10 (fun i => w (10 + i)) yW (fun i hi => by
        dsimp only [w]; simp [show ¬(10 + i < 10) by omega, show 10 + i < 20 by omega]),
      wordRegionV2_congr (b + 80#32) 10 (fun i => w (20 + i)) zW (fun i hi => by
        dsimp only [w]; simp [show ¬(20 + i < 10) by omega, show ¬(20 + i < 20) by omega,
          show 20 + i < 30 by omega]),
      wordRegionV2_congr (b + 120#32) 10 (fun i => w (30 + i)) tW (fun i hi => by
        dsimp only [w]; simp [show ¬(30 + i < 10) by omega, show ¬(30 + i < 20) by omega,
          show ¬(30 + i < 30) by omega])]

private theorem split_step (b : BitVec 32) (n1 n2 : Nat) (w : Nat → BitVec 32)
    (h : 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ w1 w2 : Nat → BitVec 32,
      (CryptoRegionV2.word b (n1 + n2) w).asSep =
        (CryptoRegionV2.word b n1 w1).asSep ⋆
        (CryptoRegionV2.word (b + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep :=
  ⟨w, fun i => w (n1 + i), wordRegionV2_split_at b n1 n2 w h⟩

/-- Splits the 184-word local frame `[spF .. spF + 736)` into its exact 20 disjoint slots. -/
theorem frame184_split (spF : BitVec 32) (w : Nat → BitVec 32) :
    ∃ p2 w8 w48 w88 w128 w168 w208 w248 w288 w328 w368 w372 w412 w452 w492 w532 w572 w612
      w652 w692 : Nat → BitVec 32,
      (CryptoRegionV2.word spF 184 w).asSep =
        (CryptoRegionV2.word spF 2 p2).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 10 w8).asSep ⋆
        (CryptoRegionV2.word (spF + 48#32) 10 w48).asSep ⋆
        (CryptoRegionV2.word (spF + 88#32) 10 w88).asSep ⋆
        (CryptoRegionV2.word (spF + 128#32) 10 w128).asSep ⋆
        (CryptoRegionV2.word (spF + 168#32) 10 w168).asSep ⋆
        (CryptoRegionV2.word (spF + 208#32) 10 w208).asSep ⋆
        (CryptoRegionV2.word (spF + 248#32) 10 w248).asSep ⋆
        (CryptoRegionV2.word (spF + 288#32) 10 w288).asSep ⋆
        (CryptoRegionV2.word (spF + 328#32) 10 w328).asSep ⋆
        (CryptoRegionV2.word (spF + 368#32) 1 w368).asSep ⋆
        (CryptoRegionV2.word (spF + 372#32) 10 w372).asSep ⋆
        (CryptoRegionV2.word (spF + 412#32) 10 w412).asSep ⋆
        (CryptoRegionV2.word (spF + 452#32) 10 w452).asSep ⋆
        (CryptoRegionV2.word (spF + 492#32) 10 w492).asSep ⋆
        (CryptoRegionV2.word (spF + 532#32) 10 w532).asSep ⋆
        (CryptoRegionV2.word (spF + 572#32) 10 w572).asSep ⋆
        (CryptoRegionV2.word (spF + 612#32) 10 w612).asSep ⋆
        (CryptoRegionV2.word (spF + 652#32) 10 w652).asSep ⋆
        (CryptoRegionV2.word (spF + 692#32) 11 w692).asSep := by
  have hAdd : ∀ (a b : BitVec 32), spF + a + b = spF + (a + b) := fun a b => BitVec.add_assoc ..
  obtain ⟨p2, r1, e1⟩ := split_step spF 2 182 w (by decide)
  obtain ⟨w8, r2, e2⟩ := split_step (spF + 8#32) 10 172 r1 (by decide)
  obtain ⟨w48, r3, e3⟩ := split_step (spF + 48#32) 10 162 r2 (by decide)
  obtain ⟨w88, r4, e4⟩ := split_step (spF + 88#32) 10 152 r3 (by decide)
  obtain ⟨w128, r5, e5⟩ := split_step (spF + 128#32) 10 142 r4 (by decide)
  obtain ⟨w168, r6, e6⟩ := split_step (spF + 168#32) 10 132 r5 (by decide)
  obtain ⟨w208, r7, e7⟩ := split_step (spF + 208#32) 10 122 r6 (by decide)
  obtain ⟨w248, r8, e8⟩ := split_step (spF + 248#32) 10 112 r7 (by decide)
  obtain ⟨w288, r9, e9⟩ := split_step (spF + 288#32) 10 102 r8 (by decide)
  obtain ⟨w328, r10, e10⟩ := split_step (spF + 328#32) 10 92 r9 (by decide)
  obtain ⟨w368, r11, e11⟩ := split_step (spF + 368#32) 1 91 r10 (by decide)
  obtain ⟨w372, r12, e12⟩ := split_step (spF + 372#32) 10 81 r11 (by decide)
  obtain ⟨w412, r13, e13⟩ := split_step (spF + 412#32) 10 71 r12 (by decide)
  obtain ⟨w452, r14, e14⟩ := split_step (spF + 452#32) 10 61 r13 (by decide)
  obtain ⟨w492, r15, e15⟩ := split_step (spF + 492#32) 10 51 r14 (by decide)
  obtain ⟨w532, r16, e16⟩ := split_step (spF + 532#32) 10 41 r15 (by decide)
  obtain ⟨w572, r17, e17⟩ := split_step (spF + 572#32) 10 31 r16 (by decide)
  obtain ⟨w612, r18, e18⟩ := split_step (spF + 612#32) 10 21 r17 (by decide)
  obtain ⟨w652, w692, e19⟩ := split_step (spF + 652#32) 10 11 r18 (by decide)
  refine ⟨p2, w8, w48, w88, w128, w168, w208, w248, w288, w328, w368, w372, w412, w452, w492,
    w532, w572, w612, w652, w692, ?_⟩
  change (CryptoRegionV2.word spF (2 + 182) w).asSep = _
  rw [e1, show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl, e2, hAdd,
      show (8#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 48#32 from rfl, e3, hAdd,
      show (48#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 88#32 from rfl, e4, hAdd,
      show (88#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 128#32 from rfl, e5, hAdd,
      show (128#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 168#32 from rfl, e6, hAdd,
      show (168#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 208#32 from rfl, e7, hAdd,
      show (208#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 248#32 from rfl, e8, hAdd,
      show (248#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 288#32 from rfl, e9, hAdd,
      show (288#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 328#32 from rfl, e10, hAdd,
      show (328#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 368#32 from rfl, e11, hAdd,
      show (368#32 + BitVec.ofNat 32 (4 * 1) : BitVec 32) = 372#32 from rfl, e12, hAdd,
      show (372#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 412#32 from rfl, e13, hAdd,
      show (412#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 452#32 from rfl, e14, hAdd,
      show (452#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 492#32 from rfl, e15, hAdd,
      show (492#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 532#32 from rfl, e16, hAdd,
      show (532#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 572#32 from rfl, e17, hAdd,
      show (572#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 612#32 from rfl, e18, hAdd,
      show (612#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 652#32 from rfl, e19, hAdd,
      show (652#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 692#32 from rfl]
  simp only [Std.ExtHashMap.sep_assoc]

/-- Glues the 20 disjoint slots back into a single 184-word region `[spF .. spF + 736)`. -/
theorem frame184_glue (spF : BitVec 32)
    (p2 w8 w48 w88 w128 w168 w208 w248 w288 w328 w368 w372 w412 w452 w492 w532 w572 w612
      w652 w692 : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word spF 2 p2).asSep ⋆
      (CryptoRegionV2.word (spF + 8#32) 10 w8).asSep ⋆
      (CryptoRegionV2.word (spF + 48#32) 10 w48).asSep ⋆
      (CryptoRegionV2.word (spF + 88#32) 10 w88).asSep ⋆
      (CryptoRegionV2.word (spF + 128#32) 10 w128).asSep ⋆
      (CryptoRegionV2.word (spF + 168#32) 10 w168).asSep ⋆
      (CryptoRegionV2.word (spF + 208#32) 10 w208).asSep ⋆
      (CryptoRegionV2.word (spF + 248#32) 10 w248).asSep ⋆
      (CryptoRegionV2.word (spF + 288#32) 10 w288).asSep ⋆
      (CryptoRegionV2.word (spF + 328#32) 10 w328).asSep ⋆
      (CryptoRegionV2.word (spF + 368#32) 1 w368).asSep ⋆
      (CryptoRegionV2.word (spF + 372#32) 10 w372).asSep ⋆
      (CryptoRegionV2.word (spF + 412#32) 10 w412).asSep ⋆
      (CryptoRegionV2.word (spF + 452#32) 10 w452).asSep ⋆
      (CryptoRegionV2.word (spF + 492#32) 10 w492).asSep ⋆
      (CryptoRegionV2.word (spF + 532#32) 10 w532).asSep ⋆
      (CryptoRegionV2.word (spF + 572#32) 10 w572).asSep ⋆
      (CryptoRegionV2.word (spF + 612#32) 10 w612).asSep ⋆
      (CryptoRegionV2.word (spF + 652#32) 10 w652).asSep ⋆
      (CryptoRegionV2.word (spF + 692#32) 11 w692).asSep =
        (CryptoRegionV2.word spF 184 w).asSep := by
  have g := fun (off : BitVec 32) (n1 n2 : Nat) (a b : Nat → BitVec 32) (h : 4 * (n1 + n2) ≤ 2 ^ 32)
    => glue2 (b := spF + off) (n1 := n1) (n2 := n2) a b h
  obtain ⟨r18, h18⟩ := g 652#32 10 11 w652 w692 (by decide)
  obtain ⟨r17, h17⟩ := g 612#32 10 21 w612 r18 (by decide)
  obtain ⟨r16, h16⟩ := g 572#32 10 31 w572 r17 (by decide)
  obtain ⟨r15, h15⟩ := g 532#32 10 41 w532 r16 (by decide)
  obtain ⟨r14, h14⟩ := g 492#32 10 51 w492 r15 (by decide)
  obtain ⟨r13, h13⟩ := g 452#32 10 61 w452 r14 (by decide)
  obtain ⟨r12, h12⟩ := g 412#32 10 71 w412 r13 (by decide)
  obtain ⟨r11, h11⟩ := g 372#32 10 81 w372 r12 (by decide)
  obtain ⟨r10, h10⟩ := g 368#32 1 91 w368 r11 (by decide)
  obtain ⟨r9, h9⟩ := g 328#32 10 92 w328 r10 (by decide)
  obtain ⟨r8, h8⟩ := g 288#32 10 102 w288 r9 (by decide)
  obtain ⟨r7, h7⟩ := g 248#32 10 112 w248 r8 (by decide)
  obtain ⟨r6, h6⟩ := g 208#32 10 122 w208 r7 (by decide)
  obtain ⟨r5, h5⟩ := g 168#32 10 132 w168 r6 (by decide)
  obtain ⟨r4, h4⟩ := g 128#32 10 142 w128 r5 (by decide)
  obtain ⟨r3, h3⟩ := g 88#32 10 152 w88 r4 (by decide)
  obtain ⟨r2, h2⟩ := g 48#32 10 162 w48 r3 (by decide)
  obtain ⟨r1, h1⟩ := g 8#32 10 172 w8 r2 (by decide)
  obtain ⟨w, h0⟩ := glue2 (b := spF) (n1 := 2) (n2 := 182) p2 r1 (by decide)
  have hA : ∀ (a b : BitVec 32), spF + a + b = spF + (a + b) := fun a b => BitVec.add_assoc ..
  rw [hA, show (652#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 692#32 from rfl] at h18
  rw [hA, show (612#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 652#32 from rfl] at h17
  rw [hA, show (572#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 612#32 from rfl] at h16
  rw [hA, show (532#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 572#32 from rfl] at h15
  rw [hA, show (492#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 532#32 from rfl] at h14
  rw [hA, show (452#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 492#32 from rfl] at h13
  rw [hA, show (412#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 452#32 from rfl] at h12
  rw [hA, show (372#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 412#32 from rfl] at h11
  rw [hA, show (368#32 + BitVec.ofNat 32 (4 * 1) : BitVec 32) = 372#32 from rfl] at h10
  rw [hA, show (328#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 368#32 from rfl] at h9
  rw [hA, show (288#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 328#32 from rfl] at h8
  rw [hA, show (248#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 288#32 from rfl] at h7
  rw [hA, show (208#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 248#32 from rfl] at h6
  rw [hA, show (168#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 208#32 from rfl] at h5
  rw [hA, show (128#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 168#32 from rfl] at h4
  rw [hA, show (88#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 128#32 from rfl] at h3
  rw [hA, show (48#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 88#32 from rfl] at h2
  rw [hA, show (8#32 + BitVec.ofNat 32 (4 * 10) : BitVec 32) = 48#32 from rfl] at h1
  rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl] at h0
  refine ⟨w, ?_⟩
  simp only [Std.ExtHashMap.sep_assoc]
  rw [h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]


/-! ## 2. Zero-Assumption `CurveAt` Framed Call Combinators (`sp = spBase + 1712#32`) -/

private theorem emptyMemV2_dc (dmem : Mem 32) :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep; dsimp only
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]

/-- Like `aluStepCheck`, also seeding `.a0` with `a0V` for sequences consuming a callee return. -/
abbrev aluStepA0Check {α : Type} (tr : List (BitVec 32 × Nat × Operation)) (rf : RegFile 32)
    (pc0 spV a0V : BitVec 32) (c0 : CurveCal12) (proj : CryptoRegsV2 → α)
    (pc1 sp1 : BitVec 32) (c1 : CurveCal12) (out : α) : Prop :=
  (cryptoSymTraceV2 tr ⟨pc0,
    mkCryptoRegsV2 rf
      [(.sp, .val spV), (.a0, .val a0V),
       (.s0, .val c0.s0), (.s1, .val c0.s1), (.s2, .val c0.s2), (.s3, .val c0.s3),
       (.s4, .val c0.s4), (.s5, .val c0.s5), (.s6, .val c0.s6), (.s7, .val c0.s7),
       (.s8, .val c0.s8), (.s9, .val c0.s9), (.s10, .val c0.s10), (.s11, .val c0.s11)],
    ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map
    (fun cs => match cs with
      | ⟨pc, regs, mem⟩ => (mem, pc, (regs.get .sp).eval, cal12OfSym regs, proj regs)) =
    some (⟨.empty, .empty, .empty, .empty, .empty, .empty⟩, pc1, sp1, c1, out)

theorem aluStepA0_curveAt {α : Type} {env : MmioEnv 32} {st0 s : MmioState 32}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {pc0 spV a0V : BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (proj : CryptoRegsV2 → α) (pc1 sp1 : BitVec 32) (c1 : CurveCal12) (out : α)
    (hAt : CurveAt env st0 s pc0 spV c0 M) (hA0 : s.mach.data.regs.get .a0 = a0V)
    (hRun : aluStepA0Check tr s.mach.data.regs pc0 spV a0V c0 proj pc1 sp1 c1 out) :
    ∃ (s1 : MmioState 32) (regs1 : CryptoRegsV2),
      CurveAt env st0 s1 pc1 sp1 c1 M ∧
      (∀ r : Reg, s1.mach.data.regs.get r = (regs1.get r).eval) ∧ proj regs1 = out := by
  rcases hAt with ⟨⟨k0, hB0⟩, hL0, hPc, hSp, hCal, hMem⟩
  let mE : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 s.mach.data.regs
    [(.sp, .val spV), (.a0, .val a0V),
     (.s0, .val c0.s0), (.s1, .val c0.s1), (.s2, .val c0.s2), (.s3, .val c0.s3),
     (.s4, .val c0.s4), (.s5, .val c0.s5), (.s6, .val c0.s6), (.s7, .val c0.s7),
     (.s8, .val c0.s8), (.s9, .val c0.s9), (.s10, .val c0.s10), (.s11, .val c0.s11)]
  have hAg : r0.agrees mE s.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, trivial⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s1 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s2 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s3 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s4 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s5 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s6 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s7 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s8 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s9 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s10 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s11 hCal, trivial⟩
  obtain ⟨⟨_, regs1, mem1⟩, st1, hB, hLog, ⟨hPc1, hRegs1, hMem1⟩, hEq⟩ :=
    cryptoSymTraceV2_checkpoint env tr hChk ⟨pc0, r0, mE⟩ (Eq s.mach.data.dmem) s
      (fun cs => match cs with
        | ⟨pc, regs, mem⟩ => (mem, pc, (regs.get .sp).eval, cal12OfSym regs, proj regs))
      (mE, pc1, sp1, c1, out) ⟨hPc, hAg, emptyMemV2_dc _⟩ hRun
  have hMEq : mem1 = mE := congrArg Prod.fst hEq; subst hMEq
  have hDmem : st1.mach.data.dmem = s.mach.data.dmem := by
    rcases hMem1 with ⟨_, _, _, _, _, _, hSep⟩
    dsimp only [mE] at hSep; unfold CryptoMemV2.asSep CryptoRegionV2.asSep at hSep
    dsimp only at hSep; simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at hSep
    exact hSep.symm
  exact ⟨st1, regs1, ⟨⟨_, hB0.trans hB⟩, hLog.trans hL0,
    hPc1.trans (congrArg pc64 (congrArg (fun x => x.2.1) hEq)),
    (hRegs1 .sp).1.trans (congrArg (fun x => x.2.2.1) hEq),
    (cal12_of_agrees hRegs1).trans (congrArg (fun x => x.2.2.2.1) hEq),
    by rw [hDmem]; exact hMem⟩,
    fun r => (hRegs1 r).1, congrArg (fun x => x.2.2.2.2) hEq⟩

theorem dc_mul {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pOut pA pB pc0 a0V : BitVec 32} {calW outInit aW bW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e a2e : BitVec 32) (c1 : CurveCal12)
    (hVC : (CryptoRegionV2.word spBase 428 calW).Valid)
    (hVO : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hVA : (CryptoRegionV2.word pA 10 aW).Valid) (hVB : (CryptoRegionV2.word pB 10 bW).Valid)
    (hAl : raC.toNat % 2 = 0)
    (hBA : Fe2625Bnd (2 ^ 27) aW) (hBB : Fe2625Bnd (2 ^ 27) bW)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M) (hA0 : s.mach.data.regs.get .a0 = a0V)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr)
    (hA0e : a0e = pOut) (hA1e : a1e = pA) (hA2e : a2e = pB)
    (hRun : aluStepA0Check tr s.mach.data.regs pc0 (spBase + 1712#32) a0V c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_FE2625_MUL (spBase + 1712#32) c1 (raC, a0e, a1e, a2e)) :
    ∃ (s' : MmioState 32) (calW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pOut 10 outW).asSep ⋆
         (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr) ∧
      feVal outW % p25519 = feMul (feVal aW) (feVal bW) ∧
      Fe2625TightBound (fun i => outW i.val) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStepA0_curveAt tr hChk _ PC_FE2625_MUL _ c1 _ (hAt.reframe hMF) hA0 hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack (N := 428) (k := 224) (calW := calW) (by decide) (by decide) hVC
  rw [hSpEq, sep_rot4] at hM1
  obtain ⟨s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, hMod, hT⟩ :=
    fe2625_mul_wide env s1 ((CryptoRegionV2.word spBase (428 - 224) calW).asSep ⋆ fr)
      _ pOut pA pB _ outInit aW bW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      (((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO)).trans hA2e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVO hVA hVB hBA hBB hM1
  let calW' := fun i => if i < 428 - 224 then calW i else tW' (i - (428 - 224))
  refine ⟨s2, calW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hT⟩
  rw [← glue_top_stack calW tW' (N := 428) (k := 224) (by decide) (by have := hVC.2; omega),
      sep_rot4]; exact hM2

theorem dc_sq_red {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pOut pIn pScr pc0 : BitVec 32} {calW outInit inW scr0 scr1 : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (trSq trRed : List (BitVec 32 × Nat × Operation))
    (hChkSq : boot0CheckTrace trSq) (hChkRed : boot0CheckTrace trRed)
    (raSq raRed a0Sq a1Sq a0Red a1Red : BitVec 32) (c1 c2 : CurveCal12)
    (hVC : (CryptoRegionV2.word spBase 428 calW).Valid)
    (hVO : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hVI : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hVS : (CryptoRegionV2.word pScr 20 scr0).Valid)
    (hAlSq : raSq.toNat % 2 = 0) (hAlRed : raRed.toNat % 2 = 0)
    (hBI : Fe2625Bnd (2 ^ 27) inW)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆
      (CryptoRegionV2.word pScr 10 scr0).asSep ⋆
      (CryptoRegionV2.word (pScr + 40#32) 10 scr1).asSep ⋆ fr)
    (hA0Sq : a0Sq = pScr) (hA1Sq : a1Sq = pIn) (hA0Red : a0Red = pOut) (hA1Red : a1Red = pScr)
    (hRunSq : aluStepCheck trSq s.mach.data.regs pc0 (spBase + 1712#32) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      0x6001_05d2#32 (spBase + 1712#32) c1 (raSq, a0Sq, a1Sq))
    (hRunRed : ∀ rf, aluStepCheck trRed rf raSq (spBase + 1712#32) c1
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_REDUCE (spBase + 1712#32) c2 (raRed, a0Red, a1Red)) :
    ∃ (s' : MmioState 32) (calW' outW scr0' scr1' : Nat → BitVec 32),
      CurveAt env st0 s' raRed (spBase + 1712#32) c2
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pOut 10 outW).asSep ⋆
         (CryptoRegionV2.word pIn 10 inW).asSep ⋆
         (CryptoRegionV2.word pScr 10 scr0').asSep ⋆
         (CryptoRegionV2.word (pScr + 40#32) 10 scr1').asSep ⋆ fr) ∧
      feVal outW % p25519 = feSqr (feVal inW) ∧
      Fe2625TightBound (fun i => outW i.val) := by
  obtain ⟨scrW, hGlueS⟩ := word20_glue10 pScr scr0 scr1
  have hMF1 : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pScr 20 scrW).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆
      ((CryptoRegionV2.word pOut 10 outInit).asSep ⋆ fr) := by
    rw [hMF, ← hGlueS]; ac_rfl
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO1⟩ :=
    aluStep_curveAt trSq hChkSq _ 0x6001_05d2#32 _ c1 _ (hAt.reframe hMF1) hRunSq
  obtain ⟨_, hVT1, hSpT1, hSpEq1⟩ :=
    carve_top_stack (N := 428) (k := 68) (calW := calW) (by decide) (by decide) hVC
  rw [hSpEq1, sep_rot3] at hM1
  obtain ⟨s2, tW1', sqW, hB2, hL2, hPc2, hSp2, hC2, hM2, hLo, hHi, hLt63, hSqMod⟩ :=
    bao1xBoot0_fe2625_square_internal_correct env s1
      ((CryptoRegionV2.word spBase (428 - 68) calW).asSep ⋆
        ((CryptoRegionV2.word pOut 10 outInit).asSep ⋆ fr))
      _ pScr pIn _ scrW inW raSq hPc1 (hSp1.trans hSpT1.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO1)).trans hA0Sq)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO1)).trans hA1Sq)
      ((hR1 .ra).trans (congrArg Prod.fst hO1)) hAlSq hVT1 ⟨hVS.1, hVS.2⟩ hVI hBI hM1
  let calW1 := fun i => if i < 428 - 68 then calW i else tW1' (i - (428 - 68))
  have hAt2 : CurveAt env st0 s2 raSq (spBase + 1712#32) c1
      ((CryptoRegionV2.word spBase 428 calW1).asSep ⋆
       (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
       (CryptoRegionV2.word pScr 20 sqW).asSep ⋆
       ((CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr)) := by
    refine ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT1,
      (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩
    rw [← glue_top_stack calW tW1' (N := 428) (k := 68) (by decide) (by have := hVC.2; omega)]
    exact sep_ac (by ac_rfl) hM2
  obtain ⟨s3, _, ⟨⟨_, hB3⟩, hL3, hPc3, hSp3, hC3, hM3⟩, hR3, hO3⟩ :=
    aluStep_curveAt trRed hChkRed _ PC_FE2625_REDUCE _ c2 _ hAt2 (hRunRed s2.mach.data.regs)
  have hVC1 : (CryptoRegionV2.word spBase 428 calW1).Valid := ⟨hVC.1, hVC.2⟩
  obtain ⟨_, hVT2, hSpT2, hSpEq2⟩ :=
    carve_top_stack (N := 428) (k := 8) (calW := calW1) (by decide) (by decide) hVC1
  rw [hSpEq2, sep_rot3] at hM3
  obtain ⟨s4, tW2', outW, sqW', hB4, hL4, hPc4, hSp4, hC4, hM4, hRedMod, hTight⟩ :=
    fe2625_reduce_tight_v2 env s3
      ((CryptoRegionV2.word spBase (428 - 8) calW1).asSep ⋆
        ((CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr))
      _ pOut pScr raRed _ outInit sqW (dalekSqInternalSpec (fun i => inW i.val)) hPc3
      (hSp3.trans hSpT2.symm)
      (((hR3 .a0).trans (congrArg (fun x => x.2.1) hO3)).trans hA0Red)
      (((hR3 .a1).trans (congrArg (fun x => x.2.2) hO3)).trans hA1Red)
      ((hR3 .ra).trans (congrArg Prod.fst hO3)) hAlRed hVT2 hVO ⟨hVS.1, hVS.2⟩
      hLo hHi hLt63 hM3
  let calW' := fun i => if i < 428 - 8 then calW1 i else tW2' (i - (428 - 8))
  refine ⟨s4, calW', outW, sqW', fun i => sqW' (10 + i),
    ⟨⟨_, hB3.trans hB4⟩, hL4.trans hL3, hPc4, hSp4.trans hSpT2,
      (cal12_eq_of_curveCalleeRegs hC4).trans hC3, ?_⟩,
    hRedMod.trans hSqMod, hTight⟩
  rw [← glue_top_stack calW1 tW2' (N := 428) (k := 8) (by decide) (by have := hVC.2; omega)]
  rw [word20_split10 pScr sqW'] at hM4
  exact sep_ac (by ac_rfl) hM4

theorem dc_memcpy {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pDst pSrc pc0 a0V : BitVec 32} {calW dstInit srcW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 1712 < 2 ^ 32)
    (hDstAl : pDst.toNat % 4 = 0) (hDstWrap : pDst.toNat + 40 < 2 ^ 32)
    (hSrcAl : pSrc.toNat % 4 = 0) (hSrcWrap : pSrc.toNat + 40 < 2 ^ 32)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M) (hA0 : s.mach.data.regs.get .a0 = a0V)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pDst 10 dstInit).asSep ⋆ (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ fr)
    (hA0e : a0e = pDst) (hA1e : a1e = pSrc)
    (hRun : aluStepA0Check tr s.mach.data.regs pc0 (spBase + 1712#32) a0V c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_MEMCPY (spBase + 1712#32) c1 (raC, a0e, a1e, 40#32)) :
    ∃ (s' : MmioState 32) (calW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pDst 10 srcW).asSep ⋆
         (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ fr) := by
  have hVC : (CryptoRegionV2.word spBase 428 calW).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStepA0_curveAt tr hChk _ PC_MEMCPY _ c1 _ (hAt.reframe hMF) hA0 hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack (N := 428) (k := 4) (calW := calW) (by decide) (by decide) hVC
  have hTopWrap : (spBase + BitVec.ofNat 32 (4 * (428 - 4))).toNat + 16 < 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 * (428 - 4) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', hB2, hL2, hPc2, _, hSp2, hC2, hM2⟩ :=
    bao1xBoot0_memcpy_aligned_correct env s1
      ((CryptoRegionV2.word spBase (428 - 4) calW).asSep ⋆ fr)
      _ pDst pSrc raC 10 _ dstInit srcW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl (by decide)
      hVT.1 hTopWrap hDstAl hDstWrap hSrcAl hSrcWrap hM1
  let calW' := fun i => if i < 428 - 4 then calW i else tW' (i - (428 - 4))
  refine ⟨s2, calW', ⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩
  rw [← glue_top_stack calW tW' (N := 428) (k := 4) (by decide) (by omega), sep_rot3]; exact hM2

theorem dc_memcpy40 {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pDst pSrc pc0 : BitVec 32} {calW dstInit srcW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 1712 < 2 ^ 32)
    (hDstAl : pDst.toNat % 4 = 0) (hDstWrap : pDst.toNat + 160 < 2 ^ 32)
    (hSrcAl : pSrc.toNat % 4 = 0) (hSrcWrap : pSrc.toNat + 160 < 2 ^ 32)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pDst 40 dstInit).asSep ⋆ (CryptoRegionV2.word pSrc 40 srcW).asSep ⋆ fr)
    (hA0e : a0e = pDst) (hA1e : a1e = pSrc)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spBase + 1712#32) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_MEMCPY (spBase + 1712#32) c1 (raC, a0e, a1e, 160#32)) :
    ∃ (s' : MmioState 32) (calW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pDst 40 srcW).asSep ⋆
         (CryptoRegionV2.word pSrc 40 srcW).asSep ⋆ fr) := by
  have hVC : (CryptoRegionV2.word spBase 428 calW).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_MEMCPY _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack (N := 428) (k := 4) (calW := calW) (by decide) (by decide) hVC
  have hTopWrap : (spBase + BitVec.ofNat 32 (4 * (428 - 4))).toNat + 16 < 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 * (428 - 4) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', hB2, hL2, hPc2, _, hSp2, hC2, hM2⟩ :=
    bao1xBoot0_memcpy_aligned_correct env s1
      ((CryptoRegionV2.word spBase (428 - 4) calW).asSep ⋆ fr)
      _ pDst pSrc raC 40 _ dstInit srcW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl (by decide)
      hVT.1 hTopWrap hDstAl hDstWrap hSrcAl hSrcWrap hM1
  let calW' := fun i => if i < 428 - 4 then calW i else tW' (i - (428 - 4))
  refine ⟨s2, calW', ⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩
  rw [← glue_top_stack calW tW' (N := 428) (k := 4) (by decide) (by omega), sep_rot3]; exact hM2

theorem dc_sub_assign {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pA pB pc0 : BitVec 32} {calW aW bW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 1712 < 2 ^ 32)
    (hVA : (CryptoRegionV2.word pA 10 aW).Valid) (hANoWrap : pA.toNat + 40 < 2 ^ 32)
    (hVB : (CryptoRegionV2.word pB 10 bW).Valid) (hAl : raC.toNat % 2 = 0)
    (hBA : Fe2625Bnd (2 ^ 27) aW) (hBB : Fe2625Bnd (2 ^ 27) bW)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr)
    (hA0e : a0e = pA) (hA1e : a1e = pB)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spBase + 1712#32) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_SUB_ASSIGN (spBase + 1712#32) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (calW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pA 10 outW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr) ∧
      feVal outW % p25519 = feSub (feVal aW) (feVal bW) ∧
      Fe2625TightBound (fun i => outW i.val) := by
  have hVC : (CryptoRegionV2.word spBase 428 calW).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_FE2625_SUB_ASSIGN _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack (N := 428) (k := 44) (calW := calW) (by decide) (by decide) hVC
  have hTopWrap : (spBase + BitVec.ofNat 32 (4 * (428 - 44))).toNat + 176 < 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 4 * (428 - 44) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, hMod, hT⟩ :=
    fe2625_sub_assign_v2 env s1 ((CryptoRegionV2.word spBase (428 - 44) calW).asSep ⋆ fr)
      _ pA pB raC _ aW bW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVA hVB hANoWrap hTopWrap hBA hBB hM1
  let calW' := fun i => if i < 428 - 44 then calW i else tW' (i - (428 - 44))
  refine ⟨s2, calW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hT⟩
  rw [← glue_top_stack calW tW' (N := 428) (k := 44) (by decide) (by omega), sep_rot3]; exact hM2

theorem dc_neg {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pA pc0 a0V : BitVec 32} {calW aW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e : BitVec 32) (c1 : CurveCal12)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 1712 < 2 ^ 32)
    (hVA : (CryptoRegionV2.word pA 10 aW).Valid) (hANoWrap : pA.toNat + 40 < 2 ^ 32)
    (hAl : raC.toNat % 2 = 0) (hBA : Fe2625Bnd (2 ^ 27) aW)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M) (hA0 : s.mach.data.regs.get .a0 = a0V)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ fr) (hA0e : a0e = pA)
    (hRun : aluStepA0Check tr s.mach.data.regs pc0 (spBase + 1712#32) a0V c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval))
      PC_FE2625_NEG (spBase + 1712#32) c1 (raC, a0e)) :
    ∃ (s' : MmioState 32) (calW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pA 10 outW).asSep ⋆ fr) ∧
      feVal outW % p25519 = feNeg (feVal aW) ∧ Fe2625TightBound (fun i => outW i.val) := by
  have hVC : (CryptoRegionV2.word spBase 428 calW).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStepA0_curveAt tr hChk _ PC_FE2625_NEG _ c1 _ (hAt.reframe hMF) hA0 hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack (N := 428) (k := 40) (calW := calW) (by decide) (by decide) hVC
  have hTopWrap : (spBase + BitVec.ofNat 32 (4 * (428 - 40))).toNat + 160 < 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 4 * (428 - 40) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [hSpEq, sep_rot2] at hM1
  obtain ⟨_, s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, hMod, hT⟩ :=
    fe2625_neg_v2 env s1 ((CryptoRegionV2.word spBase (428 - 40) calW).asSep ⋆ fr)
      _ pA raC _ aW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg Prod.snd hO)).trans hA0e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVA hANoWrap hTopWrap hBA hM1
  let calW' := fun i => if i < 428 - 40 then calW i else tW' (i - (428 - 40))
  refine ⟨s2, calW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hT⟩
  rw [← glue_top_stack calW tW' (N := 428) (k := 40) (by decide) (by omega), sep_rot2]; exact hM2

theorem dc_ct_assign {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pDst pSrc pc0 a0V choice : BitVec 32} {calW dstW srcW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e a2e : BitVec 32) (c1 : CurveCal12)
    (hVC : (CryptoRegionV2.word spBase 428 calW).Valid)
    (hVD : (CryptoRegionV2.word pDst 10 dstW).Valid)
    (hVS : (CryptoRegionV2.word pSrc 10 srcW).Valid)
    (hChoice : choice = 0#32 ∨ choice = 1#32) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M) (hA0 : s.mach.data.regs.get .a0 = a0V)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pDst 10 dstW).asSep ⋆ (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ fr)
    (hA0e : a0e = pDst) (hA1e : a1e = pSrc) (hA2e : a2e = choice)
    (hRun : aluStepA0Check tr s.mach.data.regs pc0 (spBase + 1712#32) a0V c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_FE2625_CT_ASSIGN (spBase + 1712#32) c1 (raC, a0e, a1e, a2e)) :
    ∃ (s' : MmioState 32) (calW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pDst 10 (if choice = 1#32 then srcW else dstW)).asSep ⋆
         (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ fr) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStepA0_curveAt tr hChk _ PC_FE2625_CT_ASSIGN _ c1 _ (hAt.reframe hMF) hA0 hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack (N := 428) (k := 12) (calW := calW) (by decide) (by decide) hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨s2, tW', hB2, hL2, hPc2, hSp2, hC2, hM2⟩ :=
    fe2625_ct_assign_v2 env s1 ((CryptoRegionV2.word spBase (428 - 12) calW).asSep ⋆ fr)
      _ pDst pSrc choice raC _ dstW srcW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      (((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO)).trans hA2e)
      hChoice ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVD hVS hM1
  let calW' := fun i => if i < 428 - 12 then calW i else tW' (i - (428 - 12))
  refine ⟨s2, calW', ⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩
  rw [← glue_top_stack calW tW' (N := 428) (k := 12) (by decide) (by have := hVC.2; omega),
      sep_rot3]; exact hM2

theorem dc_ct_eq {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pA pB pc0 : BitVec 32} {calW aW bW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hVC : (CryptoRegionV2.word spBase 428 calW).Valid)
    (hVA : (CryptoRegionV2.word pA 10 aW).Valid) (hVB : (CryptoRegionV2.word pB 10 bW).Valid)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr)
    (hA0e : a0e = pA) (hA1e : a1e = pB)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spBase + 1712#32) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_CT_EQ (spBase + 1712#32) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (calW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr) ∧
      s'.mach.data.regs.get .a0 =
        (if feVal aW % p25519 = feVal bW % p25519 then 1#32 else 0#32) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_FE2625_CT_EQ _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack (N := 428) (k := 64) (calW := calW) (by decide) (by decide) hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨s2, tB', hB2, hL2, hPc2, hSp2, hA0_2, hC2, hM2⟩ :=
    bao1xBoot0_fe2625_ct_eq_correct env s1
      ((CryptoRegionV2.word spBase (428 - 64) calW).asSep ⋆ fr)
      _ pA pB raC _ aW bW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVA hVB hM1
  rw [byteRegionV2_eq_wordRegionV2 _ 64 tB'] at hM2
  let calW' := fun i => if i < 428 - 64 then calW i else bytesWord tB' (i - (428 - 64))
  refine ⟨s2, calW', ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hA0_2⟩
  rw [← glue_top_stack calW (bytesWord tB') (N := 428) (k := 64) (by decide)
      (by have := hVC.2; omega), sep_rot3]; exact hM2

theorem dc_pow22501 {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pOut pIn pc0 : BitVec 32} {calW out0Init out1Init inW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hVC : (CryptoRegionV2.word spBase 428 calW).Valid)
    (hOutAl : pOut.toNat % 4 = 0) (hOutNoWrap : pOut.toNat + 80 < 2 ^ 32)
    (hVI : (CryptoRegionV2.word pIn 10 inW).Valid) (hInT : Fe2625TightBound (fun i => inW i.val))
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pOut 10 out0Init).asSep ⋆
      (CryptoRegionV2.word (pOut + 40#32) 10 out1Init).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr)
    (hA0e : a0e = pOut) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spBase + 1712#32) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_POW22501 (spBase + 1712#32) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (calW' out0 out1 : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pOut 10 out0).asSep ⋆
         (CryptoRegionV2.word (pOut + 40#32) 10 out1).asSep ⋆
         (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr) ∧
      feVal out0 % p25519 = fePow250m1 (feVal inW) ∧
      Fe2625TightBound (fun i => out0 i.val) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_FE2625_POW22501 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, s2, calW', out0, out1, hB2, hL2, hPc2, hSp2, hC2, hM2, hM0, _, hT0, _⟩ :=
    bao1xBoot0_fe2625_pow22501_correct env s1 fr spBase pOut pIn raC calW out0Init out1Init inW
      hPc1 hSp1 (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVC hOutAl hOutNoWrap hVI hInT hM1
  exact ⟨s2, calW', out0, out1, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, hM2⟩,
    by unfold feVal; rw [hM0, fePow250m1_eq_pow], hT0⟩

theorem dc_pow2k {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pOut pIn pc0 : BitVec 32} {calW outInit inW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hVC : (CryptoRegionV2.word spBase 428 calW).Valid)
    (hOutAl : pOut.toNat % 4 = 0) (hOutNoWrap : pOut.toNat + 40 < 2 ^ 32)
    (hVI : (CryptoRegionV2.word pIn 10 inW).Valid) (hInT : Fe2625TightBound (fun i => inW i.val))
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr)
    (hA0e : a0e = pOut) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spBase + 1712#32) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_FE2625_POW2K (spBase + 1712#32) c1 (raC, a0e, a1e, 2#32)) :
    ∃ (s' : MmioState 32) (calW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word pOut 10 outW).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr) ∧
      feVal outW % p25519 = (feVal inW) ^ (2 ^ 2) % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_FE2625_POW2K _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack (N := 428) (k := 104) (calW := calW) (by decide) (by decide) hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, hMod, hT⟩ :=
    bao1xBoot0_fe2625_pow2k_correct env s1
      ((CryptoRegionV2.word spBase (428 - 104) calW).asSep ⋆ fr)
      _ pOut pIn raC 2 _ outInit inW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl (by decide) (by decide)
      hVT hOutAl hOutNoWrap hVI hInT hM1
  let calW' := fun i => if i < 428 - 104 then calW i else tW' (i - (428 - 104))
  refine ⟨s2, calW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hT⟩
  rw [← glue_top_stack calW tW' (N := 428) (k := 104) (by decide) (by have := hVC.2; omega),
      sep_rot3]; exact hM2

private theorem sep_rot1 (A B C : Mem 32 → Prop) : (A ⋆ B) ⋆ C = B ⋆ (A ⋆ C) := by ac_rfl

theorem dc_subtle_bb {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase pc0 x : BitVec 32} {calW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e : BitVec 32) (c1 : CurveCal12)
    (hVC : (CryptoRegionV2.word spBase 428 calW).Valid) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spBase + 1712#32) c0 M)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆ fr) (hA0e : a0e = x)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spBase + 1712#32) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval))
      PC_SUBTLE_BLACK_BOX (spBase + 1712#32) c1 (raC, a0e)) :
    ∃ (s' : MmioState 32) (calW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spBase + 1712#32) c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆ fr) ∧
      s'.mach.data.regs.get .a0 = x &&& 0xff#32 := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_SUBTLE_BLACK_BOX _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack (N := 428) (k := 4) (calW := calW) (by decide) (by decide) hVC
  rw [hSpEq, wordRegionV2_eq_byteRegionV2 _ 4, sep_rot1] at hM1
  have hVB : (CryptoRegionV2.byte (spBase + BitVec.ofNat 32 (4 * (428 - 4))) 16
      (wordBytes (fun i => calW (428 - 4 + i)))).Valid := hVT.2
  obtain ⟨s2, tB', hB2, hL2, hPc2, hSp2, hA0_2, hC2, hM2⟩ :=
    subtle_black_box_framed env s1 ((CryptoRegionV2.word spBase (428 - 4) calW).asSep ⋆ fr)
      _ _ x raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg Prod.snd hO)).trans hA0e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVB hM1
  obtain ⟨tW', hTB⟩ := byte16_to_word4 _ tB'
  rw [hTB] at hM2
  let calW' := fun i => if i < 428 - 4 then calW i else tW' (i - (428 - 4))
  refine ⟨s2, calW', ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hA0_2⟩
  rw [← glue_top_stack calW tW' (N := 428) (k := 4) (by decide) (by have := hVC.2; omega),
      sep_rot1]; exact hM2

private noncomputable def tr_dc_tb : List (BitVec 32 × Nat × Operation) := [
  (0x60011572#32, 2, .ADDI .a0 .sp (.int64 88)), (0x60011574#32, 2, .ADDI .a1 .sp (.int64 532)),
  (0x60011576#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x6001157a#32, 4, .JALR .ra .ra (.int64 (-1106)))]
private noncomputable def tr_dc_par : List (BitVec 32 × Nat × Operation) := [
  (0x6001157e#32, 4, .LBU .a0 ⟨.sp, (.int64 88)⟩), (0x60011582#32, 2, .ANDI .a0 .a0 (.int64 1)),
  (0x60011584#32, 4, .AUIPC .ra (.int64 0xffffd)),
  (0x60011588#32, 4, .JALR .ra .ra (.int64 (-1628)))]
private theorem chk_dc_tb : boot0CheckTrace tr_dc_tb := by decide
private theorem chk_dc_par : boot0CheckTrace tr_dc_par := by decide

/-- Combined `fe2625_to_bytes(sp+88, sp+532)` + `LBU a0, 88(sp); ANDI a0, 1` + `subtle_black_box`
(`0x6001_1572..0x6001_158c`), returning `a0 = if (feVal rW % p25519) % 2 = 1 then 1#32 else 0`. -/
theorem dc_to_bytes_parity {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase : BitVec 32} {calW s88Init rW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hAt : CurveAt env st0 s 0x60011572#32 (spBase + 1712#32) c0 M)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88Init).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 532#32) 10 rW).asSep ⋆ fr) :
    ∃ (s' : MmioState 32) (calW' s88' : Nat → BitVec 32),
      CurveAt env st0 s' 0x6001158c#32 (spBase + 1712#32) c0
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88').asSep ⋆
         (CryptoRegionV2.word (spBase + 1712#32 + 532#32) 10 rW).asSep ⋆ fr) ∧
      s'.mach.data.regs.get .a0 =
        (if (feVal rW % p25519) % 2 = 1 then 1#32 else 0#32) := by
  let spF := spBase + 1712#32
  have hVC : (CryptoRegionV2.word spBase 428 calW).Valid := ⟨hSpAl, by omega⟩
  have hV88 := (slot_valid hSpAl hSpWrap 88 10 s88Init (by decide) (by decide)).1
  have hV532 := (slot_valid hSpAl hSpWrap 532 10 rW (by decide) (by decide)).1
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO1⟩ :=
    aluStep_curveAt tr_dc_tb chk_dc_tb
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_TO_BYTES spF c0 (0x6001157e#32, spF + 88#32, spF + 532#32)
      (hAt.reframe hMF) rfl
  obtain ⟨_, hVT1, hSpT1, hSpEq1⟩ :=
    carve_top_stack (N := 428) (k := 40) (calW := calW) (by decide) (by decide) hVC
  have hVB32 : (CryptoRegionV2.byte (spF + 88#32) 32 (wordBytes s88Init)).Valid := by
    dsimp only [CryptoRegionV2.Valid, spF]; have := hV88.2; omega
  rw [hSpEq1, word10_split_b32_2 (spF + 88#32) s88Init] at hM1
  let pC0 := (CryptoRegionV2.word spBase (428 - 40) calW).asSep
  let pT1 := (CryptoRegionV2.word (spBase + BitVec.ofNat 32 (4 * (428 - 40))) 40
    (fun i => calW (428 - 40 + i))).asSep
  let pB32i := (CryptoRegionV2.byte (spF + 88#32) 32 (wordBytes s88Init)).asSep
  let pW2 := (CryptoRegionV2.word (spF + 88#32 + 32#32) 2 (fun i => s88Init (8 + i))).asSep
  let pR := (CryptoRegionV2.word (spF + 532#32) 10 rW).asSep
  have hM1' : s1.mach.data.dmem =⋆ pT1 ⋆ pB32i ⋆ pR ⋆ (pC0 ⋆ pW2 ⋆ fr) := by
    change s1.mach.data.dmem =⋆ (pC0 ⋆ pT1) ⋆ (pB32i ⋆ pW2) ⋆ pR ⋆ fr at hM1
    exact sep_ac (by ac_rfl) hM1
  obtain ⟨s2, tW1', outB, hB2, hL2, hPc2, hSp2, hC2, hM2, hLeB, _⟩ :=
    bao1xBoot0_fe2625_to_bytes_correct env s1 (pC0 ⋆ pW2 ⋆ fr)
      _ (spF + 88#32) (spF + 532#32) 0x6001157e#32 _ rW (wordBytes s88Init)
      hPc1 (hSp1.trans hSpT1.symm)
      ((hR1 .a0).trans (congrArg (fun x => x.2.1) hO1))
      ((hR1 .a1).trans (congrArg (fun x => x.2.2) hO1))
      ((hR1 .ra).trans (congrArg Prod.fst hO1)) (by decide) hVT1 hVB32 hV532 hM1'
  let calW1 := fun i => if i < 428 - 40 then calW i else tW1' (i - (428 - 40))
  let pCal1 := (CryptoRegionV2.word spBase 428 calW1).asSep
  let pOutB := (CryptoRegionV2.byte (spF + 88#32) 32 outB).asSep
  have hM2' : s2.mach.data.dmem =⋆ pOutB ⋆ (pCal1 ⋆ pW2 ⋆ pR ⋆ fr) := by
    have hG :=
      glue_top_stack (spCal := spBase) calW tW1' (N := 428) (k := 40) (by decide) (by omega)
    dsimp only [pCal1]; rw [← hG]
    let pT1' := (CryptoRegionV2.word (spBase + BitVec.ofNat 32 (4 * (428 - 40))) 40 tW1').asSep
    change s2.mach.data.dmem =⋆ pT1' ⋆ pOutB ⋆ pR ⋆ (pC0 ⋆ pW2 ⋆ fr) at hM2
    change s2.mach.data.dmem =⋆ pOutB ⋆ ((pC0 ⋆ pT1') ⋆ pW2 ⋆ pR ⋆ fr)
    exact sep_ac (by ac_rfl) hM2
  let mPar : CryptoMemV2 :=
    ⟨.byte (spF + 88#32) 32 outB, .empty, .empty, .empty, .empty, .empty⟩
  let rPar : CryptoRegsV2 := mkCryptoRegsV2 s2.mach.data.regs
    [(.sp, .ptr 0 (spF + 88#32) (-88#32))]
  have hAgPar : rPar.agrees mPar s2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, (hSp2.trans hSpT1).trans (by
      dsimp only [RVal.eval, spF]
      rw [BitVec.add_assoc, show (88#32 + (-88#32) : BitVec 32) = 0#32 from rfl,
          BitVec.add_zero]), rfl⟩
  have hMPar : mPar.Matches (pCal1 ⋆ pW2 ⋆ pR ⋆ fr) s2.mach.data.dmem :=
    cryptoMemV2_mk1_matches hVB32 hM2'
  obtain ⟨cs3, s3, hT3, hB3, hL3, hPc3, hR3, hM3⟩ :=
    run_mc_exact env tr_dc_par chk_dc_par hPc2 hAgPar hMPar PC_SUBTLE_BLACK_BOX mPar rfl
  have hEq3 := Option.some.inj hT3
  have hParEq : ((outB 0).toBitVec.zeroExtend 32 &&& 1#32) =
      if (feVal rW % p25519) % 2 = 1 then 1#32 else 0#32 :=
    u8_bit0_of_leBytesToNat outB (feVal rW % p25519) hLeB
  have hVC1 : (CryptoRegionV2.word spBase 428 calW1).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVT2, hSpT2, hSpEq2⟩ :=
    carve_top_stack (N := 428) (k := 4) (calW := calW1) (by decide) (by decide) hVC1
  have hM3Sep := (cryptoMemV2_mk1_unmatch hM3).2
  dsimp only [pCal1] at hM3Sep; rw [hSpEq2, wordRegionV2_eq_byteRegionV2 _ 4] at hM3Sep
  let pC1 := (CryptoRegionV2.word spBase (428 - 4) calW1).asSep
  let pT2 := (CryptoRegionV2.byte (spBase + BitVec.ofNat 32 (4 * (428 - 4))) 16
    (wordBytes (fun i => calW1 (428 - 4 + i)))).asSep
  have hM3B : s3.mach.data.dmem =⋆ pT2 ⋆ (pC1 ⋆ pOutB ⋆ pW2 ⋆ pR ⋆ fr) := by
    change s3.mach.data.dmem =⋆ pOutB ⋆ ((pC1 ⋆ pT2) ⋆ pW2 ⋆ pR ⋆ fr) at hM3Sep
    exact sep_ac (by ac_rfl) hM3Sep
  have hSp3 : s3.mach.data.regs.get .sp = spF :=
    (evAg hR3 .sp (v := (spF + 88#32) + (-88#32)) (by rw [← hEq3]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp)
  obtain ⟨s4, tB2', hB4, hL4, hPc4, hSp4, hA0_4, hC4, hM4⟩ :=
    subtle_black_box_framed env s3 (pC1 ⋆ pOutB ⋆ pW2 ⋆ pR ⋆ fr)
      _ _ (if (feVal rW % p25519) % 2 = 1 then 1#32 else 0#32) 0x6001158c#32
      hPc3 (hSp3.trans hSpT2.symm)
      ((evAg hR3 .a0 (v := (outB 0).toBitVec.zeroExtend 32 &&& 1#32)
        (by rw [← hEq3]; try rfl)).trans hParEq)
      (evAg hR3 .ra (by rw [← hEq3]; try rfl)) (by decide) hVT2.2 hM3B
  obtain ⟨tW2', hTB2⟩ := byte16_to_word4 _ tB2'
  obtain ⟨s88', hGlue88⟩ := word10_glue_b32_2 (spF + 88#32) outB (fun i => s88Init (8 + i))
  let calW' := fun i => if i < 428 - 4 then calW1 i else tW2' (i - (428 - 4))
  refine ⟨s4, calW', s88', ⟨⟨_, ((hB1.trans hB2).trans hB3).trans hB4⟩,
    hL4.trans (hL3.trans (hL2.trans hL1)), hPc4, hSp4.trans hSpT2,
    (cal12_eq_of_curveCalleeRegs hC4).trans ((c12Ag hR3 (by rw [← hEq3]; try rfl)).trans
      ((cal12_eq_of_curveCalleeRegs hC2).trans hC1)), ?_⟩,
    hA0_4.trans (by split <;> rfl)⟩
  rw [hTB2] at hM4
  rw [← glue_top_stack calW1 tW2' (N := 428) (k := 4) (by decide) (by omega), ← hGlue88]
  let pT2' := (CryptoRegionV2.word (spBase + BitVec.ofNat 32 (4 * (428 - 4))) 4 tW2').asSep
  change s4.mach.data.dmem =⋆ pT2' ⋆ (pC1 ⋆ pOutB ⋆ pW2 ⋆ pR ⋆ fr) at hM4
  change s4.mach.data.dmem =⋆ (pC1 ⋆ pT2') ⋆ (pOutB ⋆ pW2) ⋆ pR ⋆ fr
  exact sep_ac (by ac_rfl) hM4

private noncomputable def tr_dc_un1 : List (BitVec 32 × Nat × Operation) := [
  (0x600115c8#32, 4, .ANDI .s1 .a0 (.int64 255)), (0x600115cc#32, 4, .ADDI .s0 .sp (.int64 331)),
  (0x600115d0#32, 2, .ADDI .a1 .sp (.int64 532)), (0x600115d2#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x600115d6#32, 2, .ADD .a0 .x0 .s0), (0x600115d8#32, 4, .AUIPC .ra (.int64 0x3)),
  (0x600115dc#32, 4, .JALR .ra .ra (.int64 (-2020)))]
private noncomputable def tr_dc_un2 : List (BitVec 32 × Nat × Operation) := [
  (0x600115e0#32, 2, .ADDI .a0 .sp (.int64 88)), (0x600115e2#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x600115e6#32, 2, .ADD .a1 .x0 .s0), (0x600115e8#32, 4, .AUIPC .ra (.int64 0x3)),
  (0x600115ec#32, 4, .JALR .ra .ra (.int64 (-2036)))]
private theorem chk_dc_un1 : boot0CheckTrace tr_dc_un1 := by decide
private theorem chk_dc_un2 : boot0CheckTrace tr_dc_un2 := by decide

/-- Unaligned 40-byte `memcpy` round-trip `sp+532 → sp+331 → sp+88` (`0x6001_15c8..0x6001_15f0`),
setting `s1 = a0 &&& 255#32`, `s0 = spF + 331#32`, and copying exact `rW` into `spF + 88#32`. -/
theorem dc_unaligned_rt {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase a0V : BitVec 32} {calW s88Init s328Init s368Init rW : Nat → BitVec 32}
    {c0 : CurveCal12} {M : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hAt : CurveAt env st0 s 0x600115c8#32 (spBase + 1712#32) c0 M)
    (hA0 : s.mach.data.regs.get .a0 = a0V)
    (hMF : M = (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88Init).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 328#32) 10 s328Init).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 368#32) 1 s368Init).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 532#32) 10 rW).asSep ⋆ fr) :
    let spF := spBase + 1712#32
    let c1 : CurveCal12 := { c0 with s0 := spF + 331#32, s1 := a0V &&& 255#32 }
    ∃ (s' : MmioState 32) (calW' s328' s368' : Nat → BitVec 32),
      CurveAt env st0 s' 0x600115f0#32 spF c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word (spF + 88#32) 10 rW).asSep ⋆
         (CryptoRegionV2.word (spF + 328#32) 10 s328').asSep ⋆
         (CryptoRegionV2.word (spF + 368#32) 1 s368').asSep ⋆
         (CryptoRegionV2.word (spF + 532#32) 10 rW).asSep ⋆ fr) := by
  intro spF c1
  have hVC : (CryptoRegionV2.word spBase 428 calW).Valid := ⟨hSpAl, by omega⟩
  have hS328 := slot_valid hSpAl hSpWrap 328 11 s328Init (by decide) (by decide)
  have hS532 := slot_valid hSpAl hSpWrap 532 10 rW (by decide) (by decide)
  have hS88 := slot_valid hSpAl hSpWrap 88 10 s88Init (by decide) (by decide)
  obtain ⟨st11, hG11⟩ := word11_glue_10_1 (spF + 328#32) s328Init s368Init
  rw [show spF + 328#32 + 40#32 = spF + 368#32 by rw [BitVec.add_assoc]; rfl] at hG11
  let pCal0 := (CryptoRegionV2.word spBase 428 calW).asSep
  let p88i := (CryptoRegionV2.word (spF + 88#32) 10 s88Init).asSep
  let pSt11 := (CryptoRegionV2.word (spF + 328#32) 11 st11).asSep
  let pR := (CryptoRegionV2.word (spF + 532#32) 10 rW).asSep
  have hMF1 : M = pCal0 ⋆ pSt11 ⋆ pR ⋆ (p88i ⋆ fr) := by
    rw [hMF]; dsimp only [pCal0, p88i, pSt11, pR]; rw [← hG11]
    let p328i := (CryptoRegionV2.word (spF + 328#32) 10 s328Init).asSep
    let p368i := (CryptoRegionV2.word (spF + 368#32) 1 s368Init).asSep
    change pCal0 ⋆ p88i ⋆ p328i ⋆ p368i ⋆ pR ⋆ fr = pCal0 ⋆ (p328i ⋆ p368i) ⋆ pR ⋆ (p88i ⋆ fr)
    ac_rfl
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO1⟩ :=
    aluStepA0_curveAt tr_dc_un1 chk_dc_un1
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_MEMCPY spF c1 (0x600115e0#32, 0#32 + (spF + 331#32), spF + 532#32, 40#32)
      (hAt.reframe hMF1) hA0 rfl
  obtain ⟨_, hVT1, hSpT1, hSpEq1⟩ :=
    carve_top_stack (N := 428) (k := 4) (calW := calW) (by decide) (by decide) hVC
  have hTopWrap : (spBase + BitVec.ofNat 32 (4 * (428 - 4))).toNat + 16 < 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 4 * (428 - 4) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [pCal0] at hM1; rw [hSpEq1, sep_rot3] at hM1
  obtain ⟨_, s2, tW1', stageW, hB2, hL2, hPc2, hSp2, hC2, hM2, hSh⟩ :=
    bao1xBoot0_memcpy_unaligned_40_to3 env s1
      ((CryptoRegionV2.word spBase (428 - 4) calW).asSep ⋆ (p88i ⋆ fr))
      _ (spF + 328#32) (spF + 532#32) 0x600115e0#32 _ st11 rW
      hPc1 (hSp1.trans hSpT1.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO1)).trans
        (by rw [BitVec.zero_add, BitVec.add_assoc spF]; rfl))
      ((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO1))
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO1))
      ((hR1 .ra).trans (congrArg Prod.fst hO1)) (by decide)
      hVT1.1 hTopWrap hS328.2.1 hS328.2.2 hS532.2.1 hS532.2.2 hM1
  let calW1 := fun i => if i < 428 - 4 then calW i else tW1' (i - (428 - 4))
  let pCal1 := (CryptoRegionV2.word spBase 428 calW1).asSep
  let pStg := (CryptoRegionV2.word (spF + 328#32) 11 stageW).asSep
  have hAt2 : CurveAt env st0 s2 0x600115e0#32 spF c1 (pCal1 ⋆ p88i ⋆ pStg ⋆ (pR ⋆ fr)) := by
    refine ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT1,
      (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩
    have hG := glue_top_stack (spCal := spBase) calW tW1' (N := 428) (k := 4) (by decide) (by omega)
    dsimp only [pCal1]; rw [← hG]
    let pC0 := (CryptoRegionV2.word spBase (428 - 4) calW).asSep
    let pT1' := (CryptoRegionV2.word (spBase + BitVec.ofNat 32 (4 * (428 - 4))) 4 tW1').asSep
    change s2.mach.data.dmem =⋆ pT1' ⋆ pStg ⋆ pR ⋆ (pC0 ⋆ (p88i ⋆ fr)) at hM2
    change s2.mach.data.dmem =⋆ (pC0 ⋆ pT1') ⋆ p88i ⋆ pStg ⋆ (pR ⋆ fr)
    exact sep_ac (by ac_rfl) hM2
  obtain ⟨s3, _, ⟨⟨_, hB3⟩, hL3, hPc3, hSp3, hC3, hM3⟩, hR3, hO3⟩ :=
    aluStep_curveAt tr_dc_un2 chk_dc_un2
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_MEMCPY spF c1 (0x600115f0#32, spF + 88#32, 0#32 + (spF + 331#32), 40#32) hAt2 rfl
  have hVC1 : (CryptoRegionV2.word spBase 428 calW1).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVT2, hSpT2, hSpEq2⟩ :=
    carve_top_stack (N := 428) (k := 4) (calW := calW1) (by decide) (by decide) hVC1
  dsimp only [pCal1] at hM3; rw [hSpEq2, sep_rot3] at hM3
  obtain ⟨_, s4, tW2', hB4, hL4, hPc4, hSp4, hC4, hM4⟩ :=
    bao1xBoot0_memcpy_unaligned_40_from3 env s3
      ((CryptoRegionV2.word spBase (428 - 4) calW1).asSep ⋆ (pR ⋆ fr))
      _ (spF + 88#32) (spF + 328#32) 0x600115f0#32 _ s88Init rW stageW hSh
      hPc3 (hSp3.trans hSpT2.symm)
      ((hR3 .a0).trans (congrArg (fun x => x.2.1) hO3))
      (((hR3 .a1).trans (congrArg (fun x => x.2.2.1) hO3)).trans
        (by rw [BitVec.zero_add, BitVec.add_assoc spF]; rfl))
      ((hR3 .a2).trans (congrArg (fun x => x.2.2.2) hO3))
      ((hR3 .ra).trans (congrArg Prod.fst hO3)) (by decide)
      hVT2.1 hTopWrap hS88.2.1 hS88.2.2 hS328.2.1 hS328.2.2 hM3
  let calW' := fun i => if i < 428 - 4 then calW1 i else tW2' (i - (428 - 4))
  refine ⟨s4, calW', stageW, fun i => stageW (10 + i),
    ⟨_, hB3.trans hB4⟩, hL4.trans hL3, hPc4, hSp4.trans hSpT2,
    (cal12_eq_of_curveCalleeRegs hC4).trans hC3, ?_⟩
  have hG2 := glue_top_stack (spCal := spBase) calW1 tW2' (N := 428) (k := 4) (by decide) (by omega)
  rw [← hG2]
  rw [word11_split_10_1 (spF + 328#32) stageW,
      show spF + 328#32 + 40#32 = spF + 368#32 by rw [BitVec.add_assoc]; rfl] at hM4
  let pC1 := (CryptoRegionV2.word spBase (428 - 4) calW1).asSep
  let pT2' := (CryptoRegionV2.word (spBase + BitVec.ofNat 32 (4 * (428 - 4))) 4 tW2').asSep
  let p88' := (CryptoRegionV2.word (spF + 88#32) 10 rW).asSep
  let p328' := (CryptoRegionV2.word (spF + 328#32) 10 stageW).asSep
  let p368' := (CryptoRegionV2.word (spF + 368#32) 1 (fun i => stageW (10 + i))).asSep
  change s4.mach.data.dmem =⋆ pT2' ⋆ p88' ⋆ (p328' ⋆ p368') ⋆ (pC1 ⋆ (pR ⋆ fr)) at hM4
  change s4.mach.data.dmem =⋆ (pC1 ⋆ pT2') ⋆ p88' ⋆ p328' ⋆ p368' ⋆ pR ⋆ fr
  exact sep_ac (by ac_rfl) hM4


/-! ## 3. Prologue + `from_bytes` + Initial `reduce` (`0x6001_1232..0x6001_13a8`) -/

private noncomputable def tr_dc_fb1 : List (BitVec 32 × Nat × Operation) := [
  (0x60011232#32, 4, .ADDI .sp .sp (.int64 (-736))),
  (0x60011236#32, 4, .SW .ra ⟨.sp, (.int64 732)⟩), (0x6001123a#32, 4, .SW .s0 ⟨.sp, (.int64 728)⟩),
  (0x6001123e#32, 4, .SW .s1 ⟨.sp, (.int64 724)⟩), (0x60011242#32, 4, .SW .s2 ⟨.sp, (.int64 720)⟩),
  (0x60011246#32, 4, .SW .s3 ⟨.sp, (.int64 716)⟩), (0x6001124a#32, 4, .SW .s4 ⟨.sp, (.int64 712)⟩),
  (0x6001124e#32, 4, .SW .s5 ⟨.sp, (.int64 708)⟩), (0x60011252#32, 4, .SW .s6 ⟨.sp, (.int64 704)⟩),
  (0x60011256#32, 4, .SW .s7 ⟨.sp, (.int64 700)⟩), (0x6001125a#32, 4, .SW .s8 ⟨.sp, (.int64 696)⟩),
  (0x6001125e#32, 4, .SW .s9 ⟨.sp, (.int64 692)⟩), (0x60011262#32, 2, .ADD .s2 .x0 .a0),
  (0x60011264#32, 4, .LBU .t2 ⟨.a1, (.int64 0)⟩), (0x60011268#32, 4, .LBU .t4 ⟨.a1, (.int64 1)⟩),
  (0x6001126c#32, 4, .LBU .t5 ⟨.a1, (.int64 2)⟩), (0x60011270#32, 4, .LBU .t6 ⟨.a1, (.int64 3)⟩),
  (0x60011274#32, 4, .LBU .s4 ⟨.a1, (.int64 4)⟩), (0x60011278#32, 4, .LBU .s5 ⟨.a1, (.int64 5)⟩),
  (0x6001127c#32, 4, .LBU .a6 ⟨.a1, (.int64 6)⟩), (0x60011280#32, 4, .LBU .a4 ⟨.a1, (.int64 7)⟩),
  (0x60011284#32, 4, .LBU .a5 ⟨.a1, (.int64 8)⟩), (0x60011288#32, 4, .LBU .a7 ⟨.a1, (.int64 9)⟩),
  (0x6001128c#32, 4, .LBU .t3 ⟨.a1, (.int64 10)⟩), (0x60011290#32, 4, .LBU .s3 ⟨.a1, (.int64 11)⟩),
  (0x60011294#32, 4, .LBU .t0 ⟨.a1, (.int64 12)⟩), (0x60011298#32, 4, .LBU .s6 ⟨.a1, (.int64 13)⟩),
  (0x6001129c#32, 4, .LBU .s7 ⟨.a1, (.int64 14)⟩), (0x600112a0#32, 4, .LBU .t1 ⟨.a1, (.int64 15)⟩),
  (0x600112a4#32, 4, .LBU .s1 ⟨.a1, (.int64 16)⟩), (0x600112a8#32, 4, .LBU .a2 ⟨.a1, (.int64 17)⟩),
  (0x600112ac#32, 4, .LBU .a3 ⟨.a1, (.int64 18)⟩), (0x600112b0#32, 4, .LBU .s0 ⟨.a1, (.int64 19)⟩),
  (0x600112b4#32, 2, .SLLI .t4 .t4 8), (0x600112b6#32, 2, .SLLI .t5 .t5 16),
  (0x600112b8#32, 2, .SLLI .t6 .t6 24), (0x600112ba#32, 2, .SLLI .s5 .s5 14),
  (0x600112bc#32, 2, .SLLI .s4 .s4 6), (0x600112be#32, 2, .SLLI .a5 .a5 13),
  (0x600112c0#32, 2, .SLLI .a4 .a4 5), (0x600112c2#32, 4, .OR .t2 .t4 .t2),
  (0x600112c6#32, 4, .OR .t4 .t5 .t6), (0x600112ca#32, 4, .OR .t5 .s5 .s4),
  (0x600112ce#32, 4, .OR .s4 .a5 .a4)]
private noncomputable def tr_dc_fb2 : List (BitVec 32 × Nat × Operation) := [
  (0x600112d2#32, 4, .LBU .a4 ⟨.a1, (.int64 20)⟩), (0x600112d6#32, 4, .LBU .a5 ⟨.a1, (.int64 21)⟩),
  (0x600112da#32, 4, .LBU .t6 ⟨.a1, (.int64 22)⟩), (0x600112de#32, 4, .LBU .a0 ⟨.a1, (.int64 23)⟩),
  (0x600112e2#32, 2, .SLLI .s3 .s3 11), (0x600112e4#32, 2, .SLLI .t3 .t3 3),
  (0x600112e6#32, 2, .SLLI .s7 .s7 10), (0x600112e8#32, 2, .SLLI .s6 .s6 2),
  (0x600112ea#32, 2, .SLLI .a2 .a2 8), (0x600112ec#32, 2, .SLLI .a3 .a3 16),
  (0x600112ee#32, 2, .SLLI .s0 .s0 24), (0x600112f0#32, 4, .OR .t3 .s3 .t3),
  (0x600112f4#32, 4, .OR .s3 .s7 .s6), (0x600112f8#32, 4, .OR .s6 .a2 .s1),
  (0x600112fc#32, 4, .OR .s8 .a3 .s0), (0x60011300#32, 4, .LBU .s0 ⟨.a1, (.int64 24)⟩),
  (0x60011304#32, 4, .LBU .s7 ⟨.a1, (.int64 25)⟩), (0x60011308#32, 4, .LBU .a2 ⟨.a1, (.int64 26)⟩),
  (0x6001130c#32, 4, .LBU .s1 ⟨.a1, (.int64 27)⟩), (0x60011310#32, 2, .SLLI .a5 .a5 15),
  (0x60011312#32, 2, .SLLI .a4 .a4 7), (0x60011314#32, 2, .SLLI .s0 .s0 13),
  (0x60011316#32, 2, .SLLI .a0 .a0 5), (0x60011318#32, 2, .SLLI .s1 .s1 12),
  (0x6001131a#32, 2, .SLLI .a2 .a2 4), (0x6001131c#32, 2, .OR .a4 .a4 .a5),
  (0x6001131e#32, 2, .OR .a0 .a0 .s0), (0x60011320#32, 4, .OR .s9 .s1 .a2),
  (0x60011324#32, 4, .LBU .a5 ⟨.a1, (.int64 30)⟩), (0x60011328#32, 4, .LBU .s0 ⟨.a1, (.int64 29)⟩),
  (0x6001132c#32, 4, .LBU .s1 ⟨.a1, (.int64 28)⟩), (0x60011330#32, 4, .LBU .s5 ⟨.a1, (.int64 31)⟩),
  (0x60011334#32, 2, .SLLI .a5 .a5 10), (0x60011336#32, 2, .SLLI .s0 .s0 2),
  (0x60011338#32, 2, .OR .a5 .a5 .s0)]
private noncomputable def tr_dc_fb3a : List (BitVec 32 × Nat × Operation) := [
  (0x6001133a#32, 4, .OR .a1 .t2 .t4), (0x6001133e#32, 2, .SLLI .a6 .a6 22),
  (0x60011340#32, 4, .OR .s0 .t5 .a6), (0x60011344#32, 2, .SLLI .a7 .a7 21),
  (0x60011346#32, 4, .OR .a3 .s4 .a7), (0x6001134a#32, 2, .SLLI .t0 .t0 19),
  (0x6001134c#32, 4, .OR .a2 .t3 .t0), (0x60011350#32, 2, .SLLI .t1 .t1 18),
  (0x60011352#32, 4, .OR .a6 .s3 .t1), (0x60011356#32, 4, .OR .a7 .s6 .s8),
  (0x6001135a#32, 2, .SLLI .t6 .t6 23), (0x6001135c#32, 4, .OR .a4 .a4 .t6),
  (0x60011360#32, 2, .SLLI .s7 .s7 21), (0x60011362#32, 4, .OR .a0 .a0 .s7),
  (0x60011366#32, 2, .SLLI .s1 .s1 20), (0x60011368#32, 4, .OR .t0 .s9 .s1),
  (0x6001136c#32, 4, .SLLI .s1 .s5 25), (0x60011370#32, 2, .SRLI .s1 .s1 7),
  (0x60011372#32, 2, .OR .a5 .a5 .s1)]
private noncomputable def tr_dc_fb3b : List (BitVec 32 × Nat × Operation) := [
  (0x60011374#32, 2, .SW .a1 ⟨.sp, (.int64 88)⟩), (0x60011376#32, 2, .SW .x0 ⟨.sp, (.int64 92)⟩),
  (0x60011378#32, 2, .SW .s0 ⟨.sp, (.int64 96)⟩), (0x6001137a#32, 2, .SW .x0 ⟨.sp, (.int64 100)⟩),
  (0x6001137c#32, 2, .SW .a3 ⟨.sp, (.int64 104)⟩), (0x6001137e#32, 2, .SW .x0 ⟨.sp, (.int64 108)⟩),
  (0x60011380#32, 2, .SW .a2 ⟨.sp, (.int64 112)⟩), (0x60011382#32, 2, .SW .x0 ⟨.sp, (.int64 116)⟩),
  (0x60011384#32, 2, .SW .a6 ⟨.sp, (.int64 120)⟩), (0x60011386#32, 2, .SW .x0 ⟨.sp, (.int64 124)⟩),
  (0x60011388#32, 2, .SW .a7 ⟨.sp, (.int64 128)⟩), (0x6001138a#32, 2, .SW .x0 ⟨.sp, (.int64 132)⟩),
  (0x6001138c#32, 2, .SW .a4 ⟨.sp, (.int64 136)⟩), (0x6001138e#32, 2, .SW .x0 ⟨.sp, (.int64 140)⟩),
  (0x60011390#32, 2, .SW .a0 ⟨.sp, (.int64 144)⟩), (0x60011392#32, 2, .SW .x0 ⟨.sp, (.int64 148)⟩),
  (0x60011394#32, 2, .SW .t0 ⟨.sp, (.int64 152)⟩), (0x60011396#32, 2, .SW .x0 ⟨.sp, (.int64 156)⟩),
  (0x60011398#32, 2, .SW .a5 ⟨.sp, (.int64 160)⟩), (0x6001139a#32, 2, .SW .x0 ⟨.sp, (.int64 164)⟩),
  (0x6001139c#32, 2, .ADDI .a0 .sp (.int64 248)), (0x6001139e#32, 2, .ADDI .a1 .sp (.int64 88)),
  (0x600113a0#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600113a4#32, 4, .JALR .ra .ra (.int64 (-122)))]

private theorem chk_dc_fb1 : boot0CheckTrace tr_dc_fb1 := by decide
private theorem chk_dc_fb2 : boot0CheckTrace tr_dc_fb2 := by decide
private theorem chk_dc_fb3a : boot0CheckTrace tr_dc_fb3a := by decide
private theorem chk_dc_fb3b : boot0CheckTrace tr_dc_fb3b := by decide

/-- Exact 11-word saved-register image stored at `spF + 692..736` by the prologue. -/
@[expose] def saved11Of (ra : BitVec 32) (c : CurveCal12) : Nat → BitVec 32
  | 0 => c.s9 | 1 => c.s8 | 2 => c.s7 | 3 => c.s6 | 4 => c.s5 | 5 => c.s4
  | 6 => c.s3 | 7 => c.s2 | 8 => c.s1 | 9 => c.s0 | _ => ra

private structure Fb1Ckpt where
  pc : BitVec 32
  sp : BitVec 32
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t0 : BitVec 32
  t1 : BitVec 32
  t2 : BitVec 32
  t3 : BitVec 32
  t4 : BitVec 32
  t5 : BitVec 32
  t6 : BitVec 32
  r0Meta : BitVec 32 × Nat × Bool
  sv0 : BitVec 32
  sv1 : BitVec 32
  sv2 : BitVec 32
  sv3 : BitVec 32
  sv4 : BitVec 32
  sv5 : BitVec 32
  sv6 : BitVec 32
  sv7 : BitVec 32
  sv8 : BitVec 32
  sv9 : BitVec 32
  sv10 : BitVec 32

private structure Fb2Ckpt where
  pc : BitVec 32
  sp : BitVec 32
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32
  a0 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t0 : BitVec 32
  t1 : BitVec 32
  t2 : BitVec 32
  t3 : BitVec 32
  t4 : BitVec 32
  t5 : BitVec 32
  t6 : BitVec 32

private structure Fb3aCkpt where
  pc : BitVec 32
  sp : BitVec 32
  a1 : BitVec 32
  s0 : BitVec 32
  a3 : BitVec 32
  a2 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  a4 : BitVec 32
  a0 : BitVec 32
  t0 : BitVec 32
  a5 : BitVec 32
  s2 : BitVec 32
  s5 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32
  s1 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32
  s8 : BitVec 32
  s9 : BitVec 32

private structure Fb3bCkpt where
  pc : BitVec 32
  sp : BitVec 32
  ra : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  cal : CurveCal12
  r0Meta : BitVec 32 × Nat × Bool
  l0 : BitVec 32
  l1 : BitVec 32
  l2 : BitVec 32
  l3 : BitVec 32
  l4 : BitVec 32
  l5 : BitVec 32
  l6 : BitVec 32
  l7 : BitVec 32
  l8 : BitVec 32
  l9 : BitVec 32
  hiZero : Bool

private theorem fin10_lo_hi_dc (w : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (h0 : w 0 = u64Lo (L 0)) (h1 : w 1 = u64Hi (L 0))
    (h2 : w 2 = u64Lo (L 1)) (h3 : w 3 = u64Hi (L 1))
    (h4 : w 4 = u64Lo (L 2)) (h5 : w 5 = u64Hi (L 2))
    (h6 : w 6 = u64Lo (L 3)) (h7 : w 7 = u64Hi (L 3))
    (h8 : w 8 = u64Lo (L 4)) (h9 : w 9 = u64Hi (L 4))
    (h10 : w 10 = u64Lo (L 5)) (h11 : w 11 = u64Hi (L 5))
    (h12 : w 12 = u64Lo (L 6)) (h13 : w 13 = u64Hi (L 6))
    (h14 : w 14 = u64Lo (L 7)) (h15 : w 15 = u64Hi (L 7))
    (h16 : w 16 = u64Lo (L 8)) (h17 : w 17 = u64Hi (L 8))
    (h18 : w 18 = u64Lo (L 9)) (h19 : w 19 = u64Hi (L 9)) :
    (∀ i : Fin 10, w (2 * i.val) = u64Lo (L i)) ∧
    (∀ i : Fin 10, w (2 * i.val + 1) = u64Hi (L i)) := by
  constructor <;> intro ⟨k, hk⟩
  · by_cases h : k = 0; · subst h; exact h0
    by_cases h : k = 1; · subst h; exact h2
    by_cases h : k = 2; · subst h; exact h4
    by_cases h : k = 3; · subst h; exact h6
    by_cases h : k = 4; · subst h; exact h8
    by_cases h : k = 5; · subst h; exact h10
    by_cases h : k = 6; · subst h; exact h12
    by_cases h : k = 7; · subst h; exact h14
    by_cases h : k = 8; · subst h; exact h16
    have : k = 9 := by omega
    subst this; exact h18
  · by_cases h : k = 0; · subst h; exact h1
    by_cases h : k = 1; · subst h; exact h3
    by_cases h : k = 2; · subst h; exact h5
    by_cases h : k = 3; · subst h; exact h7
    by_cases h : k = 4; · subst h; exact h9
    by_cases h : k = 5; · subst h; exact h11
    by_cases h : k = 6; · subst h; exact h13
    by_cases h : k = 7; · subst h; exact h15
    by_cases h : k = 8; · subst h; exact h17
    have : k = 9 := by omega
    subst this; exact h19

private theorem saved11_congr (w : Nat → BitVec 32) (ra : BitVec 32) (c : CurveCal12)
    (h0 : w 0 = c.s9) (h1 : w 1 = c.s8) (h2 : w 2 = c.s7) (h3 : w 3 = c.s6) (h4 : w 4 = c.s5)
    (h5 : w 5 = c.s4) (h6 : w 6 = c.s3) (h7 : w 7 = c.s2) (h8 : w 8 = c.s1) (h9 : w 9 = c.s0)
    (h10 : w 10 = ra) : ∀ i < 11, w i = saved11Of ra c i := by
  intro i hi
  by_cases h : i = 0; · subst h; exact h0
  by_cases h : i = 1; · subst h; exact h1
  by_cases h : i = 2; · subst h; exact h2
  by_cases h : i = 3; · subst h; exact h3
  by_cases h : i = 4; · subst h; exact h4
  by_cases h : i = 5; · subst h; exact h5
  by_cases h : i = 6; · subst h; exact h6
  by_cases h : i = 7; · subst h; exact h7
  by_cases h : i = 8; · subst h; exact h8
  by_cases h : i = 9; · subst h; exact h9
  have : i = 10 := by omega
  subst this; exact h10

/-- Prologue + `FieldElement2625::from_bytes` + `fe2625_reduce_tight_v2` (`0x6001_1232..13a8`):
saves `[s9..s0, ra]` into `spF + 692`, computes tight `yW` at `spF + 248`, keeps `s2 = outPtr`,
`s5 = (pk 31).toBitVec.zeroExtend 32`, `s10 = rf0.s10`, `s11 = rf0.s11`. -/
theorem dc_from_bytes_reduce (env : MmioEnv 32) (st : MmioState 32) (fr : Mem 32 → Prop)
    (spBase outPtr pkPtr ra : BitVec 32)
    (calW s88Init s128Init s248Init s692Init : Nat → BitVec 32) (pk : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_VERIFYING_KEY_NEW)
    (hSp : st.mach.data.regs.get .sp = spBase + 2448#32)
    (hA0 : st.mach.data.regs.get .a0 = outPtr) (hA1 : st.mach.data.regs.get .a1 = pkPtr)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hPkWrap : pkPtr.toNat + 32 ≤ 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 428 calW).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88Init).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 128#32) 10 s128Init).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 248#32) 10 s248Init).asSep ⋆
      (CryptoRegionV2.word (spBase + 1712#32 + 692#32) 11 s692Init).asSep ⋆
      (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆ fr) :
    let spF := spBase + 1712#32
    let cInit := cal12OfRf st.mach.data.regs
    ∃ (s' : MmioState 32) (calW' s88' s128' yW : Nat → BitVec 32) (c1 : CurveCal12),
      CurveAt env st s' 0x600113a8#32 spF c1
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word (spF + 88#32) 10 s88').asSep ⋆
         (CryptoRegionV2.word (spF + 128#32) 10 s128').asSep ⋆
         (CryptoRegionV2.word (spF + 248#32) 10 yW).asSep ⋆
         (CryptoRegionV2.word (spF + 692#32) 11 (saved11Of ra cInit)).asSep ⋆
         (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆ fr) ∧
      c1.s2 = outPtr ∧ c1.s5 = (pk 31).toBitVec.zeroExtend 32 ∧
      c1.s10 = cInit.s10 ∧ c1.s11 = cInit.s11 ∧
      feVal yW % p25519 = (leBytesToNat ((List.range 32).map pk) % 2 ^ 255) % p25519 ∧
      Fe2625TightBound (fun i => yW i.val) := by
  intro spF cInit
  let v (i : Nat) : BitVec 32 := (pk i).toBitVec.zeroExtend 32
  have hVC : (CryptoRegionV2.word spBase 428 calW).Valid := ⟨hSpAl, by omega⟩
  have hV692 := (slot_valid hSpAl hSpWrap 692 11 s692Init (by decide) (by decide)).1
  have hV88_20 := (slot_valid hSpAl hSpWrap 88 20 s88Init (by decide) (by decide)).1
  have hV248 := (slot_valid hSpAl hSpWrap 248 10 s248Init (by decide) (by decide)).1
  have hVPk : (CryptoRegionV2.byte pkPtr 32 pk).Valid := hPkWrap
  -- Stage 1: `tr_dc_fb1` (`0x60011232..0x600112d2`) using depth-2 `WordTree4` for 11 saved regs
  let pCal0 := (CryptoRegionV2.word spBase 428 calW).asSep
  let p88i := (CryptoRegionV2.word (spF + 88#32) 10 s88Init).asSep
  let p128i := (CryptoRegionV2.word (spF + 128#32) 10 s128Init).asSep
  let p248i := (CryptoRegionV2.word (spF + 248#32) 10 s248Init).asSep
  let p692i := (CryptoRegionV2.word (spF + 692#32) 11 s692Init).asSep
  let pPk := (CryptoRegionV2.byte pkPtr 32 pk).asSep
  let fr1 := pCal0 ⋆ p88i ⋆ p128i ⋆ p248i ⋆ fr
  let m0 : CryptoMemV2 :=
    ⟨.wordTree (spF + 692#32) 2 11 (WordTree4.ofFn 2 s692Init), .byte pkPtr 32 pk,
     .empty, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 (spF + 692#32) 44#32), (.a0, .val outPtr), (.a1, .ptr 1 pkPtr 0#32),
     (.ra, .val ra), (.s0, .val cInit.s0), (.s1, .val cInit.s1), (.s2, .val cInit.s2),
     (.s3, .val cInit.s3), (.s4, .val cInit.s4), (.s5, .val cInit.s5), (.s6, .val cInit.s6),
     (.s7, .val cInit.s7), (.s8, .val cInit.s8), (.s9, .val cInit.s9),
     (.s10, .val cInit.s10), (.s11, .val cInit.s11)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact ⟨by simp, hSp.trans (by
        dsimp only [RVal.eval, spF]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1.trans (BitVec.add_zero _).symm, rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
    all_goals exact ⟨by simp, rfl, trivial⟩
  have hM0 : m0.Matches fr1 st.mach.data.dmem := by
    refine cryptoMemV2_mk2_matches
      (r0 := .wordTree (spF + 692#32) 2 11 (WordTree4.ofFn 2 s692Init))
      (r1 := .byte pkPtr 32 pk) ⟨hV692.1, hV692.2, by decide, WordTree4.wf_ofFn 2 _⟩ hVPk ?_
    rw [← wordRegionV2_eq_wordTree (spF + 692#32) 2 11 s692Init (by decide)]
    change st.mach.data.dmem =⋆ pCal0 ⋆ p88i ⋆ p128i ⋆ p248i ⋆ p692i ⋆ pPk ⋆ fr at hMem
    change st.mach.data.dmem =⋆ p692i ⋆ pPk ⋆ fr1
    exact sep_ac (by dsimp only [fr1]; ac_rfl) hMem
  let get1 (cs : CryptoSymStateV2) :=
    match cs with
    | ⟨pc, rg, ⟨q0, q1, q2, q3, q4, q5⟩⟩ =>
      let w (k : Nat) := match q0 with | .wordTree _ 2 _ tr => tr.get 2 k | _ => 0#32
      let g (r : Reg) := (rg.get r).eval
      (Fb1Ckpt.mk pc (g .sp) (g .s0) (g .s1) (g .s2) (g .s3) (g .s4) (g .s5) (g .s6) (g .s7)
        (g .s8) (g .s9) (g .s10) (g .s11) (g .a1) (g .a2) (g .a3) (g .a4) (g .a5) (g .a6) (g .a7)
        (g .t0) (g .t1) (g .t2) (g .t3) (g .t4) (g .t5) (g .t6)
        (q0.base, q0.size, match q0 with | .wordTree _ 2 _ _ => true | _ => false)
        (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10), q1, q2, q3, q4, q5)
  let ck1 : Fb1Ckpt :=
    ⟨0x600112d2#32, spF + 692#32 + (44#32 + (-736#32)), v 19, v 16, 0#32 + outPtr, v 11,
     (v 8 <<< 13) ||| (v 7 <<< 5), v 5 <<< 14, v 13, v 14, cInit.s8, cInit.s9, cInit.s10, cInit.s11,
     pkPtr + 0#32, v 17, v 18, v 7 <<< 5, v 8 <<< 13, v 6, v 9, v 12, v 15,
     (v 1 <<< 8) ||| v 0, v 10, (v 2 <<< 16) ||| (v 3 <<< 24), (v 5 <<< 14) ||| (v 4 <<< 6),
     v 3 <<< 24, (spF + 692#32, 44, true),
     cInit.s9, cInit.s8, cInit.s7, cInit.s6, cInit.s5, cInit.s4, cInit.s3, cInit.s2, cInit.s1,
     cInit.s0, ra⟩
  obtain ⟨⟨_, rg1, ⟨q0, q1, q2, q3, q4, q5⟩⟩, s1, hB1, hL1, ⟨hPc1, hR1, hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_dc_fb1 chk_dc_fb1 ⟨PC_VERIFYING_KEY_NEW, r0, m0⟩ fr1 st
      get1 (ck1, .byte pkPtr 32 pk, .empty, .empty, .empty, .empty) ⟨hPc, hAg0, hM0⟩ rfl
  have hC1 := congrArg Prod.fst hCk1
  have hQ1 : q1 = .byte pkPtr 32 pk := congrArg (fun x => x.2.1) hCk1
  have hQ2 : q2 = .empty := congrArg (fun x => x.2.2.1) hCk1
  have hQ3 : q3 = .empty := congrArg (fun x => x.2.2.2.1) hCk1
  have hQ4 : q4 = .empty := congrArg (fun x => x.2.2.2.2.1) hCk1
  have hQ5 : q5 = .empty := congrArg (fun x => x.2.2.2.2.2) hCk1
  subst hQ1 hQ2 hQ3 hQ4 hQ5
  cases q0 with
  | empty | word _ _ _ | byte _ _ _ | rodata _ _ =>
    have hBad := congrArg (fun x => x.r0Meta.2.2) hC1; cases hBad
  | wordTree b0 d0 n0 tr1 =>
    cases d0 with | zero => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | succ d0 =>
    cases d0 with | zero => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | succ d0 =>
    cases d0 with | succ _ => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | zero =>
    have hb0 : b0 = spF + 692#32 := congrArg (fun x => x.r0Meta.1) hC1
    have hn0 : 4 * n0 = 44 := congrArg (fun x => x.r0Meta.2.1) hC1
    have hn11 : n0 = 11 := by omega
    subst b0; subst hn11
    have hD1 : s1.mach.data.dmem =⋆
        (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆
        ((CryptoRegionV2.word (spF + 692#32) 11 (saved11Of ra cInit)).asSep ⋆ fr1) := by
      have hSep := (cryptoMemV2_mk2_unmatch hM1).2.2
      change s1.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + 692#32) 11 (fun i => tr1.get 2 i)).asSep ⋆ pPk ⋆ fr1 at hSep
      rw [wordRegionV2_congr (spF + 692#32) 11 (fun i => tr1.get 2 i) (saved11Of ra cInit)
        (saved11_congr _ ra cInit (congrArg Fb1Ckpt.sv0 hC1) (congrArg Fb1Ckpt.sv1 hC1)
          (congrArg Fb1Ckpt.sv2 hC1) (congrArg Fb1Ckpt.sv3 hC1) (congrArg Fb1Ckpt.sv4 hC1)
          (congrArg Fb1Ckpt.sv5 hC1) (congrArg Fb1Ckpt.sv6 hC1) (congrArg Fb1Ckpt.sv7 hC1)
          (congrArg Fb1Ckpt.sv8 hC1) (congrArg Fb1Ckpt.sv9 hC1)
          (congrArg Fb1Ckpt.sv10 hC1))] at hSep
      exact sep_ac (sep_rot1 _ pPk fr1) hSep
    -- Stage 2: `tr_dc_fb2` (`0x600112d2..0x6001133a`), read-only on `pkPtr`
    have hSpF1 : spF + 692#32 + (44#32 + (-736#32)) = spF := by rw [BitVec.add_assoc]; simp
    let m1 : CryptoMemV2 := ⟨.byte pkPtr 32 pk, .empty, .empty, .empty, .empty, .empty⟩
    let fr2 := (CryptoRegionV2.word (spF + 692#32) 11 (saved11Of ra cInit)).asSep ⋆ fr1
    let r1 : CryptoRegsV2 := mkCryptoRegsV2 s1.mach.data.regs
      [(.sp, .val spF), (.a1, .ptr 0 pkPtr 0#32), (.s0, .val (v 19)), (.s1, .val (v 16)),
       (.s2, .val outPtr), (.s3, .val (v 11)), (.s4, .val ((v 8 <<< 13) ||| (v 7 <<< 5))),
       (.s6, .val (v 13)), (.s7, .val (v 14)), (.s10, .val cInit.s10), (.s11, .val cInit.s11),
       (.a2, .val (v 17)), (.a3, .val (v 18)), (.a6, .val (v 6)), (.a7, .val (v 9)),
       (.t0, .val (v 12)), (.t1, .val (v 15)), (.t2, .val ((v 1 <<< 8) ||| v 0)),
       (.t3, .val (v 10)), (.t4, .val ((v 2 <<< 16) ||| (v 3 <<< 24))),
       (.t5, .val ((v 5 <<< 14) ||| (v 4 <<< 6)))]
    have hAg1 : r1.agrees m1 s1.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp, ((hR1 .sp).1.trans (congrArg Fb1Ckpt.sp hC1)).trans hSpF1, trivial⟩
      · exact ⟨by simp, (hR1 .a1).1.trans (congrArg Fb1Ckpt.a1 hC1), rfl⟩
      · exact ⟨by simp, (hR1 .s0).1.trans (congrArg Fb1Ckpt.s0 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .s1).1.trans (congrArg Fb1Ckpt.s1 hC1), trivial⟩
      · exact ⟨by simp, ((hR1 .s2).1.trans (congrArg Fb1Ckpt.s2 hC1)).trans (BitVec.zero_add _),
          trivial⟩
      · exact ⟨by simp, (hR1 .s3).1.trans (congrArg Fb1Ckpt.s3 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .s4).1.trans (congrArg Fb1Ckpt.s4 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .s6).1.trans (congrArg Fb1Ckpt.s6 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .s7).1.trans (congrArg Fb1Ckpt.s7 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .s10).1.trans (congrArg Fb1Ckpt.s10 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .s11).1.trans (congrArg Fb1Ckpt.s11 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .a2).1.trans (congrArg Fb1Ckpt.a2 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .a3).1.trans (congrArg Fb1Ckpt.a3 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .a6).1.trans (congrArg Fb1Ckpt.a6 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .a7).1.trans (congrArg Fb1Ckpt.a7 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .t0).1.trans (congrArg Fb1Ckpt.t0 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .t1).1.trans (congrArg Fb1Ckpt.t1 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .t2).1.trans (congrArg Fb1Ckpt.t2 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .t3).1.trans (congrArg Fb1Ckpt.t3 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .t4).1.trans (congrArg Fb1Ckpt.t4 hC1), trivial⟩
      · exact ⟨by simp, (hR1 .t5).1.trans (congrArg Fb1Ckpt.t5 hC1), trivial⟩
    let get2 (cs : CryptoSymStateV2) :=
      let g (r : Reg) := (cs.regs.get r).eval
      (Fb2Ckpt.mk cs.pc (g .sp) (g .s0) (g .s1) (g .s2) (g .s3) (g .s4) (g .s5) (g .s6) (g .s7)
        (g .s8) (g .s9) (g .s10) (g .s11) (g .a0) (g .a4) (g .a5) (g .a6) (g .a7) (g .t0) (g .t1)
        (g .t2) (g .t3) (g .t4) (g .t5) (g .t6), cs.mem)
    let ck2 : Fb2Ckpt :=
      ⟨0x6001133a#32, spF, v 29 <<< 2, v 28, outPtr, (v 14 <<< 10) ||| (v 13 <<< 2),
       (v 8 <<< 13) ||| (v 7 <<< 5), v 31, (v 17 <<< 8) ||| v 16, v 25,
       (v 18 <<< 16) ||| (v 19 <<< 24), (v 27 <<< 12) ||| (v 26 <<< 4), cInit.s10, cInit.s11,
       (v 23 <<< 5) ||| (v 24 <<< 13), (v 20 <<< 7) ||| (v 21 <<< 15),
       (v 30 <<< 10) ||| (v 29 <<< 2), v 6, v 9, v 12, v 15, (v 1 <<< 8) ||| v 0,
       (v 11 <<< 11) ||| (v 10 <<< 3), (v 2 <<< 16) ||| (v 3 <<< 24),
       (v 5 <<< 14) ||| (v 4 <<< 6), v 22⟩
    obtain ⟨⟨_, rg2, mem2⟩, s2, hB2, hL2, ⟨hPc2, hR2, hM2⟩, hCk2⟩ :=
      cryptoSymTraceV2_checkpoint env tr_dc_fb2 chk_dc_fb2 ⟨0x600112d2#32, r1, m1⟩ fr2 s1
        get2 (ck2, m1) ⟨hPc1.trans (congrArg pc64 (congrArg Fb1Ckpt.pc hC1)), hAg1,
          cryptoMemV2_mk1_matches hVPk hD1⟩ rfl
    have hC2 := congrArg Prod.fst hCk2
    have hMem2Eq : mem2 = m1 := congrArg Prod.snd hCk2; subst hMem2Eq
    -- Stage 3a: `tr_dc_fb3a` (`0x6001133a..0x60011374`), pure ALU combining the 10 limbs!
    let mE : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
    let r2 : CryptoRegsV2 := mkCryptoRegsV2 s2.mach.data.regs
      [(.sp, .val spF), (.s1, .val (v 28)), (.s2, .val outPtr),
       (.s3, .val ((v 14 <<< 10) ||| (v 13 <<< 2))), (.s4, .val ((v 8 <<< 13) ||| (v 7 <<< 5))),
       (.s5, .val (v 31)), (.s6, .val ((v 17 <<< 8) ||| v 16)), (.s7, .val (v 25)),
       (.s8, .val ((v 18 <<< 16) ||| (v 19 <<< 24))), (.s9, .val ((v 27 <<< 12) ||| (v 26 <<< 4))),
       (.s10, .val cInit.s10), (.s11, .val cInit.s11), (.a0, .val ((v 23 <<< 5) ||| (v 24 <<< 13))),
       (.a4, .val ((v 20 <<< 7) ||| (v 21 <<< 15))), (.a5, .val ((v 30 <<< 10) ||| (v 29 <<< 2))),
       (.a6, .val (v 6)), (.a7, .val (v 9)), (.t0, .val (v 12)), (.t1, .val (v 15)),
       (.t2, .val ((v 1 <<< 8) ||| v 0)), (.t3, .val ((v 11 <<< 11) ||| (v 10 <<< 3))),
       (.t4, .val ((v 2 <<< 16) ||| (v 3 <<< 24))), (.t5, .val ((v 5 <<< 14) ||| (v 4 <<< 6))),
       (.t6, .val (v 22))]
    have hAg2 : r2.agrees mE s2.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp, (hR2 .sp).1.trans (congrArg Fb2Ckpt.sp hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s1).1.trans (congrArg Fb2Ckpt.s1 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s2).1.trans (congrArg Fb2Ckpt.s2 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s3).1.trans (congrArg Fb2Ckpt.s3 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s4).1.trans (congrArg Fb2Ckpt.s4 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s5).1.trans (congrArg Fb2Ckpt.s5 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s6).1.trans (congrArg Fb2Ckpt.s6 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s7).1.trans (congrArg Fb2Ckpt.s7 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s8).1.trans (congrArg Fb2Ckpt.s8 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s9).1.trans (congrArg Fb2Ckpt.s9 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s10).1.trans (congrArg Fb2Ckpt.s10 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .s11).1.trans (congrArg Fb2Ckpt.s11 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .a0).1.trans (congrArg Fb2Ckpt.a0 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .a4).1.trans (congrArg Fb2Ckpt.a4 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .a5).1.trans (congrArg Fb2Ckpt.a5 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .a6).1.trans (congrArg Fb2Ckpt.a6 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .a7).1.trans (congrArg Fb2Ckpt.a7 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .t0).1.trans (congrArg Fb2Ckpt.t0 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .t1).1.trans (congrArg Fb2Ckpt.t1 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .t2).1.trans (congrArg Fb2Ckpt.t2 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .t3).1.trans (congrArg Fb2Ckpt.t3 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .t4).1.trans (congrArg Fb2Ckpt.t4 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .t5).1.trans (congrArg Fb2Ckpt.t5 hC2), trivial⟩
      · exact ⟨by simp, (hR2 .t6).1.trans (congrArg Fb2Ckpt.t6 hC2), trivial⟩
    let get3a (cs : CryptoSymStateV2) :=
      let g (r : Reg) := (cs.regs.get r).eval
      (Fb3aCkpt.mk cs.pc (g .sp) (g .a1) (g .s0) (g .a3) (g .a2) (g .a6) (g .a7) (g .a4) (g .a0)
        (g .t0) (g .a5) (g .s2) (g .s5) (g .s10) (g .s11)
        (g .s1) (g .s3) (g .s4) (g .s6) (g .s7) (g .s8) (g .s9), cs.mem)
    let fb := dalekFromBytesLimbs pk
    let ck3a : Fb3aCkpt :=
      ⟨0x60011374#32, spF, fb 0, fb 1, fb 2, fb 3, fb 4, fb 5, fb 6, fb 7, fb 8, fb 9,
       outPtr, v 31, cInit.s10, cInit.s11,
       (v 31 <<< 25).ushiftRight 7, (v 14 <<< 10) ||| (v 13 <<< 2),
       (v 8 <<< 13) ||| (v 7 <<< 5), (v 17 <<< 8) ||| v 16, v 25 <<< 21,
       (v 18 <<< 16) ||| (v 19 <<< 24), (v 27 <<< 12) ||| (v 26 <<< 4)⟩
    obtain ⟨⟨_, rg3a, mem3a⟩, s3a, hB3a, hL3a, ⟨hPc3a, hR3a, hM3a⟩, hCk3a⟩ :=
      cryptoSymTraceV2_checkpoint env tr_dc_fb3a chk_dc_fb3a ⟨0x6001133a#32, r2, mE⟩
        (Eq s2.mach.data.dmem) s2 get3a (ck3a, mE)
        ⟨hPc2.trans (congrArg pc64 (congrArg Fb2Ckpt.pc hC2)), hAg2, emptyMemV2_dc _⟩ rfl
    have hC3a := congrArg Prod.fst hCk3a
    have hMem3aEq : mem3a = mE := congrArg Prod.snd hCk3a; subst hMem3aEq
    have hD3aEq : s3a.mach.data.dmem = s2.mach.data.dmem := by
      have h1 := hM3a.2.2.2.2.2.2; unfold CryptoMemV2.asSep CryptoRegionV2.asSep at h1
      dsimp only [mE] at h1; simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at h1
      exact h1.symm
    -- Stage 3b: `tr_dc_fb3b` (`0x60011374..0x600113a8`), 20 `SW` into `WordTree4` depth 3 + CALL
    obtain ⟨w88_20, hG88⟩ := word20_glue10 (spF + 88#32) s88Init s128Init
    rw [show spF + 88#32 + 40#32 = spF + 128#32 by rw [BitVec.add_assoc]; rfl] at hG88
    let p692' := (CryptoRegionV2.word (spF + 692#32) 11 (saved11Of ra cInit)).asSep
    let fr3b := pCal0 ⋆ p248i ⋆ p692' ⋆ pPk ⋆ fr
    let m3a : CryptoMemV2 :=
      ⟨.wordTree (spF + 88#32) 3 20 (WordTree4.ofFn 3 w88_20),
       .empty, .empty, .empty, .empty, .empty⟩
    have hM3aS : m3a.Matches fr3b s3a.mach.data.dmem := by
      rw [hD3aEq]
      refine cryptoMemV2_mk1_matches
        (r0 := .wordTree (spF + 88#32) 3 20 (WordTree4.ofFn 3 w88_20))
        ⟨hV88_20.1, hV88_20.2, by decide, WordTree4.wf_ofFn 3 _⟩ ?_
      rw [← wordRegionV2_eq_wordTree (spF + 88#32) 3 20 w88_20 (by decide), ← hG88]
      have hSep := (cryptoMemV2_mk1_unmatch hM2).2
      change s2.mach.data.dmem =⋆ pPk ⋆ (p692' ⋆ fr1) at hSep
      change s2.mach.data.dmem =⋆ (p88i ⋆ p128i) ⋆ fr3b
      exact sep_ac (by dsimp only [fr3b, fr1]; ac_rfl) hSep
    let cEnd : CurveCal12 :=
      ⟨fb 1, (v 31 <<< 25).ushiftRight 7, outPtr, (v 14 <<< 10) ||| (v 13 <<< 2),
       (v 8 <<< 13) ||| (v 7 <<< 5), v 31, (v 17 <<< 8) ||| v 16, v 25 <<< 21,
       (v 18 <<< 16) ||| (v 19 <<< 24), (v 27 <<< 12) ||| (v 26 <<< 4), cInit.s10, cInit.s11⟩
    let r3a : CryptoRegsV2 := mkCryptoRegsV2 s3a.mach.data.regs
      [(.sp, .ptr 0 (spF + 88#32) (-88#32)), (.a1, .val (fb 0)), (.s0, .val (fb 1)),
       (.a3, .val (fb 2)), (.a2, .val (fb 3)), (.a6, .val (fb 4)), (.a7, .val (fb 5)),
       (.a4, .val (fb 6)), (.a0, .val (fb 7)), (.t0, .val (fb 8)), (.a5, .val (fb 9)),
       (.s1, .val cEnd.s1), (.s2, .val outPtr), (.s3, .val cEnd.s3), (.s4, .val cEnd.s4),
       (.s5, .val (v 31)), (.s6, .val cEnd.s6), (.s7, .val cEnd.s7), (.s8, .val cEnd.s8),
       (.s9, .val cEnd.s9), (.s10, .val cInit.s10), (.s11, .val cInit.s11)]
    have hAg3a : r3a.agrees m3a s3a.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp, ((hR3a .sp).1.trans (congrArg Fb3aCkpt.sp hC3a)).trans
          (by dsimp only [RVal.eval, ck3a]; rw [BitVec.add_assoc spF]; simp), rfl⟩
      · exact ⟨by simp, (hR3a .a1).1.trans (congrArg Fb3aCkpt.a1 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s0).1.trans (congrArg Fb3aCkpt.s0 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .a3).1.trans (congrArg Fb3aCkpt.a3 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .a2).1.trans (congrArg Fb3aCkpt.a2 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .a6).1.trans (congrArg Fb3aCkpt.a6 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .a7).1.trans (congrArg Fb3aCkpt.a7 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .a4).1.trans (congrArg Fb3aCkpt.a4 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .a0).1.trans (congrArg Fb3aCkpt.a0 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .t0).1.trans (congrArg Fb3aCkpt.t0 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .a5).1.trans (congrArg Fb3aCkpt.a5 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s1).1.trans (congrArg Fb3aCkpt.s1 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s2).1.trans (congrArg Fb3aCkpt.s2 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s3).1.trans (congrArg Fb3aCkpt.s3 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s4).1.trans (congrArg Fb3aCkpt.s4 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s5).1.trans (congrArg Fb3aCkpt.s5 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s6).1.trans (congrArg Fb3aCkpt.s6 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s7).1.trans (congrArg Fb3aCkpt.s7 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s8).1.trans (congrArg Fb3aCkpt.s8 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s9).1.trans (congrArg Fb3aCkpt.s9 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s10).1.trans (congrArg Fb3aCkpt.s10 hC3a), trivial⟩
      · exact ⟨by simp, (hR3a .s11).1.trans (congrArg Fb3aCkpt.s11 hC3a), trivial⟩
    let get3b (cs : CryptoSymStateV2) :=
      match cs with
      | ⟨pc, rg, ⟨p0, p1, p2, p3, p4, p5⟩⟩ =>
        let g (i : Nat) := match p0 with | .wordTree _ 3 _ tr => tr.get 3 i | _ => 0#32
        let hz : Bool :=
          (g 1 == 0#32) && (g 3 == 0#32) && (g 5 == 0#32) && (g 7 == 0#32) && (g 9 == 0#32) &&
          (g 11 == 0#32) && (g 13 == 0#32) && (g 15 == 0#32) && (g 17 == 0#32) && (g 19 == 0#32)
        (Fb3bCkpt.mk pc (rg.get .sp).eval (rg.get .ra).eval (rg.get .a0).eval (rg.get .a1).eval
          (cal12OfSym rg)
          (p0.base, p0.size, match p0 with | .wordTree _ 3 _ _ => true | _ => false)
          (g 0) (g 2) (g 4) (g 6) (g 8) (g 10) (g 12) (g 14) (g 16) (g 18) hz,
         p1, p2, p3, p4, p5)
    let ck3b : Fb3bCkpt :=
      ⟨PC_FE2625_REDUCE, spF + 88#32 + (-88#32), 0x600113a8#32,
       spF + 88#32 + (-88#32 + 248#32), spF + 88#32 + (-88#32 + 88#32), cEnd,
       (spF + 88#32, 80, true), fb 0, fb 1, fb 2, fb 3, fb 4, fb 5, fb 6, fb 7, fb 8, fb 9, true⟩
    obtain ⟨⟨_, rg3b, ⟨p0, p1, p2, p3, p4, p5⟩⟩, s3b, hB3b, hL3b, ⟨hPc3b, hR3b, hM3b⟩, hCk3b⟩ :=
      cryptoSymTraceV2_checkpoint env tr_dc_fb3b chk_dc_fb3b ⟨0x60011374#32, r3a, m3a⟩ fr3b s3a
        get3b (ck3b, .empty, .empty, .empty, .empty, .empty)
        ⟨hPc3a.trans (congrArg pc64 (congrArg Fb3aCkpt.pc hC3a)), hAg3a, hM3aS⟩ rfl
    have hC3b := congrArg Prod.fst hCk3b
    have hP1 : p1 = .empty := congrArg (fun x => x.2.1) hCk3b
    have hP2 : p2 = .empty := congrArg (fun x => x.2.2.1) hCk3b
    have hP3 : p3 = .empty := congrArg (fun x => x.2.2.2.1) hCk3b
    have hP4 : p4 = .empty := congrArg (fun x => x.2.2.2.2.1) hCk3b
    have hP5 : p5 = .empty := congrArg (fun x => x.2.2.2.2.2) hCk3b
    subst hP1 hP2 hP3 hP4 hP5
    cases p0 with
    | empty | word _ _ _ | byte _ _ _ | rodata _ _ =>
      have hBad := congrArg (fun x => x.r0Meta.2.2) hC3b; cases hBad
    | wordTree b2 d2 n2 tr2 =>
      have hD3 : d2 = 3 := by
        have hB := congrArg (fun x => x.r0Meta.2.2) hC3b
        cases d2 with | zero => cases hB | succ d2 =>
        cases d2 with | zero => cases hB | succ d2 =>
        cases d2 with | zero => cases hB | succ d2 =>
        cases d2 with | succ _ => cases hB | zero => rfl
      subst hD3
      have hb2 : b2 = spF + 88#32 := congrArg (fun x => x.r0Meta.1) hC3b
      have hn2 : 4 * n2 = 80 := congrArg (fun x => x.r0Meta.2.1) hC3b
      have hn20 : n2 = 20 := by omega
      subst b2; subst hn20
      let w20 : Nat → BitVec 32 := fun i => tr2.get 3 i
      let L : Fin 10 → BitVec 64 := fun i => (fb i).zeroExtend 64
      have hHz := congrArg Fb3bCkpt.hiZero hC3b; dsimp only [get3b, ck3b] at hHz
      simp only [Bool.and_eq_true, beq_iff_eq] at hHz
      obtain ⟨hLo, hHi⟩ := fin10_lo_hi_dc w20 L
        ((congrArg Fb3bCkpt.l0 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.1.1.1.1.1.1.1.1.1.trans (u64Hi_zext32_dc _).symm)
        ((congrArg Fb3bCkpt.l1 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.1.1.1.1.1.1.1.1.2.trans (u64Hi_zext32_dc _).symm)
        ((congrArg Fb3bCkpt.l2 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.1.1.1.1.1.1.1.2.trans (u64Hi_zext32_dc _).symm)
        ((congrArg Fb3bCkpt.l3 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.1.1.1.1.1.1.2.trans (u64Hi_zext32_dc _).symm)
        ((congrArg Fb3bCkpt.l4 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.1.1.1.1.1.2.trans (u64Hi_zext32_dc _).symm)
        ((congrArg Fb3bCkpt.l5 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.1.1.1.1.2.trans (u64Hi_zext32_dc _).symm)
        ((congrArg Fb3bCkpt.l6 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.1.1.1.2.trans (u64Hi_zext32_dc _).symm)
        ((congrArg Fb3bCkpt.l7 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.1.1.2.trans (u64Hi_zext32_dc _).symm)
        ((congrArg Fb3bCkpt.l8 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.1.2.trans (u64Hi_zext32_dc _).symm)
        ((congrArg Fb3bCkpt.l9 hC3b).trans (u64Lo_zext32_dc _).symm)
        (hHz.2.trans (u64Hi_zext32_dc _).symm)
      -- Stage 4: `fe2625_reduce_tight_v2(spF + 248, spF + 88)`
      obtain ⟨_, hVT, hSpT, hSpEq⟩ :=
        carve_top_stack (N := 428) (k := 8) (calW := calW) (by decide) (by decide) hVC
      have hD3b : s3b.mach.data.dmem =⋆
          (CryptoRegionV2.word (spBase + BitVec.ofNat 32 (4 * (428 - 8))) 8
            (fun i => calW (428 - 8 + i))).asSep ⋆
          p248i ⋆ (CryptoRegionV2.word (spF + 88#32) 20 w20).asSep ⋆
          ((CryptoRegionV2.word spBase (428 - 8) calW).asSep ⋆ p692' ⋆ pPk ⋆ fr) := by
        have hSep := (cryptoMemV2_mk1_unmatch hM3b).2
        let pW20 := (CryptoRegionV2.word (spF + 88#32) 20 w20).asSep
        change s3b.mach.data.dmem =⋆ pW20 ⋆ fr3b at hSep
        dsimp only [fr3b, pCal0] at hSep; rw [hSpEq] at hSep
        let pC0 := (CryptoRegionV2.word spBase (428 - 8) calW).asSep
        let pT0 := (CryptoRegionV2.word (spBase + BitVec.ofNat 32 (4 * (428 - 8))) 8
          (fun i => calW (428 - 8 + i))).asSep
        change s3b.mach.data.dmem =⋆ pW20 ⋆ ((pC0 ⋆ pT0) ⋆ p248i ⋆ p692' ⋆ pPk ⋆ fr) at hSep
        change s3b.mach.data.dmem =⋆ pT0 ⋆ p248i ⋆ pW20 ⋆ (pC0 ⋆ p692' ⋆ pPk ⋆ fr)
        exact sep_ac (by ac_rfl) hSep
      have hSp3b : s3b.mach.data.regs.get .sp = spF :=
        ((hR3b .sp).1.trans (congrArg Fb3bCkpt.sp hC3b)).trans
          (by dsimp only [ck3b]; rw [BitVec.add_assoc spF]; simp)
      have hFbVal := dalekFromBytesLimbs_val pk
      obtain ⟨s4, tW', yW, w20', hB4, hL4, hPc4, hSp4, hC4, hM4, hMod, hTight⟩ :=
        fe2625_reduce_tight_v2 env s3b
          ((CryptoRegionV2.word spBase (428 - 8) calW).asSep ⋆ p692' ⋆ pPk ⋆ fr)
          _ (spF + 248#32) (spF + 88#32) 0x600113a8#32 _ s248Init w20 L
          (hPc3b.trans (congrArg pc64 (congrArg Fb3bCkpt.pc hC3b))) (hSp3b.trans hSpT.symm)
          (((hR3b .a0).1.trans (congrArg Fb3bCkpt.a0 hC3b)).trans
            (by dsimp only [ck3b]; rw [BitVec.add_assoc spF]; simp))
          (((hR3b .a1).1.trans (congrArg Fb3bCkpt.a1 hC3b)).trans
            (by dsimp only [ck3b]; rw [BitVec.add_assoc spF]; simp))
          ((hR3b .ra).1.trans (congrArg Fb3bCkpt.ra hC3b)) (by decide)
          hVT hV248 ⟨hV88_20.1, hV88_20.2⟩ hLo hHi
          (fun i => Nat.lt_trans (hFbVal.2.2 i) (by decide)) hD3b
      let calW' := fun i => if i < 428 - 8 then calW i else tW' (i - (428 - 8))
      refine ⟨s4, calW', w20', fun i => w20' (10 + i), yW, cEnd,
        ⟨⟨_, (((hB1.trans hB2).trans hB3a).trans hB3b).trans hB4⟩,
         hL4.trans (hL3b.trans (hL3a.trans (hL2.trans hL1))), hPc4, hSp4.trans hSpT,
         (cal12_eq_of_curveCalleeRegs hC4).trans
           ((cal12_of_agrees hR3b).trans (congrArg Fb3bCkpt.cal hC3b)), ?_⟩,
        rfl, rfl, rfl, rfl, hMod.trans (by rw [hFbVal.1]), hTight⟩
      have hG :=
        glue_top_stack (spCal := spBase) calW tW' (N := 428) (k := 8) (by decide) (by omega)
      rw [← hG]
      rw [word20_split10 (spF + 88#32) w20',
          show spF + 88#32 + 40#32 = spF + 128#32 by rw [BitVec.add_assoc]; rfl] at hM4
      let pC0 := (CryptoRegionV2.word spBase (428 - 8) calW).asSep
      let pT' := (CryptoRegionV2.word (spBase + BitVec.ofNat 32 (4 * (428 - 8))) 8 tW').asSep
      let p88' := (CryptoRegionV2.word (spF + 88#32) 10 w20').asSep
      let p128' := (CryptoRegionV2.word (spF + 128#32) 10 (fun i => w20' (10 + i))).asSep
      let pY := (CryptoRegionV2.word (spF + 248#32) 10 yW).asSep
      change s4.mach.data.dmem =⋆ pT' ⋆ pY ⋆ (p88' ⋆ p128') ⋆ (pC0 ⋆ p692' ⋆ pPk ⋆ fr) at hM4
      change s4.mach.data.dmem =⋆ (pC0 ⋆ pT') ⋆ p88' ⋆ p128' ⋆ pY ⋆ p692' ⋆ pPk ⋆ fr
      exact sep_ac (by ac_rfl) hM4

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
