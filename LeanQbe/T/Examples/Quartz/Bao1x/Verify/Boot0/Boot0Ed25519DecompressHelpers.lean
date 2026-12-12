/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1Proof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressMath

/-!
# Framed V2 Callee Wrappers for `CompressedEdwardsY::decompress` (`0x6001_1232`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressHelpers`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` machine-code building blocks over `Boot0Steps` on `bao1x-boot0.img`:
1. Generic `CryptoRegionV2.word` ↔ `CryptoRegionV2.byte` bridges (`wordRegionV2_eq_byteRegionV2`,
   `byteRegionV2_eq_wordRegionV2`) plus wide/tight wrappers (`fe2625_mul_wide`,
   `fe2625_reduce_tight_v2`).
2. Full-return V2 proofs of `fe2625_sub_assign` (`0x6000_f556`), `fe2625_neg` (`0x6001_0fd0`),
   and `fe2625_ct_assign` (`0x6001_1078`), preserving all 12 `rvCalleeSaved` and `frame`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Word↔Byte Region Bridges & Wide/Tight Field Wrappers -/

/-- Little-endian byte `i` of a 32-bit word array `w`. -/
@[expose] public def wordBytes (w : Nat → BitVec 32) (i : Nat) : UInt8 :=
  (Int.toBytes 4 (w (i / 4)).toInt).getD (i % 4) 0

/-- Little-endian 32-bit word `i` of a byte array `bs`. -/
@[expose] public def bytesWord (bs : Nat → UInt8) (i : Nat) : BitVec 32 :=
  BitVec.ofInt 32 (Int.ofBytes [bs (4 * i), bs (4 * i + 1), bs (4 * i + 2), bs (4 * i + 3)])

private theorem int_toBytes4_getD (x : BitVec 32) :
    Int.toBytes 4 x.toInt =
      [(Int.toBytes 4 x.toInt).getD 0 0, (Int.toBytes 4 x.toInt).getD 1 0,
       (Int.toBytes 4 x.toInt).getD 2 0, (Int.toBytes 4 x.toInt).getD 3 0] := rfl

private theorem flatMap_toBytes4_eq_map (w : Nat → BitVec 32) :
    ∀ n : Nat,
      (List.range n).flatMap (fun i => Int.toBytes 4 (w i).toInt) =
        (List.range (4 * n)).map (wordBytes w) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, show 4 * (m + 1) = 4 * m + 4 by omega,
        List.range_add, List.map_append]
    congr 1
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, wordBytes]
    have h0 : (4 * m + 0) / 4 = m ∧ (4 * m + 0) % 4 = 0 := by omega
    have h1 : (4 * m + 1) / 4 = m ∧ (4 * m + 1) % 4 = 1 := by omega
    have h2 : (4 * m + 2) / 4 = m ∧ (4 * m + 2) % 4 = 2 := by omega
    have h3 : (4 * m + 3) / 4 = m ∧ (4 * m + 3) % 4 = 3 := by omega
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    exact int_toBytes4_getD (w m)

public theorem wordRegionV2_eq_byteRegionV2 (base : BitVec 32) (n : Nat) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word base n w).asSep =
      (CryptoRegionV2.byte base (4 * n) (wordBytes w)).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At base)) (flatMap_toBytes4_eq_map w n)

private theorem flatMap_bytesWord_eq_map (bs : Nat → UInt8) :
    ∀ n : Nat,
      (List.range n).flatMap (fun i => Int.toBytes 4 (bytesWord bs i).toInt) =
        (List.range (4 * n)).map bs := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, show 4 * (m + 1) = 4 * m + 4 by omega,
        List.range_add, List.map_append]
    congr 1
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, Nat.add_zero]
    unfold bytesWord; rw [BitVec.toInt_ofInt]
    exact Int.toBytes_bmod_ofBytes 4 _ rfl

public theorem byteRegionV2_eq_wordRegionV2 (base : BitVec 32) (n : Nat) (bs : Nat → UInt8) :
    (CryptoRegionV2.byte base (4 * n) bs).asSep =
      (CryptoRegionV2.word base n (bytesWord bs)).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun l : List UInt8 => Eq (l.At base)) (flatMap_bytesWord_eq_map bs n).symm

public theorem bytesWord_wordBytes (w : Nat → BitVec 32) (i : Nat) :
    bytesWord (wordBytes w) i = w i := by
  unfold bytesWord wordBytes
  have h0 : (4 * i) / 4 = i ∧ (4 * i) % 4 = 0 := by omega
  have h1 : (4 * i + 1) / 4 = i ∧ (4 * i + 1) % 4 = 1 := by omega
  have h2 : (4 * i + 2) / 4 = i ∧ (4 * i + 2) % 4 = 2 := by omega
  have h3 : (4 * i + 3) / 4 = i ∧ (4 * i + 3) % 4 = 3 := by omega
  rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, ← int_toBytes4_getD (w i)]
  exact BitVec.ofInt_ofBytes_toBytes 32 4 rfl (w i)

/-- Exact 11-word shifted-by-3 staging layout created by `memcpy(dstBase + 3, srcBase, 40)`. -/
@[expose] public def Shifted3Words (orig stage : Nat → BitVec 32) : Prop :=
  (stage 0).ushiftRight 24 = (orig 0 &&& 0xff#32) ∧
  (∀ k < 9, stage (k + 1) = (orig k).ushiftRight 8 ||| (orig (k + 1) <<< 24)) ∧
  (stage 10 &&& 0x00ffffff#32) = (orig 9).ushiftRight 8

private theorem bv32_ff_lt8 : ∀ i < 8, (0xff#32 : BitVec 32).getLsbD i = true := by decide
private theorem bv32_ff_ge8 : ∀ i < 32, ¬(i < 8) → (0xff#32 : BitVec 32).getLsbD i = false := by
  decide

private theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
    (Nat.pow_le_pow_right (by decide) hi))

private theorem getLsbD_ushr (x : BitVec 32) (k i : Nat) :
    (x.ushiftRight k).getLsbD i = x.getLsbD (k + i) := by
  change (x >>> k).getLsbD i = x.getLsbD (k + i)
  rw [BitVec.getLsbD_ushiftRight]

public theorem u8_zext32_getLsbD (b : UInt8) (i : Nat) :
    (b.toBitVec.zeroExtend 32).getLsbD i = (decide (i < 8) && b.toBitVec.getLsbD i) := by
  change (b.toBitVec.setWidth 32).getLsbD i = _
  rw [BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 32 by omega]
  · simp [h8, bv_getLsbD_of_ge b.toBitVec (Nat.le_of_not_lt h8)]

private theorem ofInt_ofBytes4_eq_or (b0 b1 b2 b3 : UInt8) :
    BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) =
      (b0.toBitVec.zeroExtend 32) ||| ((b1.toBitVec.zeroExtend 32) <<< 8) |||
      ((b2.toBitVec.zeroExtend 32) <<< 16) ||| ((b3.toBitVec.zeroExtend 32) <<< 24) := by
  have hOf : Int.ofBytes [b0, b1, b2, b3] =
      ((b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 : Nat) : Int) := by
    change (((0 * 256 + (b3.toNat : Int)) * 256 + (b2.toNat : Int)) * 256 +
      (b1.toNat : Int)) * 256 + (b0.toNat : Int) = _
    omega
  apply BitVec.eq_of_toNat_eq
  rw [hOf, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega)]
  have hOr : ∀ (x y : BitVec 32), x &&& y = 0#32 → x.toNat + y.toNat < 2 ^ 32 →
      (x ||| y).toNat = x.toNat + y.toNat := fun x y hZ hLt => by
    rw [← BitVec.add_eq_or_of_and_eq_zero x y hZ, BitVec.toNat_add, Nat.mod_eq_of_lt hLt]
  have hz : ∀ u : UInt8, (u.toBitVec.zeroExtend 32).toNat = u.toNat := fun u => by
    change (u.toBitVec.setWidth 32).toNat = u.toBitVec.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans u.toBitVec.isLt (by decide))]
  have hsh : ∀ (u : UInt8) (s : Nat), s ≤ 24 →
      ((u.toBitVec.zeroExtend 32) <<< s).toNat = u.toNat * 2 ^ s := fun u s hs => by
    rw [BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq]
    have hpow : 2 ^ s ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hs
    have h1 := Nat.mul_le_mul_left u.toNat hpow
    have := u.toNat_lt; exact Nat.mod_eq_of_lt (by omega)
  have hDisj1 : b0.toBitVec.zeroExtend 32 &&& (b1.toBitVec.zeroExtend 32 <<< 8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 8 <;> simp [h]
  have hDisj2 : (b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)) &&&
      (b2.toBitVec.zeroExtend 32 <<< 16) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 16 <;> simp [h, show ¬(i < 16) → ¬(i < 8) by omega,
      show ¬(i < 16) → ¬(i - 8 < 8) by omega]
  have hDisj3 : ((b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)) |||
      (b2.toBitVec.zeroExtend 32 <<< 16)) &&& (b3.toBitVec.zeroExtend 32 <<< 24) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 24 <;> simp [h, show ¬(i < 24) → ¬(i < 8) by omega,
      show ¬(i < 24) → ¬(i - 8 < 8) by omega, show ¬(i < 24) → ¬(i - 16 < 8) by omega]
  have he1 : (b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 := by
    rw [hOr _ _ hDisj1 (by rw [hz, hsh b1 8 (by decide)]; omega), hz, hsh b1 8 (by decide)]
  have he2 : ((b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)) |||
      (b2.toBitVec.zeroExtend 32 <<< 16)).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 := by
    rw [hOr _ _ hDisj2 (by rw [he1, hsh b2 16 (by decide)]; omega), he1, hsh b2 16 (by decide)]
  rw [hOr _ _ hDisj3 (by rw [he2, hsh b3 24 (by decide)]; omega), he2, hsh b3 24 (by decide)]

private theorem wordBytes_unpack (w : Nat → BitVec 32) (k : Nat) :
    let v (r : Nat) := (wordBytes w (4 * k + r)).toBitVec.zeroExtend 32
    w k = v 0 ||| (v 1 <<< 8) ||| (v 2 <<< 16) ||| (v 3 <<< 24) := by
  intro v
  have h := bytesWord_wordBytes w k; unfold bytesWord at h
  rw [show 4 * k = 4 * k + 0 from (Nat.add_zero _).symm] at h
  rw [← h]; exact ofInt_ofBytes4_eq_or _ _ _ _

public theorem wordBytes_shr_and (w : Nat → BitVec 32) (k : Nat) :
    (wordBytes w (4 * k + 0)).toBitVec.zeroExtend 32 = w k &&& 0xff#32 ∧
    (wordBytes w (4 * k + 1)).toBitVec.zeroExtend 32 = (w k).ushiftRight 8 &&& 0xff#32 ∧
    (wordBytes w (4 * k + 2)).toBitVec.zeroExtend 32 = (w k).ushiftRight 16 &&& 0xff#32 ∧
    (wordBytes w (4 * k + 3)).toBitVec.zeroExtend 32 = (w k).ushiftRight 24 := by
  have hU := wordBytes_unpack w k; dsimp only at hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · rw [bv32_ff_lt8 i h8, Bool.and_true]
      simp only [show i < 8 from h8, show i < 16 by omega, show i < 24 by omega,
                 decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]
    · rw [bv32_ff_ge8 i hi h8, Bool.and_false, u8_zext32_getLsbD]
      simp only [h8, decide_false, Bool.false_and]
  · rw [hU]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, getLsbD_ushr, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · rw [bv32_ff_lt8 i h8, Bool.and_true, u8_zext32_getLsbD, u8_zext32_getLsbD,
          u8_zext32_getLsbD]
      simp only [show 8 + i < 32 by omega, show ¬(8 + i < 8) by omega,
                 show 8 + i - 8 = i by omega, show 8 + i < 16 by omega, show 8 + i < 24 by omega,
                 show i < 8 from h8, decide_true, decide_false, Bool.not_false, Bool.not_true,
                 Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false]
    · rw [bv32_ff_ge8 i hi h8, Bool.and_false, u8_zext32_getLsbD]
      simp only [h8, decide_false, Bool.false_and]
  · rw [hU]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, getLsbD_ushr, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · rw [bv32_ff_lt8 i h8, Bool.and_true, u8_zext32_getLsbD, u8_zext32_getLsbD,
          u8_zext32_getLsbD, u8_zext32_getLsbD]
      simp only [show ¬(16 + i < 8) by omega, show 16 + i < 32 by omega,
                 show ¬(16 + i - 8 < 8) by omega, show 16 + i - 16 = i by omega,
                 show ¬(16 + i < 16) by omega, show 16 + i < 24 by omega, show i < 8 from h8,
                 decide_true, decide_false, Bool.not_false, Bool.not_true,
                 Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
                 Bool.false_or, Bool.or_false]
    · rw [bv32_ff_ge8 i hi h8, Bool.and_false, u8_zext32_getLsbD]
      simp only [h8, decide_false, Bool.false_and]
  · rw [hU]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_ushr, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · rw [u8_zext32_getLsbD, u8_zext32_getLsbD, u8_zext32_getLsbD, u8_zext32_getLsbD,
          u8_zext32_getLsbD]
      simp only [show ¬(24 + i < 8) by omega, show 24 + i < 32 by omega,
                 show ¬(24 + i - 8 < 8) by omega, show ¬(24 + i - 16 < 8) by omega,
                 show 24 + i - 24 = i by omega, show ¬(24 + i < 16) by omega,
                 show ¬(24 + i < 24) by omega, show i < 8 from h8,
                 decide_true, decide_false, Bool.not_false, Bool.false_and, Bool.and_false,
                 Bool.true_and, Bool.and_true, Bool.false_or]
    · rw [u8_zext32_getLsbD, bv_getLsbD_of_ge _ (by omega : 32 ≤ 24 + i),
          show decide (24 + i < 32) = false from decide_eq_false (by omega)]
      simp only [h8, decide_false, Bool.false_and, Bool.or_false]

/-- Wide-input (`< 2 ^ 27`) wrapper around `bao1xBoot0_fe2625_mul_mod_p25519` strengthening its
output to `Fe2625TightBound` via `dalekReduceSpec63_tight`. -/
public theorem fe2625_mul_wide (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_MUL)
    (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pA)
    (hA2 : st.mach.data.regs.get .a2 = pB) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 224 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pA 10 aW).Valid) (hV3 : (CryptoRegionV2.word pB 10 bW).Valid)
    (hABnd : ∀ i < 10, (aW i).toNat < 2 ^ 27) (hBBnd : ∀ i < 10, (bW i).toNat < 2 ^ 27)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 1255 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 896#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => aW i.val) * fe2625Val (fun i => bW i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) := by
  obtain ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hSpec, hMod, _⟩ :=
    bao1xBoot0_fe2625_mul_mod_p25519 env st frame spBase pOut pA pB stackW outInit aW bW ra
      hPc hSp hA0 hA1 hA2 hRa hRaAl hV0 hV1 hV2 hV3 hABnd hBBnd hMem
  have hOutFn : (fun i : Fin 10 => outW i.val) =
      dalekMulSpec (fun i => aW i.val) (fun i => bW i.val) := funext hSpec
  exact ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hMod,
    by rw [hOutFn]; exact dalekReduceSpec63_tight _⟩

/-- V2 framed `fe2625_reduce` (`0x6000_f326`, `< 2^63` input limbs) returning `Fe2625TightBound`
and preserving ALL 12 `rvCalleeSaved` registers (`s0..s11`). -/
public theorem fe2625_reduce_tight_v2 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW outInit inW : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 8 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pIn 20 inW).Valid)
    (hLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hBnd : ∀ i : Fin 10, (L i).toNat < 2 ^ 63)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 20 inW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW inW' : Nat → BitVec 32),
      Boot0Steps env 178 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pIn 20 inW').asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 = fe2625Val64 L % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) := by
  have hM0 := cryptoMemV2_mk3_matches hV0 hV1 hV2 hMem
  obtain ⟨st', stackW', outW, inW', hB, hLog, hPc', hSp', hCal12, hMem', hMod, hBnd26⟩ :=
    bao1xBoot0_fe2625_reduce63_mod_p25519 env st frame spBase pOut pIn stackW outInit inW L ra
      hPc hSp hA0 hA1 hRa hRaAl hV0 hV1 hV2 hLo hHi hBnd hMem
  have hMEnd := cryptoMemV2_mk3_matches
    (r0 := .word spBase 8 stackW') (r1 := .word pOut 10 outW) (r2 := .word pIn 20 inW')
    ⟨hV0.1, hV0.2⟩ ⟨hV1.1, hV1.2⟩ ⟨hV2.1, hV2.2⟩ hMem'
  obtain ⟨hTight, _⟩ :=
    fe2625_reduce_tight_and_s8_11 env st st' frame spBase pOut pIn ra
      stackW outInit inW stackW' outW inW' hPc hSp hA0 hA1 hRa hRaAl hM0 hB hBnd26 hMEnd
  exact ⟨st', stackW', outW, inW', hB, hLog, hPc', hSp', hCal12, hMem', hMod, hTight⟩


/-! ## 2. Pure `16 * p25519` Algebra & V2 Full-Return `sub_assign` / `neg` / `ct_assign` -/

private def p16LimbH : Fin 10 → BitVec 32
  | ⟨0, _⟩ => 0x3ffffed0#32 | ⟨1, _⟩ => 0x1ffffff0#32 | ⟨2, _⟩ => 0x3ffffff0#32
  | ⟨3, _⟩ => 0x1ffffff0#32 | ⟨4, _⟩ => 0x3ffffff0#32 | ⟨5, _⟩ => 0x1ffffff0#32
  | ⟨6, _⟩ => 0x3ffffff0#32 | ⟨7, _⟩ => 0x1ffffff0#32 | ⟨8, _⟩ => 0x3ffffff0#32
  | ⟨9, _⟩ => 0x1ffffff0#32

private theorem fe2625Val_p16LimbH : fe2625Val p16LimbH = 16 * p25519 :=
  beq_iff_eq.mp (by decide)

private theorem u64Lo_zext32_h (x : BitVec 32) : u64Lo (x.zeroExtend 64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 0 32).getLsbD i = x.getLsbD i
  simp [hi, show i < 64 by omega]

private theorem u64Hi_zext32_h (x : BitVec 32) : u64Hi (x.zeroExtend 64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 32 32).getLsbD i = (0#32).getLsbD i
  simp [hi]

private theorem zext64_toNat_h (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (x.setWidth 64).toNat = x.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem bv32_sub_toNat_of_le_h (a b : BitVec 32) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; have ha := a.isLt; have hb := b.isLt
  have h1 : 2 ^ 32 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 32 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem p16_le_of_lt27 (x : BitVec 32) (k : Fin 10) (hx : x.toNat < 2 ^ 27) :
    x.toNat ≤ (p16LimbH k).toNat := by
  rcases k with ⟨j, hj⟩
  by_cases h : j = 0; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 1; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 2; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 3; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 4; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 5; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 6; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 7; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 8; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  have h9 : j = 9 := by omega
  subst h9; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega

private theorem p16_add_lt32 (x : BitVec 32) (k : Fin 10) (hx : x.toNat < 2 ^ 27) :
    x.toNat + (p16LimbH k).toNat < 2 ^ 32 := by
  rcases k with ⟨j, hj⟩
  by_cases h : j = 0; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 1; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 2; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 3; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 4; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 5; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 6; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 7; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  by_cases h : j = 8; · subst h; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega
  have h9 : j = 9 := by omega
  subst h9; dsimp only [p16LimbH]; rw [BitVec.toNat_ofNat]; omega

private theorem sum10_pair_h (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : Nat) :
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) +
    (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9) =
    (x0 + y0) + (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) +
    (x5 + y5) + (x6 + y6) + (x7 + y7) + (x8 + y8) + (x9 + y9) := by ac_rfl

private theorem fe2625_neg_alg_h (a : Fin 10 → BitVec 32)
    (hBnd : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) :
    let L : Fin 10 → BitVec 64 := fun i => (p16LimbH i - a i).zeroExtend 64
    (∀ i : Fin 10, (L i).toNat < 2 ^ 60) ∧
    fe2625Val64 L % p25519 = feNeg (fe2625Val a) := by
  intro L
  have hLe : ∀ i : Fin 10, (a i).toNat ≤ (p16LimbH i).toNat := fun i => p16_le_of_lt27 _ i (hBnd i)
  have hSub : ∀ i : Fin 10, (L i).toNat = (p16LimbH i).toNat - (a i).toNat := fun i => by
    dsimp only [L]; rw [zext64_toNat_h, bv32_sub_toNat_of_le_h _ _ (hLe i)]
  refine ⟨fun i => by rw [hSub i]; have := (p16LimbH i).isLt; omega, ?_⟩
  have hAdd : fe2625Val64 L + fe2625Val a = 16 * p25519 := by
    rw [← fe2625Val_p16LimbH]; unfold fe2625Val64 fe2625Val
    have hT : ∀ (x y s : Nat), y ≤ x → (x - y) * s + y * s = x * s := fun x y s hy => by
      rw [← Nat.add_mul, Nat.sub_add_cancel hy]
    rw [hSub ⟨0, by decide⟩, hSub ⟨1, by decide⟩, hSub ⟨2, by decide⟩, hSub ⟨3, by decide⟩,
        hSub ⟨4, by decide⟩, hSub ⟨5, by decide⟩, hSub ⟨6, by decide⟩, hSub ⟨7, by decide⟩,
        hSub ⟨8, by decide⟩, hSub ⟨9, by decide⟩, sum10_pair_h,
        Nat.sub_add_cancel (hLe ⟨0, by decide⟩),
        hT _ _ (2 ^ 26) (hLe ⟨1, by decide⟩), hT _ _ (2 ^ 51) (hLe ⟨2, by decide⟩),
        hT _ _ (2 ^ 77) (hLe ⟨3, by decide⟩), hT _ _ (2 ^ 102) (hLe ⟨4, by decide⟩),
        hT _ _ (2 ^ 128) (hLe ⟨5, by decide⟩), hT _ _ (2 ^ 153) (hLe ⟨6, by decide⟩),
        hT _ _ (2 ^ 179) (hLe ⟨7, by decide⟩), hT _ _ (2 ^ 204) (hLe ⟨8, by decide⟩),
        hT _ _ (2 ^ 230) (hLe ⟨9, by decide⟩)]
  unfold feNeg feSub; rw [Nat.zero_add]
  have hMod : ∀ (p x y : Nat), 0 < p → y + x = 16 * p → y % p = (p - x % p) % p := by
    intro p x y hp hEq
    have h1 : (y % p + x % p) % p = 0 := by rw [← Nat.add_mod, hEq, Nat.mul_mod_left]
    have hy := Nat.mod_lt y hp; have hx := Nat.mod_lt x hp
    generalize y % p = ym at h1 hy ⊢; generalize x % p = xm at h1 hx ⊢
    by_cases hlt : ym + xm < p
    · rw [Nat.mod_eq_of_lt hlt] at h1
      have : ym = 0 ∧ xm = 0 := by omega
      rw [this.1, this.2, Nat.sub_zero, Nat.mod_self]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      rw [show p - xm = ym by omega, Nat.mod_eq_of_lt hy]
  exact hMod p25519 (fe2625Val a) (fe2625Val64 L) p25519_pos hAdd

private theorem fe2625_sub_alg_h (a b : Fin 10 → BitVec 32)
    (hA : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) (hB : ∀ i : Fin 10, (b i).toNat < 2 ^ 27) :
    let L : Fin 10 → BitVec 64 := fun i => (a i + p16LimbH i - b i).zeroExtend 64
    (∀ i : Fin 10, (L i).toNat < 2 ^ 60) ∧
    fe2625Val64 L % p25519 = feSub (fe2625Val a) (fe2625Val b) := by
  intro L
  have hLe : ∀ i : Fin 10, (b i).toNat ≤ (p16LimbH i).toNat := fun i => p16_le_of_lt27 _ i (hB i)
  have hNoOv : ∀ i : Fin 10, (a i).toNat + (p16LimbH i).toNat < 2 ^ 32 :=
    fun i => p16_add_lt32 _ i (hA i)
  have hSub : ∀ i : Fin 10, (L i).toNat = (a i).toNat + (p16LimbH i).toNat - (b i).toNat := by
    intro i; dsimp only [L]
    have hAdd : (a i + p16LimbH i).toNat = (a i).toNat + (p16LimbH i).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (hNoOv i)]
    rw [zext64_toNat_h, bv32_sub_toNat_of_le_h _ _ (by rw [hAdd]; have := hLe i; omega), hAdd]
  refine ⟨fun i => by rw [hSub i]; have := hNoOv i; omega, ?_⟩
  have hAdd : fe2625Val64 L + fe2625Val b = fe2625Val a + 16 * p25519 := by
    rw [← fe2625Val_p16LimbH]; unfold fe2625Val64 fe2625Val
    have hT : ∀ (x y z s : Nat), z ≤ y → (x + y - z) * s + z * s = x * s + y * s :=
      fun x y z s hz => by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
    rw [hSub ⟨0, by decide⟩, hSub ⟨1, by decide⟩, hSub ⟨2, by decide⟩, hSub ⟨3, by decide⟩,
        hSub ⟨4, by decide⟩, hSub ⟨5, by decide⟩, hSub ⟨6, by decide⟩, hSub ⟨7, by decide⟩,
        hSub ⟨8, by decide⟩, hSub ⟨9, by decide⟩, sum10_pair_h,
        Nat.sub_add_cancel (by have := hLe ⟨0, by decide⟩; omega),
        hT _ _ _ (2 ^ 26) (hLe ⟨1, by decide⟩), hT _ _ _ (2 ^ 51) (hLe ⟨2, by decide⟩),
        hT _ _ _ (2 ^ 77) (hLe ⟨3, by decide⟩), hT _ _ _ (2 ^ 102) (hLe ⟨4, by decide⟩),
        hT _ _ _ (2 ^ 128) (hLe ⟨5, by decide⟩), hT _ _ _ (2 ^ 153) (hLe ⟨6, by decide⟩),
        hT _ _ _ (2 ^ 179) (hLe ⟨7, by decide⟩), hT _ _ _ (2 ^ 204) (hLe ⟨8, by decide⟩),
        hT _ _ _ (2 ^ 230) (hLe ⟨9, by decide⟩), ← sum10_pair_h]
  unfold feSub
  have hMod : ∀ (p x y z : Nat), 0 < p → z + y = x + 16 * p → z % p = (x + p - y % p) % p := by
    intro p x y z hp hEq
    have h1 : (z + y) % p = (x + 16 * p) % p := congrArg (· % p) hEq
    rw [Nat.add_mul_mod_self_right] at h1
    have h2 : (z % p + y % p) % p = x % p := by rw [← Nat.add_mod]; exact h1
    have hz := Nat.mod_lt z hp; have hy := Nat.mod_lt y hp; have hx := Nat.mod_lt x hp
    have hRedX : (x + p - y % p) % p = (x % p + p - y % p) % p := by
      rw [Nat.add_sub_assoc (Nat.le_of_lt hy), Nat.add_sub_assoc (Nat.le_of_lt hy),
          Nat.add_mod x (p - y % p), Nat.add_mod (x % p) (p - y % p), Nat.mod_mod]
    rw [hRedX]
    generalize z % p = zm at h2 hz ⊢; generalize y % p = ym at h2 hy ⊢
    generalize x % p = xm at h2 hx ⊢
    by_cases hlt : zm + ym < p
    · rw [Nat.mod_eq_of_lt hlt] at h2
      rw [show xm + p - ym = zm + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      rw [show xm + p - ym = zm by omega, Nat.mod_eq_of_lt hz]
  exact hMod p25519 (fe2625Val a) (fe2625Val b) (fe2625Val64 L) p25519_pos hAdd

private theorem sub0_id (a b : BitVec 32) :
    (a + 0x3ffffff0#32 - b) + 0xfffffee0#32 = a + 0x3ffffed0#32 - b := by
  have h1 : (0x3ffffff0#32 : BitVec 32) + 0xfffffee0#32 = 0x3ffffed0#32 := rfl
  rw [← h1]
  have h2 : ∀ x y z w : BitVec 32, (x + y - z) + w = x + (y + w) - z := fun x y z w => by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
  exact h2 a 0x3ffffff0#32 b 0xfffffee0#32

private theorem neg0_id (a : BitVec 32) :
    (0x3ffffff0#32 - a) + 0xfffffee0#32 = 0x3ffffed0#32 - a := by
  have h1 : (0x3ffffff0#32 : BitVec 32) + 0xfffffee0#32 = 0x3ffffed0#32 := rfl
  rw [← h1]
  have h2 : ∀ y z w : BitVec 32, (y - z) + w = (y + w) - z := fun y z w => by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
  exact h2 0x3ffffff0#32 a 0xfffffee0#32

private theorem hz10_elim {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Bool}
    (h : ((((((((p0 && p1) && p2) && p3) && p4) && p5) && p6) && p7) && p8) && p9 = true) :
    p0 = true ∧ p1 = true ∧ p2 = true ∧ p3 = true ∧ p4 = true ∧
    p5 = true ∧ p6 = true ∧ p7 = true ∧ p8 = true ∧ p9 = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
         h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem fin10_cases_lo_hi (w : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (h0 : w 0 = u64Lo (L ⟨0, by decide⟩)) (h1 : w 1 = u64Hi (L ⟨0, by decide⟩))
    (h2 : w 2 = u64Lo (L ⟨1, by decide⟩)) (h3 : w 3 = u64Hi (L ⟨1, by decide⟩))
    (h4 : w 4 = u64Lo (L ⟨2, by decide⟩)) (h5 : w 5 = u64Hi (L ⟨2, by decide⟩))
    (h6 : w 6 = u64Lo (L ⟨3, by decide⟩)) (h7 : w 7 = u64Hi (L ⟨3, by decide⟩))
    (h8 : w 8 = u64Lo (L ⟨4, by decide⟩)) (h9 : w 9 = u64Hi (L ⟨4, by decide⟩))
    (h10 : w 10 = u64Lo (L ⟨5, by decide⟩)) (h11 : w 11 = u64Hi (L ⟨5, by decide⟩))
    (h12 : w 12 = u64Lo (L ⟨6, by decide⟩)) (h13 : w 13 = u64Hi (L ⟨6, by decide⟩))
    (h14 : w 14 = u64Lo (L ⟨7, by decide⟩)) (h15 : w 15 = u64Hi (L ⟨7, by decide⟩))
    (h16 : w 16 = u64Lo (L ⟨8, by decide⟩)) (h17 : w 17 = u64Hi (L ⟨8, by decide⟩))
    (h18 : w 18 = u64Lo (L ⟨9, by decide⟩)) (h19 : w 19 = u64Hi (L ⟨9, by decide⟩)) :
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

private theorem cal12_of_agrees_h {cr : CryptoRegsV2} {m : CryptoMemV2} {rf : RegFile 32}
    (h : cr.agrees m rf) : cal12OfRf rf = cal12OfSym cr :=
  CurveCal12.ext (h .s0).1 (h .s1).1 (h .s2).1 (h .s3).1 (h .s4).1 (h .s5).1
    (h .s6).1 (h .s7).1 (h .s8).1 (h .s9).1 (h .s10).1 (h .s11).1

public theorem run_mc_exact (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {m0 : CryptoMemV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32}
    (hPc : st0.mach.pc = pc64 pc0) (hAg : cr0.agrees m0 st0.mach.data.regs)
    (hM : m0.Matches frame st0.mach.data.dmem)
    (pc1 : BitVec 32) (m1 : CryptoMemV2)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩).map (fun s => (s.pc, s.mem)) = some (pc1, m1)) :
    ∃ cs1 st1, cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ = some cs1 ∧
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 pc1 ∧ cs1.regs.agrees m1 st1.mach.data.regs ∧
      m1.Matches frame st1.mach.data.dmem := by
  cases hT : cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ with
  | none => rw [hT] at hRun; cases hRun
  | some cs1 =>
    rw [hT] at hRun; injection hRun with hEq
    have hP : cs1.pc = pc1 := congrArg Prod.fst hEq
    have hMe : cs1.mem = m1 := congrArg Prod.snd hEq
    obtain ⟨st1, hB, hL, hPc1, hR1, hM1⟩ := cryptoSymTraceV2_sound env tr hChk ⟨hPc, hAg, hM⟩ hT
    rw [hMe] at hR1 hM1
    exact ⟨cs1, st1, rfl, hB, hL, hPc1.trans (congrArg pc64 hP), hR1, hM1⟩

public theorem evAg {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) (r : Reg) {v : BitVec 32} (hEq : (cr.get r).eval = v) :
    rf.get r = v := (h r).1.trans hEq

public theorem c12Ag {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) {c : CurveCal12}
    (hEq : CurveCal12.mk (cr.get .s0).eval (cr.get .s1).eval (cr.get .s2).eval (cr.get .s3).eval
      (cr.get .s4).eval (cr.get .s5).eval (cr.get .s6).eval (cr.get .s7).eval
      (cr.get .s8).eval (cr.get .s9).eval (cr.get .s10).eval (cr.get .s11).eval = c) :
    cal12OfRf rf = c := (cal12_of_agrees_h h).trans hEq

private theorem rvCallee_of_cal12_eq {rf1 rf2 : RegFile 32}
    (h : cal12OfRf rf1 = cal12OfRf rf2) : ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r :=
  curveCalleeRegs_of_cal12_eq h

private theorem cal12_eq_of_rvCallee {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r) : cal12OfRf rf1 = cal12OfRf rf2 :=
  cal12_eq_of_curveCalleeRegs h

-- Exact traces for `fe2625_sub_assign` (`0x6000_f556..0x6000_f62e`)
private noncomputable def tr_sub_p1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f556#32, 2, .ADDI .sp .sp (.int64 (-144))),
  (0x6000f558#32, 2, .SW .ra ⟨.sp, (.int64 140)⟩),
  (0x6000f55a#32, 2, .SW .s0 ⟨.sp, (.int64 136)⟩), (0x6000f55c#32, 2, .SW .s1 ⟨.sp, (.int64 132)⟩),
  (0x6000f55e#32, 2, .ADD .s0 .x0 .a0), (0x6000f560#32, 4, .LUI .a6 (.int64 0x40000)),
  (0x6000f564#32, 4, .LUI .a7 (.int64 0x20000)), (0x6000f568#32, 4, .LW .t0 ⟨.a0, (.int64 0)⟩),
  (0x6000f56c#32, 4, .LW .t1 ⟨.a0, (.int64 4)⟩), (0x6000f570#32, 4, .LW .t2 ⟨.a0, (.int64 8)⟩),
  (0x6000f574#32, 4, .LW .t3 ⟨.a0, (.int64 12)⟩), (0x6000f578#32, 4, .LW .t4 ⟨.a0, (.int64 16)⟩),
  (0x6000f57c#32, 2, .LW .a3 ⟨.a0, (.int64 20)⟩), (0x6000f57e#32, 2, .LW .a4 ⟨.a0, (.int64 24)⟩),
  (0x6000f580#32, 2, .LW .a5 ⟨.a0, (.int64 28)⟩), (0x6000f582#32, 2, .LW .a0 ⟨.a0, (.int64 32)⟩),
  (0x6000f584#32, 2, .LW .a2 ⟨.s0, (.int64 36)⟩), (0x6000f586#32, 2, .ADDI .a6 .a6 (.int64 (-16))),
  (0x6000f588#32, 2, .ADDI .a7 .a7 (.int64 (-16))), (0x6000f58a#32, 2, .ADD .t0 .t0 .a6),
  (0x6000f58c#32, 2, .ADD .t1 .t1 .a7), (0x6000f58e#32, 2, .ADD .t2 .t2 .a6),
  (0x6000f590#32, 2, .ADD .t3 .t3 .a7), (0x6000f592#32, 2, .ADD .t4 .t4 .a6),
  (0x6000f594#32, 4, .ADD .s1 .a3 .a7), (0x6000f598#32, 4, .ADD .t5 .a4 .a6),
  (0x6000f59c#32, 4, .ADD .t6 .a5 .a7), (0x6000f5a0#32, 2, .ADD .a6 .a6 .a0),
  (0x6000f5a2#32, 2, .ADD .a7 .a7 .a2), (0x6000f5a4#32, 2, .LW .a0 ⟨.a1, (.int64 0)⟩),
  (0x6000f5a6#32, 2, .LW .a2 ⟨.a1, (.int64 4)⟩), (0x6000f5a8#32, 2, .LW .a4 ⟨.a1, (.int64 8)⟩),
  (0x6000f5aa#32, 2, .LW .a5 ⟨.a1, (.int64 12)⟩), (0x6000f5ac#32, 4, .SUB .a0 .t0 .a0),
  (0x6000f5b0#32, 4, .SUB .t0 .t1 .a2), (0x6000f5b4#32, 4, .SUB .t2 .t2 .a4),
  (0x6000f5b8#32, 4, .SUB .t1 .t3 .a5), (0x6000f5bc#32, 2, .LW .a2 ⟨.a1, (.int64 16)⟩),
  (0x6000f5be#32, 2, .LW .a5 ⟨.a1, (.int64 20)⟩), (0x6000f5c0#32, 2, .LW .a4 ⟨.a1, (.int64 24)⟩),
  (0x6000f5c2#32, 2, .LW .a3 ⟨.a1, (.int64 28)⟩), (0x6000f5c4#32, 4, .SUB .a2 .t4 .a2),
  (0x6000f5c8#32, 2, .SUB .s1 .s1 .a5), (0x6000f5ca#32, 2, .LW .a5 ⟨.a1, (.int64 32)⟩),
  (0x6000f5cc#32, 2, .LW .a1 ⟨.a1, (.int64 36)⟩), (0x6000f5ce#32, 4, .SUB .a4 .t5 .a4),
  (0x6000f5d2#32, 4, .SUB .a3 .t6 .a3), (0x6000f5d6#32, 4, .SUB .a5 .a6 .a5),
  (0x6000f5da#32, 4, .SUB .a1 .a7 .a1), (0x6000f5de#32, 4, .ADDI .a0 .a0 (.int64 (-288))),
  (0x6000f5e2#32, 2, .SW .t2 ⟨.sp, (.int64 64)⟩), (0x6000f5e4#32, 2, .SW .x0 ⟨.sp, (.int64 68)⟩),
  (0x6000f5e6#32, 2, .SW .t1 ⟨.sp, (.int64 72)⟩), (0x6000f5e8#32, 2, .SW .x0 ⟨.sp, (.int64 76)⟩),
  (0x6000f5ea#32, 2, .SW .a2 ⟨.sp, (.int64 80)⟩), (0x6000f5ec#32, 2, .SW .x0 ⟨.sp, (.int64 84)⟩),
  (0x6000f5ee#32, 2, .SW .s1 ⟨.sp, (.int64 88)⟩), (0x6000f5f0#32, 2, .SW .x0 ⟨.sp, (.int64 92)⟩),
  (0x6000f5f2#32, 2, .SW .a4 ⟨.sp, (.int64 96)⟩), (0x6000f5f4#32, 2, .SW .x0 ⟨.sp, (.int64 100)⟩),
  (0x6000f5f6#32, 2, .SW .a3 ⟨.sp, (.int64 104)⟩), (0x6000f5f8#32, 2, .SW .x0 ⟨.sp, (.int64 108)⟩),
  (0x6000f5fa#32, 2, .SW .a0 ⟨.sp, (.int64 48)⟩), (0x6000f5fc#32, 2, .SW .x0 ⟨.sp, (.int64 52)⟩),
  (0x6000f5fe#32, 2, .SW .t0 ⟨.sp, (.int64 56)⟩), (0x6000f600#32, 2, .SW .x0 ⟨.sp, (.int64 60)⟩),
  (0x6000f602#32, 2, .SW .a5 ⟨.sp, (.int64 112)⟩), (0x6000f604#32, 2, .SW .x0 ⟨.sp, (.int64 116)⟩),
  (0x6000f606#32, 2, .SW .a1 ⟨.sp, (.int64 120)⟩), (0x6000f608#32, 2, .SW .x0 ⟨.sp, (.int64 124)⟩),
  (0x6000f60a#32, 2, .ADDI .a0 .sp (.int64 8)), (0x6000f60c#32, 2, .ADDI .a1 .sp (.int64 48)),
  (0x6000f60e#32, 4, .AUIPC .ra (.int64 0x0)), (0x6000f612#32, 4, .JALR .ra .ra (.int64 (-744)))
]
private noncomputable def tr_sub_mid : List (BitVec 32 × Nat × Operation) := [
  (0x6000f616#32, 2, .ADDI .a1 .sp (.int64 8)), (0x6000f618#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x6000f61c#32, 2, .ADD .a0 .x0 .s0), (0x6000f61e#32, 4, .AUIPC .ra (.int64 0x4)),
  (0x6000f622#32, 4, .JALR .ra .ra (.int64 2006))
]
private noncomputable def tr_sub_epi : List (BitVec 32 × Nat × Operation) := [
  (0x6000f626#32, 2, .LW .ra ⟨.sp, (.int64 140)⟩), (0x6000f628#32, 2, .LW .s0 ⟨.sp, (.int64 136)⟩),
  (0x6000f62a#32, 2, .LW .s1 ⟨.sp, (.int64 132)⟩), (0x6000f62c#32, 2, .ADDI .sp .sp (.int64 144))
]

private theorem chk_sub_p1 : boot0CheckTrace tr_sub_p1 := by decide
private theorem chk_sub_mid : boot0CheckTrace tr_sub_mid := by decide
private theorem chk_sub_epi : boot0CheckTrace tr_sub_epi := by decide
private theorem boot0_sub_ret :
    boot0FetchDecode 0x6000f62e#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private structure Prep10Ckpt where
  pc : BitVec 32
  sp : BitVec 32
  ra : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  cal : CurveCal12
  r0Meta : BitVec 32 × Nat × Bool
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  w4 : BitVec 32
  w5 : BitVec 32
  w6 : BitVec 32
  w7 : BitVec 32
  w8 : BitVec 32
  w9 : BitVec 32
  hiZero : Bool
  sav0 : BitVec 32
  sav1 : BitVec 32
  sav2 : BitVec 32

private structure SmallCkpt where
  pc : BitVec 32
  sp : BitVec 32
  ra : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  cal : CurveCal12

private theorem run_small_empty (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {m : CryptoMemV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32}
    (hPc : st0.mach.pc = pc64 pc0) (hAg : cr0.agrees m st0.mach.data.regs)
    (hM : m.Matches frame st0.mach.data.dmem)
    (exp : SmallCkpt)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, m⟩).map (fun cs =>
      (SmallCkpt.mk cs.pc (cs.regs.get .sp).eval (cs.regs.get .ra).eval
        (cs.regs.get .a0).eval (cs.regs.get .a1).eval (cs.regs.get .a2).eval
        (cal12OfSym cs.regs), cs.mem)) = some (exp, m)) :
    ∃ st1, Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 exp.pc ∧ st1.mach.data.regs.get .sp = exp.sp ∧
      st1.mach.data.regs.get .ra = exp.ra ∧ st1.mach.data.regs.get .a0 = exp.a0 ∧
      st1.mach.data.regs.get .a1 = exp.a1 ∧ st1.mach.data.regs.get .a2 = exp.a2 ∧
      cal12OfRf st1.mach.data.regs = exp.cal ∧ m.Matches frame st1.mach.data.dmem := by
  obtain ⟨⟨_, _, m1⟩, st1, hB, hL, ⟨hP, hR, hMe⟩, hEq⟩ :=
    cryptoSymTraceV2_checkpoint env tr hChk ⟨pc0, cr0, m⟩ frame st0
      (fun cs => (SmallCkpt.mk cs.pc (cs.regs.get .sp).eval (cs.regs.get .ra).eval
        (cs.regs.get .a0).eval (cs.regs.get .a1).eval (cs.regs.get .a2).eval
        (cal12OfSym cs.regs), cs.mem)) (exp, m) ⟨hPc, hAg, hM⟩ hRun
  have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
  dsimp only at h1 h2; subst h2
  exact ⟨st1, hB, hL, hP.trans (congrArg pc64 (congrArg SmallCkpt.pc h1)),
    (hR .sp).1.trans (congrArg SmallCkpt.sp h1), (hR .ra).1.trans (congrArg SmallCkpt.ra h1),
    (hR .a0).1.trans (congrArg SmallCkpt.a0 h1), (hR .a1).1.trans (congrArg SmallCkpt.a1 h1),
    (hR .a2).1.trans (congrArg SmallCkpt.a2 h1),
    (cal12_of_agrees_h hR).trans (congrArg SmallCkpt.cal h1), hMe⟩

/-- **Full-Return V2 Machine-Code Proof of `FieldElement2625::sub_assign` (`0x6000_f556`) on
`bao1x-boot0.img`:**
Executes `Boot0Steps` to exact return PC `ra` with ZERO MMIO events, overwrites `pA` in-place
with `outW` satisfying `fe2625Val outW % p25519 = feSub (fe2625Val aW) (fe2625Val bW)` and
`Fe2625TightBound`, and preserves `sp`, ALL 12 `rvCalleeSaved`, `pB`, and exact `frame`. -/
public theorem fe2625_sub_assign_v2 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA pB ra : BitVec 32) (stackW aW bW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_SUB_ASSIGN)
    (hSp : st.mach.data.regs.get .sp = spBase + 176#32)
    (hA0 : st.mach.data.regs.get .a0 = pA) (hA1 : st.mach.data.regs.get .a1 = pB)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 44 stackW).Valid)
    (hVA : (CryptoRegionV2.word pA 10 aW).Valid)
    (hVB : (CryptoRegionV2.word pB 10 bW).Valid)
    (hANoWrap : pA.toNat + 40 < 2 ^ 32)
    (hSpNoWrap : spBase.toNat + 176 < 2 ^ 32)
    (hABnd : ∀ i < 10, (aW i).toNat < 2 ^ 27) (hBBnd : ∀ i < 10, (bW i).toNat < 2 ^ 27)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 44 stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 176#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 44 stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 outW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        feSub (fe2625Val (fun i => aW i.val)) (fe2625Val (fun i => bW i.val)) ∧
      Fe2625TightBound (fun i => outW i.val) := by
  let rf0 := st.mach.data.regs
  let spF : BitVec 32 := spBase + 32#32
  have hSplitSt := wordRegionV2_valid_split (n1 := 8) (n2 := 36) (by decide) hV0
  have hVCal : (CryptoRegionV2.word spBase 8 stackW).Valid := hSplitSt.1
  have hVF : (CryptoRegionV2.word spF 36 (fun i => stackW (8 + i))).Valid := by
    simpa only [spF, show BitVec.ofNat 32 (4 * 8) = 32#32 from rfl] using hSplitSt.2
  have hSpEq : spBase + 176#32 = spF + 144#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  let t0 := WordTree4.ofFn 3 (fun i => stackW (8 + i))
  let m0 : CryptoMemV2 :=
    ⟨.wordTree spF 3 36 t0, .word pA 10 aW, .word pB 10 bW, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 144#32), (.a0, .ptr 1 pA 0#32), (.a1, .ptr 2 pB 0#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp.trans hSpEq, rfl⟩
    · exact ⟨by simp, by rw [hA0]; simp [RVal.eval], rfl⟩
    · exact ⟨by simp, by rw [hA1]; simp [RVal.eval], rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
  have hM0 : m0.Matches ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame)
      st.mach.data.dmem := by
    apply cryptoMemV2_mk3_matches
      (r0 := .wordTree spF 3 36 t0) (r1 := .word pA 10 aW) (r2 := .word pB 10 bW)
      ⟨hVF.1, hVF.2, by decide, WordTree4.wf_ofFn 3 _⟩ hVA hVB
    rw [← wordRegionV2_eq_wordTree spF 3 36 (fun i => stackW (8 + i)) (by decide)]
    rw [wordRegionV2_split_at spBase 8 36 stackW (by decide)] at hMem
    exact sep_ac (by rw [show BitVec.ofNat 32 (4 * 8) = 32#32 from rfl]; dsimp only [spF]; ac_rfl)
      hMem
  let get1 (cs : CryptoSymStateV2) :=
    match cs with
    | ⟨pc, rg, ⟨q0, q1, q2, q3, q4, q5⟩⟩ =>
      let g (i : Nat) : BitVec 32 := match q0 with | .wordTree _ 3 _ tr => tr.get 3 i | _ => 0#32
      let hz : Bool :=
        (g 13 == 0#32) && (g 15 == 0#32) && (g 17 == 0#32) && (g 19 == 0#32) && (g 21 == 0#32) &&
        (g 23 == 0#32) && (g 25 == 0#32) && (g 27 == 0#32) && (g 29 == 0#32) && (g 31 == 0#32)
      (Prep10Ckpt.mk pc (rg.get .sp).eval (rg.get .ra).eval (rg.get .a0).eval (rg.get .a1).eval
        (cal12OfSym rg) (q0.base, q0.size, match q0 with | .wordTree _ 3 _ _ => true | _ => false)
        (g 12) (g 14) (g 16) (g 18) (g 20) (g 22) (g 24) (g 26) (g 28) (g 30) hz
        (g 35) (g 34) (g 33), q1, q2, q3, q4, q5)
  let exp1 : Prep10Ckpt :=
    ⟨PC_FE2625_REDUCE, spF + 0#32, 0x6000f616#32, spF + 8#32, spF + 48#32,
     ⟨pA + 0#32, (aW 5 + 0x1ffffff0#32) - bW 5, rf0.X18, rf0.X19, rf0.X20, rf0.X21, rf0.X22,
      rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩,
     (spF, 144, true),
     ((aW 0 + 0x3ffffff0#32) - bW 0) + 0xfffffee0#32,
     (aW 1 + 0x1ffffff0#32) - bW 1, (aW 2 + 0x3ffffff0#32) - bW 2,
     (aW 3 + 0x1ffffff0#32) - bW 3, (aW 4 + 0x3ffffff0#32) - bW 4,
     (aW 5 + 0x1ffffff0#32) - bW 5, (aW 6 + 0x3ffffff0#32) - bW 6,
     (aW 7 + 0x1ffffff0#32) - bW 7, (0x3ffffff0#32 + aW 8) - bW 8,
     (0x1ffffff0#32 + aW 9) - bW 9, true, ra, rf0.X8, rf0.X9⟩
  obtain ⟨⟨_, _, ⟨q0, q1, q2, q3, q4, q5⟩⟩, st1, hB1, hL1, ⟨hPc1, hR1, hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sub_p1 chk_sub_p1 ⟨PC_FE2625_SUB_ASSIGN, r0, m0⟩
      ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame) st get1
      (exp1, .word pA 10 aW, .word pB 10 bW, .empty, .empty, .empty) ⟨hPc, hAg0, hM0⟩ rfl
  have hC1 := congrArg Prod.fst hCk1
  have hQ1 : q1 = .word pA 10 aW := congrArg (fun x => x.2.1) hCk1
  have hQ2 : q2 = .word pB 10 bW := congrArg (fun x => x.2.2.1) hCk1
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
    cases d0 with | zero => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | succ d0 =>
    cases d0 with | succ _ => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | zero =>
    have hb0 : b0 = spF := congrArg (fun x => x.r0Meta.1) hC1
    have hn0 : 4 * n0 = 144 := congrArg (fun x => x.r0Meta.2.1) hC1
    have hn36 : n0 = 36 := by omega
    subst b0; subst hn36
    let wF1 : Nat → BitVec 32 := fun i => tr1.get 3 i
    have hD1 : st1.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
        (CryptoRegionV2.word spF 2 wF1).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 10 (fun i => wF1 (2 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 48#32) 20 (fun i => wF1 (12 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 128#32) 4 (fun i => wF1 (32 + i))).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame := by
      have hSep := (cryptoMemV2_mk3_unmatch hM1).2.2.2
      change st1.mach.data.dmem =⋆
        (CryptoRegionV2.word spF 36 wF1).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆
        ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame) at hSep
      rw [wordRegionV2_split_at spF 2 34 wF1 (by decide),
          wordRegionV2_split_at (spF + BitVec.ofNat 32 (4 * 2)) 10 24
            (fun i => wF1 (2 + i)) (by decide),
          wordRegionV2_split_at (spF + BitVec.ofNat 32 (4 * 2) + BitVec.ofNat 32 (4 * 10)) 20 4
            (fun i => wF1 (2 + (10 + i))) (by decide)] at hSep
      have ha1 : BitVec.ofNat 32 (4 * 2) = 8#32 := rfl
      have ha2 : spF + 8#32 + BitVec.ofNat 32 (4 * 10) = spF + 48#32 := by
        rw [BitVec.add_assoc]; rfl
      have ha3 : spF + 48#32 + BitVec.ofNat 32 (4 * 20) = spF + 128#32 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha1, ha2, ha3,
          show (fun i => wF1 (2 + (10 + i))) = fun i => wF1 (12 + i) from
            funext fun i => by congr 1; omega,
          show (fun i => wF1 (2 + (10 + (20 + i)))) = fun i => wF1 (32 + i) from
            funext fun i => by congr 1; omega] at hSep
      exact sep_ac (by ac_rfl) hSep
    -- Build `L` and call `fe2625_reduce_tight_v2`
    let L : Fin 10 → BitVec 64 := fun i => (aW i.val + p16LimbH i - bW i.val).zeroExtend 64
    obtain ⟨hLBnd, hLMod⟩ := fe2625_sub_alg_h (fun i => aW i.val) (fun i => bW i.val)
      (fun i => hABnd i.val i.isLt) (fun i => hBBnd i.val i.isLt)
    have hHz := hz10_elim (congrArg Prep10Ckpt.hiZero hC1)
    obtain ⟨hLo, hHi⟩ := fin10_cases_lo_hi (fun i => wF1 (12 + i)) L
      ((congrArg Prep10Ckpt.w0 hC1).trans ((sub0_id (aW 0) (bW 0)).trans (u64Lo_zext32_h _).symm))
      ((eq_of_beq hHz.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w1 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w2 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w3 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w4 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w5 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w6 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w7 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w8 hC1).trans (by
        dsimp only [exp1, L, p16LimbH]; rw [BitVec.add_comm]; exact (u64Lo_zext32_h _).symm))
      ((eq_of_beq hHz.2.2.2.2.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w9 hC1).trans (by
        dsimp only [exp1, L, p16LimbH]; rw [BitVec.add_comm]; exact (u64Lo_zext32_h _).symm))
      ((eq_of_beq hHz.2.2.2.2.2.2.2.2.2).trans (u64Hi_zext32_h _).symm)
    have hVOut : (CryptoRegionV2.word (spF + 8#32) 10 (fun i => wF1 (2 + i))).Valid := by
      have h := wordRegionV2_valid_offset hVF (off := 2) (m := 10) (by decide) (by decide)
      exact ⟨h.1, h.2⟩
    have hVIn : (CryptoRegionV2.word (spF + 48#32) 20 (fun i => wF1 (12 + i))).Valid := by
      have h := wordRegionV2_valid_offset hVF (off := 12) (m := 20) (by decide) (by decide)
      exact ⟨h.1, h.2⟩
    have hVSav : (CryptoRegionV2.word (spF + 128#32) 4 (fun i => wF1 (32 + i))).Valid := by
      have h := wordRegionV2_valid_offset hVF (off := 32) (m := 4) (by decide) (by decide)
      exact ⟨h.1, h.2⟩
    let frRed :=
      (CryptoRegionV2.word spF 2 wF1).asSep ⋆
      (CryptoRegionV2.word (spF + 128#32) 4 (fun i => wF1 (32 + i))).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame
    obtain ⟨st2, calW2, outW, inW2, hB2, hL2, hPc2, hSp2, hCal2, hD2, hOutMod, hOutTight⟩ :=
      fe2625_reduce_tight_v2 env st1 frRed spBase (spF + 8#32) (spF + 48#32) 0x6000f616#32
        stackW (fun i => wF1 (2 + i)) (fun i => wF1 (12 + i)) L
        (hPc1.trans (congrArg pc64 (congrArg Prep10Ckpt.pc hC1)))
        (((hR1 .sp).1.trans (congrArg Prep10Ckpt.sp hC1)).trans (BitVec.add_zero spF))
        ((hR1 .a0).1.trans (congrArg Prep10Ckpt.a0 hC1))
        ((hR1 .a1).1.trans (congrArg Prep10Ckpt.a1 hC1))
        ((hR1 .ra).1.trans (congrArg Prep10Ckpt.ra hC1)) (by decide)
        hVCal hVOut hVIn hLo hHi (fun i => Nat.lt_trans (hLBnd i) (by decide))
        (sep_ac (by dsimp only [frRed]; ac_rfl) hD1)
    have hCal2Eq : cal12OfRf st2.mach.data.regs = exp1.cal :=
      (cal12_eq_of_rvCallee hCal2).trans
        ((cal12_of_agrees_h hR1).trans (congrArg Prep10Ckpt.cal hC1))
    -- Mid 5 insns -> call `memcpy(a0 = pA, a1 = spF + 8, a2 = 40)`
    let m2 : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
    let r2 : CryptoRegsV2 := mkCryptoRegsV2 st2.mach.data.regs [(.sp, .val spF), (.s0, .val pA)]
    have hAg2 : r2.agrees m2 st2.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, hSp2, trivial⟩
      · exact ⟨by simp, (congrArg CurveCal12.s0 hCal2Eq).trans (BitVec.add_zero pA), trivial⟩
    have hM2 : m2.Matches (Eq st2.mach.data.dmem) st2.mach.data.dmem := by
      refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep, m2]
      simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]
    obtain ⟨st3, hB3, hL3, hPc3, hSp3, hRa3, hA0_3, hA1_3, hA2_3, hCal3, hM3⟩ :=
      run_small_empty env tr_sub_mid chk_sub_mid hPc2 hAg2 hM2
        ⟨PC_MEMCPY, spF, 0x6000f626#32, 0#32 + pA, spF + 8#32, 40#32,
         ⟨pA, st2.mach.data.regs.X9, st2.mach.data.regs.X18, st2.mach.data.regs.X19,
          st2.mach.data.regs.X20, st2.mach.data.regs.X21, st2.mach.data.regs.X22,
          st2.mach.data.regs.X23, st2.mach.data.regs.X24, st2.mach.data.regs.X25,
          st2.mach.data.regs.X26, st2.mach.data.regs.X27⟩⟩ rfl
    have hCal3Eq : cal12OfRf st3.mach.data.regs = cal12OfRf st2.mach.data.regs := by
      rw [hCal3]
      exact CurveCal12.ext ((congrArg CurveCal12.s0 hCal2Eq).trans (BitVec.add_zero pA)).symm
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hD3Eq : st3.mach.data.dmem = st2.mach.data.dmem := by
      have h := hM3.2.2.2.2.2.2; dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep, m2] at h
      simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at h; exact h.symm
    have hMcSp : spBase + 16#32 + 16#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
    have hMcSpNat : (spBase + 16#32).toNat = spBase.toNat + 16 := by
      rw [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    have hSpFNat : spF.toNat = spBase.toNat + 32 := by
      dsimp only [spF]; rw [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    have hOutNat : (spF + 8#32).toNat = spF.toNat + 8 := by
      rw [BitVec.toNat_add, show (8#32 : BitVec 32).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    let frMc :=
      (CryptoRegionV2.word spBase 4 calW2).asSep ⋆
      (CryptoRegionV2.word spF 2 wF1).asSep ⋆
      (CryptoRegionV2.word (spF + 48#32) 20 inW2).asSep ⋆
      (CryptoRegionV2.word (spF + 128#32) 4 (fun i => wF1 (32 + i))).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame
    have hD3Mc : st3.mach.data.dmem =⋆
        (CryptoRegionV2.word (spBase + 16#32) 4 (fun i => calW2 (4 + i))).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 10 outW).asSep ⋆ frMc := by
      rw [hD3Eq]; rw [wordRegionV2_split_at spBase 4 4 calW2 (by decide)] at hD2
      exact sep_ac (by
        rw [show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl]
        dsimp only [frRed, frMc]; ac_rfl) hD2
    obtain ⟨kMc, st4, mcStk', hBMc, hLMc, hPc4, _, hSp4, hCal4, hD4⟩ :=
      bao1xBoot0_memcpy_aligned_correct env st3 frMc (spBase + 16#32) pA (spF + 8#32) 0x6000f626#32
        10 (fun i => calW2 (4 + i)) aW outW hPc3 (hSp3.trans hMcSp.symm)
        (hA0_3.trans (BitVec.zero_add pA)) hA1_3 hA2_3 hRa3 (by decide) (by decide)
        (by rw [hMcSpNat]; have := hV0.1; omega) (by rw [hMcSpNat]; omega)
        hVA.1 hANoWrap (by rw [hOutNat, hSpFNat]; have := hV0.1; omega)
        (by rw [hOutNat, hSpFNat]; omega) hD3Mc
    -- Epilogue (4 insns) + `ret`
    let m4 : CryptoMemV2 :=
      ⟨.word (spF + 128#32) 4 (fun i => wF1 (32 + i)), .empty, .empty, .empty, .empty, .empty⟩
    let r4 : CryptoRegsV2 :=
      mkCryptoRegsV2 st4.mach.data.regs [(.sp, .ptr 0 (spF + 128#32) (-128#32))]
    have hSp4Off : spF = (spF + 128#32) + (-128#32) := by rw [BitVec.add_assoc]; simp
    have hAg4 : r4.agrees m4 st4.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, (hSp4.trans hMcSp).trans hSp4Off, rfl⟩
    let frEpi :=
      (CryptoRegionV2.word (spBase + 16#32) 4 mcStk').asSep ⋆
      (CryptoRegionV2.word pA 10 outW).asSep ⋆
      (CryptoRegionV2.word (spF + 8#32) 10 outW).asSep ⋆
      (CryptoRegionV2.word spBase 4 calW2).asSep ⋆
      (CryptoRegionV2.word spF 2 wF1).asSep ⋆
      (CryptoRegionV2.word (spF + 48#32) 20 inW2).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame
    have hM4 : m4.Matches frEpi st4.mach.data.dmem :=
      cryptoMemV2_mk1_matches hVSav (sep_ac (by dsimp only [frMc, frEpi]; ac_rfl) hD4)
    have hCal4Eq : cal12OfRf st4.mach.data.regs = exp1.cal :=
      (cal12_eq_of_rvCallee hCal4).trans (hCal3Eq.trans hCal2Eq)
    have hSavRa : wF1 35 = ra := congrArg Prep10Ckpt.sav0 hC1
    have hSavS0 : wF1 34 = rf0.X8 := congrArg Prep10Ckpt.sav1 hC1
    have hSavS1 : wF1 33 = rf0.X9 := congrArg Prep10Ckpt.sav2 hC1
    obtain ⟨st5, hB5, hL5, hPc5, hSp5, hRa5, _, _, _, hCal5, hM5⟩ :=
      run_small_empty env tr_sub_epi chk_sub_epi hPc4 hAg4 hM4
        ⟨0x6000f62e#32, (spF + 128#32) + 16#32, wF1 35,
         st4.mach.data.regs.X10, st4.mach.data.regs.X11, st4.mach.data.regs.X12,
         ⟨wF1 34, wF1 33, st4.mach.data.regs.X18, st4.mach.data.regs.X19,
          st4.mach.data.regs.X20, st4.mach.data.regs.X21, st4.mach.data.regs.X22,
          st4.mach.data.regs.X23, st4.mach.data.regs.X24, st4.mach.data.regs.X25,
          st4.mach.data.regs.X26, st4.mach.data.regs.X27⟩⟩ rfl
    obtain ⟨st6, hRet, hL6, hPc6, hR6, hD6⟩ :=
      boot0Step_ret env hPc5 (hRa5.trans hSavRa) hRaAl boot0_sub_ret
    obtain ⟨stCal8, hGCal⟩ := glue2 (b := spBase) (n1 := 4) (n2 := 4) calW2 mcStk' (by decide)
    obtain ⟨stF12, hGF12⟩ := glue2 (b := spF) (n1 := 2) (n2 := 10) wF1 outW (by decide)
    obtain ⟨stF32, hGF32⟩ := glue2 (b := spF) (n1 := 12) (n2 := 20) stF12 inW2 (by decide)
    obtain ⟨stF36, hGF36⟩ := glue2 (b := spF) (n1 := 32) (n2 := 4) stF32
      (fun i => wF1 (32 + i)) (by decide)
    obtain ⟨stackW', hGAll⟩ := glue2 (b := spBase) (n1 := 8) (n2 := 36) stCal8 stF36 (by decide)
    have hD6Final : st6.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 44 stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 outW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame := by
      have h5 := (cryptoMemV2_mk1_unmatch hM5).2
      rw [hD6, ← hGAll, ← hGCal, ← hGF36, ← hGF32, ← hGF12]
      exact sep_ac (by
        rw [show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl,
            show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
            show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl,
            show BitVec.ofNat 32 (4 * 32) = 128#32 from rfl]
        dsimp only [spF, frEpi]; ac_rfl) h5
    have hCal6 : cal12OfRf st6.mach.data.regs = cal12OfRf rf0 := by
      rw [hR6, hCal5]; dsimp only; rw [hSavS0, hSavS1]
      apply CurveCal12.ext <;> dsimp only [cal12OfRf]
      · exact congrArg CurveCal12.s2 hCal4Eq
      · exact congrArg CurveCal12.s3 hCal4Eq
      · exact congrArg CurveCal12.s4 hCal4Eq
      · exact congrArg CurveCal12.s5 hCal4Eq
      · exact congrArg CurveCal12.s6 hCal4Eq
      · exact congrArg CurveCal12.s7 hCal4Eq
      · exact congrArg CurveCal12.s8 hCal4Eq
      · exact congrArg CurveCal12.s9 hCal4Eq
      · exact congrArg CurveCal12.s10 hCal4Eq
      · exact congrArg CurveCal12.s11 hCal4Eq
    refine ⟨_, st6, stackW', outW,
      (((hB1.trans hB2).trans hB3).trans hBMc).trans (hB5.trans (boot0Steps_one hRet)),
      hL6.trans (hL5.trans (hLMc.trans (hL3.trans (hL2.trans hL1)))),
      hPc6, by rw [hR6, hSp5]; dsimp only [spF]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
      rvCallee_of_cal12_eq hCal6, hD6Final, hOutMod.trans hLMod, hOutTight⟩

-- Exact traces for `fe2625_neg` (`0x6001_0fd0..0x6001_1076`)
private noncomputable def tr_neg_p1 : List (BitVec 32 × Nat × Operation) := [
  (0x60010fd0#32, 2, .ADDI .sp .sp (.int64 (-128))),
  (0x60010fd2#32, 2, .SW .ra ⟨.sp, (.int64 124)⟩),
  (0x60010fd4#32, 2, .SW .s0 ⟨.sp, (.int64 120)⟩), (0x60010fd6#32, 2, .ADD .s0 .x0 .a0),
  (0x60010fd8#32, 4, .LUI .a6 (.int64 0x40000)), (0x60010fdc#32, 4, .LW .t0 ⟨.a0, (.int64 0)⟩),
  (0x60010fe0#32, 4, .LW .a7 ⟨.a0, (.int64 4)⟩), (0x60010fe4#32, 4, .LW .t3 ⟨.a0, (.int64 8)⟩),
  (0x60010fe8#32, 4, .LW .t1 ⟨.a0, (.int64 12)⟩), (0x60010fec#32, 2, .LW .a5 ⟨.a0, (.int64 16)⟩),
  (0x60010fee#32, 4, .LW .t2 ⟨.a0, (.int64 20)⟩), (0x60010ff2#32, 2, .LW .a2 ⟨.a0, (.int64 24)⟩),
  (0x60010ff4#32, 2, .LW .a1 ⟨.a0, (.int64 28)⟩), (0x60010ff6#32, 2, .LW .a4 ⟨.a0, (.int64 32)⟩),
  (0x60010ff8#32, 2, .LW .a0 ⟨.a0, (.int64 36)⟩), (0x60010ffa#32, 2, .ADDI .a6 .a6 (.int64 (-16))),
  (0x60010ffc#32, 4, .SUB .a3 .a6 .t0), (0x60011000#32, 4, .SUB .t0 .a6 .t3),
  (0x60011004#32, 4, .SUB .t4 .a6 .a5), (0x60011008#32, 4, .SUB .t3 .a6 .a2),
  (0x6001100c#32, 4, .SUB .a6 .a6 .a4), (0x60011010#32, 4, .LUI .a4 (.int64 0x20000)),
  (0x60011014#32, 2, .ADDI .a4 .a4 (.int64 (-16))), (0x60011016#32, 4, .SUB .a7 .a4 .a7),
  (0x6001101a#32, 4, .SUB .a2 .a4 .t1), (0x6001101e#32, 4, .SUB .a5 .a4 .t2),
  (0x60011022#32, 4, .SUB .a1 .a4 .a1), (0x60011026#32, 2, .SUB .a4 .a4 .a0),
  (0x60011028#32, 4, .ADDI .a0 .a3 (.int64 (-288))), (0x6001102c#32, 2, .SW .t0 ⟨.sp, (.int64 16)⟩),
  (0x6001102e#32, 2, .SW .x0 ⟨.sp, (.int64 20)⟩), (0x60011030#32, 2, .SW .a2 ⟨.sp, (.int64 24)⟩),
  (0x60011032#32, 2, .SW .x0 ⟨.sp, (.int64 28)⟩), (0x60011034#32, 2, .SW .t4 ⟨.sp, (.int64 32)⟩),
  (0x60011036#32, 2, .SW .x0 ⟨.sp, (.int64 36)⟩), (0x60011038#32, 2, .SW .a5 ⟨.sp, (.int64 40)⟩),
  (0x6001103a#32, 2, .SW .x0 ⟨.sp, (.int64 44)⟩), (0x6001103c#32, 2, .SW .t3 ⟨.sp, (.int64 48)⟩),
  (0x6001103e#32, 2, .SW .x0 ⟨.sp, (.int64 52)⟩), (0x60011040#32, 2, .SW .a1 ⟨.sp, (.int64 56)⟩),
  (0x60011042#32, 2, .SW .x0 ⟨.sp, (.int64 60)⟩), (0x60011044#32, 2, .SW .a0 ⟨.sp, (.int64 0)⟩),
  (0x60011046#32, 2, .SW .x0 ⟨.sp, (.int64 4)⟩), (0x60011048#32, 2, .SW .a7 ⟨.sp, (.int64 8)⟩),
  (0x6001104a#32, 2, .SW .x0 ⟨.sp, (.int64 12)⟩), (0x6001104c#32, 2, .SW .a6 ⟨.sp, (.int64 64)⟩),
  (0x6001104e#32, 2, .SW .x0 ⟨.sp, (.int64 68)⟩), (0x60011050#32, 2, .SW .a4 ⟨.sp, (.int64 72)⟩),
  (0x60011052#32, 2, .SW .x0 ⟨.sp, (.int64 76)⟩), (0x60011054#32, 2, .ADDI .a0 .sp (.int64 80)),
  (0x60011056#32, 2, .ADD .a1 .x0 .sp), (0x60011058#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x6001105c#32, 4, .JALR .ra .ra (.int64 718))
]
private noncomputable def tr_neg_mid : List (BitVec 32 × Nat × Operation) := [
  (0x60011060#32, 2, .ADDI .a1 .sp (.int64 80)), (0x60011062#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x60011066#32, 2, .ADD .a0 .x0 .s0), (0x60011068#32, 4, .AUIPC .ra (.int64 0x3)),
  (0x6001106c#32, 4, .JALR .ra .ra (.int64 (-628)))
]
private noncomputable def tr_neg_epi : List (BitVec 32 × Nat × Operation) := [
  (0x60011070#32, 2, .LW .ra ⟨.sp, (.int64 124)⟩), (0x60011072#32, 2, .LW .s0 ⟨.sp, (.int64 120)⟩),
  (0x60011074#32, 2, .ADDI .sp .sp (.int64 128))
]

private theorem chk_neg_p1 : boot0CheckTrace tr_neg_p1 := by decide
private theorem chk_neg_mid : boot0CheckTrace tr_neg_mid := by decide
private theorem chk_neg_epi : boot0CheckTrace tr_neg_epi := by decide
private theorem boot0_neg_ret :
    boot0FetchDecode 0x60011076#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-- **Full-Return V2 Machine-Code Proof of `FieldElement2625::neg` (`0x6001_0fd0`) on
`bao1x-boot0.img`:**
Executes `Boot0Steps` to exact return PC `ra` with ZERO MMIO events, overwrites `pA` in-place
with `outW` satisfying `fe2625Val outW % p25519 = feNeg (fe2625Val aW)` and `Fe2625TightBound`,
and preserves `sp`, ALL 12 `rvCalleeSaved`, and exact `frame`. -/
public theorem fe2625_neg_v2 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA ra : BitVec 32) (stackW aW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_NEG)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pA)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 40 stackW).Valid)
    (hVA : (CryptoRegionV2.word pA 10 aW).Valid)
    (hANoWrap : pA.toNat + 40 < 2 ^ 32)
    (hSpNoWrap : spBase.toNat + 160 < 2 ^ 32)
    (hABnd : ∀ i < 10, (aW i).toNat < 2 ^ 27)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 160#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 40 stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 outW).asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 = feNeg (fe2625Val (fun i => aW i.val)) ∧
      Fe2625TightBound (fun i => outW i.val) := by
  let rf0 := st.mach.data.regs
  let spF : BitVec 32 := spBase + 32#32
  have hSplitSt := wordRegionV2_valid_split (n1 := 8) (n2 := 32) (by decide) hV0
  have hVCal : (CryptoRegionV2.word spBase 8 stackW).Valid := hSplitSt.1
  have hVF : (CryptoRegionV2.word spF 32 (fun i => stackW (8 + i))).Valid := by
    simpa only [spF, show BitVec.ofNat 32 (4 * 8) = 32#32 from rfl] using hSplitSt.2
  have hSpEq : spBase + 160#32 = spF + 128#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  let t0 := WordTree4.ofFn 3 (fun i => stackW (8 + i))
  let m0 : CryptoMemV2 :=
    ⟨.wordTree spF 3 32 t0, .word pA 10 aW, .empty, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 128#32), (.a0, .ptr 1 pA 0#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, hSp.trans hSpEq, rfl⟩
    · exact ⟨by simp, by rw [hA0]; simp [RVal.eval], rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
  have hM0 : m0.Matches ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame)
      st.mach.data.dmem := by
    apply cryptoMemV2_mk2_matches
      (r0 := .wordTree spF 3 32 t0) (r1 := .word pA 10 aW)
      ⟨hVF.1, hVF.2, by decide, WordTree4.wf_ofFn 3 _⟩ hVA
    rw [← wordRegionV2_eq_wordTree spF 3 32 (fun i => stackW (8 + i)) (by decide)]
    rw [wordRegionV2_split_at spBase 8 32 stackW (by decide)] at hMem
    exact sep_ac (by rw [show BitVec.ofNat 32 (4 * 8) = 32#32 from rfl]; dsimp only [spF]; ac_rfl)
      hMem
  let get1 (cs : CryptoSymStateV2) :=
    match cs with
    | ⟨pc, rg, ⟨q0, q1, q2, q3, q4, q5⟩⟩ =>
      let g (i : Nat) : BitVec 32 := match q0 with | .wordTree _ 3 _ tr => tr.get 3 i | _ => 0#32
      let hz : Bool :=
        (g 1 == 0#32) && (g 3 == 0#32) && (g 5 == 0#32) && (g 7 == 0#32) && (g 9 == 0#32) &&
        (g 11 == 0#32) && (g 13 == 0#32) && (g 15 == 0#32) && (g 17 == 0#32) && (g 19 == 0#32)
      (Prep10Ckpt.mk pc (rg.get .sp).eval (rg.get .ra).eval (rg.get .a0).eval (rg.get .a1).eval
        (cal12OfSym rg) (q0.base, q0.size, match q0 with | .wordTree _ 3 _ _ => true | _ => false)
        (g 0) (g 2) (g 4) (g 6) (g 8) (g 10) (g 12) (g 14) (g 16) (g 18) hz
        (g 31) (g 30) 0#32, q1, q2, q3, q4, q5)
  let exp1 : Prep10Ckpt :=
    ⟨PC_FE2625_REDUCE, spF + 0#32, 0x60011060#32, spF + 80#32, spF + 0#32,
     ⟨pA + 0#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20, rf0.X21, rf0.X22, rf0.X23,
      rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩,
     (spF, 128, true),
     (0x3ffffff0#32 - aW 0) + 0xfffffee0#32,
     0x1ffffff0#32 - aW 1, 0x3ffffff0#32 - aW 2, 0x1ffffff0#32 - aW 3, 0x3ffffff0#32 - aW 4,
     0x1ffffff0#32 - aW 5, 0x3ffffff0#32 - aW 6, 0x1ffffff0#32 - aW 7, 0x3ffffff0#32 - aW 8,
     0x1ffffff0#32 - aW 9, true, ra, rf0.X8, 0#32⟩
  obtain ⟨⟨_, _, ⟨q0, q1, q2, q3, q4, q5⟩⟩, st1, hB1, hL1, ⟨hPc1, hR1, hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_neg_p1 chk_neg_p1 ⟨PC_FE2625_NEG, r0, m0⟩
      ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame) st get1
      (exp1, .word pA 10 aW, .empty, .empty, .empty, .empty) ⟨hPc, hAg0, hM0⟩ rfl
  have hC1 := congrArg Prod.fst hCk1
  have hQ1 : q1 = .word pA 10 aW := congrArg (fun x => x.2.1) hCk1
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
    cases d0 with | zero => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | succ d0 =>
    cases d0 with | succ _ => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | zero =>
    have hb0 : b0 = spF := congrArg (fun x => x.r0Meta.1) hC1
    have hn0 : 4 * n0 = 128 := congrArg (fun x => x.r0Meta.2.1) hC1
    have hn32 : n0 = 32 := by omega
    subst b0; subst hn32
    let wF1 : Nat → BitVec 32 := fun i => tr1.get 3 i
    have hD1 : st1.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
        (CryptoRegionV2.word spF 20 wF1).asSep ⋆
        (CryptoRegionV2.word (spF + 80#32) 10 (fun i => wF1 (20 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 120#32) 2 (fun i => wF1 (30 + i))).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆ frame := by
      have hSep := (cryptoMemV2_mk2_unmatch hM1).2.2
      change st1.mach.data.dmem =⋆
        (CryptoRegionV2.word spF 32 wF1).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame) at hSep
      rw [wordRegionV2_split_at spF 20 12 wF1 (by decide),
          wordRegionV2_split_at (spF + BitVec.ofNat 32 (4 * 20)) 10 2
            (fun i => wF1 (20 + i)) (by decide)] at hSep
      have ha1 : BitVec.ofNat 32 (4 * 20) = 80#32 := rfl
      have ha2 : spF + 80#32 + BitVec.ofNat 32 (4 * 10) = spF + 120#32 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha1, ha2, show (fun i => wF1 (20 + (10 + i))) = fun i => wF1 (30 + i) from
            funext fun i => by congr 1; omega] at hSep
      exact sep_ac (by ac_rfl) hSep
    let L : Fin 10 → BitVec 64 := fun i => (p16LimbH i - aW i.val).zeroExtend 64
    obtain ⟨hLBnd, hLMod⟩ := fe2625_neg_alg_h (fun i => aW i.val) (fun i => hABnd i.val i.isLt)
    have hHz := hz10_elim (congrArg Prep10Ckpt.hiZero hC1)
    obtain ⟨hLo, hHi⟩ := fin10_cases_lo_hi wF1 L
      ((congrArg Prep10Ckpt.w0 hC1).trans ((neg0_id (aW 0)).trans (u64Lo_zext32_h _).symm))
      ((eq_of_beq hHz.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w1 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w2 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w3 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w4 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w5 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w6 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w7 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w8 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.2.2.2.2.1).trans (u64Hi_zext32_h _).symm)
      ((congrArg Prep10Ckpt.w9 hC1).trans (u64Lo_zext32_h _).symm)
      ((eq_of_beq hHz.2.2.2.2.2.2.2.2.2).trans (u64Hi_zext32_h _).symm)
    have hVIn : (CryptoRegionV2.word spF 20 wF1).Valid := ⟨hVF.1, by have := hVF.2; omega⟩
    have hVOut : (CryptoRegionV2.word (spF + 80#32) 10 (fun i => wF1 (20 + i))).Valid := by
      have h := wordRegionV2_valid_offset hVF (off := 20) (m := 10) (by decide) (by decide)
      exact ⟨h.1, h.2⟩
    have hVSav : (CryptoRegionV2.word (spF + 120#32) 2 (fun i => wF1 (30 + i))).Valid := by
      have h := wordRegionV2_valid_offset hVF (off := 30) (m := 2) (by decide) (by decide)
      exact ⟨h.1, h.2⟩
    let frRed :=
      (CryptoRegionV2.word (spF + 120#32) 2 (fun i => wF1 (30 + i))).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ frame
    obtain ⟨st2, calW2, outW, inW2, hB2, hL2, hPc2, hSp2, hCal2, hD2, hOutMod, hOutTight⟩ :=
      fe2625_reduce_tight_v2 env st1 frRed spBase (spF + 80#32) spF 0x60011060#32
        stackW (fun i => wF1 (20 + i)) wF1 L
        (hPc1.trans (congrArg pc64 (congrArg Prep10Ckpt.pc hC1)))
        (((hR1 .sp).1.trans (congrArg Prep10Ckpt.sp hC1)).trans (BitVec.add_zero spF))
        ((hR1 .a0).1.trans (congrArg Prep10Ckpt.a0 hC1))
        (((hR1 .a1).1.trans (congrArg Prep10Ckpt.a1 hC1)).trans (BitVec.add_zero spF))
        ((hR1 .ra).1.trans (congrArg Prep10Ckpt.ra hC1)) (by decide)
        hVCal hVOut hVIn hLo hHi (fun i => Nat.lt_trans (hLBnd i) (by decide))
        (sep_ac (by dsimp only [frRed]; ac_rfl) hD1)
    have hCal2Eq : cal12OfRf st2.mach.data.regs = exp1.cal :=
      (cal12_eq_of_rvCallee hCal2).trans
        ((cal12_of_agrees_h hR1).trans (congrArg Prep10Ckpt.cal hC1))
    let m2 : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
    let r2 : CryptoRegsV2 := mkCryptoRegsV2 st2.mach.data.regs [(.sp, .val spF), (.s0, .val pA)]
    have hAg2 : r2.agrees m2 st2.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, hSp2, trivial⟩
      · exact ⟨by simp, (congrArg CurveCal12.s0 hCal2Eq).trans (BitVec.add_zero pA), trivial⟩
    have hM2 : m2.Matches (Eq st2.mach.data.dmem) st2.mach.data.dmem := by
      refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep, m2]
      simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]
    obtain ⟨st3, hB3, hL3, hPc3, hSp3, hRa3, hA0_3, hA1_3, hA2_3, hCal3, hM3⟩ :=
      run_small_empty env tr_neg_mid chk_neg_mid hPc2 hAg2 hM2
        ⟨PC_MEMCPY, spF, 0x60011070#32, 0#32 + pA, spF + 80#32, 40#32,
         ⟨pA, st2.mach.data.regs.X9, st2.mach.data.regs.X18, st2.mach.data.regs.X19,
          st2.mach.data.regs.X20, st2.mach.data.regs.X21, st2.mach.data.regs.X22,
          st2.mach.data.regs.X23, st2.mach.data.regs.X24, st2.mach.data.regs.X25,
          st2.mach.data.regs.X26, st2.mach.data.regs.X27⟩⟩ rfl
    have hCal3Eq : cal12OfRf st3.mach.data.regs = cal12OfRf st2.mach.data.regs := by
      rw [hCal3]
      exact CurveCal12.ext ((congrArg CurveCal12.s0 hCal2Eq).trans (BitVec.add_zero pA)).symm
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hD3Eq : st3.mach.data.dmem = st2.mach.data.dmem := by
      have h := hM3.2.2.2.2.2.2; dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep, m2] at h
      simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at h; exact h.symm
    have hMcSp : spBase + 16#32 + 16#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
    have hMcSpNat : (spBase + 16#32).toNat = spBase.toNat + 16 := by
      rw [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    have hSpFNat : spF.toNat = spBase.toNat + 32 := by
      dsimp only [spF]; rw [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    have hOutNat : (spF + 80#32).toNat = spF.toNat + 80 := by
      rw [BitVec.toNat_add, show (80#32 : BitVec 32).toNat = 80 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    let frMc :=
      (CryptoRegionV2.word spBase 4 calW2).asSep ⋆
      (CryptoRegionV2.word spF 20 inW2).asSep ⋆
      (CryptoRegionV2.word (spF + 120#32) 2 (fun i => wF1 (30 + i))).asSep ⋆ frame
    have hD3Mc : st3.mach.data.dmem =⋆
        (CryptoRegionV2.word (spBase + 16#32) 4 (fun i => calW2 (4 + i))).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word (spF + 80#32) 10 outW).asSep ⋆ frMc := by
      rw [hD3Eq]; rw [wordRegionV2_split_at spBase 4 4 calW2 (by decide)] at hD2
      exact sep_ac (by
        rw [show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl]
        dsimp only [frRed, frMc]; ac_rfl) hD2
    obtain ⟨kMc, st4, mcStk', hBMc, hLMc, hPc4, _, hSp4, hCal4, hD4⟩ :=
      bao1xBoot0_memcpy_aligned_correct env st3 frMc (spBase + 16#32) pA (spF + 80#32) 0x60011070#32
        10 (fun i => calW2 (4 + i)) aW outW hPc3 (hSp3.trans hMcSp.symm)
        (hA0_3.trans (BitVec.zero_add pA)) hA1_3 hA2_3 hRa3 (by decide) (by decide)
        (by rw [hMcSpNat]; have := hV0.1; omega) (by rw [hMcSpNat]; omega)
        hVA.1 hANoWrap (by rw [hOutNat, hSpFNat]; have := hV0.1; omega)
        (by rw [hOutNat, hSpFNat]; omega) hD3Mc
    let m4 : CryptoMemV2 :=
      ⟨.word (spF + 120#32) 2 (fun i => wF1 (30 + i)), .empty, .empty, .empty, .empty, .empty⟩
    let r4 : CryptoRegsV2 :=
      mkCryptoRegsV2 st4.mach.data.regs [(.sp, .ptr 0 (spF + 120#32) (-120#32))]
    have hSp4Off : spF = (spF + 120#32) + (-120#32) := by rw [BitVec.add_assoc]; simp
    have hAg4 : r4.agrees m4 st4.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, (hSp4.trans hMcSp).trans hSp4Off, rfl⟩
    let frEpi :=
      (CryptoRegionV2.word (spBase + 16#32) 4 mcStk').asSep ⋆
      (CryptoRegionV2.word pA 10 outW).asSep ⋆
      (CryptoRegionV2.word (spF + 80#32) 10 outW).asSep ⋆
      (CryptoRegionV2.word spBase 4 calW2).asSep ⋆
      (CryptoRegionV2.word spF 20 inW2).asSep ⋆ frame
    have hM4 : m4.Matches frEpi st4.mach.data.dmem :=
      cryptoMemV2_mk1_matches hVSav (sep_ac (by dsimp only [frMc, frEpi]; ac_rfl) hD4)
    have hCal4Eq : cal12OfRf st4.mach.data.regs = exp1.cal :=
      (cal12_eq_of_rvCallee hCal4).trans (hCal3Eq.trans hCal2Eq)
    have hSavRa : wF1 31 = ra := congrArg Prep10Ckpt.sav0 hC1
    have hSavS0 : wF1 30 = rf0.X8 := congrArg Prep10Ckpt.sav1 hC1
    obtain ⟨st5, hB5, hL5, hPc5, hSp5, hRa5, _, _, _, hCal5, hM5⟩ :=
      run_small_empty env tr_neg_epi chk_neg_epi hPc4 hAg4 hM4
        ⟨0x60011076#32, (spF + 120#32) + 8#32, wF1 31,
         st4.mach.data.regs.X10, st4.mach.data.regs.X11, st4.mach.data.regs.X12,
         ⟨wF1 30, st4.mach.data.regs.X9, st4.mach.data.regs.X18, st4.mach.data.regs.X19,
          st4.mach.data.regs.X20, st4.mach.data.regs.X21, st4.mach.data.regs.X22,
          st4.mach.data.regs.X23, st4.mach.data.regs.X24, st4.mach.data.regs.X25,
          st4.mach.data.regs.X26, st4.mach.data.regs.X27⟩⟩ rfl
    obtain ⟨st6, hRet, hL6, hPc6, hR6, hD6⟩ :=
      boot0Step_ret env hPc5 (hRa5.trans hSavRa) hRaAl boot0_neg_ret
    obtain ⟨stCal8, hGCal⟩ := glue2 (b := spBase) (n1 := 4) (n2 := 4) calW2 mcStk' (by decide)
    obtain ⟨stF30, hGF30⟩ := glue2 (b := spF) (n1 := 20) (n2 := 10) inW2 outW (by decide)
    obtain ⟨stF32, hGF32⟩ := glue2 (b := spF) (n1 := 30) (n2 := 2) stF30
      (fun i => wF1 (30 + i)) (by decide)
    obtain ⟨stackW', hGAll⟩ := glue2 (b := spBase) (n1 := 8) (n2 := 32) stCal8 stF32 (by decide)
    have hD6Final : st6.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 40 stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 outW).asSep ⋆ frame := by
      have h5 := (cryptoMemV2_mk1_unmatch hM5).2
      rw [hD6, ← hGAll, ← hGCal, ← hGF32, ← hGF30]
      exact sep_ac (by
        rw [show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl,
            show BitVec.ofNat 32 (4 * 20) = 80#32 from rfl,
            show BitVec.ofNat 32 (4 * 30) = 120#32 from rfl]
        dsimp only [spF, frEpi]; ac_rfl) h5
    have hCal6 : cal12OfRf st6.mach.data.regs = cal12OfRf rf0 := by
      rw [hR6, hCal5]; dsimp only; rw [hSavS0]
      apply CurveCal12.ext <;> dsimp only [cal12OfRf]
      · exact congrArg CurveCal12.s1 hCal4Eq
      · exact congrArg CurveCal12.s2 hCal4Eq
      · exact congrArg CurveCal12.s3 hCal4Eq
      · exact congrArg CurveCal12.s4 hCal4Eq
      · exact congrArg CurveCal12.s5 hCal4Eq
      · exact congrArg CurveCal12.s6 hCal4Eq
      · exact congrArg CurveCal12.s7 hCal4Eq
      · exact congrArg CurveCal12.s8 hCal4Eq
      · exact congrArg CurveCal12.s9 hCal4Eq
      · exact congrArg CurveCal12.s10 hCal4Eq
      · exact congrArg CurveCal12.s11 hCal4Eq
    refine ⟨_, st6, stackW', outW,
      (((hB1.trans hB2).trans hB3).trans hBMc).trans (hB5.trans (boot0Steps_one hRet)),
      hL6.trans (hL5.trans (hLMc.trans (hL3.trans (hL2.trans hL1)))),
      hPc6, by rw [hR6, hSp5]; dsimp only [spF]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
      rvCallee_of_cal12_eq hCal6, hD6Final, hOutMod.trans hLMod, hOutTight⟩

-- Exact traces for `fe2625_ct_assign` (`0x6001_1078..0x6001_117e`)
private noncomputable def tr_cta_all : List (BitVec 32 × Nat × Operation) := [
  (0x60011078#32, 2, .ADDI .sp .sp (.int64 (-48))), (0x6001107a#32, 2, .SW .s0 ⟨.sp, (.int64 44)⟩),
  (0x6001107c#32, 2, .SW .s1 ⟨.sp, (.int64 40)⟩), (0x6001107e#32, 2, .SW .s2 ⟨.sp, (.int64 36)⟩),
  (0x60011080#32, 2, .SW .s3 ⟨.sp, (.int64 32)⟩), (0x60011082#32, 2, .SW .s4 ⟨.sp, (.int64 28)⟩),
  (0x60011084#32, 2, .SW .s5 ⟨.sp, (.int64 24)⟩), (0x60011086#32, 2, .SW .s6 ⟨.sp, (.int64 20)⟩),
  (0x60011088#32, 2, .SW .s7 ⟨.sp, (.int64 16)⟩), (0x6001108a#32, 2, .SW .s8 ⟨.sp, (.int64 12)⟩),
  (0x6001108c#32, 2, .SW .s9 ⟨.sp, (.int64 8)⟩), (0x6001108e#32, 2, .SW .s10 ⟨.sp, (.int64 4)⟩),
  (0x60011090#32, 4, .SUB .a2 .x0 .a2), (0x60011094#32, 4, .LW .a6 ⟨.a0, (.int64 0)⟩),
  (0x60011098#32, 4, .LW .a7 ⟨.a0, (.int64 4)⟩), (0x6001109c#32, 4, .LW .t4 ⟨.a0, (.int64 8)⟩),
  (0x600110a0#32, 4, .LW .t5 ⟨.a0, (.int64 12)⟩), (0x600110a4#32, 4, .LW .t0 ⟨.a1, (.int64 0)⟩),
  (0x600110a8#32, 4, .LW .t1 ⟨.a1, (.int64 4)⟩), (0x600110ac#32, 4, .LW .t2 ⟨.a1, (.int64 8)⟩),
  (0x600110b0#32, 4, .LW .t3 ⟨.a1, (.int64 12)⟩), (0x600110b4#32, 4, .LW .t6 ⟨.a0, (.int64 16)⟩),
  (0x600110b8#32, 4, .LW .s2 ⟨.a0, (.int64 20)⟩), (0x600110bc#32, 4, .LW .s3 ⟨.a0, (.int64 24)⟩),
  (0x600110c0#32, 4, .LW .s4 ⟨.a0, (.int64 28)⟩), (0x600110c4#32, 4, .LW .s7 ⟨.a1, (.int64 16)⟩),
  (0x600110c8#32, 4, .LW .s8 ⟨.a1, (.int64 20)⟩), (0x600110cc#32, 4, .LW .s6 ⟨.a1, (.int64 24)⟩),
  (0x600110d0#32, 4, .LW .s5 ⟨.a1, (.int64 28)⟩), (0x600110d4#32, 4, .LW .s9 ⟨.a0, (.int64 32)⟩),
  (0x600110d8#32, 4, .LW .s10 ⟨.a0, (.int64 36)⟩), (0x600110dc#32, 2, .LW .a5 ⟨.a1, (.int64 32)⟩),
  (0x600110de#32, 2, .LW .a1 ⟨.a1, (.int64 36)⟩), (0x600110e0#32, 4, .XOR .s0 .t0 .a6),
  (0x600110e4#32, 4, .XOR .s1 .t1 .a7), (0x600110e8#32, 4, .XOR .a4 .t2 .t4),
  (0x600110ec#32, 4, .XOR .a3 .t3 .t5), (0x600110f0#32, 4, .XOR .t0 .s7 .t6),
  (0x600110f4#32, 4, .XOR .t1 .s8 .s2), (0x600110f8#32, 4, .XOR .t2 .s6 .s3),
  (0x600110fc#32, 4, .XOR .t3 .s5 .s4), (0x60011100#32, 4, .XOR .a5 .a5 .s9),
  (0x60011104#32, 4, .XOR .a1 .a1 .s10), (0x60011108#32, 2, .AND .s0 .s0 .a2),
  (0x6001110a#32, 2, .AND .s1 .s1 .a2), (0x6001110c#32, 2, .AND .a4 .a4 .a2),
  (0x6001110e#32, 2, .AND .a3 .a3 .a2), (0x60011110#32, 4, .AND .t0 .t0 .a2),
  (0x60011114#32, 4, .AND .t1 .t1 .a2), (0x60011118#32, 4, .AND .t2 .t2 .a2),
  (0x6001111c#32, 4, .AND .t3 .t3 .a2), (0x60011120#32, 2, .AND .a5 .a5 .a2),
  (0x60011122#32, 2, .AND .a1 .a1 .a2), (0x60011124#32, 4, .XOR .a2 .s0 .a6),
  (0x60011128#32, 4, .XOR .s1 .s1 .a7), (0x6001112c#32, 4, .XOR .a4 .a4 .t4),
  (0x60011130#32, 4, .XOR .a3 .a3 .t5), (0x60011134#32, 4, .XOR .s0 .t0 .t6),
  (0x60011138#32, 4, .XOR .a6 .t1 .s2), (0x6001113c#32, 4, .XOR .a7 .t2 .s3),
  (0x60011140#32, 4, .XOR .t0 .t3 .s4), (0x60011144#32, 4, .XOR .a5 .a5 .s9),
  (0x60011148#32, 4, .XOR .a1 .a1 .s10), (0x6001114c#32, 2, .SW .a2 ⟨.a0, (.int64 0)⟩),
  (0x6001114e#32, 2, .SW .s1 ⟨.a0, (.int64 4)⟩), (0x60011150#32, 2, .SW .a4 ⟨.a0, (.int64 8)⟩),
  (0x60011152#32, 2, .SW .a3 ⟨.a0, (.int64 12)⟩), (0x60011154#32, 2, .SW .s0 ⟨.a0, (.int64 16)⟩),
  (0x60011156#32, 4, .SW .a6 ⟨.a0, (.int64 20)⟩), (0x6001115a#32, 4, .SW .a7 ⟨.a0, (.int64 24)⟩),
  (0x6001115e#32, 4, .SW .t0 ⟨.a0, (.int64 28)⟩), (0x60011162#32, 2, .SW .a5 ⟨.a0, (.int64 32)⟩),
  (0x60011164#32, 2, .SW .a1 ⟨.a0, (.int64 36)⟩), (0x60011166#32, 2, .LW .s0 ⟨.sp, (.int64 44)⟩),
  (0x60011168#32, 2, .LW .s1 ⟨.sp, (.int64 40)⟩), (0x6001116a#32, 2, .LW .s2 ⟨.sp, (.int64 36)⟩),
  (0x6001116c#32, 2, .LW .s3 ⟨.sp, (.int64 32)⟩), (0x6001116e#32, 2, .LW .s4 ⟨.sp, (.int64 28)⟩),
  (0x60011170#32, 2, .LW .s5 ⟨.sp, (.int64 24)⟩), (0x60011172#32, 2, .LW .s6 ⟨.sp, (.int64 20)⟩),
  (0x60011174#32, 2, .LW .s7 ⟨.sp, (.int64 16)⟩), (0x60011176#32, 2, .LW .s8 ⟨.sp, (.int64 12)⟩),
  (0x60011178#32, 2, .LW .s9 ⟨.sp, (.int64 8)⟩), (0x6001117a#32, 2, .LW .s10 ⟨.sp, (.int64 4)⟩),
  (0x6001117c#32, 2, .ADDI .sp .sp (.int64 48))
]

private theorem chk_cta_all : boot0CheckTrace tr_cta_all := by decide
private theorem boot0_cta_ret :
    boot0FetchDecode 0x6001117e#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem ct_sel_bv32 (a b choice : BitVec 32) (hc : choice = 0#32 ∨ choice = 1#32) :
    (((b ^^^ a) &&& (0#32 - choice)) ^^^ a) = if choice = 1#32 then b else a := by
  rcases hc with rfl | rfl
  · change (((b ^^^ a) &&& 0#32) ^^^ a) = a; simp
  · change (((b ^^^ a) &&& (-1#32)) ^^^ a) = b
    rw [show (-1#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes,
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private structure CtaCkpt where
  pc : BitVec 32
  sp : BitVec 32
  ra : BitVec 32
  cal : CurveCal12
  r0Meta : BitVec 32 × Nat × Bool
  r1Meta : BitVec 32 × Nat × Bool
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  w4 : BitVec 32
  w5 : BitVec 32
  w6 : BitVec 32
  w7 : BitVec 32
  w8 : BitVec 32
  w9 : BitVec 32

/-- **Full-Return V2 Machine-Code Proof of `FieldElement2625::conditional_assign` (`0x6001_1078`)
on `bao1x-boot0.img`:**
Executes `86` `Boot0Steps` to `ra`, overwrites `pDst` with `if choice = 1#32 then srcW else dstW`,
and preserves `sp`, ALL 12 `rvCalleeSaved` (including `s11`), `pSrc`, and exact `frame`. -/
public theorem fe2625_ct_assign_v2 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pDst pSrc choice ra : BitVec 32) (stackW dstW srcW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_CT_ASSIGN)
    (hSp : st.mach.data.regs.get .sp = spBase + 48#32)
    (hA0 : st.mach.data.regs.get .a0 = pDst) (hA1 : st.mach.data.regs.get .a1 = pSrc)
    (hA2 : st.mach.data.regs.get .a2 = choice)
    (hChoice : choice = 0#32 ∨ choice = 1#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 12 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pDst 10 dstW).Valid)
    (hV2 : (CryptoRegionV2.word pSrc 10 srcW).Valid)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 12 stackW).asSep ⋆
      (CryptoRegionV2.word pDst 10 dstW).asSep ⋆
      (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env 86 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 48#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 12 stackW').asSep ⋆
        (CryptoRegionV2.word pDst 10 (if choice = 1#32 then srcW else dstW)).asSep ⋆
        (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ frame) := by
  let rf0 := st.mach.data.regs
  let ts0 := WordTree4.ofFn 2 stackW
  let td0 := WordTree4.ofFn 2 dstW
  let m0 : CryptoMemV2 :=
    ⟨.wordTree spBase 2 12 ts0, .wordTree pDst 2 10 td0, .word pSrc 10 srcW, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spBase 48#32), (.a0, .ptr 1 pDst 0#32), (.a1, .ptr 2 pSrc 0#32),
     (.a2, .val choice), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, by rw [hA0]; simp [RVal.eval], rfl⟩
    · exact ⟨by simp, by rw [hA1]; simp [RVal.eval], rfl⟩
    · exact ⟨by simp, hA2, trivial⟩
    · exact ⟨by simp, hRa, trivial⟩
  have hM0 : m0.Matches frame st.mach.data.dmem := by
    apply cryptoMemV2_mk3_matches
      (r0 := .wordTree spBase 2 12 ts0) (r1 := .wordTree pDst 2 10 td0) (r2 := .word pSrc 10 srcW)
      ⟨hV0.1, hV0.2, by decide, WordTree4.wf_ofFn 2 _⟩
      ⟨hV1.1, hV1.2, by decide, WordTree4.wf_ofFn 2 _⟩ hV2
    rw [← wordRegionV2_eq_wordTree spBase 2 12 stackW (by decide),
        ← wordRegionV2_eq_wordTree pDst 2 10 dstW (by decide)]
    exact hMem
  let get1 (cs : CryptoSymStateV2) :=
    match cs with
    | ⟨pc, rg, ⟨q0, q1, q2, q3, q4, q5⟩⟩ =>
      let g (i : Nat) : BitVec 32 := match q1 with | .wordTree _ 2 _ tr => tr.get 2 i | _ => 0#32
      (CtaCkpt.mk pc (rg.get .sp).eval (rg.get .ra).eval (cal12OfSym rg)
        (q0.base, q0.size, match q0 with | .wordTree _ 2 _ _ => true | _ => false)
        (q1.base, q1.size, match q1 with | .wordTree _ 2 _ _ => true | _ => false)
        (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) (g 9), q2, q3, q4, q5)
  let msk : BitVec 32 := 0#32 - choice
  let sel (i : Nat) : BitVec 32 := ((srcW i ^^^ dstW i) &&& msk) ^^^ dstW i
  let exp1 : CtaCkpt :=
    ⟨0x6001117e#32, spBase + 48#32, ra, cal12OfRf rf0,
     (spBase, 48, true), (pDst, 40, true),
     sel 0, sel 1, sel 2, sel 3, sel 4, sel 5, sel 6, sel 7, sel 8, sel 9⟩
  obtain ⟨⟨_, _, ⟨q0, q1, q2, q3, q4, q5⟩⟩, st1, hB1, hL1, ⟨hPc1, hR1, hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_cta_all chk_cta_all ⟨PC_FE2625_CT_ASSIGN, r0, m0⟩
      frame st get1 (exp1, .word pSrc 10 srcW, .empty, .empty, .empty) ⟨hPc, hAg0, hM0⟩ rfl
  have hC1 := congrArg Prod.fst hCk1
  have hQ2 : q2 = .word pSrc 10 srcW := congrArg (fun x => x.2.1) hCk1
  have hQ3 : q3 = .empty := congrArg (fun x => x.2.2.1) hCk1
  have hQ4 : q4 = .empty := congrArg (fun x => x.2.2.2.1) hCk1
  have hQ5 : q5 = .empty := congrArg (fun x => x.2.2.2.2) hCk1
  subst hQ2 hQ3 hQ4 hQ5
  cases q0 with
  | empty | word _ _ _ | byte _ _ _ | rodata _ _ =>
    have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB
  | wordTree b0 d0 n0 trS =>
    cases d0 with | zero => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | succ d0 =>
    cases d0 with | zero => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | succ d0 =>
    cases d0 with | succ _ => have hB := congrArg (fun x => x.r0Meta.2.2) hC1; cases hB | zero =>
    cases q1 with
    | empty | word _ _ _ | byte _ _ _ | rodata _ _ =>
      have hB := congrArg (fun x => x.r1Meta.2.2) hC1; cases hB
    | wordTree b1 d1 n1 trD =>
      cases d1 with | zero => have hB := congrArg (fun x => x.r1Meta.2.2) hC1; cases hB | succ d1 =>
      cases d1 with | zero => have hB := congrArg (fun x => x.r1Meta.2.2) hC1; cases hB | succ d1 =>
      cases d1 with | succ _ => have hB := congrArg (fun x => x.r1Meta.2.2) hC1; cases hB | zero =>
      have hb0 : b0 = spBase := congrArg (fun x => x.r0Meta.1) hC1
      have hn0 : 4 * n0 = 48 := congrArg (fun x => x.r0Meta.2.1) hC1
      have hb1 : b1 = pDst := congrArg (fun x => x.r1Meta.1) hC1
      have hn1 : 4 * n1 = 40 := congrArg (fun x => x.r1Meta.2.1) hC1
      have hn12 : n0 = 12 := by omega
      have hn10 : n1 = 10 := by omega
      subst b0; subst hn12; subst b1; subst hn10
      obtain ⟨st2, hRet, hL2, hPc2, hR2, hD2⟩ :=
        boot0Step_ret env (hPc1.trans (congrArg pc64 (congrArg CtaCkpt.pc hC1)))
          ((hR1 .ra).1.trans (congrArg CtaCkpt.ra hC1)) hRaAl boot0_cta_ret
      have hSelEq : ∀ i < 10, trD.get 2 i = (if choice = 1#32 then srcW else dstW) i := by
        intro i hi
        have hApply : ∀ k, sel k = (if choice = 1#32 then srcW else dstW) k := fun k => by
          have := ct_sel_bv32 (dstW k) (srcW k) choice hChoice
          by_cases h1 : choice = 1#32 <;> simp [h1, sel, msk] at this ⊢ <;> exact this
        by_cases h : i = 0; · subst h; exact (congrArg CtaCkpt.w0 hC1).trans (hApply 0)
        by_cases h : i = 1; · subst h; exact (congrArg CtaCkpt.w1 hC1).trans (hApply 1)
        by_cases h : i = 2; · subst h; exact (congrArg CtaCkpt.w2 hC1).trans (hApply 2)
        by_cases h : i = 3; · subst h; exact (congrArg CtaCkpt.w3 hC1).trans (hApply 3)
        by_cases h : i = 4; · subst h; exact (congrArg CtaCkpt.w4 hC1).trans (hApply 4)
        by_cases h : i = 5; · subst h; exact (congrArg CtaCkpt.w5 hC1).trans (hApply 5)
        by_cases h : i = 6; · subst h; exact (congrArg CtaCkpt.w6 hC1).trans (hApply 6)
        by_cases h : i = 7; · subst h; exact (congrArg CtaCkpt.w7 hC1).trans (hApply 7)
        by_cases h : i = 8; · subst h; exact (congrArg CtaCkpt.w8 hC1).trans (hApply 8)
        have h9 : i = 9 := by omega
        subst h9; exact (congrArg CtaCkpt.w9 hC1).trans (hApply 9)
      have hD2Final : st2.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 12 (fun i => trS.get 2 i)).asSep ⋆
          (CryptoRegionV2.word pDst 10 (if choice = 1#32 then srcW else dstW)).asSep ⋆
          (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ frame := by
        have hSep := (cryptoMemV2_mk3_unmatch hM1).2.2.2
        change st1.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 12 (fun i => trS.get 2 i)).asSep ⋆
          (CryptoRegionV2.word pDst 10 (fun i => trD.get 2 i)).asSep ⋆
          (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ frame at hSep
        rw [hD2, ← wordRegionV2_congr pDst 10 _ _ hSelEq]
        exact hSep
      have hCal2 : cal12OfRf st2.mach.data.regs = cal12OfRf rf0 := by
        rw [hR2]; exact (cal12_of_agrees_h hR1).trans (congrArg CtaCkpt.cal hC1)
      exact ⟨st2, fun i => trS.get 2 i, hB1.trans (boot0Steps_one hRet), hL2.trans hL1, hPc2,
        by rw [hR2]; exact (hR1 .sp).1.trans (congrArg CtaCkpt.sp hC1),
        rvCallee_of_cal12_eq hCal2, hD2Final⟩

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
