/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesBitsliced.Algebra
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.HeadOpRules
import LeanQbe.T.Logic.C0StepRules
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.BvBitsTactics

/-!
# Functional Correctness (`<= std3`), `Fn.Wf`, & `ModuleOk` (`AesBitsliced.Functional`)

Formally verifies all 12 QBE functions in `aesBitslicedMod` (`<= std3`, `0` sorry):
1. Byte-list, `word8Array` (`bytesN 8`), `AesBlock`, and `GhashBlock` marshaling equivalences.
2. `Fn.Wf` for all 12 functions, `aesBitslicedMod_acyclic`, and static `aesBitslicedMod_doitSafe`.
3. Separation-logic `Func.wp` proofs against pure NIST FIPS-197 AES-128/AES-256 and NIST SP 800-38D
   GHASH specifications (`Spec.lean`), culminating in `aesBitslicedMod_ok : ModuleOk`.
4. Dynamic SmoothCT unary `Func.IsCT`, 2-run trace noninterference `Func.ct_noninterference`, and
   conjoined functional + constant-time `Func.wp_and_ct_conj` (`ObsSem.plain.prod ObsSem.ct`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Crypto.AesBitsliced

open Std.ExtHashMap LeanQbe.Bedrock2.Test
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt
open scoped LeanQbe.T.FC

/-! ## 1. Byte-Slice, `word8Array`, `AesBlock`, & `GhashBlock` Marshaling Lemmas -/

public theorem BsWords.toList_length (q : BsWords) : q.toList.length = 8 := rfl

/-- Encode a list of round keys into flat 8-word bitsliced chunks in memory. -/
@[expose] public def encodeRks (rks : List AesBlock) : List (BitVec 64) :=
  rks.flatMap fun rk => (encode4Blocks rk rk rk rk).toList

public theorem encodeRks_nil : encodeRks [] = [] := rfl

public theorem encodeRks_cons (rk : AesBlock) (rest : List AesBlock) :
    encodeRks (rk :: rest) = (encode4Blocks rk rk rk rk).toList ++ encodeRks rest := rfl

public theorem encodeRks_append (xs ys : List AesBlock) :
    encodeRks (xs ++ ys) = encodeRks xs ++ encodeRks ys := by
  simp [encodeRks, List.flatMap_append]

public theorem encodeRks_length (rks : List AesBlock) :
    (encodeRks rks).length = 8 * rks.length := by
  induction rks with
  | nil => rfl
  | cons _ rest ih =>
    simp only [encodeRks_cons, List.length_append, BsWords.toList_length, List.length_cons, ih]
    omega

/-- Flatten 4 `AesBlock`s into 8 consecutive 64-bit little-endian words. -/
@[expose] public def blocks4Words (b0 b1 b2 b3 : AesBlock) : List (BitVec 64) :=
  [b0.toWords64LE.1, b0.toWords64LE.2, b1.toWords64LE.1, b1.toWords64LE.2,
   b2.toWords64LE.1, b2.toWords64LE.2, b3.toWords64LE.1, b3.toWords64LE.2]

public theorem blocks4Words_length (b0 b1 b2 b3 : AesBlock) :
    (blocks4Words b0 b1 b2 b3).length = 8 := rfl

/-- Flatten a list of `GhashBlock`s into little-endian 64-bit memory word pairs. -/
@[expose] public def ghashBlocksToWords (xs : List GhashBlock) : List (BitVec 64) :=
  xs.flatMap fun g => [g.toWords64LE.1, g.toWords64LE.2]

public theorem ghashBlocksToWords_nil : ghashBlocksToWords [] = [] := rfl

public theorem ghashBlocksToWords_cons (g : GhashBlock) (rest : List GhashBlock) :
    ghashBlocksToWords (g :: rest) =
      [g.toWords64LE.1, g.toWords64LE.2] ++ ghashBlocksToWords rest := rfl

private theorem ghashBlocksToWords_append (xs ys : List GhashBlock) :
    ghashBlocksToWords (xs ++ ys) = ghashBlocksToWords xs ++ ghashBlocksToWords ys := by
  simp [ghashBlocksToWords, List.flatMap_append]

public theorem ghashBlocksToWords_length (xs : List GhashBlock) :
    (ghashBlocksToWords xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [ghashBlocksToWords_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem bswap64_bswap64 (w : BitVec 64) : bswap64 (bswap64 w) = w := by
  let s := BytesWord.packU64LE (BytesWord.byteOf w 7) (BytesWord.byteOf w 6)
    (BytesWord.byteOf w 5) (BytesWord.byteOf w 4) (BytesWord.byteOf w 3)
    (BytesWord.byteOf w 2) (BytesWord.byteOf w 1) (BytesWord.byteOf w 0)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
    BytesWord.byteOf_packU64LE (BytesWord.byteOf w 7) (BytesWord.byteOf w 6)
      (BytesWord.byteOf w 5) (BytesWord.byteOf w 4) (BytesWord.byteOf w 3)
      (BytesWord.byteOf w 2) (BytesWord.byteOf w 1) (BytesWord.byteOf w 0)
  change BytesWord.packU64LE (BytesWord.byteOf s 7) (BytesWord.byteOf s 6)
    (BytesWord.byteOf s 5) (BytesWord.byteOf s 4) (BytesWord.byteOf s 3)
    (BytesWord.byteOf s 2) (BytesWord.byteOf s 1) (BytesWord.byteOf s 0) = w
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; exact BytesWord.packU64LE_byteOf w

public theorem GhashBlock.toWords64LE_ofWords64LE (w0 w1 : BitVec 64) :
    (GhashBlock.ofWords64LE w0 w1).toWords64LE = (w0, w1) := by
  simp [GhashBlock.ofWords64LE, GhashBlock.toWords64LE, bswap64_bswap64]

public theorem GhashBlock.ofWords64LE_toWords64LE (g : GhashBlock) :
    GhashBlock.ofWords64LE g.toWords64LE.1 g.toWords64LE.2 = g := by
  rcases g with ⟨hi, lo⟩
  simp [GhashBlock.ofWords64LE, GhashBlock.toWords64LE, bswap64_bswap64]

private theorem AesBlock.toWords64LE_ofCols32LE (c0 c1 c2 c3 : BitVec 32) :
    (AesBlock.ofCols32LE c0 c1 c2 c3).toWords64LE =
      (pack2U32Word (c0.setWidth 64) (c1.setWidth 64),
       pack2U32Word (c2.setWidth 64) (c3.setWidth 64)) := by
  have hp : ∀ a b : BitVec 32,
      packU64LE (byteOfU32LE a 0) (byteOfU32LE a 1) (byteOfU32LE a 2) (byteOfU32LE a 3)
        (byteOfU32LE b 0) (byteOfU32LE b 1) (byteOfU32LE b 2) (byteOfU32LE b 3) =
      pack2U32Word (a.setWidth 64) (b.setWidth 64) := fun a b => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj, pack2U32Word_getLsbD _ _ j hj]
    generalize hd : j / 8 = d
    rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals
      simp only
      rw [byteOfU32LE_getLsbD _ _ _ (Nat.mod_lt j (by omega))]
      first
      | (simp only [show j < 32 by omega, ↓reduceIte, BitVec.getLsbD_setWidth,
           decide_eq_true (show j < 64 by omega), Bool.true_and]; congr 1; omega)
      | (simp only [show ¬(j < 32) by omega, ↓reduceIte, BitVec.getLsbD_setWidth,
           decide_eq_true (show j - 32 < 64 by omega), Bool.true_and]; congr 1; omega)
  dsimp only [AesBlock.ofCols32LE, AesBlock.toWords64LE]
  rw [hp c0 c1, hp c2 c3]

private theorem AesBlock.ofCols32LE_toCols32LE (s : AesBlock) :
    AesBlock.ofCols32LE s.toCols32LE.1 s.toCols32LE.2.1 s.toCols32LE.2.2.1 s.toCols32LE.2.2.2 =
      s := by
  have hw := AesBlock.toWords64LE_ofCols32LE
    s.toCols32LE.1 s.toCols32LE.2.1 s.toCols32LE.2.2.1 s.toCols32LE.2.2.2
  have hpack : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8,
      pack2U32Word ((packU32LE x0 x1 x2 x3).setWidth 64) ((packU32LE x4 x5 x6 x7).setWidth 64) =
      packU64LE x0 x1 x2 x3 x4 x5 x6 x7 := fun x0 x1 x2 x3 x4 x5 x6 x7 => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [pack2U32Word_getLsbD _ _ j hj, packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj]
    by_cases h32 : j < 32
    · simp only [h32, ↓reduceIte, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and,
        packU32LE_getLsbD _ _ _ _ j h32]
      rcases hd : j / 8 with _ | _ | _ | _ | _ <;> first | rfl | omega
    · simp only [h32, ↓reduceIte, BitVec.getLsbD_setWidth,
        decide_eq_true (show j - 32 < 64 by omega), Bool.true_and,
        packU32LE_getLsbD _ _ _ _ (j - 32) (by omega), show (j - 32) % 8 = j % 8 by omega,
        show (j - 32) / 8 = j / 8 - 4 by omega]
      have hd : j / 8 < 8 ∧ 4 ≤ j / 8 := by omega
      generalize j / 8 = d at hd ⊢
      rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
  have h12 : pack2U32Word (s.toCols32LE.1.setWidth 64) (s.toCols32LE.2.1.setWidth 64) =
      s.toWords64LE.1 ∧
      pack2U32Word (s.toCols32LE.2.2.1.setWidth 64) (s.toCols32LE.2.2.2.setWidth 64) =
      s.toWords64LE.2 := by
    rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    exact ⟨hpack b0 b1 b2 b3 b4 b5 b6 b7, hpack b8 b9 b10 b11 b12 b13 b14 b15⟩
  have hEq : (AesBlock.ofCols32LE s.toCols32LE.1 s.toCols32LE.2.1
      s.toCols32LE.2.2.1 s.toCols32LE.2.2.2).toWords64LE = s.toWords64LE := by
    rw [hw, h12.1, h12.2]
  have lhs := AesBlock.ofWords64LE_toWords64LE
    (AesBlock.ofCols32LE s.toCols32LE.1 s.toCols32LE.2.1
      s.toCols32LE.2.2.1 s.toCols32LE.2.2.2)
  rw [hEq, AesBlock.ofWords64LE_toWords64LE] at lhs
  exact lhs.symm

private theorem AesBlock.cols32_of_toWords64LE (s : AesBlock) :
    (s.toWords64LE.1 &&& (0x00000000ffffffff : BitVec 64) = s.toCols32LE.1.setWidth 64) ∧
    (s.toWords64LE.1 >>> 32 = s.toCols32LE.2.1.setWidth 64) ∧
    (s.toWords64LE.2 &&& (0x00000000ffffffff : BitVec 64) = s.toCols32LE.2.2.1.setWidth 64) ∧
    (s.toWords64LE.2 >>> 32 = s.toCols32LE.2.2.2.setWidth 64) := by
  have h := congrArg AesBlock.toWords64LE (AesBlock.ofCols32LE_toCols32LE s)
  rw [AesBlock.toWords64LE_ofCols32LE] at h
  rw [← congrArg Prod.fst h, ← congrArg Prod.snd h]
  have hlo : ∀ a b : BitVec 32,
      pack2U32Word (a.setWidth 64) (b.setWidth 64) &&& (0x00000000ffffffff : BitVec 64) =
        a.setWidth 64 := fun a b => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, pack2U32Word_getLsbD _ _ j hj, mask32_ofNat_getLsbD]
    by_cases h32 : j < 32
    · simp [h32]
    · simp [h32, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (show 32 ≤ j by omega)]
  have hhi : ∀ a b : BitVec 32,
      pack2U32Word (a.setWidth 64) (b.setWidth 64) >>> 32 = b.setWidth 64 := fun a b => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_ushiftRight]
    by_cases h32 : j < 32
    · simp only [pack2U32Word_getLsbD _ _ (32 + j) (by omega), show ¬(32 + j < 32) by omega,
        ↓reduceIte, show 32 + j - 32 = j by omega]
    · rw [BitVec.getLsbD_of_ge _ _ (show 64 ≤ 32 + j by omega),
        BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (show 32 ≤ j by omega), Bool.and_false]
  exact ⟨hlo _ _, hhi _ _, hlo _ _, hhi _ _⟩

private theorem int_toBytes8_eq_u64LE (w : BitVec 64) :
    Int.toBytes 8 (w.toNat : Int) =
      [UInt8.ofBitVec (byteOfU64LE w 0), UInt8.ofBitVec (byteOfU64LE w 1),
       UInt8.ofBitVec (byteOfU64LE w 2), UInt8.ofBitVec (byteOfU64LE w 3),
       UInt8.ofBitVec (byteOfU64LE w 4), UInt8.ofBitVec (byteOfU64LE w 5),
       UInt8.ofBitVec (byteOfU64LE w 6), UInt8.ofBitVec (byteOfU64LE w 7)] :=
  BytesWord.int_toBytes8_toNat_eq_u64ToBytesLE w

public theorem bytesN8_append (xs ys : List (BitVec 64)) :
    bytesN 8 (xs ++ ys) = bytesN 8 xs ++ bytesN 8 ys := by
  simp [bytesN, List.flatMap_append]

private theorem bytesN8_pair_eq_aesBlock_toBytes (lo hi : BitVec 64) :
    bytesN 8 [lo, hi] = (AesBlock.ofWords64LE lo hi).toBytes := by
  simp only [bytesN, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    int_toBytes8_eq_u64LE, AesBlock.ofWords64LE, AesBlock.toBytes]
  rfl

public theorem AesBlock.toBytes_length (s : AesBlock) : s.toBytes.length = 16 := rfl

public theorem AesBlock.toBytes_ofBytes (bs : List UInt8) (h : bs.length = 16) :
    (AesBlock.ofBytes bs).toBytes = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  dsimp only [AesBlock.ofBytes, AesBlock.toBytes]
  simp

public theorem AesBlock.bytesN8_toWords64LE (s : AesBlock) :
    bytesN 8 [s.toWords64LE.1, s.toWords64LE.2] = s.toBytes := by
  rw [bytesN8_pair_eq_aesBlock_toBytes, AesBlock.ofWords64LE_toWords64LE]

public theorem bytesN8_blocks4Words (b0 b1 b2 b3 : AesBlock) :
    bytesN 8 (blocks4Words b0 b1 b2 b3) =
      b0.toBytes ++ b1.toBytes ++ b2.toBytes ++ b3.toBytes := by
  have h : blocks4Words b0 b1 b2 b3 =
      [b0.toWords64LE.1, b0.toWords64LE.2] ++ [b1.toWords64LE.1, b1.toWords64LE.2] ++
      [b2.toWords64LE.1, b2.toWords64LE.2] ++ [b3.toWords64LE.1, b3.toWords64LE.2] := rfl
  rw [h, bytesN8_append, bytesN8_append, bytesN8_append,
      AesBlock.bytesN8_toWords64LE, AesBlock.bytesN8_toWords64LE,
      AesBlock.bytesN8_toWords64LE, AesBlock.bytesN8_toWords64LE]

public theorem GhashBlock.toBytes_length (g : GhashBlock) : g.toBytes.length = 16 := rfl

public theorem GhashBlock.toBytes_eq_bytesN8 (g : GhashBlock) :
    g.toBytes = bytesN 8 [g.toWords64LE.1, g.toWords64LE.2] := by
  dsimp only [GhashBlock.toBytes]
  rw [bytesN8_pair_eq_aesBlock_toBytes]

public theorem GhashBlock.toBytes_ofBytes (bs : List UInt8) (h : bs.length = 16) :
    (GhashBlock.ofBytes bs).toBytes = bs := by
  dsimp only [GhashBlock.ofBytes, GhashBlock.toBytes]
  rw [GhashBlock.toWords64LE_ofWords64LE, AesBlock.ofWords64LE_toWords64LE,
      AesBlock.toBytes_ofBytes bs h]

private theorem bytesToGhashBlocks_length :
    ∀ (m : Nat) (bs : List UInt8), (bytesToGhashBlocks m bs).length = m
  | 0, _ => rfl
  | m + 1, bs => by simp [bytesToGhashBlocks, bytesToGhashBlocks_length m]

private theorem bytesN8_ghashBlocksToWords :
    ∀ (m : Nat) (bs : List UInt8), bs.length = 16 * m →
      bytesN 8 (ghashBlocksToWords (bytesToGhashBlocks m bs)) = bs
  | 0, bs, h => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; rfl
  | m + 1, bs, h => by
    dsimp only [bytesToGhashBlocks]
    rw [ghashBlocksToWords_cons, bytesN8_append]
    have h16 : (bs.take 16).length = 16 := List.length_take_of_le (by omega)
    have hdrop : (bs.drop 16).length = 16 * m := by rw [List.length_drop, h]; omega
    rw [← GhashBlock.toBytes_eq_bytesN8, GhashBlock.toBytes_ofBytes _ h16,
        bytesN8_ghashBlocksToWords m (bs.drop 16) hdrop, List.take_append_drop]

public theorem word8Array_append (a : BitVec 64) (xs ys : List (BitVec 64))
    (h : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    word8Array a (xs ++ ys) =
      (word8Array a xs ⋆ word8Array (a + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  rw [word8Array_eq a (xs ++ ys) (by simp; omega), word8Array_eq a xs (by omega),
      word8Array_eq _ ys (by omega), bytesN8_append,
      eq_append_At a (bytesN 8 xs) (bytesN 8 ys) (by simp [bytesN_length]; omega), bytesN_length]

private theorem eq_At_to_word8Array_block16 (p : BitVec 64) (bs : List UInt8) (h : bs.length = 16) :
    let s := AesBlock.ofBytes bs
    Eq (bs.At p) = word8Array p [s.toWords64LE.1, s.toWords64LE.2] := by
  dsimp only
  rw [word8Array_eq p _ (by simp), AesBlock.bytesN8_toWords64LE, AesBlock.toBytes_ofBytes bs h]

private theorem eq_At_to_word8Array_key32 (p : BitVec 64) (bs : List UInt8) (h : bs.length = 32) :
    let k : Aes256Key := ⟨AesBlock.ofBytes (bs.take 16), AesBlock.ofBytes (bs.drop 16)⟩
    Eq (bs.At p) =
      word8Array p
        [k.lo.toWords64LE.1, k.lo.toWords64LE.2, k.hi.toWords64LE.1, k.hi.toWords64LE.2] := by
  dsimp only
  rw [word8Array_eq p _ (by simp)]
  have hsplit : [((AesBlock.ofBytes (bs.take 16)).toWords64LE).1,
      ((AesBlock.ofBytes (bs.take 16)).toWords64LE).2,
      ((AesBlock.ofBytes (bs.drop 16)).toWords64LE).1,
      ((AesBlock.ofBytes (bs.drop 16)).toWords64LE).2] =
      [((AesBlock.ofBytes (bs.take 16)).toWords64LE).1,
       ((AesBlock.ofBytes (bs.take 16)).toWords64LE).2] ++
      [((AesBlock.ofBytes (bs.drop 16)).toWords64LE).1,
       ((AesBlock.ofBytes (bs.drop 16)).toWords64LE).2] := rfl
  rw [hsplit, bytesN8_append, AesBlock.bytesN8_toWords64LE, AesBlock.bytesN8_toWords64LE,
      AesBlock.toBytes_ofBytes _ (List.length_take_of_le (by omega)),
      AesBlock.toBytes_ofBytes _ (by rw [List.length_drop, h]),
      List.take_append_drop]

private theorem eq_At_to_word8Array_pt64 (p : BitVec 64) (bs : List UInt8) (h : bs.length = 64) :
    let b0 := AesBlock.ofBytes (bs.take 16)
    let b1 := AesBlock.ofBytes ((bs.drop 16).take 16)
    let b2 := AesBlock.ofBytes ((bs.drop 32).take 16)
    let b3 := AesBlock.ofBytes (bs.drop 48)
    Eq (bs.At p) = word8Array p (blocks4Words b0 b1 b2 b3) := by
  dsimp only
  rw [word8Array_eq p _ (by simp [blocks4Words_length]), bytesN8_blocks4Words,
      AesBlock.toBytes_ofBytes _ (List.length_take_of_le (by omega)),
      AesBlock.toBytes_ofBytes _ (by simp [h]),
      AesBlock.toBytes_ofBytes _ (by simp [h]),
      AesBlock.toBytes_ofBytes _ (by simp [h]),
      ← List.take_add, ← List.take_add, List.take_append_drop]

/-! ## 2. `Fn.Wf`, Acyclicity, & Static DOIT Constant-Time Verification (`<= std3`) -/

public theorem aesSboxBsFn_wf : aesSboxBsFn.Wf := by t_wf_reify
public theorem aesSubWordCtFn_wf : aesSubWordCtFn.Wf := by t_wf_reify
public theorem aesStoreRkBsFn_wf : aesStoreRkBsFn.Wf := by t_wf_reify
public theorem aes128ExpandKeyFn_wf : aes128ExpandKeyFn.Wf := by t_wf_reify
public theorem aes256ExpandKeyFn_wf : aes256ExpandKeyFn.Wf := by t_wf_reify
public theorem aesEncrypt4BlocksRoundsFn_wf : aesEncrypt4BlocksRoundsFn.Wf := by t_wf_reify
public theorem aes128Encrypt4BlocksFn_wf : aes128Encrypt4BlocksFn.Wf := by t_wf_reify
public theorem aes256Encrypt4BlocksFn_wf : aes256Encrypt4BlocksFn.Wf := by t_wf_reify
public theorem ghashBlocksFn_wf : ghashBlocksFn.Wf := by t_wf_reify
private theorem aes128Bs4EntryFn_wf : aes128Bs4EntryFn.Wf := by t_wf_reify
private theorem aes256Bs4EntryFn_wf : aes256Bs4EntryFn.Wf := by t_wf_reify
private theorem ghashEntryFn_wf : ghashEntryFn.Wf := by t_wf_reify

public theorem aesBitslicedMod_acyclic : aesBitslicedMod.checkAcyclic = true := by t_kernel_rfl

/-- Static DOIT opcode safety across all 12 functions in `aesBitslicedMod` (`0` `.udiv`/`.urem`,
`0` floating-point opcodes, `<= std3`). -/
public theorem aesBitslicedMod_doitSafe :
    aesBitslicedMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-! ## 3. PHOAS Combinator `wp` Lemmas -/

private theorem interleaveInK_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (lo hi : BitVec 64) (k : BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (interleaveInK lo hi k) m =
      let p := interleaveInWords lo hi; wp Γ Q X (k p.1 p.2) m := rfl

private theorem interleaveOutK_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (ev od : BitVec 64) (k : BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (interleaveOutK ev od k) m =
      let p := interleaveOutWords ev od; wp Γ Q X (k p.1 p.2) m := rfl

@[simp] private theorem bsWords_eta (x : BsWords) :
    (⟨x.q0, x.q1, x.q2, x.q3, x.q4, x.q5, x.q6, x.q7⟩ : BsWords) = x := rfl

private theorem orthoPairK_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (d mask a b : BitVec 64) (hd : d.toNat % 64 = d.toNat)
    (k : BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (orthoPairK d mask a b k) m =
      let p := orthoPair d.toNat mask a b; wp Γ Q X (k p.1 p.2) m := by
  dsimp only [orthoPairK, orthoPair]
  change wp Γ Q X
    (k (a ^^^ (((a >>> (d.toNat % 64) ^^^ b) &&& mask) <<< (d.toNat % 64)))
      (b ^^^ ((a >>> (d.toNat % 64) ^^^ b) &&& mask))) m = _
  rw [hd]

private theorem ortho8K_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (ortho8K w0 w1 w2 w3 w4 w5 w6 w7 k) m =
      let r := ortho8Words ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
      wp Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m := by
  dsimp only [ortho8K, ortho8Words]
  repeat rw [orthoPairK_eq _ _ _ _ rfl]
  rfl

private theorem ortho8K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (q : BsWords)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : let r := ortho8Words q
          wp Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m) :
    wp Γ Q X (ortho8K q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7 k) m := by
  rw [ortho8K_eq]; exact hk

private theorem evalBpGatesK_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (reg : RegTree (BitVec 64)) (gs : List BpGate) (k : RegTree (BitVec 64) → Expr Val Cont rs) :
    wp Γ Q X (evalBpGatesK reg gs k) m =
      wp Γ Q X (k (evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·) reg gs)) m := by
  induction gs generalizing reg with
  | nil => rfl
  | cons g gs ih => cases g <;> exact ih _

private theorem bpSboxKOf_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (gs : List BpGate) (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (bpSboxKOf gs q0 q1 q2 q3 q4 q5 q6 q7 k) m =
      let r := bpSboxWordsOf gs ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
      wp Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m :=
  evalBpGatesK_eq _ gs _

private theorem bpSboxK_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (bpSboxK q0 q1 q2 q3 q4 q5 q6 q7 k) m =
      let r := bpSboxWords ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
      wp Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m :=
  bpSboxKOf_eq bpSboxGates q0 q1 q2 q3 q4 q5 q6 q7 k

private theorem bpSboxK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (q : BsWords)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : let r := bpSboxWords q
          wp Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m) :
    wp Γ Q X (bpSboxK q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7 k) m := by
  rw [bpSboxK_eq]; exact hk

private theorem shiftRowsWordK_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x : BitVec 64) (k : BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (shiftRowsWordK x k) m = wp Γ Q X (k (shiftRowsWord x)) m := rfl

private theorem shiftRowsK_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (shiftRowsK q0 q1 q2 q3 q4 q5 q6 q7 k) m =
      let r := shiftRowsWords ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
      wp Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m := by
  dsimp only [shiftRowsK, shiftRowsWords]
  repeat rw [shiftRowsWordK_eq]

private theorem mixColumnsK_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (mixColumnsK q0 q1 q2 q3 q4 q5 q6 q7 k) m =
      let r := mixColumnsWords ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
      wp Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m := rfl

private theorem gf128StepK_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (xh xl vh vl zh zl : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (gf128StepK xh xl vh vl zh zl k) m =
      let (xh', xl', vh', vl', zh', zl') := gf128StepWords xh xl vh vl zh zl
      wp Γ Q X (k xh' xl' vh' vl' zh' zl') m := rfl

private theorem gf128StepK_eq_block {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (x v z : GhashBlock)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (gf128StepK x.hi x.lo v.hi v.lo z.hi z.lo k) m =
      let (x', v', z') := gf128Step x v z
      wp Γ Q X (k x'.hi x'.lo v'.hi v'.lo z'.hi z'.lo) m := by
  rw [gf128StepK_eq, gf128StepWords_eq_spec]

private theorem gf128Step8K_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x v z : GhashBlock)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (gf128Step8K x.hi x.lo v.hi v.lo z.hi z.lo k) m =
      let (x', v', z') := gf128Steps 8 x v z
      wp Γ Q X (k x'.hi x'.lo v'.hi v'.lo z'.hi z'.lo) m := by
  dsimp only [gf128Step8K, gf128Steps]
  rcases h1 : gf128Step x v z with ⟨x1, v1, z1⟩
  rcases h2 : gf128Step x1 v1 z1 with ⟨x2, v2, z2⟩
  rcases h3 : gf128Step x2 v2 z2 with ⟨x3, v3, z3⟩
  rcases h4 : gf128Step x3 v3 z3 with ⟨x4, v4, z4⟩
  rcases h5 : gf128Step x4 v4 z4 with ⟨x5, v5, z5⟩
  rcases h6 : gf128Step x5 v5 z5 with ⟨x6, v6, z6⟩
  rcases h7 : gf128Step x6 v6 z6 with ⟨x7, v7, z7⟩
  rcases h8 : gf128Step x7 v7 z7 with ⟨x8, v8, z8⟩
  rw [gf128StepK_eq_block, h1]; dsimp only
  rw [gf128StepK_eq_block, h2]; dsimp only
  rw [gf128StepK_eq_block, h3]; dsimp only
  rw [gf128StepK_eq_block, h4]; dsimp only
  rw [gf128StepK_eq_block, h5]; dsimp only
  rw [gf128StepK_eq_block, h6]; dsimp only
  rw [gf128StepK_eq_block, h7]; dsimp only
  rw [gf128StepK_eq_block, h8]

private theorem wp_load_w8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} (i : Nat) {a : Arg Val i64} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (word8Array base xs ⋆ R) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨xs[i], heq ▸ load_word8Array hi hm, hk⟩

private theorem wp_store_w8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} (i : Nat) {v a : Arg Val i64} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (word8Array base xs ⋆ R) m)
    (hk : ∀ m', (word8Array base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  let ⟨hok, hm'⟩ := store_word8Array v.val hi hm
  ⟨heq ▸ hok, hk _ (heq ▸ hm')⟩

private theorem load8K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) {R : Mem 64 → Prop}
    (hm : (word8Array p [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : wp Γ Q X (k w0 w1 w2 w3 w4 w5 w6 w7) m) :
    wp Γ Q X (load8K p k) m := by
  dsimp only [load8K]
  sym =>
    ftactic => refine wp_load_w8 0 (by simp [Arg.val]) (by simp) hm ?_
    fstep; ftactic => refine wp_load_w8 1 rfl (by simp) hm ?_
    fstep; ftactic => refine wp_load_w8 2 rfl (by simp) hm ?_
    fstep; ftactic => refine wp_load_w8 3 rfl (by simp) hm ?_
    fstep; ftactic => refine wp_load_w8 4 rfl (by simp) hm ?_
    fstep; ftactic => refine wp_load_w8 5 rfl (by simp) hm ?_
    fstep; ftactic => refine wp_load_w8 6 rfl (by simp) hm ?_
    fstep; tactic => exact wp_load_w8 7 rfl (by simp) hm hk

private theorem store8K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (p v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) (old : List (BitVec 64)) {R : Mem 64 → Prop}
    (hold : old.length = 8)
    (hm : (word8Array p old ⋆ R) m)
    (k : Expr Val Cont rs)
    (hk : ∀ m', (word8Array p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (store8K p v0 v1 v2 v3 v4 v5 v6 v7 k) m := by
  rcases old with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | ⟨o7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hold
  dsimp only [store8K]
  sym =>
    ftactic => refine wp_store_w8 0 (by simp [Arg.val]) (by simp) hm fun _ hm => ?_
    fstep; ftactic => refine wp_store_w8 1 rfl (by simp) hm fun _ hm => ?_
    fstep; ftactic => refine wp_store_w8 2 rfl (by simp) hm fun _ hm => ?_
    fstep; ftactic => refine wp_store_w8 3 rfl (by simp) hm fun _ hm => ?_
    fstep; ftactic => refine wp_store_w8 4 rfl (by simp) hm fun _ hm => ?_
    fstep; ftactic => refine wp_store_w8 5 rfl (by simp) hm fun _ hm => ?_
    fstep; ftactic => refine wp_store_w8 6 rfl (by simp) hm fun _ hm => ?_
    fstep; tactic => exact wp_store_w8 7 rfl (by simp) hm hk

private theorem xorRkMemK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (q rk : BsWords) (rk_p : BitVec 64) {R : Mem 64 → Prop}
    (hm : (word8Array rk_p rk.toList ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : let o := q.xor rk; wp Γ Q X (k o.q0 o.q1 o.q2 o.q3 o.q4 o.q5 o.q6 o.q7) m) :
    wp Γ Q X (xorRkMemK q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7 rk_p k) m := by
  dsimp only [xorRkMemK]
  refine load8K_spec rk_p rk.q0 rk.q1 rk.q2 rk.q3 rk.q4 rk.q5 rk.q6 rk.q7 hm _ ?_
  sym => fsteps_nogrp; tactic => exact hk

/-! ## 4. Specifications, `Func.wp` Proofs for All 12 Functions, & `aesBitslicedMod_ok` -/

/-- Contract for `$aes_sbox_bs(q_ptr)`. -/
@[expose] public def aesSboxBsSpec : Spec [i64] [] := fun (q_ptr, ()) m Q _ =>
  ∃ (q : BsWords) (R : Mem 64 → Prop),
    (word8Array q_ptr q.toList ⋆ R) m ∧
    ∀ m', (word8Array q_ptr (bpSboxWords q).toList ⋆ R) m' → Q () m'

/-- Contract for `$aes_sub_word_ct(w) -> l`. -/
@[expose] public def aesSubWordCtSpec : Spec [i64] [i64] := fun (w, ()) m Q _ =>
  Q ((subWord (w.setWidth 32)).setWidth 64, ()) m

/-- Contract for `$aes_store_rk_bs(rk_dst, w01, w23)`. -/
@[expose] public def aesStoreRkBsSpec : Spec [i64, i64, i64] [] :=
  fun (rk_dst, w01, w23, ()) m Q _ =>
    ∃ (old : List (BitVec 64)) (R : Mem 64 → Prop),
      old.length = 8 ∧
      (word8Array rk_dst old ⋆ R) m ∧
      ∀ m',
        (word8Array rk_dst
          (encode4Blocks (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)
            (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)).toList ⋆ R) m' →
        Q () m'

/-- Contract for `$aes128_expand_key(rk_buf, key_ptr)`. -/
@[expose] public def aes128ExpandKeySpec : Spec [i64, i64] [] :=
  fun (rk_buf, key_ptr, ()) m Q _ =>
    ∃ (key : AesBlock) (old : List (BitVec 64)) (R : Mem 64 → Prop),
      old.length = 88 ∧
      (word8Array rk_buf old ⋆
        word8Array key_ptr [key.toWords64LE.1, key.toWords64LE.2] ⋆ R) m ∧
      ∀ m',
        (word8Array rk_buf (encodeRks (expandKey128 key)) ⋆
          word8Array key_ptr [key.toWords64LE.1, key.toWords64LE.2] ⋆ R) m' → Q () m'

/-- Contract for `$aes256_expand_key(rk_buf, key_ptr)`. -/
@[expose] public def aes256ExpandKeySpec : Spec [i64, i64] [] :=
  fun (rk_buf, key_ptr, ()) m Q _ =>
    ∃ (key : Aes256Key) (old : List (BitVec 64)) (R : Mem 64 → Prop),
      old.length = 120 ∧
      (word8Array rk_buf old ⋆
        word8Array key_ptr
          [key.lo.toWords64LE.1, key.lo.toWords64LE.2,
           key.hi.toWords64LE.1, key.hi.toWords64LE.2] ⋆ R) m ∧
      ∀ m',
        (word8Array rk_buf (encodeRks (expandKey256 key)) ⋆
          word8Array key_ptr
            [key.lo.toWords64LE.1, key.lo.toWords64LE.2,
             key.hi.toWords64LE.1, key.hi.toWords64LE.2] ⋆ R) m' → Q () m'

/-- Contract for `$aes_encrypt_4blocks_rounds(out_ptr, rk_buf, pt_ptr, mid_rounds)`. -/
@[expose] public def aesEncrypt4BlocksRoundsSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out_ptr, rk_buf, pt_ptr, mid_rounds, ()) m Q _ =>
    ∃ (rk0 rkFin : AesBlock) (mid : List AesBlock)
      (b0 b1 b2 b3 : AesBlock) (oldOut : List (BitVec 64)) (R : Mem 64 → Prop),
      let rks := rk0 :: (mid ++ [rkFin])
      1 ≤ mid.length ∧ mid.length ≤ 32 ∧
      mid_rounds = BitVec.ofNat 64 mid.length ∧
      oldOut.length = 8 ∧
      (word8Array out_ptr oldOut ⋆
        word8Array rk_buf (encodeRks rks) ⋆
        word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m ∧
      ∀ m',
        (word8Array out_ptr
          (blocks4Words (aesEncryptWithRks rks b0) (aesEncryptWithRks rks b1)
            (aesEncryptWithRks rks b2) (aesEncryptWithRks rks b3)) ⋆
          word8Array rk_buf (encodeRks rks) ⋆
          word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m' → Q () m'

/-- Contract for `$aes128_encrypt_4blocks(out_ptr, rk_buf, pt_ptr)`. -/
@[expose] public def aes128Encrypt4BlocksSpec : Spec [i64, i64, i64] [] :=
  fun (out_ptr, rk_buf, pt_ptr, ()) m Q _ =>
    ∃ (key b0 b1 b2 b3 : AesBlock) (oldOut : List (BitVec 64)) (R : Mem 64 → Prop),
      oldOut.length = 8 ∧
      (word8Array out_ptr oldOut ⋆
        word8Array rk_buf (encodeRks (expandKey128 key)) ⋆
        word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m ∧
      ∀ m',
        (word8Array out_ptr
          (blocks4Words (aes128Encrypt4 key b0 b1 b2 b3).1
            (aes128Encrypt4 key b0 b1 b2 b3).2.1
            (aes128Encrypt4 key b0 b1 b2 b3).2.2.1
            (aes128Encrypt4 key b0 b1 b2 b3).2.2.2) ⋆
          word8Array rk_buf (encodeRks (expandKey128 key)) ⋆
          word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m' → Q () m'

/-- Contract for `$aes256_encrypt_4blocks(out_ptr, rk_buf, pt_ptr)`. -/
@[expose] public def aes256Encrypt4BlocksSpec : Spec [i64, i64, i64] [] :=
  fun (out_ptr, rk_buf, pt_ptr, ()) m Q _ =>
    ∃ (key : Aes256Key) (b0 b1 b2 b3 : AesBlock) (oldOut : List (BitVec 64)) (R : Mem 64 → Prop),
      oldOut.length = 8 ∧
      (word8Array out_ptr oldOut ⋆
        word8Array rk_buf (encodeRks (expandKey256 key)) ⋆
        word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m ∧
      ∀ m',
        (word8Array out_ptr
          (blocks4Words (aes256Encrypt4 key b0 b1 b2 b3).1
            (aes256Encrypt4 key b0 b1 b2 b3).2.1
            (aes256Encrypt4 key b0 b1 b2 b3).2.2.1
            (aes256Encrypt4 key b0 b1 b2 b3).2.2.2) ⋆
          word8Array rk_buf (encodeRks (expandKey256 key)) ⋆
          word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m' → Q () m'

/-- Contract for `$ghash_blocks(out16, h16, data_ptr, n_blocks)`. -/
@[expose] public def ghashBlocksSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out16, h16, data_ptr, n_blocks, ()) m Q _ =>
    ∃ (h : GhashBlock) (xs : List GhashBlock) (oldOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      xs.length ≤ maxNativeArenaBytes ∧
      n_blocks = BitVec.ofNat 64 xs.length ∧
      oldOut.length = 2 ∧
      (word8Array out16 oldOut ⋆
        word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆
        word8Array data_ptr (ghashBlocksToWords xs) ⋆ R) m ∧
      ∀ m',
        (word8Array out16
          [(ghashBlocks h xs).toWords64LE.1, (ghashBlocks h xs).toWords64LE.2] ⋆
          word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆
          word8Array data_ptr (ghashBlocksToWords xs) ⋆ R) m' → Q () m'

/-- Byte-arena contract for `$aes128_bs4_entry(scr, key_ptr, key_len, pt_ptr, pt_len) -> l`. -/
@[expose] public def aes128Bs4EntrySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (scr, key_ptr, key_len, pt_ptr, pt_len, ()) m Q _ =>
    ∃ (keyBs ptBs scrBs : List UInt8) (R : Mem 64 → Prop),
      keyBs.length ≤ maxNativeArenaBytes ∧
      ptBs.length ≤ maxNativeArenaBytes ∧
      scrBs.length = 768 ∧
      (Eq (keyBs.At key_ptr) ⋆ Eq (ptBs.At pt_ptr) ⋆ Eq (scrBs.At scr) ⋆ R) m ∧
      key_len = BitVec.ofNat 64 keyBs.length ∧
      pt_len = BitVec.ofNat 64 ptBs.length ∧
      ∀ (rc : BitVec 64) (outBs rkBs : List UInt8) (m' : Mem 64),
        outBs.length = 64 →
        rkBs.length = 704 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ keyBs.length = 16 ∧ ptBs.length = 64) →
        (rc = 1#64 → outBs = aes128Encrypt4Bytes keyBs ptBs) →
        (Eq ((outBs ++ rkBs).At scr) ⋆ Eq (keyBs.At key_ptr) ⋆ Eq (ptBs.At pt_ptr) ⋆ R) m' →
        Q (rc, ()) m'

/-- Byte-arena contract for `$aes256_bs4_entry(scr, key_ptr, key_len, pt_ptr, pt_len) -> l`. -/
@[expose] public def aes256Bs4EntrySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (scr, key_ptr, key_len, pt_ptr, pt_len, ()) m Q _ =>
    ∃ (keyBs ptBs scrBs : List UInt8) (R : Mem 64 → Prop),
      keyBs.length ≤ maxNativeArenaBytes ∧
      ptBs.length ≤ maxNativeArenaBytes ∧
      scrBs.length = 1024 ∧
      (Eq (keyBs.At key_ptr) ⋆ Eq (ptBs.At pt_ptr) ⋆ Eq (scrBs.At scr) ⋆ R) m ∧
      key_len = BitVec.ofNat 64 keyBs.length ∧
      pt_len = BitVec.ofNat 64 ptBs.length ∧
      ∀ (rc : BitVec 64) (outBs rkBs : List UInt8) (m' : Mem 64),
        outBs.length = 64 →
        rkBs.length = 960 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ keyBs.length = 32 ∧ ptBs.length = 64) →
        (rc = 1#64 → outBs = aes256Encrypt4Bytes keyBs ptBs) →
        (Eq ((outBs ++ rkBs).At scr) ⋆ Eq (keyBs.At key_ptr) ⋆ Eq (ptBs.At pt_ptr) ⋆ R) m' →
        Q (rc, ()) m'

/-- Byte-arena contract for `$ghash_entry(out16, h_ptr, h_len, data_ptr, data_len) -> l`. -/
@[expose] public def ghashEntrySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out16, h_ptr, h_len, data_ptr, data_len, ()) m Q _ =>
    ∃ (hBs dataBs scrBs : List UInt8) (R : Mem 64 → Prop),
      hBs.length ≤ maxNativeArenaBytes ∧
      dataBs.length ≤ maxNativeArenaBytes ∧
      scrBs.length = 16 ∧
      (Eq (hBs.At h_ptr) ⋆ Eq (dataBs.At data_ptr) ⋆ Eq (scrBs.At out16) ⋆ R) m ∧
      h_len = BitVec.ofNat 64 hBs.length ∧
      data_len = BitVec.ofNat 64 dataBs.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 16 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ hBs.length = 16 ∧ dataBs.length % 16 = 0) →
        (rc = 1#64 → outBs = ghashBytes hBs dataBs) →
        (Eq (outBs.At out16) ⋆ Eq (hBs.At h_ptr) ⋆ Eq (dataBs.At data_ptr) ⋆ R) m' →
        Q (rc, ()) m'

/-- Module contract environment for `aesBitslicedMod`. -/
@[expose] public def aesBitslicedEnv (f : Sym) (as rs : List Ty) : Spec as rs :=
  if f == "aes_sbox_bs" then
    match as, rs with | [.bits 64], [] => aesSboxBsSpec | _, _ => fun _ _ _ _ => False
  else if f == "aes_sub_word_ct" then
    match as, rs with | [.bits 64], [.bits 64] => aesSubWordCtSpec | _, _ => fun _ _ _ _ => False
  else if f == "aes_store_rk_bs" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64], [] => aesStoreRkBsSpec | _, _ => fun _ _ _ _ => False
  else if f == "aes128_expand_key" then
    match as, rs with
    | [.bits 64, .bits 64], [] => aes128ExpandKeySpec | _, _ => fun _ _ _ _ => False
  else if f == "aes256_expand_key" then
    match as, rs with
    | [.bits 64, .bits 64], [] => aes256ExpandKeySpec | _, _ => fun _ _ _ _ => False
  else if f == "aes_encrypt_4blocks_rounds" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64], [] => aesEncrypt4BlocksRoundsSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "aes128_encrypt_4blocks" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64], [] => aes128Encrypt4BlocksSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "aes256_encrypt_4blocks" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64], [] => aes256Encrypt4BlocksSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "ghash_blocks" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64], [] => ghashBlocksSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "aes128_bs4_entry" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => aes128Bs4EntrySpec
    | _, _ => fun _ _ _ _ => False
  else if f == "aes256_bs4_entry" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => aes256Bs4EntrySpec
    | _, _ => fun _ _ _ _ => False
  else if f == "ghash_entry" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => ghashEntrySpec
    | _, _ => fun _ _ _ _ => False
  else fun _ _ _ _ => False

/-- 1. `Func.wp` proof for `$aes_sbox_bs`. -/
public theorem aesSboxBsFn_wp (Γ : Env) :
    ∀ args m Q X, aesSboxBsSpec args m Q X → Func.wp Γ aesSboxBsFn.body args m Q X := by
  rintro ⟨q_ptr, ⟨⟩⟩ m Q X ⟨q, R, hm, hQ⟩
  dsimp only [Func.wp, aesSboxBsFn]
  refine load8K_spec q_ptr q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7 hm _ ?_
  refine bpSboxK_spec q _ ?_
  refine store8K_spec q_ptr _ _ _ _ _ _ _ _ q.toList rfl hm _ fun m' hm' => ?_
  rw [wp_ret]; exact hQ m' hm'

/-- 4-block `SubBytes` corollary for `$aes_sbox_bs` (`<= std3`). -/
public theorem aesSboxBsFn_wp_blocks (Γ : Env) (q_ptr : BitVec 64) (b0 b1 b2 b3 : AesBlock)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (word8Array q_ptr (encode4Blocks b0 b1 b2 b3).toList ⋆ R) m) :
    Func.wp Γ aesSboxBsFn.body (q_ptr, ()) m
      (fun _ m' =>
        (word8Array q_ptr
          (encode4Blocks (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3)).toList ⋆ R) m')
      (fun _ _ _ _ => False) :=
  aesSboxBsFn_wp Γ (q_ptr, ()) m _ _
    ⟨encode4Blocks b0 b1 b2 b3, R, hm, fun m' hm' => by rwa [bpSboxWords_encode4Blocks] at hm'⟩

/-- 2. `Func.wp` proof for `$aes_sub_word_ct`. -/
public theorem aesSubWordCtFn_wp (Γ : Env) :
    ∀ args m Q X, aesSubWordCtSpec args m Q X → Func.wp Γ aesSubWordCtFn.body args m Q X := by
  rintro ⟨w, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, aesSubWordCtFn]
  rw [wp_let_and_eq]
  dsimp only [Arg.val, Prod.fst, Prod.snd]
  rw [wp_let_copy_eq]
  dsimp only [Arg.val, Prod.fst, Prod.snd]
  rw [show (0x00000000ffffffff : BitVec 64) = 0x00000000ffffffff#64 from rfl,
    show (0 : BitVec 64) = 0#64 from rfl,
    interleaveInK_eq, ortho8K_eq, bpSboxK_eq, ortho8K_eq, interleaveOutK_eq]
  simp only [bsWords_eta]
  rw [wp_let_and_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [wp_ret]
  change Q (subWordCtWord w, ()) m
  rwa [subWordCtWord_eq_subWord]

/-- 3. `Func.wp` proof for `$aes_store_rk_bs`. -/
public theorem aesStoreRkBsFn_wp (Γ : Env) :
    ∀ args m Q X, aesStoreRkBsSpec args m Q X → Func.wp Γ aesStoreRkBsFn.body args m Q X := by
  rintro ⟨rk_dst, w01, w23, ⟨⟩⟩ m Q X ⟨old, R, hold, hm, hQ⟩
  dsimp only [Func.wp, aesStoreRkBsFn]
  rw [interleaveInK_eq, ortho8K_eq]
  dsimp only
  refine store8K_spec rk_dst _ _ _ _ _ _ _ _ old hold hm _ fun m' hm' => ?_
  rw [wp_ret]
  have hrk : (packRkWords w01 w23).toList =
      (encode4Blocks (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)
        (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)).toList :=
    congrArg BsWords.toList (packRkWords_eq_encode4Blocks w01 w23)
  exact hQ m' (hrk ▸ hm')

private theorem rotWord64_eq_rotWord (c : BitVec 32) :
    (((c.setWidth 64 &&& (0x00000000ffffffff : BitVec 64)) >>> 8) |||
     ((c.setWidth 64 &&& (0x00000000ffffffff : BitVec 64)) <<< 24)) &&&
      (0x00000000ffffffff : BitVec 64) = (rotWord c).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  dsimp only [rotWord]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, mask32_ofNat_getLsbD, decide_eq_true hj,
    Bool.true_and]
  by_cases h32 : j < 32
  · by_cases h24 : j < 24
    · simp [h32, h24, show 8 + j < 32 by omega, show 8 + j < 64 by omega]
    · simp [h32, h24, show ¬(8 + j < 32) by omega, show j - 24 < 32 by omega,
        show j - 24 < 64 by omega, BitVec.getLsbD_of_ge c (8 + j) (by omega)]
  · simp [h32, BitVec.getLsbD_of_ge c (8 + j) (by omega)]

private theorem xor32_mask64 (a b : BitVec 32) :
    (a.setWidth 64 ^^^ b.setWidth 64) &&& (0x00000000ffffffff : BitVec 64) =
      (a ^^^ b).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, mask32_ofNat_getLsbD,
    decide_eq_true hj, Bool.true_and]
  by_cases h32 : j < 32
  · simp [h32]
  · simp [h32, BitVec.getLsbD_of_ge _ _ (show 32 ≤ j by omega)]

private theorem xor3_32_mask64 (a b c : BitVec 32) :
    ((a.setWidth 64 ^^^ b.setWidth 64) ^^^ c.setWidth 64) &&& (0x00000000ffffffff : BitVec 64) =
      (a ^^^ b ^^^ c).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, mask32_ofNat_getLsbD,
    decide_eq_true hj, Bool.true_and]
  by_cases h32 : j < 32
  · simp [h32]
  · simp [h32, BitVec.getLsbD_of_ge _ _ (show 32 ≤ j by omega)]

private theorem wp_call1_ret1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (P : Post [i64])
    (hcall : Γ f [i64] [i64] (a, ()) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P (r, ()) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call f (as := [i64]) (bs := [i64]) (.var a, ()) k) m :=
  ⟨P, fun _ _ _ _ => False, hcall, fun ⟨r, ⟨⟩⟩ m' hp => hk r m' hp, fun _ _ _ _ hf => False.elim hf⟩

private theorem wp_call2_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a b : BitVec 64} {k : Unit → Expr Val Cont rs}
    (P : Mem 64 → Prop)
    (hcall : Γ f [i64, i64] [] (a, b, ()) m (fun _ m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64]) (bs := []) (.var a, .var b, ()) k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hcall, fun () m' hp => hk m' hp,
    fun _ _ _ _ hf => False.elim hf⟩

private theorem wp_call3_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a b c : BitVec 64} {k : Unit → Expr Val Cont rs}
    (P : Mem 64 → Prop)
    (hcall : Γ f [i64, i64, i64] [] (a, b, c, ()) m (fun _ m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64]) (bs := []) (.var a, .var b, .var c, ()) k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hcall, fun () m' hp => hk m' hp,
    fun _ _ _ _ hf => False.elim hf⟩

private theorem wp_call4_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a b c d : BitVec 64} {k : Unit → Expr Val Cont rs}
    (P : Mem 64 → Prop)
    (hcall : Γ f [i64, i64, i64, i64] [] (a, b, c, d, ()) m (fun _ m' => P m')
      (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64, i64]) (bs := [])
      (.var a, .var b, .var c, .var d, ()) k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hcall, fun () m' hp => hk m' hp,
    fun _ _ _ _ hf => False.elim hf⟩

private theorem callStoreRk_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hStore : ∀ args m Q X, aesStoreRkBsSpec args m Q X → Γ "aes_store_rk_bs" [i64, i64, i64] []
      args m Q X)
    (rk_buf : BitVec 64) (done : List AesBlock) (remCount : Nat) (remOld : List (BitVec 64))
    (w01 w23 : BitVec 64) {R : Mem 64 → Prop}
    (hfit : 64 * (done.length + (remCount + 1)) ≤ 2 ^ 64)
    (hrem : remOld.length = 8 * (remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) remOld ⋆ R) m)
    (k : Unit → Expr Val Cont rs)
    (hk : ∀ m',
      (word8Array rk_buf (encodeRks (done ++ [AesBlock.ofWords64LE w01 w23])) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "aes_store_rk_bs" (as := [i64, i64, i64]) (bs := [])
      (.var (rk_buf + BitVec.ofNat 64 (64 * done.length)), .var w01, .var w23, ()) k) m := by
  have htakeLen : (remOld.take 8).length = 8 := List.length_take_of_le (by omega)
  have hdropLen : (remOld.drop 8).length = 8 * remCount := by rw [List.length_drop, hrem]; omega
  have hsp : word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) remOld =
      (word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) (remOld.take 8) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8)) := by
    conv => lhs; rw [← List.take_append_drop 8 remOld]
    rw [word8Array_append _ (remOld.take 8) (remOld.drop 8)
      (by rw [htakeLen, hdropLen]; omega), htakeLen]
    have haddr : rk_buf + BitVec.ofNat 64 (64 * done.length) + BitVec.ofNat 64 (8 * 8) =
        rk_buf + BitVec.ofNat 64 (64 * (done.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      have : 64 * (done.length + 1) = 64 * done.length + 64 := by omega
      rw [this, BitVec.ofNat_add]
    rw [haddr]
  rw [hsp] at hm
  have hmFocus :
      (word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) (remOld.take 8) ⋆
       (word8Array rk_buf (encodeRks done) ⋆
        word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R)) m := by
    fperm hm
  refine wp_call3_void _
    (hStore _ m _ _ ⟨remOld.take 8, _, htakeLen, hmFocus, fun m' hm' => hm'⟩)
    fun m' hm' => ?_
  have hmComb :
      ((word8Array rk_buf (encodeRks done) ⋆
        word8Array (rk_buf + BitVec.ofNat 64 (8 * (encodeRks done).length))
          (encode4Blocks (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)
            (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)).toList) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R) m' := by
    rw [encodeRks_length, show 8 * (8 * done.length) = 64 * done.length by omega]
    fperm hm'
  rw [← word8Array_append rk_buf (encodeRks done) _
        (by rw [encodeRks_length, BsWords.toList_length]; omega)] at hmComb
  have henc : encodeRks done ++
      (encode4Blocks (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)
        (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)).toList =
      encodeRks (done ++ [AesBlock.ofWords64LE w01 w23]) := by
    rw [encodeRks_append]; rfl
  rw [henc] at hmComb
  exact hk m' hmComb

private theorem callStoreRk4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hStore : ∀ args m Q X, aesStoreRkBsSpec args m Q X → Γ "aes_store_rk_bs" [i64, i64, i64] []
      args m Q X)
    (rk_buf : BitVec 64) (done : List AesBlock) (remCount : Nat) (remOld : List (BitVec 64))
    (c0 c1 c2 c3 : BitVec 32) {R : Mem 64 → Prop}
    (hfit : 64 * (done.length + (remCount + 1)) ≤ 2 ^ 64)
    (hrem : remOld.length = 8 * (remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) remOld ⋆ R) m)
    (k : Expr Val Cont rs)
    (hk : ∀ m',
      (word8Array rk_buf (encodeRks (done ++ [AesBlock.ofCols32LE c0 c1 c2 c3])) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callStoreRk4K rk_buf (BitVec.ofNat 64 (64 * done.length))
      (c0.setWidth 64) (c1.setWidth 64) (c2.setWidth 64) (c3.setWidth 64) k) m := by
  dsimp only [callStoreRk4K]
  sym =>
    fsteps_nogrp
    tactic =>
      refine callStoreRk_step hStore rk_buf done remCount remOld _ _ hfit hrem hm _ fun m' hm' => ?_
      let blk := AesBlock.ofCols32LE c0 c1 c2 c3
      have hw := AesBlock.toWords64LE_ofCols32LE c0 c1 c2 c3
      have h1 : (c0.setWidth 64 &&& (0x00000000ffffffff : BitVec 64)) |||
          ((c1.setWidth 64 &&& (0x00000000ffffffff : BitVec 64)) <<< 32) = blk.toWords64LE.1 :=
        (congrArg Prod.fst hw).symm
      have h2 : (c2.setWidth 64 &&& (0x00000000ffffffff : BitVec 64)) |||
          ((c3.setWidth 64 &&& (0x00000000ffffffff : BitVec 64)) <<< 32) = blk.toWords64LE.2 :=
        (congrArg Prod.snd hw).symm
      rw [h1, h2, AesBlock.ofWords64LE_toWords64LE] at hm'
      exact hk m' hm'

private theorem aesKeyStepRotStoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    (hSub : ∀ args m Q X, aesSubWordCtSpec args m Q X → Γ "aes_sub_word_ct" [i64] [i64] args m Q X)
    (hStore : ∀ args m Q X, aesStoreRkBsSpec args m Q X → Γ "aes_store_rk_bs" [i64, i64, i64] []
      args m Q X)
    (rk_buf : BitVec 64) (done : List AesBlock) (remCount : Nat) (remOld : List (BitVec 64))
    (rcon64 : BitVec 64) (rc c0 c1 c2 c3 cRot : BitVec 32) {R : Mem 64 → Prop}
    (hrc : rcon64 = rc.setWidth 64)
    (hfit : 64 * (done.length + (remCount + 1)) ≤ 2 ^ 64)
    (hrem : remOld.length = 8 * (remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) remOld ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : let (u0, u1, u2, u3) := aes256KeyStepA rc c0 c1 c2 c3 cRot
      ∀ m',
        (word8Array rk_buf (encodeRks (done ++ [AesBlock.ofCols32LE u0 u1 u2 u3])) ⋆
         word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R) m' →
        wp Γ Q X (k (u0.setWidth 64) (u1.setWidth 64) (u2.setWidth 64) (u3.setWidth 64)) m') :
    wp Γ Q X (aes256KeyStepAStoreK rk_buf (BitVec.ofNat 64 (64 * done.length)) rcon64
      (c0.setWidth 64) (c1.setWidth 64) (c2.setWidth 64) (c3.setWidth 64)
      (cRot.setWidth 64) k) m := by
  subst hrc
  dsimp only [aes256KeyStepAStoreK]
  sym =>
    fsteps_nogrp
    tactic =>
      rw [rotWord64_eq_rotWord]
      refine wp_call1_ret1
        (fun (sw, ()) m1 => sw = (subWord (((rotWord cRot).setWidth 64).setWidth 32)).setWidth 64 ∧
          m1 = m)
        (hSub _ m _ _ ⟨rfl, rfl⟩) fun sw m1 ⟨hsw, hm1⟩ => ?_
      subst hm1; subst hsw
      dsimp only
      rw [BvBits.bv32_setWidth64_setWidth32]
      sym =>
        fsteps_nogrp
        tactic =>
          rw [xor3_32_mask64, xor32_mask64, xor32_mask64, xor32_mask64]
          exact callStoreRk4K_spec hStore rk_buf done remCount remOld _ _ _ _ hfit hrem hm _ hk

private theorem step_ek128_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSub : ∀ args m Q X, aesSubWordCtSpec args m Q X → Γ "aes_sub_word_ct" [i64] [i64] args m Q X)
    (hStore : ∀ args m Q X, aesStoreRkBsSpec args m Q X → Γ "aes_store_rk_bs" [i64, i64, i64] []
      args m Q X)
    (rk_buf : BitVec 64) (done : List AesBlock) (nDone remCount : Nat) (old : List (BitVec 64))
    (rcon64 : BitVec 64) (rc c0 c1 c2 c3 u0 u1 u2 u3 : BitVec 32) {R : Mem 64 → Prop}
    (hstep : aes128KeyStep rc c0 c1 c2 c3 = (u0, u1, u2, u3))
    (hrc : rcon64 = rc.setWidth 64)
    (hdlen : done.length = nDone)
    (hfit : 64 * (nDone + (remCount + 1)) ≤ 2 ^ 64)
    (hold : old.length = 8 * (nDone + remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * nDone))
             (old.drop (8 * nDone)) ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ m',
        (done ++ [AesBlock.ofCols32LE u0 u1 u2 u3]).length = nDone + 1 →
        (word8Array rk_buf (encodeRks (done ++ [AesBlock.ofCols32LE u0 u1 u2 u3])) ⋆
         word8Array (rk_buf + BitVec.ofNat 64 (64 * (nDone + 1)))
           (old.drop (8 * (nDone + 1))) ⋆ R) m' →
        wp Γ Q X (k (u0.setWidth 64) (u1.setWidth 64) (u2.setWidth 64) (u3.setWidth 64)) m') :
    wp Γ Q X (aes128KeyStepStoreK rk_buf (BitVec.ofNat 64 (64 * nDone)) rcon64
      (c0.setWidth 64) (c1.setWidth 64) (c2.setWidth 64) (c3.setWidth 64) k) m := by
  subst hdlen
  have hrem : (old.drop (8 * done.length)).length = 8 * (remCount + 1) := by
    rw [List.length_drop, hold]; omega
  refine aesKeyStepRotStoreK_spec hSub hStore rk_buf done remCount (old.drop (8 * done.length))
    rcon64 rc c0 c1 c2 c3 c3 hrc hfit hrem hm k ?_
  dsimp only [aes256KeyStepA]
  have hproj : (c0 ^^^ subWord (rotWord c3) ^^^ rc,
      c1 ^^^ (c0 ^^^ subWord (rotWord c3) ^^^ rc),
      c2 ^^^ (c1 ^^^ (c0 ^^^ subWord (rotWord c3) ^^^ rc)),
      c3 ^^^ (c2 ^^^ (c1 ^^^ (c0 ^^^ subWord (rotWord c3) ^^^ rc)))) = (u0, u1, u2, u3) := hstep
  rcases Prod.mk.inj hproj with ⟨e0, e123⟩
  rcases Prod.mk.inj e123 with ⟨e1, e23⟩
  rcases Prod.mk.inj e23 with ⟨e2, e3⟩
  rw [e3, e2, e1, e0]; intro m' hm'
  rw [List.drop_drop, show 8 * done.length + 8 = 8 * (done.length + 1) by omega] at hm'
  exact hk m' (by simp) hm'

private theorem step_ek256A_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSub : ∀ args m Q X, aesSubWordCtSpec args m Q X → Γ "aes_sub_word_ct" [i64] [i64] args m Q X)
    (hStore : ∀ args m Q X, aesStoreRkBsSpec args m Q X → Γ "aes_store_rk_bs" [i64, i64, i64] []
      args m Q X)
    (rk_buf : BitVec 64) (done : List AesBlock) (nDone remCount : Nat) (old : List (BitVec 64))
    (rc c0 c1 c2 c3 c7 u0 u1 u2 u3 : BitVec 32) {R : Mem 64 → Prop}
    (hstep : aes256KeyStepA rc c0 c1 c2 c3 c7 = (u0, u1, u2, u3))
    (hdlen : done.length = nDone)
    (hfit : 64 * (nDone + (remCount + 1)) ≤ 2 ^ 64)
    (hold : old.length = 8 * (nDone + remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * nDone))
             (old.drop (8 * nDone)) ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ m',
        (done ++ [AesBlock.ofCols32LE u0 u1 u2 u3]).length = nDone + 1 →
        (word8Array rk_buf (encodeRks (done ++ [AesBlock.ofCols32LE u0 u1 u2 u3])) ⋆
         word8Array (rk_buf + BitVec.ofNat 64 (64 * (nDone + 1)))
           (old.drop (8 * (nDone + 1))) ⋆ R) m' →
        wp Γ Q X (k (u0.setWidth 64) (u1.setWidth 64) (u2.setWidth 64) (u3.setWidth 64)) m') :
    wp Γ Q X (aes256KeyStepAStoreK rk_buf (BitVec.ofNat 64 (64 * nDone)) (rc.setWidth 64)
      (c0.setWidth 64) (c1.setWidth 64) (c2.setWidth 64) (c3.setWidth 64)
      (c7.setWidth 64) k) m := by
  subst hdlen
  have hrem : (old.drop (8 * done.length)).length = 8 * (remCount + 1) := by
    rw [List.length_drop, hold]; omega
  refine aesKeyStepRotStoreK_spec hSub hStore rk_buf done remCount (old.drop (8 * done.length))
    (rc.setWidth 64) rc c0 c1 c2 c3 c7 rfl hfit hrem hm k ?_
  rw [hstep]; intro m' hm'
  rw [List.drop_drop, show 8 * done.length + 8 = 8 * (done.length + 1) by omega] at hm'
  exact hk m' (by simp) hm'

private theorem step_ek256B_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSub : ∀ args m Q X, aesSubWordCtSpec args m Q X → Γ "aes_sub_word_ct" [i64] [i64] args m Q X)
    (hStore : ∀ args m Q X, aesStoreRkBsSpec args m Q X → Γ "aes_store_rk_bs" [i64, i64, i64] []
      args m Q X)
    (rk_buf : BitVec 64) (done : List AesBlock) (nDone remCount : Nat) (old : List (BitVec 64))
    (c4 c5 c6 c7 u3 u4 u5 u6 u7 : BitVec 32) {R : Mem 64 → Prop}
    (hstep : aes256KeyStepB c4 c5 c6 c7 u3 = (u4, u5, u6, u7))
    (hdlen : done.length = nDone)
    (hfit : 64 * (nDone + (remCount + 1)) ≤ 2 ^ 64)
    (hold : old.length = 8 * (nDone + remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * nDone))
             (old.drop (8 * nDone)) ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ m',
        (done ++ [AesBlock.ofCols32LE u4 u5 u6 u7]).length = nDone + 1 →
        (word8Array rk_buf (encodeRks (done ++ [AesBlock.ofCols32LE u4 u5 u6 u7])) ⋆
         word8Array (rk_buf + BitVec.ofNat 64 (64 * (nDone + 1)))
           (old.drop (8 * (nDone + 1))) ⋆ R) m' →
        wp Γ Q X (k (u4.setWidth 64) (u5.setWidth 64) (u6.setWidth 64) (u7.setWidth 64)) m') :
    wp Γ Q X (aes256KeyStepBStoreK rk_buf (BitVec.ofNat 64 (64 * nDone))
      (c4.setWidth 64) (c5.setWidth 64) (c6.setWidth 64) (c7.setWidth 64)
      (u3.setWidth 64) k) m := by
  subst hdlen
  have hrem : (old.drop (8 * done.length)).length = 8 * (remCount + 1) := by
    rw [List.length_drop, hold]; omega
  dsimp only [aes256KeyStepBStoreK]
  refine wp_call1_ret1
    (fun (sw, ()) m1 => sw = (subWord ((u3.setWidth 64).setWidth 32)).setWidth 64 ∧ m1 = m)
    (hSub _ m _ _ ⟨rfl, rfl⟩) fun sw m1 ⟨hsw, hm1⟩ => ?_
  subst hm1; subst hsw
  dsimp only
  rw [BvBits.bv32_setWidth64_setWidth32]
  sym =>
    fsteps_nogrp
    tactic =>
      rw [xor32_mask64, xor32_mask64, xor32_mask64, xor32_mask64]
      refine callStoreRk4K_spec hStore rk_buf done remCount (old.drop (8 * done.length))
        _ _ _ _ hfit hrem hm _ ?_
      intro m' hm'
      rw [List.drop_drop, show 8 * done.length + 8 = 8 * (done.length + 1) by omega] at hm'
      have hproj : (c4 ^^^ subWord u3, c5 ^^^ (c4 ^^^ subWord u3),
          c6 ^^^ (c5 ^^^ (c4 ^^^ subWord u3)),
          c7 ^^^ (c6 ^^^ (c5 ^^^ (c4 ^^^ subWord u3)))) = (u4, u5, u6, u7) := hstep
      rcases Prod.mk.inj hproj with ⟨e4, e567⟩
      rcases Prod.mk.inj e567 with ⟨e5, e67⟩
      rcases Prod.mk.inj e67 with ⟨e6, e7⟩
      rw [e7, e6, e5, e4] at hm' ⊢
      exact hk m' (by simp) hm'

/-- 4. `Func.wp` proof for `$aes128_expand_key`. -/
public theorem aes128ExpandKeyFn_wp (Γ : Env)
    (hSub : ∀ args m Q X, aesSubWordCtSpec args m Q X → Γ "aes_sub_word_ct" [i64] [i64] args m Q X)
    (hStore : ∀ args m Q X, aesStoreRkBsSpec args m Q X → Γ "aes_store_rk_bs" [i64, i64, i64] []
      args m Q X) :
    ∀ args m Q X, aes128ExpandKeySpec args m Q X → Func.wp Γ aes128ExpandKeyFn.body args m Q X := by
  rintro ⟨rk_buf, key_ptr, ⟨⟩⟩ m Q X ⟨key, old, R, hold, hm, hQ⟩
  dsimp only [Func.wp, aes128ExpandKeyFn]
  have hmKey : (word8Array key_ptr [key.toWords64LE.1, key.toWords64LE.2] ⋆
      (word8Array rk_buf old ⋆ R)) m := by fperm hm
  sym =>
    ftactic => refine wp_load_w8 0 (by simp [Arg.val]) (by simp) hmKey ?_
    fstep; ftactic => refine wp_load_w8 1 rfl (by simp) hmKey ?_
    fstep; fstep; fstep; fstep
    tactic =>
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have hc := AesBlock.cols32_of_toWords64LE key
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
      have hm0 : (word8Array rk_buf (encodeRks []) ⋆
          word8Array (rk_buf + BitVec.ofNat 64 (64 * ([] : List AesBlock).length)) old ⋆
          (word8Array key_ptr [key.toWords64LE.1, key.toWords64LE.2] ⋆ R)) m := by
        simp only [encodeRks_nil, word8Array_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero]
        fperm hm
      have hrk0 : AesBlock.ofWords64LE key.toWords64LE.1 key.toWords64LE.2 =
          AesBlock.ofCols32LE key.toCols32LE.1 key.toCols32LE.2.1
            key.toCols32LE.2.2.1 key.toCols32LE.2.2.2 := by
        rw [AesBlock.ofWords64LE_toWords64LE, AesBlock.ofCols32LE_toCols32LE]
      conv =>
        arg 4; arg 2; arg 1
        rw [show rk_buf = rk_buf + BitVec.ofNat 64 (64 * ([] : List AesBlock).length) by simp]
      refine callStoreRk_step hStore rk_buf [] 10 old _ _ (by decide) hold hm0 _ fun m0 hm0' => ?_
      rw [hrk0, List.nil_append] at hm0'
      rcases h0 : key.toCols32LE with ⟨c0_0, c1_0, c2_0, c3_0⟩
      simp only [h0] at hm0' ⊢
      rcases hs1 : aes128KeyStep (rconWord 1) c0_0 c1_0 c2_0 c3_0 with ⟨c0_1, c1_1, c2_1, c3_1⟩
      rcases hs2 : aes128KeyStep (rconWord 2) c0_1 c1_1 c2_1 c3_1 with ⟨c0_2, c1_2, c2_2, c3_2⟩
      rcases hs3 : aes128KeyStep (rconWord 3) c0_2 c1_2 c2_2 c3_2 with ⟨c0_3, c1_3, c2_3, c3_3⟩
      rcases hs4 : aes128KeyStep (rconWord 4) c0_3 c1_3 c2_3 c3_3 with ⟨c0_4, c1_4, c2_4, c3_4⟩
      rcases hs5 : aes128KeyStep (rconWord 5) c0_4 c1_4 c2_4 c3_4 with ⟨c0_5, c1_5, c2_5, c3_5⟩
      rcases hs6 : aes128KeyStep (rconWord 6) c0_5 c1_5 c2_5 c3_5 with ⟨c0_6, c1_6, c2_6, c3_6⟩
      rcases hs7 : aes128KeyStep (rconWord 7) c0_6 c1_6 c2_6 c3_6 with ⟨c0_7, c1_7, c2_7, c3_7⟩
      rcases hs8 : aes128KeyStep (rconWord 8) c0_7 c1_7 c2_7 c3_7 with ⟨c0_8, c1_8, c2_8, c3_8⟩
      rcases hs9 : aes128KeyStep (rconWord 9) c0_8 c1_8 c2_8 c3_8 with ⟨c0_9, c1_9, c2_9, c3_9⟩
      rcases hs10 : aes128KeyStep (rconWord 10) c0_9 c1_9 c2_9 c3_9 with
        ⟨c0_10, c1_10, c2_10, c3_10⟩
      let rk0 := AesBlock.ofCols32LE c0_0 c1_0 c2_0 c3_0
      refine step_ek128_wp hSub hStore rk_buf [rk0] 1 9 old 0x01#64 (rconWord 1)
        c0_0 c1_0 c2_0 c3_0 c0_1 c1_1 c2_1 c3_1 hs1 (by t_kernel_rfl) rfl (by decide) hold hm0' _
        fun _ hl hm => ?_
      refine step_ek128_wp hSub hStore rk_buf _ 2 8 old _ (rconWord 2) _ _ _ _ _ _ _ _ hs2
        (by t_kernel_rfl) hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek128_wp hSub hStore rk_buf _ 3 7 old _ (rconWord 3) _ _ _ _ _ _ _ _ hs3
        (by t_kernel_rfl) hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek128_wp hSub hStore rk_buf _ 4 6 old _ (rconWord 4) _ _ _ _ _ _ _ _ hs4
        (by t_kernel_rfl) hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek128_wp hSub hStore rk_buf _ 5 5 old _ (rconWord 5) _ _ _ _ _ _ _ _ hs5
        (by t_kernel_rfl) hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek128_wp hSub hStore rk_buf _ 6 4 old _ (rconWord 6) _ _ _ _ _ _ _ _ hs6
        (by t_kernel_rfl) hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek128_wp hSub hStore rk_buf _ 7 3 old _ (rconWord 7) _ _ _ _ _ _ _ _ hs7
        (by t_kernel_rfl) hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek128_wp hSub hStore rk_buf _ 8 2 old _ (rconWord 8) _ _ _ _ _ _ _ _ hs8
        (by t_kernel_rfl) hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek128_wp hSub hStore rk_buf _ 9 1 old _ (rconWord 9) _ _ _ _ _ _ _ _ hs9
        (by t_kernel_rfl) hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek128_wp hSub hStore rk_buf _ 10 0 old 0x36#64 (rconWord 10) _ _ _ _ _ _ _ _ hs10
        (by t_kernel_rfl) hl (by decide) hold hm _ fun m10 _ hm10 => ?_
      rw [wp_ret]
      have hnil : old.drop (8 * (10 + 1)) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_drop, hold])
      rw [hnil, word8Array_nil] at hm10
      have hexp128 : expandKey128 key =
          (((((((((([rk0] ++ [AesBlock.ofCols32LE c0_1 c1_1 c2_1 c3_1]) ++
            [AesBlock.ofCols32LE c0_2 c1_2 c2_2 c3_2]) ++
            [AesBlock.ofCols32LE c0_3 c1_3 c2_3 c3_3]) ++
            [AesBlock.ofCols32LE c0_4 c1_4 c2_4 c3_4]) ++
            [AesBlock.ofCols32LE c0_5 c1_5 c2_5 c3_5]) ++
            [AesBlock.ofCols32LE c0_6 c1_6 c2_6 c3_6]) ++
            [AesBlock.ofCols32LE c0_7 c1_7 c2_7 c3_7]) ++
            [AesBlock.ofCols32LE c0_8 c1_8 c2_8 c3_8]) ++
            [AesBlock.ofCols32LE c0_9 c1_9 c2_9 c3_9]) ++
            [AesBlock.ofCols32LE c0_10 c1_10 c2_10 c3_10]) := by
        simp only [expandKey128, rk0, h0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10,
          List.cons_append, List.nil_append]
      rw [← hexp128] at hm10
      exact hQ m10 (by fperm hm10)

/-- 5. `Func.wp` proof for `$aes256_expand_key`. -/
public theorem aes256ExpandKeyFn_wp (Γ : Env)
    (hSub : ∀ args m Q X, aesSubWordCtSpec args m Q X → Γ "aes_sub_word_ct" [i64] [i64] args m Q X)
    (hStore : ∀ args m Q X, aesStoreRkBsSpec args m Q X → Γ "aes_store_rk_bs" [i64, i64, i64] []
      args m Q X) :
    ∀ args m Q X, aes256ExpandKeySpec args m Q X → Func.wp Γ aes256ExpandKeyFn.body args m Q X := by
  rintro ⟨rk_buf, key_ptr, ⟨⟩⟩ m Q X ⟨key, old, R, hold, hm, hQ⟩
  dsimp only [Func.wp, aes256ExpandKeyFn]
  let kw := [key.lo.toWords64LE.1, key.lo.toWords64LE.2,
             key.hi.toWords64LE.1, key.hi.toWords64LE.2]
  have hmKey : (word8Array key_ptr kw ⋆ (word8Array rk_buf old ⋆ R)) m := by fperm hm
  refine wp_load_w8 0 (by simp [Arg.val]) (by simp [kw]) hmKey ?_
  rw [wp_let_add_eq]; dsimp only [Arg.val]
  refine wp_load_w8 1 rfl (by simp [kw]) hmKey ?_
  rw [wp_let_add_eq]; dsimp only [Arg.val]
  refine wp_load_w8 2 rfl (by simp [kw]) hmKey ?_
  rw [wp_let_add_eq]; dsimp only [Arg.val]
  refine wp_load_w8 3 rfl (by simp [kw]) hmKey ?_
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    tactic =>
      dsimp only [kw, List.getElem_cons_zero, List.getElem_cons_succ]
      have hclo := AesBlock.cols32_of_toWords64LE key.lo
      have hchi := AesBlock.cols32_of_toWords64LE key.hi
      rw [hclo.1, hclo.2.1, hclo.2.2.1, hclo.2.2.2, hchi.1, hchi.2.1, hchi.2.2.1, hchi.2.2.2]
      have hm0 : (word8Array rk_buf (encodeRks []) ⋆
          word8Array (rk_buf + BitVec.ofNat 64 (64 * ([] : List AesBlock).length)) old ⋆
          (word8Array key_ptr kw ⋆ R)) m := by
        simp only [encodeRks_nil, word8Array_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero]
        fperm hm
      have hrk0 : AesBlock.ofWords64LE key.lo.toWords64LE.1 key.lo.toWords64LE.2 =
          AesBlock.ofCols32LE key.lo.toCols32LE.1 key.lo.toCols32LE.2.1
            key.lo.toCols32LE.2.2.1 key.lo.toCols32LE.2.2.2 := by
        rw [AesBlock.ofWords64LE_toWords64LE, AesBlock.ofCols32LE_toCols32LE]
      have hrk1 : AesBlock.ofWords64LE key.hi.toWords64LE.1 key.hi.toWords64LE.2 =
          AesBlock.ofCols32LE key.hi.toCols32LE.1 key.hi.toCols32LE.2.1
            key.hi.toCols32LE.2.2.1 key.hi.toCols32LE.2.2.2 := by
        rw [AesBlock.ofWords64LE_toWords64LE, AesBlock.ofCols32LE_toCols32LE]
      conv =>
        arg 4; arg 2; arg 1
        rw [show rk_buf = rk_buf + BitVec.ofNat 64 (64 * ([] : List AesBlock).length) by simp]
      refine callStoreRk_step hStore rk_buf [] 14 old _ _ (by decide) hold hm0 _ fun m0 hm0' => ?_
      rw [hrk0, List.nil_append] at hm0'
      rw [wp_let_add_eq]; dsimp only [Arg.val]
      refine callStoreRk_step hStore rk_buf _ 13 _ _ _ (by simp)
        (by rw [List.length_drop, hold]) hm0' _ fun m1 hm1 => ?_
      rw [hrk1, List.drop_drop] at hm1
      rw [show (0x01#64 : BitVec 64) = (rconWord 1).setWidth 64 by t_kernel_rfl,
          show (0x02#64 : BitVec 64) = (rconWord 2).setWidth 64 by t_kernel_rfl,
          show (0x04#64 : BitVec 64) = (rconWord 3).setWidth 64 by t_kernel_rfl,
          show (0x08#64 : BitVec 64) = (rconWord 4).setWidth 64 by t_kernel_rfl,
          show (0x10#64 : BitVec 64) = (rconWord 5).setWidth 64 by t_kernel_rfl,
          show (0x20#64 : BitVec 64) = (rconWord 6).setWidth 64 by t_kernel_rfl,
          show (0x40#64 : BitVec 64) = (rconWord 7).setWidth 64 by t_kernel_rfl]
      rcases h0lo : key.lo.toCols32LE with ⟨c0_0, c1_0, c2_0, c3_0⟩
      rcases h0hi : key.hi.toCols32LE with ⟨c4_0, c5_0, c6_0, c7_0⟩
      simp only [h0lo, h0hi] at hm1 ⊢
      rcases ha1 : aes256KeyStepA (rconWord 1) c0_0 c1_0 c2_0 c3_0 c7_0 with
        ⟨c0_1, c1_1, c2_1, c3_1⟩
      rcases hb1 : aes256KeyStepB c4_0 c5_0 c6_0 c7_0 c3_1 with ⟨c4_1, c5_1, c6_1, c7_1⟩
      rcases ha2 : aes256KeyStepA (rconWord 2) c0_1 c1_1 c2_1 c3_1 c7_1 with
        ⟨c0_2, c1_2, c2_2, c3_2⟩
      rcases hb2 : aes256KeyStepB c4_1 c5_1 c6_1 c7_1 c3_2 with ⟨c4_2, c5_2, c6_2, c7_2⟩
      rcases ha3 : aes256KeyStepA (rconWord 3) c0_2 c1_2 c2_2 c3_2 c7_2 with
        ⟨c0_3, c1_3, c2_3, c3_3⟩
      rcases hb3 : aes256KeyStepB c4_2 c5_2 c6_2 c7_2 c3_3 with ⟨c4_3, c5_3, c6_3, c7_3⟩
      rcases ha4 : aes256KeyStepA (rconWord 4) c0_3 c1_3 c2_3 c3_3 c7_3 with
        ⟨c0_4, c1_4, c2_4, c3_4⟩
      rcases hb4 : aes256KeyStepB c4_3 c5_3 c6_3 c7_3 c3_4 with ⟨c4_4, c5_4, c6_4, c7_4⟩
      rcases ha5 : aes256KeyStepA (rconWord 5) c0_4 c1_4 c2_4 c3_4 c7_4 with
        ⟨c0_5, c1_5, c2_5, c3_5⟩
      rcases hb5 : aes256KeyStepB c4_4 c5_4 c6_4 c7_4 c3_5 with ⟨c4_5, c5_5, c6_5, c7_5⟩
      rcases ha6 : aes256KeyStepA (rconWord 6) c0_5 c1_5 c2_5 c3_5 c7_5 with
        ⟨c0_6, c1_6, c2_6, c3_6⟩
      rcases hb6 : aes256KeyStepB c4_5 c5_5 c6_5 c7_5 c3_6 with ⟨c4_6, c5_6, c6_6, c7_6⟩
      rcases ha7 : aes256KeyStepA (rconWord 7) c0_6 c1_6 c2_6 c3_6 c7_6 with
        ⟨c0_7, c1_7, c2_7, c3_7⟩
      let rk0 := AesBlock.ofCols32LE c0_0 c1_0 c2_0 c3_0
      let rk1 := AesBlock.ofCols32LE c4_0 c5_0 c6_0 c7_0
      refine step_ek256A_wp hSub hStore rk_buf [rk0, rk1] 2 12 old (rconWord 1)
        c0_0 c1_0 c2_0 c3_0 c7_0 c0_1 c1_1 c2_1 c3_1 ha1 rfl (by decide) hold hm1 _
        fun _ hl hm => ?_
      refine step_ek256B_wp hSub hStore rk_buf _ 3 11 old _ _ _ _ _ _ _ _ _ hb1
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256A_wp hSub hStore rk_buf _ 4 10 old (rconWord 2) _ _ _ _ _ _ _ _ _ ha2
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256B_wp hSub hStore rk_buf _ 5 9 old _ _ _ _ _ _ _ _ _ hb2
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256A_wp hSub hStore rk_buf _ 6 8 old (rconWord 3) _ _ _ _ _ _ _ _ _ ha3
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256B_wp hSub hStore rk_buf _ 7 7 old _ _ _ _ _ _ _ _ _ hb3
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256A_wp hSub hStore rk_buf _ 8 6 old (rconWord 4) _ _ _ _ _ _ _ _ _ ha4
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256B_wp hSub hStore rk_buf _ 9 5 old _ _ _ _ _ _ _ _ _ hb4
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256A_wp hSub hStore rk_buf _ 10 4 old (rconWord 5) _ _ _ _ _ _ _ _ _ ha5
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256B_wp hSub hStore rk_buf _ 11 3 old _ _ _ _ _ _ _ _ _ hb5
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256A_wp hSub hStore rk_buf _ 12 2 old (rconWord 6) _ _ _ _ _ _ _ _ _ ha6
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256B_wp hSub hStore rk_buf _ 13 1 old _ _ _ _ _ _ _ _ _ hb6
        hl (by decide) hold hm _ fun _ hl hm => ?_
      refine step_ek256A_wp hSub hStore rk_buf _ 14 0 old (rconWord 7) _ _ _ _ _ _ _ _ _ ha7
        hl (by decide) hold hm _ fun m14 _ hm14 => ?_
      rw [wp_ret]
      have hnil : old.drop (8 * (14 + 1)) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_drop, hold])
      rw [hnil, word8Array_nil] at hm14
      have hexp256 : expandKey256 key =
          ((((((((((((([rk0, rk1] ++ [AesBlock.ofCols32LE c0_1 c1_1 c2_1 c3_1]) ++
            [AesBlock.ofCols32LE c4_1 c5_1 c6_1 c7_1]) ++
            [AesBlock.ofCols32LE c0_2 c1_2 c2_2 c3_2]) ++
            [AesBlock.ofCols32LE c4_2 c5_2 c6_2 c7_2]) ++
            [AesBlock.ofCols32LE c0_3 c1_3 c2_3 c3_3]) ++
            [AesBlock.ofCols32LE c4_3 c5_3 c6_3 c7_3]) ++
            [AesBlock.ofCols32LE c0_4 c1_4 c2_4 c3_4]) ++
            [AesBlock.ofCols32LE c4_4 c5_4 c6_4 c7_4]) ++
            [AesBlock.ofCols32LE c0_5 c1_5 c2_5 c3_5]) ++
            [AesBlock.ofCols32LE c4_5 c5_5 c6_5 c7_5]) ++
            [AesBlock.ofCols32LE c0_6 c1_6 c2_6 c3_6]) ++
            [AesBlock.ofCols32LE c4_6 c5_6 c6_6 c7_6]) ++
            [AesBlock.ofCols32LE c0_7 c1_7 c2_7 c3_7]) := by
        simp only [expandKey256, rk0, rk1, h0lo, h0hi, ha1, hb1, ha2, hb2, ha3, hb3,
          ha4, hb4, ha5, hb5, ha6, hb6, ha7, List.cons_append, List.nil_append]
      rw [← hexp256] at hm14
      exact hQ m14 (by fperm hm14)

public theorem word8Array_encodeRks_focus (base : BitVec 64) (rks : List AesBlock) (idx : Nat)
    (hidx : idx < rks.length) (hfit : 64 * rks.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      word8Array base (encodeRks rks) =
        (word8Array (base + BitVec.ofNat 64 (64 * idx))
          (encode4Blocks rks[idx] rks[idx] rks[idx] rks[idx]).toList ⋆ F) := by
  have hsp : rks = rks.take idx ++ (rks[idx] :: rks.drop (idx + 1)) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have htk : (rks.take idx).length = idx := List.length_take_of_le (by omega)
  have hdr : (rks.drop (idx + 1)).length = rks.length - (idx + 1) := List.length_drop
  refine ⟨word8Array base (encodeRks (rks.take idx)) ⋆
    word8Array (base + BitVec.ofNat 64 (64 * idx) + 64#64) (encodeRks (rks.drop (idx + 1))), ?_⟩
  conv => lhs; rw [hsp]
  rw [encodeRks_append, encodeRks_cons,
      word8Array_append base (encodeRks (rks.take idx)) _
        (by rw [encodeRks_length, htk, List.length_append, BsWords.toList_length,
                encodeRks_length, hdr]; omega),
      encodeRks_length, htk, show 8 * (8 * idx) = 64 * idx by omega,
      word8Array_append (base + BitVec.ofNat 64 (64 * idx)) _ _
        (by rw [BsWords.toList_length, encodeRks_length, hdr]; omega),
      BsWords.toList_length]
  sep_perm

/-- 6. `Func.wp` proof for `$aes_encrypt_4blocks_rounds`. -/
public theorem aesEncrypt4BlocksRoundsFn_wp (Γ : Env) :
    ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Func.wp Γ aesEncrypt4BlocksRoundsFn.body args m Q X := by
  rintro ⟨out_ptr, rk_buf, pt_ptr, mid_rounds, ⟨⟩⟩ m Q X
    ⟨rk0, rkFin, mid, b0, b1, b2, b3, oldOut, R, hge1, hle32, hmidEq, hold, hm, hQ⟩
  let rks := rk0 :: (mid ++ [rkFin])
  have hrksLen : rks.length = mid.length + 2 := by simp [rks]
  have hrksFit : 64 * rks.length ≤ 2 ^ 64 := by omega
  dsimp only [Func.wp, aesEncrypt4BlocksRoundsFn]
  have hmPt : (word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆
      (word8Array out_ptr oldOut ⋆ word8Array rk_buf (encodeRks rks) ⋆ R)) m := by
    fperm hm
  refine load8K_spec pt_ptr _ _ _ _ _ _ _ _ hmPt _ ?_
  rw [interleaveInK_eq, interleaveInK_eq, interleaveInK_eq, interleaveInK_eq, ortho8K_eq]
  dsimp only
  change wp Γ Q X (xorRkMemK (encode4Blocks b0 b1 b2 b3).q0 (encode4Blocks b0 b1 b2 b3).q1
    (encode4Blocks b0 b1 b2 b3).q2 (encode4Blocks b0 b1 b2 b3).q3
    (encode4Blocks b0 b1 b2 b3).q4 (encode4Blocks b0 b1 b2 b3).q5
    (encode4Blocks b0 b1 b2 b3).q6 (encode4Blocks b0 b1 b2 b3).q7 rk_buf _) m
  obtain ⟨F0, hF0⟩ := word8Array_encodeRks_focus rk_buf rks 0 (by omega) hrksFit
  have hmRk0 : (word8Array rk_buf (encode4Blocks rk0 rk0 rk0 rk0).toList ⋆
      (F0 ⋆ word8Array out_ptr oldOut ⋆ word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R)) m := by
    have hm0 := hm
    rw [hF0] at hm0
    simp only [rks, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hm0
    fperm hm0
  refine xorRkMemK_spec (encode4Blocks b0 b1 b2 b3) (encode4Blocks rk0 rk0 rk0 rk0)
    rk_buf hmRk0 _ ?_
  dsimp only
  rw [← encode4Blocks_xor]
  let s0_init := addRoundKey b0 rk0
  let s1_init := addRoundKey b1 rk0
  let s2_init := addRoundKey b2 rk0
  let s3_init := addRoundKey b3 rk0
  sym =>
    fstep
    tactic =>
      refine wp_loop_break_group
        (fun (f0, f1, f2, f3, f4, f5, f6, f7, rk_fin, ()) m' =>
          m' = m ∧
          rk_fin = rk_buf + BitVec.ofNat 64 (64 * (mid.length + 1)) ∧
          (⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ : BsWords) =
            encode4Blocks (aesMiddleRounds s0_init mid) (aesMiddleRounds s1_init mid)
              (aesMiddleRounds s2_init mid) (aesMiddleRounds s3_init mid))
        (fun n (r0, r1, r2, r3, r4, r5, r6, r7, rkp, rem, ()) m' =>
          m' = m ∧ 1 ≤ n ∧ n ≤ mid.length ∧
          rem = BitVec.ofNat 64 n ∧
          rkp = rk_buf + BitVec.ofNat 64 (64 * (mid.length - n + 1)) ∧
          ∃ s0 s1 s2 s3 : AesBlock,
            (⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ : BsWords) = encode4Blocks s0 s1 s2 s3 ∧
            aesMiddleRounds s0 (mid.drop (mid.length - n)) = aesMiddleRounds s0_init mid ∧
            aesMiddleRounds s1 (mid.drop (mid.length - n)) = aesMiddleRounds s1_init mid ∧
            aesMiddleRounds s2 (mid.drop (mid.length - n)) = aesMiddleRounds s2_init mid ∧
            aesMiddleRounds s3 (mid.drop (mid.length - n)) = aesMiddleRounds s3_init mid)
        ?_ ?_ ?_
      · intro _ ⟨f0, f1, f2, f3, f4, f5, f6, f7, rk_fin, ⟨⟩⟩ m' ⟨hmEq, hrkEq, hst⟩
        subst hmEq; subst hrkEq
        dsimp only [Blocks.get_here]
        rw [bpSboxK_eq, shiftRowsK_eq]
        dsimp only
        obtain ⟨Ffin, hFfin⟩ :=
          word8Array_encodeRks_focus rk_buf rks (mid.length + 1) (by omega) hrksFit
        have hgetFin : rks[mid.length + 1]'(by omega) = rkFin := by
          simp [rks, List.getElem_append_right]
        have hmFin : (word8Array (rk_buf + BitVec.ofNat 64 (64 * (mid.length + 1)))
            (encode4Blocks rkFin rkFin rkFin rkFin).toList ⋆
            (Ffin ⋆ word8Array out_ptr oldOut ⋆
             word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R)) m' := by
          have hm1 := hm; rw [hFfin, hgetFin] at hm1; fperm hm1
        refine xorRkMemK_spec _ (encode4Blocks rkFin rkFin rkFin rkFin) _ hmFin _ ?_
        simp only [bsWords_eta]
        let finQ := aesBsFinalRoundWords ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩
          (encode4Blocks rkFin rkFin rkFin rkFin)
        change wp (rs := []) Γ Q X
          (ortho8K finQ.q0 finQ.q1 finQ.q2 finQ.q3 finQ.q4 finQ.q5 finQ.q6 finQ.q7 _) m'
        dsimp only [finQ]
        rw [hst, aesBsFinalRoundWords_encode4Blocks]
        rw [ortho8K_eq, interleaveOutK_eq, interleaveOutK_eq, interleaveOutK_eq, interleaveOutK_eq]
        dsimp only
        let c0 := aesFinalRound (aesMiddleRounds s0_init mid) rkFin
        let c1 := aesFinalRound (aesMiddleRounds s1_init mid) rkFin
        let c2 := aesFinalRound (aesMiddleRounds s2_init mid) rkFin
        let c3 := aesFinalRound (aesMiddleRounds s3_init mid) rkFin
        have hunp := unpack4Bs_encode4Blocks c0 c1 c2 c3
        change wp (rs := []) Γ Q X (store8K out_ptr
          (unpack4Bs (encode4Blocks c0 c1 c2 c3)).q0 (unpack4Bs (encode4Blocks c0 c1 c2 c3)).q1
          (unpack4Bs (encode4Blocks c0 c1 c2 c3)).q2 (unpack4Bs (encode4Blocks c0 c1 c2 c3)).q3
          (unpack4Bs (encode4Blocks c0 c1 c2 c3)).q4 (unpack4Bs (encode4Blocks c0 c1 c2 c3)).q5
          (unpack4Bs (encode4Blocks c0 c1 c2 c3)).q6 (unpack4Bs (encode4Blocks c0 c1 c2 c3)).q7
          (.ret ())) m'
        rw [hunp]
        have hmOut : (word8Array out_ptr oldOut ⋆
            (word8Array rk_buf (encodeRks rks) ⋆
             word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R)) m' := by fperm hm
        refine store8K_spec out_ptr _ _ _ _ _ _ _ _ oldOut hold hmOut _ fun m'' hm'' => ?_
        rw [wp_ret]
        have hencEq : ∀ pt : AesBlock,
            aesFinalRound (aesMiddleRounds (addRoundKey pt rk0) mid) rkFin =
              aesEncryptWithRks rks pt := by
          intro pt
          have hne : mid ++ [rkFin] ≠ [] := by simp
          cases hcons : mid ++ [rkFin] with
          | nil => exact absurd hcons hne
          | cons hd tl =>
            dsimp only [rks, aesEncryptWithRks]
            simp only [hcons]
            have hdl : (hd :: tl).dropLast = mid := by
              rw [← hcons, List.dropLast_append_of_ne_nil (by simp)]; simp
            have hgl : (hd :: tl).getLastD AesBlock.zero = rkFin := by
              rw [← hcons, List.getLastD_eq_getLast?]; simp
            rw [hdl, hgl]
        dsimp only [c0, c1, c2, c3, s0_init, s1_init, s2_init, s3_init, blocks4ToBs] at hm''
        rw [hencEq b0, hencEq b1, hencEq b2, hencEq b3] at hm''
        change (word8Array out_ptr
          (blocks4Words (aesEncryptWithRks rks b0) (aesEncryptWithRks rks b1)
            (aesEncryptWithRks rks b2) (aesEncryptWithRks rks b3)) ⋆ _) m'' at hm''
        exact hQ m'' (by fperm hm'')
      · intro B L n ⟨r0, r1, r2, r3, r4, r5, r6, r7, rkp, rem, ⟨⟩⟩ m' hB hL
          ⟨hmEq, hn1, hnLe, hremEq, hrkpEq, s0, s1, s2, s3, hq, hs0, hs1, hs2, hs3⟩
        subst hmEq; subst hremEq; subst hrkpEq
        dsimp only [Blocks.get_here]
        let done := mid.length - n
        have hdoneLt : done < mid.length := by omega
        rw [bpSboxK_eq, shiftRowsK_eq, mixColumnsK_eq]
        dsimp only
        obtain ⟨Fcur, hFcur⟩ := word8Array_encodeRks_focus rk_buf rks (done + 1) (by omega) hrksFit
        have hgetCur : rks[done + 1]'(by omega) = mid[done] := by
          simp [rks, List.getElem_append_left hdoneLt]
        have hmCur : (word8Array (rk_buf + BitVec.ofNat 64 (64 * (done + 1)))
            (encode4Blocks mid[done] mid[done] mid[done] mid[done]).toList ⋆
            (Fcur ⋆ word8Array out_ptr oldOut ⋆
             word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R)) m' := by
          have hm1 := hm; rw [hFcur, hgetCur] at hm1; fperm hm1
        refine xorRkMemK_spec _ (encode4Blocks mid[done] mid[done] mid[done] mid[done]) _ hmCur _ ?_
        dsimp only
        have hrnd : aesBsFullRoundWords ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
            (encode4Blocks mid[done] mid[done] mid[done] mid[done]) =
            encode4Blocks (aesFullRound s0 mid[done]) (aesFullRound s1 mid[done])
              (aesFullRound s2 mid[done]) (aesFullRound s3 mid[done]) := by
          rw [hq, aesBsFullRoundWords_encode4Blocks]
        have hsub : BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        have hptr : rk_buf + BitVec.ofNat 64 (64 * (done + 1)) + (64 : BitVec 64) =
            rk_buf + BitVec.ofNat 64 (64 * (done + 2)) := by
          rw [BitVec.add_assoc]; congr 1
          have : 64 * (done + 2) = 64 * (done + 1) + 64 := by omega
          rw [this, BitVec.ofNat_add]; rfl
        have hdrop : mid.drop done = mid[done] :: mid.drop (done + 1) :=
          List.drop_eq_getElem_cons hdoneLt
        rw [hdrop, aesMiddleRounds] at hs0 hs1 hs2 hs3
        sym =>
          fsteps_nogrp
          · tactic =>
              rw [hsub] at hc; rw [hsub, hptr]
              rcases Nat.eq_or_lt_of_le hn1 with rfl | hgt1
              · exact absurd rfl hc
              have hdone2 : done + 2 = mid.length - (n - 1) + 1 := by omega
              have hdone1 : done + 1 = mid.length - (n - 1) := by omega
              rw [hdone2]; rw [hdone1] at hs0 hs1 hs2 hs3
              refine hL (n - 1) _ m' (by omega)
                ⟨rfl, by omega, by omega, rfl, rfl, _, _, _, _, ?_, hs0, hs1, hs2, hs3⟩
              dsimp only [aesBsFullRoundWords] at hrnd
              simpa only [bsWords_eta] using hrnd
          · tactic =>
              rw [hsub] at hc
              have hnEq1 : n = 1 := by
                have := congrArg BitVec.toNat hc
                simp [Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega)] at this
                omega
              have hdoneEnd : done + 1 = mid.length := by omega
              have hdone2 : done + 2 = mid.length + 1 := by omega
              rw [hdoneEnd, List.drop_length, aesMiddleRounds] at hs0 hs1 hs2 hs3
              refine ⟨rfl, ?_, ?_⟩
              · change rk_buf + BitVec.ofNat 64 (64 * (done + 1)) + (64 : BitVec 64) = _
                rw [hptr, hdone2]
              · dsimp only [aesBsFullRoundWords] at hrnd
                simp only [bsWords_eta]
                rw [hrnd, hs0, hs1, hs2, hs3]
      · intro _ L _ hL
        subst hmidEq
        dsimp only [wp, vals, Arg.val]
        exact hL mid.length _ m
          ⟨rfl, hge1, Nat.le_refl _, rfl, by simp, s0_init, s1_init, s2_init, s3_init, rfl,
           by simp, by simp, by simp, by simp⟩

private theorem list_split_last {α : Type} :
    ∀ (l : List α), l ≠ [] → ∃ pre x, l = pre ++ [x] ∧ pre.length + 1 = l.length
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨pre, x, hEq, hLen⟩ := list_split_last (b :: rest) (by simp)
    exact ⟨a :: pre, x, by simp [hEq], by simp [hLen]⟩

private theorem expandKey_split_of_len (ks : List AesBlock) (nMid : Nat)
    (hlen : ks.length = nMid + 2) :
    ∃ k0 kFin mid, ks = k0 :: (mid ++ [kFin]) ∧ mid.length = nMid := by
  cases ks with
  | nil => simp at hlen
  | cons k0 rest =>
    have hne : rest ≠ [] := by intro h; subst h; simp at hlen
    obtain ⟨mid, kFin, hEq, hMid⟩ := list_split_last rest hne
    exact ⟨k0, kFin, mid, by rw [hEq], by simp only [List.length_cons] at hlen; omega⟩

private theorem aesEncrypt4Blocks_of_rounds (Γ : Env)
    (hRnds : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (out_ptr rk_buf pt_ptr : BitVec 64) (ks : List AesBlock) (nMid : Nat)
    (b0 b1 b2 b3 : AesBlock) (oldOut : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) (Q : Post []) (X : XPost)
    (hge1 : 1 ≤ nMid) (hle32 : nMid ≤ 32) (hlen : ks.length = nMid + 2)
    (hold : oldOut.length = 8)
    (hm : (word8Array out_ptr oldOut ⋆ word8Array rk_buf (encodeRks ks) ⋆
      word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m)
    (hQ : ∀ m', (word8Array out_ptr (blocks4Words
      (aesEncryptWithRks ks b0) (aesEncryptWithRks ks b1)
      (aesEncryptWithRks ks b2) (aesEncryptWithRks ks b3)) ⋆
      word8Array rk_buf (encodeRks ks) ⋆
      word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m' → Q () m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := []) "aes_encrypt_4blocks_rounds"
      (.var out_ptr, .var rk_buf, .var pt_ptr, .imm (BitVec.ofNat 64 nMid), ())
      fun _ => .ret ()) m := by
  obtain ⟨k0, kFin, mid, hrks, hmidLen⟩ := expandKey_split_of_len ks nMid hlen
  refine wp_call4_void _
    (hRnds _ m _ _ ⟨k0, kFin, mid, b0, b1, b2, b3, oldOut, R,
      hmidLen ▸ hge1, hmidLen ▸ hle32, congrArg (BitVec.ofNat 64) hmidLen.symm, hold,
      hrks ▸ hm, fun m' hm' => hm'⟩)
    fun m' hm' => ?_
  rw [wp_ret]
  exact hQ m' (hrks ▸ hm')

/-- 7. `Func.wp` proof for `$aes128_encrypt_4blocks`. -/
public theorem aes128Encrypt4BlocksFn_wp (Γ : Env)
    (hRnds : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, aes128Encrypt4BlocksSpec args m Q X →
      Func.wp Γ aes128Encrypt4BlocksFn.body args m Q X := by
  rintro ⟨out_ptr, rk_buf, pt_ptr, ⟨⟩⟩ m Q X ⟨key, b0, b1, b2, b3, oldOut, R, hold, hm, hQ⟩
  exact aesEncrypt4Blocks_of_rounds Γ hRnds out_ptr rk_buf pt_ptr (expandKey128 key) 9
    b0 b1 b2 b3 oldOut R m Q X (by decide) (by decide) (by dsimp only [expandKey128]; rfl)
    hold hm hQ

/-- 8. `Func.wp` proof for `$aes256_encrypt_4blocks`. -/
public theorem aes256Encrypt4BlocksFn_wp (Γ : Env)
    (hRnds : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, aes256Encrypt4BlocksSpec args m Q X →
      Func.wp Γ aes256Encrypt4BlocksFn.body args m Q X := by
  rintro ⟨out_ptr, rk_buf, pt_ptr, ⟨⟩⟩ m Q X ⟨key, b0, b1, b2, b3, oldOut, R, hold, hm, hQ⟩
  exact aesEncrypt4Blocks_of_rounds Γ hRnds out_ptr rk_buf pt_ptr (expandKey256 key) 13
    b0 b1 b2 b3 oldOut R m Q X (by decide) (by decide) (by dsimp only [expandKey256]; rfl)
    hold hm hQ

private theorem gf128Steps_add (a b : Nat) (x v z : GhashBlock) :
    gf128Steps (a + b) x v z =
      let (x', v', z') := gf128Steps a x v z
      gf128Steps b x' v' z' := by
  induction a generalizing x v z with
  | zero => simp [gf128Steps]
  | succ a ih =>
    simp only [Nat.succ_add, gf128Steps]
    exact ih _ _ _

public theorem ghashBlocksToWords_get (xs : List GhashBlock) (idx : Nat) (hidx : idx < xs.length) :
    (ghashBlocksToWords xs)[2 * idx]'(by rw [ghashBlocksToWords_length]; omega) =
      xs[idx].toWords64LE.1 ∧
    (ghashBlocksToWords xs)[2 * idx + 1]'(by rw [ghashBlocksToWords_length]; omega) =
      xs[idx].toWords64LE.2 := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons g rest ih =>
    cases idx with
    | zero => simp [ghashBlocksToWords_cons]
    | succ k =>
      have hk : k < rest.length := by simp at hidx; omega
      have h1 := (ih k hk).1
      have h2 := (ih k hk).2
      have i1 : 2 * (k + 1) = (2 * k) + 2 := by omega
      have i2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      simp only [ghashBlocksToWords_cons, List.getElem_cons_succ]
      constructor
      · simpa [i1] using h1
      · simpa [i2] using h2

/-- 9. `Func.wp` proof for `$ghash_blocks`. -/
public theorem ghashBlocksFn_wp (Γ : Env) :
    ∀ args m Q X, ghashBlocksSpec args m Q X → Func.wp Γ ghashBlocksFn.body args m Q X := by
  rintro ⟨out16, h16, data_ptr, n_blocks, ⟨⟩⟩ m Q X ⟨h, xs, oldOut, R, hlenMax, rfl, hold, hm, hQ⟩
  rcases oldOut with _ | ⟨o0, _ | ⟨o1, _ | _⟩⟩ <;> simp at hold
  dsimp only [Func.wp, ghashBlocksFn]
  have hmH : (word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆
      (word8Array out16 [o0, o1] ⋆ word8Array data_ptr (ghashBlocksToWords xs) ⋆ R)) m := by
    fperm hm
  refine wp_load_w8 0 (by simp [Arg.val]) (by simp) hmH ?_
  rw [wp_let_add_eq]; dsimp only [Arg.val]
  refine wp_load_w8 1 rfl (by simp) hmH ?_
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
  rw [wp_let_bswap_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd, lift1, Ty.bswapOk]
  rw [wp_let_bswap_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd, lift1, Ty.bswapOk]
  have hhEq := GhashBlock.ofWords64LE_toWords64LE h
  have hhi : bswap64 h.toWords64LE.1 = h.hi := congrArg GhashBlock.hi hhEq
  have hlo : bswap64 h.toWords64LE.2 = h.lo := congrArg GhashBlock.lo hhEq
  rw [bswapBits64_eq_bswap64, bswapBits64_eq_bswap64, hhi, hlo]
  have hlt64 : xs.length < 2 ^ 64 := by unfold maxNativeArenaBytes at hlenMax; omega
  sym =>
    fsteps_nogrp
    · tactic =>
        have hnil : xs = [] := by
          apply List.eq_nil_of_length_eq_zero
          have := congrArg BitVec.toNat hc
          simpa [Nat.mod_eq_of_lt hlt64] using this
        subst hnil
        have hmOut : (word8Array out16 [o0, o1] ⋆
            (word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆
             word8Array data_ptr (ghashBlocksToWords []) ⋆ R)) m := by fperm hm
        refine wp_store_w8 0 (by simp [Arg.val]) (by simp) hmOut fun _ hm0 => ?_
        refine wp_store_w8 1 rfl (by simp) hm0 fun _ hm1 => ?_
        rw [wp_ret]; refine hQ _ ?_
        dsimp only [List.set, Arg.val] at hm1
        have hzW : GhashBlock.zero.toWords64LE = (0#64, 0#64) := by t_kernel_rfl
        have hgh0 : ghashBlocks h [] = GhashBlock.zero := rfl
        rw [hgh0, congrArg Prod.fst hzW, congrArg Prod.snd hzW]
        change (word8Array out16 [0#64, 0#64] ⋆ _) _ at hm1
        fperm hm1
    · tactic =>
        have hpos : 1 ≤ xs.length := by
          rcases Nat.eq_zero_or_pos xs.length with h0 | hp
          · exact absurd (by rw [h0]; rfl) hc
          · omega
        refine wp_loop_break_group
          (fun (fh, fl, ()) m' =>
            m' = m ∧ (⟨fh, fl⟩ : GhashBlock) = ghashBlocks h xs)
          (fun n (yh, yl, dp, rem, ()) m' =>
            m' = m ∧ 1 ≤ n ∧ n ≤ xs.length ∧
            rem = BitVec.ofNat 64 n ∧
            dp = data_ptr + BitVec.ofNat 64 (16 * (xs.length - n)) ∧
            ghashBlocksAcc h ⟨yh, yl⟩ (xs.drop (xs.length - n)) = ghashBlocks h xs)
          ?_ ?_ ?_
        · intro _ ⟨fh, fl, ⟨⟩⟩ m' ⟨hmEq, hfg⟩
          subst hmEq
          dsimp only [Blocks.get_here]
          have hmOut : (word8Array out16 [o0, o1] ⋆
              (word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆
               word8Array data_ptr (ghashBlocksToWords xs) ⋆ R)) m' := by fperm hm
          rw [wp_let_bswap_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd, lift1, Ty.bswapOk]
          rw [wp_let_bswap_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd, lift1, Ty.bswapOk]
          rw [bswapBits64_eq_bswap64, bswapBits64_eq_bswap64]
          refine wp_store_w8 0 (by simp [Arg.val]) (by simp) hmOut fun _ hm0 => ?_
          refine wp_store_w8 1 rfl (by simp) hm0 fun _ hm1 => ?_
          rw [wp_ret]; refine hQ _ ?_
          dsimp only [List.set, Arg.val] at hm1
          have hresW : (ghashBlocks h xs).toWords64LE = (bswap64 fh, bswap64 fl) := by
            rw [← hfg]; rfl
          rw [congrArg Prod.fst hresW, congrArg Prod.snd hresW]
          fperm hm1
        · intro B L n ⟨yh, yl, dp, rem, ⟨⟩⟩ m' hB hL ⟨hmEq, hn1, hnLe, hremEq, hdpEq, hacc⟩
          subst hmEq; subst hremEq; subst hdpEq
          dsimp only [Blocks.get_here]
          let done := xs.length - n
          have hdoneLt : done < xs.length := by omega
          have hmD : (word8Array data_ptr (ghashBlocksToWords xs) ⋆
              (word8Array out16 [o0, o1] ⋆
               word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆ R)) m' := by
            fperm hm
          have hget := ghashBlocksToWords_get xs done hdoneLt
          have ha0 : data_ptr + BitVec.ofNat 64 (16 * done) =
              data_ptr + BitVec.ofNat 64 (8 * (2 * done)) := by
            congr 1; rw [show 16 * done = 8 * (2 * done) by omega]
          have ha1 : data_ptr + BitVec.ofNat 64 (16 * done) + (8 : BitVec 64) =
              data_ptr + BitVec.ofNat 64 (8 * (2 * done + 1)) := by
            rw [BitVec.add_assoc]; congr 1
            rw [show 8 * (2 * done + 1) = 16 * done + 8 by omega, BitVec.ofNat_add]; rfl
          refine wp_load_w8 (2 * done) ha0 (by rw [ghashBlocksToWords_length]; omega) hmD ?_
          rw [wp_let_add_eq]; dsimp only [Arg.val]
          refine wp_load_w8 (2 * done + 1) ha1 (by rw [ghashBlocksToWords_length]; omega) hmD ?_
          rw [wp_let_bswap_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd, lift1, Ty.bswapOk]
          rw [wp_let_bswap_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd, lift1, Ty.bswapOk]
          sym =>
            fstep; fstep
            tactic =>
              rw [hget.1, hget.2, bswapBits64_eq_bswap64, bswapBits64_eq_bswap64]
              have hxEq := GhashBlock.ofWords64LE_toWords64LE xs[done]
              have hxhi : bswap64 xs[done].toWords64LE.1 = xs[done].hi :=
                congrArg GhashBlock.hi hxEq
              have hxlo : bswap64 xs[done].toWords64LE.2 = xs[done].lo :=
                congrArg GhashBlock.lo hxEq
              rw [hxhi, hxlo]
              let x0 : GhashBlock := (⟨yh, yl⟩ : GhashBlock).xor xs[done]
              refine wp_loop_break_group
                (fun (nh, nl, ()) m1 =>
                  m1 = m' ∧ (⟨nh, nl⟩ : GhashBlock) = gf128Mul x0 h)
                (fun k (xh, xl, vh, vl, zh, zl, icnt, ()) m1 =>
                  m1 = m' ∧ 1 ≤ k ∧ k ≤ 16 ∧
                  icnt = BitVec.ofNat 64 k ∧
                  gf128Steps (8 * k) ⟨xh, xl⟩ ⟨vh, vl⟩ ⟨zh, zl⟩ =
                    gf128Steps 128 x0 h GhashBlock.zero)
                ?_ ?_ ?_
              · intro _ ⟨nh, nl, ⟨⟩⟩ m1 ⟨hm1Eq, hmul⟩
                subst hm1Eq
                dsimp only [Blocks.get_here]
                have hsub : BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) := by
                  apply BitVec.eq_of_toNat_eq; simp; omega
                have hdp : data_ptr + BitVec.ofNat 64 (16 * done) + (16 : BitVec 64) =
                    data_ptr + BitVec.ofNat 64 (16 * (done + 1)) := by
                  rw [BitVec.add_assoc]; congr 1
                  have : 16 * (done + 1) = 16 * done + 16 := by omega
                  rw [this, BitVec.ofNat_add]; rfl
                have hdrop : xs.drop done = xs[done] :: xs.drop (done + 1) :=
                  List.drop_eq_getElem_cons hdoneLt
                rw [hdrop, ghashBlocksAcc] at hacc
                change ghashBlocksAcc h (gf128Mul x0 h) (xs.drop (done + 1)) =
                  ghashBlocks h xs at hacc
                rw [← hmul] at hacc
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      rw [hsub] at hc; rw [hsub, hdp]
                      rcases Nat.eq_or_lt_of_le hn1 with rfl | hgt1
                      · exact absurd rfl hc
                      have hd1 : done + 1 = xs.length - (n - 1) := by omega
                      rw [hd1] at hacc ⊢
                      exact hL (n - 1) _ m1 (by omega) ⟨rfl, by omega, by omega, rfl, rfl, hacc⟩
                  · tactic =>
                      rw [hsub] at hc
                      have hnEq1 : n = 1 := by
                        have := congrArg BitVec.toNat hc
                        simp [Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega)] at this
                        omega
                      have hdEnd : done + 1 = xs.length := by omega
                      rw [hdEnd, List.drop_length, ghashBlocksAcc] at hacc
                      exact ⟨rfl, hacc⟩
              · intro B2 L2 k ⟨xh, xl, vh, vl, zh, zl, icnt, ⟨⟩⟩ m1 hB2 hL2
                  ⟨hm1Eq, hk1, hk16, hicntEq, hsteps⟩
                subst hm1Eq; subst hicntEq
                dsimp only [Blocks.get_here]
                rw [gf128Step8K_eq ⟨xh, xl⟩ ⟨vh, vl⟩ ⟨zh, zl⟩]
                dsimp only
                have hsubk : BitVec.ofNat 64 k - (1 : BitVec 64) = BitVec.ofNat 64 (k - 1) := by
                  apply BitVec.eq_of_toNat_eq; simp; omega
                have hsplit8 : 8 * k = 8 + 8 * (k - 1) := by omega
                rw [hsplit8, gf128Steps_add] at hsteps
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      rw [hsubk] at hc; rw [hsubk]
                      rcases Nat.eq_or_lt_of_le hk1 with rfl | hkgt1
                      · exact absurd rfl hc
                      exact hL2 (k - 1) _ m1 (by omega) ⟨rfl, by omega, by omega, rfl, hsteps⟩
                  · tactic =>
                      rw [hsubk] at hc
                      have hkEq1 : k = 1 := by
                        have := congrArg BitVec.toNat hc
                        simp [Nat.mod_eq_of_lt (show k - 1 < 2 ^ 64 by omega)] at this
                        omega
                      subst hkEq1
                      rw [Nat.sub_self, Nat.mul_zero] at hsteps
                      exact ⟨rfl, congrArg (fun p => p.2.2) hsteps⟩
              · intro _ L2 _ hL2
                have hinit : gf128Steps (8 * 16) x0 h GhashBlock.zero =
                    gf128Steps 128 x0 h GhashBlock.zero :=
                  congrArg (gf128Steps · x0 h GhashBlock.zero) rfl
                exact hL2 16 _ m' ⟨rfl, by decide, by decide, rfl, hinit⟩
        · intro _ L _ hL
          dsimp only [wp, vals, Arg.val]
          exact hL xs.length _ m
            ⟨rfl, hpos, Nat.le_refl _, rfl,
             by apply BitVec.eq_of_toNat_eq; simp,
             by simp [ghashBlocks, GhashBlock.zero]⟩

private theorem bv64_ofNat_eq_const_iff {n c : Nat} (hn : n ≤ maxNativeArenaBytes)
    (hc : c < 2 ^ 64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 c ↔ n = c := by
  have hlt : n < 2 ^ 64 := by unfold maxNativeArenaBytes at hn; omega
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hc] using this
  · intro h; subst h; rfl

private theorem aesBs4Entry_aux {Γ : Env} {scr key_ptr pt_ptr : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {keyBs ptBs scrBs : List UInt8} {R : Mem 64 → Prop}
    {keyLen rkWords rkBytes : Nat} {keyWords : List (BitVec 64)} {rks : List AesBlock}
    {c0 c1 c2 c3 : AesBlock} {expFn encFn : Sym}
    (hklMax : keyBs.length ≤ maxNativeArenaBytes) (hplMax : ptBs.length ≤ maxNativeArenaBytes)
    (hscrLen : scrBs.length = 64 + rkBytes) (hrkBytes : rkBytes = 8 * rkWords)
    (hkl64 : keyLen < 2 ^ 64) (hrkFit : 64 + 8 * rkWords ≤ 2 ^ 64)
    (hrksLen : rks.length * 8 = rkWords)
    (hm : (Eq (keyBs.At key_ptr) ⋆ Eq (ptBs.At pt_ptr) ⋆ Eq (scrBs.At scr) ⋆ R) m)
    (hKeyAt : keyBs.length = keyLen → Eq (keyBs.At key_ptr) = word8Array key_ptr keyWords)
    (hExp : ∀ oldW m' R', oldW.length = rkWords →
      (word8Array (scr + 64#64) oldW ⋆ word8Array key_ptr keyWords ⋆ R') m' →
      Γ expFn [i64, i64] [] (scr + 64#64, key_ptr, ()) m'
        (fun _ m1 =>
          (word8Array (scr + 64#64) (encodeRks rks) ⋆ word8Array key_ptr keyWords ⋆ R') m1)
        (fun _ _ _ _ => False))
    (hEnc : ∀ outW m' R', outW.length = 8 →
      let b0 := AesBlock.ofBytes (ptBs.take 16)
      let b1 := AesBlock.ofBytes ((ptBs.drop 16).take 16)
      let b2 := AesBlock.ofBytes ((ptBs.drop 32).take 16)
      let b3 := AesBlock.ofBytes (ptBs.drop 48)
      (word8Array scr outW ⋆ word8Array (scr + 64#64) (encodeRks rks) ⋆
        word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R') m' →
      Γ encFn [i64, i64, i64] [] (scr, scr + 64#64, pt_ptr, ()) m'
        (fun _ m2 => (word8Array scr (blocks4Words c0 c1 c2 c3) ⋆
          word8Array (scr + 64#64) (encodeRks rks) ⋆
          word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R') m2)
        (fun _ _ _ _ => False))
    (hQ : ∀ (rc : BitVec 64) (outBs rkBs : List UInt8) (m' : Mem 64),
      outBs.length = 64 → rkBs.length = rkBytes → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔ keyBs.length = keyLen ∧ ptBs.length = 64) →
      (rc = 1#64 → outBs = c0.toBytes ++ c1.toBytes ++ c2.toBytes ++ c3.toBytes) →
      (Eq ((outBs ++ rkBs).At scr) ⋆ Eq (keyBs.At key_ptr) ⋆ Eq (ptBs.At pt_ptr) ⋆ R) m' →
      Q (rc, ()) m') :
    (BitVec.ofNat 64 keyBs.length = BitVec.ofNat 64 keyLen →
      (BitVec.ofNat 64 ptBs.length = 64#64 →
        wp Γ Q X (.call expFn (as := [i64, i64]) (bs := [])
          (.var (scr + 64#64), .var key_ptr, ()) fun () =>
          .call encFn (as := [i64, i64, i64]) (bs := [])
            (.var scr, .var (scr + 64#64), .var pt_ptr, ()) fun () =>
            .ret (.var 1#64, ())) m) ∧
      (BitVec.ofNat 64 ptBs.length ≠ 64#64 → Q (0#64, ()) m)) ∧
    (BitVec.ofNat 64 keyBs.length ≠ BitVec.ofNat 64 keyLen → Q (0#64, ()) m) := by
  have hscr64 : (scrBs.take 64).length = 64 := List.length_take_of_le (by omega)
  have hscrRk : (scrBs.drop 64).length = rkBytes := by rw [List.length_drop, hscrLen]; omega
  have hmReord : (Eq (((scrBs.take 64) ++ (scrBs.drop 64)).At scr) ⋆
      Eq (keyBs.At key_ptr) ⋆ Eq (ptBs.At pt_ptr) ⋆ R) m := by
    rw [List.take_append_drop]; fperm hm
  refine ⟨fun hokk => ?_, fun hbadk => ?_⟩
  · have hkl : keyBs.length = keyLen := (bv64_ofNat_eq_const_iff hklMax hkl64).mp hokk
    refine ⟨fun hokp => ?_, fun hbadp => ?_⟩
    · have hpl : ptBs.length = 64 := (bv64_ofNat_eq_const_iff hplMax (by decide)).mp hokp
      obtain ⟨outOldW, houtOldLen, houtOldM⟩ :=
        region_to_word8Array 8 (by decide)
          (hscr64 ▸ bytes_to_region (a := scr) (bs := scrBs.take 64) rfl)
      rw [word8Array_eq scr outOldW (by omega)] at houtOldM
      obtain ⟨rkOldW, hrkOldLen, hrkOldM⟩ :=
        region_to_word8Array rkWords (by omega)
          (by rw [← hrkBytes, ← hscrRk]
              exact bytes_to_region (a := scr + 64#64) (bs := scrBs.drop 64) rfl)
      rw [word8Array_eq (scr + 64#64) rkOldW (by omega)] at hrkOldM
      have hscrSplit : Eq (scrBs.At scr) =
          (word8Array scr outOldW ⋆ word8Array (scr + 64#64) rkOldW) := by
        conv => lhs; rw [← List.take_append_drop 64 scrBs]
        rw [eq_append_At scr (scrBs.take 64) (scrBs.drop 64) (by omega), hscr64,
            word8Array_eq scr outOldW (by omega),
            word8Array_eq (scr + 64#64) rkOldW (by omega), houtOldM, hrkOldM]
      let b0 := AesBlock.ofBytes (ptBs.take 16)
      let b1 := AesBlock.ofBytes ((ptBs.drop 16).take 16)
      let b2 := AesBlock.ofBytes ((ptBs.drop 32).take 16)
      let b3 := AesBlock.ofBytes (ptBs.drop 48)
      have hmW : (word8Array (scr + 64#64) rkOldW ⋆ word8Array key_ptr keyWords ⋆
          (word8Array scr outOldW ⋆ word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R)) m := by
        have hm1 := hm
        rw [hscrSplit, hKeyAt hkl, eq_At_to_word8Array_pt64 pt_ptr ptBs hpl] at hm1
        fperm hm1
      refine wp_call2_void _ (hExp rkOldW m _ hrkOldLen hmW) fun m1 hm1 => ?_
      have hm1' : (word8Array scr outOldW ⋆ word8Array (scr + 64#64) (encodeRks rks) ⋆
          word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ (word8Array key_ptr keyWords ⋆ R)) m1 := by
        fperm hm1
      refine wp_call3_void _ (hEnc outOldW m1 _ houtOldLen hm1') fun m2 hm2 => ?_
      rw [wp_ret]
      let outBs := c0.toBytes ++ c1.toBytes ++ c2.toBytes ++ c3.toBytes
      let rkBs := bytesN 8 (encodeRks rks)
      have houtLen : outBs.length = 64 := by simp [outBs, AesBlock.toBytes_length]
      have hrkLen : rkBs.length = rkBytes := by
        rw [bytesN_length, encodeRks_length]; omega
      refine hQ 1#64 outBs rkBs m2 houtLen hrkLen (Or.inr rfl)
        ⟨fun _ => ⟨hkl, hpl⟩, fun _ => rfl⟩ (fun _ => rfl) ?_
      rw [eq_append_At scr outBs rkBs (by omega), houtLen]
      dsimp only [outBs, rkBs] at hm2 ⊢
      rw [← bytesN8_blocks4Words c0 c1 c2 c3,
          ← word8Array_eq scr (blocks4Words c0 c1 c2 c3) (by simp [blocks4Words_length]),
          ← word8Array_eq (scr + 64#64) (encodeRks rks) (by rw [encodeRks_length]; omega),
          hKeyAt hkl, eq_At_to_word8Array_pt64 pt_ptr ptBs hpl]
      fperm hm2
    · have hplNe : ptBs.length ≠ 64 := fun h =>
        hbadp ((bv64_ofNat_eq_const_iff hplMax (by decide)).mpr h)
      exact hQ 0#64 (scrBs.take 64) (scrBs.drop 64) m hscr64 hscrRk (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, hp⟩ => absurd hp hplNe⟩
        (fun h => absurd h (by decide)) hmReord
  · have hklNe : keyBs.length ≠ keyLen := fun h =>
      hbadk ((bv64_ofNat_eq_const_iff hklMax hkl64).mpr h)
    exact hQ 0#64 (scrBs.take 64) (scrBs.drop 64) m hscr64 hscrRk (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨hk, _⟩ => absurd hk hklNe⟩
      (fun h => absurd h (by decide)) hmReord

/-- 10. `Func.wp` proof for `$aes128_bs4_entry`. -/
public theorem aes128Bs4EntryFn_wp (Γ : Env)
    (hExp : ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aes128Encrypt4BlocksSpec args m Q X →
      Γ "aes128_encrypt_4blocks" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, aes128Bs4EntrySpec args m Q X →
      Func.wp Γ aes128Bs4EntryFn.body args m Q X := by
  rintro ⟨scr, key_ptr, key_len, pt_ptr, pt_len, ⟨⟩⟩ m Q X
    ⟨keyBs, ptBs, scrBs, R, hklMax, hplMax, hscrLen, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, aes128Bs4EntryFn]
  let key := AesBlock.ofBytes keyBs
  let b0 := AesBlock.ofBytes (ptBs.take 16); let b1 := AesBlock.ofBytes ((ptBs.drop 16).take 16)
  let b2 := AesBlock.ofBytes ((ptBs.drop 32).take 16); let b3 := AesBlock.ofBytes (ptBs.drop 48)
  rcases hc4 : aes128Encrypt4 key b0 b1 b2 b3 with ⟨c0, c1, c2, c3⟩
  have haux := aesBs4Entry_aux (Γ := Γ) (scr := scr) (key_ptr := key_ptr) (pt_ptr := pt_ptr)
    (m := m) (Q := Q) (X := X) (keyLen := 16) (rkWords := 88) (rkBytes := 704)
    (keyWords := [key.toWords64LE.1, key.toWords64LE.2]) (rks := expandKey128 key)
    (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3)
    (expFn := "aes128_expand_key") (encFn := "aes128_encrypt_4blocks")
    hklMax hplMax hscrLen rfl (by decide) (by decide) (by simp [expandKey128]) hm
    (fun hkl => eq_At_to_word8Array_block16 key_ptr keyBs hkl)
    (fun oldW m' R' hl hmW => hExp _ m' _ _ ⟨key, oldW, R', hl, hmW, fun _ h => h⟩)
    (fun outW m' R' hl hm1' => by
      refine hEnc _ m' _ _ ⟨key, b0, b1, b2, b3, outW, R', hl, hm1', fun m2 hm2 => ?_⟩
      simpa only [hc4] using hm2)
    (fun rc outBs rkBs m' ho hr hrc hiff hout hm' =>
      hQ rc outBs rkBs m' ho hr hrc hiff (fun h1 => by
        have hpl := (hiff.mp h1).2
        have hb3 : (ptBs.drop 48).take 16 = ptBs.drop 48 := List.take_of_length_le (by simp [hpl])
        rw [hout h1]; dsimp only [aes128Encrypt4Bytes]; rw [hb3]
        change _ = (match aes128Encrypt4 key b0 b1 b2 b3 with
          | (d0, d1, d2, d3) => d0.toBytes ++ d1.toBytes ++ d2.toBytes ++ d3.toBytes)
        rw [hc4]) hm')
  sym =>
    fsteps
    · tactic => exact (haux.1 (by assumption)).1 (by assumption)
    · tactic => exact (haux.1 (by assumption)).2 (by assumption)
    · tactic => exact haux.2 (by assumption)

/-- 11. `Func.wp` proof for `$aes256_bs4_entry`. -/
public theorem aes256Bs4EntryFn_wp (Γ : Env)
    (hExp : ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aes256Encrypt4BlocksSpec args m Q X →
      Γ "aes256_encrypt_4blocks" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, aes256Bs4EntrySpec args m Q X →
      Func.wp Γ aes256Bs4EntryFn.body args m Q X := by
  rintro ⟨scr, key_ptr, key_len, pt_ptr, pt_len, ⟨⟩⟩ m Q X
    ⟨keyBs, ptBs, scrBs, R, hklMax, hplMax, hscrLen, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, aes256Bs4EntryFn]
  let key : Aes256Key := ⟨AesBlock.ofBytes (keyBs.take 16), AesBlock.ofBytes (keyBs.drop 16)⟩
  let b0 := AesBlock.ofBytes (ptBs.take 16); let b1 := AesBlock.ofBytes ((ptBs.drop 16).take 16)
  let b2 := AesBlock.ofBytes ((ptBs.drop 32).take 16); let b3 := AesBlock.ofBytes (ptBs.drop 48)
  rcases hc4 : aes256Encrypt4 key b0 b1 b2 b3 with ⟨c0, c1, c2, c3⟩
  have haux := aesBs4Entry_aux (Γ := Γ) (scr := scr) (key_ptr := key_ptr) (pt_ptr := pt_ptr)
    (m := m) (Q := Q) (X := X) (keyLen := 32) (rkWords := 120) (rkBytes := 960)
    (keyWords := [key.lo.toWords64LE.1, key.lo.toWords64LE.2,
                  key.hi.toWords64LE.1, key.hi.toWords64LE.2]) (rks := expandKey256 key)
    (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3)
    (expFn := "aes256_expand_key") (encFn := "aes256_encrypt_4blocks")
    hklMax hplMax hscrLen rfl (by decide) (by decide) (by simp [expandKey256]) hm
    (fun hkl => eq_At_to_word8Array_key32 key_ptr keyBs hkl)
    (fun oldW m' R' hl hmW => hExp _ m' _ _ ⟨key, oldW, R', hl, hmW, fun _ h => h⟩)
    (fun outW m' R' hl hm1' => by
      refine hEnc _ m' _ _ ⟨key, b0, b1, b2, b3, outW, R', hl, hm1', fun m2 hm2 => ?_⟩
      simpa only [hc4] using hm2)
    (fun rc outBs rkBs m' ho hr hrc hiff hout hm' =>
      hQ rc outBs rkBs m' ho hr hrc hiff (fun h1 => by
        have hpl := (hiff.mp h1).2
        have hb3 : (ptBs.drop 48).take 16 = ptBs.drop 48 := List.take_of_length_le (by simp [hpl])
        rw [hout h1]; dsimp only [aes256Encrypt4Bytes]; rw [hb3]
        change _ = (match aes256Encrypt4 key b0 b1 b2 b3 with
          | (d0, d1, d2, d3) => d0.toBytes ++ d1.toBytes ++ d2.toBytes ++ d3.toBytes)
        rw [hc4]) hm')
  sym =>
    fsteps
    · tactic => exact (haux.1 (by assumption)).1 (by assumption)
    · tactic => exact (haux.1 (by assumption)).2 (by assumption)
    · tactic => exact haux.2 (by assumption)

private theorem bv64_and15_eq_zero_iff {n : Nat} (hn : n ≤ maxNativeArenaBytes) :
    BitVec.ofNat 64 n &&& 15#64 = 0#64 ↔ n % 16 = 0 := by
  have hlt : n < 2 ^ 64 := by unfold maxNativeArenaBytes at hn; omega
  have hand : (BitVec.ofNat 64 n &&& 15#64).toNat = n % 16 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    change n &&& (2 ^ 4 - 1) = n % 2 ^ 4
    exact Nat.and_two_pow_sub_one_eq_mod n 4
  constructor
  · intro h; rw [← hand, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [hand, h]; rfl

/-- 12. `Func.wp` proof for `$ghash_entry`. -/
public theorem ghashEntryFn_wp (Γ : Env)
    (hGh : ∀ args m Q X, ghashBlocksSpec args m Q X →
      Γ "ghash_blocks" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, ghashEntrySpec args m Q X →
      Func.wp Γ ghashEntryFn.body args m Q X := by
  rintro ⟨out16, h_ptr, h_len, data_ptr, data_len, ⟨⟩⟩ m Q X
    ⟨hBs, dataBs, scrBs, R, hhlMax, hdlMax, hscrLen, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, ghashEntryFn]
  have hmReord : (Eq (scrBs.At out16) ⋆ Eq (hBs.At h_ptr) ⋆ Eq (dataBs.At data_ptr) ⋆ R) m := by
    fperm hm
  sym =>
    fsteps
    · tactic =>
        have hhl : hBs.length = 16 :=
          (bv64_ofNat_eq_const_iff hhlMax (by decide)).mp (by assumption)
        have hmod : dataBs.length % 16 = 0 := (bv64_and15_eq_zero_iff hdlMax).mp (by assumption)
        let nblk := dataBs.length / 16
        have hdLen : dataBs.length = 16 * nblk := by omega
        have hshr : BitVec.ofNat 64 dataBs.length >>> 4 = BitVec.ofNat 64 nblk := by
          apply BitVec.eq_of_toNat_eq
          have hlt : dataBs.length < 2 ^ 64 := by unfold maxNativeArenaBytes at hdlMax; omega
          simp [nblk, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (show dataBs.length / 16 < 2 ^ 64 by omega),
            Nat.shiftRight_eq_div_pow]
        obtain ⟨outOldW, houtOldLen, houtOldM⟩ :=
          region_to_word8Array 2 (by decide)
            (hscrLen ▸ bytes_to_region (a := out16) (bs := scrBs) rfl)
        rw [word8Array_eq out16 outOldW (by omega)] at houtOldM
        let hG := GhashBlock.ofBytes hBs
        let xs := bytesToGhashBlocks nblk dataBs
        have hhAt : Eq (hBs.At h_ptr) = word8Array h_ptr [hG.toWords64LE.1, hG.toWords64LE.2] := by
          rw [word8Array_eq h_ptr _ (by simp), ← GhashBlock.toBytes_eq_bytesN8,
              GhashBlock.toBytes_ofBytes hBs hhl]
        have hdAt : Eq (dataBs.At data_ptr) = word8Array data_ptr (ghashBlocksToWords xs) := by
          rw [word8Array_eq data_ptr _
                (by rw [ghashBlocksToWords_length, bytesToGhashBlocks_length]
                    unfold maxNativeArenaBytes at hdlMax; omega),
              bytesN8_ghashBlocksToWords nblk dataBs hdLen]
        have hscrAt : Eq (scrBs.At out16) = word8Array out16 outOldW := by
          rw [word8Array_eq out16 outOldW (by omega), houtOldM]
        have hmW : (word8Array out16 outOldW ⋆
            word8Array h_ptr [hG.toWords64LE.1, hG.toWords64LE.2] ⋆
            word8Array data_ptr (ghashBlocksToWords xs) ⋆ R) m := by
          have hm1 := hm; rw [hscrAt, hhAt, hdAt] at hm1; fperm hm1
        have hxsMax : xs.length ≤ maxNativeArenaBytes := by
          rw [bytesToGhashBlocks_length]; omega
        refine wp_call4_void _
          (hGh _ m _ _ ⟨hG, xs, outOldW, R, hxsMax,
            by rw [hshr, bytesToGhashBlocks_length],
            houtOldLen, hmW, fun m1 hm1 => hm1⟩)
          fun m1 hm1 => ?_
        rw [wp_ret]
        let res := ghashBlocks hG xs
        refine hQ 1#64 res.toBytes m1 (GhashBlock.toBytes_length res) (Or.inr rfl)
          ⟨fun _ => ⟨hhl, hmod⟩, fun _ => rfl⟩ (fun _ => rfl) ?_
        rw [GhashBlock.toBytes_eq_bytesN8 res,
            ← word8Array_eq out16 [res.toWords64LE.1, res.toWords64LE.2] (by simp),
            hhAt, hdAt]
        exact hm1
    · tactic =>
        have hmodNe : dataBs.length % 16 ≠ 0 := fun h => by
          have h0 := (bv64_and15_eq_zero_iff hdlMax).mpr h
          contradiction
        exact hQ 0#64 scrBs m hscrLen (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, hd⟩ => absurd hd hmodNe⟩
          (fun h => absurd h (by decide)) hmReord
    · tactic =>
        have hhlNe : hBs.length ≠ 16 := fun h => by
          have h0 := (bv64_ofNat_eq_const_iff hhlMax (by decide)).mpr h
          contradiction
        exact hQ 0#64 scrBs m hscrLen (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨hh, _⟩ => absurd hh hhlNe⟩
          (fun h => absurd h (by decide)) hmReord

/-- **Full Module Verification (`aesBitslicedMod_ok`, `<= std3`)**:
all 12 functions in `aesBitslicedMod` are well-formed, acyclic, and satisfy `aesBitslicedEnv`. -/
public theorem aesBitslicedMod_ok : ModuleOk aesBitslicedEnv aesBitslicedMod :=
  Module.moduleOk_of_checkAcyclic aesBitslicedMod_acyclic
    (fun fn hmem => by
      dsimp only [aesBitslicedMod, aesBitslicedFns] at hmem
      rcases hmem with _ | ⟨_, hmem⟩; · exact aesSboxBsFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact aesSubWordCtFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact aesStoreRkBsFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact aes128ExpandKeyFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact aes256ExpandKeyFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact aesEncrypt4BlocksRoundsFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact aes128Encrypt4BlocksFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact aes256Encrypt4BlocksFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact ghashBlocksFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact aes128Bs4EntryFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact aes256Bs4EntryFn_wf
      rcases hmem with _ | ⟨_, hmem⟩; · exact ghashEntryFn_wf
      nomatch hmem)
    (fun fn hmem => by
      dsimp only [aesBitslicedMod, aesBitslicedFns] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem; · exact aesSboxBsFn_wp aesBitslicedEnv
      rcases List.mem_cons.mp hmem with rfl | hmem
      · intro args m Q X h
        change Post [i64] at Q; change Tup Val [i64] at args
        rcases args with ⟨w, ⟨⟩⟩
        dsimp only [Func.wp, aesSubWordCtFn]
        rw [wp_let_and_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
        rw [wp_let_copy_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
        rw [show (0x00000000ffffffff : BitVec 64) = 0x00000000ffffffff#64 from rfl,
          show (0 : BitVec 64) = 0#64 from rfl,
          interleaveInK_eq, ortho8K_eq, bpSboxK_eq, ortho8K_eq, interleaveOutK_eq]
        simp only [bsWords_eta]
        rw [wp_let_and_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [wp_ret]
        change Q (subWordCtWord w, ()) m; rwa [subWordCtWord_eq_subWord]
      rcases List.mem_cons.mp hmem with rfl | hmem; · exact aesStoreRkBsFn_wp aesBitslicedEnv
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact aes128ExpandKeyFn_wp aesBitslicedEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact aes256ExpandKeyFn_wp aesBitslicedEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact aesEncrypt4BlocksRoundsFn_wp aesBitslicedEnv
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact aes128Encrypt4BlocksFn_wp aesBitslicedEnv (fun _ _ _ _ h => h)
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact aes256Encrypt4BlocksFn_wp aesBitslicedEnv (fun _ _ _ _ h => h)
      rcases List.mem_cons.mp hmem with rfl | hmem; · exact ghashBlocksFn_wp aesBitslicedEnv
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact aes128Bs4EntryFn_wp aesBitslicedEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact aes256Bs4EntryFn_wp aesBitslicedEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ghashEntryFn_wp aesBitslicedEnv (fun _ _ _ _ h => h)
      nomatch hmem)

end LeanQbe.T.Examples.Crypto.AesBitsliced
