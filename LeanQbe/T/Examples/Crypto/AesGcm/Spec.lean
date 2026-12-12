/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesBitsliced.Spec
meta import LeanQbe.T.Examples.Crypto.AesBitsliced.Spec

/-!
# Pure NIST SP 800-38D AES-128-GCM & AES-256-GCM Specification (`AesGcm.Spec`)

Pure mathematical reference specification (`0` compiler/ISA imports, `0` lookup tables, `<= std3`)
built directly on `LeanQbe.T.Examples.Crypto.AesBitsliced.Spec`:

1. **Padding & Big-Endian Marshaling**:
   `pad16Bytes`, `u64ToBEBytes`, `u32ToBEBytes`, `gcmLenBlock`, `inc32Block`, `xorBytes`.
2. **NIST SP 800-38D GCTR & GHASH (`gctrWithRks`, `ghashPadded`, `gcmTagWithRks`)**:
   96-bit IV (`J_0 = IV || 0^31 || 1`, payload counter starting at `2`), 16-byte padded GHASH over
   `AAD || pad16(AAD) || CT || pad16(CT) || len64(AAD) || len64(CT)`.
3. **Top-Level AEAD Entry Points**:
   `aes128GcmSeal`, `aes128GcmOpen`, `aes256GcmSeal`, `aes256GcmOpen`, `aes128GcmSealBytes`,
   `aes256GcmSealBytes`.
4. **Algebraic Properties & Kernel-Checked NIST SP 800-38D KATs**:
   involutivity, length preservation, open-after-seal roundtrip, tamper rejection, GHASH/GCTR
   step bridges, and `by decide` KATs for AES-128-GCM (`TC1`–`TC4`) and AES-256-GCM (`TC13`–`TC16`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.AesGcm

open LeanQbe.T.Examples.Crypto.AesBitsliced

/-! ## 1. Length Limits, Padding, & Big-Endian Serialization -/

/-- NIST SP 800-38D §5.2.1.1 maximum AAD length in bytes (`2^61 - 1`, so `8 * aadLen < 2^64`). -/
def gcmMaxAadBytes : Nat := 2 ^ 61 - 1

/-- NIST SP 800-38D §5.2.1.1 maximum plaintext/ciphertext length in bytes (`2^36 - 32`,
preventing 32-bit counter wraparound from `2` back onto `0` or `J_0 = 1`). -/
def gcmMaxPtBytes : Nat := 2 ^ 36 - 32

/-- Pad `bs` with trailing `0` bytes to a multiple of `16` bytes (`pad16Bytes [] = []`). -/
def pad16Bytes (bs : List UInt8) : List UInt8 :=
  bs ++ List.replicate ((16 - bs.length % 16) % 16) 0

/-- Serialize `n` into `8` big-endian bytes (`n mod 2^64`). -/
def u64ToBEBytes (n : Nat) : List UInt8 :=
  [ UInt8.ofNat ((n >>> 56) % 256)
  , UInt8.ofNat ((n >>> 48) % 256)
  , UInt8.ofNat ((n >>> 40) % 256)
  , UInt8.ofNat ((n >>> 32) % 256)
  , UInt8.ofNat ((n >>> 24) % 256)
  , UInt8.ofNat ((n >>> 16) % 256)
  , UInt8.ofNat ((n >>> 8) % 256)
  , UInt8.ofNat (n % 256) ]

/-- Serialize `n` into `4` big-endian bytes (`n mod 2^32`). -/
def u32ToBEBytes (n : Nat) : List UInt8 :=
  [ UInt8.ofNat ((n >>> 24) % 256)
  , UInt8.ofNat ((n >>> 16) % 256)
  , UInt8.ofNat ((n >>> 8) % 256)
  , UInt8.ofNat (n % 256) ]

/-- 16-byte NIST SP 800-38D length block `len_64(aad) || len_64(ct)` in bits (big-endian). -/
def gcmLenBlock (aadLen ctLen : Nat) : List UInt8 :=
  u64ToBEBytes (8 * aadLen) ++ u64ToBEBytes (8 * ctLen)

/-- 16-byte counter block `iv12[0..12) || be32(ctr)` for 96-bit IV AES-GCM. -/
def inc32Block (iv12 : List UInt8) (ctr : BitVec 32) : AesBlock :=
  AesBlock.ofBytes (iv12.take 12 ++ u32ToBEBytes ctr.toNat)

/-- Elementwise XOR of two byte lists, truncated to the shorter list. -/
def xorBytes : List UInt8 → List UInt8 → List UInt8
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x ^^^ y) :: xorBytes xs ys

/-! ## 2. GCTR, Padded GHASH, & NIST SP 800-38D AES-GCM Seal / Open -/

/-- Structural fuel helper for `gctrWithRks` (`0` `WellFounded.fix` for fast kernel `decide`). -/
def gctrWithRksAux :
    Nat → List AesBlock → List UInt8 → BitVec 32 → List UInt8 → List UInt8
  | 0, _, _, _, _ => []
  | _ + 1, _, _, _, [] => []
  | fuel + 1, rks, iv12, ctr, b :: rest =>
    let msg := b :: rest
    let ks := (aesEncryptWithRks rks (inc32Block iv12 ctr)).toBytes
    xorBytes (msg.take 16) ks ++
      gctrWithRksAux fuel rks iv12 (ctr + 1#32) (msg.drop 16)

/-- NIST SP 800-38D §6.5 `GCTR` using pre-expanded round keys `rks`, 96-bit IV `iv12`, and
initial 32-bit counter `ctr` (incremented modulo `2^32` per 16-byte chunk). -/
def gctrWithRks (rks : List AesBlock) (iv12 : List UInt8) (ctr : BitVec 32)
    (msg : List UInt8) : List UInt8 :=
  gctrWithRksAux msg.length rks iv12 ctr msg

/-- Stream `pad16Bytes bs` through `GHASH_H` starting from accumulator `acc`. -/
def ghashPadded (h : GhashBlock) (acc : GhashBlock) (bs : List UInt8) : GhashBlock :=
  ghashBlocksAcc h acc (bytesToGhashBlocks ((pad16Bytes bs).length / 16) (pad16Bytes bs))

/-- NIST SP 800-38D §7.1 authentication tag computation from pre-expanded round keys `rks`. -/
def gcmTagWithRks (rks : List AesBlock) (iv12 aad ct : List UInt8) : List UInt8 :=
  let h := GhashBlock.ofBytes (aesEncryptWithRks rks AesBlock.zero).toBytes
  let j0 := inc32Block iv12 1#32
  let s0 := (aesEncryptWithRks rks j0).toBytes
  let y1 := ghashPadded h GhashBlock.zero aad
  let y2 := ghashPadded h y1 ct
  let y3 := gf128Mul (y2.xor (GhashBlock.ofBytes (gcmLenBlock aad.length ct.length))) h
  xorBytes y3.toBytes s0

/-- **AES-128-GCM authenticated encryption**: returns `(ciphertext, tag16)`. -/
def aes128GcmSeal (key16 iv12 aad pt : List UInt8) : List UInt8 × List UInt8 :=
  let rks := expandKey128 (AesBlock.ofBytes key16)
  let ct := gctrWithRks rks iv12 2#32 pt
  let tag := gcmTagWithRks rks iv12 aad ct
  (ct, tag)

/-- **AES-128-GCM authenticated decryption**: returns `some pt` iff `tag16` matches. -/
def aes128GcmOpen (key16 iv12 aad ct tag16 : List UInt8) : Option (List UInt8) :=
  let rks := expandKey128 (AesBlock.ofBytes key16)
  let expectedTag := gcmTagWithRks rks iv12 aad ct
  if tag16 == expectedTag then
    some (gctrWithRks rks iv12 2#32 ct)
  else
    none

/-- **AES-256-GCM authenticated encryption**: returns `(ciphertext, tag16)`. -/
def aes256GcmSeal (key32 iv12 aad pt : List UInt8) : List UInt8 × List UInt8 :=
  let k : Aes256Key := ⟨AesBlock.ofBytes (key32.take 16), AesBlock.ofBytes (key32.drop 16)⟩
  let rks := expandKey256 k
  let ct := gctrWithRks rks iv12 2#32 pt
  let tag := gcmTagWithRks rks iv12 aad ct
  (ct, tag)

/-- **AES-256-GCM authenticated decryption**: returns `some pt` iff `tag16` matches. -/
def aes256GcmOpen (key32 iv12 aad ct tag16 : List UInt8) : Option (List UInt8) :=
  let k : Aes256Key := ⟨AesBlock.ofBytes (key32.take 16), AesBlock.ofBytes (key32.drop 16)⟩
  let rks := expandKey256 k
  let expectedTag := gcmTagWithRks rks iv12 aad ct
  if tag16 == expectedTag then
    some (gctrWithRks rks iv12 2#32 ct)
  else
    none

/-- Concatenated `ciphertext ++ tag16` output of `aes128GcmSeal`. -/
def aes128GcmSealBytes (key16 iv12 aad pt : List UInt8) : List UInt8 :=
  let (ct, tag) := aes128GcmSeal key16 iv12 aad pt
  ct ++ tag

/-- Concatenated `ciphertext ++ tag16` output of `aes256GcmSeal`. -/
def aes256GcmSealBytes (key32 iv12 aad pt : List UInt8) : List UInt8 :=
  let (ct, tag) := aes256GcmSeal key32 iv12 aad pt
  ct ++ tag

/-! ## 3. Algebraic Lemmas & GHASH / GCTR Bridges (`<= std3`) -/

theorem u64ToBEBytes_length (n : Nat) : (u64ToBEBytes n).length = 8 := rfl
theorem u32ToBEBytes_length (n : Nat) : (u32ToBEBytes n).length = 4 := rfl
theorem gcmLenBlock_length (aadLen ctLen : Nat) : (gcmLenBlock aadLen ctLen).length = 16 := rfl
theorem aesBlock_toBytes_length (s : AesBlock) : s.toBytes.length = 16 := rfl
theorem ghashBlock_toBytes_length (g : GhashBlock) : g.toBytes.length = 16 := rfl

theorem pad16Bytes_nil : pad16Bytes [] = [] := rfl

theorem pad16Bytes_length_mod16 (bs : List UInt8) :
    (pad16Bytes bs).length % 16 = 0 := by
  simp only [pad16Bytes, List.length_append, List.length_replicate]
  omega

theorem pad16Bytes_of_mod16 {bs : List UInt8} (h : bs.length % 16 = 0) :
    pad16Bytes bs = bs := by
  simp [pad16Bytes, h]

theorem pad16Bytes_split16 {bs : List UInt8} (h16 : 16 ≤ bs.length) :
    pad16Bytes bs = bs.take 16 ++ pad16Bytes (bs.drop 16) := by
  have hmod : (bs.drop 16).length % 16 = bs.length % 16 := by
    rw [List.length_drop]; omega
  simp only [pad16Bytes, hmod]
  rw [← List.append_assoc, List.take_append_drop]

theorem pad16Bytes_lt16 {bs : List UInt8} (hpos : 0 < bs.length) (hlt : bs.length < 16) :
    pad16Bytes bs = bs ++ List.replicate (16 - bs.length) 0 := by
  have hmod : bs.length % 16 = bs.length := Nat.mod_eq_of_lt hlt
  have hpad : (16 - bs.length) % 16 = 16 - bs.length := Nat.mod_eq_of_lt (by omega)
  simp [pad16Bytes, hmod, hpad]

theorem xorBytes_length_left :
    ∀ (xs ys : List UInt8), xs.length ≤ ys.length → (xorBytes xs ys).length = xs.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | _ :: xs, _ :: ys, h => by
    simp only [xorBytes, List.length_cons] at h ⊢
    rw [xorBytes_length_left xs ys (by omega)]

theorem xorBytes_involutive :
    ∀ (xs ks : List UInt8), xs.length ≤ ks.length → xorBytes (xorBytes xs ks) ks = xs
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, k :: ks, h => by
    simp only [List.length_cons] at h
    simp only [xorBytes, xorBytes_involutive xs ks (by omega), List.cons.injEq, and_true]
    apply UInt8.eq_of_toBitVec_eq
    change (x.toBitVec ^^^ k.toBitVec) ^^^ k.toBitVec = x.toBitVec
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem xorBytes_append_left :
    ∀ {a b x y : List UInt8}, a.length = x.length →
      xorBytes (a ++ b) (x ++ y) = xorBytes a x ++ xorBytes b y
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | a :: as, b, x :: xs, y, h => by
    simp only [List.length_cons] at h
    rw [List.cons_append, List.cons_append, xorBytes, xorBytes, List.cons_append,
      xorBytes_append_left (by omega)]

private theorem gctrWithRksAux_stable (rks : List AesBlock) (iv12 : List UInt8) :
    ∀ (f₁ f₂ : Nat) (msg : List UInt8) (ctr : BitVec 32),
      msg.length ≤ f₁ → msg.length ≤ f₂ →
      gctrWithRksAux f₁ rks iv12 ctr msg = gctrWithRksAux f₂ rks iv12 ctr msg
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, msg, _, h1, _ => by
    cases msg with
    | nil => rfl
    | cons _ _ => simp at h1
  | _ + 1, 0, msg, _, _, h2 => by
    cases msg with
    | nil => rfl
    | cons _ _ => simp at h2
  | _ + 1, _ + 1, [], _, _, _ => rfl
  | f₁ + 1, f₂ + 1, b :: rest, ctr, h1, h2 => by
    simp only [gctrWithRksAux]
    congr 1
    apply gctrWithRksAux_stable
    · simp only [List.length_drop, List.length_cons] at h1 ⊢; omega
    · simp only [List.length_drop, List.length_cons] at h2 ⊢; omega

theorem gctrWithRks_nil (rks : List AesBlock) (iv12 : List UInt8) (ctr : BitVec 32) :
    gctrWithRks rks iv12 ctr [] = [] := rfl

theorem gctrWithRks_step1 (rks : List AesBlock) (iv12 msg : List UInt8) (ctr : BitVec 32)
    (hne : msg ≠ []) :
    gctrWithRks rks iv12 ctr msg =
      xorBytes (msg.take 16) (aesEncryptWithRks rks (inc32Block iv12 ctr)).toBytes ++
        gctrWithRks rks iv12 (ctr + 1#32) (msg.drop 16) := by
  cases msg with
  | nil => exact absurd rfl hne
  | cons b rest =>
    simp only [gctrWithRks, List.length_cons, gctrWithRksAux]
    congr 1
    apply gctrWithRksAux_stable
    · simp only [List.length_drop, List.length_cons]; omega
    · exact Nat.le_refl _

theorem gctrWithRks_length (rks : List AesBlock) (iv12 : List UInt8) :
    ∀ (msg : List UInt8) (ctr : BitVec 32),
      (gctrWithRks rks iv12 ctr msg).length = msg.length
  | [], _ => rfl
  | b :: rest, ctr => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have hle : ((b :: rest).take 16).length ≤
        (aesEncryptWithRks rks (inc32Block iv12 ctr)).toBytes.length := by
      rw [aesBlock_toBytes_length]
      exact List.length_take_le 16 (b :: rest)
    have hlt : ((b :: rest).drop 16).length < (b :: rest).length := by
      simp only [List.length_drop, List.length_cons]; omega
    rw [gctrWithRks_step1 rks iv12 (b :: rest) ctr hne,
      List.length_append, xorBytes_length_left _ _ hle,
      gctrWithRks_length rks iv12 ((b :: rest).drop 16) (ctr + 1#32),
      List.length_take, List.length_drop]
    omega
termination_by msg => msg.length

theorem gctrWithRks_involutive (rks : List AesBlock) (iv12 : List UInt8) :
    ∀ (msg : List UInt8) (ctr : BitVec 32),
      gctrWithRks rks iv12 ctr (gctrWithRks rks iv12 ctr msg) = msg
  | [], _ => rfl
  | b :: rest, ctr => by
    let msg := b :: rest
    let ks := (aesEncryptWithRks rks (inc32Block iv12 ctr)).toBytes
    let c0 := xorBytes (msg.take 16) ks
    let cRest := gctrWithRks rks iv12 (ctr + 1#32) (msg.drop 16)
    have hne : msg ≠ [] := List.cons_ne_nil b rest
    have hksLen : ks.length = 16 := aesBlock_toBytes_length _
    have htakeLe : (msg.take 16).length ≤ ks.length := by
      rw [hksLen]; exact List.length_take_le 16 msg
    have hc0Len : c0.length = (msg.take 16).length := xorBytes_length_left _ _ htakeLe
    have hneOut : c0 ++ cRest ≠ [] := by
      intro hnil
      have h0 : (c0 ++ cRest).length = 0 := by rw [hnil]; rfl
      rw [List.length_append, hc0Len] at h0
      simp [msg] at h0
    have hlt : (msg.drop 16).length < msg.length := by
      simp only [msg, List.length_drop, List.length_cons]; omega
    rw [show b :: rest = msg from rfl, gctrWithRks_step1 rks iv12 msg ctr hne]
    change gctrWithRks rks iv12 ctr (c0 ++ cRest) = msg
    rw [gctrWithRks_step1 rks iv12 (c0 ++ cRest) ctr hneOut]
    by_cases h16 : 16 ≤ msg.length
    · have hc0Eq16 : c0.length = 16 := by
        rw [hc0Len, List.length_take_of_le h16]
      have htakeOut : (c0 ++ cRest).take 16 = c0 := by
        rw [← hc0Eq16, List.take_left]
      have hdropOut : (c0 ++ cRest).drop 16 = cRest := by
        rw [← hc0Eq16, List.drop_left]
      rw [htakeOut, hdropOut]
      change xorBytes c0 ks ++ gctrWithRks rks iv12 (ctr + 1#32) cRest = msg
      rw [xorBytes_involutive (msg.take 16) ks htakeLe,
        gctrWithRks_involutive rks iv12 (msg.drop 16) (ctr + 1#32),
        List.take_append_drop]
    · have hmsgLe : msg.length ≤ 16 := Nat.le_of_not_le h16
      have hdropNil : msg.drop 16 = [] := List.drop_eq_nil_of_le hmsgLe
      have hcRestNil : cRest = [] := by
        dsimp only [cRest]; rw [hdropNil, gctrWithRks_nil]
      have hc0Le16 : c0.length ≤ 16 := by rw [hc0Len]; exact List.length_take_le 16 msg
      rw [hcRestNil, List.append_nil, List.take_of_length_le hc0Le16,
        List.drop_eq_nil_of_le hc0Le16, gctrWithRks_nil, List.append_nil]
      change xorBytes c0 ks = msg
      rw [xorBytes_involutive (msg.take 16) ks htakeLe, List.take_of_length_le hmsgLe]
termination_by msg => msg.length

private theorem list_drop_drop {α : Type} :
    ∀ (m n : Nat) (l : List α), (l.drop m).drop n = l.drop (m + n)
  | 0, _, _ => by simp
  | _ + 1, _, [] => by simp
  | m + 1, n, _ :: xs => by
    simp only [List.drop_succ_cons, Nat.succ_add]
    exact list_drop_drop m n xs

private theorem list_take_add {α : Type} :
    ∀ (a b : Nat) (l : List α), l.take (a + b) = l.take a ++ (l.drop a).take b
  | 0, _, _ => by simp
  | _ + 1, _, [] => by simp
  | a + 1, b, x :: xs => by
    simp [Nat.succ_add, list_take_add a b xs]

theorem gctrWithRks_step4 (rks : List AesBlock) (iv12 msg : List UInt8) (ctr : BitVec 32)
    (h48 : 48 < msg.length) :
    let c0 := (aesEncryptWithRks rks (inc32Block iv12 ctr)).toBytes
    let c1 := (aesEncryptWithRks rks (inc32Block iv12 (ctr + 1#32))).toBytes
    let c2 := (aesEncryptWithRks rks (inc32Block iv12 (ctr + 2#32))).toBytes
    let c3 := (aesEncryptWithRks rks (inc32Block iv12 (ctr + 3#32))).toBytes
    gctrWithRks rks iv12 ctr msg =
      xorBytes (msg.take 64) (c0 ++ c1 ++ c2 ++ c3) ++
        gctrWithRks rks iv12 (ctr + 4#32) (msg.drop 64) := by
  have hne0 : msg ≠ [] := by intro h; rw [h] at h48; simp at h48
  have hne1 : msg.drop 16 ≠ [] := by
    intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
  have hne2 : msg.drop 32 ≠ [] := by
    intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
  have hne3 : msg.drop 48 ≠ [] := by
    intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
  have hd16 : (msg.drop 16).drop 16 = msg.drop 32 := list_drop_drop 16 16 msg
  have hd32 : (msg.drop 32).drop 16 = msg.drop 48 := list_drop_drop 32 16 msg
  have hd48 : (msg.drop 48).drop 16 = msg.drop 64 := list_drop_drop 48 16 msg
  have hc2 : ctr + 1#32 + 1#32 = ctr + 2#32 := by rw [BitVec.add_assoc]; rfl
  have hc3 : ctr + 2#32 + 1#32 = ctr + 3#32 := by rw [BitVec.add_assoc]; rfl
  have hc4 : ctr + 3#32 + 1#32 = ctr + 4#32 := by rw [BitVec.add_assoc]; rfl
  rw [gctrWithRks_step1 rks iv12 msg ctr hne0,
    gctrWithRks_step1 rks iv12 (msg.drop 16) (ctr + 1#32) hne1, hd16, hc2,
    gctrWithRks_step1 rks iv12 (msg.drop 32) (ctr + 2#32) hne2, hd32, hc3,
    gctrWithRks_step1 rks iv12 (msg.drop 48) (ctr + 3#32) hne3, hd48, hc4]
  have htk : msg.take 64 =
      msg.take 16 ++ (msg.drop 16).take 16 ++ (msg.drop 32).take 16 ++ (msg.drop 48).take 16 := by
    rw [show (64 : Nat) = 48 + 16 by rfl, list_take_add 48 16 msg,
      show (48 : Nat) = 32 + 16 by rfl, list_take_add 32 16 msg,
      show (32 : Nat) = 16 + 16 by rfl, list_take_add 16 16 msg]
  have hl0 : (msg.take 16).length = 16 := List.length_take_of_le (by omega)
  have hl1 : ((msg.drop 16).take 16).length = 16 := by
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hl2 : ((msg.drop 32).take 16).length = 16 := by
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hl01 : (msg.take 16 ++ (msg.drop 16).take 16).length = 32 := by
    rw [List.length_append, hl0, hl1]
  have hl012 : (msg.take 16 ++ (msg.drop 16).take 16 ++ (msg.drop 32).take 16).length = 48 := by
    rw [List.length_append, hl01, hl2]
  have hcLen0 : (aesEncryptWithRks rks (inc32Block iv12 ctr)).toBytes.length = 16 :=
    aesBlock_toBytes_length _
  have hcLen1 : (aesEncryptWithRks rks (inc32Block iv12 (ctr + 1#32))).toBytes.length = 16 :=
    aesBlock_toBytes_length _
  have hcLen2 : (aesEncryptWithRks rks (inc32Block iv12 (ctr + 2#32))).toBytes.length = 16 :=
    aesBlock_toBytes_length _
  dsimp only
  rw [htk,
    xorBytes_append_left (by rw [hl012, List.length_append, List.length_append, hcLen0, hcLen1,
      hcLen2]),
    xorBytes_append_left (by rw [hl01, List.length_append, hcLen0, hcLen1]),
    xorBytes_append_left (by rw [hl0, hcLen0])]
  simp only [List.append_assoc]

theorem gctrWithRks_step4_aes128 (key : AesBlock) (iv12 msg : List UInt8) (ctr : BitVec 32)
    (h48 : 48 < msg.length) :
    let b0 := inc32Block iv12 ctr
    let b1 := inc32Block iv12 (ctr + 1#32)
    let b2 := inc32Block iv12 (ctr + 2#32)
    let b3 := inc32Block iv12 (ctr + 3#32)
    let (c0, c1, c2, c3) := aes128Encrypt4 key b0 b1 b2 b3
    gctrWithRks (expandKey128 key) iv12 ctr msg =
      xorBytes (msg.take 64) (c0.toBytes ++ c1.toBytes ++ c2.toBytes ++ c3.toBytes) ++
        gctrWithRks (expandKey128 key) iv12 (ctr + 4#32) (msg.drop 64) :=
  gctrWithRks_step4 (expandKey128 key) iv12 msg ctr h48

theorem gctrWithRks_step4_aes256 (key : Aes256Key) (iv12 msg : List UInt8) (ctr : BitVec 32)
    (h48 : 48 < msg.length) :
    let b0 := inc32Block iv12 ctr
    let b1 := inc32Block iv12 (ctr + 1#32)
    let b2 := inc32Block iv12 (ctr + 2#32)
    let b3 := inc32Block iv12 (ctr + 3#32)
    let (c0, c1, c2, c3) := aes256Encrypt4 key b0 b1 b2 b3
    gctrWithRks (expandKey256 key) iv12 ctr msg =
      xorBytes (msg.take 64) (c0.toBytes ++ c1.toBytes ++ c2.toBytes ++ c3.toBytes) ++
        gctrWithRks (expandKey256 key) iv12 (ctr + 4#32) (msg.drop 64) :=
  gctrWithRks_step4 (expandKey256 key) iv12 msg ctr h48

theorem ghashBlocksAcc_nil (h acc : GhashBlock) : ghashBlocksAcc h acc [] = acc := rfl

theorem ghashBlocksAcc_cons (h acc x : GhashBlock) (xs : List GhashBlock) :
    ghashBlocksAcc h acc (x :: xs) = ghashBlocksAcc h (gf128Mul (acc.xor x) h) xs := rfl

theorem ghashBlocksAcc_append (h : GhashBlock) :
    ∀ (xs ys : List GhashBlock) (acc : GhashBlock),
      ghashBlocksAcc h acc (xs ++ ys) = ghashBlocksAcc h (ghashBlocksAcc h acc xs) ys
  | [], _, _ => rfl
  | _ :: xs, ys, _acc => ghashBlocksAcc_append h xs ys _

theorem ghashBlock_zero_xor (g : GhashBlock) : GhashBlock.zero.xor g = g := by
  rcases g with ⟨hi, lo⟩
  dsimp only [GhashBlock.zero, GhashBlock.xor]
  rw [BitVec.zero_xor, BitVec.zero_xor]

theorem ghashBlocks_singleton_xor (h acc blk : GhashBlock) :
    ghashBlocks h [acc.xor blk] = gf128Mul (acc.xor blk) h := by
  dsimp only [ghashBlocks, ghashBlocksAcc]
  rw [ghashBlock_zero_xor]

theorem ghashPadded_nil (h acc : GhashBlock) : ghashPadded h acc [] = acc := rfl

private theorem bytesToGhashBlocks_succ (n : Nat) (bs : List UInt8) :
    bytesToGhashBlocks (n + 1) bs =
      GhashBlock.ofBytes (bs.take 16) :: bytesToGhashBlocks n (bs.drop 16) := rfl

private theorem bytesToGhashBlocks_one (bs : List UInt8) :
    bytesToGhashBlocks 1 bs = [GhashBlock.ofBytes (bs.take 16)] := rfl

theorem ghashPadded_step_full (h acc : GhashBlock) {bs : List UInt8} (h16 : 16 ≤ bs.length) :
    ghashPadded h acc bs =
      ghashPadded h (gf128Mul (acc.xor (GhashBlock.ofBytes (bs.take 16))) h) (bs.drop 16) := by
  let p' := pad16Bytes (bs.drop 16)
  have htk : (bs.take 16).length = 16 := List.length_take_of_le h16
  have htake : (bs.take 16 ++ p').take 16 = bs.take 16 := by
    have h := List.take_left (l₁ := bs.take 16) (l₂ := p')
    rwa [htk] at h
  have hdrop : (bs.take 16 ++ p').drop 16 = p' := by
    have h := List.drop_left (l₁ := bs.take 16) (l₂ := p')
    rwa [htk] at h
  have hlen : (bs.take 16 ++ p').length / 16 = p'.length / 16 + 1 := by
    rw [List.length_append, htk]; omega
  dsimp only [ghashPadded]
  rw [pad16Bytes_split16 h16]
  change ghashBlocksAcc h acc
    (bytesToGhashBlocks ((bs.take 16 ++ p').length / 16) (bs.take 16 ++ p')) = _
  rw [hlen, bytesToGhashBlocks_succ, htake, hdrop, ghashBlocksAcc_cons]

theorem ghashPadded_tail (h acc : GhashBlock) {bs : List UInt8}
    (hpos : 0 < bs.length) (hlt : bs.length < 16) :
    ghashPadded h acc bs =
      gf128Mul (acc.xor (GhashBlock.ofBytes (bs ++ List.replicate (16 - bs.length) 0))) h := by
  let p := bs ++ List.replicate (16 - bs.length) 0
  have hlen : p.length = 16 := by simp [p, List.length_replicate]; omega
  have hdiv : p.length / 16 = 1 := by rw [hlen]
  have htake : p.take 16 = p := List.take_of_length_le (by omega)
  dsimp only [ghashPadded]
  rw [pad16Bytes_lt16 hpos hlt]
  change ghashBlocksAcc h acc (bytesToGhashBlocks (p.length / 16) p) = _
  rw [hdiv, bytesToGhashBlocks_one, htake, ghashBlocksAcc_cons, ghashBlocksAcc_nil]

theorem gcmTagWithRks_length (rks : List AesBlock) (iv12 aad ct : List UInt8) :
    (gcmTagWithRks rks iv12 aad ct).length = 16 := by
  dsimp only [gcmTagWithRks]
  exact xorBytes_length_left _ _
    (by rw [ghashBlock_toBytes_length, aesBlock_toBytes_length]; exact Nat.le_refl 16)

theorem aes128GcmSeal_lengths (key16 iv12 aad pt : List UInt8) :
    (aes128GcmSeal key16 iv12 aad pt).1.length = pt.length ∧
    (aes128GcmSeal key16 iv12 aad pt).2.length = 16 :=
  ⟨gctrWithRks_length _ _ _ _, gcmTagWithRks_length _ _ _ _⟩

theorem aes256GcmSeal_lengths (key32 iv12 aad pt : List UInt8) :
    (aes256GcmSeal key32 iv12 aad pt).1.length = pt.length ∧
    (aes256GcmSeal key32 iv12 aad pt).2.length = 16 :=
  ⟨gctrWithRks_length _ _ _ _, gcmTagWithRks_length _ _ _ _⟩

theorem aes128Gcm_open_seal_roundtrip (key16 iv12 aad pt : List UInt8) :
    let res := aes128GcmSeal key16 iv12 aad pt
    aes128GcmOpen key16 iv12 aad res.1 res.2 = some pt := by
  dsimp only [aes128GcmSeal, aes128GcmOpen]
  simp only [beq_self_eq_true, ↓reduceIte, gctrWithRks_involutive]

theorem aes256Gcm_open_seal_roundtrip (key32 iv12 aad pt : List UInt8) :
    let res := aes256GcmSeal key32 iv12 aad pt
    aes256GcmOpen key32 iv12 aad res.1 res.2 = some pt := by
  dsimp only [aes256GcmSeal, aes256GcmOpen]
  simp only [beq_self_eq_true, ↓reduceIte, gctrWithRks_involutive]

theorem aes128Gcm_open_tamper_reject (key16 iv12 aad ct tag16 : List UInt8)
    (hne : tag16 ≠ gcmTagWithRks (expandKey128 (AesBlock.ofBytes key16)) iv12 aad ct) :
    aes128GcmOpen key16 iv12 aad ct tag16 = none := by
  dsimp only [aes128GcmOpen]
  have hfalse :
      (tag16 == gcmTagWithRks (expandKey128 (AesBlock.ofBytes key16)) iv12 aad ct) = false := by
    cases h : tag16 == gcmTagWithRks (expandKey128 (AesBlock.ofBytes key16)) iv12 aad ct with
    | false => rfl
    | true => exact False.elim (hne (eq_of_beq h))
  rw [hfalse]
  rfl

theorem aes256Gcm_open_tamper_reject (key32 iv12 aad ct tag16 : List UInt8)
    (hne : tag16 ≠ gcmTagWithRks (expandKey256
      ⟨AesBlock.ofBytes (key32.take 16), AesBlock.ofBytes (key32.drop 16)⟩) iv12 aad ct) :
    aes256GcmOpen key32 iv12 aad ct tag16 = none := by
  dsimp only [aes256GcmOpen]
  have hfalse :
      (tag16 == gcmTagWithRks (expandKey256
        ⟨AesBlock.ofBytes (key32.take 16), AesBlock.ofBytes (key32.drop 16)⟩) iv12 aad ct) =
        false := by
    cases h : tag16 == gcmTagWithRks (expandKey256
        ⟨AesBlock.ofBytes (key32.take 16), AesBlock.ofBytes (key32.drop 16)⟩) iv12 aad ct with
    | false => rfl
    | true => exact False.elim (hne (eq_of_beq h))
  rw [hfalse]
  rfl

/-! ## 4. Official NIST SP 800-38D KATs (`#guard`, Seal + Open + Tamper Rejection) -/

/-- Flip bit `0` of byte `0` of a 16-byte tag for deterministic tamper-rejection KATs. -/
def tamperTag0 : List UInt8 → List UInt8
  | [] => [1]
  | b :: rest => (b ^^^ 1) :: rest

/-- NIST SP 800-38D AES-128-GCM Test Case 1 (`|PT| = 0, |AAD| = 0`). -/
def nistGcmTc1Key : List UInt8 := List.replicate 16 0x00
def nistGcmTc1Iv  : List UInt8 := List.replicate 12 0x00
def nistGcmTc1Tag : List UInt8 :=
  [ 0x58, 0xe2, 0xfc, 0xce, 0xfa, 0x7e, 0x30, 0x61
  , 0x36, 0x7f, 0x1d, 0x57, 0xa4, 0xe7, 0x45, 0x5a ]

/-- NIST SP 800-38D AES-128-GCM Test Case 2 (`|PT| = 16, |AAD| = 0`). -/
def nistGcmTc2Pt : List UInt8 := List.replicate 16 0x00
def nistGcmTc2Ct : List UInt8 :=
  [ 0x03, 0x88, 0xda, 0xce, 0x60, 0xb6, 0xa3, 0x92
  , 0xf3, 0x28, 0xc2, 0xb9, 0x71, 0xb2, 0xfe, 0x78 ]
def nistGcmTc2Tag : List UInt8 :=
  [ 0xab, 0x6e, 0x47, 0xd4, 0x2c, 0xec, 0x13, 0xbd
  , 0xf5, 0x3a, 0x67, 0xb2, 0x12, 0x57, 0xbd, 0xdf ]

/-- Shared non-zero key, IV, AAD, and plaintexts for NIST SP 800-38D TC3/TC4/TC15/TC16. -/
def nistGcmTc3Key128 : List UInt8 :=
  [ 0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c
  , 0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30, 0x83, 0x08 ]
def nistGcmTc3Iv : List UInt8 :=
  [ 0xca, 0xfe, 0xba, 0xbe, 0xfa, 0xce, 0xdb, 0xad, 0xde, 0xca, 0xf8, 0x88 ]
def nistGcmTc3Pt : List UInt8 :=
  [ 0xd9, 0x31, 0x32, 0x25, 0xf8, 0x84, 0x06, 0xe5
  , 0xa5, 0x59, 0x09, 0xc5, 0xaf, 0xf5, 0x26, 0x9a
  , 0x86, 0xa7, 0xa9, 0x53, 0x15, 0x34, 0xf7, 0xda
  , 0x2e, 0x4c, 0x30, 0x3d, 0x8a, 0x31, 0x8a, 0x72
  , 0x1c, 0x3c, 0x0c, 0x95, 0x95, 0x68, 0x09, 0x53
  , 0x2f, 0xcf, 0x0e, 0x24, 0x49, 0xa6, 0xb5, 0x25
  , 0xb1, 0x6a, 0xed, 0xf5, 0xaa, 0x0d, 0xe6, 0x57
  , 0xba, 0x63, 0x7b, 0x39, 0x1a, 0xaf, 0xd2, 0x55 ]
def nistGcmTc3Ct128 : List UInt8 :=
  [ 0x42, 0x83, 0x1e, 0xc2, 0x21, 0x77, 0x74, 0x24
  , 0x4b, 0x72, 0x21, 0xb7, 0x84, 0xd0, 0xd4, 0x9c
  , 0xe3, 0xaa, 0x21, 0x2f, 0x2c, 0x02, 0xa4, 0xe0
  , 0x35, 0xc1, 0x7e, 0x23, 0x29, 0xac, 0xa1, 0x2e
  , 0x21, 0xd5, 0x14, 0xb2, 0x54, 0x66, 0x93, 0x1c
  , 0x7d, 0x8f, 0x6a, 0x5a, 0xac, 0x84, 0xaa, 0x05
  , 0x1b, 0xa3, 0x0b, 0x39, 0x6a, 0x0a, 0xac, 0x97
  , 0x3d, 0x58, 0xe0, 0x91, 0x47, 0x3f, 0x59, 0x85 ]
def nistGcmTc3Tag128 : List UInt8 :=
  [ 0x4d, 0x5c, 0x2a, 0xf3, 0x27, 0xcd, 0x64, 0xa6
  , 0x2c, 0xf3, 0x5a, 0xbd, 0x2b, 0xa6, 0xfa, 0xb4 ]

def nistGcmTc4Aad : List UInt8 :=
  [ 0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef
  , 0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef
  , 0xab, 0xad, 0xda, 0xd2 ]
def nistGcmTc4Pt : List UInt8 := nistGcmTc3Pt.take 60
def nistGcmTc4Ct128 : List UInt8 := nistGcmTc3Ct128.take 60
def nistGcmTc4Tag128 : List UInt8 :=
  [ 0x5b, 0xc9, 0x4f, 0xbc, 0x32, 0x21, 0xa5, 0xdb
  , 0x94, 0xfa, 0xe9, 0x5a, 0xe7, 0x12, 0x1a, 0x47 ]

/-- NIST SP 800-38D AES-256-GCM Test Case 13 (`|PT| = 0, |AAD| = 0`). -/
def nistGcmTc13Key : List UInt8 := List.replicate 32 0x00
def nistGcmTc13Tag : List UInt8 :=
  [ 0x53, 0x0f, 0x8a, 0xfb, 0xc7, 0x45, 0x36, 0xb9
  , 0xa9, 0x63, 0xb4, 0xf1, 0xc4, 0xcb, 0x73, 0x8b ]

/-- NIST SP 800-38D AES-256-GCM Test Case 14 (`|PT| = 16, |AAD| = 0`). -/
def nistGcmTc14Ct : List UInt8 :=
  [ 0xce, 0xa7, 0x40, 0x3d, 0x4d, 0x60, 0x6b, 0x6e
  , 0x07, 0x4e, 0xc5, 0xd3, 0xba, 0xf3, 0x9d, 0x18 ]
def nistGcmTc14Tag : List UInt8 :=
  [ 0xd0, 0xd1, 0xc8, 0xa7, 0x99, 0x99, 0x6b, 0xf0
  , 0x26, 0x5b, 0x98, 0xb5, 0xd4, 0x8a, 0xb9, 0x19 ]

/-- NIST SP 800-38D AES-256-GCM Test Case 15 (`|PT| = 64, |AAD| = 0`). -/
def nistGcmTc15Key : List UInt8 := nistGcmTc3Key128 ++ nistGcmTc3Key128
def nistGcmTc15Ct : List UInt8 :=
  [ 0x52, 0x2d, 0xc1, 0xf0, 0x99, 0x56, 0x7d, 0x07
  , 0xf4, 0x7f, 0x37, 0xa3, 0x2a, 0x84, 0x42, 0x7d
  , 0x64, 0x3a, 0x8c, 0xdc, 0xbf, 0xe5, 0xc0, 0xc9
  , 0x75, 0x98, 0xa2, 0xbd, 0x25, 0x55, 0xd1, 0xaa
  , 0x8c, 0xb0, 0x8e, 0x48, 0x59, 0x0d, 0xbb, 0x3d
  , 0xa7, 0xb0, 0x8b, 0x10, 0x56, 0x82, 0x88, 0x38
  , 0xc5, 0xf6, 0x1e, 0x63, 0x93, 0xba, 0x7a, 0x0a
  , 0xbc, 0xc9, 0xf6, 0x62, 0x89, 0x80, 0x15, 0xad ]
def nistGcmTc15Tag : List UInt8 :=
  [ 0xb0, 0x94, 0xda, 0xc5, 0xd9, 0x34, 0x71, 0xbd
  , 0xec, 0x1a, 0x50, 0x22, 0x70, 0xe3, 0xcc, 0x6c ]

/-- NIST SP 800-38D AES-256-GCM Test Case 16 (`|PT| = 60, |AAD| = 20`). -/
def nistGcmTc16Ct : List UInt8 := nistGcmTc15Ct.take 60
def nistGcmTc16Tag : List UInt8 :=
  [ 0x76, 0xfc, 0x6e, 0xce, 0x0f, 0x4e, 0x17, 0x68
  , 0xcd, 0xdf, 0x88, 0x53, 0xbb, 0x2d, 0x55, 0x1b ]

end LeanQbe.T.Examples.Crypto.AesGcm

end

section KatGuards
open LeanQbe.T.Examples.Crypto.AesGcm

#guard aes128GcmSeal nistGcmTc1Key nistGcmTc1Iv [] [] == ([], nistGcmTc1Tag)
#guard aes128GcmOpen nistGcmTc1Key nistGcmTc1Iv [] [] nistGcmTc1Tag == some []
#guard aes128GcmOpen nistGcmTc1Key nistGcmTc1Iv [] [] (tamperTag0 nistGcmTc1Tag) == none

#guard aes128GcmSeal nistGcmTc1Key nistGcmTc1Iv [] nistGcmTc2Pt == (nistGcmTc2Ct, nistGcmTc2Tag)
#guard aes128GcmOpen nistGcmTc1Key nistGcmTc1Iv [] nistGcmTc2Ct nistGcmTc2Tag == some nistGcmTc2Pt
#guard aes128GcmOpen nistGcmTc1Key nistGcmTc1Iv [] nistGcmTc2Ct (tamperTag0 nistGcmTc2Tag) == none

#guard aes128GcmSeal nistGcmTc3Key128 nistGcmTc3Iv [] nistGcmTc3Pt ==
  (nistGcmTc3Ct128, nistGcmTc3Tag128)
#guard aes128GcmOpen nistGcmTc3Key128 nistGcmTc3Iv [] nistGcmTc3Ct128 nistGcmTc3Tag128 ==
  some nistGcmTc3Pt
#guard aes128GcmOpen nistGcmTc3Key128 nistGcmTc3Iv [] nistGcmTc3Ct128
  (tamperTag0 nistGcmTc3Tag128) == none

#guard aes128GcmSeal nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt ==
  (nistGcmTc4Ct128, nistGcmTc4Tag128)
#guard aes128GcmOpen nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128 nistGcmTc4Tag128 ==
  some nistGcmTc4Pt
#guard aes128GcmOpen nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128
  (tamperTag0 nistGcmTc4Tag128) == none

#guard aes256GcmSeal nistGcmTc13Key nistGcmTc1Iv [] [] == ([], nistGcmTc13Tag)
#guard aes256GcmOpen nistGcmTc13Key nistGcmTc1Iv [] [] nistGcmTc13Tag == some []
#guard aes256GcmOpen nistGcmTc13Key nistGcmTc1Iv [] [] (tamperTag0 nistGcmTc13Tag) == none

#guard aes256GcmSeal nistGcmTc13Key nistGcmTc1Iv [] nistGcmTc2Pt == (nistGcmTc14Ct, nistGcmTc14Tag)
#guard aes256GcmOpen nistGcmTc13Key nistGcmTc1Iv [] nistGcmTc14Ct nistGcmTc14Tag ==
  some nistGcmTc2Pt
#guard aes256GcmOpen nistGcmTc13Key nistGcmTc1Iv [] nistGcmTc14Ct
  (tamperTag0 nistGcmTc14Tag) == none

#guard aes256GcmSeal nistGcmTc15Key nistGcmTc3Iv [] nistGcmTc3Pt == (nistGcmTc15Ct, nistGcmTc15Tag)
#guard aes256GcmOpen nistGcmTc15Key nistGcmTc3Iv [] nistGcmTc15Ct nistGcmTc15Tag ==
  some nistGcmTc3Pt
#guard aes256GcmOpen nistGcmTc15Key nistGcmTc3Iv [] nistGcmTc15Ct
  (tamperTag0 nistGcmTc15Tag) == none

#guard aes256GcmSeal nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt ==
  (nistGcmTc16Ct, nistGcmTc16Tag)
#guard aes256GcmOpen nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct nistGcmTc16Tag ==
  some nistGcmTc4Pt
#guard aes256GcmOpen nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct
  (tamperTag0 nistGcmTc16Tag) == none

end KatGuards
