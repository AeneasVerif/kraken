/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.Spec
meta import LeanQbe.T.Examples.Crypto.Sha512.Spec

/-!
# Extended Spec: BoringSSL HKDF-SHA512, HMAC Verify, & 208B `SHA512_CTX` (`Sha512.SpecExt`)

Pure, `Init`-only extension of `Sha512.Spec` (keeping `Sha512.Spec` untouched for `Bao1x` &
`Sha384` compatibility):
1. `hkdfMaxOkmBytes512` (`255 * 64 = 16320`), BoringSSL `(secret, salt)`-order
   `hkdfExtractSha512Bssl`, RFC 5869 §2.3 `hkdfExpandSha512` length/loop-state lemmas (permitting
   ANY `prk.length`, including `prk.length < 64`), and `hmacSha512Verify`.
2. Streaming SHA-512 chain lemmas (`sha512State`, `sha512Chain`, `sha512Tail`,
   `sha512Chain_append_aligned`, `sha512Chain_fill_partial`, `sha512Chain_append_short`,
   `sha512_eq_stream_final`).
3. Pure `Sha512CtxState` modeling BoringSSL's exact 208-byte `SHA512_CTX` with 96-bit byte counter
   `(bytesHigh : UInt32, bytesLow : UInt64)` and exact bit-length conversion
   `Nh = (high << 3) | (low >> 61)`, `Nl = low << 3`.
4. Kernel-checked (`#guard`) official RFC 5869 SHA-512 + short-PRK (`prk_len < 64`) KAT vectors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Length Lemmas, BoringSSL `(secret, salt)` HKDF-Extract, & HMAC Verify -/

/-- RFC 5869 §2.3 maximum HKDF-SHA512 output keying material length (`255 * 64 = 16320` bytes). -/
@[expose] public def hkdfMaxOkmBytes512 : Nat := 255 * 64

/-- FIPS 180-4 §5.3.4 SHA-384 initial hash value `H^{(0)}` (for `SHA384_Init` on `SHA512_CTX`). -/
@[expose] public def initState384Ctx : State512 where
  h0 := 0xcbbb9d5dc1059ed8#64
  h1 := 0x629a292a367cd507#64
  h2 := 0x9159015a3070dd17#64
  h3 := 0x152fecd8f70e5939#64
  h4 := 0x67332667ffc00b31#64
  h5 := 0x8eb44a8768581511#64
  h6 := 0xdb0c2e0d64f98fa7#64
  h7 := 0x47b5481dbefa4fa4#64

public theorem hmacNormalizeKey_length (key : List UInt8) :
    (hmacNormalizeKey key).length = 128 := by
  dsimp only [hmacNormalizeKey]; by_cases h : 128 < key.length
  · simp [h, sha512_length]
  · simp only [h, ↓reduceIte, List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le (Nat.le_of_not_lt h)

public theorem hmacSha512_length (key msg : List UInt8) :
    (hmacSha512 key msg).length = 64 :=
  sha512_length _

public theorem hkdfExtractSha512_length (salt ikm : List UInt8) :
    (hkdfExtractSha512 salt ikm).length = 64 := by
  rw [hkdfExtractSha512_eq_hmacSha512]
  exact hmacSha512_length _ _

/-- BoringSSL `HKDF_extract` parameter order: `secret` (IKM) BEFORE `salt`. -/
@[expose] public def hkdfExtractSha512Bssl (secret salt : List UInt8) : List UInt8 :=
  hmacSha512 salt secret

public theorem hkdfExtractSha512Bssl_eq_hkdfExtractSha512 (secret salt : List UInt8) :
    hkdfExtractSha512Bssl secret salt = hkdfExtractSha512 salt secret :=
  (hkdfExtractSha512_eq_hmacSha512 salt secret).symm

public theorem hkdfExtractSha512Bssl_length (secret salt : List UInt8) :
    (hkdfExtractSha512Bssl secret salt).length = 64 :=
  hmacSha512_length salt secret

/-- Boolean HMAC-SHA512 tag verification (`tag == hmacSha512 key msg`). -/
@[expose] public def hmacSha512Verify (tag key msg : List UInt8) : Bool :=
  tag == hmacSha512 key msg

public theorem hmacSha512Verify_eq_true (tag key msg : List UInt8) :
    hmacSha512Verify tag key msg = true ↔ tag = hmacSha512 key msg := by
  simp [hmacSha512Verify]

public theorem hmacSha512Verify_self (key msg : List UInt8) :
    hmacSha512Verify (hmacSha512 key msg) key msg = true := by
  simp [hmacSha512Verify]

/-! ## 2. RFC 5869 §2.3 HKDF-Expand-SHA512 Length & Forward Loop State -/

public theorem hkdfExpandBlocks_length (prk info : List UInt8) (rem ctr : Nat)
    (prevT : List UInt8) :
    (hkdfExpandBlocks prk info rem ctr prevT).length = 64 * rem := by
  induction rem generalizing ctr prevT with
  | zero => rfl
  | succ k ih =>
    simp only [hkdfExpandBlocks, List.length_append, hmacSha512_length, ih]
    rw [Nat.mul_succ, Nat.add_comm]

public theorem hkdfExpandSha512_length (prk info : List UInt8) (okmLen : Nat)
    (_h : okmLen ≤ hkdfMaxOkmBytes512) :
    (hkdfExpandSha512 prk info okmLen).length = okmLen := by
  dsimp only [hkdfExpandSha512]; apply List.length_take_of_le; rw [hkdfExpandBlocks_length]
  have hr : (okmLen + 63) % 64 ≤ 63 := Nat.le_of_lt_succ (Nat.mod_lt _ (of_decide_eq_true rfl))
  have hle := Nat.add_le_add_left hr (64 * ((okmLen + 63) / 64))
  rw [Nat.div_add_mod] at hle; exact Nat.le_of_add_le_add_right hle

public theorem hkdfExpandSha512_zero (prk info : List UInt8) :
    hkdfExpandSha512 prk info 0 = [] := rfl

/-- `idx`-th HKDF-Expand-SHA512 state `(writtenPrefix, prevT)` after `idx` loop iterations. -/
@[expose] public def hkdfExpandLoopState512 (prk info : List UInt8) (L : Nat) :
    Nat → List UInt8 × List UInt8
  | 0 => ([], [])
  | idx + 1 =>
    let (acc, prevT) := hkdfExpandLoopState512 prk info L idx
    let ti := hmacSha512 prk (prevT ++ info ++ [UInt8.ofNat (idx + 1)])
    let takeLen := min 64 (L - 64 * idx)
    (acc ++ ti.take takeLen, ti)

public theorem hkdfExpandLoopState512_snd_length (prk info : List UInt8) (L : Nat) :
    ∀ idx, (hkdfExpandLoopState512 prk info L idx).2.length = if idx = 0 then 0 else 64
  | 0 => rfl
  | _ + 1 => hmacSha512_length _ _

public theorem hkdfExpandLoopState512_fst_length (prk info : List UInt8) (L : Nat) :
    ∀ idx, idx ≤ (L + 63) / 64 →
      (hkdfExpandLoopState512 prk info L idx).1.length = min (64 * idx) L
  | 0, _ => by simp [hkdfExpandLoopState512]
  | idx + 1, hle => by
    have ih := hkdfExpandLoopState512_fst_length prk info L idx (Nat.le_of_succ_le hle)
    dsimp only [hkdfExpandLoopState512]
    rw [List.length_append, ih, List.length_take, hmacSha512_length]
    have hleL : 64 * idx ≤ L := Nat.le_of_add_le_add_right (b := 63) (Nat.le_trans
      (Nat.add_le_add_left (of_decide_eq_true rfl : 63 ≤ 64) _)
      (Nat.mul_succ 64 idx ▸ Nat.le_trans (Nat.mul_le_mul_left 64 hle) (Nat.mul_div_le _ 64)))
    rw [Nat.min_eq_left hleL]; by_cases hrem : 64 ≤ L - 64 * idx
    · have hle1 : 64 * (idx + 1) ≤ L :=
        Nat.mul_succ 64 idx ▸ Nat.add_sub_of_le hleL ▸ Nat.add_le_add_left hrem _
      rw [Nat.min_eq_left hrem, Nat.min_eq_right (Nat.le_refl 64), Nat.min_eq_left hle1,
        Nat.mul_succ]
    · have hlt : L - 64 * idx < 64 := Nat.lt_of_not_le hrem
      have hle2 : L ≤ 64 * (idx + 1) :=
        Nat.mul_succ 64 idx ▸ Nat.add_sub_of_le hleL ▸ Nat.add_le_add_left (Nat.le_of_lt hlt) _
      rw [Nat.min_eq_right (Nat.le_of_lt hlt), Nat.min_eq_left (Nat.le_of_lt hlt),
        Nat.add_sub_of_le hleL, Nat.min_eq_right hle2]

private theorem hkdfExpandBlocks_split (prk info : List UInt8) :
    ∀ (idx rem : Nat) (L : Nat), idx + rem = (L + 63) / 64 →
      let st := hkdfExpandLoopState512 prk info L idx
      (hkdfExpandBlocks prk info (idx + rem) 1 []).take L =
        st.1 ++ (hkdfExpandBlocks prk info rem (idx + 1) st.2).take (L - 64 * idx)
  | 0, rem, L, _ => by simp [hkdfExpandLoopState512]
  | idx + 1, rem, L, hsum => by
    have hadd : idx + 1 + rem = idx + (rem + 1) := by rw [Nat.add_right_comm, Nat.add_assoc]
    have ih := hkdfExpandBlocks_split prk info idx (rem + 1) L (hadd ▸ hsum)
    dsimp only at ih ⊢; rw [hadd, ih]
    let st := hkdfExpandLoopState512 prk info L idx
    let ti := hmacSha512 prk (st.2 ++ info ++ [UInt8.ofNat (idx + 1)])
    have htiLen : ti.length = 64 := hmacSha512_length _ _
    change st.1 ++ (ti ++ hkdfExpandBlocks prk info rem (idx + 1 + 1) ti).take (L - 64 * idx) =
      (st.1 ++ ti.take (min 64 (L - 64 * idx))) ++
        (hkdfExpandBlocks prk info rem (idx + 1 + 1) ti).take (L - 64 * (idx + 1))
    rw [List.append_assoc]; congr 1
    rw [List.take_append, htiLen, Nat.sub_sub, ← Nat.mul_succ]
    by_cases hle64 : L - 64 * idx ≤ 64
    · rw [Nat.min_eq_right hle64]
    · have hge : 64 ≤ L - 64 * idx := Nat.le_of_lt (Nat.lt_of_not_le hle64)
      rw [Nat.min_eq_left hge, List.take_of_length_le (l := ti) (htiLen ▸ hge),
        List.take_of_length_le (l := ti) (htiLen ▸ Nat.le_refl 64)]

/-- Forward loop equivalence: after `nBlocks = (L + 63) / 64` iterations,
`(hkdfExpandLoopState512 prk info L nBlocks).1` equals `hkdfExpandSha512 prk info L`. -/
public theorem hkdfExpandLoopState512_eq_hkdfExpandSha512 (prk info : List UInt8) (L : Nat) :
    (hkdfExpandLoopState512 prk info L ((L + 63) / 64)).1 = hkdfExpandSha512 prk info L := by
  let nBlocks := (L + 63) / 64
  have h := hkdfExpandBlocks_split prk info nBlocks 0 L (Nat.add_zero nBlocks)
  dsimp only [hkdfExpandSha512]; rw [Nat.add_zero] at h; simpa [hkdfExpandBlocks] using h.symm

/-! ## 3. Streaming SHA-512 State & Chain Lemmas -/

/-- Pure FIPS 180-4 SHA-512 final state `State512` before big-endian serialization. -/
@[expose] public def sha512State (msg : List UInt8) : State512 :=
  let padded := sha512Pad msg
  sha512CompressBlocks (padded.length / 128) initState512 padded 0

public theorem sha512State_toBytesBE (msg : List UInt8) :
    (sha512State msg).toBytesBE = sha512 msg := rfl

/-- Chained SHA-512 state after compressing all complete 128-byte blocks of `acc`. -/
@[expose] public def sha512Chain (acc : List UInt8) : State512 :=
  sha512CompressBlocks (acc.length / 128) initState512 acc 0

/-- Trailing `< 128`-byte partial block of `acc`. -/
@[expose] public def sha512Tail (acc : List UInt8) : List UInt8 :=
  acc.drop (128 * (acc.length / 128))

public theorem sha512Tail_length (acc : List UInt8) :
    (sha512Tail acc).length = acc.length % 128 := by
  dsimp only [sha512Tail]; rw [List.length_drop]
  exact Nat.sub_eq_of_eq_add' (Nat.div_add_mod acc.length 128).symm

public theorem sha512Chain_nil : sha512Chain [] = initState512 := rfl
public theorem sha512Tail_nil : sha512Tail [] = [] := rfl

public theorem sha512Chain_append_aligned (acc bs : List UInt8) (hal : acc.length % 128 = 0) :
    sha512Chain (acc ++ bs) = sha512CompressBlocks (bs.length / 128) (sha512Chain acc) bs 0 ∧
    sha512Tail (acc ++ bs) = bs.drop (128 * (bs.length / 128)) := by
  let p := acc.length / 128; let q := bs.length / 128
  have hp : acc.length = 128 * p := by
    have hd := Nat.div_add_mod acc.length 128; rw [hal, Nat.add_zero] at hd; exact hd.symm
  have hdiv : (acc ++ bs).length / 128 = p + q := by
    rw [List.length_append, hp, Nat.mul_add_div (of_decide_eq_true rfl)]
  exact ⟨by dsimp only [sha512Chain]; rw [hdiv, sha512CompressBlocks_append_exact p q _ acc bs hp],
    by dsimp only [sha512Tail]
       rw [hdiv, Nat.mul_add, ← hp, List.drop_append,
         List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]⟩

public theorem sha512Chain_fill_partial (acc bs : List UInt8)
    (hcan : 128 - acc.length % 128 ≤ bs.length) :
    let need := 128 - acc.length % 128
    let acc1 := acc ++ bs.take need; let bs1 := bs.drop need
    acc1.length % 128 = 0 ∧
    sha512Chain acc1 = sha512Compress (sha512Chain acc)
      (Block512.ofBytesBE (sha512Tail acc ++ bs.take need) 0) ∧ acc1 ++ bs1 = acc ++ bs := by
  intro need acc1 bs1; have htake : (bs.take need).length = need := List.length_take_of_le hcan
  have hmlt : acc.length % 128 ≤ 128 := Nat.le_of_lt (Nat.mod_lt _ (of_decide_eq_true rfl))
  refine ⟨by dsimp only [acc1, need]
             rw [List.length_append, htake, (Nat.div_add_mod acc.length 128).symm, Nat.add_assoc,
               Nat.add_sub_of_le hmlt, ← Nat.mul_succ, Nat.mul_mod_right], ?_, by
    simp [acc1, bs1, List.append_assoc]⟩
  let q := acc.length / 128; let full := acc.take (128 * q); let tail := sha512Tail acc
  have hfull : full.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
  have hacc : full ++ tail = acc := List.take_append_drop (128 * q) acc
  have hblk : (tail ++ bs.take need).length = 128 := by
    rw [List.length_append, sha512Tail_length, htake, Nat.add_sub_of_le hmlt]
  have hacc1_eq : acc1 = full ++ (tail ++ bs.take need) := by
    dsimp only [acc1]; rw [← hacc, List.append_assoc]
  have hdiv1 : acc1.length / 128 = q + 1 := by
    rw [hacc1_eq, List.length_append, hfull, hblk, ← Nat.mul_succ,
      Nat.mul_div_right _ (of_decide_eq_true rfl)]
  have hpref : sha512CompressBlocks q initState512 full 0 = sha512Chain acc := by
    have hsp := sha512CompressBlocks_split q 0 initState512 full tail 0
      (by rw [Nat.zero_add, hfull]; exact Nat.le_refl _)
    dsimp only [sha512CompressBlocks] at hsp; rw [Nat.add_zero, hacc] at hsp; exact hsp.symm
  dsimp only [sha512Chain]
  rw [hdiv1, hacc1_eq, sha512CompressBlocks_append_exact q 1 initState512 full _ hfull, hpref]; rfl

public theorem sha512Chain_append_short (acc bs : List UInt8)
    (hlt : acc.length % 128 + bs.length < 128) :
    sha512Chain (acc ++ bs) = sha512Chain acc ∧ sha512Tail (acc ++ bs) = sha512Tail acc ++ bs := by
  let q := acc.length / 128
  have hdiv : (acc ++ bs).length / 128 = q := by
    rw [List.length_append, (Nat.div_add_mod acc.length 128).symm, Nat.add_assoc,
      Nat.mul_add_div (of_decide_eq_true rfl), Nat.div_eq_of_lt hlt, Nat.add_zero]
  exact ⟨by dsimp only [sha512Chain]; rw [hdiv]
            have hsp := sha512CompressBlocks_split q 0 initState512 acc bs 0
              (Nat.zero_add _ ▸ Nat.mul_div_le _ 128)
            dsimp only [sha512CompressBlocks] at hsp; rw [Nat.add_zero] at hsp; exact hsp,
    by dsimp only [sha512Tail]; rw [hdiv, List.drop_append_of_le_length (Nat.mul_div_le _ 128)]⟩

public theorem sha512_eq_stream_final (acc : List UInt8) :
    let tail := sha512Tail acc; let hi := BitVec.ofNat 64 ((8 * acc.length) / 2 ^ 64)
    let lo := BitVec.ofNat 64 (8 * acc.length)
    (if tail.length < 112 then sha512Compress (sha512Chain acc)
        ((packPaddedBlock tail 0x80).withBitLen hi lo)
      else sha512Compress (sha512Compress (sha512Chain acc) (packPaddedBlock tail 0x80))
        (lenOnlyBlock hi lo)).toBytesBE = sha512 acc := by
  have h := sha512Stream_eq [] acc rfl
  dsimp only at h
  have h0 : sha512CompressBlocks 0 initState512 [] 0 = initState512 := rfl
  rw [List.length_nil, Nat.zero_div, h0, Nat.zero_add, List.nil_append] at h
  dsimp only [sha512Chain, sha512Tail]
  rw [← h]
  rfl

/-! ## 4. Pure 208-Byte BoringSSL `SHA512_CTX` State & 96-Bit Byte Counter Model -/

/-- Pure mathematical model of BoringSSL's 208-byte `SHA512_CTX` (`include/openssl/sha2.h:146-152`):
`h[8]` (64B), `num` (`u16`), `md_len` (`u16`), 96-bit byte counter `(bytesHigh : UInt32,
bytesLow : UInt64)`, and partial-block buffer `p` (`p.length = num.toNat < 128`). -/
public structure Sha512CtxState where
  h : State512
  num : UInt16
  mdLen : UInt16
  bytesHigh : UInt32
  bytesLow : UInt64
  p : List UInt8
  deriving DecidableEq, Repr

/-- Exact 96-bit total byte count `bytesHigh * 2^64 + bytesLow`. -/
@[expose] public def Sha512CtxState.totalBytes (c : Sha512CtxState) : Nat :=
  c.bytesHigh.toNat * 2 ^ 64 + c.bytesLow.toNat

/-- High 64 bits of 128-bit bit length:
`Nh = ((u64)bytes_so_far_high << 3) | (bytes_so_far_low >> 61)`. -/
@[expose] public def Sha512CtxState.nh (c : Sha512CtxState) : Word64 :=
  (BitVec.ofNat 64 c.bytesHigh.toNat <<< 3) ||| (c.bytesLow.toBitVec >>> 61)

/-- Low 64 bits of 128-bit bit length: `Nl = bytes_so_far_low << 3`. -/
@[expose] public def Sha512CtxState.nl (c : Sha512CtxState) : Word64 :=
  c.bytesLow.toBitVec <<< 3

/-- Exact BoringSSL `SHA512_Init` state (`md_len = 64`). -/
@[expose] public def Sha512CtxState.init512 : Sha512CtxState where
  h := initState512
  num := 0
  mdLen := 64
  bytesHigh := 0
  bytesLow := 0
  p := []

/-- Exact BoringSSL `SHA384_Init` state (`md_len = 48`). -/
@[expose] public def Sha512CtxState.init384 : Sha512CtxState where
  h := initState384Ctx
  num := 0
  mdLen := 48
  bytesHigh := 0
  bytesLow := 0
  p := []

/-- Exact BoringSSL 96-bit byte counter increment (`sha512.cc.inc:136-139`):
`low += len; if (low < len) high++`. -/
@[expose] public def Sha512CtxState.addLen (c : Sha512CtxState) (len : UInt64) : UInt32 × UInt64 :=
  let low' := c.bytesLow + len
  let high' := if low' < len then c.bytesHigh + 1 else c.bytesHigh
  (high', low')

/-- Pure streaming update matching `BCM_sha512_update`. -/
@[expose] public def Sha512CtxState.update (c : Sha512CtxState) (data : List UInt8) :
    Sha512CtxState :=
  if data.isEmpty then c
  else
    let (high', low') := c.addLen (UInt64.ofNat data.length)
    let buf := c.p ++ data
    let nBlocks := buf.length / 128
    let h' := sha512CompressBlocks nBlocks c.h buf 0
    let rem := buf.drop (128 * nBlocks)
    { c with
      h := h'
      num := UInt16.ofNat rem.length
      bytesHigh := high'
      bytesLow := low'
      p := rem }

/-- Pure finalization matching `sha512_final_impl`, returning `md_len` big-endian digest bytes. -/
@[expose] public def Sha512CtxState.final (c : Sha512CtxState) : List UInt8 :=
  let st := sha512FinalizeTail c.h c.p c.totalBytes
  st.toBytesBE.take c.mdLen.toNat

/-- Exact bit-length equivalence: `Nh` and `Nl` computed from `(bytesHigh, bytesLow)` match
`((8 * totalBytes) / 2^64, 8 * totalBytes mod 2^64)` for all 96-bit counts (`bytesHigh < 2^32`). -/
public theorem Sha512CtxState.nh_nl_eq (c : Sha512CtxState) :
    c.nh = BitVec.ofNat 64 ((8 * c.totalBytes) / 2 ^ 64) ∧
    c.nl = BitVec.ofNat 64 (8 * c.totalBytes) := by
  have hhi : c.bytesHigh.toNat < 2 ^ 32 := c.bytesHigh.toBitVec.isLt
  have hlo : c.bytesLow.toNat < 2 ^ 64 := c.bytesLow.toBitVec.isLt
  have hmul : 8 * (c.bytesHigh.toNat * 2 ^ 64 + c.bytesLow.toNat) =
      2 ^ 64 * (c.bytesHigh.toNat * 2 ^ 3) + 8 * c.bytesLow.toNat := by
    rw [Nat.mul_add, Nat.mul_comm 8 (c.bytesHigh.toNat * 2 ^ 64),
      Nat.mul_comm c.bytesHigh.toNat (2 ^ 64), Nat.mul_assoc]
  constructor
  · apply BitVec.eq_of_toNat_eq; dsimp only [Sha512CtxState.nh, Sha512CtxState.totalBytes]
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]; simp only [UInt64.toNat_toBitVec]
    have hhi8 : c.bytesHigh.toNat * 2 ^ 3 < 2 ^ 35 :=
      Nat.mul_lt_mul_of_pos_right hhi (of_decide_eq_true rfl)
    have hlt8 : c.bytesLow.toNat / 2 ^ 61 < 2 ^ 3 := Nat.div_lt_of_lt_mul hlo
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hhi (of_decide_eq_true rfl)), Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_trans hhi8 (of_decide_eq_true rfl)),
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlt8, Nat.shiftLeft_eq, hmul,
      Nat.mul_add_div (of_decide_eq_true rfl),
      show 8 * c.bytesLow.toNat / 2 ^ 64 = c.bytesLow.toNat / 2 ^ 61 from
        Nat.mul_div_mul_left _ (2 ^ 61) (of_decide_eq_true rfl),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add hhi8 hlt8) (of_decide_eq_true rfl))]
  · apply BitVec.eq_of_toNat_eq; dsimp only [Sha512CtxState.nl, Sha512CtxState.totalBytes]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; simp only [UInt64.toNat_toBitVec]
    rw [Nat.shiftLeft_eq, hmul, Nat.mul_add_mod, Nat.mul_comm 8]

/-! ## 5. Official RFC 5869 SHA-512 & Short-PRK (`prk_len < 64`) KAT Guards -/

/-- Short-PRK test vector (`16`-byte PRK `< 64`, `"short-prk-info"`, `L = 80`). -/
@[expose] public def hkdfShortPrk16 : List UInt8 :=
  (List.range 16).map fun i => UInt8.ofNat (0x10 + i)

@[expose] public def hkdfShortPrkInfo : List UInt8 := asciiBytes "short-prk-info"

@[expose] public def hkdfShortPrkOkm80Expected : List UInt8 :=
  hexToBytes
    ("4fd3d3353313f4e096083dcc7c41f9d490d10f516b9f903d03ea92bb7c09542c" ++
     "5215dcbf6571026efd9a076a5ecad6897b250bd6723de4167eda55366cd55441" ++
     "3a9093dd5d31296172a36265b92ce31d")

#guard hkdfExtractSha512Bssl rfc5869Tc1Ikm rfc5869Tc1Salt == rfc5869Tc1PrkExpected
#guard hkdfExpandSha512 rfc5869Tc1PrkExpected rfc5869Tc1Info 42 == rfc5869Tc1OkmExpected
#guard hkdfExpandSha512 hkdfShortPrk16 hkdfShortPrkInfo 80 == hkdfShortPrkOkm80Expected
#guard hmacSha512Verify rfc4231Tc1Expected rfc4231Tc1Key rfc4231Tc1Msg == true
#guard ((Sha512CtxState.init512.update (asciiBytes "ab")).update (asciiBytes "c")).final ==
  nistSha512AbcExpected

end LeanQbe.T.Examples.Crypto.Sha512.Spec
