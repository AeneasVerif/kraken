/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.Spec
meta import LeanQbe.T.Examples.Crypto.Sha512.Spec

/-!
# Pure Mathematical Specification: FIPS 180-4 SHA-384, RFC 2104 HMAC-SHA384, & RFC 5869 HKDF

Pure, self-contained (`Sha512.Spec`-only, `0` IR/compiler/ISA imports, `<= std3`) cryptographic
reference specifications and algebraic streaming equivalence theorems:

1. **FIPS 180-4 SHA-384 (§5.3.4, §6.5)**:
   - Reuses `Sha512.Spec`'s 64-bit compression (`sha512Compress`, `sha512CompressBlocks`),
     1024-bit padding (`sha512Pad`, `sha512FinalizeTail`), and big-endian serialization.
   - Initial hash value `initState384` (`H^{(0)}` for SHA-384), 48-byte big-endian truncation
     `State512.toBytesBE48`, `sha384State`, `sha384`, `sha384_length`, and `sha384Stream_eq`.
2. **RFC 2104 HMAC-SHA384**:
   - Block size `B = 128`, digest size `L = 48`, `hmacNormalizeKey384`, `hmacSha384`,
     `hmacSha384_length`, and streaming outer-block equivalence `hmacOuter384_eq`.
3. **RFC 5869 HKDF-SHA384**:
   - `hkdfExtractSha384` (with `hkdfExtractSha384_eq_hmacSha384`), `hkdfExpandSha384`
     (`hkdfMaxOkmBytes384 = 255 * 48`), forward loop state `hkdfExpandLoopState384` and
     `hkdfExpandLoopState384_eq_hkdfExpandSha384`, and one-shot `hkdfSha384`.
4. **Official test vectors**:
   - NIST FIPS 180-4 SHA-384 (`""`, `"abc"`, 112-byte 2-block boundary message).
   - RFC 4231 HMAC-SHA384 (Test Cases 1, 2, 3, 4, 6, and 7).
   - RFC 5869 HKDF-SHA384 (Extract PRK + Expand OKM 42B, 64B multi-block, and 82B multi-block).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512.Spec

/-- Serialize the first six 64-bit words (`h0..h5`) of `State512` into a 48-byte big-endian
FIPS 180-4 SHA-384 digest. -/
@[expose] public def State512.toBytesBE48 : State512 → List UInt8
  | ⟨h0, h1, h2, h3, h4, h5, _, _⟩ =>
    u64ToBytesBE h0 ++ u64ToBytesBE h1 ++ u64ToBytesBE h2 ++
    u64ToBytesBE h3 ++ u64ToBytesBE h4 ++ u64ToBytesBE h5

public theorem State512.toBytesBE48_length (s : State512) : s.toBytesBE48.length = 48 := by
  rcases s with ⟨_, _, _, _, _, _, _, _⟩
  rfl

public theorem State512.toBytesBE48_eq_take (s : State512) :
    s.toBytesBE48 = s.toBytesBE.take 48 := by
  rcases s with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only [State512.toBytesBE48, State512.toBytesBE]
  have hlen : (u64ToBytesBE h0 ++ u64ToBytesBE h1 ++ u64ToBytesBE h2 ++
      u64ToBytesBE h3 ++ u64ToBytesBE h4 ++ u64ToBytesBE h5).length = 48 := by
    simp only [List.length_append, u64ToBytesBE_length]
  rw [List.append_assoc _ (u64ToBytesBE h6) (u64ToBytesBE h7),
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

public theorem state512_toBytesBE48_eq_flatMap (s : State512) :
    s.toBytesBE48 = (s.toList.take 6).flatMap u64ToBytesBE := by
  cases s
  simp [State512.toBytesBE48, State512.toList, List.flatMap, List.append_assoc]

end LeanQbe.T.Examples.Crypto.Sha512.Spec

namespace LeanQbe.T.Examples.Crypto.Sha384.Spec

@[expose] public section

open LeanQbe.T.Examples.Crypto.Sha512.Spec

export LeanQbe.T.Examples.Crypto.Sha512.Spec (
  Word64 State512 State512.mk State512.h0 State512.h1 State512.h2 State512.h3
  State512.h4 State512.h5 State512.h6 State512.h7 State512.add State512.toList
  State512.toBytesBE State512.toBytesBE48 State512.toBytesBE48_length
  State512.toBytesBE48_eq_take state512_toBytesBE48_eq_flatMap State512.ofBytesBE
  Block512 Block512.mk Block512.ofBytesBE Block512.toBytesBE Block512.toList Block512.get
  Block512.xorConst Block512.withBitLen lenOnlyBlock
  K512 k512 sha512Compress sha512CompressBlocks sha512Pad sha512FinalizeTail
  xorPad u64ToBytesBE bytesToU64BE readU64BE u128ToBytesBE
  asciiBytes hexVal hexToBytesAux hexToBytes
)

/-! ## 1. FIPS 180-4 §5.3.4 SHA-384 Initial State, Compression, & Streaming -/

/-- FIPS 180-4 §5.3.4: Initial SHA-384 hash value `H^{(0)}`. -/
def initState384 : State512 where
  h0 := 0xcbbb9d5dc1059ed8#64
  h1 := 0x629a292a367cd507#64
  h2 := 0x9159015a3070dd17#64
  h3 := 0x152fecd8f70e5939#64
  h4 := 0x67332667ffc00b31#64
  h5 := 0x8eb44a8768581511#64
  h6 := 0xdb0c2e0d64f98fa7#64
  h7 := 0x47b5481dbefa4fa4#64

/-- Pure FIPS 180-4 SHA-384 internal 64-byte compression state after processing `sha512Pad msg`
starting from `initState384`. -/
def sha384State (msg : List UInt8) : State512 :=
  let padded := sha512Pad msg
  sha512CompressBlocks (padded.length / 128) initState384 padded 0

/-- Pure FIPS 180-4 SHA-384 hash function returning the 48-byte big-endian digest. -/
def sha384 (msg : List UInt8) : List UInt8 :=
  (sha384State msg).toBytesBE48

theorem sha384_length (msg : List UInt8) : (sha384 msg).length = 48 :=
  State512.toBytesBE48_length _

/-- Streaming SHA-384 state theorem: compressing `prefixBytes` (`% 128 = 0`), then full blocks of
`data`, then `sha512FinalizeTail` on the tail yields `sha384State (prefixBytes ++ data)`. -/
theorem sha384Stream_state_eq (prefixBytes data : List UInt8)
    (hpref : prefixBytes.length % 128 = 0) :
    let p := prefixBytes.length / 128
    let q := data.length / 128
    let st0 := sha512CompressBlocks p initState384 prefixBytes 0
    let st1 := sha512CompressBlocks q st0 data 0
    sha512FinalizeTail st1 (data.drop (128 * q)) (prefixBytes.length + data.length) =
      sha384State (prefixBytes ++ data) := by
  let p := prefixBytes.length / 128
  let q := data.length / 128
  let full := data.take (128 * q)
  let tail := data.drop (128 * q)
  have hp_len : prefixBytes.length = 128 * p := by omega
  have hfull_len : full.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
  have hdata_eq : full ++ tail = data := List.take_append_drop (128 * q) data
  have htail_len : tail.length = data.length % 128 := by
    dsimp only [tail]; rw [List.length_drop]; omega
  have htail_lt : tail.length < 128 := by rw [htail_len]; exact Nat.mod_lt _ (by decide)
  have htot_len : (prefixBytes ++ data).length = prefixBytes.length + data.length :=
    List.length_append
  have hmod : (prefixBytes.length + data.length) % 128 = tail.length := by omega
  let padTail := tail ++ [0x80] ++
    List.replicate (sha512ZeroPadCount (prefixBytes.length + data.length)) 0 ++
    u128ToBytesBE (8 * (prefixBytes.length + data.length))
  have hpad_eq : sha512Pad (prefixBytes ++ data) = prefixBytes ++ (full ++ padTail) := by
    dsimp only [sha512Pad, padTail]
    rw [htot_len, ← hdata_eq]
    simp only [List.append_assoc]
  have hpadTail_mod : padTail.length % 128 = 0 := by
    have := sha512Pad_length_mod (prefixBytes ++ data)
    rw [hpad_eq, List.length_append, List.length_append, hp_len, hfull_len] at this
    omega
  let r := padTail.length / 128
  have hpadTail_len : padTail.length = 128 * r := by omega
  have htot_blocks : (sha512Pad (prefixBytes ++ data)).length / 128 = p + (q + r) := by
    rw [hpad_eq, List.length_append, List.length_append, hp_len, hfull_len, hpadTail_len]
    omega
  dsimp only [sha384State]
  rw [htot_blocks, hpad_eq,
    sha512CompressBlocks_append_exact p (q + r) initState384 prefixBytes (full ++ padTail) hp_len,
    sha512CompressBlocks_append_exact q r _ full padTail hfull_len]
  have hst1_eq : sha512CompressBlocks q
      (sha512CompressBlocks p initState384 prefixBytes 0) full 0 =
    sha512CompressBlocks q (sha512CompressBlocks p initState384 prefixBytes 0) data 0 := by
    have h := sha512CompressBlocks_split q 0
      (sha512CompressBlocks p initState384 prefixBytes 0) full tail 0 (by omega)
    dsimp only [sha512CompressBlocks] at h
    rw [Nat.add_zero, hdata_eq] at h
    exact h.symm
  rw [hst1_eq, sha512FinalizeTail_eq_pad _ tail (prefixBytes.length + data.length) htail_lt hmod]

/-- Fundamental streaming SHA-384 theorem: compressing `prefixBytes` (a multiple of 128 bytes),
then `data.length / 128` full blocks of `data`, then `sha512FinalizeTail` on the `< 128`-byte tail
produces the exact FIPS 180-4 `sha384 (prefixBytes ++ data)` digest. -/
theorem sha384Stream_eq (prefixBytes data : List UInt8)
    (hpref : prefixBytes.length % 128 = 0) :
    let p := prefixBytes.length / 128
    let q := data.length / 128
    let st0 := sha512CompressBlocks p initState384 prefixBytes 0
    let st1 := sha512CompressBlocks q st0 data 0
    (sha512FinalizeTail st1 (data.drop (128 * q)) (prefixBytes.length + data.length)).toBytesBE48 =
      sha384 (prefixBytes ++ data) :=
  congrArg State512.toBytesBE48 (sha384Stream_state_eq prefixBytes data hpref)

/-- Single 48-byte store-BE step lemma for `sha384_store_be` loop invariant (`i < 6`). -/
theorem list_storeBe48_step (outBs : List UInt8) (s : State512) (i : Nat) (hi : i < 6) :
    (((s.toList.take 6).take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)).take (8 * i) ++
      u64ToBytesBE (s.toList[i]'(by cases s; simp [State512.toList]; omega)) ++
      (((s.toList.take 6).take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)).drop (8 * i + 8) =
    ((s.toList.take 6).take (i + 1)).flatMap u64ToBytesBE ++ outBs.drop (8 * (i + 1)) := by
  have hsl : (s.toList.take 6).length = 6 := by cases s; rfl
  have hs6 : (s.toList.take 6)[i]'(by omega) =
      s.toList[i]'(by cases s; simp [State512.toList]; omega) := List.getElem_take
  have hp : (((s.toList.take 6).take i).flatMap u64ToBytesBE).length = 8 * i := by
    rw [flatMap_u64ToBytesBE_length, List.length_take]; omega
  rw [list_chunk8_replace _ _ _ _ hp]
  have ht : (s.toList.take 6).take (i + 1) =
      (s.toList.take 6).take i ++ [(s.toList.take 6)[i]'(by omega)] :=
    List.take_succ_eq_append_getElem (by omega)
  rw [ht, hs6, List.flatMap_append, List.flatMap_singleton, List.drop_drop]
  simp only [show (8 * i + 8 : Nat) = 8 * (i + 1) by omega, List.append_assoc]

/-! ## 2. RFC 2104 HMAC-SHA384 & Outer-Block Equivalence -/

/-- RFC 2104 key normalization to `B = 128` bytes: hash with SHA-384 if `> 128` bytes, then
zero-pad on the right to `128` bytes (`48 + 80 = 128`). -/
def hmacNormalizeKey384 (key : List UInt8) : List UInt8 :=
  if 128 < key.length then sha384 key ++ List.replicate 80 0
  else key ++ List.replicate (128 - key.length) 0

theorem hmacNormalizeKey384_length (key : List UInt8) :
    (hmacNormalizeKey384 key).length = 128 := by
  dsimp only [hmacNormalizeKey384]
  split
  · simp [sha384_length]
  · simp; omega

/-- RFC 2104 `HMAC-SHA384(key, msg)` returning the 48-byte authentication tag. -/
def hmacSha384 (key msg : List UInt8) : List UInt8 :=
  let k0 := hmacNormalizeKey384 key
  sha384 (xorPad k0 0x5c ++ sha384 (xorPad k0 0x36 ++ msg))

theorem hmacSha384_length (key msg : List UInt8) :
    (hmacSha384 key msg).length = 48 :=
  sha384_length _

/-- Fixed single-block padded outer payload for a 48-byte inner digest (`128 + 48 = 176` bytes
= `1408` bits). -/
def hmacOuterFinalBlock384 (inner : State512) : Block512 where
  w0  := inner.h0
  w1  := inner.h1
  w2  := inner.h2
  w3  := inner.h3
  w4  := inner.h4
  w5  := inner.h5
  w6  := 0x8000000000000000#64
  w7  := 0#64
  w8  := 0#64
  w9  := 0#64
  w10 := 0#64
  w11 := 0#64
  w12 := 0#64
  w13 := 0#64
  w14 := 0#64
  w15 := 1408#64

/-- Short HMAC key (`key.length ≤ 128`): `Block512.ofBytesBE (hmacNormalizeKey384 key) 0` equals
`packPaddedBlock key 0x00`. -/
theorem hmacNormalizeKey384_short_block (key : List UInt8) (hle : key.length ≤ 128) :
    Block512.ofBytesBE (hmacNormalizeKey384 key) 0 = packPaddedBlock key 0x00 := by
  have hnot : ¬(128 < key.length) := by omega
  have hnorm : hmacNormalizeKey384 key = key ++ List.replicate (128 - key.length) 0 := by
    simp [hmacNormalizeKey384, hnot]
  rw [hnorm]
  have hget : ∀ i, i < 128 →
      (key ++ List.replicate (128 - key.length) 0).getD i 0 = getPaddedByte key 0x00 i := by
    intro i hi
    dsimp only [getPaddedByte]
    by_cases hlt : i < key.length
    · simp only [hlt, ↓reduceDIte, List.getD, List.getElem?_append_left hlt,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [hlt, ↓reduceDIte]
      have hge : key.length ≤ i := by omega
      have hd : i - key.length < 128 - key.length := by omega
      split <;> simp [List.getD, List.getElem?_append_right hge, hd]
  have hr : ∀ off, off + 8 ≤ 128 →
      readU64BE (key ++ List.replicate (128 - key.length) 0) off =
        packPaddedWord key 0x00 off := by
    intro off ho
    dsimp only [readU64BE, packPaddedWord]
    rw [show off = off + 0 from (Nat.add_zero off).symm, hget (off + 0) (by omega), Nat.add_zero,
        hget (off + 1) (by omega), hget (off + 2) (by omega), hget (off + 3) (by omega),
        hget (off + 4) (by omega), hget (off + 5) (by omega), hget (off + 6) (by omega),
        hget (off + 7) (by omega)]
  dsimp only [Block512.ofBytesBE, packPaddedBlock]
  simp only [Nat.zero_add, Block512.mk.injEq]
  exact ⟨hr 0 (by decide), hr 8 (by decide), hr 16 (by decide), hr 24 (by decide),
    hr 32 (by decide), hr 40 (by decide), hr 48 (by decide), hr 56 (by decide),
    hr 64 (by decide), hr 72 (by decide), hr 80 (by decide), hr 88 (by decide),
    hr 96 (by decide), hr 104 (by decide), hr 112 (by decide), hr 120 (by decide)⟩

/-- Long HMAC key (`128 < key.length`) or 48-byte `PRK`: zero-padding a 48-byte digest
`st.toBytesBE48` to 128 bytes yields `⟨st.h0 .. st.h5, 0 .. 0⟩`. -/
theorem block_ofBytesBE_state_pad80 (st : State512) :
    Block512.ofBytesBE (st.toBytesBE48 ++ List.replicate 80 0) 0 =
      ⟨st.h0, st.h1, st.h2, st.h3, st.h4, st.h5,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩ := by
  rcases st with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  let bs := (State512.mk s0 s1 s2 s3 s4 s5 s6 s7).toBytesBE48
  have hbs : bs.length = 48 := rfl
  have hlo : ∀ off, off + 8 ≤ 48 →
      readU64BE (bs ++ List.replicate 80 0) off = readU64BE bs off :=
    fun off ho => readU64BE_append_left bs _ off (by omega)
  have hread_at : ∀ (xs pfx sfx : List UInt8) (w : Word64),
      xs = pfx ++ (u64ToBytesBE w ++ sfx) →
      readU64BE xs pfx.length = w := by
    intro xs pfx sfx w hxs
    rw [hxs, show pfx.length = pfx.length + 0 from rfl, readU64BE_append_right,
      readU64BE_append_left _ _ 0 (by rw [u64ToBytesBE_length]; exact Nat.le_refl 8),
      readU64BE_u64ToBytesBE]
  have e0 : readU64BE bs 0 = s0 := by
    have h0 : (0 : Nat) = ([] : List UInt8).length := rfl
    rw [h0]
    exact hread_at bs [] (u64ToBytesBE s1 ++ u64ToBytesBE s2 ++ u64ToBytesBE s3 ++
      u64ToBytesBE s4 ++ u64ToBytesBE s5) s0 (by simp [bs, State512.toBytesBE48, List.append_assoc])
  have e1 : readU64BE bs 8 = s1 := by
    have h8 : (8 : Nat) = (u64ToBytesBE s0).length := by rw [u64ToBytesBE_length]
    rw [h8]
    exact hread_at bs (u64ToBytesBE s0) (u64ToBytesBE s2 ++ u64ToBytesBE s3 ++
      u64ToBytesBE s4 ++ u64ToBytesBE s5) s1 (by simp [bs, State512.toBytesBE48, List.append_assoc])
  have e2 : readU64BE bs 16 = s2 := by
    have h16 : (16 : Nat) = (u64ToBytesBE s0 ++ u64ToBytesBE s1).length := by
      simp [u64ToBytesBE_length]
    rw [h16]
    exact hread_at bs (u64ToBytesBE s0 ++ u64ToBytesBE s1) (u64ToBytesBE s3 ++
      u64ToBytesBE s4 ++ u64ToBytesBE s5) s2 (by simp [bs, State512.toBytesBE48, List.append_assoc])
  have e3 : readU64BE bs 24 = s3 := by
    have h24 : (24 : Nat) = (u64ToBytesBE s0 ++ u64ToBytesBE s1 ++ u64ToBytesBE s2).length := by
      simp [u64ToBytesBE_length]
    rw [h24]
    exact hread_at bs (u64ToBytesBE s0 ++ u64ToBytesBE s1 ++ u64ToBytesBE s2)
      (u64ToBytesBE s4 ++ u64ToBytesBE s5) s3
      (by simp [bs, State512.toBytesBE48, List.append_assoc])
  have e4 : readU64BE bs 32 = s4 := by
    have h32 : (32 : Nat) = (u64ToBytesBE s0 ++ u64ToBytesBE s1 ++ u64ToBytesBE s2 ++
        u64ToBytesBE s3).length := by simp [u64ToBytesBE_length]
    rw [h32]
    exact hread_at bs (u64ToBytesBE s0 ++ u64ToBytesBE s1 ++ u64ToBytesBE s2 ++ u64ToBytesBE s3)
      (u64ToBytesBE s5) s4 (by simp [bs, State512.toBytesBE48, List.append_assoc])
  have e5 : readU64BE bs 40 = s5 := by
    have h40 : (40 : Nat) = (u64ToBytesBE s0 ++ u64ToBytesBE s1 ++ u64ToBytesBE s2 ++
        u64ToBytesBE s3 ++ u64ToBytesBE s4).length := by simp [u64ToBytesBE_length]
    rw [h40]
    exact hread_at bs (u64ToBytesBE s0 ++ u64ToBytesBE s1 ++ u64ToBytesBE s2 ++ u64ToBytesBE s3 ++
      u64ToBytesBE s4) [] s5 (by simp [bs, State512.toBytesBE48, List.append_assoc])
  have hhi : ∀ d, d + 8 ≤ 80 →
      readU64BE (bs ++ List.replicate 80 0) (48 + d) = 0#64 := by
    intro d hd
    have h48d : 48 + d = bs.length + d := by rw [hbs]
    rw [h48d, readU64BE_append_right]
    have hget : ∀ k, k < 80 → (List.replicate 80 (0 : UInt8)).getD k 0 = 0 := by
      intro k hk
      rw [List.getD, List.getElem?_eq_getElem (by simp [hk]), List.getElem_replicate,
        Option.getD_some]
    dsimp only [readU64BE]
    rw [hget d (by omega), hget (d + 1) (by omega), hget (d + 2) (by omega),
        hget (d + 3) (by omega), hget (d + 4) (by omega), hget (d + 5) (by omega),
        hget (d + 6) (by omega), hget (d + 7) (by omega)]
    rfl
  dsimp only [Block512.ofBytesBE]
  simp only [Nat.zero_add, Block512.mk.injEq]
  exact ⟨(hlo 0 (by decide)).trans e0, (hlo 8 (by decide)).trans e1,
    (hlo 16 (by decide)).trans e2, (hlo 24 (by decide)).trans e3,
    (hlo 32 (by decide)).trans e4, (hlo 40 (by decide)).trans e5,
    hhi 0 (by decide), hhi 8 (by decide), hhi 16 (by decide), hhi 24 (by decide),
    hhi 32 (by decide), hhi 40 (by decide), hhi 48 (by decide), hhi 56 (by decide),
    hhi 64 (by decide), hhi 72 (by decide)⟩

/-- Outer HMAC SHA-384 compression identity: hashing `opad ++ innerSt.toBytesBE48` (128 + 48 = 176
bytes) equals compressing `opad` followed by compressing `hmacOuterFinalBlock384 innerSt`. -/
theorem hmacOuter384_eq (opad : List UInt8) (hopad : opad.length = 128) (innerSt : State512) :
    sha384 (opad ++ innerSt.toBytesBE48) =
      (sha512Compress (sha512Compress initState384 (Block512.ofBytesBE opad 0))
        (hmacOuterFinalBlock384 innerSt)).toBytesBE48 := by
  have hst := sha384Stream_eq opad innerSt.toBytesBE48 (by rw [hopad])
  dsimp only at hst
  rw [← hst, hopad, innerSt.toBytesBE48_length]
  change (sha512FinalizeTail
    (sha512CompressBlocks 0 (sha512CompressBlocks 1 initState384 opad 0) innerSt.toBytesBE48 0)
    (innerSt.toBytesBE48.drop 0) (128 + 48)).toBytesBE48 = _
  dsimp only [sha512CompressBlocks, List.drop, sha512FinalizeTail]
  rw [innerSt.toBytesBE48_length]
  simp only [show 48 < 112 by decide, ↓reduceIte]
  apply congrArg State512.toBytesBE48
  apply congrArg (sha512Compress (sha512Compress initState384 (Block512.ofBytesBE opad 0)))
  rcases innerSt with ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩
  let bs := (State512.mk i0 i1 i2 i3 i4 i5 i6 i7).toBytesBE48
  have hbs : bs.length = 48 := rfl
  have hlt48 : ∀ k, k < 48 → getPaddedByte bs 0x80 k = bs.getD k 0 := by
    intro k hk
    have hk' : k < bs.length := hk
    simp [getPaddedByte, hk', List.getD]
  have hlo : ∀ off, off + 8 ≤ 48 → packPaddedWord bs 0x80 off = readU64BE bs off := by
    intro off ho
    dsimp only [packPaddedWord, readU64BE]
    rw [show off = off + 0 from (Nat.add_zero off).symm, hlt48 (off + 0) (by omega),
        Nat.add_zero, hlt48 (off + 1) (by omega), hlt48 (off + 2) (by omega),
        hlt48 (off + 3) (by omega), hlt48 (off + 4) (by omega), hlt48 (off + 5) (by omega),
        hlt48 (off + 6) (by omega), hlt48 (off + 7) (by omega)]
  have hw6 : packPaddedWord bs 0x80 48 = 0x8000000000000000#64 := by
    have h48 : getPaddedByte bs 0x80 48 = 0x80 := by simp [getPaddedByte, hbs]
    have hgt : ∀ k, 48 < k → getPaddedByte bs 0x80 k = 0 := by
      intro k hk
      have h1 : ¬(k < bs.length) := by rw [hbs]; omega
      have h2 : ¬(k = bs.length) := by rw [hbs]; omega
      simp [getPaddedByte, h1, h2]
    dsimp only [packPaddedWord]
    rw [Nat.add_zero, h48, hgt 49 (by decide), hgt 50 (by decide), hgt 51 (by decide),
        hgt 52 (by decide), hgt 53 (by decide), hgt 54 (by decide), hgt 55 (by decide)]
    rfl
  have hhi : ∀ off, 48 < off → packPaddedWord bs 0x80 off = 0#64 := by
    intro off ho
    have hgt : ∀ k, 48 < k → getPaddedByte bs 0x80 k = 0 := by
      intro k hk
      have h1 : ¬(k < bs.length) := by rw [hbs]; omega
      have h2 : ¬(k = bs.length) := by rw [hbs]; omega
      simp [getPaddedByte, h1, h2]
    dsimp only [packPaddedWord]
    rw [hgt (off + 0) (by omega), hgt (off + 1) (by omega), hgt (off + 2) (by omega),
        hgt (off + 3) (by omega), hgt (off + 4) (by omega), hgt (off + 5) (by omega),
        hgt (off + 6) (by omega), hgt (off + 7) (by omega)]
    rfl
  have hof : Block512.ofBytesBE (bs ++ List.replicate 80 0) 0 =
      ⟨i0, i1, i2, i3, i4, i5, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩ :=
    block_ofBytesBE_state_pad80 ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩
  have hread_eq : ∀ off, off + 8 ≤ 48 →
      readU64BE (bs ++ List.replicate 80 0) off = readU64BE bs off :=
    fun off ho => readU64BE_append_left bs _ off (by omega)
  dsimp only [Block512.ofBytesBE] at hof
  simp only [Nat.zero_add] at hof
  injection hof with e0 e1 e2 e3 e4 e5
  have e0' := (hread_eq 0 (by decide)).symm.trans e0
  have e1' := (hread_eq 8 (by decide)).symm.trans e1
  have e2' := (hread_eq 16 (by decide)).symm.trans e2
  have e3' := (hread_eq 24 (by decide)).symm.trans e3
  have e4' := (hread_eq 32 (by decide)).symm.trans e4
  have e5' := (hread_eq 40 (by decide)).symm.trans e5
  dsimp only [Block512.withBitLen, packPaddedBlock, hmacOuterFinalBlock384]
  simp only [Block512.mk.injEq]
  exact ⟨(hlo 0 (by decide)).trans e0', (hlo 8 (by decide)).trans e1',
    (hlo 16 (by decide)).trans e2', (hlo 24 (by decide)).trans e3',
    (hlo 32 (by decide)).trans e4', (hlo 40 (by decide)).trans e5',
    hw6, hhi 56 (by decide), hhi 64 (by decide), hhi 72 (by decide),
    hhi 80 (by decide), hhi 88 (by decide), hhi 96 (by decide), hhi 104 (by decide),
    by decide, by decide⟩

/-! ## 3. RFC 5869 HKDF-SHA384 (`Extract`, `Expand`, Forward Loop, & One-Shot `hkdfSha384`) -/

/-- RFC 5869 §2.2 `HKDF-Extract(salt, IKM) -> PRK` (48 bytes). When `salt` is empty (`[]`),
RFC 5869 §2.2 defaults `salt` to `HashLen = 48` zero octets. -/
def hkdfExtractSha384 (salt ikm : List UInt8) : List UInt8 :=
  hmacSha384 (if salt.isEmpty then List.replicate 48 0 else salt) ikm

/-- Empty salt (`[]` zero-padded to 128 bytes) and `0^48` salt (`0^48` zero-padded to 128 bytes)
normalize to the exact same 128-byte HMAC key `0^128`. -/
theorem hkdfExtractSha384_eq_hmacSha384 (salt ikm : List UInt8) :
    hkdfExtractSha384 salt ikm = hmacSha384 salt ikm := by
  unfold hkdfExtractSha384
  cases salt with
  | nil =>
    have hnorm : hmacNormalizeKey384 (List.replicate 48 0) = hmacNormalizeKey384 [] := by
      simp [hmacNormalizeKey384]
    simp only [List.isEmpty, ↓reduceIte, hmacSha384, hnorm]
  | cons _ _ => rfl

theorem hkdfExtractSha384_length (salt ikm : List UInt8) :
    (hkdfExtractSha384 salt ikm).length = 48 := by
  rw [hkdfExtractSha384_eq_hmacSha384]
  exact hmacSha384_length _ _

/-- RFC 5869 §2.3 maximum HKDF-SHA384 output keying material length (`255 * 48 = 12240` bytes). -/
def hkdfMaxOkmBytes384 : Nat := 255 * 48

/-- RFC 5869 §2.3 recursive block generator for `HKDF-Expand` (SHA-384): produces `rem` 48-byte
blocks starting at counter `ctr` (`1..N`) from `prevT` (`[]` for `T(0)`, `T(i-1)` for `i ≥ 2`). -/
def hkdfExpandBlocks384 (prk info : List UInt8) : Nat → Nat → List UInt8 → List UInt8
  | 0, _, _ => []
  | rem + 1, ctr, prevT =>
    let ti := hmacSha384 prk (prevT ++ info ++ [UInt8.ofNat ctr])
    ti ++ hkdfExpandBlocks384 prk info rem (ctr + 1) ti

theorem hkdfExpandBlocks384_length (prk info : List UInt8) (rem ctr : Nat)
    (prevT : List UInt8) :
    (hkdfExpandBlocks384 prk info rem ctr prevT).length = 48 * rem := by
  induction rem generalizing ctr prevT with
  | zero => rfl
  | succ k ih =>
    simp only [hkdfExpandBlocks384, List.length_append, hmacSha384_length, ih]
    omega

/-- RFC 5869 §2.3 `HKDF-Expand(PRK, info, L) -> OKM` (`L ≤ 255 * 48 = 12240`). -/
def hkdfExpandSha384 (prk info : List UInt8) (L : Nat) : List UInt8 :=
  let nBlocks := (L + 47) / 48
  (hkdfExpandBlocks384 prk info nBlocks 1 []).take L

theorem hkdfExpandSha384_length (prk info : List UInt8) (L : Nat)
    (_hL : L ≤ hkdfMaxOkmBytes384) :
    (hkdfExpandSha384 prk info L).length = L := by
  dsimp only [hkdfExpandSha384]
  rw [List.length_take_of_le]
  rw [hkdfExpandBlocks384_length]
  omega

theorem hkdfExpandSha384_zero (prk info : List UInt8) :
    hkdfExpandSha384 prk info 0 = [] := rfl

/-- `idx`-th HKDF-Expand state `(writtenPrefix, prevT)` after `idx` loop iterations (`0 ≤ idx`). -/
def hkdfExpandLoopState384 (prk info : List UInt8) (L : Nat) :
    Nat → List UInt8 × List UInt8
  | 0 => ([], [])
  | idx + 1 =>
    let (acc, prevT) := hkdfExpandLoopState384 prk info L idx
    let ti := hmacSha384 prk (prevT ++ info ++ [UInt8.ofNat (idx + 1)])
    let takeLen := min 48 (L - 48 * idx)
    (acc ++ ti.take takeLen, ti)

theorem hkdfExpandLoopState384_snd_length (prk info : List UInt8) (L : Nat) :
    ∀ idx, (hkdfExpandLoopState384 prk info L idx).2.length = if idx = 0 then 0 else 48
  | 0 => rfl
  | _ + 1 => hmacSha384_length _ _

theorem hkdfExpandLoopState384_fst_length (prk info : List UInt8) (L : Nat) :
    ∀ idx, idx ≤ (L + 47) / 48 →
      (hkdfExpandLoopState384 prk info L idx).1.length = min (48 * idx) L
  | 0, _ => by simp [hkdfExpandLoopState384]
  | idx + 1, hle => by
    have ih := hkdfExpandLoopState384_fst_length prk info L idx (by omega)
    dsimp only [hkdfExpandLoopState384]
    rw [List.length_append, ih, List.length_take, hmacSha384_length]
    omega

private theorem hkdfExpandBlocks384_split (prk info : List UInt8) :
    ∀ (idx rem : Nat) (L : Nat),
      idx + rem = (L + 47) / 48 →
      let st := hkdfExpandLoopState384 prk info L idx
      (hkdfExpandBlocks384 prk info (idx + rem) 1 []).take L =
        st.1 ++ (hkdfExpandBlocks384 prk info rem (idx + 1) st.2).take (L - 48 * idx)
  | 0, rem, L, _ => by simp [hkdfExpandLoopState384]
  | idx + 1, rem, L, hsum => by
    have ih := hkdfExpandBlocks384_split prk info idx (rem + 1) L (by omega)
    dsimp only at ih ⊢
    rw [show idx + 1 + rem = idx + (rem + 1) by omega, ih]
    let st := hkdfExpandLoopState384 prk info L idx
    let ti := hmacSha384 prk (st.2 ++ info ++ [UInt8.ofNat (idx + 1)])
    have htiLen : ti.length = 48 := hmacSha384_length _ _
    change st.1 ++ (ti ++ hkdfExpandBlocks384 prk info rem (idx + 1 + 1) ti).take (L - 48 * idx) =
      (st.1 ++ ti.take (min 48 (L - 48 * idx))) ++
        (hkdfExpandBlocks384 prk info rem (idx + 1 + 1) ti).take (L - 48 * (idx + 1))
    rw [List.append_assoc]
    congr 1
    rw [List.take_append, htiLen, show L - 48 * idx - 48 = L - 48 * (idx + 1) by omega]
    by_cases hle48 : L - 48 * idx ≤ 48
    · rw [Nat.min_eq_right hle48]
    · rw [Nat.min_eq_left (by omega), List.take_of_length_le (by omega : ti.length ≤ 48),
        List.take_of_length_le (by omega : ti.length ≤ L - 48 * idx)]

/-- Forward loop equivalence: after `nBlocks = (L + 47) / 48` iterations,
`(hkdfExpandLoopState384 prk info L nBlocks).1` equals `hkdfExpandSha384 prk info L`. -/
theorem hkdfExpandLoopState384_eq_hkdfExpandSha384 (prk info : List UInt8) (L : Nat) :
    (hkdfExpandLoopState384 prk info L ((L + 47) / 48)).1 =
      hkdfExpandSha384 prk info L := by
  let nBlocks := (L + 47) / 48
  have h := hkdfExpandBlocks384_split prk info nBlocks 0 L (by omega)
  dsimp only [hkdfExpandSha384]
  rw [show nBlocks + 0 = nBlocks by omega] at h
  simpa [hkdfExpandBlocks384] using h.symm

/-- RFC 5869 one-shot `HKDF-SHA384(salt, IKM, info, L) -> OKM`. -/
def hkdfSha384 (salt ikm info : List UInt8) (L : Nat) : List UInt8 :=
  hkdfExpandSha384 (hkdfExtractSha384 salt ikm) info L

theorem hkdfSha384_length (salt ikm info : List UInt8) (L : Nat)
    (hL : L ≤ hkdfMaxOkmBytes384) :
    (hkdfSha384 salt ikm info L).length = L :=
  hkdfExpandSha384_length _ _ L hL

/-! ## 4. Official NIST FIPS 180-4, RFC 4231, & RFC 5869 Test Vectors (`<= std3`) -/

/-- Official NIST FIPS 180-4 SHA-384 Vector 1: `""` (empty message). -/
def nistSha384EmptyExpected : List UInt8 :=
  hexToBytes
    ("38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da" ++
     "274edebfe76f65fbd51ad2f14898b95b")

/-- Official NIST FIPS 180-4 SHA-384 Vector 2: `"abc"`. -/
def nistSha384AbcMsg : List UInt8 := asciiBytes "abc"

def nistSha384AbcExpected : List UInt8 :=
  hexToBytes
    ("cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed" ++
     "8086072ba1e7cc2358baeca134c825a7")

/-- Official NIST FIPS 180-4 SHA-384 Vector 3: 112-byte 2-block boundary message. -/
def nistSha384TwoBlockMsg : List UInt8 :=
  asciiBytes
    ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
     "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")

def nistSha384TwoBlockExpected : List UInt8 :=
  hexToBytes
    ("09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712" ++
     "fcc7c71a557e2db966c3e9fa91746039")

/-- Official RFC 4231 HMAC-SHA384 Test Case 1 (`20`-byte `0x0b` key, `"Hi There"`). -/
def rfc4231Tc1Key : List UInt8 := List.replicate 20 0x0b
def rfc4231Tc1Msg : List UInt8 := asciiBytes "Hi There"
def rfc4231Tc1Expected : List UInt8 :=
  hexToBytes
    ("afd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59c" ++
     "faea9ea9076ede7f4af152e8b2fa9cb6")

/-- Official RFC 4231 HMAC-SHA384 Test Case 2 (`"Jefe"`, `"what do ya want for nothing?"`). -/
def rfc4231Tc2Key : List UInt8 := asciiBytes "Jefe"
def rfc4231Tc2Msg : List UInt8 := asciiBytes "what do ya want for nothing?"
def rfc4231Tc2Expected : List UInt8 :=
  hexToBytes
    ("af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e" ++
     "8e2240ca5e69e2c78b3239ecfab21649")

/-- Official RFC 4231 HMAC-SHA384 Test Case 3 (`20 × 0xaa`, `50 × 0xdd`). -/
def rfc4231Tc3Key : List UInt8 := List.replicate 20 0xaa
def rfc4231Tc3Msg : List UInt8 := List.replicate 50 0xdd
def rfc4231Tc3Expected : List UInt8 :=
  hexToBytes
    ("88062608d3e6ad8a0aa2ace014c8a86f0aa635d947ac9febe83ef4e55966144b" ++
     "2a5ab39dc13814b94e3ab6e101a34f27")

/-- Official RFC 4231 HMAC-SHA384 Test Case 4 (`0x01..0x19`, `50 × 0xcd`). -/
def rfc4231Tc4Key : List UInt8 := (List.range 25).map fun i => UInt8.ofNat (i + 1)
def rfc4231Tc4Msg : List UInt8 := List.replicate 50 0xcd
def rfc4231Tc4Expected : List UInt8 :=
  hexToBytes
    ("3e8a69b7783c25851933ab6290af6ca77a9981480850009cc5577c6e1f573b4e" ++
     "6801dd23c4a7d679ccf8a386c674cffb")

/-- Official RFC 4231 HMAC-SHA384 Test Case 6 (`131 × 0xaa` key > `128` B block size). -/
def rfc4231Tc6Key : List UInt8 := List.replicate 131 0xaa
def rfc4231Tc6Msg : List UInt8 :=
  asciiBytes "Test Using Larger Than Block-Size Key - Hash Key First"
def rfc4231Tc6Expected : List UInt8 :=
  hexToBytes
    ("4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c6" ++
     "0c2ef6ab4030fe8296248df163f44952")

/-- Official RFC 4231 HMAC-SHA384 Test Case 7 (`131 × 0xaa` key > `128` B, `152`-byte msg). -/
def rfc4231Tc7Key : List UInt8 := List.replicate 131 0xaa
def rfc4231Tc7Msg : List UInt8 :=
  asciiBytes
    ("This is a test using a larger than block-size key and a larger " ++
     "than block-size data. The key needs to be hashed before being " ++
     "used by the HMAC algorithm.")
def rfc4231Tc7Expected : List UInt8 :=
  hexToBytes
    ("6617178e941f020d351e2f254e8fd32c602420feb0b8fb9adccebb82461e99c5" ++
     "a678cc31e799176d3860e6110c46523e")

/-- RFC 5869 HKDF-SHA384 Test Case 1 (`22 × 0x0b` IKM, `0x00..0x0c` salt, `0xf0..0xf9` info). -/
def rfc5869Tc1Salt : List UInt8 := (List.range 13).map UInt8.ofNat
def rfc5869Tc1Ikm : List UInt8 := List.replicate 22 0x0b
def rfc5869Tc1Info : List UInt8 := (List.range 10).map fun i => UInt8.ofNat (0xf0 + i)
def rfc5869Tc1PrkExpected : List UInt8 :=
  hexToBytes
    ("704b39990779ce1dc548052c7dc39f303570dd13fb39f7acc564680bef80e8de" ++
     "c70ee9a7e1f3e293ef68eceb072a5ade")
def rfc5869Tc1Okm42Expected : List UInt8 :=
  hexToBytes
    ("9b5097a86038b805309076a44b3a9f38063e25b516dcbf369f394cfab43685f7" ++
     "48b6457763e4f0204fc5")
def rfc5869Tc1Okm64Expected : List UInt8 :=
  hexToBytes
    ("9b5097a86038b805309076a44b3a9f38063e25b516dcbf369f394cfab43685f7" ++
     "48b6457763e4f0204fc5d95d1da3e62587b22eb8943d0fab6bb631a2fe9df1a6")

/-- RFC 5869 HKDF-SHA384 Test Case 2 (80-byte IKM/salt/info, `L = 82` multi-block OKM). -/
def rfc5869Tc2Salt : List UInt8 := (List.range 80).map fun i => UInt8.ofNat (0x60 + i)
def rfc5869Tc2Ikm : List UInt8 := (List.range 80).map UInt8.ofNat
def rfc5869Tc2Info : List UInt8 := (List.range 80).map fun i => UInt8.ofNat (0xb0 + i)
def rfc5869Tc2PrkExpected : List UInt8 :=
  hexToBytes
    ("b319f6831dff9314efb643baa29263b30e4a8d779fe31e9c901efd7de737c85b" ++
     "62e676d4dc87b0895c6a7dc97b52cebb")
def rfc5869Tc2Okm82Expected : List UInt8 :=
  hexToBytes
    ("484ca052b8cc724fd1c4ec64d57b4e818c7e25a8e0f4569ed72a6a05fe0649ee" ++
     "bf69f8d5c832856bf4e4fbc17967d54975324a94987f7f41835817d8994fdbd6" ++
     "f4c09c5500dca24a56222fea53d8967a8b2e")

/-- RFC 5869 HKDF-SHA384 Test Case 3 (empty salt `[]`, empty info `[]`, `L = 42` & `L = 64`). -/
def rfc5869Tc3PrkExpected : List UInt8 :=
  hexToBytes
    ("10e40cf072a4c5626e43dd22c1cf727d4bb140975c9ad0cbc8e45b40068f8f0b" ++
     "a57cdb598af9dfa6963a96899af047e5")
def rfc5869Tc3Okm42Expected : List UInt8 :=
  hexToBytes
    ("c8c96e710f89b0d7990bca68bcdec8cf854062e54c73a7abc743fade9b242daa" ++
     "cc1cea5670415b52849c")
def rfc5869Tc3Okm64Expected : List UInt8 :=
  hexToBytes
    ("c8c96e710f89b0d7990bca68bcdec8cf854062e54c73a7abc743fade9b242daa" ++
     "cc1cea5670415b52849c97c4e787c1f2130fdaaed2efee2fd43ab373b705464f")

end

#guard sha384 [] == nistSha384EmptyExpected
#guard sha384 nistSha384AbcMsg == nistSha384AbcExpected
#guard sha384 nistSha384TwoBlockMsg == nistSha384TwoBlockExpected

#guard hmacSha384 rfc4231Tc1Key rfc4231Tc1Msg == rfc4231Tc1Expected
#guard hmacSha384 rfc4231Tc2Key rfc4231Tc2Msg == rfc4231Tc2Expected
#guard hmacSha384 rfc4231Tc3Key rfc4231Tc3Msg == rfc4231Tc3Expected
#guard hmacSha384 rfc4231Tc4Key rfc4231Tc4Msg == rfc4231Tc4Expected
#guard hmacSha384 rfc4231Tc6Key rfc4231Tc6Msg == rfc4231Tc6Expected
#guard hmacSha384 rfc4231Tc7Key rfc4231Tc7Msg == rfc4231Tc7Expected

#guard hkdfExtractSha384 rfc5869Tc1Salt rfc5869Tc1Ikm == rfc5869Tc1PrkExpected
#guard hkdfSha384 rfc5869Tc1Salt rfc5869Tc1Ikm rfc5869Tc1Info 42 == rfc5869Tc1Okm42Expected
#guard hkdfSha384 rfc5869Tc1Salt rfc5869Tc1Ikm rfc5869Tc1Info 64 == rfc5869Tc1Okm64Expected

#guard hkdfExtractSha384 rfc5869Tc2Salt rfc5869Tc2Ikm == rfc5869Tc2PrkExpected
#guard hkdfSha384 rfc5869Tc2Salt rfc5869Tc2Ikm rfc5869Tc2Info 82 == rfc5869Tc2Okm82Expected

#guard hkdfExtractSha384 [] rfc5869Tc1Ikm == rfc5869Tc3PrkExpected
#guard hkdfSha384 [] rfc5869Tc1Ikm [] 42 == rfc5869Tc3Okm42Expected
#guard hkdfSha384 [] rfc5869Tc1Ikm [] 64 == rfc5869Tc3Okm64Expected

end LeanQbe.T.Examples.Crypto.Sha384.Spec
