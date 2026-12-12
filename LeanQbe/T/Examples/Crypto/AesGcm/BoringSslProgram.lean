/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Crypto.AesGcm.Program
meta import LeanQbe.T.Examples.Crypto.AesGcm.Spec
meta import LeanQbe.T.Examples.Crypto.AesBitsliced.Spec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# BoringSSL-Fidelity In-Place-Safe Constant-Time AES-GCM (`AesGcm.BoringSslProgram`)

Matches BoringSSL `crypto/fipsmodule/cipher/aead.cc.inc` (`check_alias`, early-error output
zeroization, `nonce_len == 12`, variable `tag_len ∈ {1..16}`) and eliminates the P0 in-place
`out == in` tag-clobber bug via private `Expr.stackalloc` workspace (`944` B / `1200` B):

1. **Pure Specification**:
   - `gcmCheckAliasB` with exact overflow-safe disjoint / in-place / partial-overlap lemmas and
     `by decide` KATs (`kat_checkAlias_cases`).
   - `aesGcmSealVarTag`, `aesGcmOpenVarTag` with roundtrip, tamper rejection, `tagLen = 16`
     equivalence to `aes{128,256}GcmSealBytes` / `aes{128,256}GcmOpen`, and `#guard` NIST SP
     800-38D TC4 & TC16 KATs for `tagLen ∈ {16, 12, 4, 1}`.
   - `aes128GcmBsslCfg` (`52` B) and `aes256GcmBsslCfg` (`68` B) config serializers.
2. **DOIT-Safe PHOAS `tqbe` IR (`≤ 6` register args)**:
   - `gcmCheckAliasFn` (`$gcm_check_alias`, branchless `select`/`cmp`),
   - `gcmCtEqNFn` (`$gcm_ct_eq_n`, branchless on tag bytes),
   - `gcmCopyBytesFn` (`$gcm_copy_bytes`),
   - `aes128GcmBsslSealFn`, `aes128GcmBsslOpenFn`, `aes256GcmBsslSealFn`, `aes256GcmBsslOpenFn`,
   - `aes128GcmInplaceOpenEntryFn`, `aes256GcmInplaceOpenEntryFn`.
3. **Closed Module & Static Checks**:
   `aesGcmBsslFns`, `aesGcmBsslMod`, `aesGcmBsslMod_checkAcyclic`, `aesGcmBsslMod_doitSafe`,
   and `Fn.Wf` for all `9` new functions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.AesGcm

open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.AesBitsliced

/-! ## 1. Pure Mathematical Specification -/

/-- Exact overflow-safe BoringSSL `check_alias` (`crypto/fipsmodule/cipher/aead.cc.inc`):
allows exact in-place (`inPtr == outPtr`), empty buffers (`inLen == 0` or `outLen == 0`), and
non-overlapping ranges; rejects partial overlap. -/
@[expose] public def gcmCheckAliasB (inPtr inLen outPtr outLen : BitVec 64) : Bool :=
  if inPtr == outPtr || inLen == 0#64 || outLen == 0#64 then
    true
  else if inPtr.ult outPtr then
    inLen.ule (outPtr - inPtr)
  else
    outLen.ule (inPtr - outPtr)

public theorem gcmCheckAliasB_same (p n m : BitVec 64) :
    gcmCheckAliasB p n p m = true := by
  simp [gcmCheckAliasB]

public theorem gcmCheckAliasB_disjoint_lt {inPtr inLen outPtr outLen : BitVec 64}
    (h : inPtr.toNat + inLen.toNat ≤ outPtr.toNat) :
    gcmCheckAliasB inPtr inLen outPtr outLen = true := by
  unfold gcmCheckAliasB
  by_cases htriv : (inPtr == outPtr || inLen == 0#64 || outLen == 0#64) = true
  · simp [htriv]
  · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
    have hne : inPtr ≠ outPtr := by
      intro heq; subst heq; simp at htriv
    have hin : inLen ≠ 0#64 := by
      intro heq; subst heq; simp at htriv
    have hinPos : 0 < inLen.toNat :=
      Nat.pos_of_ne_zero fun h0 => hin (BitVec.eq_of_toNat_eq (by simp [h0]))
    have hlt : inPtr.toNat < outPtr.toNat := by omega
    have hult : inPtr.ult outPtr = true := BitVec.ult_iff_toNat_lt.mpr hlt
    simp only [hult, ↓reduceIte, BitVec.ule_iff_toNat_le, BitVec.toNat_sub]
    have hbound : outPtr.toNat < 2 ^ 64 := outPtr.isLt
    have hsub : (2 ^ 64 - inPtr.toNat + outPtr.toNat) % 2 ^ 64 = outPtr.toNat - inPtr.toNat := by
      have : 2 ^ 64 - inPtr.toNat + outPtr.toNat = 2 ^ 64 + (outPtr.toNat - inPtr.toNat) := by
        omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega

public theorem gcmCheckAliasB_disjoint_gt {inPtr inLen outPtr outLen : BitVec 64}
    (h : outPtr.toNat + outLen.toNat ≤ inPtr.toNat) :
    gcmCheckAliasB inPtr inLen outPtr outLen = true := by
  unfold gcmCheckAliasB
  by_cases htriv : (inPtr == outPtr || inLen == 0#64 || outLen == 0#64) = true
  · simp [htriv]
  · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
    have hout : outLen ≠ 0#64 := by
      intro heq; subst heq; simp at htriv
    have houtPos : 0 < outLen.toNat :=
      Nat.pos_of_ne_zero fun h0 => hout (BitVec.eq_of_toNat_eq (by simp [h0]))
    have hgt : outPtr.toNat < inPtr.toNat := by omega
    have hult : inPtr.ult outPtr = false := by
      cases hu : inPtr.ult outPtr with
      | false => rfl
      | true => have := BitVec.ult_iff_toNat_lt.mp hu; omega
    rw [hult]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ule_iff_toNat_le, BitVec.toNat_sub]
    have hbound : inPtr.toNat < 2 ^ 64 := inPtr.isLt
    have hsub : (2 ^ 64 - outPtr.toNat + inPtr.toNat) % 2 ^ 64 = inPtr.toNat - outPtr.toNat := by
      have : 2 ^ 64 - outPtr.toNat + inPtr.toNat = 2 ^ 64 + (inPtr.toNat - outPtr.toNat) := by
        omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega

public theorem gcmCheckAliasB_partial_overlap {inPtr inLen outPtr outLen : BitVec 64}
    (hne : inPtr ≠ outPtr) (hin : inLen ≠ 0#64) (hout : outLen ≠ 0#64)
    (hov : (inPtr.toNat < outPtr.toNat ∧ outPtr.toNat < inPtr.toNat + inLen.toNat) ∨
           (outPtr.toNat < inPtr.toNat ∧ inPtr.toNat < outPtr.toNat + outLen.toNat)) :
    gcmCheckAliasB inPtr inLen outPtr outLen = false := by
  unfold gcmCheckAliasB
  have h1 : (inPtr == outPtr) = false := beq_false_of_ne hne
  have h2 : (inLen == 0#64) = false := beq_false_of_ne hin
  have h3 : (outLen == 0#64) = false := beq_false_of_ne hout
  simp only [h1, h2, h3, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rcases hov with ⟨hlt, hlt2⟩ | ⟨hgt, hgt2⟩
  · have hult : inPtr.ult outPtr = true := BitVec.ult_iff_toNat_lt.mpr hlt
    simp only [hult, ↓reduceIte]
    cases hule : inLen.ule (outPtr - inPtr) with
    | false => rfl
    | true =>
      have hle := BitVec.ule_iff_toNat_le.mp hule
      rw [BitVec.toNat_sub] at hle
      have hbound : outPtr.toNat < 2 ^ 64 := outPtr.isLt
      have hsub : (2 ^ 64 - inPtr.toNat + outPtr.toNat) % 2 ^ 64 =
          outPtr.toNat - inPtr.toNat := by
        have : 2 ^ 64 - inPtr.toNat + outPtr.toNat = 2 ^ 64 + (outPtr.toNat - inPtr.toNat) := by
          omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  · have hult : inPtr.ult outPtr = false := by
      cases hu : inPtr.ult outPtr with
      | false => rfl
      | true => have := BitVec.ult_iff_toNat_lt.mp hu; omega
    rw [hult]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hule : outLen.ule (inPtr - outPtr) with
    | false => rfl
    | true =>
      have hle := BitVec.ule_iff_toNat_le.mp hule
      rw [BitVec.toNat_sub] at hle
      have hbound : inPtr.toNat < 2 ^ 64 := inPtr.isLt
      have hsub : (2 ^ 64 - outPtr.toNat + inPtr.toNat) % 2 ^ 64 =
          inPtr.toNat - outPtr.toNat := by
        have : 2 ^ 64 - outPtr.toNat + inPtr.toNat = 2 ^ 64 + (inPtr.toNat - outPtr.toNat) := by
          omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Key expansion helper dispatching AES-128 (`false`) vs AES-256 (`true`). -/
@[expose] public def aesGcmExpandKey (is256 : Bool) (key : List UInt8) : List AesBlock :=
  if is256 then
    expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩
  else
    expandKey128 (AesBlock.ofBytes key)

/-- Variable-tag AES-GCM seal (`tagLen ∈ {1..16}`): returns `ct ++ tag16.take tagLen`. -/
@[expose] public def aesGcmSealVarTag (is256 : Bool) (key iv12 aad pt : List UInt8)
    (tagLen : Nat) : List UInt8 :=
  let (ct, tag16) :=
    if is256 then aes256GcmSeal key iv12 aad pt else aes128GcmSeal key iv12 aad pt
  ct ++ tag16.take tagLen

/-- Variable-tag AES-GCM open (`tagLen ∈ {1..16}`): returns `some pt` iff
`tag.length == tagLen` and `tag == (gcmTagWithRks ...).take tagLen`, else `none`. -/
@[expose] public def aesGcmOpenVarTag (is256 : Bool) (key iv12 aad ct tag : List UInt8)
    (tagLen : Nat) : Option (List UInt8) :=
  let rks := aesGcmExpandKey is256 key
  let expectedTag := (gcmTagWithRks rks iv12 aad ct).take tagLen
  if tag.length == tagLen && tag == expectedTag then
    some (gctrWithRks rks iv12 2#32 ct)
  else
    none

public theorem aesGcmSealVarTag_length (is256 : Bool) (key iv12 aad pt : List UInt8)
    (tagLen : Nat) (htag : tagLen ≤ 16) :
    (aesGcmSealVarTag is256 key iv12 aad pt tagLen).length = pt.length + tagLen := by
  cases is256 <;>
    simp [aesGcmSealVarTag, aes128GcmSeal, aes256GcmSeal, gctrWithRks_length,
      gcmTagWithRks_length, Nat.min_eq_left htag]

public theorem aesGcmOpenVarTag_seal (is256 : Bool) (key iv12 aad pt : List UInt8)
    (tagLen : Nat) (htag : tagLen ≤ 16) :
    let sealed := aesGcmSealVarTag is256 key iv12 aad pt tagLen
    aesGcmOpenVarTag is256 key iv12 aad (sealed.take pt.length) (sealed.drop pt.length) tagLen =
      some pt := by
  cases is256
  · simp only [aesGcmSealVarTag, aesGcmOpenVarTag, aesGcmExpandKey, aes128GcmSeal,
      Bool.false_eq_true, ↓reduceIte]
    have hct : (gctrWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 2#32 pt).length =
        pt.length := gctrWithRks_length _ _ _ _
    have htk : (gctrWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 2#32 pt ++
        (gcmTagWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 aad
          (gctrWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 2#32 pt)).take tagLen).take
        pt.length = gctrWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 2#32 pt := by
      rw [← hct, List.take_left]
    have hdr : (gctrWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 2#32 pt ++
        (gcmTagWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 aad
          (gctrWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 2#32 pt)).take tagLen).drop
        pt.length =
        (gcmTagWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 aad
          (gctrWithRks (expandKey128 (AesBlock.ofBytes key)) iv12 2#32 pt)).take tagLen := by
      rw [← hct, List.drop_left]
    rw [htk, hdr, List.length_take, gcmTagWithRks_length, Nat.min_eq_left htag]
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, gctrWithRks_involutive]
  · simp only [aesGcmSealVarTag, aesGcmOpenVarTag, aesGcmExpandKey, aes256GcmSeal, ↓reduceIte]
    have hct :
        (gctrWithRks
          (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
          iv12 2#32 pt).length = pt.length := gctrWithRks_length _ _ _ _
    have htk :
        (gctrWithRks
            (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
            iv12 2#32 pt ++
          (gcmTagWithRks
            (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
            iv12 aad
            (gctrWithRks
              (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
              iv12 2#32 pt)).take tagLen).take pt.length =
        gctrWithRks
          (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
          iv12 2#32 pt := by
      rw [← hct, List.take_left]
    have hdr :
        (gctrWithRks
            (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
            iv12 2#32 pt ++
          (gcmTagWithRks
            (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
            iv12 aad
            (gctrWithRks
              (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
              iv12 2#32 pt)).take tagLen).drop pt.length =
        (gcmTagWithRks
          (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
          iv12 aad
          (gctrWithRks
            (expandKey256 ⟨AesBlock.ofBytes (key.take 16), AesBlock.ofBytes (key.drop 16)⟩)
            iv12 2#32 pt)).take tagLen := by
      rw [← hct, List.drop_left]
    rw [htk, hdr, List.length_take, gcmTagWithRks_length, Nat.min_eq_left htag]
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, gctrWithRks_involutive]

public theorem aesGcmOpenVarTag_tamper (is256 : Bool) (key iv12 aad ct tag : List UInt8)
    (tagLen : Nat)
    (hne : tag.length ≠ tagLen ∨
      tag ≠ (gcmTagWithRks (aesGcmExpandKey is256 key) iv12 aad ct).take tagLen) :
    aesGcmOpenVarTag is256 key iv12 aad ct tag tagLen = none := by
  dsimp only [aesGcmOpenVarTag]
  have hfalse :
      (tag.length == tagLen &&
        tag == (gcmTagWithRks (aesGcmExpandKey is256 key) iv12 aad ct).take tagLen) = false := by
    rcases hne with hlen | htag
    · rw [beq_false_of_ne hlen, Bool.false_and]
    · rw [beq_false_of_ne htag, Bool.and_false]
  rw [hfalse]
  rfl

public theorem aesGcmSealVarTag_128_eq_16 (key16 iv12 aad pt : List UInt8) :
    aesGcmSealVarTag false key16 iv12 aad pt 16 = aes128GcmSealBytes key16 iv12 aad pt := by
  simp only [aesGcmSealVarTag, aes128GcmSealBytes, aes128GcmSeal, Bool.false_eq_true, ↓reduceIte]
  rw [List.take_of_length_le (l := gcmTagWithRks _ _ _ _)
    (by rw [gcmTagWithRks_length]; exact Nat.le_refl 16)]

public theorem aesGcmSealVarTag_256_eq_16 (key32 iv12 aad pt : List UInt8) :
    aesGcmSealVarTag true key32 iv12 aad pt 16 = aes256GcmSealBytes key32 iv12 aad pt := by
  simp only [aesGcmSealVarTag, aes256GcmSealBytes, aes256GcmSeal, ↓reduceIte]
  rw [List.take_of_length_le (l := gcmTagWithRks _ _ _ _)
    (by rw [gcmTagWithRks_length]; exact Nat.le_refl 16)]

public theorem aesGcmOpenVarTag_128_eq_16 (key16 iv12 aad ct tag16 : List UInt8) :
    aesGcmOpenVarTag false key16 iv12 aad ct tag16 16 =
      aes128GcmOpen key16 iv12 aad ct tag16 := by
  simp only [aesGcmOpenVarTag, aesGcmExpandKey, aes128GcmOpen, Bool.false_eq_true, ↓reduceIte]
  rw [List.take_of_length_le (l := gcmTagWithRks _ _ _ _)
    (by rw [gcmTagWithRks_length]; exact Nat.le_refl 16)]
  cases h : tag16 == gcmTagWithRks (expandKey128 (AesBlock.ofBytes key16)) iv12 aad ct with
  | false => simp
  | true =>
    have heq := eq_of_beq h
    have hlen : tag16.length = 16 := by rw [heq, gcmTagWithRks_length]
    simp [hlen]

public theorem aesGcmOpenVarTag_256_eq_16 (key32 iv12 aad ct tag16 : List UInt8) :
    aesGcmOpenVarTag true key32 iv12 aad ct tag16 16 =
      aes256GcmOpen key32 iv12 aad ct tag16 := by
  simp only [aesGcmOpenVarTag, aesGcmExpandKey, aes256GcmOpen, ↓reduceIte]
  rw [List.take_of_length_le (l := gcmTagWithRks _ _ _ _)
    (by rw [gcmTagWithRks_length]; exact Nat.le_refl 16)]
  let k : Aes256Key := ⟨AesBlock.ofBytes (key32.take 16), AesBlock.ofBytes (key32.drop 16)⟩
  cases h : tag16 == gcmTagWithRks (expandKey256 k) iv12 aad ct with
  | false => simp
  | true =>
    have heq := eq_of_beq h
    have hlen : tag16.length = 16 := by rw [heq, gcmTagWithRks_length]
    simp [hlen]

/-! ### Kernel-Checked `check_alias` KATs (`by decide`) -/

public theorem kat_checkAlias_cases :
    gcmCheckAliasB 0x1000#64 64#64 0x1000#64 64#64 = true ∧
    gcmCheckAliasB 0x1000#64 64#64 0x1040#64 64#64 = true ∧
    gcmCheckAliasB 0x1040#64 64#64 0x1000#64 64#64 = true ∧
    gcmCheckAliasB 0x1000#64 64#64 0x1010#64 64#64 = false ∧
    gcmCheckAliasB 0x1010#64 64#64 0x1000#64 64#64 = false ∧
    gcmCheckAliasB 0x1000#64 0#64 0x1010#64 64#64 = true ∧
    gcmCheckAliasB 0x1000#64 64#64 0x1010#64 0#64 = true := by
  decide

/-! ### BoringSSL Config Buffer Serialization (`52` B / `68` B) -/

/-- Serialize `n` into `8` little-endian bytes (`n mod 2^64`). -/
@[expose] public def u64ToLEBytes (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n >>> 8) % 256)
  , UInt8.ofNat ((n >>> 16) % 256)
  , UInt8.ofNat ((n >>> 24) % 256)
  , UInt8.ofNat ((n >>> 32) % 256)
  , UInt8.ofNat ((n >>> 40) % 256)
  , UInt8.ofNat ((n >>> 48) % 256)
  , UInt8.ofNat ((n >>> 56) % 256) ]

/-- `52`-byte BoringSSL AES-128-GCM config buffer:
`key16 || iv12 || le64(nonceLen) || le64(tagLen) || le64(maxOutLen)`. -/
@[expose] public def aes128GcmBsslCfg (key16 iv12 : List UInt8)
    (nonceLen tagLen maxOutLen : Nat) : List UInt8 :=
  key16 ++ iv12 ++ u64ToLEBytes nonceLen ++ u64ToLEBytes tagLen ++ u64ToLEBytes maxOutLen

/-- `68`-byte BoringSSL AES-256-GCM config buffer:
`key32 || iv12 || le64(nonceLen) || le64(tagLen) || le64(maxOutLen)`. -/
@[expose] public def aes256GcmBsslCfg (key32 iv12 : List UInt8)
    (nonceLen tagLen maxOutLen : Nat) : List UInt8 :=
  key32 ++ iv12 ++ u64ToLEBytes nonceLen ++ u64ToLEBytes tagLen ++ u64ToLEBytes maxOutLen

public theorem u64ToLEBytes_length (n : Nat) : (u64ToLEBytes n).length = 8 := rfl

public theorem aes128GcmBsslCfg_length {key16 iv12 : List UInt8}
    (hk : key16.length = 16) (hiv : iv12.length = 12) (nonceLen tagLen maxOutLen : Nat) :
    (aes128GcmBsslCfg key16 iv12 nonceLen tagLen maxOutLen).length = 52 := by
  simp [aes128GcmBsslCfg, hk, hiv, u64ToLEBytes_length]

public theorem aes256GcmBsslCfg_length {key32 iv12 : List UInt8}
    (hk : key32.length = 32) (hiv : iv12.length = 12) (nonceLen tagLen maxOutLen : Nat) :
    (aes256GcmBsslCfg key32 iv12 nonceLen tagLen maxOutLen).length = 68 := by
  simp [aes256GcmBsslCfg, hk, hiv, u64ToLEBytes_length]

/-! ## 2. DOIT-Safe PHOAS `tqbe` IR Functions (`≤ 6` Register Args) -/

/-- `gcm_check_alias(in_p, in_len, out_p, out_len) -> l`: branchless (`0` branches)
overflow-safe BoringSSL `check_alias` returning `1` iff `gcmCheckAliasB` holds, else `0`. -/
@[expose] public def gcmCheckAliasBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%in_p:l, %in_len:l, %out_p:l, %out_len:l) -> l {
    %same:b = ceql %in_p, %out_p
    %in_z:b = ceql %in_len, 0
    %out_z:b = ceql %out_len, 0
    %in_lt:b = cultl %in_p, %out_p
    %d_lt:l = sub %out_p, %in_p
    %d_gt:l = sub %in_p, %out_p
    %ok_lt:b = culel %in_len, %d_lt
    %ok_gt:b = culel %out_len, %d_gt
    %r_lt:l = select %ok_lt, 1, 0
    %r_gt:l = select %ok_gt, 1, 0
    %r_disj:l = select %in_lt, %r_lt, %r_gt
    %r1:l = select %out_z, 1, %r_disj
    %r2:l = select %in_z, 1, %r1
    %res:l = select %same, 1, %r2
    ret %res
  }

@[expose] public def gcmCheckAliasFn : Fn :=
  ⟨"gcm_check_alias", [i64, i64, i64, i64], [i64], gcmCheckAliasBody⟩

/-- `gcm_ct_eq_n(pa, pb, n) -> l`: constant-time `n`-byte equality (`1 ≤ n ≤ 16`; `0` branches
on data bytes), returning `1` iff `pa[0..n) == pb[0..n)` and `0` otherwise. -/
@[expose] public def gcmCtEqNBody : Func [i64, i64, i64] [i64] :=
  tqbe(%pa:l, %pb:l, %n:l) -> l {
    %empty:b = ceql %n, 0
    jnz %empty, { ret 1 }, {
      loop @lp(%i:l = 0, %diff:l = 0) -> @done(%fdiff:l) {
        %pai:l = add %pa, %i
        %pbi:l = add %pb, %i
        %a:i8 = load %pai
        %b:i8 = load %pbi
        %x:i8 = xor %a, %b
        %xl:l = zext %x
        %diff1:l = or %diff, %xl
        %i1:l = add %i, 1
        %more:b = cultl %i1, %n
        jnz %more, continue @lp(%i1, %diff1), break @done(%diff1)
      }
      %eq:b = ceql %fdiff, 0
      %res:l = select %eq, 1, 0
      ret %res
    }
  }

@[expose] public def gcmCtEqNFn : Fn :=
  ⟨"gcm_ct_eq_n", [i64, i64, i64], [i64], gcmCtEqNBody⟩

/-- `gcm_copy_bytes(dst, src, len)`: byte-by-byte forward copy from `src[0..len)` to
`dst[0..len)` (handles `len == 0`). -/
@[expose] public def gcmCopyBytesBody : Func [i64, i64, i64] [] :=
  tqbe(%dst:l, %src:l, %len:l) -> () {
    %empty:b = ceql %len, 0
    jnz %empty, { ret }, {
      loop @lp(%i:l = 0) -> @done() {
        %sp:l = add %src, %i
        %dp:l = add %dst, %i
        %b:i8 = load %sp
        store %b, %dp
        %i1:l = add %i, 1
        %more:b = cultl %i1, %len
        jnz %more, continue @lp(%i1), break @done()
      }
      ret
    }
  }

@[expose] public def gcmCopyBytesFn : Fn :=
  ⟨"gcm_copy_bytes", [i64, i64, i64], [], gcmCopyBytesBody⟩

/-- Shared parameterized BoringSSL-fidelity seal body for `aes128_gcm_bssl_seal` (`false`)
and `aes256_gcm_bssl_seal` (`true`). Uses private `Expr.stackalloc` workspace (`944`/`1200` B),
enforces `gcm_check_alias`, early-error zeroization, `nonce_len == 12`, `1 ≤ tag_len ≤ 16`,
length limits, and in-place `out == pt` safety. -/
@[expose] public def aesGcmBsslSealBody (is256 : Bool) :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let nonceLenOff : BitVec 64 := if is256 then 44#64 else 28#64
  let tagLenOff : BitVec 64 := if is256 then 52#64 else 36#64
  let maxOutOff : BitVec 64 := if is256 then 60#64 else 44#64
  let rkBytes : BitVec 64 := BitVec.ofNat 64 (if is256 then aes256GcmRkBytes else aes128GcmRkBytes)
  let midRounds : BitVec 64 := if is256 then 13#64 else 9#64
  let workBytesNat : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  let workBytes : BitVec 64 := BitVec.ofNat 64 workBytesNat
  tqbe(%out:l, %cfg:l, %aad:l, %aad_len:l, %pt:l, %pt_len:l) -> l {
    %nl_p:l = add %cfg, imm ⟨nonceLenOff⟩
    %tl_p:l = add %cfg, imm ⟨tagLenOff⟩
    %mo_p:l = add %cfg, imm ⟨maxOutOff⟩
    %nonce_len:l = load %nl_p
    %tag_len:l = load %tl_p
    %max_out_len:l = load %mo_p
    %alias_ok:l = call $gcm_check_alias(%pt, %pt_len, %out, %max_out_len)
    %alias_bad:b = ceql %alias_ok, 0
    jnz %alias_bad, { ret 0 }, {
      @fail_zero() {
        call $gcm_memzero(%out, %max_out_len)
        ret 0
      }
      %nonce_bad:b = cnel %nonce_len, 12
      jnz %nonce_bad, @fail_zero(), {
        %tag_lo:b = cultl %tag_len, 1
        jnz %tag_lo, @fail_zero(), {
          %tag_hi:b = cugtl %tag_len, 16
          jnz %tag_hi, @fail_zero(), {
            %aad_bad:b = cugtl %aad_len, imm ⟨BitVec.ofNat 64 gcmMaxAadBytes⟩
            jnz %aad_bad, @fail_zero(), {
              %pt_bad:b = cugtl %pt_len, imm ⟨BitVec.ofNat 64 gcmMaxPtBytes⟩
              jnz %pt_bad, @fail_zero(), {
                %need_out:l = add %pt_len, %tag_len
                %out_small:b = cugtl %need_out, %max_out_len
                jnz %out_small, @fail_zero(), {
                  ⟨Expr.stackalloc workBytesNat 16 (ts := [i64])
                    (fun ws done =>
                      tqbe {
                        %rk_buf:l = add %ws, 16
                        %iv12:l = add %cfg, imm ⟨ivOff⟩
                        %j0_ws:l = add %rk_buf, imm ⟨rkBytes⟩
                        %tag_ws:l = add %j0_ws, 144
                        use callExpandKeyK(⟨is256⟩, %rk_buf, %cfg)
                        use gcmInitWsK(%iv12, %rk_buf, %j0_ws, %tag_ws, ⟨midRounds⟩)
                        %mr:l = copy imm ⟨midRounds⟩
                        %wb:l = copy imm ⟨workBytes⟩
                        call $gcm_gctr_core(%out, %pt, %pt_len, %rk_buf, %j0_ws, %mr)
                        call $gcm_tag_core(%ws, %tag_ws, %aad, %aad_len, %out, %pt_len)
                        %tag_out:l = add %out, %pt_len
                        call $gcm_copy_bytes(%tag_out, %ws, %tag_len)
                        call $gcm_memzero(%ws, %wb)
                        ⟨Expr.jump done (.imm 1#64, ())⟩
                      })
                    (fun (rc, ()) => Expr.ret (.var rc, ()))⟩
                }
              }
            }
          }
        }
      }
    }
  }

/-- Shared parameterized BoringSSL-fidelity open body for `aes128_gcm_bssl_open` (`false`)
and `aes256_gcm_bssl_open` (`true`). Computes expected tag into private `Expr.stackalloc`
`ws[0..16)` BEFORE calling `gcm_ct_eq_n` and `gcm_gctr_core`, eliminating the P0 in-place
`out == ct_tag` tag-clobber bug; branchlessly masks `out[0..max_out_len)` on reject and wipes
all stack secrets on exit. -/
@[expose] public def aesGcmBsslOpenBody (is256 : Bool) :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let nonceLenOff : BitVec 64 := if is256 then 44#64 else 28#64
  let tagLenOff : BitVec 64 := if is256 then 52#64 else 36#64
  let maxOutOff : BitVec 64 := if is256 then 60#64 else 44#64
  let rkBytes : BitVec 64 := BitVec.ofNat 64 (if is256 then aes256GcmRkBytes else aes128GcmRkBytes)
  let midRounds : BitVec 64 := if is256 then 13#64 else 9#64
  let workBytesNat : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  let workBytes : BitVec 64 := BitVec.ofNat 64 workBytesNat
  tqbe(%out:l, %cfg:l, %aad:l, %aad_len:l, %ct_tag:l, %ct_tag_len:l) -> l {
    %nl_p:l = add %cfg, imm ⟨nonceLenOff⟩
    %tl_p:l = add %cfg, imm ⟨tagLenOff⟩
    %mo_p:l = add %cfg, imm ⟨maxOutOff⟩
    %nonce_len:l = load %nl_p
    %tag_len:l = load %tl_p
    %max_out_len:l = load %mo_p
    %alias_ok:l = call $gcm_check_alias(%ct_tag, %ct_tag_len, %out, %max_out_len)
    %alias_bad:b = ceql %alias_ok, 0
    jnz %alias_bad, { ret 0 }, {
      @fail_zero() {
        call $gcm_memzero(%out, %max_out_len)
        ret 0
      }
      %nonce_bad:b = cnel %nonce_len, 12
      jnz %nonce_bad, @fail_zero(), {
        %tag_lo:b = cultl %tag_len, 1
        jnz %tag_lo, @fail_zero(), {
          %tag_hi:b = cugtl %tag_len, 16
          jnz %tag_hi, @fail_zero(), {
            %too_short:b = cultl %ct_tag_len, %tag_len
            jnz %too_short, @fail_zero(), {
              %ct_len:l = sub %ct_tag_len, %tag_len
              %aad_bad:b = cugtl %aad_len, imm ⟨BitVec.ofNat 64 gcmMaxAadBytes⟩
              jnz %aad_bad, @fail_zero(), {
                %ct_bad:b = cugtl %ct_len, imm ⟨BitVec.ofNat 64 gcmMaxPtBytes⟩
                jnz %ct_bad, @fail_zero(), {
                  %out_small:b = cugtl %ct_len, %max_out_len
                  jnz %out_small, @fail_zero(), {
                    ⟨Expr.stackalloc workBytesNat 16 (ts := [i64])
                      (fun ws done =>
                        tqbe {
                          %tag_in:l = add %ct_tag, %ct_len
                          %rk_buf:l = add %ws, 16
                          %iv12:l = add %cfg, imm ⟨ivOff⟩
                          %j0_ws:l = add %rk_buf, imm ⟨rkBytes⟩
                          %tag_ws:l = add %j0_ws, 144
                          use callExpandKeyK(⟨is256⟩, %rk_buf, %cfg)
                          use gcmInitWsK(%iv12, %rk_buf, %j0_ws, %tag_ws, ⟨midRounds⟩)
                          call $gcm_tag_core(%ws, %tag_ws, %aad, %aad_len, %ct_tag, %ct_len)
                          %ok:l = call $gcm_ct_eq_n(%tag_in, %ws, %tag_len)
                          %mr:l = copy imm ⟨midRounds⟩
                          %wb:l = copy imm ⟨workBytes⟩
                          call $gcm_gctr_core(%out, %ct_tag, %ct_len, %rk_buf, %j0_ws, %mr)
                          %keep:b = ceql %ok, 1
                          call $gcm_ct_mask_bytes(%out, %max_out_len, %keep)
                          call $gcm_memzero(%ws, %wb)
                          ⟨Expr.jump done (.var ok, ())⟩
                        })
                      (fun (rc, ()) => Expr.ret (.var rc, ()))⟩
                  }
                }
              }
            }
          }
        }
      }
    }
  }

@[expose] public def aes128GcmBsslSealBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  aesGcmBsslSealBody false

@[expose] public def aes128GcmBsslSealFn : Fn :=
  ⟨"aes128_gcm_bssl_seal", [i64, i64, i64, i64, i64, i64], [i64], aes128GcmBsslSealBody⟩

@[expose] public def aes128GcmBsslOpenBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  aesGcmBsslOpenBody false

@[expose] public def aes128GcmBsslOpenFn : Fn :=
  ⟨"aes128_gcm_bssl_open", [i64, i64, i64, i64, i64, i64], [i64], aes128GcmBsslOpenBody⟩

@[expose] public def aes256GcmBsslSealBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  aesGcmBsslSealBody true

@[expose] public def aes256GcmBsslSealFn : Fn :=
  ⟨"aes256_gcm_bssl_seal", [i64, i64, i64, i64, i64, i64], [i64], aes256GcmBsslSealBody⟩

@[expose] public def aes256GcmBsslOpenBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  aesGcmBsslOpenBody true

@[expose] public def aes256GcmBsslOpenFn : Fn :=
  ⟨"aes256_gcm_bssl_open", [i64, i64, i64, i64, i64, i64], [i64], aes256GcmBsslOpenBody⟩

/-- Thin 6-arg in-place test harness entry: copies `src_ct_tag[0..ct_tag_len)` into `buf` and
invokes `aes{128,256}_gcm_bssl_open` with exact `out == in == buf`. -/
@[expose] public def aesGcmInplaceOpenEntryBody (is256 : Bool) :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%buf:l, %cfg:l, %aad:l, %aad_len:l, %src_ct_tag:l, %ct_tag_len:l) -> l {
    call $gcm_copy_bytes(%buf, %src_ct_tag, %ct_tag_len)
    ⟨if is256 then
      tqbe {
        %rc:l = call $aes256_gcm_bssl_open(%buf, %cfg, %aad, %aad_len, %buf, %ct_tag_len)
        ret %rc
      }
    else
      tqbe {
        %rc:l = call $aes128_gcm_bssl_open(%buf, %cfg, %aad, %aad_len, %buf, %ct_tag_len)
        ret %rc
      }⟩
  }

@[expose] public def aes128GcmInplaceOpenEntryFn : Fn :=
  ⟨"aes128_gcm_bssl_open_inplace_entry", [i64, i64, i64, i64, i64, i64], [i64],
    aesGcmInplaceOpenEntryBody false⟩

@[expose] public def aes256GcmInplaceOpenEntryFn : Fn :=
  ⟨"aes256_gcm_bssl_open_inplace_entry", [i64, i64, i64, i64, i64, i64], [i64],
    aesGcmInplaceOpenEntryBody true⟩

/-! ## 3. Module Bundle, Acyclicity, DOIT Safety, & Well-Formedness -/

/-- Extended 29-function BoringSSL-fidelity AES-GCM module in strict callee-first order. -/
@[expose] public def aesGcmBsslFns : List Fn :=
  aesGcmFns ++
    [ gcmCheckAliasFn
    , gcmCtEqNFn
    , gcmCopyBytesFn
    , aes128GcmBsslSealFn
    , aes128GcmBsslOpenFn
    , aes256GcmBsslSealFn
    , aes256GcmBsslOpenFn
    , aes128GcmInplaceOpenEntryFn
    , aes256GcmInplaceOpenEntryFn ]

/-- Closed, extern-free, exit-free BoringSSL-fidelity AES-GCM QBE module. -/
@[expose] public def aesGcmBsslMod : Module := ⟨aesGcmBsslFns, [], [], []⟩

public theorem aesGcmBsslMod_checkAcyclic : aesGcmBsslMod.checkAcyclic = true := by
  t_kernel_rfl

public theorem aesGcmBsslMod_doitSafe : aesGcmBsslMod.fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

public theorem gcmCheckAliasFn_wf : gcmCheckAliasFn.Wf := by t_wf_reify
public theorem gcmCtEqNFn_wf : gcmCtEqNFn.Wf := by t_wf_reify
public theorem gcmCopyBytesFn_wf : gcmCopyBytesFn.Wf := by t_wf_reify
public theorem aes128GcmBsslSealFn_wf : aes128GcmBsslSealFn.Wf := by t_wf_reify
public theorem aes128GcmBsslOpenFn_wf : aes128GcmBsslOpenFn.Wf := by t_wf_reify
public theorem aes256GcmBsslSealFn_wf : aes256GcmBsslSealFn.Wf := by t_wf_reify
public theorem aes256GcmBsslOpenFn_wf : aes256GcmBsslOpenFn.Wf := by t_wf_reify
public theorem aes128GcmInplaceOpenEntryFn_wf : aes128GcmInplaceOpenEntryFn.Wf := by t_wf_reify
public theorem aes256GcmInplaceOpenEntryFn_wf : aes256GcmInplaceOpenEntryFn.Wf := by t_wf_reify

end LeanQbe.T.Examples.Crypto.AesGcm

/-! ## 4. Variable-Tag NIST SP 800-38D TC4 & TC16 KATs (`#guard`, Seal + Open + Tamper) -/

section VarTagKatGuards
open LeanQbe.T.Examples.Crypto.AesGcm

#guard aesGcmSealVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt 16 ==
  nistGcmTc4Ct128 ++ nistGcmTc4Tag128
#guard aesGcmOpenVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128
  nistGcmTc4Tag128 16 == some nistGcmTc4Pt
#guard aesGcmOpenVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128
  (tamperTag0 nistGcmTc4Tag128) 16 == none

#guard aesGcmSealVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt 12 ==
  nistGcmTc4Ct128 ++ nistGcmTc4Tag128.take 12
#guard aesGcmOpenVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128
  (nistGcmTc4Tag128.take 12) 12 == some nistGcmTc4Pt
#guard aesGcmOpenVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128
  (tamperTag0 (nistGcmTc4Tag128.take 12)) 12 == none

#guard aesGcmSealVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt 4 ==
  nistGcmTc4Ct128 ++ nistGcmTc4Tag128.take 4
#guard aesGcmOpenVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128
  (nistGcmTc4Tag128.take 4) 4 == some nistGcmTc4Pt
#guard aesGcmOpenVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128
  (tamperTag0 (nistGcmTc4Tag128.take 4)) 4 == none

#guard aesGcmSealVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt 1 ==
  nistGcmTc4Ct128 ++ nistGcmTc4Tag128.take 1
#guard aesGcmOpenVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128
  (nistGcmTc4Tag128.take 1) 1 == some nistGcmTc4Pt
#guard aesGcmOpenVarTag false nistGcmTc3Key128 nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Ct128
  (tamperTag0 (nistGcmTc4Tag128.take 1)) 1 == none

#guard aesGcmSealVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt 16 ==
  nistGcmTc16Ct ++ nistGcmTc16Tag
#guard aesGcmOpenVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct
  nistGcmTc16Tag 16 == some nistGcmTc4Pt
#guard aesGcmOpenVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct
  (tamperTag0 nistGcmTc16Tag) 16 == none

#guard aesGcmSealVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt 12 ==
  nistGcmTc16Ct ++ nistGcmTc16Tag.take 12
#guard aesGcmOpenVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct
  (nistGcmTc16Tag.take 12) 12 == some nistGcmTc4Pt
#guard aesGcmOpenVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct
  (tamperTag0 (nistGcmTc16Tag.take 12)) 12 == none

#guard aesGcmSealVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt 4 ==
  nistGcmTc16Ct ++ nistGcmTc16Tag.take 4
#guard aesGcmOpenVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct
  (nistGcmTc16Tag.take 4) 4 == some nistGcmTc4Pt
#guard aesGcmOpenVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct
  (tamperTag0 (nistGcmTc16Tag.take 4)) 4 == none

#guard aesGcmSealVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc4Pt 1 ==
  nistGcmTc16Ct ++ nistGcmTc16Tag.take 1
#guard aesGcmOpenVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct
  (nistGcmTc16Tag.take 1) 1 == some nistGcmTc4Pt
#guard aesGcmOpenVarTag true nistGcmTc15Key nistGcmTc3Iv nistGcmTc4Aad nistGcmTc16Ct
  (tamperTag0 (nistGcmTc16Tag.take 1)) 1 == none

end VarTagKatGuards
