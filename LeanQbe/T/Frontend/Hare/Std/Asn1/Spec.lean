/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Bytes

/-!
# Strict ITU-T X.690 DER ASN.1 Mathematical Specifications (`Hare.Std.Asn1.Spec`)

Pure ITU-T X.690 §10 strict canonical DER parser & encoder specifications and
canonicality / non-malleability / round-trip proofs (`<= std3`, `0` sorry, `0` unsafe).
-/

set_option autoImplicit false
set_option genSizeOf false

namespace LeanQbe.T.Frontend.Hare.Std.Asn1

open LeanQbe.T.Frontend.Hare.Std.Bytes

@[expose] public section

/-! ## 1. Pure ITU-T X.690 §10 Strict Canonical DER Specifications -/

/-- Tri-state DER parsing outcome matching Hare's `(T | der_invalid | der_truncated)`. -/
inductive DerResult (α : Type) where
  | ok (v : α)
  | invalid
  | truncated
  deriving DecidableEq

/-- Decoded single DER TLV header & payload offsets within the input slice. -/
structure DerTlvSpec where
  tag : UInt8
  valOff : Nat
  valLen : Nat
  nextOff : Nat
  deriving DecidableEq

/-- Decoded DER value span offsets (`valOff`, `valLen`, `nextOff`). -/
structure DerSpanSpec where
  valOff : Nat
  valLen : Nat
  nextOff : Nat
  deriving DecidableEq

/-- Decoded DER BIT STRING offsets (`unusedBits`, `dataOff`, `dataLen`, `nextOff`). -/
structure DerBitStrSpec where
  unusedBits : UInt8
  dataOff : Nat
  dataLen : Nat
  nextOff : Nat
  deriving DecidableEq

/-- Decoded X.509 SPKI public key (`algKind`: `1` = Ed25519 32B, `2` = EC P-256 65B). -/
structure SpkiKeySpec where
  algKind : UInt8
  keyOff : Nat
  keyLen : Nat
  deriving DecidableEq

/-- Big-endian base-256 natural-number fold over a byte slice. -/
noncomputable def foldBeNat (bs : List UInt8) (acc : Nat) : Nat :=
  bs.foldl (fun a b => a * 256 + b.toNat) acc

/-- Big-endian base-256 `UInt64` fold over a byte list. -/
noncomputable def foldBeU64 (bs : List UInt8) (acc : UInt64) : UInt64 :=
  bs.foldl (fun a b => a * 256 + b.toUInt64) acc

/-- Strict canonical X.690 §10.1 definite length encoder (`n < 2^32`). -/
noncomputable def derEncodeLen (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 256 then [0x81, UInt8.ofNat n]
  else if n < 65536 then [0x82, UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]
  else if n < 16777216 then
    [0x83, UInt8.ofNat (n / 65536), UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)]
  else
    [0x84, UInt8.ofNat (n / 16777216), UInt8.ofNat ((n / 65536) % 256),
     UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)]

/-- Strict canonical X.690 DER TLV encoder. -/
noncomputable def derEncodeTlv (tag : UInt8) (val : List UInt8) : List UInt8 :=
  tag :: derEncodeLen val.length ++ val

/-- Pure ITU-T X.690 §10.1 strict canonical DER TLV parser. -/
noncomputable def derNextTlvSpec (bs : List UInt8) : DerResult DerTlvSpec :=
  if h2 : bs.length < 2 then .truncated
  else
    let tag := bs[0]
    if (tag &&& 0x1F) == 0x1F then .invalid
    else
      let b1 := bs[1]
      if b1 < 0x80 then
        let vlen := b1.toNat
        if bs.length - 2 < vlen then .truncated
        else .ok ⟨tag, 2, vlen, 2 + vlen⟩
      else if b1 == 0x80 then .invalid
      else
        let nOct := (b1 &&& 0x7F).toNat
        if hno : nOct == 0 || nOct > 4 then .invalid
        else if hhdr : bs.length < 2 + nOct then .truncated
        else
          have hno' : nOct ≠ 0 ∧ nOct ≤ 4 := by
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hno; omega
          let firstLen := bs[2]'(by omega)
          if firstLen == 0 then .invalid
          else
            let vlen := foldBeNat (subBytes bs 2 (2 + nOct)) 0
            if vlen < 128 then .invalid
            else if bs.length - (2 + nOct) < vlen then .truncated
            else .ok ⟨tag, 2 + nOct, vlen, 2 + nOct + vlen⟩

/-- X.690 §8.3 minimal two's-complement DER INTEGER content predicate. -/
noncomputable def derIntValidBytes (bs : List UInt8) : Bool :=
  bs.casesOn false fun b0 t =>
    t.casesOn true fun b1 _ => !((b0 == 0x00 && b1 < 0x80) || (b0 == 0xFF && b1 ≥ 0x80))

/-- Pure strict DER INTEGER validator (`tag == 0x02`). -/
noncomputable def derValidateIntSpec (bs : List UInt8) : DerResult DerSpanSpec :=
  match derNextTlvSpec bs with
  | .invalid => .invalid
  | .truncated => .truncated
  | .ok t =>
      if t.tag != 0x02 then .invalid
      else if derIntValidBytes (subBytes bs t.valOff (t.valOff + t.valLen)) then
        .ok ⟨t.valOff, t.valLen, t.nextOff⟩
      else .invalid

/-- Pure strict non-negative DER INTEGER `u64` decoder. -/
noncomputable def derReadU64Spec (bs : List UInt8) : DerResult (UInt64 × Nat) :=
  match derValidateIntSpec bs with
  | .invalid => .invalid
  | .truncated => .truncated
  | .ok sp =>
      let val := subBytes bs sp.valOff (sp.valOff + sp.valLen)
      match val with
      | [] => .invalid
      | b0 :: _ =>
          if b0 ≥ 0x80 || sp.valLen > 9 || (sp.valLen == 9 && b0 != 0x00) then .invalid
          else .ok (foldBeU64 val 0, sp.nextOff)

/-- Pure X.690 §8.19 base-128 VLQ OID content validation loop. -/
noncomputable def derOidValidLoop (bs : List UInt8) (atStart : Bool) (arcBytes : Nat) : Nat → Bool
  | 0 => atStart
  | k + 1 =>
      let b := bs.getD (bs.length - (k + 1)) 0
      if atStart && b == 0x80 then false
      else if (b &&& 0x80) != 0 then
        if arcBytes ≥ 8 then false else derOidValidLoop bs false (arcBytes + 1) k
      else derOidValidLoop bs true 0 k

/-- Pure X.690 §8.19 canonical DER OID content predicate. -/
noncomputable def derOidValidBytes (val : List UInt8) : Bool :=
  !val.isEmpty && derOidValidLoop val true 0 val.length

/-- Pure strict DER OID validator (`tag == 0x06`). -/
noncomputable def derValidateOidSpec (bs : List UInt8) : DerResult DerSpanSpec :=
  match derNextTlvSpec bs with
  | .invalid => .invalid
  | .truncated => .truncated
  | .ok t =>
      if t.tag != 0x06 then .invalid
      else if derOidValidBytes (subBytes bs t.valOff (t.valOff + t.valLen)) then
        .ok ⟨t.valOff, t.valLen, t.nextOff⟩
      else .invalid

/-- Pure X.690 §8.6 canonical DER BIT STRING content predicate. -/
noncomputable def derBitStrValidBytes (val : List UInt8) : Bool :=
  if h : 0 < val.length then
    let unused := val[0]
    if unused > 7 then false
    else if val.length == 1 then unused == 0
    else if unused == 0 then true
    else (val[val.length - 1] &&& ((1 <<< unused) - 1)) == 0
  else false

/-- Pure strict DER BIT STRING validator (`tag == 0x03`). -/
noncomputable def derValidateBitStrSpec (bs : List UInt8) : DerResult DerBitStrSpec :=
  match derNextTlvSpec bs with
  | .invalid => .invalid
  | .truncated => .truncated
  | .ok t =>
      if t.tag != 0x03 then .invalid
      else
        let val := subBytes bs t.valOff (t.valOff + t.valLen)
        if derBitStrValidBytes val then
          .ok ⟨val.getD 0 0, t.valOff + 1, t.valLen - 1, t.nextOff⟩
        else .invalid

/-- Pure strict DER OCTET STRING validator (`tag == 0x04`). -/
noncomputable def derValidateOctetStrSpec (bs : List UInt8) : DerResult DerSpanSpec :=
  match derNextTlvSpec bs with
  | .invalid => .invalid
  | .truncated => .truncated
  | .ok t =>
      if t.tag != 0x04 then .invalid
      else .ok ⟨t.valOff, t.valLen, t.nextOff⟩

/-- RFC 8410 Ed25519 OID content bytes (`1.3.101.112`). -/
def oidEd25519 : List UInt8 := [0x2B, 0x65, 0x70]

/-- X9.62 `id-ecPublicKey` OID content bytes (`1.2.840.10045.2.1`). -/
def oidEcPubKey : List UInt8 := [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01]

/-- NIST P-256 `prime256v1` OID content bytes (`1.2.840.10045.3.1.7`). -/
def oidPrime256v1 : List UInt8 := [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]

/-- Pure composite X.509 SubjectPublicKeyInfo (SPKI) parser for Ed25519 and EC P-256. -/
noncomputable def derParseSpkiSpec (bs : List UInt8) : DerResult SpkiKeySpec :=
  match derNextTlvSpec bs with
  | .invalid => .invalid
  | .truncated => .truncated
  | .ok tSeq =>
      if tSeq.tag != 0x30 || tSeq.nextOff != bs.length then .invalid
      else
        let seqBody := subBytes bs tSeq.valOff tSeq.nextOff
        match derNextTlvSpec seqBody with
        | .invalid => .invalid
        | .truncated => .truncated
        | .ok tAlg =>
            if tAlg.tag != 0x30 then .invalid
            else
              let algBody := subBytes seqBody tAlg.valOff (tAlg.valOff + tAlg.valLen)
              match derValidateOidSpec algBody with
              | .invalid => .invalid
              | .truncated => .truncated
              | .ok oid1 =>
                  let oid1Bytes := subBytes algBody oid1.valOff (oid1.valOff + oid1.valLen)
                  let keyRest := subBytes seqBody tAlg.nextOff seqBody.length
                  match derValidateBitStrSpec keyRest with
                  | .invalid => .invalid
                  | .truncated => .truncated
                  | .ok kbs =>
                      if kbs.nextOff != keyRest.length || kbs.unusedBits != 0 then .invalid
                      else
                        let keyOff := tSeq.valOff + tAlg.nextOff + kbs.dataOff
                        if oid1Bytes == oidEd25519 then
                          if oid1.nextOff != algBody.length || kbs.dataLen != 32 then .invalid
                          else .ok ⟨1, keyOff, 32⟩
                        else if oid1Bytes == oidEcPubKey then
                          let paramRest := subBytes algBody oid1.nextOff algBody.length
                          match derValidateOidSpec paramRest with
                          | .invalid => .invalid
                          | .truncated => .truncated
                          | .ok oid2 =>
                              let oid2Bytes :=
                                subBytes paramRest oid2.valOff (oid2.valOff + oid2.valLen)
                              if oid2.nextOff != paramRest.length || oid2Bytes != oidPrime256v1 ||
                                  kbs.dataLen != 65 then .invalid
                              else if bs.getD keyOff 0 != 0x04 then .invalid
                              else .ok ⟨2, keyOff, 65⟩
                        else .invalid

end

public section

/-- Structured canonical DER value (for bijective `der_decode_canonical` theorem). -/
inductive DerCanonVal where
  | integer (bytes : List UInt8)
  | oid (bytes : List UInt8)
  | bitString (unused : UInt8) (data : List UInt8)
  | octetString (bytes : List UInt8)
  | raw (tag : UInt8) (val : List UInt8)

/-- Canonical DER re-encoder matching `DerCanonVal`. -/
noncomputable def derEncodeVal : DerCanonVal → List UInt8
  | .integer bs => derEncodeTlv 0x02 bs
  | .oid bs => derEncodeTlv 0x06 bs
  | .bitString u data => derEncodeTlv 0x03 (u :: data)
  | .octetString bs => derEncodeTlv 0x04 bs
  | .raw tag bs => derEncodeTlv tag bs

/-- Full-buffer strict canonical DER decoder dispatching across all validated primitives. -/
noncomputable def derDecodeFull (bs : List UInt8) : DerResult DerCanonVal :=
  match derNextTlvSpec bs with
  | .invalid => .invalid
  | .truncated => .truncated
  | .ok t =>
      if t.nextOff != bs.length then .invalid
      else
        let val := subBytes bs t.valOff t.nextOff
        if t.tag == 0x02 then if derIntValidBytes val then .ok (.integer val) else .invalid
        else if t.tag == 0x06 then if derOidValidBytes val then .ok (.oid val) else .invalid
        else if t.tag == 0x03 then
          if derBitStrValidBytes val then .ok (.bitString (val.getD 0 0) (val.drop 1))
          else .invalid
        else if t.tag == 0x04 then .ok (.octetString val)
        else .ok (.raw t.tag val)

end

/-! ## 2. Mathematical Canonicality & Bijection Theorems (`<= std3`) -/

private theorem u8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b :=
  UInt8.ofNat_toNat

private theorem u8_ofNat_eq_of_toNat {n : Nat} {b : UInt8} (h : n = b.toNat) :
    UInt8.ofNat n = b := by
  rw [h]; exact UInt8.ofNat_toNat

private theorem der_len_fold_canon (bs : List UInt8) (nOct : Nat) (h1 : 1 ≤ nOct) (h4 : nOct ≤ 4)
    (hlen : 2 + nOct ≤ bs.length) (hnz : bs[2]'(by omega) ≠ 0)
    (hge128 : 128 ≤ foldBeNat (subBytes bs 2 (2 + nOct)) 0) :
    derEncodeLen (foldBeNat (subBytes bs 2 (2 + nOct)) 0) =
      UInt8.ofNat (0x80 + nOct) :: subBytes bs 2 (2 + nOct) := by
  have sub1 : ∀ i (hi : i < bs.length), subBytes bs i (i + 1) = [bs[i]] := fun i hi => by
    rw [subBytes_cons_split (by omega) (by omega)]; simp [subBytes]
  have h0p : 0 < (bs[2]'(by omega)).toNat :=
    Nat.pos_of_ne_zero fun h => hnz (by rw [← u8_ofNat_toNat_eq (bs[2]'(by omega)), h]; rfl)
  have h0l := (bs[2]'(by omega)).toNat_lt
  have hcases : nOct = 1 ∨ nOct = 2 ∨ nOct = 3 ∨ nOct = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [sub1 2 (by omega)] at hge128 ⊢
    simp only [foldBeNat, List.foldl, Nat.zero_mul, Nat.zero_add] at hge128 ⊢
    unfold derEncodeLen
    simp only [show ¬ bs[2].toNat < 128 by omega, h0l, ↓reduceIte, u8_ofNat_toNat_eq]; rfl
  · have hs : subBytes bs 2 4 = [bs[2]'(by omega), bs[3]'(by omega)] := by
      rw [subBytes_cons_split (by omega) (by omega), sub1 3 (by omega)]
    rw [hs]; simp only [foldBeNat, List.foldl, Nat.zero_mul, Nat.zero_add]
    have h1l := (bs[3]'(by omega)).toNat_lt; let n := bs[2].toNat * 256 + bs[3].toNat
    change derEncodeLen n = _; unfold derEncodeLen
    simp only [show ¬ n < 128 by omega, show ¬ n < 256 by omega,
      show n < 65536 by omega, ↓reduceIte]
    rw [u8_ofNat_eq_of_toNat (by omega : n / 256 = bs[2].toNat),
      u8_ofNat_eq_of_toNat (by omega : n % 256 = bs[3].toNat)]; rfl
  · have hs : subBytes bs 2 5 = [bs[2]'(by omega), bs[3]'(by omega), bs[4]'(by omega)] := by
      rw [subBytes_cons_split (by omega) (by omega),
        subBytes_cons_split (by omega) (by omega), sub1 4 (by omega)]
    rw [hs]; simp only [foldBeNat, List.foldl, Nat.zero_mul, Nat.zero_add]
    have h1l := (bs[3]'(by omega)).toNat_lt; have h2l := (bs[4]'(by omega)).toNat_lt
    let n := (bs[2].toNat * 256 + bs[3].toNat) * 256 + bs[4].toNat
    change derEncodeLen n = _; unfold derEncodeLen
    simp only [show ¬ n < 128 by omega, show ¬ n < 256 by omega, show ¬ n < 65536 by omega,
      show n < 16777216 by omega, ↓reduceIte]
    rw [u8_ofNat_eq_of_toNat (by omega : n / 65536 = bs[2].toNat),
      u8_ofNat_eq_of_toNat (by omega : (n / 256) % 256 = bs[3].toNat),
      u8_ofNat_eq_of_toNat (by omega : n % 256 = bs[4].toNat)]; rfl
  · have hs : subBytes bs 2 6 =
        [bs[2]'(by omega), bs[3]'(by omega), bs[4]'(by omega), bs[5]'(by omega)] := by
      rw [subBytes_cons_split (by omega) (by omega), subBytes_cons_split (by omega) (by omega),
        subBytes_cons_split (by omega) (by omega), sub1 5 (by omega)]
    rw [hs]; simp only [foldBeNat, List.foldl, Nat.zero_mul, Nat.zero_add]
    have h1l := (bs[3]'(by omega)).toNat_lt; have h2l := (bs[4]'(by omega)).toNat_lt
    have h3l := (bs[5]'(by omega)).toNat_lt
    let n := ((bs[2].toNat * 256 + bs[3].toNat) * 256 + bs[4].toNat) * 256 + bs[5].toNat
    change derEncodeLen n = _; unfold derEncodeLen
    simp only [show ¬ n < 128 by omega, show ¬ n < 256 by omega, show ¬ n < 65536 by omega,
      show ¬ n < 16777216 by omega, ↓reduceIte]
    rw [u8_ofNat_eq_of_toNat (by omega : n / 16777216 = bs[2].toNat),
      u8_ofNat_eq_of_toNat (by omega : (n / 65536) % 256 = bs[3].toNat),
      u8_ofNat_eq_of_toNat (by omega : (n / 256) % 256 = bs[4].toNat),
      u8_ofNat_eq_of_toNat (by omega : n % 256 = bs[5].toNat)]; rfl

public theorem u8_long_len_header (b : UInt8) (hge : ¬ b < 0x80) (hne : b ≠ 0x80) :
    1 ≤ (b &&& 0x7F).toNat ∧ UInt8.ofNat (0x80 + (b &&& 0x7F).toNat) = b := by
  have hlt : b.toNat < 256 := b.toNat_lt
  have h128 : 128 ≤ b.toNat := Nat.not_lt.mp hge
  have hne128 : b.toNat ≠ 128 := fun h => hne (u8_ofNat_eq_of_toNat h.symm).symm
  have hand : (b &&& 0x7F).toNat = b.toNat - 128 := by
    rw [UInt8.toNat_and, show (0x7F : UInt8).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [hand]
  exact ⟨by omega, u8_ofNat_eq_of_toNat (by omega)⟩

private theorem take_split_subBytes (bs : List UInt8) (a b : Nat) (hab : a ≤ b)
    (hb : b ≤ bs.length) : bs.take a ++ subBytes bs a b = bs.take b := by
  refine List.ext_getElem (by rw [List.length_append, List.length_take_of_le (by omega),
    subBytes_length hab hb, List.length_take_of_le hb]; omega) ?_
  intro k hk1 hk2; rw [List.getElem_take]
  by_cases hka : k < a
  · rw [List.getElem_append_left (by rw [List.length_take_of_le (by omega)]; exact hka),
      List.getElem_take]
  · rw [List.getElem_append_right (by rw [List.length_take_of_le (by omega)]; omega)]
    rw [subBytes_getElem hab hb]; congr 1
    rw [List.length_take_of_le (by omega)]; omega

/-- **Headline ITU-T X.690 DER TLV canonicality theorem (`<= std3`):** every accepted TLV header
and payload is bit-for-bit identical to its canonical re-encoding. -/
public theorem der_tlv_canonical {bs : List UInt8} {t : DerTlvSpec}
    (h : derNextTlvSpec bs = .ok t) :
    t.valOff + t.valLen = t.nextOff ∧ t.nextOff ≤ bs.length ∧
    derEncodeTlv t.tag (subBytes bs t.valOff t.nextOff) = bs.take t.nextOff := by
  unfold derNextTlvSpec at h
  split at h; · cases h
  rename_i hge2; dsimp only at h
  have htake2 : [bs[0]'(by omega), bs[1]'(by omega)] = bs.take 2 := by
    refine List.ext_getElem (by rw [List.length_take_of_le (by omega)]; rfl) fun k hk1 _ => ?_
    rw [List.getElem_take]; have hk : k < 2 := by simpa using hk1
    match k, hk with | 0, _ | 1, _ => rfl
  split at h; · cases h
  split at h
  · rename_i hlt80; split at h; · cases h
    rename_i hfit; cases h; dsimp only; refine ⟨rfl, by omega, ?_⟩
    unfold derEncodeTlv
    rw [subBytes_length (by omega) (by omega), show 2 + bs[1].toNat - 2 = bs[1].toNat by omega]
    have hlt128 : bs[1].toNat < 128 := hlt80
    unfold derEncodeLen; simp only [hlt128, ↓reduceIte, u8_ofNat_toNat_eq]
    simpa [List.cons_append, htake2] using
      take_split_subBytes bs 2 (2 + bs[1].toNat) (by omega) (by omega)
  · rename_i hge80; split at h; · cases h
    rename_i hne80; split at h; · cases h
    rename_i hle4; split at h; · cases h
    rename_i hhdr; split at h; · cases h
    rename_i hnz; split at h; · cases h
    rename_i hge128; split at h; · cases h
    rename_i hfit; cases h; dsimp only
    let nOct := (bs[1] &&& 0x7F).toNat; let vlen := foldBeNat (subBytes bs 2 (2 + nOct)) 0
    have hn4 : nOct ≤ 4 := by
      have : ¬ (nOct = 0 ∨ nOct > 4) := by simpa [nOct] using hle4
      omega
    have hv128 : 128 ≤ vlen := by dsimp only [vlen, nOct]; omega
    have hvfit : vlen ≤ bs.length - (2 + nOct) := by dsimp only [vlen, nOct]; omega
    refine ⟨rfl, by omega, ?_⟩
    have ⟨h1, hhdrByte⟩ := u8_long_len_header (bs[1]'(by omega)) hge80 (by simpa using hne80)
    have hlenCanon := der_len_fold_canon bs nOct h1 hn4 (by omega) (by simpa using hnz) hv128
    unfold derEncodeTlv
    rw [subBytes_length (by omega) (by omega), show 2 + nOct + vlen - (2 + nOct) = vlen by omega,
      hlenCanon, hhdrByte]
    have htakeHdr : bs[0] :: bs[1] :: subBytes bs 2 (2 + nOct) = bs.take (2 + nOct) := by
      simpa [← htake2, List.cons_append] using
        take_split_subBytes bs 2 (2 + nOct) (by omega) (by omega)
    have hfull := take_split_subBytes bs (2 + nOct) (2 + nOct + vlen) (by omega) (by omega)
    dsimp only [vlen, nOct] at htakeHdr hfull ⊢; rw [htakeHdr]; exact hfull

/-- **Headline DER INTEGER canonicality theorem (`<= std3`).** -/
public theorem der_int_canonical {bs : List UInt8} {sp : DerSpanSpec}
    (h : derValidateIntSpec bs = .ok sp) :
    sp.valOff + sp.valLen = sp.nextOff ∧ sp.nextOff ≤ bs.length ∧
    derIntValidBytes (subBytes bs sp.valOff sp.nextOff) = true ∧
    derEncodeTlv 0x02 (subBytes bs sp.valOff sp.nextOff) = bs.take sp.nextOff := by
  unfold derValidateIntSpec at h
  cases ht : derNextTlvSpec bs with
  | invalid | truncated => rw [ht] at h; cases h
  | ok t =>
      rw [ht] at h; dsimp only at h; split at h; · cases h
      rename_i htag; split at h
      · rename_i hv; cases h; obtain ⟨hsum, hle, henc⟩ := der_tlv_canonical ht
        rw [hsum] at hv; rw [show t.tag = 0x02 by simpa using htag] at henc
        exact ⟨hsum, hle, hv, henc⟩
      · cases h

/-- **Headline DER OID canonicality theorem (`<= std3`).** -/
public theorem der_oid_canonical {bs : List UInt8} {sp : DerSpanSpec}
    (h : derValidateOidSpec bs = .ok sp) :
    sp.valOff + sp.valLen = sp.nextOff ∧ sp.nextOff ≤ bs.length ∧
    derOidValidBytes (subBytes bs sp.valOff sp.nextOff) = true ∧
    derEncodeTlv 0x06 (subBytes bs sp.valOff sp.nextOff) = bs.take sp.nextOff := by
  unfold derValidateOidSpec at h
  cases ht : derNextTlvSpec bs with
  | invalid | truncated => rw [ht] at h; cases h
  | ok t =>
      rw [ht] at h; dsimp only at h; split at h; · cases h
      rename_i htag; split at h
      · rename_i hv; cases h; obtain ⟨hsum, hle, henc⟩ := der_tlv_canonical ht
        rw [hsum] at hv; rw [show t.tag = 0x06 by simpa using htag] at henc
        exact ⟨hsum, hle, hv, henc⟩
      · cases h

private theorem derBitStrValid_decomp {val : List UInt8} (hv : derBitStrValidBytes val = true) :
    0 < val.length ∧ val.getD 0 0 ≤ 7 ∧ val.getD 0 0 :: val.drop 1 = val := by
  cases val with
  | nil => simp [derBitStrValidBytes] at hv
  | cons u rest =>
      unfold derBitStrValidBytes at hv
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero] at hv
      split at hv
      · cases hv
      · rename_i hle7
        exact ⟨Nat.zero_lt_succ _, Nat.le_of_not_lt hle7, rfl⟩

/-- **Headline DER BIT STRING canonicality theorem (`<= std3`).** -/
public theorem der_bitstring_canonical {bs : List UInt8} {b : DerBitStrSpec}
    (h : derValidateBitStrSpec bs = .ok b) :
    b.dataOff + b.dataLen = b.nextOff ∧ b.nextOff ≤ bs.length ∧
    b.unusedBits ≤ 7 ∧
    derEncodeTlv 0x03 (b.unusedBits :: subBytes bs b.dataOff b.nextOff) = bs.take b.nextOff := by
  unfold derValidateBitStrSpec at h
  cases ht : derNextTlvSpec bs with
  | invalid | truncated => rw [ht] at h; cases h
  | ok t =>
      rw [ht] at h; dsimp only at h; split at h; · cases h
      rename_i htag; split at h
      · rename_i hv; cases h; obtain ⟨hsum, hle, henc⟩ := der_tlv_canonical ht
        rw [hsum] at hv; rw [show t.tag = 0x03 by simpa using htag] at henc
        obtain ⟨hpos, hu7, hcons⟩ := derBitStrValid_decomp hv
        have hvlen : 1 ≤ t.valLen := by rw [subBytes_length (by omega) hle] at hpos; omega
        have hdrop : (subBytes bs t.valOff t.nextOff).drop 1 =
            subBytes bs (t.valOff + 1) t.nextOff := by
          rw [subBytes_cons_split (by omega) hle]; rfl
        rw [hdrop] at hcons; dsimp only; rw [hsum]
        exact ⟨by omega, hle, hu7, by rw [hcons]; exact henc⟩
      · cases h

/-- **Headline ITU-T X.690 Strict Canonical DER Non-Malleability Theorem (`<= std3`):**
every byte slice accepted by `derDecodeFull` equals its canonical re-encoding `derEncodeVal v`. -/
public theorem der_decode_canonical {bs : List UInt8} {v : DerCanonVal}
    (h : derDecodeFull bs = .ok v) : derEncodeVal v = bs := by
  unfold derDecodeFull at h
  cases ht : derNextTlvSpec bs with
  | invalid | truncated => rw [ht] at h; cases h
  | ok t =>
      rw [ht] at h; dsimp only at h; split at h; · cases h
      rename_i hlen; have hne : t.nextOff = bs.length := by simpa using hlen
      obtain ⟨_, _, henc⟩ := der_tlv_canonical ht; rw [hne, List.take_length] at henc
      split at h
      · rename_i h2; split at h
        · cases h; dsimp only [derEncodeVal]; rw [hne]
          rwa [show t.tag = 0x02 from eq_of_beq h2] at henc
        · cases h
      · split at h
        · rename_i h6; split at h
          · cases h; dsimp only [derEncodeVal]; rw [hne]
            rwa [show t.tag = 0x06 from eq_of_beq h6] at henc
          · cases h
        · split at h
          · rename_i h3; split at h
            · rename_i hv; cases h
              obtain ⟨_, _, hcons⟩ := derBitStrValid_decomp hv
              dsimp only [derEncodeVal]; rw [hcons, hne]
              rwa [show t.tag = 0x03 from eq_of_beq h3] at henc
            · cases h
          · split at h
            · rename_i h4; cases h; dsimp only [derEncodeVal]; rw [hne]
              rwa [show t.tag = 0x04 from eq_of_beq h4] at henc
            · cases h; dsimp only [derEncodeVal]; rw [hne]; exact henc

/-- **Corollary (DER Decoder Injectivity / Non-Malleability, `<= std3`):**
two distinct byte strings can never decode to the same canonical DER value. -/
public theorem der_decode_injective {bs₁ bs₂ : List UInt8} {v : DerCanonVal}
    (h₁ : derDecodeFull bs₁ = .ok v) (h₂ : derDecodeFull bs₂ = .ok v) : bs₁ = bs₂ := by
  rw [← der_decode_canonical h₁, ← der_decode_canonical h₂]

private theorem derNextTlv_long_ok (tag hdr b0 : UInt8) (lrest val rest : List UInt8)
    (htag : ((tag &&& 0x1F) == 0x1F) = false) (hhdr1 : ¬ hdr < 0x80) (hhdr2 : (hdr == 0x80) = false)
    (hno : (hdr &&& 0x7F).toNat = lrest.length + 1) (hle4 : lrest.length + 1 ≤ 4)
    (hb0 : (b0 == 0) = false) (hfold : foldBeNat (b0 :: lrest) 0 = val.length)
    (h128 : ¬ val.length < 128) :
    derNextTlvSpec (tag :: hdr :: (b0 :: lrest ++ val ++ rest)) =
      .ok ⟨tag, 2 + (lrest.length + 1), val.length, 2 + (lrest.length + 1) + val.length⟩ := by
  rw [List.cons_append, List.cons_append]; unfold derNextTlvSpec
  have hsub : subBytes (tag :: hdr :: b0 :: (lrest ++ val ++ rest)) 2 (2 + (lrest.length + 1)) =
      b0 :: lrest := by
    simp only [subBytes, List.drop_succ_cons, List.drop_zero,
      show 2 + (lrest.length + 1) - 2 = (b0 :: lrest).length by simp]
    rw [List.append_assoc, ← List.cons_append, List.take_left]
  have hnoF : ((lrest.length + 1) == 0 || (lrest.length + 1) > 4) = false :=
    bool_eq_false_of_imp _ fun h => by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega
  have hge2 : ¬ (tag :: hdr :: b0 :: (lrest ++ val ++ rest)).length < 2 := by simp
  have hhdr : ¬ (tag :: hdr :: b0 :: (lrest ++ val ++ rest)).length < 2 + (lrest.length + 1) := by
    simp; omega
  have hfit : ¬ (tag :: hdr :: b0 :: (lrest ++ val ++ rest)).length - (2 + (lrest.length + 1)) <
      val.length := by simp; omega
  simp only [hge2, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, htag,
    Bool.false_eq_true, ↓reduceIte, hhdr1, hhdr2, hno, hnoF, hhdr, hb0, hsub, hfold, h128, hfit]

/-- **Headline DER TLV Round-Trip Theorem (`<= std3`):** canonical TLV encoding followed by
`derNextTlvSpec` recovers the exact tag, header offset, value length, and next offset. -/
public theorem der_tlv_roundtrip (tag : UInt8) (val rest : List UInt8)
    (htag : (tag &&& 0x1F) ≠ 0x1F) (hlen : val.length < 2 ^ 32) :
    let hdrLen := 1 + (derEncodeLen val.length).length
    derNextTlvSpec (derEncodeTlv tag val ++ rest) =
      .ok ⟨tag, hdrLen, val.length, hdrLen + val.length⟩ := by
  dsimp only [derEncodeTlv, derEncodeLen]
  have htagF : ((tag &&& 0x1F) == 0x1F) = false :=
    bool_eq_false_of_imp _ fun h => htag (eq_of_beq h)
  have hb0 : ∀ (x : Nat), x < 256 → (UInt8.ofNat x).toNat = x := fun x hx => by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx]
  have hnzOf : ∀ (x : Nat), 0 < x → x < 256 → (UInt8.ofNat x == 0) = false := fun x h0 hlt =>
    bool_eq_false_of_imp _ fun h => by
      have h1 := congrArg UInt8.toNat (eq_of_beq h)
      have h2 : (0 : UInt8).toNat = 0 := rfl; rw [hb0 x hlt, h2] at h1; omega
  by_cases h128 : val.length < 128
  · simp only [h128, ↓reduceIte, List.cons_append, List.nil_append, List.length_singleton]
    unfold derNextTlvSpec
    have hbl : (UInt8.ofNat val.length).toNat = val.length := hb0 _ (by omega)
    have hb1lt : UInt8.ofNat val.length < 0x80 := by
      show (UInt8.ofNat val.length).toNat < 128; omega
    simp only [show ¬ (tag :: UInt8.ofNat val.length :: (val ++ rest)).length < 2 by simp,
      ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, htagF, Bool.false_eq_true,
      ↓reduceIte, hb1lt, hbl,
      show ¬ (tag :: UInt8.ofNat val.length :: (val ++ rest)).length - 2 < val.length by simp]
  · by_cases h256 : val.length < 256
    · simp only [h128, h256, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
        List.length_nil]
      exact derNextTlv_long_ok tag 0x81 (UInt8.ofNat val.length) [] val rest htagF (by decide)
        (by decide) (by decide) (by decide) (hnzOf _ (by omega) h256)
        (by simp [foldBeNat, List.foldl, hb0 _ h256]) h128
    · by_cases h65k : val.length < 65536
      · simp only [h128, h256, h65k, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons, List.length_nil]
        exact derNextTlv_long_ok tag 0x82 (UInt8.ofNat (val.length / 256))
          [UInt8.ofNat (val.length % 256)] val rest htagF (by decide) (by decide) (by simp)
          (by simp) (hnzOf _ (by omega) (by omega))
          (by simp only [foldBeNat, List.foldl, Nat.zero_mul, Nat.zero_add,
                hb0 (val.length / 256) (by omega), hb0 (val.length % 256) (by omega)]; omega) h128
      · by_cases h16m : val.length < 16777216
        · simp only [h128, h256, h65k, h16m, ↓reduceIte, List.cons_append, List.nil_append,
            List.length_cons, List.length_nil]
          exact derNextTlv_long_ok tag 0x83 (UInt8.ofNat (val.length / 65536))
            [UInt8.ofNat ((val.length / 256) % 256), UInt8.ofNat (val.length % 256)] val rest
            htagF (by decide) (by decide) (by simp) (by simp) (hnzOf _ (by omega) (by omega))
            (by simp only [foldBeNat, List.foldl, Nat.zero_mul, Nat.zero_add,
                  hb0 (val.length / 65536) (by omega), hb0 ((val.length / 256) % 256) (by omega),
                  hb0 (val.length % 256) (by omega)]; omega) h128
        · simp only [h128, h256, h65k, h16m, ↓reduceIte, List.cons_append, List.nil_append,
            List.length_cons, List.length_nil]
          exact derNextTlv_long_ok tag 0x84 (UInt8.ofNat (val.length / 16777216))
            [UInt8.ofNat ((val.length / 65536) % 256), UInt8.ofNat ((val.length / 256) % 256),
             UInt8.ofNat (val.length % 256)] val rest htagF (by decide) (by decide) (by simp)
            (by simp) (hnzOf _ (by omega) (by omega))
            (by simp only [foldBeNat, List.foldl, Nat.zero_mul, Nat.zero_add,
                  hb0 (val.length / 16777216) (by omega),
                  hb0 ((val.length / 65536) % 256) (by omega),
                  hb0 ((val.length / 256) % 256) (by omega),
                  hb0 (val.length % 256) (by omega)]; omega) h128

end LeanQbe.T.Frontend.Hare.Std.Asn1
