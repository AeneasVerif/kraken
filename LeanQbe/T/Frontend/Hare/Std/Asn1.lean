/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Bytes

/-!
# Verified Hare Standard Library: Strict ITU-T X.690 DER ASN.1 (`Hare.Std.Asn1`)

Zero-allocation ITU-T X.690 §10 strict canonical DER parser & X.509 SPKI public-key extractor
compiled via `ClosedModule.toT_ok` (`<= std3`, `0` sorry, `0` unsafe, abort-free `A := False`):
- `der_next_tlv`, `der_validate_int`, `der_read_uint64`, `der_validate_oid`,
  `der_validate_bitstring`, `der_validate_octetstring`, `der_parse_spki_pubkey` (Ed25519 + P-256).
- Headline theorems: `der_tlv_canonical`, `der_tlv_roundtrip`, `der_int_canonical`,
  `der_oid_canonical`, `der_bitstring_canonical`, `der_decode_canonical`, `der_decode_injective`,
  `asn1Mod_toT_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std.Asn1

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open LeanQbe.T.Frontend.Hare.Std.Bytes
open scoped LeanQbe.T.Frontend.Hare.Notation

@[expose] public section

/-! ## 1. Pure ITU-T X.690 §10 Strict Canonical DER Specifications -/

/-- Tri-state DER parsing outcome matching Hare's `(T | der_invalid | der_truncated)`. -/
inductive DerResult (α : Type) where
  | ok (v : α)
  | invalid
  | truncated
  deriving DecidableEq, Repr

/-- Decoded single DER TLV header & payload offsets within the input slice. -/
structure DerTlvSpec where
  tag : UInt8
  valOff : Nat
  valLen : Nat
  nextOff : Nat
  deriving DecidableEq, Repr

/-- Decoded DER value span offsets (`valOff`, `valLen`, `nextOff`). -/
structure DerSpanSpec where
  valOff : Nat
  valLen : Nat
  nextOff : Nat
  deriving DecidableEq, Repr

/-- Decoded DER BIT STRING offsets (`unusedBits`, `dataOff`, `dataLen`, `nextOff`). -/
structure DerBitStrSpec where
  unusedBits : UInt8
  dataOff : Nat
  dataLen : Nat
  nextOff : Nat
  deriving DecidableEq, Repr

/-- Decoded X.509 SPKI public key (`algKind`: `1` = Ed25519 32B, `2` = EC P-256 65B). -/
structure SpkiKeySpec where
  algKind : UInt8
  keyOff : Nat
  keyLen : Nat
  deriving DecidableEq, Repr

/-- Big-endian base-256 natural-number fold over a byte slice. -/
def foldBeNat : List UInt8 → Nat → Nat
  | [], acc => acc
  | b :: rest, acc => foldBeNat rest (acc * 256 + b.toNat)

/-- Big-endian base-256 `UInt64` fold over a byte list. -/
def foldBeU64 : List UInt8 → UInt64 → UInt64
  | [], acc => acc
  | b :: rest, acc => foldBeU64 rest (acc * 256 + b.toUInt64)

/-- Strict canonical X.690 §10.1 definite length encoder (`n < 2^32`). -/
def derEncodeLen (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 256 then [0x81, UInt8.ofNat n]
  else if n < 65536 then [0x82, UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]
  else if n < 16777216 then
    [0x83, UInt8.ofNat (n / 65536), UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)]
  else
    [0x84, UInt8.ofNat (n / 16777216), UInt8.ofNat ((n / 65536) % 256),
     UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)]

/-- Strict canonical X.690 DER TLV encoder. -/
def derEncodeTlv (tag : UInt8) (val : List UInt8) : List UInt8 :=
  tag :: derEncodeLen val.length ++ val

/-- Pure ITU-T X.690 §10.1 strict canonical DER TLV parser. -/
def derNextTlvSpec (bs : List UInt8) : DerResult DerTlvSpec :=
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
def derIntValidBytes : List UInt8 → Bool
  | [] => false
  | [_] => true
  | b0 :: b1 :: _ => !((b0 == 0x00 && b1 < 0x80) || (b0 == 0xFF && b1 ≥ 0x80))

/-- Pure strict DER INTEGER validator (`tag == 0x02`). -/
def derValidateIntSpec (bs : List UInt8) : DerResult DerSpanSpec :=
  match derNextTlvSpec bs with
  | .invalid => .invalid
  | .truncated => .truncated
  | .ok t =>
      if t.tag != 0x02 then .invalid
      else if derIntValidBytes (subBytes bs t.valOff (t.valOff + t.valLen)) then
        .ok ⟨t.valOff, t.valLen, t.nextOff⟩
      else .invalid

/-- Pure strict non-negative DER INTEGER `u64` decoder. -/
def derReadU64Spec (bs : List UInt8) : DerResult (UInt64 × Nat) :=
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
def derOidValidLoop (bs : List UInt8) (atStart : Bool) (arcBytes : Nat) : Nat → Bool
  | 0 => atStart
  | k + 1 =>
      let b := bs.getD (bs.length - (k + 1)) 0
      if atStart && b == 0x80 then false
      else if (b &&& 0x80) != 0 then
        if arcBytes ≥ 8 then false else derOidValidLoop bs false (arcBytes + 1) k
      else derOidValidLoop bs true 0 k

/-- Pure X.690 §8.19 canonical DER OID content predicate. -/
def derOidValidBytes (val : List UInt8) : Bool :=
  !val.isEmpty && derOidValidLoop val true 0 val.length

/-- Pure strict DER OID validator (`tag == 0x06`). -/
def derValidateOidSpec (bs : List UInt8) : DerResult DerSpanSpec :=
  match derNextTlvSpec bs with
  | .invalid => .invalid
  | .truncated => .truncated
  | .ok t =>
      if t.tag != 0x06 then .invalid
      else if derOidValidBytes (subBytes bs t.valOff (t.valOff + t.valLen)) then
        .ok ⟨t.valOff, t.valLen, t.nextOff⟩
      else .invalid

/-- Pure X.690 §8.6 canonical DER BIT STRING content predicate. -/
def derBitStrValidBytes (val : List UInt8) : Bool :=
  if h : 0 < val.length then
    let unused := val[0]
    if unused > 7 then false
    else if val.length == 1 then unused == 0
    else if unused == 0 then true
    else (val[val.length - 1] &&& ((1 <<< unused) - 1)) == 0
  else false

/-- Pure strict DER BIT STRING validator (`tag == 0x03`). -/
def derValidateBitStrSpec (bs : List UInt8) : DerResult DerBitStrSpec :=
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
def derValidateOctetStrSpec (bs : List UInt8) : DerResult DerSpanSpec :=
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
def derParseSpkiSpec (bs : List UInt8) : DerResult SpkiKeySpec :=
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

/-- Structured canonical DER value (for bijective `der_decode_canonical` theorem). -/
inductive DerCanonVal where
  | integer (bytes : List UInt8)
  | oid (bytes : List UInt8)
  | bitString (unused : UInt8) (data : List UInt8)
  | octetString (bytes : List UInt8)
  | raw (tag : UInt8) (val : List UInt8)
  deriving DecidableEq, Repr

/-- Canonical DER re-encoder matching `DerCanonVal`. -/
def derEncodeVal : DerCanonVal → List UInt8
  | .integer bs => derEncodeTlv 0x02 bs
  | .oid bs => derEncodeTlv 0x06 bs
  | .bitString u data => derEncodeTlv 0x03 (u :: data)
  | .octetString bs => derEncodeTlv 0x04 bs
  | .raw tag bs => derEncodeTlv tag bs

/-- Full-buffer strict canonical DER decoder dispatching across all validated primitives. -/
def derDecodeFull (bs : List UInt8) : DerResult DerCanonVal :=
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

/-! ## 2. Hare Core Types & PHOAS Definitions (`asn1Mod`, Using Native `Expr.tryProp` `?`) -/

abbrev errDerInvalid : HareTy := .alias "der_invalid" (.err .void)
abbrev errDerTruncated : HareTy := .alias "der_truncated" (.err .void)

abbrev DerTlvTy : HareTy :=
  .struct "der_tlv" false
    [("tag", .u8), ("val_off", .size), ("val_len", .size), ("next_off", .size)]

abbrev DerSpanTy : HareTy :=
  .struct "der_span" false [("val_off", .size), ("val_len", .size), ("next_off", .size)]

abbrev DerU64Ty : HareTy :=
  .struct "der_u64" false [("value", .u64), ("next_off", .size)]

abbrev DerBitStrTy : HareTy :=
  .struct "der_bitstr" false
    [("unused", .u8), ("data_off", .size), ("data_len", .size), ("next_off", .size)]

abbrev SpkiKeyTy : HareTy :=
  .struct "spki_key" false [("alg_kind", .u8), ("key_off", .size), ("key_len", .size)]

abbrev DerTlvResTy : HareTy := .tagged [DerTlvTy, errDerInvalid, errDerTruncated]
abbrev DerSpanResTy : HareTy := .tagged [DerSpanTy, errDerInvalid, errDerTruncated]
abbrev DerU64ResTy : HareTy := .tagged [DerU64Ty, errDerInvalid, errDerTruncated]
abbrev DerBitStrResTy : HareTy := .tagged [DerBitStrTy, errDerInvalid, errDerTruncated]
abbrev SpkiKeyResTy : HareTy := .tagged [SpkiKeyTy, errDerInvalid, errDerTruncated]

abbrev asn1Exports : List FnSig :=
  [ ([.slice .u8], DerTlvResTy), ([.slice .u8], DerSpanResTy), ([.slice .u8], DerU64ResTy),
    ([.slice .u8], DerSpanResTy), ([.slice .u8], DerBitStrResTy), ([.slice .u8], DerSpanResTy),
    ([.slice .u8], SpkiKeyResTy) ]

/-- Uniform Hare `?` error-propagation partition from `(okTy | invalid | truncated)` to
`(outTy | invalid | truncated)`. -/
def derErrPart (okTy outTy : HareTy) (hok : okTy.isError = false) :
    ErrPartition [okTy, errDerInvalid, errDerTruncated] [okTy]
      (.tagged [outTy, errDerInvalid, errDerTruncated]) :=
  .ok hok (.err rfl (.union (.there .here)) (.err rfl (.union (.there (.there .here))) .nil))

abbrev derMkInv {V L F okTy retTy} :
    Expr V L F retTy (.tagged [okTy, errDerInvalid, errDerTruncated]) :=
  .mkTagged (.there .here) (.const (t := errDerInvalid) ())

abbrev derMkTr {V L F okTy retTy} :
    Expr V L F retTy (.tagged [okTy, errDerInvalid, errDerTruncated]) :=
  .mkTagged (.there (.there .here)) (.const (t := errDerTruncated) ())

def derNextTlvBody {V L F} : Tup V [.slice .u8] → Expr V L F DerTlvResTy DerTlvResTy
  | (src, ()) =>
      letₕ n := .sliceLen (.var src);
      ifₕ (.var n <ₕ size 2#64) thenₕ derMkTr
      elseₕ
        letₕ tag := .sliceIndex (.var src) (size 0#64);
        ifₕ (bitAnd (.var tag) (u8 0x1F#8) ==ₕ u8 0x1F#8) thenₕ derMkInv
        elseₕ
          letₕ b1 := .sliceIndex (.var src) (size 1#64);
          ifₕ (.var b1 <ₕ u8 0x80#8) thenₕ
            letₕ vlen := .cast (.intCast .u8 .size) (.var b1);
            ifₕ (.var n -ₕ size 2#64 <ₕ .var vlen) thenₕ derMkTr
            elseₕ .mkTagged .here (.mkStruct "der_tlv" false
              (.cons (.var tag) (.cons (size 2#64)
                (.cons (.var vlen) (.cons (size 2#64 +ₕ .var vlen) .nil)))))
          elseₕ ifₕ (.var b1 ==ₕ u8 0x80#8) thenₕ derMkInv
          elseₕ
            letₕ nOct := .cast (.intCast .u8 .size) (bitAnd (.var b1) (u8 0x7F#8));
            ifₕ (size 4#64 <ₕ .var nOct) thenₕ derMkInv
            elseₕ ifₕ (.var n <ₕ size 2#64 +ₕ .var nOct) thenₕ derMkTr
            elseₕ ifₕ (.sliceIndex (.var src) (size 2#64) ==ₕ u8 0#8) thenₕ derMkInv
            elseₕ
              letₕ vlen :=
                .loop (.mkTuple (.cons (size 0#64) (.cons (size 0#64) .nil))) fun _ lBrk st =>
                  letₕ k := .projTuple .here (.var st);
                  letₕ acc := .projTuple (.there .here) (.var st);
                  ifₕ (.var k <ₕ .var nOct) thenₕ
                    letₕ b := .cast (.intCast .u8 .size)
                      (.sliceIndex (.var src) (size 2#64 +ₕ .var k));
                    .mkTuple (.cons (.var k +ₕ size 1#64)
                      (.cons (.var acc *ₕ size 256#64 +ₕ .var b) .nil))
                  elseₕ Expr.break_ lBrk (.var acc);
              ifₕ (.var vlen <ₕ size 128#64) thenₕ derMkInv
              elseₕ
                letₕ hdr := size 2#64 +ₕ .var nOct;
                ifₕ (.var n -ₕ .var hdr <ₕ .var vlen) thenₕ derMkTr
                elseₕ .mkTagged .here (.mkStruct "der_tlv" false
                  (.cons (.var tag) (.cons (.var hdr)
                    (.cons (.var vlen) (.cons (.var hdr +ₕ .var vlen) .nil)))))

def derValidateIntBody {V L F} (fTlv : F [.slice .u8] DerTlvResTy) :
    Tup V [.slice .u8] → Expr V L F DerSpanResTy DerSpanResTy
  | (src, ()) =>
      letₕ t := Expr.tryProp (derErrPart DerTlvTy DerSpanTy rfl) (call1 fTlv (.var src));
      letₕ tag := .projStruct .here (.var t);
      letₕ voff := .projStruct (.there .here) (.var t);
      letₕ vlen := .projStruct (.there (.there .here)) (.var t);
      letₕ noff := .projStruct (.there (.there (.there .here))) (.var t);
      ifₕ ((.var tag !=ₕ u8 0x02#8) ||ₕ (.var vlen ==ₕ size 0#64)) thenₕ derMkInv
      elseₕ ifₕ (.var vlen ==ₕ size 1#64) thenₕ
        .mkTagged .here (.mkStruct "der_span" false
          (.cons (.var voff) (.cons (.var vlen) (.cons (.var noff) .nil))))
      elseₕ
        letₕ b0 := .sliceIndex (.var src) (.var voff);
        letₕ b1 := .sliceIndex (.var src) (.var voff +ₕ size 1#64);
        ifₕ (((.var b0 ==ₕ u8 0x00#8) &&ₕ (.var b1 <ₕ u8 0x80#8)) ||ₕ
             ((.var b0 ==ₕ u8 0xFF#8) &&ₕ (u8 0x80#8 <=ₕ .var b1))) thenₕ derMkInv
        elseₕ .mkTagged .here (.mkStruct "der_span" false
          (.cons (.var voff) (.cons (.var vlen) (.cons (.var noff) .nil))))

def derReadU64Body {V L F} (fInt : F [.slice .u8] DerSpanResTy) :
    Tup V [.slice .u8] → Expr V L F DerU64ResTy DerU64ResTy
  | (src, ()) =>
      letₕ sp := Expr.tryProp (derErrPart DerSpanTy DerU64Ty rfl) (call1 fInt (.var src));
      letₕ voff := .projStruct .here (.var sp);
      letₕ vlen := .projStruct (.there .here) (.var sp);
      letₕ noff := .projStruct (.there (.there .here)) (.var sp);
      letₕ b0 := .sliceIndex (.var src) (.var voff);
      ifₕ ((u8 0x80#8 <=ₕ .var b0) ||ₕ (size 9#64 <ₕ .var vlen)) thenₕ derMkInv
      elseₕ ifₕ ((.var vlen ==ₕ size 9#64) &&ₕ (.var b0 !=ₕ u8 0x00#8)) thenₕ derMkInv
      elseₕ
        letₕ val :=
          .loop (.mkTuple (.cons (size 0#64) (.cons (u64 0#64) .nil))) fun _ lBrk st =>
            letₕ k := .projTuple .here (.var st);
            letₕ acc := .projTuple (.there .here) (.var st);
            ifₕ (.var k <ₕ .var vlen) thenₕ
              letₕ b := .cast (.intCast .u8 .u64) (.sliceIndex (.var src) (.var voff +ₕ .var k));
              .mkTuple (.cons (.var k +ₕ size 1#64) (.cons (.var acc *ₕ u64 256#64 +ₕ .var b) .nil))
            elseₕ Expr.break_ lBrk (.var acc);
        .mkTagged .here (.mkStruct "der_u64" false (.cons (.var val) (.cons (.var noff) .nil)))

def derValidateOidBody {V L F} (fTlv : F [.slice .u8] DerTlvResTy) :
    Tup V [.slice .u8] → Expr V L F DerSpanResTy DerSpanResTy
  | (src, ()) =>
      letₕ t := Expr.tryProp (derErrPart DerTlvTy DerSpanTy rfl) (call1 fTlv (.var src));
      letₕ tag := .projStruct .here (.var t);
      letₕ voff := .projStruct (.there .here) (.var t);
      letₕ vlen := .projStruct (.there (.there .here)) (.var t);
      letₕ noff := .projStruct (.there (.there (.there .here))) (.var t);
      ifₕ ((.var tag !=ₕ u8 0x06#8) ||ₕ (.var vlen ==ₕ size 0#64)) thenₕ derMkInv
      elseₕ
        letₕ ok :=
          .loop (.mkTuple (.cons (size 0#64) (.cons (bool_ true) (.cons (size 0#64) .nil))))
            fun _ lBrk st =>
              letₕ k := .projTuple .here (.var st);
              letₕ atStart := .projTuple (.there .here) (.var st);
              letₕ arcB := .projTuple (.there (.there .here)) (.var st);
              ifₕ (.var k <ₕ .var vlen) thenₕ
                letₕ b := .sliceIndex (.var src) (.var voff +ₕ .var k);
                ifₕ ((.var atStart) &&ₕ (.var b ==ₕ u8 0x80#8)) thenₕ Expr.break_ lBrk (bool_ false)
                elseₕ ifₕ (bitAnd (.var b) (u8 0x80#8) !=ₕ u8 0#8) thenₕ
                  ifₕ (size 8#64 <=ₕ .var arcB) thenₕ Expr.break_ lBrk (bool_ false)
                  elseₕ .mkTuple (.cons (.var k +ₕ size 1#64)
                    (.cons (bool_ false) (.cons (.var arcB +ₕ size 1#64) .nil)))
                elseₕ .mkTuple (.cons (.var k +ₕ size 1#64)
                  (.cons (bool_ true) (.cons (size 0#64) .nil)))
              elseₕ Expr.break_ lBrk (.var atStart);
        ifₕ .var ok thenₕ
          .mkTagged .here (.mkStruct "der_span" false
            (.cons (.var voff) (.cons (.var vlen) (.cons (.var noff) .nil))))
        elseₕ derMkInv

def derValidateBitStrBody {V L F} (fTlv : F [.slice .u8] DerTlvResTy) :
    Tup V [.slice .u8] → Expr V L F DerBitStrResTy DerBitStrResTy
  | (src, ()) =>
      letₕ t := Expr.tryProp (derErrPart DerTlvTy DerBitStrTy rfl) (call1 fTlv (.var src));
      letₕ tag := .projStruct .here (.var t);
      letₕ voff := .projStruct (.there .here) (.var t);
      letₕ vlen := .projStruct (.there (.there .here)) (.var t);
      letₕ noff := .projStruct (.there (.there (.there .here))) (.var t);
      ifₕ ((.var tag !=ₕ u8 0x03#8) ||ₕ (.var vlen ==ₕ size 0#64)) thenₕ derMkInv
      elseₕ
        letₕ unused := .sliceIndex (.var src) (.var voff);
        ifₕ (u8 7#8 <ₕ .var unused) thenₕ derMkInv
        elseₕ ifₕ (.var vlen ==ₕ size 1#64) thenₕ
          ifₕ (.var unused !=ₕ u8 0#8) thenₕ derMkInv
          elseₕ .mkTagged .here (.mkStruct "der_bitstr" false
            (.cons (.var unused) (.cons (.var voff +ₕ size 1#64)
              (.cons (size 0#64) (.cons (.var noff) .nil)))))
        elseₕ ifₕ (.var unused ==ₕ u8 0#8) thenₕ
          .mkTagged .here (.mkStruct "der_bitstr" false
            (.cons (.var unused) (.cons (.var voff +ₕ size 1#64)
              (.cons (.var vlen -ₕ size 1#64) (.cons (.var noff) .nil)))))
        elseₕ
          letₕ last := .sliceIndex (.var src) (.var voff +ₕ .var vlen -ₕ size 1#64);
          letₕ mask := (u8 1#8 <<ₕ .var unused) -ₕ u8 1#8;
          ifₕ (bitAnd (.var last) (.var mask) !=ₕ u8 0#8) thenₕ derMkInv
          elseₕ .mkTagged .here (.mkStruct "der_bitstr" false
            (.cons (.var unused) (.cons (.var voff +ₕ size 1#64)
              (.cons (.var vlen -ₕ size 1#64) (.cons (.var noff) .nil)))))

def derValidateOctetStrBody {V L F} (fTlv : F [.slice .u8] DerTlvResTy) :
    Tup V [.slice .u8] → Expr V L F DerSpanResTy DerSpanResTy
  | (src, ()) =>
      letₕ t := Expr.tryProp (derErrPart DerTlvTy DerSpanTy rfl) (call1 fTlv (.var src));
      ifₕ (.projStruct .here (.var t) !=ₕ u8 0x04#8) thenₕ derMkInv
      elseₕ .mkTagged .here (.mkStruct "der_span" false
        (.cons (.projStruct (.there .here) (.var t))
          (.cons (.projStruct (.there (.there .here)) (.var t))
            (.cons (.projStruct (.there (.there (.there .here))) (.var t)) .nil))))

def derParseSpkiBody {V L F}
    (fTlv : F [.slice .u8] DerTlvResTy)
    (fOid : F [.slice .u8] DerSpanResTy)
    (fBitStr : F [.slice .u8] DerBitStrResTy) :
    Tup V [.slice .u8] → Expr V L F SpkiKeyResTy SpkiKeyResTy
  | (src, ()) =>
      letₕ n := .sliceLen (.var src);
      letₕ tSeq := Expr.tryProp (derErrPart DerTlvTy SpkiKeyTy rfl) (call1 fTlv (.var src));
      letₕ seqTag := .projStruct .here (.var tSeq);
      letₕ seqOff := .projStruct (.there .here) (.var tSeq);
      letₕ seqNext := .projStruct (.there (.there (.there .here))) (.var tSeq);
      ifₕ ((.var seqTag !=ₕ u8 0x30#8) ||ₕ (.var seqNext !=ₕ .var n)) thenₕ derMkInv
      elseₕ
        letₕ seqBody := .subslice (.var src) (.var seqOff) (.var seqNext);
        letₕ seqLen := .sliceLen (.var seqBody);
        letₕ tAlg := Expr.tryProp (derErrPart DerTlvTy SpkiKeyTy rfl) (call1 fTlv (.var seqBody));
        letₕ algTag := .projStruct .here (.var tAlg);
        letₕ algOff := .projStruct (.there .here) (.var tAlg);
        letₕ algLen := .projStruct (.there (.there .here)) (.var tAlg);
        letₕ algNext := .projStruct (.there (.there (.there .here))) (.var tAlg);
        ifₕ (.var algTag !=ₕ u8 0x30#8) thenₕ derMkInv
        elseₕ
          letₕ algBody := .subslice (.var seqBody) (.var algOff) (.var algOff +ₕ .var algLen);
          letₕ algBodyLen := .sliceLen (.var algBody);
          letₕ oid1 := Expr.tryProp (derErrPart DerSpanTy SpkiKeyTy rfl)
            (call1 fOid (.var algBody));
          letₕ oid1Off := .projStruct .here (.var oid1);
          letₕ oid1Len := .projStruct (.there .here) (.var oid1);
          letₕ oid1Next := .projStruct (.there (.there .here)) (.var oid1);
          letₕ oid1Slice := .subslice (.var algBody) (.var oid1Off) (.var oid1Off +ₕ .var oid1Len);
          letₕ keyRest := .subslice (.var seqBody) (.var algNext) (.var seqLen);
          letₕ keyRestLen := .sliceLen (.var keyRest);
          letₕ kbs := Expr.tryProp (derErrPart DerBitStrTy SpkiKeyTy rfl)
            (call1 fBitStr (.var keyRest));
          letₕ kUnused := .projStruct .here (.var kbs);
          letₕ kOff := .projStruct (.there .here) (.var kbs);
          letₕ kLen := .projStruct (.there (.there .here)) (.var kbs);
          letₕ kNext := .projStruct (.there (.there (.there .here))) (.var kbs);
          ifₕ ((.var kNext !=ₕ .var keyRestLen) ||ₕ (.var kUnused !=ₕ u8 0#8)) thenₕ derMkInv
          elseₕ
            letₕ absKeyOff := (.var seqOff +ₕ .var algNext) +ₕ .var kOff;
            ifₕ sliceEqConstExpr oid1Slice oidEd25519 thenₕ
              ifₕ ((.var oid1Next !=ₕ .var algBodyLen) ||ₕ (.var kLen !=ₕ size 32#64)) thenₕ
                derMkInv
              elseₕ .mkTagged .here (.mkStruct "spki_key" false
                (.cons (u8 1#8) (.cons (.var absKeyOff) (.cons (size 32#64) .nil))))
            elseₕ ifₕ sliceEqConstExpr oid1Slice oidEcPubKey thenₕ
              letₕ paramRest := .subslice (.var algBody) (.var oid1Next) (.var algBodyLen);
              letₕ paramLen := .sliceLen (.var paramRest);
              letₕ oid2 := Expr.tryProp (derErrPart DerSpanTy SpkiKeyTy rfl)
                (call1 fOid (.var paramRest));
              letₕ oid2Off := .projStruct .here (.var oid2);
              letₕ oid2Len := .projStruct (.there .here) (.var oid2);
              letₕ oid2Next := .projStruct (.there (.there .here)) (.var oid2);
              letₕ oid2Slice :=
                .subslice (.var paramRest) (.var oid2Off) (.var oid2Off +ₕ .var oid2Len);
              ifₕ ((.var oid2Next !=ₕ .var paramLen) ||ₕ (.var kLen !=ₕ size 65#64)) thenₕ derMkInv
              elseₕ ifₕ (!ₕ sliceEqConstExpr oid2Slice oidPrime256v1) thenₕ derMkInv
              elseₕ ifₕ (.sliceIndex (.var src) (.var absKeyOff) !=ₕ u8 0x04#8) thenₕ derMkInv
              elseₕ .mkTagged .here (.mkStruct "spki_key" false
                (.cons (u8 2#8) (.cons (.var absKeyOff) (.cons (size 65#64) .nil))))
            elseₕ derMkInv

/-- Verified Hare Core `encoding::asn1` DER stdlib module. -/
def asn1Mod : ClosedModule asn1Exports :=
  fun _ _ _ =>
    .letFn (as := [.slice .u8]) (r := DerTlvResTy) "der_next_tlv" derNextTlvBody fun fTlv =>
    .letFn (as := [.slice .u8]) (r := DerSpanResTy) "der_validate_int"
      (derValidateIntBody fTlv) fun fInt =>
    .letFn (as := [.slice .u8]) (r := DerU64ResTy) "der_read_uint64"
      (derReadU64Body fInt) fun fU64 =>
    .letFn (as := [.slice .u8]) (r := DerSpanResTy) "der_validate_oid"
      (derValidateOidBody fTlv) fun fOid =>
    .letFn (as := [.slice .u8]) (r := DerBitStrResTy) "der_validate_bitstring"
      (derValidateBitStrBody fTlv) fun fBitStr =>
    .letFn (as := [.slice .u8]) (r := DerSpanResTy) "der_validate_octetstring"
      (derValidateOctetStrBody fTlv) fun fOctStr =>
    .letFn (as := [.slice .u8]) (r := SpkiKeyResTy) "der_parse_spki_pubkey"
      (derParseSpkiBody fTlv fOid fBitStr) fun fSpki =>
    .export_ (fTlv, fInt, fU64, fOid, fBitStr, fOctStr, fSpki, ())

/-- Compiled `LeanQbe.T.Module` for `asn1Mod`. -/
def asn1TMod : LeanQbe.T.Module := asn1Mod.toT

/-! ## 3. Exported Function Specifications (Total Abort-Freedom `A := False`) -/

def derTlvToVal (t : DerTlvSpec) : Val DerTlvTy :=
  (t.tag.toBitVec, BitVec.ofNat 64 t.valOff, BitVec.ofNat 64 t.valLen,
   BitVec.ofNat 64 t.nextOff, ())

def derSpanToVal (sp : DerSpanSpec) : Val DerSpanTy :=
  (BitVec.ofNat 64 sp.valOff, BitVec.ofNat 64 sp.valLen, BitVec.ofNat 64 sp.nextOff, ())

def derU64ToVal (p : UInt64 × Nat) : Val DerU64Ty :=
  (p.1.toBitVec, BitVec.ofNat 64 p.2, ())

def derBitStrToVal (b : DerBitStrSpec) : Val DerBitStrTy :=
  (b.unusedBits.toBitVec, BitVec.ofNat 64 b.dataOff, BitVec.ofNat 64 b.dataLen,
   BitVec.ofNat 64 b.nextOff, ())

def spkiKeyToVal (k : SpkiKeySpec) : Val SpkiKeyTy :=
  (k.algKind.toBitVec, BitVec.ofNat 64 k.keyOff, BitVec.ofNat 64 k.keyLen, ())

def derResultToVal {α : Type} {okTy : HareTy} (toVal : α → Val okTy) :
    DerResult α → Val (.tagged [okTy, errDerInvalid, errDerTruncated])
  | .ok v => ValTagged.inj (ts := [okTy, errDerInvalid, errDerTruncated]) .here (toVal v)
  | .invalid => ValTagged.inj (ts := [okTy, errDerInvalid, errDerTruncated]) (.there .here) ()
  | .truncated =>
      ValTagged.inj (ts := [okTy, errDerInvalid, errDerTruncated]) (.there (.there .here)) ()

def derFnSpec {α : Type} {okTy : HareTy} (spec : List UInt8 → DerResult α) (toVal : α → Val okTy) :
    FnSpec [.slice .u8] (.tagged [okTy, errDerInvalid, errDerTruncated]) :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧ Q (derResultToVal toVal (spec bs)) m

abbrev derNextTlvSpecFn := derFnSpec derNextTlvSpec derTlvToVal
abbrev derValidateIntSpecFn := derFnSpec derValidateIntSpec derSpanToVal
abbrev derReadU64SpecFn := derFnSpec derReadU64Spec derU64ToVal
abbrev derValidateOidSpecFn := derFnSpec derValidateOidSpec derSpanToVal
abbrev derValidateBitStrSpecFn := derFnSpec derValidateBitStrSpec derBitStrToVal
abbrev derValidateOctetStrSpecFn := derFnSpec derValidateOctetStrSpec derSpanToVal
abbrev derParseSpkiSpecFn := derFnSpec derParseSpkiSpec spkiKeyToVal

/-- Combined export specification tuple for `asn1Mod`. -/
def asn1Specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) asn1Exports :=
  (derNextTlvSpecFn, derValidateIntSpecFn, derReadU64SpecFn, derValidateOidSpecFn,
   derValidateBitStrSpecFn, derValidateOctetStrSpecFn, derParseSpkiSpecFn, ())

end

/-! ## 4. Mathematical Canonicality & Bijection Theorems (`<= std3`) -/

public section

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
    simp only [foldBeNat, Nat.zero_mul, Nat.zero_add] at hge128 ⊢
    unfold derEncodeLen
    simp only [show ¬ bs[2].toNat < 128 by omega, h0l, ↓reduceIte, u8_ofNat_toNat_eq]; rfl
  · have hs : subBytes bs 2 4 = [bs[2]'(by omega), bs[3]'(by omega)] := by
      rw [subBytes_cons_split (by omega) (by omega), sub1 3 (by omega)]
    rw [hs]; simp only [foldBeNat, Nat.zero_mul, Nat.zero_add]
    have h1l := (bs[3]'(by omega)).toNat_lt; let n := bs[2].toNat * 256 + bs[3].toNat
    change derEncodeLen n = _; unfold derEncodeLen
    simp only [show ¬ n < 128 by omega, show ¬ n < 256 by omega,
      show n < 65536 by omega, ↓reduceIte]
    rw [u8_ofNat_eq_of_toNat (by omega : n / 256 = bs[2].toNat),
      u8_ofNat_eq_of_toNat (by omega : n % 256 = bs[3].toNat)]; rfl
  · have hs : subBytes bs 2 5 = [bs[2]'(by omega), bs[3]'(by omega), bs[4]'(by omega)] := by
      rw [subBytes_cons_split (by omega) (by omega),
        subBytes_cons_split (by omega) (by omega), sub1 4 (by omega)]
    rw [hs]; simp only [foldBeNat, Nat.zero_mul, Nat.zero_add]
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
    rw [hs]; simp only [foldBeNat, Nat.zero_mul, Nat.zero_add]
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

private theorem u8_long_len_header (b : UInt8) (hge : ¬ b < 0x80) (hne : b ≠ 0x80) :
    1 ≤ (b &&& 0x7F).toNat ∧ UInt8.ofNat (0x80 + (b &&& 0x7F).toNat) = b := by
  cases b with | ofBitVec b => revert hne hge b; decide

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
theorem der_tlv_canonical {bs : List UInt8} {t : DerTlvSpec}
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
theorem der_int_canonical {bs : List UInt8} {sp : DerSpanSpec}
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
theorem der_oid_canonical {bs : List UInt8} {sp : DerSpanSpec}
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
theorem der_bitstring_canonical {bs : List UInt8} {b : DerBitStrSpec}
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
theorem der_decode_canonical {bs : List UInt8} {v : DerCanonVal}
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
theorem der_decode_injective {bs₁ bs₂ : List UInt8} {v : DerCanonVal}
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
theorem der_tlv_roundtrip (tag : UInt8) (val rest : List UInt8)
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
        (by simp [foldBeNat, hb0 _ h256]) h128
    · by_cases h65k : val.length < 65536
      · simp only [h128, h256, h65k, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons, List.length_nil]
        exact derNextTlv_long_ok tag 0x82 (UInt8.ofNat (val.length / 256))
          [UInt8.ofNat (val.length % 256)] val rest htagF (by decide) (by decide) (by simp)
          (by simp) (hnzOf _ (by omega) (by omega))
          (by simp only [foldBeNat, Nat.zero_mul, Nat.zero_add,
                hb0 (val.length / 256) (by omega), hb0 (val.length % 256) (by omega)]; omega) h128
      · by_cases h16m : val.length < 16777216
        · simp only [h128, h256, h65k, h16m, ↓reduceIte, List.cons_append, List.nil_append,
            List.length_cons, List.length_nil]
          exact derNextTlv_long_ok tag 0x83 (UInt8.ofNat (val.length / 65536))
            [UInt8.ofNat ((val.length / 256) % 256), UInt8.ofNat (val.length % 256)] val rest
            htagF (by decide) (by decide) (by simp) (by simp) (hnzOf _ (by omega) (by omega))
            (by simp only [foldBeNat, Nat.zero_mul, Nat.zero_add,
                  hb0 (val.length / 65536) (by omega), hb0 ((val.length / 256) % 256) (by omega),
                  hb0 (val.length % 256) (by omega)]; omega) h128
        · simp only [h128, h256, h65k, h16m, ↓reduceIte, List.cons_append, List.nil_append,
            List.length_cons, List.length_nil]
          exact derNextTlv_long_ok tag 0x84 (UInt8.ofNat (val.length / 16777216))
            [UInt8.ofNat ((val.length / 65536) % 256), UInt8.ofNat ((val.length / 256) % 256),
             UInt8.ofNat (val.length % 256)] val rest htagF (by decide) (by decide) (by simp)
            (by simp) (hnzOf _ (by omega) (by omega))
            (by simp only [foldBeNat, Nat.zero_mul, Nat.zero_add,
                  hb0 (val.length / 16777216) (by omega),
                  hb0 ((val.length / 65536) % 256) (by omega),
                  hb0 ((val.length / 256) % 256) (by omega),
                  hb0 (val.length % 256) (by omega)]; omega) h128

/-! ## 5. Well-Formedness (`asn1Mod_wf`) -/

local macro "hare_wf_asn1" : tactic =>
  `(tactic| (
    (try dsimp only [Expr.seq, Expr.and_, Expr.or_, Expr.mkTagged, Expr.break_,
      derMkInv, derMkTr])
    repeat
      first
      | exact sliceEqConstExpr_wf (by simp [Tup.zip]) _
      | exact ExprList.Wf.nil
      | refine ExprList.Wf.cons ?_ ?_
      | exact ExprFields.Wf.nil
      | refine ExprFields.Wf.cons ?_ ?_
      | exact Expr.Wf.const _
      | refine Expr.Wf.unop _ ?_
      | refine Expr.Wf.binop _ ?_ ?_
      | refine Expr.Wf.cast _ ?_
      | refine Expr.tryProp_wf _ ?_
      | refine Expr.Wf.mkTuple ?_
      | refine Expr.Wf.projTuple _ ?_
      | refine Expr.Wf.mkStruct _ _ ?_
      | refine Expr.Wf.projStruct _ ?_
      | refine Expr.Wf.sliceLen ?_
      | refine Expr.Wf.sliceIndex ?_ ?_
      | refine Expr.Wf.subslice ?_ ?_ ?_
      | refine Expr.Wf.let_ ?_ (fun _ _ => ?_)
      | refine Expr.Wf.if_ ?_ ?_ ?_
      | refine Expr.Wf.loop ?_ (fun _ _ _ _ _ _ => ?_)
      | refine Expr.Wf.jump (by simp) ?_
      | refine Expr.Wf.call (by simp) ?_
      | (refine Expr.Wf.var ?_; simp [Tup.zip])))

theorem asn1Mod_wf : asn1Mod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂; unfold asn1Mod
  refine Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold derNextTlvBody; hare_wf_asn1)
      fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold derValidateIntBody; hare_wf_asn1)
      fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold derReadU64Body; hare_wf_asn1) fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold derValidateOidBody; hare_wf_asn1)
      fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold derValidateBitStrBody; hare_wf_asn1)
      fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold derValidateOctetStrBody; hare_wf_asn1)
      fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold derParseSpkiBody; hare_wf_asn1) fun _ _ =>
    Module.Wf.export_ (TRel.cons (by simp) (TRel.cons (by simp) (TRel.cons (by simp)
      (TRel.cons (by simp) (TRel.cons (by simp) (TRel.cons (by simp)
        (TRel.cons (by simp) .nil)))))))

/-! ## 6. Shared WP Helpers & Per-Function WP Proofs (`A := False`, `<= std3`) -/

private theorem derTryProp_wp {okTy outTy : HareTy} (hok : okTy.isError = false)
    {α : Type} (toVal : α → Val okTy)
    {e : Expr Val Label FnSpec (.tagged [outTy, errDerInvalid, errDerTruncated])
      (.tagged [okTy, errDerInvalid, errDerTruncated])}
    {res : DerResult α} {Q : Post (.tagged [outTy, errDerInvalid, errDerTruncated])}
    {A : AbortPost} {m : Mem 64}
    {K : Val okTy → Expr Val Label FnSpec (.tagged [outTy, errDerInvalid, errDerTruncated])
      (.tagged [outTy, errDerInvalid, errDerTruncated])}
    (he : ∀ P : Post (.tagged [okTy, errDerInvalid, errDerTruncated]),
      P (derResultToVal toVal res) m → Expr.Wp [] P Q A e m)
    (hInv : res = .invalid →
      Q (ValTagged.inj (ts := [outTy, errDerInvalid, errDerTruncated]) (.there .here) ()) m)
    (hTr : res = .truncated →
      Q (ValTagged.inj (ts := [outTy, errDerInvalid, errDerTruncated])
        (.there (.there .here)) ()) m)
    (hOk : ∀ v, res = .ok v → Expr.Wp [] Q Q A (K (toVal v)) m) :
    Expr.Wp [] Q Q A (.let_ (Expr.tryProp (derErrPart okTy outTy hok) e) K) m := by
  dsimp only [Expr.tryProp, derErrPart, Expr.tryPropArms, Expr.injectUnwrap, Expr.errInjectExpr]
  rw [Expr.Wp, Expr.Wp]; refine he _ ?_
  cases res with
  | ok v =>
      dsimp only [derResultToVal, MatchArms.Wp, ValTagged.inj, Expr.Wp]
      exact hOk v rfl
  | invalid =>
      dsimp only [derResultToVal, MatchArms.Wp, ValTagged.inj, Expr.Wp, CastOp.wp, unwind]
      exact hInv rfl
  | truncated =>
      dsimp only [derResultToVal, MatchArms.Wp, ValTagged.inj, Expr.Wp, CastOp.wp, unwind]
      exact hTr rfl

private theorem derCallTryProp_wp {okTy outTy : HareTy} (hok : okTy.isError = false)
    {α : Type} (spec : List UInt8 → DerResult α) (toVal : α → Val okTy)
    {s : Val (.slice .u8)} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post (.tagged [outTy, errDerInvalid, errDerTruncated])} {A : AbortPost}
    {K : Val okTy → Expr Val Label FnSpec (.tagged [outTy, errDerInvalid, errDerTruncated])
      (.tagged [outTy, errDerInvalid, errDerTruncated])}
    (hs : sliceBytes s bs R m)
    (hInv : spec bs = .invalid →
      Q (ValTagged.inj (ts := [outTy, errDerInvalid, errDerTruncated]) (.there .here) ()) m)
    (hTr : spec bs = .truncated →
      Q (ValTagged.inj (ts := [outTy, errDerInvalid, errDerTruncated])
        (.there (.there .here)) ()) m)
    (hOk : ∀ v, spec bs = .ok v → Expr.Wp [] Q Q A (K (toVal v)) m) :
    Expr.Wp [] Q Q A
      (.let_ (Expr.tryProp (derErrPart okTy outTy hok) (call1 (derFnSpec spec toVal) (.var s))) K)
      m :=
  derTryProp_wp hok toVal
    (fun P hP => by
      dsimp only [Expr.Wp, ExprList.Wp]
      exact ⟨P, fun _ _ => False, ⟨bs, R, hs, hP⟩, fun _ _ h => h, fun _ _ h => h.elim⟩)
    hInv hTr hOk

private theorem derTagNonEmpty_wp {outTy : HareTy} (tagExp : UInt8) (tagBv : BitVec 8)
    (htagBv : tagExp.toBitVec = tagBv := by rfl)
    {s : Val (.slice .u8)} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post (.tagged [outTy, errDerInvalid, errDerTruncated])} {A : AbortPost}
    {K : Val .size → Val .size → Val .size →
      Expr Val Label FnSpec (.tagged [outTy, errDerInvalid, errDerTruncated])
        (.tagged [outTy, errDerInvalid, errDerTruncated])}
    (hs : sliceBytes s bs R m)
    (hInv0 : derNextTlvSpec bs = .invalid →
      Q (ValTagged.inj (ts := [outTy, errDerInvalid, errDerTruncated]) (.there .here) ()) m)
    (hTr0 : derNextTlvSpec bs = .truncated →
      Q (ValTagged.inj (ts := [outTy, errDerInvalid, errDerTruncated])
        (.there (.there .here)) ()) m)
    (hBad : ∀ t, derNextTlvSpec bs = .ok t → (t.tag != tagExp || t.valLen == 0) = true →
      Q (ValTagged.inj (ts := [outTy, errDerInvalid, errDerTruncated]) (.there .here) ()) m)
    (hOk : ∀ t, derNextTlvSpec bs = .ok t → t.valOff + t.valLen = t.nextOff →
      t.nextOff ≤ bs.length → (t.tag != tagExp) = false → 1 ≤ t.valLen →
      (BitVec.ofNat 64 t.valOff).toNat = t.valOff → (BitVec.ofNat 64 t.valLen).toNat = t.valLen →
      Expr.Wp [] Q Q A
        (K (BitVec.ofNat 64 t.valOff) (BitVec.ofNat 64 t.valLen) (BitVec.ofNat 64 t.nextOff)) m) :
    Expr.Wp [] Q Q A
      (letₕ t := Expr.tryProp (derErrPart DerTlvTy outTy rfl) (call1 derNextTlvSpecFn (.var s));
       letₕ tag := .projStruct .here (.var t);
       letₕ voff := .projStruct (.there .here) (.var t);
       letₕ vlen := .projStruct (.there (.there .here)) (.var t);
       letₕ noff := .projStruct (.there (.there (.there .here))) (.var t);
       ifₕ ((.var tag !=ₕ u8 tagBv) ||ₕ (.var vlen ==ₕ size 0#64)) thenₕ derMkInv
       elseₕ K voff vlen noff) m := by
  have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  refine derCallTryProp_wp rfl derNextTlvSpec derTlvToVal hs hInv0 hTr0 fun t ht => ?_
  obtain ⟨hsum, hle, _⟩ := der_tlv_canonical ht
  have hvoffNat : (BitVec.ofNat 64 t.valOff).toNat = t.valOff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvlenNat : (BitVec.ofNat 64 t.valLen).toNat = t.valLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp,
    Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  simp only [derTlvToVal, vs_get_here, vs_get_there]
  refine ifOr_wp (b1 := (t.tag != tagExp)) (b2 := (t.valLen == 0))
    (fun P hP => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [u8_bne_bv t.tag tagExp tagBv htagBv])
    (fun P hP => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
      rwa [bv64_eq_nat t.valLen 0 (by omega) (by decide)])
    (fun hbad => by dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]; exact hBad t ht hbad)
    (fun hok => hOk t ht hsum hle (bool_eq_false_of_imp _ fun h => by simp [h] at hok)
      (by have : t.valLen ≠ 0 := (fun h0 => by simp [h0] at hok); omega) hvoffNat hvlenNat)

private theorem foldBeNat_bound (l : List UInt8) (a : Nat) :
    foldBeNat l a < (a + 1) * 256 ^ l.length := by
  induction l generalizing a with
  | nil => simp [foldBeNat]
  | cons x xs ih =>
      simp only [foldBeNat, List.length_cons]
      have hx := x.toNat_lt; have := ih (a * 256 + x.toNat)
      calc foldBeNat xs (a * 256 + x.toNat)
          < (a * 256 + x.toNat + 1) * 256 ^ xs.length := this
        _ ≤ ((a + 1) * 256) * 256 ^ xs.length := Nat.mul_le_mul_right _ (by omega)
        _ = (a + 1) * 256 ^ (xs.length + 1) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 256]

private theorem derNextTlvBody_wp :
    ∀ args m Q A, derNextTlvSpecFn args m Q A → Func.wpBody derNextTlvBody args m Q A := by
  rintro ⟨src, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  have hUlt : ∀ a b : BitVec 64, a.ult b = true → a.toNat < b.toNat := fun a b h => by
    simpa [BitVec.ult] using h
  have hNult : ∀ a b : BitVec 64, a.ult b = false → ¬ a.toNat < b.toNat := fun a b h => by
    simpa [BitVec.ult] using h
  unfold Func.wpBody derNextTlvBody
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  dsimp only [BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hlt2
    have h2 : bs.length < 2 := by have := hUlt _ _ hlt2; simp at this; omega
    dsimp only [derMkTr, Expr.Wp, Expr.mkTagged, CastOp.wp]
    unfold derNextTlvSpec at hQ; simp only [h2, ↓reduceDIte] at hQ; exact hQ
  · intro hge2
    have h2 : ¬ bs.length < 2 := by have := hNult _ _ hge2; simp at this; omega
    unfold derNextTlvSpec at hQ; simp only [h2, ↓reduceDIte] at hQ
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
    have h0lt : (0#64 : BitVec 64).toNat < src.len.toNat := by simp; omega
    simp only [h0lt, ↓reduceIte]; obtain ⟨p0, hp0, hload0⟩ := sliceBytes_load hs h0lt
    refine ⟨p0, _, hp0, hload0, ?_⟩
    let tag := bs[0]'(by omega)
    have h0eq : bs[(0#64 : BitVec 64).toNat]'(by omega) = tag := rfl
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp]
    rw [Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]; rw [h0eq]
    change (((tag &&& 0x1F).toBitVec == 0x1F#8) = true → _) ∧
      (((tag &&& 0x1F).toBitVec == 0x1F#8) = false → _)
    rw [u8_beq_bv (tag &&& 0x1F) 0x1F 0x1F#8]
    constructor
    · intro hht
      dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
      simp only [show ((bs[0]'(by omega) &&& 0x1F) == 0x1F) = true from hht, ↓reduceIte] at hQ
      exact hQ
    · intro hnht
      simp only [show ((bs[0]'(by omega) &&& 0x1F) == 0x1F) = false from hnht,
        Bool.false_eq_true, ↓reduceIte] at hQ
      rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
      have h1lt : (1#64 : BitVec 64).toNat < src.len.toNat := by simp; omega
      simp only [h1lt, ↓reduceIte]; obtain ⟨p1, hp1, hload1⟩ := sliceBytes_load hs h1lt
      refine ⟨p1, _, hp1, hload1, ?_⟩
      let b1 := bs[1]'(by omega)
      have h1eq : bs[(1#64 : BitVec 64).toNat]'(by omega) = b1 := rfl
      rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
      rw [h1eq, u8_lt_bv b1 0x80 0x80#8]
      constructor
      · intro hshort
        have hsT : b1 < 0x80 := of_decide_eq_true hshort
        simp only [show bs[1]'(by omega) < 0x80 from hsT, ↓reduceIte] at hQ
        dsimp only [Expr.Wp, ExprFields.Wp, BinOp.wp, HareCmp.evalBits, CastOp.wp,
          derMkTr, Expr.mkTagged]
        have hvNat : (evalIntCast .u8 .size b1.toBitVec).toNat = b1.toNat :=
          evalIntCast_u8_toNat .size rfl b1
        have hsub2 : (src.len - 2#64).toNat = bs.length - 2 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
        constructor
        · intro htr
          have hlt : bs.length - 2 < b1.toNat := by have := hUlt _ _ htr; omega
          simp only [show bs.length - 2 < (bs[1]'(by omega)).toNat from hlt, ↓reduceIte] at hQ
          exact hQ
        · intro hfit
          have hge : ¬ bs.length - 2 < b1.toNat := by have := hNult _ _ hfit; omega
          simp only [show ¬ bs.length - 2 < (bs[1]'(by omega)).toNat from hge, ↓reduceIte] at hQ
          have hvBv : evalIntCast .u8 .size b1.toBitVec = BitVec.ofNat 64 b1.toNat :=
            BitVec.eq_of_toNat_eq (by rw [hvNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          have hnxBv : 2#64 + evalIntCast .u8 .size b1.toBitVec =
              BitVec.ofNat 64 (2 + b1.toNat) :=
            BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_add, hvNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]; simp; omega)
          rw [hnxBv, hvBv]; exact hQ
      · intro hnshort
        have hsF : ¬ b1 < 0x80 := fun h => absurd (decide_eq_true h) (by simp [hnshort])
        simp only [show ¬ bs[1]'(by omega) < 0x80 from hsF, ↓reduceIte] at hQ
        rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
        rw [u8_beq_bv b1 0x80 0x80#8]
        constructor
        · intro hindef
          dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
          simp only [show (bs[1]'(by omega) == 0x80) = true from hindef, ↓reduceIte] at hQ
          exact hQ
        · intro hndef
          simp only [show (bs[1]'(by omega) == 0x80) = false from hndef,
            Bool.false_eq_true, ↓reduceIte] at hQ
          rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, CastOp.wp]
          let nOctBv : BitVec 64 := evalIntCast .u8 .size (b1.toBitVec &&& 0x7F#8)
          have hnOctNat : nOctBv.toNat = (b1 &&& 0x7F).toNat :=
            evalIntCast_u8_toNat .size rfl (b1 &&& 0x7F)
          have ⟨hn1, _⟩ := u8_long_len_header b1 hsF (by simpa using hndef)
          rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
          constructor
          · intro hgt4
            have hgt4N : (b1 &&& 0x7F).toNat > 4 := by
              have : 4 < nOctBv.toNat := by simpa [BitVec.ult, IntTy.width] using hgt4
              omega
            have h4 : ((b1 &&& 0x7F).toNat == 0 || (b1 &&& 0x7F).toNat > 4) = true :=
              Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hgt4N))
            dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
            dsimp only [b1] at h4; simp only [h4, ↓reduceDIte] at hQ; exact hQ
          · intro hle4
            have hnLe4 : (b1 &&& 0x7F).toNat ≤ 4 := by
              have : ¬ 4 < nOctBv.toNat := by simpa [BitVec.ult, IntTy.width] using hle4
              omega
            have h4 : ((b1 &&& 0x7F).toNat == 0 || (b1 &&& 0x7F).toNat > 4) = false :=
              bool_eq_false_of_imp _ fun h => by
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega
            dsimp only [b1] at h4; simp only [h4, Bool.false_eq_true, ↓reduceDIte] at hQ
            have h2pN : (2#64 + nOctBv).toNat = 2 + (b1 &&& 0x7F).toNat := by
              rw [BitVec.toNat_add, hnOctNat]; simp only [BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)]
            rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp]
            rw [Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
            constructor
            · intro hhdrTr
              have htr : bs.length < 2 + (b1 &&& 0x7F).toNat := by
                have : src.len.toNat < (2#64 + nOctBv).toNat := by
                  simpa [BitVec.ult, IntTy.width] using hhdrTr
                omega
              dsimp only [derMkTr, Expr.Wp, Expr.mkTagged, CastOp.wp]
              simp only [show bs.length < 2 + (bs[1]'(by omega) &&& 0x7F).toNat from htr,
                ↓reduceDIte] at hQ; exact hQ
            · intro hhdrOk
              have hok : ¬ bs.length < 2 + (b1 &&& 0x7F).toNat := by
                have : ¬ src.len.toNat < (2#64 + nOctBv).toNat := by
                  simpa [BitVec.ult, IntTy.width] using hhdrOk
                omega
              simp only [show ¬ bs.length < 2 + (bs[1]'(by omega) &&& 0x7F).toNat from hok,
                ↓reduceDIte] at hQ
              have h2lt : (2#64 : BitVec 64).toNat < src.len.toNat := by simp; omega
              rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
              dsimp only [BinOp.wp, HareCmp.evalBits]
              simp only [h2lt, ↓reduceIte]; obtain ⟨p2, hp2, hload2⟩ := sliceBytes_load hs h2lt
              refine ⟨p2, _, hp2, hload2, ?_, ?_⟩
              · intro hz
                have hzB : (bs[2]'(by omega) == 0) = true :=
                  beq_iff_eq.mpr (UInt8.toBitVec_inj.mp (by simpa [IntTy.width] using hz))
                dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
                simp only [hzB, ↓reduceIte] at hQ; exact hQ
              · intro hnz
                have hnzB : (bs[2]'(by omega) == 0) = false := bool_eq_false_of_imp _ fun h =>
                  (by simpa [IntTy.width] using hnz : (bs[2]'(by omega)).toBitVec ≠ 0#8)
                    (congrArg UInt8.toBitVec (eq_of_beq h))
                simp only [hnzB, Bool.false_eq_true, ↓reduceIte] at hQ
                rw [Expr.Wp, Expr.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp, Expr.Wp,
                  ExprList.Wp]; dsimp only [ValTuple.ofTup]
                intro Inv hclosed
                let nOct := (b1 &&& 0x7F).toNat
                let vlenSpec := foldBeNat (subBytes bs 2 (2 + nOct)) 0
                have hvlenLt : vlenSpec < 2 ^ 32 := by
                  have h1 := foldBeNat_bound (subBytes bs 2 (2 + nOct)) 0
                  rw [subBytes_length (by omega) (by omega),
                    show 2 + nOct - 2 = nOct by omega] at h1
                  have : 256 ^ nOct ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
                  omega
                have hAfterLoop : Expr.Wp [] Q Q A
                    (ifₕ (.var (BitVec.ofNat 64 vlenSpec) <ₕ size 128#64) thenₕ derMkInv
                     elseₕ
                       letₕ hdr := size 2#64 +ₕ .var nOctBv;
                       ifₕ (.var src.len -ₕ .var hdr <ₕ .var (BitVec.ofNat 64 vlenSpec)) thenₕ
                         derMkTr
                       elseₕ .mkTagged .here (.mkStruct "der_tlv" false
                         (.cons (.var tag) (.cons (.var hdr)
                           (.cons (.var (BitVec.ofNat 64 vlenSpec))
                             (.cons (.var hdr +ₕ .var (BitVec.ofNat 64 vlenSpec)) .nil)))))) m := by
                  have hvNat : (BitVec.ofNat 64 vlenSpec).toNat = vlenSpec := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  dsimp only [derMkInv, derMkTr, Expr.Wp, ExprFields.Wp, BinOp.wp, HareCmp.evalBits,
                    Expr.mkTagged, CastOp.wp]
                  constructor
                  · intro hlt128
                    have h128 : vlenSpec < 128 := by have := hUlt _ _ hlt128; simp at this; omega
                    dsimp only [vlenSpec, nOct, b1] at h128; simp only [h128, ↓reduceIte] at hQ
                    exact hQ
                  · intro hge128
                    have h128 : ¬ vlenSpec < 128 := by
                      have := hNult _ _ hge128; simp at this; omega
                    dsimp only [vlenSpec, nOct, b1] at h128; simp only [h128, ↓reduceIte] at hQ
                    have hsubH : (src.len - (2#64 + nOctBv)).toNat = bs.length - (2 + nOct) := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hlenS, h2pN]
                    constructor
                    · intro htr
                      have hlt : bs.length - (2 + nOct) < vlenSpec := by
                        have := hUlt _ _ htr; omega
                      dsimp only [vlenSpec, nOct, b1] at hlt; simp only [hlt, ↓reduceIte] at hQ
                      exact hQ
                    · intro hfit
                      have hge : ¬ bs.length - (2 + nOct) < vlenSpec := by
                        have := hNult _ _ hfit; omega
                      dsimp only [vlenSpec, nOct, b1] at hge; simp only [hge, ↓reduceIte] at hQ
                      rw [show (2#64 + nOctBv) + BitVec.ofNat 64 vlenSpec =
                          BitVec.ofNat 64 (2 + nOct + vlenSpec) from BitVec.eq_of_toNat_eq (by
                            rw [BitVec.toNat_add, h2pN, hvNat, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega)]),
                        show 2#64 + nOctBv = BitVec.ofNat 64 (2 + nOct) from
                          BitVec.eq_of_toNat_eq (by
                            rw [h2pN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
                      exact hQ
                have hinv : ∀ d (k acc : BitVec 64),
                    k.toNat + d = nOct → acc.toNat < 256 ^ k.toNat →
                    foldBeNat (subBytes bs (2 + k.toNat) (2 + nOct)) acc.toNat = vlenSpec →
                    Inv (k, acc, ()) m := by
                  intro d; induction d with
                  | zero =>
                      intro k acc hkd _ hfeq; apply hclosed
                      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, List.length_nil]
                      simp only [vt_get_here, vt_get_there]
                      have hult : k.ult nOctBv = false := by
                        simpa [BitVec.ult] using (by omega : ¬ k.toNat < nOctBv.toNat)
                      dsimp only [nOctBv] at hult
                      refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
                      rw [show subBytes bs (2 + k.toNat) (2 + nOct) = [] by
                        rw [show 2 + k.toNat = 2 + nOct by omega]; simp [subBytes]] at hfeq
                      simp only [foldBeNat] at hfeq
                      rw [show acc = BitVec.ofNat 64 vlenSpec from BitVec.eq_of_toNat_eq (by
                        rw [hfeq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
                      exact hAfterLoop
                  | succ d ih =>
                      intro k acc hkd haccLt hfeq; apply hclosed
                      dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, HareCmp.evalBits, CastOp.wp,
                        ValTuple.ofTup, List.length_nil]
                      simp only [vt_get_here, vt_get_there]
                      have hult : k.ult nOctBv = true := by
                        simpa [BitVec.ult] using (by omega : k.toNat < nOctBv.toNat)
                      dsimp only [nOctBv] at hult
                      refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
                      have h2k : (2#64 + k).toNat = 2 + k.toNat := by
                        rw [BitVec.toNat_add]; simp; omega
                      have h2kLt : (2#64 + k).toNat < src.len.toNat := by omega
                      simp only [h2kLt, ↓reduceIte]
                      obtain ⟨pk, hpk, hloadk⟩ := sliceBytes_load hs h2kLt
                      refine ⟨pk, _, hpk, hloadk, ?_⟩
                      let bk := bs[(2#64 + k).toNat]'(by omega)
                      have hbkEq : bk = bs[2 + k.toNat]'(by omega) := by dsimp only [bk]; congr 1
                      have hbkNat := evalIntCast_u8_toNat .size rfl bk
                      have hpow3 : 256 ^ k.toNat ≤ 256 ^ 3 :=
                        Nat.pow_le_pow_right (by decide) (by omega)
                      have hacc'Nat : (acc * 256#64 + evalIntCast .u8 .size bk.toBitVec).toNat =
                          acc.toNat * 256 + bk.toNat := by
                        have hltB := bk.toNat_lt
                        rw [BitVec.toNat_add, BitVec.toNat_mul, hbkNat]; simp; omega
                      have hk'Nat : (k + 1#64).toNat = k.toNat + 1 := by
                        rw [BitVec.toNat_add]; simp; omega
                      refine ih (k + 1#64) (acc * 256#64 + evalIntCast .u8 .size bk.toBitVec)
                        (by omega) ?_ ?_
                      · rw [hk'Nat, hacc'Nat, Nat.pow_succ]; have := bk.toNat_lt; omega
                      · rw [hk'Nat, hacc'Nat, hbkEq]
                        rw [subBytes_cons_split (by omega) (by omega)] at hfeq
                        simpa [foldBeNat, Nat.add_assoc] using hfeq
                exact hinv nOct 0#64 0#64 (by simp) (by simp) (by simp [vlenSpec])

private theorem derValidateIntBody_wp :
    ∀ args m Q A, derValidateIntSpecFn args m Q A →
      Func.wpBody (derValidateIntBody derNextTlvSpecFn) args m Q A := by
  rintro ⟨src, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody derValidateIntBody; unfold derValidateIntSpec at hQ
  refine derTagNonEmpty_wp 0x02 0x02#8 rfl hs
    (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ)
    (fun t ht hbad => by
      rw [ht] at hQ; dsimp only at hQ
      rcases Bool.or_eq_true_iff.mp hbad with ht1 | hv0
      · simp only [ht1, ↓reduceIte] at hQ; exact hQ
      · have hnil : subBytes bs t.valOff (t.valOff + t.valLen) = [] := by
          simp [eq_of_beq hv0, subBytes]
        by_cases htg : (t.tag != 0x02) = true <;> (simp_all [derIntValidBytes]; exact hQ))
    fun t ht hsum hle htgF hvpos hvoffNat _ => ?_
  rw [ht] at hQ; simp only [htgF, Bool.false_eq_true, ↓reduceIte] at hQ
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
  rw [bv64_eq_nat t.valLen 1 (by omega) (by decide)]
  constructor
  · intro h1
    have h1n : t.valLen = 1 := eq_of_beq h1
    have hsub1 : subBytes bs t.valOff (t.valOff + t.valLen) = [bs[t.valOff]'(by omega)] := by
      rw [h1n, subBytes_cons_split (by omega) (by omega)]; simp [subBytes]
    simp only [hsub1, derIntValidBytes, ↓reduceIte] at hQ
    dsimp only [Expr.Wp, ExprFields.Wp, Expr.mkTagged, CastOp.wp]
    simpa [derResultToVal, derSpanToVal] using hQ
  · intro hn1
    have hge2 : 2 ≤ t.valLen := by have : t.valLen ≠ 1 := (fun h => by simp [h] at hn1); omega
    have h0lt : (BitVec.ofNat 64 t.valOff).toNat < src.len.toNat := by omega
    have h1Nat : (BitVec.ofNat 64 t.valOff + 1#64).toNat = t.valOff + 1 := by
      rw [BitVec.toNat_add, hvoffNat]; simp; omega
    have h1lt : (BitVec.ofNat 64 t.valOff + 1#64).toNat < src.len.toNat := by omega
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
    simp only [h0lt, ↓reduceIte]; obtain ⟨p0, hp0, hload0⟩ := sliceBytes_load hs h0lt
    refine ⟨p0, _, hp0, hload0, ?_⟩
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp]; rw [Expr.Wp]
    simp only [h1lt, ↓reduceIte]; obtain ⟨p1, hp1, hload1⟩ := sliceBytes_load hs h1lt
    refine ⟨p1, _, hp1, hload1, ?_⟩
    let b0 := bs[t.valOff]'(by omega); let b1 := bs[t.valOff + 1]'(by omega)
    have hb0Eq : bs[(BitVec.ofNat 64 t.valOff).toNat]'(by omega) = b0 := by congr 1
    have hb1Eq : bs[(BitVec.ofNat 64 t.valOff + 1#64).toNat]'(by omega) = b1 := by congr 1
    rw [hb0Eq, hb1Eq]
    have hsub2 : subBytes bs t.valOff (t.valOff + t.valLen) =
        b0 :: b1 :: subBytes bs (t.valOff + 2) (t.valOff + t.valLen) := by
      rw [subBytes_cons_split (by omega) (by omega), subBytes_cons_split (by omega) (by omega)]
    rw [hsub2] at hQ; dsimp only [derIntValidBytes] at hQ
    have hcond : ∀ (x y : UInt8),
        ((x.toBitVec == 0x00#8) = (x == 0x00)) ∧ (y.toBitVec.ult 0x80#8 = decide (y < 0x80)) ∧
        ((x.toBitVec == 0xFF#8) = (x == 0xFF)) ∧ ((0x80#8).ule y.toBitVec = decide (y ≥ 0x80)) :=
      fun ⟨x⟩ ⟨y⟩ =>
        ⟨by revert x; decide, by revert y; decide, by revert x; decide, by revert y; decide⟩
    have ⟨hc1, hc2, hc3, hc4⟩ := hcond b0 b1
    dsimp only [derMkInv, Expr.Wp, ExprFields.Wp, Expr.or_, Expr.and_, BinOp.wp, HareCmp.evalBits,
      Expr.mkTagged, CastOp.wp]
    rw [hc1, hc2, hc3, hc4]
    cases h1 : (b0 == 0x00) <;> cases h2 : decide (b1 < 0x80) <;>
      cases h3 : (b0 == 0xFF) <;> cases h4 : decide (b1 ≥ 0x80) <;>
      simp_all [derResultToVal, derSpanToVal]

private theorem derReadU64Body_wp :
    ∀ args m Q A, derReadU64SpecFn args m Q A →
      Func.wpBody (derReadU64Body derValidateIntSpecFn) args m Q A := by
  rintro ⟨src, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody derReadU64Body; unfold derReadU64Spec at hQ
  refine derCallTryProp_wp rfl derValidateIntSpec derSpanToVal hs
    (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ) fun sp hsp => ?_
  rw [hsp] at hQ; dsimp only at hQ
  obtain ⟨hsum, hle, hintV, _⟩ := der_int_canonical hsp
  have hvpos : 1 ≤ sp.valLen := by
    cases hl : subBytes bs sp.valOff sp.nextOff with
    | nil => rw [hl] at hintV; cases hintV
    | cons _ _ =>
        have := congrArg List.length hl
        rw [subBytes_length (by omega) hle] at this; simp at this; omega
  have hvoffNat : (BitVec.ofNat 64 sp.valOff).toNat = sp.valOff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvlenNat : (BitVec.ofNat 64 sp.valLen).toNat = sp.valLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  simp only [derSpanToVal, vs_get_here, vs_get_there]; rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  have h0lt : (BitVec.ofNat 64 sp.valOff).toNat < src.len.toNat := by omega
  simp only [h0lt, ↓reduceIte]; obtain ⟨p0, hp0, hload0⟩ := sliceBytes_load hs h0lt
  refine ⟨p0, _, hp0, hload0, ?_⟩
  let b0 := bs[sp.valOff]'(by omega)
  rw [show bs[(BitVec.ofNat 64 sp.valOff).toNat]'(by omega) = b0 by congr 1]
  have hsubCons : subBytes bs sp.valOff (sp.valOff + sp.valLen) =
      b0 :: subBytes bs (sp.valOff + 1) (sp.valOff + sp.valLen) :=
    subBytes_cons_split (by omega) (by omega)
  rw [hsubCons] at hQ; dsimp only at hQ
  have hgt9 : (9#64 : BitVec 64).ult (BitVec.ofNat 64 sp.valLen) = decide (sp.valLen > 9) :=
    Bool.eq_iff_iff.mpr <| by simp only [BitVec.ult, decide_eq_true_eq, hvlenNat]; simp
  refine ifOr_wp (b1 := decide (b0 ≥ 0x80)) (b2 := decide (sp.valLen > 9))
    (fun P hP => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [u8_ule_bv b0 0x80 0x80#8])
    (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [hgt9])
    (fun hbad => by
      dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
      simp only [hbad, Bool.true_or, ↓reduceIte] at hQ; exact hQ)
    fun hok => ?_
  simp only [hok, Bool.false_or] at hQ
  refine ifAnd_wp (b1 := (sp.valLen == 9)) (b2 := (b0 != 0x00))
    (fun P hP => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
      rwa [bv64_eq_nat sp.valLen 9 (by omega) (by decide)])
    (fun P hP => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [u8_bne_bv b0 0x00 0x00#8])
    (fun hbad9 => by
      dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
      simp only [hbad9, ↓reduceIte] at hQ; exact hQ)
    fun hok9 => ?_
  simp only [hok9, Bool.false_eq_true, ↓reduceIte] at hQ
  rw [Expr.Wp, Expr.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp]
  dsimp only [ValTuple.ofTup]; intro Inv hclosed
  let targetVal : UInt64 := foldBeU64 (b0 :: subBytes bs (sp.valOff + 1) (sp.valOff + sp.valLen)) 0
  have hinv : ∀ d (k : BitVec 64) (acc : UInt64),
      k.toNat + d = sp.valLen →
      foldBeU64 (subBytes bs (sp.valOff + k.toNat) (sp.valOff + sp.valLen)) acc = targetVal →
      Inv (k, acc.toBitVec, ()) m := by
    intro d; induction d with
    | zero =>
        intro k acc hkd hfeq; apply hclosed
        dsimp only [Expr.Wp, ExprFields.Wp, BinOp.wp, HareCmp.evalBits, Expr.mkTagged, CastOp.wp,
          List.length_nil, Nat.sub_self, unwind]
        simp only [vt_get_here, vt_get_there]
        have hult : k.ult (BitVec.ofNat 64 sp.valLen) = false := by
          simpa [BitVec.ult, hvlenNat] using (by omega : ¬ k.toNat < sp.valLen)
        refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
        rw [show subBytes bs (sp.valOff + k.toNat) (sp.valOff + sp.valLen) = [] by
          rw [show sp.valOff + k.toNat = sp.valOff + sp.valLen by omega]; simp [subBytes]] at hfeq
        simp only [foldBeU64] at hfeq; rw [hfeq]
        change Q _ m; simpa [derResultToVal, derU64ToVal] using hQ
    | succ d ih =>
        intro k acc hkd hfeq; apply hclosed
        dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, HareCmp.evalBits, CastOp.wp, ValTuple.ofTup,
          List.length_nil, Nat.sub_self, unwind]
        simp only [vt_get_here, vt_get_there]
        have hult : k.ult (BitVec.ofNat 64 sp.valLen) = true := by
          simpa [BitVec.ult, hvlenNat] using (by omega : k.toNat < sp.valLen)
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
        have hidxNat : (BitVec.ofNat 64 sp.valOff + k).toNat = sp.valOff + k.toNat := by
          rw [BitVec.toNat_add, hvoffNat]; exact Nat.mod_eq_of_lt (by omega)
        have hidxLt : (BitVec.ofNat 64 sp.valOff + k).toNat < src.len.toNat := by omega
        simp only [hidxLt, ↓reduceIte]; obtain ⟨pk, hpk, hloadk⟩ := sliceBytes_load hs hidxLt
        refine ⟨pk, _, hpk, hloadk, ?_⟩
        let bk := bs[(BitVec.ofNat 64 sp.valOff + k).toNat]'(by omega)
        have hbkEq : bk = bs[sp.valOff + k.toNat]'(by omega) := by dsimp only [bk]; congr 1
        have hstepBv : acc.toBitVec * 256#64 + evalIntCast .u8 .u64 bk.toBitVec =
            (acc * 256 + bk.toUInt64).toBitVec := by
          rw [show evalIntCast .u8 .u64 bk.toBitVec = bk.toUInt64.toBitVec from
            BitVec.eq_of_toNat_eq (by rw [evalIntCast_u8_toNat .u64 rfl bk]; rfl)]; rfl
        have hk' : (k + 1#64).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        rw [hstepBv]; refine ih (k + 1#64) (acc * 256 + bk.toUInt64) (by omega) ?_
        rw [hk', hbkEq]; rw [subBytes_cons_split (by omega) (by omega)] at hfeq
        simpa [foldBeU64, Nat.add_assoc] using hfeq
  exact hinv sp.valLen 0#64 0 (by simp) (by dsimp only [targetVal]; rw [← hsubCons]; simp)

private theorem derValidateOidBody_wp :
    ∀ args m Q A, derValidateOidSpecFn args m Q A →
      Func.wpBody (derValidateOidBody derNextTlvSpecFn) args m Q A := by
  rintro ⟨src, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody derValidateOidBody; unfold derValidateOidSpec at hQ
  refine derTagNonEmpty_wp 0x06 0x06#8 rfl hs
    (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ)
    (fun t ht hbad => by
      rw [ht] at hQ; dsimp only at hQ
      rcases Bool.or_eq_true_iff.mp hbad with ht1 | hv0
      · simp only [ht1, ↓reduceIte] at hQ; exact hQ
      · have hnil : subBytes bs t.valOff (t.valOff + t.valLen) = [] := by
          simp [eq_of_beq hv0, subBytes]
        by_cases htg : (t.tag != 0x06) = true <;> (simp_all [derOidValidBytes]; exact hQ))
    fun t ht hsum hle htgF hvpos hvoffNat hvlenNat => ?_
  rw [ht] at hQ; simp only [htgF, Bool.false_eq_true, ↓reduceIte] at hQ
  let val := subBytes bs t.valOff (t.valOff + t.valLen)
  have hvalLen : val.length = t.valLen := by rw [subBytes_length (by omega) (by omega)]; omega
  have hvalNe : val.isEmpty = false := by
    cases h : val with | nil => rw [h] at hvalLen; simp at hvalLen; omega | cons _ _ => rfl
  simp only [derOidValidBytes, show (subBytes bs t.valOff (t.valOff + t.valLen)).isEmpty = false
    from hvalNe, Bool.not_false, Bool.true_and,
    show (subBytes bs t.valOff (t.valOff + t.valLen)).length = t.valLen from hvalLen] at hQ
  rw [Expr.Wp, Expr.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp,
    Expr.Wp, ExprList.Wp]; dsimp only [ValTuple.ofTup]; intro Inv hclosed
  have hAfter : ∀ okB : Bool, okB = derOidValidLoop val true 0 t.valLen →
      Expr.Wp [] Q Q A (ifₕ .var okB thenₕ
        .mkTagged .here (.mkStruct "der_span" false
          (.cons (.var (BitVec.ofNat 64 t.valOff))
            (.cons (.var (BitVec.ofNat 64 t.valLen))
              (.cons (.var (BitVec.ofNat 64 t.nextOff)) .nil)))) elseₕ derMkInv) m := by
    rintro _ rfl; dsimp only [derMkInv, Expr.Wp, ExprFields.Wp, Expr.mkTagged, CastOp.wp]
    exact ⟨fun hT => by dsimp only [val] at hT; simp only [hT, ↓reduceIte] at hQ
                        simpa [derResultToVal, derSpanToVal] using hQ,
      fun hF => by dsimp only [val] at hF; simp only [hF, Bool.false_eq_true, ↓reduceIte] at hQ
                   exact hQ⟩
  have hinv : ∀ d (k arcB : BitVec 64) (atStart : Bool),
      k.toNat + d = t.valLen → arcB.toNat ≤ 8 →
      derOidValidLoop val atStart arcB.toNat d = derOidValidLoop val true 0 t.valLen →
      Inv (k, atStart, arcB, ()) m := by
    intro d; induction d with
    | zero =>
        intro k arcB atStart hkd _ hrel; apply hclosed
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, List.length_nil, Nat.sub_self, unwind]
        simp only [vt_get_here, vt_get_there]
        have hult : k.ult (BitVec.ofNat 64 t.valLen) = false := by
          simpa [BitVec.ult, hvlenNat] using (by omega : ¬ k.toNat < t.valLen)
        refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
        conv at hrel => lhs; unfold derOidValidLoop
        exact hAfter atStart hrel
    | succ d ih =>
        intro k arcB atStart hkd harc hrel; apply hclosed
        dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, HareCmp.evalBits, Expr.and_, ValTuple.ofTup,
          List.length_nil]
        simp only [vt_get_here, vt_get_there]
        have hult : k.ult (BitVec.ofNat 64 t.valLen) = true := by
          simpa [BitVec.ult, hvlenNat] using (by omega : k.toNat < t.valLen)
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
        have hidxNat : (BitVec.ofNat 64 t.valOff + k).toNat = t.valOff + k.toNat := by
          rw [BitVec.toNat_add, hvoffNat, Nat.mod_eq_of_lt (by omega)]
        have hidxLt : (BitVec.ofNat 64 t.valOff + k).toNat < src.len.toNat := by omega
        simp only [hidxLt, ↓reduceIte]; obtain ⟨pk, hpk, hloadk⟩ := sliceBytes_load hs hidxLt
        refine ⟨pk, _, hpk, hloadk, ?_⟩
        let b := bs[t.valOff + k.toNat]'(by omega)
        rw [show bs[(BitVec.ofNat 64 t.valOff + k).toNat]'(by omega) = b by congr 1]
        have hgetD : val.getD (val.length - (d + 1)) 0 = b := by
          rw [hvalLen, show t.valLen - (d + 1) = k.toNat by omega]
          show val[k.toNat]?.getD 0 = b
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
            subBytes_getElem (by omega) (by omega)]
        have harc8 : (8#64 : BitVec 64).ule arcB = decide (arcB.toNat ≥ 8) :=
          Bool.eq_iff_iff.mpr <| by simp only [BitVec.ule, decide_eq_true_eq]; simp
        have hk' : (k + 1#64).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        have hbCont : ((b.toBitVec &&& 0x80#8) != 0#8) = ((b &&& 0x80) != 0) :=
          u8_bne_bv (b &&& 0x80) 0 0#8
        conv at hrel => lhs; unfold derOidValidLoop
        rw [hgetD] at hrel; rw [u8_beq_bv b 0x80 0x80#8, hbCont, harc8]
        let brkF : Prop := unwind (0 - 0) [] (fun m'' =>
          (false = true → Expr.Wp [] Q Q A (.mkTagged .here (.mkStruct "der_span" false
            (.cons (.var (BitVec.ofNat 64 t.valOff)) (.cons (.var (BitVec.ofNat 64 t.valLen))
              (.cons (.var (BitVec.ofNat 64 t.nextOff)) .nil))))) m'') ∧
          (True → Expr.Wp [] Q Q A derMkInv m'')) m
        have hRetF : derOidValidLoop val true 0 t.valLen = false → brkF := fun hF => by
          have := hAfter false hF.symm; dsimp only [Expr.Wp] at this
          exact ⟨fun h => absurd h (by decide), fun _ => this.2 rfl⟩
        by_cases hst80 : (atStart && (b == 0x80)) = true
        · have hRet' := hRetF (by simpa [hst80] using hrel.symm)
          dsimp only [brkF] at hRet'; cases atStart <;> cases h8 : (b == 0x80) <;> simp_all
        · have hstF : (atStart && (b == 0x80)) = false := bool_eq_false_of_imp _ hst80
          simp only [hstF, Bool.false_eq_true, ↓reduceIte] at hrel
          have hCont : (((b &&& 0x80) != 0) = true →
              (decide (arcB.toNat ≥ 8) = true → brkF) ∧
              (decide (arcB.toNat ≥ 8) = false → Inv (k + 1#64, false, arcB + 1#64, ()) m)) ∧
              (((b &&& 0x80) != 0) = false → Inv (k + 1#64, true, 0#64, ()) m) := by
            refine ⟨fun hc => ?_, fun hnc => ?_⟩
            · simp only [hc, ↓reduceIte] at hrel
              refine ⟨fun ha8 => hRetF (by simpa [of_decide_eq_true ha8] using hrel.symm),
                fun ha8 => ?_⟩
              have h8 : ¬ arcB.toNat ≥ 8 := fun h => absurd (decide_eq_true h) (by simp [ha8])
              have ha' : (arcB + 1#64).toNat = arcB.toNat + 1 := by
                rw [BitVec.toNat_add]; simp; omega
              exact ih (k + 1#64) (arcB + 1#64) false (by omega) (by omega)
                (by simpa [h8, ha'] using hrel)
            · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hrel
              exact ih (k + 1#64) 0#64 true (by omega) (by simp) (by simpa using hrel)
          cases atStart <;> cases h8 : (b == 0x80) <;>
            simp only [h8, Bool.true_and, Bool.false_and] at hstF
          all_goals try cases hstF
          all_goals exact ⟨fun h => by
              first | exact absurd h (by decide)
                    | exact ⟨fun h' => absurd h' (by decide), fun _ => hCont⟩,
            fun h => by
              first | exact absurd h (by decide)
                    | exact ⟨fun h' => absurd h' (by decide), fun _ => hCont⟩⟩
  exact hinv t.valLen 0#64 0#64 true (by simp) (by simp) rfl

private theorem derValidateBitStrBody_wp :
    ∀ args m Q A, derValidateBitStrSpecFn args m Q A →
      Func.wpBody (derValidateBitStrBody derNextTlvSpecFn) args m Q A := by
  rintro ⟨src, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody derValidateBitStrBody; unfold derValidateBitStrSpec at hQ
  refine derTagNonEmpty_wp 0x03 0x03#8 rfl hs
    (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ)
    (fun t ht hbad => by
      rw [ht] at hQ; dsimp only at hQ
      rcases Bool.or_eq_true_iff.mp hbad with ht1 | hv0
      · simp only [ht1, ↓reduceIte] at hQ; exact hQ
      · have hnil : subBytes bs t.valOff (t.valOff + t.valLen) = [] := by
          simp [eq_of_beq hv0, subBytes]
        by_cases htg : (t.tag != 0x03) = true <;> (simp_all [derBitStrValidBytes]; exact hQ))
    fun t ht hsum hle htgF hvpos hvoffNat hvlenNat => ?_
  rw [ht] at hQ; simp only [htgF, Bool.false_eq_true, ↓reduceIte] at hQ
  let val := subBytes bs t.valOff (t.valOff + t.valLen)
  have hvalLen : val.length = t.valLen := by rw [subBytes_length (by omega) (by omega)]; omega
  have hvalPos : 0 < val.length := by omega
  have h0lt : (BitVec.ofNat 64 t.valOff).toNat < src.len.toNat := by omega
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  simp only [h0lt, ↓reduceIte]; obtain ⟨p0, hp0, hload0⟩ := sliceBytes_load hs h0lt
  refine ⟨p0, _, hp0, hload0, ?_⟩
  let u := bs[t.valOff]'(by omega)
  rw [show bs[(BitVec.ofNat 64 t.valOff).toNat]'(by omega) = u by congr 1]
  have hval0 : val[0]'hvalPos = u := by rw [subBytes_getElem (by omega) (by omega)]; congr 1
  have hgetD0 : val.getD 0 0 = u := by
    show val[0]?.getD 0 = u; rw [List.getElem?_eq_getElem hvalPos, Option.getD_some, hval0]
  unfold derBitStrValidBytes at hQ
  simp only [show 0 < (subBytes bs t.valOff (t.valOff + t.valLen)).length from hvalPos,
    ↓reduceDIte, show (subBytes bs t.valOff (t.valOff + t.valLen))[0]'hvalPos = u from hval0] at hQ
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
  rw [u8_ult_bv u 7 7#8]
  constructor
  · intro huGt; dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
    simp only [of_decide_eq_true huGt, ↓reduceIte, Bool.false_eq_true] at hQ; exact hQ
  · intro huLe
    have h7 : ¬ u > 7 := fun h => absurd (decide_eq_true h) (by simp [huLe])
    simp only [h7, ↓reduceIte] at hQ
    have hvoffp1 : BitVec.ofNat 64 t.valOff + 1#64 = BitVec.ofNat 64 (t.valOff + 1) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hvoffNat]; simp)
    have hvlenm1 : BitVec.ofNat 64 t.valLen - 1#64 = BitVec.ofNat 64 (t.valLen - 1) :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [hvlenNat]; omega)), hvlenNat]
        simp; omega)
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
    rw [bv64_eq_nat t.valLen 1 (by omega) (by decide)]
    constructor
    · intro h1; have h1n : t.valLen = 1 := eq_of_beq h1
      simp only [show (subBytes bs t.valOff (t.valOff + t.valLen)).length = t.valLen from hvalLen,
        h1, ↓reduceIte] at hQ
      dsimp only [derMkInv, Expr.Wp, ExprFields.Wp, BinOp.wp, HareCmp.evalBits, Expr.mkTagged,
        CastOp.wp]; rw [u8_bne_bv u 0 0#8]
      cases hu0 : (u == 0)
      · exact ⟨fun _ => by simp only [hu0, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ,
          fun h => absurd h (by simp [bne, hu0])⟩
      · exact ⟨fun h => absurd h (by simp [bne, hu0]), fun _ => by
          simp only [hu0, ↓reduceIte, show (subBytes bs t.valOff (t.valOff + t.valLen)).getD 0 0 = u
            from hgetD0] at hQ
          simpa [derResultToVal, derBitStrToVal, hvoffp1, h1n] using hQ⟩
    · intro hn1
      have hge2 : 2 ≤ t.valLen := by have : t.valLen ≠ 1 := (fun h => by simp [h] at hn1); omega
      simp only [show (subBytes bs t.valOff (t.valOff + t.valLen)).length = t.valLen from hvalLen,
        hn1, Bool.false_eq_true, ↓reduceIte] at hQ
      rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
      rw [u8_beq_bv u 0 0#8]
      constructor
      · intro hu0
        simp only [hu0, ↓reduceIte, show (subBytes bs t.valOff (t.valOff + t.valLen)).getD 0 0 = u
          from hgetD0] at hQ
        dsimp only [Expr.Wp, ExprFields.Wp, BinOp.wp, Expr.mkTagged, CastOp.wp]
        simpa [derResultToVal, derBitStrToVal, hvoffp1, hvlenm1] using hQ
      · intro hun0; simp only [hun0, Bool.false_eq_true, ↓reduceIte] at hQ
        have hlastIdx : (BitVec.ofNat 64 t.valOff + BitVec.ofNat 64 t.valLen - 1#64).toNat =
            t.valOff + t.valLen - 1 := by
          have hadd : (BitVec.ofNat 64 t.valOff + BitVec.ofNat 64 t.valLen).toNat =
              t.valOff + t.valLen := by
            rw [BitVec.toNat_add, hvoffNat, hvlenNat, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [hadd]; omega)), hadd]; rfl
        have hlastLt : (BitVec.ofNat 64 t.valOff + BitVec.ofNat 64 t.valLen - 1#64).toNat <
            src.len.toNat := by omega
        dsimp only [derMkInv, Expr.Wp, ExprFields.Wp, BinOp.wp, HareCmp.evalBits, Expr.mkTagged,
          CastOp.wp, shlWp, evalShlExact, IntTy.width]
        simp only [hlastLt, ↓reduceIte]; obtain ⟨pl, hpl, hloadl⟩ := sliceBytes_load hs hlastLt
        refine ⟨pl, _, hpl, hloadl, fun r hr => ?_⟩
        have huLt8 : u.toBitVec.toNat < 8 := Nat.lt_of_le_of_lt (Nat.le_of_not_lt h7) (by decide)
        rw [hr huLt8]; let lastB := bs[t.valOff + t.valLen - 1]'(by omega)
        dsimp only [val] at hvalLen
        rw [show (subBytes bs t.valOff (t.valOff + t.valLen))[t.valLen - 1]'(by omega) = lastB by
          rw [subBytes_getElem (by omega) (by omega)]; congr 1; omega] at hQ
        have hmaskEq : ((lastB.toBitVec &&& ((1#8 <<< u.toBitVec.toNat) - 1#8)) != 0#8) =
            ((lastB &&& ((1 <<< u) - 1)) != 0) := by
          rw [u8_shl1_bv u huLt8]; exact u8_bne_bv (lastB &&& ((1 <<< u) - 1)) 0 0#8
        rw [show bs[(BitVec.ofNat 64 t.valOff + BitVec.ofNat 64 t.valLen - 1#64).toNat]'(by omega) =
            lastB by congr 1, hmaskEq]
        cases hm : ((lastB &&& ((1 <<< u) - 1)) == 0)
        · exact ⟨fun _ => by simp only [hm, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ,
            fun h => absurd h (by simp [bne, hm])⟩
        · exact ⟨fun h => absurd h (by simp [bne, hm]), fun _ => by
            simp only [hm, ↓reduceIte,
              show (subBytes bs t.valOff (t.valOff + t.valLen)).getD 0 0 = u from hgetD0] at hQ
            simpa [derResultToVal, derBitStrToVal, hvoffp1, hvlenm1] using hQ⟩

private theorem derValidateOctetStrBody_wp :
    ∀ args m Q A, derValidateOctetStrSpecFn args m Q A →
      Func.wpBody (derValidateOctetStrBody derNextTlvSpecFn) args m Q A := by
  rintro ⟨src, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  unfold Func.wpBody derValidateOctetStrBody; unfold derValidateOctetStrSpec at hQ
  refine derCallTryProp_wp rfl derNextTlvSpec derTlvToVal hs
    (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ) fun t ht => ?_
  rw [ht] at hQ; dsimp only at hQ
  dsimp only [derMkInv, Expr.Wp, ExprFields.Wp, BinOp.wp, HareCmp.evalBits, Expr.mkTagged,
    CastOp.wp]
  simp only [derTlvToVal, vs_get_here, vs_get_there]
  rw [u8_bne_bv t.tag 0x04 0x04#8]
  constructor
  · intro hne; simp only [hne, ↓reduceIte] at hQ; exact hQ
  · intro heq; simp only [heq, Bool.false_eq_true, ↓reduceIte] at hQ
    simpa [derResultToVal, derSpanToVal] using hQ

private theorem derParseSpkiBody_wp :
    ∀ args m Q A, derParseSpkiSpecFn args m Q A →
      Func.wpBody (derParseSpkiBody derNextTlvSpecFn derValidateOidSpecFn derValidateBitStrSpecFn)
        args m Q A := by
  rintro ⟨src, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  have hbv : ∀ n, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hEndNe : ∀ (sl : SliceVal) (l : List UInt8) (n : Nat),
      sl.len.toNat = l.length → l.length < 2 ^ 64 → n ≤ l.length →
      (BitVec.ofNat 64 n != sl.len) = (n != l.length) := fun sl l n hl hbd hle => by
    rw [show sl.len = BitVec.ofNat 64 l.length from
      BitVec.eq_of_toNat_eq (by rw [hbv _ hbd, hl])]
    exact bv64_ne_nat _ _ (by omega) hbd
  unfold Func.wpBody derParseSpkiBody; unfold derParseSpkiSpec at hQ
  rw [Expr.Wp, Expr.Wp, Expr.Wp]
  refine derCallTryProp_wp rfl derNextTlvSpec derTlvToVal hs
    (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ) fun tSeq htSeq => ?_
  rw [htSeq] at hQ; dsimp only at hQ; obtain ⟨hSeqSum, hSeqLe, _⟩ := der_tlv_canonical htSeq
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  simp only [derTlvToVal, vs_get_here, vs_get_there]
  refine ifOr_wp (b1 := (tSeq.tag != 0x30)) (b2 := (tSeq.nextOff != bs.length))
    (fun P hP => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [u8_bne_bv tSeq.tag 0x30 0x30#8])
    (fun P hP => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
      rwa [hEndNe src bs _ hlenS hbound hSeqLe])
    (fun hbad => by
      dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
      simp only [hbad, ↓reduceIte] at hQ; exact hQ)
    fun hok => ?_
  simp only [hok, Bool.false_eq_true, ↓reduceIte] at hQ
  have hSeqOffNat := hbv tSeq.valOff (by omega); have hSeqNextNat := hbv tSeq.nextOff (by omega)
  refine subslice_wp_elim hs (lo := BitVec.ofNat 64 tSeq.valOff)
    (hi := BitVec.ofNat 64 tSeq.nextOff) (by omega) (by omega) fun seqBody ⟨Rseq, hseq⟩ => ?_
  rw [hSeqOffNat, hSeqNextNat] at hseq
  let seqBs := subBytes bs tSeq.valOff tSeq.nextOff
  have hSeqLen := hseq.1; have hSeqBound := sliceBytes_len_lt hseq
  rw [Expr.Wp, Expr.Wp, Expr.Wp]
  refine derCallTryProp_wp rfl derNextTlvSpec derTlvToVal hseq
    (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ) fun tAlg htAlg => ?_
  rw [htAlg] at hQ; dsimp only at hQ; obtain ⟨hAlgSum, hAlgLe, _⟩ := der_tlv_canonical htAlg
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp,
    Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  simp only [derTlvToVal, vs_get_here, vs_get_there]
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
  rw [u8_bne_bv tAlg.tag 0x30 0x30#8]
  constructor
  · intro hne; dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
    simp only [hne, ↓reduceIte] at hQ; exact hQ
  · intro hAlgOk
    simp only [hAlgOk, Bool.false_eq_true, ↓reduceIte] at hQ
    have hAlgOffNat := hbv tAlg.valOff (by omega); have hAlgLenNat := hbv tAlg.valLen (by omega)
    have hAlgNextNat := hbv tAlg.nextOff (by omega)
    refine subslice_add_wp_elim hseq (lo := BitVec.ofNat 64 tAlg.valOff)
      (len := BitVec.ofNat 64 tAlg.valLen) (by omega) fun algBody ⟨Ralg, halg⟩ => ?_
    rw [hAlgOffNat, hAlgLenNat] at halg
    let algBs := subBytes seqBs tAlg.valOff (tAlg.valOff + tAlg.valLen)
    have hAlgBLen := halg.1; have hAlgBBound := sliceBytes_len_lt halg
    rw [Expr.Wp, Expr.Wp, Expr.Wp]
    refine derCallTryProp_wp rfl derValidateOidSpec derSpanToVal halg
      (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ) fun oid1 hoid1 => ?_
    rw [hoid1] at hQ; dsimp only at hQ; obtain ⟨hOid1Sum, hOid1Le, _, _⟩ := der_oid_canonical hoid1
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
    simp only [derSpanToVal, vs_get_here, vs_get_there]
    have hO1OffNat := hbv oid1.valOff (by omega); have hO1LenNat := hbv oid1.valLen (by omega)
    have hO1NextNat := hbv oid1.nextOff (by omega)
    refine subslice_add_wp_elim halg (lo := BitVec.ofNat 64 oid1.valOff)
      (len := BitVec.ofNat 64 oid1.valLen) (by omega) fun oid1S ⟨Ro1, hoid1S⟩ => ?_
    rw [hO1OffNat, hO1LenNat] at hoid1S
    let oid1Bs := subBytes algBs oid1.valOff (oid1.valOff + oid1.valLen)
    refine subslice_wp_elim hseq (lo := BitVec.ofNat 64 tAlg.nextOff) (hi := seqBody.len)
      (by rw [hAlgNextNat, hSeqLen]; exact hAlgLe) (by rw [hSeqLen]; exact Nat.le_refl _)
      fun keyRest ⟨Rkr, hkr⟩ => ?_
    rw [hAlgNextNat, hSeqLen] at hkr
    let keyRestBs := subBytes seqBs tAlg.nextOff seqBs.length
    have hKrLen := hkr.1; have hKrBound := sliceBytes_len_lt hkr
    rw [Expr.Wp, Expr.Wp, Expr.Wp]
    refine derCallTryProp_wp rfl derValidateBitStrSpec derBitStrToVal hkr
      (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ) fun kbs hkbs => ?_
    rw [hkbs] at hQ; dsimp only at hQ
    obtain ⟨hKbsSum, hKbsLe, _, _⟩ := der_bitstring_canonical hkbs
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp,
      Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
    simp only [derBitStrToVal, vs_get_here, vs_get_there]
    refine ifOr_wp (b1 := (kbs.nextOff != keyRestBs.length)) (b2 := (kbs.unusedBits != 0))
      (fun P hP => by
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        rwa [hEndNe keyRest keyRestBs _ hKrLen hKrBound hKbsLe])
      (fun P hP => by
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [u8_bne_bv kbs.unusedBits 0 0#8])
      (fun hbad => by
        dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
        dsimp only [keyRestBs, seqBs] at hbad; simp only [hbad, ↓reduceIte] at hQ; exact hQ)
      fun hokK => ?_
    dsimp only [keyRestBs, seqBs] at hokK; simp only [hokK, Bool.false_eq_true, ↓reduceIte] at hQ
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp]; rw [Expr.Wp]
    have hSeqBsLen : seqBs.length = tSeq.nextOff - tSeq.valOff :=
      subBytes_length (by omega) hSeqLe
    have hKrBsLen : keyRestBs.length = seqBs.length - tAlg.nextOff :=
      subBytes_length hAlgLe (Nat.le_refl _)
    dsimp only [seqBs, keyRestBs] at hSeqBsLen hKrBsLen
    have hKeyOffNat : ((BitVec.ofNat 64 tSeq.valOff + BitVec.ofNat 64 tAlg.nextOff) +
        BitVec.ofNat 64 kbs.dataOff).toNat = tSeq.valOff + tAlg.nextOff + kbs.dataOff := by
      have h1 : (BitVec.ofNat 64 tSeq.valOff + BitVec.ofNat 64 tAlg.nextOff).toNat =
          tSeq.valOff + tAlg.nextOff := by rw [BitVec.toNat_add, hSeqOffNat, hAlgNextNat]; omega
      rw [BitVec.toNat_add, h1, hbv _ (by omega), Nat.mod_eq_of_lt (by omega)]
    have hKeyOffBv : (BitVec.ofNat 64 tSeq.valOff + BitVec.ofNat 64 tAlg.nextOff) +
        BitVec.ofNat 64 kbs.dataOff = BitVec.ofNat 64 (tSeq.valOff + tAlg.nextOff + kbs.dataOff) :=
      BitVec.eq_of_toNat_eq (by rw [hKeyOffNat, hbv _ (by omega)])
    rw [Expr.Wp]
    refine sliceEqConstExpr_wp hoid1S oidEd25519 (by decide) ⟨fun hEd => ?_, fun hnEd => ?_⟩
    · simp only [hEd, ↓reduceIte] at hQ
      refine ifOr_wp (b1 := (oid1.nextOff != algBs.length)) (b2 := (kbs.dataLen != 32))
        (fun P hP => by
          dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
          rwa [hEndNe algBody algBs _ hAlgBLen hAlgBBound hOid1Le])
        (fun P hP => by
          dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
          rwa [bv64_ne_nat kbs.dataLen 32 (by omega) (by decide)])
        (fun hbad => by
          dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
          dsimp only [algBs, seqBs] at hbad; simp only [hbad, ↓reduceIte] at hQ; exact hQ)
        fun hokE => by
          dsimp only [algBs, seqBs] at hokE; simp only [hokE, Bool.false_eq_true, ↓reduceIte] at hQ
          dsimp only [Expr.Wp, ExprFields.Wp, Expr.mkTagged, CastOp.wp]
          simpa [derResultToVal, spkiKeyToVal, hKeyOffBv] using hQ
    · simp only [hnEd, Bool.false_eq_true, ↓reduceIte] at hQ; rw [Expr.Wp]
      refine sliceEqConstExpr_wp hoid1S oidEcPubKey (by decide) ⟨fun hEc => ?_, fun hnEc => ?_⟩
      · simp only [hEc, ↓reduceIte] at hQ
        refine subslice_wp_elim halg (lo := BitVec.ofNat 64 oid1.nextOff) (hi := algBody.len)
          (by rw [hO1NextNat, hAlgBLen]; exact hOid1Le) (by rw [hAlgBLen]; exact Nat.le_refl _)
          fun paramRest ⟨Rpr, hpr⟩ => ?_
        rw [hO1NextNat, hAlgBLen] at hpr
        let paramBs := subBytes algBs oid1.nextOff algBs.length
        have hPrLen := hpr.1; have hPrBound := sliceBytes_len_lt hpr
        rw [Expr.Wp, Expr.Wp, Expr.Wp]
        refine derCallTryProp_wp rfl derValidateOidSpec derSpanToVal hpr
          (fun h => by rw [h] at hQ; exact hQ) (fun h => by rw [h] at hQ; exact hQ)
          fun oid2 hoid2 => ?_
        rw [hoid2] at hQ; dsimp only at hQ
        obtain ⟨hOid2Sum, hOid2Le, _, _⟩ := der_oid_canonical hoid2
        rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
        simp only [derSpanToVal, vs_get_here, vs_get_there]
        have hO2OffNat := hbv oid2.valOff (by omega); have hO2LenNat := hbv oid2.valLen (by omega)
        refine subslice_add_wp_elim hpr (lo := BitVec.ofNat 64 oid2.valOff)
          (len := BitVec.ofNat 64 oid2.valLen) (by omega) fun oid2S ⟨Ro2, hoid2S⟩ => ?_
        rw [hO2OffNat, hO2LenNat] at hoid2S
        let oid2Bs := subBytes paramBs oid2.valOff (oid2.valOff + oid2.valLen)
        refine ifOr_wp (b1 := (oid2.nextOff != paramBs.length)) (b2 := (kbs.dataLen != 65))
          (fun P hP => by
            dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
            rwa [hEndNe paramRest paramBs _ hPrLen hPrBound hOid2Le])
          (fun P hP => by
            dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
            rwa [bv64_ne_nat kbs.dataLen 65 (by omega) (by decide)])
          (fun hbad => by
            dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]
            dsimp only [paramBs, algBs, seqBs] at hbad
            rcases Bool.or_eq_true_iff.mp hbad with h1 | h2
            · simp only [h1, Bool.true_or, ↓reduceIte] at hQ; exact hQ
            · simp only [h2, Bool.or_true, ↓reduceIte] at hQ; exact hQ)
          fun hok2 => ?_
        have hO2F : (oid2.nextOff != paramBs.length) = false :=
          bool_eq_false_of_imp _ fun h => by simp [h] at hok2
        have hK65F : (kbs.dataLen != 65) = false :=
          bool_eq_false_of_imp _ fun h => by simp [h] at hok2
        have hK65Eq : kbs.dataLen = 65 := by simpa using hK65F
        dsimp only [paramBs, algBs, seqBs] at hO2F
        simp only [hO2F, hK65F, Bool.false_or, Bool.or_false] at hQ
        rw [Expr.Wp, Expr.Wp]; dsimp only [UnOp.wp, UnOp.eval]
        refine sliceEqConstExpr_wp hoid2S oidPrime256v1 (by decide)
          ⟨fun hnP256 => ?_, fun hP256 => ?_⟩
        · have hP256Ne : (oid2Bs != oidPrime256v1) = true := hnP256
          dsimp only [oid2Bs, paramBs, algBs, seqBs] at hP256Ne
          simp only [hP256Ne, ↓reduceIte] at hQ
          dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]; exact hQ
        · have hP256Ne : (oid2Bs != oidPrime256v1) = false := hP256
          dsimp only [oid2Bs, paramBs, algBs, seqBs] at hP256Ne
          simp only [hP256Ne, Bool.false_eq_true, ↓reduceIte] at hQ
          have hKeyLt : ((BitVec.ofNat 64 tSeq.valOff + BitVec.ofNat 64 tAlg.nextOff) +
              BitVec.ofNat 64 kbs.dataOff).toNat < src.len.toNat := by omega
          dsimp only [derMkInv, Expr.Wp, ExprFields.Wp, BinOp.wp, HareCmp.evalBits, Expr.mkTagged,
            CastOp.wp]
          simp only [hKeyLt, ↓reduceIte]; obtain ⟨pk, hpk, hloadk⟩ := sliceBytes_load hs hKeyLt
          refine ⟨pk, _, hpk, hloadk, ?_⟩
          let k0 := bs[tSeq.valOff + tAlg.nextOff + kbs.dataOff]'(by omega)
          rw [show bs[((BitVec.ofNat 64 tSeq.valOff + BitVec.ofNat 64 tAlg.nextOff) +
              BitVec.ofNat 64 kbs.dataOff).toNat]'(by omega) = k0 by congr 1]
          rw [show bs.getD (tSeq.valOff + tAlg.nextOff + kbs.dataOff) 0 = k0 by
            show bs[tSeq.valOff + tAlg.nextOff + kbs.dataOff]?.getD 0 = k0
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]] at hQ
          rw [u8_bne_bv k0 0x04 0x04#8]
          exact ⟨fun hne4 => by simp only [hne4, ↓reduceIte] at hQ; exact hQ,
            fun heq4 => by
              simp only [heq4, Bool.false_eq_true, ↓reduceIte] at hQ
              simpa [derResultToVal, spkiKeyToVal, hKeyOffBv] using hQ⟩
      · simp only [hnEc, Bool.false_eq_true, ↓reduceIte] at hQ
        dsimp only [derMkInv, Expr.Wp, Expr.mkTagged, CastOp.wp]; exact hQ

theorem asn1Mod_wp : asn1Mod.Wp asn1Specs := by
  unfold ClosedModule.Wp asn1Mod asn1Specs
  exact ⟨derNextTlvSpecFn, derNextTlvBody_wp,
    derValidateIntSpecFn, derValidateIntBody_wp,
    derReadU64SpecFn, derReadU64Body_wp,
    derValidateOidSpecFn, derValidateOidBody_wp,
    derValidateBitStrSpecFn, derValidateBitStrBody_wp,
    derValidateOctetStrSpecFn, derValidateOctetStrBody_wp,
    derParseSpkiSpecFn, derParseSpkiBody_wp,
    trel_fnSpec_refl _⟩

/-- **Headline `ClosedModule.toT_ok` theorem for `Hare.Std.Asn1` (`<= std3`, abort-free).** -/
theorem asn1Mod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ asn1TMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        asn1Specs asn1Mod.exportSyms :=
  asn1Mod.toT_ok asn1Mod_wf asn1Mod_wp

end

end LeanQbe.T.Frontend.Hare.Std.Asn1
