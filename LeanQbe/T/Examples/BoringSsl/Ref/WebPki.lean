/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der

/-!
# Pure RFC 5280 / RFC 6125 WebPKI X.509 & Mixed-Chain Reference (`BoringSsl.Ref.WebPki`)

Pure `[P-Ref]` specification (`0` theorems/tactics, `0` `meta import`, `0` `Spec`/`Proof`/
`Src`/`Kraken` imports) retiring `BSSL-DEV-008` and closing `M7A-X509-1`, `M7A-X509-2`,
`M7B-CAP-2`, `M7B-CAP-3`, and `[IN-C0-3]`:

1. **Extended Canonical ASN.1 DER TLV (`derGetTlv24`, `derEncodeTlv24`)**: adds canonical 3-byte
   `0x83` length form (`65536..16777215`, matching `crypto/bytestring/cbs.cc:390-444`).
2. **Mixed Ed25519 + ECDSA-P256 SPKI & Signature Parsing**: RFC 8410 (`1.3.101.112`) and
   RFC 5480/5758 (`1.2.840.10045.2.1` + `1.2.840.10045.3.1.7`, `1.2.840.10045.4.3.2`), including
   strict DER `Ecdsa-Sig-Value` decoding and NIST P-256 Weierstrass curve validation.
3. **Deterministic Wall-Clock UTC Validity**: inclusive `notBefore ≤ now ≤ notAfter` (RFC 5280
   §4.1.2.5), division-free binary shift-subtract POSIX conversion (`udivremBits`,
   `utcTime14FromPosix`), and exact inverse (`posixFromTime14`).
4. **RFC 5280 §7.1 Canonicalized DN Comparison**: `PrintableString`/`UTF8String`/`IA5String`
   charset checks, ASCII case-folding, leading/trailing space trimming, internal space collapse,
   streaming cursor model (`nextCanonByte`, `canonStream`), and multi-valued RDN bijection matching.
5. **RFC 5280 §4.2.1.6 SAN & RFC 6125 Wildcard / IPv4 / IPv6 Matching**: full `GeneralNames`
   validation, leftmost full-label single-wildcard DNS matching (`*.example.com`, rejecting
   `*.com`, partial wildcards, and multi-label matches), and strict IPv4/IPv6 ASCII parsers.
6. **RFC 5280 §4.2.1.12 Extended Key Usage (`2.5.29.37`)**: `id-kp-serverAuth`,
   `id-kp-clientAuth`, `anyExtendedKeyUsage`, and prohibited EKU checks.
7. **Hardened V3 Extensions & Multi-Root Chain Validation**: arbitrary-size duplicate extension
   OID rejection, zero unvalidated critical extension whitelist, shortest-prefix trust-anchor
   resolution (handling omitted roots, in-band roots, and cross-signed tails), and RFC 5280
   §6.1.4(l)-(m) `max_path_length` tracking with self-issued intermediate exemption.
8. **TLS 1.3 Wire-Cap Hardening Helpers**: unbounded duplicate `u16`-TLV check, RFC 8446 §4.2.7
   `NamedGroupList` syntax check, and RFC 8446 §4.1.2 `ClientHello.legacy_version == 0x0303`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref.WebPki

@[expose] public section

open LeanQbe.T.Examples.BoringSsl.Ref

/-! ## 1. Alert Constants, OIDs, & Extended Canonical DER TLV (`0x83`) -/

def sslAdUnsupportedCertificate : UInt8 := 43
def sslAdCertificateExpired : UInt8 := 45
def sslAdUnknownCa : UInt8 := 48

def oidEd25519 : List UInt8 := [0x2b, 0x65, 0x70]
def oidEcPublicKey : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]
def oidSecp256r1 : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]
def oidEcdsaWithSha256 : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]

def oidExtKeyUsage : List UInt8 := [0x55, 0x1d, 0x0f]
def oidExtSubjectAltName : List UInt8 := [0x55, 0x1d, 0x11]
def oidExtBasicConstraints : List UInt8 := [0x55, 0x1d, 0x13]
def oidExtExtendedKeyUsage : List UInt8 := [0x55, 0x1d, 0x25]

def oidEkuAny : List UInt8 := [0x55, 0x1d, 0x25, 0x00]
def oidEkuServerAuth : List UInt8 := [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01]
def oidEkuClientAuth : List UInt8 := [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x02]
def oidEkuCodeSigning : List UInt8 := [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x03]
def oidEkuTimeStamping : List UInt8 := [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x08]
def oidEkuOcspSigning : List UInt8 := [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x09]

/-- Strict canonical ASN.1 DER TLV parser extending `Ref.derGetTlv` with 3-byte `0x83` lengths
(`65536 ≤ len < 16777216`), matching `cbs.cc:cbs_get_any_asn1_element` (`L377-L444`). -/
def derGetTlv24 (bs : List UInt8) (expectedTag : UInt8) : Option (List UInt8 × List UInt8) :=
  match bs with
  | tag :: len0 :: rest =>
    if tag != expectedTag then none
    else if len0.toNat < 0x80 then
      let n := len0.toNat
      if rest.length < n then none else some (rest.take n, rest.drop n)
    else if len0 == 0x81 then
      match rest with
      | l1 :: body =>
        if l1.toNat < 0x80 || body.length < l1.toNat then none
        else some (body.take l1.toNat, body.drop l1.toNat)
      | [] => none
    else if len0 == 0x82 then
      match rest with
      | hi :: lo :: body =>
        let n := hi.toNat * 256 + lo.toNat
        if n < 256 || body.length < n then none
        else some (body.take n, body.drop n)
      | _ => none
    else if len0 == 0x83 then
      match rest with
      | b2 :: b1 :: b0 :: body =>
        let n := b2.toNat * 65536 + b1.toNat * 256 + b0.toNat
        if n < 65536 || body.length < n then none
        else some (body.take n, body.drop n)
      | _ => none
    else none
  | _ => none

/-- Canonical DER TLV encoder extending `Ref.derEncodeTlv` up to 24-bit `0x83` (`< 16777216`). -/
def derEncodeTlv24 (tag : UInt8) (val : List UInt8) : Option (List UInt8) :=
  let n := val.length
  if n < 0x80 then some (tag :: UInt8.ofNat n :: val)
  else if n < 256 then some (tag :: 0x81 :: UInt8.ofNat n :: val)
  else if n < 65536 then some (tag :: 0x82 :: encodeU16BE n ++ val)
  else if n < 16777216 then some (tag :: 0x83 :: encodeU24BE n ++ val)
  else none

/-- ITU-T X.690 §8.6 DER BIT STRING validity (`CBS_is_valid_asn1_bitstring`). -/
def derBitstringValid24 (bs : List UInt8) : Bool :=
  match bs with
  | [] => false
  | [unused] => unused == 0
  | unused :: rest =>
    decide (unused.toNat ≤ 7) &&
    match rest.getLast? with
    | some last => (last &&& UInt8.ofNat (2 ^ unused.toNat - 1)) == 0
    | none => false

/-- ITU-T X.690 §8.3.2 minimal signed DER INTEGER validity (`CBS_is_valid_asn1_integer`). -/
def derIntegerValid24 (bs : List UInt8) (requireNonneg : Bool) : Bool :=
  match bs with
  | [] => false
  | [b0] => !(requireNonneg && (b0 &&& 0x80) != 0)
  | b0 :: b1 :: _ =>
    !(requireNonneg && (b0 &&& 0x80) != 0) &&
    !(b0 == 0x00 && (b1 &&& 0x80) == 0) &&
    !(b0 == 0xff && (b1 &&& 0x80) != 0)

/-- Saturating unsigned 64-bit DER integer parser (`asym_parse_der_uint64_sat`). -/
def parseDerUint64Sat24 (bs : List UInt8) : Option Nat :=
  if !derIntegerValid24 bs true then none
  else
    let body := if decide (bs.length > 1) && bs.getD 0 0 == 0x00 then bs.drop 1 else bs
    if decide (body.length > 8) then some (2 ^ 64 - 1)
    else some (body.foldl (fun acc b => acc * 256 + b.toNat) 0)

/-! ## 2. Mixed Ed25519 + ECDSA-P256 Key & Signature Types -/

/-- Supported X.509 public key / certificate signature algorithm families. -/
inductive KeyType
  | ed25519
  | ecdsaP256
  deriving DecidableEq, Repr

/-- NIST P-256 prime field modulus `p = 2^256 - 2^224 + 2^192 + 2^96 - 1`. -/
def p256Prime : Nat :=
  0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- NIST P-256 subgroup order `n`. -/
def p256Order : Nat :=
  0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- NIST P-256 Weierstrass parameter `b`. -/
def p256B : Nat :=
  0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- Decode big-endian unsigned integer from bytes. -/
def fromBytesBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Pure NIST P-256 SEC1 uncompressed point check (`0x04 || BE32(x) || BE32(y)` on curve). -/
def isValidP256Sec1Point (bs : List UInt8) : Bool :=
  match bs with
  | 0x04 :: rest =>
    if rest.length != 64 then false
    else
      let x := fromBytesBE (rest.take 32)
      let y := fromBytesBE (rest.drop 32)
      let lhs := (y * y) % p256Prime
      let x3 := (((x * x) % p256Prime) * x) % p256Prime
      let ax := ((p256Prime - 3) * x) % p256Prime
      let rhs := (x3 + ax + p256B) % p256Prime
      decide (x < p256Prime) && decide (y < p256Prime) && decide (lhs = rhs)
  | _ => false

/-- Parse `AlgorithmIdentifier` body for supported certificate signature algorithms
(`id-Ed25519` or `ecdsa-with-SHA256`, both requiring absent parameters per RFC 8410 / 5758). -/
def parseSigAlgSeq (alg : List UInt8) : Option KeyType :=
  match derGetTlv24 alg 0x06 with
  | some (oid, []) =>
    if oid == oidEd25519 then some .ed25519
    else if oid == oidEcdsaWithSha256 then some .ecdsaP256
    else none
  | _ => none

/-- Parse `SubjectPublicKeyInfo` body for Ed25519 (`32` B) or ECDSA-P256 (`65` B SEC1 on-curve). -/
def parseSpkiMixed (spki : List UInt8) : Option (KeyType × List UInt8) :=
  match derGetTlv24 spki 0x30 with
  | none => none
  | some (alg, spki1) =>
    match derGetTlv24 spki1 0x03 with
    | some (pkBits, []) =>
      match derGetTlv24 alg 0x06 with
      | none => none
      | some (algOid, algRest) =>
        if algOid == oidEd25519 then
          if algRest.isEmpty && pkBits.length == 33 && pkBits.getD 0 1 == 0 then
            some (.ed25519, pkBits.drop 1)
          else none
        else if algOid == oidEcPublicKey then
          match derGetTlv24 algRest 0x06 with
          | some (curveOid, []) =>
            if curveOid == oidSecp256r1 && pkBits.length == 66 && pkBits.getD 0 1 == 0 then
              let pt := pkBits.drop 1
              if isValidP256Sec1Point pt then some (.ecdsaP256, pt) else none
            else none
          | _ => none
        else none
    | _ => none

/-- Parse one strictly minimal DER unsigned integer into a 32-byte big-endian P-256 scalar
satisfying `1 ≤ v < n256` (`ecdsa_asn1.cc:ecdsa_sig_to_fixed`). -/
def parseDerP256Scalar32 (bs : List UInt8) : Option (List UInt8) :=
  if !derIntegerValid24 bs true then none
  else
    let body := if decide (bs.length > 1) && bs.getD 0 0 == 0x00 then bs.drop 1 else bs
    if body.isEmpty || decide (body.length > 32) then none
    else
      let v := fromBytesBE body
      if decide (1 ≤ v) && decide (v < p256Order) then
        some (List.replicate (32 - body.length) 0 ++ body)
      else none

/-- Strict DER `Ecdsa-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }` decoder returning
fixed `64`-byte `BE32(r) || BE32(s)` (`bssl_ecdsa_p256_sig_parse_der`). -/
def parseEcdsaDerSigP256 (sigDer : List UInt8) : Option (List UInt8) :=
  if decide (sigDer.length < 8) || decide (sigDer.length > 72) then none
  else match derGetTlv24 sigDer 0x30 with
  | some (seq, []) =>
    match derGetTlv24 seq 0x02 with
    | none => none
    | some (rBs, seq1) =>
      match derGetTlv24 seq1 0x02 with
      | some (sBs, []) =>
        match parseDerP256Scalar32 rBs, parseDerP256Scalar32 sBs with
        | some r32, some s32 => some (r32 ++ s32)
        | _, _ => none
      | _ => none
  | _ => none

/-! ## 3. Deterministic Wall-Clock UTC Time (`YYYYMMDDHHMMSS`) & POSIX Conversion -/

def isAsciiDigit (b : UInt8) : Bool :=
  decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39)

def dec2At (bs : List UInt8) (off : Nat) : Nat :=
  ((bs.getD off 0).toNat - 0x30) * 10 + ((bs.getD (off + 1) 0).toNat - 0x30)

def isLeapYear (year : Nat) : Bool :=
  (year % 4 == 0 && year % 100 != 0) || year % 400 == 0

def daysInMonth (year mon : Nat) : Nat :=
  if mon == 4 || mon == 6 || mon == 9 || mon == 11 then 30
  else if mon == 2 then if isLeapYear year then 29 else 28
  else 31

/-- Validate a 14-byte ASCII `YYYYMMDDHHMMSS` Gregorian UTC timestamp (`asym_validate_time14`). -/
def isValidTime14 (t14 : List UInt8) : Bool :=
  if t14.length != 14 || !t14.all isAsciiDigit then false
  else
    let year := dec2At t14 0 * 100 + dec2At t14 2
    let mon := dec2At t14 4
    let day := dec2At t14 6
    let hour := dec2At t14 8
    let min := dec2At t14 10
    let sec := dec2At t14 12
    decide (1 ≤ mon) && decide (mon ≤ 12) &&
      decide (1 ≤ day) && decide (day ≤ daysInMonth year mon) &&
      decide (hour ≤ 23) && decide (min ≤ 59) && decide (sec ≤ 59)

/-- Parse RFC 5280 `UTCTime` (`0x17`) or `GeneralizedTime` (`0x18`) into validated 14-byte UTC. -/
def parseDerTime14WebPki (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  let raw? : Option (List UInt8 × List UInt8) :=
    match bs with
    | 0x17 :: _ =>
      match derGetTlv24 bs 0x17 with
      | some (t, rest) =>
        if t.length != 13 || t.getD 12 0 != 0x5a then none
        else
          let pfx : List UInt8 :=
            if decide (t.getD 0 0 ≥ 0x35) then [0x31, 0x39] else [0x32, 0x30]
          some (pfx ++ t.take 12, rest)
      | none => none
    | 0x18 :: _ =>
      match derGetTlv24 bs 0x18 with
      | some (t, rest) =>
        if t.length != 15 || t.getD 14 0 != 0x5a then none
        else some (t.take 14, rest)
      | none => none
    | _ => none
  match raw? with
  | some (t14, rest) => if isValidTime14 t14 then some (t14, rest) else none
  | none => none

/-- Lexicographic `≤` on 14-byte `YYYYMMDDHHMMSS` timestamps (`asym_time14_le`). -/
def time14Le : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a > b then false else time14Le as bs

/-- RFC 5280 §4.1.2.5 inclusive validity window check (`notBefore ≤ now ≤ notAfter`). -/
def isValidAtTime (notBefore notAfter now14 : List UInt8) : Bool :=
  isValidTime14 now14 && time14Le notBefore now14 && time14Le now14 notAfter

def enc2Ascii (n : Nat) : List UInt8 :=
  [UInt8.ofNat (0x30 + (n / 10) % 10), UInt8.ofNat (0x30 + n % 10)]

/-- Division-free binary shift-subtract quotient & remainder matching `asym_udivrem_bits`. -/
def udivremBitsAux : Nat → Nat → Nat → Nat → (Nat × Nat)
  | 0, _, q, r => (q, r)
  | b + 1, d, q, r =>
    let step := d * (2 ^ b)
    if decide (r ≥ step) then udivremBitsAux b d (q + 2 ^ b) (r - step)
    else udivremBitsAux b d q r

def udivremBits (x d bits : Nat) : Nat × Nat :=
  udivremBitsAux bits d 0 x

def marchMonthTable : List Nat := [31, 30, 31, 30, 31, 31, 30, 31, 30, 31, 31, 29]

def findMarchMonthAux : List Nat → Nat → Nat → (Nat × Nat)
  | [], m, rem => (m, rem)
  | d :: ds, m, rem =>
    if decide (rem ≥ d) && !ds.isEmpty then findMarchMonthAux ds (m + 1) (rem - d)
    else (m, rem)

/-- Pure POSIX UTC seconds (`[-62167219200, 253402300799]`) to 14-byte `YYYYMMDDHHMMSS`
conversion matching `bssl_utc_time14_from_posix` & `crypto/asn1/posix_time.cc:115-150`. -/
def utcTime14FromPosix (epochSec : Int) : Option (List UInt8) :=
  if epochSec < -62167219200 || epochSec > 253402300799 then none
  else
    let shifted : Nat := (epochSec + 62167219200).toNat
    let days := shifted / 86400
    let remSec := shifted % 86400
    let (year, mon, day) :=
      if days < 60 then
        if days < 31 then (0, 1, days + 1) else (0, 2, days - 30)
      else
        let dMar := days - 60
        let c400 := dMar / 146097
        let r400 := dMar % 146097
        let c100 := min 3 (r400 / 36524)
        let r100 := r400 - c100 * 36524
        let c4 := r100 / 1461
        let r4 := r100 % 1461
        let c1 := min 3 (r4 / 365)
        let doy := r4 - c1 * 365
        let baseYear := c400 * 400 + c100 * 100 + c4 * 4 + c1
        let (m, dm) := findMarchMonthAux marchMonthTable 0 doy
        if m < 10 then (baseYear, m + 3, dm + 1)
        else (baseYear + 1, m - 9, dm + 1)
    let hour := remSec / 3600
    let min := (remSec % 3600) / 60
    let sec := remSec % 60
    some (enc2Ascii (year / 100) ++ enc2Ascii (year % 100) ++ enc2Ascii mon ++
      enc2Ascii day ++ enc2Ascii hour ++ enc2Ascii min ++ enc2Ascii sec)

/-- Cumulative days from March 1 to the start of March-shifted month `m ∈ [0..11]`. -/
def marchMonthCumDays : Nat → Nat
  | 0 => 0
  | 1 => 31
  | 2 => 61
  | 3 => 92
  | 4 => 122
  | 5 => 153
  | 6 => 184
  | 7 => 214
  | 8 => 245
  | 9 => 275
  | 10 => 306
  | _ => 337

/-- Proleptic Gregorian days since `0000-01-01` (exact inverse of `utcTime14FromPosix`). -/
def daysFromCivil (year mon day : Nat) : Nat :=
  if year == 0 && mon ≤ 2 then
    if mon == 1 then day - 1 else 31 + (day - 1)
  else
    let y := if mon ≤ 2 then year - 1 else year
    let m := if mon ≤ 2 then mon + 9 else mon - 3
    let c400 := y / 400
    let r400 := y % 400
    let c100 := r400 / 100
    let r100 := r400 % 100
    let c4 := r100 / 4
    let c1 := r100 % 4
    60 + c400 * 146097 + c100 * 36524 + c4 * 1461 + c1 * 365 +
      marchMonthCumDays m + (day - 1)

/-- Exact inverse of `utcTime14FromPosix`: validated 14-byte `YYYYMMDDHHMMSS` to POSIX seconds. -/
def posixFromTime14 (t14 : List UInt8) : Option Int :=
  if !isValidTime14 t14 then none
  else
    let year := dec2At t14 0 * 100 + dec2At t14 2
    let mon := dec2At t14 4
    let day := dec2At t14 6
    let hour := dec2At t14 8
    let min := dec2At t14 10
    let sec := dec2At t14 12
    let shifted : Nat := daysFromCivil year mon day * 86400 + hour * 3600 + min * 60 + sec
    some ((shifted : Int) - 62167219200)

/-! ## 4. RFC 5280 §7.1 Canonicalized Distinguished Name Matching -/

def asciiLower (c : UInt8) : UInt8 :=
  if decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x5a) then c + 0x20 else c

def isPrintableChar (c : UInt8) : Bool :=
  c == 0x20 ||
  (decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x5a)) ||
  (decide (0x61 ≤ c.toNat) && decide (c.toNat ≤ 0x7a)) ||
  (decide (0x27 ≤ c.toNat) && decide (c.toNat ≤ 0x3a)) ||
  c == 0x3d || c == 0x3f

/-- Tags normalized under RFC 5280 §7.1 / `pki/verify_name_match.cc:166-184`:
`PrintableString` (`0x13`), `UTF8String` (`0x0c`), `IA5String` (`0x16`). -/
def isNormalizableDirTag (tag : UInt8) : Bool :=
  tag == 0x13 || tag == 0x0c || tag == 0x16

def checkDirCharset (bs : List UInt8) (tag : UInt8) : Bool :=
  if tag == 0x13 then bs.all isPrintableChar
  else if tag == 0x16 then bs.all (fun b => decide (b.toNat ≤ 0x7f))
  else tag == 0x0c

/-- Collapse runs of `' '` (`0x20`), trim leading/trailing `' '`, and fold ASCII `A-Z → a-z`
matching `pki/verify_name_match.cc:NormalizeDirectoryString` (`L67-L118`). -/
def normalizeDirBytesAux : List UInt8 → Bool → Bool → List UInt8
  | [], _, _ => []
  | c :: rest, started, pendingSpace =>
    if c == 0x20 then
      if !started then normalizeDirBytesAux rest false false
      else normalizeDirBytesAux rest true true
    else
      let lc := asciiLower c
      if pendingSpace then 0x20 :: lc :: normalizeDirBytesAux rest true false
      else lc :: normalizeDirBytesAux rest true false

def normalizeDirString (bs : List UInt8) (tag : UInt8) : Option (List UInt8) :=
  if !checkDirCharset bs tag then none
  else some (normalizeDirBytesAux bs false false)

def skipSpacesFrom : Nat → List UInt8 → Nat → Nat
  | 0, _, p => p
  | fuel + 1, bs, p =>
    match bs[p]? with
    | some 0x20 => skipSpacesFrom fuel bs (p + 1)
    | _ => p

/-- Zero-heap streaming canonicalization cursor step matching `asym_next_canon_byte`. -/
def nextCanonByte (bs : List UInt8) (pos : Nat) (started : Bool) :
    Option UInt8 × Nat × Bool :=
  let p0 := if !started then skipSpacesFrom (bs.length - pos) bs pos else pos
  match bs[p0]? with
  | none => (none, p0, true)
  | some c =>
    if c == 0x20 then
      let p1 := skipSpacesFrom (bs.length - p0) bs p0
      if decide (p1 ≥ bs.length) then (none, p1, true)
      else (some 0x20, p1, true)
    else
      (some (asciiLower c), p0 + 1, true)

def canonStreamAux : Nat → List UInt8 → Nat → Bool → List UInt8
  | 0, _, _, _ => []
  | fuel + 1, bs, pos, started =>
    match nextCanonByte bs pos started with
    | (none, _, _) => []
    | (some b, pos', started') => b :: canonStreamAux fuel bs pos' started'

/-- Full byte list yielded by iterating `nextCanonByte` from `(pos := 0, started := false)`. -/
def canonStream (bs : List UInt8) : List UInt8 :=
  canonStreamAux (bs.length + 1) bs 0 false

structure NameAtv where
  oid : List UInt8
  vtag : UInt8
  val : List UInt8
  deriving DecidableEq, Repr

def parseRdnAtvsAux : Nat → List UInt8 → Option (List NameAtv)
  | 0, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    if bs.isEmpty then some []
    else match derGetTlv24 bs 0x30 with
    | none => none
    | some (atv, rest) =>
      match derGetTlv24 atv 0x06 with
      | none => none
      | some (oid, atv1) =>
        if oid.isEmpty || decide (atv1.length < 2) then none
        else
          let vtag := atv1.getD 0 0
          if (vtag &&& 0x1f) == 0x1f then none
          else match derGetTlv24 atv1 vtag with
          | some (val, []) =>
            (parseRdnAtvsAux fuel rest).map fun tl => { oid, vtag, val } :: tl
          | _ => none

def parseNameRdnsAux : Nat → List UInt8 → Option (List (List NameAtv))
  | 0, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    if bs.isEmpty then some []
    else match derGetTlv24 bs 0x31 with
    | none => none
    | some (rdn, rest) =>
      if rdn.isEmpty then none
      else match parseRdnAtvsAux rdn.length rdn with
      | none => none
      | some atvs => (parseNameRdnsAux fuel rest).map fun tl => atvs :: tl

/-- Validate and parse a DER `Name` (`RDNSequence` without outer `0x30` TLV). -/
def parseDerNameRdns (nameSeq : List UInt8) : Option (List (List NameAtv)) :=
  parseNameRdnsAux nameSeq.length nameSeq

/-- Compare two `AttributeTypeAndValue`s per RFC 5280 §7.1 (`VerifyValueMatch`). -/
def atvMatchesCanon (a b : NameAtv) : Bool :=
  if a.oid != b.oid then false
  else if isNormalizableDirTag a.vtag && isNormalizableDirTag b.vtag then
    match normalizeDirString a.val a.vtag, normalizeDirString b.val b.vtag with
    | some na, some nb => na == nb
    | _, _ => false
  else a.vtag == b.vtag && a.val == b.val

/-- Remove first matching ATV from `bs` (prevents duplicate-ATV double matching). -/
def eraseFirstMatchingAtv (a : NameAtv) : List NameAtv → Option (List NameAtv)
  | [] => none
  | b :: rest =>
    if atvMatchesCanon a b then some rest
    else (eraseFirstMatchingAtv a rest).map (b :: ·)

def rdnListBijects : List NameAtv → List NameAtv → Bool
  | [], [] => true
  | a :: as, bs =>
    match eraseFirstMatchingAtv a bs with
    | some bs' => rdnListBijects as bs'
    | none => false
  | _, _ => false

def rdnSeqMatchesCanon : List (List NameAtv) → List (List NameAtv) → Bool
  | [], [] => true
  | ra :: ras, rb :: rbs =>
    ra.length == rb.length && decide (ra.length ≤ 64) &&
      rdnListBijects ra rb && rdnSeqMatchesCanon ras rbs
  | _, _ => false

/-- RFC 5280 §7.1 canonicalized X.509 `Name` equality (`bssl_x509_name_eq_canon`). -/
def namesMatchCanon (aSeq bSeq : List UInt8) : Bool :=
  match parseDerNameRdns aSeq, parseDerNameRdns bSeq with
  | some ra, some rb => rdnSeqMatchesCanon ra rb
  | _, _ => false

/-! ## 5. RFC 5280 §4.2.1.6 SAN & RFC 6125 Hostname + IPv4/IPv6 Matching -/

def isAsciiAlnum (c : UInt8) : Bool :=
  (decide (0x30 ≤ c.toNat) && decide (c.toNat ≤ 0x39)) ||
  (decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x5a)) ||
  (decide (0x61 ≤ c.toNat) && decide (c.toNat ≤ 0x7a))

def asciiEqNoCase : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    a != 0 && decide (a.toNat ≤ 0x7f) && b != 0 && decide (b.toNat ≤ 0x7f) &&
      asciiLower a == asciiLower b && asciiEqNoCase as bs
  | _, _ => false

/-- Check suffix after `*.` in a wildcard DNS pattern: non-empty `[A-Za-z0-9-]` labels (1..63 B,
no leading/trailing `-`, no `*`), containing at least one `.` (total ≥ 2 dots in pattern). -/
def checkWildcardSuffixAux : List UInt8 → Nat → Nat → UInt8 → Bool
  | [], dots, lblLen, prev => decide (lblLen > 0) && prev != 0x2d && decide (dots ≥ 2)
  | c :: rest, dots, lblLen, prev =>
    if c == 0x2a then false
    else if c == 0x2e then
      if lblLen == 0 || prev == 0x2d then false
      else checkWildcardSuffixAux rest (dots + 1) 0 c
    else if isAsciiAlnum c then
      if decide (lblLen + 1 > 63) then false
      else checkWildcardSuffixAux rest dots (lblLen + 1) c
    else if c == 0x2d then
      if lblLen == 0 || decide (lblLen + 1 > 63) then false
      else checkWildcardSuffixAux rest dots (lblLen + 1) c
    else false

def splitFirstDotAux : List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | [], _ => none
  | c :: rest, acc =>
    if c == 0x2e then some (acc.reverse, 0x2e :: rest)
    else splitFirstDotAux rest (c :: acc)

/-- RFC 6125 §6.4.3 / BoringSSL `v3_utl.cc:equal_wildcard` DNS SAN matching
(`bssl_x509_dns_match_rfc6125`): case-insensitive ASCII exact match or leftmost full-label
single-wildcard `*.a.b` (≥ 2 dots, no partial wildcards, single non-empty `[A-Za-z0-9-]` label). -/
def matchDnsRfc6125 (pat host : List UInt8) : Bool :=
  if pat.isEmpty || host.isEmpty || decide (pat.length > 255) || decide (host.length > 255) then
    false
  else if !host.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a) then false
  else if !pat.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) then false
  else if !pat.contains 0x2a then
    asciiEqNoCase pat host
  else
    match pat with
    | 0x2a :: 0x2e :: rest =>
      if decide (pat.length < 5) || !checkWildcardSuffixAux rest 1 0 0x2e then false
      else match splitFirstDotAux host [] with
      | none => false
      | some (lbl, sfx) =>
        decide (1 ≤ lbl.length) && decide (lbl.length ≤ 63) &&
          lbl.all (fun c => isAsciiAlnum c || c == 0x2d) &&
          lbl.getD 0 0 != 0x2d && lbl.getLast? != some 0x2d &&
          asciiEqNoCase (0x2e :: rest) sfx
    | _ => false

/-- Parse one strict decimal IPv4 octet (`0..255`, no leading zeros). -/
def parseIpv4Octet (bs : List UInt8) : Option UInt8 :=
  if bs.isEmpty || decide (bs.length > 3) || !bs.all isAsciiDigit then none
  else if decide (bs.length > 1) && bs.getD 0 0 == 0x30 then none
  else
    let v := bs.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0
    if decide (v ≤ 255) then some (UInt8.ofNat v) else none

def splitByteAux (sep : UInt8) : List UInt8 → List UInt8 → List (List UInt8)
  | [], cur => [cur.reverse]
  | b :: rest, cur =>
    if b == sep then cur.reverse :: splitByteAux sep rest []
    else splitByteAux sep rest (b :: cur)

/-- Strict dotted-quad IPv4 ASCII parser (`bssl_x509_parse_ipv4`, `v3_utl.cc:510-553`). -/
def parseIpv4Asc (bs : List UInt8) : Option (List UInt8) :=
  if decide (bs.length < 7) || decide (bs.length > 15) then none
  else match splitByteAux 0x2e bs [] with
  | [p0, p1, p2, p3] =>
    match parseIpv4Octet p0, parseIpv4Octet p1, parseIpv4Octet p2, parseIpv4Octet p3 with
    | some o0, some o1, some o2, some o3 => some [o0, o1, o2, o3]
    | _, _, _, _ => none
  | _ => none

def hexDigitVal? (c : UInt8) : Option Nat :=
  if decide (0x30 ≤ c.toNat) && decide (c.toNat ≤ 0x39) then some (c.toNat - 0x30)
  else if decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x46) then some (c.toNat - 0x41 + 10)
  else if decide (0x61 ≤ c.toNat) && decide (c.toNat ≤ 0x66) then some (c.toNat - 0x61 + 10)
  else none

def parseHexU16 (bs : List UInt8) : Option (List UInt8) :=
  if bs.isEmpty || decide (bs.length > 4) then none
  else
    let acc? := bs.foldlM (fun acc c => (hexDigitVal? c).map (fun d => acc * 16 + d)) 0
    acc?.map encodeU16BE

/-- Parse colon-separated IPv6 segment list (allowing a final dotted IPv4 segment). -/
def parseIpv6Side : List (List UInt8) → Bool → Option (List UInt8)
  | [], _ => some []
  | [tok], allowV4 =>
    if tok.contains 0x2e then
      if allowV4 then parseIpv4Asc tok else none
    else parseHexU16 tok
  | tok :: rest, allowV4 =>
    if tok.contains 0x2e then none
    else match parseHexU16 tok, parseIpv6Side rest allowV4 with
    | some w, some tl => some (w ++ tl)
    | _, _ => none

/-- Split at the unique `::` occurrence in an IPv6 literal, rejecting multiple `::` or `:::`. -/
def splitDoubleColonAux :
    Nat → List UInt8 → List UInt8 → Option (Option (List UInt8 × List UInt8))
  | 0, _, _ => some none
  | fuel + 1, bs, acc =>
    match bs with
    | [] => some none
    | [_] => some none
    | 0x3a :: 0x3a :: rest =>
      match rest with
      | 0x3a :: _ => none
      | _ =>
        match splitDoubleColonAux fuel rest [] with
        | some none => some (some (acc.reverse, rest))
        | _ => none
    | b :: rest => splitDoubleColonAux fuel rest (b :: acc)

/-- Strict RFC 4291 / BoringSSL IPv6 ASCII parser (`bssl_x509_parse_ipv6`, `v3_utl.cc:584-688`). -/
def parseIpv6Asc (bs : List UInt8) : Option (List UInt8) :=
  if decide (bs.length < 2) || decide (bs.length > 45) then none
  else match splitDoubleColonAux bs.length bs [] with
  | none => none
  | some none =>
    if bs.getD 0 0 == 0x3a || bs.getLast? == some 0x3a then none
    else match parseIpv6Side (splitByteAux 0x3a bs []) true with
    | some out => if out.length == 16 then some out else none
    | none => none
  | some (some (lhs, rhs)) =>
    if (!lhs.isEmpty && (lhs.getD 0 0 == 0x3a || lhs.getLast? == some 0x3a)) ||
       (!rhs.isEmpty && (rhs.getD 0 0 == 0x3a || rhs.getLast? == some 0x3a)) then none
    else
      let lBytes? := if lhs.isEmpty then some []
        else parseIpv6Side (splitByteAux 0x3a lhs []) false
      let rBytes? := if rhs.isEmpty then some []
        else parseIpv6Side (splitByteAux 0x3a rhs []) true
      match lBytes?, rBytes? with
      | some lb, some rb =>
        if decide (lb.length + rb.length < 16) then
          some (lb ++ List.replicate (16 - (lb.length + rb.length)) 0 ++ rb)
        else none
      | _, _ => none

/-- Parsed RFC 5280 §4.2.1.6 `GeneralName` entry. -/
inductive GeneralName
  | otherName (raw : List UInt8)
  | rfc822Name (ia5 : List UInt8)
  | dnsName (ia5 : List UInt8)
  | x400Address (raw : List UInt8)
  | directoryName (rdnSeq : List UInt8)
  | ediPartyName (raw : List UInt8)
  | uri (ia5 : List UInt8)
  | ipAddress (octets : List UInt8)
  | registeredId (oid : List UInt8)
  deriving DecidableEq, Repr

def isAllAscii (bs : List UInt8) : Bool :=
  bs.all (fun b => decide (b.toNat ≤ 0x7f))

def parseGeneralNamesAux : Nat → List UInt8 → Option (List GeneralName)
  | 0, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    if bs.isEmpty then some []
    else
      let tag := bs.getD 0 0
      match derGetTlv24 bs tag with
      | none => none
      | some (gn, rest) =>
        let item? : Option GeneralName :=
          if tag == 0xa0 then some (.otherName gn)
          else if tag == 0x81 then if isAllAscii gn then some (.rfc822Name gn) else none
          else if tag == 0x82 then if isAllAscii gn then some (.dnsName gn) else none
          else if tag == 0xa3 then some (.x400Address gn)
          else if tag == 0xa4 then
            match derGetTlv24 gn 0x30 with
            | some (dn, []) =>
              if (parseDerNameRdns dn).isSome then some (.directoryName dn) else none
            | _ => none
          else if tag == 0xa5 then some (.ediPartyName gn)
          else if tag == 0x86 then if isAllAscii gn then some (.uri gn) else none
          else if tag == 0x87 then
            if gn.length == 4 || gn.length == 16 then some (.ipAddress gn) else none
          else if tag == 0x88 then
            if !gn.isEmpty then some (.registeredId gn) else none
          else none
        match item? with
        | none => none
        | some it => (parseGeneralNamesAux fuel rest).map (it :: ·)

/-- Parse & strictly validate RFC 5280 §4.2.1.6 `SubjectAltName` (`GeneralNames SIZE (1..MAX)`). -/
def parseSanExt (extVal : List UInt8) : Option (List GeneralName) :=
  match derGetTlv24 extVal 0x30 with
  | some (seq, []) => if seq.isEmpty then none else parseGeneralNamesAux seq.length seq
  | _ => none

/-- Match binary IPv4 (4 B) or IPv6 (16 B) against parsed SAN `iPAddress` entries. -/
def sanMatchesIp (sans : List GeneralName) (ip : List UInt8) : Bool :=
  (ip.length == 4 || ip.length == 16) &&
  sans.any fun gn =>
    match gn with
    | .ipAddress octs => octs == ip
    | _ => false

/-- Match target host string (IPv4 literal, `[IPv6]`/`IPv6` literal, or DNS hostname) against
parsed SAN entries with NO CN fallback (`bssl_x509_san_matches_host`). -/
def sanMatchesHost (sans : List GeneralName) (host : List UInt8) : Bool :=
  if host.isEmpty then false
  else
    let ip? : Option (List UInt8) :=
      match parseIpv4Asc host with
      | some v4 => some v4
      | none =>
        if decide (host.length ≥ 4) && host.getD 0 0 == 0x5b && host.getLast? == some 0x5d then
          parseIpv6Asc ((host.drop 1).take (host.length - 2))
        else parseIpv6Asc host
    match ip? with
    | some ip => sanMatchesIp sans ip
    | none =>
      sans.any fun gn =>
        match gn with
        | .dnsName pat => matchDnsRfc6125 pat host
        | _ => false

/-! ## 6. RFC 5280 §4.2.1.12 Extended Key Usage (`2.5.29.37`) -/

structure EkuFlags where
  serverAuth : Bool := false
  clientAuth : Bool := false
  anyEku : Bool := false
  codeSigning : Bool := false
  timeStamping : Bool := false
  ocspSigning : Bool := false
  other : Bool := false
  deriving DecidableEq, Repr

def parseEkuOidsAux : Nat → List UInt8 → EkuFlags → Option EkuFlags
  | 0, [], acc => some acc
  | 0, _ :: _, _ => none
  | fuel + 1, bs, acc =>
    if bs.isEmpty then some acc
    else match derGetTlv24 bs 0x06 with
    | none => none
    | some (oid, rest) =>
      if oid.isEmpty then none
      else
        let acc' :=
          if oid == oidEkuServerAuth then { acc with serverAuth := true }
          else if oid == oidEkuClientAuth then { acc with clientAuth := true }
          else if oid == oidEkuAny then { acc with anyEku := true }
          else if oid == oidEkuCodeSigning then { acc with codeSigning := true }
          else if oid == oidEkuTimeStamping then { acc with timeStamping := true }
          else if oid == oidEkuOcspSigning then { acc with ocspSigning := true }
          else { acc with other := true }
        parseEkuOidsAux fuel rest acc'

/-- Parse RFC 5280 §4.2.1.12 `ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId`. -/
def parseEkuExt (extVal : List UInt8) : Option EkuFlags :=
  match derGetTlv24 extVal 0x30 with
  | some (seq, []) => if seq.isEmpty then none else parseEkuOidsAux seq.length seq {}
  | _ => none

/-- Verification policy flags mirroring `BSSL_X509_V_FLAG_*`. -/
structure VerifyFlags where
  noCheckTime : Bool := false
  noCheckHostname : Bool := false
  strictEku : Bool := false
  clientAuth : Bool := false
  deriving DecidableEq, Repr

/-- Check EKU against TLS `serverAuth` / `clientAuth` purpose (`asym_check_eku_purpose`). -/
def checkEkuPurpose (eku? : Option EkuFlags) (isLeaf : Bool) (flags : VerifyFlags) : Bool :=
  match eku? with
  | none => !(isLeaf && flags.strictEku)
  | some eku =>
    let hasReq := if flags.clientAuth then eku.clientAuth else eku.serverAuth
    if isLeaf then
      if flags.strictEku && (eku.codeSigning || eku.timeStamping || eku.ocspSigning) then false
      else hasReq
    else
      hasReq || eku.anyEku

/-! ## 7. Hardened V3 Extension & Full X.509 Certificate Parser -/

structure ParsedV3Exts where
  seenBc : Bool := false
  bcCa : Bool := false
  pathlen? : Option Nat := none
  kuByte1? : Option UInt8 := none
  san? : Option (List GeneralName) := none
  sanCritical : Bool := false
  eku? : Option EkuFlags := none
  deriving DecidableEq, Repr

/-- Walk X.509 v3 `Extensions` enforcing duplicate OID rejection across ALL extensions (no fixed
cap), non-zero `KeyUsage`, and ZERO unvalidated critical extension whitelist (`M7A-X509-1`). -/
def parseV3ExtListWebPki :
    Nat → List UInt8 → List (List UInt8) → ParsedV3Exts → Option ParsedV3Exts
  | 0, [], _, st => some st
  | 0, _ :: _, _, _ => none
  | fuel + 1, bs, seenOids, st =>
    if bs.isEmpty then some st
    else match derGetTlv24 bs 0x30 with
    | none => none
    | some (ext0, restExts) =>
      match derGetTlv24 ext0 0x06 with
      | none => none
      | some (oid, ext1) =>
        if oid.isEmpty || seenOids.contains oid then none
        else
          let critStep : Option (Bool × List UInt8) :=
            match ext1 with
            | 0x01 :: _ =>
              match derGetTlv24 ext1 0x01 with
              | some ([0xff], r) => some (true, r)
              | some ([0x00], r) => some (false, r)
              | _ => none
            | _ => some (false, ext1)
          match critStep with
          | none => none
          | some (crit, ext2) =>
            match derGetTlv24 ext2 0x04 with
            | some (val, []) =>
              let seen' := oid :: seenOids
              if oid == oidExtBasicConstraints then
                match derGetTlv24 val 0x30 with
                | some (bc0, []) =>
                  let caStep : Option (Bool × List UInt8) :=
                    match bc0 with
                    | 0x01 :: _ =>
                      match derGetTlv24 bc0 0x01 with
                      | some ([0xff], r) => some (true, r)
                      | some ([0x00], r) => some (false, r)
                      | _ => none
                    | _ => some (false, bc0)
                  match caStep with
                  | none => none
                  | some (ca, bc1) =>
                    if bc1.isEmpty then
                      parseV3ExtListWebPki fuel restExts seen'
                        { st with seenBc := true, bcCa := ca }
                    else if !ca then none
                    else match derGetTlv24 bc1 0x02 with
                    | some (plBs, []) =>
                      match parseDerUint64Sat24 plBs with
                      | some pl =>
                        parseV3ExtListWebPki fuel restExts seen'
                          { st with seenBc := true, bcCa := true, pathlen? := some pl }
                      | none => none
                    | _ => none
                | _ => none
              else if oid == oidExtKeyUsage then
                match derGetTlv24 val 0x03 with
                | some (kuBits, []) =>
                  if !derBitstringValid24 kuBits || decide (kuBits.length < 2) ||
                     !(kuBits.drop 1).any (· != 0) then none
                  else parseV3ExtListWebPki fuel restExts seen'
                    { st with kuByte1? := some (kuBits.getD 1 0) }
                | _ => none
              else if oid == oidExtSubjectAltName then
                match parseSanExt val with
                | some sans =>
                  parseV3ExtListWebPki fuel restExts seen'
                    { st with san? := some sans, sanCritical := crit }
                | none => none
              else if oid == oidExtExtendedKeyUsage then
                match parseEkuExt val with
                | some eku =>
                  parseV3ExtListWebPki fuel restExts seen' { st with eku? := some eku }
                | none => none
              else
                if crit then none
                else parseV3ExtListWebPki fuel restExts seen' st
            | _ => none

def parseV3TailWebPki (tbsTail : List UInt8) (ver : Nat) : Option ParsedV3Exts :=
  let s1 : Option (List UInt8) :=
    match tbsTail with
    | 0x81 :: _ =>
      if decide (ver < 1) then none
      else match derGetTlv24 tbsTail 0x81 with
      | some (uid, rest) => if derBitstringValid24 uid then some rest else none
      | none => none
    | _ => some tbsTail
  match s1 with
  | none => none
  | some t1 =>
    let s2 : Option (List UInt8) :=
      match t1 with
      | 0x82 :: _ =>
        if decide (ver < 1) then none
        else match derGetTlv24 t1 0x82 with
        | some (uid, rest) => if derBitstringValid24 uid then some rest else none
        | none => none
      | _ => some t1
    match s2 with
    | none => none
    | some t2 =>
      if t2.isEmpty then some {}
      else if ver != 2 then none
      else match derGetTlv24 t2 0xa3 with
      | some (extsWrap, []) =>
        match derGetTlv24 extsWrap 0x30 with
        | some (extsSeq, []) =>
          if extsSeq.isEmpty then none
          else parseV3ExtListWebPki extsSeq.length extsSeq [] {}
        | _ => none
      | _ => none

/-- Complete parsed X.509 v3 certificate supporting Ed25519 & ECDSA-P256 (`BSSL_X509_PARSED`). -/
structure ParsedX509Cert where
  tbsDer : List UInt8
  sigAlg : KeyType
  sigRaw : List UInt8
  version : Nat
  issuer : List UInt8
  notBefore : List UInt8
  notAfter : List UInt8
  subject : List UInt8
  spkiKeyType : KeyType
  pubkey : List UInt8
  exts : ParsedV3Exts
  deriving DecidableEq, Repr

/-- Pure X.509 certificate parser matching `bssl_x509_parse_cert` (`Src_X509_patch_draft.cpp`). -/
def parseX509CertWebPki (certDer : List UInt8) : Option ParsedX509Cert :=
  if decide (certDer.length < 16) then none
  else match derGetTlv24 certDer 0x30 with
  | some (certSeq, []) =>
    let tbsOff := certDer.length - certSeq.length
    match derGetTlv24 certSeq 0x30 with
    | none => none
    | some (tbs0, certSeq1) =>
      let tbsEnd := certDer.length - certSeq1.length
      if decide (tbsEnd ≤ tbsOff) then none
      else match derGetTlv24 certSeq1 0x30 with
      | none => none
      | some (outerAlg, certSeq2) =>
        match parseSigAlgSeq outerAlg with
        | none => none
        | some sigAlg =>
          match derGetTlv24 certSeq2 0x03 with
          | some (sigBits, []) =>
            if !derBitstringValid24 sigBits || sigBits.getD 0 1 != 0 then none
            else
              let sigRaw := sigBits.drop 1
              let sigLenOk :=
                match sigAlg with
                | .ed25519 => sigRaw.length == 64
                | .ecdsaP256 => decide (8 ≤ sigRaw.length) && decide (sigRaw.length ≤ 72)
              if !sigLenOk then none
              else
                let verStep : Option (Nat × List UInt8) :=
                  match tbs0 with
                  | 0xa0 :: _ =>
                    match derGetTlv24 tbs0 0xa0 with
                    | some (verWrap, tbsRest) =>
                      match derGetTlv24 verWrap 0x02 with
                      | some ([v], []) =>
                        if decide (v.toNat > 2) then none else some (v.toNat, tbsRest)
                      | _ => none
                    | _ => none
                  | _ => some (0, tbs0)
                match verStep with
                | none => none
                | some (ver, tbs1) =>
                  match derGetTlv24 tbs1 0x02 with
                  | none => none
                  | some (serial, tbs2) =>
                    if !derIntegerValid24 serial false then none
                    else match derGetTlv24 tbs2 0x30 with
                    | none => none
                    | some (innerAlg, tbs3) =>
                      if innerAlg != outerAlg then none
                      else match derGetTlv24 tbs3 0x30 with
                      | none => none
                      | some (issuer, tbs4) =>
                        if issuer.isEmpty || (parseDerNameRdns issuer).isNone then none
                        else match derGetTlv24 tbs4 0x30 with
                        | none => none
                        | some (validity, tbs5) =>
                          match parseDerTime14WebPki validity with
                          | none => none
                          | some (nb14, val1) =>
                            match parseDerTime14WebPki val1 with
                            | some (na14, []) =>
                              if !time14Le nb14 na14 then none
                              else match derGetTlv24 tbs5 0x30 with
                              | none => none
                              | some (subject, tbs6) =>
                                if (parseDerNameRdns subject).isNone then none
                                else match derGetTlv24 tbs6 0x30 with
                                | none => none
                                | some (spki, tbs7) =>
                                  match parseSpkiMixed spki, parseV3TailWebPki tbs7 ver with
                                  | some (ktype, pk), some exts =>
                                    some { tbsDer := (certDer.drop tbsOff).take (tbsEnd - tbsOff)
                                           sigAlg, sigRaw, version := ver, issuer
                                           notBefore := nb14, notAfter := na14
                                           subject, spkiKeyType := ktype, pubkey := pk, exts }
                                  | _, _ => none
                            | _ => none
          | _ => none
  | _ => none

/-! ## 8. Multi-Root Trust Store & Full RFC 5280 Mixed-Chain Verification -/

/-- Pure cryptographic signature-verification oracle injected by `Spec.Ref.X509` (`[P-Ref]` clean):
- `verifyEd25519 pub32 tbsDer sig64`
- `verifyEcdsaP256 pubSec1_65 tbsDer sigRs64` (hashes `tbsDer` with SHA-256 and verifies `(r, s)`).
-/
structure SigOracle where
  verifyEd25519 : List UInt8 → List UInt8 → List UInt8 → Bool
  verifyEcdsaP256 : List UInt8 → List UInt8 → List UInt8 → Bool

/-- Configured trust anchor (`BSSL_X509_TRUST_ANCHOR`). -/
structure TrustAnchor where
  keyType : KeyType
  pubkey : List UInt8
  subject? : Option (List UInt8) := none
  pathlen? : Option Nat := none
  deriving DecidableEq, Repr

/-- Extract a `TrustAnchor` from a DER root CA certificate (`bssl_x509_trust_anchor_from_der`). -/
def trustAnchorFromDer (rootDer : List UInt8) : Option TrustAnchor :=
  match parseX509CertWebPki rootDer with
  | none => none
  | some p =>
    if p.subject.isEmpty then none
    else some { keyType := p.spkiKeyType, pubkey := p.pubkey
                subject? := some p.subject, pathlen? := p.exts.pathlen? }

/-- Verify a parsed certificate's signature under `(issuerKeyType, issuerPub)`. -/
def verifyCertSigWebPki (oracle : SigOracle) (cert : ParsedX509Cert)
    (issuerKeyType : KeyType) (issuerPub : List UInt8) : Bool :=
  if cert.sigAlg != issuerKeyType then false
  else match issuerKeyType with
  | .ed25519 => oracle.verifyEd25519 issuerPub cert.tbsDer cert.sigRaw
  | .ecdsaP256 =>
    match parseEcdsaDerSigP256 cert.sigRaw with
    | some rs64 => oracle.verifyEcdsaP256 issuerPub cert.tbsDer rs64
    | none => false

/-- Caller verification context matching `SSL_HANDSHAKE` X.509 fields. -/
structure VerifyConfig where
  anchors : List TrustAnchor
  now14? : Option (List UInt8) := none
  sni? : Option (List UInt8) := none
  verifyIp? : Option (List UInt8) := none
  flags : VerifyFlags := {}
  deriving DecidableEq, Repr

/-- Authenticated leaf public key returned on successful WebPKI chain validation. -/
structure VerifiedLeafKey where
  keyType : KeyType
  pubkey : List UInt8
  deriving DecidableEq, Repr

def findIssuerAnchor (oracle : SigOracle) (anchors : List TrustAnchor)
    (cert : ParsedX509Cert) : Option TrustAnchor :=
  anchors.find? fun a =>
    a.keyType == cert.sigAlg &&
    (match a.subject? with
     | none => true
     | some subj => namesMatchCanon cert.issuer subj) &&
    verifyCertSigWebPki oracle cert a.keyType a.pubkey

/-- Shortest-prefix trust-anchor search (`ssl_x509_verify_peer_cert` / `x509_vfy.cc:1062-1098`):
parses entries leaf-upward until finding the first `j` directly issued by an anchor in `anchors`.
Returns `.ok (parsedPrefixRev, matchedAnchor)` where `parsedPrefixRev` is root-down `[c_j..c_0]`.
-/
def findShortestTrustedPrefixAux (oracle : SigOracle) (anchors : List TrustAnchor) :
    List (List UInt8) → List ParsedX509Cert →
    Except UInt8 (List ParsedX509Cert × TrustAnchor)
  | [], _ => .error sslAdUnknownCa
  | der :: rest, acc =>
    match parseX509CertWebPki der with
    | none => .error sslAdDecodeError
    | some p =>
      match findIssuerAnchor oracle anchors p with
      | some a => .ok (p :: acc, a)
      | none => findShortestTrustedPrefixAux oracle anchors rest (p :: acc)

def checkCertTimeAlert (cfg : VerifyConfig) (c : ParsedX509Cert) : Option UInt8 :=
  if cfg.flags.noCheckTime then none
  else match cfg.now14? with
  | none => some sslAdInternalError
  | some now14 =>
    if isValidAtTime c.notBefore c.notAfter now14 then none
    else some sslAdCertificateExpired

/-- Top-down RFC 5280 §6.1.3–§6.1.5 path validation over `[c_j, ..., c_0]` (`isTop` = first cert
directly below trust anchor). -/
def walkPathTopDown (oracle : SigOracle) (cfg : VerifyConfig) :
    List ParsedX509Cert → KeyType → List UInt8 → Option (List UInt8) → Nat → Bool →
    Except UInt8 VerifiedLeafKey
  | [], _, _, _, _, _ => .error sslAdDecodeError
  | c :: rest, wkType, wkPk, wkIssuer?, maxPathLen, isTop =>
    let dnOk :=
      match wkIssuer? with
      | none => true
      | some iss => namesMatchCanon c.issuer iss
    if !dnOk then
      .error (if isTop then sslAdUnknownCa else sslAdBadCertificate)
    else if !verifyCertSigWebPki oracle c wkType wkPk then
      .error (if isTop then sslAdUnknownCa else sslAdDecryptError)
    else match checkCertTimeAlert cfg c with
    | some ad => .error ad
    | none =>
      let isLeaf := rest.isEmpty
      if !checkEkuPurpose c.exts.eku? isLeaf cfg.flags then
        .error sslAdUnsupportedCertificate
      else if !isLeaf then
        -- Intermediate CA checks (RFC 5280 §6.1.4(k)-(n))
        let kuOk := match c.exts.kuByte1? with
          | none => true
          | some b1 => (b1 &&& 0x04) != 0
        if !c.exts.bcCa || c.subject.isEmpty || !kuOk then
          .error sslAdUnknownCa
        else
          let selfIssued := namesMatchCanon c.subject c.issuer
          if !selfIssued && maxPathLen == 0 then
            .error sslAdUnknownCa
          else
            let mpl1 := if selfIssued then maxPathLen else maxPathLen - 1
            let mpl2 := match c.exts.pathlen? with
              | none => mpl1
              | some pl => min mpl1 pl
            walkPathTopDown oracle cfg rest c.spkiKeyType c.pubkey (some c.subject) mpl2 false
      else
        -- Leaf checks (RFC 5280 §4.1.2.6, §6.1.5, TLS 1.3 KU, RFC 6125 SAN)
        let emptySubjOk := !c.subject.isEmpty || (c.exts.san?.isSome && c.exts.sanCritical)
        let leafKuOk := match c.exts.kuByte1? with
          | none => true
          | some b1 => (b1 &&& 0x80) != 0
        if !emptySubjOk || !leafKuOk then
          .error sslAdBadCertificate
        else
          let sanOk :=
            if cfg.flags.noCheckHostname then true
            else match cfg.verifyIp?, cfg.sni? with
            | some ip, _ =>
              match c.exts.san? with
              | some sans => sanMatchesIp sans ip
              | none => false
            | none, some sni =>
              match c.exts.san? with
              | some sans => sanMatchesHost sans sni
              | none => false
            | none, none => true
          if !sanOk then .error sslAdBadCertificate
          else .ok { keyType := c.spkiKeyType, pubkey := c.pubkey }

/-- Complete pure WebPKI certificate-chain validator matching `bssl_x509_verify_peer_cert`
(leaf-first `entries`, `1 ≤ entries.length ≤ 16`). -/
def verifyWebPkiCertChain (oracle : SigOracle) (cfg : VerifyConfig)
    (entries : List (List UInt8)) : Except UInt8 VerifiedLeafKey :=
  if entries.isEmpty || decide (entries.length > 16) then .error sslAdDecodeError
  else if cfg.anchors.isEmpty then .error sslAdUnknownCa
  else match findShortestTrustedPrefixAux oracle cfg.anchors entries [] with
  | .error ad => .error ad
  | .ok (pathTopDown, anchor) =>
    let initMpl := match anchor.pathlen? with
      | none => pathTopDown.length
      | some pl => min pathTopDown.length pl
    walkPathTopDown oracle cfg pathTopDown anchor.keyType anchor.pubkey anchor.subject? initMpl true

/-! ## 9. TLS 1.3 Wire-Cap Hardening Specs (`M7B-CAP-2`, `[IN-C0-3]`, RFC 8446 §4.1.2) -/

/-- Unbounded duplicate `u16`-ID TLV detector (`bssl_tls_check_no_dup_u16_tlv`), replacing fixed
`seen[16]` / `seen[32]` arrays across EE, CR, NST, CH extensions, and CH `key_share`. -/
def checkNoDupU16TlvAux : Nat → List UInt8 → List UInt16 → Except UInt8 Unit
  | 0, [], _ => .ok ()
  | 0, _ :: _, _ => .error sslAdDecodeError
  | fuel + 1, bs, seen =>
    if bs.isEmpty then .ok ()
    else if decide (bs.length < 4) then .error sslAdDecodeError
    else
      let id := UInt16.ofNat ((decodeU16BE (bs.take 2)).getD 0)
      let elen := (decodeU16BE ((bs.drop 2).take 2)).getD 0
      if decide (4 + elen > bs.length) then .error sslAdDecodeError
      else if seen.contains id then .error sslAdIllegalParameter
      else checkNoDupU16TlvAux fuel (bs.drop (4 + elen)) (id :: seen)

def checkNoDupU16Tlv (bs : List UInt8) : Except UInt8 Unit :=
  checkNoDupU16TlvAux bs.length bs []

/-- RFC 8446 §4.2.7 `NamedGroupList` syntax check for `EncryptedExtensions` `supported_groups`
(`0x000a`, `[IN-C0-3]`): `len ≥ 4`, `2 + u16(body[0..2)) == len`, `len - 2 ≥ 2` and even. -/
def checkNamedGroupList (extBody : List UInt8) : Bool :=
  if decide (extBody.length < 4) then false
  else
    let gl := (decodeU16BE (extBody.take 2)).getD 0
    2 + gl == extBody.length && decide (gl ≥ 2) && gl % 2 == 0

/-- RFC 8446 §4.1.2 strict `ClientHello.legacy_version == 0x0303` check for TLS 1.3. -/
def checkClientHelloLegacyVersion (legacyVer : UInt16) : Except UInt8 Unit :=
  if legacyVer == ssl3VersionTls12 then .ok () else .error sslAdProtocolVersion

end

end LeanQbe.T.Examples.BoringSsl.Ref.WebPki
