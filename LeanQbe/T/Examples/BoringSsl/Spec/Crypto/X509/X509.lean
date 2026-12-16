/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL ASN.1 DER & X.509 (`Spec.Crypto.X509.X509`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `17` C++0 functions in `Src/Crypto/X509/X509.lean` (upstream `crypto/x509/` &
`crypto/bytestring/cbs.cc`):
1. Exact pure X.509 v3 Ed25519 parsers & validators (`derBitstringValid`, `derIntegerValid`,
   `parseDerUint64Sat`, `checkDerName`, `parseDerTime14`, `bytesLexLe`, `checkV3ExtensionsFull`,
   `extractEd25519CertFull`, `extractTbsNames`, `verifyEd25519CertDepth`,
   `x509SubjectMatchesIssuer`) eliminating abstract mock `extractFn` / `namesFn` parameters!
2. Strong `bsslDerGetTlvSpec` (`BytesReadable ro` + `region outPtr 16` + exact `Ref.derGetTlv`).
3. Canonical compositional specs for all internal helpers (`asym_*`) and unified `extern "C"`
   entry points (`bssl_x509_extract_ed25519_cert`, `bssl_x509_verify_ed25519_der`,
   `bssl_x509_verify_ed25519_ca_depth_der`, `bssl_x509_verify_ed25519_ca_der`,
   `bssl_x509_subject_matches_issuer`) unifying null-CA & non-null paths with explicit 32B
   `out_pub32` zeroization on signature failure and ZERO `0#64 ∈ m` / `region 0#64 1` leaks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure ASN.1 DER & X.509 v3 Ed25519 Models (Matching `Src.Crypto.X509.X509` 1-to-1) -/

/-- `24`-byte `size_t meta[3]` heap predicate (`tbs_off` `+0`, `tbs_len` `+8`, `sig_off` `+16`). -/
def meta3Mem (p m0 m1 m2 : BitVec 64) : Mem 64 → Prop :=
  cell64 p m0 ⋆ cell64 (p + 8#64) m1 ⋆ cell64 (p + 16#64) m2

/-- Read-only byte slice readable from frame `R` (disjoint from mutated outputs) or disjoint
`.rodata` `ro.mem`. -/
def X509FrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Read-only byte slice readable from mutable RAM frame `R` (disjoint from mutated outputs;
required on paths invoking RAM-only `bsslCryptoBaseEnv` callees such as `bssl_ed25519_verify`). -/
def X509FrameRamReadable (R : Mem 64 → Prop) (p : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr

/-- Pure null-address reservation predicate guaranteeing non-empty `.stackalloc` allocations
return a non-null pointer (`p ≠ 0#64`) without polluting the spatial heap with `region 0#64 1`. -/
def x509NullReserved (ro : RoState) (m : Mem 64) : Prop :=
  (0#64 : BitVec 64) ∈ m ∨ (0#64 : BitVec 64) ∈ ro.mem

/-- ITU-T X.690 §8.6 DER BIT STRING check matching `asym_is_valid_bitstring`. -/
def derBitstringValid (bs : List UInt8) : Bool :=
  match bs with
  | [] => false
  | [unused] => unused == 0
  | unused :: rest =>
    decide (unused.toNat ≤ 7) &&
    match rest.getLast? with
    | some last => (last &&& UInt8.ofNat (2 ^ unused.toNat - 1)) == 0
    | none => false

/-- ITU-T X.690 §8.3.2 minimal signed DER INTEGER check matching `asym_is_valid_der_integer`. -/
def derIntegerValid (bs : List UInt8) (requireNonneg : Bool) : Bool :=
  match bs with
  | [] => false
  | [b0] => !(requireNonneg && (b0 &&& 0x80) != 0)
  | b0 :: b1 :: _ =>
    !(requireNonneg && (b0 &&& 0x80) != 0) &&
    !(b0 == 0x00 && (b1 &&& 0x80) == 0) &&
    !(b0 == 0xff && (b1 &&& 0x80) != 0)

/-- Saturating unsigned 64-bit DER integer parser matching `asym_parse_der_uint64_sat`. -/
def parseDerUint64Sat (bs : List UInt8) : Option Nat :=
  if !derIntegerValid bs true then none
  else
    let body := if decide (bs.length > 1) && bs.getD 0 0 == 0x00 then bs.drop 1 else bs
    if decide (body.length > 8) then some (2 ^ 64 - 1)
    else some (body.foldl (fun acc b => acc * 256 + b.toNat) 0)

/-- Validate one RDN `SET` of `AttributeTypeAndValue` `SEQUENCE`s (`asym_check_der_name`). -/
def checkRdnAux : Nat → List UInt8 → Bool
  | 0, bs => bs.isEmpty
  | fuel + 1, bs =>
    if bs.isEmpty then true
    else match derGetTlv bs 0x30 with
    | none => false
    | some (atv, rest) =>
      match derGetTlv atv 0x06 with
      | none => false
      | some (oid, atv1) =>
        if oid.isEmpty || decide (atv1.length < 2) then false
        else
          let vtag := atv1.getD 0 0
          if (vtag &&& 0x1f) == 0x1f then false
          else match derGetTlv atv1 vtag with
          | some (_, []) => checkRdnAux fuel rest
          | _ => false

/-- Validate an X.509 `Name` (`SEQUENCE OF RelativeDistinguishedName`). -/
def checkDerNameAux : Nat → List UInt8 → Bool
  | 0, bs => bs.isEmpty
  | fuel + 1, bs =>
    if bs.isEmpty then true
    else match derGetTlv bs 0x31 with
    | none => false
    | some (rdn, rest) =>
      if rdn.isEmpty || !checkRdnAux rdn.length rdn then false
      else checkDerNameAux fuel rest

/-- Pure X.509 DER `Name` validator matching `asym_check_der_name`. -/
def checkDerName (bs : List UInt8) : Bool :=
  checkDerNameAux bs.length bs

/-- Decode a 2-digit ASCII decimal field inside a 14-byte timestamp. -/
def dec2Ascii (t14 : List UInt8) (off : Nat) : Nat :=
  ((t14.getD off 0).toNat - 0x30) * 10 + ((t14.getD (off + 1) 0).toNat - 0x30)

/-- Check RFC 5280 UTCTime (`0x17`) or GeneralizedTime (`0x18`), normalize to 14-byte
`YYYYMMDDHHMMSS` ASCII digits, and enforce Gregorian calendar + leap-year bounds matching
`asym_check_der_time`. -/
def parseDerTime14 (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  let parsed : Option (List UInt8 × List UInt8) :=
    match bs with
    | 0x17 :: _ =>
      match derGetTlv bs 0x17 with
      | some (t, rest) =>
        if t.length != 13 || t.getD 12 0 != 0x5a then none
        else if !(t.take 12).all (fun b => decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39)) then
          none
        else
          let pfx : List UInt8 :=
            if decide (t.getD 0 0 ≥ 0x35) then [0x31, 0x39] else [0x32, 0x30]
          some (pfx ++ t.take 12, rest)
      | none => none
    | 0x18 :: _ =>
      match derGetTlv bs 0x18 with
      | some (t, rest) =>
        if t.length != 15 || t.getD 14 0 != 0x5a then none
        else if !(t.take 14).all (fun b => decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39)) then
          none
        else some (t.take 14, rest)
      | none => none
    | _ => none
  match parsed with
  | none => none
  | some (t14, rest) =>
    let yHi := dec2Ascii t14 0
    let yLo := dec2Ascii t14 2
    let mon := dec2Ascii t14 4
    let day := dec2Ascii t14 6
    let hour := dec2Ascii t14 8
    let min := dec2Ascii t14 10
    let sec := dec2Ascii t14 12
    if decide (mon < 1) || decide (mon > 12) || decide (day < 1) ||
       decide (hour > 23) || decide (min > 59) || decide (sec > 59) then none
    else
      let maxDay :=
        if mon == 4 || mon == 6 || mon == 9 || mon == 11 then 30
        else if mon == 2 then
          let leap := if yLo != 0 then (yLo % 4 == 0) else (yHi % 4 == 0)
          if leap then 29 else 28
        else 31
      if decide (day ≤ maxDay) then some (t14, rest) else none

/-- Lexicographic `≤` on byte lists matching `asym_time14_le`. -/
def bytesLexLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a > b then false else bytesLexLe as bs

/-- Accumulated X.509 v3 extension flags (`asym_check_v3_extensions`). -/
structure X509ExtState where
  seenBc : Bool := false
  bcCa : Bool := false
  hasPathlen : Bool := false
  pathlen : Nat := 0
  seenKu : Bool := false
  kuByte1 : UInt8 := 0
  deriving DecidableEq, Repr

/-- Walk X.509 v3 extension `SEQUENCE` enforcing duplicate BC/KU rejection, `pathLenConstraint`,
`KeyUsage` bitstring validity, and critical extension whitelist. -/
def checkV3ExtListFull : Nat → List UInt8 → X509ExtState → Option X509ExtState
  | 0, [], st => some st
  | 0, _ :: _, _ => none
  | fuel + 1, bs, st =>
    if bs.isEmpty then some st
    else match derGetTlv bs 0x30 with
    | none => none
    | some (ext0, restExts) =>
      match derGetTlv ext0 0x06 with
      | none => none
      | some (oid, ext1) =>
        if oid.isEmpty then none
        else
          let critStep : Option (Bool × List UInt8) :=
            match ext1 with
            | 0x01 :: _ =>
              match derGetTlv ext1 0x01 with
              | some ([0xff], r) => some (true, r)
              | some ([0x00], r) => some (false, r)
              | _ => none
            | _ => some (false, ext1)
          match critStep with
          | none => none
          | some (crit, ext2) =>
            match derGetTlv ext2 0x04 with
            | some (val, []) =>
              if oid == [0x55, 0x1d, 0x13] then
                if st.seenBc then none
                else match derGetTlv val 0x30 with
                | some (bc0, []) =>
                  let caStep : Option (Bool × List UInt8) :=
                    match bc0 with
                    | 0x01 :: _ =>
                      match derGetTlv bc0 0x01 with
                      | some ([0xff], r) => some (true, r)
                      | some ([0x00], r) => some (false, r)
                      | _ => none
                    | _ => some (false, bc0)
                  match caStep with
                  | none => none
                  | some (ca, bc1) =>
                    if bc1.isEmpty then
                      checkV3ExtListFull fuel restExts { st with seenBc := true, bcCa := ca }
                    else if !ca then none
                    else match derGetTlv bc1 0x02 with
                    | some (plBs, []) =>
                      match parseDerUint64Sat plBs with
                      | some pl =>
                        checkV3ExtListFull fuel restExts
                          { st with
                            seenBc := true, bcCa := true, hasPathlen := true, pathlen := pl }
                      | none => none
                    | _ => none
                | _ => none
              else if oid == [0x55, 0x1d, 0x0f] then
                if st.seenKu then none
                else match derGetTlv val 0x03 with
                | some (kuBits, []) =>
                  if !derBitstringValid kuBits || decide (kuBits.length < 2) then none
                  else checkV3ExtListFull fuel restExts
                    { st with seenKu := true, kuByte1 := kuBits.getD 1 0 }
                | _ => none
              else
                let knownCrit := oid == [0x55, 0x1d, 0x11] || oid == [0x55, 0x1d, 0x25]
                if crit && !knownCrit then none
                else checkV3ExtListFull fuel restExts st
            | _ => none

/-- Full X.509 v3 optional unique-ID and extension policy check matching
`asym_check_v3_extensions(tbs, version, cert_mode, depth_below)`. -/
def checkV3ExtensionsFull (tbs : List UInt8) (version certMode depthBelow : Nat) : Bool :=
  let s1 : Option (List UInt8) :=
    match tbs with
    | 0x81 :: _ =>
      if decide (version < 1) then none
      else match derGetTlv tbs 0x81 with
      | some (uid, rest) => if derBitstringValid uid then some rest else none
      | none => none
    | _ => some tbs
  match s1 with
  | none => false
  | some t1 =>
    let s2 : Option (List UInt8) :=
      match t1 with
      | 0x82 :: _ =>
        if decide (version < 1) then none
        else match derGetTlv t1 0x82 with
        | some (uid, rest) => if derBitstringValid uid then some rest else none
        | none => none
      | _ => some t1
    match s2 with
    | none => false
    | some t2 =>
      let extSt? : Option X509ExtState :=
        if t2.isEmpty then some {}
        else if version != 2 then none
        else match derGetTlv t2 0xa3 with
        | some (extsWrap, []) =>
          match derGetTlv extsWrap 0x30 with
          | some (extsSeq, []) => checkV3ExtListFull extsSeq.length extsSeq {}
          | _ => none
        | _ => none
      match extSt? with
      | none => false
      | some st =>
        if certMode == 1 then
          st.bcCa && (!st.hasPathlen || decide (depthBelow ≤ st.pathlen)) &&
            (!st.seenKu || (st.kuByte1 &&& 0x04) != 0)
        else if certMode == 0 then
          !st.seenKu || (st.kuByte1 &&& 0x80) != 0
        else
          let need : UInt8 := if st.bcCa then 0x84 else 0x80
          !st.seenKu || (st.kuByte1 &&& need) != 0

/-- Full X.509 v3 Ed25519 certificate extractor matching `asym_extract_ed25519_cert_impl`
line-for-line (`certMode = 0` leaf, `1` CA at `depthBelow`, `2` generic extract). -/
def extractEd25519CertFull (certDer : List UInt8) (certMode depthBelow : Nat) :
    Option ExtractedEd25519Cert :=
  let certLen := certDer.length
  match derGetTlv certDer 0x30 with
  | some (certSeq, []) =>
    if decide (certSeq.length > certLen) then none
    else
      let tbsOff := certLen - certSeq.length
      match derGetTlv certSeq 0x30 with
      | none => none
      | some (tbs0, certSeq1) =>
        let tbsEnd := certLen - certSeq1.length
        if decide (tbsEnd ≤ tbsOff) then none
        else match derGetTlv certSeq1 0x30 with
        | none => none
        | some (sigAlg, certSeq2) =>
          if !isEd25519AlgSeq sigAlg then none
          else match derGetTlv certSeq2 0x03 with
          | some (sigBits, []) =>
            if sigBits.length != 65 || sigBits.getD 0 1 != 0 || decide (certLen < 64) then none
            else
              let sigOff := certLen - 64
              if decide (sigOff < tbsEnd) then none
              else
                let verStep : Option (Nat × List UInt8) :=
                  match tbs0 with
                  | 0xa0 :: _ =>
                    match derGetTlv tbs0 0xa0 with
                    | some (verWrap, tbsRest) =>
                      match derGetTlv verWrap 0x02 with
                      | some ([v], []) =>
                        if decide (v.toNat > 2) then none else some (v.toNat, tbsRest)
                      | _ => none
                    | _ => none
                  | _ => some (0, tbs0)
                match verStep with
                | none => none
                | some (ver, tbs1) =>
                  match derGetTlv tbs1 0x02 with
                  | none => none
                  | some (serial, tbs2) =>
                    if !derIntegerValid serial false then none
                    else match derGetTlv tbs2 0x30 with
                    | none => none
                    | some (tbsSigAlg, tbs3) =>
                      if !isEd25519AlgSeq tbsSigAlg then none
                      else match derGetTlv tbs3 0x30 with
                      | none => none
                      | some (issuer, tbs4) =>
                        if !checkDerName issuer || (certMode == 1 && issuer.isEmpty) then none
                        else match derGetTlv tbs4 0x30 with
                        | none => none
                        | some (validity, tbs5) =>
                          match parseDerTime14 validity with
                          | none => none
                          | some (nb14, val1) =>
                            match parseDerTime14 val1 with
                            | some (na14, []) =>
                              if !bytesLexLe nb14 na14 then none
                              else match derGetTlv tbs5 0x30 with
                              | none => none
                              | some (subject, tbs6) =>
                                if !checkDerName subject || (certMode == 1 && subject.isEmpty) then
                                  none
                                else match derGetTlv tbs6 0x30 with
                                | none => none
                                | some (spki, tbs7) =>
                                  match derGetTlv spki 0x30 with
                                  | none => none
                                  | some (spkiAlg, spki1) =>
                                    if !isEd25519AlgSeq spkiAlg then none
                                    else match derGetTlv spki1 0x03 with
                                    | some (pkBits, []) =>
                                      if pkBits.length != 33 || pkBits.getD 0 1 != 0 then none
                                      else if !checkV3ExtensionsFull tbs7 ver certMode
                                          depthBelow then none
                                      else
                                        some { tbsOff := tbsOff
                                               tbsLen := tbsEnd - tbsOff
                                               sigOff := sigOff
                                               pub32 := pkBits.drop 1 }
                                    | _ => none
                            | _ => none
          | _ => none
  | _ => none

/-- Extracted X.509 `TBSCertificate` issuer and subject DER byte ranges. -/
structure ExtractedTbsNames where
  issuerOff : Nat
  issuerLen : Nat
  subjectOff : Nat
  subjectLen : Nat
  deriving DecidableEq, Repr

/-- Pure X.509 `TBSCertificate` issuer/subject extractor matching `asym_extract_tbs_names`
line-for-line (`Src.Crypto.X509.X509`, L399–L436). -/
def extractTbsNames (certDer : List UInt8) : Option ExtractedTbsNames :=
  let certLen := certDer.length
  match derGetTlv certDer 0x30 with
  | some (certSeq, []) =>
    match derGetTlv certSeq 0x30 with
    | none => none
    | some (tbs0, certSeq1) =>
      let tbsEnd := certLen - certSeq1.length
      match derGetTlv certSeq1 0x30 with
      | none => none
      | some (_, certSeq2) =>
        match derGetTlv certSeq2 0x03 with
        | some (_, []) =>
          let verStep : Option (List UInt8) :=
            match tbs0 with
            | 0xa0 :: _ =>
              match derGetTlv tbs0 0xa0 with
              | some (verWrap, tbsRest) =>
                match derGetTlv verWrap 0x02 with
                | some ([v], []) => if decide (v.toNat > 2) then none else some tbsRest
                | _ => none
              | _ => none
            | _ => some tbs0
          match verStep with
          | none => none
          | some tbs1 =>
            match derGetTlv tbs1 0x02 with
            | none => none
            | some (serial, tbs2) =>
              if !derIntegerValid serial false then none
              else match derGetTlv tbs2 0x30 with
              | none => none
              | some (_, tbs3) =>
                match derGetTlv tbs3 0x30 with
                | none => none
                | some (issuer, tbs4) =>
                  if !checkDerName issuer then none
                  else match derGetTlv tbs4 0x30 with
                  | none => none
                  | some (_, tbs5) =>
                    match derGetTlv tbs5 0x30 with
                    | none => none
                    | some (subject, tbs6) =>
                      if !checkDerName subject then none
                      else
                        some { issuerOff := tbsEnd - tbs4.length - issuer.length
                               issuerLen := issuer.length
                               subjectOff := tbsEnd - tbs6.length - subject.length
                               subjectLen := subject.length }
        | _ => none
  | _ => none

/-- Verify a single DER Ed25519 certificate under `trustedCaPk32` at `(certMode, depthBelow)`. -/
def verifyEd25519CertDepth (certDer trustedCaPk32 : List UInt8)
    (certMode depthBelow : Nat) : Option (List UInt8) :=
  match extractEd25519CertFull certDer certMode depthBelow with
  | none => none
  | some ext =>
    let tbsBytes := (certDer.drop ext.tbsOff).take ext.tbsLen
    let sigBytes := (certDer.drop ext.sigOff).take 64
    if ed25519VerifySpec trustedCaPk32 tbsBytes sigBytes then some ext.pub32 else none

/-- Pure issuer/subject match predicate refining `bssl_x509_subject_matches_issuer`. -/
def x509SubjectMatchesIssuer (leafDer issDer : List UInt8) : Bool :=
  match extractTbsNames leafDer, extractTbsNames issDer with
  | some ln, some in_ =>
    decide (0 < ln.issuerLen) && ln.issuerLen == in_.subjectLen &&
    (leafDer.drop ln.issuerOff).take ln.issuerLen ==
      (issDer.drop in_.subjectOff).take in_.subjectLen
  | _, _ => false

/-! ## 2. Strict ASN.1 DER TLV & Helper Specifications (`12` functions) -/

/-- Strong specification of `bssl_der_get_tlv(cbs, expected_tag, out)` (`cbs.cc:CBS_get_asn1`):
- `cbsPtr = 0 ∨ outPtr = 0`: returns `0#32`, `m` untouched (no memory required);
- `cbs.data = 0` or `Ref.derGetTlv bs expected_tag = none`: returns `0#32`, `m` untouched (no
  `outPtr` memory required);
- `Ref.derGetTlv bs expected_tag = some (val, rem)`: reads `bs` via `BytesReadable ro` (RAM or
  `.rodata`), writes `val` slice into uninitialized `region outPtr 16`, advances `cbs` to `rem`,
  and returns `1#32`. -/
def bsslDerGetTlvSpec (ro : RoState) : Spec [i64, i8, i64] [i32] :=
  fun (cbsPtr, expTag, outPtr, ()) m Q _ =>
    if cbsPtr = 0#64 ∨ outPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R0 : Mem 64 → Prop),
        (Eq (cbs.At cbsPtr) ⋆ R0) m ∧
        if cbs.data = 0#64 then
          Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
            match derGetTlv bs (UInt8.ofBitVec expTag) with
            | none => Q (0#32, ()) m
            | some (val, rem) =>
              ∃ (R : Mem 64 → Prop),
                (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) m ∧
                let hdr := bs.length - (val.length + rem.length)
                let cbs' : CBS :=
                  { data := cbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length
                    len := BitVec.ofNat 64 rem.length }
                let out' : CBS :=
                  { data := cbs.data + BitVec.ofNat 64 hdr
                    len := BitVec.ofNat 64 val.length }
                ∀ m', (Eq (cbs'.At cbsPtr) ⋆ Eq (out'.At outPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `asym_is_ed25519_alg_seq(alg)` (`x509_cmp.cc`):
returns `1#32` iff `alg.data ≠ 0` and `Ref.isEd25519AlgSeq algBs = true` (`06 03 2b 65 70`),
with `m` untouched and ZERO `0#64 ∈ m` requirement. -/
def asymIsEd25519AlgSeqSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (algData, algLen, ()) m Q _ =>
    if algData = 0#64 then
      Q (0#32, ()) m
    else
      x509NullReserved ro m ∧
      ∃ (algBs : List UInt8),
        algBs.length = algLen.toNat ∧ BytesReadable ro m algData algBs ∧
        Q (if isEd25519AlgSeq algBs then 1#32 else 0#32, ()) m

/-- Specification of `asym_oid_eq3(oid, b0, b1, b2)`: returns `1#32` iff `oid.len = 3` and the 3
bytes at `oid.data` equal `[b0, b1, b2]`, leaving `m` untouched. -/
def asymOidEq3Spec (ro : RoState) : Spec [i64, i64, i8, i8, i8] [i32] :=
  fun (oidData, oidLen, b0, b1, b2, ()) m Q _ =>
    if oidLen ≠ 3#64 then
      Q (0#32, ()) m
    else
      ∃ (oidBs : List UInt8),
        oidBs.length = 3 ∧ BytesReadable ro m oidData oidBs ∧
        let want : List UInt8 := [UInt8.ofBitVec b0, UInt8.ofBitVec b1, UInt8.ofBitVec b2]
        Q (if oidBs = want then 1#32 else 0#32, ()) m

/-- Specification of `asym_is_valid_bitstring(bs)` (`cbs.cc:CBS_is_valid_asn1_bitstring`):
returns `1#32` iff `bs ≠ 0` and its contents satisfy `derBitstringValid`, leaving `m` untouched. -/
def asymIsValidBitstringSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (bsPtr, ()) m Q _ =>
    if bsPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At bsPtr) ⋆ R) m ∧
        if cbs.len = 0#64 then
          Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
            Q (if derBitstringValid bs then 1#32 else 0#32, ()) m

/-- Specification of `asym_is_valid_der_integer(in, require_nonneg)`
(`cbs.cc:CBS_is_valid_asn1_integer`): returns `1#32` iff `in ≠ 0` and its contents satisfy
`derIntegerValid`, leaving `m` untouched. -/
def asymIsValidDerIntegerSpec (ro : RoState) : Spec [i64, i32] [i32] :=
  fun (inPtr, reqNonneg, ()) m Q _ =>
    if inPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At inPtr) ⋆ R) m ∧
        if cbs.len = 0#64 then
          Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
            Q (if derIntegerValid bs (decide (reqNonneg ≠ 0#32)) then 1#32 else 0#32, ()) m

/-- Specification of `asym_parse_der_uint64_sat(in, out_val)` (`v3_purp.cc`):
returns `0#32` (`m` untouched) on null pointers or invalid non-negative DER INTEGER; otherwise
writes `parseDerUint64Sat bs = some v` (saturating at `2^64 - 1`) into `region outPtr 8` and
returns `1#32`. -/
def asymParseDerUint64SatSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (inPtr, outPtr, ()) m Q _ =>
    if outPtr = 0#64 ∨ inPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R0 : Mem 64 → Prop),
        (Eq (cbs.At inPtr) ⋆ R0) m ∧
        if cbs.len = 0#64 then
          Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
            match parseDerUint64Sat bs with
            | none => Q (0#32, ()) m
            | some v =>
              ∃ (R : Mem 64 → Prop),
                (region outPtr 8 ⋆ R) m ∧
                ∀ m', (cell64 outPtr (BitVec.ofNat 64 v) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `asym_check_der_name(name_in)` (`x_name.cc:x509_parse_name`):
returns `1#32` iff `name_in ≠ 0` and either `len = 0` or `data ≠ 0 ∧ checkDerName bs = true`,
leaving `m` untouched. -/
def asymCheckDerNameSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (namePtr, ()) m Q _ =>
    if namePtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At namePtr) ⋆ R) m ∧
        if cbs.len = 0#64 then
          Q (1#32, ()) m
        else if cbs.data = 0#64 then
          Q (0#32, ()) m
        else
          x509NullReserved ro m ∧
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ cbs.data.toNat + bs.length < 2 ^ 64 ∧
            BytesReadable ro m cbs.data bs ∧
            Q (if checkDerName bs then 1#32 else 0#32, ()) m

/-- Specification of `asym_check_der_time(v, out14)` (`cbs.cc:CBS_parse_rfc5280_time_internal`):
- null `v` / `out14` or `v.len = 0`: returns `0#32`, `m` untouched;
- valid time (`parseDerTime14 bs = some (t14, rem)`): advances `v` past the TLV, writes `t14`
  into `region out14Ptr 14`, and returns `1#32`;
- malformed time (`parseDerTime14 bs = none`): returns `0#32` (may partially mutate `v`/`out14`).
-/
def asymCheckDerTimeSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (vPtr, out14Ptr, ()) m Q _ =>
    if vPtr = 0#64 ∨ out14Ptr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (v : CBS) (R0 : Mem 64 → Prop),
        (Eq (v.At vPtr) ⋆ R0) m ∧
        if v.len = 0#64 then
          Q (0#32, ()) m
        else
          x509NullReserved ro m ∧ v.data ≠ 0#64 ∧
          ∃ (bs : List UInt8) (R : Mem 64 → Prop),
            bs.length = v.len.toNat ∧
            (Eq (v.At vPtr) ⋆ region out14Ptr 14 ⋆ R) m ∧
            X509FrameBytesReadable ro m R v.data bs ∧
            match parseDerTime14 bs with
            | none =>
              ∀ m', (region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) m' → Q (0#32, ()) m'
            | some (t14, rem) =>
              let consumed := bs.length - rem.length
              let v' : CBS :=
                { data := v.data + BitVec.ofNat 64 consumed
                  len := BitVec.ofNat 64 rem.length }
              ∀ m', (Eq (v'.At vPtr) ⋆ Eq (t14.At out14Ptr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `asym_time14_le(a14, b14)` (`a_time.cc`):
lexicographically compares two 14-byte timestamps via `bytesLexLe`, leaving `m` untouched. -/
def asymTime14LeSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (aBs bBs : List UInt8),
      aBs.length = 14 ∧ bBs.length = 14 ∧
      BytesReadable ro m aPtr aBs ∧ BytesReadable ro m bPtr bBs ∧
      Q (if bytesLexLe aBs bBs then 1#32 else 0#32, ()) m

/-- Specification of `asym_check_v3_extensions(tbs_in, version, cert_mode, depth_below)`
(`v3_bcons.cc`): checks optional unique IDs, duplicate BC/KU rejection, `pathLenConstraint`,
`KeyUsage`, and critical extensions per `checkV3ExtensionsFull`, leaving `m` untouched. -/
def asymCheckV3ExtensionsSpec (ro : RoState) : Spec [i64, i8, i32, i64] [i32] :=
  fun (tbsPtr, version, certMode, depthBelow, ()) m Q _ =>
    if tbsPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (tbs : CBS) (R : Mem 64 → Prop),
        (Eq (tbs.At tbsPtr) ⋆ R) m ∧
        if tbs.len = 0#64 then
          Q (if checkV3ExtensionsFull [] version.toNat certMode.toNat depthBelow.toNat
             then 1#32 else 0#32, ()) m
        else
          x509NullReserved ro m ∧
          ∃ (bs : List UInt8),
            bs.length = tbs.len.toNat ∧ tbs.data ≠ 0#64 ∧
            tbs.data.toNat + bs.length < 2 ^ 64 ∧
            BytesReadable ro m tbs.data bs ∧
            Q (if checkV3ExtensionsFull bs version.toNat certMode.toNat depthBelow.toNat
               then 1#32 else 0#32, ()) m

/-- Concrete compositional specification of `asym_extract_ed25519_cert_impl(cert_der, cert_len,
out_meta3, out_pub32, cert_mode, depth_below)` refining exact `extractEd25519CertFull` (ZERO
abstract `extractFn` parameter):
- null pointer (`certPtr = 0 ∨ metaPtr = 0 ∨ outPubPtr = 0`): returns `0#32`, `m` untouched;
- parse failure (`extractEd25519CertFull = none`): returns `0#32`, leaving `outPubPtr` untouched
  in frame `R` (only `metaPtr` may be written);
- parse success (`extractEd25519CertFull = some ext`): writes `meta3Mem` and `ext.pub32` into
  `region metaPtr 24 ⋆ region outPubPtr 32` and returns `1#32`. -/
def asymExtractEd25519CertImplSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (certPtr, certLen, metaPtr, outPubPtr, certMode, depthBelow, ()) m Q _ =>
    if certPtr = 0#64 ∨ metaPtr = 0#64 ∨ outPubPtr = 0#64 then
      Q (0#32, ()) m
    else
      x509NullReserved ro m ∧
      ∃ (certDer : List UInt8) (R : Mem 64 → Prop),
        certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
        match extractEd25519CertFull certDer certMode.toNat depthBelow.toNat with
        | none =>
          (region metaPtr 24 ⋆ R) m ∧
          X509FrameBytesReadable ro m R certPtr certDer ∧
          ∀ m', (region metaPtr 24 ⋆ R) m' → Q (0#32, ()) m'
        | some ext =>
          (region metaPtr 24 ⋆ region outPubPtr 32 ⋆ R) m ∧
          X509FrameBytesReadable ro m R certPtr certDer ∧
          ∀ m',
            (meta3Mem metaPtr (BitVec.ofNat 64 ext.tbsOff) (BitVec.ofNat 64 ext.tbsLen)
                (BitVec.ofNat 64 ext.sigOff) ⋆
              Eq (ext.pub32.At outPubPtr) ⋆ R) m' →
            Q (1#32, ()) m'

/-- Concrete compositional specification of `asym_extract_tbs_names(cert_der, cert_len, out_issuer,
out_subject)` refining exact `extractTbsNames` (ZERO abstract `namesFn` parameter):
- null pointer: returns `0#32`, `m` untouched;
- parse failure (`extractTbsNames = none`): returns `0#32` (`out_issuer`/`out_subject` as regions);
- parse success (`extractTbsNames = some ns`): populates `out_issuer` and `out_subject` `CBS`
  slices pointing into `certPtr` and returns `1#32`. -/
def asymExtractTbsNamesSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (certPtr, certLen, outIssPtr, outSubjPtr, ()) m Q _ =>
    if certPtr = 0#64 ∨ outIssPtr = 0#64 ∨ outSubjPtr = 0#64 then
      Q (0#32, ()) m
    else
      x509NullReserved ro m ∧
      ∃ (certDer : List UInt8) (R : Mem 64 → Prop),
        certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
        (region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m ∧
        X509FrameBytesReadable ro m R certPtr certDer ∧
        match extractTbsNames certDer with
        | none =>
          ∀ m', (region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m' → Q (0#32, ()) m'
        | some ns =>
          let issCbs : CBS :=
            { data := certPtr + BitVec.ofNat 64 ns.issuerOff
              len := BitVec.ofNat 64 ns.issuerLen }
          let subjCbs : CBS :=
            { data := certPtr + BitVec.ofNat 64 ns.subjectOff
              len := BitVec.ofNat 64 ns.subjectLen }
          ∀ m', (Eq (issCbs.At outIssPtr) ⋆ Eq (subjCbs.At outSubjPtr) ⋆ R) m' → Q (1#32, ()) m'

/-! ## 3. Unified Public X.509 Certificate Verification & Matching Specs (`5` functions) -/

/-- Canonical specification of `bssl_x509_extract_ed25519_cert(cert_der, cert_len, out_tbs_off,
out_tbs_len, out_pub32, out_sig_off)` (`x_x509.cc:d2i_X509`, BoGo direct interface):
- Any null pointer: returns `0#32`, `m` untouched (ZERO `0#64 ∈ m` leak).
- Parse failure (`extractEd25519CertFull certDer 2 0 = none`): returns `0#32`, `m` untouched.
- Parse success (`some ext`): writes `ext.{tbsOff, tbsLen, sigOff, pub32}` into uninitialized
  output `region`s and returns `1#32` (supports RAM & `.rodata` `certDer`). -/
def bsslX509ExtractEd25519CertSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (certPtr, certLen, tbsOffPtr, tbsLenPtr, outPubPtr, sigOffPtr, ()) m Q _ =>
    if tbsOffPtr = 0#64 ∨ tbsLenPtr = 0#64 ∨ sigOffPtr = 0#64 ∨
       certPtr = 0#64 ∨ outPubPtr = 0#64 then
      Q (0#32, ()) m
    else
      x509NullReserved ro m ∧
      ∃ (certDer : List UInt8),
        certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
        match extractEd25519CertFull certDer 2 0 with
        | none =>
          BytesReadable ro m certPtr certDer ∧ Q (0#32, ()) m
        | some ext =>
          ∃ (R : Mem 64 → Prop),
            (region tbsOffPtr 8 ⋆ region tbsLenPtr 8 ⋆ region sigOffPtr 8 ⋆
              region outPubPtr 32 ⋆ R) m ∧
            X509FrameBytesReadable ro m R certPtr certDer ∧
            ∀ m',
              (cell64 tbsOffPtr (BitVec.ofNat 64 ext.tbsOff) ⋆
                cell64 tbsLenPtr (BitVec.ofNat 64 ext.tbsLen) ⋆
                cell64 sigOffPtr (BitVec.ofNat 64 ext.sigOff) ⋆
                Eq (ext.pub32.At outPubPtr) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Shared unified core contract for `bssl_x509_verify_ed25519_{der,ca_depth_der,ca_der}`
covering BOTH `caPtr = 0#64` (NEVER self-signs!) AND `caPtr ≠ 0#64`, BOTH parse failure AND
signature failure/success, with ZERO `0#64 ∈ m` / `region 0#64 1` leaks:
- `caPtr = 0 ∨ outPubPtr = 0 ∨ certPtr = 0`: fails closed with `0#32`, `m` untouched;
- parse failure (`extractEd25519CertFull certDer certMode depthBelow = none`): returns `0#32`,
  `m` untouched (`out_pub32` NOT clobbered);
- parse success + valid Ed25519 signature (`verifyEd25519CertDepth = some ext.pub32`): writes
  `ext.pub32` to `outPubPtr` and returns `1#32`;
- parse success + invalid Ed25519 signature (`verifyEd25519CertDepth = none`): explicitly zeroes
  all `32` bytes of `outPubPtr` (`List.replicate 32 0`) and returns `0#32`. -/
def x509VerifyEd25519CoreSpec (ro : RoState) (certMode depthBelow : Nat)
    (certPtr certLen caPtr outPubPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  if caPtr = 0#64 ∨ outPubPtr = 0#64 ∨ certPtr = 0#64 then
    Q (0#32, ()) m
  else
    x509NullReserved ro m ∧
    ∃ (certDer : List UInt8),
      certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
      match extractEd25519CertFull certDer certMode depthBelow with
      | none =>
        BytesReadable ro m certPtr certDer ∧ Q (0#32, ()) m
      | some _ =>
        ∃ (caPkBs : List UInt8) (R : Mem 64 → Prop),
          caPkBs.length = 32 ∧
          (region outPubPtr 32 ⋆ R) m ∧
          X509FrameRamReadable R certPtr certDer ∧
          X509FrameRamReadable R caPtr caPkBs ∧
          match verifyEd25519CertDepth certDer caPkBs certMode depthBelow with
          | some pub32 =>
            ∀ m', (Eq (pub32.At outPubPtr) ⋆ R) m' → Q (1#32, ()) m'
          | none =>
            ∀ m', (Eq ((List.replicate 32 (0 : UInt8)).At outPubPtr) ⋆ R) m' → Q (0#32, ()) m'

/-- Unified specification of `bssl_x509_verify_ed25519_der(cert_der, cert_len, trusted_ca_pk32,
out_pub32)` (`x_all.cc:X509_verify`, leaf mode `certMode = 0, depthBelow = 0`). -/
def bsslX509VerifyEd25519DerSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (certPtr, certLen, caPtr, outPubPtr, ()) m Q _ =>
    x509VerifyEd25519CoreSpec ro 0 0 certPtr certLen caPtr outPubPtr m Q

/-- Unified specification of `bssl_x509_verify_ed25519_ca_depth_der(cert_der, cert_len,
trusted_ca_pk32, out_pub32, depth_below)` (`x509_vfy.cc`, CA mode `certMode = 1`). -/
def bsslX509VerifyEd25519CaDepthDerSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (certPtr, certLen, caPtr, outPubPtr, depthBelow, ()) m Q _ =>
    x509VerifyEd25519CoreSpec ro 1 depthBelow.toNat certPtr certLen caPtr outPubPtr m Q

/-- Unified specification of `bssl_x509_verify_ed25519_ca_der(cert_der, cert_len, trusted_ca_pk32,
out_pub32)` (`x_all.cc:X509_verify`, CA mode `certMode = 1, depthBelow = 0`). -/
def bsslX509VerifyEd25519CaDerSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (certPtr, certLen, caPtr, outPubPtr, ()) m Q _ =>
    bsslX509VerifyEd25519CaDepthDerSpec ro (certPtr, certLen, caPtr, outPubPtr, 0#64, ()) m Q
      (fun _ _ _ _ => False)

/-- Unified specification of `bssl_x509_subject_matches_issuer(leaf_der, leaf_len, issuer_der,
issuer_len)` (`ssl_cert.cc:ssl_cert_matches_issuer`):
- Fails closed (`0#32`, `m` untouched) on null pointers or unparseable DER without touching
  `issuer_der` when `leaf_der` is null or invalid;
- Otherwise returns `1#32` iff `x509SubjectMatchesIssuer leafDer issDer = true` (non-empty,
  equal-length, byte-for-byte match between leaf `tbs.issuer` and issuer `tbs.subject`), with
  `BytesReadable` RAM/`.rodata`/aliasing support and ZERO `0#64 ∈ m` leaks. -/
def bsslX509SubjectMatchesIssuerSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (leafPtr, leafLen, issPtr, issLen, ()) m Q _ =>
    if leafPtr = 0#64 then
      Q (0#32, ()) m
    else
      x509NullReserved ro m ∧
      ∃ (leafDer : List UInt8),
        leafDer.length = leafLen.toNat ∧ leafPtr.toNat + leafDer.length < 2 ^ 64 ∧
        BytesReadable ro m leafPtr leafDer ∧
        match extractTbsNames leafDer with
        | none => Q (0#32, ()) m
        | some _ =>
          if issPtr = 0#64 then
            Q (0#32, ()) m
          else
            ∃ (issDer : List UInt8),
              issDer.length = issLen.toNat ∧ issPtr.toNat + issDer.length < 2 ^ 64 ∧
              BytesReadable ro m issPtr issDer ∧
              Q (if x509SubjectMatchesIssuer leafDer issDer then 1#32 else 0#32, ()) m

/-! ## 4. Canonical `SpecEntry` Table (`Src/Crypto/X509/X509.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `17` functions in `Src.Crypto.X509.X509` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_der_get_tlv", [i64, i8, i64], [i32], bsslDerGetTlvSpec ro, true⟩
  , ⟨"asym_is_ed25519_alg_seq", [i64, i64], [i32], asymIsEd25519AlgSeqSpec ro, true⟩
  , ⟨"asym_oid_eq3", [i64, i64, i8, i8, i8], [i32], asymOidEq3Spec ro, true⟩
  , ⟨"asym_is_valid_bitstring", [i64], [i32], asymIsValidBitstringSpec ro, true⟩
  , ⟨"asym_is_valid_der_integer", [i64, i32], [i32], asymIsValidDerIntegerSpec ro, true⟩
  , ⟨"asym_parse_der_uint64_sat", [i64, i64], [i32], asymParseDerUint64SatSpec ro, true⟩
  , ⟨"asym_check_der_name", [i64], [i32], asymCheckDerNameSpec ro, true⟩
  , ⟨"asym_check_der_time", [i64, i64], [i32], asymCheckDerTimeSpec ro, true⟩
  , ⟨"asym_time14_le", [i64, i64], [i32], asymTime14LeSpec ro, true⟩
  , ⟨"asym_check_v3_extensions", [i64, i8, i32, i64], [i32], asymCheckV3ExtensionsSpec ro, true⟩
  , ⟨"asym_extract_ed25519_cert_impl", [i64, i64, i64, i64, i32, i64], [i32],
      asymExtractEd25519CertImplSpec ro, true⟩
  , ⟨"asym_extract_tbs_names", [i64, i64, i64, i64], [i32], asymExtractTbsNamesSpec ro, true⟩
  , ⟨"bssl_x509_extract_ed25519_cert", [i64, i64, i64, i64, i64, i64], [i32],
      bsslX509ExtractEd25519CertSpec ro, true⟩
  , ⟨"bssl_x509_verify_ed25519_der", [i64, i64, i64, i64], [i32],
      bsslX509VerifyEd25519DerSpec ro, true⟩
  , ⟨"bssl_x509_verify_ed25519_ca_depth_der", [i64, i64, i64, i64, i64], [i32],
      bsslX509VerifyEd25519CaDepthDerSpec ro, true⟩
  , ⟨"bssl_x509_verify_ed25519_ca_der", [i64, i64, i64, i64], [i32],
      bsslX509VerifyEd25519CaDerSpec ro, true⟩
  , ⟨"bssl_x509_subject_matches_issuer", [i64, i64, i64, i64], [i32],
      bsslX509SubjectMatchesIssuerSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
