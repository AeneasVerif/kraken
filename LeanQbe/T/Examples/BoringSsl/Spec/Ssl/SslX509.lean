/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# BoringSSL `SSL_X509_METHOD` & Peer Cert Verification Specs (`Spec.Ssl.SslX509`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for all `9` C++0 functions in `Src.Ssl.SslX509` (upstream `ssl/ssl_x509.cc` & `handshake.cc`):
1. Big-endian wire readers (`hsReadU16Spec`, `hsReadU24Spec`) with `BytesReadable` support.
2. Pure TLS 1.3 `Certificate` message body parser (`parseCertMsgBody`) and depth-aware X.509 v3
   Ed25519 certificate & chain verification (`extractEd25519CertFull`, `verifyEd25519CertDepth`,
   `verifyPeerCertChainFull`), matching `bssl_x509_verify_ed25519_ca_depth_der(..., target - 1)`.
3. Individual canonical `: Spec` contracts for `bssl_x509_check_ca`, `bssl_x509_cert_clear`,
   `bssl_x509_cert_free`, `bssl_x509_session_clear`, unified `bssl_x509_verify_peer_cert`
   (covering null/short, malformed framing, unsolicited extensions, missing root, chain pass, and
   chain failure with exact `last_alert` and `peer_pubkey` zeroization), `bssl_default_x509_method`,
   and `bssl_ssl_set_trusted_root` (`BytesReadable` RAM/`.rodata`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Wire-Integer Helpers & Alert Constant -/

/-- RFC 8446 / BoringSSL `SSL_AD_UNKNOWN_CA` (`48`). -/
def sslAdUnknownCa : UInt8 := 48

/-- Big-endian 16-bit `BitVec` decoded from two wire bytes. -/
def hsReadU16Bv (b0 b1 : UInt8) : BitVec 16 :=
  (BitVec.setWidth 16 b0.toBitVec <<< 8) ||| BitVec.setWidth 16 b1.toBitVec

/-- Big-endian 24-bit `BitVec 32` decoded from three wire bytes. -/
def hsReadU24Bv (b0 b1 b2 : UInt8) : BitVec 32 :=
  (BitVec.setWidth 32 b0.toBitVec <<< 16) |||
    (BitVec.setWidth 32 b1.toBitVec <<< 8) ||| BitVec.setWidth 32 b2.toBitVec

/-- Big-endian 16-bit `BitVec` at byte offset `off` inside `bs` (0-padded out of bounds). -/
def hsReadU16At (bs : List UInt8) (off : Nat) : BitVec 16 :=
  hsReadU16Bv (bs.getD off 0) (bs.getD (off + 1) 0)

/-- Big-endian 24-bit `BitVec 32` at byte offset `off` inside `bs` (0-padded out of bounds). -/
def hsReadU24At (bs : List UInt8) (off : Nat) : BitVec 32 :=
  hsReadU24Bv (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0)

/-- Big-endian 16-bit `Nat` at byte offset `off` inside `bs`. -/
def hsReadU16Nat (bs : List UInt8) (off : Nat) : Nat :=
  (bs.getD off 0).toNat * 256 + (bs.getD (off + 1) 0).toNat

/-- Big-endian 24-bit `Nat` at byte offset `off` inside `bs`. -/
def hsReadU24Nat (bs : List UInt8) (off : Nat) : Nat :=
  (bs.getD off 0).toNat * 65536 + (bs.getD (off + 1) 0).toNat * 256 + (bs.getD (off + 2) 0).toNat

/-- Read-only byte slice readable from frame `R` or disjoint `.rodata` `ro.mem`. -/
def X509FrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-! ## 2. Pure TLS 1.3 `Certificate` Message Body Parser -/

/-- Iterative scan of TLS 1.3 `CertificateEntry` list matching `bssl_x509_verify_peer_cert`
(`Src.Ssl.SslX509`, L95–L115): rejects malformed framing with `DECODE_ERROR (50)` and well-formed
non-empty certificate extensions with `UNSUPPORTED_EXTENSION (110)`. -/
def parseCertEntriesAux :
    Nat → List UInt8 → Nat → List (List UInt8) → Except UInt8 (List (List UInt8))
  | 0, msg, scan, acc =>
    if scan = msg.length ∧ 1 ≤ acc.length ∧ acc.length ≤ 16 then .ok acc.reverse
    else .error sslAdDecodeError
  | fuel + 1, msg, scan, acc =>
    if scan ≥ msg.length then
      if scan = msg.length ∧ 1 ≤ acc.length ∧ acc.length ≤ 16 then .ok acc.reverse
      else .error sslAdDecodeError
    else if scan + 3 > msg.length then .error sslAdDecodeError
    else
      let clen := hsReadU24Nat msg scan
      let scan1 := scan + 3
      if clen = 0 ∨ scan1 + clen + 2 > msg.length then .error sslAdDecodeError
      else
        let certDer := (msg.drop scan1).take clen
        let scan2 := scan1 + clen
        let elen := hsReadU16Nat msg scan2
        if scan2 + 2 + elen > msg.length then .error sslAdDecodeError
        else if elen != 0 then
          let ep := scan2 + 2
          let eend := ep + elen
          if ep + 4 > eend then .error sslAdDecodeError
          else
            let exl := hsReadU16Nat msg (ep + 2)
            if ep + 4 + exl > eend then .error sslAdDecodeError
            else .error sslAdUnsupportedExtension
        else
          parseCertEntriesAux fuel msg (scan2 + 2) (certDer :: acc)

/-- Parse a TLS 1.3 `Certificate` message body (`len ≥ 10`) into its leaf-first list of
`1..16` DER certificates, or return the exact alert code (`50` or `110`). -/
def parseCertMsgBody (msg : List UInt8) : Except UInt8 (List (List UInt8)) :=
  if msg.length < 10 then .error sslAdDecodeError
  else if msg.getD 0 0 != 0 then .error sslAdDecodeError
  else
    let entriesLen := hsReadU24Nat msg 1
    if 4 + entriesLen ≠ msg.length ∨ entriesLen < 5 then .error sslAdDecodeError
    else parseCertEntriesAux msg.length msg 4 []

/-! ## 3. Full Depth-Aware X.509 v3 Ed25519 Cert & Chain Verification Model -/

/-- Canonical ASN.1 BIT STRING validation (`asym_is_valid_bitstring`). -/
def x509ValidBitstring (bs : List UInt8) : Bool :=
  match bs with
  | [] => false
  | unused :: rest =>
    if unused.toNat > 7 then false
    else if rest.isEmpty then unused == 0
    else
      let last := bs.getD (bs.length - 1) 0
      let mask := UInt8.ofNat ((1 <<< unused.toNat) - 1)
      (last &&& mask) == 0

/-- Canonical ASN.1 DER INTEGER validation (`asym_is_valid_der_integer`). -/
def x509ValidDerInt (bs : List UInt8) (requireNonneg : Bool) : Bool :=
  match bs with
  | [] => false
  | [b0] => !(requireNonneg && (b0 &&& 0x80) != 0)
  | b0 :: b1 :: _ =>
    !(requireNonneg && (b0 &&& 0x80) != 0) &&
    !(b0 == 0x00 && (b1 &&& 0x80) == 0) &&
    !(b0 == 0xff && (b1 &&& 0x80) != 0)

/-- Saturating unsigned 64-bit DER integer parser (`asym_parse_der_uint64_sat`). -/
def x509ParseUint64Sat (bs : List UInt8) : Option Nat :=
  if !x509ValidDerInt bs true then none
  else
    let body := if bs.length > 1 ∧ bs.getD 0 0 = 0x00 then bs.drop 1 else bs
    if body.length > 8 then some (2 ^ 64 - 1)
    else some (body.foldl (fun acc b => acc * 256 + b.toNat) 0)

/-- Validate one RDN `SET` of `AttributeTypeAndValue` `SEQUENCE`s (`asym_check_der_name`). -/
def x509CheckRdnAux : Nat → List UInt8 → Bool
  | 0, bs => bs.isEmpty
  | fuel + 1, bs =>
    if bs.isEmpty then true
    else match derGetTlv bs 0x30 with
    | none => false
    | some (atv, rest) =>
      match derGetTlv atv 0x06 with
      | none => false
      | some (oid, atv1) =>
        if oid.isEmpty = true ∨ atv1.length < 2 then false
        else
          let vtag := atv1.getD 0 0
          if (vtag &&& 0x1f) == 0x1f then false
          else match derGetTlv atv1 vtag with
          | some (_, []) => x509CheckRdnAux fuel rest
          | _ => false

/-- Validate an X.509 `Name` (`SEQUENCE OF RelativeDistinguishedName`). -/
def x509CheckDerNameAux : Nat → List UInt8 → Bool
  | 0, bs => bs.isEmpty
  | fuel + 1, bs =>
    if bs.isEmpty then true
    else match derGetTlv bs 0x31 with
    | none => false
    | some (rdn, rest) =>
      if rdn.isEmpty || !x509CheckRdnAux rdn.length rdn then false
      else x509CheckDerNameAux fuel rest

def x509CheckDerName (bs : List UInt8) : Bool :=
  x509CheckDerNameAux bs.length bs

/-- Validate a 2-digit ASCII decimal field in `t14`. -/
def x509Dec2 (t14 : List UInt8) (off : Nat) : Nat :=
  ((t14.getD off 0).toNat - 0x30) * 10 + ((t14.getD (off + 1) 0).toNat - 0x30)

/-- Check RFC 5280 UTCTime (`0x17`) or GeneralizedTime (`0x18`) and normalize to 14-byte
`YYYYMMDDHHMMSS` ASCII digits (`asym_check_der_time`). -/
def x509ParseDerTime14 (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  let parsed : Option (List UInt8 × List UInt8) :=
    match bs with
    | 0x17 :: _ =>
      match derGetTlv bs 0x17 with
      | some (t, rest) =>
        if t.length != 13 || t.getD 12 0 != 0x5a then none
        else if !(t.take 12).all (fun b => decide (0x30 ≤ b ∧ b ≤ 0x39)) then none
        else
          let pfx : List UInt8 := if t.getD 0 0 ≥ 0x35 then [0x31, 0x39] else [0x32, 0x30]
          some (pfx ++ t.take 12, rest)
      | none => none
    | 0x18 :: _ =>
      match derGetTlv bs 0x18 with
      | some (t, rest) =>
        if t.length != 15 || t.getD 14 0 != 0x5a then none
        else if !(t.take 14).all (fun b => decide (0x30 ≤ b ∧ b ≤ 0x39)) then none
        else some (t.take 14, rest)
      | none => none
    | _ => none
  match parsed with
  | none => none
  | some (t14, rest) =>
    let yHi := x509Dec2 t14 0
    let yLo := x509Dec2 t14 2
    let mon := x509Dec2 t14 4
    let day := x509Dec2 t14 6
    let hour := x509Dec2 t14 8
    let min := x509Dec2 t14 10
    let sec := x509Dec2 t14 12
    if mon < 1 ∨ mon > 12 ∨ day < 1 ∨ hour > 23 ∨ min > 59 ∨ sec > 59 then none
    else
      let maxDay :=
        if mon == 4 || mon == 6 || mon == 9 || mon == 11 then 30
        else if mon == 2 then
          let leap := if yLo != 0 then (yLo % 4 == 0) else (yHi % 4 == 0)
          if leap then 29 else 28
        else 31
      if day ≤ maxDay then some (t14, rest) else none

/-- Lexicographic `a14 ≤ b14` over 14-byte normalized timestamps (`asym_time14_le`). -/
def x509Time14Le : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => if a < b then true else if a > b then false else x509Time14Le as bs
  | _, _ => false

/-- Accumulated X.509 v3 extension state (`asym_check_v3_extensions`). -/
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
def x509CheckV3ExtListFull : Nat → List UInt8 → X509ExtState → Option X509ExtState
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
                      x509CheckV3ExtListFull fuel restExts
                        { st with seenBc := true, bcCa := ca }
                    else if !ca then none
                    else match derGetTlv bc1 0x02 with
                    | some (plBs, []) =>
                      match x509ParseUint64Sat plBs with
                      | some pl =>
                        x509CheckV3ExtListFull fuel restExts
                          { st with
                            seenBc := true, bcCa := true, hasPathlen := true, pathlen := pl }
                      | none => none
                    | _ => none
                | _ => none
              else if oid == [0x55, 0x1d, 0x0f] then
                if st.seenKu then none
                else match derGetTlv val 0x03 with
                | some (kuBits, []) =>
                  if x509ValidBitstring kuBits = false ∨ kuBits.length < 2 then none
                  else x509CheckV3ExtListFull fuel restExts
                    { st with seenKu := true, kuByte1 := kuBits.getD 1 0 }
                | _ => none
              else
                let knownCrit := oid == [0x55, 0x1d, 0x11] || oid == [0x55, 0x1d, 0x25]
                if crit && !knownCrit then none
                else x509CheckV3ExtListFull fuel restExts st
            | _ => none

/-- Full X.509 v3 optional unique-ID and extension policy check matching
`asym_check_v3_extensions(tbs, version, cert_mode, depth_below)`. -/
def x509CheckV3ExtensionsFull (tbs : List UInt8) (version certMode depthBelow : Nat) : Bool :=
  let s1 : Option (List UInt8) :=
    match tbs with
    | 0x81 :: _ =>
      if version < 1 then none
      else match derGetTlv tbs 0x81 with
      | some (uid, rest) => if x509ValidBitstring uid then some rest else none
      | none => none
    | _ => some tbs
  match s1 with
  | none => false
  | some t1 =>
    let s2 : Option (List UInt8) :=
      match t1 with
      | 0x82 :: _ =>
        if version < 1 then none
        else match derGetTlv t1 0x82 with
        | some (uid, rest) => if x509ValidBitstring uid then some rest else none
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
          | some (extsSeq, []) => x509CheckV3ExtListFull extsSeq.length extsSeq {}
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
(`certMode = 0` leaf, `1` CA at `depthBelow`, `2` generic extract). -/
def extractEd25519CertFull (certDer : List UInt8) (certMode depthBelow : Nat) :
    Option ExtractedEd25519Cert :=
  let certLen := certDer.length
  match derGetTlv certDer 0x30 with
  | some (certSeq, []) =>
    if certSeq.length > certLen then none
    else
      let tbsOff := certLen - certSeq.length
      match derGetTlv certSeq 0x30 with
      | none => none
      | some (tbs0, certSeq1) =>
        let tbsEnd := certLen - certSeq1.length
        if tbsEnd ≤ tbsOff then none
        else match derGetTlv certSeq1 0x30 with
        | none => none
        | some (sigAlg, certSeq2) =>
          if !isEd25519AlgSeq sigAlg then none
          else match derGetTlv certSeq2 0x03 with
          | some (sigBits, []) =>
            if sigBits.length ≠ 65 ∨ sigBits.getD 0 1 ≠ 0 ∨ certLen < 64 then none
            else
              let sigOff := certLen - 64
              if sigOff < tbsEnd then none
              else
                let verStep : Option (Nat × List UInt8) :=
                  match tbs0 with
                  | 0xa0 :: _ =>
                    match derGetTlv tbs0 0xa0 with
                    | some (verWrap, tbsRest) =>
                      match derGetTlv verWrap 0x02 with
                      | some ([v], []) => if v.toNat > 2 then none else some (v.toNat, tbsRest)
                      | _ => none
                    | _ => none
                  | _ => some (0, tbs0)
                match verStep with
                | none => none
                | some (ver, tbs1) =>
                  match derGetTlv tbs1 0x02 with
                  | none => none
                  | some (serial, tbs2) =>
                    if !x509ValidDerInt serial false then none
                    else match derGetTlv tbs2 0x30 with
                    | none => none
                    | some (tbsSigAlg, tbs3) =>
                      if !isEd25519AlgSeq tbsSigAlg then none
                      else match derGetTlv tbs3 0x30 with
                      | none => none
                      | some (issuer, tbs4) =>
                        if !x509CheckDerName issuer || (certMode == 1 && issuer.isEmpty) then none
                        else match derGetTlv tbs4 0x30 with
                        | none => none
                        | some (validity, tbs5) =>
                          match x509ParseDerTime14 validity with
                          | none => none
                          | some (nb14, val1) =>
                            match x509ParseDerTime14 val1 with
                            | some (na14, []) =>
                              if !x509Time14Le nb14 na14 then none
                              else match derGetTlv tbs5 0x30 with
                              | none => none
                              | some (subject, tbs6) =>
                                if !x509CheckDerName subject ||
                                   (certMode == 1 && subject.isEmpty) then none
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
                                      else if !x509CheckV3ExtensionsFull tbs7 ver certMode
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

/-- Verify a single DER Ed25519 certificate under `trustedCaPk32` at `(certMode, depthBelow)`
matching `bssl_x509_verify_ed25519_der` (`0, 0`) and `bssl_x509_verify_ed25519_ca_depth_der`
(`1, depthBelow`). -/
def verifyEd25519CertDepth (certDer trustedCaPk32 : List UInt8)
    (certMode depthBelow : Nat) : Option (List UInt8) :=
  match extractEd25519CertFull certDer certMode depthBelow with
  | none => none
  | some ext =>
    let tbsBytes := (certDer.drop ext.tbsOff).take ext.tbsLen
    let sigBytes := (certDer.drop ext.sigOff).take 64
    if ed25519VerifySpec trustedCaPk32 tbsBytes sigBytes then some ext.pub32 else none

/-- Depth-aware reverse chain walk matching `bssl_x509_verify_peer_cert` (`L125-L158`):
verifies `entries[target]` from `target = count - 1` down to `0`, passing `depth_below = target - 1`
to `bssl_x509_verify_ed25519_ca_depth_der` for every intermediate CA (`target > 0`) and classifying
failures into exact alert codes (`50` `DECODE_ERROR`, `48` `UNKNOWN_CA`, `42` `BAD_CERTIFICATE`). -/
def verifyPeerCertChainAux (entries : List (List UInt8)) (count : Nat) :
    Nat → List UInt8 → Except UInt8 (List UInt8)
  | 0, curPk => .ok curPk
  | target + 1, curPk =>
    let certDer := entries.getD target []
    let verified :=
      if target == 0 then verifyEd25519CertDepth certDer curPk 0 0
      else verifyEd25519CertDepth certDer curPk 1 (target - 1)
    match verified with
    | some nextPk => verifyPeerCertChainAux entries count target nextPk
    | none =>
      match extractEd25519CertFull certDer 2 0 with
      | none => .error sslAdDecodeError
      | some _ =>
        if target + 1 == count then .error sslAdUnknownCa
        else .error sslAdBadCertificate

/-- Full depth-aware TLS 1.3 leaf-first Ed25519 certificate chain verification returning either
`.ok leafPub32` or `.error alert`. -/
def verifyPeerCertChainFull (entries : List (List UInt8)) (trustedRootPk32 : List UInt8) :
    Except UInt8 (List UInt8) :=
  if entries.isEmpty = true ∨ entries.length > 16 then .error sslAdDecodeError
  else verifyPeerCertChainAux entries entries.length entries.length trustedRootPk32

/-! ## 4. Canonical `SSL_X509_METHOD` Specifications (`9` C++0 Functions) -/

/-- Specification of `hs_read_u16(p)`: reads 2 bytes from RAM or `.rodata` (`BytesReadable`) and
returns their big-endian `BitVec 16` without modifying memory. -/
def hsReadU16Spec (ro : RoState) : Spec [i64] [i16] :=
  fun (p, ()) m Q _ =>
    ∃ b0 b1 : UInt8, BytesReadable ro m p [b0, b1] ∧ Q (hsReadU16Bv b0 b1, ()) m

/-- Specification of `hs_read_u24(p)`: reads 3 bytes from RAM or `.rodata` (`BytesReadable`) and
returns their big-endian `BitVec 32` without modifying memory. -/
def hsReadU24Spec (ro : RoState) : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ b0 b1 b2 : UInt8, BytesReadable ro m p [b0, b1, b2] ∧ Q (hsReadU24Bv b0 b1 b2, ()) m

/-- Specification of `bssl_x509_check_ca(hs_void)` (`ssl_x509.cc:92-106`):
returns `0#32` for `NULL`, or `(hs->has_trusted_root != 0) ? 1 : 0` without modifying memory. -/
def bsslX509CheckCaSpec : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    if hsPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        Q (if hs.has_trusted_root ≠ 0#8 then 1#32 else 0#32, ()) m

/-- Shared no-op callback specification for `bssl_x509_{cert_clear,cert_free,session_clear}`. -/
def bsslX509NoopSpec : Spec [i64] [] :=
  fun (_, ()) m Q _ => Q () m

/-- Specification of `bssl_x509_cert_clear(cert)` (`ssl_x509.cc:107-114`). -/
def bsslX509CertClearSpec : Spec [i64] [] :=
  bsslX509NoopSpec

/-- Specification of `bssl_x509_cert_free(cert)` (`ssl_x509.cc:115-119`). -/
def bsslX509CertFreeSpec : Spec [i64] [] :=
  bsslX509NoopSpec

/-- Specification of `bssl_x509_session_clear(sess)` (`ssl_x509.cc:193-201`). -/
def bsslX509SessionClearSpec : Spec [i64] [] :=
  bsslX509NoopSpec

/-- Unified specification of `bssl_x509_verify_peer_cert(hs, cert_msg, len)`
(`handshake.cc:266-310`):
- null `hs`, null `cert_msg`, or `len < 10`: returns `0#32` without touching memory;
- `parseCertMsgBody msg = .error alert` (non-zero context, malformed framing, count `∉ 1..16` →
  `50`; well-formed non-empty cert extensions → `110`): sets `cert_verified = 0`, `last_alert =
  alert`, and returns `0#32`;
- `has_trusted_root = 0`: zeroes `peer_pubkey[32]`, sets `cert_verified = 0`, `last_alert = 48`
  (`UNKNOWN_CA`), and returns `0#32`;
- `has_trusted_root ≠ 0`: walks the chain top-down with `depth_below = target - 1`
  (`verifyPeerCertChainFull`), returning `1#32` with `peer_pubkey = leafPk`, `cert_verified = 1`,
  `last_alert = 0` on success, or `0#32` with `peer_pubkey` 32B-zeroized, `cert_verified = 0`, and
  exact `last_alert ∈ {50, 48, 42}` on failure (wiping stack `cur_pk`/`next_pk` on all paths). -/
def bsslX509VerifyPeerCertSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, msgPtr, len, ()) m Q _ =>
    if hsPtr = 0#64 ∨ len.toNat < 10 ∨ msgPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (msg : List UInt8) (R : Mem 64 → Prop),
        msg.length = len.toNat ∧
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        X509FrameBytesReadable ro m R msgPtr msg ∧
        match parseCertMsgBody msg with
        | .error alert =>
          let hs' :=
            (hs.set_cert_verified 0#8).set_last_alert (BitVec.ofNat 32 alert.toNat)
          ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
        | .ok entries =>
          if hs.has_trusted_root = 0#8 then
            let hs' :=
              ((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert 48#32
            ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
          else
            match verifyPeerCertChainFull entries (c0ArrToByteList hs.trusted_root_pubkey) with
            | .error alert =>
              let hs' :=
                ((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
                  (BitVec.ofNat 32 alert.toNat)
              ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
            | .ok leafPk =>
              let leafArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 leafPk
              let hs' :=
                ((hs.set_peer_pubkey leafArr).set_last_alert 0#32).set_cert_verified 1#8
              ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `bssl_default_x509_method()` (`ssl_x509.cc:380-417`): resolves `.data.rel.ro`
symbol `"k_bssl_x509_method__ro_bytes"`. -/
def bsslDefaultX509MethodSpec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_bssl_x509_method__ro_bytes"

/-- Specification of `bssl_ssl_set_trusted_root(hs, root_pk32)` (`ssl_x509.cc:339-350`):
returns `0#32` on null `hs` or null `root_pk32`; otherwise copies 32 bytes from RAM, `.rodata`, or
in-place `&hs->trusted_root_pubkey[0]`, sets `has_trusted_root := 1#8`, and returns `1#32`. -/
def bsslSslSetTrustedRootSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (hsPtr, pkPtr, ()) m Q _ =>
    if hsPtr = 0#64 ∨ pkPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (pkBs : List UInt8) (R : Mem 64 → Prop),
        pkBs.length = 32 ∧
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        ((pkPtr = hsPtr + 2248#64 ∧ pkBs = c0ArrToByteList hs.trusted_root_pubkey) ∨
          X509FrameBytesReadable ro m R pkPtr pkBs) ∧
        let pkArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pkBs
        let hs' := (hs.set_trusted_root_pubkey pkArr).set_has_trusted_root 1#8
        ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
