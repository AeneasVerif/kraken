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
public import LeanQbe.T.Examples.BoringSsl.Ref.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.WebPkiHeader

/-!
# Canonical Specifications for M7-A2 WebPKI X.509 & Wire-Cap Hardening (`Spec.Crypto.X509.WebPki`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) covering all `46` C++0 functions in `Src.Crypto.X509.WebPki`, including:
- `bssl_der_get_tlv` (`0x83` 24-bit canonical DER), `bssl_ecdsa_p256_sig_parse_der`
- `bssl_utc_time14_from_posix` (division-free Gregorian UTC)
- `bssl_x509_name_eq_canon` (RFC 5280 §7.1 streaming canonicalized DN)
- `bssl_x509_dns_match_rfc6125`, `bssl_x509_parse_ipv4`, `bssl_x509_parse_ipv6`
- `bssl_x509_san_matches_host`, `bssl_x509_san_matches_ip`
- `asym_parse_eku_ext`, `asym_check_eku_purpose`, `asym_der_exts_has_dup_oid`,
  `asym_parse_v3_extensions`
- `bssl_x509_parse_cert`, `bssl_x509_verify_cert_sig`, `bssl_x509_trust_anchor_from_der`,
  `bssl_x509_subject_matches_issuer`
- `bssl_tls_check_no_dup_u16_tlv`, `chp_check_legacy_version_tls13`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Helpers & Memory Predicates for WebPKI Contracts -/

/-- Shorthand byte / 16-bit / 32-bit separation-logic cells (`cell (t := i8/i16/i32)`). -/
abbrev cell8 (p : BitVec 64) (v : BitVec 8) : Mem 64 → Prop := cell (t := i8) p v
abbrev cell16 (p : BitVec 64) (v : BitVec 16) : Mem 64 → Prop := cell (t := i16) p v
abbrev cell32 (p : BitVec 64) (v : BitVec 32) : Mem 64 → Prop := cell (t := i32) p v

/-- Read-only byte slice readable from frame `R` (disjoint from mutated outputs) or disjoint
`.rodata` `ro.mem`. -/
def WebPkiFrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Pure null-address reservation predicate guaranteeing non-empty `.stackalloc` allocations
return a non-null pointer (`p ≠ 0#64`) without polluting the spatial heap. -/
def webPkiNullReserved (ro : RoState) (m : Mem 64) : Prop :=
  (0#64 : BitVec 64) ∈ m ∨ (0#64 : BitVec 64) ∈ ro.mem

/-- Encode `KeyType` to the C++0 `BSSL_KEY_TYPE_*` discriminant byte. -/
def keyTypeCode : KeyType → BitVec 8
  | .ed25519 => 1#8
  | .ecdsaP256 => 2#8

/-- Encode `Option KeyType` to `BSSL_KEY_TYPE_*` (`0` for `none`). -/
def keyTypeOptCode : Option KeyType → BitVec 8
  | none => 0#8
  | some kt => keyTypeCode kt

/-- Encode `EkuFlags` into the C++0 `BSSL_EKU_*` 32-bit bitmask. -/
def ekuFlagsToMask (f : EkuFlags) : BitVec 32 :=
  (if f.serverAuth then 0x01#32 else 0#32) |||
  (if f.clientAuth then 0x02#32 else 0#32) |||
  (if f.anyEku then 0x04#32 else 0#32) |||
  (if f.codeSigning then 0x08#32 else 0#32) |||
  (if f.timeStamping then 0x10#32 else 0#32) |||
  (if f.ocspSigning then 0x20#32 else 0#32) |||
  (if f.other then 0x40#32 else 0#32)

/-- Decode C++0 `BSSL_EKU_*` bitmask into `EkuFlags`. -/
def ekuMaskToFlags (mask : BitVec 32) : EkuFlags :=
  { serverAuth := (mask &&& 0x01#32) != 0#32
    clientAuth := (mask &&& 0x02#32) != 0#32
    anyEku := (mask &&& 0x04#32) != 0#32
    codeSigning := (mask &&& 0x08#32) != 0#32
    timeStamping := (mask &&& 0x10#32) != 0#32
    ocspSigning := (mask &&& 0x20#32) != 0#32
    other := (mask &&& 0x40#32) != 0#32 }

/-- Decode C++0 `BSSL_X509_V_FLAG_*` bitmask into `VerifyFlags`. -/
def verifyFlagsOfMask (flags : BitVec 32) : VerifyFlags :=
  { noCheckTime := (flags &&& 0x01#32) != 0#32
    noCheckHostname := (flags &&& 0x02#32) != 0#32
    strictEku := (flags &&& 0x04#32) != 0#32
    clientAuth := (flags &&& 0x08#32) != 0#32 }

/-- Compare two ATV values with tags under RFC 5280 §7.1 (`asym_atv_val_eq_canon`). -/
def atvValMatchesCanon (aBs : List UInt8) (tagA : UInt8) (bBs : List UInt8) (tagB : UInt8) : Bool :=
  if isNormalizableDirTag tagA && isNormalizableDirTag tagB then
    match normalizeDirString aBs tagA, normalizeDirString bBs tagB with
    | some na, some nb => na == nb
    | _, _ => false
  else tagA == tagB && aBs == bBs

/-- Pure model of `asym_parse_atv(rdn, out_oid, out_tag, out_val)`. -/
def parseOneAtv (bs : List UInt8) : Option (NameAtv × List UInt8) :=
  match derGetTlv24 bs 0x30 with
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
        | some (val, []) => some ({ oid, vtag, val }, rest)
        | _ => none

/-- Pure model of `asym_der_exts_has_dup_oid(exts_start, prefix_len, cur_oid)`. -/
def derExtsPrefixHasDupOidAux : Nat → List UInt8 → List UInt8 → Bool
  | 0, [], _ => false
  | 0, _ :: _, _ => true
  | fuel + 1, bs, curOid =>
    if bs.isEmpty then false
    else match derGetTlv24 bs 0x30 with
    | none => true
    | some (pext, rest) =>
      match derGetTlv24 pext 0x06 with
      | none => true
      | some (poid, _) =>
        if poid == curOid then true
        else derExtsPrefixHasDupOidAux fuel rest curOid

def derExtsPrefixHasDupOid (prefixBs curOid : List UInt8) : Bool :=
  derExtsPrefixHasDupOidAux prefixBs.length prefixBs curOid

/-- Pure model of `bssl_x509_subject_matches_issuer` (canonical RFC 5280 §7.1 DN match). -/
def x509SubjectMatchesIssuerCanon (leafDer issDer : List UInt8) : Bool :=
  match parseX509CertWebPki leafDer, parseX509CertWebPki issDer with
  | some lp, some ip =>
    !lp.issuer.isEmpty && !ip.subject.isEmpty && namesMatchCanon lp.issuer ip.subject
  | _, _ => false

/-- Semantic relation binding a stack `BSSL_X509_PARSED` record (pointing into `certPtr`) to a
pure `Ref.WebPki.ParsedX509Cert` view. -/
def ParsedCertMatches (certPtr : BitVec 64) (certDer : List UInt8)
    (rec : BSSL_X509_PARSED) (p : ParsedX509Cert) : Prop :=
  rec.tbs_off.toNat + rec.tbs_len.toNat ≤ certDer.length ∧
  (certDer.drop rec.tbs_off.toNat).take rec.tbs_len.toNat = p.tbsDer ∧
  rec.sig_off.toNat + rec.sig_len.toNat ≤ certDer.length ∧
  (certDer.drop rec.sig_off.toNat).take rec.sig_len.toNat = p.sigRaw ∧
  (p.sigAlg = .ed25519 → p.sigRaw.length = 64) ∧
  rec.sig_alg = keyTypeCode p.sigAlg ∧
  rec.spki_key_type = keyTypeCode p.spkiKeyType ∧
  rec.version = BitVec.ofNat 8 p.version ∧
  rec.not_before.toList.map UInt8.ofBitVec = p.notBefore ∧
  rec.not_after.toList.map UInt8.ofBitVec = p.notAfter ∧
  (rec.pubkey.toList.map UInt8.ofBitVec).take p.pubkey.length = p.pubkey ∧
  rec.seen_bc = (if p.exts.seenBc then 1#8 else 0#8) ∧
  rec.bc_ca = (if p.exts.bcCa then 1#8 else 0#8) ∧
  rec.has_pathlen = (if p.exts.pathlen?.isSome then 1#8 else 0#8) ∧
  (match p.exts.pathlen? with | none => True | some pl => rec.pathlen = BitVec.ofNat 64 pl) ∧
  rec.seen_ku = (if p.exts.kuByte1?.isSome then 1#8 else 0#8) ∧
  (match p.exts.kuByte1? with | none => True | some b1 => rec.ku_byte1 = b1.toBitVec) ∧
  rec.seen_san = (if p.exts.san?.isSome then 1#8 else 0#8) ∧
  rec.san_critical = (if p.exts.sanCritical then 1#8 else 0#8) ∧
  rec.seen_eku = (if p.exts.eku?.isSome then 1#8 else 0#8) ∧
  (match p.exts.eku? with | none => True | some ef => rec.eku_mask = ekuFlagsToMask ef) ∧
  ∃ issOff subjOff,
    issOff + p.issuer.length ≤ certDer.length ∧
    rec.issuer.data = certPtr + BitVec.ofNat 64 issOff ∧
    rec.issuer.len = BitVec.ofNat 64 p.issuer.length ∧
    (certDer.drop issOff).take p.issuer.length = p.issuer ∧
    subjOff + p.subject.length ≤ certDer.length ∧
    rec.subject.data = certPtr + BitVec.ofNat 64 subjOff ∧
    rec.subject.len = BitVec.ofNat 64 p.subject.length ∧
    (certDer.drop subjOff).take p.subject.length = p.subject

/-- Semantic relation binding a `BSSL_X509_TRUST_ANCHOR` record to a pure `TrustAnchor`. -/
def TrustAnchorMatches (rootPtr : BitVec 64) (rootDer : List UInt8)
    (rec : BSSL_X509_TRUST_ANCHOR) (ta : TrustAnchor) : Prop :=
  rec.key_type = keyTypeCode ta.keyType ∧
  rec.has_subject = (if ta.subject?.isSome then 1#8 else 0#8) ∧
  rec.has_pathlen = (if ta.pathlen?.isSome then 1#8 else 0#8) ∧
  (match ta.pathlen? with | none => True | some pl => rec.pathlen = BitVec.ofNat 64 pl) ∧
  (rec.pubkey.toList.map UInt8.ofBitVec).take ta.pubkey.length = ta.pubkey ∧
  match ta.subject? with
  | none => True
  | some subj =>
    ∃ off, off + subj.length ≤ rootDer.length ∧
      rec.subject_der = rootPtr + BitVec.ofNat 64 off ∧
      rec.subject_len = BitVec.ofNat 64 subj.length ∧
      (rootDer.drop off).take subj.length = subj

/-! ## 2. Canonical DER, Mixed Crypto, & UTC Time Specifications (`18` functions) -/

/-- Spec 1: `bssl_der_get_tlv(cbs, expected_tag, out)` extended with canonical `0x83` lengths
(`Ref.WebPki.derGetTlv24`). -/
def bsslDerGetTlv24Spec (ro : RoState) : Spec [i64, i8, i64] [i32] :=
  fun (cbsPtr, expTag, outPtr, ()) m Q _ =>
    if cbsPtr = 0#64 ∨ outPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R0 : Mem 64 → Prop),
        (Eq (cbs.At cbsPtr) ⋆ R0) m ∧
        if cbs.data = 0#64 then Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
            match derGetTlv24 bs (UInt8.ofBitVec expTag) with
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

/-- Spec 2: `asym_is_valid_bitstring(bs)` (`derBitstringValid24`). -/
def asymIsValidBitstringSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (bsPtr, ()) m Q _ =>
    if bsPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At bsPtr) ⋆ R) m ∧
        if cbs.len = 0#64 then Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
            Q (if derBitstringValid24 bs then 1#32 else 0#32, ()) m

/-- Spec 3: `asym_is_valid_der_integer(in, require_nonneg)` (`derIntegerValid24`). -/
def asymIsValidDerIntegerSpec (ro : RoState) : Spec [i64, i32] [i32] :=
  fun (inPtr, reqNonneg, ()) m Q _ =>
    if inPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At inPtr) ⋆ R) m ∧
        if cbs.len = 0#64 then Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
            Q (if derIntegerValid24 bs (decide (reqNonneg ≠ 0#32)) then 1#32 else 0#32, ()) m

/-- Spec 4: `asym_parse_der_uint64_sat(in, out_val)` (`parseDerUint64Sat24`). -/
def asymParseDerUint64SatSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (inPtr, outPtr, ()) m Q _ =>
    if outPtr = 0#64 ∨ inPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R0 : Mem 64 → Prop),
        (Eq (cbs.At inPtr) ⋆ R0) m ∧
        if cbs.len = 0#64 then Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
            match parseDerUint64Sat24 bs with
            | none => Q (0#32, ()) m
            | some v =>
              ∃ (R : Mem 64 → Prop),
                (region outPtr 8 ⋆ R) m ∧
                ∀ m', (cell64 outPtr (BitVec.ofNat 64 v) ⋆ R) m' → Q (1#32, ()) m'

/-- Spec 5: `asym_oid_eq_bytes(oid, want, want_len)`. -/
def asymOidEqBytesSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (oidPtr, wantPtr, wantLen, ()) m Q _ =>
    if oidPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At oidPtr) ⋆ R) m ∧
        if cbs.len ≠ wantLen then Q (0#32, ()) m
        else
          ∃ (oidBs wantBs : List UInt8),
            oidBs.length = wantLen.toNat ∧ wantBs.length = wantLen.toNat ∧
            BytesReadable ro m cbs.data oidBs ∧ BytesReadable ro m wantPtr wantBs ∧
            Q (if oidBs = wantBs then 1#32 else 0#32, ()) m

/-- Spec 6: `wpki_oid_eq3(oid, b0, b1, b2)` (pointer-based `const CBS *oid`). -/
def asymOidEq3PtrSpec (ro : RoState) : Spec [i64, i8, i8, i8] [i32] :=
  fun (oidPtr, b0, b1, b2, ()) m Q _ =>
    if oidPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At oidPtr) ⋆ R) m ∧
        if cbs.len ≠ 3#64 then Q (0#32, ()) m
        else
          ∃ (oidBs : List UInt8),
            oidBs.length = 3 ∧ BytesReadable ro m cbs.data oidBs ∧
            let want : List UInt8 := [UInt8.ofBitVec b0, UInt8.ofBitVec b1, UInt8.ofBitVec b2]
            Q (if oidBs = want then 1#32 else 0#32, ()) m

/-- Spec 7: `asym_parse_sig_alg_seq(alg_in)` (`parseSigAlgSeq`). -/
def asymParseSigAlgSeqSpec (ro : RoState) : Spec [i64] [i8] :=
  fun (algPtr, ()) m Q _ =>
    if algPtr = 0#64 then Q (0#8, ()) m
    else
      webPkiNullReserved ro m ∧ m.inter ro.mem = ∅ ∧
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At algPtr) ⋆ R) m ∧
        if cbs.data = 0#64 then Q (0#8, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
            Q (keyTypeOptCode (parseSigAlgSeq bs), ()) m

/-- Spec 8: `asym_be32_lt(a32, b32)` (strict 32-byte big-endian unsigned `<`). -/
def asymBe32LtSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (aBs bBs : List UInt8),
      aBs.length = 32 ∧ bBs.length = 32 ∧
      BytesReadable ro m aPtr aBs ∧ BytesReadable ro m bPtr bBs ∧
      Q (if fromBytesBE aBs < fromBytesBE bBs then 1#32 else 0#32, ()) m

/-- Spec 9: `asym_check_p256_sec1_point(sec1_65)` (`isValidP256Sec1Point`). -/
def asymCheckP256Sec1PointSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (ptPtr, ()) m Q _ =>
    if ptPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧ m.inter ro.mem = ∅ ∧
      ∃ (bs : List UInt8),
        bs.length = 65 ∧ BytesReadable ro m ptPtr bs ∧
        Q (if isValidP256Sec1Point bs then 1#32 else 0#32, ()) m

/-- Spec 10: `asym_parse_spki_mixed(spki_in, out_key_type, out_pub65)` (`parseSpkiMixed`). -/
def asymParseSpkiMixedSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (spkiPtr, outKtPtr, outPubPtr, ()) m Q _ =>
    if spkiPtr = 0#64 ∨ outKtPtr = 0#64 ∨ outPubPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧ m.inter ro.mem = ∅ ∧
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ region outPubPtr 65 ⋆ R) m ∧
        if cbs.data = 0#64 then Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ cbs.data.toNat + bs.length < 2 ^ 64 ∧
            WebPkiFrameBytesReadable ro m R cbs.data bs ∧
            match parseSpkiMixed bs with
            | none => Q (0#32, ()) m
            | some (kt, pk) =>
              let pk65 := pk ++ List.replicate (65 - pk.length) 0
              ∀ m', (Eq (cbs.At spkiPtr) ⋆ cell8 outKtPtr (keyTypeCode kt) ⋆
                Eq (pk65.At outPubPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Spec 11: `asym_der_p256_scalar_to_be32(in, out32)` (`parseDerP256Scalar32`). -/
def asymDerP256ScalarToBe32Spec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (inPtr, outPtr, ()) m Q _ =>
    if inPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At inPtr) ⋆ region outPtr 32 ⋆ R) m ∧
        if cbs.len = 0#64 then Q (0#32, ()) m
        else
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ WebPkiFrameBytesReadable ro m R cbs.data bs ∧
            match parseDerP256Scalar32 bs with
            | none =>
              ∀ m', (Eq (cbs.At inPtr) ⋆ region outPtr 32 ⋆ R) m' → Q (0#32, ()) m'
            | some s32 =>
              ∀ m', (Eq (cbs.At inPtr) ⋆ Eq (s32.At outPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Spec 12: `bssl_ecdsa_p256_sig_parse_der(sig_der, sig_len, out_rs64)`. -/
def bsslEcdsaP256SigParseDerSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (sigPtr, sigLen, outPtr, ()) m Q _ =>
    if sigPtr = 0#64 ∨ outPtr = 0#64 ∨ sigLen.ult 8#64 ∨ (72#64).ult sigLen then
      Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = sigLen.toNat ∧ sigPtr.toNat + bs.length < 2 ^ 64 ∧ (region outPtr 64 ⋆ R) m ∧
        WebPkiFrameBytesReadable ro m R sigPtr bs ∧
        match parseEcdsaDerSigP256 bs with
        | none => ∀ m', (region outPtr 64 ⋆ R) m' → Q (0#32, ()) m'
        | some rs64 => ∀ m', (Eq (rs64.At outPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Spec 13: `asym_validate_time14(t14)` (`isValidTime14`). -/
def asymValidateTime14Spec (ro : RoState) : Spec [i64] [i32] :=
  fun (tPtr, ()) m Q _ =>
    if tPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (t14 : List UInt8),
        t14.length = 14 ∧ BytesReadable ro m tPtr t14 ∧
        Q (if isValidTime14 t14 then 1#32 else 0#32, ()) m

/-- Spec 14: `asym_check_der_time(v, out14)` (`parseDerTime14WebPki`). -/
def asymCheckDerTimeSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (vPtr, out14Ptr, ()) m Q _ =>
    if vPtr = 0#64 ∨ out14Ptr = 0#64 then Q (0#32, ()) m
    else
      ∃ (v : CBS) (R0 : Mem 64 → Prop),
        (Eq (v.At vPtr) ⋆ R0) m ∧
        if v.len = 0#64 then Q (0#32, ()) m
        else
          webPkiNullReserved ro m ∧ v.data ≠ 0#64 ∧
          ∃ (bs : List UInt8) (R : Mem 64 → Prop),
            bs.length = v.len.toNat ∧
            (Eq (v.At vPtr) ⋆ region out14Ptr 14 ⋆ R) m ∧
            WebPkiFrameBytesReadable ro m R v.data bs ∧
            match parseDerTime14WebPki bs with
            | none =>
              ∀ m', (region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) m' → Q (0#32, ()) m'
            | some (t14, rem) =>
              let consumed := bs.length - rem.length
              let v' : CBS :=
                { data := v.data + BitVec.ofNat 64 consumed
                  len := BitVec.ofNat 64 rem.length }
              ∀ m', (Eq (v'.At vPtr) ⋆ Eq (t14.At out14Ptr) ⋆ R) m' → Q (1#32, ()) m'

/-- Spec 15: `asym_time14_le(a14, b14)` (`time14Le`). -/
def asymTime14LeSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (aBs bBs : List UInt8),
      aBs.length = 14 ∧ bBs.length = 14 ∧
      BytesReadable ro m aPtr aBs ∧ BytesReadable ro m bPtr bBs ∧
      Q (if time14Le aBs bBs then 1#32 else 0#32, ()) m

/-- Spec 16: `asym_udivrem_bits(x, d, bits, out_rem)` (division-free binary shift-subtract). -/
def asymUdivremBitsSpec : Spec [i64, i64, i32, i64] [i64] :=
  fun (x, d, bits, outRemPtr, ()) m Q _ =>
    0 < d.toNat ∧ bits.toNat ≤ 63 ∧ d.toNat * 2 ^ bits.toNat < 2 ^ 64 ∧
    x.toNat < d.toNat * 2 ^ bits.toNat ∧
    ∃ (R : Mem 64 → Prop),
      (region outRemPtr 8 ⋆ R) m ∧
      let qr := udivremBits x.toNat d.toNat bits.toNat
      ∀ m', (cell64 outRemPtr (BitVec.ofNat 64 qr.2) ⋆ R) m' →
        Q (BitVec.ofNat 64 qr.1, ()) m'

/-- Spec 17: `asym_put_2digits(dst2, v)` (`enc2Ascii` for `v < 100`). -/
def asymPut2DigitsSpec : Spec [i64, i64] [] :=
  fun (dstPtr, v, ()) m Q _ =>
    v.toNat < 100 ∧
    ∃ (R : Mem 64 → Prop),
      (region dstPtr 2 ⋆ R) m ∧
      ∀ m', (Eq ((enc2Ascii v.toNat).At dstPtr) ⋆ R) m' → Q () m'

/-- Spec 18: `bssl_utc_time14_from_posix(epoch_sec, out14)` (`utcTime14FromPosix`, DOIT-safe). -/
def bsslUtcTime14FromPosixSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (epochBv, outPtr, ()) m Q _ =>
    if outPtr = 0#64 then Q (0#32, ()) m
    else
      match utcTime14FromPosix epochBv.toInt with
      | none => Q (0#32, ()) m
      | some t14 =>
        webPkiNullReserved ro m ∧
        ∃ (R : Mem 64 → Prop),
          (region outPtr 14 ⋆ R) m ∧
          (∃ pMdays, ro.addr "k_mar_mdays" = some pMdays ∧
            BytesReadable ro m pMdays (marchMonthTable.map UInt8.ofNat)) ∧
          ∀ m', (Eq (t14.At outPtr) ⋆ R) m' → Q (1#32, ()) m'

/-! ## 3. RFC 5280 §7.1 DN, RFC 6125 DNS, IPv4/IPv6, SAN & EKU Specs (`22` functions) -/

/-- Spec 19: `asym_check_der_name(name_in)`. -/
def asymCheckDerNameSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (namePtr, ()) m Q _ =>
    if namePtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (R : Mem 64 → Prop),
        (Eq (cbs.At namePtr) ⋆ R) m ∧
        if cbs.len = 0#64 then Q (1#32, ()) m
        else if cbs.data = 0#64 then Q (0#32, ()) m
        else
          webPkiNullReserved ro m ∧
          ∃ (bs : List UInt8),
            bs.length = cbs.len.toNat ∧ cbs.data.toNat + bs.length < 2 ^ 64 ∧
            BytesReadable ro m cbs.data bs ∧
            Q (if (parseDerNameRdns bs).isSome then 1#32 else 0#32, ()) m

/-- Spec 20: `asym_is_norm_dir_tag(tag)` (`isNormalizableDirTag`). -/
def asymIsNormDirTagSpec : Spec [i8] [i32] :=
  fun (tag, ()) m Q _ =>
    Q (if isNormalizableDirTag (UInt8.ofBitVec tag) then 1#32 else 0#32, ()) m

/-- Spec 21: `asym_check_dir_charset(s, tag)` (`checkDirCharset`). -/
def asymCheckDirCharsetSpec (ro : RoState) : Spec [i64, i8] [i32] :=
  fun (sPtr, tag, ()) m Q _ =>
    ∃ (cbs : CBS) (R : Mem 64 → Prop),
      (Eq (cbs.At sPtr) ⋆ R) m ∧
      ∃ (bs : List UInt8),
        bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
        Q (if checkDirCharset bs (UInt8.ofBitVec tag) then 1#32 else 0#32, ()) m

/-- Spec 22: `asym_next_canon_byte(s, pos, started, out_b)` (`nextCanonByte`). -/
def asymNextCanonByteSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (sPtr, posPtr, startedPtr, outBPtr, ()) m Q _ =>
    ∃ (cbs : CBS) (pos : BitVec 64) (started : BitVec 8) (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧ pos.toNat ≤ bs.length ∧
      (Eq (cbs.At sPtr) ⋆ cell64 posPtr pos ⋆ cell8 startedPtr started ⋆
        region outBPtr 1 ⋆ R) m ∧
      WebPkiFrameBytesReadable ro m R cbs.data bs ∧
      let step := nextCanonByte bs pos.toNat (started != 0#8)
      let pos' := BitVec.ofNat 64 step.2.1
      let started' : BitVec 8 := if started = 0#8 then 1#8 else started
      match step.1 with
      | none =>
        ∀ m', (Eq (cbs.At sPtr) ⋆ cell64 posPtr pos' ⋆ cell8 startedPtr started' ⋆
          region outBPtr 1 ⋆ R) m' → Q (0#32, ()) m'
      | some b =>
        ∀ m', (Eq (cbs.At sPtr) ⋆ cell64 posPtr pos' ⋆ cell8 startedPtr started' ⋆
          cell8 outBPtr b.toBitVec ⋆ R) m' → Q (1#32, ()) m'

/-- Spec 23: `asym_atv_val_eq_canon(a, tag_a, b, tag_b)` (`atvValMatchesCanon`). -/
def asymAtvValEqCanonSpec (ro : RoState) : Spec [i64, i8, i64, i8] [i32] :=
  fun (aPtr, tagA, bPtr, tagB, ()) m Q _ =>
    webPkiNullReserved ro m ∧
    ∃ (ca cb : CBS) (Ra Rb : Mem 64 → Prop) (aBs bBs : List UInt8),
      (Eq (ca.At aPtr) ⋆ Ra) m ∧ (Eq (cb.At bPtr) ⋆ Rb) m ∧
      aBs.length = ca.len.toNat ∧ bBs.length = cb.len.toNat ∧
      WebPkiFrameBytesReadable ro m Ra ca.data aBs ∧
      WebPkiFrameBytesReadable ro m Rb cb.data bBs ∧
      Q (if atvValMatchesCanon aBs (UInt8.ofBitVec tagA) bBs (UInt8.ofBitVec tagB)
         then 1#32 else 0#32, ()) m

/-- Spec 24: `asym_parse_atv(rdn, out_oid, out_tag, out_val)` (`parseOneAtv`). -/
def asymParseAtvSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rdnPtr, outOidPtr, outTagPtr, outValPtr, ()) m Q _ =>
    webPkiNullReserved ro m ∧
    rdnPtr ≠ 0#64 ∧ outOidPtr ≠ 0#64 ∧ outValPtr ≠ 0#64 ∧
    ∃ (rdn : CBS) (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = rdn.len.toNat ∧ rdn.data ≠ 0#64 ∧ rdn.data.toNat + bs.length < 2 ^ 64 ∧
      (Eq (rdn.At rdnPtr) ⋆ region outOidPtr 16 ⋆ region outTagPtr 1 ⋆
        region outValPtr 16 ⋆ R) m ∧
      WebPkiFrameBytesReadable ro m R rdn.data bs ∧
      match parseOneAtv bs with
      | none =>
        ∀ m', (region rdnPtr 16 ⋆ region outOidPtr 16 ⋆ region outTagPtr 1 ⋆
          region outValPtr 16 ⋆ R) m' → Q (0#32, ()) m'
      | some (atv, rem) =>
        let consumed := bs.length - rem.length
        let rdn' : CBS :=
          { data := rdn.data + BitVec.ofNat 64 consumed
            len := BitVec.ofNat 64 rem.length }
        ∀ m', (∃ (oidCbs valCbs : CBS),
          oidCbs.len = BitVec.ofNat 64 atv.oid.length ∧
          valCbs.len = BitVec.ofNat 64 atv.val.length ∧
          WebPkiFrameBytesReadable ro m' R oidCbs.data atv.oid ∧
          WebPkiFrameBytesReadable ro m' R valCbs.data atv.val ∧
          (Eq (rdn'.At rdnPtr) ⋆ Eq (oidCbs.At outOidPtr) ⋆ cell8 outTagPtr atv.vtag.toBitVec ⋆
            Eq (valCbs.At outValPtr) ⋆ R) m') → Q (1#32, ()) m'

/-- Spec 25: `asym_rdn_eq_canon(rdn_a_in, rdn_b_in)` (`rdnListBijects`). -/
def asymRdnEqCanonSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    webPkiNullReserved ro m ∧
    ∃ (ca cb : CBS) (Ra Rb : Mem 64 → Prop) (aBs bBs : List UInt8),
      (Eq (ca.At aPtr) ⋆ Ra) m ∧ (Eq (cb.At bPtr) ⋆ Rb) m ∧
      aBs.length = ca.len.toNat ∧ bBs.length = cb.len.toNat ∧
      (aBs ≠ [] → ca.data ≠ 0#64) ∧ ca.data.toNat + aBs.length < 2 ^ 64 ∧
      (bBs ≠ [] → cb.data ≠ 0#64) ∧ cb.data.toNat + bBs.length < 2 ^ 64 ∧
      BytesReadable ro m ca.data aBs ∧ BytesReadable ro m cb.data bBs ∧
      let ok := match parseRdnAtvsAux aBs.length aBs, parseRdnAtvsAux bBs.length bBs with
        | some ra, some rb =>
          !ra.isEmpty && ra.length == rb.length && decide (ra.length ≤ 64) && rdnListBijects ra rb
        | _, _ => false
      Q (if ok then 1#32 else 0#32, ()) m

/-- Spec 26: `bssl_x509_name_eq_canon(a_seq, b_seq)` (`Ref.WebPki.namesMatchCanon`). -/
def bsslX509NameEqCanonSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    if aPtr = 0#64 ∨ bPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧
      ∃ (ca cb : CBS) (Ra Rb : Mem 64 → Prop) (aBs bBs : List UInt8),
        (Eq (ca.At aPtr) ⋆ Ra) m ∧ (Eq (cb.At bPtr) ⋆ Rb) m ∧
        aBs.length = ca.len.toNat ∧ bBs.length = cb.len.toNat ∧
        (aBs ≠ [] → ca.data ≠ 0#64) ∧ ca.data.toNat + aBs.length < 2 ^ 64 ∧
        (bBs ≠ [] → cb.data ≠ 0#64) ∧ cb.data.toNat + bBs.length < 2 ^ 64 ∧
        BytesReadable ro m ca.data aBs ∧ BytesReadable ro m cb.data bBs ∧
        Q (if namesMatchCanon aBs bBs then 1#32 else 0#32, ()) m

/-- Spec 27: `asym_ascii_lower(c)` (`asciiLower`). -/
def asymAsciiLowerSpec : Spec [i8] [i8] :=
  fun (c, ()) m Q _ => Q ((asciiLower (UInt8.ofBitVec c)).toBitVec, ()) m

/-- Spec 28: `asym_is_alnum(c)` (`isAsciiAlnum`). -/
def asymIsAlnumSpec : Spec [i8] [i32] :=
  fun (c, ()) m Q _ => Q (if isAsciiAlnum (UInt8.ofBitVec c) then 1#32 else 0#32, ()) m

/-- Spec 29: `asym_ascii_eq_nocase(a, b, n)` (`asciiEqNoCase`). -/
def asymAsciiEqNocaseSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (aPtr, bPtr, n, ()) m Q _ =>
    ∃ (aBs bBs : List UInt8),
      aBs.length = n.toNat ∧ bBs.length = n.toNat ∧
      BytesReadable ro m aPtr aBs ∧ BytesReadable ro m bPtr bBs ∧
      Q (if asciiEqNoCase aBs bBs then 1#32 else 0#32, ()) m

/-- Spec 30: `bssl_x509_dns_match_rfc6125(pat, pat_len, host, host_len)` (`matchDnsRfc6125`). -/
def bsslX509DnsMatchRfc6125Spec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (patPtr, patLen, hostPtr, hostLen, ()) m Q _ =>
    if patPtr = 0#64 ∨ hostPtr = 0#64 ∨ patLen = 0#64 ∨ hostLen = 0#64 ∨
       (255#64).ult patLen ∨ (255#64).ult hostLen then
      Q (0#32, ()) m
    else
      ∃ (pat host : List UInt8),
        pat.length = patLen.toNat ∧ host.length = hostLen.toNat ∧
        BytesReadable ro m patPtr pat ∧ BytesReadable ro m hostPtr host ∧
        Q (if matchDnsRfc6125 pat host then 1#32 else 0#32, ()) m

/-- Spec 31: `bssl_x509_parse_ipv4(s, len, out4)` (`parseIpv4Asc`). -/
def bsslX509ParseIpv4Spec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (sPtr, len, out4Ptr, ()) m Q _ =>
    if sPtr = 0#64 ∨ out4Ptr = 0#64 ∨ len.ult 7#64 ∨ (15#64).ult len then
      Q (0#32, ()) m
    else
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = len.toNat ∧ (region out4Ptr 4 ⋆ R) m ∧
        WebPkiFrameBytesReadable ro m R sPtr bs ∧
        match parseIpv4Asc bs with
        | none => ∀ m', (region out4Ptr 4 ⋆ R) m' → Q (0#32, ()) m'
        | some v4 => ∀ m', (Eq (v4.At out4Ptr) ⋆ R) m' → Q (1#32, ()) m'

/-- Spec 32: `asym_parse_hex_u16(s, len, out)` (`parseHexU16`). -/
def asymParseHexU16Spec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (sPtr, len, outPtr, ()) m Q _ =>
    if len = 0#64 ∨ (4#64).ult len then Q (0#32, ()) m
    else
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = len.toNat ∧ (region outPtr 2 ⋆ R) m ∧
        WebPkiFrameBytesReadable ro m R sPtr bs ∧
        match parseHexU16 bs with
        | none => Q (0#32, ()) m
        | some be2 =>
          let v := BitVec.ofNat 16 ((decodeU16BE be2).getD 0)
          ∀ m', (cell16 outPtr v ⋆ R) m' → Q (1#32, ()) m'

/-- Spec 33: `bssl_x509_parse_ipv6(s, len, out16)` (`parseIpv6Asc`). -/
def bsslX509ParseIpv6Spec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (sPtr, len, out16Ptr, ()) m Q _ =>
    if sPtr = 0#64 ∨ out16Ptr = 0#64 ∨ len.ult 2#64 ∨ (45#64).ult len then
      Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = len.toNat ∧ sPtr.toNat + bs.length < 2 ^ 64 ∧ (region out16Ptr 16 ⋆ R) m ∧
        WebPkiFrameBytesReadable ro m R sPtr bs ∧
        match parseIpv6Asc bs with
        | none => ∀ m', (region out16Ptr 16 ⋆ R) m' → Q (0#32, ()) m'
        | some v16 => ∀ m', (Eq (v16.At out16Ptr) ⋆ R) m' → Q (1#32, ()) m'

/-- Spec 34: `asym_validate_san_ext(val_in, out_san_seq)` (`parseSanExt`). -/
def asymValidateSanExtSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (valPtr, outSanPtr, ()) m Q _ =>
    if valPtr = 0#64 ∨ outSanPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧
      ∃ (valCbs : CBS) (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = valCbs.len.toNat ∧
        (bs ≠ [] → valCbs.data ≠ 0#64) ∧ valCbs.data.toNat + bs.length < 2 ^ 64 ∧
        (Eq (valCbs.At valPtr) ⋆ region outSanPtr 16 ⋆ R) m ∧
        WebPkiFrameBytesReadable ro m R valCbs.data bs ∧
        match parseSanExt bs with
        | none => ∀ m', (Eq (valCbs.At valPtr) ⋆ region outSanPtr 16 ⋆ R) m' → Q (0#32, ()) m'
        | some _ =>
          match derGetTlv24 bs 0x30 with
          | some (seq, []) =>
            let hdr := bs.length - seq.length
            let out' : CBS :=
              { data := valCbs.data + BitVec.ofNat 64 hdr
                len := BitVec.ofNat 64 seq.length }
            ∀ m', (Eq (valCbs.At valPtr) ⋆ Eq (out'.At outSanPtr) ⋆ R) m' → Q (1#32, ()) m'
          | _ => False

/-- Spec 35: `bssl_x509_san_matches_host(san_seq_in, host, host_len)` (`sanMatchesHost`). -/
def bsslX509SanMatchesHostSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (sanPtr, hostPtr, hostLen, ()) m Q _ =>
    if sanPtr = 0#64 ∨ hostPtr = 0#64 ∨ hostLen = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧
      ∃ (sanCbs : CBS) (R : Mem 64 → Prop) (sanBs hostBs : List UInt8) (sans : List GeneralName),
        (Eq (sanCbs.At sanPtr) ⋆ R) m ∧
        sanBs.length = sanCbs.len.toNat ∧ hostBs.length = hostLen.toNat ∧
        (sanBs ≠ [] → sanCbs.data ≠ 0#64) ∧ sanCbs.data.toNat + sanBs.length < 2 ^ 64 ∧
        hostPtr.toNat + hostBs.length < 2 ^ 64 ∧
        BytesReadable ro m sanCbs.data sanBs ∧ BytesReadable ro m hostPtr hostBs ∧
        parseGeneralNamesAux sanBs.length sanBs = some sans ∧
        Q (if sanMatchesHost sans hostBs then 1#32 else 0#32, ()) m

/-- Spec 36: `bssl_x509_san_matches_ip(san_seq_in, ip, ip_len)` (`sanMatchesIp`). -/
def bsslX509SanMatchesIpSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (sanPtr, ipPtr, ipLen, ()) m Q _ =>
    if sanPtr = 0#64 ∨ ipPtr = 0#64 ∨ (ipLen ≠ 4#64 ∧ ipLen ≠ 16#64) then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧
      ∃ (sanCbs : CBS) (R : Mem 64 → Prop) (sanBs ipBs : List UInt8) (sans : List GeneralName),
        (Eq (sanCbs.At sanPtr) ⋆ R) m ∧
        sanBs.length = sanCbs.len.toNat ∧ ipBs.length = ipLen.toNat ∧
        (sanBs ≠ [] → sanCbs.data ≠ 0#64) ∧ sanCbs.data.toNat + sanBs.length < 2 ^ 64 ∧
        BytesReadable ro m sanCbs.data sanBs ∧ BytesReadable ro m ipPtr ipBs ∧
        parseGeneralNamesAux sanBs.length sanBs = some sans ∧
        Q (if sanMatchesIp sans ipBs then 1#32 else 0#32, ()) m

/-- Spec 37: `asym_parse_eku_ext(val_in, out_mask)` (`parseEkuExt`). -/
def asymParseEkuExtSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (valPtr, outMaskPtr, ()) m Q _ =>
    if valPtr = 0#64 ∨ outMaskPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧ m.inter ro.mem = ∅ ∧
      ∃ (valCbs : CBS) (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = valCbs.len.toNat ∧
        (bs ≠ [] → valCbs.data ≠ 0#64) ∧ valCbs.data.toNat + bs.length < 2 ^ 64 ∧
        (Eq (valCbs.At valPtr) ⋆ region outMaskPtr 4 ⋆ R) m ∧
        WebPkiFrameBytesReadable ro m R valCbs.data bs ∧
        match parseEkuExt bs with
        | none => Q (0#32, ()) m
        | some ef =>
          ∀ m', (Eq (valCbs.At valPtr) ⋆ cell32 outMaskPtr (ekuFlagsToMask ef) ⋆ R) m' →
            Q (1#32, ()) m'

/-- Spec 38: `asym_check_eku_purpose(seen_eku, eku_mask, is_leaf, flags)` (`checkEkuPurpose`). -/
def asymCheckEkuPurposeSpec : Spec [i8, i32, i32, i32] [i32] :=
  fun (seenEku, ekuMask, isLeaf, flags, ()) m Q _ =>
    let eku? : Option EkuFlags := if seenEku = 0#8 then none else some (ekuMaskToFlags ekuMask)
    let ok := checkEkuPurpose eku? (isLeaf != 0#32) (verifyFlagsOfMask flags)
    Q (if ok then 1#32 else 0#32, ()) m

/-- Spec 39: `asym_der_exts_has_dup_oid(exts_start, prefix_len, cur_oid)`. -/
def asymDerExtsHasDupOidSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (startPtr, prefixLen, curOidPtr, ()) m Q _ =>
    webPkiNullReserved ro m ∧
    ∃ (curCbs : CBS) (R : Mem 64 → Prop) (pfxBs curOidBs : List UInt8),
      (Eq (curCbs.At curOidPtr) ⋆ R) m ∧
      pfxBs.length = prefixLen.toNat ∧ curOidBs.length = curCbs.len.toNat ∧
      (pfxBs ≠ [] → startPtr ≠ 0#64) ∧ startPtr.toNat + pfxBs.length < 2 ^ 64 ∧
      BytesReadable ro m startPtr pfxBs ∧ BytesReadable ro m curCbs.data curOidBs ∧
      Q (if derExtsPrefixHasDupOid pfxBs curOidBs then 1#32 else 0#32, ()) m

/-- Spec 40: `asym_parse_v3_extensions(tbs_tail, out)` (`parseV3TailWebPki`, M7A-X509-1). -/
def asymParseV3ExtensionsSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (tbsPtr, outPtr, ()) m Q _ =>
    if tbsPtr = 0#64 ∨ outPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧ m.inter ro.mem = ∅ ∧
      (∀ off, off < 200 → outPtr + BitVec.ofNat 64 off ≠ 0#64) ∧
      ∃ (tbsCbs : CBS) (out0 : BSSL_X509_PARSED) (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = tbsCbs.len.toNat ∧
        (bs ≠ [] → tbsCbs.data ≠ 0#64) ∧ tbsCbs.data.toNat + bs.length < 2 ^ 64 ∧
        out0.seen_bc = 0#8 ∧ out0.bc_ca = 0#8 ∧ out0.has_pathlen = 0#8 ∧
        out0.seen_ku = 0#8 ∧ out0.seen_san = 0#8 ∧ out0.san_critical = 0#8 ∧
        out0.seen_eku = 0#8 ∧
        (Eq (tbsCbs.At tbsPtr) ⋆ Eq (out0.At outPtr) ⋆ R) m ∧
        WebPkiFrameBytesReadable ro m R tbsCbs.data bs ∧
        match parseV3TailWebPki bs out0.version.toNat with
        | none =>
          ∀ m', (Eq (tbsCbs.At tbsPtr) ⋆ region outPtr 200 ⋆ R) m' → Q (0#32, ()) m'
        | some exts =>
          ∀ m', (∃ out' : BSSL_X509_PARSED,
            out'.tbs_off = out0.tbs_off ∧ out'.tbs_len = out0.tbs_len ∧
            out'.sig_off = out0.sig_off ∧ out'.sig_len = out0.sig_len ∧
            out'.issuer = out0.issuer ∧ out'.subject = out0.subject ∧
            out'.version = out0.version ∧ out'.sig_alg = out0.sig_alg ∧
            out'.spki_key_type = out0.spki_key_type ∧
            out'.not_before = out0.not_before ∧ out'.not_after = out0.not_after ∧
            out'.pubkey = out0.pubkey ∧
            out'.seen_bc = (if exts.seenBc then 1#8 else 0#8) ∧
            out'.bc_ca = (if exts.bcCa then 1#8 else 0#8) ∧
            out'.has_pathlen = (if exts.pathlen?.isSome then 1#8 else 0#8) ∧
            (match exts.pathlen? with
             | none => True | some pl => out'.pathlen = BitVec.ofNat 64 pl) ∧
            out'.seen_ku = (if exts.kuByte1?.isSome then 1#8 else 0#8) ∧
            (match exts.kuByte1? with | none => True | some b1 => out'.ku_byte1 = b1.toBitVec) ∧
            out'.seen_san = (if exts.san?.isSome then 1#8 else 0#8) ∧
            out'.san_critical = (if exts.sanCritical then 1#8 else 0#8) ∧
            out'.seen_eku = (if exts.eku?.isSome then 1#8 else 0#8) ∧
            (match exts.eku? with | none => True | some ef => out'.eku_mask = ekuFlagsToMask ef) ∧
            (Eq (tbsCbs.At tbsPtr) ⋆ Eq (out'.At outPtr) ⋆ R) m') → Q (1#32, ()) m'

/-! ## 4. Unified X.509 Parser, Mixed Sig Verifier, Trust Anchor, & TLS Wire Caps (`6` functions) -/

/-- Spec 41: `bssl_x509_parse_cert(cert_der, cert_len, out)` (`parseX509CertWebPki`). -/
def bsslX509ParseCertSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (certPtr, certLen, outPtr, ()) m Q _ =>
    if certPtr = 0#64 ∨ outPtr = 0#64 ∨ certLen.ult 16#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧ m.inter ro.mem = ∅ ∧
      (∀ off, off < 200 → outPtr + BitVec.ofNat 64 off ≠ 0#64) ∧
      ∃ (certDer : List UInt8) (R : Mem 64 → Prop),
        certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
        (region outPtr 200 ⋆ R) m ∧ WebPkiFrameBytesReadable ro m R certPtr certDer ∧
        match parseX509CertWebPki certDer with
        | none => ∀ m', (region outPtr 200 ⋆ R) m' → Q (0#32, ()) m'
        | some p =>
          ∀ m', (∃ out' : BSSL_X509_PARSED,
            ParsedCertMatches certPtr certDer out' p ∧ (Eq (out'.At outPtr) ⋆ R) m') →
            Q (1#32, ()) m'

/-- Spec 42: `bssl_x509_verify_cert_sig(cert_der, cert, issuer_key_type, issuer_pub65)`
(`verifyCertSigWebPki` parameterized by pure `SigOracle`). -/
def bsslX509VerifyCertSigSpec (ro : RoState) (oracle : SigOracle) :
    Spec [i64, i64, i8, i64] [i32] :=
  fun (certPtr, parsedPtr, issKt, issPubPtr, ()) m Q _ =>
    if certPtr = 0#64 ∨ parsedPtr = 0#64 ∨ issPubPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧
      ∃ (rec : BSSL_X509_PARSED) (p : ParsedX509Cert) (certDer issPub : List UInt8)
        (R : Mem 64 → Prop),
        ParsedCertMatches certPtr certDer rec p ∧
        certPtr.toNat + certDer.length < 2 ^ 64 ∧
        p.tbsDer.length * 8 < 2 ^ 64 ∧
        (issKt = 1#8 → issPub.length = 32) ∧
        (issKt = 2#8 → issPub.length = 65) ∧
        (Eq (rec.At parsedPtr) ⋆ R) m ∧
        (∃ Rc, (Eq (certDer.At certPtr) ⋆ Rc) m) ∧
        (∃ Rp, (Eq (issPub.At issPubPtr) ⋆ Rp) m) ∧
        let ok :=
          if issKt = 1#8 then issPub.length = 32 ∧ verifyCertSigWebPki oracle p .ed25519 issPub
          else if issKt = 2#8 then
            issPub.length = 65 ∧ verifyCertSigWebPki oracle p .ecdsaP256 issPub
          else False
        ∀ (res : BitVec 32), (res = 1#32 ↔ ok) → (res = 0#32 ∨ res = 1#32) → Q (res, ()) m

/-- Spec 43: `bssl_x509_trust_anchor_from_der(root_der, root_len, out)` (`trustAnchorFromDer`). -/
def bsslX509TrustAnchorFromDerSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (rootPtr, rootLen, outPtr, ()) m Q _ =>
    if rootPtr = 0#64 ∨ outPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧ m.inter ro.mem = ∅ ∧
      ∃ (rootDer : List UInt8) (R : Mem 64 → Prop),
        rootDer.length = rootLen.toNat ∧ rootPtr.toNat + rootDer.length < 2 ^ 64 ∧
        (region outPtr 104 ⋆ R) m ∧ WebPkiFrameBytesReadable ro m R rootPtr rootDer ∧
        match trustAnchorFromDer rootDer with
        | none => Q (0#32, ()) m
        | some ta =>
          ∀ m', (∃ out' : BSSL_X509_TRUST_ANCHOR,
            TrustAnchorMatches rootPtr rootDer out' ta ∧ (Eq (out'.At outPtr) ⋆ R) m') →
            Q (1#32, ()) m'

/-- Spec 44: `bssl_x509_subject_matches_issuer(leaf_der, leaf_len, issuer_der, issuer_len)`
(upgraded to RFC 5280 §7.1 canonical DN match). -/
def bsslX509SubjectMatchesIssuerCanonSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (leafPtr, leafLen, issPtr, issLen, ()) m Q _ =>
    if leafPtr = 0#64 then Q (0#32, ()) m
    else
      webPkiNullReserved ro m ∧ m.inter ro.mem = ∅ ∧
      ∃ (leafDer : List UInt8),
        leafDer.length = leafLen.toNat ∧ leafPtr.toNat + leafDer.length < 2 ^ 64 ∧
        BytesReadable ro m leafPtr leafDer ∧
        match parseX509CertWebPki leafDer with
        | none => Q (0#32, ()) m
        | some _ =>
          if issPtr = 0#64 then Q (0#32, ()) m
          else
            ∃ (issDer : List UInt8),
              issDer.length = issLen.toNat ∧ issPtr.toNat + issDer.length < 2 ^ 64 ∧
              BytesReadable ro m issPtr issDer ∧
              Q (if x509SubjectMatchesIssuerCanon leafDer issDer then 1#32 else 0#32, ()) m

/-- Spec 45: `bssl_tls_check_no_dup_u16_tlv(buf, len)` (`checkNoDupU16Tlv`, M7B-CAP-2). -/
def bsslTlsCheckNoDupU16TlvSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (bufPtr, len, ()) m Q _ =>
    if len = 0#64 then Q (1#32, ()) m
    else if bufPtr = 0#64 then Q (BitVec.ofInt 32 (-(sslAdDecodeError.toNat : Int)), ()) m
    else
      ∃ (bs : List UInt8),
        bs.length = len.toNat ∧ BytesReadable ro m bufPtr bs ∧
        let rc : BitVec 32 :=
          match checkNoDupU16Tlv bs with
          | .ok () => 1#32
          | .error ad => BitVec.ofInt 32 (-(ad.toNat : Int))
        Q (rc, ()) m

/-- Spec 46: `chp_check_legacy_version_tls13(legacy_ver)` (`checkClientHelloLegacyVersion`). -/
def chpCheckLegacyVersionTls13Spec : Spec [i16] [i32] :=
  fun (legVer, ()) m Q _ =>
    let rc : BitVec 32 :=
      match checkClientHelloLegacyVersion (UInt16.ofBitVec legVer) with
      | .ok () => 1#32
      | .error ad => BitVec.ofInt 32 (-(ad.toNat : Int))
    Q (rc, ()) m

/-! ## 5. Canonical `SpecEntry` Table (`Src.Crypto.X509.WebPki.bssl_webpki_fns` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `46` functions in `Src.Crypto.X509.WebPki` 1-to-1. -/
def specs (ro : RoState) (oracle : SigOracle) : List SpecEntry :=
  [ ⟨"bssl_der_get_tlv", [i64, i8, i64], [i32], bsslDerGetTlv24Spec ro, true⟩
  , ⟨"asym_is_valid_bitstring", [i64], [i32], asymIsValidBitstringSpec ro, true⟩
  , ⟨"asym_is_valid_der_integer", [i64, i32], [i32], asymIsValidDerIntegerSpec ro, true⟩
  , ⟨"asym_parse_der_uint64_sat", [i64, i64], [i32], asymParseDerUint64SatSpec ro, true⟩
  , ⟨"asym_oid_eq_bytes", [i64, i64, i64], [i32], asymOidEqBytesSpec ro, true⟩
  , ⟨"wpki_oid_eq3", [i64, i8, i8, i8], [i32], asymOidEq3PtrSpec ro, true⟩
  , ⟨"asym_parse_sig_alg_seq", [i64], [i8], asymParseSigAlgSeqSpec ro, true⟩
  , ⟨"asym_be32_lt", [i64, i64], [i32], asymBe32LtSpec ro, true⟩
  , ⟨"asym_check_p256_sec1_point", [i64], [i32], asymCheckP256Sec1PointSpec ro, true⟩
  , ⟨"asym_parse_spki_mixed", [i64, i64, i64], [i32], asymParseSpkiMixedSpec ro, true⟩
  , ⟨"asym_der_p256_scalar_to_be32", [i64, i64], [i32], asymDerP256ScalarToBe32Spec ro, true⟩
  , ⟨"bssl_ecdsa_p256_sig_parse_der", [i64, i64, i64], [i32],
      bsslEcdsaP256SigParseDerSpec ro, true⟩
  , ⟨"asym_validate_time14", [i64], [i32], asymValidateTime14Spec ro, true⟩
  , ⟨"asym_check_der_time", [i64, i64], [i32], asymCheckDerTimeSpec ro, true⟩
  , ⟨"asym_time14_le", [i64, i64], [i32], asymTime14LeSpec ro, true⟩
  , ⟨"asym_udivrem_bits", [i64, i64, i32, i64], [i64], asymUdivremBitsSpec, true⟩
  , ⟨"asym_put_2digits", [i64, i64], [], asymPut2DigitsSpec, true⟩
  , ⟨"bssl_utc_time14_from_posix", [i64, i64], [i32], bsslUtcTime14FromPosixSpec ro, true⟩
  , ⟨"asym_check_der_name", [i64], [i32], asymCheckDerNameSpec ro, true⟩
  , ⟨"asym_is_norm_dir_tag", [i8], [i32], asymIsNormDirTagSpec, true⟩
  , ⟨"asym_check_dir_charset", [i64, i8], [i32], asymCheckDirCharsetSpec ro, true⟩
  , ⟨"asym_next_canon_byte", [i64, i64, i64, i64], [i32], asymNextCanonByteSpec ro, true⟩
  , ⟨"asym_atv_val_eq_canon", [i64, i8, i64, i8], [i32], asymAtvValEqCanonSpec ro, true⟩
  , ⟨"asym_parse_atv", [i64, i64, i64, i64], [i32], asymParseAtvSpec ro, true⟩
  , ⟨"asym_rdn_eq_canon", [i64, i64], [i32], asymRdnEqCanonSpec ro, true⟩
  , ⟨"bssl_x509_name_eq_canon", [i64, i64], [i32], bsslX509NameEqCanonSpec ro, true⟩
  , ⟨"asym_ascii_lower", [i8], [i8], asymAsciiLowerSpec, true⟩
  , ⟨"asym_is_alnum", [i8], [i32], asymIsAlnumSpec, true⟩
  , ⟨"asym_ascii_eq_nocase", [i64, i64, i64], [i32], asymAsciiEqNocaseSpec ro, true⟩
  , ⟨"bssl_x509_dns_match_rfc6125", [i64, i64, i64, i64], [i32],
      bsslX509DnsMatchRfc6125Spec ro, true⟩
  , ⟨"bssl_x509_parse_ipv4", [i64, i64, i64], [i32], bsslX509ParseIpv4Spec ro, true⟩
  , ⟨"asym_parse_hex_u16", [i64, i64, i64], [i32], asymParseHexU16Spec ro, true⟩
  , ⟨"bssl_x509_parse_ipv6", [i64, i64, i64], [i32], bsslX509ParseIpv6Spec ro, true⟩
  , ⟨"asym_validate_san_ext", [i64, i64], [i32], asymValidateSanExtSpec ro, true⟩
  , ⟨"bssl_x509_san_matches_host", [i64, i64, i64], [i32], bsslX509SanMatchesHostSpec ro, true⟩
  , ⟨"bssl_x509_san_matches_ip", [i64, i64, i64], [i32], bsslX509SanMatchesIpSpec ro, true⟩
  , ⟨"asym_parse_eku_ext", [i64, i64], [i32], asymParseEkuExtSpec ro, true⟩
  , ⟨"asym_check_eku_purpose", [i8, i32, i32, i32], [i32], asymCheckEkuPurposeSpec, true⟩
  , ⟨"asym_der_exts_has_dup_oid", [i64, i64, i64], [i32], asymDerExtsHasDupOidSpec ro, true⟩
  , ⟨"asym_parse_v3_extensions", [i64, i64], [i32], asymParseV3ExtensionsSpec ro, true⟩
  , ⟨"bssl_x509_parse_cert", [i64, i64, i64], [i32], bsslX509ParseCertSpec ro, true⟩
  , ⟨"bssl_x509_verify_cert_sig", [i64, i64, i8, i64], [i32],
      bsslX509VerifyCertSigSpec ro oracle, true⟩
  , ⟨"bssl_x509_trust_anchor_from_der", [i64, i64, i64], [i32],
      bsslX509TrustAnchorFromDerSpec ro, true⟩
  , ⟨"bssl_x509_subject_matches_issuer", [i64, i64, i64, i64], [i32],
      bsslX509SubjectMatchesIssuerCanonSpec ro, true⟩
  , ⟨"bssl_tls_check_no_dup_u16_tlv", [i64, i64], [i32], bsslTlsCheckNoDupU16TlvSpec ro, true⟩
  , ⟨"chp_check_legacy_version_tls13", [i16], [i32], chpCheckLegacyVersionTls13Spec, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
