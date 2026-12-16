/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base

/-!
# Pure Canonical ASN.1 DER TLV & X.509 Extraction Reference (`BoringSsl.Ref.Der`)

Pure mathematical specification of strict canonical ASN.1 DER TLV parsing/encoding, 4-limb Ed25519
canonical scalar comparison, and X.509 v3 Ed25519 certificate extraction (`Asymmetric.lean`).
Satisfies `[P-Ref]` purity (`0` theorems/tactics, `0` `Spec`/`Proof`/`Src`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref

@[expose] public section

/-! ## 1. 4-Limb Ed25519 Canonical Scalar Check -/

/-- 4-limb little-endian comparison matching `bssl_ed25519_scalar_is_canonical`
(`Asymmetric.lean:85-98`). -/
def ed25519ScalarIsCanonicalLimbs (s0 s1 s2 s3 : UInt64) : Bool :=
  let l0 : UInt64 := 0x5812631a5cf5d3ed
  let l1 : UInt64 := 0x14def9dea2f79cd6
  let l2 : UInt64 := 0x0000000000000000
  let l3 : UInt64 := 0x1000000000000000
  if s3 != l3 then decide (s3 < l3)
  else if s2 != l2 then decide (s2 < l2)
  else if s1 != l1 then decide (s1 < l1)
  else decide (s0 < l0)

/-! ## 2. Strict Canonical ASN.1 DER TLV Parser & Encoder -/

/-- Strict canonical ASN.1 DER TLV parser matching `bssl_der_get_tlv` (`Asymmetric.lean:263-288`):
rejects indefinite length `0x80`, non-minimal `0x81 < 0x80`, non-minimal `0x82 < 256`,
lengths `≥ 0x83`, and truncated payloads. -/
def derGetTlv (bs : List UInt8) (expectedTag : UInt8) : Option (List UInt8 × List UInt8) :=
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
    else none
  | _ => none

/-- Canonical DER TLV encoder for lengths `< 65536`. -/
def derEncodeTlv (tag : UInt8) (val : List UInt8) : Option (List UInt8) :=
  let n := val.length
  if n < 0x80 then some (tag :: UInt8.ofNat n :: val)
  else if n < 256 then some (tag :: 0x81 :: UInt8.ofNat n :: val)
  else if n < 65536 then some (tag :: 0x82 :: encodeU16BE n ++ val)
  else none

/-! ## 3. X.509 v3 Ed25519 DER Extraction Helpers -/

/-- Extracted X.509 v3 Ed25519 certificate fields matching `bssl_x509_extract_ed25519_cert`. -/
structure ExtractedEd25519Cert where
  tbsOff : Nat
  tbsLen : Nat
  sigOff : Nat
  pub32 : List UInt8
  deriving DecidableEq, Repr

/-- Check DER AlgorithmIdentifier SEQUENCE for Ed25519 OID `1.3.101.112` (`2b 65 70`). -/
def isEd25519AlgSeq (alg : List UInt8) : Bool :=
  match derGetTlv alg 0x06 with
  | some (oid, []) => oid == [0x2b, 0x65, 0x70]
  | _ => false

/-- Check DER UTCTime (`0x17`, 13 B) or GeneralizedTime (`0x18`, 15 B). -/
def checkDerTime (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | 0x17 :: _ =>
    match derGetTlv bs 0x17 with
    | some (t, rest) => if t.length == 13 then some rest else none
    | none => none
  | 0x18 :: _ =>
    match derGetTlv bs 0x18 with
    | some (t, rest) => if t.length == 15 then some rest else none
    | none => none
  | _ => none

def skipTagLoop : Nat → UInt8 → List UInt8 → Option (List UInt8)
  | 0, _, bs => some bs
  | fuel + 1, tag, bs =>
    match bs with
    | b0 :: _ =>
      if b0 == tag then
        match derGetTlv bs tag with
        | some (_, rest) => skipTagLoop fuel tag rest
        | none => none
      else some bs
    | [] => some []

def checkV3ExtList : Nat → List UInt8 → Bool → Option Bool
  | 0, [], bcCa => some bcCa
  | 0, _ :: _, _ => none
  | fuel + 1, bs, bcCa =>
    if bs.isEmpty then some bcCa
    else match derGetTlv bs 0x30 with
    | none => none
    | some (ext0, restExts) =>
      match derGetTlv ext0 0x06 with
      | none => none
      | some (oid, ext1) =>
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
              match derGetTlv val 0x30 with
              | some (bc0, []) =>
                let caStep : Option (Bool × List UInt8) :=
                  match bc0 with
                  | 0x01 :: _ =>
                    match derGetTlv bc0 0x01 with
                    | some ([0xff], r) => some (true, r)
                    | some ([0x00], r) => some (bcCa, r)
                    | _ => none
                  | _ => some (bcCa, bc0)
                match caStep with
                | none => none
                | some (bcCa', bc1) =>
                  let bcEnd :=
                    if bc1.isEmpty then some []
                    else (derGetTlv bc1 0x02).map Prod.snd
                  match bcEnd with
                  | some [] => checkV3ExtList fuel restExts bcCa'
                  | _ => none
              | _ => none
            else
              let knownCrit :=
                oid == [0x55, 0x1d, 0x0f] || oid == [0x55, 0x1d, 0x11] ||
                  oid == [0x55, 0x1d, 0x25]
              if crit && !knownCrit then none
              else checkV3ExtList fuel restExts bcCa
          | _ => none

/-- Check X.509 v3 optional unique IDs, BasicConstraints (`CA:TRUE`), and critical extensions
matching `asym_check_v3_extensions` (`Asymmetric.lean:325-385`). -/
def checkV3Extensions (tbs : List UInt8) (isV3 requireCa : Bool) : Bool :=
  let s1 :=
    match tbs with
    | 0x81 :: _ => if !isV3 then none else skipTagLoop tbs.length 0x81 tbs
    | _ => some tbs
  match s1 with
  | none => false
  | some t1 =>
    let s2 :=
      match t1 with
      | 0x82 :: _ => if !isV3 then none else skipTagLoop t1.length 0x82 t1
      | _ => some t1
    match s2 with
    | none => false
    | some t2 =>
      if t2.isEmpty then !requireCa
      else if !isV3 then false
      else match derGetTlv t2 0xa3 with
      | some (extsWrap, []) =>
        match derGetTlv extsWrap 0x30 with
        | some (extsSeq, []) =>
          match checkV3ExtList extsSeq.length extsSeq false with
          | some bcCa => !requireCa || bcCa
          | none => false
        | _ => false
      | _ => false

def extractSpkiEd25519Pub32 (tbs6 : List UInt8) (isV3 requireCa : Bool) :
    Option (List UInt8) :=
  match derGetTlv tbs6 0x30 with
  | none => none
  | some (spki, tbs7) =>
    match derGetTlv spki 0x30 with
    | none => none
    | some (spkiAlg, spki1) =>
      if !isEd25519AlgSeq spkiAlg then none
      else match derGetTlv spki1 0x03 with
      | some (pkBits, []) =>
        if pkBits.length != 33 || pkBits[0]? != some 0 then none
        else if !checkV3Extensions tbs7 isV3 requireCa then none
        else some (pkBits.drop 1)
      | _ => none

/-- Pure X.509 v3 Ed25519 certificate parser matching `asym_extract_ed25519_cert_impl`
(`Asymmetric.lean:389-451`). -/
def extractEd25519Cert (certDer : List UInt8) (requireCa : Bool) :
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
            if sigBits.length != 65 || sigBits[0]? != some 0 || certLen < 64 then none
            else
              let verStep : Option (Bool × List UInt8) :=
                match tbs0 with
                | 0xa0 :: _ =>
                  match derGetTlv tbs0 0xa0 with
                  | some (verWrap, tbsRest) =>
                    match derGetTlv verWrap 0x02 with
                    | some ([v], []) =>
                      if v.toNat > 2 then none else some (v == 2, tbsRest)
                    | _ => none
                  | _ => none
                | _ => some (false, tbs0)
              match verStep with
              | none => none
              | some (isV3, tbs1) =>
                match derGetTlv tbs1 0x02 with
                | none => none
                | some (_, tbs2) =>
                  match derGetTlv tbs2 0x30 with
                  | none => none
                  | some (tbsSigAlg, tbs3) =>
                    if !isEd25519AlgSeq tbsSigAlg then none
                    else match derGetTlv tbs3 0x30 with
                    | none => none
                    | some (_, tbs4) =>
                      match derGetTlv tbs4 0x30 with
                      | none => none
                      | some (validity, tbs5) =>
                        match checkDerTime validity with
                        | none => none
                        | some val1 =>
                          match checkDerTime val1 with
                          | some [] =>
                            match derGetTlv tbs5 0x30 with
                            | none => none
                            | some (_, tbs6) =>
                              match extractSpkiEd25519Pub32 tbs6 isV3 requireCa with
                              | none => none
                              | some pub32 =>
                                some { tbsOff := tbsOff
                                       tbsLen := tbsEnd - tbsOff
                                       sigOff := certLen - 64
                                       pub32 := pub32 }
                          | _ => none
          | _ => none
  | _ => none

end

end LeanQbe.T.Examples.BoringSsl.Ref
