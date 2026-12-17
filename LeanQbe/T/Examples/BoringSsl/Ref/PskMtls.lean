/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446

/-!
# RFC 8446 PSK / `NewSessionTicket` Resumption & Mutual TLS Reference (`BoringSsl.Ref.PskMtls`)

Self-contained, pure `[P-Ref]` specification (`0` theorems/tactics, `0` `meta import`, ONLY
standard Lean + `Ref.Base` + `Ref.Rfc8446`) covering RFC 8446 PSK resumption & mTLS:

1. **Extension Type & PSK Mode Constants (RFC 8446 §4.2.9, §4.2.11, §4.6.1)**:
   `extTypePreSharedKey` (`0x0029`), `extTypeEarlyData` (`0x002a`),
   `extTypePskKeyExchangeModes` (`0x002d`), `extTypeCertificateAuthorities` (`0x002f`),
   `extTypeTlsFlags` (`0x003e`), `pskModeKe` (`0`), `pskModeDheKe` (`1`), and
   `sslAdUnknownPskIdentity` (`115`).
2. **Wire Encoders & Decoders**:
   - `RfcNewSessionTicket` (§4.6.1, `msg_type = 4`, with duplicate-extension and `early_data` /
     `tls_flags` validation)
   - `PskKeyExchangeModes` (§4.2.9, `0x002d`)
   - `PskIdentity`, `PreSharedKeyClientHello` (§4.2.11, `0x0029`, strict last-extension check)
   - `PreSharedKeyServerHello` (§4.2.11, `0x0029`, `selected_identity : UInt16`)
   - `RfcCertificateRequest` (§4.3.2, `msg_type = 13`, empty handshake context +
     `signature_algorithms`)
3. **Mutual TLS `CertificateVerify` Domain Separation (RFC 8446 §4.4.3)**:
   `clientCertVerifyContent` (`"TLS 1.3, client CertificateVerify"`) and
   `serverCertVerifyContent` (`"TLS 1.3, server CertificateVerify"`).
4. **PSK Key Schedule & Binder Derivation (RFC 8446 §4.2.11.2, §4.6.1, §7.1)**:
   Parameterized over a pure `PskKdfSuite`: `deriveResumptionMasterSecret`, `deriveSessionPsk`,
   `deriveBinderKey`, `computePskBinderFromHash`, and `computePskBinder` (covering both initial
   `ClientHello` and post-`HelloRetryRequest` `ClientHello2` transcripts).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref.PskMtls

@[expose] public section

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446

/-! ## 1. Wire Constants & Big-Endian / ASCII Helpers -/

def extTypePreSharedKey : UInt16 := 0x0029
def extTypeEarlyData : UInt16 := 0x002a
def extTypePskKeyExchangeModes : UInt16 := 0x002d
def extTypeCertificateAuthorities : UInt16 := 0x002f
def extTypeTlsFlags : UInt16 := 0x003e

def pskModeKe : UInt8 := 0
def pskModeDheKe : UInt8 := 1

def sslAdUnknownPskIdentity : UInt8 := 115

/-- Big-endian 32-bit wire encoding (`uint32`, RFC 8446 §3.3). -/
def encodeU32BE (v : UInt32) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat ((n / 16777216) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat (n % 256) ]

/-- Big-endian 32-bit wire decoding (`uint32`, RFC 8446 §3.3). -/
def decodeU32BE : List UInt8 → Option UInt32
  | [b0, b1, b2, b3] =>
    some (UInt32.ofNat (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat))
  | _ => none

/-- Convert an ASCII string to its exact wire byte list. -/
def asciiBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- RFC 8446 §7.1 `HkdfLabel` wire encoding:
`uint16(length) || vecU8("tls13 " ++ label) || vecU8(context)`. -/
def encodeHkdfLabel (outLen : Nat) (label ctx : List UInt8) : List UInt8 :=
  encodeU16BE outLen ++ vecU8 (asciiBytes "tls13 " ++ label) ++ vecU8 ctx

def labelResMaster : List UInt8 := asciiBytes "res master"
def labelResumption : List UInt8 := asciiBytes "resumption"
def labelResBinder : List UInt8 := asciiBytes "res binder"
def labelFinished : List UInt8 := asciiBytes "finished"

/-! ## 2. Generic Extension List Codec & Duplicate Check (RFC 8446 §4.2) -/

/-- Decode a sequence of `Extension` wire records (`uint16 type || vecU16 data`) with fuel. -/
def decodeExtensionsAux (bs : List UInt8) : Nat → Option (List Extension)
  | 0 => if bs.isEmpty then some [] else none
  | fuel + 1 =>
    match bs with
    | [] => some []
    | t0 :: t1 :: l0 :: l1 :: rest =>
      let et := UInt16.ofNat (t0.toNat * 256 + t1.toNat)
      let el := l0.toNat * 256 + l1.toNat
      if el ≤ rest.length then
        match decodeExtensionsAux (rest.drop el) fuel with
        | some tail => some ({ extension_type := et, extension_data := rest.take el } :: tail)
        | none => none
      else none
    | _ => none

/-- Decode a concatenated wire buffer of RFC 8446 §4.2 `Extension` entries. -/
def decodeExtensions (bs : List UInt8) : Option (List Extension) :=
  decodeExtensionsAux bs bs.length

/-- Serialize a list of RFC 8446 §4.2 `Extension` entries. -/
def encodeExtensions (exts : List Extension) : List UInt8 :=
  exts.flatMap Extension.encode

/-- Check whether an extension list has strictly distinct `extension_type` values
(RFC 8446 §4.2). -/
def extTypesNodup : List Extension → Bool
  | [] => true
  | e :: rest => !(rest.any fun e' => e'.extension_type == e.extension_type) && extTypesNodup rest

/-! ## 3. `NewSessionTicket` (RFC 8446 §4.6.1) -/

/-- RFC 8446 §4.6.1 `NewSessionTicket` handshake message:
```
struct {
    uint32 ticket_lifetime;
    uint32 ticket_age_add;
    opaque ticket_nonce<0..255>;
    opaque ticket<1..2^16-1>;
    Extension extensions<0..2^16-2>;
} NewSessionTicket;
``` -/
structure RfcNewSessionTicket where
  ticket_lifetime : UInt32
  ticket_age_add : UInt32
  ticket_nonce : List UInt8
  ticket : List UInt8
  extensions : List Extension := []
  deriving DecidableEq, Repr

/-- Serialize a `NewSessionTicket` body (without 4-byte `Handshake` header). -/
def RfcNewSessionTicket.encodeBody (nst : RfcNewSessionTicket) : List UInt8 :=
  encodeU32BE nst.ticket_lifetime ++
    encodeU32BE nst.ticket_age_add ++
    vecU8 nst.ticket_nonce ++
    vecU16 nst.ticket ++
    vecU16 (encodeExtensions nst.extensions)

/-- Wrap a `NewSessionTicket` in its RFC 8446 §4 `Handshake` header (`new_session_ticket(4)`). -/
def RfcNewSessionTicket.toHandshakeMessage (nst : RfcNewSessionTicket) : HandshakeMessage :=
  { msg_type := .new_session_ticket, body := nst.encodeBody }

/-- Serialize a complete `NewSessionTicket` handshake message (`4`-byte header + body). -/
def RfcNewSessionTicket.encodeMessage (nst : RfcNewSessionTicket) : List UInt8 :=
  nst.toHandshakeMessage.encode

/-- Validate known `NewSessionTicket` extensions (`early_data` 4 B, minimal `tls_flags`). -/
def validateNstExtension (ext : Extension) : Option AlertDescription :=
  if ext.extension_type == extTypeEarlyData then
    if ext.extension_data.length == 4 then none else some .decode_error
  else if ext.extension_type == extTypeTlsFlags then
    match ext.extension_data with
    | flen :: fbytes =>
      if flen.toNat == 0 || fbytes.length != flen.toNat then some .decode_error
      else match fbytes.getLast? with
        | some 0 => some .illegal_parameter
        | some _ => none
        | none => some .decode_error
    | [] => some .decode_error
  else none

/-- Validate all extensions of a `NewSessionTicket` (no duplicates, known extension framing). -/
def validateNstExtensions (exts : List Extension) : Option AlertDescription :=
  if !extTypesNodup exts then some .illegal_parameter
  else exts.findSome? validateNstExtension

/-- Parse a `NewSessionTicket` body (RFC 8446 §4.6.1), rejecting empty tickets (`ticket.length = 0`)
and trailing bytes. -/
def RfcNewSessionTicket.decodeBody (body : List UInt8) : Option RfcNewSessionTicket :=
  if body.length < 13 then none
  else
    match decodeU32BE (body.take 4), decodeU32BE ((body.drop 4).take 4) with
    | some lifetime, some ageAdd =>
      let rest0 := body.drop 8
      match rest0 with
      | nLenB :: rest1 =>
        let nLen := nLenB.toNat
        if nLen + 2 > rest1.length then none
        else
          let nonce := rest1.take nLen
          let rest2 := rest1.drop nLen
          match rest2 with
          | tHi :: tLo :: rest3 =>
            let tLen := tHi.toNat * 256 + tLo.toNat
            if tLen == 0 || tLen + 2 > rest3.length then none
            else
              let ticket := rest3.take tLen
              let rest4 := rest3.drop tLen
              match rest4 with
              | eHi :: eLo :: extBytes =>
                let eLen := eHi.toNat * 256 + eLo.toNat
                if extBytes.length != eLen then none
                else
                  (decodeExtensions extBytes).map fun exts =>
                    { ticket_lifetime := lifetime
                      ticket_age_add := ageAdd
                      ticket_nonce := nonce
                      ticket := ticket
                      extensions := exts }
              | _ => none
          | _ => none
      | _ => none
    | _, _ => none

/-- Parse a complete framed `NewSessionTicket` handshake message (`msg_type = 4`). -/
def RfcNewSessionTicket.decodeMessage (wire : List UInt8) : Option RfcNewSessionTicket :=
  match HandshakeMessage.decode wire with
  | some msg =>
    if msg.msg_type == .new_session_ticket then RfcNewSessionTicket.decodeBody msg.body
    else none
  | none => none

/-! ## 4. `psk_key_exchange_modes` (`0x002d`, RFC 8446 §4.2.9) -/

/-- RFC 8446 §4.2.9 `PskKeyExchangeModes` (`PskKeyExchangeMode ke_modes<1..255>`). -/
structure PskKeyExchangeModes where
  ke_modes : List UInt8
  deriving DecidableEq, Repr

/-- Serialize `PskKeyExchangeModes` extension payload (`vecU8 ke_modes`). -/
def PskKeyExchangeModes.encode (m : PskKeyExchangeModes) : List UInt8 :=
  vecU8 m.ke_modes

/-- Parse `PskKeyExchangeModes` extension payload (must be non-empty, exact length). -/
def PskKeyExchangeModes.decode : List UInt8 → Option PskKeyExchangeModes
  | lenB :: rest =>
    if lenB.toNat > 0 && rest.length == lenB.toNat then some { ke_modes := rest }
    else none
  | [] => none

/-- Build RFC 8446 §4.2.9 `psk_key_exchange_modes` (`0x002d`) extension. -/
def extPskKeyExchangeModes (modes : List UInt8) : Extension :=
  { extension_type := extTypePskKeyExchangeModes
    extension_data := PskKeyExchangeModes.encode { ke_modes := modes } }

/-- Whether a `PskKeyExchangeModes` extension advertises `psk_dhe_ke(1)`. -/
def PskKeyExchangeModes.acceptsPskDheKe (m : PskKeyExchangeModes) : Bool :=
  m.ke_modes.contains pskModeDheKe

/-! ## 5. `pre_shared_key` (`0x0029`, RFC 8446 §4.2.11) -/

/-- RFC 8446 §4.2.11 `PskIdentity`:
```
struct {
    opaque identity<1..2^16-1>;
    uint32 obfuscated_ticket_age;
} PskIdentity;
``` -/
structure PskIdentity where
  identity : List UInt8
  obfuscated_ticket_age : UInt32
  deriving DecidableEq, Repr

/-- Serialize a single `PskIdentity` (`vecU16 identity ++ uint32 obfuscated_ticket_age`). -/
def PskIdentity.encode (id : PskIdentity) : List UInt8 :=
  vecU16 id.identity ++ encodeU32BE id.obfuscated_ticket_age

/-- Decode a list of `PskIdentity` entries with fuel. -/
def decodePskIdentitiesAux (bs : List UInt8) : Nat → Option (List PskIdentity)
  | 0 => if bs.isEmpty then some [] else none
  | fuel + 1 =>
    match bs with
    | [] => some []
    | lHi :: lLo :: rest =>
      let ilen := lHi.toNat * 256 + lLo.toNat
      if ilen == 0 || ilen + 4 > rest.length then none
      else
        let idBytes := rest.take ilen
        let afterId := rest.drop ilen
        match decodeU32BE (afterId.take 4) with
        | some age =>
          (decodePskIdentitiesAux (afterId.drop 4) fuel).map fun tail =>
            { identity := idBytes, obfuscated_ticket_age := age } :: tail
        | none => none
    | _ => none

/-- Decode a list of `PskBinderEntry` (`opaque<32..255>`) entries with fuel. -/
def decodePskBindersAux (bs : List UInt8) : Nat → Option (List (List UInt8))
  | 0 => if bs.isEmpty then some [] else none
  | fuel + 1 =>
    match bs with
    | [] => some []
    | lenB :: rest =>
      let blen := lenB.toNat
      if blen < 32 || blen > rest.length then none
      else
        (decodePskBindersAux (rest.drop blen) fuel).map fun tail =>
          rest.take blen :: tail

/-- RFC 8446 §4.2.11 `OfferedPsks` (`ClientHello` `pre_shared_key` payload):
```
struct {
    PskIdentity identities<7..2^16-1>;
    PskBinderEntry binders<33..2^16-1>;
} OfferedPsks;
``` -/
structure PreSharedKeyClientHello where
  identities : List PskIdentity
  binders : List (List UInt8)
  deriving DecidableEq, Repr

/-- Serialize `PreSharedKeyClientHello` (`vecU16 identities ++ vecU16 binders`). -/
def PreSharedKeyClientHello.encode (psk : PreSharedKeyClientHello) : List UInt8 :=
  vecU16 (psk.identities.flatMap PskIdentity.encode) ++
    vecU16 (psk.binders.flatMap vecU8)

/-- Total wire byte length of the trailing `binders` field (`2 + binders_list.length`) excluded
from the truncated `ClientHello` binder hash (RFC 8446 §4.2.11.2). -/
def PreSharedKeyClientHello.bindersTotalLen (psk : PreSharedKeyClientHello) : Nat :=
  2 + (psk.binders.flatMap vecU8).length

/-- Parse `PreSharedKeyClientHello` payload, enforcing non-empty lists and equal counts. -/
def PreSharedKeyClientHello.decode (bs : List UInt8) : Option PreSharedKeyClientHello :=
  match bs with
  | iHi :: iLo :: rest0 =>
    let idsLen := iHi.toNat * 256 + iLo.toNat
    if idsLen == 0 || idsLen + 2 > rest0.length then none
    else
      let idsBytes := rest0.take idsLen
      let rest1 := rest0.drop idsLen
      match rest1 with
      | bHi :: bLo :: bindersBytes =>
        let bindersLen := bHi.toNat * 256 + bLo.toNat
        if bindersLen == 0 || bindersBytes.length != bindersLen then none
        else
          match decodePskIdentitiesAux idsBytes idsBytes.length,
                decodePskBindersAux bindersBytes bindersBytes.length with
          | some ids, some bnds =>
            if ids.length == bnds.length && ids.length > 0 then
              some { identities := ids, binders := bnds }
            else none
          | _, _ => none
      | _ => none
  | _ => none

/-- Build RFC 8446 §4.2.11 `ClientHello` `pre_shared_key` (`0x0029`) extension. -/
def extPreSharedKeyClient (psk : PreSharedKeyClientHello) : Extension :=
  { extension_type := extTypePreSharedKey
    extension_data := psk.encode }

/-- RFC 8446 §4.2.11 `ServerHello` `pre_shared_key` payload (`uint16 selected_identity`). -/
structure PreSharedKeyServerHello where
  selected_identity : UInt16
  deriving DecidableEq, Repr

def PreSharedKeyServerHello.encode (sh : PreSharedKeyServerHello) : List UInt8 :=
  encodeU16BE sh.selected_identity.toNat

def PreSharedKeyServerHello.decode : List UInt8 → Option PreSharedKeyServerHello
  | [b0, b1] => some { selected_identity := UInt16.ofNat (b0.toNat * 256 + b1.toNat) }
  | _ => none

/-- Build RFC 8446 §4.2.11 `ServerHello` `pre_shared_key` (`0x0029`) extension. -/
def extPreSharedKeyServer (selectedId : UInt16) : Extension :=
  { extension_type := extTypePreSharedKey
    extension_data := PreSharedKeyServerHello.encode { selected_identity := selectedId } }

/-- Check RFC 8446 §4.2.11 strict last-extension invariant on a `ClientHello` extension list:
if `pre_shared_key` (`0x0029`) appears anywhere in `exts`, it MUST be strictly the last element. -/
def preSharedKeyIsLast : List Extension → Bool
  | [] => true
  | [_] => true
  | e :: rest => (e.extension_type != extTypePreSharedKey) && preSharedKeyIsLast rest

/-- Result of validating `ClientHello` PSK extensions (`0x002d` + strictly last `0x0029`). -/
inductive ChPskValidation
  | ok (modes? : Option PskKeyExchangeModes) (psk? : Option PreSharedKeyClientHello)
  | err (alert : AlertDescription)
  deriving DecidableEq, Repr

/-- Validate RFC 8446 §4.2.9 & §4.2.11 invariants on decoded `ClientHello` extensions:
1. No duplicate extension types (`illegal_parameter`).
2. `pre_shared_key` (`0x0029`) MUST be strictly the last extension (`illegal_parameter`).
3. If `pre_shared_key` is present, `psk_key_exchange_modes` (`0x002d`) MUST also be present
   (`missing_extension`, matching BoringSSL `tls13_server.cc:508-513`).
4. Both extensions, when present, must decode validly (`decode_error`). -/
def validateClientHelloPskExts (exts : List Extension) : ChPskValidation :=
  if !extTypesNodup exts then .err .illegal_parameter
  else if !preSharedKeyIsLast exts then .err .illegal_parameter
  else
    let modesExt? := exts.find? fun e => e.extension_type == extTypePskKeyExchangeModes
    let pskExt? := exts.find? fun e => e.extension_type == extTypePreSharedKey
    match modesExt?, pskExt? with
    | none, none => .ok none none
    | none, some _ => .err .missing_extension
    | some me, none =>
      match PskKeyExchangeModes.decode me.extension_data with
      | some m => .ok (some m) none
      | none => .err .decode_error
    | some me, some pe =>
      match PskKeyExchangeModes.decode me.extension_data,
            PreSharedKeyClientHello.decode pe.extension_data with
      | some m, some p => .ok (some m) (some p)
      | _, _ => .err .decode_error

/-! ## 6. Mutual TLS `CertificateRequest` & `CertificateVerify` (RFC 8446 §4.3.2, §4.4.3) -/

/-- RFC 8446 §4.3.2 `CertificateRequest` handshake message:
```
struct {
    opaque certificate_request_context<0..2^8-1>;
    Extension extensions<2..2^16-1>;
} CertificateRequest;
``` -/
structure RfcCertificateRequest where
  certificate_request_context : List UInt8 := []
  extensions : List Extension
  deriving DecidableEq, Repr

/-- Build a handshake `CertificateRequest` with empty context and `signature_algorithms`
(`0x000d`). -/
def RfcCertificateRequest.withSigAlgs (schemes : List UInt16) : RfcCertificateRequest :=
  { certificate_request_context := []
    extensions := [extSignatureAlgorithms schemes] }

def RfcCertificateRequest.encodeBody (cr : RfcCertificateRequest) : List UInt8 :=
  vecU8 cr.certificate_request_context ++ vecU16 (encodeExtensions cr.extensions)

def RfcCertificateRequest.toHandshakeMessage (cr : RfcCertificateRequest) : HandshakeMessage :=
  { msg_type := .certificate_request, body := cr.encodeBody }

def RfcCertificateRequest.encodeMessage (cr : RfcCertificateRequest) : List UInt8 :=
  cr.toHandshakeMessage.encode

/-- Parse a `CertificateRequest` body (RFC 8446 §4.3.2). -/
def RfcCertificateRequest.decodeBody (body : List UInt8) : Option RfcCertificateRequest :=
  match body with
  | ctxLenB :: rest0 =>
    let ctxLen := ctxLenB.toNat
    if ctxLen + 2 > rest0.length then none
    else
      let ctx := rest0.take ctxLen
      let rest1 := rest0.drop ctxLen
      match rest1 with
      | eHi :: eLo :: extBytes =>
        let eLen := eHi.toNat * 256 + eLo.toNat
        if extBytes.length != eLen then none
        else
          (decodeExtensions extBytes).map fun exts =>
            { certificate_request_context := ctx, extensions := exts }
      | _ => none
  | [] => none

/-- Parse a framed `CertificateRequest` handshake message (`msg_type = 13`). -/
def RfcCertificateRequest.decodeMessage (wire : List UInt8) : Option RfcCertificateRequest :=
  match HandshakeMessage.decode wire with
  | some msg =>
    if msg.msg_type == .certificate_request then RfcCertificateRequest.decodeBody msg.body
    else none
  | none => none

/-- RFC 8446 §4.4.3 client `CertificateVerify` signing content:
`64 × 0x20 || "TLS 1.3, client CertificateVerify" || 0x00 || transcriptHash`. -/
def clientCertVerifyContent (transcriptHash : List UInt8) : List UInt8 :=
  List.replicate 64 (0x20 : UInt8) ++
    asciiBytes "TLS 1.3, client CertificateVerify" ++ [0x00] ++ transcriptHash

/-- RFC 8446 §4.4.3 server `CertificateVerify` signing content:
`64 × 0x20 || "TLS 1.3, server CertificateVerify" || 0x00 || transcriptHash`. -/
def serverCertVerifyContent (transcriptHash : List UInt8) : List UInt8 :=
  List.replicate 64 (0x20 : UInt8) ++
    asciiBytes "TLS 1.3, server CertificateVerify" ++ [0x00] ++ transcriptHash

/-! ## 7. Pure PSK Key Schedule & Binder Derivation (RFC 8446 §4.2.11.2, §4.6.1, §7.1) -/

/-- Abstract hash/HMAC/HKDF suite keeping `Ref.PskMtls` strictly `[P-Ref]` pure (`0` `Spec`
imports); instantiated with `Crypto.Tls13.Tls13Hash` in `Proofs.Ref.PskMtls` and `Spec`. -/
structure PskKdfSuite where
  digestLen : Nat
  hash : List UInt8 → List UInt8
  hmac : List UInt8 → List UInt8 → List UInt8
  hkdfExtract : List UInt8 → List UInt8 → List UInt8
  hkdfExpand : List UInt8 → List UInt8 → Nat → List UInt8

/-- RFC 8446 §7.1 `HKDF-Expand-Label(secret, label, ctx, outLen)` over `PskKdfSuite`. -/
def pskHkdfExpandLabel (kdf : PskKdfSuite) (secret label ctx : List UInt8)
    (outLen : Nat) : List UInt8 :=
  kdf.hkdfExpand secret (encodeHkdfLabel outLen label ctx) outLen

/-- RFC 8446 §7.1 `Derive-Secret(secret, label, transcriptHash)` over `PskKdfSuite`. -/
def pskDeriveSecret (kdf : PskKdfSuite) (secret label transcriptHash : List UInt8) : List UInt8 :=
  pskHkdfExpandLabel kdf secret label transcriptHash kdf.digestLen

/-- RFC 8446 §7.1 `resumption_master_secret := Derive-Secret(master_secret, "res master",
Hash(CH..CF))`. -/
def deriveResumptionMasterSecret (kdf : PskKdfSuite) (masterSecret chCfHash : List UInt8) :
    List UInt8 :=
  pskDeriveSecret kdf masterSecret labelResMaster chCfHash

/-- RFC 8446 §4.6.1 `PSK := HKDF-Expand-Label(resumption_master_secret, "resumption",
ticket_nonce, Hash.length)`. -/
def deriveSessionPsk (kdf : PskKdfSuite) (resMaster ticketNonce : List UInt8) : List UInt8 :=
  pskHkdfExpandLabel kdf resMaster labelResumption ticketNonce kdf.digestLen

/-- RFC 8446 §7.1 `early_secret := HKDF-Extract(0^Hash.length, PSK)`. -/
def deriveEarlySecret (kdf : PskKdfSuite) (psk : List UInt8) : List UInt8 :=
  kdf.hkdfExtract (List.replicate kdf.digestLen 0) psk

/-- RFC 8446 §7.1 `binder_key := Derive-Secret(early_secret, "res binder", "")`. -/
def deriveBinderKey (kdf : PskKdfSuite) (psk : List UInt8) : List UInt8 :=
  pskDeriveSecret kdf (deriveEarlySecret kdf psk) labelResBinder (kdf.hash [])

/-- RFC 8446 §4.2.11.2 PSK binder from pre-computed `truncHash`:
`finished_key := HKDF-Expand-Label(binder_key, "finished", "", Hash.length)`,
`binder := HMAC(finished_key, truncHash)`. -/
def computePskBinderFromHash (kdf : PskKdfSuite) (psk truncHash : List UInt8) : List UInt8 :=
  let bkey := deriveBinderKey kdf psk
  let fkey := pskHkdfExpandLabel kdf bkey labelFinished [] kdf.digestLen
  kdf.hmac fkey truncHash

/-- RFC 8446 §4.2.11.2 PSK binder over `priorTranscript ++ truncatedCh`:
- for initial `ClientHello1`: `priorTranscript = []`;
- for post-`HelloRetryRequest` `ClientHello2`: `priorTranscript = [254, 0, 0, hlen] ++
  Hash(CH1) ++ HRR`. -/
def computePskBinder (kdf : PskKdfSuite) (priorTranscript psk truncatedCh : List UInt8) :
    List UInt8 :=
  computePskBinderFromHash kdf psk (kdf.hash (priorTranscript ++ truncatedCh))

/-- RFC 8446 §4.4.1 synthetic `message_hash || HRR` prefix for post-HRR `ClientHello2` binder
computation. -/
def hrrTranscriptPrefix (kdf : PskKdfSuite) (ch1 hrr : List UInt8) : List UInt8 :=
  [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat kdf.digestLen] ++ kdf.hash ch1 ++ hrr

end

end LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
