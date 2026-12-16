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
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.X25519.Spec
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# BoringSSL TLS 1.3 Client Handshake FSM Specifications (`Spec.Ssl.Tls13Client`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for all `34` C++0 functions in `Src.Ssl.Tls13Client` (upstream `ssl/tls13_client.cc`,
`extensions.cc`, and `ssl_cipher.cc`):
1. Pure wire parsers & crypto models covering ALL 3 TLS 1.3 cipher suites and BOTH X25519 & P-256:
   - `shCheckSvExtPure`, `parseTls13ShRawPure` (arbitrary extension ordering + HRR `cookie`),
     `extractShP256KsPure`, `extractHrrCookiePure`, `hrrPolicyPure`;
   - `x25519EcdhPure`, `p256EcdhSec1Pure`, `hsEcdhSharedPure`;
   - `alpnContainsPure`, `parseEncryptedExtPure` (full EE extension loop: SNI, SupportedGroups,
     ALPN, duplicate/unsolicited/unknown checks), and `parseCertRequestPure` (`sig_algs` &
     `certificate_authorities`).
2. Complete canonical `: Spec` contracts for all `34` functions, including the `4` previously
   missing `extern "C"` functions (`hs_sh_run_ecdh_ks`, `hs_sh_set_read`, `hs_sh_set_write`,
   `hs_sh_install_keys`), every `*_inner` / wrapper pair via `wrapFailClosedSpec`, real Ed25519
   verification (`ed25519VerifySpec`) in `hs_step_cert_verify`, full application key installation
   and ClientFinished emission in `hs_sf_*` / `hs_step_server_finished`, unified
   `bssl_tls13_client_step` across ALL states (`dead`, `0/2`, `3`, `4/5`, `6`, `7`, `14`, and
   invalid states), `bssl_tls13_expect_flight`, and `bssl_tls13_protocol_method`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. `.rodata` Predicates & Pure ECDH (X25519 + NIST P-256) -/

/-- `.rodata` presence of the 32-byte `k_bssl_hrr_random` constant (`SHA-256("HelloRetryRequest")`).
-/
def HrrRandomRo (ro : RoState) : Prop :=
  ∃ (p : BitVec 64) (R_ro : Mem 64 → Prop),
    ro.addr "k_bssl_hrr_random" = some p ∧ (Eq (kHelloRetryRequest.At p) ⋆ R_ro) ro.mem

/-- `.data.rel.ro` `SSL_PROTOCOL_METHOD` vtable presence at `methPtr`. -/
def ProtocolMethodRo (ro : RoState) (methPtr : BitVec 64) : Prop :=
  ∃ (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
    methPtr ≠ 0#64 ∧ (Eq (meth.At methPtr) ⋆ R_ro) ro.mem

/-- `.data.rel.ro` `SSL_X509_METHOD` vtable presence at `x509Ptr`. -/
def X509MethodRo (ro : RoState) (x509Ptr : BitVec 64) : Prop :=
  ∃ (xm : SSL_X509_METHOD) (R_ro : Mem 64 → Prop),
    x509Ptr ≠ 0#64 ∧ (Eq (xm.At x509Ptr) ⋆ R_ro) ro.mem

/-- Big-endian byte list to `Nat`. -/
def clientBeBytesToNat (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- `Nat` to fixed-width `k`-byte big-endian list. -/
def clientNatToBEBytes (n : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => clientNatToBEBytes (n / 256) k ++ [UInt8.ofNat (n % 256)]

/-- Pure RFC 7748 X25519 ECDH with all-zero output rejection (`X25519`). -/
def x25519EcdhPure (priv32 peer32 : List UInt8) : Option (List UInt8) :=
  if priv32.length != 32 || peer32.length != 32 then none
  else
    let out := X25519.x25519Spec priv32 peer32
    if out == List.replicate 32 0 then none else some out

/-- Pure NIST P-256 SEC1 uncompressed ECDH (`p256_ecdh_sec1`): checks `1 ≤ d < n256`,
`0x04 || x || y` on curve, `Z ≠ 0`, returning 32-byte big-endian shared `X`-coordinate. -/
def p256EcdhSec1Pure (scalarBE32 peerSEC1 : List UInt8) : Option (List UInt8) :=
  if scalarBE32.length != 32 || peerSEC1.length != 65 then none
  else match peerSEC1 with
  | 0x04 :: rest =>
    let d := clientBeBytesToNat scalarBE32
    let x := clientBeBytesToNat (rest.take 32)
    let y := clientBeBytesToNat (rest.drop 32)
    if 1 ≤ d ∧ d < P256Ecc.n256 ∧ x < P256Ecc.p256 ∧ y < P256Ecc.p256 ∧
       P256Ecc.fpSqr y =
         P256Ecc.fpAdd
           (P256Ecc.fpAdd (P256Ecc.fpMul (P256Ecc.fpSqr x) x) (P256Ecc.fpMul P256Ecc.a256 x))
           P256Ecc.b256 then
      let q := P256Ecc.jacScalarMulLoop d ⟨x, y, 1⟩ 256 P256Ecc.JacPt.inf
      if q.Z ≠ 0 then some (clientNatToBEBytes (P256Ecc.jacToAffPair q).1 32) else none
    else none
  | _ => none

/-- Group-dispatched client ECDH matching `hs_sh_run_ecdh_ks_inner` (`L209-L219`):
uses `p256EcdhSec1Pure` when `selected_group = 0x0017`, else `x25519EcdhPure`. -/
def hsEcdhSharedPure (hs : SSL_HANDSHAKE) : Option (List UInt8) :=
  let grp : BitVec 16 := if hs.selected_group ≠ 0#16 then hs.selected_group else 0x001d#16
  if grp = 0x0017#16 then
    p256EcdhSec1Pure (c0ArrToByteList hs.ecdhe_private) (c0ArrToByteList hs.peer_ecdhe_p256)
  else
    x25519EcdhPure (c0ArrToByteList hs.ecdhe_private) (c0ArrToByteList hs.peer_pubkey)

/-! ## 2. Pure `ServerHello`, HRR, `EncryptedExtensions`, & `CertificateRequest` Parsers -/

/-- Pure `supported_versions` extension pre-scan matching `sh_check_sv_ext` (`L75-L97`). -/
def shCheckSvExtAux : Nat → List UInt8 → Nat → Nat → Bool → Nat → Except UInt8 Unit
  | 0, _, p, endPos, svSeen, svVal =>
    if p < endPos then .error sslAdDecodeError
    else if !svSeen || svVal != 0x0304 then .error sslAdProtocolVersion
    else .ok ()
  | fuel + 1, body, p, endPos, svSeen, svVal =>
    if p ≥ endPos then
      if !svSeen || svVal != 0x0304 then .error sslAdProtocolVersion
      else .ok ()
    else if p + 4 > endPos then .error sslAdDecodeError
    else
      let et := hsReadU16Nat body p
      let el := hsReadU16Nat body (p + 2)
      let p1 := p + 4
      if p1 + el > endPos then .error sslAdDecodeError
      else if et == 43 then
        if svSeen then .error sslAdIllegalParameter
        else if el != 2 then .error sslAdDecodeError
        else shCheckSvExtAux fuel body (p1 + el) endPos true (hsReadU16Nat body p1)
      else shCheckSvExtAux fuel body (p1 + el) endPos svSeen svVal

def shCheckSvExtPure (body : List UInt8) (pos endPos : Nat) : Except UInt8 Unit :=
  shCheckSvExtAux (endPos - pos) body pos endPos false 0

/-- Mutable output-parameter state written during `bssl_parse_tls13_sh_raw` extension parsing
(including partial writes if a subsequent extension triggers an alert). -/
structure ParsedShRawState where
  group : BitVec 16 := 0#16
  ksLen : Nat := 0
  peerKsPrefix : List UInt8 := []
  seenMask : Nat := 0
  deriving DecidableEq, Repr

/-- Complete parsed `ServerHello` / `HRR` body returned by `parseTls13ShRawPure`. -/
structure ParsedShRaw where
  cipher : BitVec 16
  group : BitVec 16
  ksLen : Nat
  peerKsPrefix : List UInt8
  isHrr : Bool
  hadCookie : Bool
  deriving DecidableEq, Repr

/-- Arbitrary-order extension loop matching `bssl_parse_tls13_sh_raw` (`L129-L165`). -/
def parseTls13ShExtsAux :
    Nat → List UInt8 → Nat → Nat → Bool → ParsedShRawState →
    Except (UInt8 × ParsedShRawState) ParsedShRawState
  | 0, _, pos, endPos, _, st =>
    if pos < endPos then .error (sslAdDecodeError, st) else .ok st
  | fuel + 1, body, pos, endPos, isHrr, st =>
    if pos ≥ endPos then .ok st
    else
      let extType := hsReadU16Nat body pos
      let elen := hsReadU16Nat body (pos + 2)
      let p := pos + 4
      if extType == 43 then
        parseTls13ShExtsAux fuel body (p + elen) endPos isHrr
          { st with seenMask := st.seenMask ||| 1 }
      else if extType == 51 then
        if (st.seenMask &&& 2) != 0 then .error (sslAdIllegalParameter, st)
        else if isHrr then
          if elen != 2 then .error (sslAdDecodeError, st)
          else
            let st' :=
              { st with group := hsReadU16At body p, ksLen := 0, seenMask := st.seenMask ||| 2 }
            parseTls13ShExtsAux fuel body (p + elen) endPos isHrr st'
        else
          if elen < 4 then .error (sslAdDecodeError, st)
          else
            let grp := hsReadU16At body p
            let klen := hsReadU16Nat body (p + 2)
            if 4 + klen != elen then .error (sslAdDecodeError, st)
            else if klen == 0 then .error (sslAdIllegalParameter, st)
            else
              let ksPfx := if klen ≤ 32 then (body.drop (p + 4)).take klen else st.peerKsPrefix
              let st' :=
                { st with
                  group := grp, ksLen := klen, peerKsPrefix := ksPfx,
                  seenMask := st.seenMask ||| 2 }
              parseTls13ShExtsAux fuel body (p + elen) endPos isHrr st'
      else if extType == 44 then
        if !isHrr then .error (sslAdUnsupportedExtension, st)
        else if (st.seenMask &&& 4) != 0 then .error (sslAdIllegalParameter, st)
        else if elen < 3 then .error (sslAdDecodeError, st)
        else
          let cklen := hsReadU16Nat body p
          if 2 + cklen != elen || cklen == 0 then .error (sslAdDecodeError, st)
          else
            parseTls13ShExtsAux fuel body (p + elen) endPos isHrr
              { st with seenMask := st.seenMask ||| 4 }
      else .error (sslAdUnsupportedExtension, st)

/-- Total pure parser matching `bssl_parse_tls13_sh_raw` (`L101-L173`) for arbitrary extension
order, X25519 / P-256 key shares, HRR 2-byte group selection, and HRR `cookie` (`44`). -/
def parseTls13ShRawPure (body : List UInt8) :
    Except (UInt8 × ParsedShRawState) ParsedShRaw :=
  let initSt : ParsedShRawState := {}
  if body.length < 38 then .error (sslAdDecodeError, initSt)
  else
    let legVer := hsReadU16Nat body 0
    let sidLen := (body.getD 34 0).toNat
    if sidLen > 32 then .error (sslAdDecodeError, initSt)
    else
      let pos0 := 35 + sidLen
      if pos0 + 3 > body.length then .error (sslAdDecodeError, initSt)
      else
        let cipher := hsReadU16At body pos0
        let comp := body.getD (pos0 + 2) 0
        let pos1 := pos0 + 3
        if pos1 == body.length then .error (sslAdProtocolVersion, initSt)
        else if pos1 + 2 > body.length then .error (sslAdDecodeError, initSt)
        else
          let extsLen := hsReadU16Nat body pos1
          let pos2 := pos1 + 2
          if pos2 + extsLen != body.length then .error (sslAdDecodeError, initSt)
          else if extsLen == 0 then .error (sslAdProtocolVersion, initSt)
          else match shCheckSvExtPure body pos2 (pos2 + extsLen) with
          | .error al => .error (al, initSt)
          | .ok () =>
            if legVer != 0x0303 || comp != 0 then .error (sslAdDecodeError, initSt)
            else
              let isHrr := (body.drop 2).take 32 == kHelloRetryRequest
              match parseTls13ShExtsAux extsLen body pos2 (pos2 + extsLen) isHrr initSt with
              | .error e => .error e
              | .ok st =>
                if isHrr then
                  if (st.seenMask &&& 6) == 0 then .error (sslAdIllegalParameter, st)
                  else .ok { cipher := cipher, group := st.group, ksLen := st.ksLen,
                             peerKsPrefix := st.peerKsPrefix, isHrr := true,
                             hadCookie := (st.seenMask &&& 4) != 0 }
                else
                  if (st.seenMask &&& 2) == 0 then .error (sslAdMissingExtension, st)
                  else .ok { cipher := cipher, group := st.group, ksLen := st.ksLen,
                             peerKsPrefix := st.peerKsPrefix, isHrr := false,
                             hadCookie := false }

/-- Check that all ServerHello extensions in `body[pos..endPos)` are well-framed within `endPos`. -/
def shExtsWellFramedAux : Nat → List UInt8 → Nat → Nat → Bool
  | 0, _, pos, endPos => pos ≥ endPos
  | fuel + 1, body, pos, endPos =>
    if pos ≥ endPos then true
    else if pos + 4 > endPos then false
    else
      let el := hsReadU16Nat body (pos + 2)
      let p := pos + 4
      if p + el > endPos then false
      else shExtsWellFramedAux fuel body (p + el) endPos

/-- Extension-framing precondition for `hs_extract_sh_p256_ks` (automatically implied by
`parseTls13ShRawPure body = .ok _`). -/
def shExtsWellFramed (body : List UInt8) : Bool :=
  if body.length < 38 then true
  else
    let sidLen := (body.getD 34 0).toNat
    let pos0 := 35 + sidLen + 3
    if pos0 + 2 > body.length then true
    else
      let extsLen := hsReadU16Nat body pos0
      let pos1 := pos0 + 2
      if pos1 + extsLen != body.length then true
      else shExtsWellFramedAux extsLen body pos1 (pos1 + extsLen)

/-- Extract a 65-byte SEC1 P-256 ServerHello `key_share` (`hs_extract_sh_p256_ks`, L177–L197). -/
def extractShP256KsAux : Nat → List UInt8 → Nat → Nat → Option (List UInt8)
  | 0, _, _, _ => none
  | fuel + 1, body, pos, endPos =>
    if pos ≥ endPos then none
    else
      let et := hsReadU16Nat body pos
      let el := hsReadU16Nat body (pos + 2)
      let p := pos + 4
      if et == 51 && el == 69 && hsReadU16Nat body p == 0x0017 &&
         hsReadU16Nat body (p + 2) == 65 then
        some ((body.drop (p + 4)).take 65)
      else extractShP256KsAux fuel body (p + el) endPos

def extractShP256KsPure (body : List UInt8) : Option (List UInt8) :=
  if body.length < 38 then none
  else
    let sidLen := (body.getD 34 0).toNat
    let pos0 := 35 + sidLen + 3
    if pos0 + 2 > body.length then none
    else
      let extsLen := hsReadU16Nat body pos0
      let pos1 := pos0 + 2
      if pos1 + extsLen != body.length then none
      else extractShP256KsAux extsLen body pos1 (pos1 + extsLen)

/-- Check that all HRR extensions in `msg[pos..endPos)` are well-framed, contain at most one
`cookie` (`44`) extension, and any valid-length cookie payload fits within its extension. -/
def hrrCookieExtsWellFramedAux : Nat → List UInt8 → Nat → Nat → Bool → Bool
  | 0, _, pos, endPos, _ => pos ≥ endPos
  | fuel + 1, msg, pos, endPos, seen44 =>
    if pos ≥ endPos then true
    else if pos + 4 > endPos then false
    else
      let et := hsReadU16Nat msg pos
      let el := hsReadU16Nat msg (pos + 2)
      let p := pos + 4
      if p + el > endPos then false
      else if et == 44 then
        if seen44 || el < 2 then false
        else
          let cklen := hsReadU16Nat msg p
          if (cklen == 0 || cklen > 126 || 2 + cklen ≤ el) then
            hrrCookieExtsWellFramedAux fuel msg (p + el) endPos true
          else false
      else hrrCookieExtsWellFramedAux fuel msg (p + el) endPos seen44

/-- Extension-framing precondition for `hs_extract_hrr_cookie` / `hs_sh_handle_hrr_inner`
(automatically implied by `parseTls13ShRawPure (msg.drop 4) = .ok _`). -/
def hrrCookieExtsWellFramed (msg : List UInt8) : Bool :=
  if msg.length < 42 then true
  else
    let sidLen := (msg.getD 38 0).toNat
    let pos0 := 42 + sidLen
    if pos0 + 2 > msg.length then true
    else
      let extsLen := hsReadU16Nat msg pos0
      let pos1 := pos0 + 2
      if pos1 + extsLen != msg.length then true
      else hrrCookieExtsWellFramedAux extsLen msg pos1 (pos1 + extsLen) false

/-- Extract optional HRR `cookie` extension (`44`, length `1..126`) matching `hs_extract_hrr_cookie`
(`L289-L313`): `none` on framing or invalid length, `some none` if absent, `some (some ck)` if
present. -/
def extractHrrCookieAux :
    Nat → List UInt8 → Nat → Nat → Option (List UInt8) → Option (Option (List UInt8))
  | 0, _, pos, endPos, cur => if pos < endPos then none else some cur
  | fuel + 1, msg, pos, endPos, cur =>
    if pos ≥ endPos then some cur
    else
      let et := hsReadU16Nat msg pos
      let el := hsReadU16Nat msg (pos + 2)
      let p := pos + 4
      if et == 44 then
        let cklen := hsReadU16Nat msg p
        if cklen = 0 ∨ cklen > 126 then none
        else extractHrrCookieAux fuel msg (p + el) endPos (some ((msg.drop (p + 2)).take cklen))
      else extractHrrCookieAux fuel msg (p + el) endPos cur

def extractHrrCookiePure (msg : List UInt8) : Option (Option (List UInt8)) :=
  if msg.length < 42 then none
  else
    let sidLen := (msg.getD 38 0).toNat
    let pos0 := 42 + sidLen
    if pos0 + 2 > msg.length then none
    else
      let extsLen := hsReadU16Nat msg pos0
      let pos1 := pos0 + 2
      if pos1 + extsLen != msg.length then none
      else extractHrrCookieAux extsLen msg pos1 (pos1 + extsLen) none

/-- Pure ALPN membership check matching `hs_alpn_contains` (`L432-L443`). -/
def alpnContainsAux : Nat → List UInt8 → Nat → Nat → List UInt8 → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, alpnBuf, total, p, proto =>
    if p ≥ total then false
    else
      let n := (alpnBuf.getD p 0).toNat
      let p1 := p + 1
      if n = 0 ∨ p1 + n > total then false
      else if n == proto.length && (alpnBuf.drop p1).take n == proto then true
      else alpnContainsAux fuel alpnBuf total (p1 + n) proto

def alpnContainsPure (alpnBuf : List UInt8) (alpnLen : Nat) (proto : List UInt8) : Bool :=
  alpnContainsAux alpnLen alpnBuf alpnLen 0 proto

/-- Full `EncryptedExtensions` extension-loop parser matching `hs_step_encrypted_ext_inner`
(`L447-L494`): validates SNI (`0x0000`), SupportedGroups (`0x000a`), ALPN (`0x0010` +
`alpnContainsPure`), duplicates (`-47`), unsolicited/unknown extensions (`-110`), and framing
(`-50`). -/
def parseEncryptedExtAux :
    Nat → BitVec 16 → List UInt8 → Nat → List UInt8 → Nat → List Nat → Except UInt8 Unit
  | 0, _, _, _, msg, epos, _ =>
    if epos < msg.length then .error sslAdDecodeError else .ok ()
  | fuel + 1, chMask, alpnBuf, alpnLen, msg, epos, seen =>
    if epos ≥ msg.length then .ok ()
    else if epos + 4 > msg.length then .error sslAdDecodeError
    else
      let et := hsReadU16Nat msg epos
      let el := hsReadU16Nat msg (epos + 2)
      let p := epos + 4
      if p + el > msg.length then .error sslAdDecodeError
      else if seen.contains et then .error sslAdIllegalParameter
      else
        let seen' := if seen.length < 16 then seen ++ [et] else seen
        if et == 0x0000 then
          if (chMask &&& 0x0001#16) = 0#16 then .error sslAdUnsupportedExtension
          else if el != 0 then .error sslAdDecodeError
          else parseEncryptedExtAux fuel chMask alpnBuf alpnLen msg (p + el) seen'
        else if et == 0x000a then
          if (chMask &&& 0x0002#16) = 0#16 then .error sslAdUnsupportedExtension
          else parseEncryptedExtAux fuel chMask alpnBuf alpnLen msg (p + el) seen'
        else if et == 0x0010 then
          if (chMask &&& 0x0008#16) = 0#16 then .error sslAdUnsupportedExtension
          else if el < 4 then .error sslAdDecodeError
          else
            let llen := hsReadU16Nat msg p
            if 2 + llen ≠ el ∨ llen < 2 then .error sslAdDecodeError
            else
              let plen := (msg.getD (p + 2) 0).toNat
              if plen == 0 || 1 + plen != llen then .error sslAdDecodeError
              else if !alpnContainsPure alpnBuf alpnLen ((msg.drop (p + 3)).take plen) then
                .error sslAdIllegalParameter
              else parseEncryptedExtAux fuel chMask alpnBuf alpnLen msg (p + el) seen'
        else .error sslAdUnsupportedExtension

def parseEncryptedExtPure (chMask : BitVec 16) (alpnBuf : List UInt8) (alpnLen : Nat)
    (msg : List UInt8) : Except UInt8 Unit :=
  let blen := msg.length - 4
  if msg.length < 6 ∨ 2 + hsReadU16Nat msg 4 ≠ blen then .error sslAdDecodeError
  else parseEncryptedExtAux (msg.length - 6) chMask alpnBuf alpnLen msg 6 []

/-- Validate `certificate_authorities` DN list inside `CertificateRequest` (`L544-L552`). -/
def parseCertAuthDnsAux : Nat → List UInt8 → Nat → Nat → Bool
  | 0, _, cp, cend => cp == cend
  | fuel + 1, msg, cp, cend =>
    if cp ≥ cend then cp == cend
    else if cp + 2 > cend then false
    else
      let dnl := hsReadU16Nat msg cp
      let cp1 := cp + 2
      if dnl = 0 ∨ cp1 + dnl > cend then false
      else parseCertAuthDnsAux fuel msg (cp1 + dnl) cend

/-- Full `CertificateRequest` extension-loop parser matching `hs_parse_cert_request`
(`L513-L556`). -/
def parseCertRequestAux :
    Nat → List UInt8 → Nat → List Nat → Bool → Except UInt8 Unit
  | 0, msg, epos, _, sigalgsSeen =>
    if epos < msg.length ∨ sigalgsSeen = false then .error sslAdDecodeError else .ok ()
  | fuel + 1, msg, epos, seen, sigalgsSeen =>
    if epos ≥ msg.length then
      if sigalgsSeen then .ok () else .error sslAdDecodeError
    else if epos + 4 > msg.length then .error sslAdDecodeError
    else
      let et := hsReadU16Nat msg epos
      let el := hsReadU16Nat msg (epos + 2)
      let p := epos + 4
      if p + el > msg.length then .error sslAdDecodeError
      else if seen.contains et then .error sslAdIllegalParameter
      else
        let seen' := if seen.length < 16 then seen ++ [et] else seen
        if et == 0x000d then
          if el < 4 then .error sslAdDecodeError
          else
            let sl := hsReadU16Nat msg p
            if 2 + sl ≠ el ∨ sl < 2 ∨ sl % 2 ≠ 0 then .error sslAdDecodeError
            else parseCertRequestAux fuel msg (p + el) seen' true
        else if et == 0x002f then
          if el < 4 then .error sslAdDecodeError
          else
            let cal := hsReadU16Nat msg p
            if 2 + cal != el || cal == 0 then .error sslAdDecodeError
            else if !parseCertAuthDnsAux cal msg (p + 2) (p + 2 + cal) then
              .error sslAdDecodeError
            else parseCertRequestAux fuel msg (p + el) seen' sigalgsSeen
        else parseCertRequestAux fuel msg (p + el) seen' sigalgsSeen

def parseCertRequestPure (msg : List UInt8) : Except UInt8 Unit :=
  let blen := msg.length - 4
  if msg.length < 7 ∨ blen < 3 ∨ msg.getD 4 0 ≠ 0 then .error sslAdDecodeError
  else
    let extsLen := hsReadU16Nat msg 5
    if 3 + extsLen != blen then .error sslAdDecodeError
    else parseCertRequestAux extsLen msg 7 [] false

/-- Generic wrapper combinator adding `if (rc < 0) bssl_tls13_fail_closed(hs, (u32)(-rc))` around
any `*_inner` step contract. -/
def wrapFailClosedSpec (ro : RoState) {as : List Ty}
    (hsPtrOf : Tup Val as → BitVec 64) (inner : Spec as [i32]) : Spec as [i32] :=
  fun args m Q X =>
    inner args m
      (fun (rc, ()) m1 =>
        if rc.toInt < 0 then
          bsslTls13FailClosedSpec ro (hsPtrOf args, -rc, ()) m1 (fun () m2 => Q (rc, ()) m2) X
        else Q (rc, ()) m1)
      X

/-- Helper framing an `SSL_HANDSHAKE` whose embedded `transcript` satisfies `TranscriptStructMem`
(and optional external staging buffer `TranscriptBufMem` when `bt.md? = none`). -/
def HsWithTranscriptMem (ro : RoState) (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher) : Mem 64 → Prop :=
  fun m =>
    TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
      (hs.transcript.At (hsPtr + 48#64)) ∧
    match bt.md? with
    | some _ => Eq (hs.At hsPtr) m
    | none => (Eq (hs.At hsPtr) ⋆ TranscriptBufMem hs.transcript.buffer bt) m

/-! ## 3. ServerHello Parsing & Key-Schedule Installation Specs (`#1`–`#12`) -/

/-- Specification of `sh_check_sv_ext(body_ptr, pos, end_pos)` (`handshake_client.cc:547-578`). -/
def shCheckSvExtSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (bodyPtr, pos, endPos, ()) m Q _ =>
    ∃ body : List UInt8,
      pos.toNat ≤ endPos.toNat ∧ endPos.toNat ≤ body.length ∧
      endPos.toNat + 65540 < 2 ^ 64 ∧ body.length < 2 ^ 64 ∧
      BytesReadable ro m bodyPtr body ∧
      match shCheckSvExtPure body pos.toNat endPos.toNat with
      | .ok () => Q (1#32, ()) m
      | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m

/-- Unified specification of `bssl_parse_tls13_sh_raw(body_ptr, body_len, out_cipher, out_group,
out_peer_ks32, out_ks_len)` (`tls13_client.cc:108-135`):
handles arbitrary extension ordering (`43`, `51`, HRR `44` cookie), both X25519 (`32` B) and P-256
(`65` B) key shares, HRR 2-byte group selection, and exact alert codes (`-50`, `-70`, `-47`,
`-110`, `-109`), with exact partial-output state on every branch. -/
def bsslParseTls13ShRawSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (bodyPtr, bodyLen, outCipherPtr, outGroupPtr, outPeerKsPtr, outKsLenPtr, ()) m Q _ =>
    ∃ (body : List UInt8) (R : Mem 64 → Prop),
      body.length = bodyLen.toNat ∧
      m.inter ro.mem = ∅ ∧ HrrRandomRo ro ∧
      (region outCipherPtr 2 ⋆ region outGroupPtr 2 ⋆ region outKsLenPtr 8 ⋆ R) m ∧
      FrameBytesReadable ro m R bodyPtr body ∧
      match parseTls13ShRawPure body with
      | .ok res =>
        if outPeerKsPtr ≠ 0#64 ∧ res.peerKsPrefix ≠ [] then
          ∃ (oldKs : List UInt8) (R1 : Mem 64 → Prop),
            oldKs.length = 32 ∧
            (region outCipherPtr 2 ⋆ region outGroupPtr 2 ⋆ region outKsLenPtr 8 ⋆
              Eq (oldKs.At outPeerKsPtr) ⋆ R1) m ∧
            FrameBytesReadable ro m R1 bodyPtr body ∧
            let ks' := res.peerKsPrefix ++ oldKs.drop res.peerKsPrefix.length
            ∀ m',
              (cell (t := i16) outCipherPtr res.cipher ⋆
                cell (t := i16) outGroupPtr res.group ⋆
                cell64 outKsLenPtr (BitVec.ofNat 64 res.ksLen) ⋆
                Eq (ks'.At outPeerKsPtr) ⋆ R1) m' →
              Q (1#32, ()) m'
        else
          ∀ m',
            (cell (t := i16) outCipherPtr res.cipher ⋆
              cell (t := i16) outGroupPtr res.group ⋆
              cell64 outKsLenPtr (BitVec.ofNat 64 res.ksLen) ⋆ R) m' →
            Q (1#32, ()) m'
      | .error (al, st) =>
        if outPeerKsPtr ≠ 0#64 ∧ st.peerKsPrefix ≠ [] then
          ∃ (oldKs : List UInt8) (R1 : Mem 64 → Prop),
            oldKs.length = 32 ∧
            (region outCipherPtr 2 ⋆ region outGroupPtr 2 ⋆ region outKsLenPtr 8 ⋆
              Eq (oldKs.At outPeerKsPtr) ⋆ R1) m ∧
            FrameBytesReadable ro m R1 bodyPtr body ∧
            let ks' := st.peerKsPrefix ++ oldKs.drop st.peerKsPrefix.length
            ∀ m',
              (cell (t := i16) outCipherPtr 0#16 ⋆
                cell (t := i16) outGroupPtr st.group ⋆
                cell64 outKsLenPtr (BitVec.ofNat 64 st.ksLen) ⋆
                Eq (ks'.At outPeerKsPtr) ⋆ R1) m' →
              Q (-BitVec.ofNat 32 al.toNat, ()) m'
        else
          ∀ m',
            (cell (t := i16) outCipherPtr 0#16 ⋆
              cell (t := i16) outGroupPtr st.group ⋆
              cell64 outKsLenPtr (BitVec.ofNat 64 st.ksLen) ⋆ R) m' →
            Q (-BitVec.ofNat 32 al.toNat, ()) m'

/-- Specification of `hs_extract_sh_p256_ks(hs, body_ptr, body_len)` (`extensions.cc:2525-2560`). -/
def hsExtractShP256KsSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, bodyPtr, bodyLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (body : List UInt8) (R : Mem 64 → Prop),
      body.length = bodyLen.toNat ∧ 38 ≤ body.length ∧ shExtsWellFramed body = true ∧
      (Eq (hs.At hsPtr) ⋆ R) m ∧ FrameBytesReadable ro m R bodyPtr body ∧
      match extractShP256KsPure body with
      | none => Q (0#32, ()) m
      | some pk65 =>
        let hs' := hs.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pk65)
        ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `is_supported_tls13_cipher(c)` (`ssl_cipher.cc:1-200`). -/
def isSupportedTls13CipherSpec : Spec [i16] [i32] :=
  fun (cid, ()) m Q _ =>
    Q (if cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 then 1#32 else 0#32, ()) m

/-- Specification of `hs_sh_run_ecdh_ks_inner(hs, in, in_len)` (`tls13_client.cc:431-550`):
updates transcript with `in`, runs X25519 or P-256 ECDH (`-47` on failure), and initializes early
key schedule (`ksInit c none`, `-80` on failure). -/
def hsShRunEcdhKsInnerSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (msg : List UInt8) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ msg.length = inLen.toNat ∧
      (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m ∧
      TrFrameBytesReadable ro m R inPtr msg ∧
      if bt.err then Q (-80#32, ()) m
      else match bt.md? with
      | none =>
        if bt.bufferCap - bt.buffer.length < msg.length then
          ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
            hs' = hs.set_transcript hs'.transcript →
            (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } none ⋆ R) m' →
            Q (-80#32, ()) m'
        else
          let bt1 := (bt.update msg).2
          match hsEcdhSharedPure hs with
          | none =>
            ∀ (hs' : SSL_HANDSHAKE) (shared' : C0Arr (BitVec 8) 32) (m' : Mem 64),
              hs' = (hs.set_transcript hs'.transcript).set_ecdhe_shared shared' →
              (HsWithTranscriptMem ro hsPtr hs' bt1 none ⋆ R) m' →
              Q (-47#32, ()) m'
          | some sh32 =>
            let shArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 sh32
            match cipherIdToCipher? hs.cipher_id with
            | none =>
              ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                hs' = (hs.set_transcript hs'.transcript).set_ecdhe_shared shArr →
                (HsWithTranscriptMem ro hsPtr hs' bt1 none ⋆ R) m' →
                Q (-80#32, ()) m'
            | some c =>
              let sec0 := (Spec.ksInit c none).secret
              ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                hs' = { hs with
                  transcript := hs'.transcript
                  ecdhe_shared := shArr
                  hash_len := BitVec.ofNat 8 c.hash.digestLen
                  key_len := BitVec.ofNat 8 c.keyLen
                  secret := c0ArrSetPrefix hs.secret sec0 } →
                (HsWithTranscriptMem ro hsPtr hs' bt1 none ⋆ R) m' →
                Q (1#32, ()) m'
      | some h =>
        bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
        let bt1 := (bt.update msg).2
        match hsEcdhSharedPure hs with
        | none =>
          ∀ (hs' : SSL_HANDSHAKE) (shared' : C0Arr (BitVec 8) 32) (m' : Mem 64),
            hs' = (hs.set_transcript hs'.transcript).set_ecdhe_shared shared' →
            (HsWithTranscriptMem ro hsPtr hs' bt1 cid? ⋆ R) m' →
            Q (-47#32, ()) m'
        | some sh32 =>
          let shArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 sh32
          match cipherIdToCipher? hs.cipher_id with
          | none =>
            ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
              hs' = (hs.set_transcript hs'.transcript).set_ecdhe_shared shArr →
              (HsWithTranscriptMem ro hsPtr hs' bt1 cid? ⋆ R) m' →
              Q (-80#32, ()) m'
          | some c =>
            let sec0 := (Spec.ksInit c none).secret
            ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
              hs' = { hs with
                transcript := hs'.transcript
                ecdhe_shared := shArr
                hash_len := BitVec.ofNat 8 c.hash.digestLen
                key_len := BitVec.ofNat 8 c.keyLen
                secret := c0ArrSetPrefix hs.secret sec0 } →
              (HsWithTranscriptMem ro hsPtr hs' bt1 cid? ⋆ R) m' →
              Q (1#32, ()) m'

/-- Specification of `hs_sh_run_ecdh_ks(hs, in, in_len)`: fail-closed wrapper over
`hsShRunEcdhKsInnerSpec ro`. -/
def hsShRunEcdhKsSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  wrapFailClosedSpec ro (fun (hsPtr, _, _, ()) => hsPtr) (hsShRunEcdhKsInnerSpec ro)

/-- Specification of `hs_sh_set_read_inner(hs)` (`tls13_client.cc:550-620`):
advances key schedule with `ecdhe_shared`, derives handshake secrets against `bt.getHash`, and
installs `read_aead` / `read_traffic_secret` via `.callInd hs->method->set_read_state`. -/
def hsShSetReadInnerSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
      TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
        (hs.transcript.At (hsPtr + 48#64)) ∧
      match cipherIdToCipher? hs.cipher_id with
      | none => Q (-80#32, ()) m
      | some c =>
        hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
        let ksAdv := Spec.ksAdvance (hsToKsState c hs) (c0ArrToByteList hs.ecdhe_shared)
        let hs1 := hs.set_secret (c0ArrSetPrefix hs.secret ksAdv.secret)
        match bt.getHash with
        | none =>
          ∀ m', (Eq (hs1.At hsPtr) ⋆ R) m' → Q (-80#32, ()) m'
        | some th =>
          bt.md? = some c.hash ∧
          ProtocolMethodRo ro hs.method ∧ EvpAeadCipherRo ro c ∧
          let ksHs := Spec.ksDeriveHandshake ksAdv th
          let hs2 :=
            (hs1.set_client_handshake_secret
              (c0ArrSetPrefix hs1.client_handshake_secret ksHs.clientHsSecret))
            |>.set_server_handshake_secret
              (c0ArrSetPrefix hs1.server_handshake_secret ksHs.serverHsSecret)
          if hs.key_len.toNat ≠ c.keyLen then
            let hsErr :=
              if hs.key_len = 16#8 ∨ hs.key_len = 32#8 then
                hs2.set_read_aead (zeroSslAeadCtx hs2.read_aead.ctx._pad0)
              else hs2
            ∀ m', (Eq (hsErr.At hsPtr) ⋆ R) m' → Q (-80#32, ()) m'
          else
            let rdKeys := Tls13.deriveTrafficKeys c ksHs.serverHsSecret
            ∀ (rdActx' : SSL_AEAD_CTX) (m' : Mem 64),
              SslAeadCtxInv ro rdActx' c rdKeys 0 →
              rdActx'.ctx._pad0 = hs.read_aead.ctx._pad0 →
              rdActx'._pad0 = 0#32 →
              let hs' :=
                (hs2.set_read_aead rdActx').set_read_traffic_secret
                  (c0ArrSetPrefix hs2.read_traffic_secret ksHs.serverHsSecret)
              (Eq (hs'.At hsPtr) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Specification of `hs_sh_set_read(hs)`: fail-closed wrapper over `hsShSetReadInnerSpec ro`. -/
def hsShSetReadSpec (ro : RoState) : Spec [i64] [i32] :=
  wrapFailClosedSpec ro (fun (hsPtr, ()) => hsPtr) (hsShSetReadInnerSpec ro)

/-- Specification of `hs_sh_set_write_inner(hs)` (`tls13_client.cc:550-620`):
installs `write_aead` / `write_traffic_secret` from `client_handshake_secret`, sets `state := 3`
(`READ_ENCRYPTED_EXTENSIONS`) and `wait := 3` (`READ_MESSAGE`), and returns `1#32`. -/
def hsShSetWriteInnerSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ ProtocolMethodRo ro hs.method ∧
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      match cipherIdToCipher? hs.cipher_id with
      | none => Q (-80#32, ()) m
      | some c =>
        hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧ EvpAeadCipherRo ro c ∧
        let chs := (c0ArrToByteList hs.client_handshake_secret).take c.hash.digestLen
        if hs.key_len.toNat ≠ c.keyLen then
          let hsErr :=
            if hs.key_len = 16#8 ∨ hs.key_len = 32#8 then
              hs.set_write_aead (zeroSslAeadCtx hs.write_aead.ctx._pad0)
            else hs
          ∀ m', (Eq (hsErr.At hsPtr) ⋆ R) m' → Q (-80#32, ()) m'
        else
          let wrKeys := Tls13.deriveTrafficKeys c chs
          ∀ (wrActx' : SSL_AEAD_CTX) (m' : Mem 64),
            SslAeadCtxInv ro wrActx' c wrKeys 0 →
            wrActx'.ctx._pad0 = hs.write_aead.ctx._pad0 →
            wrActx'._pad0 = 0#32 →
            let hs' :=
              (((hs.set_write_aead wrActx').set_write_traffic_secret
                (c0ArrSetPrefix hs.write_traffic_secret chs)).set_state 3#32).set_wait 3#32
            (Eq (hs'.At hsPtr) ⋆ R) m' →
            Q (1#32, ()) m'

/-- Specification of `hs_sh_set_write(hs)`: fail-closed wrapper over `hsShSetWriteInnerSpec ro`. -/
def hsShSetWriteSpec (ro : RoState) : Spec [i64] [i32] :=
  wrapFailClosedSpec ro (fun (hsPtr, ()) => hsPtr) (hsShSetWriteInnerSpec ro)

/-- Specification of `hs_sh_install_keys_inner(hs, in, in_len)` (`tls13_client.cc:620-661`):
sequential composition `hs_sh_run_ecdh_ks_inner → hs_sh_set_read_inner → hs_sh_set_write_inner`. -/
def hsShInstallKeysInnerSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q X =>
    hsShRunEcdhKsInnerSpec ro (hsPtr, inPtr, inLen, ()) m
      (fun (rc1, ()) m1 =>
        if rc1 ≠ 1#32 then Q (rc1, ()) m1
        else
          hsShSetReadInnerSpec ro (hsPtr, ()) m1
            (fun (rc2, ()) m2 =>
              if rc2 ≠ 1#32 then Q (rc2, ()) m2
              else hsShSetWriteInnerSpec ro (hsPtr, ()) m2 Q X)
            X)
      X

/-- Specification of `hs_sh_install_keys(hs, in, in_len)`: fail-closed wrapper over
`hsShInstallKeysInnerSpec ro`. -/
def hsShInstallKeysSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  wrapFailClosedSpec ro (fun (hsPtr, _, _, ()) => hsPtr) (hsShInstallKeysInnerSpec ro)

/-! ## 4. HRR, ServerHello, EncryptedExtensions, Cert, CertVerify, & ServerFinished (`#13`–`#31`) -/

/-- Specification of `hs_extract_hrr_cookie(hs, in, in_len)` (`tls13_client.cc:150-380`). -/
def hsExtractHrrCookieSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (msg : List UInt8) (R : Mem 64 → Prop),
      msg.length = inLen.toNat ∧ 42 ≤ msg.length ∧ hrrCookieExtsWellFramed msg = true ∧
      (Eq (hs.At hsPtr) ⋆ R) m ∧ FrameBytesReadable ro m R inPtr msg ∧
      let hs0 := (hs.set_hrr_cookie_len 0#16).set_hrr_had_cookie 0#8
      match extractHrrCookiePure msg with
      | none =>
        ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
          hs' = { hs0 with hrr_cookie := hs'.hrr_cookie } →
          (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
      | some none =>
        ∀ m', (Eq (hs0.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'
      | some (some ck) =>
        let hs' :=
          ((hs0.set_hrr_cookie (c0ArrSetPrefix hs0.hrr_cookie ck)).set_hrr_cookie_len
            (BitVec.ofNat 16 ck.length)).set_hrr_had_cookie 1#8
        ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `hs_sh_handle_hrr_inner(hs, cipher, group, ks_len, in, in_len)`
(`tls13_client.cc:184-362`): enforces single-HRR (`-10`), cookie extraction & dual X25519/P-256 +
cookie-only policy (`-47`), initializes transcript hash, applies RFC 8446 §4.4.1 `update_for_hrr`
+ HRR transcript update, and sets `state := 2, wait := 3, hrr_received := 1`. -/
def hsShHandleHrrInnerSpec (ro : RoState) :
    Spec [i64, i16, i16, i64, i64, i64] [i32] :=
  fun (hsPtr, cipher, group, ksLen, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (msg : List UInt8) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ msg.length = inLen.toNat ∧ 42 ≤ msg.length ∧
      (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m ∧
      TrFrameBytesReadable ro m R inPtr msg ∧
      if hs.state = 2#32 ∨ hs.hrr_received ≠ 0#8 then Q (-10#32, ()) m
      else
        hrrCookieExtsWellFramed msg = true ∧
        let hs0 := (hs.set_hrr_cookie_len 0#16).set_hrr_had_cookie 0#8
        match extractHrrCookiePure msg with
        | none =>
          ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
            hs' = { hs0 with hrr_cookie := hs'.hrr_cookie } →
            (HsWithTranscriptMem ro hsPtr hs' bt cid? ⋆ R) m' → Q (-47#32, ()) m'
        | some ckOpt =>
          let hsCk :=
            match ckOpt with
            | none => hs0
            | some ck =>
              ((hs0.set_hrr_cookie (c0ArrSetPrefix hs0.hrr_cookie ck)).set_hrr_cookie_len
                (BitVec.ofNat 16 ck.length)).set_hrr_had_cookie 1#8
          let ch1Grp : BitVec 16 :=
            if hs.selected_group ≠ 0#16 then hs.selected_group else 0x001d#16
          let policyBad : Bool :=
            if group == 0#16 then ckOpt.isNone
            else ksLen != 0#64 || (group != 0x001d#16 && group != 0x0017#16) ||
              (hs.ch1_sent != 0#8 && group == ch1Grp)
          if policyBad then
            ∀ m', (HsWithTranscriptMem ro hsPtr hsCk bt cid? ⋆ R) m' → Q (-47#32, ()) m'
          else
            let hsMeta : SSL_HANDSHAKE :=
              { hsCk with
                hrr_group := group
                selected_group := if group = 0#16 then hsCk.selected_group else group
                cipher_id := cipher
                hash_len := if cipher = 0x1302#16 then 48#8 else 32#8
                key_len := if cipher = 0x1301#16 then 16#8 else 32#8
                hrr_received := 1#8 }
            match cipherIdToCipher? cipher with
            | none =>
              ∀ m', (HsWithTranscriptMem ro hsPtr hsMeta bt cid? ⋆ R) m' → Q (-80#32, ()) m'
            | some c =>
              (bt.err = false → EvpMdRo ro) ∧
              if bt.err = true ∨ (bt.md?.isSome = true ∧ cid? ≠ some c) then
                ∀ m', (HsWithTranscriptMem ro hsPtr hsMeta bt cid? ⋆ R) m' → Q (-80#32, ()) m'
              else
                EvpMdRo ro ∧
                (bt.md?.isSome = true → hs.transcript.buffer = 0#64 ∨ bt.buffer.length = 0) ∧
                let bt1 :=
                  if bt.md?.isSome then bt else (bt.initHash (UInt16.ofBitVec cipher)).2
                let bt2 := bt1.updateForHrr.2
                let bt3 := (bt2.update msg).2
                bt.buffer.length < maxHashMsgBytes c.hash ∧
                bt2.hashedMsgs.length + msg.length < maxHashMsgBytes c.hash ∧
                let trBufZero : Mem 64 → Prop :=
                  match bt.md? with
                  | none =>
                    Eq ((List.replicate bt.buffer.length 0).At hs.transcript.buffer) ⋆
                    region (hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length)
                      (bt.bufferCap - bt.buffer.length)
                  | some _ => emp
                ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                  hs' = { hsMeta with
                    transcript := hs'.transcript
                    state := 2#32
                    wait := 3#32 } →
                  (HsWithTranscriptMem ro hsPtr hs' bt3 (some c) ⋆ trBufZero ⋆ R) m' →
                  Q (1#32, ()) m'

/-- Specification of `hs_sh_handle_hrr(hs, cipher, group, ks_len, in, in_len)`: fail-closed
wrapper over `hsShHandleHrrInnerSpec ro`. -/
def hsShHandleHrrSpec (ro : RoState) :
    Spec [i64, i16, i16, i64, i64, i64] [i32] :=
  wrapFailClosedSpec ro (fun (hsPtr, _, _, _, _, _, ()) => hsPtr) (hsShHandleHrrInnerSpec ro)

/-- Deterministic specification of `hs_step_server_hello_inner(hs, in, in_len)`
(`tls13_client.cc:431-661`), covering ALL 3 ciphers, BOTH X25519 and P-256, HRR (incl. post-HRR
`PROTOCOL_VERSION → ILLEGAL_PARAMETER` and HRR cipher-suite lock), session-ID echo, and key
installation via `hsShHandleHrrInnerSpec` / `hsShInstallKeysInnerSpec`. -/
def hsStepServerHelloInnerSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q X =>
    if inLen.toNat < 42 then Q (-50#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
        (msg : List UInt8) (R : Mem 64 → Prop),
        HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ HrrRandomRo ro ∧
        msg.length = inLen.toNat ∧
        (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m ∧
        FrameBytesReadable ro m R inPtr msg ∧
        let body := msg.drop 4
        match parseTls13ShRawPure body with
        | .error (al, st) =>
          let hs1 :=
            if st.peerKsPrefix.isEmpty then hs
            else hs.set_peer_pubkey (c0ArrSetPrefix hs.peer_pubkey st.peerKsPrefix)
          let effAl : UInt8 :=
            if hs.state == 2#32 && al == sslAdProtocolVersion then sslAdIllegalParameter else al
          ∀ m', (HsWithTranscriptMem ro hsPtr hs1 bt cid? ⋆ R) m' →
            Q (-BitVec.ofNat 32 effAl.toNat, ()) m'
        | .ok res =>
          let hs1 :=
            if res.peerKsPrefix.isEmpty then hs
            else hs.set_peer_pubkey (c0ArrSetPrefix hs.peer_pubkey res.peerKsPrefix)
          match cipherIdToCipher? res.cipher with
          | none =>
            ∀ m', (HsWithTranscriptMem ro hsPtr hs1 bt cid? ⋆ R) m' → Q (-47#32, ()) m'
          | some c =>
            let sidLen := (msg.getD 38 0).toNat
            if sidLen ≠ hs.legacy_session_id_len.toNat ∨
               (0 < sidLen ∧ (msg.drop 39).take sidLen ≠
                 (c0ArrToByteList hs.legacy_session_id).take sidLen) then
              ∀ m', (HsWithTranscriptMem ro hsPtr hs1 bt cid? ⋆ R) m' → Q (-47#32, ()) m'
            else
              let srvRand := (msg.drop 6).take 32
              let hs2 := hs1.set_server_random
                (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 srvRand)
              if srvRand = kHelloRetryRequest then
                ∀ m1, (HsWithTranscriptMem ro hsPtr hs2 bt cid? ⋆ R) m1 →
                  hsShHandleHrrInnerSpec ro
                    (hsPtr, res.cipher, res.group, BitVec.ofNat 64 res.ksLen, inPtr, inLen, ())
                    m1 Q X
              else if hs.state = 2#32 ∧ res.cipher ≠ hs.cipher_id then
                ∀ m', (HsWithTranscriptMem ro hsPtr hs2 bt cid? ⋆ R) m' → Q (-47#32, ()) m'
              else
                let wantGrp : BitVec 16 :=
                  if hs.selected_group ≠ 0#16 then hs.selected_group else 0x001d#16
                if res.group ≠ wantGrp then
                  ∀ m', (HsWithTranscriptMem ro hsPtr hs2 bt cid? ⋆ R) m' → Q (-47#32, ()) m'
                else if res.group = 0x0017#16 then
                  if res.ksLen ≠ 65 then
                    ∀ m', (HsWithTranscriptMem ro hsPtr hs2 bt cid? ⋆ R) m' → Q (-47#32, ()) m'
                  else match extractShP256KsPure body with
                  | none =>
                    ∀ m', (HsWithTranscriptMem ro hsPtr hs2 bt cid? ⋆ R) m' → Q (-50#32, ()) m'
                  | some pk65 =>
                    let hs3 : SSL_HANDSHAKE :=
                      { hs2 with
                        peer_ecdhe_p256 := c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pk65
                        cipher_id := res.cipher
                        hash_len := BitVec.ofNat 8 c.hash.digestLen
                        key_len := BitVec.ofNat 8 c.keyLen
                        selected_group := res.group }
                    if hs.state = 0#32 then
                      (bt.err = false → EvpMdRo ro) ∧
                      if bt.err = true ∨ (bt.md?.isSome = true ∧ cid? ≠ some c) then
                        ∀ m', (HsWithTranscriptMem ro hsPtr hs3 bt cid? ⋆ R) m' → Q (-80#32, ()) m'
                      else
                        EvpMdRo ro ∧ bt.buffer.length < maxHashMsgBytes c.hash ∧
                        let bt1 :=
                          if bt.md?.isSome then bt
                          else (bt.initHash (UInt16.ofBitVec res.cipher)).2
                        let trBufZero : Mem 64 → Prop :=
                          match bt.md? with
                          | none =>
                            Eq ((List.replicate bt.buffer.length 0).At hs.transcript.buffer) ⋆
                            region (hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length)
                              (bt.bufferCap - bt.buffer.length)
                          | some _ => emp
                        ∀ (hs4 : SSL_HANDSHAKE) (m1 : Mem 64),
                          hs4 = hs3.set_transcript hs4.transcript →
                          (HsWithTranscriptMem ro hsPtr hs4 bt1 (some c) ⋆ trBufZero ⋆ R) m1 →
                          hsShInstallKeysInnerSpec ro (hsPtr, inPtr, inLen, ()) m1 Q X
                    else
                      ∀ m1, (HsWithTranscriptMem ro hsPtr hs3 bt cid? ⋆ R) m1 →
                        hsShInstallKeysInnerSpec ro (hsPtr, inPtr, inLen, ()) m1 Q X
                else if res.ksLen ≠ 32 then
                  ∀ m', (HsWithTranscriptMem ro hsPtr hs2 bt cid? ⋆ R) m' → Q (-47#32, ()) m'
                else
                  let hs3 : SSL_HANDSHAKE :=
                    { hs2 with
                      cipher_id := res.cipher
                      hash_len := BitVec.ofNat 8 c.hash.digestLen
                      key_len := BitVec.ofNat 8 c.keyLen
                      selected_group := res.group }
                  if hs.state = 0#32 then
                    (bt.err = false → EvpMdRo ro) ∧
                    if bt.err = true ∨ (bt.md?.isSome = true ∧ cid? ≠ some c) then
                      ∀ m', (HsWithTranscriptMem ro hsPtr hs3 bt cid? ⋆ R) m' → Q (-80#32, ()) m'
                    else
                      EvpMdRo ro ∧ bt.buffer.length < maxHashMsgBytes c.hash ∧
                      let bt1 :=
                        if bt.md?.isSome then bt
                        else (bt.initHash (UInt16.ofBitVec res.cipher)).2
                      let trBufZero : Mem 64 → Prop :=
                        match bt.md? with
                        | none =>
                          Eq ((List.replicate bt.buffer.length 0).At hs.transcript.buffer) ⋆
                          region (hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length)
                            (bt.bufferCap - bt.buffer.length)
                        | some _ => emp
                      ∀ (hs4 : SSL_HANDSHAKE) (m1 : Mem 64),
                        hs4 = hs3.set_transcript hs4.transcript →
                        (HsWithTranscriptMem ro hsPtr hs4 bt1 (some c) ⋆ trBufZero ⋆ R) m1 →
                        hsShInstallKeysInnerSpec ro (hsPtr, inPtr, inLen, ()) m1 Q X
                  else
                    ∀ m1, (HsWithTranscriptMem ro hsPtr hs3 bt cid? ⋆ R) m1 →
                      hsShInstallKeysInnerSpec ro (hsPtr, inPtr, inLen, ()) m1 Q X

/-- Specification of `hs_step_server_hello(hs, in, in_len)`: fail-closed wrapper over
`hsStepServerHelloInnerSpec ro`. -/
def hsStepServerHelloSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  wrapFailClosedSpec ro (fun (hsPtr, _, _, ()) => hsPtr) (hsStepServerHelloInnerSpec ro)

/-- Specification of `hs_alpn_contains(hs, proto, plen)` (`extensions.cc:1485-1499`). -/
def hsAlpnContainsSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, protoPtr, plen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (proto : List UInt8) (R : Mem 64 → Prop),
      hs.alpn_len.toNat ≤ 32 ∧ proto.length = plen.toNat ∧
      (Eq (hs.At hsPtr) ⋆ R) m ∧ BytesReadable ro m protoPtr proto ∧
      Q (if alpnContainsPure (c0ArrToByteList hs.alpn) hs.alpn_len.toNat proto
         then 1#32 else 0#32, ()) m

/-- Deterministic specification of `hs_step_encrypted_ext_inner(hs, in, in_len)`
(`extensions.cc:4690-4755`): validates ALL extensions via `parseEncryptedExtPure`, updates
`TranscriptStructMem` with `in`, sets `state := 4` (`READ_CERTIFICATE_REQUEST`), `wait := 3`, and
returns `1#32`. -/
def hsStepEncryptedExtInnerSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (msg : List UInt8) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ hs.alpn_len.toNat ≤ 32 ∧
      msg.length = inLen.toNat ∧ 4 ≤ msg.length ∧
      (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m ∧
      TrFrameBytesReadable ro m R inPtr msg ∧
      match parseEncryptedExtPure hs.ch_exts_sent_mask (c0ArrToByteList hs.alpn)
          hs.alpn_len.toNat msg with
      | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m
      | .ok () =>
        if bt.err then Q (-80#32, ()) m
        else match bt.md? with
        | some h =>
          bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
          let bt1 := (bt.update msg).2
          ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
            hs' = { hs with transcript := hs'.transcript, state := 4#32, wait := 3#32 } →
            (HsWithTranscriptMem ro hsPtr hs' bt1 cid? ⋆ R) m' →
            Q (1#32, ()) m'
        | none =>
          if bt.bufferCap - bt.buffer.length < msg.length then
            ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
              hs' = hs.set_transcript hs'.transcript →
              (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } none ⋆ R) m' →
              Q (-80#32, ()) m'
          else
            let bt1 := (bt.update msg).2
            ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
              hs' = { hs with transcript := hs'.transcript, state := 4#32, wait := 3#32 } →
              (HsWithTranscriptMem ro hsPtr hs' bt1 none ⋆ R) m' →
              Q (1#32, ()) m'

/-- Specification of `hs_step_encrypted_ext(hs, in, in_len)`: fail-closed wrapper over
`hsStepEncryptedExtInnerSpec ro`. -/
def hsStepEncryptedExtSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  wrapFailClosedSpec ro (fun (hsPtr, _, _, ()) => hsPtr) (hsStepEncryptedExtInnerSpec ro)

/-- Deterministic specification of `hs_parse_cert_request(hs, in, in_len)`
(`tls13_client.cc:767-814`): validates `CertificateRequest` via `parseCertRequestPure`, sets
`cert_request_seen := 1`, updates transcript, and advances `state := 5, wait := 3`. -/
def hsParseCertRequestSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (msg : List UInt8) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ msg.length = inLen.toNat ∧ 4 ≤ msg.length ∧
      (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m ∧
      TrFrameBytesReadable ro m R inPtr msg ∧
      match parseCertRequestPure msg with
      | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m
      | .ok () =>
        let hs1 := hs.set_cert_request_seen 1#8
        if bt.err then
          ∀ m', (HsWithTranscriptMem ro hsPtr hs1 bt cid? ⋆ R) m' → Q (-80#32, ()) m'
        else match bt.md? with
        | some h =>
          bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
          let bt1 := (bt.update msg).2
          ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
            hs' = { hs1 with transcript := hs'.transcript, state := 5#32, wait := 3#32 } →
            (HsWithTranscriptMem ro hsPtr hs' bt1 cid? ⋆ R) m' →
            Q (1#32, ()) m'
        | none =>
          if bt.bufferCap - bt.buffer.length < msg.length then
            ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
              hs' = hs1.set_transcript hs'.transcript →
              (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } none ⋆ R) m' →
              Q (-80#32, ()) m'
          else
            let bt1 := (bt.update msg).2
            ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
              hs' = { hs1 with transcript := hs'.transcript, state := 5#32, wait := 3#32 } →
              (HsWithTranscriptMem ro hsPtr hs' bt1 none ⋆ R) m' →
              Q (1#32, ()) m'

/-- Deterministic specification of `hs_step_cert_inner(hs, in, in_len, mtype)`
(`tls13_client.cc:816-837`):
- dispatches `state = 4 ∧ mtype = 13` to `hsParseCertRequestSpec ro`;
- rejects `mtype ≠ 11` (`-10`) and empty server `Certificate` (`-116`);
- invokes `.callInd hs->x509_method->verify_peer_cert` composing with
  `SslX509.bsslX509VerifyPeerCertSpec ro` (updating `peer_pubkey`, `cert_verified`, `last_alert`),
  updates transcript, and advances `state := 6` (`READ_SERVER_CERTIFICATE_VERIFY`), `wait := 3`. -/
def hsStepCertInnerSpec (ro : RoState) : Spec [i64, i64, i64, i8] [i32] :=
  fun (hsPtr, inPtr, inLen, mtype, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (msg : List UInt8) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ msg.length = inLen.toNat ∧ 4 ≤ msg.length ∧
      (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m ∧
      TrFrameBytesReadable ro m R inPtr msg ∧
      if hs.state = 4#32 ∧ mtype = 13#8 then
        hsParseCertRequestSpec ro (hsPtr, inPtr, inLen, ()) m Q X
      else if mtype ≠ 11#8 then
        Q (-10#32, ()) m
      else if msg.length = 8 ∧ msg.getD 4 0 = 0 ∧ hsReadU24Nat msg 5 = 0 then
        Q (-116#32, ()) m
      else
        X509MethodRo ro hs.x509_method ∧ inPtr + 4#64 ≠ 0#64 ∧
        let hsPre := hs.set_last_alert 50#32
        let body := msg.drop 4
        if body.length < 10 then
          ∀ m', (HsWithTranscriptMem ro hsPtr hsPre bt cid? ⋆ R) m' → Q (-50#32, ()) m'
        else match parseCertMsgBody body with
        | .error al =>
          let hsErr := (hsPre.set_cert_verified 0#8).set_last_alert (BitVec.ofNat 32 al.toNat)
          ∀ m', (HsWithTranscriptMem ro hsPtr hsErr bt cid? ⋆ R) m' →
            Q (-BitVec.ofNat 32 al.toNat, ()) m'
        | .ok entries =>
          if hs.has_trusted_root = 0#8 then
            let hsErr :=
              ((hsPre.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert 48#32
            ∀ m', (HsWithTranscriptMem ro hsPtr hsErr bt cid? ⋆ R) m' → Q (-48#32, ()) m'
          else
            sslX509NullReserved ro m ∧
            (inPtr + 4#64).toNat + body.length < 2 ^ 64 ∧
            match verifyPeerCertChainFull entries (c0ArrToByteList hs.trusted_root_pubkey) with
          | .error al =>
            let hsErr :=
              ((hsPre.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
                (BitVec.ofNat 32 al.toNat)
            ∀ m', (HsWithTranscriptMem ro hsPtr hsErr bt cid? ⋆ R) m' →
              Q (-BitVec.ofNat 32 al.toNat, ()) m'
          | .ok leafPk =>
            let hsOk :=
              ((hsPre.set_peer_pubkey
                (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 leafPk)).set_last_alert
                0#32).set_cert_verified 1#8
            if bt.err then
              ∀ m', (HsWithTranscriptMem ro hsPtr hsOk bt cid? ⋆ R) m' → Q (-80#32, ()) m'
            else match bt.md? with
            | some h =>
              bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
              let bt1 := (bt.update msg).2
              ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                hs' = { hsOk with transcript := hs'.transcript, state := 6#32, wait := 3#32 } →
                (HsWithTranscriptMem ro hsPtr hs' bt1 cid? ⋆ R) m' →
                Q (1#32, ()) m'
            | none =>
              if bt.bufferCap - bt.buffer.length < msg.length then
                ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                  hs' = hsOk.set_transcript hs'.transcript →
                  (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } none ⋆ R) m' →
                  Q (-80#32, ()) m'
              else
                let bt1 := (bt.update msg).2
                ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                  hs' = { hsOk with transcript := hs'.transcript, state := 6#32, wait := 3#32 } →
                  (HsWithTranscriptMem ro hsPtr hs' bt1 none ⋆ R) m' →
                  Q (1#32, ()) m'

/-- Specification of `hs_step_cert(hs, in, in_len, mtype)`: fail-closed wrapper over
`hsStepCertInnerSpec ro`. -/
def hsStepCertSpec (ro : RoState) : Spec [i64, i64, i64, i8] [i32] :=
  wrapFailClosedSpec ro (fun (hsPtr, _, _, _, ()) => hsPtr) (hsStepCertInnerSpec ro)

/-- Deterministic specification of `hs_step_cert_verify_inner(hs, in, in_len)`
(`tls13_client.cc:838-878`): checks `cert_verified ≠ 0` (`-10`), framing (`-50`), Ed25519
signature algorithm `0x0807` (`-47`), 64-byte signature length (`-51`), builds exact
`certVerifySigInput true th`, verifies with real RFC 8032 `ed25519VerifySpec` (`false → -51`,
wiping stack `sig_input[146]`), sets `negotiated_sig_alg := 0x0807`, updates transcript, and
advances `state := 7` (`READ_SERVER_FINISHED`), `wait := 3`. -/
def hsStepCertVerifyInnerSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (msg : List UInt8) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ msg.length = inLen.toNat ∧ 4 ≤ msg.length ∧
      (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m ∧
      TrFrameBytesReadable ro m R inPtr msg ∧
      let blen := msg.length - 4
      if hs.cert_verified = 0#8 then Q (-10#32, ()) m
      else if blen < 4 then Q (-50#32, ()) m
      else
        let sigAlg := hsReadU16At msg 4
        let sigLen := hsReadU16Nat msg 6
        if 4 + sigLen ≠ blen then Q (-50#32, ()) m
        else if sigAlg ≠ 0x0807#16 then Q (-47#32, ()) m
        else if sigLen ≠ 64 then Q (-51#32, ()) m
        else match bt.getHash with
        | none => Q (-80#32, ()) m
        | some th =>
          ∃ h : Tls13Hash,
            bt.md? = some h ∧ inPtr + 8#64 ≠ 0#64 ∧
            let sigInput := certVerifySigInput true th
            let sig64 := (msg.drop 8).take 64
            if !ed25519VerifySpec (c0ArrToByteList hs.peer_pubkey) sigInput sig64 then
              Q (-51#32, ()) m
            else
              bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
              let hs1 := hs.set_negotiated_sig_alg 0x0807#16
              let bt1 := (bt.update msg).2
              ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                hs' = { hs1 with transcript := hs'.transcript, state := 7#32, wait := 3#32 } →
                (HsWithTranscriptMem ro hsPtr hs' bt1 cid? ⋆ R) m' →
                Q (1#32, ()) m'

/-- Specification of `hs_step_cert_verify(hs, in, in_len)`: fail-closed wrapper over
`hsStepCertVerifyInnerSpec ro`. -/
def hsStepCertVerifySpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  wrapFailClosedSpec ro (fun (hsPtr, _, _, ()) => hsPtr) (hsStepCertVerifyInnerSpec ro)

/-- Empty client `Certificate` handshake message `[11, 0, 0, 4, 0, 0, 0, 0]` emitted when
`cert_request_seen ≠ 0`. -/
def emptyClientCertMsg : List UInt8 :=
  [11, 0, 0, 4, 0, 0, 0, 0]

/-- Deterministic specification of `hs_sf_derive_app(hs, out, out_len)` (`tls13_client.cc:879-961`):
advances key schedule by `0^hlen`, derives application secrets (`ksDeriveApplication`), optionally
emits `emptyClientCertMsg` (`8` B) updating transcript, computes and emits ClientFinished
`[20, 0, 0, hlen] ++ cliMac` into `out[0..*out_len)`, saves `cliMac` in `expected_verify_data`,
and updates transcript through ClientFinished. -/
def hsSfDeriveAppSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧
      let hsZ := hs.set_expected_verify_data (c0ArrZero 48)
      match cipherIdToCipher? hs.cipher_id with
      | none =>
        (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m ∧
        ∀ m', (HsWithTranscriptMem ro hsPtr hsZ bt cid? ⋆ R) m' → Q (-80#32, ()) m'
      | some c =>
        let h := c.hash
        let hlen := h.digestLen
        let finOff : Nat := if hs.cert_request_seen ≠ 0#8 then 8 else 0
        let totalOut : Nat := finOff + 4 + hlen
        hs.hash_len = BitVec.ofNat 8 hlen ∧
        (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆
          region outPtr totalOut ⋆ region outLenPtr 8 ⋆ R) m ∧
        let ksMaster := Spec.ksAdvance (hsToKsState c hsZ) (List.replicate hlen 0)
        let hsAdv := hsZ.set_secret (c0ArrSetPrefix hsZ.secret ksMaster.secret)
        match bt.getHash with
        | none =>
          ∀ m',
            (HsWithTranscriptMem ro hsPtr hsAdv bt cid? ⋆
              region outPtr totalOut ⋆ region outLenPtr 8 ⋆ R) m' →
            Q (-80#32, ()) m'
        | some th =>
          bt.md? = some h ∧
          bt.hashedMsgs.length + totalOut < maxHashMsgBytes h ∧
          let ksApp := Spec.ksDeriveApplication ksMaster th
          let bt1 :=
            if hs.cert_request_seen ≠ 0#8 then (bt.update emptyClientCertMsg).2 else bt
          let cliMac := Spec.ksFinishedMac ksApp false (h.hash bt1.hashedMsgs)
          let cliFinMsg : List UInt8 := [20, 0, 0, UInt8.ofNat hlen] ++ cliMac
          let outFlight : List UInt8 :=
            (if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []) ++ cliFinMsg
          let bt2 := (bt1.update cliFinMsg).2
          ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
            hs' = { hsAdv with
              transcript := hs'.transcript
              client_traffic_secret_0 :=
                c0ArrSetPrefix hsAdv.client_traffic_secret_0 ksApp.clientTrafficSecret0
              server_traffic_secret_0 :=
                c0ArrSetPrefix hsAdv.server_traffic_secret_0 ksApp.serverTrafficSecret0
              exporter_secret := c0ArrSetPrefix hsAdv.exporter_secret ksApp.exporterSecret
              expected_verify_data := c0ArrSetPrefix hsAdv.expected_verify_data cliMac } →
            (HsWithTranscriptMem ro hsPtr hs' bt2 cid? ⋆
              Eq (outFlight.At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 totalOut) ⋆ R) m' →
            Q (1#32, ()) m'

/-- Specification of `hs_sf_set_read(hs)`: installs application `read_aead` & `read_traffic_secret`
from `server_traffic_secret_0`. -/
def hsSfSetReadSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ ProtocolMethodRo ro hs.method ∧
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      match cipherIdToCipher? hs.cipher_id with
      | none => Q (-80#32, ()) m
      | some c =>
        hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧ EvpAeadCipherRo ro c ∧
        let sap := (c0ArrToByteList hs.server_traffic_secret_0).take c.hash.digestLen
        if hs.key_len.toNat ≠ c.keyLen then
          let hsErr :=
            if hs.key_len = 16#8 ∨ hs.key_len = 32#8 then
              hs.set_read_aead (zeroSslAeadCtx hs.read_aead.ctx._pad0)
            else hs
          ∀ m', (Eq (hsErr.At hsPtr) ⋆ R) m' → Q (-80#32, ()) m'
        else
          let rdKeys := Tls13.deriveTrafficKeys c sap
          ∀ (rdActx' : SSL_AEAD_CTX) (m' : Mem 64),
            SslAeadCtxInv ro rdActx' c rdKeys 0 →
            rdActx'.ctx._pad0 = hs.read_aead.ctx._pad0 →
            rdActx'._pad0 = 0#32 →
            let hs' :=
              (hs.set_read_aead rdActx').set_read_traffic_secret
                (c0ArrSetPrefix hs.read_traffic_secret sap)
            (Eq (hs'.At hsPtr) ⋆ R) m' →
            Q (1#32, ()) m'

/-- Specification of `hs_sf_set_write(hs)`: installs application `write_aead` &
`write_traffic_secret` from `client_traffic_secret_0`, sets `state := 14` (`DONE`), `wait := 1`
(`OK`), and returns `1#32`. -/
def hsSfSetWriteSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ ProtocolMethodRo ro hs.method ∧
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      match cipherIdToCipher? hs.cipher_id with
      | none => Q (-80#32, ()) m
      | some c =>
        hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧ EvpAeadCipherRo ro c ∧
        let cap := (c0ArrToByteList hs.client_traffic_secret_0).take c.hash.digestLen
        if hs.key_len.toNat ≠ c.keyLen then
          let hsErr :=
            if hs.key_len = 16#8 ∨ hs.key_len = 32#8 then
              hs.set_write_aead (zeroSslAeadCtx hs.write_aead.ctx._pad0)
            else hs
          ∀ m', (Eq (hsErr.At hsPtr) ⋆ R) m' → Q (-80#32, ()) m'
        else
          let wrKeys := Tls13.deriveTrafficKeys c cap
          ∀ (wrActx' : SSL_AEAD_CTX) (m' : Mem 64),
            SslAeadCtxInv ro wrActx' c wrKeys 0 →
            wrActx'.ctx._pad0 = hs.write_aead.ctx._pad0 →
            wrActx'._pad0 = 0#32 →
            let hs' :=
              (((hs.set_write_aead wrActx').set_write_traffic_secret
                (c0ArrSetPrefix hs.write_traffic_secret cap)).set_state 14#32).set_wait 1#32
            (Eq (hs'.At hsPtr) ⋆ R) m' →
            Q (1#32, ()) m'

/-- Specification of `hs_sf_install_app(hs, out, out_len)` (`tls13_client.cc:879-961`):
composes `hs_sf_derive_app → bssl_tls13_derive_resumption_secret → hs_sf_set_read →
hs_sf_set_write`. -/
def hsSfInstallAppSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, outPtr, outLenPtr, ()) m Q X =>
    hsSfDeriveAppSpec ro (hsPtr, outPtr, outLenPtr, ()) m
      (fun (rc1, ()) m1 =>
        if rc1 ≠ 1#32 then Q (rc1, ()) m1
        else
          bsslTls13DeriveResumptionSecretSpec ro (hsPtr, ()) m1
            (fun (resOk, ()) m2 =>
              if resOk = 0#32 then Q (-80#32, ()) m2
              else
                hsSfSetReadSpec ro (hsPtr, ()) m2
                  (fun (rc2, ()) m3 =>
                    if rc2 ≠ 1#32 then Q (rc2, ()) m3
                    else hsSfSetWriteSpec ro (hsPtr, ()) m3 Q X)
                  X)
            X)
      X

/-- Deterministic specification of `hs_step_server_finished_inner(hs, in, in_len, out, out_len)`
(`tls13_client.cc:879-961`): checks `in_len - 4 = hash_len` (`-50`), verifies ServerFinished MAC
in constant time against `Spec.ksFinishedMac` (`-51` on mismatch, wiping stack `exp_mac[48]`),
sets `finished_verified := 1`, updates transcript with `in`, and runs `hsSfInstallAppSpec ro`. -/
def hsStepServerFinishedInnerSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (msg : List UInt8) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ msg.length = inLen.toNat ∧ 4 ≤ msg.length ∧
      (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m ∧
      TrFrameBytesReadable ro m R inPtr msg ∧
      let hlen := hs.hash_len.toNat
      if msg.length - 4 ≠ hlen then Q (-50#32, ()) m
      else match cipherIdToCipher? hs.cipher_id with
      | none => Q (-80#32, ()) m
      | some c =>
        hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
        match bt.getHash with
        | none => Q (-80#32, ()) m
        | some th =>
          bt.md? = some c.hash ∧
          let expMac := Spec.ksFinishedMac (hsToKsState c hs) true th
          if (msg.drop 4).take hlen ≠ expMac then Q (-51#32, ()) m
          else
            bt.hashedMsgs.length + msg.length < maxHashMsgBytes c.hash ∧
            let hs1 := hs.set_finished_verified 1#8
            let bt1 := (bt.update msg).2
            ∀ (hs2 : SSL_HANDSHAKE) (m1 : Mem 64),
              hs2.transcript.buffer = hs.transcript.buffer →
              hs2 = hs1.set_transcript hs2.transcript →
              (HsWithTranscriptMem ro hsPtr hs2 bt1 cid? ⋆ R) m1 →
              hsSfInstallAppSpec ro (hsPtr, outPtr, outLenPtr, ()) m1 Q X

/-- Specification of `hs_step_server_finished(hs, in, in_len, out, out_len)`: zeroes `*out_len`
and invokes `bssl_tls13_fail_closed` on `rc < 0`. -/
def hsStepServerFinishedSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X =>
    hsStepServerFinishedInnerSpec ro (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m
      (fun (rc, ()) m1 =>
        if rc.toInt < 0 then
          ∃ R_ol : Mem 64 → Prop,
            (region outLenPtr 8 ⋆ R_ol) m1 ∧
            ∀ m2, (cell64 outLenPtr 0#64 ⋆ R_ol) m2 →
              bsslTls13FailClosedSpec ro (hsPtr, -rc, ()) m2 (fun () m3 => Q (rc, ()) m3) X
        else Q (rc, ()) m1)
      X

/-! ## 5. Top-Level Unified Client FSM Step, Flight Check, & Method Getter (`#32`–`#34`) -/

/-- Unified specification of `bssl_tls13_client_step(hs, in, in_len, out, out_len)`
(`tls13_client.cc:1114-1178`) covering ALL handshake states in one canonical contract:
- `dead ≠ 0 ∨ state = 255`: zeroes `*out_len`, sets `wait := 0`, returns `-80` (absorbing dead);
- `state = 14` (`DONE`): zeroes `*out_len`, sets `wait := 1`, returns `1`;
- `in_len < 4 ∨ 4 + u24(in[1..4)) ≠ in_len`: fails closed with `bsslTls13FailEmitSpec ro` (`50`);
- `state ∈ {0, 2}`: requires `mtype = 2` (`-10`) and runs `hsStepServerHelloInnerSpec ro`;
- `state = 3`: requires `mtype = 8` (`-10`) and runs `hsStepEncryptedExtInnerSpec ro`;
- `state ∈ {4, 5}`: runs `hsStepCertInnerSpec ro`;
- `state = 6`: requires `mtype = 15` (`-10`) and runs `hsStepCertVerifyInnerSpec ro`;
- `state = 7`: requires `mtype = 20` (`-10`) and runs `hsStepServerFinishedInnerSpec ro`;
- any other invalid state: fails closed with `bsslTls13FailEmitSpec ro` (`80`);
- any inner step returning `rc < 0`: invokes `bsslTls13FailEmitSpec ro` with `allow_plain =
  (state ∈ {0, 2}) ? 1 : 0`. -/
def bsslTls13ClientStepSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m ∧
      ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
        if hs.dead ≠ 0#8 ∨ hs.state = 255#32 then
          ∀ m2, (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 →
            Q (-80#32, ()) m2
        else if hs.state = 14#32 then
          ∀ m2, (Eq ((hs.set_wait 1#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 →
            Q (1#32, ()) m2
        else
          let allowPlain : BitVec 8 :=
            if hs.state = 0#32 ∨ hs.state = 2#32 then 1#8 else 0#8
          if inLen.toNat < 4 then
            bsslTls13FailEmitSpec ro (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
          else
            ∃ msg : List UInt8,
              msg.length = inLen.toNat ∧ BytesReadable ro m1 inPtr msg ∧
              if 4 + hsReadU24Nat msg 1 ≠ inLen.toNat then
                bsslTls13FailEmitSpec ro (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
              else
                let mtype := msg.getD 0 0
                let onInner : Post [i32] := fun (rc, ()) m2 =>
                  if rc.toInt < 0 then
                    bsslTls13FailEmitSpec ro
                      (hsPtr, -rc, outPtr, outLenPtr, allowPlain, ()) m2 Q X
                  else Q (rc, ()) m2
                if hs.state = 0#32 ∨ hs.state = 2#32 then
                  if mtype ≠ tls3MtServerHello then
                    bsslTls13FailEmitSpec ro
                      (hsPtr, 10#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
                  else
                    hsStepServerHelloInnerSpec ro (hsPtr, inPtr, inLen, ()) m1 onInner X
                else if hs.state = 3#32 then
                  if mtype ≠ tls3MtEncryptedExtensions then
                    bsslTls13FailEmitSpec ro (hsPtr, 10#32, outPtr, outLenPtr, 0#8, ()) m1 Q X
                  else
                    hsStepEncryptedExtInnerSpec ro (hsPtr, inPtr, inLen, ()) m1 onInner X
                else if hs.state = 4#32 ∨ hs.state = 5#32 then
                  hsStepCertInnerSpec ro (hsPtr, inPtr, inLen, mtype.toBitVec, ()) m1 onInner X
                else if hs.state = 6#32 then
                  if mtype ≠ tls3MtCertificateVerify then
                    bsslTls13FailEmitSpec ro (hsPtr, 10#32, outPtr, outLenPtr, 0#8, ()) m1 Q X
                  else
                    hsStepCertVerifyInnerSpec ro (hsPtr, inPtr, inLen, ()) m1 onInner X
                else if hs.state = 7#32 then
                  if mtype ≠ tls3MtFinished then
                    bsslTls13FailEmitSpec ro (hsPtr, 10#32, outPtr, outLenPtr, 0#8, ()) m1 Q X
                  else
                    hsStepServerFinishedInnerSpec ro
                      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m1 onInner X
                else
                  bsslTls13FailEmitSpec ro (hsPtr, 80#32, outPtr, outLenPtr, 0#8, ()) m1 Q X

/-- Specification of `bssl_tls13_expect_flight(hs)` (`tls13_client.cc:1114-1178`):
returns `1#32` iff `hs->dead == 0`, else `0#32`, without modifying memory. -/
def bsslTls13ExpectFlightSpec : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      Q (if hs.dead = 0#8 then 1#32 else 0#32, ()) m

/-- Specification of `bssl_tls13_protocol_method()` (`tls13_client.cc:1114-1178`):
resolves `.data.rel.ro` symbol `"k_bssl_tls13_method__ro_bytes"`. -/
def bsslTls13ProtocolMethodSpec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_bssl_tls13_method__ro_bytes"

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
