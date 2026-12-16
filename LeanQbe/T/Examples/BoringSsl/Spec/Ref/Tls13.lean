/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule

/-!
# BoringSSL TLS 1.3 Wire Codecs & Handshake State Machines (`Spec.Ref.Tls13`)

Pure `[P-Spec]` specification of `ssl/tls13_client.cc`, `ssl/tls13_server.cc`, and
`ssl/tls13_both.cc` (`certVerifySigInput`, `ParsedServerHello`, `buildClientHelloMsg`,
`tls13ClientStep`, `tls13ServerStep`, `tls13PostHandshakeStep`) (`0` theorems, `0` `meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

@[expose] public section

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref

/-! ## 1. Wire Codecs & Parsed Messages -/

/-- RFC 8446 §4.4.3 single-NUL `CertificateVerify` signature input (`tls13_both.cc:59-103`):
`64 * 0x20 || "TLS 1.3, server CertificateVerify" (33B) || 0x00 (1B) || transcriptHash`. -/
def certVerifySigInput (isServer : Bool) (transcriptHash : List UInt8) : List UInt8 :=
  let prefix64 := List.replicate 64 (0x20 : UInt8)
  let ctxStr :=
    if isServer then "TLS 1.3, server CertificateVerify"
    else "TLS 1.3, client CertificateVerify"
  prefix64 ++ CbsCbb.asciiBytes ctxStr ++ [0x00] ++ transcriptHash

/-- Parsed `ServerHello` body matching `parse_server_hello_tls13` (`tls13_client.cc:108-134`). -/
structure ParsedServerHello where
  random : List UInt8
  sessionId : List UInt8
  cipherId : UInt16
  supportedVersion : UInt16
  keyShareGroup : UInt16
  keyShareBytes : List UInt8
  isHrr : Bool
  deriving DecidableEq, Repr

/-- Build minimal canonical TLS 1.3 `ClientHello` handshake message (4B header + body). -/
def buildClientHelloMsg (clientRandom sessionId : List UInt8)
    (cipherIds : List UInt16) (groupId : UInt16) (keyShare : List UInt8) : List UInt8 :=
  let cipherBytes := cipherIds.flatMap fun cid => encodeU16BE cid.toNat
  let ksEntry := encodeU16BE groupId.toNat ++ encodeU16BE keyShare.length ++ keyShare
  let extSv := encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE tls13Version.toNat
  let extSg := encodeU16BE 0x000a ++ encodeU16BE 4 ++ encodeU16BE 2 ++ encodeU16BE groupId.toNat
  let extKs := encodeU16BE 0x0033 ++ encodeU16BE (2 + ksEntry.length) ++
    encodeU16BE ksEntry.length ++ ksEntry
  let exts := extSv ++ extSg ++ extKs
  let body := encodeU16BE ssl3VersionTls12.toNat ++ clientRandom ++
    [UInt8.ofNat sessionId.length] ++
    sessionId ++ encodeU16BE cipherBytes.length ++ cipherBytes ++ [1, 0] ++
    encodeU16BE exts.length ++ exts
  [tls3MtClientHello] ++ encodeU24BE body.length ++ body

/-! ## 2. Client Handshake State Machine (`ssl/tls13_client.cc`) -/

/-- Pure `SSL_HANDSHAKE` state for the BoringSSL TLS 1.3 client state machine. -/
structure HandshakeSpecState where
  hsState : ClientHsState
  wait : SslHsWait
  lastAlert : UInt8
  hrrSeen : Bool
  certRequest : Bool
  ccsCount : Nat
  keyUpdateCount : Nat
  cipher? : Option Tls13Cipher
  offeredSessionId : List UInt8
  peerPubkey : List UInt8
  transcript : BoringTranscript
  ks : Option Tls13KsState
  deriving DecidableEq, Repr

/-- Transition to absorbing `hsDead` state with alert and CT secret wipe. -/
def failClosed (st : HandshakeSpecState) (alert : UInt8) : HandshakeSpecState :=
  { st with
    hsState := .hsDead
    wait := .hsError
    lastAlert := alert
    ks := st.ks.map zeroizeKs }

/-- Client handshake events delivered to the state machine. -/
inductive ClientHsEvent
  | serverHello (raw : List UInt8) (sh : ParsedServerHello) (sharedSecret : List UInt8)
  | encryptedExtensions (raw : List UInt8)
  | certificateRequest (raw : List UInt8)
  | certificate (raw leafPubkey : List UInt8) (x509Ok : Bool)
  | certificateVerify (raw : List UInt8) (sigOk : Bool)
  | serverFinished (raw verifyData : List UInt8)
  | completeSecondFlight
  deriving DecidableEq, Repr

/-- Exact `tls13_client.cc` state transition step preserving absorbing `hsDead`. -/
def tls13ClientStep (st : HandshakeSpecState) (ev : ClientHsEvent) : HandshakeSpecState :=
  if st.hsState == .hsDead then st
  else match st.hsState, ev with
  | .readHelloRetryRequest, .serverHello raw sh shared =>
    match cipherFromId? sh.cipherId with
    | none => failClosed st sslAdIllegalParameter
    | some c =>
      if sh.sessionId != st.offeredSessionId then failClosed st sslAdDecodeError
      else if sh.supportedVersion != tls13Version then failClosed st sslAdIllegalParameter
      else if hasTls13DowngradeSentinel sh.random then failClosed st sslAdIllegalParameter
      else if sh.isHrr then
        let tr0 := st.transcript.initHash c.hash
        match tr0.updateForHrr with
        | none => failClosed st sslAdInternalError
        | some tr1 =>
          { st with
            hsState := .sendSecondClientHello
            wait := .hsOk
            hrrSeen := true
            cipher? := some c
            transcript := tr1.update raw }
      else
        let tr1 := (st.transcript.initHash c.hash).update raw
        let ks0 := ksInit c none
        let ks1 := ksAdvance ks0 shared
        match tr1.getHash with
        | none => failClosed st sslAdInternalError
        | some hsh =>
          { st with
            hsState := .readEncryptedExtensions
            wait := .hsOk
            cipher? := some c
            transcript := tr1
            ks := some (ksDeriveHandshake ks1 hsh) }
  | .sendSecondClientHello, .serverHello raw sh shared =>
    if sh.isHrr then failClosed st sslAdUnexpectedMessage
    else match st.cipher?, cipherFromId? sh.cipherId with
    | some c0, some c =>
      if c0 != c then failClosed st sslAdIllegalParameter
      else if sh.supportedVersion != tls13Version then failClosed st sslAdIllegalParameter
      else if hasTls13DowngradeSentinel sh.random then failClosed st sslAdIllegalParameter
      else
        let tr1 := st.transcript.update raw
        let ks1 := ksAdvance (ksInit c none) shared
        match tr1.getHash with
        | none => failClosed st sslAdInternalError
        | some hsh =>
          { st with
            hsState := .readEncryptedExtensions
            wait := .hsOk
            transcript := tr1
            ks := some (ksDeriveHandshake ks1 hsh) }
    | _, _ => failClosed st sslAdIllegalParameter
  | .readEncryptedExtensions, .encryptedExtensions raw =>
    { st with hsState := .readCertificateRequest, transcript := st.transcript.update raw }
  | .readCertificateRequest, .certificateRequest raw =>
    { st with
      hsState := .readServerCertificate
      certRequest := true
      transcript := st.transcript.update raw }
  | .readCertificateRequest, .certificate raw leafPk x509Ok =>
    if !x509Ok || leafPk.isEmpty then failClosed st sslAdBadCertificate
    else
      { st with
        hsState := .readServerCertificateVerify
        peerPubkey := leafPk
        transcript := st.transcript.update raw }
  | .readServerCertificate, .certificate raw leafPk x509Ok =>
    if !x509Ok || leafPk.isEmpty then failClosed st sslAdBadCertificate
    else
      { st with
        hsState := .readServerCertificateVerify
        peerPubkey := leafPk
        transcript := st.transcript.update raw }
  | .readServerCertificateVerify, .certificateVerify raw sigOk =>
    if !sigOk then failClosed st sslAdDecryptError
    else { st with hsState := .readServerFinished, transcript := st.transcript.update raw }
  | .readServerFinished, .serverFinished raw verifyData =>
    match st.cipher?, st.ks, st.transcript.getHash with
    | some c, some ks, some th =>
      let finKey := hkdfExpandLabel c.hash ks.serverHsSecret labelFinished [] c.hash.digestLen
      let expected := tls13FinishedVerifyData c.hash finKey th
      if verifyData != expected then failClosed st sslAdDecryptError
      else
        let tr1 := st.transcript.update raw
        match tr1.getHash with
        | none => failClosed st sslAdInternalError
        | some chSfHash =>
          let z := List.replicate c.hash.digestLen 0
          let ksMaster := ksAdvance ks z
          let ksApp := ksDeriveApplication ksMaster chSfHash
          { st with
            hsState := .completeSecondFlight
            transcript := tr1
            ks := some ksApp }
    | _, _, _ => failClosed st sslAdInternalError
  | .completeSecondFlight, .completeSecondFlight =>
    { st with hsState := .done, wait := .hsOk }
  | _, _ => failClosed st sslAdUnexpectedMessage

/-! ## 3. Server Handshake State Machine (`ssl/tls13_server.cc`) -/

/-- Pure specification state for the BoringSSL TLS 1.3 server handshake (`tls13_server.cc`). -/
structure ServerHandshakeSpecState where
  srvState : ServerHsState
  wait : SslHsWait
  lastAlert : UInt8
  hrrSent : Bool
  finishedVerified : Bool
  cipher? : Option Tls13Cipher
  sessionId : List UInt8
  transcript : BoringTranscript
  ks : Option Tls13KsState
  deriving DecidableEq, Repr

def srvFailClosed (st : ServerHandshakeSpecState) (alert : UInt8) : ServerHandshakeSpecState :=
  { st with
    srvState := .srvDead
    wait := .hsError
    lastAlert := alert
    ks := st.ks.map zeroizeKs }

inductive ServerHsEvent
  | clientHello (raw : List UInt8) (sessionId : List UInt8) (cipherId : UInt16)
      (hasX25519KeyShare : Bool) (sharedSecret : List UInt8) (shRaw : List UInt8)
  | hrrSent (hrrRaw : List UInt8)
  | clientFinished (raw verifyData : List UInt8)
  deriving DecidableEq, Repr

/-- Pure `tls13_server.cc` transition relation preserving absorbing `srvDead`. -/
def tls13ServerStep (st : ServerHandshakeSpecState) (ev : ServerHsEvent) :
    ServerHandshakeSpecState :=
  if st.srvState == .srvDead then st
  else match st.srvState, ev with
  | .srvReadClientHello, .clientHello chRaw sid cid hasKs shared shRaw =>
    match cipherFromId? cid with
    | none => srvFailClosed st sslAdHandshakeFailure
    | some c =>
      let tr0 := st.transcript.initHash c.hash |>.update chRaw
      if !hasKs then
        match tr0.updateForHrr with
        | none => srvFailClosed st sslAdInternalError
        | some trH =>
          { st with
            srvState := .srvReadClientHelloAfterHrr
            wait := .hsOk
            hrrSent := true
            cipher? := some c
            sessionId := sid
            transcript := trH.update shRaw }
      else
        let tr1 := tr0.update shRaw
        match tr1.getHash with
        | none => srvFailClosed st sslAdInternalError
        | some hsh =>
          let ks1 := ksAdvance (ksInit c none) shared
          { st with
            srvState := .srvReadClientFinished
            wait := .hsReadMessage
            cipher? := some c
            sessionId := sid
            transcript := tr1
            ks := some (ksDeriveHandshake ks1 hsh) }
  | .srvReadClientHelloAfterHrr, .clientHello ch2Raw _ cid hasKs shared shRaw =>
    if !hasKs then srvFailClosed st sslAdIllegalParameter
    else match st.cipher?, cipherFromId? cid with
    | some c0, some c =>
      if c0 != c then srvFailClosed st sslAdIllegalParameter
      else
        let tr1 := (st.transcript.update ch2Raw).update shRaw
        match tr1.getHash with
        | none => srvFailClosed st sslAdInternalError
        | some hsh =>
          let ks1 := ksAdvance (ksInit c none) shared
          { st with
            srvState := .srvReadClientFinished
            wait := .hsReadMessage
            transcript := tr1
            ks := some (ksDeriveHandshake ks1 hsh) }
    | _, _ => srvFailClosed st sslAdIllegalParameter
  | .srvReadClientFinished, .clientFinished raw verifyData =>
    match st.cipher?, st.ks, st.transcript.getHash with
    | some c, some ks, some th =>
      let finKey := hkdfExpandLabel c.hash ks.clientHsSecret labelFinished [] c.hash.digestLen
      let expected := tls13FinishedVerifyData c.hash finKey th
      if verifyData != expected then srvFailClosed st sslAdDecryptError
      else
        { st with
          srvState := .srvDone
          wait := .hsOk
          finishedVerified := true
          transcript := st.transcript.update raw }
    | _, _, _ => srvFailClosed st sslAdInternalError
  | _, _ => srvFailClosed st sslAdUnexpectedMessage

/-! ## 4. Post-Handshake Record State Machine (`ssl/tls13_both.cc`) -/

/-- Post-handshake record events (`WireTransport.lean:325-414`, `tls13_both.cc`). -/
inductive PostHandshakeEvent
  | appSend (pt : List UInt8)
  | appRecvData (pt : List UInt8)
  | appRecvCloseNotify
  | appRecvFatalAlert (alert : UInt8)
  | sendKeyUpdate (reqUpd : UInt8)
  | recvKeyUpdate (reqUpd : UInt8)
  | recvNewSessionTicket (bodyLen : Nat)
  | recvUnknownCtrl
  deriving DecidableEq, Repr

/-- Exact post-handshake transition matching `bssl_tls13_app_{send,recv}_record` and
`bssl_tls13_send_key_update`:
- Preserves absorbing `hsDead`
- Resets `keyUpdateCount := 0` upon receiving `ApplicationData`
- Enforces `reqUpd ≤ 1` (`ILLEGAL_PARAMETER = 47`) and `keyUpdateCount < 32`
  (`UNEXPECTED_MESSAGE = 10`) on `KeyUpdate` rotations. -/
def tls13PostHandshakeStep (st : HandshakeSpecState) (ev : PostHandshakeEvent) :
    HandshakeSpecState :=
  if st.hsState == .hsDead then st
  else if st.hsState != .done then failClosed st sslAdInternalError
  else match ev with
  | .appSend _ => st
  | .appRecvData _ => { st with keyUpdateCount := 0 }
  | .appRecvCloseNotify => st
  | .appRecvFatalAlert _ => failClosed st sslAdUnexpectedMessage
  | .sendKeyUpdate reqUpd =>
    if reqUpd > 1 then failClosed st sslAdIllegalParameter
    else match st.ks with
    | none => failClosed st sslAdInternalError
    | some ks =>
      match ksRotateTrafficKey ks false st.keyUpdateCount with
      | none => failClosed st sslAdUnexpectedMessage
      | some (ks', cnt') => { st with ks := some ks', keyUpdateCount := cnt' }
  | .recvKeyUpdate reqUpd =>
    if reqUpd > 1 then failClosed st sslAdIllegalParameter
    else match st.ks with
    | none => failClosed st sslAdInternalError
    | some ks =>
      match ksRotateTrafficKey ks true st.keyUpdateCount with
      | none => failClosed st sslAdUnexpectedMessage
      | some (ks1, cnt1) =>
        if reqUpd == 1 then
          match ksRotateTrafficKey ks1 false cnt1 with
          | none => failClosed { st with ks := some ks1 } sslAdUnexpectedMessage
          | some (ks2, cnt2) => { st with ks := some ks2, keyUpdateCount := cnt2 }
        else
          { st with ks := some ks1, keyUpdateCount := cnt1 }
  | .recvNewSessionTicket bodyLen =>
    if bodyLen < 13 then failClosed st sslAdDecodeError else st
  | .recvUnknownCtrl => failClosed st sslAdUnexpectedMessage

end

end LeanQbe.T.Examples.BoringSsl.Spec
