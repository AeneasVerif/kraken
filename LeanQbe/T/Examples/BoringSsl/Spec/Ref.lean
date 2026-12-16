/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Bytestring
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13

/-!
# Pure BoringSSL Reference Specification Barrel (`BoringSsl.Spec.Ref`)

Clean `[P-Spec]` barrel (`0` theorems, `0` `meta import`) importing and re-exporting all pure
BoringSSL reference specifications from `Ref.{Base,Bytestring,Der}` and
`Spec.Ref.{Transcript,TlsRecord,KeySchedule,X509,Tls13}` under
`LeanQbe.T.Examples.BoringSsl.Spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

@[expose] public section

export LeanQbe.T.Examples.BoringSsl.Ref (
  -- Wire constants (`Ref.Base`)
  ssl3VersionTls12 tls13Version
  tlsCipherAes128GcmSha256 tlsCipherAes256GcmSha384 tlsCipherChaCha20Poly1305Sha256
  namedGroupSecp256r1 namedGroupX25519
  sigAlgEcdsaSecp256r1Sha256 sigAlgRsaPssRsaeSha256 sigAlgRsaPssRsaeSha384 sigAlgEd25519
  tls3MtClientHello tls3MtServerHello tls3MtNewSessionTicket tls3MtEndOfEarlyData
  tls3MtEncryptedExtensions tls3MtCertificate tls3MtCertificateRequest
  tls3MtCertificateVerify tls3MtFinished tls3MtKeyUpdate tls3MtMessageHash
  ssl3RtChangeCipherSpec ssl3RtAlert ssl3RtHandshake ssl3RtApplicationData
  ssl3RtMaxPlainLen tls13MaxInnerPlainLen tls13MaxWireCipherLen
  bsslMaxEncryptedLen tls13MaxKeyUpdates
  sslAdCloseNotify sslAdUnexpectedMessage sslAdBadRecordMac sslAdRecordOverflow
  sslAdHandshakeFailure sslAdBadCertificate sslAdIllegalParameter sslAdDecodeError
  sslAdDecryptError sslAdProtocolVersion sslAdInternalError sslAdMissingExtension
  sslAdUnsupportedExtension sslAdCertificateRequired
  kHelloRetryRequest kTls12DowngradeRandom kTls11DowngradeRandom
  -- State enums & result type (`Ref.Base`)
  SslHsWait
  SslHsWait.hsError SslHsWait.hsOk SslHsWait.hsReadServerHello SslHsWait.hsReadMessage
  SslHsWait.hsFlush SslHsWait.hsX509Lookup SslHsWait.hsPrivateKeyOp SslHsWait.hsCertificateVerify
  ClientHsState
  ClientHsState.readHelloRetryRequest ClientHsState.sendSecondClientHello
  ClientHsState.readServerHello ClientHsState.readEncryptedExtensions
  ClientHsState.readCertificateRequest ClientHsState.readServerCertificate
  ClientHsState.readServerCertificateVerify ClientHsState.serverCertificateReverify
  ClientHsState.readServerFinished ClientHsState.sendEndOfEarlyData
  ClientHsState.sendClientEncryptedExtensions ClientHsState.sendClientCertificate
  ClientHsState.sendClientCertificateVerify ClientHsState.completeSecondFlight
  ClientHsState.done ClientHsState.hsDead ClientHsState.toNat
  ServerHsState
  ServerHsState.srvReadClientHello ServerHsState.srvReadClientHelloAfterHrr
  ServerHsState.srvSendServerHello ServerHsState.srvSendServerFlight
  ServerHsState.srvReadClientFinished ServerHsState.srvDone ServerHsState.srvDead
  RecordOpenResult RecordOpenResult.ok RecordOpenResult.err
  -- Big-endian integer & policy helpers (`Ref.Base`)
  encodeU16BE encodeU24BE decodeU16BE decodeU24BE
  hasTls13DowngradeSentinel hrrPolicyAlert?
  -- Bytestring `CBS` / `CBB` (`Ref.Bytestring`)
  CbsSpec CbsSpec.mk CbsSpec.data
  CbsSpec.init CbsSpec.len CbsSpec.getU8 CbsSpec.getU16 CbsSpec.getU24 CbsSpec.getBytes
  CbsSpec.getU8LenPrefixed CbsSpec.getU16LenPrefixed CbsSpec.getU24LenPrefixed
  CbbSpec CbbSpec.mk CbbSpec.buf CbbSpec.cap CbbSpec.err CbbSpec.pendingChild?
  CbbSpec.initFixed CbbSpec.addBytes CbbSpec.addU8 CbbSpec.addU16 CbbSpec.addU24
  CbbSpec.openChild CbbSpec.childAddBytes CbbSpec.flush
  CbbSpec.addU8LenPrefixed CbbSpec.addU16LenPrefixed CbbSpec.addU24LenPrefixed CbbSpec.finish
  -- Canonical DER & X.509 extraction (`Ref.Der`)
  ed25519ScalarIsCanonicalLimbs
  derGetTlv derEncodeTlv
  ExtractedEd25519Cert ExtractedEd25519Cert.mk
  ExtractedEd25519Cert.tbsOff ExtractedEd25519Cert.tbsLen
  ExtractedEd25519Cert.sigOff ExtractedEd25519Cert.pub32
  isEd25519AlgSeq checkDerTime skipTagLoop checkV3ExtList checkV3Extensions
  extractSpkiEd25519Pub32 extractEd25519Cert
)

end

end LeanQbe.T.Examples.BoringSsl.Spec
