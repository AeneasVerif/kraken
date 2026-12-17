/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic

/-!
# Preserved M6 Interface Bundles on `bsslTls13M7Env` (`Proofs.FullM7M6Spec`)

Pure interface structures (`0` `sorry`, `0` `public section`, `0` `MainLinkGen`, `0` M6 leaf-proof
imports) describing the preserved M6 `.rodata`/vtable invariants (`BsslM7CoreRoOk`,
`BsslM7VtableCodeOk`) and preserved M6 callee capability bundles (`BsslM7M6CoreDeps`,
`BsslM7M6TlsDeps`) inside `bsslTls13M7Env Ψ ro`. Populated with `0` mock callees in
`Proofs.FullM7M6` and instantiated into closed zero-assumption theorems in `Proofs.FullM7`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
open scoped LeanQbe.T.FC

/-- Core `.rodata` / `.data.rel.ro` preconditions for preserved M6 TLS 1.3 subsystems inside
`bsslTls13M7Mod`. -/
public structure BsslM7CoreRoOk (ro : RoState) : Prop where
  nullRo : (0#64 : BitVec 64) ∈ ro.mem
  evpMd : Spec.Ssl.SslTranscript.EvpMdRo ro
  evpAead : (∃ (p : BitVec 64) (v : EVP_AEAD) (R : Mem 64 → Prop),
      ro.addr (Spec.Ssl.SslAeadCtx.evpAeadSym .aes128GcmSha256) = some p ∧ p ≠ 0#64 ∧
      (Eq (v.At p) ⋆ R) ro.mem) ∧
    (∃ (p : BitVec 64) (v : EVP_AEAD) (R : Mem 64 → Prop),
      ro.addr (Spec.Ssl.SslAeadCtx.evpAeadSym .aes256GcmSha384) = some p ∧ p ≠ 0#64 ∧
      (Eq (v.At p) ⋆ R) ro.mem) ∧
    (∃ (p : BitVec 64) (v : EVP_AEAD) (R : Mem 64 → Prop),
      ro.addr (Spec.Ssl.SslAeadCtx.evpAeadSym .chacha20Poly1305Sha256) = some p ∧ p ≠ 0#64 ∧
      (Eq (v.At p) ⋆ R) ro.mem)
  tls13Enc : Proofs.Ssl.Tls13Enc.Tls13EncRo ro
  tls13Both : Proofs.Ssl.Tls13Both.Tls13BothRo ro

/-- Vtable dispatch contract across `.data.rel.ro` tables (`EVP_MD`, `EVP_AEAD`, `SSL_*`) for the
closed `644`-function M7 module. -/
public structure BsslM7VtableCodeOk (ro : RoState) (Ψ : CodeSpecEnv) : Prop where
  evpMd : Proofs.Ssl.SslTranscript.EvpMdDispatch ro Ψ
  evpAead : Proofs.Ssl.SslAeadCtx.EvpAeadDispatch ro Ψ
  evpAeadCleanup : Proofs.Ssl.SslAeadCtx.EvpAeadCleanupDispatch ro Ψ
  setRead : ∀ (meth : SSL_PROTOCOL_METHOD) (mp : BitVec 64) (R : Mem 64 → Prop),
    (Eq (meth.At mp) ⋆ R) ro.mem → Proofs.Ssl.Tls13Enc.CodeHas Ψ meth.set_read_state
      (Spec.Ssl.Tls13Enc.bsslTls13SetReadStateSpec ro)
  setWrite : Spec.Ssl.HandshakeClient.MethodSetWriteOk ro Ψ
  x509Verify : Proofs.Ssl.Tls13Client.X509VerifyPeerCertOk ro Ψ
  clientDoHs : Spec.Ssl.HandshakeClient.ClientDoHsOk ro Ψ
  srvSetRead : ∀ fp, ro.codeAddr "bssl_tls13_set_read_state" = some fp →
    ∀ xs m Q X, Spec.Ssl.Tls13Enc.bsslTls13SetReadStateSpec ro xs m Q X →
      Ψ fp [i64, i64, i64] [i32] xs m Q X
  srvSetWrite : ∀ fp, ro.codeAddr "bssl_tls13_set_write_state" = some fp →
    ∀ xs m Q X, Spec.Ssl.Tls13Enc.bsslTls13SetWriteStateSpec ro xs m Q X →
      Ψ fp [i64, i64, i64] [i32] xs m Q X
  srvFinStep : ∀ fp, ro.codeAddr "bssl_tls13_server_fin_step" = some fp →
    ∀ xs m Q X, Spec.Ssl.Tls13Server.bsslTls13ServerFinStepSpec ro xs m Q X →
      Ψ fp [i64, i64, i64, i64, i64] [i32] xs m Q X

/-- Preserved M6 core (vtable-free) capabilities inside `bsslTls13M7Env Ψ ro`. -/
public structure BsslM7M6CoreDeps (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Prop where
  memcpy : (bsslTls13M7Env Ψ ro).Has "bssl_memcpy_u8" (Spec.Crypto.Mem.bsslMemcpyU8Spec ro)
  memzero : (bsslTls13M7Env Ψ ro).Has "bssl_memzero_u8" Spec.Crypto.Mem.bsslMemzeroU8Spec
  ctMemeq : (bsslTls13M7Env Ψ ro).Has "bssl_ct_memeq" (Spec.Crypto.Mem.bsslCtMemeqSpec ro)
  ctZeroMask : (bsslTls13M7Env Ψ ro).Has "bssl_ct_zero_mask" Spec.Crypto.Mem.bsslCtZeroMaskSpec
  storeU16Be : (bsslTls13M7Env Ψ ro).Has "bssl_store_u16_be" Spec.Crypto.Mem.bsslStoreU16BeSpec
  storeU64Be : (bsslTls13M7Env Ψ ro).Has "bssl_store_u64_be" Spec.Crypto.Mem.bsslStoreU64BeSpec
  cbsInit : (bsslTls13M7Env Ψ ro).Has "bssl_cbs_init" Spec.Crypto.Bytestring.Cbs.bsslCbsInitSpec
  ed25519Verify : (bsslTls13M7Env Ψ ro).Has "bssl_ed25519_verify"
    (Spec.Crypto.Curve25519.Curve25519.bsslEd25519VerifySpec ro)
  ed25519Sign : (bsslTls13M7Env Ψ ro).Has "bssl_ed25519_sign"
    (Spec.Crypto.Curve25519.Curve25519.bsslEd25519SignSpec ro)
  sha256Init : (bsslTls13M7Env Ψ ro).Has "bssl_md_sha256_init"
    Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha256InitSpec
  sha256Update : (bsslTls13M7Env Ψ ro).Has "bssl_md_sha256_update"
    (Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha256UpdateSpec ro)
  sha256Final : (bsslTls13M7Env Ψ ro).Has "bssl_md_sha256_final"
    Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha256FinalSpec
  sha384Init : (bsslTls13M7Env Ψ ro).Has "bssl_md_sha384_init"
    Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha384InitSpec
  sha384Update : (bsslTls13M7Env Ψ ro).Has "bssl_md_sha384_update"
    (Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha384UpdateSpec ro)
  sha384Final : (bsslTls13M7Env Ψ ro).Has "bssl_md_sha384_final"
    Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha384FinalSpec
  evpSha256 : (bsslTls13M7Env Ψ ro).Has "bssl_evp_sha256"
    (Spec.Crypto.Fipsmodule.Digest.Digests.bsslEvpSha256Spec ro)
  evpSha384 : (bsslTls13M7Env Ψ ro).Has "bssl_evp_sha384"
    (Spec.Crypto.Fipsmodule.Digest.Digests.bsslEvpSha384Spec ro)
  recBuffersAlias : (bsslTls13M7Env Ψ ro).Has "rec_buffers_alias"
    Spec.Ssl.SslAeadCtx.recBuffersAliasSpec
  recBuildNonce : (bsslTls13M7Env Ψ ro).Has "rec_build_nonce"
    (Spec.Ssl.SslAeadCtx.recBuildNonceSpec ro)
  hsReadU16 : (bsslTls13M7Env Ψ ro).Has "hs_read_u16" (Spec.Ssl.SslX509.hsReadU16Spec ro)
  ksValidCipher : (bsslTls13M7Env Ψ ro).Has "ks_valid_cipher" Spec.Ssl.Tls13Enc.ksValidCipherSpec

/-- Preserved M6 TLS 1.3 transport, transcript, key-schedule, and handshake capabilities inside
`bsslTls13M7Env Ψ ro`. -/
public structure BsslM7M6TlsDeps (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Prop where
  transcriptInit : (bsslTls13M7Env Ψ ro).Has "bssl_transcript_init"
    Spec.Ssl.SslTranscript.bsslTranscriptInitSpec
  transcriptUpdate : (bsslTls13M7Env Ψ ro).Has "bssl_transcript_update"
    (Spec.Ssl.SslTranscript.bsslTranscriptUpdateSpec ro)
  transcriptInitHash : (bsslTls13M7Env Ψ ro).Has "bssl_transcript_init_hash"
    (Spec.Ssl.SslTranscript.bsslTranscriptInitHashSpec ro)
  transcriptGetHash : (bsslTls13M7Env Ψ ro).Has "bssl_transcript_get_hash"
    (Spec.Ssl.SslTranscript.bsslTranscriptGetHashSpec ro)
  hkdfExpandLabel : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_hkdf_expand_label"
    (Spec.Ssl.Tls13Enc.bsslTls13HkdfExpandLabelSpec ro)
  hsDeriveSecret : (bsslTls13M7Env Ψ ro).Has "bssl_hs_derive_secret"
    (Spec.Ssl.Tls13Enc.bsslHsDeriveSecretSpec ro)
  hsExpandEmpty : (bsslTls13M7Env Ψ ro).Has "bssl_hs_expand_empty"
    (Spec.Ssl.Tls13Enc.bsslHsExpandEmptySpec ro)
  failClosed : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_fail_closed"
    (Spec.Ssl.Tls13Enc.bsslTls13FailClosedSpec ro)
  failEmit : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_fail_emit"
    (Spec.Ssl.Tls13Both.bsslTls13FailEmitSpec ro)
  certVerifySigInput : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_cert_verify_sig_input"
    (Spec.Ssl.Tls13Both.bsslTls13CertVerifySigInputSpec ro)
  closeNotify : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_close_notify"
    (Spec.Ssl.Tls13Both.bsslTls13CloseNotifySpec ro)
  appSendRecord : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_app_send_record"
    (Spec.Ssl.Tls13Both.bsslTls13AppSendRecordSpec ro)
  sendKeyUpdate : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_send_key_update"
    (Spec.Ssl.Tls13Both.bsslTls13SendKeyUpdateSpec ro)
  appRecvRecord : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_app_recv_record"
    (Spec.Ssl.Tls13Both.bsslTls13AppRecvRecordSpec ro)
  handshakeInit : (bsslTls13M7Env Ψ ro).Has "bssl_ssl_handshake_init"
    (Spec.Ssl.Handshake.bsslSslHandshakeInitSpec ro)
  buildClientHelloRec : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_build_client_hello_rec"
    (Spec.Ssl.HandshakeClient.bsslTls13BuildClientHelloRecSpec ro)
  clientRecvRecord : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_client_recv_record"
    (Spec.Ssl.HandshakeClient.bsslTls13ClientRecvRecordSpec ro)
  serverStep : (bsslTls13M7Env Ψ ro).Has "bssl_tls13_server_step"
    (Spec.Ssl.Tls13Server.bsslTls13ServerStepSpec ro)

end LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec
