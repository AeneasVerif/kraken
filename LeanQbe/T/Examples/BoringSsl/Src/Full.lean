/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdf
public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtx
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.Sha512.Program
public import LeanQbe.T.Examples.Crypto.Sha512.Ctx
public import LeanQbe.T.Examples.Crypto.Ed25519.Program
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed BoringSSL TLS 1.3 Full Module Composition (`BoringSsl.Src.Full`)

Composes the `160`-function verified BoringSSL cryptographic primitive base
(`bsslCryptoBaseFns`) together with the `218` upstream-mirrored C++0 functions across the
`19` `Src/{Crypto,Ssl}/**/*.lean` modules into the single self-contained `378`-function closed
module `bsslTls13FullMod` (`0` externs, `0` exits, `0` `call_table`s, real `.data.rel.ro`
relocations, and genuine `Expr.fnAddr`/`Expr.callInd` dispatch).

Preserves the exact `11` compatibility slice lists (`bssl_lc_core_fns` .. `bssl_srv_fsm_fns`)
and the exact `218`-function topological order (`0` index shifts relative to `BoringSslStages`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Full

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Src

public section

/-! ## 1. Compatibility Slice Lists (Exact `218`-Function Order) -/

/-- `28` core memory, `CBS`, and `CBB` functions (`Crypto/{Mem,Bytestring/{Cbs,Cbb}}`). -/
@[expose] public def bssl_lc_core_fns : List Fn :=
  Crypto.Mem.bssl_mem_fns ++
  Crypto.Bytestring.Cbs.bssl_cbs_fns ++
  Crypto.Bytestring.Cbb.bssl_cbb_fns

/-- `.rodata` for `bssl_lc_core_fns`. -/
@[expose] public def bssl_lc_core_rodata : List RodataDef :=
  Crypto.Mem.bssl_mem_rodata ++
  Crypto.Bytestring.Cbs.bssl_cbs_rodata ++
  Crypto.Bytestring.Cbb.bssl_cbb_rodata

/-- `40` `EVP_MD`, `EVP_AEAD`, `BIO_MEM`, HKDF-Expand-Label, and `SSL_TRANSCRIPT` functions. -/
@[expose] public def bssl_lc_evp_fns : List Fn :=
  Crypto.Fipsmodule.Digest.Digests.bssl_digests_fns ++
  [ Crypto.Fipsmodule.Cipher.EAes.aead_key_init
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_init
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_init
  , Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_init
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_cleanup
  , Crypto.Fipsmodule.Cipher.EAes.fill_cfg_words
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_sealv
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_openv
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_sealv
  , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_openv
  , Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_sealv
  , Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_openv
  , Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes128_gcm
  , Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes256_gcm
  , Crypto.Cipher.EChaCha20Poly1305.bssl_evp_aead_chacha20_poly1305 ] ++
  Crypto.Bio.BioMem.bssl_bio_mem_fns ++
  Ssl.Tls13Enc.bssl_hkdf_label_fns ++
  Ssl.SslTranscript.bssl_ssl_transcript_fns

/-- `.rodata` / `.data.rel.ro` vtables for `bssl_lc_evp_fns`. -/
@[expose] public def bssl_lc_evp_rodata : List RodataDef :=
  Crypto.Fipsmodule.Digest.Digests.bssl_digests_rodata ++
  Crypto.Fipsmodule.Cipher.EAes.bssl_e_aes_rodata ++
  Crypto.Cipher.EChaCha20Poly1305.bssl_e_chacha_rodata ++
  Crypto.Bio.BioMem.bssl_bio_mem_rodata ++
  Ssl.Tls13Enc.bssl_hkdf_label_rodata ++
  Ssl.SslTranscript.bssl_ssl_transcript_rodata

/-- `8` `SSL_AEAD_CTX` and TLS 1.3 record-layer functions (`Ssl/{SslAeadCtx,TlsRecord}`). -/
@[expose] public def bssl_rec_fns : List Fn :=
  Ssl.SslAeadCtx.bssl_ssl_aead_ctx_fns ++
  Ssl.TlsRecord.bssl_tls_record_fns

/-- `.rodata` for `bssl_rec_fns`. -/
@[expose] public def bssl_rec_rodata : List RodataDef :=
  Ssl.SslAeadCtx.bssl_ssl_aead_ctx_rodata ++
  Ssl.TlsRecord.bssl_tls_record_rodata

/-- `4` TLS 1.3 key-schedule primitive helpers (`Ssl/Tls13Enc`). -/
@[expose] public def bssl_hs_prim_fns : List Fn :=
  Ssl.Tls13Enc.bssl_hs_prim_fns

/-- `.rodata` for `bssl_hs_prim_fns`. -/
@[expose] public def bssl_hs_prim_rodata : List RodataDef :=
  Ssl.Tls13Enc.bssl_hs_prim_rodata

/-- `11` TLS 1.3 key-schedule and fail-closed wipe functions (`Ssl/Tls13Enc`). -/
@[expose] public def bssl_hs_enc_fns : List Fn :=
  Ssl.Tls13Enc.bssl_hs_enc_fns

/-- `.rodata` for `bssl_hs_enc_fns`. -/
@[expose] public def bssl_hs_enc_rodata : List RodataDef :=
  Ssl.Tls13Enc.bssl_hs_enc_rodata

/-- `22` Ed25519 and X.509 DER parser/verifier functions (`Crypto/{Curve25519,X509}`). -/
@[expose] public def bssl_asym_fns : List Fn :=
  Crypto.Curve25519.Curve25519.bssl_curve25519_fns ++
  Crypto.X509.X509.bssl_x509_fns

/-- `.rodata` for `bssl_asym_fns`. -/
@[expose] public def bssl_asym_rodata : List RodataDef :=
  Crypto.Curve25519.Curve25519.bssl_curve25519_rodata ++
  Crypto.X509.X509.bssl_x509_rodata

/-- `49` TLS 1.3 client handshake FSM, X.509 method, and generic handshake driver functions. -/
@[expose] public def bssl_hs_fsm_fns : List Fn :=
  [ Ssl.SslX509.hs_read_u16
  , Ssl.SslX509.hs_read_u24
  , Ssl.SslX509.bssl_x509_check_ca
  , Ssl.SslX509.bssl_x509_cert_clear
  , Ssl.SslX509.bssl_x509_cert_free
  , Ssl.SslX509.bssl_x509_session_clear
  , Ssl.SslX509.bssl_x509_verify_peer_cert
  , Ssl.Tls13Both.bssl_tls13_fail_emit
  , Ssl.Tls13Both.bssl_tls13_cert_verify_sig_input ] ++
  Ssl.Tls13Client.bssl_tls13_client_fns ++
  [ Ssl.SslX509.bssl_default_x509_method ] ++
  Ssl.Handshake.bssl_handshake_fns ++
  [ Ssl.SslX509.bssl_ssl_set_trusted_root ]

/-- `.rodata` / `.data.rel.ro` for `bssl_hs_fsm_fns` and `bssl_wire_fns`. -/
@[expose] public def bssl_hs_fsm_rodata : List RodataDef :=
  Ssl.SslX509.bssl_ssl_x509_rodata ++
  Ssl.Tls13Both.bssl_tls13_both_rodata ++
  Ssl.Tls13Client.bssl_tls13_client_rodata ++
  Ssl.Handshake.bssl_handshake_rodata

/-- `22` RFC 8446 client wire framing, alert, app-data, and `KeyUpdate` functions. -/
@[expose] public def bssl_wire_fns : List Fn :=
  [ Ssl.Tls13Both.cw_read_u16
  , Ssl.Tls13Both.cw_read_u24
  , Ssl.HandshakeClient.cw_write_u16_be
  , Ssl.HandshakeClient.cw_write_u24_be
  , Ssl.Tls13Both.cw_fail
  , Ssl.HandshakeClient.bssl_tls13_set_sni
  , Ssl.HandshakeClient.bssl_tls13_set_alpn
  , Ssl.Tls13Both.bssl_tls13_process_alert
  , Ssl.Tls13Both.bssl_tls13_close_notify
  , Ssl.HandshakeClient.cw_gen_keypair
  , Ssl.HandshakeClient.bssl_tls13_build_client_hello_rec
  , Ssl.HandshakeClient.cw_ensure_hs_buf
  , Ssl.HandshakeClient.cw_is_flight_boundary
  , Ssl.HandshakeClient.cw_run_hs_msgs
  , Ssl.HandshakeClient.cw_seal_client_fin
  , Ssl.HandshakeClient.bssl_tls13_client_recv_record
  , Ssl.Tls13Both.bssl_tls13_app_send_record
  , Ssl.Tls13Both.bssl_tls13_send_key_update
  , Ssl.Tls13Both.cw_validate_nst
  , Ssl.Tls13Both.cw_handle_hs_ctrl
  , Ssl.Tls13Both.bssl_tls13_app_recv_record
  , Ssl.HandshakeClient.bssl_tls13_client_feed_bytes ]

/-- `.rodata` for `bssl_wire_fns`. -/
@[expose] public def bssl_wire_rodata : List RodataDef :=
  Ssl.HandshakeClient.bssl_handshake_client_rodata

/-- `10` TLS 1.3 server `ClientHello` parser and `ServerHello` emitter functions. -/
@[expose] public def bssl_srv_ch_fns : List Fn :=
  Ssl.Tls13Server.bssl_srv_ch_fns

/-- `.rodata` for `bssl_srv_ch_fns`. -/
@[expose] public def bssl_srv_ch_rodata : List RodataDef :=
  Ssl.Tls13Server.bssl_srv_ch_rodata

/-- `11` TLS 1.3 server flight emission functions. -/
@[expose] public def bssl_srv_flight_fns : List Fn :=
  Ssl.Tls13Server.bssl_srv_flight_fns

/-- `.rodata` for `bssl_srv_flight_fns`. -/
@[expose] public def bssl_srv_flight_rodata : List RodataDef :=
  Ssl.Tls13Server.bssl_srv_flight_rodata

/-- `13` TLS 1.3 server FSM driver functions. -/
@[expose] public def bssl_srv_fsm_fns : List Fn :=
  Ssl.Tls13Server.bssl_srv_fsm_fns

/-- `.rodata` / `.data.rel.ro` for `bssl_srv_fsm_fns`. -/
@[expose] public def bssl_srv_fsm_rodata : List RodataDef :=
  Ssl.Tls13Server.bssl_srv_fsm_rodata

/-! ## 2. Closed `378`-Function Module Composition (`bsslTls13FullMod`) -/

/-- Non-overlapping streaming `SHA512_CTX` helpers required by RFC 8032 Ed25519. -/
@[expose] public def bsslSha512ExtraFns : List Fn :=
  [ LeanQbe.T.Examples.Crypto.Sha512.sha512InitIvFn
  , LeanQbe.T.Examples.Crypto.Sha512.sha512MemzeroFn
  , LeanQbe.T.Examples.Crypto.Sha512.sha512CopyBytesFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.opensslCleanseFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxStoreBeNFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxInitFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxUpdate208Fn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxFinal208Fn ]

/-- Non-overlapping RFC 8032 Ed25519 functions (omitting the 7 reused `X25519` field ops). -/
@[expose] public def bsslEd25519ExtraFns : List Fn :=
  LeanQbe.T.Examples.Crypto.Ed25519.ed25519Mod.fns.drop 7

/-- Topological concatenation of the verified BoringSSL cryptographic primitive
modules (`SHA-256`/`HMAC`/`HKDF`, `SHA-384`, `AES-GCM`, `ChaCha20-Poly1305`, `X25519`,
`SHA-512` streaming, `Ed25519`, and `P-256` ECDHE). -/
@[expose] public def bsslCryptoBaseFns : List Fn :=
  LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns ++
  LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++
  LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns ++
  LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns ++
  LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns ++
  bsslSha512ExtraFns ++
  bsslEd25519ExtraFns ++
  LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns

/-- Topological concatenation of the `218` C++0 `.data.rel.ro` BoringSSL TLS 1.3 functions. -/
@[expose] public def bsslC0ppFns : List Fn :=
  bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++
  bssl_hs_prim_fns ++ bssl_hs_enc_fns ++ bssl_asym_fns ++
  bssl_hs_fsm_fns ++ bssl_wire_fns ++ bssl_srv_ch_fns ++ bssl_srv_flight_fns ++ bssl_srv_fsm_fns

/-- Complete closed BoringSSL TLS 1.3 function list in strict callee-before-caller order. -/
@[expose] public def bsslTls13FullFns : List Fn :=
  bsslCryptoBaseFns ++ bsslC0ppFns

/-- All `.rodata` and `.data.rel.ro` definitions across the BoringSSL TLS 1.3 module. -/
@[expose] public def bsslTls13AllRodata : List RodataDef :=
  LeanQbe.T.Examples.Crypto.Sha384.boringSha384Mod.rodata ++
  bssl_lc_core_rodata ++ bssl_lc_evp_rodata ++ bssl_rec_rodata ++
  bssl_hs_prim_rodata ++ bssl_hs_enc_rodata ++ bssl_asym_rodata ++
  bssl_hs_fsm_rodata ++ bssl_wire_rodata ++ bssl_srv_ch_rodata ++ bssl_srv_flight_rodata ++
  bssl_srv_fsm_rodata

/-- Closed BoringSSL TLS 1.3 module (`0` externs, `0` exits, real `.data.rel.ro`). -/
@[expose] public def bsslTls13FullMod : Module :=
  ⟨bsslTls13FullFns, [], [], bsslTls13AllRodata⟩

/-! ## 3. Structural & Well-Formedness Theorems (`<= std3`) -/

public theorem bsslTls13FullMod_externs : bsslTls13FullMod.externs = [] := rfl
public theorem bsslTls13FullMod_exits : bsslTls13FullMod.exits = [] := rfl

public theorem bsslTls13FullMod_allNamesNodup : bsslTls13FullMod.allNamesNodup :=
  Module.allNamesNodup_of_checkAllNamesNodup (by t_kernel_rfl)

public theorem bsslTls13FullMod_rodataWf : bsslTls13FullMod.rodataWf :=
  Module.rodataWf_of_checkRodataWf (by t_kernel_rfl)

private theorem rodata_any_append_right {p : RodataDef → Bool} {xs ys : List RodataDef}
    (h : ys.any p = true) : (xs ++ ys).any p = true := by
  simp only [List.any_append, h, Bool.or_true]

private theorem fn_any_append_right {p : Fn → Bool} {xs ys : List Fn}
    (h : ys.any p = true) : (xs ++ ys).any p = true := by
  simp only [List.any_append, h, Bool.or_true]

public theorem bsslTls13FullMod_has_relocs :
    bsslTls13FullMod.rodata.any RodataDef.hasRelocs = true := by
  have h : bssl_srv_fsm_rodata.any RodataDef.hasRelocs = true :=
    Ssl.Tls13Server.bssl_srv_fsm_rodata_hasRelocs
  change (_ ++ bssl_srv_fsm_rodata).any RodataDef.hasRelocs = true
  exact rodata_any_append_right h

mutual
  @[expose] public def bsslExprNoCallTable {rs : List Ty} :
      Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
    | .let_ _ k => bsslExprNoCallTable (k (Tup.units _))
    | .roAddr _ k | .fnAddr _ k | .load _ _ k => bsslExprNoCallTable (k ())
    | .store _ _ k => bsslExprNoCallTable k
    | .call _ (bs := bs) _ k _ => bsslExprNoCallTable (k (Tup.units bs))
    | .callTable _ _ _ _ => false
    | .callInd _ (bs := bs) _ k => bsslExprNoCallTable (k (Tup.units bs))
    | .stackalloc _ _ (ts := ts) body k =>
        bsslExprNoCallTable (body () ()) && bsslExprNoCallTable (k (Tup.units ts))
    | .jnz _ t e => bsslExprNoCallTable t && bsslExprNoCallTable e
    | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
    | .group (sig := sig) bodies k =>
        bsslBlocksNoCallTable (bodies (Tup.units sig)) && bsslExprNoCallTable (k (Tup.units sig))

  @[expose] public def bsslBlocksNoCallTable {rs : List Ty} :
      {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
    | _, .nil => true
    | _, .cons b bs => bsslExprNoCallTable (b (Tup.units _)) && bsslBlocksNoCallTable bs
end

@[expose] public def bsslFnNoCallTable (f : Fn) : Bool :=
  bsslExprNoCallTable (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))

mutual
  @[expose] public def bsslTflatHasCallInd {rs : List Ty} : TFlat rs → Bool
    | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
    | .call _ _ _ k _ | .callTable _ _ _ _ k => bsslTflatHasCallInd k
    | .callInd _ _ _ _ => true
    | .stackalloc _ _ _ b k => bsslTflatHasCallInd b || bsslTflatHasCallInd k
    | .jnz _ t e => bsslTflatHasCallInd t || bsslTflatHasCallInd e
    | .group bs k => bsslTblocksHasCallInd bs || bsslTflatHasCallInd k
    | .jump _ _ | .ret _ | .exit _ _ | .hlt => false

  @[expose] public def bsslTblocksHasCallInd {rs : List Ty} :
      {sig : List (List Ty)} → TBlocks rs sig → Bool
    | _, .nil => false
    | _, .cons b bs => bsslTflatHasCallInd b || bsslTblocksHasCallInd bs
end

@[expose] public def bsslModUsesCallInd (M : Module) : Bool :=
  M.fns.any fun fn => bsslTflatHasCallInd (reifyFunc fn.body)

private theorem hmac_no_ct :
    LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem sha384_no_ct :
    LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem aes_no_ct :
    LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem chacha_no_ct :
    LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem x25519_no_ct :
    LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem sha512_no_ct :
    bsslSha512ExtraFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem ed25519_no_ct :
    bsslEd25519ExtraFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem p256_no_ct :
    LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem c0pp_no_ct :
    bsslC0ppFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl

public theorem bsslTls13FullMod_no_callTables :
    bsslTls13FullMod.fns.all bsslFnNoCallTable = true := by
  have h1 := hmac_no_ct; have h2 := sha384_no_ct; have h3 := aes_no_ct
  have h4 := chacha_no_ct; have h5 := x25519_no_ct; have h6 := sha512_no_ct
  have h7 := ed25519_no_ct; have h8 := p256_no_ct; have h9 := c0pp_no_ct
  simp only [bsslTls13FullMod, bsslTls13FullFns, bsslCryptoBaseFns, List.all_append,
    Bool.and_eq_true] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

private theorem bssl_srv_fsm_uses_callInd :
    bssl_srv_fsm_fns.any (fun fn => bsslTflatHasCallInd (reifyFunc fn.body)) = true := by
  t_kernel_rfl

public theorem bsslTls13FullMod_uses_callInd :
    bsslModUsesCallInd bsslTls13FullMod = true := by
  change (bsslCryptoBaseFns ++ bsslC0ppFns).any _ = true
  refine fn_any_append_right ?_
  change (_ ++ bssl_srv_fsm_fns).any _ = true
  exact fn_any_append_right bssl_srv_fsm_uses_callInd

public theorem c0pp_callsOk :
    Module.checkFnsCallsOk [] [] (bsslCryptoBaseFns.map Fn.sig) bsslC0ppFns = true := by
  t_kernel_rfl

private theorem wf_append {xs ys : List Fn}
    (hx : ∀ fn ∈ xs, fn.Wf) (hy : ∀ fn ∈ ys, fn.Wf) :
    ∀ fn ∈ xs ++ ys, fn.Wf := fun fn h =>
  (List.mem_append.mp h).elim (hx fn) (hy fn)

private theorem wf_cons {x : Fn} {xs : List Fn}
    (hx : x.Wf) (hxs : ∀ fn ∈ xs, fn.Wf) :
    ∀ fn ∈ x :: xs, fn.Wf := fun fn h =>
  (List.mem_cons.mp h).elim (fun heq => by subst heq; exact hx) (hxs fn)

private theorem wf_nil : ∀ fn ∈ ([] : List Fn), fn.Wf := by
  intro fn h; cases h

public theorem bssl_lc_core_fns_wf : ∀ fn ∈ bssl_lc_core_fns, fn.Wf :=
  wf_append
    (wf_append Crypto.Mem.bssl_mem_fns_wf Crypto.Bytestring.Cbs.bssl_cbs_fns_wf)
    Crypto.Bytestring.Cbb.bssl_cbb_fns_wf

private theorem bssl_aead_interleaved_wf :
    ∀ fn ∈
      [ Crypto.Fipsmodule.Cipher.EAes.aead_key_init
      , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_init
      , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_init
      , Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_init
      , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_cleanup
      , Crypto.Fipsmodule.Cipher.EAes.fill_cfg_words
      , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_sealv
      , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_openv
      , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_sealv
      , Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_openv
      , Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_sealv
      , Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_openv
      , Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes128_gcm
      , Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes256_gcm
      , Crypto.Cipher.EChaCha20Poly1305.bssl_evp_aead_chacha20_poly1305 ],
      fn.Wf :=
  wf_cons Crypto.Fipsmodule.Cipher.EAes.aead_key_init_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_init_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_init_wf <|
  wf_cons Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_init_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.bssl_aead_cleanup_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.fill_cfg_words_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_sealv_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_openv_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_sealv_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_openv_wf <|
  wf_cons Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_sealv_wf <|
  wf_cons Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_openv_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes128_gcm_wf <|
  wf_cons Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes256_gcm_wf <|
  wf_cons Crypto.Cipher.EChaCha20Poly1305.bssl_evp_aead_chacha20_poly1305_wf wf_nil

public theorem bssl_lc_evp_fns_wf : ∀ fn ∈ bssl_lc_evp_fns, fn.Wf :=
  wf_append
    (wf_append
      (wf_append
        (wf_append Crypto.Fipsmodule.Digest.Digests.bssl_digests_fns_wf bssl_aead_interleaved_wf)
        Crypto.Bio.BioMem.bssl_bio_mem_fns_wf)
      Ssl.Tls13Enc.bssl_hkdf_label_fns_wf)
    Ssl.SslTranscript.bssl_ssl_transcript_fns_wf

public theorem bssl_rec_fns_wf : ∀ fn ∈ bssl_rec_fns, fn.Wf :=
  wf_append Ssl.SslAeadCtx.bssl_ssl_aead_ctx_fns_wf Ssl.TlsRecord.bssl_tls_record_fns_wf

public theorem bssl_hs_prim_fns_wf : ∀ fn ∈ bssl_hs_prim_fns, fn.Wf :=
  Ssl.Tls13Enc.bssl_hs_prim_fns_wf

public theorem bssl_hs_enc_fns_wf : ∀ fn ∈ bssl_hs_enc_fns, fn.Wf :=
  Ssl.Tls13Enc.bssl_hs_enc_fns_wf

public theorem bssl_asym_fns_wf : ∀ fn ∈ bssl_asym_fns, fn.Wf :=
  wf_append Crypto.Curve25519.Curve25519.bssl_curve25519_fns_wf Crypto.X509.X509.bssl_x509_fns_wf

private theorem bssl_hs_fsm_prefix_wf :
    ∀ fn ∈
      [ Ssl.SslX509.hs_read_u16
      , Ssl.SslX509.hs_read_u24
      , Ssl.SslX509.bssl_x509_check_ca
      , Ssl.SslX509.bssl_x509_cert_clear
      , Ssl.SslX509.bssl_x509_cert_free
      , Ssl.SslX509.bssl_x509_session_clear
      , Ssl.SslX509.bssl_x509_verify_peer_cert
      , Ssl.Tls13Both.bssl_tls13_fail_emit
      , Ssl.Tls13Both.bssl_tls13_cert_verify_sig_input ],
      fn.Wf :=
  wf_cons Ssl.SslX509.hs_read_u16_wf <|
  wf_cons Ssl.SslX509.hs_read_u24_wf <|
  wf_cons Ssl.SslX509.bssl_x509_check_ca_wf <|
  wf_cons Ssl.SslX509.bssl_x509_cert_clear_wf <|
  wf_cons Ssl.SslX509.bssl_x509_cert_free_wf <|
  wf_cons Ssl.SslX509.bssl_x509_session_clear_wf <|
  wf_cons Ssl.SslX509.bssl_x509_verify_peer_cert_wf <|
  wf_cons Ssl.Tls13Both.bssl_tls13_fail_emit_wf <|
  wf_cons Ssl.Tls13Both.bssl_tls13_cert_verify_sig_input_wf wf_nil

public theorem bssl_hs_fsm_fns_wf : ∀ fn ∈ bssl_hs_fsm_fns, fn.Wf :=
  wf_append
    (wf_append
      (wf_append
        (wf_append bssl_hs_fsm_prefix_wf Ssl.Tls13Client.bssl_tls13_client_fns_wf)
        (wf_cons Ssl.SslX509.bssl_default_x509_method_wf wf_nil))
      Ssl.Handshake.bssl_handshake_fns_wf)
    (wf_cons Ssl.SslX509.bssl_ssl_set_trusted_root_wf wf_nil)

public theorem bssl_wire_fns_wf : ∀ fn ∈ bssl_wire_fns, fn.Wf :=
  wf_cons Ssl.Tls13Both.cw_read_u16_wf <|
  wf_cons Ssl.Tls13Both.cw_read_u24_wf <|
  wf_cons Ssl.HandshakeClient.cw_write_u16_be_wf <|
  wf_cons Ssl.HandshakeClient.cw_write_u24_be_wf <|
  wf_cons Ssl.Tls13Both.cw_fail_wf <|
  wf_cons Ssl.HandshakeClient.bssl_tls13_set_sni_wf <|
  wf_cons Ssl.HandshakeClient.bssl_tls13_set_alpn_wf <|
  wf_cons Ssl.Tls13Both.bssl_tls13_process_alert_wf <|
  wf_cons Ssl.Tls13Both.bssl_tls13_close_notify_wf <|
  wf_cons Ssl.HandshakeClient.cw_gen_keypair_wf <|
  wf_cons Ssl.HandshakeClient.bssl_tls13_build_client_hello_rec_wf <|
  wf_cons Ssl.HandshakeClient.cw_ensure_hs_buf_wf <|
  wf_cons Ssl.HandshakeClient.cw_is_flight_boundary_wf <|
  wf_cons Ssl.HandshakeClient.cw_run_hs_msgs_wf <|
  wf_cons Ssl.HandshakeClient.cw_seal_client_fin_wf <|
  wf_cons Ssl.HandshakeClient.bssl_tls13_client_recv_record_wf <|
  wf_cons Ssl.Tls13Both.bssl_tls13_app_send_record_wf <|
  wf_cons Ssl.Tls13Both.bssl_tls13_send_key_update_wf <|
  wf_cons Ssl.Tls13Both.cw_validate_nst_wf <|
  wf_cons Ssl.Tls13Both.cw_handle_hs_ctrl_wf <|
  wf_cons Ssl.Tls13Both.bssl_tls13_app_recv_record_wf <|
  wf_cons Ssl.HandshakeClient.bssl_tls13_client_feed_bytes_wf wf_nil

public theorem bssl_srv_ch_fns_wf : ∀ fn ∈ bssl_srv_ch_fns, fn.Wf :=
  Ssl.Tls13Server.bssl_srv_ch_fns_wf

public theorem bssl_srv_flight_fns_wf : ∀ fn ∈ bssl_srv_flight_fns, fn.Wf :=
  Ssl.Tls13Server.bssl_srv_flight_fns_wf

public theorem bssl_srv_fsm_fns_wf : ∀ fn ∈ bssl_srv_fsm_fns, fn.Wf :=
  Ssl.Tls13Server.bssl_srv_fsm_fns_wf

public theorem c0pp_wf : ∀ fn ∈ bsslC0ppFns, fn.Wf :=
  wf_append
    (wf_append
      (wf_append
        (wf_append
          (wf_append
            (wf_append
              (wf_append
                (wf_append
                  (wf_append
                    (wf_append bssl_lc_core_fns_wf bssl_lc_evp_fns_wf)
                    bssl_rec_fns_wf)
                  bssl_hs_prim_fns_wf)
                bssl_hs_enc_fns_wf)
              bssl_asym_fns_wf)
            bssl_hs_fsm_fns_wf)
          bssl_wire_fns_wf)
        bssl_srv_ch_fns_wf)
      bssl_srv_flight_fns_wf)
    bssl_srv_fsm_fns_wf

public theorem bsslTls13FullMod_roOk :
    ∀ fn ∈ bsslTls13FullMod.fns, fn.roOk bsslTls13FullMod.roNames := by
  intro fn hmem
  apply Fn.roOk_of_checkRoOk
  have h1 : LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h2 : LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h3 : LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h4 : LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h5 : LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h6 : bsslSha512ExtraFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h7 : bsslEd25519ExtraFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h8 : LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h9 : bsslC0ppFns.all (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have hall : bsslTls13FullMod.fns.all (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by
    simp only [bsslTls13FullMod, bsslTls13FullFns, bsslCryptoBaseFns, List.all_append,
      Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact List.all_eq_true.mp hall fn hmem

#assert_std3 bsslTls13FullMod_externs
#assert_std3 bsslTls13FullMod_exits
#assert_std3 bsslTls13FullMod_allNamesNodup
#assert_std3 bsslTls13FullMod_rodataWf
#assert_std3 bsslTls13FullMod_has_relocs
#assert_std3 bsslTls13FullMod_no_callTables
#assert_std3 bsslTls13FullMod_uses_callInd
#assert_std3 c0pp_callsOk
#assert_std3 c0pp_wf
#assert_std3 bsslTls13FullMod_roOk

end

end LeanQbe.T.Examples.BoringSsl.Src.Full
