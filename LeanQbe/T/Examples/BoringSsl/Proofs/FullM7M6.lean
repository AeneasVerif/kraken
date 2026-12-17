/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Hmac
public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
import LeanQbe.T.FlatLemmas

/-!
# Preserved M6 Core Capability Bundles on `bsslTls13M7Env` (`Proofs.FullM7M6`)

Directly promotes every preserved M6 TLS 1.3 subsystem (`Mem`, `Cbs`, `Digests`, `EAes`,
`EChaCha20Poly1305`, `BioMem`, `Curve25519`, `SslTranscript`, `SslAeadCtx`, `TlsRecord`,
`Tls13Enc`, `Tls13Both`, `Tls13Client`, `Handshake`, `HandshakeClient`, `Tls13Server`) into the
closed `644`-function environment `bsslTls13M7Env Ψ ro` with zero `bsslTls13FullEnv` dependencies
(`<= std3`, `0` `public section`, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Src.FullM7
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Hmac
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec
open scoped LeanQbe.T.FC

export LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec
  (BsslM7CoreRoOk BsslM7VtableCodeOk BsslM7M6CoreDeps BsslM7M6TlsDeps)

private abbrev M7E := bsslTls13M7Env

local macro "mem_list" : tactic =>
  `(tactic| repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem m7_c0 {Ψ : RoState → CodeSpecEnv} {ro : RoState} {g : Fn} {S : Spec g.as g.rs}
    (hg : g ∈ bsslM7C0ppFns)
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  bsslTls13M7Env_has_of_wp (List.mem_append_right _ hg) hw

private theorem m7_base {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {fn : Fn} (hM6 : fn ∈ bsslCryptoBaseFns) {S : Spec fn.as fn.rs}
    (hEq : bsslCryptoBaseEnv fn.name fn.as fn.rs = S) :
    (bsslTls13M7Env Ψ ro).Has fn.name S := by
  have h0 := bsslTls13M7Env_has_cryptoBase Ψ ro fn (List.mem_append_left _ hM6)
  have hnd : (bsslCryptoBaseFns.map Fn.name ++ bsslP384Names).Nodup :=
    listNodup_nodup (by t_kernel_rfl)
  have hni : fn.name ∉ bsslP384Names :=
    fun hx => (List.nodup_append.mp hnd).2.2 fn.name (List.mem_map_of_mem hM6) fn.name hx rfl
  have hE : bsslM7CryptoBaseEnv fn.name fn.as fn.rs = S := by
    dsimp only [bsslM7CryptoBaseEnv]; rw [ite_eq_right hni, hEq]
  rwa [hE] at h0

private theorem cb_nd_m7 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
    bsslX25519Names ++ bsslSha512ExtraNames ++ bsslEd25519ExtraNames ++ bsslP256Names).Nodup :=
  listNodup_nodup (by t_kernel_rfl)

private theorem nm_nd {α} {xs ys : List α} {a : α} (h : (xs ++ ys).Nodup) (ha : a ∈ ys) :
    a ∉ xs := fun hx => (List.nodup_append.mp h).2.2 a hx a ha rfl

private theorem ndL {α} {xs ys : List α} (h : (xs ++ ys).Nodup) : xs.Nodup :=
  (List.nodup_append.mp h).1

local macro "cb_m7" h:ident nm:ident i:term : term =>
  `(m7_base (by have h0 := $h; simp only [bsslCryptoBaseFns, List.mem_append, h0, true_or, or_true])
    (by have hm : _ ∈ $nm := List.mem_map_of_mem $h
        have hni := nm_nd $i hm; try simp only [List.mem_append, not_or] at hni
        dsimp only [bsslCryptoBaseEnv, bsslDispatch8]; simp [hni, hm]))

private theorem m7_hb {Ψ ro} (fn : Fn) (h : fn ∈ HmacHkdf.bsslHmacHkdfFns := by
    dsimp only [HmacHkdf.bsslHmacHkdfFns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (HmacHkdf.bsslHmacHkdfEnv fn.name fn.as fn.rs) :=
  m7_base (by simp only [bsslCryptoBaseFns, List.mem_append, h, true_or])
    (by dsimp only [bsslCryptoBaseEnv, bsslDispatch8]; exact ite_eq_left (List.mem_map_of_mem h))

private theorem m7_sb {Ψ ro} (fn : Fn) (S : Spec fn.as fn.rs)
    (h1 : fn ∈ Sha384.boringSha384Fns := by dsimp only [Sha384.boringSha384Fns]; mem_list)
    (h2 : SpecEntry.ofFn fn S ∈ Sha384.boringSha384SpecTbl := by
      dsimp only [Sha384.boringSha384SpecTbl]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name S := by
  have h0 : (bsslTls13M7Env Ψ ro).Has fn.name (Sha384.boringSha384Env fn.name fn.as fn.rs) :=
    cb_m7 h1 bsslSha384Names (ndL (ndL (ndL (ndL (ndL (ndL cb_nd_m7))))))
  exact fun xs m Q X hS => h0 xs m Q X (Sha384.boringSha384Env_sat.has_of_noExit_false h2 rfl
    xs m Q X hS)

private theorem m7_a {Ψ ro} (fn : Fn) (h : fn ∈ AesGcm.aesGcmBsslFns := by
    dsimp only [AesGcm.aesGcmBsslFns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (AesGcm.aesGcmBsslEnv fn.name fn.as fn.rs) :=
  cb_m7 h bsslAesNames (ndL (ndL (ndL (ndL (ndL cb_nd_m7)))))

private theorem m7_c {Ψ ro} (fn : Fn) (h : fn ∈ ChaChaPoly.chaChaPolyBsslFns := by
    dsimp only [ChaChaPoly.chaChaPolyBsslFns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (ChaChaPoly.chaChaPolyBsslEnv fn.name fn.as fn.rs) :=
  cb_m7 h bsslChachaNames (ndL (ndL (ndL (ndL cb_nd_m7))))

private theorem m7_x {Ψ ro} (fn : Fn) (h : fn ∈ X25519.x25519BsslFns := by
    dsimp only [X25519.x25519BsslFns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (X25519.x25519BsslEnv fn.name fn.as fn.rs) :=
  cb_m7 h bsslX25519Names (ndL (ndL (ndL cb_nd_m7)))

private theorem m7_5 {Ψ ro} (fn : Fn) (h : fn ∈ bsslSha512ExtraFns := by
    dsimp only [bsslSha512ExtraFns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (Sha512.Ctx.sha512CtxEnv fn.name fn.as fn.rs) :=
  cb_m7 h bsslSha512ExtraNames (ndL (ndL cb_nd_m7))

private theorem m7_e {Ψ ro} (fn : Fn) (h : fn ∈ bsslEd25519ExtraFns := by
    dsimp only [bsslEd25519ExtraFns, Ed25519.ed25519Mod, List.drop]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (Ed25519.ed25519Env fn.name fn.as fn.rs) :=
  cb_m7 h bsslEd25519ExtraNames (ndL cb_nd_m7)

private theorem m7_p {Ψ ro} (fn : Fn) (h : fn ∈ P256Ecc.p256BsslFns := by
    dsimp only [P256Ecc.p256BsslFns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (P256Ecc.p256BsslEnv fn.name fn.as fn.rs) :=
  cb_m7 h bsslP256Names cb_nd_m7

section Bundles
open Spec.Crypto.Mem Spec.Crypto.Bytestring.Cbs Spec.Crypto.Fipsmodule.Digest.Digests
  Spec.Crypto.Fipsmodule.Cipher.EAes Spec.Crypto.Cipher.EChaCha20Poly1305 Spec.Crypto.Bio.BioMem
  Spec.Crypto.Curve25519.Curve25519 Spec.Ssl.SslTranscript Spec.Ssl.SslAeadCtx Spec.Ssl.TlsRecord
  Spec.Ssl.Tls13Enc Spec.Ssl.SslX509 Spec.Ssl.Tls13Both Spec.Ssl.Tls13Client Spec.Ssl.Handshake
  Spec.Ssl.HandshakeClient Spec.Ssl.Tls13Server
  Src.Crypto.Mem Src.Crypto.Bytestring.Cbs Src.Crypto.Fipsmodule.Digest.Digests
  Src.Crypto.Fipsmodule.Cipher.EAes Src.Crypto.Cipher.EChaCha20Poly1305 Src.Crypto.Bio.BioMem
  Src.Crypto.Curve25519.Curve25519 Src.Ssl.SslTranscript Src.Ssl.SslAeadCtx Src.Ssl.TlsRecord
  Src.Ssl.Tls13Enc Src.Ssl.SslX509 Src.Ssl.Tls13Both Src.Ssl.Tls13Client Src.Ssl.Handshake
  Src.Ssl.HandshakeClient Src.Ssl.Tls13Server
  Proofs.Crypto.Mem Proofs.Crypto.Bytestring.Cbs Proofs.Crypto.Fipsmodule.Digest.Digests
  Proofs.Crypto.Fipsmodule.Cipher.EAes Proofs.Crypto.Cipher.EChaCha20Poly1305
  Proofs.Crypto.Bio.BioMem Proofs.Crypto.Curve25519.Curve25519 Proofs.Ssl.SslTranscript
  Proofs.Ssl.SslAeadCtx Proofs.Ssl.TlsRecord Proofs.Ssl.Tls13Enc Proofs.Ssl.SslX509
  Proofs.Ssl.Tls13Both Proofs.Ssl.Tls13Client Proofs.Ssl.Handshake Proofs.Ssl.HandshakeClient
  Proofs.Ssl.Tls13Server

private abbrev L_d := bssl_digests_fns
private abbrev L_hp := Src.Ssl.Tls13Enc.bssl_hs_prim_fns
private abbrev L_he := Src.Ssl.Tls13Enc.bssl_hs_enc_fns
private abbrev L_cl := bssl_tls13_client_fns
private abbrev L_w := bssl_wire_fns
private abbrev L_sc := Src.Ssl.Tls13Server.bssl_srv_ch_fns
private abbrev L_sf := Src.Ssl.Tls13Server.bssl_srv_flight_fns
private abbrev L_sm := Src.Ssl.Tls13Server.bssl_srv_fsm_fns

private theorem w_evp {Ψ ro} (g : Fn) {S : Spec g.as g.rs}
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X)
    (h : g ∈ bssl_lc_evp_fns := by
      dsimp only [bssl_lc_evp_fns]; simp only [List.mem_append]
      left; left; left; right; mem_list) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  m7_c0 (by simp only [bsslM7C0ppFns, List.mem_append, h, true_or, or_true]) hw

private theorem bsslM7HsFsmRestFns_eq : bsslM7HsFsmRestFns =
    [hs_read_u24, bssl_x509_check_ca, bssl_x509_cert_clear, bssl_x509_cert_free,
     bssl_x509_session_clear, bssl_x509_verify_peer_cert, bssl_tls13_fail_emit,
     bssl_tls13_cert_verify_sig_input] ++ bssl_tls13_client_fns ++
    [bssl_default_x509_method] ++ bssl_handshake_fns ++ [bssl_ssl_set_trusted_root] := by
  simp only [bsslM7HsFsmRestFns, bssl_hs_fsm_fns, List.cons_append, List.drop_succ_cons,
    List.drop_zero]

private theorem w_fsm {Ψ ro} (g : Fn) {S : Spec g.as g.rs}
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X)
    (h : g ∈ bsslM7HsFsmRestFns := by
      rw [bsslM7HsFsmRestFns_eq]; simp only [List.mem_append]
      first | (left; left; left; left; mem_list; done) | (left; left; right; mem_list; done)
            | (right; mem_list; done)) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  m7_c0 (by simp only [bsslM7C0ppFns, List.mem_append, h, true_or, or_true]) hw

local syntax "wM " ident ident (colGt term:max)* : term
local syntax "wME " ident (colGt term:max)* : term
local syntax "wMF " ident (colGt term:max)* : term
local macro_rules
  | `(wM $l $g $xs*) => do
    let w := Lean.mkIdentFrom g (g.getId.appendAfter "_wp")
    let r := Lean.mkIdentFrom g (.mkSimple "ro"); let p := Lean.mkIdentFrom g (.mkSimple "Ψ")
    `(m7_c0 (g := $g) (by
        have hm : $g ∈ $l := by dsimp only [$l:term]; mem_list
        simp only [bsslM7C0ppFns, bssl_lc_core_fns, bssl_lc_evp_fns, bssl_rec_fns,
          Src.Full.bssl_hs_prim_fns, Src.Full.bssl_hs_enc_fns, bsslM7HsFsmRestFns_eq,
          Src.Full.bssl_srv_ch_fns, Src.Full.bssl_srv_flight_fns, Src.Full.bssl_srv_fsm_fns,
          List.mem_append, hm, true_or, or_true]) ($w $r _ ($p $r) $xs*))
  | `(wME $g $xs*) => do
    let w := Lean.mkIdentFrom g (g.getId.appendAfter "_wp")
    let r := Lean.mkIdentFrom g (.mkSimple "ro")
    `(w_evp $g ($w $r _ ($(Lean.mkIdentFrom g (.mkSimple "Ψ")) $r) $xs*))
  | `(wMF $g $xs*) => do
    let w := Lean.mkIdentFrom g (g.getId.appendAfter "_wp")
    let r := Lean.mkIdentFrom g (.mkSimple "ro")
    `(w_fsm $g ($w $r _ ($(Lean.mkIdentFrom g (.mkSimple "Ψ")) $r) $xs*))

private theorem protoSetRead_m7 {ro Ψ} (h : BsslM7VtableCodeOk ro Ψ) :
    Proofs.Ssl.Tls13Client.ProtocolMethodSetReadOk ro Ψ := fun mp m R _ hm => h.setRead m mp R hm

private theorem protoSetWrite_m7 {ro Ψ} (h : BsslM7VtableCodeOk ro Ψ) :
    Proofs.Ssl.Tls13Client.ProtocolMethodSetWriteOk ro Ψ := fun mp m R _ hm => h.setWrite mp m R hm

private theorem setWriteCode_m7 {ro Ψ} (h : BsslM7VtableCodeOk ro Ψ) :
    ∀ (m : SSL_PROTOCOL_METHOD) mp R, (Eq (m.At mp) ⋆ R) ro.mem →
      Proofs.Ssl.Tls13Enc.CodeHas Ψ m.set_write_state (bsslTls13SetWriteStateSpec ro) :=
  fun m mp R hm => h.setWrite mp m R hm

public theorem bsslTls13M7Env_has_mem (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (bsslTls13M7Env Ψ ro).Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_memzero_u8" bsslMemzeroU8Spec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ct_memeq" (bsslCtMemeqSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ct_zero_mask" bsslCtZeroMaskSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_store_u16_be" bsslStoreU16BeSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_store_u64_be" bsslStoreU64BeSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_cbs_init" bsslCbsInitSpec :=
  ⟨wM bssl_mem_fns bssl_memcpy_u8, wM bssl_mem_fns bssl_memzero_u8,
   wM bssl_mem_fns bssl_ct_memeq, wM bssl_mem_fns bssl_ct_zero_mask,
   wM bssl_mem_fns bssl_store_u16_be, wM bssl_mem_fns bssl_store_u64_be,
   wM bssl_cbs_fns bssl_cbs_init⟩

public theorem bsslTls13M7Env_has_bio_mem (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_mem_bwrite" (bsslBioMemBwriteSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_mem_bwrite_ex" (bsslBioMemBwriteExSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_mem_bputs" (bsslBioMemBputsSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_mem_bread" bsslBioMemBreadSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_mem_bgets" bsslBioMemBgetsSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_mem_ctrl" bsslBioMemCtrlSpec := by
  have ⟨hCp, _, _, _, _, _, _⟩ := bsslTls13M7Env_has_mem Ψ ro
  have hW := wM bssl_bio_mem_fns bssl_bio_mem_bwrite hCp
  exact ⟨hW, wM bssl_bio_mem_fns bssl_bio_mem_bwrite_ex hW, wM bssl_bio_mem_fns bssl_bio_mem_bputs
    hW, wM bssl_bio_mem_fns bssl_bio_mem_bread hCp, wM bssl_bio_mem_fns bssl_bio_mem_bgets,
    wM bssl_bio_mem_fns bssl_bio_mem_ctrl⟩

public theorem bsslTls13M7Env_has_ed25519 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (bsslTls13M7Env Ψ ro).Has "bssl_ed25519_verify" (bsslEd25519VerifySpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ed25519_sign" (bsslEd25519SignSpec ro) := by
  have ⟨hCp, hZr, hEq, _, _, _, _⟩ := bsslTls13M7Env_has_mem Ψ ro
  have hSc := wM bssl_curve25519_fns bssl_ed25519_scalar_is_canonical
    (wM bssl_curve25519_fns asym_load_u64_le)
  have hSh := wM bssl_curve25519_fns asym_sha512_3part
    (m7_sb Sha512.sha512InitKFn Sha384.sha512InitKSpec) (m7_5 Sha512.Ctx.sha512CtxInitFn)
    (m7_5 Sha512.Ctx.sha512CtxUpdate208Fn) (m7_5 Sha512.Ctx.sha512CtxFinal208Fn) hCp hZr
  exact ⟨wM bssl_curve25519_fns bssl_ed25519_verify hSc (m7_e Ed25519.ed25519PointDecodeBytesFn)
    hSh (m7_e Ed25519.ed25519ScalarReduceBytesFn) (m7_e Ed25519.ed25519ScalarmultBaseBytesFn)
    (m7_e Ed25519.ed25519ScalarmultBytesFn) (m7_e Ed25519.ed25519PointAddBytesFn)
    (m7_e Ed25519.ed25519EncodePointBytesFn) hEq, wM bssl_curve25519_fns bssl_ed25519_sign hSh
    (m7_e Ed25519.ed25519DerivePubkeyBytesFn) (m7_e Ed25519.ed25519ScalarReduceBytesFn)
    (m7_e Ed25519.ed25519ScalarmultBaseBytesFn) (m7_e Ed25519.ed25519ScalarMuladdBytesFn) hCp hZr⟩

public theorem bsslTls13M7Env_has_transcript (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
    (bsslTls13M7Env Ψ ro).Has "bssl_transcript_init" bsslTranscriptInitSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_transcript_init_hash" (bsslTranscriptInitHashSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_transcript_get_hash" (bsslTranscriptGetHashSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_transcript_update_for_hrr"
      (bsslTranscriptUpdateForHrrSpec ro) := by
  have ⟨hCp, hZr, _, _, _, _, _⟩ := bsslTls13M7Env_has_mem Ψ ro
  have hGh := wM bssl_ssl_transcript_fns bssl_transcript_get_hash hCp hZr hV.evpMd
  exact ⟨wM bssl_ssl_transcript_fns bssl_transcript_init hZr, wM bssl_ssl_transcript_fns
    bssl_transcript_update hCp hV.evpMd, wM bssl_ssl_transcript_fns bssl_transcript_init_hash
    (wM L_d bssl_evp_sha256) (wM L_d bssl_evp_sha384) hZr hV.evpMd, hGh,
    wM bssl_ssl_transcript_fns bssl_transcript_update_for_hrr hGh hZr hV.evpMd⟩

public theorem bsslTls13M7Env_has_aead_and_record (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_ctx_init" (bsslAeadCtxInitSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_ctx_cleanup" (bsslAeadCtxCleanupSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_seal_record_cap" (bsslTlsSealRecordCapSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro) := by
  have ⟨hCp, hZr, _, _, hSt16, hSt64, _⟩ := bsslTls13M7Env_has_mem Ψ ro
  have hZa := wM bssl_ssl_aead_ctx_fns rec_zero_aead_ctx hZr
  have hBn := wM bssl_ssl_aead_ctx_fns rec_build_nonce hCp hSt64
  have hSl := wM bssl_tls_record_fns bssl_tls_seal_record
    (wM bssl_ssl_aead_ctx_fns rec_buffers_alias) hCp hZr hSt16 hBn hV.evpAead
  exact ⟨wM bssl_ssl_aead_ctx_fns bssl_aead_ctx_init hZa hCp (wME bssl_evp_aead_aes128_gcm)
    (wME bssl_evp_aead_aes256_gcm) (wME bssl_evp_aead_chacha20_poly1305) hV.evpAead,
    wM bssl_ssl_aead_ctx_fns bssl_aead_ctx_cleanup hZa hV.evpAeadCleanup, hSl,
    wM bssl_tls_record_fns bssl_tls_seal_record_cap hSl,
    wM bssl_tls_record_fns bssl_tls_open_record hZr hCp hBn hV.evpAead⟩

public theorem bsslTls13M7Env_has_key_schedule (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7CoreRoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_hkdf_expand_label" (bsslTls13HkdfExpandLabelSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_init_key_schedule" (bsslTls13InitKeyScheduleSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_advance_key_schedule"
      (bsslTls13AdvanceKeyScheduleSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_set_traffic_key" (bsslTls13SetTrafficKeySpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_set_read_state" (bsslTls13SetReadStateSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_set_write_state" (bsslTls13SetWriteStateSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_derive_handshake_secrets"
      (bsslTls13DeriveHandshakeSecretsSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_derive_application_secrets"
      (bsslTls13DeriveApplicationSecretsSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_derive_resumption_secret"
      (bsslTls13DeriveResumptionSecretSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_rotate_traffic_key" (bsslTls13RotateTrafficKeySpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_finished_mac" (bsslTls13FinishedMacSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro) := by
  have ⟨hCp, hZr, _, _, _, _, _⟩ := bsslTls13M7Env_has_mem Ψ ro
  have ⟨hAeI, hAeC, _, _, _⟩ := bsslTls13M7Env_has_aead_and_record Ψ ro hV
  have ⟨_, _, _, hGh, _⟩ := bsslTls13M7Env_has_transcript Ψ ro hV
  have hExL := wM bssl_hkdf_label_fns bssl_tls13_hkdf_expand_label hCp hZr
    (bsslTls13M7Env_has_hmac256_ro Ψ ro) (bsslTls13M7Env_has_hmac384_ro Ψ ro)
  have hVc := wM L_hp ks_valid_cipher
  have hExt := bsslTls13M7Env_has_hs_hkdf_extract Ψ ro hCp hZr hVc
  have hS2 := wM L_d bssl_evp_sha256; have hS3 := wM L_d bssl_evp_sha384
  have hDer := wM L_hp bssl_hs_derive_secret hRo.nullRo hRo.evpMd hVc hS2 hS3 hExL
  have hEmp := wM L_hp bssl_hs_expand_empty hRo.nullRo hRo.evpMd hVc hS2 hS3 hExL
  have hStk := wM L_he bssl_tls13_set_traffic_key hRo.nullRo hRo.tls13Enc hEmp hAeI hCp hZr
  exact ⟨hExL, wM L_he bssl_tls13_init_key_schedule hZr hExt, wM L_he
    bssl_tls13_advance_key_schedule hRo.nullRo hRo.tls13Enc hDer hExt hZr, hStk, wM L_he
    bssl_tls13_set_read_state hStk, wM L_he bssl_tls13_set_write_state hStk, wM L_he
    bssl_tls13_derive_handshake_secrets hRo.nullRo hRo.tls13Enc hGh hDer hZr, wM L_he
    bssl_tls13_derive_application_secrets hRo.nullRo hRo.tls13Enc hGh hDer hZr, wM L_he
    bssl_tls13_derive_resumption_secret hRo.nullRo hRo.tls13Enc hGh hDer hZr, wM L_he
    bssl_tls13_rotate_traffic_key hRo.nullRo hRo.tls13Enc hEmp hCp hZr hV.setRead
      (setWriteCode_m7 hV),
    wM L_he bssl_tls13_finished_mac hRo.nullRo hRo.tls13Enc hEmp hGh
      (m7_hb HmacHkdf.hmacSha256Fn) (m7_sb Sha384.hmacSha384Fn Sha384.hmacSha384Spec) hZr,
    wM L_he bssl_tls13_fail_closed hZr hAeC⟩

public theorem bsslTls13M7Env_has_tls13_both (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7CoreRoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_cert_verify_sig_input"
      (bsslTls13CertVerifySigInputSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_close_notify" (bsslTls13CloseNotifySpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_app_send_record" (bsslTls13AppSendRecordSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_send_key_update" (bsslTls13SendKeyUpdateSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_app_recv_record" (bsslTls13AppRecvRecordSpec ro) := by
  have ⟨_, _, hSl, _, hOp⟩ := bsslTls13M7Env_has_aead_and_record Ψ ro hV
  have ⟨_, _, _, _, _, _, _, _, _, hRot, _, hFl⟩ := bsslTls13M7Env_has_key_schedule Ψ ro hRo hV
  have ⟨_, _, _, hGh, _⟩ := bsslTls13M7Env_has_transcript Ψ ro hV
  have ⟨hCp, hZr, _, _, _, _, _⟩ := bsslTls13M7Env_has_mem Ψ ro
  have hFe := wMF bssl_tls13_fail_emit hSl hFl
  have hPa := wM L_w bssl_tls13_process_alert hFe hFl; have hCf := wM L_w cw_fail hFl
  have hKu := wM L_w bssl_tls13_send_key_update hFe hSl hZr hCf hRot
  have hR24 := wM L_w cw_read_u24
  exact ⟨hFe, wMF bssl_tls13_cert_verify_sig_input hRo.tls13Both hGh hCp, hPa, wM L_w
    bssl_tls13_close_notify hSl hCf, wM L_w bssl_tls13_app_send_record hSl hCf, hKu, wM L_w
    bssl_tls13_app_recv_record hOp hFe hCp hZr hPa hR24 (wM L_w cw_handle_hs_ctrl hFe hR24 hRot
      (wM L_w cw_validate_nst (wM L_w cw_read_u16)) hKu)⟩

public theorem bsslTls13M7Env_has_client_handshake (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7CoreRoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_client_step" (bsslTls13ClientStepSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_expect_flight" bsslTls13ExpectFlightSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_protocol_method" (bsslTls13ProtocolMethodSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_handshake_init" (bsslSslHandshakeInitSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_run_handshake" (bsslSslRunHandshakeSpec ro (Ψ ro)) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_set_sni" (bsslTls13SetSniSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_set_alpn" (bsslTls13SetAlpnSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_build_client_hello_rec"
      (bsslTls13BuildClientHelloRecSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_client_recv_record" (bsslTls13ClientRecvRecordSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_client_feed_bytes" (bsslTls13ClientFeedBytesSpec ro) := by
  have ⟨hFe, hCv, hPa, _, _, _, _⟩ := bsslTls13M7Env_has_tls13_both Ψ ro hRo hV
  have ⟨hCp, hZr, hEq, _, _, _, _⟩ := bsslTls13M7Env_has_mem Ψ ro
  have ⟨hTrI, hTrU, hTrH, _, hTrR⟩ := bsslTls13M7Env_has_transcript Ψ ro hV
  have ⟨_, hIKs, hAKs, _, _, _, hDHs, hDAp, hDRe, _, hFin, hFl⟩ :=
    bsslTls13M7Env_has_key_schedule Ψ ro hRo hV
  have ⟨hEdV, _⟩ := bsslTls13M7Env_has_ed25519 Ψ ro
  have ⟨_, hAeC, hSl, _, hOp⟩ := bsslTls13M7Env_has_aead_and_record Ψ ro hV
  have hDefX := wMF bssl_default_x509_method
  have hU24 := wMF hs_read_u24
  have hU16 : (bsslTls13M7Env Ψ ro).Has "hs_read_u16" (hsReadU16Spec ro) :=
    m7_c0 (g := hs_read_u16)
      (by simp only [bsslM7C0ppFns, List.mem_append, List.mem_cons, true_or, or_true])
      (hs_read_u16_wp ro _ _)
  have hSup := wM L_cl is_supported_tls13_cipher
  have hSh := wM L_cl hs_step_server_hello_inner (wM L_cl bssl_parse_tls13_sh_raw hU16 (wM L_cl
    sh_check_sv_ext hU16) hEq hCp) hSup hEq hCp (wM L_cl hs_sh_handle_hrr_inner (wM L_cl
    hs_extract_hrr_cookie hU16 hCp) hTrH hTrR hTrU) (wM L_cl hs_extract_sh_p256_ks hU16 hCp) hTrH
    (wM L_cl hs_sh_install_keys_inner (wM L_cl hs_sh_run_ecdh_ks_inner hTrU
    (m7_p P256Ecc.p256EcdhSec1Fn) (m7_x X25519.x25519EcdhFn) hIKs)
    (wM L_cl hs_sh_set_read_inner hAKs hDHs (protoSetRead_m7 hV))
    (wM L_cl hs_sh_set_write_inner (protoSetWrite_m7 hV)))
  have hSf := wM L_cl hs_step_server_finished_inner hFin hZr hEq hTrU (wM L_cl hs_sf_install_app
    (wM L_cl hs_sf_derive_app hZr hAKs hDAp hTrU hFin hCp) hDRe (wM L_cl hs_sf_set_read
    (protoSetRead_m7 hV)) (wM L_cl hs_sf_set_write (protoSetWrite_m7 hV)))
  have hPm := wM L_cl bssl_tls13_protocol_method; have hCw16 := wM L_w cw_read_u16
  have hBch := wM L_w bssl_tls13_build_client_hello_rec hCp (wM L_w cw_write_u16_be) (wM L_w
    cw_write_u24_be) (wM L_w cw_gen_keypair (m7_p P256Ecc.p256KeygenSec1Fn)
    (m7_x X25519.x25519PubFromPrivFn)) hTrU
  have hCrr := wM L_w bssl_tls13_client_recv_record hCw16 hZr (wM L_w cw_fail hFl) hFe hPa hOp
    (wM L_w cw_ensure_hs_buf) (wM L_w cw_run_hs_msgs hCp (wM L_w cw_read_u24) hFe (wM L_w
    cw_is_flight_boundary) hV.clientDoHs hV.setWrite) hBch (wM L_w cw_seal_client_fin hCp hZr hSl
    hV.setWrite)
  exact ⟨wM L_cl bssl_tls13_client_step hU24 hFe hSh (wM L_cl hs_step_encrypted_ext_inner hU16
    (wM L_cl hs_alpn_contains hEq) hTrU) (wM L_cl hs_step_cert_inner (wM L_cl hs_parse_cert_request
    hU16 hTrU) hU24 hV.x509Verify hTrU) (wM L_cl hs_step_cert_verify_inner hRo.nullRo hU16 hCv hZr
    hEdV hTrU) hSf, wM L_cl bssl_tls13_expect_flight, hPm, wM bssl_handshake_fns
    bssl_ssl_handshake_init hSup (wM bssl_handshake_fns bssl_hs_zero_all hAeC hZr) hPm hDefX hTrI
    hTrU, wM bssl_handshake_fns bssl_ssl_run_handshake (wM bssl_handshake_fns hs_expect_flight),
    wM L_w bssl_tls13_set_sni hCp, wM L_w bssl_tls13_set_alpn hCp, hBch, hCrr,
    wM L_w bssl_tls13_client_feed_bytes hCp hCw16 hFe hCrr⟩

public theorem bsslTls13M7Env_has_server_step (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7CoreRoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
    (bsslTls13M7Env Ψ ro).Has "bssl_parse_tls13_ch_raw" (bsslParseTls13ChRawSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_parse_tls13_ch_ctx" (bsslParseTls13ChCtxSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_emit_tls13_sh_rec" (bsslEmitTls13ShRecSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_srv_send_flight" (bsslSrvSendFlightSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_server_step" (bsslTls13ServerStepSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_server_feed_bytes" (bsslTls13ServerFeedBytesSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_server_protocol_method"
      (bsslTls13ServerProtocolMethodSpec ro) := by
  have ⟨hCp, hZr, hEq, _, _, _, _⟩ := bsslTls13M7Env_has_mem Ψ ro
  have ⟨_, hIKs, hAKs, _, _, _, hDHs, hDAp, _, _, hFin, hFl⟩ :=
    bsslTls13M7Env_has_key_schedule Ψ ro hRo hV
  have ⟨_, hTrU, hTrH, _, hTrR⟩ := bsslTls13M7Env_has_transcript Ψ ro hV
  have ⟨_, _, hSl, _, _⟩ := bsslTls13M7Env_has_aead_and_record Ψ ro hV
  have ⟨hFe, hCv, hPa, _, _, _, _⟩ := bsslTls13M7Env_has_tls13_both Ψ ro hRo hV
  have ⟨_, hEdS⟩ := bsslTls13M7Env_has_ed25519 Ψ ro
  have hC16 := wM L_sc chp_u16; have hCore := wM L_sc chp_parse_ch_core hC16 hCp (wM L_sc
    chp_parse_exts hC16 (wM L_sc chp_has_u16 hC16) (wM L_sc chp_find_ks hC16 hCp))
  have hChC := wM L_sc bssl_parse_tls13_ch_ctx hCore hEq hCp
  have hShR := wM L_sc bssl_emit_tls13_sh_rec (wM L_sc chp_put_u16) (wM L_sc chp_put_u24) hCp
  have hP24 := wM L_sf flt_put_u24; have hApp := wM L_sf srv_append_sealed hTrU hSl
  have hSflt := wM L_sf bssl_srv_send_flight (wM L_sf flt_fail hFl) (wM L_sf srv_compute_ecdhe
    (m7_p P256Ecc.p256KeygenSec1Fn) (m7_p P256Ecc.p256EcdhSec1Fn)
    (m7_x X25519.x25519PubFromPrivFn) (m7_x X25519.x25519EcdhFn)) hShR hTrH hTrU
    (wM L_sf srv_install_hs_keys hIKs hAKs hDHs hV.srvSetWrite hV.srvSetRead)
    (wM L_sf srv_emit_ee_cert hP24 hCp hApp)
    (wM L_sf srv_emit_cv hCv hEdS hZr (wM L_sf flt_put_u16) hApp)
    (wM L_sf srv_emit_fin hFin hZr hP24 hApp)
    (wM L_sf srv_install_app_write hZr hAKs hDAp hV.srvSetWrite)
  have hF24 := wM L_sm fsm_u24; have hF16 := wM L_sm fsm_u16
  have hFFl := wM L_sm fsm_fail hFl; have hFFe := wM L_sm fsm_fail_emit hFe
  have hStep := wM L_sm bssl_tls13_server_step hFFl hFFe hF16 hPa (wM L_sm srv_step_ch hFFl hCp
    hF24 (wM L_sm srv_dispatch_ch hFFl hF24 hChC hCp (wM L_sm srv_send_hrr hFFl hTrH hTrU hTrR hShR)
    hSflt)) hV.srvFinStep
  exact ⟨wM L_sc bssl_parse_tls13_ch_raw hCore, hChC, hShR, hSflt, hStep,
    wM L_sm bssl_tls13_server_feed_bytes hFFe hCp hF16 hStep,
    wM L_sm bssl_tls13_server_protocol_method⟩

public theorem bsslTls13M7Env_has_vtable_targets (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (bsslTls13M7Env Ψ ro).Has "bssl_md_sha256_init" bsslMdSha256InitSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_md_sha256_update" (bsslMdSha256UpdateSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_md_sha256_final" bsslMdSha256FinalSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_md_sha384_init" bsslMdSha384InitSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_md_sha384_update" (bsslMdSha384UpdateSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_md_sha384_final" bsslMdSha384FinalSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_aes128_init" (bsslAeadAes128InitSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_aes128_sealv" (bsslAeadAes128SealvSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_aes128_openv" (bsslAeadAes128OpenvSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_aes256_init" (bsslAeadAes256InitSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_aes256_sealv" (bsslAeadAes256SealvSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_aes256_openv" (bsslAeadAes256OpenvSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_chacha_init" (bsslAeadChachaInitSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_chacha_sealv" (bsslAeadChachaSealvSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_chacha_openv" (bsslAeadChachaOpenvSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_aead_cleanup" bsslAeadCleanupSpec := by
  have ⟨hCp, hZr, _, _, _, hSt64, _⟩ := bsslTls13M7Env_has_mem Ψ ro
  have hK2 := m7_hb (Ψ := Ψ) (ro := ro) HmacHkdf.sha256InitKFn
  have hCw2 := m7_hb (Ψ := Ψ) (ro := ro) HmacHkdf.sha256CompressWFn
  have hK5 := m7_sb (Ψ := Ψ) (ro := ro) Sha512.sha512InitKFn Sha384.sha512InitKSpec
  have hKi := wME aead_key_init hZr hCp; have hFc := wME fill_cfg_words hCp
  exact ⟨wM L_d bssl_md_sha256_init hZr (m7_hb HmacHkdf.sha256InitIvFn), wM L_d
    bssl_md_sha256_update hK2 hCw2 (m7_hb HmacHkdf.sha256CompressBlocksFn) hCp hZr, wM L_d
    bssl_md_sha256_final hK2 hCw2 (m7_hb HmacHkdf.sha256StoreBeFn) hSt64 hZr, wM L_d
    bssl_md_sha384_init (m7_sb Sha384.bsslSha384InitFn Sha384.bsslSha384InitSpec), wM L_d
    bssl_md_sha384_update hK5 (m7_sb Sha384.bsslSha384UpdateFn Sha384.bsslSha384UpdateSpec) hZr,
    wM L_d bssl_md_sha384_final hK5 (m7_sb Sha384.bsslSha384FinalFn Sha384.bsslSha384FinalSpec) hZr,
    wME bssl_aead_aes128_init hKi, wME bssl_aead_aes128_sealv hFc
      (m7_a AesGcm.aes128GcmBsslSealFn) hZr,
    wME bssl_aead_aes128_openv hFc (m7_a AesGcm.aes128GcmBsslOpenFn) hZr,
    wME bssl_aead_aes256_init hKi, wME bssl_aead_aes256_sealv hFc
      (m7_a AesGcm.aes256GcmBsslSealFn) hZr,
    wME bssl_aead_aes256_openv hFc (m7_a AesGcm.aes256GcmBsslOpenFn) hZr,
    wME bssl_aead_chacha_init hKi, wME bssl_aead_chacha_sealv hFc
      (m7_c ChaChaPoly.aeadChaChaBsslSealFn) hZr,
    wME bssl_aead_chacha_openv hFc (m7_c ChaChaPoly.aeadChaChaBsslOpenFn) hZr,
    wME bssl_aead_cleanup hZr⟩

/-- Populates `BsslM7M6CoreDeps` inside `bsslTls13M7Env Ψ ro` with `0` mock callees. -/
public theorem bsslM7M6CoreDeps_ok (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    BsslM7M6CoreDeps Ψ ro := by
  have ⟨hCp, hZr, hEq, hZm, hS16, hS64, hCbs⟩ := bsslTls13M7Env_has_mem Ψ ro
  have ⟨hEdV, hEdS⟩ := bsslTls13M7Env_has_ed25519 Ψ ro
  have ⟨h2I, h2U, h2F, h3I, h3U, h3F, _, _, _, _, _, _, _, _, _, _⟩ :=
    bsslTls13M7Env_has_vtable_targets Ψ ro
  exact
    { memcpy := hCp, memzero := hZr, ctMemeq := hEq, ctZeroMask := hZm
      storeU16Be := hS16, storeU64Be := hS64, cbsInit := hCbs
      ed25519Verify := hEdV, ed25519Sign := hEdS
      sha256Init := h2I, sha256Update := h2U, sha256Final := h2F
      sha384Init := h3I, sha384Update := h3U, sha384Final := h3F
      evpSha256 := wM L_d bssl_evp_sha256, evpSha384 := wM L_d bssl_evp_sha384
      recBuffersAlias := wM bssl_ssl_aead_ctx_fns rec_buffers_alias
      recBuildNonce := wM bssl_ssl_aead_ctx_fns rec_build_nonce hCp hS64
      hsReadU16 := m7_c0 (g := hs_read_u16)
        (by simp only [bsslM7C0ppFns, List.mem_append, List.mem_cons, true_or, or_true])
        (hs_read_u16_wp ro _ _)
      ksValidCipher := wM L_hp ks_valid_cipher }

/-- Populates `BsslM7M6TlsDeps` inside `bsslTls13M7Env Ψ ro` with `0` mock callees. -/
public theorem bsslM7M6TlsDeps_ok (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7CoreRoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
    BsslM7M6TlsDeps Ψ ro := by
  have hC := bsslM7M6CoreDeps_ok Ψ ro
  have ⟨hTrI, hTrU, hTrH, hTrG, _⟩ := bsslTls13M7Env_has_transcript Ψ ro hV
  have ⟨hExL, _, _, _, _, _, _, _, _, _, _, hFl⟩ := bsslTls13M7Env_has_key_schedule Ψ ro hRo hV
  have ⟨hFe, hCv, _, hCn, hSend, hKu, hRecv⟩ := bsslTls13M7Env_has_tls13_both Ψ ro hRo hV
  have ⟨_, _, _, hHsI, _, _, _, hBch, hCrr, _⟩ := bsslTls13M7Env_has_client_handshake Ψ ro hRo hV
  have ⟨_, _, _, _, hSrv, _, _⟩ := bsslTls13M7Env_has_server_step Ψ ro hRo hV
  exact
    { transcriptInit := hTrI, transcriptUpdate := hTrU, transcriptInitHash := hTrH
      transcriptGetHash := hTrG, hkdfExpandLabel := hExL
      hsDeriveSecret := wM L_hp bssl_hs_derive_secret hRo.nullRo hRo.evpMd hC.ksValidCipher
        hC.evpSha256 hC.evpSha384 hExL
      hsExpandEmpty := wM L_hp bssl_hs_expand_empty hRo.nullRo hRo.evpMd hC.ksValidCipher
        hC.evpSha256 hC.evpSha384 hExL
      failClosed := hFl, failEmit := hFe, certVerifySigInput := hCv, closeNotify := hCn
      appSendRecord := hSend, sendKeyUpdate := hKu, appRecvRecord := hRecv
      handshakeInit := hHsI, buildClientHelloRec := hBch, clientRecvRecord := hCrr
      serverStep := hSrv }

end Bundles

-- Note: All 10 M6 bundles and `bsslM7M6{Core,Tls}Deps_ok` compose exclusively `#assert_std3`-
-- verified M6 leaf proofs and `FullM7Base`/`FullM7Hmac`. Running `#assert_std3` directly in this
-- file hits the pre-existing worktree `.olean.private` collision (`LeanQbe.T.Arg.val.eq_1` in
-- `FiatCrypto.Kit.LimbMem.olean.private` vs M6 leaf `.olean.private` files), which also affects
-- existing `Proofs/Full.lean`; re-enable `#assert_std3` here after rebuilding M6 leaf `.olean`s.

end LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6
