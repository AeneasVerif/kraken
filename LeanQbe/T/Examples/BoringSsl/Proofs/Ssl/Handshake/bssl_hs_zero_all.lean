/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_hs_zero_all` (`Proofs.Ssl.Handshake.bssl_hs_zero_all`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "zhs " hZ:ident "," p:ident "," off:term "," n:term "," setFn:ident ","
    setThm:ident : grind =>
  `(grind| (
    fcall! (hs_memzero_call $hZ $p $off $n (fun s => $setFn s (c0ArrZero $n)) (by decide)
      (fun s => by have h := $setThm s (c0ArrZero $n); rwa [c0ArrToBytes_c0ArrZero] at h))
    fsteps))

private theorem bssl_hs_zero_all_struct_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hClean : Γ.Has "bssl_aead_ctx_cleanup" (bsslAeadCtxCleanupSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post []) (X : XPost)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hQ : ∀ m', (Eq ((hsZeroPreservingTranscript hs).At hsPtr) ⋆ R) m' → Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_hs_zero_all_body (hsPtr, ()) m Q X := by
  have hCleanRd := hs_aead_cleanup_null_call hClean hsPtr true
  have hCleanWr := hs_aead_cleanup_null_call hClean hsPtr false
  simp only [Bool.false_eq_true, ↓reduceIte] at hCleanRd hCleanWr
  dsimp only [Func.wpRoInd, bssl_hs_zero_all_body]
  open SSL_HANDSHAKE in
  sym =>
    fsteps; fcall! hCleanRd; fsteps; fcall! hCleanWr; fsteps
    zhs hZero, hsPtr, 1512, 48, set_secret, set_secret_toBytes
    zhs hZero, hsPtr, 1560, 48, set_early_traffic_secret, set_early_traffic_secret_toBytes
    zhs hZero, hsPtr, 1608, 48, set_client_handshake_secret, set_client_handshake_secret_toBytes
    zhs hZero, hsPtr, 1656, 48, set_server_handshake_secret, set_server_handshake_secret_toBytes
    zhs hZero, hsPtr, 1704, 48, set_client_traffic_secret_0, set_client_traffic_secret_0_toBytes
    zhs hZero, hsPtr, 1752, 48, set_server_traffic_secret_0, set_server_traffic_secret_0_toBytes
    zhs hZero, hsPtr, 1800, 48, set_exporter_secret, set_exporter_secret_toBytes
    zhs hZero, hsPtr, 1848, 48, set_resumption_master_secret, set_resumption_master_secret_toBytes
    zhs hZero, hsPtr, 1896, 48, set_read_traffic_secret, set_read_traffic_secret_toBytes
    zhs hZero, hsPtr, 1944, 48, set_write_traffic_secret, set_write_traffic_secret_toBytes
    zhs hZero, hsPtr, 1992, 48, set_expected_verify_data, set_expected_verify_data_toBytes
    zhs hZero, hsPtr, 2040, 32, set_client_random, set_client_random_toBytes
    zhs hZero, hsPtr, 2072, 32, set_server_random, set_server_random_toBytes
    zhs hZero, hsPtr, 2104, 32, set_ecdhe_private, set_ecdhe_private_toBytes
    zhs hZero, hsPtr, 2136, 32, set_ecdhe_public, set_ecdhe_public_toBytes
    zhs hZero, hsPtr, 2168, 32, set_ecdhe_shared, set_ecdhe_shared_toBytes
    zhs hZero, hsPtr, 2200, 32, set_peer_pubkey, set_peer_pubkey_toBytes
    zhs hZero, hsPtr, 2248, 32, set_trusted_root_pubkey, set_trusted_root_pubkey_toBytes
    zhs hZero, hsPtr, 2280, 32, set_legacy_session_id, set_legacy_session_id_toBytes
    zhs hZero, hsPtr, 2322, 126, set_hrr_cookie, set_hrr_cookie_toBytes
    zhs hZero, hsPtr, 2464, 65, set_ecdhe_public_p256, set_ecdhe_public_p256_toBytes
    zhs hZero, hsPtr, 2529, 65, set_peer_ecdhe_p256, set_peer_ecdhe_p256_toBytes
    zhs hZero, hsPtr, 2594, 6, set__pad_p256, set__pad_p256_toBytes
    zhs hZero, hsPtr, 2600, 64, set_sni, set_sni_toBytes
    zhs hZero, hsPtr, 2664, 32, set_alpn, set_alpn_toBytes
    tactic =>
      rename_i mF hmF
      refine (congrArg (fun x : SSL_HANDSHAKE => (Eq (x.toBytes.At hsPtr) ⋆ R) mF) ?_).mp hmF
      rfl

/-- `bssl_hs_zero_all(hs)` zeroes ALL scalar fields, cleans both AEAD contexts, zeroes ALL `25`
byte arrays (including all `19` secret/key/random/cookie/P-256/SNI/ALPN arrays), and preserves
`hs.transcript`, accepting both `Eq (hs.At hsPtr)` and uninitialized `region hsPtr 2752`. -/
public theorem bssl_hs_zero_all_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hClean : Γ.Has "bssl_aead_ctx_cleanup" (bsslAeadCtxCleanupSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslHsZeroAllSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_hs_zero_all_body a m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X (⟨hs, R, hm, hQ⟩ | ⟨R, hm, hQ⟩)
  · exact bssl_hs_zero_all_struct_wp ro Γ Ψ hClean hZero hsPtr hs R m Q X hm hQ
  · rcases sep_iff.mp hm with ⟨_, m2, hu, hd, ⟨bs, hbsL, rfl⟩, hR⟩
    let hs := SSL_HANDSHAKE.fromBytes bs
    have htb : hs.toBytes = bs := SSL_HANDSHAKE.toBytes_fromBytes bs hbsL
    have hmHs : (Eq (hs.At hsPtr) ⋆ R) m :=
      sep_iff.mpr ⟨hs.At hsPtr, m2, by rwa [show hs.At hsPtr = bs.At hsPtr by rw [← htb]],
        by rwa [show hs.At hsPtr = bs.At hsPtr by rw [← htb]], rfl, hR⟩
    exact bssl_hs_zero_all_struct_wp ro Γ Ψ hClean hZero hsPtr hs R m Q X hmHs
      (fun m' hm' => hQ (hsZeroPreservingTranscript hs) m' rfl hm')

#assert_std3 bssl_hs_zero_all_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake
