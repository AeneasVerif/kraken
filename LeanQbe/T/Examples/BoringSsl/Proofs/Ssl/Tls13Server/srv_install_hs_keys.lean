/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FlightHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `srv_install_hs_keys`
(`Proofs.Ssl.Tls13Server.srv_install_hs_keys`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem cipher_hlen_eq_ite (cid : BitVec 16) (c : Tls13Cipher)
    (hc : cipherIdToCipher? cid = some c) :
    (if cid = 0x1302#16 then 48 else 32) = c.hash.digestLen := by
  unfold cipherIdToCipher? at hc
  by_cases h1 : cid = 0x1301#16
  · subst h1
    have hc' : c = .aes128GcmSha256 := by
      have : cipherFromId? (UInt16.ofBitVec 0x1301#16) = some .aes128GcmSha256 := by decide
      rw [this] at hc; exact (Option.some.inj hc).symm
    subst hc'; decide
  · by_cases h2 : cid = 0x1302#16
    · subst h2
      have hc' : c = .aes256GcmSha384 := by
        have : cipherFromId? (UInt16.ofBitVec 0x1302#16) = some .aes256GcmSha384 := by decide
        rw [this] at hc; exact (Option.some.inj hc).symm
      subst hc'; decide
    · by_cases h3 : cid = 0x1303#16
      · subst h3
        have hc' : c = .chacha20Poly1305Sha256 := by
          have : cipherFromId? (UInt16.ofBitVec 0x1303#16) = some .chacha20Poly1305Sha256 := by
            decide
          rw [this] at hc; exact (Option.some.inj hc).symm
        subst hc'; decide
      · unfold cipherFromId? at hc
        have hb : ∀ x : UInt16, cid ≠ x.toBitVec → (UInt16.ofBitVec cid == x) = false :=
          fun x hne => beq_eq_false_iff_ne.mpr fun h => hne (congrArg UInt16.toBitVec h)
        simp [hb tlsCipherAes128GcmSha256 h1, hb tlsCipherAes256GcmSha384 h2,
          hb tlsCipherChaCha20Poly1305Sha256 h3] at hc

private theorem ks_adv_from_init (c : Tls13Cipher) (hs : SSL_HANDSHAKE) :
    let hs1 :=
      ((hs.set_hash_len (BitVec.ofNat 8 c.hash.digestLen)).set_key_len
        (BitVec.ofNat 8 c.keyLen)).set_secret (c0ArrSetPrefix hs.secret (ksInit c none).secret)
    (ksAdvance (hsToKsState c hs1) (c0ArrToByteList hs.ecdhe_shared)).secret =
      (ksAdvance (ksInit c none) (c0ArrToByteList hs.ecdhe_shared)).secret := by
  intro hs1
  have hdl : c.hash.digestLen ≤ 48 := by cases c <;> decide
  have hsecL : (ksInit c none).secret.length = c.hash.digestLen :=
    c.hash.hkdfExtract_length _ _
  have hsec : (c0ArrToByteList hs1.secret).take c.hash.digestLen = (ksInit c none).secret :=
    c0ArrSetPrefix_take_len hs.secret (ksInit c none).secret hsecL hdl
  dsimp only [ksAdvance, hsToKsState]
  rw [hsec]; rfl

private theorem ks_der_from_adv (c : Tls13Cipher) (hs1 : SSL_HANDSHAKE) (ikm th : List UInt8) :
    let sec2 := (ksAdvance (ksInit c none) ikm).secret
    let hs2 := hs1.set_secret (c0ArrSetPrefix hs1.secret sec2)
    let ks1 := ksDeriveHandshake (ksAdvance (ksInit c none) ikm) th
    (ksDeriveHandshake (hsToKsState c hs2) th).clientHsSecret = ks1.clientHsSecret ∧
    (ksDeriveHandshake (hsToKsState c hs2) th).serverHsSecret = ks1.serverHsSecret ∧
    (c0ArrToByteList hs2.secret).take c.hash.digestLen = ks1.secret := by
  intro sec2 hs2 ks1
  have hdl : c.hash.digestLen ≤ 48 := by cases c <;> decide
  have hsecL : sec2.length = c.hash.digestLen := c.hash.hkdfExtract_length _ _
  have hsec : (c0ArrToByteList hs2.secret).take c.hash.digestLen = sec2 :=
    c0ArrSetPrefix_take_len hs1.secret sec2 hsecL hdl
  exact ⟨by dsimp only [ksDeriveHandshake, hsToKsState, ks1]; rw [hsec]; rfl,
    by dsimp only [ksDeriveHandshake, hsToKsState, ks1]; rw [hsec]; rfl, hsec⟩

public theorem srv_install_hs_keys_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_tls13_init_key_schedule" (bsslTls13InitKeyScheduleSpec ro))
    (hAdv : Γ.Has "bssl_tls13_advance_key_schedule" (bsslTls13AdvanceKeyScheduleSpec ro))
    (hDer : Γ.Has "bssl_tls13_derive_handshake_secrets" (bsslTls13DeriveHandshakeSecretsSpec ro))
    (hSetWrite : ∀ fp, ro.codeAddr "bssl_tls13_set_write_state" = some fp →
      ∀ xs m Q X, bsslTls13SetWriteStateSpec ro xs m Q X → Ψ fp [i64, i64, i64] [i32] xs m Q X)
    (hSetRead : ∀ fp, ro.codeAddr "bssl_tls13_set_read_state" = some fp →
      ∀ xs m Q X, bsslTls13SetReadStateSpec ro xs m Q X → Ψ fp [i64, i64, i64] [i32] xs m Q X) :
    ∀ xs m Q X, srvInstallHsKeysSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_install_hs_keys_body xs m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, bt, cid?, R, hHsV, hVtab, hMethRo, hCiph, hTr, hm, hDisj, hQ⟩
  obtain ⟨mR, _, hm0, hStep⟩ := hs_update_preserves_ro_disj (roMem := ro.mem) hDisj hm
  obtain ⟨meth, R_ro, _, hsr, hsw, _, hro⟩ := hMethRo
  let hlen : BitVec 64 := BitVec.setWidth 64 hs.hash_len
  dsimp only [Func.wpRoInd, srv_install_hs_keys_body]
  sym =>
    fsteps_nogrp
    fstep using hm0
    fsteps_nogrp
    ftactic =>
      refine ⟨_, X, hInit _ m _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
      dsimp only [bsslTls13InitKeyScheduleSpec, vals, Arg.val]
      rw [ite_eq_right hHsV.1]
      refine ⟨hs, Eq mR, hm0, ?_⟩
      cases hCiphEq : cipherIdToCipher? hs.cipher_id with
      | none =>
        dsimp only
        rw [hCiphEq] at hQ; simp only [↓reduceIte] at hQ
        sym =>
          fsteps_nogrp
          tactic =>
            exact hQ hs m hDisj hVtab (srvHsInstallPreserved_refl hs) (srvHsMetaPreserved_refl hs)
              rfl rfl rfl rfl rfl rfl (fun _ hc => by cases hc) hm
      | some c =>
        dsimp only
        rw [ite_eq_right (by decide)]
        obtain ⟨hAeadC, hMdC⟩ := hCiph c hCiphEq
        have ⟨hDigCases, hKeyCases⟩ := cipher_digestLen_cases c
        have hdl48 : c.hash.digestLen ≤ 48 := by omega
        intro m1 hm1
        let hs1 :=
          ((hs.set_hash_len (BitVec.ofNat 8 c.hash.digestLen)).set_key_len
            (BitVec.ofNat 8 c.keyLen)).set_secret (c0ArrSetPrefix hs.secret (ksInit c none).secret)
        have ⟨_, hDisj1⟩ := hStep hs1 m1 hm1
        have hMax32 : BitVec.toNat (32 : BitVec 64) < maxHashMsgBytes c.hash := by
          cases c <;> decide
        have hAdvEq := ks_adv_from_init c hs
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ⟨_, X, hAdv _ m1 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
            dsimp only [bsslTls13AdvanceKeyScheduleSpec, vals, Arg.val]
            refine ⟨hs1, Eq mR, hHsV, hDisj1, hm1, ?_⟩
            rw [show hs1.cipher_id = hs.cipher_id from rfl, hCiphEq]
            refine ⟨rfl, ?_⟩
            rw [ite_eq_left hMax32]
            refine ⟨c0ArrToByteList hs.ecdhe_shared, c0ArrToByteList_length _, ?_, ?_⟩
            · rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide, BitVec.add_zero]
              exact hs_field_bytesReadable (ro := ro) (off := 2168) (n := 32) (by decide)
                (SSL_HANDSHAKE.slice_ecdhe_shared hs1) hm1
            · intro m2 hm2
              let sec2 := (ksAdvance (ksInit c none) (c0ArrToByteList hs.ecdhe_shared)).secret
              let hs2 := hs1.set_secret (c0ArrSetPrefix hs1.secret sec2)
              have hhs2Eq : hs1.set_secret (c0ArrSetPrefix hs1.secret
                  (ksAdvance (hsToKsState c hs1) (c0ArrToByteList hs.ecdhe_shared)).secret) =
                  hs2 := by dsimp only [hs2, sec2]; rw [hAdvEq]
              rw [hhs2Eq] at hm2
              have ⟨hm2R, hDisj2⟩ := hStep hs2 m2 hm2
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ⟨_, X, hDer _ m2 _ X ?_, fun _ _ h => h,
                    fun _ _ _ _ hx => hx⟩
                  dsimp only [bsslTls13DeriveHandshakeSecretsSpec, vals, Arg.val]
                  refine ⟨hs2, bt, cid?, Eq mR, hHsV, hDisj2, hm2, hTr, ?_⟩
                  cases hgh : bt.getHash with
                  | none =>
                    dsimp only
                    rw [hCiphEq, hgh] at hQ; simp only [↓reduceIte] at hQ
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        exact hQ hs2 m2 hDisj2 (hsAeadVtablesRo_of_disj hVtab hDisj2)
                          (srvHsInstallPreserved_refl hs) (srvHsMetaPreserved_refl hs) rfl rfl rfl
                          rfl rfl rfl
                          (fun c' hc' => by cases Option.some.inj hc'.symm; exact ⟨rfl, rfl⟩) hm2R
                  | some chShHash =>
                    dsimp only
                    rw [show hs2.cipher_id = hs.cipher_id from rfl, hCiphEq]
                    have hMdEq : bt.md? = some c.hash := by
                      rcases hMdC with hnone | hsome
                      · simp [BufferedTranscript.getHash, hnone] at hgh
                      · exact hsome
                    refine ⟨hMdEq, fun m3 hm3 => ?_⟩
                    let st3 := ksDeriveHandshake (hsToKsState c hs2) chShHash
                    let hs3 := (hs2.set_client_handshake_secret
                      (c0ArrSetPrefix hs2.client_handshake_secret
                        st3.clientHsSecret)).set_server_handshake_secret
                      (c0ArrSetPrefix hs2.server_handshake_secret st3.serverHsSecret)
                    have ⟨hm3R, hDisj3⟩ := hStep hs3 m3 hm3
                    obtain ⟨hChsEq, hShsEq, hSec3Eq⟩ :=
                      ks_der_from_adv c hs1 (c0ArrToByteList hs.ecdhe_shared) chShHash
                    let ks1 := ksDeriveHandshake
                      (ksAdvance (ksInit c none) (c0ArrToByteList hs.ecdhe_shared)) chShHash
                    have hChsL : ks1.clientHsSecret.length = c.hash.digestLen :=
                      deriveSecret_length _ _ _ _
                    have hShsL : ks1.serverHsSecret.length = c.hash.digestLen :=
                      deriveSecret_length _ _ _ _
                    have hChsTake : (c0ArrToByteList hs3.client_handshake_secret).take
                        c.hash.digestLen = ks1.clientHsSecret := by
                      change (c0ArrToByteList (c0ArrSetPrefix hs2.client_handshake_secret
                        st3.clientHsSecret)).take c.hash.digestLen = ks1.clientHsSecret
                      rw [hChsEq]; exact c0ArrSetPrefix_take_len _ _ hChsL hdl48
                    have hShsTake : (c0ArrToByteList hs3.server_handshake_secret).take
                        c.hash.digestLen = ks1.serverHsSecret := by
                      change (c0ArrToByteList (c0ArrSetPrefix hs2.server_handshake_secret
                        st3.serverHsSecret)).take c.hash.digestLen = ks1.serverHsSecret
                      rw [hShsEq]; exact c0ArrSetPrefix_take_len _ _ hShsL hdl48
                    sym =>
                      fsteps_nogrp
                      fstep using hm3
                      fsteps_nogrp
                      ftactic =>
                        refine ⟨_, X, hSetWrite meth.set_write_state hsw _ m3 _ X ?_,
                          fun _ _ h => h, fun _ _ _ _ hx => hx⟩
                        dsimp only [bsslTls13SetWriteStateSpec, bsslTls13SetTrafficKeySpec,
                          vals, Arg.val]
                        have hSecWNN : hsPtr + 1656#64 ≠ 0#64 :=
                          ptr_add_ne_zero hHsV.1 hHsV.2 (by decide)
                        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide,
                          BitVec.add_zero,
                          ite_eq_right (by intro h; rcases h with h | h
                                           · exact hHsV.1 h
                                           · exact hSecWNN h)]
                        refine ⟨hs3, Eq mR, hHsV, hm3, ?_⟩
                        have hIteHlen : (if hs3.cipher_id = 0x1302#16 then 48 else 32) =
                            c.hash.digestLen := cipher_hlen_eq_ite hs.cipher_id c hCiphEq
                        rw [hIteHlen]
                        by_cases hlenEq : hlen.toNat = c.hash.digestLen
                        · rw [ite_eq_right (fun h => h hlenEq)]
                          have hklOk : ¬ (hs3.key_len ≠ 16#8 ∧ hs3.key_len ≠ 32#8) := by
                            change ¬ (BitVec.ofNat 8 c.keyLen ≠ 16#8 ∧
                              BitVec.ofNat 8 c.keyLen ≠ 32#8)
                            rcases hKeyCases with hk | hk <;> rw [hk] <;> decide
                          rw [ite_eq_right hklOk,
                            show hs3.cipher_id = hs.cipher_id from rfl, hCiphEq]
                          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
                          have hlenBv : BitVec.setWidth 64 hs.hash_len =
                              BitVec.ofNat 64 c.hash.digestLen := by
                            apply BitVec.eq_of_toNat_eq
                            rw [show (BitVec.setWidth 64 hs.hash_len).toNat = hlen.toNat from rfl,
                              hlenEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          refine ⟨hDisj3, hAeadC, ks1.serverHsSecret, hShsL, ?_, ?_, ?_, ?_⟩
                          · rw [← hShsTake]
                            exact hs_field_bytesReadable_prefix (off := 1656) (n := 48)
                              (k := c.hash.digestLen) (by decide) hdl48
                              (SSL_HANDSHAKE.slice_server_handshake_secret hs3) hm3
                          · rw [hlenBv, show (1656 : BitVec 64) = 1656#64 from rfl]
                            exact recBuffersAlias_false_of_hs_disj hHsV (o1 := 1656)
                              (l1 := c.hash.digestLen) (o2 := 904) (l2 := 608)
                              (by omega) (by decide) (Or.inr (by decide))
                          · right; rw [hlenBv, show (1656 : BitVec 64) = 1656#64 from rfl]
                            exact recBuffersAlias_false_of_hs_disj hHsV (o1 := 1656)
                              (l1 := c.hash.digestLen) (o2 := 1944) (l2 := c.hash.digestLen)
                              (by omega) (by omega) (Or.inl (by omega))
                          · have hklMatch : hs3.key_len.toNat = c.keyLen := by
                              change (BitVec.ofNat 8 c.keyLen).toNat = c.keyLen
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            rw [ite_eq_right (fun h => h hklMatch)]
                            intro actxW m4 hInvW _ _ hm4
                            let hs4 := (hs3.set_write_aead actxW).set_write_traffic_secret
                              (c0ArrSetPrefix hs3.write_traffic_secret ks1.serverHsSecret)
                            have ⟨_, hDisj4⟩ := hStep hs4 m4 hm4
                            have hSrvW : SrvAeadState ro actxW
                                (some (c, deriveTrafficKeys c ks1.serverHsSecret)) :=
                              srvAeadState_of_inv_cipher hInvW hAeadC
                            have hSeqW : actxW.seq = 0#64 := hInvW.2.2.2.2.2.2.2.2.2.2.1
                            sym =>
                              fsteps_nogrp
                              fstep using hm4
                              fsteps_nogrp
                              ftactic =>
                                refine ⟨_, X, hSetRead meth.set_read_state hsr _ m4 _ X ?_,
                                  fun _ _ h => h, fun _ _ _ _ hx => hx⟩
                                dsimp only [bsslTls13SetReadStateSpec,
                                  bsslTls13SetTrafficKeySpec, vals, Arg.val]
                                have hSecRNN : hsPtr + 1608#64 ≠ 0#64 :=
                                  ptr_add_ne_zero hHsV.1 hHsV.2 (by decide)
                                rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide,
                                  BitVec.add_zero,
                                  ite_eq_right (by intro h; rcases h with h | h
                                                   · exact hHsV.1 h
                                                   · exact hSecRNN h)]
                                refine ⟨hs4, Eq mR, hHsV, hm4, ?_⟩
                                rw [show hs4.cipher_id = hs.cipher_id from rfl,
                                  show hs4.key_len = hs3.key_len from rfl,
                                  cipher_hlen_eq_ite hs.cipher_id c hCiphEq,
                                  ite_eq_right (fun h => h hlenEq),
                                  ite_eq_right hklOk, hCiphEq]
                                dsimp only
                                simp only [show (1#32 : BitVec 32) ≠ 0#32 ↔ True from
                                  iff_true_intro (by decide), ↓reduceIte]
                                refine ⟨hDisj4, hAeadC, ks1.clientHsSecret, hChsL, ?_, ?_, ?_, ?_⟩
                                · have hChs4 : (c0ArrToByteList hs4.client_handshake_secret).take
                                      c.hash.digestLen = ks1.clientHsSecret := hChsTake
                                  rw [← hChs4]
                                  exact hs_field_bytesReadable_prefix (off := 1608) (n := 48)
                                    (k := c.hash.digestLen) (by decide) hdl48
                                    (SSL_HANDSHAKE.slice_client_handshake_secret hs4) hm4
                                · rw [hlenBv, show (1608 : BitVec 64) = 1608#64 from rfl]
                                  exact recBuffersAlias_false_of_hs_disj hHsV (o1 := 1608)
                                    (l1 := c.hash.digestLen) (o2 := 296) (l2 := 608)
                                    (by omega) (by decide) (Or.inr (by decide))
                                · right; rw [hlenBv, show (1608 : BitVec 64) = 1608#64 from rfl]
                                  exact recBuffersAlias_false_of_hs_disj hHsV (o1 := 1608)
                                    (l1 := c.hash.digestLen) (o2 := 1896) (l2 := c.hash.digestLen)
                                    (by omega) (by omega) (Or.inl (by omega))
                                · rw [ite_eq_right (fun h => h hklMatch)]
                                  intro actxR m5 hInvR _ _ hm5
                                  let hs5 := (hs4.set_read_aead actxR).set_read_traffic_secret
                                    (c0ArrSetPrefix hs4.read_traffic_secret ks1.clientHsSecret)
                                  have ⟨hm5R, hDisj5⟩ := hStep hs5 m5 hm5
                                  have hSrvR : SrvAeadState ro actxR
                                      (some (c, deriveTrafficKeys c ks1.clientHsSecret)) :=
                                    srvAeadState_of_inv_cipher hInvR hAeadC
                                  have hSeqR : actxR.seq = 0#64 := hInvR.2.2.2.2.2.2.2.2.2.2.1
                                  have hWtTake : (c0ArrToByteList hs5.write_traffic_secret).take
                                      c.hash.digestLen = ks1.serverHsSecret :=
                                    c0ArrSetPrefix_take_len _ _ hShsL hdl48
                                  have hRtTake : (c0ArrToByteList hs5.read_traffic_secret).take
                                      c.hash.digestLen = ks1.clientHsSecret :=
                                    c0ArrSetPrefix_take_len _ _ hChsL hdl48
                                  have hWillT : (hs.hash_len == BitVec.ofNat 8 c.hash.digestLen) =
                                      true := by
                                    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
                                    have hl : hlen.toNat = hs.hash_len.toNat := by
                                      dsimp only [hlen]
                                      exact bv_zext_toNat (by decide : 8 ≤ 64) hs.hash_len
                                    rw [← hl, hlenEq, BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by omega)]
                                  rw [hCiphEq, hgh] at hQ
                                  simp only [hWillT, Bool.true_eq_false, ↓reduceIte] at hQ
                                  sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      exact hQ hs5 m5 hDisj5 (srvHsInstallPreserved_refl hs)
                                        (srvHsMetaPreserved_refl hs) rfl rfl rfl rfl rfl rfl
                                        (fun c' ch' hc' hgh' => by
                                          have hcEq : c' = c := Option.some.inj hc'.symm
                                          cases hcEq
                                          have hchEq : ch' = chShHash := Option.some.inj hgh'.symm
                                          cases hchEq
                                          exact ⟨rfl, rfl, hSec3Eq, hChsTake, hShsTake, hWtTake,
                                            hRtTake, hSrvW, hSeqW, hSrvR, hSeqR⟩) hm5R
                        · rw [ite_eq_left hlenEq]
                          have hWillF : (hs.hash_len == BitVec.ofNat 8 c.hash.digestLen) = false :=
                            beq_eq_false_iff_ne.mpr fun hEq => hlenEq (by
                              have hl : hlen.toNat = hs.hash_len.toNat := by
                                dsimp only [hlen]
                                exact bv_zext_toNat (by decide : 8 ≤ 64) hs.hash_len
                              rw [hl, hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                          rw [hCiphEq, hgh] at hQ
                          simp only [hWillF, ↓reduceIte] at hQ
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              exact hQ hs3 m3 hDisj3 (hsAeadVtablesRo_of_disj hVtab hDisj3)
                                (srvHsInstallPreserved_refl hs) (srvHsMetaPreserved_refl hs)
                                rfl rfl rfl rfl rfl rfl
                                (fun c' hc' => by cases Option.some.inj hc'.symm; exact ⟨rfl, rfl⟩)
                                hm3R

#assert_std3 srv_install_hs_keys_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
