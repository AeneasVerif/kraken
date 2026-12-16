/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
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
# WP Soundness Proof for `srv_install_app_write`
(`Proofs.Ssl.Tls13Server.srv_install_app_write`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem cipher_hlen_eq_ite_app (cid : BitVec 16) (c : Tls13Cipher)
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

private theorem ks_app_from_adv (c : Tls13Cipher) (hs1 : SSL_HANDSHAKE) (th : List UInt8) :
    let hlen := c.hash.digestLen
    let adv := ksAdvance (hsToKsState c hs1) (List.replicate hlen 0)
    let hs2 := hs1.set_secret (c0ArrSetPrefix hs1.secret adv.secret)
    let ksApp := ksDeriveApplication adv th
    (ksDeriveApplication (hsToKsState c hs2) th).clientTrafficSecret0 = ksApp.clientTrafficSecret0 ∧
    (ksDeriveApplication (hsToKsState c hs2) th).serverTrafficSecret0 = ksApp.serverTrafficSecret0 ∧
    (ksDeriveApplication (hsToKsState c hs2) th).exporterSecret = ksApp.exporterSecret ∧
    (c0ArrToByteList hs2.secret).take hlen = ksApp.secret := by
  intro hlen adv hs2 ksApp
  have hdl : hlen ≤ 48 := by cases c <;> decide
  have hsecL : adv.secret.length = hlen := c.hash.hkdfExtract_length _ _
  have hsec : (c0ArrToByteList hs2.secret).take hlen = adv.secret :=
    c0ArrSetPrefix_take_len hs1.secret adv.secret hsecL hdl
  exact ⟨by dsimp only [ksDeriveApplication, hsToKsState, ksApp]; rw [hsec]; rfl,
    by dsimp only [ksDeriveApplication, hsToKsState, ksApp]; rw [hsec]; rfl,
    by dsimp only [ksDeriveApplication, hsToKsState, ksApp]; rw [hsec]; rfl, hsec⟩

public theorem srv_install_app_write_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAdv : Γ.Has "bssl_tls13_advance_key_schedule" (bsslTls13AdvanceKeyScheduleSpec ro))
    (hDer : Γ.Has "bssl_tls13_derive_application_secrets"
      (bsslTls13DeriveApplicationSecretsSpec ro))
    (hSetWrite : ∀ fp, ro.codeAddr "bssl_tls13_set_write_state" = some fp →
      ∀ xs m Q X, bsslTls13SetWriteStateSpec ro xs m Q X → Ψ fp [i64, i64, i64] [i32] xs m Q X) :
    ∀ xs m Q X, srvInstallAppWriteSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_install_app_write_body xs m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, c, chSfHash, R, hHsV, _, hMethRo, hCiphEq, hHlenC, hKlenC, hAeadC, hMdEq, hgh,
     hTr, hm, hDisj, hQ⟩
  obtain ⟨mR, _, hm0, hStep⟩ := hs_update_preserves_ro_disj (roMem := ro.mem) hDisj hm
  obtain ⟨meth, R_ro, _, _, hsw, _, hro⟩ := hMethRo
  let hlen : BitVec 64 := BitVec.setWidth 64 hs.hash_len
  have ⟨hDigCases, hKeyCases⟩ := cipher_digestLen_cases c
  have hdl48 : c.hash.digestLen ≤ 48 := by omega
  have hHlenToNat : hlen.toNat = c.hash.digestLen := by
    dsimp only [hlen]; rw [hHlenC, bv_zext_toNat (by decide : 8 ≤ 64),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hHlenBv : BitVec.setWidth 64 hs.hash_len = BitVec.ofNat 64 c.hash.digestLen := by
    apply BitVec.eq_of_toNat_eq
    rw [show (BitVec.setWidth 64 hs.hash_len).toNat = hlen.toNat from rfl,
      hHlenToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMaxH : hlen.toNat < maxHashMsgBytes c.hash := by
    rw [hHlenToNat]; cases c <;> decide
  dsimp only [Func.wpRoInd, srv_install_app_write_body]
  sym =>
    fsteps_nogrp
    fstep using hm0
    fsteps_nogrp
    ftactic =>
      have hEvdSp := hs_split_evd hsPtr hs hm0
      refine ⟨_, X, hMemzero _ m _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
      dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide, BitVec.add_zero]
      refine ⟨_, by fperm hEvdSp, fun m1 hm1 => ?_⟩
      let hs1 := hs.set_expected_verify_data (c0ArrZero 48)
      have hm1' : (Eq (hs1.At hsPtr) ⋆ Eq mR) m1 := hs_repack_evd_zero hsPtr hs (by fperm hm1)
      have ⟨_, hDisj1⟩ := hStep hs1 m1 hm1'
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨_, X, hAdv _ m1 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
          dsimp only [bsslTls13AdvanceKeyScheduleSpec, vals, Arg.val]
          refine ⟨hs1, Eq mR, hHsV, hDisj1, hm1', ?_⟩
          rw [show hs1.cipher_id = hs.cipher_id from rfl, hCiphEq]
          dsimp only
          refine ⟨hHlenC, ?_⟩
          rw [ite_eq_left hMaxH]
          have hZeroTake : (c0ArrToByteList hs1.expected_verify_data).take c.hash.digestLen =
              List.replicate c.hash.digestLen 0 := by
            change (c0ArrToByteList (c0ArrZero 48)).take c.hash.digestLen = _
            rw [c0ArrToByteList_zero, List.take_replicate, Nat.min_eq_left hdl48]
          refine ⟨List.replicate c.hash.digestLen 0, by rw [List.length_replicate, hHlenToNat],
            ?_, fun m2 hm2 => ?_⟩
          · rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide,
              BitVec.add_zero, ← hZeroTake]
            exact hs_field_bytesReadable_prefix (off := 1992) (n := 48)
              (k := c.hash.digestLen) (by decide) hdl48
              (SSL_HANDSHAKE.slice_expected_verify_data hs1) hm1'
          · let adv := ksAdvance (hsToKsState c hs) (List.replicate c.hash.digestLen 0)
            let hs2 := hs1.set_secret (c0ArrSetPrefix hs1.secret adv.secret)
            have ⟨_, hDisj2⟩ := hStep hs2 m2 hm2
            sym =>
              fsteps_nogrp
              ftactic =>
                refine ⟨_, X, hDer _ m2 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
                dsimp only [bsslTls13DeriveApplicationSecretsSpec, vals, Arg.val]
                refine ⟨hs2, bt, cid?, Eq mR, hHsV, hDisj2, hm2, hTr, ?_⟩
                rw [hgh, show hs2.cipher_id = hs.cipher_id from rfl, hCiphEq]
                dsimp only
                refine ⟨hMdEq, fun m3 hm3 => ?_⟩
                let st3 := ksDeriveApplication (hsToKsState c hs2) chSfHash
                let hs3 := ((hs2.set_client_traffic_secret_0
                  (c0ArrSetPrefix hs2.client_traffic_secret_0
                    st3.clientTrafficSecret0)).set_server_traffic_secret_0
                  (c0ArrSetPrefix hs2.server_traffic_secret_0
                    st3.serverTrafficSecret0)).set_exporter_secret
                  (c0ArrSetPrefix hs2.exporter_secret st3.exporterSecret)
                have ⟨_, hDisj3⟩ := hStep hs3 m3 hm3
                obtain ⟨hCapEq, hSapEq, hExpEq, hSec3Eq⟩ := ks_app_from_adv c hs1 chSfHash
                let ksApp := ksDeriveApplication adv chSfHash
                have hCapL : ksApp.clientTrafficSecret0.length = c.hash.digestLen :=
                  deriveSecret_length _ _ _ _
                have hSapL : ksApp.serverTrafficSecret0.length = c.hash.digestLen :=
                  deriveSecret_length _ _ _ _
                have hExpL : ksApp.exporterSecret.length = c.hash.digestLen :=
                  deriveSecret_length _ _ _ _
                have hCapTake : (c0ArrToByteList hs3.client_traffic_secret_0).take
                    c.hash.digestLen = ksApp.clientTrafficSecret0 := by
                  have heq : (c0ArrToByteList hs3.client_traffic_secret_0).take c.hash.digestLen =
                      (c0ArrToByteList (c0ArrSetPrefix hs2.client_traffic_secret_0
                        ksApp.clientTrafficSecret0)).take c.hash.digestLen := by
                    change (c0ArrToByteList (c0ArrSetPrefix hs2.client_traffic_secret_0
                      st3.clientTrafficSecret0)).take c.hash.digestLen = _
                    have hst : st3.clientTrafficSecret0 = ksApp.clientTrafficSecret0 := hCapEq
                    rw [hst]
                  rw [heq]; exact c0ArrSetPrefix_take_len _ _ hCapL hdl48
                have hSapTake : (c0ArrToByteList hs3.server_traffic_secret_0).take
                    c.hash.digestLen = ksApp.serverTrafficSecret0 := by
                  have heq : (c0ArrToByteList hs3.server_traffic_secret_0).take c.hash.digestLen =
                      (c0ArrToByteList (c0ArrSetPrefix hs2.server_traffic_secret_0
                        ksApp.serverTrafficSecret0)).take c.hash.digestLen := by
                    change (c0ArrToByteList (c0ArrSetPrefix hs2.server_traffic_secret_0
                      st3.serverTrafficSecret0)).take c.hash.digestLen = _
                    have hst : st3.serverTrafficSecret0 = ksApp.serverTrafficSecret0 := hSapEq
                    rw [hst]
                  rw [heq]; exact c0ArrSetPrefix_take_len _ _ hSapL hdl48
                have hExpTake : (c0ArrToByteList hs3.exporter_secret).take
                    c.hash.digestLen = ksApp.exporterSecret := by
                  have heq : (c0ArrToByteList hs3.exporter_secret).take c.hash.digestLen =
                      (c0ArrToByteList (c0ArrSetPrefix hs2.exporter_secret
                        ksApp.exporterSecret)).take c.hash.digestLen := by
                    change (c0ArrToByteList (c0ArrSetPrefix hs2.exporter_secret
                      st3.exporterSecret)).take c.hash.digestLen = _
                    have hst : st3.exporterSecret = ksApp.exporterSecret := hExpEq
                    rw [hst]
                  rw [heq]; exact c0ArrSetPrefix_take_len _ _ hExpL hdl48
                have hklOk : ¬ (hs3.key_len ≠ 16#8 ∧ hs3.key_len ≠ 32#8) := by
                  rw [show hs3.key_len = hs.key_len from rfl, hKlenC]
                  rcases hKeyCases with hk | hk <;> rw [hk] <;> decide
                have hklMatch : hs3.key_len.toNat = c.keyLen := by
                  rw [show hs3.key_len = hs.key_len from rfl, hKlenC, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fsteps_nogrp
                  fstep using hm3
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨_, X, hSetWrite meth.set_write_state hsw _ m3 _ X ?_,
                      fun _ _ h => h, fun _ _ _ _ hx => hx⟩
                    dsimp only [bsslTls13SetWriteStateSpec, bsslTls13SetTrafficKeySpec,
                      vals, Arg.val]
                    have hSecNN : hsPtr + 1752#64 ≠ 0#64 :=
                      ptr_add_ne_zero hHsV.1 hHsV.2 (by decide)
                    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide,
                      BitVec.add_zero,
                      ite_eq_right (by intro h; rcases h with h | h
                                       · exact hHsV.1 h
                                       · exact hSecNN h)]
                    refine ⟨hs3, Eq mR, hHsV, hm3, ?_⟩
                    rw [show hs3.cipher_id = hs.cipher_id from rfl,
                      cipher_hlen_eq_ite_app hs.cipher_id c hCiphEq,
                      ite_eq_right (fun h => h hHlenToNat),
                      ite_eq_right hklOk, hCiphEq]
                    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
                    refine ⟨hDisj3, hAeadC, ksApp.serverTrafficSecret0, hSapL, ?_, ?_, ?_, ?_⟩
                    · rw [← hSapTake]
                      exact hs_field_bytesReadable_prefix (off := 1752) (n := 48)
                        (k := c.hash.digestLen) (by decide) hdl48
                        (SSL_HANDSHAKE.slice_server_traffic_secret_0 hs3) hm3
                    · rw [hHlenBv, show (1752 : BitVec 64) = 1752#64 from rfl]
                      exact recBuffersAlias_false_of_hs_disj hHsV (o1 := 1752)
                        (l1 := c.hash.digestLen) (o2 := 904) (l2 := 608)
                        (by omega) (by decide) (Or.inr (by decide))
                    · right; rw [hHlenBv, show (1752 : BitVec 64) = 1752#64 from rfl]
                      exact recBuffersAlias_false_of_hs_disj hHsV (o1 := 1752)
                        (l1 := c.hash.digestLen) (o2 := 1944) (l2 := c.hash.digestLen)
                        (by omega) (by omega) (Or.inl (by omega))
                    · rw [ite_eq_right (fun h => h hklMatch)]
                      intro actxW m4 hInvW _ _ hm4
                      let hs4 := (hs3.set_write_aead actxW).set_write_traffic_secret
                        (c0ArrSetPrefix hs3.write_traffic_secret ksApp.serverTrafficSecret0)
                      have ⟨hm4R, hDisj4⟩ := hStep hs4 m4 hm4
                      have hSrvW : SrvAeadState ro actxW
                          (some (c, deriveTrafficKeys c ksApp.serverTrafficSecret0)) :=
                        srvAeadState_of_inv_cipher hInvW hAeadC
                      have hSeqW : actxW.seq = 0#64 := hInvW.2.2.2.2.2.2.2.2.2.2.1
                      have hWtTake : (c0ArrToByteList hs4.write_traffic_secret).take
                          c.hash.digestLen = ksApp.serverTrafficSecret0 :=
                        c0ArrSetPrefix_take_len _ _ hSapL hdl48
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact hQ hs4 m4 hDisj4 (srvHsInstallPreserved_refl hs)
                            (srvHsMetaPreserved_refl hs) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                            rfl rfl hSec3Eq hCapTake hSapTake hExpTake hWtTake hSrvW hSeqW hm4R

#assert_std3 srv_install_app_write_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
