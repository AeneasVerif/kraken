/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `hs_sh_set_read_inner`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `hs_sh_set_read_inner(hs)` advances the key schedule by `ecdhe_shared`, derives handshake
secrets against `bt.getHash`, and installs `read_aead` / `read_traffic_secret` via
`.callInd hs->method->set_read_state`. -/
public theorem hs_sh_set_read_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAdv : Γ.Has "bssl_tls13_advance_key_schedule" (bsslTls13AdvanceKeyScheduleSpec ro))
    (hDerHs : Γ.Has "bssl_tls13_derive_handshake_secrets" (bsslTls13DeriveHandshakeSecretsSpec ro))
    (hSetRd : ProtocolMethodSetReadOk ro Ψ) :
    ∀ xs m Q X, hsShSetReadInnerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_sh_set_read_inner_body xs m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, bt, cid?, R, hv, hdisj, hm, htr, hrest⟩
  unfold Func.wpRoInd hs_sh_set_read_inner_body
  obtain ⟨m_rem, hm_eq, hRm⟩ := sep_eq_rem_intro hm
  sym =>
    fsteps_nogrp
    ftactic =>
      cases hcip : cipherIdToCipher? hs.cipher_id with
      | none =>
        rw [hcip] at hrest
        refine wpRoInd_call_m hAdv ?_
        refine ⟨hs, Eq m_rem, hv, hdisj, hm_eq, ?_⟩
        rw [hcip]
        exact wpRoInd_if_zero_ret80 (fun _ => hrest) (fun h => absurd rfl h)
      | some c =>
        rw [hcip] at hrest
        rcases hrest with ⟨hhl, hrest⟩
        let ksAdv := Spec.ksAdvance (hsToKsState c hs) (c0ArrToByteList hs.ecdhe_shared)
        let hs1 := hs.set_secret (c0ArrSetPrefix hs.secret ksAdv.secret)
        have hbrSh : BytesReadable ro m (hsPtr + 2168#64) (c0ArrToByteList hs.ecdhe_shared) :=
          hs_bytesReadable_field (off := 2168) (n := 32) (by decide)
            (SSL_HANDSHAKE.slice_ecdhe_shared hs) hm
        have h32Lt : (32 : BitVec 64).toNat < maxHashMsgBytes c.hash := by
          cases c <;> decide
        refine wpRoInd_call_m hAdv ?_
        dsimp only [bsslTls13AdvanceKeyScheduleSpec, vals, Arg.val]
        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
        refine ⟨hs, Eq m_rem, hv, hdisj, hm_eq, ?_⟩
        rw [hcip]
        refine ⟨hhl, ?_⟩
        rw [ite_eq_left h32Lt]
        refine ⟨c0ArrToByteList hs.ecdhe_shared, c0ArrToByteList_length _, hbrSh, fun m1 hm1 => ?_⟩
        have hdisj1 : m1.inter ro.mem = ∅ := hs_replace_disj_ro hdisj hm_eq hm1
        have htr1 : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs1.transcript.buffer
            (hs1.transcript.At (hsPtr + 48#64)) := htr
        refine wpRoInd_if_zero_ret80 (fun h => absurd h (by decide)) (fun _ => ?_)
        cases hgh : bt.getHash with
        | none =>
          rw [hgh] at hrest
          refine wpRoInd_call_m hDerHs ?_
          refine ⟨hs1, bt, cid?, Eq m_rem, hv, hdisj1, hm1, htr1, ?_⟩
          rw [hgh]
          exact wpRoInd_if_zero_ret80
            (fun _ => hrest m1 (sep_eq_rem_elim hm1 hRm)) (fun h => absurd rfl h)
        | some th =>
          rw [hgh] at hrest
          rcases hrest with ⟨hmd, ⟨meth, R_ro, hmethNe, hmethRo⟩, haead, hrest⟩
          have hksEq : hsToKsState c hs1 = ksAdv := by
            have hsecL : ksAdv.secret.length = c.hash.digestLen :=
              Tls13Hash.hkdfExtract_length c.hash _ _
            have htk : (c0ArrToByteList (c0ArrSetPrefix hs.secret ksAdv.secret)).take
                c.hash.digestLen = ksAdv.secret := by
              have h0 := c0ArrToByteList_setPrefix_take hs.secret ksAdv.secret
                (by rw [hsecL]; cases c <;> decide)
              rw [hsecL] at h0; exact h0
            unfold hsToKsState
            simp only [hs1, SSL_HANDSHAKE.set_secret]
            rw [htk]
            rfl
          let ksHs := Spec.ksDeriveHandshake ksAdv th
          let hs2 :=
            (hs1.set_client_handshake_secret
              (c0ArrSetPrefix hs1.client_handshake_secret ksHs.clientHsSecret))
            |>.set_server_handshake_secret
              (c0ArrSetPrefix hs1.server_handshake_secret ksHs.serverHsSecret)
          refine wpRoInd_call_m hDerHs ?_
          refine ⟨hs1, bt, cid?, Eq m_rem, hv, hdisj1, hm1, htr1, ?_⟩
          rw [hgh, show cipherIdToCipher? hs1.cipher_id = some c from hcip]
          refine ⟨hmd, fun m2 hm2 => ?_⟩
          have hm2' : (Eq (hs2.At hsPtr) ⋆ Eq m_rem) m2 := by
            rw [hksEq] at hm2; exact hm2
          have hdisj2 : m2.inter ro.mem = ∅ := hs_replace_disj_ro hdisj1 hm1 hm2'
          have hsecNe : hsPtr + 1656#64 ≠ 0#64 := hsPtr_add_ne_zero hv (by decide)
          have hm2R : (Eq (hs2.At hsPtr) ⋆ R) m2 := sep_eq_rem_elim hm2' hRm
          clear hm2 hm2'
          generalize hhs2Eq : hs2 = hs2v at hm2R
          have hldMeth : loadVal (roLoadMem ro.mem m2) i64 (hs2v.method + 16#64) =
              some meth.set_read_state := by
            rw [← hhs2Eq]; exact load_protocolMethod_set_read hdisj2 hmethRo
          have hfnOk := hSetRd hs2.method meth R_ro hmethNe hmethRo
          refine wpRoInd_if_zero_ret80 (fun h => absurd h (by decide)) (fun _ => ?_)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨_, hldMeth, ?_⟩
              rw [wpRoInd.eq_def]
              dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2]
              rw [wpRoInd.eq_def]
              dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2]
              rw [wpRoInd.eq_def]
              dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2]
              subst hhs2Eq
              have hlenNat : (BitVec.setWidth 64 hs2.hash_len).toNat = c.hash.digestLen := by
                rw [bv8_zext64_toNat]; change hs.hash_len.toNat = c.hash.digestLen
                rw [hhl, BitVec.toNat_ofNat]; cases c <;> decide
              have hlenEq : (BitVec.setWidth 64 hs2.hash_len).toNat =
                  if hs2.cipher_id = 0x1302#16 then 48 else 32 := by
                rw [hlenNat]; exact cipherIdToCipher?_hlen_eq hcip
              have hlenBv : BitVec.setWidth 64 hs2.hash_len = BitVec.ofNat 64 c.hash.digestLen :=
                BitVec.eq_of_toNat_eq (by rw [hlenNat, bv64_ofNat_toNat (by cases c <;> decide)])
              have hshsL : ksHs.serverHsSecret.length = c.hash.digestLen :=
                deriveSecret_length c.hash _ _ _
              have hshsTk : (c0ArrToByteList hs2.server_handshake_secret).take c.hash.digestLen =
                  ksHs.serverHsSecret := by
                have h0 := c0ArrToByteList_setPrefix_take hs1.server_handshake_secret
                  ksHs.serverHsSecret (by rw [hshsL]; cases c <;> decide)
                rw [hshsL] at h0; exact h0
              have hbrShs : BytesReadable ro m2 (hsPtr + 1656#64) ksHs.serverHsSecret := by
                have hbr0 := hs_bytesReadable_field (ro := ro) (off := 1656) (n := 48) (by decide)
                  (SSL_HANDSHAKE.slice_server_handshake_secret hs2) hm2R
                have hbr1 := bytesReadable_slice (off := 0) (n := c.hash.digestLen)
                  (by rw [c0ArrToBytes_bits_length 1 8 48]; cases c <;> decide)
                  (by rw [c0ArrToBytes_bits_length 1 8 48]; decide) hbr0
                rw [show c0ArrToBytes (c0ScalarToBytes 1 8) hs2.server_handshake_secret =
                    c0ArrToByteList hs2.server_handshake_secret from rfl, BitVec.add_zero,
                    List.drop_zero, hshsTk] at hbr1
                exact hbr1
              have halAead : recBuffersAlias (hsPtr + 1656#64) (BitVec.setWidth 64 hs2.hash_len)
                  (hsPtr + 296#64) 608#64 = false := by
                rw [hlenBv]
                exact recBuffersAlias_hs_disj hv (Or.inr (by cases c <;> decide))
                  (by cases c <;> decide) (by decide)
              have halRd : recBuffersAlias (hsPtr + 1656#64) (BitVec.setWidth 64 hs2.hash_len)
                  (hsPtr + 1896#64) (BitVec.setWidth 64 hs2.hash_len) = false := by
                rw [hlenBv]
                exact recBuffersAlias_hs_disj hv (Or.inl (by cases c <;> decide))
                  (by cases c <;> decide) (by cases c <;> decide)
              by_cases hklNe : hs.key_len.toNat ≠ c.keyLen
              · rw [ite_eq_left hklNe] at hrest
                let hsErr :=
                  if hs.key_len = 16#8 ∨ hs.key_len = 32#8 then
                    hs2.set_read_aead (zeroSslAeadCtx hs2.read_aead.ctx._pad0)
                  else hs2
                refine wpRoInd_callInd_m
                  (Q' := fun r m' => r.1 = 0#32 ∧ (Eq (hsErr.At hsPtr) ⋆ R) m')
                  (hfnOk _ _ _ _ ?_) (by
                    rintro ⟨_, ⟨⟩⟩ m' ⟨rfl, hm'⟩
                    exact wpRoInd_if_zero_ret80 (fun _ => hrest m' hm') (fun h => absurd rfl h))
                dsimp only [bsslTls13SetReadStateSpec, bsslTls13SetTrafficKeySpec, vals, Arg.val]
                rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
                rw [ite_eq_right (by rintro (h | h); exact hv.1 h; exact hsecNe h)]
                refine ⟨hs2, R, hv, hm2R, ?_⟩
                rw [ite_eq_right (fun h => h hlenEq)]
                by_cases hkl1632 : hs.key_len = 16#8 ∨ hs.key_len = 32#8
                · have h1632' : ¬ (hs2.key_len ≠ 16#8 ∧ hs2.key_len ≠ 32#8) :=
                    fun ⟨h1, h2⟩ => hkl1632.elim h1 h2
                  rw [ite_eq_right h1632',
                    show cipherIdToCipher? hs2.cipher_id = some c from hcip]
                  refine ⟨hdisj2, haead, ksHs.serverHsSecret, hshsL, hbrShs, halAead,
  Or.inr halRd, ?_⟩
                  rw [ite_eq_left (by exact hklNe : hs2.key_len.toNat ≠ c.keyLen)]
                  intro m' hm'
                  exact ⟨rfl, by simpa [hsErr, hkl1632] using hm'⟩
                · have hnot : hs2.key_len ≠ 16#8 ∧ hs2.key_len ≠ 32#8 :=
                    ⟨fun h => hkl1632 (Or.inl h), fun h => hkl1632 (Or.inr h)⟩
                  rw [ite_eq_left hnot]
                  exact ⟨rfl, by simpa [hsErr, hkl1632] using hm2R⟩
              · rw [ite_eq_right hklNe] at hrest
                have hklEq : hs.key_len.toNat = c.keyLen := Classical.byContradiction hklNe
                have hkl1632 : ¬ (hs2.key_len ≠ 16#8 ∧ hs2.key_len ≠ 32#8) := by
                  change ¬ (hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8)
                  rintro ⟨h16, h32⟩
                  cases c <;> simp [Tls13Cipher.keyLen] at hklEq
                  · exact h16 (BitVec.eq_of_toNat_eq (by simpa using hklEq))
                  · exact h32 (BitVec.eq_of_toNat_eq (by simpa using hklEq))
                  · exact h32 (BitVec.eq_of_toNat_eq (by simpa using hklEq))
                refine wpRoInd_callInd_m
                  (Q' := fun r m' => r.1 = 1#32 ∧
                    ∃ rdActx' : SSL_AEAD_CTX,
                      SslAeadCtxInv ro rdActx' c (deriveTrafficKeys c ksHs.serverHsSecret) 0 ∧
                      rdActx'.ctx._pad0 = hs.read_aead.ctx._pad0 ∧ rdActx'._pad0 = 0#32 ∧
                      (Eq (((hs2.set_read_aead rdActx').set_read_traffic_secret
                        (c0ArrSetPrefix hs2.read_traffic_secret ksHs.serverHsSecret)).At hsPtr) ⋆
                        R) m')
                  (hfnOk _ _ _ _ ?_) (by
                    rintro ⟨_, ⟨⟩⟩ m' ⟨rfl, rdActx', hinv, hp1, hp2, hm'⟩
                    exact wpRoInd_if_zero_ret80 (fun h => absurd h (by decide))
                      (fun _ => hrest rdActx' m' hinv hp1 hp2 hm'))
                dsimp only [bsslTls13SetReadStateSpec, bsslTls13SetTrafficKeySpec, vals, Arg.val]
                rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
                rw [ite_eq_right (by rintro (h | h); exact hv.1 h; exact hsecNe h)]
                refine ⟨hs2, R, hv, hm2R, ?_⟩
                rw [ite_eq_right (fun h => h hlenEq), ite_eq_right hkl1632,
                  show cipherIdToCipher? hs2.cipher_id = some c from hcip]
                refine ⟨hdisj2, haead, ksHs.serverHsSecret, hshsL, hbrShs, halAead,
  Or.inr halRd, ?_⟩
                rw [ite_eq_right (by exact hklNe : ¬ (hs2.key_len.toNat ≠ c.keyLen))]
                intro actx' m' hinv hp1 hp2 hm'
                exact ⟨rfl, actx', hinv, hp1, hp2, by simpa using hm'⟩

#assert_std3 hs_sh_set_read_inner_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
