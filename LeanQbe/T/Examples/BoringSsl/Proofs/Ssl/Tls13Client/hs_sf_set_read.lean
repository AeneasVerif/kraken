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
# WP Soundness Proof for `hs_sf_set_read`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `hs_sf_set_read(hs)` installs application read AEAD & traffic secret from
`server_traffic_secret_0` via `.callInd hs->method->set_read_state`. -/
public theorem hs_sf_set_read_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSetRd : ProtocolMethodSetReadOk ro Ψ) :
    ∀ xs m Q X, hsSfSetReadSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_sf_set_read_body xs m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, R, hv, hdisj, ⟨meth, R_ro, hmethNe, hmethRo⟩, hm, hrest⟩
  unfold Func.wpRoInd hs_sf_set_read_body
  have hldMeth := load_protocolMethod_set_read hdisj hmethRo
  have hfnOk := hSetRd hs.method meth R_ro hmethNe hmethRo
  have hsecNe : hsPtr + 1752#64 ≠ 0#64 := hsPtr_add_ne_zero hv (by decide)
  sym =>
    fsteps_nogrp
    ftactic =>
      cases hcip : cipherIdToCipher? hs.cipher_id with
      | none =>
        rw [hcip] at hrest
        refine wpRoInd_callInd_m (Q' := fun r m' => r.1 = 0#32 ∧ m' = m)
          (hfnOk _ _ _ _ ?_) (by
            rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            exact wpRoInd_if_zero_ret80 (fun _ => hrest) (fun h => absurd rfl h))
        dsimp only [bsslTls13SetReadStateSpec, bsslTls13SetTrafficKeySpec, vals, Arg.val]
        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
        rw [ite_eq_right (by rintro (h | h); exact hv.1 h; exact hsecNe h)]
        refine ⟨hs, R, hv, hm, ?_⟩
        by_cases hsl : (BitVec.setWidth 64 hs.hash_len).toNat ≠
            if hs.cipher_id = 0x1302#16 then 48 else 32
        · rw [ite_eq_left hsl]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hsl]
          by_cases hkl : hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8
          · rw [ite_eq_left hkl]; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hkl, hcip]; exact ⟨rfl, rfl⟩
      | some c =>
        rw [hcip] at hrest
        rcases hrest with ⟨hhl, haead, hrest⟩
        have hlenNat : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen := by
          rw [bv8_zext64_toNat, hhl, BitVec.toNat_ofNat]; cases c <;> decide
        have hlenEq : (BitVec.setWidth 64 hs.hash_len).toNat =
            if hs.cipher_id = 0x1302#16 then 48 else 32 := by
          rw [hlenNat, cipherIdToCipher?_hlen_eq hcip]
        have hlenBv : BitVec.setWidth 64 hs.hash_len = BitVec.ofNat 64 c.hash.digestLen :=
          BitVec.eq_of_toNat_eq (by rw [hlenNat, bv64_ofNat_toNat (by cases c <;> decide)])
        let sap := (c0ArrToByteList hs.server_traffic_secret_0).take c.hash.digestLen
        have hsapL : sap.length = c.hash.digestLen :=
          List.length_take_of_le (by rw [c0ArrToByteList_length]; cases c <;> decide)
        have hbrSap : BytesReadable ro m (hsPtr + 1752#64) sap := by
          have hbr0 := hs_bytesReadable_field (ro := ro) (off := 1752) (n := 48) (by decide)
            (SSL_HANDSHAKE.slice_server_traffic_secret_0 hs) hm
          simpa [sap, c0ArrToByteList] using bytesReadable_slice (off := 0) (n := c.hash.digestLen)
            (by rw [c0ArrToBytes_bits_length 1 8 48]; cases c <;> decide)
            (by rw [c0ArrToBytes_bits_length 1 8 48]; decide) hbr0
        have halAead : recBuffersAlias (hsPtr + 1752#64) (BitVec.setWidth 64 hs.hash_len)
            (hsPtr + 296#64) 608#64 = false := by
          rw [hlenBv]
          exact recBuffersAlias_hs_disj hv (Or.inr (by cases c <;> decide))
            (by cases c <;> decide) (by decide)
        have halRd : recBuffersAlias (hsPtr + 1752#64) (BitVec.setWidth 64 hs.hash_len)
            (hsPtr + 1896#64) (BitVec.setWidth 64 hs.hash_len) = false := by
          rw [hlenBv]
          exact recBuffersAlias_hs_disj hv (Or.inl (by cases c <;> decide))
            (by cases c <;> decide) (by cases c <;> decide)
        by_cases hklNe : hs.key_len.toNat ≠ c.keyLen
        · rw [ite_eq_left hklNe] at hrest
          let hsErr :=
            if hs.key_len = 16#8 ∨ hs.key_len = 32#8 then
              hs.set_read_aead (zeroSslAeadCtx hs.read_aead.ctx._pad0)
            else hs
          refine wpRoInd_callInd_m (Q' := fun r m' => r.1 = 0#32 ∧ (Eq (hsErr.At hsPtr) ⋆ R) m')
            (hfnOk _ _ _ _ ?_) (by
              rintro ⟨_, ⟨⟩⟩ m' ⟨rfl, hm'⟩
              exact wpRoInd_if_zero_ret80 (fun _ => hrest m' hm') (fun h => absurd rfl h))
          dsimp only [bsslTls13SetReadStateSpec, bsslTls13SetTrafficKeySpec, vals, Arg.val]
          rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
          rw [ite_eq_right (by rintro (h | h); exact hv.1 h; exact hsecNe h)]
          refine ⟨hs, R, hv, hm, ?_⟩
          rw [ite_eq_right (fun h => h hlenEq)]
          by_cases hkl1632 : hs.key_len = 16#8 ∨ hs.key_len = 32#8
          · have h1632' : ¬ (hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8) :=
              fun ⟨h1, h2⟩ => hkl1632.elim h1 h2
            rw [ite_eq_right h1632', hcip]
            refine ⟨hdisj, haead, sap, hsapL, hbrSap, halAead, Or.inr halRd, ?_⟩
            rw [ite_eq_left hklNe]
            intro m' hm'
            exact ⟨rfl, by simpa [hsErr, hkl1632] using hm'⟩
          · have hnot : hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8 :=
              ⟨fun h => hkl1632 (Or.inl h), fun h => hkl1632 (Or.inr h)⟩
            rw [ite_eq_left hnot]
            exact ⟨rfl, by simpa [hsErr, hkl1632] using hm⟩
        · rw [ite_eq_right hklNe] at hrest
          have hklEq : hs.key_len.toNat = c.keyLen := Classical.byContradiction hklNe
          have hkl1632 : ¬ (hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8) := by
            rintro ⟨h16, h32⟩
            cases c <;> simp [Tls13Cipher.keyLen] at hklEq
            · exact h16 (BitVec.eq_of_toNat_eq (by simpa using hklEq))
            · exact h32 (BitVec.eq_of_toNat_eq (by simpa using hklEq))
            · exact h32 (BitVec.eq_of_toNat_eq (by simpa using hklEq))
          refine wpRoInd_callInd_m
            (Q' := fun r m' => r.1 = 1#32 ∧
              ∃ rdActx' : SSL_AEAD_CTX,
                SslAeadCtxInv ro rdActx' c (deriveTrafficKeys c sap) 0 ∧
                rdActx'.ctx._pad0 = hs.read_aead.ctx._pad0 ∧ rdActx'._pad0 = 0#32 ∧
                (Eq (((hs.set_read_aead rdActx').set_read_traffic_secret
                  (c0ArrSetPrefix hs.read_traffic_secret sap)).At hsPtr) ⋆ R) m')
            (hfnOk _ _ _ _ ?_) (by
              rintro ⟨_, ⟨⟩⟩ m' ⟨rfl, rdActx', hinv, hp1, hp2, hm'⟩
              exact wpRoInd_if_zero_ret80 (fun h => absurd h (by decide))
                (fun _ => hrest rdActx' m' hinv hp1 hp2 hm'))
          dsimp only [bsslTls13SetReadStateSpec, bsslTls13SetTrafficKeySpec, vals, Arg.val]
          rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
          rw [ite_eq_right (by rintro (h | h); exact hv.1 h; exact hsecNe h)]
          refine ⟨hs, R, hv, hm, ?_⟩
          rw [ite_eq_right (fun h => h hlenEq), ite_eq_right hkl1632, hcip]
          refine ⟨hdisj, haead, sap, hsapL, hbrSap, halAead, Or.inr halRd, ?_⟩
          rw [ite_eq_right hklNe]
          intro actx' m' hinv hp1 hp2 hm'
          exact ⟨rfl, actx', hinv, by simpa using hp1, hp2, by simpa using hm'⟩

#assert_std3 hs_sf_set_read_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
