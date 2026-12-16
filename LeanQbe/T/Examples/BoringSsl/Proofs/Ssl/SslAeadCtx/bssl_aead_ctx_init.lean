/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
import LeanQbe.T.Logic.MemLemmas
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
# WP Soundness Proof for `bssl_aead_ctx_init` (`Proofs.Ssl.SslAeadCtx.bssl_aead_ctx_init`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem zext16_32_eq_aead {x : BitVec 16} {k : Nat} (hk : k < 2 ^ 16)
    (h : BitVec.setWidth 32 x = BitVec.ofNat 32 k) : x = BitVec.ofNat 16 k := by
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht ⊢
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)] at ht
  rw [Nat.mod_eq_of_lt hk]; exact ht

/-- Deterministic WP proof for `bssl_aead_ctx_init(actx, cipher_id, key, key_len, iv, iv_len)`
against `bsslAeadCtxInitSpec ro`: validates pointers/IV/cipher/key-len, dispatches `.callInd
aead->init`, populates `SslAeadCtxInv` with `seq = 0`, and zeroes `actx` on failure. -/
public theorem bssl_aead_ctx_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZeroCtx : Γ.Has "rec_zero_aead_ctx" recZeroAeadCtxSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (h128 : Γ.Has "bssl_evp_aead_aes128_gcm" (bsslEvpAeadAes128GcmSpec ro))
    (h256 : Γ.Has "bssl_evp_aead_aes256_gcm" (bsslEvpAeadAes256GcmSpec ro))
    (hCha : Γ.Has "bssl_evp_aead_chacha20_poly1305" (bsslEvpAeadChaCha20Poly1305Spec ro))
    (hAead : EvpAeadDispatch ro Ψ) :
    ∀ xs m Q X, bsslAeadCtxInitSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_ctx_init_body xs m Q X := by
  rintro ⟨actxPtr, cipherId, keyPtr, keyLen, ivPtr, ivLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_ctx_init_body, bsslAeadCtxInitSpec] at hspec ⊢
  by_cases hbad : actxPtr = 0#64 ∨ keyPtr = 0#64 ∨ ivPtr = 0#64 ∨ ivLen ≠ 12#64
  · rw [ite_eq_left hbad] at hspec; sym => fsteps_nogrp
  · rw [ite_eq_right hbad] at hspec
    rcases hspec with ⟨actx, R, hm0, hrest⟩
    -- Run `rec_zero_aead_ctx(actx)` while carrying `m.inter ro.mem = ∅` when cipher is valid.
    let Rw : Mem 64 → Prop :=
      fun mr => R mr ∧ (m.inter ro.mem = ∅ → mr.inter ro.mem = ∅)
    have hmCarry : (Eq (actx.At actxPtr) ⋆ Rw) m := by
      rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, h1, h2⟩
      refine sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2, fun hdisj => ?_⟩
      rw [← hu] at hdisj
      rw [eq_empty_iff_forall_not_mem] at hdisj ⊢
      intro k hk; rw [inter_eq, mem_inter_iff] at hk
      exact hdisj k (by
        rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨Or.inr hk.1, hk.2⟩)
    sym =>
      fsteps_nogrp
      fcall! hZeroCtx using hmCarry
      ftactic =>
        rename_i m1
        have hm1w : (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆ Rw) m1 := hm
        have h1_disj : m.inter ro.mem = ∅ → m1.inter ro.mem = ∅ := fun hdisj =>
          (aead_bytes_inter_ro_of_same_len
            (bs1 := actx.toBytes) (bs2 := (zeroSslAeadCtx actx.ctx._pad0).toBytes)
            (by simp [SSL_AEAD_CTX.toBytes_length]) hm0 hdisj
            (by
              rcases sep_iff.mp hm1w with ⟨a, b, hu, hd, ha, hb, hbd⟩
              exact sep_iff.mpr ⟨a, b, hu, hd, ha, hb, hbd hdisj⟩)).1
        have hm1 : (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆ R) m1 := by
          rcases sep_iff.mp hm1w with ⟨a, b, hu, hd, ha, hb, _⟩
          exact sep_iff.mpr ⟨a, b, hu, hd, ha, hb⟩
        clear hm1w hm
        refine FC.Head.wpRoInd_join_group (ts := [i64])
          (fun (xs : Tup Val [i64]) ml =>
            let aeadPtr := xs.1
            ∃ (c : Tls13Cipher),
              Spec.cipherFromId? (UInt16.ofBitVec cipherId) = some c ∧
              cipherId = (cipherToId c).toBitVec ∧
              m1 = ml ∧
              ro.addr (evpAeadSym c) = some aeadPtr ∧ aeadPtr ≠ 0#64)
          ?_ ?_
        · rintro _ ⟨aeadPtr, ⟨⟩⟩ ml ⟨c, hcidEq, hcidBv, hmlEq, hAddr, haeadNe⟩
          subst hmlEq
          rw [hcidEq] at hrest
          rcases hrest with ⟨hdisj0, _, hrest2⟩
          have hdisj1 : m1.inter ro.mem = ∅ := h1_disj hdisj0
          obtain ⟨pV, aeadV, R_ro, hpAddr, _, hroV, hInitInd, _, _⟩ :=
            evpAeadDispatch_lookup hAead c
          have hpEq : aeadPtr = pV := Option.some.inj (hAddr.symm.trans hpAddr)
          subst hpEq
          have hactxRo : ∀ (a : SSL_AEAD_CTX) mx, Eq (a.At actxPtr) mx → mx.inter ro.mem = ∅ := by
            intro a mx hmx; subst hmx
            rcases sep_iff.mp hm0 with ⟨ma, _, hu, _, hma, _⟩
            rw [← hu, ← hma] at hdisj0
            rw [eq_empty_iff_forall_not_mem] at hdisj0 ⊢
            intro k hk; rw [inter_eq, mem_inter_iff] at hk
            have hk1 : k ∈ actx.toBytes.At actxPtr := by
              have h := hk.1
              rwa [mem_At_iff, SSL_AEAD_CTX.toBytes_length,
                ← SSL_AEAD_CTX.toBytes_length actx, ← mem_At_iff] at h
            exact hdisj0 k
              (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨Or.inl hk1, hk.2⟩)
          have hm1Carry : (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆
              (fun mr => R mr ∧ mr.inter ro.mem = ∅)) m1 :=
            aead_sep_carry_ro_disj hdisj1 hm1
          let Rro : Mem 64 → Prop := fun mr => R mr ∧ mr.inter ro.mem = ∅
          have hRro_disj : ∀ (a : SSL_AEAD_CTX) ml', (Eq (a.At actxPtr) ⋆ Rro) ml' →
              ml'.inter ro.mem = ∅ := fun a ml' hml' => by
            rcases sep_iff.mp hml' with ⟨ma, mr, hu, _, hma, _, hdmr⟩
            have hdma := hactxRo a ma hma
            rw [← hu, eq_empty_iff_forall_not_mem]
            rw [eq_empty_iff_forall_not_mem] at hdma hdmr
            intro k hk; rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
            rcases hk.1 with hkl | hkr
            · exact hdma k (by rw [inter_eq, mem_inter_iff]; exact ⟨hkl, hk.2⟩)
            · exact hdmr k (by rw [inter_eq, mem_inter_iff]; exact ⟨hkr, hk.2⟩)
          clear hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m2 hm2 _
              -- `m2` has `actxMid` at `actxPtr` with `aeadPtr`, `cipherId`, etc.
              let actxMid : SSL_AEAD_CTX :=
                { cipher_id := cipherId
                  version := 0x0304#16
                  secret_len := BitVec.setWidth 8 keyLen
                  fixed_nonce_len := 12#8
                  variable_nonce_len := 8#8
                  xor_fixed_nonce := 1#8
                  seq := 0#64
                  ctx := { aead := aeadPtr, state := zeroArrU64 70, tag_len := 16#8,
                           _pad0 := actx.ctx._pad0 }
                  fixed_nonce := c0ArrZero 12
                  _pad0 := 0#32 }
              have hm2Mid : (Eq (actxMid.At actxPtr) ⋆ Rro) m2 := by dsimp only [Rro]; framecalc
              have hdisj2 : m2.inter ro.mem = ∅ := hRro_disj actxMid m2 hm2Mid
              by_cases hkl : keyLen.toNat ≠ c.keyLen
              · rw [ite_eq_left hkl] at hrest2
                have hklBv : keyLen ≠ BitVec.ofNat 64 c.keyLen := by
                  intro h; apply hkl; rw [h]; cases c <;> decide
                refine aead_wpRoInd_callInd_m (Q' := fun rc m3 => rc = (0#32, ()) ∧ m3 = m2)
                  (by
                    dsimp only [vals, Arg.val]
                    apply hInitInd
                    dsimp only [aeadKeyInitSpec]
                    rw [ite_eq_left (Or.inl hklBv)]
                    exact ⟨rfl, rfl⟩)
                  fun ⟨rc, ⟨⟩⟩ m3 ⟨hrc, hm3⟩ => ?_
                subst hm3; obtain rfl := Prod.mk.inj hrc |>.1
                have hm2R : (Eq (actxMid.At actxPtr) ⋆ R) m2 := by
                  rcases sep_iff.mp hm2Mid with ⟨a, b, hu, hd, ha, hb, _⟩
                  exact sep_iff.mpr ⟨a, b, hu, hd, ha, hb⟩
                sym =>
                  fsteps_nogrp
                  fcall! hZeroCtx using hm2R
                  fsteps_nogrp
                  ftactic => exact hm
              · rw [ite_eq_right hkl] at hrest2
                have hklEq : keyLen.toNat = c.keyLen := Classical.byContradiction hkl
                have hklBv : keyLen = BitVec.ofNat 64 c.keyLen := by
                  apply BitVec.eq_of_toNat_eq; rw [hklEq]; cases c <;> decide
                rcases hrest2 with ⟨keyBs, ivBs, hkeyL, hivL, hRdKey, hRdIv, hQ⟩
                have hstSplit := ssl_aead_ctx_split_state actxMid actxPtr
                have hm2Sp : (region (actxPtr + 24#64) 560 ⋆
                    (bytes actxPtr (actxMid.toBytes.take 24) ⋆
                      bytes (actxPtr + 584#64) (actxMid.toBytes.drop 584) ⋆ Rro)) m2 := by
                  rw [hstSplit] at hm2Mid
                  have hstL : (c0ArrToBytes (c0ScalarToBytes 8 64)
                      actxMid.ctx.state).length = 560 := by
                    rw [← SSL_AEAD_CTX.slice_ctx_state, List.length_take_of_le
                      (by simp [SSL_AEAD_CTX.toBytes_length])]
                  have h1 : (bytes (actxPtr + 24#64)
                      (c0ArrToBytes (c0ScalarToBytes 8 64) actxMid.ctx.state) ⋆
                      (bytes actxPtr (actxMid.toBytes.take 24) ⋆
                        bytes (actxPtr + 584#64) (actxMid.toBytes.drop 584) ⋆ Rro)) m2 := by
                    fperm hm2Mid
                  exact sep_mono (fun _ hx => ⟨_, hstL, hx.symm⟩) h1
                let R_init : Mem 64 → Prop :=
                  bytes actxPtr (actxMid.toBytes.take 24) ⋆
                  bytes (actxPtr + 584#64) (actxMid.toBytes.drop 584) ⋆ Rro
                have hRdKey2 : AeadFrameBytesReadable ro m2 R_init keyPtr keyBs := by
                  have h1 := frameBytesReadable_lift (P := bytes actxPtr (actxMid.toBytes.take 24) ⋆
                    bytes (actxPtr + 584#64) (actxMid.toBytes.drop 584)) hdisj2 hRdKey
                  rcases h1 with hL | hR
                  · left; intro mr hmr
                    have hmr' : ((bytes actxPtr (actxMid.toBytes.take 24) ⋆
                        bytes (actxPtr + 584#64) (actxMid.toBytes.drop 584)) ⋆ R) mr := by
                      rcases sep_iff.mp (by dsimp only [R_init] at hmr; fperm hmr :
                        (Rro ⋆ _) mr) with ⟨a, b, hu, hd, ha, hb⟩
                      have h2 : (R ⋆ (bytes actxPtr (actxMid.toBytes.take 24) ⋆
                          bytes (actxPtr + 584#64) (actxMid.toBytes.drop 584))) mr :=
                        sep_iff.mpr ⟨a, b, hu, hd, ha.1, hb⟩
                      fperm h2
                    exact hL mr hmr'
                  · exact Or.inr hR
                refine aead_wpRoInd_callInd_m (Q' := fun rc m3 =>
                    rc = (1#32, ()) ∧
                    (Spec.Crypto.Fipsmodule.Cipher.EAes.AeadStateMem keyBs (actxPtr + 24#64) ⋆
                      R_init) m3)
                  (by
                    dsimp only [vals, Arg.val]
                    apply hInitInd; dsimp only [aeadKeyInitSpec]
                    rw [ite_eq_right (by intro h; rcases h with h | h; exact h hklBv; exact h rfl)]
                    have hptrAdd : actxPtr + 24 + BitVec.signExtend 64 (0 : BitVec 32) * 8 =
                        actxPtr + 24#64 := by simp
                    have hwL : (BitVec.ofNat 64 c.keyLen).toNat = c.keyLen := by
                      cases c <;> decide
                    have hwLe : c.keyLen ≤ 32 := by cases c <;> decide
                    rw [hptrAdd]
                    exact ⟨keyBs, R_init, by rw [hwL, hkeyL], by rw [hwL]; exact hwLe,
                      hm2Sp, hRdKey2, fun _ hm3 => ⟨rfl, hm3⟩⟩)
                  fun ⟨rc, ⟨⟩⟩ m3 ⟨hrc, hm3⟩ => ?_
                obtain rfl := Prod.mk.inj hrc |>.1
                have hkeyLe : keyBs.length ≤ 32 := by rw [hkeyL]; cases c <;> decide
                let actxWithKey : SSL_AEAD_CTX :=
                  actxMid.set_ctx_state (aeadStateWords keyBs)
                have hm3Actx : (Eq (actxWithKey.At actxPtr) ⋆ Rro) m3 := by
                  rw [aeadStateMem_eq_bytes hkeyLe] at hm3
                  have hstEq : c0ArrToBytes (c0ScalarToBytes 8 64) actxWithKey.ctx.state =
                      aeadStateBytes keyBs := c0ArrToBytes_aeadStateWords hkeyLe
                  have htkEq : actxWithKey.toBytes.take 24 = actxMid.toBytes.take 24 := by
                    dsimp only [actxWithKey]
                    rw [← SSL_AEAD_CTX.set_ctx_state_toBytes, List.take_append_of_le_length
                      (by simp [SSL_AEAD_CTX.toBytes_length]), List.take_append_of_le_length
                      (by simp [SSL_AEAD_CTX.toBytes_length]), List.take_take, Nat.min_self]
                  have hdrEq : actxWithKey.toBytes.drop 584 = actxMid.toBytes.drop 584 := by
                    dsimp only [actxWithKey]
                    rw [← SSL_AEAD_CTX.set_ctx_state_toBytes]
                    have hpreL : (actxMid.toBytes.take 24 ++
                        c0ArrToBytes (c0ScalarToBytes 8 64)
                          (aeadStateWords keyBs)).length = 584 := by
                      rw [List.length_append, List.length_take_of_le
                        (by rw [SSL_AEAD_CTX.toBytes_length]; decide),
                        c0ArrToBytes_aeadStateWords hkeyLe, aeadStateBytes_length hkeyLe]
                    rw [List.drop_append, hpreL, Nat.sub_self, List.drop_zero,
                      List.drop_of_length_le (by omega), List.nil_append]
                  rw [ssl_aead_ctx_split_state actxWithKey actxPtr, hstEq, htkEq, hdrEq]
                  dsimp only [R_init, bytes] at hm3 ⊢; fperm hm3
                have hdisj3 : m3.inter ro.mem = ∅ := hRro_disj actxWithKey m3 hm3Actx
                have hm3R : (Eq (actxWithKey.At actxPtr) ⋆ R) m3 := by
                  rcases sep_iff.mp hm3Actx with ⟨a, b, hu, hd, ha, hb, _⟩
                  exact sep_iff.mpr ⟨a, b, hu, hd, ha, hb⟩
                -- Split `fixed_nonce` (`[592..604)`) out of `actxWithKey` for `bssl_memcpy_u8`
                have hm3Iv : (region (actxPtr + 592#64) 12 ⋆
                    (bytes actxPtr (actxWithKey.toBytes.take 592) ⋆
                      bytes (actxPtr + 604#64) (actxWithKey.toBytes.drop 604) ⋆ R)) m3 := by
                  have hsp := sep_slice_focus actxPtr actxWithKey.toBytes 608 592 12 R m3
                    (SSL_AEAD_CTX.toBytes_length actxWithKey) (by decide) (by decide) hm3R
                  have hmidL : ((actxWithKey.toBytes.drop 592).take 12).length = 12 :=
                    List.length_take_of_le (by simp [SSL_AEAD_CTX.toBytes_length])
                  have hadd : actxPtr + 592#64 + 12#64 = actxPtr + 604#64 := by
                    rw [BitVec.add_assoc]; rfl
                  rw [hadd] at hsp
                  have hreg : (region (actxPtr + 592#64) 12 ⋆
                      (Eq ((actxWithKey.toBytes.drop (592 + 12)).At (actxPtr + 604#64)) ⋆
                        (Eq ((actxWithKey.toBytes.take 592).At actxPtr) ⋆ R))) m3 :=
                    sep_mono (fun _ (hx : _ = _) => ⟨_, hmidL, hx.symm⟩) hsp
                  dsimp only [bytes]; rw [show (592 : Nat) + 12 = 604 from rfl] at hreg
                  fperm hreg
                let R_iv : Mem 64 → Prop :=
                  (bytes actxPtr (actxWithKey.toBytes.take 592) ⋆
                    bytes (actxPtr + 604#64) (actxWithKey.toBytes.drop 604)) ⋆ R
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine aead_wpRoInd_call_m hMemcpy (Or.inr (Or.inr ⟨ivBs, R_iv, hivL,
                      (by dsimp only [Arg.val, R_iv]
                          rw [show actxPtr + 592 + BitVec.signExtend 64 0 = actxPtr + 592#64
                            from by simp, show (12 : BitVec 64).toNat = 12 from rfl]
                          fperm hm3Iv),
                      (by dsimp only [Arg.val, R_iv]
                          exact frameBytesReadable_lift hdisj3 hRdIv),
                      fun m4 hm4 => ?_⟩))
                    dsimp only [Arg.val, R_iv] at hm4
                    rw [show actxPtr + 592 + BitVec.signExtend 64 0 = actxPtr + 592#64
                      from by simp] at hm4
                    let actx' : SSL_AEAD_CTX :=
                      actxWithKey.set_fixed_nonce (bytesToC0Arr 12 ivBs hivL)
                    have hm4Fin : (Eq (actx'.At actxPtr) ⋆ R) m4 := by
                      have heq : actxWithKey.toBytes.take 592 ++ ivBs ++
                          actxWithKey.toBytes.drop (592 + 12) = actx'.toBytes := by
                        dsimp only [actx']
                        rw [← SSL_AEAD_CTX.set_fixed_nonce_toBytes,
                          c0ArrToBytes_bytesToC0Arr 12 ivBs hivL]
                      have hadd : actxPtr + 592#64 + 12#64 = actxPtr + 604#64 := by
                        rw [BitVec.add_assoc]; rfl
                      exact sep_slice_repack actxPtr actxWithKey.toBytes ivBs actx'.toBytes
                        608 592 12 R m4 (SSL_AEAD_CTX.toBytes_length actxWithKey) hivL
                        (by decide) (by decide) heq (by
                          dsimp only [bytes] at hm4
                          rw [hadd, show (592 : Nat) + 12 = 604 from rfl]
                          fperm hm4)
                    sym =>
                      fsteps_nogrp; tactic =>
                        refine hQ actx' m4 ?_ rfl rfl hm4Fin
                        dsimp only [SslAeadCtxInv, actx', actxWithKey, actxMid]
                        refine ⟨hkeyL, hivL, hAddr, haeadNe, hcidBv, rfl, ?_, rfl, rfl, rfl,
                          rfl, rfl, c0ArrToBytes_aeadStateWords hkeyLe,
                          c0ArrToBytes_bytesToC0Arr 12 ivBs hivL⟩
                        have hsec : BitVec.setWidth 8 keyLen = BitVec.ofNat 8 c.keyLen := by
                          rw [hklBv]; cases c <;> decide
                        exact hsec
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                obtain ⟨p128, _, _, hp128, hp128Ne, _⟩ :=
                  evpAeadDispatch_lookup hAead .aes128GcmSha256
                refine aead_wpRoInd_call_m h128 ⟨p128, hp128, ?_⟩
                sym => fsteps_nogrp; tactic =>
                  have hcid : cipherId = 0x1301#16 := zext16_32_eq_aead (by decide) hc
                  subst hcid
                  exact ⟨.aes128GcmSha256, by decide, rfl, rfl, hp128, hp128Ne⟩
            · ftactic =>
                obtain ⟨p256, _, _, hp256, hp256Ne, _⟩ :=
                  evpAeadDispatch_lookup hAead .aes256GcmSha384
                refine aead_wpRoInd_call_m h256 ⟨p256, hp256, ?_⟩
                sym => fsteps_nogrp; tactic =>
                  have hcid : cipherId = 0x1302#16 := zext16_32_eq_aead (by decide) hc
                  subst hcid
                  exact ⟨.aes256GcmSha384, by decide, rfl, rfl, hp256, hp256Ne⟩
            · ftactic =>
                obtain ⟨pCha, _, _, hpCha, hpChaNe, _⟩ :=
                  evpAeadDispatch_lookup hAead .chacha20Poly1305Sha256
                refine aead_wpRoInd_call_m hCha ⟨pCha, hpCha, ?_⟩
                sym => fsteps_nogrp; tactic =>
                  have hcid : cipherId = 0x1303#16 := zext16_32_eq_aead (by decide) hc
                  subst hcid
                  exact ⟨.chacha20Poly1305Sha256, by decide, rfl, rfl, hpCha, hpChaNe⟩
            · ftactic =>
                have hne1 : cipherId ≠ 0x1301#16 := by
                  intro h; subst h; exact ‹¬BitVec.setWidth 32 _ = 0x1301#32› rfl
                have hne2 : cipherId ≠ 0x1302#16 := by
                  intro h; subst h; exact ‹¬BitVec.setWidth 32 _ = 0x1302#32› rfl
                have hne3 : cipherId ≠ 0x1303#16 := by
                  intro h; subst h; exact hc rfl
                have hnone : Spec.cipherFromId? (UInt16.ofBitVec cipherId) = none := by
                  unfold Spec.cipherFromId?
                  have hb : ∀ x : UInt16, cipherId ≠ x.toBitVec →
                      (UInt16.ofBitVec cipherId == x) = false := fun x hne =>
                    beq_eq_false_iff_ne.mpr fun h => hne (congrArg UInt16.toBitVec h)
                  simp [hb Ref.tlsCipherAes128GcmSha256 hne1,
                    hb Ref.tlsCipherAes256GcmSha384 hne2,
                    hb Ref.tlsCipherChaCha20Poly1305Sha256 hne3]
                rw [hnone] at hrest
                exact hrest m1 hm1

#assert_std3 bssl_aead_ctx_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
