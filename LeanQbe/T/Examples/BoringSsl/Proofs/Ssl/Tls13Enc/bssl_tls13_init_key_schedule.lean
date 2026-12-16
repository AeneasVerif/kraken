/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_tls13_init_key_schedule`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem ksInit_secret_some (c : Tls13Cipher) (pskBs : List UInt8) :
    c.hash.hkdfExtract (List.replicate c.hash.digestLen 0) pskBs =
      (Spec.ksInit c (some pskBs)).secret := rfl

private theorem ksInit_secret_none (c : Tls13Cipher) :
    c.hash.hkdfExtract (List.replicate c.hash.digestLen 0)
      (List.replicate c.hash.digestLen 0) = (Spec.ksInit c none).secret := rfl

set_option maxHeartbeats 400000 in
/-- WP soundness proof for `bssl_tls13_init_key_schedule` against
`bsslTls13InitKeyScheduleSpec ro`. -/
public theorem bssl_tls13_init_key_schedule_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hExtract : Γ.Has "bssl_hs_hkdf_extract" (bsslHsHkdfExtractSpec ro)) :
    ∀ a m Q X, bsslTls13InitKeyScheduleSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_init_key_schedule_body a m Q X := by
  rintro ⟨hsPtr, pskPtr, pskLen, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTls13InitKeyScheduleSpec] at hspec
  unfold Func.wpRoInd bssl_tls13_init_key_schedule_body
  by_cases hnull : hsPtr = 0#64
  · rw [ite_eq_left hnull] at hspec; subst hnull; sym => fsteps
  rw [ite_eq_right hnull] at hspec
  rcases hspec with ⟨hs, R, hm, hmatch⟩
  obtain ⟨m_R, hm_hsR, hRmR⟩ := sep_eq_rem_intro hm
  clear hm
  cases hcid : cipherIdToCipher? hs.cipher_id with
  | none =>
    rw [hcid] at hmatch; dsimp only at hmatch
    have hbad : ¬ (hs.cipher_id = 0x1301#16 ∨ hs.cipher_id = 0x1302#16 ∨
        hs.cipher_id = 0x1303#16) := fun hor => by
      obtain ⟨c, hc⟩ := (cipherIdToCipher?_eq_some_iff _).mpr hor; rw [hcid] at hc; cases hc
    have hne : ∀ v : BitVec 16, hs.cipher_id ≠ v → hs.cipher_id.setWidth 32 ≠ v.setWidth 32 :=
      fun v h he => h (by have := congrArg (BitVec.setWidth 16) he; simpa using this)
    have h1 := hne 0x1301#16 (fun h => hbad (Or.inl h))
    have h2 := hne 0x1302#16 (fun h => hbad (Or.inr (Or.inl h)))
    have h3 := hne 0x1303#16 (fun h => hbad (Or.inr (Or.inr h)))
    sym => fsteps
  | some c =>
    rw [hcid] at hmatch; dsimp only at hmatch
    let cc := c
    let hs1 := (hs.set_hash_len (BitVec.ofNat 8 c.hash.digestLen)).set_key_len
      (BitVec.ofNat 8 c.keyLen)
    let hlen := c.hash.digestLen
    rcases cipherIdToCipher?_cases hcid with ⟨hcid_eq, rfl⟩ | ⟨hcid_eq, rfl⟩ | ⟨hcid_eq, rfl⟩ <;> (
      sym =>
        fsteps; ftactic =>
          refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_z m_z hp hm_eq => ?_
          obtain ⟨m2, hm2_eqR, hreg_z_eq⟩ :
              ∃ m2, (Eq (hs1.At hsPtr) ⋆ Eq m_R) m2 ∧ (region p_z 48 ⋆ Eq m2) m_z :=
            ⟨_, by assumption, by rw [hp, hm_eq]; framecalc⟩
          have hm2 : (Eq (hs1.At hsPtr) ⋆ R) m2 := sep_eq_rem_elim hm2_eqR hRmR
          have hro_raw : ∃ bs0 : List UInt8, bs0.length = 48 ∧ (bs0.At p_z).inter ro.mem = ∅ :=
            ⟨_, by assumption, by rw [hp]; assumption⟩
          have hro_z_raw : ∀ ma, region p_z 48 ma → ma.inter ro.mem = ∅ := by
            rintro ma ⟨bs1, hl1, rfl⟩
            rcases hro_raw with ⟨bs0, hl0, hd0⟩
            exact bytes_inter_ro_same_len hd0 (by omega)
          refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
          dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
          refine ⟨Eq m2, by rw [add_sext0, ← hp]; exact hreg_z_eq, fun m3 hm3 => ?_⟩
          rw [add_sext0, ← hp] at hm3
          have hm3_48 : (Eq ((List.replicate 48 0).At p_z) ⋆ Eq m2) m3 := hm3
          have hrz : BytesReadable ro m3 p_z (List.replicate hlen 0) := by
            have h2 := bytesReadable_take (ro := ro) hlen (by simp) (bytesReadable_of_mem hm3_48)
            rwa [List.take_replicate, Nat.min_eq_left (by decide)] at h2
          have hm3_hsR : (Eq (hs1.At hsPtr) ⋆ (Eq ((List.replicate 48 0).At p_z) ⋆ Eq m_R)) m3 := by
            have := sep_mono (fun _ heq => heq ▸ hm2_eqR)
              (by fperm hm3_48 : (Eq m2 ⋆ Eq ((List.replicate 48 0).At p_z)) m3)
            fperm this
          clear hm3 hm3_48
          by_cases hpsk : pskLen ≠ 0#64 ∧ pskPtr ≠ 0#64
          · have hgt0 : 0#64 < pskLen := by
              rw [BitVec.lt_def]
              exact Nat.pos_of_ne_zero fun h => hpsk.1 (BitVec.eq_of_toNat_eq h)
            rw [ite_eq_left hpsk] at hmatch
            have hptr_nz := hpsk.2
            sym =>
              fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call rfl (hExtract _ _ _ _ ?_)
                dsimp only [bsslHsHkdfExtractSpec, vals, Arg.val]
                rw [show hs1.cipher_id = hs.cipher_id from rfl, hcid]; dsimp only
                by_cases hlt : pskLen.toNat < maxHashMsgBytes cc.hash
                · rw [ite_eq_left hlt] at hmatch
                  rcases hmatch with ⟨pskBs, hpskL, hfPsk, hQ1⟩
                  have hrPsk3 : BytesReadable ro m3 pskPtr pskBs := by
                    rcases hfPsk with hram | ⟨hdisj0, R_ro, hro⟩
                    · obtain ⟨R', hR'⟩ := hram m_R hRmR
                      have hm3' := sep_mono_r (fun _ heq => heq ▸ hR')
                        (by fperm hm3_hsR :
                          ((Eq (hs1.At hsPtr) ⋆ Eq ((List.replicate 48 0).At p_z)) ⋆ Eq m_R) m3)
                      exact bytesReadable_of_mem (by fperm hm3')
                    · have hdisj2 : m2.inter ro.mem = ∅ :=
                        hs_replace_disj_ro hdisj0 hm_hsR hm2_eqR
                      have hm3_p : (Eq m2 ⋆ Eq ((List.replicate 48 0).At p_z)) m3 := by
                        have h1 := sep_mono (fun _ h => sep_eq_eq_unique hm2_eqR h)
                          (by fperm hm3_hsR : ((Eq (hs1.At hsPtr) ⋆ Eq m_R) ⋆
                            Eq ((List.replicate 48 0).At p_z)) m3)
                        exact h1
                      have hdisj3 : m3.inter ro.mem = ∅ :=
                        inter_ro_empty_of_sep hdisj2 hm3_p
                          fun ma hma => hro_z_raw ma
                            ⟨List.replicate 48 0, List.length_replicate, hma.symm⟩
                      exact bytesReadable_of_ro hdisj3 hro
                  have hfoc := hs_focus_prefix48 (k := hlen) (by decide) (by decide)
                    (SSL_HANDSHAKE.slice_secret hs1) hm3_hsR
                  rw [ite_eq_left ⟨by decide, hlt⟩]
                  refine ⟨pskBs, List.replicate hlen 0, _, hpskL, by decide,
                    by rw [add_sext0]; exact hfoc, hrPsk3, by rw [add_sext0, ← hp]; exact hrz,
                    fun m4 hm4 => ?_⟩
                  rw [add_sext0] at hm4
                  have hsk := ksInit_secret_some cc pskBs
                  dsimp only [hlen] at hm4; rw [hsk] at hm4
                  have hrep := hs_repack_prefix48 (hs' := hs1.set_secret
                    (c0ArrSetPrefix hs1.secret (Spec.ksInit cc (some pskBs)).secret))
                    (by rw [← hsk]; exact Tls13Hash.hkdfExtract_length _ _ _)
                    (by decide) (by decide)
                    (SSL_HANDSHAKE.set_secret_toBytes hs1 _) hm4
                  have hreg_z4 := bytes_At_to_region (n := 48) List.length_replicate
                    (by fperm hrep : (Eq ((List.replicate 48 0).At p_z) ⋆ _) m4)
                  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 hreg_z4
                  sym => fsteps; tactic =>
                    exact ⟨mf, hp ▸ hmf, hQ1 mf (sep_eq_rem_elim hRes hRmR)⟩
                · rw [ite_eq_right hlt] at hmatch
                  rw [ite_eq_right (fun h => hlt h.2)]
                  have hm3_48' := bytes_At_to_region (n := 48) List.length_replicate
                    (by fperm hm3_hsR : (Eq ((List.replicate 48 0).At p_z) ⋆ _) m3)
                  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 hm3_48'
                  sym => fsteps; tactic =>
                    exact ⟨mf, hp ▸ hmf, hmatch mf (sep_eq_rem_elim hRes hRmR)⟩
          · rw [ite_eq_right hpsk] at hmatch
            by_cases hlen0 : pskLen = 0#64
            · subst hlen0
              sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hExtract _ _ _ _ ?_)
                  dsimp only [bsslHsHkdfExtractSpec, vals, Arg.val]
                  rw [show hs1.cipher_id = hs.cipher_id from rfl, hcid]; dsimp only
                  rw [ite_eq_left ⟨by decide, by decide⟩]
                  have hfoc := hs_focus_prefix48 (k := hlen) (by decide) (by decide)
                    (SSL_HANDSHAKE.slice_secret hs1) hm3_hsR
                  refine ⟨List.replicate hlen 0, List.replicate hlen 0, _, by decide,
                    by decide, by rw [add_sext0]; exact hfoc,
                    by rw [add_sext0, ← hp]; exact hrz, by rw [add_sext0, ← hp]; exact hrz,
                    fun m4 hm4 => ?_⟩
                  rw [add_sext0] at hm4
                  have hsk := ksInit_secret_none cc
                  dsimp only [hlen] at hm4; rw [hsk] at hm4
                  have hrep := hs_repack_prefix48 (hs' := hs1.set_secret
                    (c0ArrSetPrefix hs1.secret (Spec.ksInit cc none).secret))
                    (by rw [← hsk]; exact Tls13Hash.hkdfExtract_length _ _ _)
                    (by decide) (by decide)
                    (SSL_HANDSHAKE.set_secret_toBytes hs1 _) hm4
                  have hreg_z4 := bytes_At_to_region (n := 48) List.length_replicate
                    (by fperm hrep : (Eq ((List.replicate 48 0).At p_z) ⋆ _) m4)
                  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 hreg_z4
                  sym => fsteps; tactic =>
                    exact ⟨mf, hp ▸ hmf, hmatch mf (sep_eq_rem_elim hRes hRmR)⟩
            · have hptr0 : pskPtr = 0#64 :=
                Classical.byContradiction fun hp => hpsk ⟨hlen0, hp⟩
              subst hptr0
              have hgt0 : 0#64 < pskLen := by
                rw [BitVec.lt_def]
                exact Nat.pos_of_ne_zero fun h => hlen0 (BitVec.eq_of_toNat_eq h)
              sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hExtract _ _ _ _ ?_)
                  dsimp only [bsslHsHkdfExtractSpec, vals, Arg.val]
                  rw [show hs1.cipher_id = hs.cipher_id from rfl, hcid]; dsimp only
                  rw [ite_eq_left ⟨by decide, by decide⟩]
                  have hfoc := hs_focus_prefix48 (k := hlen) (by decide) (by decide)
                    (SSL_HANDSHAKE.slice_secret hs1) hm3_hsR
                  refine ⟨List.replicate hlen 0, List.replicate hlen 0, _, by decide,
                    by decide, by rw [add_sext0]; exact hfoc,
                    by rw [add_sext0, ← hp]; exact hrz, by rw [add_sext0, ← hp]; exact hrz,
                    fun m4 hm4 => ?_⟩
                  rw [add_sext0] at hm4
                  have hsk := ksInit_secret_none cc
                  dsimp only [hlen] at hm4; rw [hsk] at hm4
                  have hrep := hs_repack_prefix48 (hs' := hs1.set_secret
                    (c0ArrSetPrefix hs1.secret (Spec.ksInit cc none).secret))
                    (by rw [← hsk]; exact Tls13Hash.hkdfExtract_length _ _ _)
                    (by decide) (by decide)
                    (SSL_HANDSHAKE.set_secret_toBytes hs1 _) hm4
                  have hreg_z4 := bytes_At_to_region (n := 48) List.length_replicate
                    (by fperm hrep : (Eq ((List.replicate 48 0).At p_z) ⋆ _) m4)
                  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 hreg_z4
                  sym => fsteps; tactic =>
                    exact ⟨mf, hp ▸ hmf, hmatch mf (sep_eq_rem_elim hRes hRmR)⟩)

#assert_std3 bssl_tls13_init_key_schedule_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
