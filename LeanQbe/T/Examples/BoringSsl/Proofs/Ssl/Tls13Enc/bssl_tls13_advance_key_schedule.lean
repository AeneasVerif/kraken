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
# WP Soundness Proof for `bssl_tls13_advance_key_schedule`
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
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_tls13_advance_key_schedule` against
`bsslTls13AdvanceKeyScheduleSpec ro`. -/
public theorem bssl_tls13_advance_key_schedule_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hRo : Tls13EncRo ro)
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro))
    (hExtract : Γ.Has "bssl_hs_hkdf_extract" (bsslHsHkdfExtractSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13AdvanceKeyScheduleSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_advance_key_schedule_body a m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X ⟨hs, R, hvalid, hdisj, hm, hmatch⟩
  unfold Func.wpRoInd bssl_tls13_advance_key_schedule_body
  obtain ⟨p_lbl, ha_lbl, hnz_lbl, hr_lbl⟩ := roHasBytes_take_readable hRo.lbl_derived hdisj
    (by decide : (Tls13.labelDerived ++ [0]).take Tls13.labelDerived.length = Tls13.labelDerived)
    (by decide)
  obtain ⟨p_e256, ha_e256, hnz_e256, hr_e256⟩ := roHasBytes_take_readable hRo.empty_sha256 hdisj
    List.take_length (by rw [Tls13Hash.emptyHash_length]; decide)
  obtain ⟨p_e384, ha_e384, hnz_e384, hr_e384⟩ := roHasBytes_take_readable hRo.empty_sha384 hdisj
    List.take_length (by rw [Tls13Hash.emptyHash_length]; decide)
  have hsec_nz : hsPtr + 1512#64 ≠ 0#64 := hsPtrValid_add_ne_null hvalid (by decide)
  by_cases h48 : hs.hash_len = 48#8 <;> (
    have h48_64 : (BitVec.setWidth 64 hs.hash_len = 48#64) ↔ hs.hash_len = 48#8 :=
      ⟨fun h => by have := congrArg (BitVec.setWidth 8) h; simpa using this,
       fun h => by rw [h]; rfl⟩
    sym =>
      fsteps; ftactic =>
        refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_d m_z hp hm_eq => ?_
        have hreg_d : (region p_d 48 ⋆ Eq m) m_z := by rw [hp, hm_eq]; framecalc
        have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
        have hm_z_hs : (Eq (hs.At hsPtr) ⋆ R ⋆ region p_d 48) m_z := by
          have := sep_mono (fun _ heq => heq ▸ hm) (by fperm hreg_d : (Eq m ⋆ region p_d 48) m_z)
          fperm this
        have hd_nz : p_d ≠ 0#64 :=
          region_ne_null_of_nullRo (n := 48) hNullRo (by decide) hdisj_z
            (sep_mono_r (fun _ _ => trivial) hreg_d)
        have hd_ro := region_inter_ro_of_mem_disj hdisj_z hreg_d
        sym =>
          fsteps; ftactic =>
            cases hcid : cipherIdToCipher? hs.cipher_id with
            | none =>
              rw [hcid] at hmatch; dsimp only at hmatch
              refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
              dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
              sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                  refine ⟨Eq m, by rw [add_sext0, ← hp]; exact hreg_d, fun m1 hm1 => ?_⟩
                  rw [add_sext0, ← hp] at hm1
                  obtain ⟨mf, hmf, hRes⟩ :=
                    pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hm1)
                  sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hRes ▸ hmatch⟩
            | some c =>
              rw [hcid] at hmatch; dsimp only at hmatch
              rcases hmatch with ⟨hhl_eq, hcond⟩
              have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
              have hhl_to : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen := by
                rw [hhl_eq, bv_zext_toNat (by decide), BitVec.toNat_ofNat]; cases c.hash <;> decide
              have hhl_lt : c.hash.digestLen < maxHashMsgBytes c.hash := by
                cases c.hash <;> decide
              have hsp_d : (region p_d c.hash.digestLen ⋆
                  (region (p_d + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
                    Eq m)) m_z := by
                have h48e : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
                have h1 := hreg_d; rw [h48e, sep_region_split_eq (by omega)] at h1; fperm h1
              have hrSec := bytesReadable_sep_extend
                (hs_bytesReadable_prefix48 (ro := ro) (k := c.hash.digestLen) (by decide)
                  (SSL_HANDSHAKE.slice_secret hs) hm)
                (by fperm hreg_d) hd_ro
              have hrLbl := bytesReadable_sep_extend hr_lbl (by fperm hreg_d) hd_ro
              have hpe : (if hs.hash_len = 48#8 then p_e384 else p_e256) ≠ 0#64 ∧
                  BytesReadable ro m (if hs.hash_len = 48#8 then p_e384 else p_e256)
                    c.hash.emptyHash := by
                cases hhash : c.hash with
                | sha256 =>
                  have hne : hs.hash_len ≠ 48#8 := by rw [hhl_eq, hhash]; decide
                  simp only [hne, ↓reduceIte]; exact ⟨hnz_e256, hr_e256⟩
                | sha384 =>
                  have heq : hs.hash_len = 48#8 := by rw [hhl_eq, hhash]; rfl
                  simp only [heq, ↓reduceIte]; exact ⟨hnz_e384, hr_e384⟩
              have hrEh := bytesReadable_sep_extend hpe.2 (by fperm hreg_d) hd_ro
              simp only [h48, ↓reduceIte] at hpe hrEh
              let derived := Tls13.deriveSecret c.hash
                ((c0ArrToByteList hs.secret).take c.hash.digestLen) Tls13.labelDerived
                c.hash.emptyHash
              have hderL : derived.length = c.hash.digestLen := Tls13.deriveSecret_length _ _ _ _
              refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
              dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
              rw [ite_eq_right (by
                intro hb; rcases hb with h1 | h2 | h3 | h4 | ⟨_, h5⟩
                · exact hd_nz (by rwa [add_sext0, ← hp] at h1)
                · exact hsec_nz (by rwa [add_sext0] at h2)
                · exact hpe.1 (by rwa [add_sext0] at h3)
                · simp at h4
                · exact hnz_lbl h5)]
              refine ⟨(c0ArrToByteList hs.secret).take c.hash.digestLen,
                Tls13.labelDerived, c.hash.emptyHash, _, hdisj_z,
                List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hhl_le), by decide,
                Tls13Hash.emptyHash_length c.hash,
                by rw [add_sext0, ← hp]; exact hsp_d, by rw [add_sext0]; exact hrSec, hrLbl,
                by rw [add_sext0]; exact hrEh, fun m1 hm1 => ?_⟩
              rw [add_sext0, ← hp] at hm1
              have hm1_hs : (Eq (hs.At hsPtr) ⋆ (R ⋆ Eq (derived.At p_d) ⋆
                  region (p_d + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))) m1 := by
                have := sep_mono (fun _ heq => heq ▸ hm)
                  (by fperm hm1 : (Eq m ⋆ (Eq (derived.At p_d) ⋆
                    region (p_d + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))) m1)
                fperm this
              have hreg1_48 : (region p_d 48 ⋆ Eq m) m1 := by
                have h1 := bytes_At_to_region hderL hm1
                have h48e : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
                rw [h48e, sep_region_split_eq (by omega)]; fperm h1
              sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hExtract _ _ _ _ ?_)
                  dsimp only [bsslHsHkdfExtractSpec, vals, Arg.val]; rw [hcid]; dsimp only
                  by_cases hok : inLen.toNat < maxHashMsgBytes c.hash
                  · rw [ite_eq_left hok] at hcond; rcases hcond with ⟨inBs, hinL, hrIn, hQ1⟩
                    rw [ite_eq_left ⟨hhl_to.symm ▸ hhl_lt, hok⟩]
                    have hrDer : BytesReadable ro m1 p_d derived := bytesReadable_of_mem hm1
                    have hrIn1 := bytesReadable_sep_extend hrIn (by fperm hreg1_48) hd_ro
                    have hfoc := hs_focus_prefix48 (k := c.hash.digestLen) hhl_le (by decide)
                      (SSL_HANDSHAKE.slice_secret hs) hm1_hs
                    refine ⟨inBs, derived, _, hinL, by rw [hderL, hhl_to],
                      by rw [add_sext0]; exact hfoc, hrIn1, by rw [add_sext0, ← hp]; exact hrDer,
                      fun m2 hm2 => ?_⟩
                    rw [add_sext0] at hm2
                    have hrep := hs_repack_prefix48 (hs' := hs.set_secret
                      (c0ArrSetPrefix hs.secret (c.hash.hkdfExtract derived inBs)))
                      (Tls13Hash.hkdfExtract_length c.hash _ _) hhl_le (by decide)
                      (SSL_HANDSHAKE.set_secret_toBytes hs _) hm2
                    have hreg2 : (region p_d 48 ⋆ (Eq ((hs.set_secret
                        (c0ArrSetPrefix hs.secret (c.hash.hkdfExtract derived inBs))).At hsPtr) ⋆
                        R)) m2 := by
                      have h1 := bytes_At_to_region hderL
                        (by fperm hrep : (Eq (derived.At p_d) ⋆ _) m2)
                      have h48e : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by
                        omega
                      have hsplit : region p_d 48 = (region p_d c.hash.digestLen ⋆
                          region (p_d + BitVec.ofNat 64 c.hash.digestLen)
                            (48 - c.hash.digestLen)) := by
                        have hsp0 := sep_region_split_eq (a := p_d) (n1 := c.hash.digestLen)
                          (n2 := 48 - c.hash.digestLen) (by omega)
                        rwa [← h48e] at hsp0
                      rw [hsplit]; fperm h1
                    sym =>
                      fsteps; ftactic =>
                        refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                        refine ⟨_, by rw [add_sext0, ← hp]; exact hreg2, fun m3 hm3 => ?_⟩
                        rw [add_sext0, ← hp] at hm3
                        obtain ⟨mf, hmf, hRes⟩ :=
                          pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hm3)
                        sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hQ1 mf hRes⟩
                  · rw [ite_eq_right hok] at hcond; rw [ite_eq_right (fun h => hok h.2)]
                    sym =>
                      fsteps; ftactic =>
                        refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                        refine ⟨Eq m, by rw [add_sext0, ← hp]; exact hreg1_48, fun m3 hm3 => ?_⟩
                        rw [add_sext0, ← hp] at hm3
                        obtain ⟨mf, hmf, hRes⟩ :=
                          pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hm3)
                        sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hRes ▸ hcond⟩)

#assert_std3 bssl_tls13_advance_key_schedule_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
