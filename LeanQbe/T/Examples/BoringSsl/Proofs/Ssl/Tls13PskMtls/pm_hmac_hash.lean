/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Proofs
public import LeanQbe.T.Examples.Crypto.Sha384.ProofsWp
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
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
# FrameCalc V2.9 WP Proof of `pm_hmac_hash`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

/-- WP soundness proof for `pm_hmac_hash` against `pmHmacHashSpec ro`. -/
public theorem pm_hmac_hash_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hValid : Γ.Has "pm_valid_cipher" pmValidCipherSpec)
    (hHmac256 : Γ.Has "hmac_sha256" (pmHmacSha256RoSpec ro))
    (hHmac384 : Γ.Has "hmac_sha384" (pmHmacSha384RoSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, pmHmacHashSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ pm_hmac_hash_body a m Q X := by
  rintro ⟨cid, keyPtr, dataPtr, dataLen, outPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [pmHmacHashSpec] at hPre
  unfold Func.wpRoInd pm_hmac_hash_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
      dsimp only [pmValidCipherSpec, vals, Arg.val]
      cases hcid : cipherIdToCipher? cid with
      | none =>
        rw [hcid] at hPre; dsimp only at hPre
        rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]; sym => fsteps
      | some c =>
        rw [hcid] at hPre; dsimp only at hPre
        have hcases := cipherIdToCipher?_some_cases hcid
        have hval : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
          rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        rw [ite_eq_left hval]
        by_cases hbad : keyPtr = 0#64 ∨ dataPtr = 0#64 ∨ outPtr = 0#64
        · rw [ite_eq_left hbad] at hPre
          rcases hbad with rfl | rfl | rfl
          · sym => fsteps
          · by_cases hk : keyPtr = 0#64 <;> (try subst hk) <;> sym => fsteps
          · by_cases hk : keyPtr = 0#64 <;> (try subst hk) <;>
            by_cases hd : dataPtr = 0#64 <;> (try subst hd) <;> sym => fsteps
        · rw [ite_eq_right hbad] at hPre
          rcases not_or.mp hbad with ⟨hkeyNz, hr1⟩
          rcases not_or.mp hr1 with ⟨hdataNz, houtNz⟩
          rcases hPre with ⟨keyBs, dataBs, R, hkeyL, hdataL, hdataLt, hm0, hbrKey, hbrData, hQ⟩
          sym =>
            fsteps_nogrp; ftactic =>
              rename_i pWs bsWs _ hbsWs hroWs mWs hmWs dWs hdWs
              have hwsRo : ∀ ma, region pWs 1152 ma → ma.inter ro.mem = ∅ := by
                rintro ma ⟨b, hb, rfl⟩
                exact bytes_inter_ro_same_len hroWs (by omega)
              refine wpRoInd_zero_init_eq (by decide) hbsWs hmWs fun mZ hmZ => ?_
              have hregZ : (region pWs 1152 ⋆ Eq m) mZ :=
                bytes_At_to_region (n := 1152) List.length_replicate (by fperm hmZ)
              have hbrKeyZ : BytesReadable ro mZ keyPtr keyBs :=
                bytesReadable_sep_extend hbrKey (by fperm hregZ) hwsRo
              have hbrDataZ : BytesReadable ro mZ dataPtr dataBs :=
                bytesReadable_sep_extend hbrData (by fperm hregZ) hwsRo
              have hmZ_out : (region outPtr c.hash.digestLen ⋆ region pWs 1152 ⋆ R) mZ := by
                have := sep_mono (fun _ heq => heq ▸ hm0) (by fperm hregZ : (Eq m ⋆ _) mZ)
                fperm this
              refine FC.Head.wpRoInd_join_group
                (fun (xs : Tup Val [i64]) m_in =>
                  xs.fst = 1#64 ∧
                  (Eq ((c.hash.hmac keyBs dataBs).At outPtr) ⋆ region pWs 1152 ⋆ R) m_in) ?_ ?_
              · rintro _ ⟨rcArg, ⟨⟩⟩ m_in ⟨rfl, hm_in⟩
                sym =>
                  fsteps_nogrp; ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                    dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
                    refine ⟨Eq ((c.hash.hmac keyBs dataBs).At outPtr) ⋆ R,
                      by fperm hm_in, fun mFin hmFin => ?_⟩
                    have hregFin := bytes_At_to_region (n := 1152) List.length_replicate hmFin
                    obtain ⟨mf, hmf, hRf⟩ := pop_stack_1 hregFin
                    sym => fsteps; tactic => exact ⟨mf, hmf, hQ mf hRf⟩
              · intro J hJ
                rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · -- AES-128-GCM-SHA256
                  sym =>
                    fsteps_nogrp; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hHmac256 _ _ _ _ ?_)
                      dsimp only [pmHmacSha256RoSpec, vals, Arg.val]
                      have hdataLt256 : dataLen.toNat < HmacHkdf.maxMsgBytes := by
                        rw [← hdataL]; exact hdataLt
                      rw [ite_eq_left ⟨by decide, hdataLt256⟩, add_sext0]
                      have hsp : (region outPtr 32 ⋆ region pWs 576 ⋆
                          (region (pWs + 576#64) 576 ⋆ R)) mZ := by
                        rw [RegionBytes.region_split_eq (a := pWs) (n1 := 576) (n2 := 576) rfl
                          (by decide)] at hmZ_out
                        fperm hmZ_out
                      refine ⟨keyBs, dataBs, region (pWs + 576#64) 576 ⋆ R,
                        by rw [hkeyL]; rfl, hdataL.symm, by fperm hsp, hbrKeyZ, hbrDataZ,
                        fun m1 hm1 => ?_⟩
                      have hm1_w : (Eq ((Tls13Hash.sha256.hmac keyBs dataBs).At outPtr) ⋆
                          region pWs 1152 ⋆ R) m1 := by
                        have h1 := bytes_At_to_region (n := 576) List.length_replicate
                          (by fperm hm1 : (Eq ((List.replicate 576 0).At pWs) ⋆ _) m1)
                        rw [RegionBytes.region_split_eq (a := pWs) (n1 := 576) (n2 := 576) rfl
                          (by decide)]
                        fperm h1
                      sym => fsteps; tactic => exact ⟨rfl, hm1_w⟩
                · -- AES-256-GCM-SHA384
                  sym =>
                    fsteps_nogrp; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hHmac384 _ _ _ _ ?_)
                      dsimp only [pmHmacSha384RoSpec, vals, Arg.val]
                      have hdataLt384 : dataLen.toNat < Sha512.maxMsgBytes := by
                        have h1 : dataLen.toNat < 2 ^ 56 := by rw [← hdataL]; exact hdataLt
                        have h2 : 2 ^ 56 ≤ Sha512.maxMsgBytes := by decide
                        omega
                      rw [ite_eq_left ⟨by decide, hdataLt384⟩, add_sext0]
                      refine ⟨keyBs, dataBs, R, hkeyL, hdataL, by fperm hmZ_out,
                        hbrKeyZ, hbrDataZ, fun m1 hm1 => ?_⟩
                      have hm1_w : (Eq ((Tls13Hash.sha384.hmac keyBs dataBs).At outPtr) ⋆
                          region pWs 1152 ⋆ R) m1 := by
                        have h1 := bytes_At_to_region (n := 1152) List.length_replicate
                          (by fperm hm1 : (Eq ((List.replicate 1152 0).At pWs) ⋆ _) m1)
                        fperm h1
                      sym => fsteps; tactic => exact ⟨rfl, hm1_w⟩
                · -- ChaCha20-Poly1305-SHA256
                  sym =>
                    fsteps_nogrp; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hHmac256 _ _ _ _ ?_)
                      dsimp only [pmHmacSha256RoSpec, vals, Arg.val]
                      have hdataLt256 : dataLen.toNat < HmacHkdf.maxMsgBytes := by
                        rw [← hdataL]; exact hdataLt
                      rw [ite_eq_left ⟨by decide, hdataLt256⟩, add_sext0]
                      have hsp : (region outPtr 32 ⋆ region pWs 576 ⋆
                          (region (pWs + 576#64) 576 ⋆ R)) mZ := by
                        rw [RegionBytes.region_split_eq (a := pWs) (n1 := 576) (n2 := 576) rfl
                          (by decide)] at hmZ_out
                        fperm hmZ_out
                      refine ⟨keyBs, dataBs, region (pWs + 576#64) 576 ⋆ R,
                        by rw [hkeyL]; rfl, hdataL.symm, by fperm hsp, hbrKeyZ, hbrDataZ,
                        fun m1 hm1 => ?_⟩
                      have hm1_w : (Eq ((Tls13Hash.sha256.hmac keyBs dataBs).At outPtr) ⋆
                          region pWs 1152 ⋆ R) m1 := by
                        have h1 := bytes_At_to_region (n := 576) List.length_replicate
                          (by fperm hm1 : (Eq ((List.replicate 576 0).At pWs) ⋆ _) m1)
                        rw [RegionBytes.region_split_eq (a := pWs) (n1 := 576) (n2 := 576) rfl
                          (by decide)]
                        fperm h1
                      sym => fsteps; tactic => exact ⟨rfl, hm1_w⟩

#assert_std3 pm_hmac_hash_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
