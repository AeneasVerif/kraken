/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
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
# WP Soundness Proof for `bssl_tls13_derive_application_secrets`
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

/-- WP soundness proof for `bssl_tls13_derive_application_secrets` against
`bsslTls13DeriveApplicationSecretsSpec ro`. -/
public theorem bssl_tls13_derive_application_secrets_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hRo : Tls13EncRo ro)
    (hGetHash : Γ.Has "bssl_transcript_get_hash" (bsslTranscriptGetHashSpec ro))
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13DeriveApplicationSecretsSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_derive_application_secrets_body a m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, bt, cid?, R, hvalid, hdisj, hm, htrMem, hmatch⟩
  unfold Func.wpRoInd bssl_tls13_derive_application_secrets_body
  obtain ⟨m_rest, hm_hs, hm_rest⟩ := sep_eq_rem_intro hm
  obtain ⟨p_c, ha_c, hnz_c, hro_c⟩ := roHasBytes_to_ro_sep hRo.lbl_c_ap
    (by decide : (Tls13.labelClientAppTraffic ++ [0]).take Tls13.labelClientAppTraffic.length =
      Tls13.labelClientAppTraffic) (by decide)
  obtain ⟨p_s, ha_s, hnz_s, hro_s⟩ := roHasBytes_to_ro_sep hRo.lbl_s_ap
    (by decide : (Tls13.labelServerAppTraffic ++ [0]).take Tls13.labelServerAppTraffic.length =
      Tls13.labelServerAppTraffic) (by decide)
  obtain ⟨p_e, ha_e, hnz_e, hro_e⟩ := roHasBytes_to_ro_sep hRo.lbl_exp
    (by decide : (Tls13.labelExpMaster ++ [0]).take Tls13.labelExpMaster.length =
      Tls13.labelExpMaster) (by decide)
  have hsec_nz : hsPtr + 1512#64 ≠ 0#64 := hsPtrValid_add_ne_null hvalid (by decide)
  have hcap_nz : hsPtr + 1704#64 ≠ 0#64 := hsPtrValid_add_ne_null hvalid (by decide)
  have hsap_nz : hsPtr + 1752#64 ≠ 0#64 := hsPtrValid_add_ne_null hvalid (by decide)
  have hexp_nz : hsPtr + 1800#64 ≠ 0#64 := hsPtrValid_add_ne_null hvalid (by decide)
  sym =>
    fsteps; ftactic =>
      refine focus_stack2 (rs := [i32]) (Q := Q) (X := X)
        fun p_th p_hl m_z hpth hphl hm_eq => ?_
      have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
      have ⟨_, hc0, hr0⟩ : ∃ z, (cell (t := i64) p_hl 0#64 ⋆ Eq z) m_z ∧
          (region p_th 48 ⋆ Eq m) z := ⟨_, by rw [hphl, hm_eq]; framecalc, by rw [hpth]; framecalc⟩
      obtain ⟨hreg_both, hpth_nz, hthhl_ro, hfoc_tr⟩ :=
        derive_stack2_setup p_th p_hl hNullRo hm_hs hdisj_z hc0 hr0
      refine FC.Head.head_wpRoInd_call rfl (hGetHash _ _ _ _ ?_)
      dsimp only [bsslTranscriptGetHashSpec, vals, Arg.val]
      refine ⟨hs.transcript, bt, cid?, _, htrMem, hfoc_tr, ?_⟩
      cases hget : bt.getHash with
      | none =>
        rw [hget] at hmatch; dsimp only at hmatch ⊢
        sym => fsteps; ftactic =>
          refine bssl_wipe_thash_pop2_wp hMemzero (by rw [add_sext0, ← hpth]) hpth hphl
            (by fperm hreg_both : (region p_th 48 ⋆ (region p_hl 8 ⋆ Eq m)) m_z)
            fun mf1 mf2 _ h1 h2 (hR2 : Eq m mf2) => by
              sym => fsteps; ftactic => refine ⟨mf1, h1, ?_⟩; sym => fsteps; tactic =>
                refine ⟨mf2, h2, ?_⟩; dsimp only [wpRoInd, vals, Arg.val]; exact hR2 ▸ hmatch
      | some th =>
        rw [hget] at hmatch; dsimp only at hmatch ⊢
        obtain ⟨h, hmd, _, _, hthL⟩ := bufferedTranscript_getHash_some hget
        have hle48 : h.digestLen ≤ 48 := by cases h <;> decide
        have hsp_th : region p_th 48 =
            (region p_th h.digestLen ⋆ region (p_th + BitVec.ofNat 64 h.digestLen)
              (48 - h.digestLen)) := region_split_eq (by omega) (by decide)
        refine ⟨h, region (p_th + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
            hsFieldFrame hs hsPtr 48 248 (Eq m_rest), hmd, hdisj_z, ?_, fun m1 hm1 => ?_⟩
        · rw [add_sext0, ← hpth, ← hphl]; dsimp only [SSL_TRANSCRIPT.At]
          rw [hsp_th] at hfoc_tr; fperm [hsFieldFrame] hfoc_tr
        · rw [add_sext0, ← hpth, ← hphl] at hm1
          obtain ⟨⟨m_r1, hm1_hs, hth_true, hreg_r1⟩, hreg1_m, hdisj1, _⟩ :=
            derive_after_gethash hdisj hm_hs hthhl_ro hthL (by fperm [hsFieldFrame] hm1)
          sym =>
            fsteps; ftactic =>
              cases hcid : cipherIdToCipher? hs.cipher_id with
                  | none =>
                    rw [hcid] at hmatch; dsimp only at hmatch
                    refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
                    dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
                    sym => fsteps; ftactic =>
                      refine bssl_wipe_thash_pop2_wp hMemzero (by rw [add_sext0, ← hpth]) hpth hphl
                        hreg1_m fun mf1 mf2 _ h1 h2 (hR2 : Eq m mf2) => by
                          sym => fsteps; ftactic => refine ⟨mf1, h1, ?_⟩; sym => fsteps; tactic =>
                            refine ⟨mf2, h2, ?_⟩; dsimp only [wpRoInd, vals, Arg.val]
                            exact hR2 ▸ hmatch
                  | some c =>
                    rw [hcid] at hmatch; dsimp only at hmatch; rcases hmatch with ⟨hmd_c, hQ1⟩
                    have hEqH : h = c.hash := Option.some.inj (hmd.symm.trans hmd_c)
                    subst hEqH
                    let st' := Spec.ksDeriveApplication (hsToKsState c hs) th
                    let hs1 := hs.set_client_traffic_secret_0
                      (c0ArrSetPrefix hs.client_traffic_secret_0 st'.clientTrafficSecret0)
                    let hs2 := hs1.set_server_traffic_secret_0
                      (c0ArrSetPrefix hs1.server_traffic_secret_0 st'.serverTrafficSecret0)
                    let hs3 := hs2.set_exporter_secret
                      (c0ArrSetPrefix hs2.exporter_secret st'.exporterSecret)
                    rw [add_sext0, add_sext0, add_sext0, ← hpth]
                    refine hs_derive_step (hs' := hs1) hDerive hcid (by decide)
                      (SSL_HANDSHAKE.slice_client_traffic_secret_0 hs)
                      (SSL_HANDSHAKE.set_client_traffic_secret_0_toBytes hs _) hdisj1 hm1_hs
                      (by decide) hthL hsec_nz hcap_nz hnz_c hpth_nz hro_c hth_true
                      fun m2 hdisj2 hm2_hs => ?_
                    sym =>
                      fsteps; ftactic =>
                        (try rw [add_sext0, add_sext0, add_sext0]); (try rw [← hpth])
                        refine hs_derive_step (c := c) (hs' := hs2) hDerive
                          (by simpa [hs1, SSL_HANDSHAKE.set_client_traffic_secret_0] using hcid)
                          (by decide) (SSL_HANDSHAKE.slice_server_traffic_secret_0 hs1)
                          (SSL_HANDSHAKE.set_server_traffic_secret_0_toBytes hs1 _) hdisj2 hm2_hs
                          (by decide) hthL hsec_nz hsap_nz hnz_s hpth_nz hro_s hth_true
                          fun m3 hdisj3 hm3_hs => ?_
                        sym =>
                          fsteps; ftactic =>
                            (try rw [add_sext0, add_sext0, add_sext0]); (try rw [← hpth])
                            refine hs_derive_step (c := c) (hs' := hs3) hDerive
                              (by simpa [hs2, hs1, SSL_HANDSHAKE.set_server_traffic_secret_0,
                                SSL_HANDSHAKE.set_client_traffic_secret_0] using hcid) (by decide)
                              (SSL_HANDSHAKE.slice_exporter_secret hs2)
                              (SSL_HANDSHAKE.set_exporter_secret_toBytes hs2 _) hdisj3 hm3_hs
                              (by decide) hthL hsec_nz hexp_nz hnz_e hpth_nz hro_e hth_true
                              fun m4 _ hm4_hs => ?_
                            have hreg4 := reg_of_hs_split hm4_hs hreg_r1 hm_rest
                            sym => fsteps; ftactic =>
                              refine bssl_wipe_thash_pop2_wp hMemzero
                                (by (try rw [add_sext0]); try rw [← hpth])
                                hpth hphl hreg4 fun mf1 mf2 _ h1 h2 hR2 => by
                                  sym => fsteps; ftactic =>
                                    refine ⟨mf1, h1, ?_⟩; sym => fsteps; tactic =>
                                      refine ⟨mf2, h2, ?_⟩; dsimp only [wpRoInd, vals, Arg.val]
                                      exact hQ1 mf2 (by fperm hR2)

#assert_std3 bssl_tls13_derive_application_secrets_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
