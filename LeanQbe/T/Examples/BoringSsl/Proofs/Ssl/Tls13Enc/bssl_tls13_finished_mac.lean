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
# WP Soundness Proof for `bssl_tls13_finished_mac`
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

private theorem focus_pop_mem_fin {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m_c, m_c = m → ∃ mf, (Eq mf ⋆ region p sz) m_c ∧ P mf) :
    ∃ mf, (Eq mf ⋆ region p sz) m ∧ P mf := h m rfl

/-- WP soundness proof for `bssl_tls13_finished_mac` against `bsslTls13FinishedMacSpec ro`. -/
public theorem bssl_tls13_finished_mac_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hRo : Tls13EncRo ro)
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec ro))
    (hGetHash : Γ.Has "bssl_transcript_get_hash" (bsslTranscriptGetHashSpec ro))
    (hHmac256 : Γ.Has "hmac_sha256" HmacHkdf.hmacSha256Spec)
    (hHmac384 : Γ.Has "hmac_sha384" Sha384.hmacSha384Spec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13FinishedMacSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_finished_mac_body a m Q X := by
  rintro ⟨hsPtr, outPtr, outLenPtr, isServer, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, R0, hvalid, hdisj, hm0, htrMem, hmatch⟩
  unfold Func.wpRoInd bssl_tls13_finished_mac_body
  have hshs_nz : hsPtr + 1656#64 ≠ 0#64 := hsPtrValid_add_ne_null hvalid (by decide)
  have hchs_nz : hsPtr + 1608#64 ≠ 0#64 := hsPtrValid_add_ne_null hvalid (by decide)
  have hld_hl : loadVal (roLoadMem ro.mem m) i8 (hsPtr + 14#64) = some hs.hash_len :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 14 8 hs.hash_len _ m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_hash_len hs) hm0
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2]
  refine ⟨hs.hash_len, hld_hl, fun ⟨J, ⟨⟩⟩ hc => ?_⟩
  · obtain ⟨p_fin, ha_fin, hnz_fin, hro_fin⟩ := roHasBytes_to_ro_sep hRo.lbl_fin
      (by decide : (Tls13.labelFinished ++ [0]).take Tls13.labelFinished.length =
        Tls13.labelFinished) (by decide)
    have hJ_for : ∀ (baseOff : Nat) (baseArr : C0Arr (BitVec 8) 48),
        baseOff + 48 ≤ 2752 →
        (hs.toBytes.drop baseOff).take 48 = c0ArrToByteList baseArr →
        hsPtr + BitVec.ofNat 64 baseOff ≠ 0#64 →
        (∀ c th, cipherIdToCipher? hs.cipher_id = some c →
          Tls13.tls13FinishedVerifyData c.hash
            (Tls13.hkdfExpandLabel c.hash ((c0ArrToByteList baseArr).take c.hash.digestLen)
              Tls13.labelFinished [] c.hash.digestLen) th =
          Spec.ksFinishedMac (hsToKsState c hs) (isServer ≠ 0#32) th) →
        J (hsPtr + BitVec.ofNat 64 baseOff, ()) m := by
      intro baseOff baseArr hbfit hbslice hbnz hmac_eq
      apply hc.1
      sym =>
        fsteps; ftactic =>
          refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_fk m_fk hpfk hmfk_eq => ?_
          have hreg_fk : (region p_fk 48 ⋆ Eq m) m_fk := by rw [hpfk, hmfk_eq]; framecalc
          have hdisj_fk : m_fk.inter ro.mem = ∅ := by rw [hmfk_eq]; assumption
          have hfk_nz : p_fk ≠ 0#64 :=
            region_ne_null_of_nullRo (n := 48) hNullRo (by decide) hdisj_fk
              (sep_mono_r (fun _ _ => trivial) hreg_fk)
          have hfk_ro := region_inter_ro_of_mem_disj hdisj_fk hreg_fk
          have hmfk_hs : (Eq (hs.At hsPtr) ⋆ (R0 ⋆ region p_fk 48)) m_fk := by
            have := sep_mono (fun _ heq => heq ▸ hm0)
              (by fperm hreg_fk : (Eq m ⋆ region p_fk 48) m_fk)
            fperm this
          sym =>
            fsteps; ftactic =>
              cases hcid : cipherIdToCipher? hs.cipher_id with
              | none =>
                rw [hcid] at hmatch; dsimp only at hmatch
                refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                sym =>
                  fsteps; ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                    dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                    refine ⟨Eq m, by rw [add_sext0, ← hpfk]; exact hreg_fk, fun mw hmw => ?_⟩
                    rw [add_sext0, ← hpfk] at hmw
                    obtain ⟨mf, hmf, hRes⟩ :=
                      pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hmw)
                    sym => fsteps; tactic => exact ⟨mf, hpfk ▸ hmf, hRes ▸ hmatch⟩
              | some c =>
                rw [hcid] at hmatch; dsimp only at hmatch; rcases hmatch with ⟨hhl_c, hth_m⟩
                have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
                have hhl_nat : hs.hash_len.toNat = c.hash.digestLen := by
                  rw [hhl_c, BitVec.toNat_ofNat]; cases c.hash <;> decide
                have hhl_to : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen := by
                  rw [bv_zext_toNat (by decide), hhl_nat]
                have hhl_nz : BitVec.setWidth 64 hs.hash_len ≠ 0#64 := by
                  rw [hhl_c]; cases c.hash <;> decide
                let baseSec := (c0ArrToByteList baseArr).take c.hash.digestLen
                let fkey := Tls13.hkdfExpandLabel c.hash baseSec Tls13.labelFinished []
                  c.hash.digestLen
                have hfkeyL : fkey.length = c.hash.digestLen :=
                  Tls13.hkdfExpandLabel_length _ _ _ _ _ (by cases c.hash <;> decide)
                have hsp_fk : (region p_fk c.hash.digestLen ⋆
                    (region (p_fk + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
                      Eq m)) m_fk := by
                  have h48 : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
                  have h1 := hreg_fk; rw [h48, sep_region_split_eq (by omega)] at h1; fperm h1
                have hrBase := bytesReadable_sep_extend
                  (hs_bytesReadable_prefix48 (ro := ro) (k := c.hash.digestLen) hbfit hbslice hm0)
                  (by fperm hreg_fk) hfk_ro
                have hrFin := bytesReadable_of_ro hdisj_fk hro_fin
                refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                refine ⟨hdisj_fk, ?_⟩
                rw [ite_eq_right (by
                  intro hb; rcases hb with ⟨h1, _⟩ | h2 | h3 | ⟨_, h4⟩ | h5
                  · exact hfk_nz (by rwa [add_sext0, ← hpfk] at h1)
                  · rw [hhl_to] at h2; cases hc : c.hash <;> simp [hc, Tls13Hash.digestLen] at h2
                  · simp at h3
                  · exact hnz_fin h4
                  · exact hbnz h5)]
                rw [ite_eq_right hhl_nz]
                refine ⟨baseSec, Tls13.labelFinished, _,
                  List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hhl_le),
                  by decide, by rw [add_sext0, ← hpfk, hhl_to]; exact hsp_fk,
                  hrBase, hrFin, fun m1 hm1 => ?_⟩
                rw [add_sext0, ← hpfk, hhl_to] at hm1
                change (Eq (fkey.At p_fk) ⋆ _) m1 at hm1
                have hreg1_fk : (region p_fk 48 ⋆ Eq m) m1 := by
                  have h1 := bytes_At_to_region hfkeyL hm1
                  have h48 : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
                  rw [h48, sep_region_split_eq (by omega)]; fperm h1
                have hdisj1 : m1.inter ro.mem = ∅ :=
                  inter_ro_empty_of_sep hdisj (by fperm hreg1_fk) hfk_ro
                sym =>
                  fsteps; ftactic =>
                    refine focus_stack2 (rs := [i32])
                      (Q := fun r mo => ∃ mf, (Eq mf ⋆ region p_fk 48) mo ∧ Q r mf)
                      (X := fun g cs xs => X g cs xs ⋆ region p_fk 48)
                      fun p_th p_hl m_z hpth hphl hm_z_eq => ?_
                    obtain ⟨m_zt, hcell_hl0, hreg_th0⟩ :
                        ∃ m_zt, (cell (t := i64) p_hl 0#64 ⋆ Eq m_zt) m_z ∧
                          (region p_th 48 ⋆ Eq m1) m_zt :=
                      ⟨_, by rw [hphl, hm_z_eq]; framecalc, by rw [hpth]; framecalc⟩
                    have hreg_hl0 : (region p_hl 8 ⋆ Eq m_zt) m_z := cell64_to_region_8 hcell_hl0
                    have hreg_thhl : (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m1) m_z := by
                      have := sep_mono_r (fun _ heq => heq ▸ hreg_th0) hreg_hl0; fperm this
                    have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_z_eq]; assumption
                    cases hget : bt.getHash with
                    | none =>
                      rw [hget] at hth_m; dsimp only at hth_m
                      have hmz_tr0 : (Eq (hs.At hsPtr) ⋆ R0 ⋆ Eq (fkey.At p_fk) ⋆
                          region (p_fk + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
                          region p_th 48 ⋆ region p_hl 8) m_z := by
                        have h2 := sep_mono (fun _ heq => heq ▸ hm1)
                          (by fperm hreg_thhl : (Eq m1 ⋆ (region p_th 48 ⋆ region p_hl 8)) m_z)
                        have h3 := sep_mono (fun _ heq => heq ▸ hm0)
                          (by fperm h2 : (Eq m ⋆ _) m_z)
                        fperm h3
                      have hfoc_tr0 := hs_focus_field (off := 48) (n := 248) (by decide)
                        (SSL_HANDSHAKE.slice_transcript hs) (by fperm hmz_tr0)
                      refine FC.Head.head_wpRoInd_call rfl (hGetHash _ _ _ _ ?_)
                      dsimp only [bsslTranscriptGetHashSpec, vals, Arg.val]
                      refine ⟨hs.transcript, bt, cid?, _, htrMem, hfoc_tr0, ?_⟩
                      rw [hget]; dsimp only
                      have hreg_all : (region p_fk 48 ⋆ (region p_th 48 ⋆
                          (region p_hl 8 ⋆ Eq m))) m_z := by
                        have := sep_mono (fun _ heq => heq ▸ hreg1_fk)
                          (by fperm hreg_thhl : (Eq m1 ⋆ (region p_th 48 ⋆ region p_hl 8)) m_z)
                        fperm this
                      sym =>
                        fsteps; ftactic =>
                          refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                          dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                          refine ⟨_, by rw [add_sext0, ← hpfk]; exact hreg_all,
                            fun mw1 hmw1 => ?_⟩
                          rw [add_sext0, ← hpfk] at hmw1
                          have hwk := bytes_At_to_region (n := 48) List.length_replicate hmw1
                          sym =>
                            fsteps; ftactic =>
                              refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                              dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                              refine ⟨_, by rw [add_sext0, ← hpth]; fperm hwk, fun mw2 hmw2 => ?_⟩
                              rw [add_sext0, ← hpth] at hmw2
                              have hwt := bytes_At_to_region (n := 48) List.length_replicate hmw2
                              obtain ⟨mf1, hmf1, hR1⟩ :=
                                pop_stack_1 (by fperm hwt : (region p_hl 8 ⋆ _) mw2)
                              obtain ⟨mf2, hmf2, hR2⟩ :=
                                pop_stack_1 (by fperm hR1 : (region p_th 48 ⋆ _) mf1)
                              obtain ⟨mf3, hmf3, hR3⟩ := pop_stack_1 hR2
                              sym => fsteps; ftactic =>
                                refine ⟨mf1, hphl ▸ hmf1, ?_⟩
                                sym => fsteps; ftactic =>
                                  refine ⟨mf2, hpth ▸ hmf2, ?_⟩
                                  sym => fsteps; tactic =>
                                    exact ⟨mf3, hpfk ▸ hmf3, hR3 ▸ hth_m⟩
                    | some th =>
                      rw [hget] at hth_m; dsimp only at hth_m
                      rcases hth_m with ⟨hmd_c, R, hm_ok, hQ1⟩
                      obtain ⟨h_tr, hmd_tr, _, _, hthL_tr⟩ := bufferedTranscript_getHash_some hget
                      have hEqH : h_tr = c.hash := Option.some.inj (hmd_tr.symm.trans hmd_c)
                      subst hEqH
                      have hmz_tr : (Eq (hs.At hsPtr) ⋆ region outPtr c.hash.digestLen ⋆
                          region outLenPtr 8 ⋆ R ⋆ Eq (fkey.At p_fk) ⋆
                          region (p_fk + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
                          region p_th 48 ⋆ region p_hl 8) m_z := by
                        have h2 := sep_mono (fun _ heq => heq ▸ hm1)
                          (by fperm hreg_thhl : (Eq m1 ⋆ (region p_th 48 ⋆ region p_hl 8)) m_z)
                        have h3 := sep_mono (fun _ heq => heq ▸ hm_ok)
                          (by fperm h2 : (Eq m ⋆ _) m_z)
                        fperm h3
                      have hfoc_tr := hs_focus_field (off := 48) (n := 248) (by decide)
                        (SSL_HANDSHAKE.slice_transcript hs) (by fperm hmz_tr)
                      have hsp_th : region p_th 48 =
                          (region p_th c.hash.digestLen ⋆
                            region (p_th + BitVec.ofNat 64 c.hash.digestLen)
                              (48 - c.hash.digestLen)) :=
                        region_split_eq (by omega) (by decide)
                      refine FC.Head.head_wpRoInd_call rfl (hGetHash _ _ _ _ ?_)
                      dsimp only [bsslTranscriptGetHashSpec, vals, Arg.val]
                      refine ⟨hs.transcript, bt, cid?, _, htrMem, hfoc_tr, ?_⟩
                      rw [hget]; dsimp only
                      refine ⟨c.hash,
                        region (p_th + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
                          hsFieldFrame hs hsPtr 48 248
                            (region outPtr c.hash.digestLen ⋆ region outLenPtr 8 ⋆ R ⋆
                              Eq (fkey.At p_fk) ⋆
                              region (p_fk + BitVec.ofNat 64 c.hash.digestLen)
                                (48 - c.hash.digestLen)),
                        hmd_c, hdisj_z, ?_, fun m2 hm2 => ?_⟩
                      · rw [add_sext0, ← hpth, ← hphl]; dsimp only [SSL_TRANSCRIPT.At]
                        rw [hsp_th] at hfoc_tr; fperm [hsFieldFrame] hfoc_tr
                      · rw [add_sext0, ← hpth, ← hphl] at hm2
                        dsimp only [SSL_TRANSCRIPT.At] at hm2
                        rw [show (48 : BitVec 64) = 48#64 from rfl] at hm2
                        have hrep2 := hs_repack_field (hs' := hs)
                          (SSL_TRANSCRIPT.toBytes_length hs.transcript) (by decide)
                          (hs_set_tr_self hs) (by fperm [hsFieldFrame] hm2)
                        have hcOutLen := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
                          (by fperm hrep2 : (region outLenPtr 8 ⋆ _) m2)
                        rw [sep_ex_l] at hcOutLen; obtain ⟨len0, hth_reg0⟩ := hcOutLen
                        have hth_reg : (Eq (hs.At hsPtr) ⋆ region outPtr c.hash.digestLen ⋆
                            cell (t := i64) outLenPtr len0 ⋆ R ⋆ Eq (fkey.At p_fk) ⋆
                            region (p_fk + BitVec.ofNat 64 c.hash.digestLen)
                              (48 - c.hash.digestLen) ⋆
                            Eq (th.At p_th) ⋆
                            region (p_th + BitVec.ofNat 64 c.hash.digestLen)
                              (48 - c.hash.digestLen) ⋆
                            cell (t := i64) p_hl (BitVec.ofNat 64 c.hash.digestLen)) m2 := by
                          rw [← cell_i64_eq] at hth_reg0; fperm hth_reg0
                        sym =>
                          fsteps; ftactic =>
                            refine focus_stack1 (rs := [i32])
                              (Q := fun r mo => ∃ mf, (Eq mf ⋆ region p_hl 8) mo ∧
                                (fun r mo => ∃ mf, (Eq mf ⋆ region p_th 48) mo ∧
                                  (fun r mo => ∃ mf, (Eq mf ⋆ region p_fk 48) mo ∧ Q r mf) r mf)
                                  r mf)
                              (X := fun g cs xs =>
                                ((X g cs xs ⋆ region p_fk 48) ⋆ region p_th 48) ⋆ region p_hl 8)
                              fun p_ws m_w hpws hmw_eq => ?_
                            have hreg_ws0 : (region p_ws 1200 ⋆ Eq m2) m_w := by
                              rw [hpws, hmw_eq]; framecalc
                            obtain ⟨bs_ws, hbs_ws, hm_ws0⟩ := region_sep_elim hreg_ws0
                            refine wpRoInd_zero_init_eq (by decide) hbs_ws
                              (by rw [← hpws]; dsimp only [bytes]; fperm hm_ws0)
                              fun m_wz hm_wz => ?_
                            have hreg_wz : (region p_ws 1200 ⋆ Eq m2) m_wz := by
                              rw [← hpws] at hm_wz
                              exact bytes_At_to_region (n := 1200) (bs := List.replicate 1200 0)
                                List.length_replicate (by fperm hm_wz)
                            have hmwz_all := sep_mono_r (fun _ heq => heq ▸ hth_reg) hreg_wz
                            refine FC.Head.wpRoInd_unroll_group fun Jw hcw => ?_
                            have hJw_ok : ∀ m3,
                                (Eq (hs.At hsPtr) ⋆
                                  Eq ((Spec.ksFinishedMac (hsToKsState c hs)
                                    (isServer ≠ 0#32) th).At outPtr) ⋆
                                  cell (t := i64) outLenPtr len0 ⋆ R ⋆
                                  region p_fk 48 ⋆ region p_th 48 ⋆ region p_hl 8 ⋆
                                  region p_ws 1200) m3 →
                                Jw (1#64, ()) m3 := by
                              intro m3 hm3
                              apply hcw
                              sym =>
                                fsteps; ftactic =>
                                  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                                  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                                  refine ⟨_, by rw [add_sext0, ← hpfk]; fperm hm3,
                                    fun mw1 hmw1 => ?_⟩
                                  rw [add_sext0, ← hpfk] at hmw1
                                  have hw1 :=
                                    bytes_At_to_region (n := 48) List.length_replicate hmw1
                                  sym =>
                                    fsteps; ftactic =>
                                      refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                                      dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                                      refine ⟨_, by rw [add_sext0, ← hpth]; fperm hw1,
                                        fun mw2 hmw2 => ?_⟩
                                      rw [add_sext0, ← hpth] at hmw2
                                      have hw2 :=
                                        bytes_At_to_region (n := 48) List.length_replicate hmw2
                                      sym =>
                                        fsteps; ftactic =>
                                          refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                                          dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                                          refine ⟨_, by rw [add_sext0, ← hpws]; fperm hw2,
                                            fun mw3 hmw3 => ?_⟩
                                          rw [add_sext0, ← hpws] at hmw3
                                          have hw3 := bytes_At_to_region (n := 1200)
                                            List.length_replicate hmw3
                                          have hhl_bv : BitVec.setWidth 64 hs.hash_len =
                                              BitVec.ofNat 64 c.hash.digestLen := by
                                            apply BitVec.eq_of_toNat_eq
                                            rw [hhl_to, BitVec.toNat_ofNat]
                                            cases c.hash <;> decide
                                          sym =>
                                            fsteps; ftactic =>
                                              refine focus_pop_mem_fin fun m_fin hm_fin_eq => ?_
                                              rename_i hmf_reg
                                              have hw_fin : (region p_ws 1200 ⋆
                                                  (region p_hl 8 ⋆ (region p_th 48 ⋆
                                                    (region p_fk 48 ⋆
                                                      (Eq (hs.At hsPtr) ⋆
                                                        Eq ((Spec.ksFinishedMac (hsToKsState c hs)
                                                          (isServer ≠ 0#32) th).At outPtr) ⋆
                                                        cell64 outLenPtr
                                                          (BitVec.ofNat 64 c.hash.digestLen) ⋆
                                                        R))))) m_fin := by
                                                rw [hm_fin_eq, ← hhl_bv, ← cell_i64_eq]
                                                fperm hmf_reg
                                              obtain ⟨mf1, hmf1, hR1⟩ := pop_stack_1 hw_fin
                                              obtain ⟨mf2, hmf2, hR2⟩ := pop_stack_1 hR1
                                              obtain ⟨mf3, hmf3, hR3⟩ := pop_stack_1 hR2
                                              obtain ⟨mf4, hmf4, hR4⟩ := pop_stack_1 hR3
                                              refine ⟨mf1, hpws ▸ hmf1, ?_⟩
                                              sym => fsteps; ftactic =>
                                                refine ⟨mf2, hphl ▸ hmf2, ?_⟩
                                                sym => fsteps; ftactic =>
                                                  refine ⟨mf3, hpth ▸ hmf3, ?_⟩
                                                  sym => fsteps; tactic =>
                                                    exact ⟨mf4, hpfk ▸ hmf4, hQ1 mf4 hR4⟩
                            cases hhash : c.hash with
                            | sha256 =>
                              have hne48 : BitVec.setWidth 64 hs.hash_len ≠ 48#64 := by
                                rw [hhl_c, hhash]; decide
                              simp only [hhash, Tls13Hash.digestLen] at hmwz_all hfkeyL hthL_tr
                              simp only [hhash, Tls13Hash.digestLen] at hhl_to
                              sym =>
                                fsteps; ftactic =>
                                  rw [sep_region_split_eq (a := p_ws) (n1 := 576) (n2 := 624)
                                    (by decide)] at hmwz_all
                                  refine FC.Head.head_wpRoInd_call rfl (hHmac256 _ _ _ _ ?_)
                                  dsimp only [HmacHkdf.hmacSha256Spec, vals, Arg.val]
                                  rw [ite_eq_left ⟨by rw [hhl_to]; decide, by decide⟩]
                                  refine ⟨fkey, th, _, by rw [hhl_to, hfkeyL],
                                    by rw [hthL_tr]; decide,
                                    by rw [add_sext0, add_sext0, add_sext0, ← hpfk, ← hpth, ← hpws]
                                       fperm hmwz_all,
                                    fun m3 hm3 => ?_⟩
                                  rw [add_sext0, add_sext0, add_sext0, ← hpfk, ← hpth, ← hpws]
                                    at hm3
                                  have hmac_s : HmacHkdf.hmacSha256 fkey th =
                                      Spec.ksFinishedMac (hsToKsState c hs) (isServer ≠ 0#32) th :=
                                    by simpa [fkey, baseSec, hhash, Tls13.tls13FinishedVerifyData,
                                      Tls13Hash.hmac] using hmac_eq c th hcid
                                  rw [hmac_s] at hm3
                                  apply hJw_ok m3
                                  have h1 := bytes_At_to_region (n := 32) hfkeyL
                                    (by fperm hm3 : (Eq (fkey.At p_fk) ⋆ _) m3)
                                  have h2 := bytes_At_to_region (n := 32) hthL_tr
                                    (by fperm h1 : (Eq (th.At p_th) ⋆ _) m3)
                                  have h3 := cell64_to_region_8
                                    (by fperm h2 : (cell (t := i64) p_hl _ ⋆ _) m3)
                                  have h4 := bytes_At_to_region (n := 576) List.length_replicate
                                    (by fperm h3 : (Eq ((List.replicate 576 0).At p_ws) ⋆ _) m3)
                                  rw [sep_region_split_eq (a := p_fk) (n1 := 32) (n2 := 16)
                                    (by decide),
                                    sep_region_split_eq (a := p_th) (n1 := 32) (n2 := 16)
                                    (by decide),
                                    sep_region_split_eq (a := p_ws) (n1 := 576) (n2 := 624)
                                    (by decide)]
                                  fperm h4
                            | sha384 =>
                              have heq48 : BitVec.setWidth 64 hs.hash_len = 48#64 := by
                                rw [hhl_c, hhash]; rfl
                              simp only [hhash, Tls13Hash.digestLen] at hmwz_all hfkeyL hthL_tr
                              simp only [hhash, Tls13Hash.digestLen] at hhl_to
                              sym =>
                                fsteps; ftactic =>
                                  rw [sep_region_split_eq (a := p_ws) (n1 := 1152) (n2 := 48)
                                    (by decide)] at hmwz_all
                                  refine FC.Head.head_wpRoInd_call rfl (hHmac384 _ _ _ _ ?_)
                                  dsimp only [Sha384.hmacSha384Spec, Sha384.hmacSha384WorkBytes,
                                    bytes, vals, Arg.val]
                                  rw [ite_eq_left ⟨by rw [hhl_to]; decide, by decide⟩]
                                  refine ⟨fkey, th, _, by rw [hhl_to, hfkeyL],
                                    by rw [hthL_tr]; decide,
                                    by rw [add_sext0, add_sext0, add_sext0, ← hpfk, ← hpth, ← hpws]
                                       fperm hmwz_all,
                                    fun m3 hm3 => ?_⟩
                                  rw [add_sext0, add_sext0, add_sext0, ← hpfk, ← hpth, ← hpws]
                                    at hm3
                                  have hmac_s : Sha384.Spec.hmacSha384 fkey th =
                                      Spec.ksFinishedMac (hsToKsState c hs) (isServer ≠ 0#32) th :=
                                    by simpa [fkey, baseSec, hhash, Tls13.tls13FinishedVerifyData,
                                      Tls13Hash.hmac] using hmac_eq c th hcid
                                  rw [hmac_s] at hm3
                                  apply hJw_ok m3
                                  have h1 := bytes_At_to_region (n := 48) hfkeyL
                                    (by fperm hm3 : (Eq (fkey.At p_fk) ⋆ _) m3)
                                  have h2 := bytes_At_to_region (n := 48) hthL_tr
                                    (by fperm h1 : (Eq (th.At p_th) ⋆ _) m3)
                                  have h3 := cell64_to_region_8
                                    (by fperm h2 : (cell (t := i64) p_hl _ ⋆ _) m3)
                                  have h4 := bytes_At_to_region (n := 1152) List.length_replicate
                                    (by fperm h3 : (Eq ((List.replicate 1152 0).At p_ws) ⋆ _) m3)
                                  simp only [show (48 - 48 : Nat) = 0 from rfl,
                                    region_zero_eq_emp] at h4
                                  rw [sep_region_split_eq (a := p_ws) (n1 := 1152) (n2 := 48)
                                    (by decide)]
                                  fperm h4
    dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits]
    by_cases hsrv : isServer ≠ 0#32
    · refine ⟨fun _ => ?_, fun h => absurd h (by simp [hsrv])⟩
      rw [add_sext0]
      exact hJ_for 1656 hs.server_handshake_secret (by decide)
        (SSL_HANDSHAKE.slice_server_handshake_secret hs) hshs_nz
        (fun c th _ => by simp [Spec.ksFinishedMac, hsToKsState, hsrv])
    · have hcli : isServer = 0#32 := Classical.not_not.mp hsrv
      subst hcli
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      rw [add_sext0]
      exact hJ_for 1608 hs.client_handshake_secret (by decide)
        (SSL_HANDSHAKE.slice_client_handshake_secret hs) hchs_nz
        (fun c th _ => by simp [Spec.ksFinishedMac, hsToKsState])

#assert_std3 bssl_tls13_finished_mac_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
