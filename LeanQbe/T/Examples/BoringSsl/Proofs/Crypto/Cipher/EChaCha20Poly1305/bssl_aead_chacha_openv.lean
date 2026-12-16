/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProofs
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305.Basic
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
# FrameCalc WP Proof of `bssl_aead_chacha_openv`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_aead_chacha_openv` against `bsslAeadChachaOpenvSpec`. -/
public theorem bssl_aead_chacha_openv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFill : Γ.Has "fill_cfg_words" (fillCfgWordsSpec ro))
    (hOpen : Γ.Has "aead_chacha20_poly1305_bssl_open" ChaChaPoly.aeadChaChaBsslOpenSpec_wp)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslAeadChachaOpenvSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_chacha_openv_body xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_chacha_openv_body, bsslAeadChachaOpenvSpec] at hspec ⊢
  by_cases hbad : numIovs ≠ 1#64 ∨ numAd ≠ 1#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with h1 | h2
    · sym => fsteps
    · by_cases h1 : numIovs = 1#64 <;> ((try subst h1); sym => fsteps)
  · rw [ite_eq_right hbad] at hspec
    obtain ⟨rfl, rfl⟩ := aead_counts_ok hbad
    rcases hspec with ⟨outPtr, ctPtr, iovLen, R0, hm0, hrest⟩
    have hldLenM := (iovec_loads_mem hm0).2.2
    have hldLen := loadVal_roLoadMem_of_mem (ro := ro.mem) hldLenM
    by_cases hsh : iovLen.toNat < 16
    · rw [ite_eq_left hsh] at hrest
      dsimp only [IovecMem] at hm0; sym => fsteps
    · rw [ite_eq_right hsh] at hrest
      rcases hrest with ⟨aadPtr, aadLen, key, nonce, hkl, hnl, hcase⟩
      let ctLen := iovLen.toNat - 16
      let maxOutBv := iovLen - 16#64
      have hmoEq : maxOutBv.toNat = ctLen := by
        dsimp only [maxOutBv, ctLen]
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
      have hctLt : ctLen < 2 ^ 64 := hmoEq ▸ maxOutBv.isLt
      have hiovEq : iovLen = BitVec.ofNat 64 (ctLen + 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := iovLen.isLt; omega)]; omega
      have hm0' := hm0; dsimp only [IovecMem] at hm0'
      sym => fsteps; tactic =>
        clear hm0'
        sym => fsteps; tactic =>
          rename_i m2 pk _ hpkL hm2
          have hdisj := chacha_pk_ro_disj (ro := ro.mem) hm2 ‹_› (by omega)
          have hldLen2 := loadVal_of_sep_eqM (ro := ro) (m3 := m2)
            (by rw [bytes_eq_eq_At] at hm2; fperm hm2) hldLen hldLenM
          refine chacha_load_len_sub hldLen2 ?_
          rcases hcase with hC1 | hC2 | hC3 | hC4
          · rcases hC1 with ⟨halias, had, hbrK, hbrN, hQ0⟩
            refine chacha_fill_eqM hFill hkl hnl (by omega) hm2
              (aeadFrameBytes_of_eqM_stackalloc hbrK hm2 hdisj)
              (aeadFrameBytes_of_eqM_stackalloc hbrN hm2 hdisj) fun m3 hm3 => ?_
            refine chacha_post_fill_loads hm3 ⟨R0, hm0⟩ had ?_
            refine wpRoInd_call_m hOpen ⟨key, nonce, 12, maxOutBv.toNat, Eq m, hkl, hnl,
              by decide, maxOutBv.isLt, hm3, Or.inl ⟨?_, ?_⟩⟩
            · dsimp only [vals, Arg.val]
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact halias
            · refine aead_zero_reclaim_wp hZero
                (cfgBs := ChaChaPoly.chachaBsslCfg key nonce 12 maxOutBv.toNat) (cfgN := 60)
                (P := Eq m) (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 _) (by decide)
                hm3 fun m5 m6 hm6s hm6p => ?_
              subst hm6p; dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
              exact chacha_ret_done ‹_› hm6s hQ0
          · rcases hC2 with ⟨halias, hovf, R, hmR, hfiov, hfad, hfrK, hfrN, hQ0⟩
            refine chacha_fill_eqM hFill hkl hnl (by omega) hm2
              (aeadFrameBytes_from_R_to_eqM hmR hfrK hm2 hdisj)
              (aeadFrameBytes_from_R_to_eqM hmR hfrN hm2 hdisj) fun m3 hm3 => ?_
            refine chacha_post_fill_loads hm3 (framePred_sep_exists hmR hfiov)
              (framePred_sep_exists hmR hfad) ?_
            obtain ⟨oldOut, holdL, hmO⟩ := region_to_eq_At hmR
            have hm3' := chacha_sep_eqM_sub hmO hm3
            rw [hmoEq] at hm3 hm3'
            refine wpRoInd_call_m hOpen ⟨key, nonce, 12, ctLen, Eq m, hkl, hnl,
              by decide, hctLt, hm3, Or.inr (Or.inl ⟨?_, ?_, oldOut, R, holdL,
                by dsimp only [Arg.val]; fperm hm3', fun m4 hm4 => ?_⟩)⟩
            · dsimp only [vals, Arg.val]
              rw [show BitVec.ofNat 64 ctLen = maxOutBv from by rw [← hmoEq]; simp]
              exact halias
            · dsimp only [vals, Arg.val, ChaChaPoly.chachaBsslOpenBadArgs]
              exact Or.inr (Or.inr (Or.inl hovf))
            · dsimp only [Arg.val] at hm4
              refine aead_zero_reclaim_wp hZero
                (cfgBs := ChaChaPoly.chachaBsslCfg key nonce 12 ctLen) (cfgN := 60)
                (P := Eq ((List.replicate ctLen 0).At outPtr) ⋆ R)
                (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 _) (by decide)
                (by fperm hm4) fun m5 m6 hm6s hm6p => ?_
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
              exact chacha_ret_done ‹_› hm6s (hQ0 m6 hm6p)
          · rcases hC3 with ⟨halias, aadBs, ctTag, R, haadL, hctl, hctM, hmR,
              hfiov, hfad, hfrK, hfrN, hQ1⟩
            have hmR' : ((region outPtr ctLen ⋆ Eq (aadBs.At aadPtr) ⋆
                Eq (ctTag.At ctPtr)) ⋆ R) m := by fperm hmR
            refine chacha_fill_eqM hFill hkl hnl (by omega) hm2
              (aeadFrameBytes_from_R_to_eqM hmR' hfrK hm2 hdisj)
              (aeadFrameBytes_from_R_to_eqM hmR' hfrN hm2 hdisj) fun m3 hm3 => ?_
            refine chacha_post_fill_loads hm3 (framePred_sep_exists hmR' hfiov)
              (framePred_sep_exists hmR' hfad) ?_
            obtain ⟨oldOut, holdL, hmO⟩ :=
              region_to_eq_At (by fperm hmR : (region outPtr ctLen ⋆ _) m)
            have hm3' := chacha_sep_eqM_sub hmO hm3
            rw [hmoEq] at hm3 hm3'
            refine wpRoInd_call_m hOpen ⟨key, nonce, 12, ctLen, Eq m, hkl, hnl,
              by decide, hctLt, hm3, Or.inr (Or.inr (Or.inl ⟨?_, rfl, oldOut, aadBs, ctTag,
                ctLen, R, by omega, holdL, Nat.le_refl _, haadL ▸ aadLen.isLt, hctM,
                by dsimp only [vals, Arg.val]; rw [haadL]; simp,
                by dsimp only [vals, Arg.val]; exact hiovEq,
                by dsimp only [Arg.val]; fperm hm3', fun m4 hm4 => ?_⟩))⟩
            · dsimp only [vals, Arg.val]
              rw [show BitVec.ofNat 64 ctLen = maxOutBv from by rw [← hmoEq]; simp]
              exact halias
            · dsimp only [Arg.val] at hm4
              cases hop : ChaChaPoly.aead_chacha20_poly1305_open key nonce aadBs
                  (ctTag.take ctLen) (ctTag.drop ctLen) with
              | none =>
                simp only [hop] at hm4
                refine aead_zero_reclaim_wp hZero
                  (cfgBs := ChaChaPoly.chachaBsslCfg key nonce 12 ctLen) (cfgN := 60)
                  (P := Eq ((List.replicate ctLen (0 : UInt8)).At outPtr) ⋆
                    Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R)
                  (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 _) (by decide)
                  (by fperm hm4) fun m5 m6 hm6s hm6p => ?_
                dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
                have hQ' := hQ1 m6; rw [hop] at hQ'
                exact chacha_ret_done ‹_› hm6s (hQ' (by fperm hm6p))
              | some pt =>
                simp only [hop, show oldOut.drop ctLen = [] by simp [holdL], List.append_nil]
                  at hm4
                refine aead_zero_reclaim_wp hZero
                  (cfgBs := ChaChaPoly.chachaBsslCfg key nonce 12 ctLen) (cfgN := 60)
                  (P := Eq (pt.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R)
                  (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 _) (by decide)
                  (by fperm hm4) fun m5 m6 hm6s hm6p => ?_
                dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
                have hQ' := hQ1 m6; rw [hop] at hQ'
                exact chacha_ret_done ‹_› hm6s (hQ' (by fperm hm6p))
          · rcases hC4 with ⟨rfl, aadBs, ctTag, R, haadL, hctl, hctM, hmR,
              hfiov, hfad, hfrK, hfrN, hQ1⟩
            have hmR' : ((Eq (ctTag.At outPtr) ⋆ Eq (aadBs.At aadPtr)) ⋆ R) m := by fperm hmR
            refine chacha_fill_eqM hFill hkl hnl (by omega) hm2
              (aeadFrameBytes_from_R_to_eqM hmR' hfrK hm2 hdisj)
              (aeadFrameBytes_from_R_to_eqM hmR' hfrN hm2 hdisj) fun m3 hm3 => ?_
            refine chacha_post_fill_loads hm3 (framePred_sep_exists hmR' hfiov)
              (framePred_sep_exists hmR' hfad) ?_
            have hm3' := chacha_sep_eqM_sub hmR hm3
            rw [hmoEq] at hm3 hm3'
            refine wpRoInd_call_m hOpen ⟨key, nonce, 12, ctLen, Eq m, hkl, hnl,
              by decide, hctLt, hm3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ctTag, [], aadBs, ctLen,
                R, by omega, Nat.le_refl _, by simp,
                by simp only [List.length_nil]; have := iovLen.isLt; omega,
                haadL ▸ aadLen.isLt, hctM,
                by dsimp only [vals, Arg.val]; rw [haadL]; simp,
                by dsimp only [vals, Arg.val]; exact hiovEq,
                by dsimp only [Arg.val]; rw [List.append_nil]; fperm hm3',
                fun m4 hm4 => ?_⟩))⟩
            dsimp only [Arg.val] at hm4
            cases hop : ChaChaPoly.aead_chacha20_poly1305_open key nonce aadBs
                (ctTag.take ctLen) (ctTag.drop ctLen) with
            | none =>
              simp only [hop, List.append_nil] at hm4
              refine aead_zero_reclaim_wp hZero
                (cfgBs := ChaChaPoly.chachaBsslCfg key nonce 12 ctLen) (cfgN := 60)
                (P := Eq ((List.replicate ctLen (0 : UInt8) ++ ctTag.drop ctLen).At outPtr) ⋆
                  Eq (aadBs.At aadPtr) ⋆ R)
                (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 _) (by decide)
                (by fperm hm4) fun m5 m6 hm6s hm6p => ?_
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
              have hQ' := hQ1 m6; rw [hop] at hQ'
              exact chacha_ret_done ‹_› hm6s (hQ' (by fperm hm6p))
            | some pt =>
              simp only [hop, List.append_nil] at hm4
              refine aead_zero_reclaim_wp hZero
                (cfgBs := ChaChaPoly.chachaBsslCfg key nonce 12 ctLen) (cfgN := 60)
                (P := Eq ((pt ++ ctTag.drop ctLen).At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R)
                (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 _) (by decide)
                (by fperm hm4) fun m5 m6 hm6s hm6p => ?_
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
              have hQ' := hQ1 m6; rw [hop] at hQ'
              exact chacha_ret_done ‹_› hm6s (hQ' (by fperm hm6p))

#assert_std3 bssl_aead_chacha_openv_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305
