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
# FrameCalc WP Proof of `bssl_aead_chacha_sealv`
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

/-- WP soundness proof for `bssl_aead_chacha_sealv` against `bsslAeadChachaSealvSpec`. -/
public theorem bssl_aead_chacha_sealv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFill : Γ.Has "fill_cfg_words" (fillCfgWordsSpec ro))
    (hSeal : Γ.Has "aead_chacha20_poly1305_bssl_seal" ChaChaPoly.aeadChaChaBsslSealSpec_wp)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslAeadChachaSealvSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_chacha_sealv_body xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_chacha_sealv_body, bsslAeadChachaSealvSpec] at hspec ⊢
  by_cases hbad : numIovs ≠ 1#64 ∨ numAd ≠ 1#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with h1 | h2
    · sym => fsteps
    · by_cases h1 : numIovs = 1#64 <;> ((try subst h1); sym => fsteps)
  · rw [ite_eq_right hbad] at hspec
    obtain ⟨rfl, rfl⟩ := aead_counts_ok hbad
    rcases hspec with ⟨outPtr, ptPtr, ptLen, aadPtr, aadLen, key, nonce, hkl, hnl, hcase⟩
    have hiov : ∃ R0, (IovecMem iovs outPtr ptPtr ptLen ⋆ R0) m := by
      rcases hcase with h | h | h | h
      · exact h.2.1
      · rcases h.2.2 with ⟨R, hmR, hfi, _⟩; exact framePred_sep_exists hmR hfi
      · rcases h.2 with ⟨_, _, R, _, _, _, hmR, hfi, _⟩
        exact framePred_sep_exists (by fperm hmR) hfi
      · rcases h.2 with ⟨_, _, R, _, _, _, hmR, hfi, _⟩
        exact framePred_sep_exists (by fperm hmR) hfi
    obtain ⟨R0, hR0⟩ := hiov
    have hldLenM := (iovec_loads_mem hR0).2.2
    have hldLen := loadVal_roLoadMem_of_mem (ro := ro.mem) hldLenM
    let maxOutBv := ptLen + 16#64
    sym => fsteps; tactic =>
      rename_i m2 pk _ hpkL hm2
      have hdisj := chacha_pk_ro_disj (ro := ro.mem) hm2 ‹_› (by omega)
      have hldLen2 := loadVal_of_sep_eqM (ro := ro) (m3 := m2)
        (by rw [bytes_eq_eq_At] at hm2; fperm hm2) hldLen hldLenM
      refine chacha_load_len_add hldLen2 ?_
      rcases hcase with hC1 | hC2 | hC3 | hC4
      · rcases hC1 with ⟨halias, hiov1, had, hbrK, hbrN, hQ0⟩
        refine chacha_fill_eqM hFill hkl hnl (by omega) hm2
          (aeadFrameBytes_of_eqM_stackalloc hbrK hm2 hdisj)
          (aeadFrameBytes_of_eqM_stackalloc hbrN hm2 hdisj) fun m3 hm3 => ?_
        refine chacha_post_fill_loads hm3 hiov1 had ?_
        refine wpRoInd_call_m hSeal ⟨key, nonce, 12, maxOutBv.toNat, Eq m, hkl, hnl,
          by decide, maxOutBv.isLt, hm3, Or.inl ⟨?_, ?_⟩⟩
        · dsimp only [vals, Arg.val]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact halias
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
        refine wpRoInd_call_m hSeal ⟨key, nonce, 12, maxOutBv.toNat, Eq m, hkl, hnl,
          by decide, maxOutBv.isLt, hm3, Or.inr (Or.inl ⟨?_, ?_, oldOut, R, holdL,
            by dsimp only [Arg.val]; fperm hm3', fun m4 hm4 => ?_⟩)⟩
        · dsimp only [vals, Arg.val]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact halias
        · dsimp only [vals, Arg.val, ChaChaPoly.chachaBsslSealBadArgs]
          rcases hovf with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · dsimp only [Arg.val] at hm4
          refine aead_zero_reclaim_wp hZero
            (cfgBs := ChaChaPoly.chachaBsslCfg key nonce 12 maxOutBv.toNat) (cfgN := 60)
            (P := Eq ((List.replicate maxOutBv.toNat 0).At outPtr) ⋆ R)
            (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 _) (by decide)
            (by fperm hm4) fun m5 m6 hm6s hm6p => ?_
          dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
          exact chacha_ret_done ‹_› hm6s (hQ0 m6 hm6p)
      · rcases hC3 with ⟨halias, aadBs, ptBs, R, haadL, hptL, hptM, hmR,
          hfiov, hfad, hfrK, hfrN, hQ1⟩
        have hmR' : ((region outPtr (ptBs.length + 16) ⋆ Eq (aadBs.At aadPtr) ⋆
            Eq (ptBs.At ptPtr)) ⋆ R) m := by fperm hmR
        have hpt16Lt : ptBs.length + 16 < 2 ^ 64 := by
          unfold ChaChaPoly.aeadMaxPtLen at hptM; omega
        have hmoEq : maxOutBv.toNat = ptBs.length + 16 := by
          dsimp only [maxOutBv]
          rw [BitVec.toNat_add, ← hptL, show (16#64 : BitVec 64).toNat = 16 from rfl,
            Nat.mod_eq_of_lt hpt16Lt]
        refine chacha_fill_eqM hFill hkl hnl (by omega) hm2
          (aeadFrameBytes_from_R_to_eqM hmR' hfrK hm2 hdisj)
          (aeadFrameBytes_from_R_to_eqM hmR' hfrN hm2 hdisj) fun m3 hm3 => ?_
        refine chacha_post_fill_loads hm3 (framePred_sep_exists hmR' hfiov)
          (framePred_sep_exists hmR' hfad) ?_
        obtain ⟨oldOut, holdL, hmO⟩ :=
          region_to_eq_At (by fperm hmR : (region outPtr (ptBs.length + 16) ⋆ _) m)
        have hm3' := chacha_sep_eqM_sub hmO hm3
        rw [hmoEq] at hm3 hm3'
        refine wpRoInd_call_m hSeal ⟨key, nonce, 12, ptBs.length + 16, Eq m, hkl, hnl,
          by decide, hpt16Lt, hm3, Or.inr (Or.inr (Or.inl ⟨?_, rfl, oldOut, aadBs, ptBs, R,
            holdL, Nat.le_refl _, haadL ▸ aadLen.isLt, hptM,
            by dsimp only [vals, Arg.val]; rw [haadL]; simp,
            by dsimp only [vals, Arg.val]; rw [hptL]; simp,
            by dsimp only [Arg.val]; fperm hm3', fun m4 hm4 => ?_⟩))⟩
        · dsimp only [vals, Arg.val]
          rw [show BitVec.ofNat 64 (ptBs.length + 16) = maxOutBv from by rw [← hmoEq]; simp]
          exact halias
        · dsimp only [Arg.val] at hm4
          rw [show oldOut.drop (ptBs.length + 16) = [] by simp [holdL], List.append_nil] at hm4
          refine aead_zero_reclaim_wp hZero
            (cfgBs := ChaChaPoly.chachaBsslCfg key nonce 12 (ptBs.length + 16)) (cfgN := 60)
            (P := Eq ((ChaChaPoly.aeadSealCombined key nonce aadBs ptBs).At outPtr) ⋆
              Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R)
            (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 _) (by decide)
            (by fperm hm4) fun m5 m6 hm6s hm6p => ?_
          dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
          exact chacha_ret_done ‹_› hm6s (hQ1 m6 (by fperm hm6p))
      · rcases hC4 with ⟨rfl, aadBs, ptBs, R, haadL, hptL, hptM, hmR,
          hfiov, hfad, hfrK, hfrN, hQ1⟩
        have hmR' : ((Eq (ptBs.At outPtr) ⋆ region (outPtr + ptLen) 16 ⋆
            Eq (aadBs.At aadPtr)) ⋆ R) m := by fperm hmR
        have hpt16Lt : ptBs.length + 16 < 2 ^ 64 := by
          unfold ChaChaPoly.aeadMaxPtLen at hptM; omega
        have hmoEq : maxOutBv.toNat = ptBs.length + 16 := by
          dsimp only [maxOutBv]
          rw [BitVec.toNat_add, ← hptL, show (16#64 : BitVec 64).toNat = 16 from rfl,
            Nat.mod_eq_of_lt hpt16Lt]
        refine chacha_fill_eqM hFill hkl hnl (by omega) hm2
          (aeadFrameBytes_from_R_to_eqM hmR' hfrK hm2 hdisj)
          (aeadFrameBytes_from_R_to_eqM hmR' hfrN hm2 hdisj) fun m3 hm3 => ?_
        refine chacha_post_fill_loads hm3 (framePred_sep_exists hmR' hfiov)
          (framePred_sep_exists hmR' hfad) ?_
        obtain ⟨tailOut, htailL, hmT⟩ :=
          region_to_eq_At (p := outPtr + ptLen) (n := 16) (by fperm hmR)
        have hmMerged : (Eq ((ptBs ++ tailOut).At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R) m := by
          have hm1 := sep_bytes_merge (p := outPtr) (xs := ptBs) (ys := tailOut) (by omega)
            (by rw [show BitVec.ofNat 64 ptBs.length = ptLen by rw [hptL]; simp]; fperm hmT)
          fperm hm1
        have hm3' := chacha_sep_eqM_sub hmMerged hm3
        rw [hmoEq] at hm3 hm3'
        refine wpRoInd_call_m hSeal ⟨key, nonce, 12, ptBs.length + 16, Eq m, hkl, hnl,
          by decide, hpt16Lt, hm3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptBs, tailOut, aadBs, R,
            by omega, by omega, haadL ▸ aadLen.isLt, hptM,
            by dsimp only [vals, Arg.val]; rw [haadL]; simp,
            by dsimp only [vals, Arg.val]; rw [hptL]; simp,
            by dsimp only [Arg.val]; fperm hm3', fun m4 hm4 => ?_⟩))⟩
        dsimp only [Arg.val] at hm4
        rw [show tailOut.drop 16 = [] by simp [htailL], List.append_nil] at hm4
        refine aead_zero_reclaim_wp hZero
          (cfgBs := ChaChaPoly.chachaBsslCfg key nonce 12 (ptBs.length + 16)) (cfgN := 60)
          (P := Eq ((ChaChaPoly.aeadSealCombined key nonce aadBs ptBs).At outPtr) ⋆
            Eq (aadBs.At aadPtr) ⋆ R)
          (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 _) (by decide)
          (by fperm hm4) fun m5 m6 hm6s hm6p => ?_
        dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
        exact chacha_ret_done ‹_› hm6s (hQ1 m6 (by fperm hm6p))

#assert_std3 bssl_aead_chacha_sealv_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305
