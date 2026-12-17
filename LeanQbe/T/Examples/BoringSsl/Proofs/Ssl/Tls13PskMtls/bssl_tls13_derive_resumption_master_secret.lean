/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_derive_resumption_master_secret`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_tls13_derive_resumption_master_secret`. -/
public theorem bssl_tls13_derive_resumption_master_secret_wp (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv) (hRo : Tls13PskMtlsRo ro)
    (hValid : Γ.Has "pm_valid_cipher" pmValidCipherSpec)
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro)) :
    ∀ a m Q X, bsslTls13DeriveResumptionMasterSecretSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_derive_resumption_master_secret_body a m Q X := by
  rintro ⟨cid, msPtr, hashPtr, outPtr, outLenPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13DeriveResumptionMasterSecretSpec, withZeroOutLen] at hPre
  unfold Func.wpRoInd bssl_tls13_derive_resumption_master_secret_body
  by_cases hol : outLenPtr = 0#64
  · rw [ite_eq_left hol] at hPre; subst hol
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [pmValidCipherSpec, vals, Arg.val]
        cases hcid : cipherIdToCipher? cid with
        | none =>
          rw [hcid] at hPre; dsimp only at hPre
          rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]; sym => fsteps
        | some c =>
          rw [hcid] at hPre; simp only [or_true, ↓reduceIte] at hPre
          have hval : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
            rcases cipherIdToCipher?_some_cases hcid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          rw [ite_eq_left hval]
          by_cases hm : msPtr = 0#64 <;> (try subst hm) <;>
          by_cases hh : hashPtr = 0#64 <;> (try subst hh) <;>
          by_cases ho : outPtr = 0#64 <;> (try subst ho) <;> sym => fsteps
  · rw [ite_eq_right hol] at hPre
    rcases hPre with ⟨R_l, hm_l, hK⟩
    obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl hm_l
    clear hm_l
    sym =>
      fsteps; ftactic =>
        have hPost := hK _ (by assumption)
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [pmValidCipherSpec, vals, Arg.val]
        cases hcid : cipherIdToCipher? cid with
        | none =>
          rw [hcid] at hPost; dsimp only at hPost
          rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]; sym => fsteps
        | some c =>
          rw [hcid] at hPost; dsimp only at hPost
          have hcases := cipherIdToCipher?_some_cases hcid
          have hval : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
            rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          rw [ite_eq_left hval]
          by_cases hnull : msPtr = 0#64 ∨ hashPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64
          · rw [ite_eq_left hnull] at hPost
            rcases hnull with rfl | rfl | rfl | hbad
            · sym => fsteps
            · by_cases hm : msPtr = 0#64 <;> (try subst hm) <;> sym => fsteps
            · by_cases hm : msPtr = 0#64 <;> (try subst hm) <;>
              by_cases hh : hashPtr = 0#64 <;> (try subst hh) <;> sym => fsteps
            · exact absurd hbad hol
          · rw [ite_eq_right hnull] at hPost
            rcases not_or.mp hnull with ⟨hmsNz, hrest1⟩
            rcases not_or.mp hrest1 with ⟨hhshNz, hrest2⟩
            rcases not_or.mp hrest2 with ⟨houtNz, holNz⟩
            rcases hPost with ⟨msBs, hshBs, R, hdisj, hmsL, hhshL, hm0, hbrMs, hbrHsh, hQ⟩
            obtain ⟨p_lbl, ha_lbl, hnz_lbl, R_ro, hro_lbl⟩ :=
              roHasBytes_to_ro_sep hRo.lbl_res_master
                (by decide : (Tls13.labelResMaster ++ [0]).take Tls13.labelResMaster.length =
                  Tls13.labelResMaster) (by decide)
            have hrmsEq := pmKdf_deriveResumptionMasterSecret_eq c.hash msBs hshBs
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
                  dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]
                  rw [hcid]; dsimp only
                  rw [ite_eq_right (by intro h; rcases h with h | h | h | h | ⟨_, h⟩
                                       · exact houtNz h
                                       · exact hmsNz h
                                       · exact hhshNz h
                                       · exact absurd h (by decide)
                                       · exact hnz_lbl h)]
                  refine ⟨msBs, Tls13.labelResMaster, hshBs, cell64 outLenPtr 0#64 ⋆ R,
                    hdisj, hmsL, by decide, hhshL, by fperm hm0, hbrMs,
                    Or.inr ⟨hdisj, R_ro, hro_lbl⟩, hbrHsh, fun m1 hm1 => ?_⟩
                  sym => fsteps; tactic =>
                    rw [hrmsEq]
                    dsimp only [Tls13Cipher.hash, Tls13Hash.digestLen] at *
                    framecalc

#assert_std3 bssl_tls13_derive_resumption_master_secret_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
