/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Proof for `bssl_x509_extract_ed25519_cert`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_extract_ed25519_cert`. -/
public theorem bssl_x509_extract_ed25519_cert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hImpl : Γ.Has "asym_extract_ed25519_cert_impl" (asymExtractEd25519CertImplSpec ro)) :
    ∀ a m Q X, bsslX509ExtractEd25519CertSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_extract_ed25519_cert_body a m Q X := by
  rintro ⟨certPtr, certLen, tbsOffPtr, tbsLenPtr, outPubPtr, sigOffPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_extract_ed25519_cert_body
  dsimp only [bsslX509ExtractEd25519CertSpec] at hspec
  by_cases hOff0 : tbsOffPtr = 0#64
  · subst hOff0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hOff0 ?_
  by_cases hLen0 : tbsLenPtr = 0#64
  · subst hLen0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hLen0 ?_
  by_cases hSig0 : sigOffPtr = 0#64
  · subst hSig0; rw [ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))] at hspec
    exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hSig0 ?_
  refine wpRoInd_sa_meta3 (H := Eq m) rfl fun mp m1 hm1 hDisj1 hNull1 dMp hdMp => ?_
  have hAddr0 : mp + BitVec.signExtend 64 (0 : BitVec 32) * 8 = mp := by
    rw [bv_m0_8, BitVec.add_zero]
  by_cases hNullIn : certPtr = 0#64 ∨ outPubPtr = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr hNullIn)))] at hspec
    refine wpRoInd_call_has hImpl (fun r m' => r.1 = 0#32 ∧ m' = m1) ?_ ?_
    · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hAddr0,
        ite_eq_left (by rcases hNullIn with h | h; exact Or.inl h; exact Or.inr (Or.inr h))]
      exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      refine wpRoInd_jnz_ne0_0 ?_
      exact hdMp (0#32, ()) m1 (Eq m) (by fperm hm1) fun _ heq => heq ▸ hspec
  have hCertNe : certPtr ≠ 0#64 := fun h => hNullIn (Or.inl h)
  have hPubNe : outPubPtr ≠ 0#64 := fun h => hNullIn (Or.inr h)
  rw [ite_eq_right (by
    intro h; rcases h with h | h | h | h | h
    · exact hOff0 h
    · exact hLen0 h
    · exact hSig0 h
    · exact hCertNe h
    · exact hPubNe h)] at hspec
  obtain ⟨hNull0, certDer, hCertLen, hNoWrap, hMatch⟩ := hspec
  obtain ⟨hNull1', hMpNe⟩ := hNull1 hNull0
  cases hExt : extractEd25519CertFull certDer 2 0 with
  | none =>
    rw [hExt] at hMatch; obtain ⟨hBr, hQ0⟩ := hMatch
    have hfb1 : X509FrameBytesReadable ro m1 (Eq m) certPtr certDer := by
      rcases hBr with ⟨R', hm'⟩ | ⟨hdisj, R_ro, hro⟩
      · exact Or.inl fun mr hmr => hmr ▸ ⟨R', hm'⟩
      · exact Or.inr ⟨hDisj1 hdisj, R_ro, hro⟩
    refine wpRoInd_call_has hImpl (fun r m' => r.1 = 0#32 ∧ (region mp 24 ⋆ Eq m) m') ?_ ?_
    · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hAddr0, ite_eq_right (by intro h; rcases h with h | h | h
                                   · exact hCertNe h
                                   · exact hMpNe h
                                   · exact hPubNe h)]
      refine ⟨hNull1', certDer, Eq m, hCertLen, hNoWrap, ?_⟩
      change match extractEd25519CertFull certDer 2 0 with | none => _ | some _ => _
      rw [hExt]; exact ⟨hm1, hfb1, fun _ hm' => ⟨rfl, hm'⟩⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      refine wpRoInd_jnz_ne0_0 ?_
      exact hdMp (0#32, ()) m' (Eq m) (by fperm hm') fun _ heq => heq ▸ hQ0
  | some ext =>
    rw [hExt] at hMatch; obtain ⟨R, hmR, hfb0, hQ1⟩ := hMatch
    let RCall : Mem 64 → Prop :=
      region tbsOffPtr 8 ⋆ region tbsLenPtr 8 ⋆ region sigOffPtr 8 ⋆ R
    have hm1' : (region mp 24 ⋆ region outPubPtr 32 ⋆ RCall) m1 := by
      have hs := sep_subst_eq_l (by fperm hm1 : (Eq m ⋆ region mp 24) m1) hmR
      dsimp only [RCall]; fperm hs
    have hfb1 : X509FrameBytesReadable ro m1 RCall certPtr certDer :=
      frameBytesReadable_weaken_R (frameBytesReadable_ro_inter hfb0 hDisj1) fun _ hmr =>
        ⟨region tbsOffPtr 8 ⋆ region tbsLenPtr 8 ⋆ region sigOffPtr 8,
          by dsimp only [RCall] at hmr; fperm hmr⟩
    refine wpRoInd_call_has hImpl (fun r m' => r.1 = 1#32 ∧
        (meta3Mem mp (BitVec.ofNat 64 ext.tbsOff) (BitVec.ofNat 64 ext.tbsLen)
          (BitVec.ofNat 64 ext.sigOff) ⋆ Eq (ext.pub32.At outPubPtr) ⋆ RCall) m') ?_ ?_
    · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hAddr0, ite_eq_right (by intro h; rcases h with h | h | h
                                   · exact hCertNe h
                                   · exact hMpNe h
                                   · exact hPubNe h)]
      refine ⟨hNull1', certDer, RCall, hCertLen, hNoWrap, ?_⟩
      change match extractEd25519CertFull certDer 2 0 with | none => _ | some _ => _
      rw [hExt]; exact ⟨hm1', hfb1, fun _ hm' => ⟨rfl, hm'⟩⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      refine wpRoInd_jnz_ne0_1 ?_
      have hLd0 : loadVal (roLoadMem ro.mem m') i64
          (mp + BitVec.signExtend 64 (0 : BitVec 32) * 8) = some (BitVec.ofNat 64 ext.tbsOff) := by
        rw [bv_m0_8, BitVec.add_zero]
        exact load_cell64_ro (by unfold meta3Mem at hm'; fperm hm')
      refine ⟨BitVec.ofNat 64 ext.tbsOff, hLd0, ?_⟩
      obtain ⟨v0, hm'0⟩ :=
        region_to_cell64 (p := tbsOffPtr) (by dsimp only [RCall] at hm'; fperm hm')
      obtain ⟨hs1, hm1s⟩ := store_cell64 (BitVec.ofNat 64 ext.tbsOff) hm'0
      refine ⟨hs1, ?_⟩
      let m1s := storeMem m' i64 tbsOffPtr (BitVec.ofNat 64 ext.tbsOff)
      have hLd1 : loadVal (roLoadMem ro.mem m1s) i64
          (mp + BitVec.signExtend 64 (1 : BitVec 32) * 8) = some (BitVec.ofNat 64 ext.tbsLen) := by
        rw [bv_m1_8]; exact load_cell64_ro (by unfold meta3Mem at hm1s; fperm hm1s)
      refine ⟨BitVec.ofNat 64 ext.tbsLen, hLd1, ?_⟩
      obtain ⟨v1, hm'1⟩ := region_to_cell64 (p := tbsLenPtr) (by fperm hm1s)
      obtain ⟨hs2, hm2s⟩ := store_cell64 (BitVec.ofNat 64 ext.tbsLen) hm'1
      refine ⟨hs2, ?_⟩
      let m2s := storeMem m1s i64 tbsLenPtr (BitVec.ofNat 64 ext.tbsLen)
      have hLd2 : loadVal (roLoadMem ro.mem m2s) i64
          (mp + BitVec.signExtend 64 (2 : BitVec 32) * 8) = some (BitVec.ofNat 64 ext.sigOff) := by
        rw [bv_m2_8]; exact load_cell64_ro (by unfold meta3Mem at hm2s; fperm hm2s)
      refine ⟨BitVec.ofNat 64 ext.sigOff, hLd2, ?_⟩
      obtain ⟨v2, hm'2⟩ := region_to_cell64 (p := sigOffPtr) (by fperm hm2s)
      obtain ⟨hs3, hm3s⟩ := store_cell64 (BitVec.ofNat 64 ext.sigOff) hm'2
      refine ⟨hs3, ?_⟩
      have hmReg := meta3Mem_to_region (by fperm hm3s)
      dsimp only [Arg.val]
      exact hdMp (1#32, ()) _
        (cell64 tbsOffPtr (BitVec.ofNat 64 ext.tbsOff) ⋆
          cell64 tbsLenPtr (BitVec.ofNat 64 ext.tbsLen) ⋆
          cell64 sigOffPtr (BitVec.ofNat 64 ext.sigOff) ⋆
          Eq (ext.pub32.At outPubPtr) ⋆ R)
        (by fperm hmReg) hQ1

#assert_std3 bssl_x509_extract_ed25519_cert_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
