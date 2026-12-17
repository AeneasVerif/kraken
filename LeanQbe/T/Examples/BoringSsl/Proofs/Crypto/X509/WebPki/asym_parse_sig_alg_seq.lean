/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `asym_parse_sig_alg_seq`

Proves `asym_parse_sig_alg_seq_wp` against `asymParseSigAlgSeqSpec ro` (`parseSigAlgSeq`,
mixed Ed25519 / ECDSA-P256 `AlgorithmIdentifier` parser requiring absent parameters).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `asym_parse_sig_alg_seq`. -/
public theorem asym_parse_sig_alg_seq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : WebPkiRo ro)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hOid : Γ.Has "asym_oid_eq_bytes" (asymOidEqBytesSpec ro)) :
    ∀ a m Q X, asymParseSigAlgSeqSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_parse_sig_alg_seq_body a m Q X := by
  rintro ⟨algPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_parse_sig_alg_seq_body
  dsimp only [asymParseSigAlgSeqSpec] at hspec
  by_cases ha0 : algPtr = 0#64
  · subst ha0; rw [ite_eq_left rfl] at hspec
    exact wpRoInd_jnz_eq0_zero hspec
  rw [ite_eq_right ha0] at hspec
  refine wpRoInd_jnz_eq0_ne ha0 ?_
  obtain ⟨hNull, hDisj, cbs, R, hmCbs, hBody⟩ := hspec
  refine wpRoInd_sa_cbs_copy hmCbs fun pAlg m1 hm1 hDisj1 hNull1 dAlg hdAlg => ?_
  obtain ⟨hNull1', hpAlgNe⟩ := hNull1 hNull
  refine wpRoInd_sa_cbs_zero hm1 fun pOid m2 hm2 hDisj2 hNull2 dOid hdOid => ?_
  obtain ⟨_, hpOidNe⟩ := hNull2 hNull1'
  have hDisj2' : m2.inter ro.mem = ∅ := hDisj2 (hDisj1 hDisj)
  have hUnw : ∀ (rc : BitVec 8) (m_out : Mem 64),
      (region pAlg 16 ⋆ region pOid 16 ⋆ Eq m) m_out → Q (rc, ()) m →
      dOid (rc, ()) m_out := fun rc m_out hmOut hQrc =>
    hdOid (rc, ()) m_out (Eq m ⋆ region pAlg 16) (by fperm hmOut) fun _ h1 =>
      hdAlg (rc, ()) _ (Eq m) h1 fun _ heq => heq ▸ hQrc
  have hUnwCbs : ∀ (rc : BitVec 8) (cA cO : CBS) (m_out : Mem 64),
      (Eq (cA.At pAlg) ⋆ Eq (cO.At pOid) ⋆ Eq m) m_out → Q (rc, ()) m →
      dOid (rc, ()) m_out := fun rc cA cO m_out hmOut hQrc => by
    have r1 := cbs_At_to_region (p := pAlg) (by fperm hmOut)
    have r2 := cbs_At_to_region (p := pOid) (by fperm r1)
    exact hUnw rc m_out (by fperm r2) hQrc
  refine wpRoInd_join_group
    (P := fun () m_out => (region pAlg 16 ⋆ region pOid 16 ⋆ Eq m) m_out ∧ Q (0#8, ()) m)
    (fun _ () m_out ⟨hmOut, hQ0⟩ => hUnw 0#8 m_out hmOut hQ0)
    fun J hJ => ?_
  by_cases hd0 : cbs.data = 0#64
  · rw [ite_eq_left hd0] at hBody
    refine wpRoInd_call_has hDer (fun r m' => r.1 = 0#32 ∧ m' = m2) ?_ ?_
    · dsimp only [bsslDerGetTlv24Spec, vals, Arg.val, lift1, i32, i8]
      rw [ite_eq_right (by intro h; rcases h with h | h; exact hpAlgNe h; exact hpOidNe h)]
      refine ⟨cbs, region pOid 16 ⋆ Eq m, by fperm hm2, ?_⟩
      rw [ite_eq_left hd0]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      refine wpRoInd_jnz_ne0_0 ?_
      have rA := cbs_At_to_region (p := pAlg) (by fperm hm2)
      exact hJ () m2 ⟨by fperm rA, hBody⟩
  rw [ite_eq_right hd0] at hBody
  obtain ⟨bs, hbsLen, hbsM, hQ⟩ := hBody
  have hfb : WebPkiFrameBytesReadable ro m2 (Eq m) cbs.data bs :=
    fbr_of_br_eq hbsM (fun hd => hDisj2 (hDisj1 hd))
  have hTag6 : UInt8.ofBitVec ((6 : BitVec 32).setWidth 8) = 0x06 := rfl
  refine wpRoInd_call_der24_u32_jnz hDer hpAlgNe hpOidNe hd0 hbsLen (by fperm hm2) hfb ?_ ?_
  · intro hNone
    rw [hTag6] at hNone
    have hP : parseSigAlgSeq bs = none := by unfold parseSigAlgSeq; simp [hNone]
    rw [hP] at hQ
    have rA := cbs_At_to_region (p := pAlg) (by fperm hm2)
    exact hJ () m2 ⟨by fperm rA, hQ⟩
  · intro val rem m' hSome _ hSum _ _ hm' hdom _ hfbVal
    rw [hTag6] at hSome
    have hDisj' : m'.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom hDisj2'
    refine ⟨BitVec.ofNat 64 rem.length, load_cbs_len_ro (p := pAlg) (by fperm hm'), ?_⟩
    have hRemLt : rem.length < 2 ^ 64 := by have := cbs.len.isLt; omega
    have hValLt : val.length < 2 ^ 64 := by have := cbs.len.isLt; omega
    cases rem with
    | cons r0 rs =>
      have hNe0 : (BitVec.ofNat 64 (r0 :: rs).length != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have h0 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at h0; simp at h0
      have hP : parseSigAlgSeq bs = none := by unfold parseSigAlgSeq; simp [hSome]
      rw [hP] at hQ
      refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      have r1 := cbs_At_to_region (p := pAlg) (by fperm hm')
      have r2 := cbs_At_to_region (p := pOid) (by fperm r1)
      exact hJ () m' ⟨by fperm r2, hQ⟩
    | nil =>
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      have hValBr : BytesReadable ro m'
          (cbs.data + BitVec.ofNat 64 (bs.length - (val.length + [].length))) val :=
        webPkiFrameBytesReadable_to_bytesReadable (by fperm hm') hfbVal
      have hValLen : val.length = (BitVec.ofNat 64 val.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hValLt]
      obtain ⟨pEd, hEdAddr, _, hEdBr⟩ := webPkiRoHasBytes_readable hRo.oid_ed25519 hDisj'
      refine ⟨pEd, hEdAddr, ?_⟩
      have hAdd0 : ∀ x : BitVec 64, x + BitVec.signExtend 64 (0 : BitVec 32) = x := fun x => by
        rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
      change wpRoInd ro Γ Ψ _ _
        (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
          (Arg.var pOid, Arg.var (pEd + BitVec.signExtend 64 (0 : BitVec 32)),
            Arg.imm 3#64, ()) _) m'
      rw [hAdd0 pEd]
      refine wpRoInd_call_oid_eq_bytes hOid hpOidNe hValLen rfl (by fperm hm') hValBr hEdBr ?_
      by_cases hIsEd : val = oidEd25519
      · rw [ite_eq_left hIsEd]
        refine wpRoInd_jnz_ne0_1 ?_
        have hP : parseSigAlgSeq bs = some .ed25519 := by
          unfold parseSigAlgSeq; simp [hSome, hIsEd]
        rw [hP] at hQ
        exact hUnwCbs 1#8 _ _ m' hm' hQ
      · rw [ite_eq_right hIsEd]
        refine wpRoInd_jnz_ne0_0 ?_
        obtain ⟨pEc, hEcAddr, _, hEcBr⟩ :=
          webPkiRoHasBytes_readable hRo.oid_ecdsa_sha256 hDisj'
        refine ⟨pEc, hEcAddr, ?_⟩
        change wpRoInd ro Γ Ψ _ _
          (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
            (Arg.var pOid, Arg.var (pEc + BitVec.signExtend 64 (0 : BitVec 32)),
              Arg.imm 8#64, ()) _) m'
        rw [hAdd0 pEc]
        refine wpRoInd_call_oid_eq_bytes hOid hpOidNe hValLen rfl (by fperm hm') hValBr hEcBr ?_
        by_cases hIsEc : val = oidEcdsaWithSha256
        · rw [ite_eq_left hIsEc]
          refine wpRoInd_jnz_ne0_1 ?_
          have hP : parseSigAlgSeq bs = some .ecdsaP256 := by
            unfold parseSigAlgSeq; rw [hSome, hIsEc]; decide
          rw [hP] at hQ
          exact hUnwCbs 2#8 _ _ m' hm' hQ
        · rw [ite_eq_right hIsEc]
          refine wpRoInd_jnz_ne0_0 ?_
          have hP : parseSigAlgSeq bs = none := by
            unfold parseSigAlgSeq; simp [hSome, hIsEd, hIsEc]
          rw [hP] at hQ
          exact hUnwCbs 0#8 _ _ m' hm' hQ

#assert_std3 asym_parse_sig_alg_seq_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
