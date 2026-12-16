/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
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
# FrameCalc WP Proof for `asym_is_ed25519_alg_seq`

Proves `asym_is_ed25519_alg_seq_wp` against `asymIsEd25519AlgSeqSpec ro` (`BytesReadable`,
`x509NullReserved`, ZERO `region 0#64 1`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `asym_is_ed25519_alg_seq`. -/
public theorem asym_is_ed25519_alg_seq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro)) :
    ∀ a m Q X, asymIsEd25519AlgSeqSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_is_ed25519_alg_seq_body a m Q X := by
  rintro ⟨algData, algLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_is_ed25519_alg_seq_body
  dsimp only [asymIsEd25519AlgSeqSpec] at hspec
  have hm0 : Eq m m := rfl
  refine wpRoInd_sa_cbs_init hm0 fun pAlg m1 hmAlg hDisj1 hRo1 hNull1 dAlg hdAlg => ?_
  refine wpRoInd_sa_cbs_init hmAlg fun pOid m2 hmOid hDisj2 hRo2 hNull2 dOid hdOid => ?_
  have hm2 : (Eq (({ data := algData, len := algLen } : CBS).At pAlg) ⋆
      Eq (({ data := 0#64, len := 0#64 } : CBS).At pOid) ⋆ Eq m) m2 := by fperm hmOid
  have hUnw : ∀ (rc : BitVec 32) (cA cO : CBS) (m_out : Mem 64),
      (Eq (cA.At pAlg) ⋆ Eq (cO.At pOid) ⋆ Eq m) m_out → Q (rc, ()) m → dOid (rc, ()) m_out :=
    fun rc cA cO m_out hmOut hQrc => by
      have r1 := cbs_At_to_region (p := pAlg) (by fperm hmOut)
      have r2 := cbs_At_to_region (p := pOid) (by fperm r1)
      exact hdOid (rc, ()) m_out (Eq m ⋆ region pAlg 16) (by fperm r2) fun _ h1 =>
        hdAlg (rc, ()) _ (Eq m) h1 fun _ heq => heq ▸ hQrc
  have hTag6 : UInt8.ofBitVec ((6 : BitVec 32).setWidth 8) = 0x06 := rfl
  by_cases hd0 : algData = 0#64
  · rw [ite_eq_left hd0] at hspec
    refine wpRoInd_call_has hDer (fun r m' => r.1 = 0#32 ∧ m' = m2) ?_ ?_
    · dsimp only [bsslDerGetTlvSpec, vals, Arg.val, lift1, i32, i8]
      by_cases hnp : pAlg = 0#64 ∨ pOid = 0#64
      · rw [ite_eq_left hnp]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hnp]
        refine ⟨⟨algData, algLen⟩, Eq (({ data := 0#64, len := 0#64 } : CBS).At pOid) ⋆ Eq m,
          by fperm hm2, ?_⟩
        rw [ite_eq_left hd0]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      exact wpRoInd_jnz_ne0_0 (hUnw 0#32 _ _ m2 hm2 hspec)
  · rw [ite_eq_right hd0] at hspec
    obtain ⟨hNull, algBs, hbsLen, hbsMem, hQ⟩ := hspec
    obtain ⟨hNull1', hpAlgNe⟩ := hNull1 hNull
    obtain ⟨_, hpOidNe⟩ := hNull2 hNull1'
    have hBsM2 : BytesReadable ro m2 algData algBs := by
      have hA_ro : ∀ ma, (Eq (({ data := algData, len := algLen } : CBS).At pAlg) ⋆
          Eq (({ data := 0#64, len := 0#64 } : CBS).At pOid)) ma → ma.inter ro.mem = ∅ := by
        intro ma hma
        obtain ⟨mA, mO, hu, _, hA, hO⟩ := sep_iff.mp hma
        rw [← hu]
        exact mem_union_inter_empty
          (hRo1 mA ⟨_, by simp [CBS.toBytes, Int.toBytes_length], hA.symm⟩)
          (hRo2 mO ⟨_, by simp [CBS.toBytes, Int.toBytes_length], hO.symm⟩)
      exact bytesReadable_lift_sep (by fperm hm2) hA_ro hbsMem
    let PostDer : Post [i32] := fun r m' =>
      match derGetTlv algBs 0x06 with
      | none => r.1 = 0#32 ∧ m' = m2
      | some (val, rem) =>
        let hdr := algBs.length - (val.length + rem.length)
        r.1 = 1#32 ∧
        (Eq (({ data := algData + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length
                len := BitVec.ofNat 64 rem.length } : CBS).At pAlg) ⋆
         Eq (({ data := algData + BitVec.ofNat 64 hdr
                len := BitVec.ofNat 64 val.length } : CBS).At pOid) ⋆ Eq m) m' ∧
        (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅)
    refine wpRoInd_call_has hDer PostDer ?_ ?_
    · dsimp only [bsslDerGetTlvSpec, vals, Arg.val, lift1, i32, i8]
      rw [ite_eq_right (by intro h; rcases h with h | h; exact hpAlgNe h; exact hpOidNe h), hTag6]
      refine ⟨⟨algData, algLen⟩, Eq (({ data := 0#64, len := 0#64 } : CBS).At pOid) ⋆ Eq m,
        by fperm hm2, ?_⟩
      rw [ite_eq_right hd0]
      refine ⟨algBs, hbsLen, hBsM2, ?_⟩
      cases hD : derGetTlv algBs 0x06 with
      | none => dsimp only [PostDer]; rw [hD]; exact ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨val, rem⟩
        refine ⟨Eq m, by have rO := cbs_At_to_region (p := pOid) (by fperm hm2); fperm rO,
          fun m' hm' => ?_⟩
        dsimp only [PostDer]; rw [hD]; refine ⟨rfl, hm', fun hdm => ?_⟩
        obtain ⟨mAO, mR, hu1, _, hAO, hR⟩ := sep_iff.mp hm'
        obtain ⟨mA, mO, hu2, _, hA, hO⟩ := sep_iff.mp hAO
        rw [← hu1, ← hu2]; subst hR
        refine mem_union_inter_empty (mem_union_inter_empty
          (hRo1 mA ⟨_, by simp [CBS.toBytes, Int.toBytes_length], hA.symm⟩)
          (hRo2 mO ⟨_, by simp [CBS.toBytes, Int.toBytes_length], hO.symm⟩)) hdm
    · rintro ⟨rc, ⟨⟩⟩ m' hPost
      dsimp only [PostDer] at hPost
      cases hD : derGetTlv algBs 0x06 with
      | none =>
        rw [hD] at hPost; obtain ⟨rfl, hEqM⟩ := hPost; subst m'
        have hF : isEd25519AlgSeq algBs = false := by unfold isEd25519AlgSeq; simp [hD]
        rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        exact wpRoInd_jnz_ne0_0 (hUnw 0#32 _ _ m2 hm2 hQ)
      | some p =>
        rcases p with ⟨val, rem⟩; rw [hD] at hPost; obtain ⟨rfl, hm', hDisj'⟩ := hPost
        obtain ⟨_, hSum, hValEq, _⟩ := derGetTlv_some_slice hD
        let hdr := algBs.length - (val.length + rem.length)
        have hRemLt : rem.length < 2 ^ 64 := by have := algLen.isLt; omega
        have hValLt : val.length < 2 ^ 64 := by have := algLen.isLt; omega
        refine wpRoInd_jnz_ne0_1 ?_
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i8, i32, i64]
        refine ⟨BitVec.ofNat 64 rem.length, load_cbs_len_ro (p := pAlg) (by fperm hm'), ?_⟩
        cases rem with
        | cons r0 rs =>
          have hNe0 : (BitVec.ofNat 64 (r0 :: rs).length != 0#64) = true := by
            rw [bne_iff_ne]; intro heq
            have h0' := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at h0'; simp at h0'
          have hF : isEd25519AlgSeq algBs = false := by unfold isEd25519AlgSeq; simp [hD]
          rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
          exact ⟨fun _ => hUnw 0#32 _ _ m' hm' hQ,
            fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        | nil =>
          refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          refine ⟨BitVec.ofNat 64 val.length, load_cbs_len_ro (p := pOid) (by fperm hm'), ?_⟩
          by_cases hv3 : val.length ≠ 3
          · have hNe3 : (BitVec.ofNat 64 val.length != 3#64) = true := by
              rw [bne_iff_ne]; intro heq
              have h3 := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hValLt] at h3; exact hv3 h3
            have hF : isEd25519AlgSeq algBs = false := by
              unfold isEd25519AlgSeq; simp only [hD, beq_eq_false_iff_ne]
              intro heq; exact hv3 (by rw [heq]; rfl)
            rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
            exact ⟨fun _ => hUnw 0#32 _ _ m' hm' hQ,
              fun hf => absurd (hNe3.symm.trans hf) (by decide)⟩
          · have hvEq3 : val.length = 3 := Classical.not_not.mp hv3
            rcases val with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> try (simp at hvEq3; done)
            refine ⟨fun ht => absurd ht (by simp), fun _ => ?_⟩
            have hLdOidData : loadVal (roLoadMem ro.mem m') i64 pOid =
                some (algData + BitVec.ofNat 64 hdr) := load_cbs_data_ro (p := pOid) (by fperm hm')
            have hBsM' : BytesReadable ro m' algData algBs := by
              rcases hbsMem with ⟨Rb, hRb⟩ | ⟨hdm, hro⟩
              · exact Or.inl ⟨Rb ⋆ _, by have h := sep_subst_eq_l (by fperm hm') hRb; fperm h⟩
              · exact Or.inr ⟨hDisj' hdm, hro⟩
            have hValSlice : BytesReadable ro m' (algData + BitVec.ofNat 64 hdr) [v0, v1, v2] := by
              have hs := bytesReadable_slice hBsM' (off := hdr) (len := 3)
                (by simp only [List.length_cons, List.length_nil] at hSum; omega)
                (hbsLen ▸ Nat.le_of_lt algLen.isLt)
              exact hValEq.symm ▸ hs
            have hLdV : ∀ (i : Nat) (hi : i < 3),
                loadVal (roLoadMem ro.mem m') i8 (algData + BitVec.ofNat 64 hdr + BitVec.ofNat 64 i)
                  = some (([v0, v1, v2] : List UInt8)[i]'hi).toBitVec :=
              fun i hi => load_byte_of_bytesReadable hValSlice hi (by simp)
            refine ⟨algData + BitVec.ofNat 64 hdr, hLdOidData, ?_⟩
            rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
            have h0b := hLdV 0 (by decide)
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0b
            refine ⟨v0.toBitVec, h0b, ?_⟩
            by_cases hc0 : v0 ≠ 0x2b
            · have hNe : (BitVec.setWidth 32 v0.toBitVec != 43#32) = true := by
                rw [bne_iff_ne]; intro heq; exact hc0 ((bv8_zext32_eq_iff v0 0x2b).mp heq)
              have hF : isEd25519AlgSeq algBs = false := by
                unfold isEd25519AlgSeq; simp [hD, hc0]
              rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
              exact ⟨fun _ => hUnw 0#32 _ _ m' hm' hQ,
                fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
            · have hv0 : v0 = 0x2b := Classical.not_not.mp hc0; subst hv0
              refine ⟨fun ht => absurd ht (by simp), fun _ => ?_⟩
              refine ⟨algData + BitVec.ofNat 64 hdr, hLdOidData, ?_⟩
              rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
              refine ⟨v1.toBitVec, hLdV 1 (by decide), ?_⟩
              by_cases hc1 : v1 ≠ 0x65
              · have hNe : (BitVec.setWidth 32 v1.toBitVec != 101#32) = true := by
                  rw [bne_iff_ne]; intro heq; exact hc1 ((bv8_zext32_eq_iff v1 0x65).mp heq)
                have hF : isEd25519AlgSeq algBs = false := by
                  unfold isEd25519AlgSeq; simp [hD, hc1]
                rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                exact ⟨fun _ => hUnw 0#32 _ _ m' hm' hQ,
                  fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
              · have hv1 : v1 = 0x65 := Classical.not_not.mp hc1; subst hv1
                refine ⟨fun ht => absurd ht (by simp), fun _ => ?_⟩
                refine ⟨algData + BitVec.ofNat 64 hdr, hLdOidData, ?_⟩
                rw [Base.bv64_signExtend_two]
                refine ⟨v2.toBitVec, hLdV 2 (by decide), ?_⟩
                by_cases hc2 : v2 ≠ 0x70
                · have hNe : (BitVec.setWidth 32 v2.toBitVec != 112#32) = true := by
                    rw [bne_iff_ne]; intro heq; exact hc2 ((bv8_zext32_eq_iff v2 0x70).mp heq)
                  have hF : isEd25519AlgSeq algBs = false := by
                    unfold isEd25519AlgSeq; simp [hD, hc2]
                  rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                  exact ⟨fun _ => hUnw 0#32 _ _ m' hm' hQ,
                    fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
                · have hv2 : v2 = 0x70 := Classical.not_not.mp hc2; subst hv2
                  refine ⟨fun ht => absurd ht (by simp), fun _ => ?_⟩
                  have hOk : isEd25519AlgSeq algBs = true := by unfold isEd25519AlgSeq; simp [hD]
                  rw [hOk] at hQ; simp only [↓reduceIte] at hQ
                  exact hUnw 1#32 _ _ m' hm' hQ

#assert_std3 asym_is_ed25519_alg_seq_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
