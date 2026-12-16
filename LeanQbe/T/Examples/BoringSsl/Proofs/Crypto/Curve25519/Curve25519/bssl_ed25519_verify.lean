/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.Basic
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
# FrameCalc WP Proof for `bssl_ed25519_verify`

Proves `bssl_ed25519_verify_wp` against `bsslEd25519VerifySpec ro`, bridging directly to RFC 8032
§5.1.7 `Spec.ed25519VerifySpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

local macro "step_addr" : tactic => `(tactic| (
  repeat (first
    | refine wp_sext0 ?_
    | refine wp_sext1 ?_
    | refine wp_sext2 ?_
    | refine wp_sext31 ?_
    | refine wp_sext32 ?_
    | refine wp_mul_0_8 ?_
    | refine wp_mul_0_16 ?_
    | refine wp_mul_1_16 ?_
    | refine wp_mul_2_16 ?_
    | refine wp_let_add_0 rfl ?_
    | refine wp_let_add_var ?_
    | refine wp_let_add_imm ?_)))

private theorem ed25519VerifySpec_of_valid {pubBs msgBs sigBs : List UInt8}
    {ptA ptR : ExtPoint} (hp : pubBs.length = 32) (hs : sigBs.length = 64)
    (hcan : leBytesToNat (sigBs.drop 32) < edL)
    (hA : edPointDecode pubBs = some ptA) (hR : edPointDecode (sigBs.take 32) = some ptR) :
    ed25519VerifySpec pubBs msgBs sigBs =
      (edScalarmultBaseSpec (sigBs.drop 32) ==
        edPointEncode (edPointAdd ptR (edScalarmult
          (leBytesToNat (edScalarReduceBytes (sha512 (sigBs.take 32 ++ pubBs ++ msgBs))))
          ptA))) := by
  have hcanB : ed25519ScalarIsCanonical (sigBs.drop 32) = true := by
    simp [ed25519ScalarIsCanonical, hs, hcan]
  unfold ed25519VerifySpec
  simp only [hp, hs, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hcanB, Bool.not_true, hA, hR]

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ed25519_verify` (`Spec.ed25519VerifySpec`). -/
public theorem bssl_ed25519_verify_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCanon : Γ.Has "bssl_ed25519_scalar_is_canonical" (bsslEd25519ScalarIsCanonicalSpec ro))
    (hDec : Γ.Has "ed25519_point_decode_bytes" ed25519PointDecodeBytesSpec)
    (hSha : Γ.Has "asym_sha512_3part" (asymSha5123PartSpec ro))
    (hRed : Γ.Has "ed25519_scalar_reduce_bytes" ed25519ScalarReduceBytesSpec)
    (hSmB : Γ.Has "ed25519_scalarmult_base_bytes" ed25519ScalarmultBaseBytesSpec)
    (hSm : Γ.Has "ed25519_scalarmult_bytes" ed25519ScalarmultBytesSpec)
    (hAdd : Γ.Has "ed25519_point_add_bytes" ed25519PointAddBytesSpec)
    (hEnc : Γ.Has "ed25519_encode_point_bytes" ed25519EncodePointBytesSpec)
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ a m Q X, bsslEd25519VerifySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ed25519_verify_body a m Q X := by
  rintro ⟨pubPtr, msgPtr, msgLen, sigPtr, ⟨⟩⟩ m Q X hspec
  refine Base.wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_ed25519_verify_body]
  dsimp only [bsslEd25519VerifySpec] at hspec
  by_cases hNull : pubPtr = 0#64 ∨ sigPtr = 0#64 ∨ (msgLen ≠ 0#64 ∧ msgPtr = 0#64)
  · rw [ite_eq_left hNull] at hspec
    by_cases hp0 : pubPtr = 0#64
    · subst hp0; exact wp_jnz_eq0_zero hspec
    · refine wp_jnz_eq0_ne hp0 ?_
      by_cases hs0 : sigPtr = 0#64
      · subst hs0; exact wp_jnz_eq0_zero hspec
      · refine wp_jnz_eq0_ne hs0 ?_
        have ⟨hml, hmp⟩ : msgLen ≠ 0#64 ∧ msgPtr = 0#64 := by
          rcases hNull with h | h | h
          · exact absurd h hp0
          · exact absurd h hs0
          · exact h
        subst hmp
        refine wp_join_group (fun () _ => False) (fun _ _ _ h => False.elim h) fun _ _ =>
          wp_jnz_ugt0_pos hml (wp_jnz_eq0_zero hspec)
  · rw [ite_eq_right hNull] at hspec
    obtain ⟨pubBs, msgBs, sigBs, hpubL, hsigL, hmsgL, hpubM, hsigM, hmsgM, hQ⟩ := hspec
    have hpNe : pubPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hsNe : sigPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hmOk : msgLen = 0#64 ∨ msgPtr ≠ 0#64 := by
      by_cases h0 : msgLen = 0#64
      · exact Or.inl h0
      · exact Or.inr fun h => hNull (Or.inr (Or.inr ⟨h0, h⟩))
    have hmsgLt : msgBs.length < 2 ^ 64 := hmsgL ▸ msgLen.isLt
    have hmsgBv : BitVec.ofNat 64 msgBs.length = msgLen := by rw [hmsgL]; simp
    have hmsgM' : msgBs.length > 0 → MemBytesReadable m msgPtr msgBs := fun hpos =>
      hmsgM (fun hz => by
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [hz, h0] at hmsgL; omega)
    let rBs := sigBs.take 32; let sBs := sigBs.drop 32
    have hrL : rBs.length = 32 := by simp [rBs, hsigL]
    have hsL : sBs.length = 32 := by simp [sBs, hsigL]
    have hrM : MemBytesReadable m sigPtr rBs := by
      simpa [rBs] using memBytesReadable_slice hsigM (off := 0) (len := 32) (by omega) (by omega)
    have hsM : MemBytesReadable m (sigPtr + 32#64) sBs := by
      have h := memBytesReadable_slice hsigM (off := 32) (len := 32) (by omega) (by omega)
      rwa [List.take_of_length_le (by simp [hsigL])] at h
    refine wp_jnz_eq0_ne hpNe (wp_jnz_eq0_ne hsNe ?_)
    refine wp_join_group (fun () m1 => m1 = m) (fun _ () m1 hm1 => ?_) fun _ hJ => by
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
      exact ⟨fun hgt => ⟨fun heq => by
          rcases hmOk with rfl | hne
          · exact absurd hgt (by decide)
          · exact absurd (beq_iff_eq.mp heq) hne,
        fun _ => hJ () m rfl⟩, fun _ => hJ () m rfl⟩
    subst m1; step_addr
    refine wp_call_has hCanon (fun r m1 =>
        r.1 = (if ed25519ScalarIsCanonical sBs then 1#32 else 0#32) ∧ m1 = m)
      ⟨sBs, hsL, Or.inl hsM, rfl, rfl⟩ fun ⟨rcC, ⟨⟩⟩ m2 ⟨hrcC, hm2⟩ => ?_
    subst hrcC; subst m2
    by_cases hCan : leBytesToNat sBs < edL
    · have hCan' : leBytesToNat (sigBs.drop 32) < edL := hCan
      have hCanB : ed25519ScalarIsCanonical (sigBs.drop 32) = true := by
        rw [ed25519ScalarIsCanonical, show (sigBs.drop 32).length = 32 from hsL,
          beq_self_eq_true, Bool.true_and, decide_eq_true hCan']
      have hCanB' : ed25519ScalarIsCanonical sBs = true := hCanB
      rw [hCanB', ite_eq_left rfl]; refine wp_jnz_eq0_1 ?_
      have hm0 : Eq m m := rfl
      refine wp_sa_z1 128 15 hm0 fun pA _ h1 dA hdA => wp_sa_z1 128 15 h1 fun pR _ h2 dR hdR =>
        wp_sa_z1 128 15 h2 fun pKA _ h3 dKA hdKA => wp_sa_z1 128 15 h3 fun pRhs _ h4 dRhs hdRhs =>
        wp_sa_z1 64 7 h4 fun pH _ h5 dH hdH => wp_sa_z1 32 3 h5 fun pK _ h6 dK hdK =>
        wp_sa_z1 32 3 h6 fun pLhs _ h7 dLhs hdLhs => wp_sa_z1 32 3 h7 fun pRE _ h8 dRE hdRE => ?_
      refine wp_sa_region h8 ⟨by decide, ⟨16, rfl⟩, by decide⟩ fun pDum _ hmD dDum hdDum => ?_
      refine wp_zero_u8_0 hmD (by decide) (by decide) fun _ hmS => ?_
      have hRet : ∀ (rc : BitVec 32) (mOut : Mem 64),
          (Eq m ⋆ region pA 128 ⋆ region pR 128 ⋆ region pKA 128 ⋆ region pRhs 128 ⋆
            region pH 64 ⋆ region pK 32 ⋆ region pLhs 32 ⋆ region pRE 32 ⋆
            region pDum 1) mOut → Q (rc, ()) m → dDum (rc, ()) mOut := fun rc mOut hreg hq =>
        hdDum (rc, ()) mOut _ hreg fun _ h1 => hdRE (rc, ()) _ _ h1 fun _ h2 =>
        hdLhs (rc, ()) _ _ h2 fun _ h3 => hdK (rc, ()) _ _ h3 fun _ h4 =>
        hdH (rc, ()) _ _ h4 fun _ h5 => hdRhs (rc, ()) _ _ h5 fun _ h6 =>
        hdKA (rc, ()) _ _ h6 fun _ h7 => hdR (rc, ()) _ _ h7 fun _ h8 =>
        hdA (rc, ()) _ _ h8 fun _ h9 => by rw [← h9]; exact hq
      step_addr
      refine wp_call_ed_decode pubPtr pA hDec rfl rfl hpubL hpubM (by fperm hmS)
        (fun ptA _ hDecA hm1 => ?_) (fun m1 hDecA hm1 => by
          have hF : ed25519VerifySpec pubBs msgBs sigBs = false := by
            unfold ed25519VerifySpec
            simp only [hpubL, hsigL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, hCanB, Bool.not_true, hDecA]
          rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
          dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
            CmpOp.evalBits, i64]
          exact ⟨fun _ => hRet 0#32 m1 (by fperm hm1) hQ, fun hf => absurd hf (by decide)⟩)
      refine wp_jnz_ne1_ok ?_; step_addr
      refine wp_call_ed_decode sigPtr pR hDec rfl rfl hrL hrM (by fperm hm1)
        (fun ptR _ hDecR hm2 => ?_) (fun m2 hDecR hm2 => by
          have hF : ed25519VerifySpec pubBs msgBs sigBs = false := by
            unfold ed25519VerifySpec
            simp only [hpubL, hsigL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, hCanB, Bool.not_true, hDecA,
              show edPointDecode (sigBs.take 32) = none from hDecR]
          rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
          have rA := bytes_to_region_sep (extPointBytes_length ptA) (by fperm hm2)
          dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
            CmpOp.evalBits, i64]
          exact ⟨fun _ => hRet 0#32 m2 (by fperm rA) hQ, fun hf => absurd hf (by decide)⟩)
      have hptAb := edPointDecode_bounds hDecA; have hptRb := edPointDecode_bounds hDecR
      refine wp_jnz_ne1_ok ?_
      refine wp_sa_z8 48 5 hm2 fun pHv mHv0 hmHv0 dHv hdHv => ?_
      refine wp_fill_ivec3 pHv sigPtr 32#64 pubPtr 32#64 msgPtr msgLen
        rfl rfl rfl rfl rfl rfl hmHv0 fun mHvF hmHvF => ?_
      step_addr
      have hHvM : ∃ Rv, (Ivec3Mem pHv sigPtr 32#64 pubPtr 32#64 msgPtr msgLen ⋆ Rv) mHvF :=
        ⟨_, by fperm hmHvF⟩
      have hmLift : (Eq m ⋆ (Ivec3Mem pHv sigPtr 32#64 pubPtr 32#64 msgPtr msgLen ⋆
          bytes pR (extPointBytes ptR) ⋆ bytes pA (extPointBytes ptA) ⋆
          region pKA 128 ⋆ region pRhs 128 ⋆ region pH 64 ⋆ region pK 32 ⋆
          region pLhs 32 ⋆ region pRE 32 ⋆ region pDum 1)) mHvF := by fperm hmHvF
      refine wp_call_has hSha (fun r m3 => r.1 = 1#32 ∧
          (bytes pH (sha512 (rBs ++ pubBs ++ msgBs)) ⋆
            Ivec3Mem pHv sigPtr 32#64 pubPtr 32#64 msgPtr msgLen ⋆
            bytes pR (extPointBytes ptR) ⋆ bytes pA (extPointBytes ptA) ⋆
            region pKA 128 ⋆ region pRhs 128 ⋆ region pK 32 ⋆
            region pLhs 32 ⋆ region pRE 32 ⋆ region pDum 1 ⋆ Eq m) m3)
        (by dsimp only [asymSha5123PartSpec, vals, Arg.val]
            exact ⟨sigPtr, pubPtr, msgPtr, rBs, pubBs, msgBs, _, by omega, by omega, hmsgLt,
              by fperm hmHvF, by rw [hrL, hpubL, hmsgBv]; exact hHvM,
              fun _ => memBytesReadable_lift hmLift hrM,
              fun _ => memBytesReadable_lift hmLift hpubM,
              fun h => memBytesReadable_lift hmLift (hmsgM' h),
              fun _ h => ⟨rfl, by unfold bytes at h ⊢; fperm h⟩⟩)
        fun ⟨rs, ⟨⟩⟩ m3 ⟨hrs, hm3⟩ => ?_
      subst hrs; refine wp_jnz_eq0_1 ?_
      have hhL : (sha512 (rBs ++ pubBs ++ msgBs)).length = 64 := sha512_length _
      step_addr
      refine wp_call_bytes6_1in pH pK hRed rfl rfl hhL (by decide) (by decide) trivial
        (by fperm hm3) fun _ hm4 => ?_
      refine wp_jnz_ne1_ok ?_; step_addr
      obtain ⟨m_rs, hspS, hrejS⟩ := sep_eq_memBytesReadable_split (by fperm hm4) hsM
      refine wp_call_bytes6_1in (sigPtr + 32#64) pLhs hSmB rfl rfl hsL (by decide) (by decide)
        trivial (by fperm hspS) fun m5 hm5 => ?_
      have hm5' := hrejS _ m5 (by fperm hm5); refine wp_jnz_ne1_ok ?_
      let kBs := edScalarReduceBytes (sha512 (rBs ++ pubBs ++ msgBs))
      have hkL : kBs.length = 32 := edScalarReduceBytes_length _
      step_addr
      refine wp_call_bytes6_2in pK pA pKA hSm rfl rfl rfl hkL (extPointBytes_length ptA)
        (by decide) (by decide) (by decide) (fun _ => ⟨ptA, hptAb, rfl⟩) (by fperm hm5')
        fun _ hm6 => ?_
      rw [extPointBytes_decode_eq hptAb] at hm6; dsimp only at hm6; refine wp_jnz_ne1_ok ?_
      let ptKA := edScalarmult (leBytesToNat kBs) ptA
      have hptKAb := edScalarmult_bounds (leBytesToNat kBs) ptA
      step_addr
      refine wp_call_bytes6_2in pR pKA pRhs hAdd rfl rfl rfl (extPointBytes_length ptR)
        (extPointBytes_length ptKA) (by decide) (by decide) (by decide)
        ⟨fun _ => ⟨ptR, hptRb, rfl⟩, fun _ => ⟨ptKA, hptKAb, rfl⟩⟩ (by fperm hm6) fun _ hm7 => ?_
      rw [extPointBytes_decode_eq hptRb, extPointBytes_decode_eq hptKAb] at hm7
      dsimp only at hm7; refine wp_jnz_ne1_ok ?_
      let ptRhs := edPointAdd ptR ptKA; have hptRhsb := edPointAdd_bounds ptR ptKA
      step_addr
      refine wp_call_bytes6_1in pRhs pRE hEnc rfl rfl (extPointBytes_length ptRhs) (by decide)
        (by decide) (fun _ => ⟨ptRhs, hptRhsb, rfl⟩) (by fperm hm7) fun m8 hm8 => ?_
      rw [extPointBytes_length ptRhs] at hm8; dsimp only at hm8
      rw [extPointBytes_decode_eq hptRhsb] at hm8; refine wp_jnz_ne1_ok ?_
      let lhsBs := edScalarmultBaseSpec sBs; let rhsBs := edPointEncode ptRhs
      have hm8' : (bytes pRE rhsBs ⋆ bytes pRhs (extPointBytes ptRhs) ⋆
          bytes pR (extPointBytes ptR) ⋆ bytes pKA (extPointBytes ptKA) ⋆
          bytes pK kBs ⋆ bytes pA (extPointBytes ptA) ⋆ bytes pLhs lhsBs ⋆
          bytes pH (sha512 (rBs ++ pubBs ++ msgBs)) ⋆
          Ivec3Mem pHv sigPtr 32#64 pubPtr 32#64 msgPtr msgLen ⋆
          region pDum 1 ⋆ Eq m) m8 := by dsimp only [rhsBs, ptRhs] at hm8 ⊢; fperm hm8
      step_addr
      refine wp_call_ct_memeq pLhs pRE (xs := lhsBs) (ys := rhsBs) hEq rfl rfl
        (edScalarmultBaseSpec_length sBs) (edPointEncode_length ptRhs) (by decide)
        (memBytesReadable_of_sep (by unfold bytes at hm8'; fperm hm8'))
        (memBytesReadable_of_sep (by unfold bytes at hm8'; fperm hm8')) ?_
      have hDone : ∀ rc, Q (rc, ()) m → dHv (rc, ()) m8 := fun rc hq => by
        have r1 := ivec3Mem_to_region (by fperm hm8')
        refine hdHv (rc, ()) m8 _ (by fperm r1) fun m9 hm9 => hRet rc m9 ?_ hq
        have r2 := bytes_to_region_sep (extPointBytes_length ptA) (by fperm hm9)
        have r3 := bytes_to_region_sep (extPointBytes_length ptR) (by fperm r2)
        have r4 := bytes_to_region_sep (extPointBytes_length ptKA) (by fperm r3)
        have r5 := bytes_to_region_sep (extPointBytes_length ptRhs) (by fperm r4)
        have r6 := bytes_to_region_sep hhL (by fperm r5)
        have r7 := bytes_to_region_sep hkL (by fperm r6)
        have r8 := bytes_to_region_sep (bs := lhsBs) (edScalarmultBaseSpec_length sBs) (by fperm r7)
        have r9 := bytes_to_region_sep (bs := rhsBs) (edPointEncode_length ptRhs) (by fperm r8)
        fperm r9
      rw [ed25519VerifySpec_of_valid hpubL hsigL hCan' hDecA hDecR] at hQ
      dsimp only [lhsBs, rhsBs, ptRhs, ptKA, kBs, rBs, sBs] at hDone ⊢
      by_cases hEqB : edScalarmultBaseSpec (sigBs.drop 32) =
          edPointEncode (edPointAdd ptR (edScalarmult
            (leBytesToNat (edScalarReduceBytes (sha512 (sigBs.take 32 ++ pubBs ++ msgBs)))) ptA))
      · rw [ite_eq_left hEqB]; rw [beq_iff_eq.mpr hEqB] at hQ; simp only [↓reduceIte] at hQ
        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
        intro ⟨J, ⟨⟩⟩ hJ
        exact ⟨fun _ => hJ.1 (1#32, ()) m8 (hDone 1#32 hQ), fun hf => absurd hf (by decide)⟩
      · rw [ite_eq_right hEqB]; rw [beq_eq_false_iff_ne.mpr hEqB] at hQ
        simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
        intro ⟨J, ⟨⟩⟩ hJ
        exact ⟨fun hf => absurd hf (by decide), fun _ => hJ.1 (0#32, ()) m8 (hDone 0#32 hQ)⟩
    · have hCanF : ed25519ScalarIsCanonical (sigBs.drop 32) = false := by
        rw [ed25519ScalarIsCanonical, show (sigBs.drop 32).length = 32 from hsL,
          beq_self_eq_true, Bool.true_and, decide_eq_false hCan]
      have hCanF' : ed25519ScalarIsCanonical sBs = false := hCanF
      rw [hCanF', ite_eq_right Bool.false_ne_true]
      have hF : ed25519VerifySpec pubBs msgBs sigBs = false := by
        unfold ed25519VerifySpec
        simp only [hpubL, hsigL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, hCanF, Bool.not_false]
      rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      sym => fsteps_nogrp

#assert_std3 bssl_ed25519_verify_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519
