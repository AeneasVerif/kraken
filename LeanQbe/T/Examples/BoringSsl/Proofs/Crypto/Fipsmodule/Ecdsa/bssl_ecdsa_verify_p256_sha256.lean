/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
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
# FrameCalc WP Proof for `bssl_ecdsa_verify_p256_sha256`

Proves `bssl_ecdsa_verify_p256_sha256_wp` against `bsslEcdsaVerifyP256Sha256Spec ro`, refining
`Spec.ecdsaP256VerifySha256` via `bssl_ecdsa_sig_der_decode`, `ecdsa_sha256_one_shot`, and
`bssl_ecdsa_verify_p256_fixed`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem stackalloc_nonnull_of_reserved {ro : RoState} {m mA : Mem 64} {p : BitVec 64}
    {n : Nat} (hn : 0 < n) (hres : ecdsaNullReserved ro m)
    (hmA : (region p n ⋆ Eq m) mA) (hdisjA : mA.inter ro.mem = ∅) : p ≠ 0#64 := by
  intro hp0; subst hp0
  obtain ⟨bs, hlen, hAt⟩ := sep_region_to_bytes hmA
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hAt
  subst hmr
  have h0in_ml : (0#64 : BitVec 64) ∈ ml := by
    rw [← hml]; exact (mem_At_iff bs 0#64 0#64).mpr ⟨0, by omega, by simp⟩
  rcases hres with h0m | h0ro
  · have hnone : (ml.inter m)[0#64]? = none := by rw [hd]; simp
    simp [Std.ExtHashMap.getElem?_inter, h0m] at hnone
    exact hnone h0in_ml
  · have h0in_mA : (0#64 : BitVec 64) ∈ mA := by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h0in_ml
    have hnone : (mA.inter ro.mem)[0#64]? = none := by rw [hdisjA]; simp
    simp [Std.ExtHashMap.getElem?_inter, h0ro] at hnone
    exact hnone h0in_mA

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_verify_p256_sha256`. -/
public theorem bssl_ecdsa_verify_p256_sha256_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "bssl_ecdsa_sig_der_decode" (bsslEcdsaSigDerDecodeSpec ro))
    (hSha : Γ.Has "ecdsa_sha256_one_shot" ecdsaSha256OneShotSpec)
    (hVer : Γ.Has "bssl_ecdsa_verify_p256_fixed" (bsslEcdsaVerifyP256FixedSpec ro)) :
    ∀ a m Q X, bsslEcdsaVerifyP256Sha256Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_verify_p256_sha256_body a m Q X := by
  rintro ⟨pubPtr, msgPtr, msgLen, derPtr, derLen, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaVerifyP256Sha256Spec at hspec
  dsimp only at hspec
  unfold Func.wpRoInd bssl_ecdsa_verify_p256_sha256_body
  by_cases hNull : pubPtr = 0#64 ∨ derPtr = 0#64 ∨ (msgLen ≠ 0#64 ∧ msgPtr = 0#64)
  · rw [ite_eq_left hNull] at hspec
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i64]
    by_cases hp0 : pubPtr = 0#64
    · subst hp0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
      by_cases hd0 : derPtr = 0#64
      · subst hd0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hd0, fun _ => ?_⟩
        have ⟨hml, hmp⟩ : msgLen ≠ 0#64 ∧ msgPtr = 0#64 := by
          rcases hNull with h | h | h
          · exact absurd h hp0
          · exact absurd h hd0
          · exact h
        subst hmp
        have hpos : (0#64 : BitVec 64).ult msgLen = true := by
          simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
          exact Nat.pos_of_ne_zero fun hz => hml (BitVec.eq_of_toNat_eq hz)
        intro ⟨J, ⟨⟩⟩ hJ
        refine ⟨fun _ => ?_, fun hf => absurd (hpos.symm.trans hf) (by decide)⟩
        exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right hNull] at hspec
    obtain ⟨hRo, hdisj, hres, pubBs, msgBs, derBs, hpubL, hmsgL, hderL, hbits,
      hpubR, hmsgR, hderR, hQ⟩ := hspec
    have hpNe : pubPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hdNe : derPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hmOk : msgLen = 0#64 ∨ msgPtr ≠ 0#64 := by
      by_cases h0 : msgLen = 0#64
      · exact Or.inl h0
      · exact Or.inr fun h => hNull (Or.inr (Or.inr ⟨h0, h⟩))
    have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i32, i64]
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hpNe, fun _ => ?_⟩
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hdNe, fun _ => ?_⟩
    intro ⟨J, ⟨⟩⟩ hJ
    have hAfter : J () m := by
      apply hJ.1
      refine wpRoInd_sa_z1 64 7 (H := Eq m) rfl hdisj fun pRs mA hmA hdisjA doneRs hdoneRs => ?_
      have hpRsNe : pRs ≠ 0#64 :=
        stackalloc_nonnull_of_reserved (by decide) hres hmA hdisjA
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hse0, BitVec.add_zero]
      have hfrDer : EcdsaFrameReadable ro mA (Eq m) derPtr derBs := by
        rcases hderR with ⟨Rd, hRd⟩ | ⟨_, R_ro, hro⟩
        · exact Or.inl fun mr hmr => by subst hmr; exact ⟨Rd, hRd⟩
        · exact Or.inr ⟨hdisjA, R_ro, hro⟩
      have hDecPre : bsslEcdsaSigDerDecodeSpec ro (derPtr, derLen, pRs, ()) mA
          (fun r m1 => match ecdsaDerDecodeSig derBs with
            | none => r.1 = 0#32 ∧ m1 = mA
            | some rs64 => r.1 = 1#32 ∧ (Eq (rs64.At pRs) ⋆ Eq m) m1)
          (fun g cs xs m_out => (X g cs xs ⋆ region pRs 64) m_out) := by
        unfold bsslEcdsaSigDerDecodeSpec; dsimp only
        rw [ite_eq_right (by intro h; rcases h with h | h; exact hdNe h; exact hpRsNe h)]
        refine ⟨derBs, Eq m, hderL, hmA, hfrDer, ?_⟩
        cases ecdsaDerDecodeSig derBs with
        | none => exact ⟨rfl, rfl⟩
        | some rs64 => exact fun m1 hm1 => ⟨rfl, hm1⟩
      refine ⟨_, _, hDec _ _ _ _ hDecPre, fun ⟨rc, ⟨⟩⟩ m1 hm1 => ?_, fun _ _ _ _ hx => hx⟩
      cases hdec : ecdsaDerDecodeSig derBs with
      | none =>
        rw [hdec] at hm1
        rcases hm1 with ⟨rfl, hm1eq⟩
        rw [hm1eq]
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        have hfalse : ecdsaP256VerifySha256 pubBs msgBs derBs = false := by
          simp [ecdsaP256VerifySha256, ecdsaP256VerifyDerWithHash, hdec]
        rw [hfalse] at hQ
        exact hdoneRs (0#32, ()) mA (Eq m) (by fperm hmA) fun m' hm' => by subst hm'; exact hQ
      | some rs64 =>
        rw [hdec] at hm1
        rcases hm1 with ⟨rfl, hm1⟩
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        have hdisj1 : m1.inter ro.mem = ∅ := by
          obtain ⟨bs0, hlen0, hAt0⟩ := sep_region_to_bytes hmA
          obtain ⟨ml0, mr0, hu0, _, hml0, hmr0⟩ := sep_iff.mp hAt0
          subst hmr0
          have h64 : rs64.length = 64 := by
            have hlen_dec := ecdsaDerEncodeSig_decode hdec
            unfold ecdsaDerEncodeSig at hlen_dec
            split at hlen_dec <;> simp_all
          obtain ⟨ml1, mr1, hu1, _, hml1, hmr1⟩ := sep_iff.mp hm1
          subst hml1; subst hmr1
          apply Std.ExtHashMap.ext_getElem?; intro k
          have hnoneA : (mA.inter ro.mem)[k]? = none := by rw [hdisjA]; simp
          by_cases hkr : k ∈ ro.mem
          · simp [Std.ExtHashMap.getElem?_inter, hkr] at hnoneA ⊢
            intro hk1
            rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk1
            apply hnoneA; rw [← hu0, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
            rcases hk1 with hkl | hkm
            · left; rw [← hml0]
              obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hkl
              exact (mem_At_iff _ _ _).mpr ⟨j, by omega, rfl⟩
            · exact Or.inr hkm
          · simp [hkr]
        have hres1 : ecdsaNullReserved ro m1 := by
          rcases hres with h0m | h0ro
          · obtain ⟨ml1, mr1, hu1, _, _, hmr1⟩ := sep_iff.mp hm1
            left; rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
            exact Or.inr (hmr1 ▸ h0m)
          · exact Or.inr h0ro
        -- Unfolded `.stackalloc 32 1` + 4 zero-init stores for `digest[32]`
        refine ⟨⟨by decide, ⟨16, rfl⟩, by decide⟩,
          fun pDig bsD _ hbsDL hroD m2_0 hm2_0 doneDig hdoneDig => ?_⟩
        have hm2_0r : (region pDig 32 ⋆ Eq m1) m2_0 :=
          bytes_to_region_sep hbsDL (by fperm hm2_0)
        have hd2_0 : m2_0.inter ro.mem = ∅ := by
          obtain ⟨ml, mr, hu, _, hml, hmr⟩ := sep_iff.mp hm2_0
          apply Std.ExtHashMap.ext_getElem?; intro k
          have h1 : (m1.inter ro.mem)[k]? = none := by rw [hdisj1]; simp
          have h2 : ((bsD.At pDig).inter ro.mem)[k]? = none := by rw [hroD]; simp
          by_cases hkr : k ∈ ro.mem
          · simp [Std.ExtHashMap.getElem?_inter, hkr] at h1 h2 ⊢
            intro hk; rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
            rcases hk with hkm | hkb
            · exact h1 (hml ▸ hkm)
            · exact h2 (hmr ▸ hkb)
          · simp [hkr]
        have hst0 := store_region_off_u64 (off := 0) (by decide) (by decide) 0#64 hm2_0r
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst0
        have hd2_1 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd2_0 hst0.1
        have hst1 := store_region_off_u64 (off := 8) (by decide) (by decide) 0#64 hst0.2
        have hd2_2 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd2_1 hst1.1
        have hst2 := store_region_off_u64 (off := 16) (by decide) (by decide) 0#64 hst1.2
        have hd2_3 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd2_2 hst2.1
        have hst3 := store_region_off_u64 (off := 24) (by decide) (by decide) 0#64 hst2.2
        have hdisj2 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd2_3 hst3.1
        refine ⟨hst0.1, hst1.1, hst2.1, hst3.1, ?_⟩
        simp only [BitVec.add_zero]
        let m2 := storeMem (storeMem (storeMem (storeMem m2_0 i64 pDig 0#64) i64 (pDig + 8#64) 0#64)
          i64 (pDig + 16#64) 0#64) i64 (pDig + 24#64) 0#64
        have hm2_eq : (region pDig 32 ⋆ Eq m1) m2 := hst3.2
        have hm2 : (region pDig 32 ⋆ (Eq (rs64.At pRs) ⋆ Eq m)) m2 := by
          have h := sep_subst_eq_l (by fperm hm2_eq : (Eq m1 ⋆ region pDig 32) m2) hm1; fperm h
        have hpDigNe : pDig ≠ 0#64 := stackalloc_nonnull_of_reserved (by decide) hres1 hm2_eq hdisj2
        have hmsgR2 : msgLen ≠ 0#64 → EcdsaRamReadable m2 msgPtr msgBs := fun hne => by
          obtain ⟨Rm, hRm⟩ := hmsgR hne
          exact ⟨Rm ⋆ region pDig 32 ⋆ Eq (rs64.At pRs), by
            have h := sep_subst_eq_l (by fperm hm2 : (Eq m ⋆ (region pDig 32 ⋆
              Eq (rs64.At pRs))) m2) hRm
            fperm h⟩
        refine ⟨fun _ m3 => (Eq ((Sha256.sha256Digest msgBs).At pDig) ⋆
            (Eq (rs64.At pRs) ⋆ Eq m)) m3,
          fun g cs xs m_out => ((X g cs xs ⋆ region pRs 64) ⋆ region pDig 32) m_out,
          hSha _ _ _ _ ⟨msgBs, Eq (rs64.At pRs) ⋆ Eq m, hmsgL, hbits, hm2, hmsgR2, fun _ h => h⟩,
          fun ⟨⟩ m3 hm3 => ?_, fun _ _ _ _ hx => hx⟩
        dsimp only at hm3
        have hdigL : (Sha256.sha256Digest msgBs).length = 32 := rfl
        have h64 : rs64.length = 64 := by
          have hlen_dec := ecdsaDerEncodeSig_decode hdec
          unfold ecdsaDerEncodeSig at hlen_dec
          split at hlen_dec <;> simp_all
        have hdisj3 : m3.inter ro.mem = ∅ := by
          obtain ⟨bs2, hlen2, hAt2⟩ := sep_region_to_bytes hm2
          obtain ⟨ml2, mr2, hu2, _, hml2, hmr2⟩ := sep_iff.mp hAt2
          obtain ⟨ml3, mr3, hu3, _, hml3, hmr3⟩ := sep_iff.mp hm3
          have hdisj_dig : ((Sha256.sha256Digest msgBs).At pDig).inter ro.mem = ∅ := by
            apply Std.ExtHashMap.ext_getElem?; intro k
            have hnone2 : (m2.inter ro.mem)[k]? = none := by rw [hdisj2]; simp
            by_cases hkr : k ∈ ro.mem
            · simp [Std.ExtHashMap.getElem?_inter, hkr] at hnone2 ⊢
              intro hkin
              have hkin2 : k ∈ bs2.At pDig := by
                obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hkin
                exact (mem_At_iff _ _ _).mpr ⟨j, by omega, rfl⟩
              have hk2 : k ∈ m2 := by
                rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
                exact Or.inl (hml2 ▸ hkin2)
              exact hnone2 hk2
            · simp [hkr]
          have hdisj_mr3 : mr3.inter ro.mem = ∅ := by
            have h1 : mr3 = m1 := by
              obtain ⟨a1, b1, hu1', _, ha1, hb1⟩ := sep_iff.mp hm1
              obtain ⟨a3, b3, hu3', _, ha3, hb3⟩ := sep_iff.mp hmr3
              rw [← hu3', ← hu1', ← ha3, ← ha1, ← hb3, ← hb1]
            rw [h1]; exact hdisj1
          apply Std.ExtHashMap.ext_getElem?; intro k
          have h1 : (((Sha256.sha256Digest msgBs).At pDig).inter ro.mem)[k]? = none := by
            rw [hdisj_dig]; simp
          have h2 : (mr3.inter ro.mem)[k]? = none := by rw [hdisj_mr3]; simp
          by_cases hkr : k ∈ ro.mem
          · simp [Std.ExtHashMap.getElem?_inter, hkr] at h1 h2 ⊢
            intro hk
            rw [← hu3, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
            rcases hk with hkl | hkr'
            · exact h1 (hml3 ▸ hkl)
            · exact h2 hkr'
          · simp [hkr]
        have hpub3 : EcdsaRamReadable m3 pubPtr pubBs := by
          obtain ⟨Rp, hRp⟩ := hpubR
          exact ⟨Rp ⋆ Eq ((Sha256.sha256Digest msgBs).At pDig) ⋆ Eq (rs64.At pRs), by
            have h := sep_subst_eq_l
              (by fperm hm3 : (Eq m ⋆ (Eq ((Sha256.sha256Digest msgBs).At pDig) ⋆
                Eq (rs64.At pRs))) m3)
              hRp
            fperm h⟩
        have hdig3 : EcdsaRamReadable m3 pDig (Sha256.sha256Digest msgBs) :=
          ⟨Eq (rs64.At pRs) ⋆ Eq m, hm3⟩
        have hrs3 : EcdsaRamReadable m3 pRs rs64 :=
          ⟨Eq ((Sha256.sha256Digest msgBs).At pDig) ⋆ Eq m, by fperm hm3⟩
        have hVerPre : bsslEcdsaVerifyP256FixedSpec ro (pubPtr, pDig, pRs, ()) m3
            (fun r m4 => r.1 = (if ecdsaP256VerifyFixed pubBs (Sha256.sha256Digest msgBs) rs64
              then 1#32 else 0#32) ∧ m4 = m3)
            (fun g cs xs m_out => ((X g cs xs ⋆ region pRs 64) ⋆ region pDig 32) m_out) := by
          unfold bsslEcdsaVerifyP256FixedSpec; dsimp only
          rw [ite_eq_right (by intro h; rcases h with h | h | h
                               · exact hpNe h
                               · exact hpDigNe h
                               · exact hpRsNe h)]
          exact ⟨hRo, hdisj3, pubBs, Sha256.sha256Digest msgBs, rs64,
            hpubL, hdigL, h64, hpub3, hdig3, hrs3, rfl, rfl⟩
        refine ⟨_, _, hVer _ _ _ _ hVerPre, fun ⟨ok, ⟨⟩⟩ m4 ⟨hok, hm4⟩ => ?_,
          fun _ _ _ _ hx => hx⟩
        subst hok; rw [hm4]
        have hresEq : ecdsaP256VerifySha256 pubBs msgBs derBs =
            ecdsaP256VerifyFixed pubBs (Sha256.sha256Digest msgBs) rs64 := by
          simp [ecdsaP256VerifySha256, ecdsaP256VerifyDerWithHash, hdec]
        rw [hresEq] at hQ
        have hregDig : ((Eq (rs64.At pRs) ⋆ Eq m) ⋆ region pDig 32) m3 := by
          have h1 := eq_At_to_region_sep hdigL hm3; fperm h1
        obtain ⟨m3', hm3', hpost3'⟩ := sep_exists_split hregDig
        refine hdoneDig _ m3 ⟨m3', hm3', ?_⟩
        have hregRs : (Eq m ⋆ region pRs 64) m3' := by
          have h1 := eq_At_to_region_sep h64 hpost3'; fperm h1
        exact hdoneRs _ m3' (Eq m) hregRs fun mf hmf => by subst hmf; exact hQ
    rcases hmOk with h0 | hmpNe
    · subst h0
      refine ⟨fun ht => absurd ht (by decide), fun _ => hAfter⟩
    · by_cases h0 : msgLen = 0#64
      · subst h0; exact ⟨fun ht => absurd ht (by decide), fun _ => hAfter⟩
      · have hpos : (0#64 : BitVec 64).ult msgLen = true := by
          simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
          exact Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
        refine ⟨fun _ => ?_, fun hf => absurd (hpos.symm.trans hf) (by decide)⟩
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
          CmpOp.evalBits, i64]
        exact ⟨fun ht => absurd (beq_iff_eq.mp ht) hmpNe, fun _ => hAfter⟩

#assert_std3 bssl_ecdsa_verify_p256_sha256_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
