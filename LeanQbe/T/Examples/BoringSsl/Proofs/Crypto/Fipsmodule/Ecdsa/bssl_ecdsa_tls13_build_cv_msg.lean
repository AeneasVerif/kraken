/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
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
# FrameCalc WP Proof for `bssl_ecdsa_tls13_build_cv_msg`

Proves `bssl_ecdsa_tls13_build_cv_msg_wp` against `bsslEcdsaTls13BuildCvMsgSpec ro`, refining
`Spec.tls13BuildCv0403Msg` (RFC 8446 §4.4.3 `0x0403` `CertificateVerify` handshake message).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem der_sig_len_le_72_loop
    {hmacFn : List UInt8 → List UInt8 → List UInt8} {priv dig : List UInt8} :
    ∀ fuel k v der, rfc6979P256SignLoop hmacFn priv dig fuel k v = some der → der.length ≤ 72
  | 0, _, _, _, h => by simp [rfc6979P256SignLoop] at h
  | fuel + 1, k, v, der, h => by
    unfold rfc6979P256SignLoop at h
    dsimp only at h
    split at h
    · have hdec := ecdsaDerDecodeSig_encode h
      unfold ecdsaDerDecodeSig at hdec
      split at hdec
      · simp at hdec
      · rename_i hl
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hl
        unfold ecdsaP256MaxDerLen at hl; omega
    · exact der_sig_len_le_72_loop fuel _ _ der h

private theorem sign_sha256_len_le_72 {priv msg : List UInt8} {ent? : Option (List UInt8)}
    {der : List UInt8} (h : ecdsaP256SignSha256 priv msg ent? = some der) : der.length ≤ 72 := by
  unfold ecdsaP256SignSha256 ecdsaP256SignDerWithHmac at h
  split at h
  · simp at h
  · cases ent? with
    | none =>
      dsimp only at h
      exact der_sig_len_le_72_loop _ _ _ der h
    | some entBs =>
      dsimp only at h
      split at h
      · simp at h
      · exact der_sig_len_le_72_loop _ _ _ der h

private theorem stackalloc_nonnull_of_res {ro : RoState} {m mA : Mem 64} {p : BitVec 64}
    {n : Nat} (hn : 0 < n) (hres : ecdsaNullReserved ro m)
    (hmA : (region p n ⋆ Eq m) mA) (hdisjA : mA.inter ro.mem = ∅) : p ≠ 0#64 := by
  intro hp0; subst hp0
  obtain ⟨bs, hlen, hAt⟩ := sep_region_to_bytes hmA
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hAt
  subst hmr
  have h0in : (0#64 : BitVec 64) ∈ ml := by
    rw [← hml]; exact (mem_At_iff bs 0#64 0#64).mpr ⟨0, by omega, by simp⟩
  rcases hres with h0m | h0ro
  · have hnone : (ml.inter m)[0#64]? = none := by rw [hd]; simp
    simp [Std.ExtHashMap.getElem?_inter, h0m] at hnone; exact hnone h0in
  · have h0A : (0#64 : BitVec 64) ∈ mA := by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h0in
    have hnone : (mA.inter ro.mem)[0#64]? = none := by rw [hdisjA]; simp
    simp [Std.ExtHashMap.getElem?_inter, h0ro] at hnone; exact hnone h0A

private theorem tls13_cv_hdr_bytes (sigLen : Nat) (hsle : sigLen ≤ 72) :
    let bodyLen := 4 + sigLen
    let hdr : List UInt8 :=
      [15, 0, UInt8.ofNat (bodyLen / 256), UInt8.ofNat (bodyLen % 256),
        0x04, 0x03, UInt8.ofNat (sigLen / 256), UInt8.ofNat (sigLen % 256)]
    hdr = tls3MtCertificateVerify :: encodeU24BE bodyLen ++
      encodeU16BE sigAlgEcdsaSecp256r1Sha256.toNat ++ encodeU16BE sigLen := by
  intro bodyLen hdr
  have h0 : bodyLen / 65536 = 0 := by omega
  have h1 : bodyLen / 256 % 256 = bodyLen / 256 := Nat.mod_eq_of_lt (by omega)
  have h2 : sigLen / 256 % 256 = sigLen / 256 := Nat.mod_eq_of_lt (by omega)
  simp only [hdr, tls3MtCertificateVerify, encodeU24BE, encodeU16BE, sigAlgEcdsaSecp256r1Sha256,
    h0, h1, h2, List.cons_append, List.nil_append]
  rfl

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_tls13_build_cv_msg`. -/
public theorem bssl_ecdsa_tls13_build_cv_msg_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSign : Γ.Has "bssl_ecdsa_sign_p256_sha256" (bsslEcdsaSignP256Sha256Spec ro))
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslEcdsaTls13BuildCvMsgSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_tls13_build_cv_msg_body a m Q X := by
  rintro ⟨privPtr, entPtr, sigInPtr, sigInLen, outMsgPtr, outLenPtr, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaTls13BuildCvMsgSpec at hspec
  dsimp only at hspec
  unfold Func.wpRoInd bssl_ecdsa_tls13_build_cv_msg_body
  by_cases hol0 : outLenPtr = 0#64
  · rw [ite_eq_left hol0] at hspec; subst hol0
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i32, i64]
    intro ⟨J, ⟨⟩⟩ hJ
    refine ⟨fun ht => absurd ht (by decide), fun _ => hJ.1 () m ?_⟩
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i32, i64]
    by_cases hp0 : privPtr = 0#64
    · subst hp0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
      by_cases hs0 : sigInPtr = 0#64
      · subst hs0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hs0, fun _ => ?_⟩
        by_cases hm0 : outMsgPtr = 0#64
        · subst hm0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
        · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hm0, fun _ => ?_⟩
          exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right hol0] at hspec
    have holNe : (outLenPtr != (0 : BitVec 64)) = true := bne_iff_ne.mpr hol0
    by_cases hBad : privPtr = 0#64 ∨ sigInPtr = 0#64 ∨ outMsgPtr = 0#64
    · rw [ite_eq_left hBad] at hspec
      obtain ⟨R, hm0, hQ⟩ := hspec
      obtain ⟨vL0, hmL0⟩ := region_to_cell64 hm0
      obtain ⟨hstL, hm1⟩ := store_cell64 0#64 hmL0
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      intro ⟨J, ⟨⟩⟩ hJ
      refine ⟨fun _ => ⟨hstL, hJ.1 () _ ?_⟩, fun hf => absurd (holNe.symm.trans hf) (by decide)⟩
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      have hQ1 := hQ _ hm1
      by_cases hp0 : privPtr = 0#64
      · subst hp0; exact ⟨fun _ => hQ1, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
        by_cases hs0 : sigInPtr = 0#64
        · subst hs0; exact ⟨fun _ => hQ1, fun hf => absurd hf (by decide)⟩
        · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hs0, fun _ => ?_⟩
          have hm0' : outMsgPtr = 0#64 := by
            rcases hBad with h | h | h
            · exact absurd h hp0
            · exact absurd h hs0
            · exact h
          subst hm0'
          exact ⟨fun _ => hQ1, fun hf => absurd hf (by decide)⟩
    · rw [ite_eq_right hBad] at hspec
      obtain ⟨hRo, hdisj, hres, hm8Ne, privBs, sigInBs, ent?, R, hprivL, hsigL, hbits,
        hentIff, hentR, hm0, hprivR, hsigR, hQ⟩ := hspec
      have hpNe : privPtr ≠ 0#64 := fun h => hBad (Or.inl h)
      have hsNe : sigInPtr ≠ 0#64 := fun h => hBad (Or.inr (Or.inl h))
      have hmNe : outMsgPtr ≠ 0#64 := fun h => hBad (Or.inr (Or.inr h))
      obtain ⟨vL0, hmL0⟩ := region_to_cell64 (by fperm hm0 :
        (region outLenPtr 8 ⋆ (region outMsgPtr 80 ⋆ R)) m)
      obtain ⟨hstL, hm1⟩ := store_cell64 0#64 hmL0
      let m1 := storeMem m i64 outLenPtr 0#64
      have hdisj1 : m1.inter ro.mem = ∅ := storeMem_inter_eq_empty_of_disjoint hdisj hstL
      have hres1 : ecdsaNullReserved ro m1 := by
        rcases hres with h0m | h0ro
        · left
          obtain ⟨mR0, hmR0, _⟩ := sep_exists_split (by fperm hmL0 :
            ((region outMsgPtr 80 ⋆ R) ⋆ cell64 outLenPtr vL0) m)
          have h1 := store_cell64 0#64 (by fperm hmR0 : (cell64 outLenPtr vL0 ⋆ Eq mR0) m)
          obtain ⟨a1, b1, hua1, _, ha1, hb1⟩ := sep_iff.mp (array64_to_bytes_sep (xs := [vL0])
            (by show 8 * 1 ≤ 2 ^ 64; decide)
            (by simp [array64]; fperm hmR0 : (array64 outLenPtr [vL0] ⋆ Eq mR0) m))
          obtain ⟨a2, b2, hua2, _, ha2, hb2⟩ := sep_iff.mp (array64_to_bytes_sep (xs := [0#64])
            (by show 8 * 1 ≤ 2 ^ 64; decide)
            (by simp [array64]; fperm h1.2 : (array64 outLenPtr [0#64] ⋆ Eq mR0) m1))
          rw [← hua1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at h0m
          rw [← hua2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          rcases h0m with ha | hb
          · left; rw [← ha1] at ha; rw [← ha2]
            obtain ⟨j, hj, hjEq⟩ := (mem_At_iff _ _ _).mp ha
            exact (mem_At_iff _ _ _).mpr ⟨j, by simp [bytes64_length] at hj ⊢; omega, hjEq⟩
          · exact Or.inr (by rw [← hb2, hb1]; exact hb)
        · exact Or.inr h0ro
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      intro ⟨J, ⟨⟩⟩ hJ
      refine ⟨fun _ => ⟨hstL, hJ.1 () m1 ?_⟩, fun hf => absurd (holNe.symm.trans hf) (by decide)⟩
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hpNe, fun _ => ?_⟩
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hsNe, fun _ => ?_⟩
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hmNe, fun _ => ?_⟩
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hol0, fun _ => ?_⟩
      -- Unfolded `.stackalloc 8 8` for `sig_len`
      refine ⟨⟨by decide, ⟨2, rfl⟩, by decide⟩,
        fun pSL bsSL _ hbsSLL hroSL m2_0 hm2_0 doneSL hdoneSL => ?_⟩
      have hm2_0r : (region pSL 8 ⋆ Eq m1) m2_0 := bytes_to_region_sep hbsSLL (by fperm hm2_0)
      have hd2_0 : m2_0.inter ro.mem = ∅ := by
        obtain ⟨ml, mr, hu, _, hml, hmr⟩ := sep_iff.mp hm2_0
        apply Std.ExtHashMap.ext_getElem?; intro k
        have h1 : (m1.inter ro.mem)[k]? = none := by rw [hdisj1]; simp
        have h2 : ((bsSL.At pSL).inter ro.mem)[k]? = none := by rw [hroSL]; simp
        by_cases hkr : k ∈ ro.mem
        · simp [Std.ExtHashMap.getElem?_inter, hkr] at h1 h2 ⊢
          intro hk; rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
          rcases hk with hkm | hkb
          · exact h1 (hml ▸ hkm)
          · exact h2 (hmr ▸ hkb)
        · simp [hkr]
      obtain ⟨vSL0, hm2_c0⟩ := region_to_cell64 hm2_0r
      obtain ⟨hstSL, hm2_c1⟩ := store_cell64 0#64 hm2_c0
      let m2 := storeMem m2_0 i64 pSL 0#64
      have hdisj2 : m2.inter ro.mem = ∅ := storeMem_inter_eq_empty_of_disjoint hd2_0 hstSL
      have hm2_r : (region pSL 8 ⋆ Eq m1) m2 :=
        sep_mono (fun _ h => cell_to_region (b :=
          8) (by simpa only [cell64_eq_cell] using h)) hm2_c1
      have hpSLNe : pSL ≠ 0#64 := stackalloc_nonnull_of_res (by decide) hres1 hm2_r hdisj2
      have hres2 : ecdsaNullReserved ro m2 := by
        rcases hres1 with h0m | h0ro
        · obtain ⟨_, _, hu, _, _, hmr⟩ := sep_iff.mp hm2_r
          left; rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          exact Or.inr (hmr ▸ h0m)
        · exact Or.inr h0ro
      refine ⟨hstSL, ?_⟩
      -- Split `region outMsgPtr 80` into `region outMsgPtr 8 ⋆ region (outMsgPtr + 8) 72`
      have hm2Unp : (region (outMsgPtr + 8#64) 72 ⋆ region pSL 8 ⋆
          (region outMsgPtr 8 ⋆ cell64 outLenPtr 0#64 ⋆ R)) m2 := by
        have h1 := sep_subst_eq_l (by fperm hm2_r : (Eq m1 ⋆ region pSL 8) m2) hm1
        have h2 := region_split_sep (p := outMsgPtr) (a := 8) (b := 72) (by decide)
          (by fperm h1 : (region outMsgPtr 80 ⋆ _) m2)
        fperm h2
      let Rframe : Mem 64 → Prop := region outMsgPtr 8 ⋆ cell64 outLenPtr 0#64 ⋆ R
      have hliftR : ∀ {p : BitVec 64} {bs : List UInt8},
          (∀ mr, R mr → EcdsaRamReadable mr p bs) →
          ∀ mr, Rframe mr → EcdsaRamReadable mr p bs := by
        intro p bs h mr hmr
        obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hmr :
          (R ⋆ (region outMsgPtr 8 ⋆ cell64 outLenPtr 0#64)) mr)
        obtain ⟨R0, hR0⟩ := h mR hmRP
        exact ⟨R0 ⋆ _, by have h1 := sep_subst_eq_l hmREq hR0; fperm h1⟩
      have hliftEnt : ∀ (e? : Option (List UInt8)),
          (match e? with
            | none => True
            | some entBs => entBs.length = 32 ∧ ∀ mr, R mr → EcdsaRamReadable mr entPtr entBs) →
          (match e? with
            | none => True
            | some entBs => entBs.length = 32 ∧ ∀ mr, Rframe mr →
                EcdsaRamReadable mr entPtr entBs) :=
        fun e? h => match e?, h with
        | none, _ => trivial
        | some _, hr => ⟨hr.1, hliftR hr.2⟩
      have hentR2 := hliftEnt ent? hentR
      let X1 : XPost := fun g cs xs mo => (X g cs xs ⋆ region pSL 8) mo
      have hSignPre : bsslEcdsaSignP256Sha256Spec ro
          (privPtr, sigInPtr, sigInLen, entPtr, outMsgPtr + 8#64, pSL, ()) m2
          (fun r m3 => match ecdsaP256SignSha256 privBs sigInBs ent? with
            | some derBs => r.1 = 1#32 ∧
                (Eq (derBs.At (outMsgPtr + 8#64)) ⋆
                  region (outMsgPtr + 8#64 + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                  cell64 pSL (BitVec.ofNat 64 derBs.length) ⋆ Rframe) m3
            | none => r.1 = 0#32 ∧
                (region (outMsgPtr + 8#64) 72 ⋆ cell64 pSL 0#64 ⋆ Rframe) m3) X1 := by
        unfold bsslEcdsaSignP256Sha256Spec; dsimp only
        rw [ite_eq_right hpSLNe,
          ite_eq_right (by intro h; rcases h with h | h | ⟨_, h⟩
                           · exact hpNe h
                           · exact hm8Ne h
                           · exact hsNe h)]
        refine ⟨hRo, hdisj2, hres2, privBs, sigInBs, ent?, Rframe, hprivL, hsigL, hbits,
          hentIff, hentR2, hm2Unp, hliftR hprivR, fun hne => hliftR (hsigR hne), ?_⟩
        cases ecdsaP256SignSha256 privBs sigInBs ent? with
        | some derBs => exact fun m3 hm3 => ⟨rfl, hm3⟩
        | none => exact fun m3 hm3 => ⟨rfl, hm3⟩
      refine ⟨_, _, hSign _ _ _ _ hSignPre, fun ⟨ok, ⟨⟩⟩ m3 hm3 => ?_, fun _ _ _ _ hx => hx⟩
      cases hsr : ecdsaP256SignSha256 privBs sigInBs ent? with
      | none =>
        rw [hsr] at hm3; rcases hm3 with ⟨rfl, hm3⟩
        have hspecN : tls13BuildCv0403Msg privBs sigInBs ent? = none := by
          unfold tls13BuildCv0403Msg tls13BuildCv0403MsgWithHmac
          have hsr' : ecdsaP256SignDerWithHmac Crypto.Sha256.sha256Digest Crypto.HmacHkdf.hmacSha256
              privBs sigInBs ent? = none := hsr
          rw [hsr']
        rw [hspecN] at hQ
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        have hm3_80 : (region outMsgPtr 80 ⋆ (cell64 pSL 0#64 ⋆ cell64 outLenPtr 0#64 ⋆ R)) m3 := by
          unfold Rframe at hm3
          rw [show (80 : Nat) = 8 + 72 from rfl, region_split (a := outMsgPtr) (by decide)]
          fperm hm3
        refine ⟨fun _ m4 => (Eq ((List.replicate 80 (0 : UInt8)).At outMsgPtr) ⋆
            (cell64 pSL 0#64 ⋆ cell64 outLenPtr 0#64 ⋆ R)) m4, X1,
          hMz _ _ _ _ ⟨cell64 pSL 0#64 ⋆ cell64 outLenPtr 0#64 ⋆ R, hm3_80, fun _ h => h⟩,
          fun ⟨⟩ m4 hm4 => ?_, fun _ _ _ _ hx => hx⟩
        dsimp only at hm4
        have hregSL : ((Eq ((List.replicate 80 (0 : UInt8)).At outMsgPtr) ⋆
            cell64 outLenPtr 0#64 ⋆ R) ⋆ region pSL 8) m4 := by
          have h1 := sep_mono (fun _ h => cell_to_region (b := 8)
            (by simpa only [cell64_eq_cell] using h)) (by fperm hm4 : (cell64 pSL 0#64 ⋆ _) m4)
          fperm h1
        obtain ⟨m5, hm5, hp5⟩ := sep_exists_split hregSL
        exact hdoneSL (0#32, ()) m4 ⟨m5, hm5, hQ m5 hp5⟩
      | some derBs =>
        rw [hsr] at hm3; rcases hm3 with ⟨rfl, hm3⟩
        have hderLe : derBs.length ≤ 72 := sign_sha256_len_le_72 hsr
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        -- Load `sig_len` from `pSL`, write 8 header bytes at `outMsgPtr[0..8)`, store `*outLenPtr =
        -- 8 + sigLen`
        let slBv := BitVec.ofNat 64 derBs.length
        have hldSL : loadVal (roLoadMem ro.mem m3) i64 pSL = some slBv :=
          load_cell64_ro (by fperm hm3)
        refine ⟨slBv, hldSL, ?_⟩
        -- Unpack `region outMsgPtr 8` into 8-byte list `hdr0` and perform 8 byte stores
        unfold Rframe at hm3
        obtain ⟨hdr0, hhdr0L, hm3Hdr⟩ := sep_region_to_bytes (by fperm hm3 :
          (region outMsgPtr 8 ⋆ (Eq (derBs.At (outMsgPtr + 8#64)) ⋆
            region (outMsgPtr + 8#64 + slBv) (72 - derBs.length) ⋆
            cell64 pSL slBv ⋆ cell64 outLenPtr 0#64 ⋆ R)) m3)
        let bodyLen := 4 + derBs.length
        let blBv : BitVec 64 := (4 : BitVec 64) + slBv
        have hblToNat : blBv.toNat = bodyLen := by
          simp [blBv, slBv, bodyLen, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : derBs.length < 2 ^ 64)]; omega
        have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
        have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
        have hse2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
        have hse3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := by decide
        have hse4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide
        have hse5 : BitVec.signExtend 64 (5 : BitVec 32) = 5#64 := by decide
        have hse6 : BitVec.signExtend 64 (6 : BitVec 32) = 6#64 := by decide
        have hse7 : BitVec.signExtend 64 (7 : BitVec 32) = 7#64 := by decide
        have hsh8 : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by decide
        simp only [hse0, hse1, hse2, hse3, hse4, hse5, hse6, hse7, hsh8, BitVec.add_zero]
        let b2Bv : BitVec 8 := BitVec.setWidth 8 ((blBv >>> 8) &&& (255 : BitVec 64))
        let b3Bv : BitVec 8 := BitVec.setWidth 8 (blBv &&& (255 : BitVec 64))
        let b4Bv : BitVec 8 := 4#8
        let b5Bv : BitVec 8 := 3#8
        let b6Bv : BitVec 8 := BitVec.setWidth 8 ((slBv >>> 8) &&& (255 : BitVec 64))
        let b7Bv : BitVec 8 := BitVec.setWidth 8 (slBv &&& (255 : BitVec 64))
        obtain ⟨hs0, hm4_0⟩ := Base.store_byte_off outMsgPtr hdr0 8 0 15#8 _ m3 hhdr0L
          (by decide) (by decide) hm3Hdr
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs0 hm4_0
        obtain ⟨hs1, hm4_1⟩ := Base.store_byte_off outMsgPtr _ 8 1 0#8 _ _ (by simp [hhdr0L])
          (by decide) (by decide) hm4_0
        obtain ⟨hs2, hm4_2⟩ := Base.store_byte_off outMsgPtr _ 8 2 b2Bv _ _ (by simp [hhdr0L])
          (by decide) (by decide) hm4_1
        obtain ⟨hs3, hm4_3⟩ := Base.store_byte_off outMsgPtr _ 8 3 b3Bv _ _ (by simp [hhdr0L])
          (by decide) (by decide) hm4_2
        obtain ⟨hs4, hm4_4⟩ := Base.store_byte_off outMsgPtr _ 8 4 b4Bv _ _ (by simp [hhdr0L])
          (by decide) (by decide) hm4_3
        obtain ⟨hs5, hm4_5⟩ := Base.store_byte_off outMsgPtr _ 8 5 b5Bv _ _ (by simp [hhdr0L])
          (by decide) (by decide) hm4_4
        obtain ⟨hs6, hm4_6⟩ := Base.store_byte_off outMsgPtr _ 8 6 b6Bv _ _ (by simp [hhdr0L])
          (by decide) (by decide) hm4_5
        obtain ⟨hs7, hm4_7⟩ := Base.store_byte_off outMsgPtr _ 8 7 b7Bv _ _ (by simp [hhdr0L])
          (by decide) (by decide) hm4_6
        obtain ⟨hsLen, hm4_8⟩ := store_cell64 ((8 : BitVec 64) + slBv)
          (by fperm hm4_7 : (cell64 outLenPtr 0#64 ⋆ _) _)
        have hldSL5 : loadVal (roLoadMem ro.mem _) i64 pSL = some slBv :=
          load_cell64_ro (by fperm hm4_5)
        have hldSL6 : loadVal (roLoadMem ro.mem _) i64 pSL = some slBv :=
          load_cell64_ro (by fperm hm4_6)
        have hldSL7 : loadVal (roLoadMem ro.mem _) i64 pSL = some slBv :=
          load_cell64_ro (by fperm hm4_7)
        refine ⟨hs0, hs1, hs2, hs3, hs4, hs5, slBv, hldSL5, hs6, slBv, hldSL6, hs7, slBv, hldSL7,
          hsLen, ?_⟩
        -- Reconstruct `msgBs = hdr ++ derBs` and match `tls13BuildCv0403Msg`!
        let msgBs : List UInt8 :=
          tls3MtCertificateVerify :: encodeU24BE (4 + derBs.length) ++
            encodeU16BE sigAlgEcdsaSecp256r1Sha256.toNat ++ encodeU16BE derBs.length ++ derBs
        have hspecS : tls13BuildCv0403Msg privBs sigInBs ent? = some msgBs := by
          unfold tls13BuildCv0403Msg tls13BuildCv0403MsgWithHmac
          have hsr' : ecdsaP256SignDerWithHmac Crypto.Sha256.sha256Digest Crypto.HmacHkdf.hmacSha256
              privBs sigInBs ent? = some derBs := hsr
          rw [hsr']
          simp [msgBs, encodeU16BE, List.append_assoc]; congr 1; omega
        rw [hspecS] at hQ
        have hmsgL : msgBs.length = 8 + derBs.length := by
          simp [msgBs, encodeU24BE, encodeU16BE]; omega
        have hhdrEq : ((((((((hdr0.set 0 (UInt8.ofNat (15#8).toNat)).set 1
            (UInt8.ofNat (0#8).toNat)).set 2 (UInt8.ofNat b2Bv.toNat)).set 3
            (UInt8.ofNat b3Bv.toNat)).set 4 (UInt8.ofNat b4Bv.toNat)).set 5
            (UInt8.ofNat b5Bv.toNat)).set 6 (UInt8.ofNat b6Bv.toNat)).set 7
            (UInt8.ofNat b7Bv.toNat)) =
            tls3MtCertificateVerify :: encodeU24BE bodyLen ++
              encodeU16BE sigAlgEcdsaSecp256r1Sha256.toNat ++ encodeU16BE derBs.length := by
          have hb2 : UInt8.ofNat b2Bv.toNat = UInt8.ofNat (bodyLen / 256) := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            simp [b2Bv, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
              hblToNat]
            rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
            simp [show (2 ^ 8 : Nat) = 256 from rfl]; omega
          have hb3 : UInt8.ofNat b3Bv.toNat = UInt8.ofNat (bodyLen % 256) := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            simp [b3Bv, BitVec.toNat_setWidth, BitVec.toNat_and, hblToNat]
            rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
            simp [show (2 ^ 8 : Nat) = 256 from rfl]
          have hb4 : UInt8.ofNat b4Bv.toNat = 0x04 := by decide
          have hb5 : UInt8.ofNat b5Bv.toNat = 0x03 := by decide
          have hb6 : UInt8.ofNat b6Bv.toNat = UInt8.ofNat (derBs.length / 256) := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            simp [b6Bv, slBv, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : derBs.length < 2 ^ 64)]
            rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
            simp [show (2 ^ 8 : Nat) = 256 from rfl]; omega
          have hb7 : UInt8.ofNat b7Bv.toNat = UInt8.ofNat (derBs.length % 256) := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            simp [b7Bv, slBv, BitVec.toNat_and]
            rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
            simp [show (2 ^ 8 : Nat) = 256 from rfl]
          rcases hdr0 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3,
            _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
            try (simp at hhdr0L; done)
          simp only [List.set, hb2, hb3, hb4, hb5, hb6, hb7]
          exact tls13_cv_hdr_bytes derBs.length hderLe
        rw [hhdrEq] at hm4_8
        have hlenBv : (8 : BitVec 64) + slBv = BitVec.ofNat 64 msgBs.length := by
          rw [hmsgL]; apply BitVec.eq_of_toNat_eq
          simp [slBv, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : derBs.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + derBs.length < 2 ^ 64)]
        have haddr8 : outMsgPtr + 8#64 + slBv = outMsgPtr + BitVec.ofNat 64 msgBs.length := by
          rw [BitVec.add_assoc, ← hlenBv]; rfl
        have hrem8 : 72 - derBs.length = 80 - msgBs.length := by omega
        let m4_8 := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
              (storeMem m3 i8 outMsgPtr 15#8) i8 (outMsgPtr + 1#64) 0#8) i8 (outMsgPtr + 2#64) b2Bv)
              i8 (outMsgPtr + 3#64) b3Bv) i8 (outMsgPtr + 4#64) b4Bv) i8 (outMsgPtr + 5#64) b5Bv)
              i8 (outMsgPtr + 6#64) b6Bv) i8 (outMsgPtr + 7#64) b7Bv) i64 outLenPtr
              ((8 : BitVec 64) + slBv)
        have hfin : ((Eq (msgBs.At outMsgPtr) ⋆
            region (outMsgPtr + BitVec.ofNat 64 msgBs.length) (80 - msgBs.length) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 msgBs.length) ⋆ R) ⋆ region pSL 8) m4_8 := by
          have hregSL := sep_mono (fun _ h => cell_to_region (b := 8)
            (by simpa only [cell64_eq_cell] using h)) (by fperm hm4_8 : (cell64 pSL slBv ⋆ _) m4_8)
          have hcat : (Eq (msgBs.At outMsgPtr) ⋆
              (region (outMsgPtr + 8#64 + slBv) (72 - derBs.length) ⋆
                cell64 outLenPtr ((8 : BitVec 64) + slBv) ⋆ R ⋆ region pSL 8)) m4_8 := by
            have hpfxL : (tls3MtCertificateVerify :: encodeU24BE bodyLen ++
                encodeU16BE sigAlgEcdsaSecp256r1Sha256.toNat ++ encodeU16BE derBs.length).length =
                  8 := by
              simp [encodeU24BE, encodeU16BE]
            rw [show msgBs = (tls3MtCertificateVerify :: encodeU24BE bodyLen ++
                encodeU16BE sigAlgEcdsaSecp256r1Sha256.toNat ++ encodeU16BE derBs.length) ++
                  derBs from rfl,
              Mem.At_append_sep _ _ outMsgPtr (by rw [hpfxL]; omega), hpfxL]
            fperm hregSL
          rw [haddr8, hrem8, hlenBv] at hcat; fperm hcat
        obtain ⟨m5, hm5, hp5⟩ := sep_exists_split hfin
        exact hdoneSL (1#32, ()) _ ⟨m5, hm5, hQ m5 hp5⟩

#assert_std3 bssl_ecdsa_tls13_build_cv_msg_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
