/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Proof for `bssl_x509_subject_matches_issuer`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem fbr_of_br_eq {ro : RoState} {m mCur : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (hbr : BytesReadable ro m p bs) (hDisj : m.inter ro.mem = ∅ → mCur.inter ro.mem = ∅) :
    X509FrameBytesReadable ro mCur (Eq m) p bs := by
  rcases hbr with ⟨R', hm'⟩ | ⟨hdisj, R_ro, hro⟩
  · exact Or.inl fun mr hmr => hmr ▸ ⟨R', hm'⟩
  · exact Or.inr ⟨hDisj hdisj, R_ro, hro⟩

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_subject_matches_issuer`. -/
public theorem bssl_x509_subject_matches_issuer_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNames : Γ.Has "asym_extract_tbs_names" (asymExtractTbsNamesSpec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ a m Q X, bsslX509SubjectMatchesIssuerSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_subject_matches_issuer_body a m Q X := by
  rintro ⟨leafPtr, leafLen, issPtr, issLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_subject_matches_issuer_body
  dsimp only [bsslX509SubjectMatchesIssuerSpec] at hspec
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pLI m1 hm1 hDisj1 hNull1 dLI hdLI => ?_
  refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pLS m2 hm2 hDisj2 hNull2 dLS hdLS => ?_
  refine wpRoInd_sa_cbs_zero (H := Eq m2) rfl fun pII m3 hm3 hDisj3 hNull3 dII hdII => ?_
  refine wpRoInd_sa_cbs_zero (H := Eq m3) rfl fun pIS m4 hm4 hDisj4 hNull4 dIS hdIS => ?_
  have hm4R : (region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ region pIS 16 ⋆ Eq m) m4 := by
    have h1 := sep_subst_eq_l (by fperm hm2) hm1
    have h2 := sep_subst_eq_l (by fperm hm3) h1
    have h3 := sep_subst_eq_l (by fperm hm4) h2; fperm h3
  have hDisj4All : m.inter ro.mem = ∅ → m4.inter ro.mem = ∅ := fun h =>
    hDisj4 (hDisj3 (hDisj2 (hDisj1 h)))
  have hUnw : ∀ (rc : BitVec 32) (m_out : Mem 64),
      (region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ region pIS 16 ⋆ Eq m) m_out →
      Q (rc, ()) m → dIS (rc, ()) m_out := fun rc m_out hmO hQrc =>
    hdIS (rc, ()) m_out (region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ Eq m) (by fperm hmO)
      fun _ u1 => hdII (rc, ()) _ (region pLI 16 ⋆ region pLS 16 ⋆ Eq m) (by fperm u1)
      fun _ u2 => hdLS (rc, ()) _ (region pLI 16 ⋆ Eq m) (by fperm u2)
      fun _ u3 => hdLI (rc, ()) _ (Eq m) (by fperm u3) fun _ heq => heq ▸ hQrc
  by_cases hL0 : leafPtr = 0#64
  · subst hL0; rw [ite_eq_left rfl] at hspec
    refine wpRoInd_call_has hNames (fun r m' => r.1 = 0#32 ∧ m' = m4) ?_ ?_
    · dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
      rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      exact wpRoInd_jnz_ne0_0 (hUnw 0#32 m4 hm4R hspec)
  rw [ite_eq_right hL0] at hspec
  obtain ⟨hNull0, leafDer, hLLen, hLNW, hLBr, hLMatch⟩ := hspec
  obtain ⟨hNull1', hLINe⟩ := hNull1 hNull0
  obtain ⟨hNull2', hLSNe⟩ := hNull2 hNull1'
  obtain ⟨hNull3', hIINe⟩ := hNull3 hNull2'
  obtain ⟨hNull4', hISNe⟩ := hNull4 hNull3'
  have hLfb4 := fbr_of_br_eq hLBr hDisj4All
  cases hLN : extractTbsNames leafDer with
  | none =>
    rw [hLN] at hLMatch
    refine wpRoInd_call_has hNames (fun r m' => r.1 = 0#32 ∧
        (region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ region pIS 16 ⋆ Eq m) m') ?_ ?_
    · dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h
                           · exact hL0 h
                           · exact hLINe h
                           · exact hLSNe h)]
      refine ⟨hNull4', leafDer, region pII 16 ⋆ region pIS 16 ⋆ Eq m, hLLen, hLNW,
        by fperm hm4R, frameBytesReadable_weaken_R hLfb4 fun _ hmr =>
          ⟨region pII 16 ⋆ region pIS 16, by fperm hmr⟩, ?_⟩
      rw [hLN]; exact fun _ hm' => ⟨rfl, by fperm hm'⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      exact wpRoInd_jnz_ne0_0 (hUnw 0#32 m' hm' hLMatch)
  | some ln =>
    rw [hLN] at hLMatch
    obtain ⟨hLOffB, _⟩ := extractTbsNames_bounds hLN
    let liCbs : CBS :=
      { data := leafPtr + BitVec.ofNat 64 ln.issuerOff, len := BitVec.ofNat 64 ln.issuerLen }
    let lsCbs : CBS :=
      { data := leafPtr + BitVec.ofNat 64 ln.subjectOff, len := BitVec.ofNat 64 ln.subjectLen }
    obtain ⟨mR4, hm4Split, hR4⟩ := sep_exists_split
      (by fperm hm4R : ((region pII 16 ⋆ region pIS 16 ⋆ Eq m) ⋆
        (region pLI 16 ⋆ region pLS 16)) m4)
    have hm4Eq : (region pLI 16 ⋆ region pLS 16 ⋆ Eq mR4) m4 := by fperm hm4Split
    refine wpRoInd_call_has hNames (fun r m5 => r.1 = 1#32 ∧
        (Eq (liCbs.At pLI) ⋆ Eq (lsCbs.At pLS) ⋆ Eq mR4) m5) ?_ ?_
    · dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h
                           · exact hL0 h
                           · exact hLINe h
                           · exact hLSNe h)]
      refine ⟨hNull4', leafDer, Eq mR4, hLLen, hLNW, hm4Eq,
        frameBytesReadable_weaken_R hLfb4 fun mr hmr => by
          subst hmr; exact ⟨region pII 16 ⋆ region pIS 16, by fperm hR4⟩, ?_⟩
      rw [hLN]; exact fun _ hm5 => ⟨rfl, hm5⟩
    · rintro ⟨rc, ⟨⟩⟩ m5 ⟨hr, hm5Eq⟩; subst hr
      refine wpRoInd_jnz_ne0_1 ?_
      have hdom5 : ∀ a, a ∈ m4 ↔ a ∈ m5 :=
        sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_region_same_dom)
          (fun _ _ => cbs_region_same_dom)) hm4Eq hm5Eq
      have hm5 : (Eq (liCbs.At pLI) ⋆ Eq (lsCbs.At pLS) ⋆ region pII 16 ⋆ region pIS 16 ⋆
          Eq m) m5 := by have h := sep_subst_eq_l (by fperm hm5Eq) hR4; fperm h
      have hNull5 := nullReserved_of_same_dom hdom5 hNull4'
      by_cases hI0 : issPtr = 0#64
      · subst hI0; rw [ite_eq_left rfl] at hLMatch
        refine wpRoInd_call_has hNames (fun r m' => r.1 = 0#32 ∧ m' = m5) ?_ ?_
        · dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
          rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩
        · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
          refine wpRoInd_jnz_ne0_0 (hUnw 0#32 m5 ?_ hLMatch)
          have r1 := cbs_At_to_region (p := pLI) (by fperm hm5)
          have r2 := cbs_At_to_region (p := pLS) (by fperm r1); fperm r2
      rw [ite_eq_right hI0] at hLMatch
      obtain ⟨issDer, hILen, hINW, hIBr, hQRes⟩ := hLMatch
      have hDisj5All : m.inter ro.mem = ∅ → m5.inter ro.mem = ∅ := fun h =>
        mem_inter_ro_of_same_dom hdom5 (hDisj4All h)
      have hIfb5 := fbr_of_br_eq hIBr hDisj5All
      cases hIN : extractTbsNames issDer with
      | none =>
        have hResF : x509SubjectMatchesIssuer leafDer issDer = false := by
          unfold x509SubjectMatchesIssuer; rw [hLN, hIN]
        rw [hResF] at hQRes
        refine wpRoInd_call_has hNames (fun r m' => r.1 = 0#32 ∧
            (region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ region pIS 16 ⋆ Eq m) m') ?_ ?_
        · dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
          rw [ite_eq_right (by intro h; rcases h with h | h | h
                               · exact hI0 h
                               · exact hIINe h
                               · exact hISNe h)]
          refine ⟨hNull5, issDer, Eq (liCbs.At pLI) ⋆ Eq (lsCbs.At pLS) ⋆ Eq m, hILen, hINW,
            by fperm hm5, frameBytesReadable_weaken_R hIfb5 fun _ hmr =>
              ⟨Eq (liCbs.At pLI) ⋆ Eq (lsCbs.At pLS), by fperm hmr⟩, ?_⟩
          rw [hIN]; intro m' hm'
          have r1 := cbs_At_to_region (p := pLI) (by fperm hm')
          have r2 := cbs_At_to_region (p := pLS) (by fperm r1)
          exact ⟨rfl, by fperm r2⟩
        · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
          exact wpRoInd_jnz_ne0_0 (hUnw 0#32 m' hm' hQRes)
      | some in_ =>
        obtain ⟨_, hISubjB⟩ := extractTbsNames_bounds hIN
        let iiCbs : CBS :=
          { data := issPtr + BitVec.ofNat 64 in_.issuerOff, len := BitVec.ofNat 64 in_.issuerLen }
        let isCbs : CBS :=
          { data := issPtr + BitVec.ofNat 64 in_.subjectOff, len := BitVec.ofNat 64 in_.subjectLen }
        obtain ⟨mR5, hm5Split, hR5⟩ := sep_exists_split
          (by fperm hm5 : ((Eq (liCbs.At pLI) ⋆ Eq (lsCbs.At pLS) ⋆ Eq m) ⋆
            (region pII 16 ⋆ region pIS 16)) m5)
        have hm5Eq' : (region pII 16 ⋆ region pIS 16 ⋆ Eq mR5) m5 := by fperm hm5Split
        refine wpRoInd_call_has hNames (fun r m6 => r.1 = 1#32 ∧
            (Eq (iiCbs.At pII) ⋆ Eq (isCbs.At pIS) ⋆ Eq mR5) m6) ?_ ?_
        · dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
          rw [ite_eq_right (by intro h; rcases h with h | h | h
                               · exact hI0 h
                               · exact hIINe h
                               · exact hISNe h)]
          refine ⟨hNull5, issDer, Eq mR5, hILen, hINW, hm5Eq',
            frameBytesReadable_weaken_R hIfb5 fun mr hmr => by
              subst hmr; exact ⟨Eq (liCbs.At pLI) ⋆ Eq (lsCbs.At pLS), by fperm hR5⟩, ?_⟩
          rw [hIN]; exact fun _ hm6 => ⟨rfl, hm6⟩
        · rintro ⟨rc, ⟨⟩⟩ m6 ⟨hr, hm6Eq⟩; subst hr
          refine wpRoInd_jnz_ne0_1 ?_
          have hdom6 : ∀ a, a ∈ m5 ↔ a ∈ m6 :=
            sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_region_same_dom)
              (fun _ _ => cbs_region_same_dom)) hm5Eq' hm6Eq
          have hm6 : (Eq (liCbs.At pLI) ⋆ Eq (lsCbs.At pLS) ⋆ Eq (iiCbs.At pII) ⋆
              Eq (isCbs.At pIS) ⋆ Eq m) m6 := by
            have h := sep_subst_eq_l (by fperm hm6Eq) hR5; fperm h
          have hm6Reg : (region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ region pIS 16 ⋆
              Eq m) m6 := by
            have r1 := cbs_At_to_region (p := pLI) (by fperm hm6)
            have r2 := cbs_At_to_region (p := pLS) (by fperm r1)
            have r3 := cbs_At_to_region (p := pII) (by fperm r2)
            have r4 := cbs_At_to_region (p := pIS) (by fperm r3); fperm r4
          have hDisj6All : m.inter ro.mem = ∅ → m6.inter ro.mem = ∅ := fun h =>
            mem_inter_ro_of_same_dom hdom6 (hDisj5All h)
          have hLLenLt : ln.issuerLen < 2 ^ 64 := by have := leafLen.isLt; omega
          have hILenLt : in_.subjectLen < 2 ^ 64 := by have := issLen.isLt; omega
          refine ⟨liCbs.len, load_cbs_len_ro (p := pLI) (by fperm hm6), ?_⟩
          by_cases hLZero : ln.issuerLen = 0
          · have hEq0 : (liCbs.len == 0#64) = true := by simp [liCbs, hLZero]
            have hResF : x509SubjectMatchesIssuer leafDer issDer = false := by
              unfold x509SubjectMatchesIssuer; rw [hLN, hIN]; simp [hLZero]
            rw [hResF] at hQRes
            exact ⟨fun _ => hUnw 0#32 m6 hm6Reg hQRes,
              fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
          have hNe0 : (liCbs.len == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            simp [liCbs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLLenLt] at this; exact hLZero this
          refine ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨liCbs.len, load_cbs_len_ro (p := pLI) (by fperm hm6),
            isCbs.len, load_cbs_len_ro (p := pIS) (by fperm hm6), ?_⟩
          by_cases hLenEq : ln.issuerLen ≠ in_.subjectLen
          · have hNeL : (liCbs.len != isCbs.len) = true := by
              rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
              simp [liCbs, isCbs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLLenLt,
                Nat.mod_eq_of_lt hILenLt] at this; exact hLenEq this
            have hResF : x509SubjectMatchesIssuer leafDer issDer = false := by
              unfold x509SubjectMatchesIssuer; rw [hLN, hIN]
              simp [beq_eq_false_iff_ne.mpr hLenEq]
            rw [hResF] at hQRes
            exact ⟨fun _ => hUnw 0#32 m6 hm6Reg hQRes,
              fun hf => absurd (hNeL.symm.trans hf) (by decide)⟩
          have hLenE : ln.issuerLen = in_.subjectLen := Classical.not_not.mp hLenEq
          have hEqL : (liCbs.len != isCbs.len) = false := by simp [liCbs, isCbs, hLenE]
          refine ⟨fun ht => absurd (hEqL.symm.trans ht) (by decide), fun _ => ?_⟩
          let xs := (leafDer.drop ln.issuerOff).take ln.issuerLen
          let ys := (issDer.drop in_.subjectOff).take in_.subjectLen
          have hxsL : xs.length = liCbs.len.toNat := by
            dsimp only [xs, liCbs]; rw [List.length_take, List.length_drop, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hLLenLt]; omega
          have hysL : ys.length = liCbs.len.toNat := by
            dsimp only [ys, liCbs]; rw [List.length_take, List.length_drop, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hLLenLt]; omega
          have hBrXs : BytesReadable ro m6 liCbs.data xs :=
            bytesReadable_slice (bytesReadable_of_frame (by fperm hm6 : (_ ⋆ Eq m) m6)
              (fbr_of_br_eq hLBr hDisj6All)) hLOffB (by have := leafLen.isLt; omega)
          have hBrYs : BytesReadable ro m6 isCbs.data ys :=
            bytesReadable_slice (bytesReadable_of_frame (by fperm hm6 : (_ ⋆ Eq m) m6)
              (fbr_of_br_eq hIBr hDisj6All)) hISubjB (by have := issLen.isLt; omega)
          have hMatchEq : x509SubjectMatchesIssuer leafDer issDer = decide (xs = ys) := by
            unfold x509SubjectMatchesIssuer; rw [hLN, hIN]
            have hpos : 0 < ln.issuerLen := by omega
            simp only [xs, ys, hLenE] at hpos ⊢
            simp only [hpos, decide_true, beq_self_eq_true, Bool.true_and]
            exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
          rw [hMatchEq] at hQRes
          refine wpRoInd_join_group (fun (rv, ()) mj => mj = m6 ∧
              rv = if decide (xs = ys) then 1#32 else 0#32)
            (fun _ ⟨rv, ⟨⟩⟩ mj h => by
              rcases h with ⟨hmj, rfl⟩; subst mj; exact hUnw _ m6 hm6Reg hQRes)
            fun Jr hJr => ?_
          refine ⟨liCbs.data, load_cbs_data_ro (p := pLI) (by fperm hm6),
            isCbs.data, load_cbs_data_ro (p := pIS) (by fperm hm6),
            liCbs.len, load_cbs_len_ro (p := pLI) (by fperm hm6), ?_⟩
          refine wpRoInd_call_has hEq
            (fun r mv => mv = m6 ∧ r.1 = if xs = ys then 1#64 else 0#64) ?_ ?_
          · dsimp only [bsslCtMemeqSpec, vals, Arg.val]
            exact ⟨xs, ys, hxsL, hysL, hBrXs, hBrYs, rfl, rfl⟩
          · rintro ⟨rc64, ⟨⟩⟩ mv ⟨hmv, hrc⟩; subst mv; subst hrc
            by_cases hxy : xs = ys
            · rw [ite_eq_left hxy]
              exact ⟨fun _ => hJr (1#32, ()) m6 ⟨rfl, by simp [hxy]⟩,
                fun hf => absurd hf (by decide)⟩
            · rw [ite_eq_right hxy]
              exact ⟨fun ht => absurd ht (by decide),
                fun _ => hJr (0#32, ()) m6 ⟨rfl, by simp [hxy]⟩⟩

#assert_std3 bssl_x509_subject_matches_issuer_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
