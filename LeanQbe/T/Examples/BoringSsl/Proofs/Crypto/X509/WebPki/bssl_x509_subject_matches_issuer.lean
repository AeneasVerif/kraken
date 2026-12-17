/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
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
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `bssl_x509_subject_matches_issuer`

Proves `bssl_x509_subject_matches_issuer_wp` against `bsslX509SubjectMatchesIssuerCanonSpec ro`:
parses leaf & issuer certificates via `bssl_x509_parse_cert` and compares `leaf.issuer` against
`issuer.subject` via RFC 5280 §7.1 canonical DN matching (`bssl_x509_name_eq_canon`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private def zeroI64Tail {rs : List Ty} (p : BitVec 64) (off : Nat) (k : Expr Val Cont rs) :
    Nat → Expr Val Cont rs
  | 0 => k
  | n + 1 =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p, Arg.imm (BitVec.ofNat 64 off), ()) } fun q =>
    .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) (zeroI64Tail p (off + 8) k n)

private theorem wpRoInd_zero_i64_at {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {off len : Nat} {H : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hle : off + 8 ≤ len) (hfit : len ≤ 2 ^ 64)
    (hm : (region p len ⋆ H) m)
    (hk : ∀ m', (region p len ⋆ H) m' → (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m') → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (Arg.imm 0#64)
      (Arg.var (p + BitVec.ofNat 64 off)) k) m := by
  have hm1 : (region p off ⋆ region (p + BitVec.ofNat 64 off) 8 ⋆
      region (p + BitVec.ofNat 64 (off + 8)) (len - (off + 8)) ⋆ H) m := by
    have h1 := region_split_eq (a := p) (n := len) (n1 := off) (n2 := len - off) (by omega) hfit
    have h2 := region_split_eq (a := p + BitVec.ofNat 64 off) (n := len - off)
      (n1 := 8) (n2 := len - (off + 8)) (by omega) (by omega)
    rw [ptr_add_ofNat_assoc] at h2; rw [h1, h2] at hm; fperm hm
  obtain ⟨v, hv⟩ := region_to_cell64 (by fperm hm1 :
    (region (p + BitVec.ofNat 64 off) 8 ⋆ (region p off ⋆
      region (p + BitVec.ofNat 64 (off + 8)) (len - (off + 8)) ⋆ H)) m)
  obtain ⟨hs, hm2⟩ := store_cell64 0#64 hv
  refine ⟨hs, hk _ ?_ (fun hd => storeMem_inter_eq_empty_of_disjoint hd hs)
    (fun hn => nullReserved_of_store hn)⟩
  have hm3 := sep_mono (fun _ h => cell_to_region (b := 8) (cell64_eq_cell _ _ ▸ h)) hm2
  have h1 := region_split_eq (a := p) (n := len) (n1 := off) (n2 := len - off) (by omega) hfit
  have h2 := region_split_eq (a := p + BitVec.ofNat 64 off) (n := len - off)
    (n1 := 8) (n2 := len - (off + 8)) (by omega) (by omega)
  rw [ptr_add_ofNat_assoc] at h2; dsimp only [Arg.val]; rw [h1, h2]; fperm hm3

private theorem wpRoInd_zero_i64_tail {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {len : Nat} {H : Mem 64 → Prop} {k : Expr Val Cont rs}
    (n : Nat) (off : Nat) (m : Mem 64) (hle : off + 8 * n ≤ len) (hfit : len ≤ 2 ^ 64)
    (hm : (region p len ⋆ H) m)
    (hk : ∀ m', (region p len ⋆ H) m' → (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m') → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (zeroI64Tail p off k n) m := by
  induction n generalizing off m with
  | zero => exact hk m hm id id
  | succ n ih =>
    dsimp only [zeroI64Tail]
    refine wpRoInd_zero_i64_at (off := off) (by omega) hfit hm fun m1 hm1 hd1 hn1 => ?_
    exact ih (off + 8) m1 (by omega) hm1 fun m2 hm2 hd2 hn2 =>
      hk m2 hm2 (fun hd => hd2 (hd1 hd)) (fun hn => hn2 (hn1 hn))

private theorem wpRoInd_sa_parsed_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64), (region p 200 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m1 ∧
        ∀ off, off < 200 → p + BitVec.ofNat 64 off ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 200) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 200) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 200) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 200 8 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroI64Tail p 8 (body p done) 24)) k) m := by
  refine ⟨⟨by decide, ⟨2, rfl⟩, by decide⟩, fun p bs _ hlen hro_bs m_all hmall done hdone => ?_⟩
  have hA_ro : ∀ ma, bytes p bs ma → ma.inter ro.mem = ∅ := fun ma hma => by
    unfold bytes at hma; subst hma; exact hro_bs
  have hDisj0 : m.inter ro.mem = ∅ → m_all.inter ro.mem = ∅ := fun hdm => by
    obtain ⟨m1, m2, hu, _, rfl, h2⟩ := sep_iff.mp hmall
    rw [← hu]; exact mem_union_inter_empty hdm (hA_ro m2 h2)
  have hOffNe : webPkiNullReserved ro m → ∀ off, off < 200 → p + BitVec.ofNat 64 off ≠ 0#64 := by
    intro hn off hoff hz
    have hmem : (0#64 : BitVec 64) ∈ bs.At p := by
      rw [mem_At_iff]; exact ⟨off, hlen ▸ hoff, hz.symm⟩
    rcases hn with hm0 | hro0
    · obtain ⟨m1, m2, _, hd, rfl, h2⟩ := sep_iff.mp hmall
      exact mem_inter_empty_iff.mp hd 0#64 hm0 (h2 ▸ hmem)
    · exact mem_inter_empty_iff.mp hro_bs 0#64 hmem hro0
  have hm0 : (region p 200 ⋆ H) m_all :=
    bytes_to_region_sep hlen (by have h := sep_subst_eq_l hmall hm; unfold bytes at h; fperm h)
  have h0eq : p = p + BitVec.ofNat 64 0 := by simp
  rw [h0eq]
  refine wpRoInd_zero_i64_at (off := 0) (by decide) (by decide) hm0 fun m1 hm1 hd1 hn1 => ?_
  rw [← h0eq]
  refine wpRoInd_zero_i64_tail 24 8 m1 (by decide) (by decide) hm1 fun m2 hm2 hd2 hn2 => ?_
  exact hbody p m2 hm2 (fun hd => hd2 (hd1 (hDisj0 hd)))
    (fun hn => ⟨hn2 (hn1 (nullReserved_of_sep_eq hn hmall)), hOffNe hn⟩) done
    fun res m_out H' hsep hk =>
      hdone res m_out (let ⟨m', h1, h2⟩ := sep_exists_split hsep; ⟨m', h1, hk m' h2⟩)

private theorem parsed_At_is_region (rec : BSSL_X509_PARSED) (p : BitVec 64) {m : Mem 64}
    (h : Eq (rec.At p) m) : region p 200 m :=
  ⟨rec.toBytes, rec.toBytes_length, h.symm⟩

private theorem parsed_At_to_region {rec : BSSL_X509_PARSED} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (rec.At p) ⋆ R) m) : (region p 200 ⋆ R) m :=
  sep_mono (fun _ h => parsed_At_is_region rec p h) hm

private theorem parsed_region_same_dom {rec : BSSL_X509_PARSED} {p : BitVec 64} {m1 m2 : Mem 64}
    (h1 : region p 200 m1) (h2 : Eq (rec.At p) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom h1 (parsed_At_is_region rec p h2)

private theorem parsed_issuer_cbs_sep {rec : BSSL_X509_PARSED} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (rec.At p) ⋆ R) m) :
    ∃ R', (Eq (rec.issuer.At (p + 32#64)) ⋆ R') m := by
  have h := ram_slice (p := p) (bs := rec.toBytes) ⟨R, hm⟩ (off := 32) (len := 16)
    (by rw [rec.toBytes_length]; decide) (by rw [rec.toBytes_length]; decide)
  rw [rec.slice_issuer] at h; exact h

private theorem parsed_subject_cbs_sep {rec : BSSL_X509_PARSED} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (rec.At p) ⋆ R) m) :
    ∃ R', (Eq (rec.subject.At (p + 48#64)) ⋆ R') m := by
  have h := ram_slice (p := p) (bs := rec.toBytes) ⟨R, hm⟩ (off := 48) (len := 16)
    (by rw [rec.toBytes_length]; decide) (by rw [rec.toBytes_length]; decide)
  rw [rec.slice_subject] at h; exact h

private theorem load_parsed_issuer_len_ro {ro : RoState} {rec : BSSL_X509_PARSED} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (rec.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (p + 40#64) = some rec.issuer.len := by
  obtain ⟨R', hm'⟩ := parsed_issuer_cbs_sep hm
  have h := load_cbs_len_ro (ro := ro) hm'
  rwa [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 by decide] at h

private theorem load_parsed_subject_len_ro {ro : RoState} {rec : BSSL_X509_PARSED} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (rec.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (p + 56#64) = some rec.subject.len := by
  obtain ⟨R', hm'⟩ := parsed_subject_cbs_sep hm
  have h := load_cbs_len_ro (ro := ro) hm'
  rwa [BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = 56#64 by decide] at h

private theorem parseX509CertWebPki_of_lt16 {bs : List UInt8} (hlt : bs.length < 16) :
    parseX509CertWebPki bs = none := by
  unfold parseX509CertWebPki; simp [hlt]

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_subject_matches_issuer`. -/
public theorem bssl_x509_subject_matches_issuer_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hParse : Γ.Has "bssl_x509_parse_cert" (bsslX509ParseCertSpec ro))
    (hNameEq : Γ.Has "bssl_x509_name_eq_canon" (bsslX509NameEqCanonSpec ro)) :
    ∀ a m Q X, bsslX509SubjectMatchesIssuerCanonSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_subject_matches_issuer_body a m Q X := by
  rintro ⟨leafPtr, leafLen, issPtr, issLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_subject_matches_issuer_body
  dsimp only [bsslX509SubjectMatchesIssuerCanonSpec] at hspec
  refine wpRoInd_sa_parsed_zero (H := Eq m) rfl fun pL m1 hm1 hDisj1 hNull1 dL hdL => ?_
  refine wpRoInd_sa_parsed_zero (H := Eq m1) rfl fun pI m2 hm2 hDisj2 hNull2 dI hdI => ?_
  have hm2R : (region pL 200 ⋆ region pI 200 ⋆ Eq m) m2 := by
    have h1 := sep_subst_eq_l (by fperm hm2) hm1; fperm h1
  have hDisj2All : m.inter ro.mem = ∅ → m2.inter ro.mem = ∅ := fun h => hDisj2 (hDisj1 h)
  have hUnw : ∀ (rc : BitVec 32) (m_out : Mem 64),
      (region pL 200 ⋆ region pI 200 ⋆ Eq m) m_out → Q (rc, ()) m → dI (rc, ()) m_out :=
    fun rc m_out hmO hQrc =>
      hdI (rc, ()) m_out (region pL 200 ⋆ Eq m) (by fperm hmO) fun _ u1 =>
      hdL (rc, ()) _ (Eq m) (by fperm u1) fun _ heq => heq ▸ hQrc
  by_cases hL0 : leafPtr = 0#64
  · subst hL0; rw [ite_eq_left rfl] at hspec
    refine wpRoInd_call_has hParse (fun r m' => r.1 = 0#32 ∧ m' = m2) ?_ ?_
    · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
      rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      exact wpRoInd_jnz_ne0_0 (hUnw 0#32 m2 hm2R hspec)
  rw [ite_eq_right hL0] at hspec
  obtain ⟨hNull0, hDisj0, leafDer, hLLen, hLNW, hLBr, hLMatch⟩ := hspec
  obtain ⟨hNull1', hLOffNe⟩ := hNull1 hNull0
  obtain ⟨hNull2', hIOffNe⟩ := hNull2 hNull1'
  have hpLNe : pL ≠ 0#64 := by simpa using hLOffNe 0 (by decide)
  have hpINe : pI ≠ 0#64 := by simpa using hIOffNe 0 (by decide)
  have hLfb2 := fbr_of_br_eq hLBr hDisj2All
  by_cases hL16 : leafLen.ult 16#64 = true
  · have hLt16 : leafDer.length < 16 := by
      simp only [BitVec.ult, show (16#64 : BitVec 64).toNat = 16 from rfl,
        decide_eq_true_eq] at hL16; omega
    rw [parseX509CertWebPki_of_lt16 hLt16] at hLMatch
    refine wpRoInd_call_has hParse (fun r m' => r.1 = 0#32 ∧ m' = m2) ?_ ?_
    · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
      rw [ite_eq_left (Or.inr (Or.inr hL16))]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      exact wpRoInd_jnz_ne0_0 (hUnw 0#32 m2 hm2R hLMatch)
  cases hLP : parseX509CertWebPki leafDer with
  | none =>
    rw [hLP] at hLMatch
    refine wpRoInd_call_has hParse (fun r m' => r.1 = 0#32 ∧
        (region pL 200 ⋆ region pI 200 ⋆ Eq m) m') ?_ ?_
    · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h
                           · exact hL0 h
                           · exact hpLNe h
                           · exact hL16 h)]
      refine ⟨hNull2', hDisj2All hDisj0, hLOffNe, leafDer, region pI 200 ⋆ Eq m, hLLen, hLNW,
        by fperm hm2R, frameBytesReadable_weaken_R hLfb2 fun _ hmr =>
          ⟨region pI 200, by fperm hmr⟩, ?_⟩
      rw [hLP]; exact fun _ hm' => ⟨rfl, by fperm hm'⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      exact wpRoInd_jnz_ne0_0 (hUnw 0#32 m' hm' hLMatch)
  | some lp =>
    rw [hLP] at hLMatch
    obtain ⟨mR2, hm2Split, hR2⟩ := sep_exists_split
      (by fperm hm2R : ((region pI 200 ⋆ Eq m) ⋆ region pL 200) m2)
    have hm2Eq : (region pL 200 ⋆ Eq mR2) m2 := by fperm hm2Split
    refine wpRoInd_call_has hParse (fun r m3 => r.1 = 1#32 ∧ ∃ recL : BSSL_X509_PARSED,
        ParsedCertMatches leafPtr leafDer recL lp ∧ (Eq (recL.At pL) ⋆ Eq mR2) m3) ?_ ?_
    · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h
                           · exact hL0 h
                           · exact hpLNe h
                           · exact hL16 h)]
      refine ⟨hNull2', hDisj2All hDisj0, hLOffNe, leafDer, Eq mR2, hLLen, hLNW, hm2Eq,
        frameBytesReadable_weaken_R hLfb2 fun mr hmr => by
          subst hmr; exact ⟨region pI 200, by fperm hR2⟩, ?_⟩
      rw [hLP]; exact fun _ ⟨recL, hM, hm3⟩ => ⟨rfl, recL, hM, hm3⟩
    · rintro ⟨rc, ⟨⟩⟩ m3 ⟨hr, recL, hML, hm3Eq⟩; subst hr
      refine wpRoInd_jnz_ne0_1 ?_
      have hdom3 : ∀ a, a ∈ m2 ↔ a ∈ m3 :=
        sep_eq_same_dom (fun _ _ => parsed_region_same_dom) hm2Eq hm3Eq
      have hm3 : (Eq (recL.At pL) ⋆ region pI 200 ⋆ Eq m) m3 := by
        have h := sep_subst_eq_l (by fperm hm3Eq) hR2; fperm h
      have hNull3 := nullReserved_of_same_dom hdom3 hNull2'
      have hDisj3All : m.inter ro.mem = ∅ → m3.inter ro.mem = ∅ := fun h =>
        mem_inter_ro_of_same_dom hdom3 (hDisj2All h)
      by_cases hI0 : issPtr = 0#64
      · subst hI0; rw [ite_eq_left rfl] at hLMatch
        refine wpRoInd_call_has hParse (fun r m' => r.1 = 0#32 ∧ m' = m3) ?_ ?_
        · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
          rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩
        · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
          exact wpRoInd_jnz_ne0_0 (hUnw 0#32 m3
            (by have r := parsed_At_to_region (by fperm hm3); fperm r) hLMatch)
      rw [ite_eq_right hI0] at hLMatch
      obtain ⟨issDer, hILen, hINW, hIBr, hQRes⟩ := hLMatch
      have hIfb3 := fbr_of_br_eq hIBr hDisj3All
      by_cases hI16 : issLen.ult 16#64 = true
      · have hLt16 : issDer.length < 16 := by
          simp only [BitVec.ult, show (16#64 : BitVec 64).toNat = 16 from rfl,
            decide_eq_true_eq] at hI16; omega
        have hResF : x509SubjectMatchesIssuerCanon leafDer issDer = false := by
          unfold x509SubjectMatchesIssuerCanon; rw [hLP, parseX509CertWebPki_of_lt16 hLt16]
        rw [hResF] at hQRes
        refine wpRoInd_call_has hParse (fun r m' => r.1 = 0#32 ∧ m' = m3) ?_ ?_
        · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
          rw [ite_eq_left (Or.inr (Or.inr hI16))]; exact ⟨rfl, rfl⟩
        · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
          exact wpRoInd_jnz_ne0_0 (hUnw 0#32 m3
            (by have r := parsed_At_to_region (by fperm hm3); fperm r) hQRes)
      cases hIP : parseX509CertWebPki issDer with
      | none =>
        have hResF : x509SubjectMatchesIssuerCanon leafDer issDer = false := by
          unfold x509SubjectMatchesIssuerCanon; rw [hLP, hIP]
        rw [hResF] at hQRes
        refine wpRoInd_call_has hParse (fun r m' => r.1 = 0#32 ∧
            (region pL 200 ⋆ region pI 200 ⋆ Eq m) m') ?_ ?_
        · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
          rw [ite_eq_right (by intro h; rcases h with h | h | h
                               · exact hI0 h
                               · exact hpINe h
                               · exact hI16 h)]
          refine ⟨hNull3, hDisj3All hDisj0, hIOffNe, issDer, Eq (recL.At pL) ⋆ Eq m, hILen, hINW,
            by fperm hm3, frameBytesReadable_weaken_R hIfb3 fun _ hmr =>
              ⟨Eq (recL.At pL), by fperm hmr⟩, ?_⟩
          rw [hIP]; intro m' hm'
          exact ⟨rfl, by have r := parsed_At_to_region (p := pL) (by fperm hm'); fperm r⟩
        · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
          exact wpRoInd_jnz_ne0_0 (hUnw 0#32 m' hm' hQRes)
      | some ip =>
        obtain ⟨mR3, hm3Split, hR3⟩ := sep_exists_split
          (by fperm hm3 : ((Eq (recL.At pL) ⋆ Eq m) ⋆ region pI 200) m3)
        have hm3Eq : (region pI 200 ⋆ Eq mR3) m3 := by fperm hm3Split
        refine wpRoInd_call_has hParse (fun r m4 => r.1 = 1#32 ∧ ∃ recI : BSSL_X509_PARSED,
            ParsedCertMatches issPtr issDer recI ip ∧ (Eq (recI.At pI) ⋆ Eq mR3) m4) ?_ ?_
        · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
          rw [ite_eq_right (by intro h; rcases h with h | h | h
                               · exact hI0 h
                               · exact hpINe h
                               · exact hI16 h)]
          refine ⟨hNull3, hDisj3All hDisj0, hIOffNe, issDer, Eq mR3, hILen, hINW, hm3Eq,
            frameBytesReadable_weaken_R hIfb3 fun mr hmr => by
              subst hmr; exact ⟨Eq (recL.At pL), by fperm hR3⟩, ?_⟩
          rw [hIP]; exact fun _ ⟨recI, hM, hm4⟩ => ⟨rfl, recI, hM, hm4⟩
        · rintro ⟨rc, ⟨⟩⟩ m4 ⟨hr, recI, hMI, hm4Eq⟩; subst hr
          refine wpRoInd_jnz_ne0_1 ?_
          have hdom4 : ∀ a, a ∈ m3 ↔ a ∈ m4 :=
            sep_eq_same_dom (fun _ _ => parsed_region_same_dom) hm3Eq hm4Eq
          have hm4 : (Eq (recL.At pL) ⋆ Eq (recI.At pI) ⋆ Eq m) m4 := by
            have h := sep_subst_eq_l (by fperm hm4Eq) hR3; fperm h
          have hm4Reg : (region pL 200 ⋆ region pI 200 ⋆ Eq m) m4 := by
            have r1 := parsed_At_to_region (p := pL) (by fperm hm4)
            have r2 := parsed_At_to_region (p := pI) (by fperm r1); fperm r2
          have hNull4 := nullReserved_of_same_dom hdom4 hNull3
          have hDisj4All : m.inter ro.mem = ∅ → m4.inter ro.mem = ∅ := fun h =>
            mem_inter_ro_of_same_dom hdom4 (hDisj3All h)
          obtain ⟨issOff, _, hLIssB, hLIssD, hLIssL, hLIssEq, _⟩ :=
            hML.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          obtain ⟨_, subjOff, _, _, _, _, hISubB, hISubD, hISubL, hISubEq⟩ :=
            hMI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hLIssLt : lp.issuer.length < 2 ^ 64 := by have := leafLen.isLt; omega
          have hISubLt : ip.subject.length < 2 ^ 64 := by have := issLen.isLt; omega
          refine ⟨recL.issuer.len, load_parsed_issuer_len_ro (p := pL) (by fperm hm4), ?_⟩
          by_cases hLZero : lp.issuer.isEmpty = true
          · have hLen0 : lp.issuer.length = 0 := List.isEmpty_iff_length_eq_zero.mp hLZero
            have hEq0 : (recL.issuer.len == 0#64) = true := by simp [hLIssL, hLen0]
            have hResF : x509SubjectMatchesIssuerCanon leafDer issDer = false := by
              unfold x509SubjectMatchesIssuerCanon; rw [hLP, hIP]; simp [hLZero]
            rw [hResF] at hQRes
            exact ⟨fun _ => hUnw 0#32 m4 hm4Reg hQRes,
              fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
          have hLPos : lp.issuer.length ≠ 0 := fun h0 =>
            hLZero (List.isEmpty_iff_length_eq_zero.mpr h0)
          have hLNe0 : (recL.issuer.len == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            simp [hLIssL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLIssLt] at this
            exact hLPos (by simp [this])
          refine ⟨fun ht => absurd (hLNe0.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨recI.subject.len, load_parsed_subject_len_ro (p := pI) (by fperm hm4), ?_⟩
          by_cases hIZero : ip.subject.isEmpty = true
          · have hLen0 : ip.subject.length = 0 := List.isEmpty_iff_length_eq_zero.mp hIZero
            have hEq0 : (recI.subject.len == 0#64) = true := by simp [hISubL, hLen0]
            have hResF : x509SubjectMatchesIssuerCanon leafDer issDer = false := by
              unfold x509SubjectMatchesIssuerCanon; rw [hLP, hIP]; simp [hIZero]
            rw [hResF] at hQRes
            exact ⟨fun _ => hUnw 0#32 m4 hm4Reg hQRes,
              fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
          have hIPos : ip.subject.length ≠ 0 := fun h0 =>
            hIZero (List.isEmpty_iff_length_eq_zero.mpr h0)
          have hINe0 : (recI.subject.len == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            simp [hISubL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hISubLt] at this
            exact hIPos (by simp [this])
          refine ⟨fun ht => absurd (hINe0.symm.trans ht) (by decide), fun _ => ?_⟩
          have hResEq : x509SubjectMatchesIssuerCanon leafDer issDer =
              namesMatchCanon lp.issuer ip.subject := by
            unfold x509SubjectMatchesIssuerCanon; rw [hLP, hIP]
            simp [Bool.eq_false_iff.mpr hLZero, Bool.eq_false_iff.mpr hIZero]
          rw [hResEq] at hQRes
          obtain ⟨Ra, hRa⟩ := parsed_issuer_cbs_sep (p := pL) (by fperm hm4)
          obtain ⟨Rb, hRb⟩ := parsed_subject_cbs_sep (p := pI) (by fperm hm4)
          have hBrA : BytesReadable ro m4 recL.issuer.data lp.issuer := by
            rw [hLIssD, ← hLIssEq]
            exact bytesReadable_slice (bytesReadable_of_frame (by fperm hm4 : (_ ⋆ Eq m) m4)
              (fbr_of_br_eq hLBr hDisj4All)) hLIssB (by have := leafLen.isLt; omega)
          have hBrB : BytesReadable ro m4 recI.subject.data ip.subject := by
            rw [hISubD, ← hISubEq]
            exact bytesReadable_slice (bytesReadable_of_frame (by fperm hm4 : (_ ⋆ Eq m) m4)
              (fbr_of_br_eq hIBr hDisj4All)) hISubB (by have := issLen.isLt; omega)
          refine wpRoInd_call_has hNameEq (fun r mv => mv = m4 ∧
              r.1 = if namesMatchCanon lp.issuer ip.subject then 1#32 else 0#32) ?_ ?_
          · dsimp only [bsslX509NameEqCanonSpec, vals, Arg.val]
            rw [ite_eq_right (by intro h; rcases h with h | h
                                 · exact hLOffNe 32 (by decide) h
                                 · exact hIOffNe 48 (by decide) h)]
            refine ⟨hNull4, recL.issuer, recI.subject, Ra, Rb, lp.issuer, ip.subject, hRa, hRb,
              by simp [hLIssL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLIssLt],
              by simp [hISubL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hISubLt],
              fun _ => hLIssD ▸ ptr_add_ne_zero hL0 hLNW (by omega),
              hLIssD ▸ ptr_add_no_wrap hLNW hLIssB,
              fun _ => hISubD ▸ ptr_add_ne_zero hI0 hINW (by omega),
              hISubD ▸ ptr_add_no_wrap hINW hISubB, hBrA, hBrB, rfl, rfl⟩
          · rintro ⟨rc, ⟨⟩⟩ mv ⟨hmv, hrc⟩; subst mv; subst hrc
            exact hUnw _ m4 hm4Reg hQRes

#assert_std3 bssl_x509_subject_matches_issuer_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
