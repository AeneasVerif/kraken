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
# FrameCalc V2.9 WP Proof for `bssl_x509_san_matches_host`

Proves `bssl_x509_san_matches_host_wp` against `bsslX509SanMatchesHostSpec ro`:
classifies target host as IPv4, bracketed `[IPv6]`, bare `IPv6`, or DNS hostname and scans
parsed DER `GeneralNames` with zero CN fallback matching `Ref.WebPki.sanMatchesHost`.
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem parseIpv4Asc_length {bs v4 : List UInt8} (h : parseIpv4Asc bs = some v4) :
    v4.length = 4 := by
  unfold parseIpv4Asc at h
  by_cases hb : (decide (bs.length < 7) || decide (bs.length > 15)) = true
  · simp only [hb, ↓reduceIte] at h; cases h
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
  cases hs : splitByteAux 0x2e bs [] with
  | nil => simp only [hs] at h; cases h
  | cons p0 r0 =>
    cases r0 with
    | nil => simp only [hs] at h; cases h
    | cons p1 r1 =>
      cases r1 with
      | nil => simp only [hs] at h; cases h
      | cons p2 r2 =>
        cases r2 with
        | nil => simp only [hs] at h; cases h
        | cons p3 r3 =>
          cases r3 with
          | cons _ _ => simp only [hs] at h; cases h
          | nil =>
            simp only [hs] at h
            cases h0 : parseIpv4Octet p0 <;> simp only [h0] at h <;> try cases h
            cases h1 : parseIpv4Octet p1 <;> simp only [h1] at h <;> try cases h
            cases h2 : parseIpv4Octet p2 <;> simp only [h2] at h <;> try cases h
            cases h3 : parseIpv4Octet p3 <;> simp only [h3] at h <;> try cases h
            rfl

private theorem parseIpv4Asc_of_bad_len {bs : List UInt8}
    (h : bs.length < 7 ∨ 15 < bs.length) : parseIpv4Asc bs = none := by
  unfold parseIpv4Asc
  have hb : (decide (bs.length < 7) || decide (bs.length > 15)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]; exact h
  simp [hb]

private theorem parseIpv6Asc_length {bs v16 : List UInt8} (h : parseIpv6Asc bs = some v16) :
    v16.length = 16 := by
  unfold parseIpv6Asc at h
  by_cases hb : (decide (bs.length < 2) || decide (bs.length > 45)) = true
  · simp only [hb, ↓reduceIte] at h; cases h
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
  cases hs : splitDoubleColonAux bs.length bs [] with
  | none => simp only [hs] at h; cases h
  | some opt =>
    cases opt with
    | none =>
      simp only [hs] at h
      by_cases hc : (bs.getD 0 0 == 0x3a || bs.getLast? == some 0x3a) = true
      · simp only [hc, ↓reduceIte] at h; cases h
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : parseIpv6Side (splitByteAux 0x3a bs []) true with
      | none => simp only [hp] at h; cases h
      | some out =>
        simp only [hp] at h
        by_cases h16 : (out.length == 16) = true
        · simp only [h16, ↓reduceIte, Option.some.injEq] at h; subst h; exact beq_iff_eq.mp h16
        · simp only [h16, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩; simp only [hs] at h
      by_cases hc : ((!lhs.isEmpty && (lhs.getD 0 0 == 0x3a || lhs.getLast? == some 0x3a)) ||
          (!rhs.isEmpty && (rhs.getD 0 0 == 0x3a || rhs.getLast? == some 0x3a))) = true
      · simp only [hc, ↓reduceIte] at h; cases h
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hl : (if lhs.isEmpty then some []
          else parseIpv6Side (splitByteAux 0x3a lhs []) false) with
      | none => simp only [hl] at h; cases h
      | some lb =>
        simp only [hl] at h
        cases hr : (if rhs.isEmpty then some []
            else parseIpv6Side (splitByteAux 0x3a rhs []) true) with
        | none => simp only [hr] at h; cases h
        | some rb =>
          simp only [hr] at h
          by_cases hlt : decide (lb.length + rb.length < 16) = true
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
            simp only [decide_eq_true_eq] at hlt
            simp; omega
          · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem parseIpv6Asc_of_bad_len {bs : List UInt8}
    (h : bs.length < 2 ∨ 45 < bs.length) : parseIpv6Asc bs = none := by
  unfold parseIpv6Asc
  have hb : (decide (bs.length < 2) || decide (bs.length > 45)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]; exact h
  simp [hb]

private theorem splitDoubleColonAux_head_lbracket :
    ∀ (fuel : Nat) (xs acc lhs rhs : List UInt8),
      (acc ≠ [] → acc.getLast? = some 0x5b) →
      (acc = [] → xs.head? = some 0x5b) →
      splitDoubleColonAux fuel xs acc = some (some (lhs, rhs)) →
      lhs.head? = some 0x5b
  | 0, _, _, _, _, _, _, h => by simp [splitDoubleColonAux] at h
  | fuel + 1, [], _, _, _, _, _, h => by simp [splitDoubleColonAux] at h
  | fuel + 1, [_], _, _, _, _, _, h => by simp [splitDoubleColonAux] at h
  | fuel + 1, b0 :: b1 :: rest, acc, lhs, rhs, hacc, hxs, h => by
    by_cases h3a : b0 = 0x3a ∧ b1 = 0x3a
    · rcases h3a with ⟨rfl, rfl⟩
      have hne : acc ≠ [] := by intro h0; have := hxs h0; simp at this
      have hlast := hacc hne
      cases rest with
      | nil =>
        unfold splitDoubleColonAux at h
        cases hRec : splitDoubleColonAux fuel [] [] with
        | none => simp only [hRec] at h; cases h
        | some opt =>
          cases opt with
          | some _ => simp only [hRec] at h; cases h
          | none =>
            simp only [hRec, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1, List.head?_reverse]; exact hlast
      | cons b2 rest2 =>
        by_cases hb2 : b2 = 0x3a
        · subst hb2; simp [splitDoubleColonAux] at h
        · have hStep : splitDoubleColonAux (fuel + 1) (0x3a :: 0x3a :: b2 :: rest2) acc =
              match splitDoubleColonAux fuel (b2 :: rest2) [] with
              | some none => some (some (acc.reverse, b2 :: rest2))
              | _ => none := by
            rw [splitDoubleColonAux]
            · rfl
            · intro _ heq; exact hb2 (List.cons.inj heq).1
          rw [hStep] at h
          cases hRec : splitDoubleColonAux fuel (b2 :: rest2) [] with
          | none => simp only [hRec] at h; cases h
          | some opt =>
            cases opt with
            | some _ => simp only [hRec] at h; cases h
            | none =>
              simp only [hRec, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1, List.head?_reverse]; exact hlast
    · have hStep : splitDoubleColonAux (fuel + 1) (b0 :: b1 :: rest) acc =
          splitDoubleColonAux fuel (b1 :: rest) (b0 :: acc) := by
        rw [splitDoubleColonAux]
        · intro hc; cases hc
        · intro _ hb0 h1; exact h3a ⟨hb0, (List.cons.inj h1).1⟩
      rw [hStep] at h
      refine splitDoubleColonAux_head_lbracket fuel (b1 :: rest) (b0 :: acc) lhs rhs ?_ ?_ h
      · intro _
        cases acc with
        | nil => have := hxs rfl; simp only [List.head?_cons, Option.some.injEq] at this
                 subst this; rfl
        | cons a as => simpa [List.getLast?_cons_cons] using hacc (by simp)
      · intro hc; cases hc

private theorem splitByteAux_head_lbracket (sep : UInt8) (hsep : sep ≠ 0x5b) :
    ∀ (xs acc : List UInt8),
      (acc ≠ [] → acc.getLast? = some 0x5b) →
      (acc = [] → xs.head? = some 0x5b) →
      ∃ tok tl, splitByteAux sep xs acc = tok :: tl ∧ tok.head? = some 0x5b
  | [], acc, hacc, hxs => by
    have hne : acc ≠ [] := by intro h0; have := hxs h0; simp at this
    refine ⟨acc.reverse, [], rfl, ?_⟩
    rw [List.head?_reverse]; exact hacc hne
  | b :: rest, acc, hacc, hxs => by
    unfold splitByteAux
    by_cases hb : b = sep
    · subst hb
      have hne : acc ≠ [] := by
        intro h0; have := hxs h0; simp only [List.head?_cons, Option.some.injEq] at this
        exact hsep this
      refine ⟨acc.reverse, splitByteAux b rest [], by simp, ?_⟩
      rw [List.head?_reverse]; exact hacc hne
    · have hbf : (b == sep) = false := beq_eq_false_iff_ne.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      refine splitByteAux_head_lbracket sep hsep rest (b :: acc) ?_ (fun hc => by cases hc)
      intro _
      cases acc with
      | nil => have := hxs rfl; simp only [List.head?_cons, Option.some.injEq] at this
               subst this; rfl
      | cons a as => simpa [List.getLast?_cons_cons] using hacc (by simp)

private theorem parseIpv6Asc_of_head_lbracket {bs : List UInt8} (hb : bs.getD 0 0 = 0x5b) :
    parseIpv6Asc bs = none := by
  cases bs with
  | nil => simp at hb
  | cons b0 rest =>
    have hb0 : b0 = 0x5b := by simpa using hb
    subst hb0
    have hTokBad : ∀ tok : List UInt8, tok.head? = some 0x5b →
        parseHexU16 tok = none ∧ parseIpv4Asc tok = none := by
      intro tok ht
      cases tok with
      | nil => simp at ht
      | cons c cs =>
        simp only [List.head?_cons, Option.some.injEq] at ht; subst ht
        constructor
        · unfold parseHexU16
          by_cases h1 : ((0x5b :: cs).isEmpty || decide ((0x5b :: cs).length > 4)) = true
          · simp only [h1, ↓reduceIte]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.foldlM_cons]
            have hhd : hexDigitVal? 0x5b = none := by decide
            simp [hhd]
        · unfold parseIpv4Asc
          by_cases h1 : (decide ((0x5b :: cs).length < 7) ||
              decide ((0x5b :: cs).length > 15)) = true
          · simp only [h1, ↓reduceIte]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨p0, tl, hsp, hp0⟩ :=
              splitByteAux_head_lbracket 0x2e (by decide) (0x5b :: cs) []
                (fun h => absurd rfl h) (fun _ => rfl)
            rw [hsp]
            have ho0 : parseIpv4Octet p0 = none := by
              cases p0 with
              | nil => simp at hp0
              | cons d ds =>
                simp only [List.head?_cons, Option.some.injEq] at hp0; subst hp0
                unfold parseIpv4Octet
                have ha : isAsciiDigit 0x5b = false := by decide
                simp [ha]
            rcases tl with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [ho0]
    have hSideBad : ∀ (tok : List UInt8) (tl : List (List UInt8)) (av : Bool),
        tok.head? = some 0x5b → parseIpv6Side (tok :: tl) av = none := by
      intro tok tl av ht
      obtain ⟨hHex, hV4⟩ := hTokBad tok ht
      cases tl with
      | nil =>
        unfold parseIpv6Side
        by_cases hd : tok.contains 0x2e = true
        · cases av <;> simp only [hd, ↓reduceIte, Bool.false_eq_true, hV4]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte, hHex]
      | cons t2 ts =>
        unfold parseIpv6Side
        by_cases hd : tok.contains 0x2e = true
        · simp only [hd, ↓reduceIte]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte, hHex]
    unfold parseIpv6Asc
    by_cases hl : (decide ((0x5b :: rest).length < 2) ||
        decide ((0x5b :: rest).length > 45)) = true
    · simp only [hl, ↓reduceIte]
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    cases hs : splitDoubleColonAux (0x5b :: rest).length (0x5b :: rest) [] with
    | none => rfl
    | some opt =>
      cases opt with
      | none =>
        dsimp only
        by_cases hc : ((0x5b :: rest).getD 0 0 == 0x3a ||
            (0x5b :: rest).getLast? == some 0x3a) = true
        · simp only [hc, ↓reduceIte]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨tok, tl, hsp, ht⟩ :=
            splitByteAux_head_lbracket 0x3a (by decide) (0x5b :: rest) []
              (fun h => absurd rfl h) (fun _ => rfl)
          rw [hsp, hSideBad tok tl true ht]
      | some lr =>
        rcases lr with ⟨lhs, rhs⟩; dsimp only
        have hlh : lhs.head? = some 0x5b :=
          splitDoubleColonAux_head_lbracket (0x5b :: rest).length (0x5b :: rest) [] lhs rhs
            (fun h => absurd rfl h) (fun _ => rfl) hs
        have hlne : lhs.isEmpty = false := by cases lhs <;> simp at hlh ⊢
        by_cases hc : ((!lhs.isEmpty && (lhs.getD 0 0 == 0x3a || lhs.getLast? == some 0x3a)) ||
            (!rhs.isEmpty && (rhs.getD 0 0 == 0x3a || rhs.getLast? == some 0x3a))) = true
        · simp only [hc, ↓reduceIte]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          simp only [hlne, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨tok, tl, hsp, ht⟩ :=
            splitByteAux_head_lbracket 0x3a (by decide) lhs []
              (fun h => absurd rfl h) (fun _ => hlh)
          rw [hsp, hSideBad tok tl false ht]

private theorem matchDnsRfc6125_of_bad_len {pat host : List UInt8}
    (h : pat.length = 0 ∨ host.length = 0 ∨ 255 < pat.length ∨ 255 < host.length) :
    matchDnsRfc6125 pat host = false := by
  unfold matchDnsRfc6125
  have hb : (pat.isEmpty || host.isEmpty || decide (pat.length > 255) ||
      decide (host.length > 255)) = true := by
    simp only [Bool.or_eq_true, List.isEmpty_iff_length_eq_zero, decide_eq_true_eq, gt_iff_lt]
    rcases h with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  simp [hb]

private theorem wpRoInd_sa_buf16_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64), (region p 16 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 16) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 16) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 16 1 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
          fun q => .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) (body p done))) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨16, rfl⟩, by decide⟩
    fun p m1 hm1 hDisj1 _ hNull1 _ done hdone => ?_
  obtain ⟨c0, hm1c⟩ := region_to_cbs_At hm1
  rw [cbs_At_eq_sep] at hm1c
  obtain ⟨hs1, hm2⟩ := store_cell64 0#64
    (by fperm hm1c : (cell64 p c0.data ⋆ (cell64 (p + 8#64) c0.len ⋆ H)) m1)
  refine ⟨hs1, ?_⟩
  obtain ⟨hs2, hm3⟩ := store_cell64 0#64
    (by fperm hm2 : (cell64 (p + 8#64) c0.len ⋆ (cell64 p 0#64 ⋆ H)) _)
  refine ⟨hs2, ?_⟩
  have hm3r : (region p 16 ⋆ H)
      (storeMem (storeMem m1 i64 p 0#64) i64 (p + 8#64) 0#64) :=
    cbs_At_to_region (cbs := ⟨0#64, 0#64⟩) (p := p) (by rw [cbs_At_eq_sep]; fperm hm3)
  exact hbody p _ hm3r
    (fun hd => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (hDisj1 hd) hs1) hs2)
    (fun hn => let ⟨hn1, hp⟩ := hNull1 hn
      ⟨nullReserved_of_store (nullReserved_of_store hn1), hp (by decide)⟩)
    done hdone

private theorem pop_region_same_dom {p : BitVec 64} {n : Nat} {H : Mem 64 → Prop}
    {m0 m1 m2 : Mem 64} (hPush : (region p n ⋆ Eq m0) m1)
    (hPop : (H ⋆ region p n) m2) (hdom : ∀ a, a ∈ m1 ↔ a ∈ m2) :
    ((fun m' => H m' ∧ ∀ a, a ∈ m0 ↔ a ∈ m') ⋆ region p n) m2 := by
  obtain ⟨r1, m0', hu1, hd1, hr1, rfl⟩ := sep_iff.mp hPush
  obtain ⟨mH, r2, hu2, hd2, hH, hr2⟩ := sep_iff.mp hPop
  refine sep_iff.mpr ⟨mH, r2, hu2, hd2, ⟨hH, fun a => ?_⟩, hr2⟩
  have hrDom := region_same_dom hr1 hr2 a
  have h1a : a ∈ m1 ↔ a ∈ r1 ∨ a ∈ m0 := by
    rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  have h2a : a ∈ m2 ↔ a ∈ mH ∨ a ∈ r2 := by
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  have hnd1 := mem_inter_empty_iff.mp hd1 a
  have hnd2 := mem_inter_empty_iff.mp hd2 a
  constructor
  · intro ha
    have hnr1 : a ∉ r1 := fun hr => hnd1 hr ha
    have hnr2 : a ∉ r2 := fun hr => hnr1 (hrDom.mpr hr)
    rcases h2a.mp ((hdom a).mp (h1a.mpr (Or.inr ha))) with h | h
    · exact h
    · exact absurd h hnr2
  · intro ha
    have hnr2 : a ∉ r2 := fun hr => hnd2 ha hr
    have hnr1 : a ∉ r1 := fun hr => hnr2 (hrDom.mp hr)
    rcases h1a.mp ((hdom a).mpr (h2a.mpr (Or.inl ha))) with h | h
    · exact absurd h hnr1
    · exact h

/-- Pure helper: match one `GeneralName` against optional target IP or DNS hostname. -/
private def gnMatchesTarget (hostIp? : Option (List UInt8)) (hostBs : List UInt8) :
    GeneralName → Bool
  | .ipAddress octs => match hostIp? with | some ip => octs == ip | none => false
  | .dnsName pat => match hostIp? with | some _ => false | none => matchDnsRfc6125 pat hostBs
  | _ => false

private theorem sanMatchesHost_eq_any {sans : List GeneralName} {hostBs : List UInt8}
    (hne : hostBs.isEmpty = false)
    (hostIp? : Option (List UInt8))
    (hIpDef : hostIp? =
      match parseIpv4Asc hostBs with
      | some v4 => some v4
      | none =>
        if decide (hostBs.length ≥ 4) && hostBs.getD 0 0 == 0x5b &&
           hostBs.getLast? == some 0x5d then
          parseIpv6Asc ((hostBs.drop 1).take (hostBs.length - 2))
        else parseIpv6Asc hostBs)
    (hIpLen : ∀ ip, hostIp? = some ip → ip.length = 4 ∨ ip.length = 16) :
    sanMatchesHost sans hostBs = sans.any (gnMatchesTarget hostIp? hostBs) := by
  simp only [sanMatchesHost, hne, Bool.false_eq_true, ↓reduceIte]
  cases h4 : parseIpv4Asc hostBs with
  | some v4 =>
    have hIp : hostIp? = some v4 := by rw [hIpDef, h4]
    rw [hIp]; dsimp only; unfold sanMatchesIp
    have h416 : (v4.length == 4 || v4.length == 16) = true := by
      rcases hIpLen v4 hIp with h | h <;> simp [h]
    rw [h416, Bool.true_and]; congr 1; funext gn; cases gn <;> rfl
  | none =>
    dsimp only
    have hIp : hostIp? = (if decide (hostBs.length ≥ 4) && hostBs.getD 0 0 == 0x5b &&
        hostBs.getLast? == some 0x5d then
          parseIpv6Asc ((hostBs.drop 1).take (hostBs.length - 2))
        else parseIpv6Asc hostBs) := by rw [hIpDef, h4]
    rw [← hIp]
    cases hI : hostIp? with
    | none => dsimp only; congr 1; funext gn; cases gn <;> rfl
    | some ip =>
      dsimp only; unfold sanMatchesIp
      have h416 : (ip.length == 4 || ip.length == 16) = true := by
        rcases hIpLen ip hI with h | h <;> simp [h]
      rw [h416, Bool.true_and]; congr 1; funext gn; cases gn <;> rfl

private theorem parseGeneralNamesAux_cons_step {fuel : Nat} {b0 : UInt8}
    {bsRest gnBs nextBs : List UInt8} {remSans : List GeneralName}
    (hPgn : parseGeneralNamesAux (fuel + 1) (b0 :: bsRest) = some remSans)
    (hD : derGetTlv24 (b0 :: bsRest) b0 = some (gnBs, nextBs)) :
    ∃ it tl, remSans = it :: tl ∧ parseGeneralNamesAux fuel nextBs = some tl ∧
      (b0 = 0x87 → it = .ipAddress gnBs) ∧
      (b0 ≠ 0x87 → ∀ ip, it ≠ .ipAddress ip) ∧
      (b0 = 0x82 → it = .dnsName gnBs) ∧
      (b0 ≠ 0x82 → ∀ pat, it ≠ .dnsName pat) := by
  unfold parseGeneralNamesAux at hPgn
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    show (b0 :: bsRest).getD 0 0 = b0 from rfl, hD] at hPgn
  have hMap : ∀ (it : GeneralName),
      (Option.map (it :: ·) (parseGeneralNamesAux fuel nextBs)) = some remSans →
      ∃ tl, remSans = it :: tl ∧ parseGeneralNamesAux fuel nextBs = some tl := fun it hm => by
    cases hTl : parseGeneralNamesAux fuel nextBs with
    | none => rw [hTl] at hm; cases hm
    | some tl => rw [hTl] at hm; simp only [Option.map_some, Option.some.injEq] at hm
                 exact ⟨tl, hm.symm, rfl⟩
  by_cases ha0 : (b0 == 0xa0) = true
  · simp only [ha0, ↓reduceIte] at hPgn; obtain ⟨tl, h1, h2⟩ := hMap _ hPgn
    have hne : b0 = 0xa0 := beq_iff_eq.mp ha0; subst hne
    exact ⟨_, tl, h1, h2, fun h => absurd h (by decide), (fun _ _ hc => nomatch hc),
      fun h => absurd h (by decide), (fun _ _ hc => nomatch hc)⟩
  simp only [ha0, Bool.false_eq_true, ↓reduceIte] at hPgn
  by_cases h81 : (b0 == 0x81) = true
  · simp only [h81, ↓reduceIte] at hPgn
    by_cases ha : isAllAscii gnBs = true
    · simp only [ha, ↓reduceIte] at hPgn; obtain ⟨tl, h1, h2⟩ := hMap _ hPgn
      have hne : b0 = 0x81 := beq_iff_eq.mp h81; subst hne
      exact ⟨_, tl, h1, h2, fun h => absurd h (by decide), (fun _ _ hc => nomatch hc),
        fun h => absurd h (by decide), (fun _ _ hc => nomatch hc)⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hPgn; cases hPgn
  simp only [h81, Bool.false_eq_true, ↓reduceIte] at hPgn
  by_cases h82 : (b0 == 0x82) = true
  · simp only [h82, ↓reduceIte] at hPgn
    by_cases ha : isAllAscii gnBs = true
    · simp only [ha, ↓reduceIte] at hPgn; obtain ⟨tl, h1, h2⟩ := hMap _ hPgn
      have hne : b0 = 0x82 := beq_iff_eq.mp h82; subst hne
      exact ⟨_, tl, h1, h2, fun h => absurd h (by decide), (fun _ _ hc => nomatch hc),
        fun _ => rfl, fun h _ _ => absurd rfl h⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hPgn; cases hPgn
  simp only [h82, Bool.false_eq_true, ↓reduceIte] at hPgn
  by_cases ha3 : (b0 == 0xa3) = true
  · simp only [ha3, ↓reduceIte] at hPgn; obtain ⟨tl, h1, h2⟩ := hMap _ hPgn
    have hne : b0 = 0xa3 := beq_iff_eq.mp ha3; subst hne
    exact ⟨_, tl, h1, h2, fun h => absurd h (by decide), (fun _ _ hc => nomatch hc),
      fun h => absurd h (by decide), (fun _ _ hc => nomatch hc)⟩
  simp only [ha3, Bool.false_eq_true, ↓reduceIte] at hPgn
  by_cases ha4 : (b0 == 0xa4) = true
  · simp only [ha4, ↓reduceIte] at hPgn
    cases hdn : derGetTlv24 gnBs 0x30 with
    | none => simp only [hdn] at hPgn; cases hPgn
    | some p4 =>
      rcases p4 with ⟨dn, r4⟩; cases r4 with
      | cons _ _ => simp only [hdn] at hPgn; cases hPgn
      | nil =>
        simp only [hdn] at hPgn
        by_cases hok : (parseDerNameRdns dn).isSome = true
        · simp only [hok, ↓reduceIte] at hPgn; obtain ⟨tl, h1, h2⟩ := hMap _ hPgn
          have hne : b0 = 0xa4 := beq_iff_eq.mp ha4; subst hne
          exact ⟨_, tl, h1, h2, fun h => absurd h (by decide), (fun _ _ hc => nomatch hc),
            fun h => absurd h (by decide), (fun _ _ hc => nomatch hc)⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hPgn; cases hPgn
  simp only [ha4, Bool.false_eq_true, ↓reduceIte] at hPgn
  by_cases ha5 : (b0 == 0xa5) = true
  · simp only [ha5, ↓reduceIte] at hPgn; obtain ⟨tl, h1, h2⟩ := hMap _ hPgn
    have hne : b0 = 0xa5 := beq_iff_eq.mp ha5; subst hne
    exact ⟨_, tl, h1, h2, fun h => absurd h (by decide), (fun _ _ hc => nomatch hc),
      fun h => absurd h (by decide), (fun _ _ hc => nomatch hc)⟩
  simp only [ha5, Bool.false_eq_true, ↓reduceIte] at hPgn
  by_cases h86 : (b0 == 0x86) = true
  · simp only [h86, ↓reduceIte] at hPgn
    by_cases ha : isAllAscii gnBs = true
    · simp only [ha, ↓reduceIte] at hPgn; obtain ⟨tl, h1, h2⟩ := hMap _ hPgn
      have hne : b0 = 0x86 := beq_iff_eq.mp h86; subst hne
      exact ⟨_, tl, h1, h2, fun h => absurd h (by decide), (fun _ _ hc => nomatch hc),
        fun h => absurd h (by decide), (fun _ _ hc => nomatch hc)⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hPgn; cases hPgn
  simp only [h86, Bool.false_eq_true, ↓reduceIte] at hPgn
  by_cases h87 : (b0 == 0x87) = true
  · simp only [h87, ↓reduceIte] at hPgn
    by_cases hl : (gnBs.length == 4 || gnBs.length == 16) = true
    · simp only [hl, ↓reduceIte] at hPgn; obtain ⟨tl, h1, h2⟩ := hMap _ hPgn
      have hne : b0 = 0x87 := beq_iff_eq.mp h87; subst hne
      exact ⟨_, tl, h1, h2, fun _ => rfl, fun h _ _ => absurd rfl h,
        fun h => absurd h (by decide), (fun _ _ hc => nomatch hc)⟩
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hPgn; cases hPgn
  simp only [h87, Bool.false_eq_true, ↓reduceIte] at hPgn
  by_cases h88 : (b0 == 0x88) = true
  · simp only [h88, ↓reduceIte] at hPgn
    by_cases hne : (!gnBs.isEmpty) = true
    · simp only [hne, ↓reduceIte] at hPgn; obtain ⟨tl, h1, h2⟩ := hMap _ hPgn
      have hb88 : b0 = 0x88 := beq_iff_eq.mp h88; subst hb88
      exact ⟨_, tl, h1, h2, fun h => absurd h (by decide), (fun _ _ hc => nomatch hc),
        fun h => absurd h (by decide), (fun _ _ hc => nomatch hc)⟩
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hPgn; cases hPgn
  simp only [h88, Bool.false_eq_true, ↓reduceIte] at hPgn; cases hPgn

private def sanIpState (pIp : BitVec 64) : Option (List UInt8) → Mem 64 → Prop
  | none => region pIp 16
  | some ip => Eq (ip.At pIp) ⋆ region (pIp + BitVec.ofNat 64 ip.length) (16 - ip.length)

private def sanIpLenBv : Option (List UInt8) → BitVec 64
  | none => 0#64
  | some ip => BitVec.ofNat 64 ip.length

/-- Stage B: scan `GeneralNames` (`san_seq_in`) matching either `ip_buf` (`ipLen ≠ 0`) or DNS. -/
private theorem wpRoInd_san_host_scan {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {sanPtr hostPtr hostLen pIp : BitVec 64}
    {sanCbs : CBS} {R : Mem 64 → Prop} {sanBs hostBs : List UInt8}
    {sans : List GeneralName} {hostIp? : Option (List UInt8)}
    {m mJ : Mem 64} {dIp : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hDns : Γ.Has "bssl_x509_dns_match_rfc6125" (bsslX509DnsMatchRfc6125Spec ro))
    (hh0 : hostPtr ≠ 0#64) (hhl0 : hostLen ≠ 0#64)
    (hSanCbs : (Eq (sanCbs.At sanPtr) ⋆ R) m)
    (hSanLen : sanBs.length = sanCbs.len.toNat) (hHostLen : hostBs.length = hostLen.toNat)
    (hSanNe : sanBs ≠ [] → sanCbs.data ≠ 0#64)
    (hSanNW : sanCbs.data.toNat + sanBs.length < 2 ^ 64)
    (hSanBr : BytesReadable ro m sanCbs.data sanBs)
    (hHostBr : BytesReadable ro m hostPtr hostBs)
    (hGN : parseGeneralNamesAux sanBs.length sanBs = some sans)
    (hNullJ : webPkiNullReserved ro mJ)
    (hDisjJ : m.inter ro.mem = ∅ → mJ.inter ro.mem = ∅)
    (hIpLen : ∀ ip, hostIp? = some ip → ip.length = 4 ∨ ip.length = 16)
    (hmJ : (sanIpState pIp hostIp? ⋆ Eq m) mJ)
    (hUnw : ∀ (rc : BitVec 32) (m_out : Mem 64), (region pIp 16 ⋆ Eq m) m_out →
      rc = (if sans.any (gnMatchesTarget hostIp? hostBs) then 1#32 else 0#32) →
      dIp (rc, ()) m_out) :
    let ipLenBv : BitVec 64 := sanIpLenBv hostIp?
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pIp 16) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pIp 16) m_out)
      (.stackalloc 16 8 (ts := [i32]) (fun pSeq dSeq =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var pSeq)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pSeq, Arg.imm 8#64, ()) } fun q1 =>
         .store (t := i64) (Arg.imm 0#64) (Arg.var q1.fst)
         (.load i64 (Arg.var sanPtr) fun d0 =>
          .store (t := i64) (Arg.var d0) (Arg.var pSeq)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var sanPtr, Arg.imm 8#64, ()) } fun q2 =>
           .load i64 (Arg.var q2.fst) fun l0 =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var pSeq, Arg.imm 8#64, ()) } fun q3 =>
           .store (t := i64) (Arg.var l0) (Arg.var q3.fst)
           (.group (sig := [[]]) (fun Jw => Blocks.cons (fun _ =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pSeq, Arg.imm 8#64, ()) } fun lp =>
             .load i64 (Arg.var lp.fst) fun sl =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                     args := (Arg.var sl, Arg.imm 0#64, ()) } fun gt0 =>
             .jnz (Arg.var gt0.fst)
               (.load i64 (Arg.var pSeq) fun sd =>
                .let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm 0#32, ()) } fun z0 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var sd, Arg.var z0.fst, ()) } fun a0 =>
                .load i8 (Arg.var a0.fst) fun tag =>
                .stackalloc 16 8 (ts := [i32, i32]) (fun pGn dGn =>
                  .store (t := i64) (Arg.imm 0#64) (Arg.var pGn)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pGn, Arg.imm 8#64, ()) } fun g1 =>
                   .store (t := i64) (Arg.imm 0#64) (Arg.var g1.fst)
                   (.call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                      (Arg.var pSeq, Arg.var tag, Arg.var pGn, ()) fun r1 =>
                    .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                            args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                    .jnz (Arg.var ok1.fst)
                      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                        .jump dGn (Arg.imm 0#32, Arg.imm 0#32, ())) Blocks.nil) (fun Jc =>
                       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                               args := (Arg.var ipLenBv, Arg.imm 0#64, ()) } fun nip =>
                       .jnz (Arg.var nip.fst)
                         (.let_ { sig := [i8], code := OpCode.zext 8 32,
                                  args := (Arg.var tag, ()) } fun tw =>
                          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                  args := (Arg.var tw.fst, Arg.imm 135#32, ()) } fun t87 =>
                          .jnz (Arg.var t87.fst)
                            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var pGn, Arg.imm 8#64, ()) } fun glp =>
                             .load i64 (Arg.var glp.fst) fun gl =>
                             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                     args := (Arg.var gl, Arg.var ipLenBv, ()) } fun eqL =>
                             .jnz (Arg.var eqL.fst)
                               (.load i64 (Arg.var pGn) fun gd =>
                                .let_ { sig := [i32], code := OpCode.sext 32 64,
                                        args := (Arg.imm 0#32, ()) } fun z1 =>
                                .let_ { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var pIp, Arg.var z1.fst, ()) } fun ipp =>
                                .call (as := [i64, i64, i64]) (bs := [i64]) "bssl_ct_memeq"
                                  (Arg.var gd, Arg.var ipp.fst, Arg.var ipLenBv, ()) fun r2 =>
                                .let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                        args := (Arg.var r2.fst, Arg.imm 1#64, ()) } fun eq1 =>
                                .jnz (Arg.var eq1.fst)
                                  (.jump dGn (Arg.imm 1000#32, Arg.imm 1#32, ())) (.jump Jc.fst ()))
                               (.jump Jc.fst ()))
                            (.jump Jc.fst ()))
                         (.let_ { sig := [i8], code := OpCode.zext 8 32,
                                  args := (Arg.var tag, ()) } fun tw =>
                          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                  args := (Arg.var tw.fst, Arg.imm 130#32, ()) } fun t82 =>
                          .jnz (Arg.var t82.fst)
                            (.load i64 (Arg.var pGn) fun gd =>
                             .let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var pGn, Arg.imm 8#64, ()) } fun glp =>
                             .load i64 (Arg.var glp.fst) fun gl =>
                             .call (as := [i64, i64, i64, i64]) (bs := [i32])
                               "bssl_x509_dns_match_rfc6125"
                               (Arg.var gd, Arg.var gl, Arg.var hostPtr, Arg.var hostLen, ())
                               fun r2 =>
                             .let_ { sig := [i32, i32],
                                     code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                     args := (Arg.var r2.fst, Arg.imm 1#32, ()) } fun eq1 =>
                             .jnz (Arg.var eq1.fst)
                               (.jump dGn (Arg.imm 1000#32, Arg.imm 1#32, ())) (.jump Jc.fst ()))
                            (.jump Jc.fst ()))))
                      (.jump dGn (Arg.imm 1000#32, Arg.imm 0#32, ()))))) fun r =>
                 .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                         args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun cont =>
                 .jnz (Arg.var cont.fst) (.jump Jw.fst ()) (.jump dSeq (Arg.var r.snd.fst, ())))
               (.jump dSeq (Arg.imm 0#32, ()))) Blocks.nil) fun Jw => .jump Jw.fst ())))))
        fun r => .jump dIp (Arg.var r.fst, ())) mJ := by
  let ipLenBv : BitVec 64 := sanIpLenBv hostIp?
  let IpState : Mem 64 → Prop := sanIpState pIp hostIp?
  have hIpStateReg : ∀ {F : Mem 64 → Prop} {mx : Mem 64},
      (IpState ⋆ F) mx → (region pIp 16 ⋆ F) mx :=
    fun {F mx} h => by
      cases hI : hostIp? with
      | none => dsimp only [IpState] at h; rw [hI] at h; exact h
      | some ip =>
        dsimp only [IpState] at h; rw [hI] at h; dsimp only [sanIpState] at h
        have hlen := hIpLen ip hI
        have hfit : ip.length ≤ 16 := by omega
        have r1 := bytes_to_region_sep (p := pIp) (n := ip.length) rfl (by fperm h)
        have hsp := region_split_eq (a := pIp) (n := 16) (n1 := ip.length) (n2 := 16 - ip.length)
          (by omega) (by decide)
        rw [hsp]; fperm r1
  have hmJI : (IpState ⋆ Eq m) mJ := hmJ
  have hmJ_san : (Eq (sanCbs.At sanPtr) ⋆ (IpState ⋆ R)) mJ := by
    have h := sep_subst_eq_l (by fperm hmJI : (Eq m ⋆ IpState) mJ) hSanCbs; fperm h
  refine wpRoInd_sa_cbs_copy hmJ_san fun pSeq m2 hm2 hDisj2 hNull2 dSeq hdSeq => ?_
  obtain ⟨hNull2', hpSeqNe⟩ := hNull2 hNullJ
  have hm2S : (Eq (sanCbs.At pSeq) ⋆ IpState ⋆ Eq m) m2 := by
    have h := sep_subst_eq_l (by fperm hm2) hmJI; fperm h
  have hDisj2All : m.inter ro.mem = ∅ → m2.inter ro.mem = ∅ := fun h => hDisj2 (hDisjJ h)
  have hUnwSeq : ∀ (rc : BitVec 32) (m_out : Mem 64), (region pSeq 16 ⋆ IpState ⋆ Eq m) m_out →
      rc = (if sans.any (gnMatchesTarget hostIp? hostBs) then 1#32 else 0#32) →
      dSeq (rc, ()) m_out := fun rc m_out hmO hrc =>
    hdSeq (rc, ()) m_out (region pIp 16 ⋆ Eq m)
      (by have r := hIpStateReg (by fperm hmO : (IpState ⋆ (region pSeq 16 ⋆ Eq m)) m_out); fperm r)
      fun m' hm' => hUnw rc m' hm' hrc
  let LoopInv : Nat → Tup Val [] → Mem 64 → Prop := fun fuel _ mL =>
    ∃ (off : Nat) (remBs : List UInt8) (remSans : List GeneralName),
      off + remBs.length = sanBs.length ∧
      remBs = sanBs.drop off ∧
      parseGeneralNamesAux fuel remBs = some remSans ∧
      remSans.any (gnMatchesTarget hostIp? hostBs) = sans.any (gnMatchesTarget hostIp? hostBs) ∧
      (Eq (({ data := sanCbs.data + BitVec.ofNat 64 off,
              len := BitVec.ofNat 64 remBs.length } : CBS).At pSeq) ⋆ IpState ⋆ Eq m) mL ∧
      (m.inter ro.mem = ∅ → mL.inter ro.mem = ∅) ∧
      webPkiNullReserved ro mL
  refine wpRoInd_loop_group LoopInv ?_ fun Jw hJw => ?_
  · intro Jw fuel _ mL ih ⟨off, remBs, remSans, hSum, hDrop, hPgn, hAnyEq, hmL, hDisjL, hNullL⟩
    let cSeq : CBS :=
      { data := sanCbs.data + BitVec.ofNat 64 off, len := BitVec.ofNat 64 remBs.length }
    have hRemFit : remBs.length < 2 ^ 64 := by have := sanCbs.len.isLt; omega
    have hRemLen : remBs.length = cSeq.len.toNat := by
      simp [cSeq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemFit]
    refine ⟨cSeq.len, load_cbs_len_ro (p := pSeq) (by fperm hmL), ?_⟩
    cases remBs with
    | nil =>
      have hGtF : (0#64 : BitVec 64).ult cSeq.len = false := by simp [cSeq]
      refine ⟨fun ht => absurd (hGtF.symm.trans ht) (by decide), fun _ => ?_⟩
      have hNilSans : remSans = [] := by
        cases fuel <;> simp [parseGeneralNamesAux] at hPgn <;> exact hPgn
      subst hNilSans
      have hF : sans.any (gnMatchesTarget hostIp? hostBs) = false := by rw [← hAnyEq]; rfl
      exact hUnwSeq 0#32 mL (by have r := cbs_At_to_region (p := pSeq) (by fperm hmL); fperm r)
        (by rw [hF]; rfl)
    | cons b0 bsRest =>
      have hGtT : (0#64 : BitVec 64).ult cSeq.len = true := by
        simp only [BitVec.ult, ← hRemLen, show (0#64 : BitVec 64).toNat = 0 from rfl,
          decide_eq_true_eq]; simp
      refine ⟨fun _ => ?_, fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
      cases fuel with
      | zero => simp [parseGeneralNamesAux] at hPgn
      | succ fuel' =>
        have hSanNe' : sanCbs.data ≠ 0#64 := hSanNe (by intro h0; rw [h0] at hSum; simp at hSum)
        have hSeqDataNe : cSeq.data ≠ 0#64 := ptr_add_ne_zero hSanNe' hSanNW (by omega)
        have hSanfbL : WebPkiFrameBytesReadable ro mL (Eq m) sanCbs.data sanBs :=
          fbr_of_br_eq hSanBr hDisjL
        have hRemfbL : WebPkiFrameBytesReadable ro mL (Eq m) cSeq.data (b0 :: bsRest) := by
          have hs := frameBytesReadable_slice hSanfbL (off := off) (len := (b0 :: bsRest).length)
            (by omega) (hSanLen ▸ Nat.le_of_lt sanCbs.len.isLt)
          rw [List.take_of_length_le (by rw [List.length_drop]; omega), ← hDrop] at hs
          exact hs
        have hRemBrL : BytesReadable ro mL cSeq.data (b0 :: bsRest) :=
          bytesReadable_of_frame (by fperm hmL : (_ ⋆ Eq m) mL) hRemfbL
        have hLdB0 := load_byte_of_bytesReadable hRemBrL (i := 0) (by simp) hRemFit
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdB0
        refine ⟨cSeq.data, load_cbs_data_ro (p := pSeq) (by fperm hmL), b0.toBitVec, by
          dsimp only [Arg.val, lift2, i64]
          rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLdB0, ?_⟩
        refine wpRoInd_sa_cbs_zero (H := Eq mL) rfl fun pGn m3 hm3 hDisj3 hNull3 dGn hdGn => ?_
        obtain ⟨hNull3', hpGnNe⟩ := hNull3 hNullL
        have hm3S : (Eq (cSeq.At pSeq) ⋆ region pGn 16 ⋆ IpState ⋆ Eq m) m3 := by
          have h := sep_subst_eq_l (by fperm hm3) hmL; fperm h
        have hRemfb3 : WebPkiFrameBytesReadable ro m3 (IpState ⋆ Eq m) cSeq.data (b0 :: bsRest) :=
          frameBytesReadable_weaken_R (frameBytesReadable_ro_inter hRemfbL hDisj3)
            fun _ hmr => ⟨IpState, by fperm hmr⟩
        have hTagGet : (b0 :: bsRest).getD 0 0 = b0 := rfl
        have hU8Bv : UInt8.ofBitVec b0.toBitVec = b0 := rfl
        refine wpRoInd_call_der24_get_tlv hDer hpSeqNe hpGnNe hSeqDataNe hRemLen
          (by fperm hm3S) hRemfb3 ?_ ?_
        · intro hNone
          exfalso; unfold parseGeneralNamesAux at hPgn
          have hNone' : derGetTlv24 (b0 :: bsRest) b0 = none := hNone
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hTagGet, hNone'] at hPgn
          cases hPgn
        · intro gnBs nextBs m4 hD hhdr hsum hgnV hremV hm4 hdom4 hfbNext hfbGn
          refine wpRoInd_jnz_ne0_1 ?_
          have hD' : derGetTlv24 (b0 :: bsRest) b0 = some (gnBs, nextBs) := hD
          obtain ⟨it, tl, hRemSansEq, hTl, hIs87, hNe87It, hIs82, hNe82It⟩ :=
            parseGeneralNamesAux_cons_step hPgn hD'
          let hdr := (b0 :: bsRest).length - (gnBs.length + nextBs.length)
          let off' := off + hdr + gnBs.length
          have hSum' : off' + nextBs.length = sanBs.length := by omega
          have hDrop' : nextBs = sanBs.drop off' := by
            have h1 : off' = off + ((b0 :: bsRest).length - (gnBs.length + nextBs.length) +
                gnBs.length) := by dsimp only [off', hdr]; omega
            rw [hremV, h1, ← List.drop_drop (i := (b0 :: bsRest).length - (gnBs.length +
              nextBs.length) + gnBs.length) (j := off), ← hDrop]
          have hPtrNext : cSeq.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 gnBs.length =
              sanCbs.data + BitVec.ofNat 64 off' := by
            dsimp only [cSeq, off']; rw [ptr_add_ofNat_assoc, ptr_add_ofNat_assoc]; congr 2; omega
          let cNext : CBS :=
            { data := sanCbs.data + BitVec.ofNat 64 off', len := BitVec.ofNat 64 nextBs.length }
          let cGn : CBS :=
            { data := cSeq.data + BitVec.ofNat 64 hdr, len := BitVec.ofNat 64 gnBs.length }
          have hm4' : (Eq (cNext.At pSeq) ⋆ Eq (cGn.At pGn) ⋆ IpState ⋆ Eq m) m4 := by
            rw [hPtrNext] at hm4; fperm hm4
          have hDisj4 : m.inter ro.mem = ∅ → m4.inter ro.mem = ∅ := fun h =>
            mem_inter_ro_of_same_dom hdom4 (hDisj3 (hDisjL h))
          have hGnBr : BytesReadable ro m4 cGn.data gnBs :=
            bytesReadable_of_frame (by fperm hm4' : (_ ⋆ (IpState ⋆ Eq m)) m4) hfbGn
          have hGnLen : gnBs.length = cGn.len.toNat := by
            simp [cGn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : gnBs.length < 2 ^ 64)]
          have hGnDataNe : cGn.data ≠ 0#64 := by
            dsimp only [cGn, cSeq]; rw [ptr_add_ofNat_assoc]
            exact ptr_add_ne_zero hSanNe' hSanNW (by omega)
          have hRet1 : gnMatchesTarget hostIp? hostBs it = true →
              dGn (1000#32, 1#32, ()) m4 := fun hHit => by
            have hAllT : sans.any (gnMatchesTarget hostIp? hostBs) = true := by
              rw [← hAnyEq, hRemSansEq, List.any_cons, hHit, Bool.true_or]
            refine hdGn (1000#32, 1#32, ()) m4 (region pSeq 16 ⋆ IpState ⋆ Eq m)
              (by have r1 := cbs_At_to_region (p := pGn) (by fperm hm4')
                  have r2 := cbs_At_to_region (p := pSeq) (by fperm r1); fperm r2)
              fun m' hm' => ⟨fun ht => absurd ht (by decide),
                fun _ => hUnwSeq 1#32 m' hm' (by rw [hAllT]; rfl)⟩
          have hCont : gnMatchesTarget hostIp? hostBs it = false →
              dGn (0#32, 0#32, ()) m4 := fun hMiss => by
            have hAnyNext : tl.any (gnMatchesTarget hostIp? hostBs) =
                sans.any (gnMatchesTarget hostIp? hostBs) := by
              rw [← hAnyEq, hRemSansEq, List.any_cons, hMiss, Bool.false_or]
            have hm4Pop : ((Eq (cNext.At pSeq) ⋆ IpState ⋆ Eq m) ⋆ region pGn 16) m4 := by
              have r := cbs_At_to_region (p := pGn) (by fperm hm4'); fperm r
            have hpop := pop_region_same_dom hm3 hm4Pop hdom4
            exact hdGn (0#32, 0#32, ()) m4 _ hpop fun m' ⟨hm', hdom'⟩ =>
              ⟨fun _ => ih fuel' () m' (by omega)
                  ⟨off', nextBs, tl, hSum', hDrop', hTl, hAnyNext, hm',
                    fun hd => mem_inter_ro_of_same_dom hdom' (hDisjL hd),
                    nullReserved_of_same_dom hdom' hNullL⟩,
               fun hf => absurd hf (by decide)⟩
          refine wpRoInd_join_group (fun () mC => mC = m4 ∧
              gnMatchesTarget hostIp? hostBs it = false)
            (fun _ ⟨⟩ mC ⟨hmC, hMiss⟩ => by subst hmC; exact hCont hMiss)
            fun Jc hJc => ?_
          cases hIp : hostIp? with
          | some ip =>
            have hIp416 := hIpLen ip hIp
            have hIpNe0 : (sanIpLenBv (some ip) != 0#64) = true := by
              dsimp only [sanIpLenBv]
              rcases hIp416 with h4 | h16
              · rw [h4]; decide
              · rw [h16]; decide
            refine ⟨fun _ => ?_, fun hf => absurd (hIpNe0.symm.trans hf) (by decide)⟩
            by_cases h87 : b0 = 0x87
            · subst h87
              have hEq87 : (BitVec.setWidth 32 (0x87 : UInt8).toBitVec == 135#32) = true := by
                decide
              refine ⟨fun _ => ?_, fun hf => absurd (hEq87.symm.trans hf) (by decide)⟩
              have hItIp : it = .ipAddress gnBs := hIs87 rfl
              refine ⟨cGn.len, load_cbs_len_ro (p := pGn) (by fperm hm4'), ?_⟩
              by_cases hLenE : gnBs.length = ip.length
              · have hEqL : (cGn.len == sanIpLenBv (some ip)) = true := by
                  simp [cGn, sanIpLenBv, hLenE]
                refine ⟨fun _ => ?_, fun hf => absurd (hEqL.symm.trans hf) (by decide)⟩
                refine ⟨cGn.data, load_cbs_data_ro (p := pGn) (by fperm hm4'), ?_⟩
                have hz64 : BitVec.signExtend 64 0#32 = 0#64 := Base.bv64_signExtend_zero
                change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := [i64])
                  "bssl_ct_memeq"
                  (Arg.var cGn.data, Arg.var (pIp + BitVec.signExtend 64 0#32),
                   Arg.var (sanIpLenBv (some ip)), ()) _) m4
                rw [hz64, BitVec.add_zero]
                have hIpBr : BytesReadable ro m4 pIp ip := by
                  have hm4Ip : (Eq (ip.At pIp) ⋆
                      (region (pIp + BitVec.ofNat 64 ip.length) (16 - ip.length) ⋆
                        Eq (cNext.At pSeq) ⋆ Eq (cGn.At pGn) ⋆ Eq m)) m4 := by
                    dsimp only [IpState] at hm4'; rw [hIp] at hm4'; dsimp only [sanIpState] at hm4'
                    fperm hm4'
                  exact Or.inl ⟨_, hm4Ip⟩
                have hIpBvNat : ip.length = (sanIpLenBv (some ip)).toNat := by
                  simp [sanIpLenBv, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : ip.length < 2 ^ 64)]
                refine wpRoInd_call_ct_memeq hEq (hLenE.trans hIpBvNat) hIpBvNat hGnBr hIpBr ?_
                by_cases hEqBs : gnBs = ip
                · rw [ite_eq_left hEqBs]
                  exact ⟨fun _ => hRet1 (by rw [hItIp]; simp [gnMatchesTarget, hIp, hEqBs]),
                    fun hf => absurd hf (by decide)⟩
                · rw [ite_eq_right hEqBs]
                  exact ⟨fun ht => absurd ht (by decide),
                    fun _ => hJc () m4 ⟨rfl, by
                      rw [hItIp]; simp [gnMatchesTarget, hIp, beq_eq_false_iff_ne.mpr hEqBs]⟩⟩
              · have hNeL : (cGn.len == sanIpLenBv (some ip)) = false := by
                  rw [beq_eq_false_iff_ne]; intro heq; apply hLenE
                  have h1 := congrArg BitVec.toNat heq
                  simp [cGn, sanIpLenBv, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : gnBs.length < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : ip.length < 2 ^ 64)] at h1
                  exact h1
                have hNeBs : gnBs ≠ ip := fun heq => hLenE (congrArg List.length heq)
                exact ⟨fun ht => absurd (hNeL.symm.trans ht) (by decide),
                  fun _ => hJc () m4 ⟨rfl, by
                    rw [hItIp]; simp [gnMatchesTarget, hIp, beq_eq_false_iff_ne.mpr hNeBs]⟩⟩
            · have hNe87 : (BitVec.setWidth 32 b0.toBitVec == 135#32) = false := by
                rw [beq_eq_false_iff_ne]; intro heq; exact h87 ((bv8_zext32_eq_iff b0 0x87).mp heq)
              have hMiss : gnMatchesTarget hostIp? hostBs it = false := by
                cases hItC : it <;> simp [gnMatchesTarget, hIp]
                exact absurd hItC (hNe87It h87 _)
              exact ⟨fun ht => absurd (hNe87.symm.trans ht) (by decide),
                fun _ => hJc () m4 ⟨rfl, hMiss⟩⟩
          | none =>
            have hIp0 : (sanIpLenBv none != 0#64) = false := by decide
            refine ⟨fun ht => absurd (hIp0.symm.trans ht) (by decide), fun _ => ?_⟩
            by_cases h82 : b0 = 0x82
            · subst h82
              have hEq82 : (BitVec.setWidth 32 (0x82 : UInt8).toBitVec == 130#32) = true := by
                decide
              refine ⟨fun _ => ?_, fun hf => absurd (hEq82.symm.trans hf) (by decide)⟩
              have hItDns : it = .dnsName gnBs := hIs82 rfl
              refine ⟨cGn.data, load_cbs_data_ro (p := pGn) (by fperm hm4'),
                cGn.len, load_cbs_len_ro (p := pGn) (by fperm hm4'), ?_⟩
              have hHostBr4 : BytesReadable ro m4 hostPtr hostBs :=
                bytesReadable_of_frame (by fperm hm4' : (_ ⋆ Eq m) m4)
                  (fbr_of_br_eq hHostBr hDisj4)
              refine wpRoInd_call_has hDns (fun r mv => mv = m4 ∧
                  r.1 = if matchDnsRfc6125 gnBs hostBs then 1#32 else 0#32) ?_ ?_
              · dsimp only [bsslX509DnsMatchRfc6125Spec, vals, Arg.val]
                by_cases hBad : cGn.len = 0#64 ∨ (255#64).ult cGn.len = true ∨
                    (255#64).ult hostLen = true
                · have hCond : cGn.data = 0#64 ∨ hostPtr = 0#64 ∨ cGn.len = 0#64 ∨
                      hostLen = 0#64 ∨ (255#64).ult cGn.len = true ∨
                      (255#64).ult hostLen = true := by
                    rcases hBad with h | h | h
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
                  rw [ite_eq_left hCond]
                  have hDnsF : matchDnsRfc6125 gnBs hostBs = false := by
                    apply matchDnsRfc6125_of_bad_len
                    rcases hBad with h | h | h
                    · left; rw [hGnLen, h]; rfl
                    · right; right; left
                      simp only [BitVec.ult, ← hGnLen,
                        show (255#64 : BitVec 64).toNat = 255 from rfl,
                        decide_eq_true_eq] at h; exact h
                    · right; right; right
                      simp only [BitVec.ult, ← hHostLen,
                        show (255#64 : BitVec 64).toNat = 255 from rfl,
                        decide_eq_true_eq] at h; exact h
                  rw [hDnsF]; exact ⟨rfl, rfl⟩
                · have hNoBad : ¬(cGn.data = 0#64 ∨ hostPtr = 0#64 ∨ cGn.len = 0#64 ∨
                      hostLen = 0#64 ∨ (255#64).ult cGn.len = true ∨
                      (255#64).ult hostLen = true) := by
                    intro h; rcases h with h | h | h | h | h | h
                    · exact hGnDataNe h
                    · exact hh0 h
                    · exact hBad (Or.inl h)
                    · exact hhl0 h
                    · exact hBad (Or.inr (Or.inl h))
                    · exact hBad (Or.inr (Or.inr h))
                  rw [ite_eq_right hNoBad]
                  exact ⟨gnBs, hostBs, hGnLen, hHostLen, hGnBr, hHostBr4, rfl, rfl⟩
              · rintro ⟨rc, ⟨⟩⟩ mv ⟨hmv, hrc⟩; subst mv; subst hrc
                cases hM : matchDnsRfc6125 gnBs hostBs with
                | true =>
                  exact ⟨fun _ => hRet1 (by rw [hItDns]; simp [gnMatchesTarget, hIp, hM]),
                    fun hf => absurd hf (by decide)⟩
                | false =>
                  exact ⟨fun ht => absurd ht (by decide),
                    fun _ => hJc () m4 ⟨rfl, by rw [hItDns]; simp [gnMatchesTarget, hIp, hM]⟩⟩
            · have hNe82 : (BitVec.setWidth 32 b0.toBitVec == 130#32) = false := by
                rw [beq_eq_false_iff_ne]; intro heq; exact h82 ((bv8_zext32_eq_iff b0 0x82).mp heq)
              have hMiss : gnMatchesTarget hostIp? hostBs it = false := by
                cases hItC : it <;> simp [gnMatchesTarget, hIp]
                exact absurd hItC (hNe82It h82 _)
              exact ⟨fun ht => absurd (hNe82.symm.trans ht) (by decide),
                fun _ => hJc () m4 ⟨rfl, hMiss⟩⟩
  · exact hJw sanBs.length () m2 ⟨0, sanBs, sans, by simp, rfl, hGN, rfl,
      by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
           show BitVec.ofNat 64 sanBs.length = sanCbs.len from BitVec.eq_of_toNat_eq (by
             rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hSanLen ▸ sanCbs.len.isLt), hSanLen])]
         exact hm2S, hDisj2All, hNull2'⟩

private theorem call_parse_ipv6_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {sPtr sLen pIp : BitVec 64} {bs : List UInt8}
    {m m0 : Mem 64} {t e : Expr Val Cont rs}
    (hV6 : Γ.Has "bssl_x509_parse_ipv6" (bsslX509ParseIpv6Spec ro))
    (hs0 : sPtr ≠ 0#64) (hpIpNe : pIp ≠ 0#64)
    (hNull : webPkiNullReserved ro m)
    (hLen : bs.length = sLen.toNat) (hNW : sPtr.toNat + bs.length < 2 ^ 64)
    (hm : (region pIp 16 ⋆ Eq m0) m)
    (hfb : WebPkiFrameBytesReadable ro m (Eq m0) sPtr bs)
    (hNone : ∀ m', parseIpv6Asc bs = none → (region pIp 16 ⋆ Eq m0) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X e m')
    (hSome : ∀ v16 m', parseIpv6Asc bs = some v16 → v16.length = 16 →
      (Eq (v16.At pIp) ⋆ Eq m0) m' → (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X t m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun z =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pIp, Arg.var z.fst, ()) } fun dst =>
       .call (as := [i64, i64, i64]) (bs := [i32]) "bssl_x509_parse_ipv6"
         (Arg.var sPtr, Arg.var sLen, Arg.var dst.fst, ()) fun r =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun ok =>
       .jnz (Arg.var ok.fst) t e) m := by
  have hz64 : BitVec.signExtend 64 0#32 = 0#64 := Base.bv64_signExtend_zero
  change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "bssl_x509_parse_ipv6"
    (Arg.var sPtr, Arg.var sLen, Arg.var (pIp + BitVec.signExtend 64 0#32), ()) _) m
  rw [hz64, BitVec.add_zero]
  by_cases hBad : sLen.ult 2#64 = true ∨ (45#64).ult sLen = true
  · have hLB : bs.length < 2 ∨ 45 < bs.length := by
      rcases hBad with h | h
      · left; simp only [BitVec.ult, ← hLen, show (2#64 : BitVec 64).toNat = 2 from rfl,
          decide_eq_true_eq] at h; exact h
      · right; simp only [BitVec.ult, ← hLen, show (45#64 : BitVec 64).toNat = 45 from rfl,
          decide_eq_true_eq] at h; exact h
    refine wpRoInd_call_has hV6 (fun r m' => r.1 = 0#32 ∧ m' = m) ?_ ?_
    · dsimp only [bsslX509ParseIpv6Spec, vals, Arg.val]
      rw [ite_eq_left (hBad.elim (fun h => Or.inr (Or.inr (Or.inl h)))
        (fun h => Or.inr (Or.inr (Or.inr h))))]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      exact wpRoInd_jnz_ne0_0 (hNone m (parseIpv6Asc_of_bad_len hLB) hm fun _ => Iff.rfl)
  have hB1 : sLen.ult 2#64 ≠ true := fun h => hBad (Or.inl h)
  have hB2 : (45#64).ult sLen ≠ true := fun h => hBad (Or.inr h)
  cases h6 : parseIpv6Asc bs with
  | none =>
    refine wpRoInd_call_has hV6 (fun r m' => r.1 = 0#32 ∧ (region pIp 16 ⋆ Eq m0) m') ?_ ?_
    · dsimp only [bsslX509ParseIpv6Spec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                           · exact hs0 h
                           · exact hpIpNe h
                           · exact hB1 h
                           · exact hB2 h)]
      refine ⟨hNull, bs, Eq m0, hLen, hNW, hm, hfb, ?_⟩
      rw [h6]; exact fun _ hm' => ⟨rfl, hm'⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      exact wpRoInd_jnz_ne0_0 (hNone m' h6 hm'
        (sep_eq_same_dom (fun _ _ h1 h2 => region_same_dom h1 h2) hm hm'))
  | some v16 =>
    have hv16L : v16.length = 16 := parseIpv6Asc_length h6
    refine wpRoInd_call_has hV6 (fun r m' => r.1 = 1#32 ∧ (Eq (v16.At pIp) ⋆ Eq m0) m') ?_ ?_
    · dsimp only [bsslX509ParseIpv6Spec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                           · exact hs0 h
                           · exact hpIpNe h
                           · exact hB1 h
                           · exact hB2 h)]
      refine ⟨hNull, bs, Eq m0, hLen, hNW, hm, hfb, ?_⟩
      rw [h6]; exact fun _ hm' => ⟨rfl, hm'⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      exact wpRoInd_jnz_ne0_1 (hSome v16 m' h6 hv16L hm'
        (sep_eq_same_dom (fun _ _ => bytes_region_same_dom hv16L) hm hm'))

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_san_matches_host`. -/
public theorem bssl_x509_san_matches_host_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hV4 : Γ.Has "bssl_x509_parse_ipv4" (bsslX509ParseIpv4Spec ro))
    (hV6 : Γ.Has "bssl_x509_parse_ipv6" (bsslX509ParseIpv6Spec ro))
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hDns : Γ.Has "bssl_x509_dns_match_rfc6125" (bsslX509DnsMatchRfc6125Spec ro)) :
    ∀ a m Q X, bsslX509SanMatchesHostSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_san_matches_host_body a m Q X := by
  rintro ⟨sanPtr, hostPtr, hostLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_san_matches_host_body
  dsimp only [bsslX509SanMatchesHostSpec] at hspec
  by_cases hs0 : sanPtr = 0#64
  · subst hs0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hs0 ?_
  by_cases hh0 : hostPtr = 0#64
  · subst hh0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hh0 ?_
  by_cases hhl0 : hostLen = 0#64
  · subst hhl0; rw [ite_eq_left (Or.inr (Or.inr rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hhl0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h | h
                       · exact hs0 h
                       · exact hh0 h
                       · exact hhl0 h)] at hspec
  obtain ⟨hNull0, sanCbs, R, sanBs, hostBs, sans, hSanCbs, hSanLen, hHostLen,
    hSanNe, hSanNW, hHostNW, hSanBr, hHostBr, hGN, hQ⟩ := hspec
  have hHostPos : 0 < hostBs.length := by
    have : hostLen.toNat ≠ 0 := fun hz => hhl0 (BitVec.eq_of_toNat_eq hz); omega
  have hHostNe : hostBs.isEmpty = false := by cases hostBs <;> simp at hHostPos ⊢
  let hostIp? : Option (List UInt8) :=
    match parseIpv4Asc hostBs with
    | some v4 => some v4
    | none =>
      if decide (hostBs.length ≥ 4) && hostBs.getD 0 0 == 0x5b &&
         hostBs.getLast? == some 0x5d then
        parseIpv6Asc ((hostBs.drop 1).take (hostBs.length - 2))
      else parseIpv6Asc hostBs
  have hIpLen : ∀ ip, hostIp? = some ip → ip.length = 4 ∨ ip.length = 16 := by
    intro ip hIp; dsimp only [hostIp?] at hIp
    cases h4 : parseIpv4Asc hostBs with
    | some v4 =>
      rw [h4] at hIp; cases hIp; exact Or.inl (parseIpv4Asc_length h4)
    | none =>
      rw [h4] at hIp; dsimp only at hIp
      split at hIp
      · exact Or.inr (parseIpv6Asc_length hIp)
      · exact Or.inr (parseIpv6Asc_length hIp)
  have hSanEq := sanMatchesHost_eq_any (sans := sans) hHostNe hostIp? rfl hIpLen
  rw [hSanEq] at hQ
  refine wpRoInd_sa_buf16_zero (H := Eq m) rfl fun pIp m1 hm1 hDisj1 hNull1 dIp hdIp => ?_
  obtain ⟨hNull1', hpIpNe⟩ := hNull1 hNull0
  have hUnwIp : ∀ (rc : BitVec 32) (m_out : Mem 64), (region pIp 16 ⋆ Eq m) m_out →
      rc = (if sans.any (gnMatchesTarget hostIp? hostBs) then 1#32 else 0#32) →
      dIp (rc, ()) m_out := fun rc m_out hmO hrc =>
    hdIp (rc, ()) m_out (Eq m) (by fperm hmO) fun _ heq => by subst heq; subst hrc; exact hQ
  let IpPre : Tup Val [i64] → Mem 64 → Prop := fun (ipL, ()) mJ =>
    ipL = sanIpLenBv hostIp? ∧
    webPkiNullReserved ro mJ ∧ (m.inter ro.mem = ∅ → mJ.inter ro.mem = ∅) ∧
    (sanIpState pIp hostIp? ⋆ Eq m) mJ
  refine wpRoInd_join_group IpPre ?_ ?_
  · rintro _ ⟨ipL, ⟨⟩⟩ mJ ⟨rfl, hNJ, hDJ, hmJ⟩
    exact wpRoInd_san_host_scan hDer hEq hDns hh0 hhl0 hSanCbs hSanLen hHostLen hSanNe hSanNW
      hSanBr hHostBr hGN hNJ hDJ hIpLen hmJ hUnwIp
  · intro Js hJs
    have hz64 : BitVec.signExtend 64 0#32 = 0#64 := Base.bv64_signExtend_zero
    have hHostfb1 : WebPkiFrameBytesReadable ro m1 (Eq m) hostPtr hostBs :=
      fbr_of_br_eq hHostBr hDisj1
    -- Step 1: try `bssl_x509_parse_ipv4(host, host_len, &ip_buf[0])`
    change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := [i32]) "bssl_x509_parse_ipv4"
      (Arg.var hostPtr, Arg.var hostLen, Arg.var (pIp + BitVec.signExtend 64 0#32), ()) _) m1
    rw [hz64, BitVec.add_zero]
    have hm1Sp : (region pIp 4 ⋆ (region (pIp + 4#64) 12 ⋆ Eq m)) m1 := by
      rw [region_split_eq (a := pIp) (n := 16) (n1 := 4) (n2 := 12) (by decide) (by decide)] at hm1
      fperm hm1
    have hMerge16 : ∀ m', (region pIp 4 ⋆ (region (pIp + 4#64) 12 ⋆ Eq m)) m' →
        (region pIp 16 ⋆ Eq m) m' := fun m' h => by
      rw [region_split_eq (a := pIp) (n := 16) (n1 := 4) (n2 := 12) (by decide) (by decide)]
      fperm h
    have hAfterV4 : ∀ m2, parseIpv4Asc hostBs = none → (region pIp 16 ⋆ Eq m) m2 →
        (∀ a, a ∈ m1 ↔ a ∈ m2) →
        wpRoInd ro Γ Ψ
          (fun r m_out => ∃ m', (Eq m' ⋆ region pIp 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region pIp 16) m_out)
          (.group (sig := [[i64]]) (fun _ => Blocks.cons (fun r => .jump Js (Arg.var r.fst, ()))
              Blocks.nil) (fun JsA =>
           .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
             .group (sig := [[i64]]) (fun _ => Blocks.cons (fun r =>
                 .jump JsA.fst (Arg.var r.fst, ())) Blocks.nil) (fun JsB =>
              .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun z =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pIp, Arg.var z.fst, ()) } fun dst =>
              .call (as := [i64, i64, i64]) (bs := [i32]) "bssl_x509_parse_ipv6"
                (Arg.var hostPtr, Arg.var hostLen, Arg.var dst.fst, ()) fun r =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun ok =>
              .jnz (Arg.var ok.fst) (.jump JsB.fst (Arg.imm 16#64, ()))
                (.jump JsB.fst (Arg.imm 0#64, ())))) Blocks.nil) (fun Jbare =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                    args := (Arg.var hostLen, Arg.imm 4#64, ()) } fun ge4 =>
            .jnz (Arg.var ge4.fst)
              (.let_ { sig := [i32], code := OpCode.sext 32 64,
                       args := (Arg.imm 0#32, ()) } fun z0 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hostPtr, Arg.var z0.fst, ()) } fun a0 =>
               .load i8 (Arg.var a0.fst) fun c0 =>
               .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var c0, ()) } fun w0 =>
               .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                       args := (Arg.var w0.fst, Arg.imm 91#32, ()) } fun eq5b =>
               .jnz (Arg.var eq5b.fst)
                 (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var hostLen, Arg.imm 1#64, ()) } fun lm1 =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hostPtr, Arg.var lm1.fst, ()) } fun al =>
                  .load i8 (Arg.var al.fst) fun cl =>
                  .let_ { sig := [i8], code := OpCode.zext 8 32,
                          args := (Arg.var cl, ()) } fun wl =>
                  .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                          args := (Arg.var wl.fst, Arg.imm 93#32, ()) } fun eq5d =>
                  .jnz (Arg.var eq5d.fst)
                    (.let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 1#32, ()) } fun s1 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var hostPtr, Arg.var s1.fst, ()) } fun hp1 =>
                     .let_ { sig := [i64, i64], code := OpCode.sub i64,
                             args := (Arg.var hostLen, Arg.imm 2#64, ()) } fun hl2 =>
                     .let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 0#32, ()) } fun z1 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var pIp, Arg.var z1.fst, ()) } fun dst1 =>
                     .call (as := [i64, i64, i64]) (bs := [i32]) "bssl_x509_parse_ipv6"
                       (Arg.var hp1.fst, Arg.var hl2.fst, Arg.var dst1.fst, ()) fun r =>
                     .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                             args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun ok =>
                     .jnz (Arg.var ok.fst) (.jump JsA.fst (Arg.imm 16#64, ())) (.jump Jbare.fst ()))
                    (.jump Jbare.fst ()))
                 (.jump Jbare.fst ()))
              (.jump Jbare.fst ())))) m2 := by
      intro m2 h4N hm2 hdom12
      have hNull2 := nullReserved_of_same_dom hdom12 hNull1'
      have hDisj2 : m.inter ro.mem = ∅ → m2.inter ro.mem = ∅ := fun h =>
        mem_inter_ro_of_same_dom hdom12 (hDisj1 h)
      refine wpRoInd_join_group IpPre (fun _ xs m' h => hJs xs m' h) fun JsA hJsA => ?_
      refine wpRoInd_join_group (fun () mB =>
          hostIp? = parseIpv6Asc hostBs ∧ (region pIp 16 ⋆ Eq m) mB ∧
          webPkiNullReserved ro mB ∧ (m.inter ro.mem = ∅ → mB.inter ro.mem = ∅)) ?_ ?_
      · rintro _ ⟨⟩ mB ⟨hIpEq6, hmB, hNB, hDB⟩
        refine wpRoInd_join_group IpPre (fun _ xs m' h => hJsA xs m' h) fun JsB hJsB => ?_
        refine call_parse_ipv6_step hV6 hh0 hpIpNe hNB hHostLen hHostNW hmB
          (fbr_of_br_eq hHostBr hDB) ?_ ?_
        · intro m' h6N hm' hdom'
          exact hJsB (0#64, ()) m' ⟨by rw [hIpEq6, h6N]; rfl, nullReserved_of_same_dom hdom' hNB,
            fun hd => mem_inter_ro_of_same_dom hdom' (hDB hd),
            by rw [hIpEq6, h6N]; exact hm'⟩
        · intro v16 m' h6S hv16L hm' hdom'
          have hm'E : (Eq (v16.At pIp) ⋆ region (pIp + BitVec.ofNat 64 v16.length)
              (16 - v16.length) ⋆ Eq m) m' := by
            rw [hv16L, Nat.sub_self, region_zero]; rw [sep_emp]; fperm hm'
          exact hJsB (16#64, ()) m' ⟨by rw [hIpEq6, h6S]; dsimp only [sanIpLenBv]; rw [hv16L],
            nullReserved_of_same_dom hdom' hNB,
            fun hd => mem_inter_ro_of_same_dom hdom' (hDB hd),
            by rw [hIpEq6, h6S]; dsimp only [sanIpState]; fperm hm'E⟩
      · intro Jbare hJbare
        by_cases hGe4 : 4 ≤ hostBs.length
        · have hUgeT : (4#64 : BitVec 64).ule hostLen = true := by
            simp only [BitVec.ule, ← hHostLen, show (4#64 : BitVec 64).toNat = 4 from rfl,
              decide_eq_true_eq]; exact hGe4
          refine ⟨fun _ => ?_, fun hf => absurd (hUgeT.symm.trans hf) (by decide)⟩
          have hHostBr2 : BytesReadable ro m2 hostPtr hostBs :=
            bytesReadable_of_frame (by fperm hm2 : (_ ⋆ Eq m) m2) (fbr_of_br_eq hHostBr hDisj2)
          have hLd0 := load_byte_of_bytesReadable hHostBr2 (i := 0) (by omega)
            (hHostLen ▸ hostLen.isLt)
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
          refine ⟨(hostBs[0]'(by omega)).toBitVec, by
            dsimp only [Arg.val, lift2, i64]; rw [hz64, BitVec.add_zero]; exact hLd0, ?_⟩
          have hGet0 : hostBs.getD 0 0 = hostBs[0]'(by omega) := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : 0 < hostBs.length)]
          by_cases h5b : hostBs[0]'(by omega) = 0x5b
          · have hEq5b : (BitVec.setWidth 32 (hostBs[0]'(by omega)).toBitVec == 91#32) = true := by
              rw [h5b]; decide
            refine ⟨fun _ => ?_, fun hf => absurd (hEq5b.symm.trans hf) (by decide)⟩
            have hLm1Bv : hostLen - 1#64 = BitVec.ofNat 64 (hostBs.length - 1) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (by
                simp only [BitVec.le_def, ← hHostLen, show (1#64 : BitVec 64).toNat = 1 from rfl]
                omega), ← hHostLen, show (1#64 : BitVec 64).toNat = 1 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hostLen.isLt; omega)]
            have hLdL := load_byte_of_bytesReadable hHostBr2 (i := hostBs.length - 1) (by omega)
              (hHostLen ▸ hostLen.isLt)
            refine ⟨(hostBs[hostBs.length - 1]'(by omega)).toBitVec, by
              dsimp only [Arg.val, lift2, i64]; rw [hLm1Bv]; exact hLdL, ?_⟩
            have hGetLast : hostBs.getLast? = some (hostBs[hostBs.length - 1]'(by omega)) := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
            by_cases h5d : hostBs[hostBs.length - 1]'(by omega) = 0x5d
            · have hEq5d : (BitVec.setWidth 32
                  (hostBs[hostBs.length - 1]'(by omega)).toBitVec == 93#32) = true := by
                rw [h5d]; decide
              refine ⟨fun _ => ?_, fun hf => absurd (hEq5d.symm.trans hf) (by decide)⟩
              let inner := (hostBs.drop 1).take (hostBs.length - 2)
              have hHostIpInner : hostIp? = parseIpv6Asc inner := by
                dsimp only [hostIp?, inner]; rw [h4N, hGet0, h5b, hGetLast, h5d]; simp [hGe4]
              have hInnerLen : inner.length = (hostLen - 2#64).toNat := by
                rw [BitVec.toNat_sub_of_le (by
                  simp only [BitVec.le_def, ← hHostLen, show (2#64 : BitVec 64).toNat = 2 from rfl]
                  omega), ← hHostLen, show (2#64 : BitVec 64).toNat = 2 from rfl]
                dsimp only [inner]; rw [List.length_take, List.length_drop]; omega
              have hHp1Ne : hostPtr + BitVec.signExtend 64 1#32 ≠ 0#64 := by
                rw [Base.bv64_signExtend_one]
                exact ptr_add_ne_zero hh0 hHostNW (off := 1) (by omega)
              have hHp1NW :
                  (hostPtr + BitVec.signExtend 64 1#32).toNat + inner.length < 2 ^ 64 := by
                rw [Base.bv64_signExtend_one]
                exact ptr_add_no_wrap hHostNW (off := 1) (sub := inner.length)
                  (by dsimp only [inner]; rw [List.length_take, List.length_drop]; omega)
              have hInnerfb : WebPkiFrameBytesReadable ro m2 (Eq m)
                  (hostPtr + BitVec.signExtend 64 1#32) inner := by
                rw [Base.bv64_signExtend_one]
                exact frameBytesReadable_slice (fbr_of_br_eq hHostBr hDisj2) (off := 1)
                  (len := hostBs.length - 2) (by omega) (hHostLen ▸ Nat.le_of_lt hostLen.isLt)
              refine call_parse_ipv6_step hV6 hHp1Ne hpIpNe hNull2 hInnerLen hHp1NW hm2
                hInnerfb ?_ ?_
              · intro m3 h6N hm3 hdom23
                have h6BareN : parseIpv6Asc hostBs = none :=
                  parseIpv6Asc_of_head_lbracket (hGet0.trans h5b)
                exact hJbare () m3 ⟨by rw [hHostIpInner, h6N, h6BareN], hm3,
                  nullReserved_of_same_dom hdom23 hNull2,
                  fun hd => mem_inter_ro_of_same_dom hdom23 (hDisj2 hd)⟩
              · intro v16 m3 h6S hv16L hm3 hdom23
                have hm3E : (Eq (v16.At pIp) ⋆ region (pIp + BitVec.ofNat 64 v16.length)
                    (16 - v16.length) ⋆ Eq m) m3 := by
                  rw [hv16L, Nat.sub_self, region_zero, sep_emp]; fperm hm3
                exact hJsA (16#64, ()) m3 ⟨by rw [hHostIpInner, h6S]; dsimp only [sanIpLenBv]
                                              rw [hv16L],
                  nullReserved_of_same_dom hdom23 hNull2,
                  fun hd => mem_inter_ro_of_same_dom hdom23 (hDisj2 hd),
                  by rw [hHostIpInner, h6S]; dsimp only [sanIpState]; fperm hm3E⟩
            · have hNe5d : (BitVec.setWidth 32
                  (hostBs[hostBs.length - 1]'(by omega)).toBitVec == 93#32) = false := by
                rw [beq_eq_false_iff_ne]; intro heq
                exact h5d ((bv8_zext32_eq_iff _ 0x5d).mp heq)
              have hIpEq6 : hostIp? = parseIpv6Asc hostBs := by
                dsimp only [hostIp?]; rw [h4N, hGetLast]
                have hf : (some (hostBs[hostBs.length - 1]'(by omega)) == some 0x5d) = false := by
                  rw [beq_eq_false_iff_ne]; intro heq; exact h5d (Option.some.inj heq)
                simp [hf]
              exact ⟨fun ht => absurd (hNe5d.symm.trans ht) (by decide),
                fun _ => hJbare () m2 ⟨hIpEq6, hm2, hNull2, hDisj2⟩⟩
          · have hNe5b : (BitVec.setWidth 32 (hostBs[0]'(by omega)).toBitVec == 91#32) = false := by
              rw [beq_eq_false_iff_ne]; intro heq; exact h5b ((bv8_zext32_eq_iff _ 0x5b).mp heq)
            have hIpEq6 : hostIp? = parseIpv6Asc hostBs := by
              dsimp only [hostIp?]; rw [h4N, hGet0]
              simp [beq_eq_false_iff_ne.mpr h5b]
            exact ⟨fun ht => absurd (hNe5b.symm.trans ht) (by decide),
              fun _ => hJbare () m2 ⟨hIpEq6, hm2, hNull2, hDisj2⟩⟩
        · have hUgeF : (4#64 : BitVec 64).ule hostLen = false := by
            simp only [BitVec.ule, ← hHostLen, show (4#64 : BitVec 64).toNat = 4 from rfl,
              decide_eq_false_iff_not]; exact hGe4
          have hIpEq6 : hostIp? = parseIpv6Asc hostBs := by
            dsimp only [hostIp?]; rw [h4N]; simp [hGe4]
          exact ⟨fun ht => absurd (hUgeF.symm.trans ht) (by decide),
            fun _ => hJbare () m2 ⟨hIpEq6, hm2, hNull2, hDisj2⟩⟩
    by_cases hBad4 : hostLen.ult 7#64 = true ∨ (15#64).ult hostLen = true
    · have hLB : hostBs.length < 7 ∨ 15 < hostBs.length := by
        rcases hBad4 with h | h
        · left; simp only [BitVec.ult, ← hHostLen, show (7#64 : BitVec 64).toNat = 7 from rfl,
            decide_eq_true_eq] at h; exact h
        · right; simp only [BitVec.ult, ← hHostLen, show (15#64 : BitVec 64).toNat = 15 from rfl,
            decide_eq_true_eq] at h; exact h
      refine wpRoInd_call_has hV4 (fun r m' => r.1 = 0#32 ∧ m' = m1) ?_ ?_
      · dsimp only [bsslX509ParseIpv4Spec, vals, Arg.val]
        rw [ite_eq_left (hBad4.elim (fun h => Or.inr (Or.inr (Or.inl h)))
          (fun h => Or.inr (Or.inr (Or.inr h))))]; exact ⟨rfl, rfl⟩
      · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
        exact wpRoInd_jnz_ne0_0 (hAfterV4 m1 (parseIpv4Asc_of_bad_len hLB) hm1 fun _ => Iff.rfl)
    have hB41 : hostLen.ult 7#64 ≠ true := fun h => hBad4 (Or.inl h)
    have hB42 : (15#64).ult hostLen ≠ true := fun h => hBad4 (Or.inr h)
    cases h4 : parseIpv4Asc hostBs with
    | none =>
      refine wpRoInd_call_has hV4 (fun r m2 => r.1 = 0#32 ∧
          (region pIp 4 ⋆ (region (pIp + 4#64) 12 ⋆ Eq m)) m2) ?_ ?_
      · dsimp only [bsslX509ParseIpv4Spec, vals, Arg.val]
        rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                             · exact hh0 h
                             · exact hpIpNe h
                             · exact hB41 h
                             · exact hB42 h)]
        refine ⟨hostBs, region (pIp + 4#64) 12 ⋆ Eq m, hHostLen, hm1Sp,
          frameBytesReadable_weaken_R hHostfb1 fun _ hmr => ⟨region (pIp + 4#64) 12, by fperm hmr⟩,
          ?_⟩
        rw [h4]; exact fun _ hm2 => ⟨rfl, hm2⟩
      · rintro ⟨rc, ⟨⟩⟩ m2 ⟨hr, hm2Sp⟩; subst hr
        have hm2 := hMerge16 m2 hm2Sp
        exact wpRoInd_jnz_ne0_0 (hAfterV4 m2 h4 hm2
          (sep_eq_same_dom (fun _ _ h1 h2 => region_same_dom h1 h2) hm1 hm2))
    | some v4 =>
      have hv4L : v4.length = 4 := parseIpv4Asc_length h4
      refine wpRoInd_call_has hV4 (fun r m2 => r.1 = 1#32 ∧
          (Eq (v4.At pIp) ⋆ (region (pIp + 4#64) 12 ⋆ Eq m)) m2) ?_ ?_
      · dsimp only [bsslX509ParseIpv4Spec, vals, Arg.val]
        rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                             · exact hh0 h
                             · exact hpIpNe h
                             · exact hB41 h
                             · exact hB42 h)]
        refine ⟨hostBs, region (pIp + 4#64) 12 ⋆ Eq m, hHostLen, hm1Sp,
          frameBytesReadable_weaken_R hHostfb1 fun _ hmr => ⟨region (pIp + 4#64) 12, by fperm hmr⟩,
          ?_⟩
        rw [h4]; exact fun _ hm2 => ⟨rfl, hm2⟩
      · rintro ⟨rc, ⟨⟩⟩ m2 ⟨hr, hm2⟩; subst hr
        have hdom12 : ∀ a, a ∈ m1 ↔ a ∈ m2 := by
          have hm2r : (region pIp 16 ⋆ Eq m) m2 :=
            hMerge16 m2 (bytes_to_region_sep hv4L hm2)
          exact sep_eq_same_dom (fun _ _ h1 h2 => region_same_dom h1 h2) hm1 hm2r
        have hHostIp4 : hostIp? = some v4 := by dsimp only [hostIp?]; rw [h4]
        refine wpRoInd_jnz_ne0_1 (hJs (4#64, ()) m2
          ⟨by rw [hHostIp4]; dsimp only [sanIpLenBv]; rw [hv4L],
           nullReserved_of_same_dom hdom12 hNull1',
           fun hd => mem_inter_ro_of_same_dom hdom12 (hDisj1 hd),
           by rw [hHostIp4]; dsimp only [sanIpState]; rw [hv4L]; fperm hm2⟩)

#assert_std3 bssl_x509_san_matches_host_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
