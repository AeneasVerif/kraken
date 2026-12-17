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
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `bssl_x509_parse_ipv6`

Proves `bssl_x509_parse_ipv6_wp` against `bsslX509ParseIpv6Spec ro`:
strict RFC 4291 / BoringSSL IPv6 ASCII parser (single `::` compression, embedded trailing IPv4,
exact 16-byte big-endian output) matching `Ref.WebPki.parseIpv6Asc`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-! ## 1. Pure List, `splitByteAux`, `splitDoubleColonAux`, & `parseIpv6Asc` Lemmas -/

private theorem splitByteAux_cons_acc_v6 (sep : UInt8) :
    ∀ (bs acc : List UInt8),
      splitByteAux sep bs acc =
        match splitByteAux sep bs [] with
        | [] => [acc.reverse]
        | hd :: tl => (acc.reverse ++ hd) :: tl
  | [], _ => by simp [splitByteAux]
  | b :: rest, acc => by
    unfold splitByteAux; by_cases hb : b = sep
    · subst hb; simp only [beq_self_eq_true, ↓reduceIte, List.reverse_nil, List.append_nil]
    · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte]
      rw [splitByteAux_cons_acc_v6 sep rest (b :: acc), splitByteAux_cons_acc_v6 sep rest [b]]
      cases splitByteAux sep rest [] <;> simp [List.reverse_cons, List.append_assoc]
private theorem splitByteAux_nonempty_v6 (sep : UInt8) :
    ∀ (bs acc : List UInt8), splitByteAux sep bs acc ≠ []
  | [], _ => by simp [splitByteAux]
  | b :: rest, acc => by
    unfold splitByteAux; split; { simp }; { exact splitByteAux_nonempty_v6 sep rest (b :: acc) }
private theorem splitByteAux_nonsep_append_v6 (sep : UInt8) :
    ∀ (ds tail : List UInt8), (∀ c ∈ ds, c ≠ sep) →
      splitByteAux sep (ds ++ tail) [] =
        match splitByteAux sep tail [] with | [] => [ds] | hd :: tl => (ds ++ hd) :: tl
  | [], tail, _ => by
    cases h : splitByteAux sep tail [] with
    | nil => exact absurd h (splitByteAux_nonempty_v6 sep tail []) | cons _ _ => simp [h]
  | d :: ds, tail, hall => by
    have hne : (d == sep) = false := beq_eq_false_iff_ne.mpr (hall d (by simp))
    simp only [List.cons_append, splitByteAux, hne, Bool.false_eq_true, ↓reduceIte]
    rw [splitByteAux_cons_acc_v6 sep (ds ++ tail) [d],
      splitByteAux_nonsep_append_v6 sep ds tail (fun c hc => hall c (by simp [hc]))]
    cases splitByteAux sep tail [] <;> simp
private theorem splitByteAux_nonsep_sep_cons (sep : UInt8) {ds rest : List UInt8}
    (hall : ∀ c ∈ ds, c ≠ sep) :
    splitByteAux sep (ds ++ sep :: rest) [] = ds :: splitByteAux sep rest [] := by
  rw [splitByteAux_nonsep_append_v6 sep ds (sep :: rest) hall]; simp [splitByteAux]
private theorem splitByteAux_nonsep_nil (sep : UInt8) {ds : List UInt8}
    (hall : ∀ c ∈ ds, c ≠ sep) : splitByteAux sep ds [] = [ds] := by
  simpa [splitByteAux] using splitByteAux_nonsep_append_v6 sep ds [] hall
private theorem mem_takeWhile_v6 {p : UInt8 → Bool} :
    ∀ {l : List UInt8} {x : UInt8}, x ∈ l.takeWhile p → p x = true
  | [], _, hx => by simp at hx
  | a :: rest, x, hx => by
    rw [List.takeWhile_cons] at hx; cases hpa : p a
    · simp [hpa] at hx
    · simp only [hpa, ↓reduceIte, List.mem_cons] at hx
      exact hx.elim (fun h => h ▸ hpa) mem_takeWhile_v6
private theorem takeWhile_append_drop_v6 (p : UInt8 → Bool) :
    ∀ (l : List UInt8), l.takeWhile p ++ l.drop (l.takeWhile p).length = l
  | [] => rfl
  | a :: rest => by
    rw [List.takeWhile_cons]; cases hpa : p a
    · simp
    · simp only [↓reduceIte, List.length_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (a :: ·) (takeWhile_append_drop_v6 p rest)
private theorem drop_takeWhile_head_false (p : UInt8 → Bool) :
    ∀ (l : List UInt8) (x : UInt8) (tl : List UInt8),
      l.drop (l.takeWhile p).length = x :: tl → p x = false
  | [], _, _, h => by simp at h
  | a :: rest, x, tl, h => by
    rw [List.takeWhile_cons] at h; cases hpa : p a
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.drop_zero,
        List.cons.injEq] at h; exact h.1 ▸ hpa
    · simp only [hpa, ↓reduceIte, List.length_cons, List.drop_succ_cons] at h
      exact drop_takeWhile_head_false p rest x tl h

private theorem splitDoubleColonAux_cons_ne (f : Nat) {b0 b1 : UInt8} (tl acc : List UInt8)
    (hne : b0 ≠ 0x3a ∨ b1 ≠ 0x3a) :
    splitDoubleColonAux (f + 1) (b0 :: b1 :: tl) acc =
      splitDoubleColonAux f (b1 :: tl) (b0 :: acc) := by
  conv => lhs; unfold splitDoubleColonAux
  split; · rename_i h; cases h
  · rename_i h; cases h
  · rename_i _ h; cases h; rcases hne with h | h <;> exact absurd rfl h
  · rename_i _ _ _ _ _ h; cases h; rfl

private theorem splitDoubleColonAux_cons_dc (f : Nat) (rest acc : List UInt8) :
    splitDoubleColonAux (f + 1) (0x3a :: 0x3a :: rest) acc =
      match rest with
      | 0x3a :: _ => none
      | _ => match splitDoubleColonAux f rest [] with
        | some none => some (some (acc.reverse, rest))
        | _ => none := by
  conv => lhs; unfold splitDoubleColonAux
  rfl

private theorem splitDoubleColonAux_fuel_indep :
    ∀ (f1 f2 : Nat) (bs acc : List UInt8), bs.length ≤ f1 → bs.length ≤ f2 →
      splitDoubleColonAux f1 bs acc = splitDoubleColonAux f2 bs acc
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, bs, _, h1, _ => by
    have hn : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hn; rfl
  | _ + 1, 0, bs, _, _, h2 => by
    have hn : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hn; rfl
  | f1 + 1, f2 + 1, bs, acc, h1, h2 => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩; { rfl }; { rfl }
    by_cases hbb : b0 = 0x3a ∧ b1 = 0x3a
    · rcases hbb with ⟨rfl, rfl⟩
      rw [splitDoubleColonAux_cons_dc, splitDoubleColonAux_cons_dc]
      have hlen : (0x3a :: 0x3a :: rest : List UInt8).length = rest.length + 2 := rfl
      have hih := splitDoubleColonAux_fuel_indep f1 f2 rest [] (by omega) (by omega)
      cases rest with
      | nil => rw [hih]
      | cons c tl =>
        by_cases hc : c = 0x3a
        · subst hc; rfl
        · split; · rename_i h; cases h; exact absurd rfl hc
          · rw [hih]
    · have hne : b0 ≠ 0x3a ∨ b1 ≠ 0x3a :=
        if h0 : b0 = 0x3a then Or.inr fun h1' => hbb ⟨h0, h1'⟩ else Or.inl h0
      rw [splitDoubleColonAux_cons_ne f1 rest acc hne,
        splitDoubleColonAux_cons_ne f2 rest acc hne]
      have hlen : (b0 :: b1 :: rest).length = (b1 :: rest).length + 1 := rfl
      exact splitDoubleColonAux_fuel_indep f1 f2 (b1 :: rest) (b0 :: acc) (by omega) (by omega)

private theorem splitDoubleColonAux_acc :
    ∀ (f : Nat) (bs acc : List UInt8),
      splitDoubleColonAux f bs acc =
        match splitDoubleColonAux f bs [] with
        | none => none
        | some none => some none
        | some (some (l, r)) => some (some (acc.reverse ++ l, r))
  | 0, _, _ => rfl
  | f + 1, bs, acc => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩; { rfl }; { rfl }
    by_cases hbb : b0 = 0x3a ∧ b1 = 0x3a
    · rcases hbb with ⟨rfl, rfl⟩
      rw [splitDoubleColonAux_cons_dc, splitDoubleColonAux_cons_dc]
      cases rest with
      | nil => cases splitDoubleColonAux f [] [] with | none => rfl | some o => cases o <;> simp
      | cons c tl =>
        by_cases hc : c = 0x3a
        · subst hc; rfl
        · split; · rename_i h; cases h; exact absurd rfl hc
          · cases splitDoubleColonAux f (c :: tl) [] with
            | none => rfl | some o => cases o <;> simp
    · have hne : b0 ≠ 0x3a ∨ b1 ≠ 0x3a :=
        if h0 : b0 = 0x3a then Or.inr fun h1' => hbb ⟨h0, h1'⟩ else Or.inl h0
      rw [splitDoubleColonAux_cons_ne f rest acc hne, splitDoubleColonAux_cons_ne f rest [] hne,
        splitDoubleColonAux_acc f (b1 :: rest) (b0 :: acc),
        splitDoubleColonAux_acc f (b1 :: rest) [b0]]
      cases splitDoubleColonAux f (b1 :: rest) [] with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl | some lr => simp [List.reverse_cons, List.append_assoc]

private theorem splitDoubleColonAux_noncolon_append :
    ∀ (tok rest : List UInt8), (∀ c ∈ tok, c ≠ 0x3a) →
      splitDoubleColonAux (tok ++ rest).length (tok ++ rest) [] =
        match splitDoubleColonAux rest.length rest [] with
        | none => none | some none => some none | some (some (l, r)) => some (some (tok ++ l, r))
  | [], rest, _ => by
    simp only [List.nil_append]
    cases splitDoubleColonAux rest.length rest [] with
    | none => rfl | some o => cases o with | none => rfl | some _ => simp
  | a :: tok, rest, hall => by
    have haNe : a ≠ 0x3a := hall a (by simp)
    have htl : ∀ c ∈ tok, c ≠ 0x3a := fun c hc => hall c (by simp [hc])
    cases htr : tok ++ rest with
    | nil =>
      rcases List.append_eq_nil_iff.mp htr with ⟨rfl, rfl⟩; rfl
    | cons b tl =>
      have hlen : (a :: (tok ++ rest)).length = (tok ++ rest).length + 1 := rfl
      rw [List.cons_append, hlen, htr, splitDoubleColonAux_cons_ne _ tl [] (Or.inl haNe),
        ← htr, splitDoubleColonAux_acc, splitDoubleColonAux_noncolon_append tok rest htl]
      cases splitDoubleColonAux rest.length rest [] with
      | none => rfl | some o => cases o with | none => rfl | some _ => simp

private theorem splitDoubleColonAux_single_colon {c : UInt8} {rest : List UInt8} (hc : c ≠ 0x3a) :
    splitDoubleColonAux (0x3a :: c :: rest).length (0x3a :: c :: rest) [] =
      match splitDoubleColonAux (c :: rest).length (c :: rest) [] with
      | none => none | some none => some none
      | some (some (l, r)) => some (some (0x3a :: l, r)) := by
  have hlen : (0x3a :: c :: rest).length = (c :: rest).length + 1 := rfl
  rw [hlen, splitDoubleColonAux_cons_ne _ rest [] (Or.inr hc), splitDoubleColonAux_acc]
  rcases splitDoubleColonAux (c :: rest).length (c :: rest) [] with _ | (_ | _) <;> simp
private theorem splitDoubleColonAux_dc (rest : List UInt8) :
    splitDoubleColonAux (0x3a :: 0x3a :: rest).length (0x3a :: 0x3a :: rest) [] =
      match rest with
      | 0x3a :: _ => none
      | _ => match splitDoubleColonAux rest.length rest [] with
        | some none => some (some ([], rest)) | _ => none := by
  have hlen : (0x3a :: 0x3a :: rest).length = (rest.length + 1) + 1 := rfl
  rw [hlen, splitDoubleColonAux_cons_dc]
  cases rest with
  | nil => rfl
  | cons c tl =>
    by_cases hc : c = 0x3a
    · subst hc; rfl
    · have hfi := splitDoubleColonAux_fuel_indep ((c :: tl).length + 1) (c :: tl).length
        (c :: tl) [] (by omega) (Nat.le_refl _)
      split; · rename_i h; cases h; exact absurd rfl hc
      · rw [hfi]; simp
private theorem splitDoubleColonAux_dc_cons_ne {c : UInt8} (tl : List UInt8) (hc : c ≠ 0x3a) :
    splitDoubleColonAux (0x3a :: 0x3a :: c :: tl).length (0x3a :: 0x3a :: c :: tl) [] =
      match splitDoubleColonAux (c :: tl).length (c :: tl) [] with
      | some none => some (some ([], c :: tl)) | _ => none := by
  rw [splitDoubleColonAux_dc (c :: tl)]; split; · rename_i h; cases h; exact absurd rfl hc
  · rfl
private theorem splitDoubleColonAux_dc_triple (tl : List UInt8) :
    splitDoubleColonAux (0x3a :: 0x3a :: 0x3a :: tl).length
      (0x3a :: 0x3a :: 0x3a :: tl) [] = none := rfl
private theorem splitDoubleColonAux_head_ne_colon_lhs {c2 : UInt8} {tl2 l r : List UInt8}
    (hc2 : c2 ≠ 0x3a)
    (h : splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] = some (some (l, r))) :
    ∃ lt, l = c2 :: lt := by
  cases tl2 with
  | nil => simp [splitDoubleColonAux] at h
  | cons c3 tl3 =>
    have hlen : (c2 :: c3 :: tl3).length = (c3 :: tl3).length + 1 := rfl
    rw [hlen, splitDoubleColonAux_cons_ne _ tl3 [] (Or.inl hc2), splitDoubleColonAux_acc] at h
    rcases h2 : splitDoubleColonAux (c3 :: tl3).length (c3 :: tl3) [] with _ | (_ | ⟨l', r'⟩) <;>
      rw [h2] at h
    · cases h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append] at h; exact ⟨l', h.1.symm⟩
private theorem parseIpv4Asc_length {tok v4 : List UInt8} (h : parseIpv4Asc tok = some v4) :
    v4.length = 4 := by
  unfold parseIpv4Asc at h; split at h; { cases h }
  split at h; { split at h; { cases h; rfl }; { cases h } }; { cases h }
private theorem parseHexU16_length {tok be2 : List UInt8} (h : parseHexU16 tok = some be2) :
    be2.length = 2 := by
  unfold parseHexU16 at h; split at h; · cases h
  cases hm : tok.foldlM (fun acc c => (hexDigitVal? c).map fun d => acc * 16 + d) 0 with
  | none => rw [hm] at h; cases h
  | some _ => rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl
private theorem parseIpv6Side_length_ge2 :
    ∀ (parts : List (List UInt8)) (allowV4 : Bool) (out : List UInt8),
      parts ≠ [] → parseIpv6Side parts allowV4 = some out → 2 ≤ out.length
  | [], _, _, hne, _ => absurd rfl hne
  | [tok], _, _, _, h => by
    unfold parseIpv6Side at h; split at h
    · split at h; { have := parseIpv4Asc_length h; omega }; { cases h }
    · have := parseHexU16_length h; omega
  | tok :: p2 :: rest, allowV4, _, _, h => by
    unfold parseIpv6Side at h; split at h; · cases h
    cases hw : parseHexU16 tok with
    | none => rw [hw] at h; cases h
    | some w =>
      rw [hw] at h; cases ht : parseIpv6Side (p2 :: rest) allowV4 with
      | none => rw [ht] at h; cases h
      | some _ =>
        rw [ht] at h; simp only [Option.some.injEq] at h; subst h
        have := parseHexU16_length hw; simp; omega
private theorem parseIpv6Side_cons_ne_nil {tok : List UInt8} {rest : List (List UInt8)}
    {allowV4 : Bool} (hne : rest ≠ []) :
    parseIpv6Side (tok :: rest) allowV4 =
      if tok.contains 0x2e then none
      else match parseHexU16 tok, parseIpv6Side rest allowV4 with
      | some w, some tl => some (w ++ tl) | _, _ => none := by
  cases rest with | nil => exact absurd rfl hne | cons _ _ => rfl

/-! ## 2. Pure C-Loop Functional Model (`parseIpv6Imp`) & Exact Equivalence with `parseIpv6Asc` -/

private def parseIpv6Finalize (seenDc : Bool) (head tail : List UInt8) : Option (List UInt8) :=
  if !seenDc then if head.length == 16 then some head else none
  else if decide (head.length + tail.length ≥ 16) then none
  else some (head ++ List.replicate (16 - (head.length + tail.length)) 0 ++ tail)

private def parseIpv6LoopAux :
    Nat → List UInt8 → Nat → Bool → Bool → List UInt8 → List UInt8 → Option (List UInt8)
  | 0, _, _, _, seenDc, head, tail => parseIpv6Finalize seenDc head tail
  | fuel + 1, bs, pos, first, seenDc, head, tail =>
    if decide (pos ≥ bs.length) then parseIpv6Finalize seenDc head tail
    else
      let step1? : Option (Nat × Bool × Bool) :=
        if !first then
          if bs.getD pos 0 != 0x3a then none
          else
            let p1 := pos + 1
            if decide (p1 ≥ bs.length) then none
            else if bs.getD p1 0 == 0x3a then
              if seenDc then none
              else let p2 := p1 + 1; some (p2, true, decide (p2 = bs.length))
            else some (p1, seenDc, false)
        else some (pos, seenDc, false)
      match step1? with
      | none => none
      | some (pos1, seenDc1, doBreak) =>
        if doBreak then parseIpv6Finalize seenDc1 head tail
        else
          let tok := (bs.drop pos1).takeWhile (· != 0x3a)
          let pos2 := pos1 + tok.length
          if tok.isEmpty then none
          else if tok.contains 0x2e then
            if pos2 != bs.length || decide (head.length + tail.length + 4 > 16) then none
            else match parseIpv4Asc tok with
            | none => none
            | some v4 =>
              if !seenDc1 then parseIpv6Finalize false (head ++ v4) tail
              else parseIpv6Finalize true head (tail ++ v4)
          else if decide (head.length + tail.length + 2 > 16) then none
          else match parseHexU16 tok with
          | none => none
          | some be2 =>
            if !seenDc1 then parseIpv6LoopAux fuel bs pos2 false false (head ++ be2) tail
            else parseIpv6LoopAux fuel bs pos2 false true head (tail ++ be2)

private def parseIpv6Imp (bs : List UInt8) : Option (List UInt8) :=
  if decide (bs.length < 2) || decide (bs.length > 45) then none
  else if bs.getD 0 0 == 0x3a then
    if bs.getD 1 0 != 0x3a then none
    else if bs.length == 2 then some (List.replicate 16 0)
    else parseIpv6LoopAux bs.length bs 2 true true [] []
  else parseIpv6LoopAux bs.length bs 0 true false [] []

private theorem parseIpv6LoopAux_fuel_indep :
    ∀ (f1 f2 : Nat) (bs : List UInt8) (pos : Nat) (first seenDc : Bool) (head tail : List UInt8),
      bs.length - pos ≤ f1 → bs.length - pos ≤ f2 →
      parseIpv6LoopAux f1 bs pos first seenDc head tail =
        parseIpv6LoopAux f2 bs pos first seenDc head tail
  | 0, 0, _, _, _, _, _, _, _, _ => rfl
  | 0, _ + 1, bs, pos, _, _, _, _, h1, _ => by
    unfold parseIpv6LoopAux; simp [show pos ≥ bs.length by omega]
  | _ + 1, 0, bs, pos, _, _, _, _, _, h2 => by
    unfold parseIpv6LoopAux; simp [show pos ≥ bs.length by omega]
  | f1 + 1, f2 + 1, bs, pos, first, seenDc, head, tail, h1, h2 => by
    unfold parseIpv6LoopAux
    by_cases hge : pos ≥ bs.length
    · simp [hge]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      generalize hst : (if (!first) = true then
          if (bs.getD pos 0 != 0x3a) = true then none
          else if decide (pos + 1 ≥ bs.length) = true then none
          else if (bs.getD (pos + 1) 0 == 0x3a) = true then
            if seenDc = true then none
            else some (pos + 1 + 1, true, decide (pos + 1 + 1 = bs.length))
          else some (pos + 1, seenDc, false)
        else some (pos, seenDc, false)) = st1
      have hpos1Ge : ∀ p1 s1 b1, st1 = some (p1, s1, b1) → pos ≤ p1 := by
        intro p1 s1 b1 hs; rw [← hst] at hs
        cases first
        · simp only [Bool.not_false, ↓reduceIte] at hs
          split at hs; · cases hs
          split at hs; · cases hs
          split at hs
          · split at hs; { cases hs }; { cases hs; omega }
          · cases hs; omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hs; omega
      cases st1 with
      | none => rfl
      | some triple =>
        rcases triple with ⟨pos1, seenDc1, doBreak⟩
        have hle1 : pos ≤ pos1 := hpos1Ge pos1 seenDc1 doBreak rfl
        dsimp only; split; · rfl
        split; · rfl
        rename_i hneTok
        have hTokPos : 0 < ((bs.drop pos1).takeWhile (· != 0x3a)).length := by
          cases h : (bs.drop pos1).takeWhile (· != 0x3a) with
          | nil => simp [h] at hneTok | cons _ _ => simp
        split; { rfl }; split; { rfl }
        cases parseHexU16 ((bs.drop pos1).takeWhile (· != 0x3a)) with
        | none => rfl
        | some be2 =>
          dsimp only; split <;>
            exact parseIpv6LoopAux_fuel_indep f1 f2 bs _ false _ _ _ (by omega) (by omega)

private theorem getD_eq_head_drop {bs : List UInt8} {pos : Nat} {x : UInt8} {tl : List UInt8}
    (h : bs.drop pos = x :: tl) : bs.getD pos 0 = x := by
  have hlt : pos < bs.length := Nat.lt_of_not_ge fun hge => by
    rw [List.drop_eq_nil_of_le hge] at h; cases h
  have h1 := List.drop_eq_getElem_cons hlt; rw [h] at h1; cases h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

private abbrev parseIpv6AfterTok (fuel : Nat) (bs : List UInt8) (pos1 : Nat) (seenDc1 : Bool)
    (head tail : List UInt8) : Option (List UInt8) :=
  let tok := (bs.drop pos1).takeWhile (· != 0x3a)
  let pos2 := pos1 + tok.length
  if tok.isEmpty then none
  else if tok.contains 0x2e then
    if pos2 != bs.length || decide (head.length + tail.length + 4 > 16) then none
    else match parseIpv4Asc tok with
    | none => none
    | some v4 =>
      if !seenDc1 then parseIpv6Finalize false (head ++ v4) tail
      else parseIpv6Finalize true head (tail ++ v4)
  else if decide (head.length + tail.length + 2 > 16) then none
  else match parseHexU16 tok with
  | none => none
  | some be2 =>
    if !seenDc1 then parseIpv6LoopAux fuel bs pos2 false false (head ++ be2) tail
    else parseIpv6LoopAux fuel bs pos2 false true head (tail ++ be2)

private theorem parseIpv6LoopAux_unfold_true {bs head tail : List UInt8} {p fuel : Nat}
    {seenDc : Bool} (hlt : p < bs.length) (hfl : bs.length - p ≤ fuel) :
    parseIpv6AfterTok fuel bs p seenDc head tail =
      parseIpv6LoopAux (bs.length - p) bs p true seenDc head tail := by
  have hfa : bs.length - p = (bs.length - p - 1) + 1 := by omega
  conv => rhs; rw [hfa]; unfold parseIpv6LoopAux
  simp only [show ¬ (p ≥ bs.length) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true]
  dsimp only [parseIpv6AfterTok]
  split; { rfl }; split; { rfl }; split; { rfl }
  rename_i hneT _ _
  cases parseHexU16 ((bs.drop p).takeWhile (· != 0x3a)) with
  | none => rfl
  | some _ =>
    dsimp only
    have hTPos : 0 < ((bs.drop p).takeWhile (· != 0x3a)).length := by
      cases ht : (bs.drop p).takeWhile (· != 0x3a) with
      | nil => simp [ht] at hneT | cons _ _ => simp
    split <;> exact parseIpv6LoopAux_fuel_indep _ _ bs _ false _ _ _ (by omega) (by omega)

private theorem parseIpv6LoopAux_step_colon_right {bs head tail : List UInt8} {pos : Nat}
    (hlt : pos < bs.length) (hColon : bs.getD pos 0 = 0x3a) :
    parseIpv6LoopAux (bs.length - pos + 1) bs pos false true head tail =
      if decide (pos + 1 ≥ bs.length) then none
      else if bs.getD (pos + 1) 0 == 0x3a then none
      else parseIpv6LoopAux (bs.length - (pos + 1)) bs (pos + 1) true true head tail := by
  conv => lhs; unfold parseIpv6LoopAux
  simp only [show ¬ (pos ≥ bs.length) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, hColon, bne_self_eq_false]
  by_cases hGe1 : pos + 1 ≥ bs.length
  · simp [hGe1]
  · simp only [hGe1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hC1 : bs.getD (pos + 1) 0 = 0x3a
    · simp only [hC1, beq_self_eq_true, ↓reduceIte]
    · simp only [beq_eq_false_iff_ne.mpr hC1, Bool.false_eq_true, ↓reduceIte]
      exact parseIpv6LoopAux_unfold_true (by omega) (by omega)

private theorem parseIpv6LoopAux_step_colon_left {bs head : List UInt8} {pos : Nat}
    (hlt : pos < bs.length) (hColon : bs.getD pos 0 = 0x3a) :
    parseIpv6LoopAux (bs.length - pos + 1) bs pos false false head [] =
      if decide (pos + 1 ≥ bs.length) then none
      else if bs.getD (pos + 1) 0 == 0x3a then
        if decide (pos + 2 = bs.length) then parseIpv6Finalize true head []
        else parseIpv6LoopAux (bs.length - (pos + 2)) bs (pos + 2) true true head []
      else parseIpv6LoopAux (bs.length - (pos + 1)) bs (pos + 1) true false head [] := by
  conv => lhs; unfold parseIpv6LoopAux
  simp only [show ¬ (pos ≥ bs.length) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, hColon, bne_self_eq_false]
  by_cases hGe1 : pos + 1 ≥ bs.length
  · simp [hGe1]
  · simp only [hGe1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hC1 : bs.getD (pos + 1) 0 = 0x3a
    · simp only [hC1, beq_self_eq_true, ↓reduceIte, show pos + 1 + 1 = pos + 2 by omega]
      by_cases hEnd2 : pos + 2 = bs.length
      · simp [hEnd2]
      · simp only [hEnd2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact parseIpv6LoopAux_unfold_true (by omega) (by omega)
    · simp only [beq_eq_false_iff_ne.mpr hC1, Bool.false_eq_true, ↓reduceIte]
      exact parseIpv6LoopAux_unfold_true (by omega) (by omega)

private theorem getLast?_append_cons {a b : List UInt8} {x : UInt8} :
    (a ++ x :: b).getLast? = (x :: b).getLast? := by
  induction a with
  | nil => rfl
  | cons h t ih =>
    cases t with
    | nil => rfl
    | cons t0 tt =>
      change (h :: t0 :: (tt ++ x :: b)).getLast? = (x :: b).getLast?
      rw [List.getLast?_cons_cons]; exact ih

private theorem parseIpv6LoopAux_right :
    ∀ (k : Nat) (bs : List UInt8) (pos : Nat) (head tail : List UInt8),
      bs.length - pos ≤ k → pos < bs.length →
      parseIpv6LoopAux (bs.length - pos) bs pos true true head tail =
        let rest := bs.drop pos
        if splitDoubleColonAux rest.length rest [] ≠ some none then none
        else if rest.getD 0 0 == 0x3a || rest.getLast? == some 0x3a then none
        else match parseIpv6Side (splitByteAux 0x3a rest []) true with
        | none => none
        | some rb => parseIpv6Finalize true head (tail ++ rb) := by
  intro k; induction k with
  | zero => intro bs pos _ _ hk hlt; omega
  | succ k ih =>
    intro bs pos head tail hk hlt
    rw [show bs.length - pos = (bs.length - pos - 1) + 1 by omega]; unfold parseIpv6LoopAux
    simp only [show ¬ (pos ≥ bs.length) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true]
    generalize hrestDef : bs.drop pos = rest
    generalize htokDef : rest.takeWhile (· != 0x3a) = tok
    generalize haftDef : rest.drop tok.length = after
    have hDecomp : rest = tok ++ after := by
      rw [← haftDef, ← htokDef]; exact (takeWhile_append_drop_v6 _ _).symm
    have hTokNoColon : ∀ c ∈ tok, c ≠ 0x3a := fun c hc => by
      rw [← htokDef] at hc; have h := mem_takeWhile_v6 hc; exact bne_iff_ne.mp h
    have hRestLen : rest.length = bs.length - pos := by rw [← hrestDef, List.length_drop]
    cases hTokCases : tok with
    | nil =>
      cases hr : rest with
      | nil => rw [hr] at hRestLen; simp at hRestLen; omega
      | cons c tl =>
        have hcColon : c = 0x3a := by
          simpa using drop_takeWhile_head_false (· != 0x3a) rest c tl
            (by rw [htokDef, hTokCases, List.length_nil, List.drop_zero, hr])
        subst hcColon; simp
    | cons t0 tr =>
      have hTokPos : 0 < (t0 :: tr).length := by simp
      have hNoC : ∀ c ∈ t0 :: tr, c ≠ 0x3a := fun c hc => hTokNoColon c (by rwa [hTokCases])
      have hRest0F : (rest.getD 0 0 == 0x3a) = false := by
        rw [hDecomp, hTokCases]; exact beq_eq_false_iff_ne.mpr (hNoC t0 (by simp))
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hRest0F, Bool.false_or]
      cases hAft : after with
      | nil =>
        have hRestEqTok : rest = t0 :: tr := by rw [hDecomp, hTokCases, hAft, List.append_nil]
        have hPos2Eq : pos + (t0 :: tr).length = bs.length := by
          have := congrArg List.length hRestEqTok; rw [hRestLen] at this; omega
        have hDcNone : splitDoubleColonAux rest.length rest [] = some none := by
          simpa [hRestEqTok, splitDoubleColonAux] using
            splitDoubleColonAux_noncolon_append (t0 :: tr) [] hNoC
        have hLastF : (rest.getLast? == some 0x3a) = false := beq_eq_false_iff_ne.mpr fun hl =>
          hNoC 0x3a (hRestEqTok ▸ List.mem_of_getLast? hl) rfl
        have hSplit1 : splitByteAux 0x3a rest [] = [t0 :: tr] := by
          rw [hRestEqTok]; exact splitByteAux_nonsep_nil 0x3a hNoC
        simp only [hDcNone, ne_eq, not_true_eq_false, ↓reduceIte, hLastF, Bool.false_eq_true,
          hSplit1, parseIpv6Side]
        by_cases hDot : (t0 :: tr).contains 0x2e = true
        · simp only [hDot, ↓reduceIte, hPos2Eq, bne_self_eq_false, Bool.false_or]
          by_cases hGt : head.length + tail.length + 4 > 16
          · simp only [hGt, decide_true, ↓reduceIte]
            cases hv : parseIpv4Asc (t0 :: tr) with
            | none => rfl
            | some v4 =>
              have := parseIpv4Asc_length hv
              simp [parseIpv6Finalize, show head.length + (tail.length + v4.length) ≥ 16 by omega]
          · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr hDot, Bool.false_eq_true, ↓reduceIte]
          by_cases hGt : head.length + tail.length + 2 > 16
          · simp only [hGt, decide_true, ↓reduceIte]
            cases hw : parseHexU16 (t0 :: tr) with
            | none => rfl
            | some be2 =>
              have := parseHexU16_length hw
              simp [parseIpv6Finalize, show head.length + (tail.length + be2.length) ≥ 16 by omega]
          · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases parseHexU16 (t0 :: tr) with
            | none => rfl
            | some _ =>
              cases bs.length - pos - 1 with
              | zero => rfl
              | succ _ =>
                unfold parseIpv6LoopAux
                simp only [decide_eq_true (by omega : pos + (t0 :: tr).length ≥ bs.length),
                  ↓reduceIte]
      | cons x aftTail =>
        have hxColon : x = 0x3a := by
          simpa using drop_takeWhile_head_false (· != 0x3a) rest x aftTail
            (by rw [htokDef, haftDef, hAft])
        subst hxColon
        have hRestEq : rest = (t0 :: tr) ++ 0x3a :: aftTail := by rw [hDecomp, hTokCases, hAft]
        have hPos2Lt : pos + (t0 :: tr).length < bs.length := by
          have := congrArg List.length hRestEq; rw [hRestLen] at this
          simp only [List.length_append, List.length_cons] at this ⊢; omega
        have hSplitCons : splitByteAux 0x3a rest [] = (t0 :: tr) :: splitByteAux 0x3a aftTail [] :=
          by rw [hRestEq]; exact splitByteAux_nonsep_sep_cons 0x3a hNoC
        have hNeLen : (pos + (t0 :: tr).length != bs.length) = true := bne_iff_ne.mpr (by omega)
        by_cases hDot : (t0 :: tr).contains 0x2e = true
        · simp only [hDot, ↓reduceIte, hNeLen, Bool.true_or]; split; { rfl }; split; { rfl }
          rw [hSplitCons, parseIpv6Side_cons_ne_nil (splitByteAux_nonempty_v6 0x3a aftTail [])]
          simp only [hDot, ↓reduceIte]
        · have hDotF : (t0 :: tr).contains 0x2e = false := Bool.eq_false_iff.mpr hDot
          simp only [hDotF, Bool.false_eq_true, ↓reduceIte]
          by_cases hGt : head.length + tail.length + 2 > 16
          · simp only [hGt, decide_true, ↓reduceIte]; split; { rfl }; split; { rfl }
            cases hps : parseIpv6Side (splitByteAux 0x3a rest []) true with
            | none => rfl
            | some rb =>
              have := parseIpv6Side_length_ge2 _ true rb
                (splitByteAux_nonempty_v6 0x3a rest []) hps
              simp [parseIpv6Finalize, show head.length + (tail.length + rb.length) ≥ 16 by omega]
          · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases hw : parseHexU16 (t0 :: tr) with
            | none =>
              dsimp only; split; { rfl }; split; { rfl }
              rw [hSplitCons, parseIpv6Side_cons_ne_nil (splitByteAux_nonempty_v6 0x3a aftTail [])]
              simp only [hDotF, Bool.false_eq_true, ↓reduceIte, hw]
            | some be2 =>
              have hDropPos2 : bs.drop (pos + (t0 :: tr).length) = 0x3a :: aftTail := by
                rw [← List.drop_drop, hrestDef, ← hTokCases, haftDef, hAft]
              have hGetPos2 := getD_eq_head_drop hDropPos2
              dsimp only
              rw [parseIpv6LoopAux_fuel_indep (bs.length - pos - 1)
                (bs.length - (pos + (t0 :: tr).length) + 1) bs (pos + (t0 :: tr).length) false true
                head (tail ++ be2) (by omega) (by omega),
                parseIpv6LoopAux_step_colon_right hPos2Lt hGetPos2]
              cases hAftTail : aftTail with
              | nil =>
                have hEnd : pos + (t0 :: tr).length + 1 ≥ bs.length := by
                  have := congrArg List.length hRestEq; rw [hRestLen, hAftTail] at this
                  rw [List.length_append, List.length_singleton] at this; omega
                have hLastColon : rest.getLast? = some 0x3a := by
                  rw [hRestEq, hAftTail, getLast?_append_cons]; rfl
                simp only [hEnd, decide_true, ↓reduceIte, hLastColon, beq_self_eq_true]
                split <;> rfl
              | cons c2 tl2 =>
                have hLt1 : pos + (t0 :: tr).length + 1 < bs.length := by
                  have := congrArg List.length hRestEq; rw [hRestLen, hAftTail] at this
                  simp only [List.length_append, List.length_cons] at this ⊢; omega
                have hDrop1 : bs.drop (pos + (t0 :: tr).length + 1) = c2 :: tl2 := by
                  have h1 := congrArg (List.drop 1) hDropPos2
                  rw [List.drop_drop] at h1; simpa [hAftTail] using h1
                have hGet1 := getD_eq_head_drop hDrop1
                simp only [show ¬ (pos + (t0 :: tr).length + 1 ≥ bs.length) by omega, decide_false,
                  Bool.false_eq_true, ↓reduceIte, hGet1]
                by_cases hc2 : c2 = 0x3a
                · subst hc2; simp only [beq_self_eq_true, ↓reduceIte]
                  have hDcBad : splitDoubleColonAux rest.length rest [] ≠ some none := by
                    rw [hRestEq, hAftTail, splitDoubleColonAux_noncolon_append (t0 :: tr) _ hNoC]
                    cases tl2 with
                    | nil => simp [splitDoubleColonAux]
                    | cons c3 tl3 =>
                      by_cases h3 : c3 = 0x3a
                      · subst h3; rw [splitDoubleColonAux_dc_triple]; simp
                      · rw [splitDoubleColonAux_dc_cons_ne tl3 h3]
                        cases splitDoubleColonAux (c3 :: tl3).length (c3 :: tl3) [] with
                        | none => simp | some o => cases o <;> simp
                  simp [hDcBad]
                · have hc2F : (c2 == 0x3a) = false := beq_eq_false_iff_ne.mpr hc2
                  simp only [hc2F, Bool.false_eq_true, ↓reduceIte]
                  rw [ih bs (pos + (t0 :: tr).length + 1) head (tail ++ be2) (by omega) hLt1,
                    hDrop1]
                  have hDcEq : splitDoubleColonAux rest.length rest [] = some none ↔
                      splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] = some none := by
                    rw [hRestEq, hAftTail, splitDoubleColonAux_noncolon_append (t0 :: tr) _ hNoC,
                      splitDoubleColonAux_single_colon hc2]
                    cases splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] with
                    | none => simp | some o => cases o <;> simp
                  have hLastEq : rest.getLast? = (c2 :: tl2).getLast? := by
                    rw [hRestEq, hAftTail, getLast?_append_cons]; rfl
                  rw [hLastEq, hSplitCons, hAftTail,
                    parseIpv6Side_cons_ne_nil (splitByteAux_nonempty_v6 0x3a (c2 :: tl2) [])]
                  simp only [hDotF, Bool.false_eq_true, ↓reduceIte, hw, List.getD_cons_zero, hc2F,
                    Bool.false_or]
                  by_cases hDcN : splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] = some none
                  · simp only [hDcN, hDcEq.mpr hDcN, ne_eq, not_true_eq_false, ↓reduceIte]
                    by_cases hL : ((c2 :: tl2).getLast? == some 0x3a) = true
                    · simp only [hL, ite_true]
                    · simp only [hL]
                      cases parseIpv6Side (splitByteAux 0x3a (c2 :: tl2) []) true with
                      | none => rfl | some _ => simp [List.append_assoc]
                  · rw [ite_eq_left hDcN, ite_eq_left (fun h => hDcN (hDcEq.mp h))]

private def parseIpv6LeftSpec (rest head : List UInt8) : Option (List UInt8) :=
  match splitDoubleColonAux rest.length rest [] with
  | none => none
  | some none =>
    if rest.getLast? == some 0x3a then none
    else match parseIpv6Side (splitByteAux 0x3a rest []) true with
    | none => none | some lb => parseIpv6Finalize false (head ++ lb) []
  | some (some (lhs, rhs)) =>
    if (!lhs.isEmpty && (lhs.getD 0 0 == 0x3a || lhs.getLast? == some 0x3a)) ||
       (!rhs.isEmpty && (rhs.getD 0 0 == 0x3a || rhs.getLast? == some 0x3a)) then none
    else
      let lBytes? := if lhs.isEmpty then some []
        else parseIpv6Side (splitByteAux 0x3a lhs []) false
      let rBytes? := if rhs.isEmpty then some []
        else parseIpv6Side (splitByteAux 0x3a rhs []) true
      match lBytes?, rBytes? with
      | some lb, some rb => parseIpv6Finalize true (head ++ lb) rb
      | _, _ => none

private theorem parseIpv6LeftSpec_dc_step {bs head tl2 : List UInt8} {t0 : UInt8} {tr : List UInt8}
    {pos : Nat} (hNoC : ∀ c ∈ t0 :: tr, c ≠ 0x3a)
    (hDrop : bs.drop pos = (t0 :: tr) ++ 0x3a :: 0x3a :: tl2) :
    (if (t0 :: tr).contains 0x2e then none
     else if decide (head.length + 2 > 16) then none
     else match parseHexU16 (t0 :: tr) with
     | none => none
     | some be2 =>
       if decide (pos + (t0 :: tr).length + 2 = bs.length) then
         parseIpv6Finalize true (head ++ be2) []
       else parseIpv6LoopAux (bs.length - (pos + (t0 :: tr).length + 2)) bs
         (pos + (t0 :: tr).length + 2) true true (head ++ be2) []) =
    parseIpv6LeftSpec ((t0 :: tr) ++ 0x3a :: 0x3a :: tl2) head := by
  unfold parseIpv6LeftSpec
  have hRestLen : ((t0 :: tr) ++ 0x3a :: 0x3a :: tl2).length = bs.length - pos := by
    rw [← hDrop, List.length_drop]
  have hTok0F : ((t0 :: tr).getD 0 0 == 0x3a) = false :=
    beq_eq_false_iff_ne.mpr (hNoC t0 (by simp))
  have hTokLastF : ((t0 :: tr).getLast? == some 0x3a) = false :=
    beq_eq_false_iff_ne.mpr fun hl => hNoC 0x3a (List.mem_of_getLast? hl) rfl
  have hSplitTok : splitByteAux 0x3a (t0 :: tr) [] = [t0 :: tr] :=
    splitByteAux_nonsep_nil 0x3a hNoC
  rw [splitDoubleColonAux_noncolon_append (t0 :: tr) _ hNoC]
  cases hTl2 : tl2 with
  | nil =>
    rw [splitDoubleColonAux_dc []]; dsimp only [List.length_nil, splitDoubleColonAux]
    simp only [List.append_nil, List.isEmpty_cons, Bool.not_false, Bool.true_and, hTok0F, hTokLastF,
      Bool.or_self, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hSplitTok, parseIpv6Side]
    by_cases hDot : (t0 :: tr).contains 0x2e = true
    · simp only [hDot, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hDot, Bool.false_eq_true, ↓reduceIte]
      by_cases hGt : head.length + 2 > 16
      · simp only [hGt, decide_true, ↓reduceIte]
        cases hw : parseHexU16 (t0 :: tr) with
        | none => rfl
        | some be2 =>
          have := parseHexU16_length hw
          simp [parseIpv6Finalize, show head.length + be2.length ≥ 16 by omega]
      · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hPosEnd : pos + (t0 :: tr).length + 2 = bs.length := by
          rw [hTl2, List.length_append] at hRestLen
          have : (0x3a :: 0x3a :: ([] : List UInt8)).length = 2 := rfl; omega
        cases parseHexU16 (t0 :: tr) with
        | none => rfl | some _ => simp only [hPosEnd, decide_true, ↓reduceIte]
  | cons c3 tl3 =>
    have hLt2 : pos + (t0 :: tr).length + 2 < bs.length := by
      rw [hTl2, List.length_append] at hRestLen
      have : (0x3a :: 0x3a :: c3 :: tl3 : List UInt8).length = tl3.length + 3 := rfl; omega
    have hDrop2 : bs.drop (pos + (t0 :: tr).length + 2) = c3 :: tl3 := by
      have h1 := congrArg (List.drop ((t0 :: tr).length + 2)) hDrop
      rw [List.drop_drop, ← Nat.add_assoc] at h1; rw [h1, hTl2, List.drop_append]
      simp only [List.drop_eq_nil_of_le (by omega : (t0 :: tr).length ≤ (t0 :: tr).length + 2),
        List.nil_append, show (t0 :: tr).length + 2 - (t0 :: tr).length = 2 by omega]; rfl
    have hNoneR : (c3 = 0x3a ∨ splitDoubleColonAux (c3 :: tl3).length (c3 :: tl3) [] ≠ some none) →
        (if (t0 :: tr).contains 0x2e then none
         else if decide (head.length + 2 > 16) then none
         else match parseHexU16 (t0 :: tr) with
         | none => none
         | some be2 =>
           if decide (pos + (t0 :: tr).length + 2 = bs.length) then
             parseIpv6Finalize true (head ++ be2) []
           else parseIpv6LoopAux (bs.length - (pos + (t0 :: tr).length + 2)) bs
             (pos + (t0 :: tr).length + 2) true true (head ++ be2) []) = none := by
      intro hBad
      by_cases hDot : (t0 :: tr).contains 0x2e = true
      · simp only [hDot, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr hDot, Bool.false_eq_true, ↓reduceIte]
        split; · rfl
        cases parseHexU16 (t0 :: tr) with
        | none => rfl
        | some be2 =>
          simp only [show ¬ (pos + (t0 :: tr).length + 2 = bs.length) by omega, decide_false,
            Bool.false_eq_true, ↓reduceIte]
          rw [parseIpv6LoopAux_right (bs.length - (pos + (t0 :: tr).length + 2)) bs
            (pos + (t0 :: tr).length + 2) (head ++ be2) [] (Nat.le_refl _) hLt2, hDrop2]
          rcases hBad with rfl | hne; { simp }; { dsimp only; rw [ite_eq_left hne] }
    by_cases h3 : c3 = 0x3a
    · subst h3; rw [splitDoubleColonAux_dc_triple]; exact hNoneR (Or.inl rfl)
    · rw [splitDoubleColonAux_dc_cons_ne tl3 h3]
      cases hDc3 : splitDoubleColonAux (c3 :: tl3).length (c3 :: tl3) [] with
      | none => exact hNoneR (Or.inr (by rw [hDc3]; simp))
      | some o =>
        cases o with
        | some _ => exact hNoneR (Or.inr (by rw [hDc3]; simp))
        | none =>
          dsimp only
          simp only [List.append_nil, List.isEmpty_cons, Bool.not_false, Bool.true_and, hTok0F,
            hTokLastF, Bool.or_self, Bool.false_or, hSplitTok, parseIpv6Side]
          by_cases hDot : (t0 :: tr).contains 0x2e = true
          · simp only [hDot, ↓reduceIte]; split <;> rfl
          · simp only [Bool.eq_false_iff.mpr hDot, Bool.false_eq_true, ↓reduceIte]
            by_cases hGt : head.length + 2 > 16
            · simp only [hGt, decide_true, ↓reduceIte]; split; · rfl
              cases hw : parseHexU16 (t0 :: tr) with
              | none => rfl
              | some be2 =>
                have := parseHexU16_length hw
                cases parseIpv6Side (splitByteAux 0x3a (c3 :: tl3) []) true with
                | none => rfl
                | some rb =>
                  simp [parseIpv6Finalize, show head.length + be2.length + rb.length ≥ 16 by omega]
            · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
              cases hw : parseHexU16 (t0 :: tr) with
              | none => dsimp only; split <;> rfl
              | some be2 =>
                simp only [show ¬ (pos + (t0 :: tr).length + 2 = bs.length) by omega, decide_false,
                  Bool.false_eq_true, ↓reduceIte]
                rw [parseIpv6LoopAux_right (bs.length - (pos + (t0 :: tr).length + 2)) bs
                  (pos + (t0 :: tr).length + 2) (head ++ be2) [] (Nat.le_refl _) hLt2, hDrop2]
                dsimp only; rw [hDc3]
                simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.nil_append]
                split; · rfl
                · cases parseIpv6Side (splitByteAux 0x3a (c3 :: tl3) []) true <;> rfl

private theorem parseIpv6LoopAux_left :
    ∀ (k : Nat) (bs : List UInt8) (pos : Nat) (head : List UInt8),
      bs.length - pos ≤ k → pos < bs.length → (bs.drop pos).getD 0 0 ≠ 0x3a →
      parseIpv6LoopAux (bs.length - pos) bs pos true false head [] =
        parseIpv6LeftSpec (bs.drop pos) head := by
  intro k; induction k with
  | zero => intro bs pos _ hk hlt _; omega
  | succ k ih =>
    intro bs pos head hk hlt hFirstNe
    rw [show bs.length - pos = (bs.length - pos - 1) + 1 by omega]; unfold parseIpv6LoopAux
    simp only [show ¬ (pos ≥ bs.length) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true, Bool.not_false]
    generalize hrestDef : bs.drop pos = rest at hFirstNe ⊢
    generalize htokDef : rest.takeWhile (· != 0x3a) = tok
    generalize haftDef : rest.drop tok.length = after
    have hDecomp : rest = tok ++ after := by
      rw [← haftDef, ← htokDef]; exact (takeWhile_append_drop_v6 _ _).symm
    have hTokNoColon : ∀ c ∈ tok, c ≠ 0x3a := fun c hc => by
      rw [← htokDef] at hc; have h := mem_takeWhile_v6 hc; exact bne_iff_ne.mp h
    have hRestLen : rest.length = bs.length - pos := by rw [← hrestDef, List.length_drop]
    cases hTokCases : tok with
    | nil =>
      exfalso; cases hr : rest with
      | nil => rw [hr] at hRestLen; simp at hRestLen; omega
      | cons c tl =>
        have hc : c = 0x3a := by
          simpa using drop_takeWhile_head_false (· != 0x3a) rest c tl
            (by rw [htokDef, hTokCases, List.length_nil, List.drop_zero, hr])
        rw [hr, hc] at hFirstNe; exact hFirstNe rfl
    | cons t0 tr =>
      have hNoC : ∀ c ∈ t0 :: tr, c ≠ 0x3a := fun c hc => hTokNoColon c (by rwa [hTokCases])
      have hTokPos : 0 < (t0 :: tr).length := by simp
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases hAft : after with
      | nil =>
        have hRestEqTok : rest = t0 :: tr := by rw [hDecomp, hTokCases, hAft, List.append_nil]
        have hPos2Eq : pos + (t0 :: tr).length = bs.length := by
          have := congrArg List.length hRestEqTok; rw [hRestLen] at this; omega
        have hDcNone : splitDoubleColonAux rest.length rest [] = some none := by
          simpa [hRestEqTok, splitDoubleColonAux] using
            splitDoubleColonAux_noncolon_append (t0 :: tr) [] hNoC
        have hLastF : (rest.getLast? == some 0x3a) = false := beq_eq_false_iff_ne.mpr fun hl =>
          hNoC 0x3a (hRestEqTok ▸ List.mem_of_getLast? hl) rfl
        have hSplit1 : splitByteAux 0x3a rest [] = [t0 :: tr] := by
          rw [hRestEqTok]; exact splitByteAux_nonsep_nil 0x3a hNoC
        unfold parseIpv6LeftSpec
        simp only [hDcNone, hLastF, Bool.false_eq_true, ↓reduceIte, hSplit1, parseIpv6Side,
          List.length_nil, Nat.add_zero]
        by_cases hDot : (t0 :: tr).contains 0x2e = true
        · simp only [hDot, ↓reduceIte, hPos2Eq, bne_self_eq_false, Bool.false_or]
          by_cases hGt : head.length + 4 > 16
          · simp only [hGt, decide_true, ↓reduceIte]
            cases hv : parseIpv4Asc (t0 :: tr) with
            | none => rfl
            | some v4 =>
              have := parseIpv4Asc_length hv
              simp [parseIpv6Finalize, show head.length + v4.length ≠ 16 by omega]
          · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr hDot, Bool.false_eq_true, ↓reduceIte]
          by_cases hGt : head.length + 2 > 16
          · simp only [hGt, decide_true, ↓reduceIte]
            cases hw : parseHexU16 (t0 :: tr) with
            | none => rfl
            | some be2 =>
              have := parseHexU16_length hw
              simp [parseIpv6Finalize, show head.length + be2.length ≠ 16 by omega]
          · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases parseHexU16 (t0 :: tr) with
            | none => rfl
            | some _ =>
              dsimp only; cases bs.length - pos - 1 with
              | zero => rfl
              | succ _ =>
                unfold parseIpv6LoopAux
                simp only [show decide (pos + (t0 :: tr).length ≥ bs.length) = true from
                  decide_eq_true (by omega), ↓reduceIte]
      | cons x aftTail =>
        have hxColon : x = 0x3a := by
          simpa using drop_takeWhile_head_false (· != 0x3a) rest x aftTail
            (by rw [htokDef, haftDef, hAft])
        subst hxColon
        have hRestEq : rest = (t0 :: tr) ++ 0x3a :: aftTail := by rw [hDecomp, hTokCases, hAft]
        have hPos2Lt : pos + (t0 :: tr).length < bs.length := by
          have := congrArg List.length hRestEq; rw [hRestLen] at this
          simp only [List.length_append, List.length_cons] at this ⊢; omega
        have hNeLen : (pos + (t0 :: tr).length != bs.length) = true := bne_iff_ne.mpr (by omega)
        have hDropPos2 : bs.drop (pos + (t0 :: tr).length) = 0x3a :: aftTail := by
          rw [← List.drop_drop, hrestDef, ← hTokCases, haftDef, hAft]
        have hGetPos2 := getD_eq_head_drop hDropPos2
        cases hAftTail : aftTail with
        | nil =>
          have hEnd : pos + (t0 :: tr).length + 1 ≥ bs.length := by
            have := congrArg List.length hRestEq; rw [hRestLen, hAftTail] at this
            rw [List.length_append, List.length_singleton] at this; omega
          have hDcNone : splitDoubleColonAux rest.length rest [] = some none := by
            rw [hRestEq, hAftTail, splitDoubleColonAux_noncolon_append (t0 :: tr) [0x3a] hNoC]; rfl
          have hLastColon : rest.getLast? = some 0x3a := by
            rw [hRestEq, hAftTail, getLast?_append_cons]; rfl
          unfold parseIpv6LeftSpec
          simp only [hDcNone, hLastColon, beq_self_eq_true, ↓reduceIte]
          by_cases hDot : (t0 :: tr).contains 0x2e = true
          · simp only [hDot, ↓reduceIte, hNeLen, Bool.true_or]
          · simp only [Bool.eq_false_iff.mpr hDot, Bool.false_eq_true, ↓reduceIte]
            split; · rfl
            cases parseHexU16 (t0 :: tr) with
            | none => rfl
            | some be2 =>
              dsimp only
              rw [parseIpv6LoopAux_fuel_indep (bs.length - pos - 1)
                (bs.length - (pos + (t0 :: tr).length) + 1) bs (pos + (t0 :: tr).length)
                false false (head ++ be2) [] (by omega) (by omega),
                parseIpv6LoopAux_step_colon_left hPos2Lt hGetPos2]
              simp only [hEnd, decide_true, ↓reduceIte]
        | cons c2 tl2 =>
          have hLt1 : pos + (t0 :: tr).length + 1 < bs.length := by
            have := congrArg List.length hRestEq; rw [hRestLen, hAftTail] at this
            simp only [List.length_append, List.length_cons] at this ⊢; omega
          have hDrop1 : bs.drop (pos + (t0 :: tr).length + 1) = c2 :: tl2 := by
            have h1 := congrArg (List.drop 1) hDropPos2
            rw [List.drop_drop] at h1; simpa [hAftTail] using h1
          have hGet1 := getD_eq_head_drop hDrop1
          by_cases hc2 : c2 = 0x3a
          · subst hc2
            have hDropDc : bs.drop pos = (t0 :: tr) ++ 0x3a :: 0x3a :: tl2 := by
              rw [hrestDef, hRestEq, hAftTail]
            rw [hRestEq, hAftTail, ← parseIpv6LeftSpec_dc_step hNoC hDropDc]
            simp only [hNeLen, Bool.true_or, ↓reduceIte, List.length_nil, Nat.add_zero]
            by_cases hDot : (t0 :: tr).contains 0x2e = true
            · simp only [hDot, ↓reduceIte]
            · simp only [Bool.eq_false_iff.mpr hDot, Bool.false_eq_true, ↓reduceIte]
              split; · rfl
              cases parseHexU16 (t0 :: tr) with
              | none => rfl
              | some be2 =>
                dsimp only
                rw [parseIpv6LoopAux_fuel_indep (bs.length - pos - 1)
                  (bs.length - (pos + (t0 :: tr).length) + 1) bs (pos + (t0 :: tr).length)
                  false false (head ++ be2) [] (by omega) (by omega),
                  parseIpv6LoopAux_step_colon_left hPos2Lt hGetPos2]
                simp only [show ¬ (pos + (t0 :: tr).length + 1 ≥ bs.length) by omega,
                  decide_false, Bool.false_eq_true, ↓reduceIte, hGet1, beq_self_eq_true]
          · have hc2F : (c2 == 0x3a) = false := beq_eq_false_iff_ne.mpr hc2
            have hDcSingle : splitDoubleColonAux rest.length rest [] =
                match splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] with
                | none => none | some none => some none
                | some (some (l, r)) => some (some ((t0 :: tr) ++ 0x3a :: l, r)) := by
              rw [hRestEq, hAftTail, splitDoubleColonAux_noncolon_append (t0 :: tr) _ hNoC,
                splitDoubleColonAux_single_colon hc2]
              cases splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] with
              | none => rfl | some o => cases o with | none => rfl | some _ => simp
            have hLastEq : rest.getLast? = (c2 :: tl2).getLast? := by
              rw [hRestEq, hAftTail, getLast?_append_cons]; rfl
            have hSplitRest : splitByteAux 0x3a rest [] =
                (t0 :: tr) :: splitByteAux 0x3a (c2 :: tl2) [] := by
              rw [hRestEq, hAftTail]; exact splitByteAux_nonsep_sep_cons 0x3a hNoC
            have hTok0F : ((t0 :: tr).getD 0 0 == 0x3a) = false :=
              beq_eq_false_iff_ne.mpr (hNoC t0 (by simp))
            unfold parseIpv6LeftSpec
            by_cases hDot : (t0 :: tr).contains 0x2e = true
            · simp only [hDot, ↓reduceIte, hNeLen, Bool.true_or, hDcSingle]
              rcases splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] with _ | (_ | ⟨l, r⟩)
              · rfl
              · dsimp only; split; · rfl
                rw [hSplitRest,
                  parseIpv6Side_cons_ne_nil (splitByteAux_nonempty_v6 0x3a (c2 :: tl2) [])]
                simp only [hDot, ↓reduceIte]
              · dsimp only
                have hLne : ((t0 :: tr) ++ 0x3a :: l).isEmpty = false := rfl
                simp only [hLne, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                split; · rfl
                rw [splitByteAux_nonsep_sep_cons 0x3a hNoC,
                  parseIpv6Side_cons_ne_nil (splitByteAux_nonempty_v6 0x3a l [])]
                simp only [hDot, ↓reduceIte]
            · have hDotF : (t0 :: tr).contains 0x2e = false := Bool.eq_false_iff.mpr hDot
              simp only [hDotF, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
              by_cases hGt : head.length + 2 > 16
              · simp only [hGt, decide_true, ↓reduceIte, hDcSingle]
                rcases splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] with _ | (_ | ⟨l, r⟩)
                · rfl
                · dsimp only; split; · rfl
                  cases hps : parseIpv6Side (splitByteAux 0x3a rest []) true with
                  | none => rfl
                  | some lb =>
                    have := parseIpv6Side_length_ge2 _ true lb
                      (splitByteAux_nonempty_v6 0x3a rest []) hps
                    simp [parseIpv6Finalize, show head.length + lb.length ≠ 16 by omega]
                · dsimp only
                  have hLne : ((t0 :: tr) ++ 0x3a :: l).isEmpty = false := rfl
                  simp only [hLne, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                  split; · rfl
                  cases hps : parseIpv6Side (splitByteAux 0x3a ((t0 :: tr) ++ 0x3a :: l) []) false
                    with
                  | none => rfl
                  | some lb =>
                    have := parseIpv6Side_length_ge2 _ false lb
                      (splitByteAux_nonempty_v6 0x3a _ []) hps
                    cases (if r.isEmpty then some []
                        else parseIpv6Side (splitByteAux 0x3a r []) true) with
                    | none => rfl
                    | some rb =>
                      simp [parseIpv6Finalize,
                        show head.length + lb.length + rb.length ≥ 16 by omega]
              · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
                cases hw : parseHexU16 (t0 :: tr) with
                | none =>
                  dsimp only; rw [hDcSingle]
                  rcases splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] with _ | (_ | ⟨l, r⟩)
                  · rfl
                  · dsimp only; split; · rfl
                    rw [hSplitRest,
                      parseIpv6Side_cons_ne_nil (splitByteAux_nonempty_v6 0x3a (c2 :: tl2) [])]
                    simp only [hDotF, Bool.false_eq_true, ↓reduceIte, hw]
                  · dsimp only
                    have hLne : ((t0 :: tr) ++ 0x3a :: l).isEmpty = false := rfl
                    simp only [hLne, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                    split; · rfl
                    rw [splitByteAux_nonsep_sep_cons 0x3a hNoC,
                      parseIpv6Side_cons_ne_nil (splitByteAux_nonempty_v6 0x3a l [])]
                    simp only [hDotF, Bool.false_eq_true, ↓reduceIte, hw]
                | some be2 =>
                  dsimp only
                  rw [parseIpv6LoopAux_fuel_indep (bs.length - pos - 1)
                    (bs.length - (pos + (t0 :: tr).length) + 1) bs (pos + (t0 :: tr).length)
                    false false (head ++ be2) [] (by omega) (by omega),
                    parseIpv6LoopAux_step_colon_left hPos2Lt hGetPos2]
                  simp only [show ¬ (pos + (t0 :: tr).length + 1 ≥ bs.length) by omega,
                    decide_false, Bool.false_eq_true, ↓reduceIte, hGet1, hc2F]
                  rw [ih bs (pos + (t0 :: tr).length + 1) (head ++ be2) (by omega) hLt1
                    (by rw [hDrop1]; exact hc2), hDrop1, hDcSingle]
                  unfold parseIpv6LeftSpec
                  rcases hDc2 : splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] with
                    _ | (_ | ⟨l, r⟩)
                  · rfl
                  · dsimp only
                    rw [hLastEq, hSplitRest,
                      parseIpv6Side_cons_ne_nil (splitByteAux_nonempty_v6 0x3a (c2 :: tl2) [])]
                    simp only [hDotF, Bool.false_eq_true, ↓reduceIte, hw]
                    split; · rfl
                    cases parseIpv6Side (splitByteAux 0x3a (c2 :: tl2) []) true with
                    | none => rfl | some _ => simp only [List.append_assoc]
                  · obtain ⟨lt, rfl⟩ := splitDoubleColonAux_head_ne_colon_lhs hc2 hDc2
                    have hSp : splitByteAux 0x3a ((t0 :: tr) ++ 0x3a :: c2 :: lt) [] =
                        (t0 :: tr) :: splitByteAux 0x3a (c2 :: lt) [] :=
                      splitByteAux_nonsep_sep_cons 0x3a hNoC
                    have hLastL : ((t0 :: tr) ++ 0x3a :: c2 :: lt).getLast? =
                        (c2 :: lt).getLast? := by rw [getLast?_append_cons]; rfl
                    have hL0 : (((t0 :: tr) ++ 0x3a :: c2 :: lt).getD 0 0 == 0x3a) = false := by
                      simpa using hTok0F
                    have hLne : ((t0 :: tr) ++ 0x3a :: c2 :: lt).isEmpty = false := rfl
                    dsimp only
                    simp only [hLne, List.isEmpty_cons, Bool.not_false, Bool.true_and, hL0,
                      hLastL, List.getD_cons_zero, hc2F, Bool.false_or, Bool.false_eq_true,
                      ↓reduceIte]
                    split; · rfl
                    rw [hSp,
                      parseIpv6Side_cons_ne_nil (splitByteAux_nonempty_v6 0x3a (c2 :: lt) [])]
                    simp only [hDotF, Bool.false_eq_true, ↓reduceIte, hw]
                    cases parseIpv6Side (splitByteAux 0x3a (c2 :: lt) []) false with
                    | none => rfl
                    | some _ =>
                      cases (if r.isEmpty then some []
                          else parseIpv6Side (splitByteAux 0x3a r []) true) with
                      | none => rfl | some _ => simp only [List.append_assoc]

private theorem parseIpv6Imp_eq_parseIpv6Asc (bs : List UInt8) :
    parseIpv6Imp bs = parseIpv6Asc bs := by
  unfold parseIpv6Imp parseIpv6Asc
  by_cases hBad : (decide (bs.length < 2) || decide (bs.length > 45)) = true
  · simp [hBad]
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBad
    rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩; { simp at hBad }; { simp at hBad }
    by_cases hb0 : b0 = 0x3a
    · subst hb0
      simp only [List.getD_cons_zero, beq_self_eq_true, ↓reduceIte, List.getD_cons_succ]
      by_cases hb1 : b1 = 0x3a
      · subst hb1; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases rest with
        | nil => simp [splitDoubleColonAux]
        | cons c2 tl2 =>
          have hLenNe2 : ((0x3a :: 0x3a :: c2 :: tl2 : List UInt8).length == 2) = false := by simp
          simp only [hLenNe2, Bool.false_eq_true, ↓reduceIte]
          have hfl := parseIpv6LoopAux_fuel_indep (0x3a :: 0x3a :: c2 :: tl2 : List UInt8).length
            ((0x3a :: 0x3a :: c2 :: tl2 : List UInt8).length - 2)
            (0x3a :: 0x3a :: c2 :: tl2) 2 true true [] [] (by simp) (Nat.le_refl _)
          rw [hfl, parseIpv6LoopAux_right ((0x3a :: 0x3a :: c2 :: tl2 : List UInt8).length - 2)
            (0x3a :: 0x3a :: c2 :: tl2) 2 [] [] (Nat.le_refl _) (by simp)]
          simp only [List.drop_succ_cons, List.drop_zero, List.nil_append]
          by_cases hc2 : c2 = 0x3a
          · subst hc2; rw [splitDoubleColonAux_dc_triple]; simp
          · rw [splitDoubleColonAux_dc_cons_ne tl2 hc2]
            rcases splitDoubleColonAux (c2 :: tl2).length (c2 :: tl2) [] with _ | (_ | _)
            · simp
            · simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
                Bool.false_and, Bool.false_or, List.isEmpty_cons, Bool.not_false, Bool.true_and,
                Bool.false_eq_true]
              split; · rfl
              cases parseIpv6Side (splitByteAux 0x3a (c2 :: tl2) []) true with
              | none => rfl
              | some rb =>
                unfold parseIpv6Finalize
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_nil,
                  Nat.zero_add, List.nil_append]
                by_cases hlt16 : rb.length < 16
                · simp [hlt16, show ¬ (rb.length ≥ 16) by omega]
                · simp [hlt16, show rb.length ≥ 16 by omega]
            · simp
      · simp only [bne_iff_ne.mpr hb1, ↓reduceIte, splitDoubleColonAux_single_colon hb1]
        rcases splitDoubleColonAux (b1 :: rest).length (b1 :: rest) [] with _ | (_ | _) <;> simp
    · simp only [List.getD_cons_zero, beq_eq_false_iff_ne.mpr hb0, Bool.false_eq_true, ↓reduceIte]
      have hL := parseIpv6LoopAux_left (b0 :: b1 :: rest).length (b0 :: b1 :: rest) 0 []
        (by simp) (by simp) (by simpa using hb0)
      simp only [Nat.sub_zero, List.drop_zero] at hL; rw [hL]; unfold parseIpv6LeftSpec
      rcases splitDoubleColonAux (b0 :: b1 :: rest).length (b0 :: b1 :: rest) [] with
        _ | (_ | ⟨lhs, rhs⟩)
      · rfl
      · simp only [Bool.false_or, List.nil_append]; split; · rfl
        cases parseIpv6Side (splitByteAux 0x3a (b0 :: b1 :: rest) []) true <;> rfl
      · dsimp only; split; · rfl
        cases (if lhs.isEmpty then some []
            else parseIpv6Side (splitByteAux 0x3a lhs []) false) with
        | none => rfl
        | some lb =>
          cases (if rhs.isEmpty then some []
              else parseIpv6Side (splitByteAux 0x3a rhs []) true) with
          | none => rfl
          | some rb =>
            unfold parseIpv6Finalize
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            by_cases hlt : lb.length + rb.length < 16
            · simp [hlt, show ¬ (lb.length + rb.length ≥ 16) by omega]
            · simp [hlt, show lb.length + rb.length ≥ 16 by omega]

/-! ## 3. BitVec, Memory-Layout, & Callee Helpers -/

private abbrev v6Op2 {t r : Ty} (c : OpCode [t, t] [r]) (a b : Arg Val t) : Op Val [r] :=
  { sig := [t, t], code := c, args := (a, b, ()) }
private abbrev v6Op1 {t r : Ty} (c : OpCode [t] [r]) (a : Arg Val t) : Op Val [r] :=
  { sig := [t], code := c, args := (a, ()) }
private theorem wpRoInd_jnz_t {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t e : Expr Val Cont rs}
    (ht : wpRoInd ro Γ Ψ Q X t m) : wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm true) t e) m :=
  ⟨fun _ => ht, fun hf => absurd hf (by decide)⟩
private theorem wpRoInd_jnz_f {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t e : Expr Val Cont rs}
    (he : wpRoInd ro Γ Ψ Q X e m) : wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm false) t e) m :=
  ⟨fun ht => absurd ht (by decide), fun _ => he⟩
private theorem wpRoInd_load_val {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    {k : Val t → Expr Val Cont rs}
    (h : loadVal (roLoadMem ro.mem m) t a = some v) (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load t (Arg.var a) k) m := ⟨v, h, hk⟩
private theorem wpRoInd_store_val {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    {k : Expr Val Cont rs}
    (hs : storeOk m t a) (hk : wpRoInd ro Γ Ψ Q X k (storeMem m t a v)) :
    wpRoInd ro Γ Ψ Q X (.store (t := t) (Arg.var v) (Arg.var a) k) m := ⟨hs, hk⟩
private theorem bv64_add_ofNat_lt {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt h]
private theorem bv64_sub_ofNat_lt {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact hle)]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
private theorem bv64_ult_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
private theorem bv64_ule_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
private theorem bv64_eq_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = decide (a = b) := by
  rw [decide_eq_decide]; constructor
  · intro h; have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht; exact ht
  · intro h; subst h; rfl
private theorem bv64_ne_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b) = decide (a ≠ b) := by
  have h := decide_eq_decide.mp (bv64_eq_ofNat_iff ha hb)
  exact decide_eq_decide.mpr ⟨fun f e => f (h.mpr e), fun f e => f (h.mp e)⟩
private theorem bv8_zext32_eq_const (b c : UInt8) :
    decide (BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 c.toNat) = decide (b = c) := by
  rw [decide_eq_decide]; constructor
  · intro h; have ht := congrArg BitVec.toNat h
    rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := c.toNat_lt; omega)] at ht
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using ht))
  · intro h; subst h; apply BitVec.eq_of_toNat_eq
    rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)]
private theorem bv8_zext32_ne_const (b c : UInt8) :
    decide (BitVec.setWidth 32 b.toBitVec ≠ BitVec.ofNat 32 c.toNat) = decide (b ≠ c) := by
  have h := decide_eq_decide.mp (bv8_zext32_eq_const b c)
  exact decide_eq_decide.mpr ⟨fun f e => f (h.mpr e), fun f e => f (h.mp e)⟩
private theorem bv16_be_hi (b0 b1 : UInt8) :
    let w : BitVec 16 := BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat)
    ((w.setWidth 32).sshiftRight ((8#32).toNat % 32) &&& 255#32).setWidth 8 = b0.toBitVec := by
  intro w
  have hmaskAll : ∀ j : Fin 8, (255#32).getLsbD j.1 = true := by decide
  rw [show b0.toBitVec = BitVec.ofNat 8 b0.toNat from BitVec.eq_of_toNat_eq (by simp)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h8 : (8#32).toNat % 32 = 8 := by decide
  have hdiv : (b0.toNat * 256 + b1.toNat) / 2 ^ (8 + i) = b0.toNat / 2 ^ i := by
    rw [Nat.pow_add, show 2 ^ 8 = 256 from rfl, ← Nat.div_div_eq_div_mul,
      show (b0.toNat * 256 + b1.toNat) / 256 = b0.toNat by have := b1.toNat_lt; omega]
  simp only [h8, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_and,
    BitVec.getLsbD_sshiftRight, show ¬ (32 ≤ i) by omega, decide_false, Bool.not_false,
    show 8 + i < 32 by omega, ↓reduceIte, hmaskAll ⟨i, hi⟩, Bool.and_true,
    show 8 + i < 16 by omega, w, BitVec.getLsbD_ofNat, Nat.testBit,
    Nat.shiftRight_eq_div_pow, hdiv]
private theorem bv16_be_lo (b0 b1 : UInt8) :
    let w : BitVec 16 := BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat)
    (w.setWidth 32 &&& 255#32).setWidth 8 = b1.toBitVec := by
  intro w; apply BitVec.eq_of_toNat_eq
  have hlt16 : b0.toNat * 256 + b1.toNat < 2 ^ 16 := by
    have := b0.toNat_lt; have := b1.toNat_lt; omega
  have hw : (w.setWidth 32).toNat = b0.toNat * 256 + b1.toNat := by
    rw [Base.bv_zext_toNat (m := 16) (n := 32) (by decide)]
    simp [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt16]
  have hand : (b0.toNat * 256 + b1.toNat) &&& 255 = (b0.toNat * 256 + b1.toNat) % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (b0.toNat * 256 + b1.toNat) 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, show (255#32).toNat = 255 from rfl,
    hw, hand, UInt8.toNat_toBitVec]
  have := b1.toNat_lt; omega
private theorem parseHexU16_eq_pair {tok be2 : List UInt8} (h : parseHexU16 tok = some be2) :
    ∃ b0 b1 : UInt8, be2 = [b0, b1] ∧ (decodeU16BE be2).getD 0 = b0.toNat * 256 + b1.toNat := by
  have hlen := parseHexU16_length h
  rcases be2 with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen; exact ⟨b0, b1, rfl, rfl⟩
private theorem prev_region_to_region16 {ptr : BitVec 64} {prev : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hle : prev.length ≤ 16)
    (hm : (Eq (prev.At ptr) ⋆ region (ptr + BitVec.ofNat 64 prev.length) (16 - prev.length) ⋆ R)
      m) : (region ptr 16 ⋆ R) m := by
  have h1 := bytes_to_region_sep
    (R := region (ptr + BitVec.ofNat 64 prev.length) (16 - prev.length) ⋆ R) rfl (by fperm hm)
  rw [show (16 : Nat) = prev.length + (16 - prev.length) by omega,
    region_split (a := ptr) (n1 := prev.length) (n2 := 16 - prev.length) (by omega)]; fperm h1
private theorem store_buf16_byte {ptr : BitVec 64} {prev : List UInt8} {b : UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlt : prev.length < 16)
    (hm : (Eq (prev.At ptr) ⋆ region (ptr + BitVec.ofNat 64 prev.length) (16 - prev.length) ⋆ R)
      m) :
    storeOk m i8 (ptr + BitVec.ofNat 64 prev.length) ∧
    (Eq ((prev ++ [b]).At ptr) ⋆
      region (ptr + BitVec.ofNat 64 (prev.length + 1)) (16 - (prev.length + 1)) ⋆ R)
      (storeMem m i8 (ptr + BitVec.ofNat 64 prev.length) b.toBitVec) := by
  have hsplit := region_split (a := ptr + BitVec.ofNat 64 prev.length) (n1 := 1)
    (n2 := 16 - (prev.length + 1)) (by omega)
  rw [show 16 - prev.length = 1 + (16 - (prev.length + 1)) by omega, hsplit] at hm
  obtain ⟨old, hm1⟩ := region_to_cell8 (by fperm hm :
    (region (ptr + BitVec.ofNat 64 prev.length) 1 ⋆
      (Eq (prev.At ptr) ⋆
        region (ptr + BitVec.ofNat 64 prev.length + 1#64) (16 - (prev.length + 1)) ⋆ R)) m)
  obtain ⟨hs, hm2⟩ := store_cell (t := i8) b.toBitVec (by decide) hm1; refine ⟨hs, ?_⟩
  change (cell8 (ptr + BitVec.ofNat 64 prev.length) b.toBitVec ⋆ _) _ at hm2
  rw [cell8_eq_byte_At (ptr + BitVec.ofNat 64 prev.length) b] at hm2
  rw [Mem.At_append_sep prev [b] ptr (by simp; omega)]
  rw [show ptr + BitVec.ofNat 64 prev.length + 1#64 = ptr + BitVec.ofNat 64 (prev.length + 1) by
    rw [BitVec.add_assoc, bv64_add_one_eq prev.length (by omega)]] at hm2; fperm hm2
private theorem region0_eq_nil_At (p : BitVec 64) :
    region p 0 = Eq (([] : List UInt8).At p) := by
  funext m; apply propext; constructor
  · rintro ⟨bs, hl, rfl⟩; have hn : bs = [] := List.eq_nil_of_length_eq_zero hl; subst hn; rfl
  · rintro rfl; exact ⟨[], rfl, rfl⟩
private abbrev V6MemInv (out16Ptr headPtr tailPtr : BitVec 64) (mR : Mem 64)
    (head tail : List UInt8) : Mem 64 → Prop :=
  region out16Ptr 16 ⋆ Eq (head.At headPtr) ⋆
    region (headPtr + BitVec.ofNat 64 head.length) (16 - head.length) ⋆
    Eq (tail.At tailPtr) ⋆
    region (tailPtr + BitVec.ofNat 64 tail.length) (16 - tail.length) ⋆ Eq mR
private theorem v6MemInv_collapse_out {headPtr tailPtr : BitVec 64} {P : Mem 64 → Prop}
    {mR mk : Mem 64} {head tail : List UInt8} (hh : head.length ≤ 16) (ht : tail.length ≤ 16)
    (hm : (P ⋆ Eq (head.At headPtr) ⋆
      region (headPtr + BitVec.ofNat 64 head.length) (16 - head.length) ⋆
      Eq (tail.At tailPtr) ⋆
      region (tailPtr + BitVec.ofNat 64 tail.length) (16 - tail.length) ⋆ Eq mR) mk) :
    (P ⋆ region headPtr 16 ⋆ region tailPtr 16 ⋆ Eq mR) mk := by
  have h1 := prev_region_to_region16 hh (by fperm hm :
    (Eq (head.At headPtr) ⋆ region (headPtr + BitVec.ofNat 64 head.length) (16 - head.length) ⋆ _)
      mk)
  have h2 := prev_region_to_region16 ht (by fperm h1 :
    (Eq (tail.At tailPtr) ⋆ region (tailPtr + BitVec.ofNat 64 tail.length) (16 - tail.length) ⋆ _)
      mk)
  fperm h2
private theorem reg3_eq_same_dom {p1 p2 p3 : BitVec 64} {mR m1 m2 : Mem 64}
    (h1 : (region p1 16 ⋆ region p2 16 ⋆ region p3 16 ⋆ Eq mR) m1)
    (h2 : (region p1 16 ⋆ region p2 16 ⋆ region p3 16 ⋆ Eq mR) m2) :
    ∀ a, a ∈ m1 ↔ a ∈ m2 :=
  sep_same_dom (R := Eq mR)
    (same_dom_sep_2
      (same_dom_sep_2 (fun _ _ => region_same_dom) (fun _ _ => region_same_dom))
      (fun _ _ => region_same_dom))
    (fun _ _ ha hb => ha ▸ hb ▸ fun _ => Iff.rfl) h1 h2
private theorem wpRoInd_call_memcpy_ram {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {dst src : BitVec 64}
    {nArg : Arg Val i64} {srcBs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) (hlen : srcBs.length = nArg.val.toNat)
    (hm : (region dst nArg.val.toNat ⋆ Eq (srcBs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq (srcBs.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
      (Arg.var dst, Arg.var src, nArg, ()) k) m := by
  obtain ⟨mF, hmSplit, hF⟩ := sep_exists_split (by fperm hm :
    ((Eq (srcBs.At src) ⋆ R) ⋆ region dst nArg.val.toNat) m)
  have hmEq : (region dst nArg.val.toNat ⋆ Eq mF) m := by fperm hmSplit
  refine wpRoInd_call_has hCpy (fun () m' => (Eq (srcBs.At dst) ⋆ Eq mF) m') ?_ ?_
  · exact Or.inr (Or.inr ⟨srcBs, Eq mF, hlen, hmEq,
      Or.inl fun mr hmr => hmr ▸ ⟨R, hF⟩, fun _ h => h⟩)
  · rintro ⟨⟩ m' hm'Eq
    exact hk m' (by have h := sep_subst_eq_l (by fperm hm'Eq) hF; fperm h)
      (sep_eq_same_dom (fun _ _ => bytes_region_same_dom hlen) hmEq hm'Eq)

private theorem wpRoInd_sa_buf16_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (region p 16 ⋆ H) m1 → (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 16) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 16) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 16 1 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
        (.let_ (v6Op2 (OpCode.add i64) (Arg.var p) (Arg.imm 8#64)) fun q =>
         .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) (body p done))) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨16, rfl⟩, by decide⟩
    fun p m0 hm0 hDisj0 _ hNull0 _ done hdone => ?_
  obtain ⟨c0, hc0⟩ := region_to_cbs_At hm0; rw [cbs_At_eq_sep] at hc0
  obtain ⟨hs1, hm1⟩ := store_cell64 0#64 (by fperm hc0 : (cell64 p c0.data ⋆ _) m0)
  refine ⟨hs1, ?_⟩
  let m1 := storeMem m0 i64 p 0#64
  change wpRoInd ro Γ Ψ _ _ (.store (t := i64) (Arg.imm 0#64) (Arg.var (p + 8#64)) _) m1
  obtain ⟨hs2, hm2⟩ := store_cell64 0#64 (by fperm hm1 : (cell64 (p + 8#64) c0.len ⋆ _) m1)
  refine ⟨hs2, ?_⟩
  let m2 := storeMem m1 i64 (p + 8#64) 0#64
  have hm2Cbs : (Eq (({ data := 0#64, len := 0#64 } : CBS).At p) ⋆ H) m2 := by
    rw [cbs_At_eq_sep]; fperm hm2
  exact hbody p m2 (cbs_At_to_region hm2Cbs)
    (fun h => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (hDisj0 h) hs1) hs2)
    (fun hn => ⟨nullReserved_of_store (nullReserved_of_store (hNull0 hn).1),
      (hNull0 hn).2 (by decide)⟩) done hdone

/-! ## 4. Stage Combinators (`finalize`, `scan_tok`, `v4_branch`, `hex16_branch`) -/

private theorem wpRoInd_ipv6_finalize {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {mk mR : Mem 64}
    {out16Ptr headPtr tailPtr : BitVec 64} {head tail : List UInt8}
    {seenDc : Bool} {first : BitVec 8} {pos : BitVec 64} {done : Cont [i32]}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hh : head.length ≤ 16) (ht : tail.length ≤ 16)
    (hm : V6MemInv out16Ptr headPtr tailPtr mR head tail mk)
    (hDoneNone : ∀ m_out,
      (region out16Ptr 16 ⋆ region headPtr 16 ⋆ region tailPtr 16 ⋆ Eq mR) m_out →
      parseIpv6Finalize seenDc head tail = none → done (0#32, ()) m_out)
    (hDoneSome : ∀ v16 m_out,
      (Eq (v16.At out16Ptr) ⋆ region headPtr 16 ⋆ region tailPtr 16 ⋆ Eq mR) m_out →
      parseIpv6Finalize seenDc head tail = some v16 → done (1#32, ()) m_out) :
    let hlen := BitVec.ofNat 64 head.length
    let tlen := BitVec.ofNat 64 tail.length
    let p10 : Tup Val [i64, i64, i8, i8, i64] :=
      (hlen, tlen, if seenDc then 1#8 else 0#8, first, pos, ())
    wpRoInd ro Γ Ψ Q X
      (.let_ (v6Op1 (OpCode.zext 8 32) (Arg.var p10.2.2.1)) fun p11 =>
       .let_ (v6Op2 (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var p11.1) (Arg.imm 0#32)) fun p12 =>
       .jnz (Arg.var p12.1)
         (.let_ (v6Op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p10.1) (Arg.imm 16#64))
           fun p13 =>
          .jnz (Arg.var p13.1) (.jump done (Arg.imm 0#32, ()))
            (.let_ (v6Op1 (OpCode.sext 32 64) (Arg.imm 0#32)) fun p14 =>
             .let_ (v6Op2 (OpCode.add i64) (Arg.var headPtr) (Arg.var p14.1)) fun p15 =>
             .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
               (Arg.var out16Ptr, Arg.var p15.1, Arg.imm 16#64, ()) fun _ =>
             .jump done (Arg.imm 1#32, ())))
         (.let_ (v6Op2 (OpCode.add i64) (Arg.var p10.1) (Arg.var p10.2.1)) fun p13 =>
          .let_ (v6Op2 (OpCode.cmp CmpOp.uge i64 Ty.bool rfl) (Arg.var p13.1) (Arg.imm 16#64))
            fun p14 =>
          .jnz (Arg.var p14.1) (.jump done (Arg.imm 0#32, ()))
            (.let_ (v6Op2 (OpCode.add i64) (Arg.var p10.1) (Arg.var p10.2.1)) fun p15 =>
             .let_ (v6Op2 (OpCode.sub i64) (Arg.imm 16#64) (Arg.var p15.1)) fun p16 =>
             .group (sig := [[]])
               (fun _ => Blocks.cons (fun _ =>
                 .let_ (v6Op2 (OpCode.add i64) (Arg.var out16Ptr) (Arg.var p10.1)) fun p18 =>
                 .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                   (Arg.var p18.1, Arg.var p16.1, ()) fun _ =>
                 .group (sig := [[]])
                   (fun _ => Blocks.cons (fun _ => .jump done (Arg.imm 1#32, ())) Blocks.nil)
                   (fun JsB =>
                     .let_ (v6Op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
                       (Arg.var p10.2.1) (Arg.imm 0#64)) fun p20 =>
                     .jnz (Arg.var p20.1)
                       (.let_ (v6Op2 (OpCode.add i64) (Arg.var out16Ptr) (Arg.var p10.1)) fun q1 =>
                        .let_ (v6Op2 (OpCode.add i64) (Arg.var q1.1) (Arg.var p16.1)) fun q2 =>
                        .let_ (v6Op1 (OpCode.sext 32 64) (Arg.imm 0#32)) fun p21 =>
                        .let_ (v6Op2 (OpCode.add i64) (Arg.var tailPtr) (Arg.var p21.1)) fun p22 =>
                        .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                          (Arg.var q2.1, Arg.var p22.1, Arg.var p10.2.1, ()) fun _ =>
                        .jump JsB.1 ()) (.jump JsB.1 ()))) Blocks.nil)
               (fun JsA =>
                 .let_ (v6Op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
                   (Arg.var p10.1) (Arg.imm 0#64)) fun p17 =>
                 .jnz (Arg.var p17.1)
                   (.let_ (v6Op1 (OpCode.sext 32 64) (Arg.imm 0#32)) fun p18 =>
                    .let_ (v6Op2 (OpCode.add i64) (Arg.var headPtr) (Arg.var p18.1)) fun p19 =>
                    .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                      (Arg.var out16Ptr, Arg.var p19.1, Arg.var p10.1, ()) fun _ =>
                    .jump JsA.1 ()) (.jump JsA.1 ()))))) mk := by
  intro hlen tlen p10
  have hSext0 : BitVec.signExtend 64 0#32 = 0#64 := by decide
  cases seenDc with
  | false =>
    change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm true) _ _) mk; refine wpRoInd_jnz_t ?_
    change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm (decide (hlen ≠ 16#64))) _ _) mk
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      bv64_ne_ofNat_iff (by omega) (by decide)]
    by_cases h16 : head.length = 16
    · rw [decide_eq_false (fun hn => hn h16)]; refine wpRoInd_jnz_f ?_
      change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
        (Arg.var out16Ptr, Arg.var (headPtr + BitVec.signExtend 64 0#32), Arg.imm 16#64, ()) _) mk
      rw [hSext0, BitVec.add_zero]
      refine wpRoInd_call_memcpy_ram hCpy (srcBs := head) (by simpa using h16) (by fperm hm)
        fun m' hm' _ => hDoneSome head m' (v6MemInv_collapse_out hh ht (by fperm hm'))
          (by simp [parseIpv6Finalize, h16])
    · rw [decide_eq_true h16]; refine wpRoInd_jnz_t ?_
      exact hDoneNone mk (v6MemInv_collapse_out hh ht hm)
        (by simp [parseIpv6Finalize, beq_eq_false_iff_ne.mpr h16])
  | true =>
    change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm false) _ _) mk; refine wpRoInd_jnz_f ?_
    have hSumEq : hlen + tlen = BitVec.ofNat 64 (head.length + tail.length) :=
      bv64_add_ofNat_lt (by omega)
    change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm ((16#64).ule (hlen + tlen))) _ _) mk
    rw [hSumEq, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      bv64_ule_ofNat_iff (by decide) (by omega)]
    by_cases hBig : head.length + tail.length ≥ 16
    · rw [decide_eq_true hBig]; refine wpRoInd_jnz_t ?_
      exact hDoneNone mk (v6MemInv_collapse_out hh ht hm) (by simp [parseIpv6Finalize, hBig])
    · rw [decide_eq_false hBig]; refine wpRoInd_jnz_f ?_
      let zlen := 16 - (head.length + tail.length)
      have hZbv : 16#64 - (hlen + tlen) = BitVec.ofNat 64 zlen := by
        rw [hSumEq]; exact bv64_sub_ofNat_lt (by omega) (by decide)
      have hReg3 : (region out16Ptr head.length ⋆ region (out16Ptr + hlen) zlen ⋆
          region (out16Ptr + hlen + BitVec.ofNat 64 zlen) tail.length ⋆
          Eq (head.At headPtr) ⋆ region (headPtr + hlen) (16 - head.length) ⋆
          Eq (tail.At tailPtr) ⋆ region (tailPtr + tlen) (16 - tail.length) ⋆ Eq mR) mk := by
        have hsp1 := region_split (a := out16Ptr) (n1 := head.length) (n2 := zlen + tail.length)
          (by omega)
        rw [show head.length + (zlen + tail.length) = 16 by omega] at hsp1
        have hsp2 := region_split (a := out16Ptr + hlen) (n1 := zlen) (n2 := tail.length) (by omega)
        dsimp only [V6MemInv] at hm; rw [hsp1, hsp2] at hm; fperm hm
      let P1 : Mem 64 → Prop := fun m1 =>
        (Eq (head.At out16Ptr) ⋆ region (out16Ptr + hlen) zlen ⋆
          region (out16Ptr + hlen + BitVec.ofNat 64 zlen) tail.length ⋆
          Eq (head.At headPtr) ⋆ region (headPtr + hlen) (16 - head.length) ⋆
          Eq (tail.At tailPtr) ⋆ region (tailPtr + tlen) (16 - tail.length) ⋆ Eq mR) m1
      change wpRoInd ro Γ Ψ Q X (.group (sig := [[]]) _ _) mk
      refine wpRoInd_join_group (fun _ m1 => P1 m1) ?_ ?_
      · intro _ ⟨⟩ m1 hm1; dsimp only [Blocks.get]; dsimp only [P1] at hm1
        change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
          (Arg.var (out16Ptr + hlen), Arg.var (16#64 - (hlen + tlen)), ()) _) m1
        rw [hZbv]
        have hzN : (BitVec.ofNat 64 zlen).toNat = zlen := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : zlen < 2 ^ 64)]
        refine wpRoInd_call_memzero hZero
          (by rw [Arg.val, hzN]; fperm hm1 : (region (out16Ptr + hlen) _ ⋆ _) m1)
          fun m2 hm2 _ => ?_
        rw [Arg.val, hzN] at hm2
        let P2 : Mem 64 → Prop := fun m3 =>
          (Eq (head.At out16Ptr) ⋆ Eq ((List.replicate zlen (0 : UInt8)).At (out16Ptr + hlen)) ⋆
            Eq (tail.At (out16Ptr + hlen + BitVec.ofNat 64 zlen)) ⋆ Eq (head.At headPtr) ⋆
            region (headPtr + hlen) (16 - head.length) ⋆ Eq (tail.At tailPtr) ⋆
            region (tailPtr + tlen) (16 - tail.length) ⋆ Eq mR) m3
        refine wpRoInd_join_group (fun _ m3 => P2 m3) ?_ ?_
        · intro _ ⟨⟩ m3 hm3; dsimp only [P2] at hm3
          have hOut : (Eq ((head ++ List.replicate zlen 0 ++ tail).At out16Ptr) ⋆
              Eq (head.At headPtr) ⋆ region (headPtr + hlen) (16 - head.length) ⋆
              Eq (tail.At tailPtr) ⋆ region (tailPtr + tlen) (16 - tail.length) ⋆ Eq mR) m3 := by
            rw [Mem.At_append_sep (head ++ List.replicate zlen 0) tail out16Ptr
                (by simp [zlen]; omega),
              Mem.At_append_sep head (List.replicate zlen 0) out16Ptr (by simp [zlen]; omega),
              List.length_append, List.length_replicate,
              show out16Ptr + BitVec.ofNat 64 (head.length + zlen) =
                  out16Ptr + hlen + BitVec.ofNat 64 zlen by
                rw [BitVec.add_assoc, bv64_add_ofNat_lt (by omega)]]
            fperm hm3
          exact hDoneSome (head ++ List.replicate zlen 0 ++ tail) m3
            (v6MemInv_collapse_out hh ht hOut) (by simp [parseIpv6Finalize, hBig, zlen])
        · intro JsB hJsB
          change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm ((0#64).ult tlen)) _ _) m2
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
            bv64_ult_ofNat_iff (by decide) (by omega)]
          by_cases htPos : 0 < tail.length
          · rw [decide_eq_true htPos]; refine wpRoInd_jnz_t ?_
            change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
              (Arg.var (out16Ptr + hlen + (16#64 - (hlen + tlen))),
               Arg.var (tailPtr + BitVec.signExtend 64 0#32), Arg.var tlen, ()) _) m2
            rw [hZbv, hSext0, BitVec.add_zero]
            have htN : tlen.toNat = tail.length := by
              simp [tlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tail.length < 2 ^ 64)]
            exact wpRoInd_call_memcpy_ram hCpy (srcBs := tail) (by rw [Arg.val, htN])
              (by rw [Arg.val, htN]; fperm hm2) fun m3 hm3 _ =>
                hJsB () m3 (by dsimp only [P2]; fperm hm3)
          · rw [decide_eq_false htPos]; refine wpRoInd_jnz_f ?_
            have htnil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst htnil; simp only [List.length_nil] at hm2; rw [region0_eq_nil_At] at hm2
            exact hJsB () m2 (by dsimp only [P2]; fperm hm2)
      · intro JsA hJsA
        change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm ((0#64).ult hlen)) _ _) mk
        rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          bv64_ult_ofNat_iff (by decide) (by omega)]
        by_cases hhPos : 0 < head.length
        · rw [decide_eq_true hhPos]; refine wpRoInd_jnz_t ?_
          change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
            (Arg.var out16Ptr, Arg.var (headPtr + BitVec.signExtend 64 0#32), Arg.var hlen, ()) _)
            mk
          rw [hSext0, BitVec.add_zero]
          have hhN : hlen.toNat = head.length := by
            simp [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : head.length < 2 ^ 64)]
          exact wpRoInd_call_memcpy_ram hCpy (srcBs := head) (by rw [Arg.val, hhN])
            (by rw [Arg.val, hhN]; fperm hReg3) fun m1 hm1 _ =>
              hJsA () m1 (by dsimp only [P1]; fperm hm1)
        · rw [decide_eq_false hhPos]; refine wpRoInd_jnz_f ?_
          have hhnil : head = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hhnil; simp only [List.length_nil] at hReg3; rw [region0_eq_nil_At] at hReg3
          exact hJsA () mk (by dsimp only [P1]; fperm hReg3)

private theorem wpRoInd_ipv6_scan_tok {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {mk : Mem 64}
    {sPtr len : BitVec 64} {bs : List UInt8} {pos1 : Nat}
    {bodyAfter : Tup Val [i64, i32] → Expr Val Cont rs}
    (hbsLen : bs.length = len.toNat) (hfit : bs.length < 2 ^ 64) (hp1Le : pos1 ≤ bs.length)
    (hbr : BytesReadable ro mk sPtr bs)
    (hAfter :
      let tok := (bs.drop pos1).takeWhile (· != 0x3a)
      wpRoInd ro Γ Ψ Q X
        (bodyAfter (BitVec.ofNat 64 (pos1 + tok.length),
          if tok.contains 0x2e then 1#32 else 0#32, ())) mk) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64, i32]])
        (fun Js3 => Blocks.cons (fun p14 =>
          .group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => bodyAfter p14) Blocks.nil)
            (fun Js4 =>
              .let_ (v6Op2 (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p14.1) (Arg.var len))
                fun p15 =>
              .jnz (Arg.var p15.1)
                (.let_ (v6Op2 (OpCode.add i64) (Arg.var sPtr) (Arg.var p14.1)) fun p16 =>
                 .load i8 (Arg.var p16.1) fun ld =>
                 .let_ (v6Op1 (OpCode.zext 8 32) (Arg.var ld)) fun p17 =>
                 .let_ (v6Op2 (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var p17.1) (Arg.imm 58#32))
                   fun p18 =>
                 .jnz (Arg.var p18.1)
                   (.group (sig := [[i32]])
                     (fun _ => Blocks.cons (fun q =>
                       .let_ (v6Op2 (OpCode.add i64) (Arg.var p14.1) (Arg.imm 1#64)) fun p19 =>
                       .jump Js3.1 (Arg.var p19.1, Arg.var q.1, ())) Blocks.nil)
                     (fun Js5 =>
                       .let_ (v6Op2 (OpCode.add i64) (Arg.var sPtr) (Arg.var p14.1)) fun q1 =>
                       .load i8 (Arg.var q1.1) fun ld2 =>
                       .let_ (v6Op1 (OpCode.zext 8 32) (Arg.var ld2)) fun q2 =>
                       .let_ (v6Op2 (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
                         (Arg.var q2.1) (Arg.imm 46#32)) fun q3 =>
                       .jnz (Arg.var q3.1) (.jump Js5.1 (Arg.imm 1#32, ()))
                         (.jump Js5.1 (Arg.var p14.2.1, ())))) (.jump Js4.1 ()))
                (.jump Js4.1 ()))) Blocks.nil)
        (fun Js3 => .jump Js3.1 (Arg.var (BitVec.ofNat 64 pos1), Arg.imm 0#32, ()))) mk := by
  let tok := (bs.drop pos1).takeWhile (· != 0x3a)
  let pos2 := pos1 + tok.length
  let Inv : Nat × Bool → Prop := fun ⟨p, d⟩ =>
    p ≤ bs.length ∧ p + ((bs.drop p).takeWhile (· != 0x3a)).length = pos2 ∧
    (d || ((bs.drop p).takeWhile (· != 0x3a)).contains 0x2e) = tok.contains 0x2e
  refine wpRoInd_loop_pure
    (proj := fun (st : Nat × Bool) => (BitVec.ofNat 64 st.1, if st.2 then 1#32 else 0#32, ()))
    (μ := fun st => bs.length - st.1) Inv
    (fun J hJ => hJ (pos1, false) ⟨hp1Le, rfl, by simp [tok]⟩) ?_
  intro J ⟨p, d⟩ ⟨hpLe, hpLen, hpDot⟩ hRec; dsimp only [Blocks.get]
  refine wpRoInd_join_group (fun _ m' => m' = mk ∧ p = pos2 ∧ d = tok.contains 0x2e)
    (fun _ ⟨⟩ _ ⟨hm', hp, hd⟩ => by rw [hm', hp, hd]; exact hAfter) fun Js4 hJs4 => ?_
  change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm ((BitVec.ofNat 64 p).ult len)) _ _) mk
  rw [show len = BitVec.ofNat 64 bs.length from BitVec.eq_of_toNat_eq (by simp [hbsLen]),
    bv64_ult_ofNat_iff (by omega) hfit]
  by_cases hlt : p < bs.length
  · rw [decide_eq_true hlt]; refine wpRoInd_jnz_t ?_
    let c := bs[p]'hlt
    have hLd := load_byte_of_bytesReadable hbr hlt hfit
    change wpRoInd ro Γ Ψ Q X (.load i8 (Arg.var (sPtr + BitVec.ofNat 64 p)) _) mk
    refine wpRoInd_load_val hLd ?_
    change wpRoInd ro Γ Ψ Q X
      (.jnz (Arg.imm (decide (BitVec.setWidth 32 c.toBitVec ≠ 58#32))) _ _) mk
    rw [show (58#32 : BitVec 32) = BitVec.ofNat 32 (0x3a : UInt8).toNat from rfl,
      bv8_zext32_ne_const c 0x3a]
    by_cases hc : c = 0x3a
    · rw [decide_eq_false (fun hn => hn hc)]; refine wpRoInd_jnz_f ?_
      have htwNil : (bs.drop p).takeWhile (· != 0x3a) = [] := by
        rw [List.drop_eq_getElem_cons hlt, List.takeWhile_cons]; simp [c, hc]
      rw [htwNil] at hpLen hpDot; simp at hpLen hpDot; exact hJs4 () mk ⟨rfl, hpLen, hpDot⟩
    · rw [decide_eq_true hc]; refine wpRoInd_jnz_t ?_
      have htwCons : (bs.drop p).takeWhile (· != 0x3a) =
          c :: (bs.drop (p + 1)).takeWhile (· != 0x3a) := by
        rw [List.drop_eq_getElem_cons hlt, List.takeWhile_cons]; simp [c, bne_iff_ne.mpr hc]
      have hd' : (d || (c == 0x2e) ||
          ((bs.drop (p + 1)).takeWhile (· != 0x3a)).contains 0x2e) = tok.contains 0x2e := by
        rw [htwCons, List.contains_cons] at hpDot
        have hbc : (46 == c) = (c == 46) := by
          by_cases h46 : c = 46
          · rw [h46]
          · rw [beq_eq_false_iff_ne.mpr (Ne.symm h46), beq_eq_false_iff_ne.mpr h46]
        rw [hbc] at hpDot; simpa [Bool.or_assoc] using hpDot
      refine wpRoInd_join_group
        (fun r m' => m' = mk ∧ r.1 = (if (d || (c == 0x2e)) then 1#32 else 0#32)) ?_ ?_
      · rintro _ ⟨v, ⟨⟩⟩ m' ⟨hm', hv⟩; rw [hm']; dsimp only at hv; dsimp only [Blocks.get]
        change J (BitVec.ofNat 64 p + 1#64, v, ()) mk
        rw [bv64_add_one_eq p (by omega), hv]
        exact hRec (p + 1, d || (c == 0x2e)) (by omega)
          ⟨by omega, by rw [htwCons, List.length_cons] at hpLen; omega, hd'⟩
      · intro Js5 hJs5
        change wpRoInd ro Γ Ψ Q X (.load i8 (Arg.var (sPtr + BitVec.ofNat 64 p)) _) mk
        refine wpRoInd_load_val hLd ?_
        change wpRoInd ro Γ Ψ Q X
          (.jnz (Arg.imm (decide (BitVec.setWidth 32 c.toBitVec = 46#32))) _ _) mk
        rw [show (46#32 : BitVec 32) = BitVec.ofNat 32 (0x2e : UInt8).toNat from rfl,
          bv8_zext32_eq_const c 0x2e]
        by_cases h46 : c = 0x2e
        · rw [decide_eq_true h46]
          exact wpRoInd_jnz_t (hJs5 (1#32, ()) mk ⟨rfl, by simp [h46]⟩)
        · rw [decide_eq_false h46]
          exact wpRoInd_jnz_f (hJs5 (if d then 1#32 else 0#32, ()) mk
            ⟨rfl, by simp [beq_eq_false_iff_ne.mpr h46]⟩)
  · rw [decide_eq_false hlt]; refine wpRoInd_jnz_f ?_
    have htwNil : (bs.drop p).takeWhile (· != 0x3a) = [] := by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    rw [htwNil] at hpLen hpDot; simp at hpLen hpDot; exact hJs4 () mk ⟨rfl, hpLen, hpDot⟩

private abbrev v6Copy4Expr {rs : List Ty} (bufPtr blen v4Ptr : BitVec 64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ (v6Op2 (OpCode.add i64) (Arg.var bufPtr) (Arg.var blen)) fun dst =>
  .let_ (v6Op1 (OpCode.sext 32 64) (Arg.imm 0#32)) fun p25 =>
  .let_ (v6Op2 (OpCode.add i64) (Arg.var v4Ptr) (Arg.var p25.1)) fun p26 =>
  .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
    (Arg.var dst.1, Arg.var p26.1, Arg.imm 4#64, ()) fun _ =>
  .let_ (v6Op2 (OpCode.add i64) (Arg.var blen) (Arg.imm 4#64)) fun blen' => k blen'.1

private theorem wpRoInd_v4_copy_buf16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {bufPtr v4Ptr : BitVec 64}
    {prev v4 : List UInt8} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hv4 : v4.length = 4) (hle : prev.length + 4 ≤ 16)
    (hm : (Eq (v4.At v4Ptr) ⋆ Eq (prev.At bufPtr) ⋆
      region (bufPtr + BitVec.ofNat 64 prev.length) (16 - prev.length) ⋆ R) m)
    (hk : ∀ m', (Eq ((prev ++ v4).At bufPtr) ⋆
      region (bufPtr + BitVec.ofNat 64 (prev ++ v4).length) (16 - (prev ++ v4).length) ⋆
      region v4Ptr 4 ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (k (BitVec.ofNat 64 (prev ++ v4).length)) m') :
    wpRoInd ro Γ Ψ Q X (v6Copy4Expr bufPtr (BitVec.ofNat 64 prev.length) v4Ptr k) m := by
  have hSext0 : BitVec.signExtend 64 0#32 = 0#64 := by decide
  change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
    (Arg.var (bufPtr + BitVec.ofNat 64 prev.length),
     Arg.var (v4Ptr + BitVec.signExtend 64 0#32), Arg.imm 4#64, ()) _) m
  rw [hSext0, BitVec.add_zero]
  have hsp := region_split (a := bufPtr + BitVec.ofNat 64 prev.length) (n1 := 4)
    (n2 := 16 - (prev.length + 4)) (by omega)
  rw [show 16 - prev.length = 4 + (16 - (prev.length + 4)) by omega, hsp] at hm
  refine wpRoInd_call_memcpy_ram hCpy (srcBs := v4) (by simpa using hv4) (by fperm hm)
    fun m3 hm3 _ => ?_
  have hLenAdd : BitVec.ofNat 64 prev.length + 4#64 = BitVec.ofNat 64 (prev ++ v4).length := by
    rw [List.length_append, hv4]; exact bv64_add_ofNat_lt (by omega)
  change wpRoInd ro Γ Ψ Q X (k (BitVec.ofNat 64 prev.length + 4#64)) m3; rw [hLenAdd]
  have h1 := bytes_to_region_sep hv4 (by fperm hm3 : (Eq (v4.At v4Ptr) ⋆ _) m3)
  refine hk m3 ?_
  rw [Mem.At_append_sep prev v4 bufPtr (by simp [hv4]; omega),
    show bufPtr + BitVec.ofNat 64 (prev ++ v4).length =
        bufPtr + BitVec.ofNat 64 prev.length + 4#64 by rw [BitVec.add_assoc, hLenAdd],
    show (prev ++ v4).length = prev.length + 4 by simp [hv4]]
  fperm h1

private theorem tok_slice_props {bs : List UInt8} {pos1 pos2 : Nat}
    (hp1 : pos1 ≤ pos2) (hp2 : pos2 ≤ bs.length) (hfit : bs.length < 2 ^ 64) :
    let tok := (bs.drop pos1).take (pos2 - pos1)
    let tokLen := BitVec.ofNat 64 pos2 - BitVec.ofNat 64 pos1
    tok.length = pos2 - pos1 ∧ tokLen = BitVec.ofNat 64 (pos2 - pos1) ∧
      tokLen.toNat = pos2 - pos1 := by
  have hbv : BitVec.ofNat 64 pos2 - BitVec.ofNat 64 pos1 = BitVec.ofNat 64 (pos2 - pos1) :=
    bv64_sub_ofNat_lt hp1 (by omega)
  refine ⟨by simp [List.length_take, List.length_drop]; omega, hbv, ?_⟩
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos2 - pos1 < 2 ^ 64)]

private theorem wpRoInd_ipv6_v4_branch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {mk mR : Mem 64}
    {sPtr len out16Ptr headPtr tailPtr : BitVec 64} {bs head tail : List UInt8}
    {pos1 pos2 : Nat} {seenDc : Bool} {first' : BitVec 8}
    {JFinal : Cont [i64, i64, i8, i8, i64]} {doneTail : Cont [i32]}
    (hV4 : Γ.Has "bssl_x509_parse_ipv4" (bsslX509ParseIpv4Spec ro))
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hsNe : sPtr ≠ 0#64) (hbsLen : bs.length = len.toNat)
    (hsNoWrap : sPtr.toNat + bs.length < 2 ^ 64)
    (hp1Le : pos1 ≤ pos2) (hp2Le : pos2 ≤ bs.length) (hSumLe : head.length + tail.length ≤ 16)
    (hNull : webPkiNullReserved ro mk) (hbr : BytesReadable ro mk sPtr bs)
    (hm : V6MemInv out16Ptr headPtr tailPtr mR head tail mk)
    (hFail : (pos2 ≠ bs.length ∨ head.length + tail.length + 4 > 16 ∨
      parseIpv4Asc ((bs.drop pos1).take (pos2 - pos1)) = none) → doneTail (0#32, ()) mk)
    (hOk : ∀ v4 m', pos2 = bs.length → head.length + tail.length + 4 ≤ 16 →
      parseIpv4Asc ((bs.drop pos1).take (pos2 - pos1)) = some v4 → v4.length = 4 →
      V6MemInv out16Ptr headPtr tailPtr mR (if seenDc then head else head ++ v4)
        (if seenDc then tail ++ v4 else tail) m' →
      JFinal (BitVec.ofNat 64 (if seenDc then head else head ++ v4).length,
        BitVec.ofNat 64 (if seenDc then tail ++ v4 else tail).length,
        if seenDc then 1#8 else 0#8, first', BitVec.ofNat 64 pos2, ()) m') :
    let hlen := BitVec.ofNat 64 head.length
    let tlen := BitVec.ofNat 64 tail.length
    let seenDc8 : BitVec 8 := if seenDc then 1#8 else 0#8
    let pos1Bv := BitVec.ofNat 64 pos1
    let pos2Bv := BitVec.ofNat 64 pos2
    let tokLen := pos2Bv - pos1Bv
    wpRoInd ro Γ Ψ Q X
      (.let_ (v6Op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var pos2Bv) (Arg.var len)) fun p7 =>
       .jnz (Arg.var p7.1) (.jump doneTail (Arg.imm 0#32, ()))
         (.let_ (v6Op2 (OpCode.add i64) (Arg.var hlen) (Arg.var tlen)) fun p8 =>
          .let_ (v6Op2 (OpCode.add i64) (Arg.var p8.1) (Arg.imm 4#64)) fun p9 =>
          .let_ (v6Op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var p9.1) (Arg.imm 16#64))
            fun p10 =>
          .jnz (Arg.var p10.1) (.jump doneTail (Arg.imm 0#32, ()))
            (.stackalloc (ts := [i32, i64, i64, i8, i8, i64, i32]) 4 1 (fun v4Ptr doneV4 =>
              .store (t := i32) (Arg.imm 0#32) (Arg.var v4Ptr)
                (.let_ (v6Op2 (OpCode.add i64) (Arg.var sPtr) (Arg.var pos1Bv)) fun ps =>
                 .let_ (v6Op1 (OpCode.sext 32 64) (Arg.imm 0#32)) fun p23 =>
                 .let_ (v6Op2 (OpCode.add i64) (Arg.var v4Ptr) (Arg.var p23.1)) fun p24 =>
                 .call (as := [i64, i64, i64]) (bs := [i32]) "bssl_x509_parse_ipv4"
                   (Arg.var ps.1, Arg.var tokLen, Arg.var p24.1, ()) fun rc =>
                 .let_ (v6Op2 (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var rc.1) (Arg.imm 0#32))
                   fun c =>
                 .jnz (Arg.var c.1)
                   (.group (sig := [[i64, i64]])
                     (fun _ => Blocks.cons (fun q =>
                       .jump doneV4 (Arg.imm 1#32, Arg.var q.1, Arg.var q.2.1, Arg.var seenDc8,
                         Arg.var first', Arg.var pos2Bv, Arg.imm 0#32, ())) Blocks.nil)
                     (fun JsV =>
                       .let_ (v6Op1 (OpCode.zext 8 32) (Arg.var seenDc8)) fun q1 =>
                       .let_ (v6Op2 (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
                         (Arg.var q1.1) (Arg.imm 0#32)) fun q2 =>
                       .jnz (Arg.var q2.1)
                         (v6Copy4Expr headPtr hlen v4Ptr fun v =>
                           .jump JsV.1 (Arg.var v, Arg.var tlen, ()))
                         (v6Copy4Expr tailPtr tlen v4Ptr fun v =>
                           .jump JsV.1 (Arg.var hlen, Arg.var v, ()))))
                   (.jump doneV4 (Arg.imm 1000#32, Arg.var hlen, Arg.var tlen, Arg.var seenDc8,
                     Arg.var first', Arg.var pos2Bv, Arg.imm 0#32, ()))))
              (fun p =>
                .let_ (v6Op2 (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var p.1) (Arg.imm 1#32))
                  fun p23 =>
                .jnz (Arg.var p23.1)
                  (.jump JFinal (Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1,
                    Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1, ()))
                  (.jump doneTail (Arg.var p.2.2.2.2.2.2.1, ())))))) mk := by
  intro hlen tlen seenDc8 pos1Bv pos2Bv tokLen
  have hSext0 : BitVec.signExtend 64 0#32 = 0#64 := by decide
  change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm (decide (pos2Bv ≠ len))) _ _) mk
  rw [show len = BitVec.ofNat 64 bs.length from BitVec.eq_of_toNat_eq (by simp [hbsLen]),
    bv64_ne_ofNat_iff (by omega) (by omega)]
  by_cases hp2Eq : pos2 = bs.length
  · rw [decide_eq_false (fun hn => hn hp2Eq)]; refine wpRoInd_jnz_f ?_
    change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm ((16#64).ult (hlen + tlen + 4#64))) _ _) mk
    rw [bv64_add_ofNat_lt (by omega), bv64_add_ofNat_lt (by omega),
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      bv64_ult_ofNat_iff (by decide) (by omega)]
    by_cases hGt : head.length + tail.length + 4 > 16
    · rw [decide_eq_true hGt]; exact wpRoInd_jnz_t (hFail (Or.inr (Or.inl hGt)))
    · rw [decide_eq_false hGt]; refine wpRoInd_jnz_f ?_
      let tok := (bs.drop pos1).take (pos2 - pos1)
      obtain ⟨hTokLen, hTokBv, hTokToNat⟩ := tok_slice_props hp1Le hp2Le (by omega)
      change tok.length = pos2 - pos1 at hTokLen; change tokLen.toNat = pos2 - pos1 at hTokToNat
      have hSpNe : sPtr + pos1Bv ≠ 0#64 := by
        intro h0; have ht := congrArg BitVec.toNat h0
        have hsp : 0 < sPtr.toNat := Nat.pos_of_ne_zero fun h => hsNe (BitVec.eq_of_toNat_eq h)
        simp only [pos1Bv, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : pos1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : sPtr.toNat + pos1 < 2 ^ 64)] at ht
        omega
      refine wpRoInd_sa_region (H := Eq mk) rfl ⟨by decide, ⟨16, rfl⟩, by decide⟩
        fun v4Ptr m0 hm0 hDisj0 _ hNull0 _ doneV4 hdoneV4 => ?_
      obtain ⟨v0, hv0⟩ := region_to_cell32 hm0
      obtain ⟨hs0, hm1⟩ := store_cell (t := i32) 0#32 (by decide) hv0; refine ⟨hs0, ?_⟩
      let m1 := storeMem m0 i32 v4Ptr 0#32
      have hm1Reg : (region v4Ptr 4 ⋆ Eq mk) m1 :=
        sep_mono (fun _ h => cell_to_region (b := 4) h) hm1
      have hv4Ne : v4Ptr ≠ 0#64 := (hNull0 hNull).2 (by decide)
      have hfbTok : WebPkiFrameBytesReadable ro m1 (Eq mk) (sPtr + pos1Bv) tok :=
        fbr_of_br_eq (bytesReadable_slice hbr (by omega) (by omega))
          (fun h => storeMem_inter_eq_empty_of_disjoint (hDisj0 h) hs0)
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := [i32]) "bssl_x509_parse_ipv4"
        (Arg.var (sPtr + pos1Bv), Arg.var tokLen, Arg.var (v4Ptr + BitVec.signExtend 64 0#32), ())
        _) m1
      rw [hSext0, BitVec.add_zero]
      let PostV4 : Post [i32] := fun r m' =>
        match parseIpv4Asc tok with
        | none => r.1 = 0#32 ∧ (region v4Ptr 4 ⋆ Eq mk) m'
        | some v4 => r.1 = 1#32 ∧ (Eq (v4.At v4Ptr) ⋆ Eq mk) m'
      refine wpRoInd_call_has hV4 PostV4 ?_ ?_
      · dsimp only [bsslX509ParseIpv4Spec, vals, Arg.val]
        by_cases hBadLen : tokLen.ult 7#64 ∨ (15#64).ult tokLen
        · rw [ite_eq_left (Or.inr (Or.inr hBadLen))]
          have hNone : parseIpv4Asc tok = none := by
            unfold parseIpv4Asc
            rcases hBadLen with hlt | hgt
            · simp only [BitVec.ult, hTokToNat, decide_eq_true_eq] at hlt
              have : (7#64).toNat = 7 := rfl; simp [show tok.length < 7 by omega]
            · simp only [BitVec.ult, hTokToNat, decide_eq_true_eq] at hgt
              have : (15#64).toNat = 15 := rfl; simp [show tok.length > 15 by omega]
          dsimp only [PostV4]; rw [hNone]; exact ⟨rfl, hm1Reg⟩
        · rw [ite_eq_right (by
            intro h; rcases h with h | h | h; exact hSpNe h; exact hv4Ne h; exact hBadLen h)]
          refine ⟨tok, Eq mk, by rw [hTokLen, hTokToNat], hm1Reg, hfbTok, ?_⟩
          cases hP : parseIpv4Asc tok with
          | none => exact fun m' hm' => by dsimp only [PostV4]; rw [hP]; exact ⟨rfl, hm'⟩
          | some v4 => exact fun m' hm' => by dsimp only [PostV4]; rw [hP]; exact ⟨rfl, hm'⟩
      · rintro ⟨rc, ⟨⟩⟩ m2 hPost; dsimp only [PostV4] at hPost
        cases hP : parseIpv4Asc tok with
        | none =>
          rw [hP] at hPost; obtain ⟨rfl, hm2⟩ := hPost; refine wpRoInd_jnz_ne0_0 ?_
          exact hdoneV4 (1000#32, hlen, tlen, seenDc8, first', pos2Bv, 0#32, ()) m2 (Eq mk)
            (by fperm hm2) fun m' hm' => by
              subst hm'; change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm false) _ _) mk
              exact wpRoInd_jnz_f (hFail (Or.inr (Or.inr hP)))
        | some v4 =>
          rw [hP] at hPost; obtain ⟨rfl, hm2⟩ := hPost
          have hv4Len : v4.length = 4 := parseIpv4Asc_length hP
          refine wpRoInd_jnz_ne0_1 ?_
          have hm2Full : (Eq (v4.At v4Ptr) ⋆ region out16Ptr 16 ⋆ Eq (head.At headPtr) ⋆
              region (headPtr + hlen) (16 - head.length) ⋆ Eq (tail.At tailPtr) ⋆
              region (tailPtr + tlen) (16 - tail.length) ⋆ Eq mR) m2 := by
            have h := sep_subst_eq_l (by fperm hm2) hm; dsimp only [V6MemInv] at h; fperm h
          let head' := if seenDc then head else head ++ v4
          let tail' := if seenDc then tail ++ v4 else tail
          refine wpRoInd_join_group (fun q m3 =>
            q.1 = BitVec.ofNat 64 head'.length ∧ q.2.1 = BitVec.ofNat 64 tail'.length ∧
            (V6MemInv out16Ptr headPtr tailPtr mR head' tail' ⋆ region v4Ptr 4) m3) ?_ ?_
          · rintro _ ⟨q1, q2, ⟨⟩⟩ m3 ⟨rfl, rfl, hm3⟩
            exact hdoneV4 (1#32, BitVec.ofNat 64 head'.length, BitVec.ofNat 64 tail'.length,
              seenDc8, first', pos2Bv, 0#32, ()) m3
              (V6MemInv out16Ptr headPtr tailPtr mR head' tail') hm3 fun m' hm' => by
                change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm true) _ _) m'
                exact wpRoInd_jnz_t (hOk v4 m' hp2Eq (by omega) hP hv4Len hm')
          · intro JsV hJsV
            cases seenDc with
            | false =>
              change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm true) _ _) m2; refine wpRoInd_jnz_t ?_
              exact wpRoInd_v4_copy_buf16 hCpy hv4Len (by omega) (by fperm hm2Full)
                fun m3 hm3 => hJsV _ m3
                  ⟨rfl, rfl, by dsimp only [V6MemInv, head', tail']; fperm hm3⟩
            | true =>
              change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm false) _ _) m2; refine wpRoInd_jnz_f ?_
              exact wpRoInd_v4_copy_buf16 hCpy hv4Len (by omega) (by fperm hm2Full)
                fun m3 hm3 => hJsV _ m3
                  ⟨rfl, rfl, by dsimp only [V6MemInv, head', tail']; fperm hm3⟩
  · rw [decide_eq_true hp2Eq]; exact wpRoInd_jnz_t (hFail (Or.inl hp2Eq))

private abbrev v6StoreBe2Expr {rs : List Ty} (bufPtr plen wPtr : BitVec 64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ (v6Op2 (OpCode.add i64) (Arg.var bufPtr) (Arg.var plen)) fun a0 =>
  .load i16 (Arg.var wPtr) fun ld0 =>
  .let_ (v6Op1 (OpCode.zext 16 32) (Arg.var ld0)) fun p23 =>
  .let_ (v6Op2 (OpCode.ashr i32) (Arg.var p23.1) (Arg.imm 8#32)) fun p24 =>
  .let_ (v6Op2 (OpCode.and i32) (Arg.var p24.1) (Arg.imm 255#32)) fun p25 =>
  .let_ (v6Op1 (OpCode.trunc 32 8) (Arg.var p25.1)) fun p26 =>
  .store (t := i8) (Arg.var p26.1) (Arg.var a0.1)
    (.let_ (v6Op2 (OpCode.add i64) (Arg.var plen) (Arg.imm 1#64)) fun o1 =>
     .let_ (v6Op2 (OpCode.add i64) (Arg.var bufPtr) (Arg.var o1.1)) fun a1 =>
     .load i16 (Arg.var wPtr) fun ld1 =>
     .let_ (v6Op1 (OpCode.zext 16 32) (Arg.var ld1)) fun p27 =>
     .let_ (v6Op2 (OpCode.and i32) (Arg.var p27.1) (Arg.imm 255#32)) fun p28 =>
     .let_ (v6Op1 (OpCode.trunc 32 8) (Arg.var p28.1)) fun p29 =>
     .store (t := i8) (Arg.var p29.1) (Arg.var a1.1)
       (.let_ (v6Op2 (OpCode.add i64) (Arg.var plen) (Arg.imm 2#64)) fun plen' => k plen'.1))

private theorem wpRoInd_store_be2_buf16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {bufPtr wPtr : BitVec 64}
    {prev : List UInt8} {b0 b1 : UInt8} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hle : prev.length + 2 ≤ 16)
    (hm : (cell16 wPtr (BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat)) ⋆ Eq (prev.At bufPtr) ⋆
      region (bufPtr + BitVec.ofNat 64 prev.length) (16 - prev.length) ⋆ R) m)
    (hk : ∀ m', (Eq ((prev ++ [b0, b1]).At bufPtr) ⋆
      region (bufPtr + BitVec.ofNat 64 (prev ++ [b0, b1]).length) (16 - (prev ++ [b0, b1]).length) ⋆
      region wPtr 2 ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (k (BitVec.ofNat 64 (prev ++ [b0, b1]).length)) m') :
    wpRoInd ro Γ Ψ Q X (v6StoreBe2Expr bufPtr (BitVec.ofNat 64 prev.length) wPtr k) m := by
  let plen := BitVec.ofNat 64 prev.length
  let w : BitVec 16 := BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat)
  change wpRoInd ro Γ Ψ Q X (.load i16 (Arg.var wPtr) _) m
  refine wpRoInd_load_val (load_cell16_ro (by fperm hm) : _ = some w) ?_
  change wpRoInd ro Γ Ψ Q X (.store (t := i8)
    (Arg.var (((w.setWidth 32).sshiftRight ((8#32).toNat % 32) &&& 255#32).setWidth 8))
    (Arg.var (bufPtr + plen)) _) m
  rw [bv16_be_hi b0 b1]
  obtain ⟨hsA, hm3⟩ := store_buf16_byte (b := b0) (by omega)
    (by fperm hm : (Eq (prev.At bufPtr) ⋆ region (bufPtr + plen) (16 - prev.length) ⋆ _) m)
  refine wpRoInd_store_val hsA ?_
  change wpRoInd ro Γ Ψ Q X (.load i16 (Arg.var wPtr) _) _
  refine wpRoInd_load_val (load_cell16_ro (by fperm hm3) : _ = some w) ?_
  have hlen1 : (prev ++ [b0]).length = prev.length + 1 := by simp
  change wpRoInd ro Γ Ψ Q X (.store (t := i8) (Arg.var ((w.setWidth 32 &&& 255#32).setWidth 8))
    (Arg.var (bufPtr + (plen + 1#64))) _) _
  rw [bv16_be_lo b0 b1, bv64_add_one_eq prev.length (by omega), ← hlen1]
  rw [← hlen1] at hm3
  obtain ⟨hsB, hm4⟩ := store_buf16_byte (b := b1) (by omega) hm3
  refine wpRoInd_store_val hsB ?_
  have hLen2 : plen + 2#64 = BitVec.ofNat 64 (prev ++ [b0, b1]).length := by
    rw [List.length_append]; exact bv64_add_ofNat_lt (by omega)
  change wpRoInd ro Γ Ψ Q X (k (plen + 2#64)) _; rw [hLen2]
  let m4 := storeMem (storeMem m i8 (bufPtr + BitVec.ofNat 64 prev.length) b0.toBitVec) i8
    (bufPtr + BitVec.ofNat 64 (prev ++ [b0]).length) b1.toBitVec
  have hm4' : (Eq ((prev ++ [b0, b1]).At bufPtr) ⋆
      region (bufPtr + BitVec.ofNat 64 (prev ++ [b0, b1]).length) (16 - (prev ++ [b0, b1]).length) ⋆
      region wPtr 2 ⋆ R) m4 := by
    have h1 := sep_mono (fun _ h => cell_to_region (b := 2) h)
      (by fperm hm4 : (cell16 wPtr w ⋆ _) m4)
    have hlen2 : (prev ++ [b0]).length + 1 = (prev ++ [b0, b1]).length := by simp
    rw [hlen2, List.append_assoc] at h1; fperm h1
  exact hk m4 hm4'

private theorem wpRoInd_ipv6_hex16_branch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {mk mR : Mem 64}
    {sPtr out16Ptr headPtr tailPtr : BitVec 64} {bs head tail : List UInt8}
    {pos1 pos2 : Nat} {seenDc : Bool} {first' : BitVec 8}
    {JLoop : Cont [i64, i64, i8, i8, i64]} {doneTail : Cont [i32]}
    (hHex : Γ.Has "asym_parse_hex_u16" (asymParseHexU16Spec ro))
    (hsNoWrap : sPtr.toNat + bs.length < 2 ^ 64)
    (hp1Le : pos1 ≤ pos2) (hp2Le : pos2 ≤ bs.length) (hSumLe : head.length + tail.length ≤ 16)
    (hbr : BytesReadable ro mk sPtr bs)
    (hm : V6MemInv out16Ptr headPtr tailPtr mR head tail mk)
    (hFail : (head.length + tail.length + 2 > 16 ∨
      parseHexU16 ((bs.drop pos1).take (pos2 - pos1)) = none) → doneTail (0#32, ()) mk)
    (hOk : ∀ be2 m', head.length + tail.length + 2 ≤ 16 →
      parseHexU16 ((bs.drop pos1).take (pos2 - pos1)) = some be2 → be2.length = 2 →
      V6MemInv out16Ptr headPtr tailPtr mR (if seenDc then head else head ++ be2)
        (if seenDc then tail ++ be2 else tail) m' →
      JLoop (BitVec.ofNat 64 (if seenDc then head else head ++ be2).length,
        BitVec.ofNat 64 (if seenDc then tail ++ be2 else tail).length,
        if seenDc then 1#8 else 0#8, first', BitVec.ofNat 64 pos2, ()) m') :
    let hlen := BitVec.ofNat 64 head.length
    let tlen := BitVec.ofNat 64 tail.length
    let seenDc8 : BitVec 8 := if seenDc then 1#8 else 0#8
    let pos1Bv := BitVec.ofNat 64 pos1
    let pos2Bv := BitVec.ofNat 64 pos2
    let tokLen := pos2Bv - pos1Bv
    wpRoInd ro Γ Ψ Q X
      (.let_ (v6Op2 (OpCode.add i64) (Arg.var hlen) (Arg.var tlen)) fun p7 =>
       .let_ (v6Op2 (OpCode.add i64) (Arg.var p7.1) (Arg.imm 2#64)) fun p8 =>
       .let_ (v6Op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var p8.1) (Arg.imm 16#64)) fun p9 =>
       .jnz (Arg.var p9.1) (.jump doneTail (Arg.imm 0#32, ()))
         (.stackalloc (ts := [i32, i64, i64, i32]) 2 2 (fun wPtr doneW =>
           .let_ (v6Op1 (OpCode.trunc 32 16) (Arg.imm 0#32)) fun p22 =>
           .store (t := i16) (Arg.var p22.1) (Arg.var wPtr)
             (.let_ (v6Op2 (OpCode.add i64) (Arg.var sPtr) (Arg.var pos1Bv)) fun ps =>
              .call (as := [i64, i64, i64]) (bs := [i32]) "asym_parse_hex_u16"
                (Arg.var ps.1, Arg.var tokLen, Arg.var wPtr, ()) fun rc =>
              .let_ (v6Op2 (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var rc.1) (Arg.imm 0#32))
                fun c =>
              .jnz (Arg.var c.1)
                (.group (sig := [[i64, i64]])
                  (fun _ => Blocks.cons (fun q =>
                    .jump doneW (Arg.imm 0#32, Arg.var q.1, Arg.var q.2.1, Arg.imm 0#32, ()))
                    Blocks.nil)
                  (fun JsW =>
                    .let_ (v6Op1 (OpCode.zext 8 32) (Arg.var seenDc8)) fun q1 =>
                    .let_ (v6Op2 (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
                      (Arg.var q1.1) (Arg.imm 0#32)) fun q2 =>
                    .jnz (Arg.var q2.1)
                      (v6StoreBe2Expr headPtr hlen wPtr fun v =>
                        .jump JsW.1 (Arg.var v, Arg.var tlen, ()))
                      (v6StoreBe2Expr tailPtr tlen wPtr fun v =>
                        .jump JsW.1 (Arg.var hlen, Arg.var v, ()))))
                (.jump doneW (Arg.imm 1000#32, Arg.var hlen, Arg.var tlen, Arg.imm 0#32, ()))))
           (fun p =>
             .let_ (v6Op2 (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var p.1) (Arg.imm 0#32))
               fun p22 =>
             .jnz (Arg.var p22.1)
               (.jump JLoop (Arg.var p.2.1, Arg.var p.2.2.1, Arg.var seenDc8, Arg.var first',
                 Arg.var pos2Bv, ()))
               (.jump doneTail (Arg.var p.2.2.2.1, ()))))) mk := by
  intro hlen tlen seenDc8 pos1Bv pos2Bv tokLen
  change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm ((16#64).ult (hlen + tlen + 2#64))) _ _) mk
  rw [bv64_add_ofNat_lt (by omega), bv64_add_ofNat_lt (by omega),
    show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    bv64_ult_ofNat_iff (by decide) (by omega)]
  by_cases hGt : head.length + tail.length + 2 > 16
  · rw [decide_eq_true hGt]; exact wpRoInd_jnz_t (hFail (Or.inl hGt))
  · rw [decide_eq_false hGt]; refine wpRoInd_jnz_f ?_
    let tok := (bs.drop pos1).take (pos2 - pos1)
    obtain ⟨hTokLen, hTokBv, hTokToNat⟩ := tok_slice_props hp1Le hp2Le (by omega)
    change tok.length = pos2 - pos1 at hTokLen; change tokLen.toNat = pos2 - pos1 at hTokToNat
    refine wpRoInd_sa_region (H := Eq mk) rfl ⟨by decide, ⟨8, rfl⟩, by decide⟩
      fun wPtr m0 hm0 hDisj0 _ _ _ doneW hdoneW => ?_
    obtain ⟨w0, hw0⟩ := region_to_cell16 hm0
    change wpRoInd ro Γ Ψ _ _ (.store (t := i16) (Arg.var ((0#32).setWidth 16)) (Arg.var wPtr) _) m0
    obtain ⟨hs0, hm1⟩ := store_cell (t := i16) ((0#32).setWidth 16) (by decide) hw0
    refine wpRoInd_store_val hs0 ?_
    let m1 := storeMem m0 i16 wPtr ((0#32).setWidth 16)
    have hm1Reg : (region wPtr 2 ⋆ Eq mk) m1 := sep_mono (fun _ h => cell_to_region (b := 2) h) hm1
    have hfbTok : WebPkiFrameBytesReadable ro m1 (Eq mk) (sPtr + pos1Bv) tok :=
      fbr_of_br_eq (bytesReadable_slice hbr (by omega) (by omega))
        (fun h => storeMem_inter_eq_empty_of_disjoint (hDisj0 h) hs0)
    let PostH : Post [i32] := fun r m' =>
      match parseHexU16 tok with
      | none => r.1 = 0#32 ∧ (region wPtr 2 ⋆ Eq mk) m'
      | some be2 =>
        r.1 = 1#32 ∧ (cell16 wPtr (BitVec.ofNat 16 ((decodeU16BE be2).getD 0)) ⋆ Eq mk) m'
    refine wpRoInd_call_has hHex PostH ?_ ?_
    · dsimp only [asymParseHexU16Spec, vals, Arg.val]
      by_cases hBadLen : tokLen = 0#64 ∨ (4#64).ult tokLen
      · rw [ite_eq_left hBadLen]
        have hNone : parseHexU16 tok = none := by
          unfold parseHexU16
          rcases hBadLen with h0 | hgt
          · have hz : pos2 - pos1 = 0 := by rw [← hTokToNat, h0]; rfl
            have hnil : tok = [] := List.eq_nil_of_length_eq_zero (by omega); simp [hnil]
          · simp only [BitVec.ult, hTokToNat, decide_eq_true_eq] at hgt
            have : (4#64).toNat = 4 := rfl; simp [show tok.length > 4 by omega]
        dsimp only [PostH]; rw [hNone]; exact ⟨rfl, hm1Reg⟩
      · rw [ite_eq_right hBadLen]
        refine ⟨tok, Eq mk, by rw [hTokLen, hTokToNat], hm1Reg, hfbTok, ?_⟩
        cases hP : parseHexU16 tok with
        | none => dsimp only [PostH]; rw [hP]; exact ⟨rfl, hm1Reg⟩
        | some be2 => exact fun m' hm' => by dsimp only [PostH]; rw [hP]; exact ⟨rfl, hm'⟩
    · rintro ⟨rc, ⟨⟩⟩ m2 hPost; dsimp only [PostH] at hPost
      cases hP : parseHexU16 tok with
      | none =>
        rw [hP] at hPost; obtain ⟨rfl, hm2⟩ := hPost; refine wpRoInd_jnz_ne0_0 ?_
        exact hdoneW (1000#32, hlen, tlen, 0#32, ()) m2 (Eq mk) (by fperm hm2) fun m' hm' => by
          subst hm'; change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm false) _ _) mk
          exact wpRoInd_jnz_f (hFail (Or.inr hP))
      | some be2 =>
        rw [hP] at hPost; obtain ⟨rfl, hm2⟩ := hPost
        obtain ⟨b0, b1, hbe2, hdec⟩ := parseHexU16_eq_pair hP; rw [hdec] at hm2
        refine wpRoInd_jnz_ne0_1 ?_
        have hm2Full : (cell16 wPtr (BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat)) ⋆
            region out16Ptr 16 ⋆ Eq (head.At headPtr) ⋆
            region (headPtr + hlen) (16 - head.length) ⋆ Eq (tail.At tailPtr) ⋆
            region (tailPtr + tlen) (16 - tail.length) ⋆ Eq mR) m2 := by
          have h := sep_subst_eq_l (by fperm hm2) hm; dsimp only [V6MemInv] at h; fperm h
        let head' := if seenDc then head else head ++ [b0, b1]
        let tail' := if seenDc then tail ++ [b0, b1] else tail
        refine wpRoInd_join_group (fun q m3 =>
          q.1 = BitVec.ofNat 64 head'.length ∧ q.2.1 = BitVec.ofNat 64 tail'.length ∧
          (V6MemInv out16Ptr headPtr tailPtr mR head' tail' ⋆ region wPtr 2) m3) ?_ ?_
        · rintro _ ⟨q1, q2, ⟨⟩⟩ m3 ⟨rfl, rfl, hm3⟩
          exact hdoneW (0#32, BitVec.ofNat 64 head'.length, BitVec.ofNat 64 tail'.length, 0#32, ())
            m3 (V6MemInv out16Ptr headPtr tailPtr mR head' tail') hm3 fun m' hm' => by
              change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm true) _ _) m'; refine wpRoInd_jnz_t ?_
              change JLoop _ m'
              have h := hOk be2 m' (by omega) hP (by simp [hbe2])
                (by simpa [hbe2, head', tail'] using hm')
              simpa [hbe2, head', tail'] using h
        · intro JsW hJsW
          cases seenDc with
          | false =>
            change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm true) _ _) m2; refine wpRoInd_jnz_t ?_
            exact wpRoInd_store_be2_buf16 (bufPtr := headPtr) (prev := head) (b0 := b0) (b1 := b1)
              (k := fun v => .jump JsW (Arg.var v, Arg.var tlen, ())) (by omega) (by fperm hm2Full)
              fun m4 hm4 => hJsW _ m4 ⟨rfl, rfl, by dsimp only [V6MemInv, head', tail']; fperm hm4⟩
          | true =>
            change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm false) _ _) m2; refine wpRoInd_jnz_f ?_
            exact wpRoInd_store_be2_buf16 (bufPtr := tailPtr) (prev := tail) (b0 := b0) (b1 := b1)
              (k := fun v => .jump JsW (Arg.var hlen, Arg.var v, ())) (by omega) (by fperm hm2Full)
              fun m4 hm4 => hJsW _ m4 ⟨rfl, rfl, by dsimp only [V6MemInv, head', tail']; fperm hm4⟩

/-! ## 5. Main Compositional WP Theorem (`bssl_x509_parse_ipv6_wp`) -/

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_parse_ipv6`. -/
public theorem bssl_x509_parse_ipv6_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hV4 : Γ.Has "bssl_x509_parse_ipv4" (bsslX509ParseIpv4Spec ro))
    (hHex : Γ.Has "asym_parse_hex_u16" (asymParseHexU16Spec ro)) :
    ∀ a m Q X, bsslX509ParseIpv6Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_parse_ipv6_body a m Q X := by
  rintro ⟨sPtr, len, out16Ptr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_parse_ipv6_body; dsimp only [bsslX509ParseIpv6Spec] at hspec
  by_cases hS : sPtr = 0#64
  · subst hS; simp only [true_or, ↓reduceIte] at hspec; exact wpRoInd_jnz_t hspec
  · change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm (decide (sPtr = 0#64))) _ _) m
    rw [decide_eq_false hS]; refine wpRoInd_jnz_f ?_
    by_cases hO : out16Ptr = 0#64
    · subst hO; simp only [hS, true_or, or_true, ↓reduceIte] at hspec; exact wpRoInd_jnz_t hspec
    · change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm (decide (out16Ptr = 0#64))) _ _) m
      rw [decide_eq_false hO]; refine wpRoInd_jnz_f ?_
      by_cases hLo : len.ult 2#64 = true
      · simp only [hS, hO, hLo, true_or, or_true, ↓reduceIte] at hspec
        change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm (len.ult 2#64)) _ _) m
        rw [hLo]; exact wpRoInd_jnz_t hspec
      · have hLoF : len.ult 2#64 = false := Bool.eq_false_iff.mpr hLo
        change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm (len.ult 2#64)) _ _) m
        rw [hLoF]; refine wpRoInd_jnz_f ?_
        by_cases hHi : (45#64).ult len = true
        · simp only [hS, hO, hLoF, hHi, or_true, ↓reduceIte] at hspec
          change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm ((45#64).ult len)) _ _) m
          rw [hHi]; exact wpRoInd_jnz_t hspec
        · have hHiF : (45#64).ult len = false := Bool.eq_false_iff.mpr hHi
          change wpRoInd ro Γ Ψ Q X (.jnz (Arg.imm ((45#64).ult len)) _ _) m
          rw [hHiF]; refine wpRoInd_jnz_f ?_
          simp only [hS, hO, hLoF, hHiF, Bool.false_eq_true, or_self, ↓reduceIte] at hspec
          obtain ⟨hNull0, bs, R, hbsLen, hsNoWrap, hmReg, hFr, hPost⟩ := hspec
          have hLenLo : 2 ≤ bs.length := by
            rw [hbsLen]; simp only [BitVec.ult, decide_eq_false_iff_not] at hLoF
            exact Nat.le_of_not_lt hLoF
          have hLenHi : bs.length ≤ 45 := by
            rw [hbsLen]; simp only [BitVec.ult, decide_eq_false_iff_not] at hHiF
            exact Nat.le_of_not_lt hHiF
          have hfit : bs.length < 2 ^ 64 := by omega
          have hLenBv : len = BitVec.ofNat 64 bs.length := BitVec.eq_of_toNat_eq (by simp [hbsLen])
          rw [← parseIpv6Imp_eq_parseIpv6Asc bs] at hPost
          obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hmReg : (R ⋆ region out16Ptr 16) m)
          have hmEq : (region out16Ptr 16 ⋆ Eq mR) m := by fperm hmSplit
          have hSext0 : BitVec.signExtend 64 0#32 = 0#64 := by decide
          have hSext1 : BitVec.signExtend 64 1#32 = 1#64 := by decide
          have hC58 : (58#32 : BitVec 32) = BitVec.ofNat 32 (0x3a : UInt8).toNat := rfl
          refine wpRoInd_sa_buf16_zero hmEq fun headPtr m1 hm1 hDisj1 hNull1 _ hdoneHead => ?_
          refine wpRoInd_sa_buf16_zero hm1 fun tailPtr m2 hm2 hDisj2 hNull2 doneTail hdoneTail => ?_
          have hm2Reg :
              (region out16Ptr 16 ⋆ region headPtr 16 ⋆ region tailPtr 16 ⋆ Eq mR) m2 := by
            fperm hm2
          have hUnwind : ∀ {P : Mem 64 → Prop} {rc : BitVec 32} {m_out},
              (P ⋆ region headPtr 16 ⋆ region tailPtr 16 ⋆ Eq mR) m_out →
              (∀ m0, (P ⋆ R) m0 → Q (rc, ()) m0) → doneTail (rc, ()) m_out :=
            fun hmo hQ => hdoneTail _ _ (_ ⋆ region headPtr 16 ⋆ Eq mR) (by fperm hmo)
              fun m1' hm1' => hdoneHead _ _ (_ ⋆ Eq mR) (by fperm hm1')
                fun m0' hm0' => hQ m0' (by have h := sep_subst_eq_l (by fperm hm0') hR; fperm h)
          have hDoneTailNone : ∀ m_out,
              (region out16Ptr 16 ⋆ region headPtr 16 ⋆ region tailPtr 16 ⋆ Eq mR) m_out →
              parseIpv6Imp bs = none → doneTail (0#32, ()) m_out := fun _ hmo hN =>
            hUnwind hmo fun m0 hm0 => by rw [hN] at hPost; exact hPost m0 hm0
          have hDoneTailSome : ∀ v16 m_out,
              (Eq (v16.At out16Ptr) ⋆ region headPtr 16 ⋆ region tailPtr 16 ⋆ Eq mR) m_out →
              parseIpv6Imp bs = some v16 → doneTail (1#32, ()) m_out := fun _ _ hmo hS' =>
            hUnwind hmo fun m0 hm0 => by rw [hS'] at hPost; exact hPost m0 hm0
          have hBrOfReg : ∀ mk,
              (region out16Ptr 16 ⋆ region headPtr 16 ⋆ region tailPtr 16 ⋆ Eq mR) mk →
              webPkiNullReserved ro mk ∧ BytesReadable ro mk sPtr bs := fun mk hmk => by
            have hdom := reg3_eq_same_dom hm2Reg hmk
            refine ⟨nullReserved_of_same_dom hdom (hNull2 (hNull1 hNull0).1).1, ?_⟩
            rcases hFr with hRam | ⟨hDisj, R_ro, hRo⟩
            · obtain ⟨R', hR'⟩ := hRam mR hR
              exact Or.inl ⟨region out16Ptr 16 ⋆ region headPtr 16 ⋆ region tailPtr 16 ⋆ R', by
                have h := sep_subst_eq_l (by fperm hmk : (Eq mR ⋆ _) mk) hR'; fperm h⟩
            · exact Or.inr ⟨mem_inter_ro_of_same_dom hdom (hDisj2 (hDisj1 hDisj)), R_ro, hRo⟩
          have hBrM2 : BytesReadable ro m2 sPtr bs := (hBrOfReg m2 hm2Reg).2
          have hImpBody : parseIpv6Imp bs =
              if bs.getD 0 0 == 0x3a then
                if bs.getD 1 0 != 0x3a then none
                else if bs.length == 2 then some (List.replicate 16 0)
                else parseIpv6LoopAux bs.length bs 2 true true [] []
              else parseIpv6LoopAux bs.length bs 0 true false [] [] := by
            unfold parseIpv6Imp
            simp [show ¬ (bs.length < 2) by omega, show ¬ (bs.length > 45) by omega]
          change wpRoInd ro Γ Ψ _ _ (.group (sig := [[i8, i64]]) _ _) m2
          refine wpRoInd_join_group (fun q mk =>
            ∃ (seenDc0 : Bool) (pos0 : Nat), pos0 ≤ bs.length ∧
              q.1 = (if seenDc0 then 1#8 else 0#8) ∧ q.2.1 = BitVec.ofNat 64 pos0 ∧ mk = m2 ∧
              parseIpv6Imp bs = parseIpv6LoopAux (bs.length - pos0) bs pos0 true seenDc0 [] [])
            ?_ ?_
          · rintro _ ⟨s0Bv, p0Bv, ⟨⟩⟩ mk ⟨seenDc0, pos0, hp0Le, hs0Eq, hp0Eq, hmkEq, hImpEq⟩
            dsimp only at hs0Eq hp0Eq; subst hs0Eq; subst hp0Eq; rw [hmkEq]
            refine wpRoInd_join_group (fun q mF =>
              ∃ (head tail : List UInt8) (seenDc : Bool),
                head.length ≤ 16 ∧ tail.length ≤ 16 ∧
                q.1 = BitVec.ofNat 64 head.length ∧ q.2.1 = BitVec.ofNat 64 tail.length ∧
                q.2.2.1 = (if seenDc then 1#8 else 0#8) ∧
                V6MemInv out16Ptr headPtr tailPtr mR head tail mF ∧
                parseIpv6Imp bs = parseIpv6Finalize seenDc head tail) ?_ ?_
            · rintro _ ⟨hBv, tBv, sdBv, fBv, posBv, ⟨⟩⟩ mF
                ⟨head, tail, seenDc, hh, ht, hhEq, htEq, hsdEq, hmF, hFinEq⟩
              dsimp only at hhEq htEq hsdEq; subst hhEq; subst htEq; subst hsdEq
              dsimp only [Blocks.get]
              exact wpRoInd_ipv6_finalize hCpy hZero hh ht hmF
                (fun m_out hmo hN => hDoneTailNone m_out hmo (hFinEq.trans hN))
                (fun v16 m_out hmo hS' => hDoneTailSome v16 m_out hmo (hFinEq.trans hS'))
            · intro JFinal hJFinal
              let LoopInv : Tup Val [i64, i64, i8, i8, i64] → Mem 64 → Prop := fun q mk =>
                ∃ (head tail : List UInt8) (seenDc first : Bool) (pos : Nat),
                  head.length + tail.length ≤ 16 ∧ pos ≤ bs.length ∧
                  q.1 = BitVec.ofNat 64 head.length ∧ q.2.1 = BitVec.ofNat 64 tail.length ∧
                  q.2.2.1 = (if seenDc then 1#8 else 0#8) ∧
                  q.2.2.2.1 = (if first then 1#8 else 0#8) ∧ q.2.2.2.2.1 = BitVec.ofNat 64 pos ∧
                  V6MemInv out16Ptr headPtr tailPtr mR head tail mk ∧
                  parseIpv6Imp bs = parseIpv6LoopAux (bs.length - pos) bs pos first seenDc head tail
              refine wpRoInd_loop_inv LoopInv (fun q _ => bs.length - q.2.2.2.2.1.toNat) ?_ ?_
              · intro JLoop hJLoop
                have hm2V6 : V6MemInv out16Ptr headPtr tailPtr mR [] [] m2 := by
                  have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
                  dsimp only [V6MemInv, List.length_nil, Nat.sub_zero]
                  rw [h0, BitVec.add_zero, BitVec.add_zero, ← region0_eq_nil_At headPtr,
                    ← region0_eq_nil_At tailPtr]
                  have h1 := region_split (a := headPtr) (n1 := 0) (n2 := 16) (by decide)
                  have h2 := region_split (a := tailPtr) (n1 := 0) (n2 := 16) (by decide)
                  simp only [Nat.zero_add, BitVec.add_zero] at h1 h2
                  rw [h1, h2] at hm2Reg; fperm hm2Reg
                exact hJLoop _ m2 ⟨[], [], seenDc0, true, pos0, by decide, hp0Le, rfl, rfl, rfl,
                  rfl, rfl, hm2V6, hImpEq⟩
              · rintro JLoop ⟨hBv, tBv, sdBv, fBv, posBv, ⟨⟩⟩ mk
                  ⟨head, tail, seenDc, first, pos, hSumLe, hposLe, hhEq, htEq, hsdEq, hfEq, hposEq,
                    hmK, hLoopEq⟩ hRec
                dsimp only at hhEq htEq hsdEq hfEq hposEq
                subst hhEq; subst htEq; subst hsdEq; subst hfEq; subst hposEq
                dsimp only [Blocks.get]
                obtain ⟨hNullK, hBrK⟩ :=
                  hBrOfReg mk (v6MemInv_collapse_out (by omega) (by omega) hmK)
                have hDoneN : parseIpv6Imp bs = none → doneTail (0#32, ()) mk :=
                  hDoneTailNone mk (v6MemInv_collapse_out (by omega) (by omega) hmK)
                have hUltPos : (BitVec.ofNat 64 pos).ult len = decide (pos < bs.length) := by
                  rw [hLenBv]; exact bv64_ult_ofNat_iff (by omega) hfit
                change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm ((BitVec.ofNat 64 pos).ult len)) _ _) mk
                rw [hUltPos]
                by_cases hlt : pos < bs.length
                · rw [decide_eq_true hlt]; refine wpRoInd_jnz_t ?_
                  rw [show bs.length - pos = (bs.length - pos - 1) + 1 by omega] at hLoopEq
                  unfold parseIpv6LoopAux at hLoopEq
                  simp only [show ¬ (pos ≥ bs.length) by omega, decide_false, Bool.false_eq_true,
                    ↓reduceIte] at hLoopEq
                  let AfterInv : Tup Val [i8, i64] → Mem 64 → Prop := fun q mA =>
                    ∃ (seenDc1 : Bool) (pos1 : Nat), pos ≤ pos1 ∧ pos1 < bs.length ∧
                      q.1 = (if seenDc1 then 1#8 else 0#8) ∧ q.2.1 = BitVec.ofNat 64 pos1 ∧
                      mA = mk ∧
                      parseIpv6Imp bs = parseIpv6AfterTok (bs.length - pos - 1) bs pos1 seenDc1
                        head tail
                  refine wpRoInd_join_group AfterInv ?_ ?_
                  · rintro _ ⟨sd1Bv, p1Bv, ⟨⟩⟩ mA ⟨seenDc1, pos1, hp1Ge, hp1Lt, hsd1Eq, hp1Eq,
                      hmA, hAftEq⟩
                    dsimp only at hsd1Eq hp1Eq; subst hsd1Eq; subst hp1Eq; rw [hmA]
                    dsimp only [Blocks.get]
                    change wpRoInd ro Γ Ψ _ _ (.group (sig := [[i64, i32]]) _ _) mk
                    refine wpRoInd_ipv6_scan_tok (pos1 := pos1) hbsLen hfit (by omega) hBrK ?_
                    let tok := (bs.drop pos1).takeWhile (· != 0x3a)
                    let pos2 := pos1 + tok.length
                    have hTokEqSlice : tok = (bs.drop pos1).take (pos2 - pos1) := by
                      have h1 := takeWhile_append_drop_v6 (· != 0x3a) (bs.drop pos1)
                      rw [show pos2 - pos1 = tok.length by omega]
                      conv => rhs; rw [← h1]; rw [List.take_left]
                    have hp2Le : pos2 ≤ bs.length := by
                      have h1 := congrArg List.length
                        (takeWhile_append_drop_v6 (· != 0x3a) (bs.drop pos1))
                      simp only [List.length_append, List.length_drop] at h1
                      show pos1 + tok.length ≤ bs.length; dsimp only [tok]; omega
                    have hTokEq0 : decide (BitVec.ofNat 64 pos2 - BitVec.ofNat 64 pos1 = 0#64) =
                        tok.isEmpty := by
                      rw [bv64_sub_ofNat_lt (by omega) (by omega),
                        show pos2 - pos1 = tok.length by omega,
                        show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
                        bv64_eq_ofNat_iff (by omega) (by decide)]
                      cases tok <;> simp
                    change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm
                      (decide (BitVec.ofNat 64 pos2 - BitVec.ofNat 64 pos1 = 0#64))) _ _) mk
                    rw [hTokEq0]; dsimp only [parseIpv6AfterTok] at hAftEq
                    by_cases hEmp : tok.isEmpty = true
                    · rw [hEmp]; dsimp only [tok] at hEmp
                      simp only [hEmp, ↓reduceIte] at hAftEq
                      exact wpRoInd_jnz_t (hDoneN hAftEq)
                    · have hEmpF : tok.isEmpty = false := Bool.eq_false_iff.mpr hEmp
                      have hTokPos : 0 < tok.length := by
                        cases ht : tok with | nil => simp [ht] at hEmpF | cons _ _ => simp
                      rw [hEmpF]; dsimp only [tok] at hEmpF
                      simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hAftEq
                      refine wpRoInd_jnz_f ?_
                      change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm (decide ((if tok.contains 0x2e = true
                        then 1#32 else 0#32) ≠ 0#32))) _ _) mk
                      by_cases hDot : tok.contains 0x2e = true
                      · rw [hDot]; dsimp only [tok] at hDot
                        simp only [hDot, ↓reduceIte] at hAftEq ⊢
                        refine wpRoInd_jnz_t ?_
                        refine wpRoInd_ipv6_v4_branch hV4 hCpy hS hbsLen hsNoWrap (by omega) hp2Le
                          hSumLe hNullK hBrK hmK ?_ ?_
                        · rintro (hNe | hGt | hNone)
                          · simp only [bne_iff_ne.mpr hNe, Bool.true_or, ↓reduceIte] at hAftEq
                            exact hDoneN hAftEq
                          · simp only [hGt, decide_true, Bool.or_true, ↓reduceIte] at hAftEq
                            exact hDoneN hAftEq
                          · dsimp only [tok] at hTokEqSlice; rw [← hTokEqSlice] at hNone
                            exact hDoneN (by
                              split at hAftEq
                              · exact hAftEq
                              · rw [hNone] at hAftEq; exact hAftEq)
                        · intro v4 m' hp2Eq hLe4 hSome hv4Len hm'
                          dsimp only [pos2, tok] at hp2Eq hTokEqSlice
                          rw [← hTokEqSlice] at hSome
                          simp only [hp2Eq, bne_self_eq_false,
                            show ¬ (head.length + tail.length + 4 > 16) by omega, decide_false,
                            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hSome] at hAftEq
                          refine hJFinal _ m' ⟨if seenDc1 then head else head ++ v4,
                            if seenDc1 then tail ++ v4 else tail, seenDc1,
                            by cases seenDc1 <;> simp [hv4Len] <;> omega,
                            by cases seenDc1 <;> simp [hv4Len] <;> omega, rfl, rfl, rfl, hm', ?_⟩
                          cases seenDc1 <;> simpa using hAftEq
                      · have hDotF : tok.contains 0x2e = false := Bool.eq_false_iff.mpr hDot
                        rw [hDotF]; dsimp only [tok] at hDotF
                        simp only [hDotF, Bool.false_eq_true, ↓reduceIte] at hAftEq ⊢
                        refine wpRoInd_jnz_f ?_
                        refine wpRoInd_ipv6_hex16_branch hHex hsNoWrap (by omega) hp2Le hSumLe
                          hBrK hmK ?_ ?_
                        · rintro (hGt | hNone)
                          · simp only [hGt, decide_true, ↓reduceIte] at hAftEq; exact hDoneN hAftEq
                          · dsimp only [tok] at hTokEqSlice; rw [← hTokEqSlice] at hNone
                            exact hDoneN (by
                              split at hAftEq
                              · exact hAftEq
                              · rw [hNone] at hAftEq; exact hAftEq)
                        · intro be2 m' hLe2 hSome hbe2Len hm'
                          dsimp only [tok] at hTokEqSlice; rw [← hTokEqSlice] at hSome
                          simp only [show ¬ (head.length + tail.length + 2 > 16) by omega,
                            decide_false, Bool.false_eq_true, ↓reduceIte, hSome] at hAftEq
                          refine hRec _ m' (by
                            change bs.length - (BitVec.ofNat 64 pos2).toNat <
                              bs.length - (BitVec.ofNat 64 pos).toNat
                            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega : pos2 < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)]; omega)
                            ⟨if seenDc1 then head else head ++ be2,
                             if seenDc1 then tail ++ be2 else tail, seenDc1, false, pos2,
                             by cases seenDc1 <;> simp [hbe2Len] <;> omega, hp2Le, rfl, rfl, rfl,
                             rfl, rfl, hm', ?_⟩
                          cases seenDc1 with
                          | false =>
                            simpa using hAftEq.trans (parseIpv6LoopAux_fuel_indep
                              (bs.length - pos - 1) (bs.length - pos2) bs pos2 false false
                              (head ++ be2) tail (by omega) (Nat.le_refl _))
                          | true =>
                            simpa using hAftEq.trans (parseIpv6LoopAux_fuel_indep
                              (bs.length - pos - 1) (bs.length - pos2) bs pos2 false true
                              head (tail ++ be2) (by omega) (Nat.le_refl _))
                  · intro Js2 hJs2
                    cases first with
                    | true =>
                      change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm false) _ _) mk
                      exact wpRoInd_jnz_f (hJs2 _ mk ⟨seenDc, pos, Nat.le_refl _, hlt, rfl, rfl,
                        rfl, by simpa [parseIpv6AfterTok] using hLoopEq⟩)
                    | false =>
                      change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm true) _ _) mk
                      refine wpRoInd_jnz_t ?_
                      let c0 := bs[pos]'hlt
                      have hGet0 : bs.getD pos 0 = c0 := by
                        simp [c0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                      simp only [Bool.not_false, ↓reduceIte, hGet0] at hLoopEq
                      change wpRoInd ro Γ Ψ _ _ (.load i8 (Arg.var (sPtr + BitVec.ofNat 64 pos)) _)
                        mk
                      refine wpRoInd_load_val (load_byte_of_bytesReadable hBrK hlt hfit) ?_
                      change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm
                        (decide (BitVec.setWidth 32 c0.toBitVec ≠ 58#32))) _ _) mk
                      rw [hC58, bv8_zext32_ne_const c0 0x3a]
                      by_cases hc0 : c0 = 0x3a
                      · rw [decide_eq_false (fun hn => hn hc0)]; refine wpRoInd_jnz_f ?_
                        simp only [hc0, bne_self_eq_false, Bool.false_eq_true,
                          ↓reduceIte] at hLoopEq
                        have hp1Bv := bv64_add_one_eq pos (by omega)
                        have hUle1 : len.ule (BitVec.ofNat 64 pos + 1#64) =
                            decide (bs.length ≤ pos + 1) := by
                          rw [hLenBv, hp1Bv]; exact bv64_ule_ofNat_iff hfit (by omega)
                        change wpRoInd ro Γ Ψ _ _
                          (.jnz (Arg.imm (len.ule (BitVec.ofNat 64 pos + 1#64))) _ _) mk
                        rw [hUle1]
                        by_cases hp1Ge : pos + 1 ≥ bs.length
                        · rw [decide_eq_true hp1Ge]
                          simp only [hp1Ge, decide_true, ↓reduceIte] at hLoopEq
                          exact wpRoInd_jnz_t (hDoneN hLoopEq)
                        · rw [decide_eq_false hp1Ge]; refine wpRoInd_jnz_f ?_
                          simp only [hp1Ge, decide_false, Bool.false_eq_true, ↓reduceIte] at hLoopEq
                          have hp1Lt : pos + 1 < bs.length := by omega
                          refine wpRoInd_join_group AfterInv (fun _ q mC h => hJs2 q mC h)
                            fun Js3 hJs3 => ?_
                          let c1 := bs[pos + 1]'hp1Lt
                          have hGet1 : bs.getD (pos + 1) 0 = c1 := by
                            simp [c1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1Lt]
                          rw [hGet1] at hLoopEq
                          change wpRoInd ro Γ Ψ _ _
                            (.load i8 (Arg.var (sPtr + (BitVec.ofNat 64 pos + 1#64))) _) mk
                          rw [hp1Bv]
                          refine wpRoInd_load_val (load_byte_of_bytesReadable hBrK hp1Lt hfit) ?_
                          change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm
                            (decide (BitVec.setWidth 32 c1.toBitVec = 58#32))) _ _) mk
                          rw [hC58, bv8_zext32_eq_const c1 0x3a]
                          by_cases hc1 : c1 = 0x3a
                          · rw [decide_eq_true hc1]; refine wpRoInd_jnz_t ?_
                            simp only [hc1, beq_self_eq_true, ↓reduceIte] at hLoopEq
                            cases seenDc with
                            | true =>
                              simp only [↓reduceIte] at hLoopEq
                              exact wpRoInd_jnz_t (hDoneN hLoopEq)
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hLoopEq
                              change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm false) _ _) mk
                              refine wpRoInd_jnz_f ?_
                              have hp2Bv : BitVec.ofNat 64 pos + 1#64 + 1#64 =
                                  BitVec.ofNat 64 (pos + 2) := by
                                rw [hp1Bv, bv64_add_one_eq (pos + 1) (by omega)]
                              change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm
                                (decide (BitVec.ofNat 64 pos + 1#64 + 1#64 = len))) _ _) mk
                              rw [hp2Bv, hLenBv, bv64_eq_ofNat_iff (by omega) hfit]
                              by_cases hp2Eq : pos + 2 = bs.length
                              · rw [decide_eq_true hp2Eq]; refine wpRoInd_jnz_t ?_
                                simp only [show pos + 1 + 1 = pos + 2 by omega, hp2Eq,
                                  decide_true, ↓reduceIte] at hLoopEq
                                exact hJFinal _ mk ⟨head, tail, true, by omega, by omega, rfl, rfl,
                                  rfl, hmK, hLoopEq⟩
                              · rw [decide_eq_false hp2Eq]; refine wpRoInd_jnz_f ?_
                                simp only [show pos + 1 + 1 = pos + 2 by omega, hp2Eq,
                                  decide_false, Bool.false_eq_true, ↓reduceIte] at hLoopEq
                                exact hJs3 _ mk ⟨true, pos + 2, by omega, by omega, rfl,
                                  hp2Bv, rfl, hLoopEq⟩
                          · rw [decide_eq_false hc1]; refine wpRoInd_jnz_f ?_
                            simp only [beq_eq_false_iff_ne.mpr hc1, Bool.false_eq_true,
                              ↓reduceIte] at hLoopEq
                            exact hJs3 _ mk ⟨seenDc, pos + 1, by omega, hp1Lt, rfl, hp1Bv, rfl,
                              hLoopEq⟩
                      · rw [decide_eq_true hc0]
                        simp only [bne_iff_ne.mpr hc0, ↓reduceIte] at hLoopEq
                        exact wpRoInd_jnz_t (hDoneN hLoopEq)
                · rw [decide_eq_false hlt]; refine wpRoInd_jnz_f ?_
                  rw [show bs.length - pos = 0 by omega] at hLoopEq
                  unfold parseIpv6LoopAux at hLoopEq
                  exact hJFinal _ mk ⟨head, tail, seenDc, by omega, by omega, rfl, rfl, rfl, hmK,
                    hLoopEq⟩
          · intro JEntry hJEntry
            have h0Lt : 0 < bs.length := by omega
            have h1Lt : 1 < bs.length := by omega
            let b0 := bs[0]'h0Lt; let b1 := bs[1]'h1Lt
            have hGet0 : bs.getD 0 0 = b0 := by
              simp [b0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0Lt]
            have hGet1 : bs.getD 1 0 = b1 := by
              simp [b1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1Lt]
            rw [hGet0, hGet1] at hImpBody
            change wpRoInd ro Γ Ψ _ _ (.load i8 (Arg.var (sPtr + BitVec.signExtend 64 0#32)) _) m2
            rw [hSext0]; refine wpRoInd_load_val (load_byte_of_bytesReadable hBrM2 h0Lt hfit) ?_
            change wpRoInd ro Γ Ψ _ _
              (.jnz (Arg.imm (decide (BitVec.setWidth 32 b0.toBitVec = 58#32))) _ _) m2
            rw [hC58, bv8_zext32_eq_const b0 0x3a]
            by_cases hb0 : b0 = 0x3a
            · rw [decide_eq_true hb0]; simp only [hb0, beq_self_eq_true, ↓reduceIte] at hImpBody
              refine wpRoInd_jnz_t ?_
              change wpRoInd ro Γ Ψ _ _ (.load i8 (Arg.var (sPtr + BitVec.signExtend 64 1#32)) _) m2
              rw [hSext1]; refine wpRoInd_load_val (load_byte_of_bytesReadable hBrM2 h1Lt hfit) ?_
              change wpRoInd ro Γ Ψ _ _
                (.jnz (Arg.imm (decide (BitVec.setWidth 32 b1.toBitVec ≠ 58#32))) _ _) m2
              rw [hC58, bv8_zext32_ne_const b1 0x3a]
              by_cases hb1 : b1 = 0x3a
              · rw [decide_eq_false (fun hn => hn hb1)]; refine wpRoInd_jnz_f ?_
                simp only [hb1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hImpBody
                change wpRoInd ro Γ Ψ _ _ (.jnz (Arg.imm (decide (2#64 = len))) _ _) m2
                rw [hLenBv, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                  bv64_eq_ofNat_iff (by decide) hfit]
                by_cases hLen2 : 2 = bs.length
                · rw [decide_eq_true hLen2]; refine wpRoInd_jnz_t ?_
                  simp only [← hLen2, beq_self_eq_true, ↓reduceIte] at hImpBody
                  refine wpRoInd_call_memzero hZero
                    (by fperm hm2Reg : (region out16Ptr (16#64).toNat ⋆ _) m2)
                    fun m3 hm3 _ => hDoneTailSome (List.replicate 16 0) m3 (by fperm hm3) hImpBody
                · rw [decide_eq_false hLen2]; refine wpRoInd_jnz_f ?_
                  simp only [beq_eq_false_iff_ne.mpr (Ne.symm hLen2), Bool.false_eq_true,
                    ↓reduceIte] at hImpBody
                  exact hJEntry _ m2 ⟨true, 2, hLenLo, by decide, rfl, rfl,
                    hImpBody.trans (parseIpv6LoopAux_fuel_indep bs.length (bs.length - 2) bs 2
                      true true [] [] (by omega) (Nat.le_refl _))⟩
              · rw [decide_eq_true hb1]; simp only [bne_iff_ne.mpr hb1, ↓reduceIte] at hImpBody
                exact wpRoInd_jnz_t (hDoneTailNone m2 hm2Reg hImpBody)
            · rw [decide_eq_false hb0]; refine wpRoInd_jnz_f ?_
              simp only [beq_eq_false_iff_ne.mpr hb0, Bool.false_eq_true, ↓reduceIte] at hImpBody
              exact hJEntry _ m2 ⟨false, 0, by omega, by decide, rfl, rfl,
                by simpa only [Nat.sub_zero] using hImpBody⟩

#assert_std3 bssl_x509_parse_ipv6_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
