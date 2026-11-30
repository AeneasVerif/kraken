/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex
public import LeanQbe.T.Examples.Xed.Spec.MetaParser1
public import LeanQbe.T.Examples.Xed.Spec.MetaParser2
public import LeanQbe.T.Examples.Xed.Spec.PatTokParser

/-!
# Intel XED Action Round-Trip & Line Combinator Proofs (`ActionParser.lean`)

Lossless round-trip proofs (`parseAction (prettyAction a) = .ok a`, `<= std3`)
and `joinWith " "` / `::`-suffix / `list_mapM` helpers shared with `PatParser.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.ActionParser

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaParser2
open LeanQbe.T.Examples.Xed.Spec.PatTokParser

public theorem ne_empty_left {a b : String} (ha : a ≠ "") : a ++ b ≠ "" :=
  String.isEmpty_eq_false_iff.mp (isEmpty_append_false ha)

public theorem ne_empty_right {a b : String} (hb : b ≠ "") : a ++ b ≠ "" := by
  intro h
  cases hbl : b.toList with
  | nil => exact hb (by rw [← String.ofList_toList (s := b), hbl])
  | cons x xs =>
    have hl := congrArg (fun s : String => s.toList) h
    rw [String.toList_append, hbl] at hl; simp at hl

private theorem endsWithStr_parens_none_of_arg (nm a : String)
    (ha_ne : a ≠ "") (ha_lp : '(' ∉ a.toList) :
    stripSuffixStr "()" (nm ++ "(" ++ a ++ ")") = none := by
  unfold stripSuffixStr
  have hfalse : endsWithStr (nm ++ "(" ++ a ++ ")") "()" = false := by
    unfold endsWithStr
    apply beq_false_of_ne
    intro htake
    have ha_l : a.toList ≠ [] := fun hn => ha_ne (by rw [← String.ofList_toList (s := a), hn])
    cases hrev : a.toList.reverse with
    | nil =>
      exfalso; apply ha_l
      have := congrArg List.reverse hrev
      simpa using this
    | cons d ds =>
      have hd_mem : d ∈ a.toList := List.mem_reverse.mp (by rw [hrev]; simp)
      have hd_ne : d ≠ '(' := fun e => ha_lp (e ▸ hd_mem)
      have hsl : (nm ++ "(" ++ a ++ ")").toList.reverse =
          ')' :: (d :: ds) ++ ('(' :: nm.toList.reverse) := by
        simp only [String.toList_append, List.reverse_append,
          show (")" : String).toList = [')'] by decide,
          show ("(" : String).toList = ['('] by decide,
          List.reverse_cons, List.reverse_nil, List.nil_append, hrev,
          List.cons_append, List.append_assoc]
      rw [hsl, show ("()" : String).toList.reverse = [')', '('] by decide] at htake
      simp only [List.cons_append] at htake
      injection htake with _ h2
      injection h2 with hdeq
      exact hd_ne hdeq
  rw [hfalse]; rfl

private theorem bindNt_parens_not_colon_parens (nt : String) :
    stripSuffixStr "():" (nt ++ "()") = none := by
  apply stripSuffixStr_none_of_last_ne (by decide)
  have h1 : (nt ++ "()").toList.getLast? = some ')' := by
    rw [String.toList_append, List.getLast?_append]
    simp [show ("()" : String).toList = ['(', ')'] by decide]
  have h2 : ("():" : String).toList.getLast? = some ':' := by decide
  rw [h1, h2]; decide

private theorem not_kw4_of_char {s : String} {c : Char} (hc : c ∈ s.toList)
    (h1 : c ∉ ("no_return" : String).toList) (h2 : c ∉ ("nothing" : String).toList)
    (h3 : c ∉ ("error" : String).toList) (h4 : c ∉ ("XED_RESET" : String).toList) :
    (s == "no_return") = false ∧ (s == "nothing") = false ∧
    (s == "error") = false ∧ (s == "XED_RESET") = false := by
  refine ⟨beq_false_of_ne (fun h => h1 (h ▸ hc)), beq_false_of_ne (fun h => h2 (h ▸ hc)),
    beq_false_of_ne (fun h => h3 (h ▸ hc)), beq_false_of_ne (fun h => h4 (h ▸ hc))⟩

private theorem emit_tok_guards {tok : PatTok} (ht : EmitTokWf tok) :
    (prettyPatTok tok == "no_return") = false ∧ (prettyPatTok tok == "nothing") = false ∧
    (prettyPatTok tok == "error") = false ∧ (prettyPatTok tok == "XED_RESET") = false ∧
    splitFirstStr "=" (prettyPatTok tok) = none ∧ parseNtCall? (prettyPatTok tok) = none ∧
    PatTokWf tok := by
  match tok, ht with
  | .bits bs, ht =>
    obtain ⟨hne, hbw⟩ := ht
    have hs := prettyBitVals_safe hbw
    have h0 : '0' ∈ (prettyBitVals bs).toList := by
      unfold prettyBitVals; rw [String.toList_append]; simp
    have hkw := not_kw4_of_char h0 (by decide) (by decide) (by decide) (by decide)
    have hno_eq : splitFirstStr "=" (prettyBitVals bs) = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ hs.2.1
    exact ⟨hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hno_eq,
      parseNtCall_none_of_no_rparen hs.2.2.2.2.2.2.1, ⟨hne, hbw⟩⟩
  | .capture f bs, ht =>
    obtain ⟨hf, hne, hbw⟩ := ht
    have hbs := prettyBitVals_safe hbw
    have hbr : '[' ∈ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append]; simp
    have hkw := not_kw4_of_char hbr (by decide) (by decide) (by decide) (by decide)
    have hno_eq_c : '=' ∉ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append]; simp [hf.2.1, hbs.2.1]
    have hno_rp_c : ')' ∉ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append]
      simp [hf.2.2.2.2.2.2.1, hbs.2.2.2.2.2.2.1]
    have hno_eq : splitFirstStr "=" (f ++ "[" ++ prettyBitVals bs ++ "]") = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ hno_eq_c
    exact ⟨hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hno_eq,
      parseNtCall_none_of_no_rparen hno_rp_c, ⟨hf, hne, hbw⟩⟩
  | .range f lo hi, ht =>
    have hf := patStrOk_of_ident ht
    have hlo := patStrOk_nat lo
    have hhi := patStrOk_nat hi
    have hbr : '[' ∈ (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append, String.toList_append]
      simp
    have hkw := not_kw4_of_char hbr (by decide) (by decide) (by decide) (by decide)
    have hno_eq_c : '=' ∉ (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]").toList := by
      intro hm
      simp only [String.toList_append, List.mem_append] at hm
      rcases hm with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · exact ht.2.1 h1
      · revert h2; decide
      · exact (hlo.2 '=' h3).2.2.2.2.2.1 rfl
      · revert h4; decide
      · exact (hhi.2 '=' h5).2.2.2.2.2.1 rfl
      · revert h6; decide
    have hno_rp_c : ')' ∉ (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]").toList := by
      intro hm
      simp only [String.toList_append, List.mem_append] at hm
      rcases hm with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · exact ht.2.2.2.2.2.2.1 h1
      · revert h2; decide
      · obtain ⟨d, hd⟩ := prettyNat_chars lo ')' h3
        match d with | 0|1|2|3|4|5|6|7|8|9 => cases hd | _ + 10 => cases hd
      · revert h4; decide
      · obtain ⟨d, hd⟩ := prettyNat_chars hi ')' h5
        match d with | 0|1|2|3|4|5|6|7|8|9 => cases hd | _ + 10 => cases hd
      · revert h6; decide
    have hno_eq :
        splitFirstStr "=" (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]") = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ hno_eq_c
    exact ⟨hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hno_eq,
      parseNtCall_none_of_no_rparen hno_rp_c, ht⟩
  | .macro nm, ht =>
    obtain ⟨hpt, hk1, hk2, hk3, _⟩ := ht
    have hnm := hpt.1
    have hno_eq : splitFirstStr "=" nm = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ hnm.2.1
    exact ⟨beq_false_of_ne hk1, beq_false_of_ne hk2, beq_false_of_ne hk3,
      beq_false_of_ne hpt.2.2.1, hno_eq, parseNtCall_none_of_no_rparen hnm.2.2.2.2.2.2.1, hpt⟩

public theorem patStrOk_action (a : Action) (ha : ActionWf a) :
    SafeTok (prettyAction a) ∧ '|' ∉ (prettyAction a).toList ∧ '>' ∉ (prettyAction a).toList := by
  match a, ha with
  | .noReturn, _ | .nothing, _ | .error, _ | .reset, _ =>
    refine ⟨safeTok_of_isSafeTok (by decide), ?_, ?_⟩ <;> decide
  | .emit tok, ht =>
    exact patStrOk_patTok tok (emit_tok_guards ht).2.2.2.2.2.2
  | .call nm arg, ha =>
    exact patStrOk_to_safeTok (patStrOk_ntCall nm arg ha.1 ha.2)
  | .bind f gv, ha =>
    obtain ⟨hf, _, hgv, _⟩ := ha
    have hf_ok := patStrOk_of_ident hf
    have hgv_ok := patStrOk_guardVal gv hgv
    have heq_ok : SafeTok "=" := safeTok_of_isSafeTok (by decide)
    have h1 : SafeTok (f ++ "=") :=
      ⟨⟨ne_empty_left hf_ok.1, fun c hc => by
        rw [String.toList_append, List.mem_append] at hc
        exact hc.elim (fun h => (hf_ok.2 c h).1) (heq_ok.1.2 c)⟩,
        fun hm => by rw [String.toList_append, List.mem_append] at hm
                     exact hm.elim (fun h => (hf_ok.2 '#' h).2.1 rfl) heq_ok.2.1,
        fun hm => by rw [String.toList_append, List.mem_append] at hm
                     exact hm.elim (fun h => (hf_ok.2 '\\' h).2.2.1 rfl) heq_ok.2.2⟩
    have hsuf : SafeTok (f ++ "=" ++ prettyGuardVal gv) :=
      ⟨⟨ne_empty_left h1.1.1, fun c hc => by
        rw [String.toList_append, List.mem_append] at hc
        exact hc.elim (h1.1.2 c) (fun h => (hgv_ok.2 c h).1)⟩,
        fun hm => by rw [String.toList_append, List.mem_append] at hm
                     exact hm.elim h1.2.1 (fun h => (hgv_ok.2 '#' h).2.1 rfl),
        fun hm => by rw [String.toList_append, List.mem_append] at hm
                     exact hm.elim h1.2.2 (fun h => (hgv_ok.2 '\\' h).2.2.1 rfl)⟩
    refine ⟨hsuf, ?_, ?_⟩
    · simp only [prettyAction, String.toList_append, List.mem_append, not_or]
      exact ⟨⟨hf.2.2.2.2.2.2.2.2.1, by decide⟩, fun hm => (hgv_ok.2 '|' hm).2.2.2.2.2.2.2.1 rfl⟩
    · simp only [prettyAction, String.toList_append, List.mem_append, not_or]
      exact ⟨⟨hf.2.2.2.2.2.2.2.2.2, by decide⟩, fun hm => (hgv_ok.2 '>' hm).2.2.2.2.2.2.2.2 rfl⟩
  | .bindNt f nt c, ha =>
    obtain ⟨hf, _, hnt⟩ := ha
    have hsuf : SafeTok (if c then "():" else "()") := by
      cases c <;> exact safeTok_of_isSafeTok (by decide)
    have hnb_bar : '|' ∉ (if c then "():" else "()").toList := by cases c <;> decide
    have hnb_gt : '>' ∉ (if c then "():" else "()").toList := by cases c <;> decide
    have hstr : prettyAction (.bindNt f nt c) = f ++ "=" ++ nt ++ (if c then "():" else "()") := by
      cases c <;> simp [prettyAction, String.append_assoc]
    rw [hstr]
    have heq_ok : SafeTok "=" := safeTok_of_isSafeTok (by decide)
    have hf_ok := (patStrOk_to_safeTok (patStrOk_of_ident hf)).1
    have hnt_ok := (patStrOk_to_safeTok (patStrOk_of_ident hnt)).1
    have hfeq : SafeTok (f ++ "=") :=
      ⟨⟨ne_empty_left hf_ok.1.1, fun ch hc => by
        rw [String.toList_append, List.mem_append] at hc
        exact hc.elim (hf_ok.1.2 ch) (heq_ok.1.2 ch)⟩,
        fun hm => by rw [String.toList_append, List.mem_append] at hm
                     exact hm.elim hf_ok.2.1 heq_ok.2.1,
        fun hm => by rw [String.toList_append, List.mem_append] at hm
                     exact hm.elim hf_ok.2.2 heq_ok.2.2⟩
    have h1 : SafeTok (f ++ "=" ++ nt) :=
      ⟨⟨ne_empty_left hfeq.1.1, fun ch hc => by
        rw [String.toList_append, List.mem_append] at hc
        exact hc.elim (hfeq.1.2 ch) (hnt_ok.1.2 ch)⟩,
        fun hm => by rw [String.toList_append, List.mem_append] at hm
                     exact hm.elim hfeq.2.1 hnt_ok.2.1,
        fun hm => by rw [String.toList_append, List.mem_append] at hm
                     exact hm.elim hfeq.2.2 hnt_ok.2.2⟩
    refine ⟨⟨⟨ne_empty_left h1.1.1, fun ch hc => by
      rw [String.toList_append, List.mem_append] at hc
      exact hc.elim (h1.1.2 ch) (hsuf.1.2 ch)⟩,
      fun hm => by rw [String.toList_append, List.mem_append] at hm
                   exact hm.elim h1.2.1 hsuf.2.1,
      fun hm => by rw [String.toList_append, List.mem_append] at hm
                   exact hm.elim h1.2.2 hsuf.2.2⟩, ?_, ?_⟩
    · simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨⟨⟨hf.2.2.2.2.2.2.2.2.1, by decide⟩, hnt.2.2.2.2.2.2.2.2.1⟩, hnb_bar⟩
    · simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨⟨⟨hf.2.2.2.2.2.2.2.2.2, by decide⟩, hnt.2.2.2.2.2.2.2.2.2⟩, hnb_gt⟩
  | .ret v, ha =>
    obtain ⟨hv, hbar, hgt, _⟩ := ha
    have hpre : SafeTok "return=" := safeTok_of_isSafeTok (by decide)
    refine ⟨⟨⟨ne_empty_left hpre.1.1, fun c hc => by
      rw [prettyAction, String.toList_append, List.mem_append] at hc
      exact hc.elim (hpre.1.2 c) (hv.1.1.2 c)⟩,
      fun hm => by rw [prettyAction, String.toList_append, List.mem_append] at hm
                   exact hm.elim hpre.2.1 hv.1.2.1,
      fun hm => by rw [prettyAction, String.toList_append, List.mem_append] at hm
                   exact hm.elim hpre.2.2 hv.1.2.2⟩, ?_, ?_⟩
    · rw [prettyAction, String.toList_append, List.mem_append]; simp [hbar]
    · rw [prettyAction, String.toList_append, List.mem_append]; simp [hgt]

public theorem parseAction_pretty (a : Action) (ha : ActionWf a) :
    parseAction (prettyAction a) = .ok a := by
  match a, ha with
  | .noReturn, _ => rfl
  | .nothing, _ => rfl
  | .error, _ => rfl
  | .reset, _ => rfl
  | .ret v, ha =>
    obtain ⟨hv, _, _, _⟩ := ha
    unfold prettyAction parseAction; dsimp only
    have hne_s : ("return=" ++ v).isEmpty = false := isEmpty_append_false (by decide)
    have hkw := not_kw4_of_char (show '=' ∈ ("return=" ++ v).toList by
      rw [String.toList_append]; simp) (by decide) (by decide) (by decide) (by decide)
    have hsp : splitFirstStr "=" ("return=" ++ v) = some ("return", v) := by
      have h1 : "return=" ++ v = "return" ++ String.ofList ['='] ++ v := by
        rw [show String.ofList ['='] = "=" by decide]; rfl
      rw [h1, show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_single_hit '=' "return" v (by decide)
    rw [hne_s, hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hsp]
    simp [String.isEmpty_eq_false_iff.mpr hv.1.1.1]
  | .bindNt f nt c, ha =>
    obtain ⟨hf, hfnr, hnt⟩ := ha
    cases c with
    | true =>
      have heq_mem : '=' ∈ (f ++ "=" ++ nt ++ "():").toList := by
        rw [String.toList_append, String.toList_append, String.toList_append]; simp
      have hkw := not_kw4_of_char heq_mem (by decide) (by decide) (by decide) (by decide)
      have hne_s : (f ++ "=" ++ nt ++ "():").isEmpty = false :=
        isEmpty_append_false (ne_empty_left (ne_empty_left hf.1.1.1.1))
      have hsp : splitFirstStr "=" (f ++ "=" ++ nt ++ "():") = some (f, nt ++ "():") := by
        have h1 : f ++ "=" ++ nt ++ "():" = f ++ String.ofList ['='] ++ (nt ++ "():") := by
          rw [show String.ofList ['='] = "=" by decide]; simp [String.append_assoc]
        rw [h1, show ("=" : String) = String.ofList ['='] by decide]
        exact splitFirstStr_single_hit '=' f _ hf.2.1
      unfold prettyAction parseAction; dsimp only
      rw [hne_s, hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hsp]
      simp only [Bool.false_eq_true, ↓reduceIte,
        String.isEmpty_eq_false_iff.mpr hf.1.1.1.1,
        isEmpty_append_false hnt.1.1.1.1, Bool.or_self, beq_false_of_ne hfnr,
        stripSuffixStr_eq, String.isEmpty_eq_false_iff.mpr hnt.1.1.1.1]
    | false =>
      have heq_mem : '=' ∈ (f ++ "=" ++ nt ++ "()").toList := by
        rw [String.toList_append, String.toList_append, String.toList_append]; simp
      have hkw := not_kw4_of_char heq_mem (by decide) (by decide) (by decide) (by decide)
      have hne_s : (f ++ "=" ++ nt ++ "()").isEmpty = false :=
        isEmpty_append_false (ne_empty_left (ne_empty_left hf.1.1.1.1))
      have hsp : splitFirstStr "=" (f ++ "=" ++ nt ++ "()") = some (f, nt ++ "()") := by
        have h1 : f ++ "=" ++ nt ++ "()" = f ++ String.ofList ['='] ++ (nt ++ "()") := by
          rw [show String.ofList ['='] = "=" by decide]; simp [String.append_assoc]
        rw [h1, show ("=" : String) = String.ofList ['='] by decide]
        exact splitFirstStr_single_hit '=' f _ hf.2.1
      unfold prettyAction parseAction; dsimp only
      rw [hne_s, hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hsp]
      simp only [Bool.false_eq_true, ↓reduceIte,
        String.isEmpty_eq_false_iff.mpr hf.1.1.1.1,
        isEmpty_append_false hnt.1.1.1.1, Bool.or_self, beq_false_of_ne hfnr,
        bindNt_parens_not_colon_parens nt, stripSuffixStr_eq,
        String.isEmpty_eq_false_iff.mpr hnt.1.1.1.1]
  | .bind f gv, ha =>
    obtain ⟨hf, hfnr, hgv, harg_some⟩ := ha
    have hgv_ok := patStrOk_guardVal gv hgv
    have heq_mem : '=' ∈ (f ++ "=" ++ prettyGuardVal gv).toList := by
      rw [String.toList_append, String.toList_append]; simp
    have hkw := not_kw4_of_char heq_mem (by decide) (by decide) (by decide) (by decide)
    have hne_s : (f ++ "=" ++ prettyGuardVal gv).isEmpty = false :=
      isEmpty_append_false (ne_empty_left hf.1.1.1.1)
    have hsp : splitFirstStr "=" (f ++ "=" ++ prettyGuardVal gv) = some (f, prettyGuardVal gv) := by
      have h1 : f ++ "=" ++ prettyGuardVal gv = f ++ String.ofList ['='] ++ prettyGuardVal gv := by
        rw [show String.ofList ['='] = "=" by decide]
      rw [h1, show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_single_hit '=' f _ hf.2.1
    have hno_pc : stripSuffixStr "():" (prettyGuardVal gv) = none := by
      apply stripSuffixStr_none_of_last_ne (by decide)
      intro heq
      have hlast_c : ':' ∈ (prettyGuardVal gv).toList := by
        have hg : (prettyGuardVal gv).toList.getLast? = some ':' := by rw [heq]; decide
        exact List.mem_of_getLast? hg
      exact (hgv_ok.2 ':' hlast_c).2.2.2.2.1 rfl
    have hno_p : stripSuffixStr "()" (prettyGuardVal gv) = none := by
      have hsub : ∀ (g : GuardVal), GuardValWf g →
          (∀ nm arg, g = .ntCall nm arg → arg ≠ none) →
          stripSuffixStr "()" (prettyGuardVal g) = none := by
        intro g hg harg_s
        suffices hrp : ∀ (x : String), ')' ∉ x.toList → stripSuffixStr "()" x = none by
          match g, hg with
          | .ntCall nm arg, hg =>
            cases harg : arg with
            | none => exact False.elim (harg_s nm none (by rw [harg]) rfl)
            | some a =>
              have ha_wf : PatIdentWf a := hg.2 a harg
              unfold prettyGuardVal prettyNtCall
              exact endsWithStr_parens_none_of_arg nm a ha_wf.1.1.1.1 ha_wf.2.2.2.2.2.1
          | .any, _ | .invalid, _ => exact hrp _ (by decide)
          | .ident _, hg => exact hrp _ hg.1.2.2.2.2.2.2.1
          | .num v none, _ =>
            refine hrp _ (fun hm => ?_)
            obtain ⟨d, hd⟩ := prettyNat_chars v ')' hm
            match d with | 0|1|2|3|4|5|6|7|8|9 => cases hd | _ + 10 => cases hd
          | .num v (some w), _ =>
            refine hrp _ (fun hm => ?_)
            unfold prettyGuardVal at hm
            simp only [String.toList_append, String.toList_ofList, List.mem_append] at hm
            rcases hm with h | h
            · revert h; decide
            · rcases padBinChars_mem w v ')' h with e | e <;> cases e
        intro x hx
        apply stripSuffixStr_none_of_last_ne (by decide)
        intro heq
        have hl : ')' ∈ x.toList := by
          have hgq : x.toList.getLast? = some ')' := by rw [heq]; decide
          exact List.mem_of_getLast? hgq
        exact hx hl
      exact hsub gv hgv harg_some
    unfold prettyAction parseAction; dsimp only
    rw [hne_s, hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hsp]
    simp only [Bool.false_eq_true, ↓reduceIte,
      String.isEmpty_eq_false_iff.mpr hf.1.1.1.1,
      String.isEmpty_eq_false_iff.mpr hgv_ok.1, Bool.or_self,
      beq_false_of_ne hfnr, hno_pc, hno_p, parseGuardVal_pretty gv hgv,
      bind, Except.bind]
  | .call nm arg, ha =>
    obtain ⟨hnm, harg⟩ := ha
    have hs := patStrOk_ntCall nm arg hnm harg
    have hp_mem : '(' ∈ (prettyNtCall nm arg).toList := by
      unfold prettyNtCall; rw [String.toList_append]; simp
    have hkw := not_kw4_of_char hp_mem (by decide) (by decide) (by decide) (by decide)
    have hno_eq : splitFirstStr "=" (prettyNtCall nm arg) = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ (fun hm => (hs.2 '=' hm).2.2.2.2.2.1 rfl)
    unfold prettyAction parseAction; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hs.1, hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2,
      hno_eq, parseNtCall_pretty nm arg hnm harg]
    simp
  | .emit tok, ht =>
    have htok := patStrOk_patTok tok (emit_tok_guards ht).2.2.2.2.2.2
    obtain ⟨hk1, hk2, hk3, hk4, hno_eq, hno_nt, hpt⟩ := emit_tok_guards ht
    unfold prettyAction parseAction; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr htok.1.1.1, hk1, hk2, hk3, hk4, hno_eq, hno_nt,
      parsePatTok_pretty tok hpt]
    simp [bind, Except.bind]

private theorem not_endsWith_coloncolon_of_no_colon {s : String} (h : ':' ∉ s.toList) :
    endsWithStr s "::" = false := by
  unfold endsWithStr; apply beq_false_of_ne; intro htake
  cases hrev : s.toList.reverse with
  | nil => rw [hrev] at htake; simp at htake
  | cons d ds =>
    rw [hrev] at htake
    simp only [show ("::" : String).toList.reverse = [':', ':'] by decide] at htake
    injection htake with hd
    exact h (List.mem_reverse.mp (by rw [hrev, ← hd]; simp))

public theorem action_not_endsWith_coloncolon {a : Action} (ha : ActionWf a) :
    endsWithStr (prettyAction a) "::" = false := by
  match a, ha with
  | .bindNt f nt c, _ =>
    unfold endsWithStr; apply beq_false_of_ne; intro htake
    cases c with
    | true =>
      have hrev : (prettyAction (.bindNt f nt true)).toList.reverse =
          ':' :: ')' :: '(' :: (nt.toList.reverse ++ '=' :: f.toList.reverse) := by
        simp only [prettyAction, String.toList_append, List.reverse_append,
          show ("():" : String).toList = ['(', ')', ':'] by decide,
          show ("=" : String).toList = ['='] by decide,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]; rfl
      rw [hrev] at htake
      simp only [show ("::" : String).toList.reverse = [':', ':'] by decide] at htake
      injection htake with _ h2; injection h2 with hne; cases hne
    | false =>
      have hrev : (prettyAction (.bindNt f nt false)).toList.reverse =
          ')' :: '(' :: (nt.toList.reverse ++ '=' :: f.toList.reverse) := by
        simp only [prettyAction, String.toList_append, List.reverse_append,
          show ("()" : String).toList = ['(', ')'] by decide,
          show ("=" : String).toList = ['='] by decide,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]; rfl
      rw [hrev] at htake
      simp only [show ("::" : String).toList.reverse = [':', ':'] by decide] at htake
      injection htake with h1; cases h1
  | .noReturn, _ | .nothing, _ | .error, _ | .reset, _ => decide
  | .call nm arg, _ =>
    unfold endsWithStr; apply beq_false_of_ne; intro htake
    have hrev : (prettyNtCall nm arg).toList.reverse =
        ')' :: ((arg.getD "").toList.reverse ++ '(' :: nm.toList.reverse) := by
      simp only [prettyNtCall, String.toList_append, List.reverse_append,
        show (")" : String).toList = [')'] by decide,
        show ("(" : String).toList = ['('] by decide,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]; rfl
    rw [prettyAction, hrev] at htake
    simp only [show ("::" : String).toList.reverse = [':', ':'] by decide] at htake
    injection htake with h1; cases h1
  | .emit tok, ht =>
    have hpt := (emit_tok_guards ht).2.2.2.2.2.2
    apply not_endsWith_coloncolon_of_no_colon
    match tok, hpt with
    | .bits bs, h => exact fun hm => ((patStrOk_bitVals h.1 h.2).2 ':' hm).2.2.2.2.1 rfl
    | .capture f bs, h =>
      intro hm
      have h1 := patStrOk_of_ident h.1
      have h2 := patStrOk_bitVals h.2.1 h.2.2
      simp only [prettyAction, prettyPatTok, String.toList_append, List.mem_append] at hm
      rcases hm with (((hm | hm) | hm) | hm)
      · exact (h1.2 ':' hm).2.2.2.2.1 rfl
      · revert hm; decide
      · exact (h2.2 ':' hm).2.2.2.2.1 rfl
      · revert hm; decide
    | .range f lo hi, h =>
      intro hm
      have h1 := patStrOk_of_ident h
      have h2 := patStrOk_nat lo
      have h3 := patStrOk_nat hi
      simp only [prettyAction, prettyPatTok, String.toList_append, List.mem_append] at hm
      rcases hm with (((((hm | hm) | hm) | hm) | hm) | hm)
      · exact (h1.2 ':' hm).2.2.2.2.1 rfl
      · revert hm; decide
      · exact (h2.2 ':' hm).2.2.2.2.1 rfl
      · revert hm; decide
      · exact (h3.2 ':' hm).2.2.2.2.1 rfl
      · revert hm; decide
    | .macro nm, h => exact fun hm => ((patStrOk_of_ident h.1).2 ':' hm).2.2.2.2.1 rfl
  | .bind f gv, ha =>
    have hgv := patStrOk_guardVal gv ha.2.2.1
    apply not_endsWith_coloncolon_of_no_colon
    intro hm; simp only [prettyAction, String.toList_append, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact ((patStrOk_of_ident ha.1).2 ':' hm).2.2.2.2.1 rfl
    · revert hm; decide
    · exact (hgv.2 ':' hm).2.2.2.2.1 rfl
  | .ret v, ha =>
    apply not_endsWith_coloncolon_of_no_colon
    intro hm; simp only [prettyAction, String.toList_append, List.mem_append] at hm
    rcases hm with hm | hm
    · revert hm; decide
    · exact ha.1.2.2 hm

end LeanQbe.T.Examples.Xed.Spec.ActionParser
