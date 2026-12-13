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

private theorem ne_empty_left {a b : String} (ha : a ≠ "") : a ++ b ≠ "" :=
  append_ne_empty_left ha

private theorem ne_empty_right {a b : String} (hb : b ≠ "") : a ++ b ≠ "" :=
  append_ne_empty_right hb

private theorem endsWithStr_parens_none_of_arg (nm a : String)
    (ha_ne : a ≠ "") (ha_lp : '(' ∉ a.toList) :
    stripSuffixStr "()" (nm ++ "(" ++ a ++ ")") = none := by
  have hlen : ("()" : String).toList.length ≤ (a ++ ")").toList.length := by
    rw [String.toList_append, List.length_append, show (")" : String).toList.length = 1 by decide,
      show ("()" : String).toList.length = 2 by decide]
    cases hal : a.toList with
    | nil => exact False.elim (ha_ne (by rw [← String.ofList_toList (s := a), hal]))
    | cons _ _ => simp
  unfold stripSuffixStr
  rw [show nm ++ "(" ++ a ++ ")" = (nm ++ "(") ++ (a ++ ")") by simp [String.append_assoc],
    endsWithStr_append_right hlen,
    endsWithStr_false_of_char_not_mem (c := '(') (by decide)
      (by simp [String.toList_append, ha_lp])]
  rfl

private theorem bindNt_parens_not_colon_parens (nt : String) :
    stripSuffixStr "():" (nt ++ "()") = none := by
  unfold stripSuffixStr
  rw [show endsWithStr (nt ++ "()") "():" = false by
    unfold endsWithStr
    simp [String.toList_append, List.reverse_append,
      show ("()" : String).toList = ['(', ')'] by decide,
      show ("():" : String).toList = ['(', ')', ':'] by decide]]
  rfl

private theorem not_kw4_of_char {s : String} {c : Char} (hc : c ∈ s.toList)
    (h1 : c ∉ ("no_return" : String).toList := by decide)
    (h2 : c ∉ ("nothing" : String).toList := by decide)
    (h3 : c ∉ ("error" : String).toList := by decide)
    (h4 : c ∉ ("XED_RESET" : String).toList := by decide) :
    (s == "no_return") = false ∧ (s == "nothing") = false ∧
    (s == "error") = false ∧ (s == "XED_RESET") = false :=
  ⟨beq_false_of_ne (fun h => h1 (h ▸ hc)), beq_false_of_ne (fun h => h2 (h ▸ hc)),
    beq_false_of_ne (fun h => h3 (h ▸ hc)), beq_false_of_ne (fun h => h4 (h ▸ hc))⟩

private theorem patStrOk_no_colon {s : String} (hs : PatStrOk s) : ':' ∉ s.toList :=
  fun hm => (hs.2 ':' hm).2.2.2.2.1 rfl

private theorem emit_no_eq_col_rp {tok : PatTok} (ht : EmitTokWf tok) :
    '=' ∉ (prettyPatTok tok).toList ∧ ':' ∉ (prettyPatTok tok).toList ∧
    ')' ∉ (prettyPatTok tok).toList ∧ PatTokWf tok := by
  match tok, ht with
  | .bits _, ⟨hne, hbw⟩ =>
    have hs := prettyBitVals_safe hbw
    exact ⟨hs.2.1, hs.1.2.2, hs.2.2.2.2.2.2.1, hne, hbw⟩
  | .capture _ _, ⟨hf, hne, hbw⟩ =>
    have hs := prettyBitVals_safe hbw
    dsimp only [prettyPatTok]
    exact ⟨by simp [String.toList_append, hf.2.1, hs.2.1],
      by simp [String.toList_append, hf.1.2.2, hs.1.2.2],
      by simp [String.toList_append, hf.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1],
      hf, hne, hbw⟩
  | .range _ _ _, hf =>
    dsimp only [prettyPatTok]
    exact ⟨by simp [String.toList_append, hf.2.1, prettyNat_not_mem],
      by simp [String.toList_append, hf.1.2.2, prettyNat_not_mem],
      by simp [String.toList_append, hf.2.2.2.2.2.2.1, prettyNat_not_mem], hf⟩
  | .macro _, ht =>
    exact ⟨ht.1.1.2.1, ht.1.1.1.2.2, ht.1.1.2.2.2.2.2.2.1, ht.1⟩

private theorem emit_tok_guards {tok : PatTok} (ht : EmitTokWf tok) :
    (prettyPatTok tok == "no_return") = false ∧ (prettyPatTok tok == "nothing") = false ∧
    (prettyPatTok tok == "error") = false ∧ (prettyPatTok tok == "XED_RESET") = false ∧
    splitFirstStr "=" (prettyPatTok tok) = none ∧ parseNtCall? (prettyPatTok tok) = none ∧
    PatTokWf tok := by
  obtain ⟨hne_eq, _, hne_rp, hpt⟩ := emit_no_eq_col_rp ht
  have hno_eq := splitFirstStr_none_of_char_not_mem (sep := "=") (c := '=') (by decide) hne_eq
  have hno_nt := parseNtCall_none_of_no_rparen hne_rp
  match tok, ht with
  | .bits bs, _ =>
    have hkw := not_kw4_of_char (s := prettyPatTok (.bits bs)) (c := '0')
      (by dsimp only [prettyPatTok, prettyBitVals]; simp [String.toList_append])
    exact ⟨hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hno_eq, hno_nt, hpt⟩
  | .capture f bs, _ =>
    have hkw := not_kw4_of_char (s := prettyPatTok (.capture f bs)) (c := '[')
      (by dsimp only [prettyPatTok]; simp [String.toList_append])
    exact ⟨hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hno_eq, hno_nt, hpt⟩
  | .range f lo hi, _ =>
    have hkw := not_kw4_of_char (s := prettyPatTok (.range f lo hi)) (c := '[')
      (by dsimp only [prettyPatTok]; simp [String.toList_append])
    exact ⟨hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hno_eq, hno_nt, hpt⟩
  | .macro _, ⟨hpt', hk1, hk2, hk3, _⟩ =>
    exact ⟨beq_false_of_ne hk1, beq_false_of_ne hk2, beq_false_of_ne hk3,
      beq_false_of_ne hpt'.2.2.1, hno_eq, hno_nt, hpt'⟩

private theorem safeActTok_append {a b : String}
    (ha : SafeTok a ∧ '|' ∉ a.toList ∧ '>' ∉ a.toList)
    (hb : SafeTok b ∧ '|' ∉ b.toList ∧ '>' ∉ b.toList) :
    SafeTok (a ++ b) ∧ '|' ∉ (a ++ b).toList ∧ '>' ∉ (a ++ b).toList :=
  ⟨Lex.safeTok_append ha.1 hb.1,
    by simp [String.toList_append, ha.2.1, hb.2.1],
    by simp [String.toList_append, ha.2.2, hb.2.2]⟩

public theorem patStrOk_action (a : Action) (ha : ActionWf a) :
    SafeTok (prettyAction a) ∧ '|' ∉ (prettyAction a).toList ∧ '>' ∉ (prettyAction a).toList := by
  have heq_ok : SafeTok "=" ∧ '|' ∉ ("=" : String).toList ∧ '>' ∉ ("=" : String).toList :=
    ⟨safeTok_of_isSafeTok (by decide), by decide, by decide⟩
  match a, ha with
  | .noReturn, _ | .nothing, _ | .error, _ | .reset, _ =>
    exact ⟨safeTok_of_isSafeTok (by decide), by decide, by decide⟩
  | .emit tok, ht => exact patStrOk_patTok tok (emit_no_eq_col_rp ht).2.2.2
  | .call nm arg, ha => exact patStrOk_to_safeTok (patStrOk_ntCall nm arg ha.1 ha.2)
  | .bind _ gv, ⟨hf, _, hgv, _⟩ =>
    exact safeActTok_append (safeActTok_append (patStrOk_to_safeTok (patStrOk_of_ident hf)) heq_ok)
      (patStrOk_to_safeTok (patStrOk_guardVal gv hgv))
  | .bindNt f nt c, ⟨hf, _, hnt⟩ =>
    have hsuf : SafeTok (if c then "():" else "()") ∧
        '|' ∉ (if c then "():" else "()").toList ∧ '>' ∉ (if c then "():" else "()").toList := by
      cases c <;> exact ⟨safeTok_of_isSafeTok (by decide), by decide, by decide⟩
    rw [show prettyAction (.bindNt f nt c) = f ++ "=" ++ nt ++ (if c then "():" else "()") by
      cases c <;> rfl]
    exact safeActTok_append (safeActTok_append (safeActTok_append
      (patStrOk_to_safeTok (patStrOk_of_ident hf)) heq_ok)
      (patStrOk_to_safeTok (patStrOk_of_ident hnt))) hsuf
  | .ret _, ⟨hv, hbar, hgt, _⟩ =>
    exact safeActTok_append ⟨safeTok_of_isSafeTok (by decide), by decide, by decide⟩
      ⟨hv.1, hbar, hgt⟩

public theorem parseAction_pretty (a : Action) (ha : ActionWf a) :
    parseAction (prettyAction a) = .ok a := by
  match a, ha with
  | .noReturn, _ | .nothing, _ | .error, _ | .reset, _ => rfl
  | .ret v, ⟨hv, _, _, _⟩ =>
    have hkw := not_kw4_of_char (s := "return=" ++ v) (c := '=')
      (by simp [String.toList_append])
    have hsp : splitFirstStr "=" ("return=" ++ v) = some ("return", v) :=
      splitFirstStr_of_head_not_mem (sep := "=") (a := "return") (b := v) (c := '=')
        (by decide) (by decide)
    unfold prettyAction parseAction; dsimp only
    rw [isEmpty_append_false (by decide), hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2, hsp]
    simp [String.isEmpty_eq_false_iff.mpr hv.1.1.1]
  | .bindNt f nt c, ⟨hf, hfnr, hnt⟩ =>
    let suf := if c then "():" else "()"
    have hstr : prettyAction (.bindNt f nt c) = f ++ "=" ++ (nt ++ suf) := by
      cases c <;> (dsimp only [prettyAction, suf]; simp [String.append_assoc])
    have hkw := not_kw4_of_char (s := f ++ "=" ++ (nt ++ suf)) (c := '=')
      (by simp [String.toList_append])
    rw [hstr]; unfold parseAction
    rw [isEmpty_append_false (append_ne_empty_left hf.1.1.1.1), hkw.1, hkw.2.1, hkw.2.2.1,
      hkw.2.2.2, splitFirstStr_of_head_not_mem (c := '=') (by decide) hf.2.1]
    cases c <;> simp [suf, String.isEmpty_eq_false_iff.mpr hf.1.1.1.1,
      isEmpty_append_false hnt.1.1.1.1, beq_false_of_ne hfnr,
      bindNt_parens_not_colon_parens, stripSuffixStr_eq,
      String.isEmpty_eq_false_iff.mpr hnt.1.1.1.1]
  | .bind f gv, ⟨hf, hfnr, hgv, harg_some⟩ =>
    have hgv_ok := patStrOk_guardVal gv hgv
    have hkw := not_kw4_of_char (s := f ++ "=" ++ prettyGuardVal gv) (c := '=')
      (by simp [String.toList_append])
    have hno_pc : stripSuffixStr "():" (prettyGuardVal gv) = none :=
      stripSuffixStr_none_of_char_not_mem (c := ':') (by decide) (patStrOk_no_colon hgv_ok)
    have hno_p : stripSuffixStr "()" (prettyGuardVal gv) = none := by
      match gv, hgv with
      | .ntCall nm arg, hg =>
        cases harg : arg with
        | none => exact False.elim (harg_some nm none (by rw [harg]) rfl)
        | some x =>
          have hx := hg.2 x harg
          exact endsWithStr_parens_none_of_arg nm x hx.1.1.1.1 hx.2.2.2.2.2.1
      | .any, _ | .invalid, _ =>
        exact stripSuffixStr_none_of_char_not_mem (c := ')') (by decide) (by decide)
      | .ident _, hg =>
        exact stripSuffixStr_none_of_char_not_mem (c := ')') (by decide) hg.1.2.2.2.2.2.2.1
      | .num v none, _ =>
        exact stripSuffixStr_none_of_char_not_mem (c := ')') (by decide) (prettyNat_not_mem v ')')
      | .num v (some w), _ =>
        refine stripSuffixStr_none_of_char_not_mem (c := ')') (by decide) ?_
        dsimp only [prettyGuardVal]
        simp only [String.toList_append, String.toList_ofList, List.mem_append, not_or]
        exact ⟨by decide, fun hm => by rcases padBinChars_mem w v ')' hm with e | e <;> cases e⟩
    unfold prettyAction parseAction; dsimp only
    rw [isEmpty_append_false (append_ne_empty_left hf.1.1.1.1), hkw.1, hkw.2.1, hkw.2.2.1,
      hkw.2.2.2, splitFirstStr_of_head_not_mem (c := '=') (by decide) hf.2.1]
    simp [String.isEmpty_eq_false_iff.mpr hf.1.1.1.1, String.isEmpty_eq_false_iff.mpr hgv_ok.1,
      beq_false_of_ne hfnr, hno_pc, hno_p, parseGuardVal_pretty gv hgv, bind, Except.bind]
  | .call nm arg, ⟨hnm, harg⟩ =>
    have hs := patStrOk_ntCall nm arg hnm harg
    have hkw := not_kw4_of_char (s := prettyNtCall nm arg) (c := '(')
      (by unfold prettyNtCall; simp [String.toList_append])
    unfold prettyAction parseAction; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hs.1, hkw.1, hkw.2.1, hkw.2.2.1, hkw.2.2.2,
      splitFirstStr_none_of_char_not_mem (c := '=') (by decide)
        (fun hm => (hs.2 '=' hm).2.2.2.2.2.1 rfl),
      parseNtCall_pretty nm arg hnm harg]
    simp
  | .emit tok, ht =>
    obtain ⟨hk1, hk2, hk3, hk4, hno_eq, hno_nt, hpt⟩ := emit_tok_guards ht
    unfold prettyAction parseAction; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr (patStrOk_patTok tok hpt).1.1.1,
      hk1, hk2, hk3, hk4, hno_eq, hno_nt, parsePatTok_pretty tok hpt]
    simp [bind, Except.bind]

public theorem action_not_endsWith_coloncolon {a : Action} (ha : ActionWf a) :
    endsWithStr (prettyAction a) "::" = false := by
  match a, ha with
  | .noReturn, _ | .nothing, _ | .error, _ | .reset, _ => decide
  | .bindNt f nt c, _ =>
    cases c <;>
    · dsimp only [prettyAction]
      rw [endsWithStr_append_right (by decide)]
      decide
  | .call nm arg, ⟨hnm, harg⟩ =>
    exact endsWithStr_false_of_char_not_mem (c := ':') (by decide)
      (patStrOk_no_colon (patStrOk_ntCall nm arg hnm harg))
  | .emit _, ht =>
    exact endsWithStr_false_of_char_not_mem (c := ':') (by decide) (emit_no_eq_col_rp ht).2.1
  | .bind f gv, ⟨hf, _, hgv, _⟩ =>
    refine endsWithStr_false_of_char_not_mem (c := ':') (by decide) ?_
    dsimp only [prettyAction]
    simp [String.toList_append, patStrOk_no_colon (patStrOk_of_ident hf),
      patStrOk_no_colon (patStrOk_guardVal gv hgv)]
  | .ret _, ha =>
    refine endsWithStr_false_of_char_not_mem (c := ':') (by decide) ?_
    dsimp only [prettyAction]
    simp [String.toList_append, ha.1.2.2]

end LeanQbe.T.Examples.Xed.Spec.ActionParser
