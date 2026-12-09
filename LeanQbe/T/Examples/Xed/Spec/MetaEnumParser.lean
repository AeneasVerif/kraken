/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex
public import LeanQbe.T.Examples.Xed.Spec.MetaParser1

/-!
# Intel XED `metaenum` Parser (`MetaEnumParser.lean`)

Total parser, pretty-printer, and structural lossless round-trip theorem
(`parseMetaEnum (prettyMetaEnum m) = .ok m`, `<= std3`) for all 10 `metaenum`
files (`datafiles/*enum.txt`, `all-element-type-base.txt`, `all-errors.txt`),
preserving `///<` and `///<<` Doxygen comments.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.MetaEnumParser

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1

@[expose] public def parseMetaDir? (toks : List String) : Option MetaDir :=
  match toks with
  | [k] => if k == "cplusplus" then some .cplusplus else none
  | [k, v] =>
    (([ ("namespace", .namespace_), ("hfn", .hfn), ("cfn", .cfn), ("prefix", .prefix_),
        ("typename", .typename_), ("density", .density), ("stream_ifdef", .streamIfdef),
        ("proto_prefix", .protoPrefix), ("extra_header", .extraHeader) ] :
        List (String × (String → MetaDir))).lookup k).map (· v)
  | _ => none

@[expose] public def prettyMetaDir : MetaDir → String
  | .cplusplus => "cplusplus"
  | .namespace_ v => "namespace " ++ v
  | .hfn v => "hfn " ++ v
  | .cfn v => "cfn " ++ v
  | .prefix_ v => "prefix " ++ v
  | .typename_ v => "typename " ++ v
  | .density v => "density " ++ v
  | .streamIfdef v => "stream_ifdef " ++ v
  | .protoPrefix v => "proto_prefix " ++ v
  | .extraHeader v => "extra_header " ++ v

@[expose] public def isMetaDirKey (s : String) : Bool :=
  s == "cplusplus" || (parseMetaDir? [s, ""]).isSome

@[expose] public def parseMetaEnumLine (l : String) :
    Except String (Sum MetaDir EnumVal) := do
  let parseDoc (dbl : Bool) (tag lhs rhs : String) : Except String (Sum MetaDir EnumVal) :=
    match tokSplit lhs with
    | [nm] => .ok (.inr { name := nm, value := none, doc := some (trimAscii rhs), doubleLt := dbl })
    | [nm, v] => .ok (.inr { name := nm, value := some v, doc := some (trimAscii rhs),
                             doubleLt := dbl })
    | _ => .error s!"invalid enum value with {tag}: {l}"
  match splitFirstStr "///<<" l with
  | some (lhs, rhs) => parseDoc true "///<<" lhs rhs
  | none =>
    match splitFirstStr "///<" l with
    | some (lhs, rhs) => parseDoc false "///<" lhs rhs
    | none =>
      let toks := tokSplit l
      match parseMetaDir? toks with
      | some d => .ok (.inl d)
      | none =>
        match toks with
        | [nm] =>
          if isMetaDirKey nm then .error s!"malformed directive: {l}"
          else .ok (.inr { name := nm, value := none, doc := none, doubleLt := false })
        | [nm, v] =>
          if isMetaDirKey nm then .error s!"malformed directive: {l}"
          else .ok (.inr { name := nm, value := some v, doc := none, doubleLt := false })
        | _ => .error s!"invalid metaenum line: {l}"

@[expose] public def prettyEnumVal (e : EnumVal) : String :=
  let base := match e.value with | none => e.name | some v => e.name ++ " " ++ v
  match e.doc with
  | none => base
  | some d => if e.doubleLt then base ++ " ///<< " ++ d else base ++ " ///< " ++ d

@[expose] public def parseMetaEnumLines :
    List String → Except String MetaEnum
  | [] => .ok { dirs := [], entries := [] }
  | l :: ls => do
    let item ← parseMetaEnumLine l
    let rest ← parseMetaEnumLines ls
    match item with
    | .inl d => .ok { dirs := d :: rest.dirs, entries := rest.entries }
    | .inr e => .ok { dirs := rest.dirs, entries := e :: rest.entries }

@[expose] public def parseMetaEnum (s : String) : Except String MetaEnum :=
  parseMetaEnumLines (preprocessString true s)

@[expose] public def parseMetaEnumBytes (raw : ByteArray) : Except String MetaEnum := do
  let ls ← preprocessBytes true raw
  parseMetaEnumLines ls

@[expose] public def prettyMetaEnum (m : MetaEnum) : String :=
  joinWith "\n" (m.dirs.map prettyMetaDir ++ m.entries.map prettyEnumVal)

@[expose] public def MetaDirWf : MetaDir → Prop
  | .cplusplus => True
  | .namespace_ v | .hfn v | .cfn v | .prefix_ v | .typename_ v
  | .density v | .streamIfdef v | .protoPrefix v | .extraHeader v =>
    SafeTok v ∧ splitFirstStr "///<" v = none ∧ splitFirstStr "///<<" v = none

@[expose] public def EnumValWf (e : EnumVal) : Prop :=
  SafeTok e.name ∧ isMetaDirKey e.name = false ∧
  splitFirstStr "///<" e.name = none ∧ splitFirstStr "///<<" e.name = none ∧
  (∀ v, e.value = some v →
    SafeTok v ∧ splitFirstStr "///<" v = none ∧ splitFirstStr "///<<" v = none) ∧
  (∀ d, e.doc = some d →
    d ≠ "" ∧ '#' ∉ d.toList ∧ '\n' ∉ d.toList ∧ '\r' ∉ d.toList ∧
    trimAscii d = d ∧ ¬ endsWithBackslash d ∧
    splitFirstStr "///<" d = none ∧ splitFirstStr "///<<" d = none) ∧
  (e.doc = none → e.doubleLt = false)

@[expose] public def MetaEnumWf (m : MetaEnum) : Prop :=
  (∀ d ∈ m.dirs, MetaDirWf d) ∧ (∀ e ∈ m.entries, EnumValWf e)

-- ============================================================================
-- Structural `splitFirstChars` / `splitFirstStr` Lemmas (`<= std3`)
-- ============================================================================

private theorem mem_space_take_append :
    ∀ (xs ys : List Char) (n : Nat), xs.length < n → ' ' ∈ (xs ++ ' ' :: ys).take n
  | _, _, 0, h => nomatch h
  | [], _, _ + 1, _ => List.mem_cons_self
  | x :: xs, ys, n + 1, h =>
    List.mem_cons_of_mem x (mem_space_take_append xs ys n (Nat.lt_of_succ_lt_succ h))

private theorem take_space_beq {sep : List Char} (hsp : ' ' ∉ sep) (xs ys : List Char) :
    ((xs ++ ' ' :: ys).take sep.length == sep) = (xs.take sep.length == sep) := by
  by_cases hle : sep.length ≤ xs.length
  · rw [List.take_append_of_le_length hle]
  · have h1 : ((xs ++ ' ' :: ys).take sep.length == sep) = false :=
      beq_false_of_ne fun h => hsp (h ▸ mem_space_take_append xs ys sep.length (by omega))
    have h2 : (xs.take sep.length == sep) = false :=
      beq_false_of_ne fun h => by have := congrArg List.length h; simp at this; omega
    rw [h1, h2]

private theorem splitFirstChars_none_acc {sep : List Char} :
    ∀ {cs acc₁ : List Char} (acc₂ : List Char),
      splitFirstChars sep acc₁ cs = none → splitFirstChars sep acc₂ cs = none
  | [], _, _, _ => rfl
  | c :: cs, acc₁, acc₂, h => by
    unfold splitFirstChars at h ⊢
    cases htake : ((c :: cs).take sep.length == sep)
    · rw [htake] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact splitFirstChars_none_acc (c :: acc₂) h
    · rw [htake] at h; simp at h

private theorem splitFirstChars_space_append {sep : List Char} (hne : sep ≠ [])
    (hsp : ' ' ∉ sep) (ys : List Char) :
    ∀ (xs acc₀ acc : List Char), splitFirstChars sep acc₀ xs = none →
      splitFirstChars sep acc (xs ++ ' ' :: ys) =
        splitFirstChars sep (' ' :: xs.reverse ++ acc) ys
  | [], _, acc, _ => by
    cases sep with
    | nil => exact False.elim (hne rfl)
    | cons s ss =>
      have hs : ' ' ≠ s := fun h => hsp (h ▸ List.mem_cons_self)
      simp [splitFirstChars, hs]
  | c :: xs, acc₀, acc, h => by
    unfold splitFirstChars at h
    cases htake : ((c :: xs).take sep.length == sep)
    · rw [htake] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [List.cons_append, splitFirstChars,
        show ((c :: (xs ++ ' ' :: ys)).take sep.length == sep) = false from
          (take_space_beq hsp (c :: xs) ys).trans htake,
        Bool.false_eq_true, ↓reduceIte]
      simpa [List.reverse_cons, List.append_assoc] using
        splitFirstChars_space_append hne hsp ys xs (c :: acc₀) (c :: acc) h
    · rw [htake] at h; simp at h

private theorem splitFirstStr_space_join_none {sep a b : String}
    (hne : sep.isEmpty = false) (hsp : ' ' ∉ sep.toList)
    (ha : splitFirstStr sep a = none) (hb : splitFirstStr sep b = none) :
    splitFirstStr sep (a ++ " " ++ b) = none := by
  have hnel : sep.toList ≠ [] := fun hl => by
    rw [← String.ofList_toList (s := sep), hl] at hne; simp at hne
  unfold splitFirstStr at ha hb ⊢
  simp only [hne, Bool.false_eq_true, ↓reduceIte, String.toList_append] at ha hb ⊢
  have hspL : (" " : String).toList = [' '] := by decide
  rw [hspL, List.append_assoc, List.singleton_append,
    splitFirstChars_space_append hnel hsp b.toList a.toList [] [] ha]
  exact splitFirstChars_none_acc _ hb

private theorem splitFirstStr_hit_doc {sep base d : String}
    (hne : sep.isEmpty = false) (hsp : ' ' ∉ sep.toList)
    (hbase : splitFirstStr sep base = none) :
    splitFirstStr sep (base ++ " " ++ sep ++ " " ++ d) = some (base ++ " ", " " ++ d) := by
  have hnel : sep.toList ≠ [] := fun hl => by
    rw [← String.ofList_toList (s := sep), hl] at hne; simp at hne
  unfold splitFirstStr at hbase ⊢
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
  have hspL : (" " : String).toList = [' '] := by decide
  have hcat : (base ++ " " ++ sep ++ " " ++ d).toList =
      base.toList ++ ' ' :: (sep.toList ++ ' ' :: d.toList) := by
    simp [String.toList_append, hspL, List.append_assoc]
  rw [hcat, splitFirstChars_space_append hnel hsp _ base.toList [] [] hbase]
  cases hsep : sep.toList with
  | nil => exact False.elim (hnel hsep)
  | cons s ss =>
    have h1 : String.ofList (base.toList ++ [' ']) = base ++ " " := by
      rw [← hspL, ← String.toList_append, String.ofList_toList]
    have h2 : String.ofList (' ' :: d.toList) = " " ++ d := by
      rw [← List.singleton_append, ← hspL, ← String.toList_append, String.ofList_toList]
    simp [splitFirstChars, h1, h2]

private theorem enumVal_no_4_in_3 {base d : String}
    (hb : splitFirstStr "///<<" base = none) (hd : splitFirstStr "///<<" d = none) :
    splitFirstStr "///<<" (base ++ " ///< " ++ d) = none := by
  have heq : base ++ " ///< " ++ d = (base ++ " " ++ "///<") ++ " " ++ d := by
    simp [String.append_assoc]
  rw [heq]
  exact splitFirstStr_space_join_none (by decide) (by decide)
    (splitFirstStr_space_join_none (by decide) (by decide) hb (by decide)) hd

private theorem parseMetaDir_not_key {nm : String} (hk : isMetaDirKey nm = false)
    (rest : List String) : parseMetaDir? (nm :: rest) = none := by
  unfold isMetaDirKey at hk
  unfold parseMetaDir? at hk ⊢
  dsimp only at hk
  rw [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    Option.map_eq_none_iff] at hk
  cases rest with
  | nil => dsimp only; rw [hk.1]; rfl
  | cons v rest' =>
    cases rest' with
    | nil => dsimp only; rw [hk.2]; rfl
    | cons _ _ => rfl

public theorem parseMetaEnumLine_dir (d : MetaDir) (hd : MetaDirWf d) :
    parseMetaEnumLine (prettyMetaDir d) = .ok (.inl d) ∧ CanonicalLine (prettyMetaDir d) := by
  have step_kv (kw v : String) (hkw : isSafeTok kw = true) (hns : '/' ∉ kw.toList)
      (hv : SafeTok v ∧ splitFirstStr "///<" v = none ∧ splitFirstStr "///<<" v = none)
      (hpd : parseMetaDir? [kw, v] = some d) (hpr : prettyMetaDir d = kw ++ " " ++ v) :
      parseMetaEnumLine (prettyMetaDir d) = .ok (.inl d) ∧ CanonicalLine (prettyMetaDir d) := by
    have hskw := safeTok_of_isSafeTok hkw
    have hkw1 : splitFirstStr "///<<" kw = none :=
      splitFirstStr_none_of_char_not_mem (by decide) hns
    have hkw2 : splitFirstStr "///<" kw = none :=
      splitFirstStr_none_of_char_not_mem (by decide) hns
    refine ⟨?_, hpr ▸ (CanonicalLine.of_safeTok hskw).append_mid (CanonicalLine.of_safeTok hv.1)⟩
    unfold parseMetaEnumLine
    rw [hpr, splitFirstStr_space_join_none (by decide) (by decide) hkw1 hv.2.2,
      splitFirstStr_space_join_none (by decide) (by decide) hkw2 hv.2.1]
    have htoks : tokSplit (kw ++ " " ++ v) = [kw, v] :=
      tokSplit_join_canonical [kw, v] (by simp [hskw.1, hv.1.1])
    dsimp only; rw [htoks, hpd]
  cases d with
  | cplusplus =>
    refine ⟨?_, CanonicalLine.of_decide⟩
    unfold parseMetaEnumLine prettyMetaDir
    rw [splitFirstStr_none_of_char_not_mem (c := '/') (by decide) (by decide),
      splitFirstStr_none_of_char_not_mem (c := '/') (by decide) (by decide)]
    rfl
  | namespace_ v => exact step_kv "namespace" v (by decide) (by decide) hd rfl rfl
  | hfn v => exact step_kv "hfn" v (by decide) (by decide) hd rfl rfl
  | cfn v => exact step_kv "cfn" v (by decide) (by decide) hd rfl rfl
  | prefix_ v => exact step_kv "prefix" v (by decide) (by decide) hd rfl rfl
  | typename_ v => exact step_kv "typename" v (by decide) (by decide) hd rfl rfl
  | density v => exact step_kv "density" v (by decide) (by decide) hd rfl rfl
  | streamIfdef v => exact step_kv "stream_ifdef" v (by decide) (by decide) hd rfl rfl
  | protoPrefix v => exact step_kv "proto_prefix" v (by decide) (by decide) hd rfl rfl
  | extraHeader v => exact step_kv "extra_header" v (by decide) (by decide) hd rfl rfl

public theorem parseMetaEnumLine_val (e : EnumVal) (he : EnumValWf e) :
    parseMetaEnumLine (prettyEnumVal e) = .ok (.inr e) ∧ CanonicalLine (prettyEnumVal e) := by
  obtain ⟨hn, hnk, hn1, hn2, hv, hd, hnone⟩ := he
  rcases e with ⟨nm, val, doc, dbl⟩
  dsimp only at hn hnk hn1 hn2 hv hd hnone
  let base := match val with | none => nm | some v => nm ++ " " ++ v
  let btoks := match val with | none => [nm] | some v => [nm, v]
  have hbase : CanonicalLine base ∧ splitFirstStr "///<" base = none ∧
      splitFirstStr "///<<" base = none ∧ tokSplit base = btoks ∧
      tokSplit (base ++ " ") = btoks := by
    cases val with
    | none =>
      exact ⟨CanonicalLine.of_safeTok hn, hn1, hn2,
        tokSplit_join_canonical [nm] (by simp [hn.1]),
        by simpa [tokSplit, tokSplitChars] using tokSplit_cons_space (rest := "") hn.1⟩
    | some v =>
      obtain ⟨hsv, hv1, hv2⟩ := hv v rfl
      refine ⟨(CanonicalLine.of_safeTok hn).append_mid (CanonicalLine.of_safeTok hsv),
        splitFirstStr_space_join_none (by decide) (by decide) hn1 hv1,
        splitFirstStr_space_join_none (by decide) (by decide) hn2 hv2,
        tokSplit_join_canonical [nm, v] (by simp [hn.1, hsv.1]), ?_⟩
      dsimp only [base, btoks]
      rw [show (nm ++ " " ++ v) ++ " " = nm ++ " " ++ (v ++ " " ++ "") by
        simp [String.append_assoc], tokSplit_cons_space hn.1, tokSplit_cons_space hsv.1]
      rfl
  obtain ⟨hcanB, hnoB3, hnoB4, htsB1, htsB2⟩ := hbase
  have hpretty : prettyEnumVal ⟨nm, val, doc, dbl⟩ = match doc with
      | none => base
      | some d => base ++ (if dbl then " ///<< " else " ///< ") ++ d := by
    cases val <;> cases doc <;> cases dbl <;> rfl
  rw [hpretty]
  cases doc with
  | none =>
    have hdbl := hnone rfl; subst hdbl
    refine ⟨?_, hcanB⟩
    unfold parseMetaEnumLine
    cases val <;> (
      dsimp only [base, btoks] at hnoB4 hnoB3 htsB1 ⊢
      rw [hnoB4]; dsimp only
      rw [hnoB3]; dsimp only
      rw [htsB1, parseMetaDir_not_key hnk]; dsimp only
      rw [hnk]; simp only [Bool.false_eq_true, ↓reduceIte])
  | some d =>
    obtain ⟨hd_ne, hd_hash, hd_nl, hd_cr, hd_trim, hd_bs, _, hd4⟩ := hd d rfl
    have hcanD : CanonicalLine d := ⟨hd_ne, hd_hash, hd_nl, hd_cr, hd_trim, hd_bs⟩
    cases dbl with
    | true =>
      refine ⟨?_, hcanB.append_mid hcanD⟩
      unfold parseMetaEnumLine; simp only [↓reduceIte]
      have hstr : base ++ " ///<< " ++ d = base ++ " " ++ "///<<" ++ " " ++ d := by
        simp [String.append_assoc]
      rw [hstr, splitFirstStr_hit_doc (by decide) (by decide) hnoB4]; dsimp only
      rw [htsB2, trimAscii_space_prepend, hd_trim]; cases val <;> rfl
    | false =>
      refine ⟨?_, hcanB.append_mid hcanD⟩
      unfold parseMetaEnumLine; simp only [Bool.false_eq_true, ↓reduceIte]
      have hstr : base ++ " ///< " ++ d = base ++ " " ++ "///<" ++ " " ++ d := by
        simp [String.append_assoc]
      rw [enumVal_no_4_in_3 hnoB4 hd4]; dsimp only
      rw [hstr, splitFirstStr_hit_doc (by decide) (by decide) hnoB3]; dsimp only
      rw [htsB2, trimAscii_space_prepend, hd_trim]; cases val <;> rfl

public theorem parseMetaEnum_pretty (m : MetaEnum) (hm : MetaEnumWf m) :
    parseMetaEnum (prettyMetaEnum m) = .ok m := by
  have hdirs : ∀ d ∈ m.dirs,
      parseMetaEnumLine (prettyMetaDir d) = .ok (.inl d) ∧ CanonicalLine (prettyMetaDir d) :=
    fun d hd => parseMetaEnumLine_dir d (hm.1 d hd)
  have hentries : ∀ e ∈ m.entries,
      parseMetaEnumLine (prettyEnumVal e) = .ok (.inr e) ∧ CanonicalLine (prettyEnumVal e) :=
    fun e he => parseMetaEnumLine_val e (hm.2 e he)
  unfold parseMetaEnum prettyMetaEnum
  rw [preprocessString_canonical true _ (fun l hl => by
    rw [List.mem_append] at hl
    rcases hl with hl1 | hl2
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl1
      exact (hdirs d hd).2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl2
      exact (hentries e he).2)]
  rcases m with ⟨ds, es⟩
  dsimp only at hdirs hentries
  clear hm
  induction ds with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    induction es with
    | nil => rfl
    | cons e es ihe =>
      have he := hentries e List.mem_cons_self
      have hes : ∀ x ∈ es,
          parseMetaEnumLine (prettyEnumVal x) = .ok (.inr x) ∧ CanonicalLine (prettyEnumVal x) :=
        fun x hx => hentries x (List.mem_cons_of_mem e hx)
      dsimp only [List.map, parseMetaEnumLines]
      rw [he.1]; simp only [bind, Except.bind, ihe hes]
  | cons d ds ihd =>
    have hd := hdirs d List.mem_cons_self
    have hds : ∀ x ∈ ds,
        parseMetaEnumLine (prettyMetaDir x) = .ok (.inl x) ∧ CanonicalLine (prettyMetaDir x) :=
      fun x hx => hdirs x (List.mem_cons_of_mem d hx)
    dsimp only [List.map, List.cons_append, parseMetaEnumLines]
    rw [hd.1]; simp only [bind, Except.bind, ihd hds]

end LeanQbe.T.Examples.Xed.Spec.MetaEnumParser
