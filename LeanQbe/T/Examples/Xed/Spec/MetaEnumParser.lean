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
  | ["cplusplus"] => some .cplusplus
  | ["namespace", v] => some (.namespace_ v)
  | ["hfn", v] => some (.hfn v)
  | ["cfn", v] => some (.cfn v)
  | ["prefix", v] => some (.prefix_ v)
  | ["typename", v] => some (.typename_ v)
  | ["density", v] => some (.density v)
  | ["stream_ifdef", v] => some (.streamIfdef v)
  | ["proto_prefix", v] => some (.protoPrefix v)
  | ["extra_header", v] => some (.extraHeader v)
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

@[expose] public def isMetaDirKey : String → Bool
  | "cplusplus" | "namespace" | "hfn" | "cfn" | "prefix" | "typename"
  | "density" | "stream_ifdef" | "proto_prefix" | "extra_header" => true
  | _ => false

@[expose] public def parseMetaEnumLine (l : String) :
    Except String (Sum MetaDir EnumVal) := do
  match splitFirstStr "///<<" l with
  | some (lhs, rhs) =>
    match tokSplit lhs with
    | [nm] => .ok (.inr { name := nm, value := none, doc := some (trimAscii rhs),
                          doubleLt := true })
    | [nm, v] => .ok (.inr { name := nm, value := some v, doc := some (trimAscii rhs),
                             doubleLt := true })
    | _ => .error s!"invalid enum value with ///<<: {l}"
  | none =>
    match splitFirstStr "///<" l with
    | some (lhs, rhs) =>
      match tokSplit lhs with
      | [nm] => .ok (.inr { name := nm, value := none, doc := some (trimAscii rhs),
                            doubleLt := false })
      | [nm, v] => .ok (.inr { name := nm, value := some v, doc := some (trimAscii rhs),
                               doubleLt := false })
      | _ => .error s!"invalid enum value with ///<: {l}"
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

private theorem splitFirstChars_append_left (sep acc lhs rhs : List Char)
    (hno : ∀ i, i < lhs.length →
      ((lhs ++ rhs).drop i).take sep.length ≠ sep) :
    splitFirstChars sep acc (lhs ++ rhs) =
      splitFirstChars sep (lhs.reverse ++ acc) rhs := by
  induction lhs generalizing acc with
  | nil => rfl
  | cons c lhs ih =>
    have h0 := hno 0 (by simp)
    simp only [List.cons_append, List.drop_zero] at h0
    have hneq : ((c :: (lhs ++ rhs)).take sep.length == sep) = false :=
      beq_eq_false_iff_ne.mpr h0
    simp only [List.cons_append, splitFirstChars, hneq, Bool.false_eq_true, ↓reduceIte]
    have hno' : ∀ i, i < lhs.length → ((lhs ++ rhs).drop i).take sep.length ≠ sep := by
      intro i hi
      have h1 := hno (i + 1) (by simp; omega)
      simpa using h1
    rw [ih (c :: acc) hno']
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem splitFirstChars_none_implies_not_sub (sep acc cs : List Char)
    (h : splitFirstChars sep acc cs = none) :
    ∀ i, i < cs.length → (cs.drop i).take sep.length ≠ sep := by
  induction cs generalizing acc with
  | nil => intro i hi; simp at hi
  | cons c cs ih =>
    intro i hi
    unfold splitFirstChars at h
    split at h
    · contradiction
    · rename_i hne_head
      have hneq : (c :: cs).take sep.length ≠ sep :=
        beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hne_head)
      cases i with
      | zero => simpa using hneq
      | succ j =>
        have h1 := ih (c :: acc) h j (by simp at hi; omega)
        simpa using h1

private theorem splitFirstStr_none_of_mem {sep s : String}
    (h : splitFirstStr sep s = none) (hne : sep ≠ "") :
    ∀ i, i < s.toList.length → (s.toList.drop i).take sep.toList.length ≠ sep.toList := by
  unfold splitFirstStr at h
  have hneb : sep.isEmpty = false := String.isEmpty_eq_false_iff.mpr hne
  rw [hneb] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact splitFirstChars_none_implies_not_sub sep.toList [] s.toList h

private theorem splitFirstChars_none_of_forall (sep acc cs : List Char)
    (h : ∀ i, i < cs.length → (cs.drop i).take sep.length ≠ sep) :
    splitFirstChars sep acc cs = none := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    unfold splitFirstChars
    have h0 := h 0 (by simp)
    simp only [List.drop_zero] at h0
    have hneq : ((c :: cs).take sep.length == sep) = false := beq_eq_false_iff_ne.mpr h0
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    exact ih (c :: acc) (fun i hi => by have := h (i + 1) (by simp; omega); simpa using this)

private theorem splitFirstChars_hit (sep lhs rest : List Char) (hne : sep ≠ [])
    (hno : ∀ i, i < lhs.length →
      ((lhs ++ sep ++ rest).drop i).take sep.length ≠ sep) :
    splitFirstChars sep [] (lhs ++ sep ++ rest) =
      some (String.ofList lhs, String.ofList rest) := by
  have hno' : ∀ i, i < lhs.length →
      ((lhs ++ (sep ++ rest)).drop i).take sep.length ≠ sep := by
    intro i hi; simpa [List.append_assoc] using hno i hi
  rw [List.append_assoc, splitFirstChars_append_left sep [] lhs (sep ++ rest) hno']
  cases hsep : sep with
  | nil => exact False.elim (hne hsep)
  | cons s ss =>
    simp only [List.cons_append, splitFirstChars]
    simp only [List.append_nil, List.reverse_reverse, List.length_cons,
      List.drop_succ_cons]
    simp

private theorem no_cross_space_left (lhs rest sep : List Char)
    (hc : ' ' ∉ sep) (hne : sep ≠ []) (hhd : sep.head? = some '/')
    (hnoL : ∀ i, i < lhs.length → (lhs.drop i).take sep.length ≠ sep) :
    ∀ i, i < (lhs ++ [' ']).length →
      (((lhs ++ [' '] ++ rest).drop i).take sep.length) ≠ sep := by
  intro i hi heq
  rw [List.length_append, List.length_singleton] at hi
  by_cases h1 : i < lhs.length
  · by_cases hfit : i + sep.length ≤ lhs.length
    · have hsub : ((lhs ++ [' '] ++ rest).drop i).take sep.length =
          (lhs.drop i).take sep.length := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [List.length_drop]; omega)]
      rw [hsub] at heq
      exact hnoL i h1 heq
    · have hk : lhs.length - i < sep.length := by omega
      have hmem : ' ' ∈ ((lhs ++ [' '] ++ rest).drop i).take sep.length := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
        apply List.mem_of_getElem? (i := lhs.length - i)
        rw [List.getElem?_take_of_lt hk,
          List.getElem?_append_right (by simp [List.length_drop])]
        simp [List.length_drop]
      rw [heq] at hmem
      exact hc hmem
  · have h2 : i = lhs.length := by omega
    subst h2
    have hsub : ((lhs ++ [' '] ++ rest).drop lhs.length).take sep.length =
        ' ' :: (rest.take (sep.length - 1)) := by
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length]
      cases hsep : sep with
      | nil => exact False.elim (hne hsep)
      | cons sc ss => simp
    rw [hsub] at heq
    cases hsep : sep with
    | nil => exact False.elim (hne hsep)
    | cons sc ss =>
      rw [hsep] at heq hhd
      injection hhd with hsc
      injection heq with heqc
      rw [hsc] at heqc
      contradiction

private theorem splitFirstStr_space_join_none (sep a b : String)
    (hsep : sep ≠ "" ∧ ' ' ∉ sep.toList ∧ sep.toList.head? = some '/')
    (ha : splitFirstStr sep a = none) (hb : splitFirstStr sep b = none) :
    splitFirstStr sep (a ++ " " ++ b) = none := by
  have hnoA := splitFirstStr_none_of_mem ha hsep.1
  have hnoB := splitFirstStr_none_of_mem hb hsep.1
  have hsepl : sep.toList ≠ [] := fun hl =>
    hsep.1 (by rw [← String.ofList_toList (s := sep), hl])
  have hcross := no_cross_space_left a.toList b.toList sep.toList hsep.2.1 hsepl hsep.2.2 hnoA
  unfold splitFirstStr
  have hneb : sep.isEmpty = false := String.isEmpty_eq_false_iff.mpr hsep.1
  rw [hneb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [String.toList_append, String.toList_append]
  have hsp : (" " : String).toList = [' '] := by decide
  rw [hsp, splitFirstChars_append_left sep.toList [] (a.toList ++ [' ']) b.toList (by
    simpa [List.append_assoc] using hcross)]
  exact splitFirstChars_none_of_forall sep.toList _ b.toList hnoB

private theorem splitFirstStr_hit_doc (sep base d : String)
    (hsep : sep ≠ "" ∧ ' ' ∉ sep.toList ∧ sep.toList.head? = some '/')
    (hbase : splitFirstStr sep base = none) :
    splitFirstStr sep (base ++ " " ++ sep ++ " " ++ d) =
      some (base ++ " ", " " ++ d) := by
  have hsepl : sep.toList ≠ [] := fun hl =>
    hsep.1 (by rw [← String.ofList_toList (s := sep), hl])
  have hnoBase := splitFirstStr_none_of_mem hbase hsep.1
  have hnoLhs := no_cross_space_left base.toList (sep.toList ++ (" " ++ d).toList)
    sep.toList hsep.2.1 hsepl hsep.2.2 hnoBase
  unfold splitFirstStr
  have hneb : sep.isEmpty = false := String.isEmpty_eq_false_iff.mpr hsep.1
  rw [hneb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have heq_str : base ++ " " ++ sep ++ " " ++ d = (base ++ " ") ++ sep ++ (" " ++ d) := by
    simp [String.append_assoc]
  rw [heq_str, String.toList_append, String.toList_append]
  have hsp : (" " : String).toList = [' '] := by decide
  have hnoLhs' : ∀ i, i < (base ++ " ").toList.length →
      (((base ++ " ").toList ++ sep.toList ++ (" " ++ d).toList).drop i).take sep.toList.length ≠
        sep.toList := by
    intro i hi
    rw [String.toList_append, hsp] at hi ⊢
    simpa [List.append_assoc] using hnoLhs i hi
  rw [splitFirstChars_hit sep.toList (base ++ " ").toList (" " ++ d).toList hsepl hnoLhs']
  rw [String.ofList_toList, String.ofList_toList]

private theorem enumVal_no_4_in_3 (base d : String)
    (hb : splitFirstStr "///<<" base = none)
    (hd : splitFirstStr "///<<" d = none) :
    splitFirstStr "///<<" (base ++ " ///< " ++ d) = none := by
  have hsep : ("///<<" : String) ≠ "" ∧ ' ' ∉ ("///<<" : String).toList ∧
      ("///<<" : String).toList.head? = some '/' := by decide
  have hsepl : ("///<<" : String).toList ≠ [] := by decide
  have hnoB := splitFirstStr_none_of_mem hb hsep.1
  have hnoD := splitFirstStr_none_of_mem hd hsep.1
  have hcross := no_cross_space_left base.toList ("///< ".toList ++ d.toList)
    ("///<<" : String).toList hsep.2.1 hsepl hsep.2.2 hnoB
  unfold splitFirstStr
  have hneb : ("///<<" : String).isEmpty = false := by decide
  rw [hneb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcat : (base ++ " ///< " ++ d).toList =
      (base.toList ++ [' ']) ++ ('/' :: '/' :: '/' :: '<' :: ' ' :: d.toList) := by
    rw [String.toList_append, String.toList_append]
    have hs : (" ///< " : String).toList = [' ', '/', '/', '/', '<', ' '] := by decide
    rw [hs]; simp [List.append_assoc]
  rw [hcat, splitFirstChars_append_left ("///<<" : String).toList [] (base.toList ++ [' ']) _
    (by simpa [List.append_assoc] using hcross)]
  have hsepL : ("///<<" : String).toList = ['/', '/', '/', '<', '<'] := by decide
  rw [hsepL]
  apply splitFirstChars_none_of_forall
  intro i hi heq
  match i with
  | 0 =>
    have h0 := congrArg (·[4]?) heq
    simp at h0
  | 1 =>
    have h0 := congrArg (·[3]?) heq
    simp at h0
  | 2 =>
    have h0 := congrArg (·[2]?) heq
    simp at h0
  | 3 =>
    have h0 := congrArg (·[0]?) heq
    simp at h0
  | 4 =>
    have h0 := congrArg (·[0]?) heq
    simp at h0
  | j + 5 =>
    have hsub : (('/' :: '/' :: '/' :: '<' :: ' ' :: d.toList).drop (j + 5)).take 5 =
        (d.toList.drop j).take 5 := by simp
    have hlen5 : ['/', '/', '/', '<', '<'].length = 5 := rfl
    rw [hlen5, hsub] at heq
    simp only [List.length_cons] at hi
    exact hnoD j (by omega) (by simpa [hsepL] using heq)

private theorem parseMetaDir_not_key {nm : String} (hk : isMetaDirKey nm = false)
    (rest : List String) : parseMetaDir? (nm :: rest) = none := by
  unfold isMetaDirKey at hk
  unfold parseMetaDir?
  split
  all_goals first | rfl | (simp_all)

private theorem parseMetaDir_pretty (d : MetaDir) (hd : MetaDirWf d) :
    parseMetaDir? (tokSplit (prettyMetaDir d)) = some d := by
  have htoks : ∀ kw v, isSafeTok kw = true → SafeTok v → tokSplit (kw ++ " " ++ v) = [kw, v] := by
    intro kw v hkw hv
    change tokSplit (joinWith " " [kw, v]) = [kw, v]
    exact tokSplit_join_canonical [kw, v] (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact (safeTok_of_isSafeTok hkw).1
      · exact hv.1)
  cases d with
  | cplusplus => rfl
  | namespace_ v =>
    unfold prettyMetaDir; dsimp only
    rw [show "namespace " ++ v = "namespace" ++ " " ++ v from rfl,
      htoks "namespace" v (by decide) hd.1]
    rfl
  | hfn v =>
    unfold prettyMetaDir; dsimp only
    rw [show "hfn " ++ v = "hfn" ++ " " ++ v from rfl, htoks "hfn" v (by decide) hd.1]
    rfl
  | cfn v =>
    unfold prettyMetaDir; dsimp only
    rw [show "cfn " ++ v = "cfn" ++ " " ++ v from rfl, htoks "cfn" v (by decide) hd.1]
    rfl
  | prefix_ v =>
    unfold prettyMetaDir; dsimp only
    rw [show "prefix " ++ v = "prefix" ++ " " ++ v from rfl, htoks "prefix" v (by decide) hd.1]
    rfl
  | typename_ v =>
    unfold prettyMetaDir; dsimp only
    rw [show "typename " ++ v = "typename" ++ " " ++ v from rfl,
      htoks "typename" v (by decide) hd.1]
    rfl
  | density v =>
    unfold prettyMetaDir; dsimp only
    rw [show "density " ++ v = "density" ++ " " ++ v from rfl, htoks "density" v (by decide) hd.1]
    rfl
  | streamIfdef v =>
    unfold prettyMetaDir; dsimp only
    rw [show "stream_ifdef " ++ v = "stream_ifdef" ++ " " ++ v from rfl,
      htoks "stream_ifdef" v (by decide) hd.1]
    rfl
  | protoPrefix v =>
    unfold prettyMetaDir; dsimp only
    rw [show "proto_prefix " ++ v = "proto_prefix" ++ " " ++ v from rfl,
      htoks "proto_prefix" v (by decide) hd.1]
    rfl
  | extraHeader v =>
    unfold prettyMetaDir; dsimp only
    rw [show "extra_header " ++ v = "extra_header" ++ " " ++ v from rfl,
      htoks "extra_header" v (by decide) hd.1]
    rfl

public theorem parseMetaEnumLine_dir (d : MetaDir) (hd : MetaDirWf d) :
    parseMetaEnumLine (prettyMetaDir d) = .ok (.inl d) ∧ CanonicalLine (prettyMetaDir d) := by
  have hsep1 : ("///<<" : String) ≠ "" ∧ ' ' ∉ ("///<<" : String).toList ∧
      ("///<<" : String).toList.head? = some '/' := by decide
  have hsep2 : ("///<" : String) ≠ "" ∧ ' ' ∉ ("///<" : String).toList ∧
      ("///<" : String).toList.head? = some '/' := by decide
  have step_kv : ∀ kw v, isSafeTok kw = true →
      splitFirstStr "///<<" kw = none → splitFirstStr "///<" kw = none →
      SafeTok v → splitFirstStr "///<" v = none → splitFirstStr "///<<" v = none →
      parseMetaDir? [kw, v] = some d → prettyMetaDir d = kw ++ " " ++ v →
      parseMetaEnumLine (prettyMetaDir d) = .ok (.inl d) ∧ CanonicalLine (prettyMetaDir d) := by
    intro kw v hkw hkw1 hkw2 hv h2 h1 hpd hpr
    have hno1 : splitFirstStr "///<<" (kw ++ " " ++ v) = none :=
      splitFirstStr_space_join_none "///<<" kw v hsep1 hkw1 h1
    have hno2 : splitFirstStr "///<" (kw ++ " " ++ v) = none :=
      splitFirstStr_space_join_none "///<" kw v hsep2 hkw2 h2
    have hcan : CanonicalLine (prettyMetaDir d) := by
      rw [hpr]
      change CanonicalLine (joinWith " " [kw, v])
      apply joinSpaces_canonicalLine (by simp)
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact safeTok_of_isSafeTok hkw
      · exact hv
    refine ⟨?_, hcan⟩
    unfold parseMetaEnumLine
    rw [hpr]
    rw [hno1, hno2]
    have htoks : tokSplit (kw ++ " " ++ v) = [kw, v] := by
      change tokSplit (joinWith " " [kw, v]) = [kw, v]
      exact tokSplit_join_canonical [kw, v] (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact (safeTok_of_isSafeTok hkw).1
        · exact hv.1)
    dsimp only
    rw [htoks, hpd]
  cases d with
  | cplusplus =>
    have hcan : CanonicalLine "cplusplus" := by
      change CanonicalLine (joinWith " " ["cplusplus"])
      exact joinSpaces_canonicalLine (by simp) (fun t ht => by
        simp at ht; subst ht; exact safeTok_of_isSafeTok (by decide))
    refine ⟨?_, hcan⟩
    unfold parseMetaEnumLine prettyMetaDir
    dsimp only
    have h1 : splitFirstStr "///<<" "cplusplus" = none := by decide
    have h2 : splitFirstStr "///<" "cplusplus" = none := by decide
    rw [h1, h2]
    rfl
  | namespace_ v =>
    exact step_kv "namespace" v (by decide) (by decide) (by decide) hd.1 hd.2.1 hd.2.2 rfl rfl
  | hfn v =>
    exact step_kv "hfn" v (by decide) (by decide) (by decide) hd.1 hd.2.1 hd.2.2 rfl rfl
  | cfn v =>
    exact step_kv "cfn" v (by decide) (by decide) (by decide) hd.1 hd.2.1 hd.2.2 rfl rfl
  | prefix_ v =>
    exact step_kv "prefix" v (by decide) (by decide) (by decide) hd.1 hd.2.1 hd.2.2 rfl rfl
  | typename_ v =>
    exact step_kv "typename" v (by decide) (by decide) (by decide) hd.1 hd.2.1 hd.2.2 rfl rfl
  | density v =>
    exact step_kv "density" v (by decide) (by decide) (by decide) hd.1 hd.2.1 hd.2.2 rfl rfl
  | streamIfdef v =>
    exact step_kv "stream_ifdef" v (by decide) (by decide) (by decide) hd.1 hd.2.1 hd.2.2 rfl rfl
  | protoPrefix v =>
    exact step_kv "proto_prefix" v (by decide) (by decide) (by decide) hd.1 hd.2.1 hd.2.2 rfl rfl
  | extraHeader v =>
    exact step_kv "extra_header" v (by decide) (by decide) (by decide) hd.1 hd.2.1 hd.2.2 rfl rfl

private theorem trimAscii_space_doc (d : String)
    (htrim : trimAscii d = d) : trimAscii (" " ++ d) = d := by
  unfold trimAscii at htrim ⊢
  have hsp : (" " ++ d).toList = ' ' :: d.toList := by
    rw [String.toList_append]; simp
  rw [hsp, dropLeadingWs]
  have hws : isAsciiWs ' ' = true := by decide
  rw [hws]
  exact htrim

private theorem tokSplit_base_space (toks : List String) (h : ∀ t ∈ toks, CanonicalTok t)
    (hne : toks ≠ []) :
    tokSplit (joinWith " " toks ++ " ") = toks := by
  unfold tokSplit
  rw [String.toList_append]
  have hsp : (" " : String).toList = [' '] := by decide
  rw [hsp]
  clear hsp
  induction toks with
  | nil => exact False.elim (hne rfl)
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    have htl : t.toList ≠ [] := fun hl => ht.1 (by rw [← String.ofList_toList (s := t), hl])
    cases ts with
    | nil =>
      unfold joinWith
      rw [tokSplitChars_cons_ws t.toList [] ' ' (by decide) htl ht.2]
      simp [tokSplitChars, String.ofList_toList]
    | cons t2 rs =>
      have hts : ∀ x ∈ (t2 :: rs), CanonicalTok x := fun x hx => h x (List.mem_cons_of_mem t hx)
      have ih1 := ih hts (by simp)
      unfold joinWith
      rw [String.toList_append, String.toList_append, List.append_assoc]
      have hsp1 : (" " : String).toList = [' '] := by decide
      rw [hsp1, List.append_assoc, List.singleton_append]
      rw [tokSplitChars_cons_ws t.toList _ ' ' (by decide) htl ht.2, String.ofList_toList]
      exact congrArg (t :: ·) ih1

private theorem dropLeadingWs_le_length (l : List Char) :
    (dropLeadingWs l).length ≤ l.length := by
  induction l with
  | nil => simp [dropLeadingWs]
  | cons a as ih =>
    unfold dropLeadingWs; split
    · simp only [List.length_cons]; omega
    · simp

private theorem trimAscii_first_last_nonws {s : String} (htrim : trimAscii s = s) (hne : s ≠ "") :
    ∃ c cs, s.toList = c :: cs ∧ isAsciiWs c = false ∧
      ∀ d, s.toList.getLast? = some d → isAsciiWs d = false := by
  cases hcs : s.toList with
  | nil => exact False.elim (hne (by rw [← String.ofList_toList (s := s), hcs]))
  | cons c cs =>
    have hc : isAsciiWs c = false := by
      cases hcw : isAsciiWs c with
      | false => rfl
      | true =>
        have hlen1 : (dropLeadingWs (c :: cs)).length < (c :: cs).length := by
          simp only [dropLeadingWs, hcw, ↓reduceIte]
          have := dropLeadingWs_le_length cs
          simp only [List.length_cons]; omega
        have hlen2 : (dropTrailingWs (dropLeadingWs (c :: cs))).length ≤
            (dropLeadingWs (c :: cs)).length := by
          unfold dropTrailingWs; rw [List.length_reverse]
          simpa using dropLeadingWs_le_length (dropLeadingWs (c :: cs)).reverse
        have heq_len := congrArg (fun x : String => x.toList.length) htrim
        unfold trimAscii at heq_len
        rw [String.toList_ofList, hcs] at heq_len
        omega
    refine ⟨c, cs, rfl, hc, fun d hd => ?_⟩
    cases hdw : isAsciiWs d with
    | false => rfl
    | true =>
      have hrev_hd : ∃ rs, (c :: cs).reverse = d :: rs := by
        cases hr : (c :: cs).reverse with
        | nil => have := congrArg List.reverse hr; simp at this
        | cons r rs =>
          have h1 : (c :: cs).getLast? = some r := by
            rw [List.getLast?_eq_head?_reverse, hr]; rfl
          rw [hd] at h1; injection h1 with hr_eq; exact ⟨rs, hr_eq ▸ rfl⟩
      obtain ⟨rs, hrs⟩ := hrev_hd
      have hdl : dropLeadingWs (c :: cs) = c :: cs := dropLeadingWs_of_hd hc
      have hlen1 : (dropTrailingWs (c :: cs)).length < (c :: cs).length := by
        unfold dropTrailingWs
        rw [hrs, List.length_reverse]
        simp only [dropLeadingWs, hdw, ↓reduceIte]
        have := dropLeadingWs_le_length rs
        have hrev_len : (c :: cs).length = (d :: rs).length := by rw [← hrs, List.length_reverse]
        simp only [List.length_cons] at hrev_len ⊢; omega
      have heq_len := congrArg (fun x : String => x.toList.length) htrim
      unfold trimAscii at heq_len
      rw [String.toList_ofList, hcs, hdl] at heq_len
      omega

private theorem canonicalLine_enumVal_doc (base d : String) (sep : String)
    (hbase : CanonicalLine base)
    (hsep : sep = " ///<< " ∨ sep = " ///< ")
    (hd : d ≠ "" ∧ '#' ∉ d.toList ∧ '\n' ∉ d.toList ∧ '\r' ∉ d.toList ∧
      trimAscii d = d ∧ ¬ endsWithBackslash d) :
    CanonicalLine (base ++ sep ++ d) := by
  have hsep_props : '#' ∉ sep.toList ∧ '\n' ∉ sep.toList ∧ '\r' ∉ sep.toList ∧ sep ≠ "" := by
    rcases hsep with rfl | rfl <;> decide
  obtain ⟨hb_ne, hb_hash, hb_nl, hb_cr, hb_trim, _⟩ := hbase
  obtain ⟨hd_ne, hd_hash, hd_nl, hd_cr, hd_trim, hd_bs⟩ := hd
  obtain ⟨cb, csb, hblist, hcb, _⟩ := trimAscii_first_last_nonws hb_trim hb_ne
  obtain ⟨cd, csd, hdlist, _, hlastd⟩ := trimAscii_first_last_nonws hd_trim hd_ne
  have hcat_list : (base ++ sep ++ d).toList =
      cb :: (csb ++ sep.toList ++ (cd :: csd)) := by
    rw [String.toList_append, String.toList_append, hblist, hdlist]; simp [List.append_assoc]
  have hne : base ++ sep ++ d ≠ "" := fun he => by
    have h0 := congrArg String.toList he; rw [hcat_list] at h0; contradiction
  have hhash : '#' ∉ (base ++ sep ++ d).toList := by
    rw [String.toList_append, String.toList_append]; simp [hb_hash, hsep_props.1, hd_hash]
  have hnl : '\n' ∉ (base ++ sep ++ d).toList := by
    rw [String.toList_append, String.toList_append]; simp [hb_nl, hsep_props.2.1, hd_nl]
  have hcr : '\r' ∉ (base ++ sep ++ d).toList := by
    rw [String.toList_append, String.toList_append]; simp [hb_cr, hsep_props.2.2.1, hd_cr]
  have hgetlast : (base ++ sep ++ d).toList.getLast? = (cd :: csd).getLast? := by
    rw [hcat_list]
    have heq1 : cb :: (csb ++ sep.toList ++ (cd :: csd)) =
        (cb :: (csb ++ sep.toList)) ++ (cd :: csd) := by simp [List.append_assoc]
    rw [heq1, List.getLast?_append]
    cases hcsd : csd with
    | nil => simp
    | cons _ _ => simp [List.getLast?_cons]
  have htrim : trimAscii (base ++ sep ++ d) = base ++ sep ++ d := by
    unfold trimAscii dropTrailingWs
    rw [hcat_list, dropLeadingWs_of_hd hcb]
    cases hrev : (cb :: (csb ++ sep.toList ++ cd :: csd)).reverse with
    | nil => have := congrArg List.reverse hrev; simp at this
    | cons r rs =>
      have hl1 : (cb :: (csb ++ sep.toList ++ (cd :: csd))).getLast? = some r := by
        rw [List.getLast?_eq_head?_reverse, hrev]; rfl
      rw [← hcat_list, hgetlast, ← hdlist] at hl1
      have hr : isAsciiWs r = false := hlastd r hl1
      rw [dropLeadingWs_of_hd hr, ← hrev, List.reverse_reverse, ← hcat_list, String.ofList_toList]
  have hnbs : ¬ endsWithBackslash (base ++ sep ++ d) := by
    unfold endsWithBackslash
    intro hbs
    have heq := beq_iff_eq.mp hbs
    rw [hgetlast] at heq
    exact hd_bs (by unfold endsWithBackslash; rw [hdlist]; exact beq_iff_eq.mpr heq)
  exact ⟨hne, hhash, hnl, hcr, htrim, hnbs⟩

public theorem parseMetaEnumLine_val (e : EnumVal) (he : EnumValWf e) :
    parseMetaEnumLine (prettyEnumVal e) = .ok (.inr e) ∧ CanonicalLine (prettyEnumVal e) := by
  obtain ⟨hn, hnk, hn1, hn2, hv, hd, hnone⟩ := he
  have hsep1 : ("///<<" : String) ≠ "" ∧ ' ' ∉ ("///<<" : String).toList ∧
      ("///<<" : String).toList.head? = some '/' := by decide
  have hsep2 : ("///<" : String) ≠ "" ∧ ' ' ∉ ("///<" : String).toList ∧
      ("///<" : String).toList.head? = some '/' := by decide
  have hbase_props : ∀ (base : String) (btoks : List String),
      base = joinWith " " btoks →
      (btoks = [e.name] ∨ ∃ v, e.value = some v ∧ btoks = [e.name, v]) →
      CanonicalLine base ∧ splitFirstStr "///<" base = none ∧ splitFirstStr "///<<" base = none ∧
      tokSplit base = btoks ∧ tokSplit (base ++ " ") = btoks := by
    intro base btoks hbw hbt
    have hst : btoks ≠ [] ∧ ∀ t ∈ btoks, SafeTok t ∧ splitFirstStr "///<" t = none ∧
        splitFirstStr "///<<" t = none := by
      rcases hbt with rfl | ⟨x, hx_eq, rfl⟩
      · refine ⟨by simp, fun t ht => ?_⟩
        simp only [List.mem_singleton] at ht; subst ht; exact ⟨hn, hn1, hn2⟩
      · refine ⟨by simp, fun t ht => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨hn, hn1, hn2⟩
        · exact hv t hx_eq
    have hcan : CanonicalLine base :=
      hbw ▸ joinSpaces_canonicalLine hst.1 (fun t ht => (hst.2 t ht).1)
    have hno1 : splitFirstStr "///<" base = none := by
      rcases hbt with rfl | ⟨x, hx_eq, rfl⟩
      · rw [hbw]; exact hn1
      · rw [hbw]; exact splitFirstStr_space_join_none "///<" e.name x hsep2 hn1 (hv x hx_eq).2.1
    have hno2 : splitFirstStr "///<<" base = none := by
      rcases hbt with rfl | ⟨x, hx_eq, rfl⟩
      · rw [hbw]; exact hn2
      · rw [hbw]; exact splitFirstStr_space_join_none "///<<" e.name x hsep1 hn2 (hv x hx_eq).2.2
    have hts1 : tokSplit base = btoks :=
      hbw ▸ tokSplit_join_canonical btoks (fun t ht => (hst.2 t ht).1.1)
    have hts2 : tokSplit (base ++ " ") = btoks :=
      hbw ▸ tokSplit_base_space btoks (fun t ht => (hst.2 t ht).1.1) hst.1
    exact ⟨hcan, hno1, hno2, hts1, hts2⟩
  rcases e with ⟨nm, val, doc, dbl⟩
  dsimp only at hn hnk hn1 hn2 hv hd hnone
  cases val with
  | none =>
    obtain ⟨hcanB, hnoB3, hnoB4, htsB1, htsB2⟩ :=
      hbase_props nm [nm] rfl (Or.inl rfl)
    cases doc with
    | none =>
      have hdbl := hnone rfl; subst hdbl
      refine ⟨?_, hcanB⟩
      unfold prettyEnumVal parseMetaEnumLine
      simp only [hnoB4, hnoB3, htsB1, parseMetaDir_not_key hnk [], hnk,
        Bool.false_eq_true, ↓reduceIte]
    | some d =>
      obtain ⟨hd_ne, hd_hash, hd_nl, hd_cr, hd_trim, hd_bs, _, hd4⟩ := hd d rfl
      cases dbl with
      | true =>
        refine ⟨?_, canonicalLine_enumVal_doc nm d " ///<< " hcanB (Or.inl rfl)
          ⟨hd_ne, hd_hash, hd_nl, hd_cr, hd_trim, hd_bs⟩⟩
        unfold prettyEnumVal parseMetaEnumLine
        simp only [↓reduceIte]
        have hhit := splitFirstStr_hit_doc "///<<" nm d hsep1 hnoB4
        have hstr : nm ++ " ///<< " ++ d = nm ++ " " ++ "///<<" ++ " " ++ d := by
          simp [String.append_assoc]
        rw [hstr, hhit]
        dsimp only
        rw [htsB2, trimAscii_space_doc d hd_trim]
      | false =>
        refine ⟨?_, canonicalLine_enumVal_doc nm d " ///< " hcanB (Or.inr rfl)
          ⟨hd_ne, hd_hash, hd_nl, hd_cr, hd_trim, hd_bs⟩⟩
        unfold prettyEnumVal parseMetaEnumLine
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hno4 := enumVal_no_4_in_3 nm d hnoB4 hd4
        have hhit := splitFirstStr_hit_doc "///<" nm d hsep2 hnoB3
        have hstr : nm ++ " ///< " ++ d = nm ++ " " ++ "///<" ++ " " ++ d := by
          simp [String.append_assoc]
        rw [hno4]
        dsimp only
        rw [hstr, hhit]
        dsimp only
        rw [htsB2, trimAscii_space_doc d hd_trim]
  | some v =>
    obtain ⟨hcanB, hnoB3, hnoB4, htsB1, htsB2⟩ :=
      hbase_props (nm ++ " " ++ v) [nm, v] rfl (Or.inr ⟨v, rfl, rfl⟩)
    cases doc with
    | none =>
      have hdbl := hnone rfl; subst hdbl
      refine ⟨?_, hcanB⟩
      unfold prettyEnumVal parseMetaEnumLine
      simp only [hnoB4, hnoB3, htsB1, parseMetaDir_not_key hnk [v], hnk,
        Bool.false_eq_true, ↓reduceIte]
    | some d =>
      obtain ⟨hd_ne, hd_hash, hd_nl, hd_cr, hd_trim, hd_bs, _, hd4⟩ := hd d rfl
      cases dbl with
      | true =>
        refine ⟨?_, canonicalLine_enumVal_doc (nm ++ " " ++ v) d " ///<< " hcanB (Or.inl rfl)
          ⟨hd_ne, hd_hash, hd_nl, hd_cr, hd_trim, hd_bs⟩⟩
        unfold prettyEnumVal parseMetaEnumLine
        simp only [↓reduceIte]
        have hhit := splitFirstStr_hit_doc "///<<" (nm ++ " " ++ v) d hsep1 hnoB4
        have hstr : (nm ++ " " ++ v) ++ " ///<< " ++ d =
            (nm ++ " " ++ v) ++ " " ++ "///<<" ++ " " ++ d := by simp [String.append_assoc]
        rw [hstr, hhit]
        dsimp only
        rw [htsB2, trimAscii_space_doc d hd_trim]
      | false =>
        refine ⟨?_, canonicalLine_enumVal_doc (nm ++ " " ++ v) d " ///< " hcanB (Or.inr rfl)
          ⟨hd_ne, hd_hash, hd_nl, hd_cr, hd_trim, hd_bs⟩⟩
        unfold prettyEnumVal parseMetaEnumLine
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hno4 := enumVal_no_4_in_3 (nm ++ " " ++ v) d hnoB4 hd4
        have hhit := splitFirstStr_hit_doc "///<" (nm ++ " " ++ v) d hsep2 hnoB3
        have hstr : (nm ++ " " ++ v) ++ " ///< " ++ d =
            (nm ++ " " ++ v) ++ " " ++ "///<" ++ " " ++ d := by simp [String.append_assoc]
        rw [hno4]
        dsimp only
        rw [hstr, hhit]
        dsimp only
        rw [htsB2, trimAscii_space_doc d hd_trim]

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
      simp only [List.map_cons, parseMetaEnumLines, he.1, ihe hes, bind, Except.bind]
  | cons d ds ihd =>
    have hd := hdirs d List.mem_cons_self
    have hds : ∀ x ∈ ds,
        parseMetaEnumLine (prettyMetaDir x) = .ok (.inl x) ∧ CanonicalLine (prettyMetaDir x) :=
      fun x hx => hdirs x (List.mem_cons_of_mem d hx)
    simp only [List.map_cons, List.cons_append, parseMetaEnumLines, hd.1, ihd hds, bind,
      Except.bind]

end LeanQbe.T.Examples.Xed.Spec.MetaEnumParser
