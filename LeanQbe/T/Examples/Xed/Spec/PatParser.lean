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
public import LeanQbe.T.Examples.Xed.Spec.ActionParser

/-!
# Intel XED Pattern & Spine Parsers (`PatParser.lean`)

Total recursive-descent parsers, pretty-printers, duplicate-block merges,
well-formedness predicates, and structural lossless round-trip theorems
(`parse (pretty ast) = .ok ast`, `<= std3`) for:
- `all-dec-spine.txt` (`NtDef`)
- `all-dec-patterns.txt` (`List NtDef`)
- `all-enc-dec-patterns.txt` (`List NtDef`)
- `all-enc-patterns.txt` (`List PatItem`, `List NtDef`, `List SeqDef`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.PatParser

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaParser2
open LeanQbe.T.Examples.Xed.Spec.PatTokParser
open LeanQbe.T.Examples.Xed.Spec.ActionParser

-- ============================================================================
-- 1. Rule, Nonterminal, Sequence & Pattern File Parsers
-- ============================================================================

/-- Parse a single rule line (`|` for decode/enc-dec, `->` for encode). -/
@[expose] public def parseRule (isEnc : Bool) (line : String) : Except String Rule := do
  let sep := if isEnc then "->" else "|"
  match splitFirstStr sep line with
  | none => .error s!"missing '{sep}' in pattern rule: {line}"
  | some (lhsS, rhsS) =>
    let lhs ← (tokSplit lhsS).mapM parsePatTok
    let rhs ← (tokSplit rhsS).mapM parseAction
    if isEnc then .ok (.enc lhs rhs) else .ok (.dec lhs rhs)

/-- Pretty-print a rule canonically (`trimAscii s = s`, no trailing spaces). -/
@[expose] public def prettyRule : Rule → String
  | .dec lhs rhs =>
    let l := joinWith " " (lhs.map prettyPatTok)
    let r := joinWith " " (rhs.map prettyAction)
    (if lhs.isEmpty then "" else l ++ " ") ++ "|" ++ (if rhs.isEmpty then "" else " " ++ r)
  | .enc lhs rhs =>
    let l := joinWith " " (lhs.map prettyPatTok)
    let r := joinWith " " (rhs.map prettyAction)
    (if lhs.isEmpty then "" else l ++ " ") ++ "->" ++ (if rhs.isEmpty then "" else " " ++ r)

/-- Parse a `[RetType] Name()::` header line. -/
@[expose] public def parsePatHeader (line : String) :
    Except String (Option String × String) :=
  match stripSuffixStr "()::" line with
  | none => .error s!"invalid nonterminal header: {line}"
  | some pfx =>
    match tokSplit pfx with
    | [nm] =>
      if nm.isEmpty then .error s!"empty NT name: {line}" else .ok (none, nm)
    | [rt, nm] =>
      if rt.isEmpty || nm.isEmpty then .error s!"empty RT/NT name: {line}"
      else .ok (some rt, nm)
    | _ => .error s!"unexpected tokens in NT header: {line}"

/-- Pretty-print an `NtDef` header line. -/
@[expose] public def prettyPatHeader (nt : NtDef) : String :=
  match nt.retType with
  | none => nt.name ++ "()::"
  | some rt => rt ++ " " ++ nt.name ++ "()::"

/-- Check whether a preprocessed line starts an NT (`...()::`) or `SEQUENCE` block. -/
@[expose] public def isPatBlockStart (line : String) : Bool :=
  endsWithStr line "()::" || startsWithStr line "SEQUENCE "

/-- Collect contiguous body lines before the next NT or `SEQUENCE` block header. -/
@[expose] public def collectPatBody : List String → List String × List String
  | [] => ([], [])
  | l :: ls =>
    if isPatBlockStart l then ([], l :: ls)
    else
      let (body, rest) := collectPatBody ls
      (l :: body, rest)

/-- Parse a single `SEQUENCE` item body line (one token per line). -/
@[expose] public def parseSeqItem (line : String) : Except String String :=
  match tokSplit line with
  | [tok] => .ok tok
  | _ => .error s!"expected single token in SEQUENCE body, got: {line}"

/-- Parse preprocessed pattern lines into `List PatItem`. -/
@[expose] public def parsePatLines (isEnc : Bool) : List String → Except String (List PatItem)
  | [] => .ok []
  | hdr :: ls =>
    if endsWithStr hdr "()::" then do
      let (rt, nm) ← parsePatHeader hdr
      let pair := collectPatBody ls
      let rules ← parseLineList (parseRule isEnc) pair.1
      let more ← parsePatLines isEnc pair.2
      .ok (.nt ⟨rt, nm, isEnc, rules⟩ :: more)
    else if startsWithStr hdr "SEQUENCE " then do
      match stripPrefixStr "SEQUENCE " hdr with
      | none => .error s!"invalid SEQUENCE header: {hdr}"
      | some rest =>
        match tokSplit rest with
        | [nm] =>
          if nm.isEmpty then .error s!"empty SEQUENCE name: {hdr}"
          else
            let pair := collectPatBody ls
            let items ← parseLineList parseSeqItem pair.1
            let more ← parsePatLines isEnc pair.2
            .ok (.seq ⟨nm, items⟩ :: more)
        | _ => .error s!"invalid SEQUENCE header tokens: {hdr}"
    else .error s!"pattern line outside NT/SEQUENCE block: {hdr}"
termination_by lines => lines.length
decreasing_by
  all_goals
    have hle : (collectPatBody ls).2.length ≤ ls.length := by
      induction ls with
      | nil => simp [collectPatBody]
      | cons x xs ih =>
        simp only [collectPatBody]
        split
        · simp
        · simp; omega
    simp only [List.length_cons]
    omega

/-- Parse a pattern/spine/encoder-pattern text file into `List PatItem`. -/
@[expose] public def parsePatItems (isEnc : Bool) (s : String) : Except String (List PatItem) :=
  parsePatLines isEnc (preprocessString false s)

/-- Parse a pattern/spine/encoder-pattern raw UTF-8 byte buffer into `List PatItem`. -/
@[expose] public def parsePatItemsBytes (isEnc : Bool) (raw : ByteArray) :
    Except String (List PatItem) := do
  parsePatLines isEnc (← preprocessBytes false raw)

/-- Pretty-print a `PatItem` block as lines. -/
@[expose] public def prettyPatItemLines : PatItem → List String
  | .nt d => prettyPatHeader d :: d.rules.map prettyRule
  | .seq d => ("SEQUENCE " ++ d.name) :: d.items

/-- Pretty-print `List PatItem` canonically with one line per header/rule/item. -/
@[expose] public def prettyPatItems (items : List PatItem) : String :=
  joinWith "\n" (items.flatMap prettyPatItemLines)

/-- Extract `NtDef` items in order without merging duplicates. -/
@[expose] public def extractNtDefs (items : List PatItem) : List NtDef :=
  items.filterMap fun | .nt d => some d | .seq _ => none

/-- Extract `SeqDef` items in order without merging duplicates. -/
@[expose] public def extractSeqDefs (items : List PatItem) : List SeqDef :=
  items.filterMap fun | .seq d => some d | .nt _ => none

@[expose] public def insertMergeNt (acc : List NtDef) (d : NtDef) : List NtDef :=
  match acc with
  | [] => [d]
  | x :: xs =>
    if x.name == d.name then
      { x with
        retType := x.retType.orElse (fun () => d.retType)
        rules := x.rules ++ d.rules } :: xs
    else x :: insertMergeNt xs d

/-- Merge repeated `NT()::` blocks in upstream XED pattern files by concatenating rules. -/
@[expose] public def mergeNts (nts : List NtDef) : List NtDef :=
  nts.foldl insertMergeNt []

@[expose] public def insertMergeSeq (acc : List SeqDef) (d : SeqDef) : List SeqDef :=
  match acc with
  | [] => [d]
  | x :: xs =>
    if x.name == d.name then d :: xs else x :: insertMergeSeq xs d

/-- Merge repeated `SEQUENCE` blocks by last-wins overwrite (matching XED `enc` generator). -/
@[expose] public def mergeSeqs (seqs : List SeqDef) : List SeqDef :=
  seqs.foldl insertMergeSeq []

/-- Parse and merge nonterminals from a decode/enc-dec pattern file (`Array NtDef`). -/
@[expose] public def parseDecNtsBytes (raw : ByteArray) : Except String (Array NtDef) := do
  let items ← parsePatItemsBytes false raw
  .ok (mergeNts (extractNtDefs items)).toArray

/-- Parse and merge nonterminals + `SEQUENCE`s from `all-enc-patterns.txt`. -/
@[expose] public def parseEncPatternsBytes (raw : ByteArray) :
    Except String (Array NtDef × Array SeqDef) := do
  let items ← parsePatItemsBytes true raw
  .ok ((mergeNts (extractNtDefs items)).toArray, (mergeSeqs (extractSeqDefs items)).toArray)

-- ============================================================================
-- 2. Well-Formedness Predicates & Lossless Round-Trip Proofs (`<= std3`)
-- ============================================================================

@[expose] public def RuleWf (isEnc : Bool) : Rule → Prop
  | .dec lhs rhs =>
    isEnc = false ∧
    (∀ t ∈ lhs, PatTokWf t) ∧ (∀ a ∈ rhs, ActionWf a) ∧
    (∀ nm, lhs.head? = some (.macro nm) → nm ≠ "SEQUENCE")
  | .enc lhs rhs =>
    isEnc = true ∧
    (∀ t ∈ lhs, PatTokWf t) ∧ (∀ a ∈ rhs, ActionWf a) ∧
    (∀ nm, lhs.head? = some (.macro nm) → nm ≠ "SEQUENCE")

@[expose] public def NtDefWf (isEnc : Bool) (d : NtDef) : Prop :=
  d.isEnc = isEnc ∧
  SafePlainTok d.name ∧ '(' ∉ d.name.toList ∧ ')' ∉ d.name.toList ∧
  (∀ rt, d.retType = some rt → SafePlainTok rt ∧ rt ≠ "SEQUENCE") ∧
  ∀ r ∈ d.rules, RuleWf isEnc r

@[expose] public def SeqDefWf (d : SeqDef) : Prop :=
  SafePlainTok d.name ∧
  ∀ it ∈ d.items, SafePlainTok it

@[expose] public def PatItemWf (isEnc : Bool) : PatItem → Prop
  | .nt d => NtDefWf isEnc d
  | .seq d => SeqDefWf d

private theorem tokSplitChars_append_space (cur cs : List Char) :
    tokSplitChars cur (cs ++ [' ']) = tokSplitChars cur cs := by
  induction cs generalizing cur with
  | nil =>
    simp only [List.nil_append, tokSplitChars, show isAsciiWs ' ' = true by decide, ↓reduceIte]
    cases h : cur.isEmpty <;> simp
  | cons c cs ih =>
    simp only [List.cons_append, tokSplitChars]
    cases hw : isAsciiWs c with
    | true =>
      simp only [↓reduceIte]
      cases h : cur.isEmpty <;> simp [ih []]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (c :: cur)

private theorem tokSplit_append_space (s : String) : tokSplit (s ++ " ") = tokSplit s := by
  unfold tokSplit
  rw [String.toList_append, show (" " : String).toList = [' '] by decide]
  exact tokSplitChars_append_space [] s.toList

private theorem tokSplit_cons_space (s : String) : tokSplit (" " ++ s) = tokSplit s := by
  unfold tokSplit
  rw [String.toList_append, show (" " : String).toList = [' '] by decide, List.singleton_append]
  rfl

private theorem list_mapM_except_ok {α β : Type} (f : α → Except String β) (g : α → β)
    (xs : List α) (h : ∀ x ∈ xs, f x = .ok (g x)) :
    xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [List.mapM_cons, hx, hxs, bind, Except.bind, pure, Except.pure]

private theorem list_mapM_ok_id {α : Type} (f : α → Except String α)
    (xs : List α) (h : ∀ x ∈ xs, f x = .ok x) :
    xs.mapM f = .ok xs := by
  simpa using list_mapM_except_ok f id xs h

private theorem joinSpace_no_chars (xs : List String) (c : Char) (hc : c ≠ ' ')
    (hxs : ∀ x ∈ xs, c ∉ x.toList) : c ∉ (joinWith " " xs).toList := by
  induction xs with
  | nil => simp [joinWith]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [joinWith]
      exact hxs x List.mem_cons_self
    | cons y ys =>
      have hx := hxs x List.mem_cons_self
      have hrest := ih (fun z hz => hxs z (List.mem_cons_of_mem x hz))
      intro hm
      have h1 : joinWith " " (x :: y :: ys) = x ++ " " ++ joinWith " " (y :: ys) := rfl
      rw [h1, String.toList_append, String.toList_append, List.mem_append, List.mem_append] at hm
      rcases hm with (h | h) | h
      · exact hx h
      · simp only [show (" " : String).toList = [' '] by decide, List.mem_singleton] at h
        exact hc h
      · exact hrest h

private theorem head?_append_left {α : Type} :
    ∀ {xs ys : List α}, xs ≠ [] → (xs ++ ys).head? = xs.head?
  | [], _, h => False.elim (h rfl)
  | _ :: _, _, _ => rfl

private theorem getLast?_append_right {α : Type} (xs : List α) {ys : List α} (hy : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  rw [List.getLast?_append]
  cases hys : ys with
  | nil => exact False.elim (hy hys)
  | cons a as => simp [List.getLast?_cons]

private theorem joinSpace_ne_nil : ∀ (zs : List String), zs ≠ [] → (∀ z ∈ zs, z ≠ "") →
    (joinWith " " zs).toList ≠ []
  | [], h, _ => False.elim (h rfl)
  | [z], _, hz => fun e => by
    simp only [joinWith] at e
    exact hz z List.mem_cons_self (by rw [← String.ofList_toList (s := z), e])
  | z :: z2 :: zs, _, hz => fun e => by
    have h1 : joinWith " " (z :: z2 :: zs) = z ++ " " ++ joinWith " " (z2 :: zs) := rfl
    rw [h1, String.toList_append, String.toList_append] at e
    have hnil := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1).1
    exact hz z List.mem_cons_self (by rw [← String.ofList_toList (s := z), hnil])

private theorem joinSpace_getLast : ∀ (xs : List String), xs ≠ [] → (∀ x ∈ xs, SafeTok x) →
    ∀ d, (joinWith " " xs).toList.getLast? = some d → isAsciiWs d = false ∧ d ≠ '\\'
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [x], _, hxs, d, hd => by
    have hm := List.mem_of_getLast? hd
    exact ⟨(hxs x List.mem_cons_self).1.2 d hm, fun e => (hxs x List.mem_cons_self).2.2 (e ▸ hm)⟩
  | x :: y :: ys, _, hxs, d, hd => by
    have h1 : joinWith " " (x :: y :: ys) = x ++ " " ++ joinWith " " (y :: ys) := rfl
    rw [h1, String.toList_append, String.toList_append] at hd
    have hne_j := joinSpace_ne_nil (y :: ys) (by simp)
      (fun z hz => (hxs z (List.mem_cons_of_mem x hz)).1.1)
    rw [getLast?_append_right _ hne_j] at hd
    exact joinSpace_getLast (y :: ys) (by simp) (fun z hz => hxs z (List.mem_cons_of_mem x hz)) d hd

private theorem joinSpace_bounds {xs : List String} (hne : xs ≠ [])
    (hxs : ∀ x ∈ xs, SafeTok x) :
    '#' ∉ (joinWith " " xs).toList ∧ '\n' ∉ (joinWith " " xs).toList ∧
    '\r' ∉ (joinWith " " xs).toList ∧
    (∀ c, (joinWith " " xs).toList.head? = some c → isAsciiWs c = false) ∧
    (∀ d, (joinWith " " xs).toList.getLast? = some d → isAsciiWs d = false ∧ d ≠ '\\') := by
  have hnl : ∀ x ∈ xs, '\n' ∉ x.toList := fun x hx h => by
    have := (hxs x hx).1.2 '\n' h; revert this; decide
  have hcr : ∀ x ∈ xs, '\r' ∉ x.toList := fun x hx h => by
    have := (hxs x hx).1.2 '\r' h; revert this; decide
  refine ⟨joinSpace_no_chars xs '#' (by decide) (fun x hx => (hxs x hx).2.1),
    joinSpace_no_chars xs '\n' (by decide) hnl,
    joinSpace_no_chars xs '\r' (by decide) hcr, ?_, joinSpace_getLast xs hne hxs⟩
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    cases xs with
    | nil =>
      intro c hc
      exact (hxs x List.mem_cons_self).1.2 c (List.mem_of_head? hc)
    | cons y ys =>
      intro c hc
      have h1 : joinWith " " (x :: y :: ys) = x ++ " " ++ joinWith " " (y :: ys) := rfl
      rw [h1, String.toList_append, String.toList_append, List.append_assoc] at hc
      have hx_ne : x.toList ≠ [] := fun e =>
        (hxs x List.mem_cons_self).1.1 (by rw [← String.ofList_toList (s := x), e])
      rw [head?_append_left hx_ne] at hc
      exact (hxs x List.mem_cons_self).1.2 c (List.mem_of_head? hc)

private theorem endsWithStr_coloncolon_false_of_last_ne {s : String} {c : Char}
    (hlast : s.toList.getLast? = some c) (hne : c ≠ ':') :
    endsWithStr s "::" = false := by
  unfold endsWithStr; apply beq_false_of_ne; intro htake
  cases hsl : s.toList with
  | nil => rw [hsl] at hlast; cases hlast
  | cons x xs =>
    cases hrev : (x :: xs).reverse with
    | nil => have := congrArg List.reverse hrev; simp at this
    | cons d ds =>
      have hg : s.toList.getLast? = some d := by
        rw [hsl, List.getLast?_eq_head?_reverse, hrev]; rfl
      rw [hlast] at hg; injection hg with eq
      rw [hsl, hrev, ← eq] at htake
      have hh := congrArg List.head? htake; simp at hh; exact hne hh

private theorem endsWithStr_space_tail_coloncolon (pre j : String)
    (hj_ne : j.toList ≠ []) (hj_cc : endsWithStr j "::" = false) :
    endsWithStr (pre ++ " " ++ j) "::" = false := by
  cases hrev : j.toList.reverse with
  | nil => exact False.elim (hj_ne (by have := congrArg List.reverse hrev; simpa using this))
  | cons d ds =>
    cases ds with
    | nil =>
      unfold endsWithStr; apply beq_false_of_ne; intro htake
      have hjl : j.toList = [d] := by have := congrArg List.reverse hrev; simpa using this
      have hl : (pre ++ " " ++ j).toList.reverse = d :: ' ' :: pre.toList.reverse := by
        simp only [String.toList_append, List.reverse_append, hjl,
          show (" " : String).toList = [' '] by decide, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append, List.append_assoc]; rfl
      rw [hl, show ("::" : String).toList.reverse = [':', ':'] by decide] at htake
      injection htake with _ h2; injection h2 with hsp; cases hsp
    | cons d2 ds2 =>
      unfold endsWithStr at hj_cc ⊢
      rw [String.toList_append, List.reverse_append, hrev]
      have hlen2 : ("::" : String).toList.length = 2 := by decide
      rw [hlen2, List.take_append_of_le_length (by simp), ← hrev]
      exact hj_cc

private theorem endsWithStr_joinSpace_coloncolon :
    ∀ (xs : List String), xs ≠ [] →
      (∀ x ∈ xs, SafeTok x ∧ endsWithStr x "::" = false) →
      endsWithStr (joinWith " " xs) "::" = false
  | [], hne, _ => False.elim (hne rfl)
  | [x], _, hx => (hx x List.mem_cons_self).2
  | x :: y :: ys, _, hx => by
    have hrest := endsWithStr_joinSpace_coloncolon (y :: ys) (by simp)
      (fun z hz => hx z (List.mem_cons_of_mem x hz))
    have h1 : joinWith " " (x :: y :: ys) = x ++ " " ++ joinWith " " (y :: ys) := rfl
    rw [h1]
    have hne_tail := joinSpace_ne_nil (y :: ys) (by simp)
      (fun z hz => (hx z (List.mem_cons_of_mem x hz)).1.1.1)
    exact endsWithStr_space_tail_coloncolon x (joinWith " " (y :: ys)) hne_tail hrest

private theorem endsWithStr_parens_coloncolon_false {s : String}
    (h : endsWithStr s "::" = false) : endsWithStr s "()::" = false := by
  unfold endsWithStr at h ⊢
  apply beq_false_of_ne; intro htake
  have h2 : s.toList.reverse.take 2 = [':', ':'] := by
    have := congrArg (List.take 2) htake
    rw [List.take_take] at this
    simpa [show ("()::" : String).toList.reverse = [':', ':', ')', '('] by decide] using this
  have hlen2 : ("::" : String).toList.length = 2 := by decide
  have hbeq :
      (s.toList.reverse.take ("::" : String).toList.length == "::".toList.reverse) = true := by
    rw [hlen2, h2]; decide
  rw [hbeq] at h; cases h

private theorem list_eq_prefix_of_no_sep {α : Type} (sep : α) :
    ∀ (a b r1 r2 : List α), sep ∉ a → sep ∉ b →
      a ++ sep :: r1 = b ++ sep :: r2 → a = b
  | [], [], _, _, _, _, _ => rfl
  | [], d :: _, _, _, _, hb, h => by
    injection h with heq; exact False.elim (hb (heq ▸ List.mem_cons_self))
  | c :: _, [], _, _, ha, _, h => by
    injection h with heq; exact False.elim (ha (heq.symm ▸ List.mem_cons_self))
  | c :: cs, d :: ds, r1, r2, ha, hb, h => by
    injection h with hc hrest
    have hcs := list_eq_prefix_of_no_sep sep cs ds r1 r2
      (fun m => ha (List.mem_cons_of_mem c m)) (fun m => hb (List.mem_cons_of_mem d m)) hrest
    rw [hc, hcs]

private theorem startsWith_space_word_eq {x rest word : String}
    (hx : ' ' ∉ x.toList) (hw : ' ' ∉ word.toList)
    (hs : startsWithStr (x ++ " " ++ rest) (word ++ " ") = true) : x = word := by
  unfold startsWithStr at hs
  have htake := beq_iff_eq.mp hs
  have hlen : (x ++ " " ++ rest).toList =
      ((x ++ " " ++ rest).toList.take (word ++ " ").toList.length) ++
        ((x ++ " " ++ rest).toList.drop (word ++ " ").toList.length) :=
    (List.take_append_drop _ _).symm
  rw [htake] at hlen
  simp only [String.toList_append, show (" " : String).toList = [' '] by decide,
    List.append_assoc, List.singleton_append] at hlen
  have hlist := list_eq_prefix_of_no_sep ' ' x.toList word.toList rest.toList _ hx hw hlen
  rw [← String.ofList_toList (s := x), ← String.ofList_toList (s := word), hlist]

private theorem patTok_ne_sequence {t : PatTok} (ht : PatTokWf t)
    (hseq : ∀ nm, t = .macro nm → nm ≠ "SEQUENCE") : prettyPatTok t ≠ "SEQUENCE" := by
  match t, ht with
  | .bits bs, _ =>
    intro h
    have hm : '0' ∈ (prettyBitVals bs).toList := by
      unfold prettyBitVals; rw [String.toList_append]; simp
    have h' : prettyBitVals bs = "SEQUENCE" := h
    rw [h'] at hm; revert hm; decide
  | .capture f bs, _ =>
    intro h
    have hm : '[' ∈ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append]; simp
    have h' : f ++ "[" ++ prettyBitVals bs ++ "]" = "SEQUENCE" := h
    rw [h'] at hm; revert hm; decide
  | .range f lo hi, _ =>
    intro h
    have hm : '[' ∈ (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append, String.toList_append]
      simp
    have h' : f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]" = "SEQUENCE" := h
    rw [h'] at hm; revert hm; decide
  | .guard f op gv, _ =>
    intro h
    have hm : '=' ∈ (f ++ prettyGuardOp op ++ prettyGuardVal gv).toList := by
      rw [String.toList_append, String.toList_append]
      cases op <;> simp [prettyGuardOp]
    have h' : f ++ prettyGuardOp op ++ prettyGuardVal gv = "SEQUENCE" := h
    rw [h'] at hm; revert hm; decide
  | .captureEq f bs op gv, _ =>
    intro h
    have hm : '=' ∈ (f ++ "[" ++ prettyBitVals bs ++ "]" ++
        prettyGuardOp op ++ prettyGuardVal gv).toList := by
      rw [String.toList_append, String.toList_append]
      cases op <;> simp [prettyGuardOp]
    have h' : f ++ "[" ++ prettyBitVals bs ++ "]" ++
        prettyGuardOp op ++ prettyGuardVal gv = "SEQUENCE" := h
    rw [h'] at hm; revert hm; decide
  | .ntCall nm arg, _ =>
    intro h
    have hm : '(' ∈ (prettyNtCall nm arg).toList := by
      unfold prettyNtCall; rw [String.toList_append]; simp
    have h' : prettyNtCall nm arg = "SEQUENCE" := h
    rw [h'] at hm; revert hm; decide
  | .otherwise, _ | .reset, _ | .encDelete, _ => decide
  | .macro nm, _ => exact hseq nm rfl

private theorem startsWith_seq_false_of_rule (lhs : List PatTok) (tail : String)
    (hlhs : ∀ t ∈ lhs, PatTokWf t)
    (hseq : ∀ nm, lhs.head? = some (.macro nm) → nm ≠ "SEQUENCE")
    (htail : tail.toList.head? = some '|' ∨ tail.toList.head? = some '-') :
    startsWithStr ((if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ") ++ tail)
      "SEQUENCE " = false := by
  cases lhs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, String.empty_append]
    unfold startsWithStr; apply beq_false_of_ne; intro htake
    have hhd := congrArg List.head? htake
    rw [List.head?_take, show ("SEQUENCE " : String).toList.length = 9 by decide] at hhd
    simp only [Nat.reduceEqDiff, ↓reduceIte,
      show ("SEQUENCE " : String).toList = ['S','E','Q','U','E','N','C','E',' '] by decide,
      List.head?_cons] at hhd
    rcases htail with h | h <;> rw [h] at hhd <;> cases hhd
  | cons t ts =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have ht_wf := hlhs t List.mem_cons_self
    have ht_safe := (patStrOk_patTok t ht_wf).1
    have ht_nosp : ' ' ∉ (prettyPatTok t).toList := fun hm => by
      have := ht_safe.1.2 ' ' hm; revert this; decide
    have hne_t := patTok_ne_sequence ht_wf (fun nm heq => hseq nm (by simp [heq]))
    have hstr : (joinWith " " ((t :: ts).map prettyPatTok) ++ " ") ++ tail =
        prettyPatTok t ++ " " ++
          (match ts with
           | [] => tail
           | u :: us => joinWith " " ((u :: us).map prettyPatTok) ++ " " ++ tail) := by
      cases ts with
      | nil => simp [joinWith]
      | cons t2 ts2 =>
        have h1 : joinWith " " (prettyPatTok t :: prettyPatTok t2 :: List.map prettyPatTok ts2) =
            prettyPatTok t ++ " " ++
              joinWith " " (prettyPatTok t2 :: List.map prettyPatTok ts2) := rfl
        simp only [List.map_cons]
        rw [h1]; simp only [String.append_assoc]
    apply Bool.eq_false_iff.mpr; intro hs
    rw [hstr] at hs
    rw [show ("SEQUENCE " : String) = "SEQUENCE" ++ " " by decide] at hs
    exact hne_t (startsWith_space_word_eq ht_nosp (by decide) hs)

private theorem splitFirstStr_arrow_hit (a b : String) (ha : '>' ∉ a.toList) :
    splitFirstStr "->" (a ++ "->" ++ b) = some (a, b) := by
  unfold splitFirstStr
  have he : ("->" : String).isEmpty = false := by decide
  rw [he]; simp only [Bool.false_eq_true, ↓reduceIte,
    show ("->" : String).toList = ['-', '>'] by decide]
  have hl : (a ++ "->" ++ b).toList = a.toList ++ ['-', '>'] ++ b.toList := by
    simp only [String.toList_append, show ("->" : String).toList = ['-', '>'] by decide]
  rw [hl]
  suffices splitFirstChars ['-', '>'] [] (a.toList ++ ['-', '>'] ++ b.toList) =
      some (String.ofList a.toList, String.ofList b.toList) by
    simpa [String.ofList_toList] using this
  apply splitFirstChars_hit_exact ['-', '>'] a.toList b.toList (by simp)
  intro i hi heq
  rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt hi)] at heq
  cases hdrop : a.toList.drop i with
  | nil =>
    exfalso
    have hlen := congrArg List.length hdrop
    rw [List.length_drop, List.length_nil] at hlen
    omega
  | cons c cs =>
    rw [hdrop] at heq
    cases cs with
    | nil =>
      simp only [List.singleton_append] at heq
      injection heq with _ h2; injection h2 with hgt; cases hgt
    | cons d ds =>
      simp only [List.cons_append] at heq
      injection heq with _ h2; injection h2 with hgt
      have hd_mem : d ∈ a.toList := List.mem_of_mem_drop (by rw [hdrop]; simp)
      exact ha (hgt ▸ hd_mem)

private theorem tokSplit_join_lhs_rhs (xs : List String) (hxs : ∀ x ∈ xs, SafeTok x) :
    tokSplit (if xs.isEmpty then "" else joinWith " " xs ++ " ") = xs ∧
    tokSplit (if xs.isEmpty then "" else " " ++ joinWith " " xs) = xs := by
  cases xs with
  | nil => simp [tokSplit, tokSplitChars]
  | cons y ys =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hcanon : ∀ s ∈ (y :: ys), CanonicalTok s := fun s hs => (hxs s hs).1
    refine ⟨?_, ?_⟩
    · rw [tokSplit_append_space, tokSplit_join_canonical (y :: ys) hcanon]
    · rw [tokSplit_cons_space, tokSplit_join_canonical (y :: ys) hcanon]

private theorem rule_line_props (lhs : List PatTok) (rhs : List Action) (sep : String)
    (hsep_c : sep = "|" ∨ sep = "->")
    (hlhs : ∀ t ∈ lhs, PatTokWf t) (hrhs : ∀ a ∈ rhs, ActionWf a)
    (hseq : ∀ nm, lhs.head? = some (.macro nm) → nm ≠ "SEQUENCE") :
    let line := (if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ") ++
      sep ++ (if rhs.isEmpty then "" else " " ++ joinWith " " (rhs.map prettyAction))
    CanonicalLine line ∧ isPatBlockStart line = false := by
  intro line
  have hl_safe : ∀ s ∈ lhs.map prettyPatTok, SafeTok s ∧ '|' ∉ s.toList ∧ '>' ∉ s.toList := by
    intro s hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; exact patStrOk_patTok t (hlhs t ht)
  have hr_safe : ∀ s ∈ rhs.map prettyAction, SafeTok s ∧ '|' ∉ s.toList ∧ '>' ∉ s.toList := by
    intro s hs; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs; exact patStrOk_action a (hrhs a ha)
  have hl_bounds :
      '#' ∉ (if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ").toList ∧
      '\n' ∉ (if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ").toList ∧
      '\r' ∉ (if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ").toList ∧
      ∀ c, (if lhs.isEmpty then "" else
          joinWith " " (lhs.map prettyPatTok) ++ " ").toList.head? = some c →
        isAsciiWs c = false := by
    cases lhs with
    | nil => simp
    | cons t ts =>
      have hjb := joinSpace_bounds (xs := (t :: ts).map prettyPatTok) (by simp)
        (fun s hs => (hl_safe s hs).1)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, String.toList_append,
        List.mem_append, show (" " : String).toList = [' '] by decide, List.mem_singleton, not_or]
      refine ⟨⟨hjb.1, by decide⟩, ⟨hjb.2.1, by decide⟩, ⟨hjb.2.2.1, by decide⟩, fun c hc => ?_⟩
      cases hlt : (joinWith " " ((t :: ts).map prettyPatTok)).toList with
      | nil =>
        exfalso
        exact joinSpace_ne_nil ((t :: ts).map prettyPatTok) (by simp)
          (fun s hs => (hl_safe s hs).1.1.1) hlt
      | cons x xs =>
        rw [hlt, List.cons_append, List.head?_cons] at hc
        exact hjb.2.2.2.1 c (by rw [hlt]; exact hc)
  have hsep_b : sep ≠ "" ∧ '#' ∉ sep.toList ∧ '\n' ∉ sep.toList ∧ '\r' ∉ sep.toList ∧
      (∀ c, sep.toList.head? = some c → isAsciiWs c = false) ∧
      (∀ d, sep.toList.getLast? = some d → isAsciiWs d = false ∧ d ≠ '\\') ∧
      (sep.toList.head? = some '|' ∨ sep.toList.head? = some '-') ∧
      (sep.toList.getLast? = some '|' ∨ sep.toList.getLast? = some '>') := by
    rcases hsep_c with rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  have hr_bounds :
      '#' ∉ (if rhs.isEmpty then "" else " " ++ joinWith " " (rhs.map prettyAction)).toList ∧
      '\n' ∉ (if rhs.isEmpty then "" else " " ++ joinWith " " (rhs.map prettyAction)).toList ∧
      '\r' ∉ (if rhs.isEmpty then "" else " " ++ joinWith " " (rhs.map prettyAction)).toList ∧
      (∀ d, (if rhs.isEmpty then "" else
          " " ++ joinWith " " (rhs.map prettyAction)).toList.getLast? = some d →
        isAsciiWs d = false ∧ d ≠ '\\') := by
    cases rhs with
    | nil => simp
    | cons a as =>
      have hjb := joinSpace_bounds (xs := (a :: as).map prettyAction) (by simp)
        (fun s hs => (hr_safe s hs).1)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, String.toList_append,
        List.mem_append, show (" " : String).toList = [' '] by decide, List.mem_singleton, not_or]
      refine ⟨⟨by decide, hjb.1⟩, ⟨by decide, hjb.2.1⟩, ⟨by decide, hjb.2.2.1⟩, fun d hd => ?_⟩
      have hne_j := joinSpace_ne_nil ((a :: as).map prettyAction) (by simp)
        (fun s hs => (hr_safe s hs).1.1.1)
      rw [getLast?_append_right _ hne_j] at hd
      exact hjb.2.2.2.2 d hd
  have hsep_ne : sep.toList ≠ [] := fun e => hsep_b.1 (by rw [← String.ofList_toList (s := sep), e])
  have hline_ne : line ≠ "" := by
    intro heq
    have hlen := congrArg (fun x : String => x.toList.length) heq
    simp only [line, String.toList_append, List.length_append, String.toList_empty,
      List.length_nil] at hlen
    have hsep_len : 0 < sep.toList.length := by
      cases hsl : sep.toList with
      | nil => exact False.elim (hsep_ne hsl)
      | cons _ _ => simp
    omega
  have hcanon : CanonicalLine line := by
    apply canonicalLine_of_bounds hline_ne
    · simp only [line, String.toList_append, List.mem_append, not_or]
      exact ⟨⟨hl_bounds.1, hsep_b.2.1⟩, hr_bounds.1⟩
    · simp only [line, String.toList_append, List.mem_append, not_or]
      exact ⟨⟨hl_bounds.2.1, hsep_b.2.2.1⟩, hr_bounds.2.1⟩
    · simp only [line, String.toList_append, List.mem_append, not_or]
      exact ⟨⟨hl_bounds.2.2.1, hsep_b.2.2.2.1⟩, hr_bounds.2.2.1⟩
    · intro c hc
      dsimp only [line] at hc
      rw [String.toList_append, String.toList_append, List.append_assoc] at hc
      cases lhs with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, String.toList_empty, List.nil_append] at hc
        rw [head?_append_left hsep_ne] at hc
        exact hsep_b.2.2.2.2.1 c hc
      | cons t ts =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hc
        have hne_l : (joinWith " " ((t :: ts).map prettyPatTok) ++ " ").toList ≠ [] := by
          rw [String.toList_append]; simp
        rw [head?_append_left hne_l] at hc
        exact hl_bounds.2.2.2 c hc
    · intro d hd
      dsimp only [line] at hd
      rw [String.toList_append, String.toList_append] at hd
      cases rhs with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, String.toList_empty, List.append_nil] at hd
        rw [getLast?_append_right _ hsep_ne] at hd
        exact hsep_b.2.2.2.2.2.1 d hd
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hd
        have hne_r : (" " ++ joinWith " " ((a :: as).map prettyAction)).toList ≠ [] := by
          rw [String.toList_append]; simp
        rw [getLast?_append_right _ hne_r] at hd
        exact hr_bounds.2.2.2 d hd
  have hnot_cc : endsWithStr line "::" = false := by
    cases rhs with
    | nil =>
      dsimp only [line]
      simp only [List.isEmpty_nil, ↓reduceIte]
      have hgl : ((if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ") ++
          sep ++ "").toList.getLast? = sep.toList.getLast? := by
        rw [String.append_empty, String.toList_append, getLast?_append_right _ hsep_ne]
      rcases hsep_b.2.2.2.2.2.2.2 with h | h
      · exact endsWithStr_coloncolon_false_of_last_ne (hgl.trans h) (by decide)
      · exact endsWithStr_coloncolon_false_of_last_ne (hgl.trans h) (by decide)
    | cons a as =>
      have hr_cc : ∀ s ∈ ((a :: as).map prettyAction), SafeTok s ∧ endsWithStr s "::" = false := by
        intro s hs; obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hs
        exact ⟨(patStrOk_action ac (hrhs ac hac)).1, action_not_endsWith_coloncolon (hrhs ac hac)⟩
      have hjs_cc := endsWithStr_joinSpace_coloncolon ((a :: as).map prettyAction) (by simp) hr_cc
      dsimp only [line]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have heq : (if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ") ++ sep ++
          (" " ++ joinWith " " ((a :: as).map prettyAction)) =
          ((if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ") ++ sep) ++
            " " ++ joinWith " " ((a :: as).map prettyAction) := by simp only [String.append_assoc]
      rw [heq]
      have hj_ne := joinSpace_ne_nil ((a :: as).map prettyAction) (by simp)
        (fun s hs => (hr_cc s hs).1.1.1)
      exact endsWithStr_space_tail_coloncolon _ _ hj_ne hjs_cc
  have hnot_nt : endsWithStr line "()::" = false := endsWithStr_parens_coloncolon_false hnot_cc
  have hnot_seq : startsWithStr line "SEQUENCE " = false := by
    have htail_hd :
        (sep ++ (if rhs.isEmpty then "" else
          " " ++ joinWith " " (rhs.map prettyAction))).toList.head? = some '|' ∨
        (sep ++ (if rhs.isEmpty then "" else
          " " ++ joinWith " " (rhs.map prettyAction))).toList.head? = some '-' := by
      rw [String.toList_append, head?_append_left hsep_ne]
      exact hsep_b.2.2.2.2.2.2.1
    simpa [line, String.append_assoc] using startsWith_seq_false_of_rule lhs
      (sep ++ if rhs.isEmpty then "" else " " ++ joinWith " " (rhs.map prettyAction))
      hlhs hseq htail_hd
  exact ⟨hcanon, by simp only [isPatBlockStart, hnot_nt, hnot_seq, Bool.or_self]⟩

private theorem parseRule_pretty (isEnc : Bool) (r : Rule) (hr : RuleWf isEnc r) :
    parseRule isEnc (prettyRule r) = .ok r ∧ CanonicalLine (prettyRule r) ∧
      isPatBlockStart (prettyRule r) = false := by
  match r with
  | .dec lhs rhs =>
    obtain ⟨rfl, hlhs, hrhs, hseq⟩ := hr
    have hc := rule_line_props lhs rhs "|" (Or.inl rfl) hlhs hrhs hseq
    refine ⟨?_, hc.1, hc.2⟩
    have hl_safe : ∀ s ∈ lhs.map prettyPatTok, SafeTok s := by
      intro s hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; exact (patStrOk_patTok t (hlhs t ht)).1
    have hr_safe : ∀ s ∈ rhs.map prettyAction, SafeTok s := by
      intro s hs; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs; exact (patStrOk_action a (hrhs a ha)).1
    have hnb_bar :
        '|' ∉ (if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ").toList := by
      cases lhs with
      | nil => simp
      | cons t ts =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, String.toList_append,
          List.mem_append, show (" " : String).toList = [' '] by decide, List.mem_singleton, not_or]
        refine ⟨joinSpace_no_chars _ '|' (by decide) ?_, by decide⟩
        intro s hs; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
        exact (patStrOk_patTok u (hlhs u hu)).2.1
    unfold prettyRule parseRule
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ("|" : String) = String.ofList ['|'] by decide,
      splitFirstStr_single_hit '|' _ _ hnb_bar]
    dsimp only
    have h_is_l : lhs.isEmpty = (lhs.map prettyPatTok).isEmpty := by cases lhs <;> rfl
    have h_is_r : rhs.isEmpty = (rhs.map prettyAction).isEmpty := by cases rhs <;> rfl
    rw [h_is_l, h_is_r, (tokSplit_join_lhs_rhs _ hl_safe).1, (tokSplit_join_lhs_rhs _ hr_safe).2,
      List.mapM_map, List.mapM_map]
    rw [list_mapM_ok_id (parsePatTok ∘ prettyPatTok) lhs
        (fun t ht => parsePatTok_pretty t (hlhs t ht)),
      list_mapM_ok_id (parseAction ∘ prettyAction) rhs
        (fun a ha => parseAction_pretty a (hrhs a ha))]
    rfl
  | .enc lhs rhs =>
    obtain ⟨rfl, hlhs, hrhs, hseq⟩ := hr
    have hc := rule_line_props lhs rhs "->" (Or.inr rfl) hlhs hrhs hseq
    refine ⟨?_, hc.1, hc.2⟩
    have hl_safe : ∀ s ∈ lhs.map prettyPatTok, SafeTok s := by
      intro s hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; exact (patStrOk_patTok t (hlhs t ht)).1
    have hr_safe : ∀ s ∈ rhs.map prettyAction, SafeTok s := by
      intro s hs; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs; exact (patStrOk_action a (hrhs a ha)).1
    have hnb_gt :
        '>' ∉ (if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ").toList := by
      cases lhs with
      | nil => simp
      | cons t ts =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, String.toList_append,
          List.mem_append, show (" " : String).toList = [' '] by decide, List.mem_singleton, not_or]
        refine ⟨joinSpace_no_chars _ '>' (by decide) ?_, by decide⟩
        intro s hs; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
        exact (patStrOk_patTok u (hlhs u hu)).2.2
    unfold prettyRule parseRule
    simp only [↓reduceIte]
    rw [splitFirstStr_arrow_hit _ _ hnb_gt]
    dsimp only
    have h_is_l : lhs.isEmpty = (lhs.map prettyPatTok).isEmpty := by cases lhs <;> rfl
    have h_is_r : rhs.isEmpty = (rhs.map prettyAction).isEmpty := by cases rhs <;> rfl
    rw [h_is_l, h_is_r, (tokSplit_join_lhs_rhs _ hl_safe).1, (tokSplit_join_lhs_rhs _ hr_safe).2,
      List.mapM_map, List.mapM_map]
    rw [list_mapM_ok_id (parsePatTok ∘ prettyPatTok) lhs
        (fun t ht => parsePatTok_pretty t (hlhs t ht)),
      list_mapM_ok_id (parseAction ∘ prettyAction) rhs
        (fun a ha => parseAction_pretty a (hrhs a ha))]
    rfl

private theorem parsePatHeader_pretty (nt : NtDef) (hnt : NtDefWf nt.isEnc nt) :
    parsePatHeader (prettyPatHeader nt) = .ok (nt.retType, nt.name) ∧
    endsWithStr (prettyPatHeader nt) "()::" = true ∧
    CanonicalLine (prettyPatHeader nt) := by
  obtain ⟨_, hnm, _, _, hrt, _⟩ := hnt
  have hsuf : endsWithStr (prettyPatHeader nt) "()::" = true := by
    cases h : nt.retType <;> simp [prettyPatHeader, h, endsWithStr_eq]
  have hp : parsePatHeader (prettyPatHeader nt) = .ok (nt.retType, nt.name) := by
    cases h : nt.retType with
    | none =>
      simp only [prettyPatHeader, h, parsePatHeader, stripSuffixStr_eq]
      have hjoin : joinWith " " [nt.name] = nt.name := by unfold joinWith; simp
      have htok_nm : tokSplit nt.name = [nt.name] := by
        rw [← hjoin]
        exact tokSplit_join_canonical [nt.name] (fun s hs => by simp at hs; subst hs; exact hnm.1.1)
      rw [htok_nm]
      simp [String.isEmpty_eq_false_iff.mpr hnm.1.1.1]
    | some rt =>
      have hrt_wf := (hrt rt h).1
      simp only [prettyPatHeader, h, parsePatHeader]
      have h1 : rt ++ " " ++ nt.name ++ "()::" = (rt ++ " " ++ nt.name) ++ "()::" := rfl
      rw [h1, stripSuffixStr_eq]
      dsimp only
      have hjoin : rt ++ " " ++ nt.name = joinWith " " [rt, nt.name] := rfl
      rw [hjoin, tokSplit_join_canonical [rt, nt.name] (fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact hrt_wf.1.1
        · exact hnm.1.1)]
      simp [String.isEmpty_eq_false_iff.mpr hrt_wf.1.1.1,
        String.isEmpty_eq_false_iff.mpr hnm.1.1.1]
  have hcanon : CanonicalLine (prettyPatHeader nt) := by
    have hjb : ∀ (prefixStr : String), '#' ∉ prefixStr.toList → '\n' ∉ prefixStr.toList →
        '\r' ∉ prefixStr.toList →
        (∀ c, prefixStr.toList.head? = some c → isAsciiWs c = false) →
        CanonicalLine (prefixStr ++ "()::") := by
      intro p hh hn hr hhead
      apply canonicalLine_of_bounds (ne_empty_right (by decide))
      · rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨hh, by decide⟩
      · rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨hn, by decide⟩
      · rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨hr, by decide⟩
      · intro c hc
        rw [String.toList_append] at hc
        cases hp_l : p.toList with
        | nil => rw [hp_l] at hc; simp only [List.nil_append] at hc; revert c hc; decide
        | cons x xs =>
          rw [hp_l, List.cons_append, List.head?_cons] at hc
          exact hhead c (by rw [hp_l]; exact hc)
      · intro d hd
        rw [String.toList_append, List.getLast?_append] at hd
        have : ("()::" : String).toList.getLast? = some ':' := by decide
        rw [this] at hd; injection hd with eq; subst eq; decide
    cases h : nt.retType with
    | none =>
      simp only [prettyPatHeader, h]
      apply hjb nt.name hnm.1.2.1
      · intro hn; have := hnm.1.1.2 '\n' hn; revert this; decide
      · intro hr; have := hnm.1.1.2 '\r' hr; revert this; decide
      · intro c hc; exact hnm.1.1.2 c (List.mem_of_head? hc)
    | some rt =>
      have hrt_wf := (hrt rt h).1
      have hjb2 := joinSpace_bounds (xs := [rt, nt.name]) (by simp) (fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact hrt_wf.1
        · exact hnm.1)
      simp only [prettyPatHeader, h]
      have heq : rt ++ " " ++ nt.name ++ "()::" = joinWith " " [rt, nt.name] ++ "()::" := rfl
      rw [heq]
      exact hjb (joinWith " " [rt, nt.name]) hjb2.1 hjb2.2.1 hjb2.2.2.1 hjb2.2.2.2.1
  exact ⟨hp, hsuf, hcanon⟩

private theorem seqHeader_props (s : SeqDef) (hs : SeqDefWf s) :
    endsWithStr ("SEQUENCE " ++ s.name) "()::" = false ∧
    startsWithStr ("SEQUENCE " ++ s.name) "SEQUENCE " = true ∧
    stripPrefixStr "SEQUENCE " ("SEQUENCE " ++ s.name) = some s.name ∧
    tokSplit s.name = [s.name] ∧ s.name ≠ "" ∧ CanonicalLine ("SEQUENCE " ++ s.name) := by
  obtain ⟨hnm, _⟩ := hs
  have hnot_nt : endsWithStr ("SEQUENCE " ++ s.name) "()::" = false := by
    apply endsWithStr_parens_coloncolon_false
    cases hgl : s.name.toList.getLast? with
    | none =>
      exfalso; apply hnm.1.1.1
      cases hsl : s.name.toList with
      | nil => rw [← String.ofList_toList (s := s.name), hsl]
      | cons _ _ => rw [hsl] at hgl; simp at hgl
    | some d =>
      have hsn : s.name.toList ≠ [] :=
        fun hn => hnm.1.1.1 (by rw [← String.ofList_toList (s := s.name), hn])
      have hgl2 : ("SEQUENCE " ++ s.name).toList.getLast? = some d := by
        rw [String.toList_append, getLast?_append_right _ hsn, hgl]
      exact endsWithStr_coloncolon_false_of_last_ne hgl2 (fun hc => by
        subst hc; exact hnm.2.2 (List.mem_of_getLast? hgl))
  have hpre : startsWithStr ("SEQUENCE " ++ s.name) "SEQUENCE " = true := startsWithStr_eq _ _
  have hstrip : stripPrefixStr "SEQUENCE " ("SEQUENCE " ++ s.name) = some s.name := by
    unfold stripPrefixStr; rw [hpre]
    simp [String.toList_append, String.ofList_toList]
  have htok := tokSplit_join_canonical [s.name] (fun x hx => by simp at hx; subst hx; exact hnm.1.1)
  have hcanon : CanonicalLine ("SEQUENCE " ++ s.name) := by
    apply canonicalLine_of_bounds (ne_empty_left (by decide))
    · rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨by decide, hnm.1.2.1⟩
    · rw [String.toList_append, List.mem_append]
      exact not_or.mpr ⟨by decide, fun hm => by have := hnm.1.1.2 '\n' hm; revert this; decide⟩
    · rw [String.toList_append, List.mem_append]
      exact not_or.mpr ⟨by decide, fun hm => by have := hnm.1.1.2 '\r' hm; revert this; decide⟩
    · intro c hc; rw [String.toList_append] at hc
      have : ("SEQUENCE " : String).toList.head? = some 'S' := by decide
      rw [head?_append_left (by decide), this] at hc; injection hc with e; subst e; decide
    · intro d hd; rw [String.toList_append, getLast?_append_right _
        (fun hn => hnm.1.1.1 (by rw [← String.ofList_toList (s := s.name), hn]))] at hd
      cases hgl : s.name.toList.getLast? with
      | none =>
        exfalso; apply hnm.1.1.1
        cases hsl : s.name.toList with
        | nil => rw [← String.ofList_toList (s := s.name), hsl]
        | cons _ _ => rw [hsl] at hgl; simp at hgl
      | some d' =>
        rw [hgl] at hd; injection hd with eq; subst eq
        have hm := List.mem_of_getLast? hgl
        exact ⟨hnm.1.1.2 d' hm, fun e => hnm.1.2.2 (e ▸ hm)⟩
  exact ⟨hnot_nt, hpre, hstrip, htok, hnm.1.1.1, hcanon⟩

private theorem collectPatBody_exact (body rest : List String)
    (hbody : ∀ l ∈ body, isPatBlockStart l = false)
    (hrest : match rest with | [] => True | h :: _ => isPatBlockStart h = true) :
    collectPatBody (body ++ rest) = (body, rest) := by
  induction body with
  | nil =>
    cases rest with
    | nil => rfl
    | cons h hs => simp only [List.nil_append, collectPatBody, hrest, ↓reduceIte]
  | cons b bs ih =>
    have hb := hbody b List.mem_cons_self
    have ih' := ih (fun l hl => hbody l (List.mem_cons_of_mem b hl))
    simp only [List.cons_append, collectPatBody, hb, Bool.false_eq_true, ↓reduceIte, ih']

private theorem parseLineList_mapM_id {α : Type} (parse : String → Except String α)
    (pretty : α → String) (xs : List α) (h : ∀ x ∈ xs, parse (pretty x) = .ok x) :
    parseLineList parse (xs.map pretty) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, parseLineList, hx, ih', bind, Except.bind]

private theorem patItem_lines_info (isEnc : Bool) (it : PatItem) (hit : PatItemWf isEnc it) :
    match prettyPatItemLines it with
    | [] => False
    | hdr :: body =>
      isPatBlockStart hdr = true ∧ (∀ l ∈ body, isPatBlockStart l = false) ∧
      CanonicalLine hdr ∧ (∀ l ∈ body, CanonicalLine l) := by
  match it, hit with
  | .nt d, hnt =>
    obtain ⟨_, hhsuf, hcanon⟩ := parsePatHeader_pretty d (hnt.1 ▸ hnt)
    refine ⟨by simp [isPatBlockStart, hhsuf], ?_, hcanon, ?_⟩
    · intro l hl; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      exact (parseRule_pretty isEnc r (hnt.2.2.2.2.2 r hr)).2.2
    · intro l hl; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      exact (parseRule_pretty isEnc r (hnt.2.2.2.2.2 r hr)).2.1
  | .seq s, hsq =>
    obtain ⟨_, hpre, _, _, _, hcanon⟩ := seqHeader_props s hsq
    refine ⟨by simp [isPatBlockStart, hpre], ?_, hcanon, ?_⟩
    · intro l hl
      have hsf := hsq.2 l hl
      have hnot_nt : endsWithStr l "()::" = false := by
        apply endsWithStr_parens_coloncolon_false
        cases hgl : l.toList.getLast? with
        | none =>
          exfalso; apply hsf.1.1.1
          cases hl_l : l.toList with
          | nil => rw [← String.ofList_toList (s := l), hl_l]
          | cons _ _ => rw [hl_l] at hgl; simp at hgl
        | some d =>
          exact endsWithStr_coloncolon_false_of_last_ne hgl (fun hc => by
            subst hc; exact hsf.2.2 (List.mem_of_getLast? hgl))
      have hnot_seq : startsWithStr l "SEQUENCE " = false := by
        unfold startsWithStr; apply beq_false_of_ne; intro htake
        have hmem : ' ' ∈ l.toList := by
          have hin : ' ' ∈ (l.toList.take ("SEQUENCE " : String).toList.length) := by
            rw [htake]; decide
          exact List.mem_of_mem_take hin
        have := hsf.1.1.2 ' ' hmem; revert this; decide
      simp [isPatBlockStart, hnot_nt, hnot_seq]
    · intro l hl
      have hsf := hsq.2 l hl
      apply canonicalLine_of_bounds hsf.1.1.1 hsf.1.2.1
      · intro h; have := hsf.1.1.2 '\n' h; revert this; decide
      · intro h; have := hsf.1.1.2 '\r' h; revert this; decide
      · intro c hc; exact hsf.1.1.2 c (List.mem_of_head? hc)
      · intro d hd; have hm := List.mem_of_getLast? hd
        exact ⟨hsf.1.1.2 d hm, fun e => hsf.1.2.2 (e ▸ hm)⟩

private theorem parsePatLines_pretty (isEnc : Bool) (items : List PatItem)
    (hitems : ∀ it ∈ items, PatItemWf isEnc it) :
    parsePatLines isEnc (items.flatMap prettyPatItemLines) = .ok items ∧
    ∀ l ∈ items.flatMap prettyPatItemLines, CanonicalLine l := by
  induction items with
  | nil =>
    refine ⟨?_, fun _ hm => by simp at hm⟩
    simp [parsePatLines]
  | cons it its ih =>
    have hit := hitems it List.mem_cons_self
    have hits : ∀ x ∈ its, PatItemWf isEnc x := fun x hx => hitems x (List.mem_cons_of_mem it hx)
    obtain ⟨ih_parse, ih_canon⟩ := ih hits
    have hnext : match its.flatMap prettyPatItemLines with
        | [] => True
        | h :: _ => isPatBlockStart h = true := by
      cases its with
      | nil => trivial
      | cons it2 its2 =>
        have hi2 := patItem_lines_info isEnc it2
          (hitems it2 (List.mem_cons_of_mem it List.mem_cons_self))
        cases hp2 : prettyPatItemLines it2 with
        | nil => rw [hp2] at hi2; exact False.elim hi2
        | cons h2 b2 =>
          rw [hp2] at hi2
          simp [List.flatMap_cons, hp2, hi2.1]
    have hflat : (it :: its).flatMap prettyPatItemLines =
        prettyPatItemLines it ++ its.flatMap prettyPatItemLines := rfl
    rw [hflat]
    have hl_it := patItem_lines_info isEnc it hit
    match it, hit with
    | .nt d, hnt =>
      obtain ⟨hheq, hhsuf, hcanon⟩ := parsePatHeader_pretty d (hnt.1 ▸ hnt)
      simp only [prettyPatItemLines, List.cons_append]
      rw [prettyPatItemLines] at hl_it
      have hcb := collectPatBody_exact (d.rules.map prettyRule) (its.flatMap prettyPatItemLines)
        hl_it.2.1 hnext
      unfold parsePatLines
      rw [hhsuf]; simp only [↓reduceIte, hheq, hcb]
      rw [parseLineList_mapM_id (parseRule isEnc) prettyRule d.rules
        (fun r hr => (parseRule_pretty isEnc r (hnt.2.2.2.2.2 r hr)).1)]
      rw [ih_parse]
      have hdec :
          { retType := d.retType, name := d.name,
            isEnc := isEnc, rules := d.rules : NtDef } = d := by
        cases d; cases hnt.1; rfl
      refine ⟨by simp [bind, Except.bind, hdec], fun l hl => ?_⟩
      simp only [List.mem_cons, List.mem_append] at hl
      rcases hl with rfl | hm | hm
      · exact hcanon
      · exact hl_it.2.2.2 l hm
      · exact ih_canon l hm
    | .seq s, hsq =>
      obtain ⟨hnot_nt, hpre, hstrip, htok, _, hcanon⟩ := seqHeader_props s hsq
      simp only [prettyPatItemLines, List.cons_append]
      rw [prettyPatItemLines] at hl_it
      have hcb := collectPatBody_exact s.items (its.flatMap prettyPatItemLines)
        hl_it.2.1 hnext
      unfold parsePatLines
      rw [hnot_nt, hpre]; simp only [Bool.false_eq_true, ↓reduceIte, hstrip, htok,
        String.isEmpty_eq_false_iff.mpr hsq.1.1.1.1, hcb]
      have hitems_ok : parseLineList parseSeqItem s.items = .ok s.items := by
        simpa using parseLineList_mapM_id parseSeqItem id s.items (fun x hx => by
          unfold parseSeqItem
          have h1 : id x = joinWith " " [x] := by simp [joinWith]
          rw [h1, tokSplit_join_canonical [x] (fun z hz => by
            simp only [List.mem_singleton] at hz; subst hz; exact (hsq.2 z hx).1.1)])
      rw [hitems_ok, ih_parse]
      refine ⟨by simp [bind, Except.bind], fun l hl => ?_⟩
      simp only [List.mem_cons, List.mem_append] at hl
      rcases hl with rfl | hm | hm
      · exact hcanon
      · exact hl_it.2.2.2 l hm
      · exact ih_canon l hm

/-- Constructive lossless round-trip theorem for pattern/spine/encoder-pattern files (`<= std3`). -/
public theorem parsePatItems_pretty (isEnc : Bool) (items : List PatItem)
    (hitems : ∀ it ∈ items, PatItemWf isEnc it) :
    parsePatItems isEnc (prettyPatItems items) = .ok items := by
  obtain ⟨hp, hc⟩ := parsePatLines_pretty isEnc items hitems
  unfold parsePatItems prettyPatItems
  rw [preprocessString_canonical false _ hc]
  exact hp

end LeanQbe.T.Examples.Xed.Spec.PatParser
