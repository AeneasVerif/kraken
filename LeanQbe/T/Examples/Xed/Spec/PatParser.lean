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
      | nil => exact Nat.le_refl _
      | cons x xs ih =>
        dsimp only [collectPatBody]
        by_cases hx : isPatBlockStart x = true
        · rw [ite_eq_left hx]; exact Nat.le_refl _
        · rw [ite_eq_right hx]; dsimp only
          exact Nat.le_trans ih (Nat.le_succ _)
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

private theorem joinSpace_no_chars (c : Char) (hc : c ≠ ' ') :
    ∀ (xs : List String), (∀ x ∈ xs, c ∉ x.toList) → c ∉ (joinWith " " xs).toList
  | [], _ => by simp [joinWith]
  | [x], hxs => hxs x List.mem_cons_self
  | x :: y :: ys, hxs => by
    change c ∉ (x ++ " " ++ joinWith " " (y :: ys)).toList
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨hxs x List.mem_cons_self, by intro h; simp at h; exact hc h⟩,
      joinSpace_no_chars c hc (y :: ys) (fun z hz => hxs z (List.mem_cons_of_mem x hz))⟩

private theorem tokSplit_join_trail_space :
    ∀ (xs : List String), xs ≠ [] → (∀ x ∈ xs, SafeTok x) →
      tokSplit (joinWith " " xs ++ " ") = xs
  | [], hne, _ => False.elim (hne rfl)
  | [x], _, hxs => by
    simpa [joinWith, tokSplit, tokSplitChars] using
      tokSplit_cons_space (rest := "") (hxs x List.mem_cons_self).1
  | x :: y :: ys, _, hxs => by
    change tokSplit ((x ++ " " ++ joinWith " " (y :: ys)) ++ " ") = x :: y :: ys
    rw [show (x ++ " " ++ joinWith " " (y :: ys)) ++ " " =
        x ++ " " ++ (joinWith " " (y :: ys) ++ " ") by simp [String.append_assoc],
      tokSplit_cons_space (hxs x List.mem_cons_self).1,
      tokSplit_join_trail_space (y :: ys) (by simp)
        (fun z hz => hxs z (List.mem_cons_of_mem x hz))]

private theorem tokSplit_join_lhs_rhs (xs : List String) (hxs : ∀ x ∈ xs, SafeTok x) :
    tokSplit (if xs.isEmpty then "" else joinWith " " xs ++ " ") = xs ∧
    tokSplit (if xs.isEmpty then "" else " " ++ joinWith " " xs) = xs := by
  cases xs with
  | nil => simp [tokSplit, tokSplitChars]
  | cons y ys =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine ⟨tokSplit_join_trail_space (y :: ys) (by simp) hxs, ?_⟩
    have hlead : tokSplit (" " ++ joinWith " " (y :: ys)) =
        tokSplit (joinWith " " (y :: ys)) := by
      unfold tokSplit
      rw [String.toList_append, show (" " : String).toList = [' '] by decide, List.singleton_append]
      rfl
    rw [hlead, tokSplit_join_canonical (y :: ys) (fun s hs => (hxs s hs).1)]

private theorem endsWithStr_parens_coloncolon_false {s : String}
    (h : endsWithStr s "::" = false) : endsWithStr s "()::" = false := by
  unfold endsWithStr at h ⊢
  apply beq_false_of_ne; intro htake
  have h2 := congrArg (List.take 2) htake
  rw [List.take_take] at h2
  have hcc : s.toList.reverse.take "::".toList.length = "::".toList.reverse := by
    simpa [show ("()::" : String).toList.reverse = [':', ':', ')', '('] by decide,
      show ("::" : String).toList.length = 2 by decide] using h2
  rw [beq_iff_eq.mpr hcc] at h; cases h

private theorem space_join_last :
    ∀ (xs : List String), xs ≠ [] →
      ∃ pre last, last ∈ xs ∧ " " ++ joinWith " " xs = pre ++ (" " ++ last)
  | [], hne => False.elim (hne rfl)
  | [x], _ => ⟨"", x, List.mem_cons_self, by simp [joinWith]⟩
  | x :: y :: ys, _ => by
    obtain ⟨pre, last, hmem, heq⟩ := space_join_last (y :: ys) (by simp)
    refine ⟨(" " ++ x) ++ pre, last, List.mem_cons_of_mem x hmem, ?_⟩
    change " " ++ (x ++ " " ++ joinWith " " (y :: ys)) = ((" " ++ x) ++ pre) ++ (" " ++ last)
    rw [show " " ++ (x ++ " " ++ joinWith " " (y :: ys)) =
        (" " ++ x) ++ (" " ++ joinWith " " (y :: ys)) by simp [String.append_assoc], heq]
    simp [String.append_assoc]

private theorem endsWithStr_space_tok_coloncolon {pre s : String}
    (hs_ne : s ≠ "") (hs_cc : endsWithStr s "::" = false) :
    endsWithStr (pre ++ (" " ++ s)) "::" = false := by
  have hsl : s.toList ≠ [] := fun h => hs_ne (by rw [← String.ofList_toList (s := s), h])
  have hlen : ("::" : String).toList.length ≤ (" " ++ s).toList.length := by
    rw [String.toList_append, List.length_append,
      show (" " : String).toList.length = 1 by decide,
      show ("::" : String).toList.length = 2 by decide]
    cases h : s.toList with | nil => exact False.elim (hsl h) | cons _ _ => simp; omega
  rw [endsWithStr_append_right hlen]
  cases h : s.toList with
  | nil => exact False.elim (hsl h)
  | cons c cs =>
    cases cs with
    | nil =>
      unfold endsWithStr
      simp [String.toList_append, h, show (" " : String).toList = [' '] by decide,
        show ("::" : String).toList = [':', ':'] by decide]
    | cons c2 cs2 =>
      have hlen2 : ("::" : String).toList.length ≤ s.toList.length := by
        rw [h, show ("::" : String).toList.length = 2 by decide]; simp
      rw [endsWithStr_append_right hlen2]
      exact hs_cc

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
    rw [hc, list_eq_prefix_of_no_sep sep cs ds r1 r2
      (fun m => ha (List.mem_cons_of_mem c m)) (fun m => hb (List.mem_cons_of_mem d m)) hrest]

private theorem startsWith_space_word_eq {x rest word : String}
    (hx : ' ' ∉ x.toList) (hw : ' ' ∉ word.toList)
    (hs : startsWithStr (x ++ " " ++ rest) (word ++ " ") = true) : x = word := by
  unfold startsWithStr at hs
  have hlen : (x ++ " " ++ rest).toList =
      ((x ++ " " ++ rest).toList.take (word ++ " ").toList.length) ++
        ((x ++ " " ++ rest).toList.drop (word ++ " ").toList.length) :=
    (List.take_append_drop _ _).symm
  rw [beq_iff_eq.mp hs] at hlen
  simp only [String.toList_append, show (" " : String).toList = [' '] by decide,
    List.append_assoc, List.singleton_append] at hlen
  rw [← String.ofList_toList (s := x), ← String.ofList_toList (s := word),
    list_eq_prefix_of_no_sep ' ' x.toList word.toList rest.toList _ hx hw hlen]

private theorem patTok_ne_sequence {t : PatTok} (ht : PatTokWf t)
    (hseq : ∀ nm, t = .macro nm → nm ≠ "SEQUENCE") : prettyPatTok t ≠ "SEQUENCE" := by
  have neOfChar : ∀ (s : String) (c : Char), c ∈ s.toList → c ∉ ("SEQUENCE" : String).toList →
      s ≠ "SEQUENCE" := fun s c hm hnot h => hnot (h ▸ hm)
  match t, ht with
  | .bits _, _ =>
    exact neOfChar _ '0'
      (by dsimp only [prettyPatTok, prettyBitVals]; simp [String.toList_append]) (by decide)
  | .capture _ _, _ | .range _ _ _, _ =>
    exact neOfChar _ '['
      (by dsimp only [prettyPatTok]; simp [String.toList_append]) (by decide)
  | .guard _ op _, _ | .captureEq _ _ op _, _ =>
    exact neOfChar _ '='
      (by cases op <;> (dsimp only [prettyPatTok, prettyGuardOp]; simp [String.toList_append]))
      (by decide)
  | .ntCall _ _, _ =>
    exact neOfChar _ '('
      (by dsimp only [prettyPatTok, prettyNtCall]; simp [String.toList_append]) (by decide)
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
    have ht_nosp : ' ' ∉ (prettyPatTok t).toList := fun hm => by
      have := (patStrOk_patTok t ht_wf).1.1.2 ' ' hm; revert this; decide
    have hne_t := patTok_ne_sequence ht_wf (fun nm heq => hseq nm (by simp [heq]))
    have hstr : (joinWith " " ((t :: ts).map prettyPatTok) ++ " ") ++ tail =
        prettyPatTok t ++ " " ++
          (match ts with
           | [] => tail
           | u :: us => joinWith " " ((u :: us).map prettyPatTok) ++ " " ++ tail) := by
      cases ts with
      | nil => simp [joinWith]
      | cons t2 ts2 =>
        change ((prettyPatTok t ++ " " ++
          joinWith " " (prettyPatTok t2 :: ts2.map prettyPatTok)) ++ " ") ++ tail = _
        simp [String.append_assoc]
    apply Bool.eq_false_iff.mpr; intro hs
    rw [hstr, show ("SEQUENCE " : String) = "SEQUENCE" ++ " " by decide] at hs
    exact hne_t (startsWith_space_word_eq ht_nosp (by decide) hs)

private theorem rule_line_props (lhs : List PatTok) (rhs : List Action) (sep : String)
    (hsep_c : sep = "|" ∨ sep = "->")
    (hlhs : ∀ t ∈ lhs, PatTokWf t) (hrhs : ∀ a ∈ rhs, ActionWf a)
    (hseq : ∀ nm, lhs.head? = some (.macro nm) → nm ≠ "SEQUENCE") :
    let line := (if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ") ++
      sep ++ (if rhs.isEmpty then "" else " " ++ joinWith " " (rhs.map prettyAction))
    CanonicalLine line ∧ isPatBlockStart line = false := by
  intro line
  have hl_safe : ∀ s ∈ lhs.map prettyPatTok, SafeTok s := by
    intro s hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; exact (patStrOk_patTok t (hlhs t ht)).1
  have hr_safe : ∀ s ∈ rhs.map prettyAction, SafeTok s := by
    intro s hs; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs; exact (patStrOk_action a (hrhs a ha)).1
  have hc_sep : CanonicalLine sep := by
    rcases hsep_c with rfl | rfl <;> exact CanonicalLine.of_decide
  have hcanon_pfx : CanonicalLine
      ((if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ") ++ sep) := by
    cases lhs with
    | nil => simpa using hc_sep
    | cons t ts =>
      simpa using CanonicalLine.append_mid (mid := " ")
        (joinSpaces_canonicalLine (by simp) hl_safe) hc_sep
  have hcanon : CanonicalLine line := by
    dsimp only [line]
    cases rhs with
    | nil => simpa using hcanon_pfx
    | cons a as =>
      simpa [String.append_assoc] using CanonicalLine.append_mid (mid := " ")
        hcanon_pfx (joinSpaces_canonicalLine (by simp) hr_safe)
  have hnot_cc : endsWithStr line "::" = false := by
    dsimp only [line]
    cases rhs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, String.append_empty]
      rcases hsep_c with rfl | rfl
      · unfold endsWithStr
        simp [String.toList_append, List.reverse_append,
          show ("|" : String).toList = ['|'] by decide,
          show ("::" : String).toList = [':', ':'] by decide]
      · rw [endsWithStr_append_right (by decide)]; decide
    | cons a as =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨pre, lastS, hmem, heq⟩ := space_join_last ((a :: as).map prettyAction) (by simp)
      obtain ⟨act, hact, rfl⟩ := List.mem_map.mp hmem
      have hact_wf := hrhs act hact
      rw [heq, ← String.append_assoc]
      exact endsWithStr_space_tok_coloncolon (patStrOk_action act hact_wf).1.1.1
        (action_not_endsWith_coloncolon hact_wf)
  have hnot_seq : startsWithStr line "SEQUENCE " = false := by
    have htail_hd :
        (sep ++ (if rhs.isEmpty then "" else
          " " ++ joinWith " " (rhs.map prettyAction))).toList.head? = some '|' ∨
        (sep ++ (if rhs.isEmpty then "" else
          " " ++ joinWith " " (rhs.map prettyAction))).toList.head? = some '-' := by
      rcases hsep_c with rfl | rfl
      · left; rw [String.toList_append, show ("|" : String).toList = ['|'] by decide]; rfl
      · right; rw [String.toList_append, show ("->" : String).toList = ['-', '>'] by decide]; rfl
    simpa [line, String.append_assoc] using startsWith_seq_false_of_rule lhs
      (sep ++ if rhs.isEmpty then "" else " " ++ joinWith " " (rhs.map prettyAction))
      hlhs hseq htail_hd
  exact ⟨hcanon,
    by simp [isPatBlockStart, endsWithStr_parens_coloncolon_false hnot_cc, hnot_seq]⟩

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
          List.mem_append, not_or]
        refine ⟨joinSpace_no_chars '|' (by decide) _ ?_, by decide⟩
        intro s hs; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
        exact (patStrOk_patTok u (hlhs u hu)).2.1
    unfold prettyRule parseRule
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [splitFirstStr_of_head_not_mem (sep := "|") (c := '|') (by decide) hnb_bar]
    dsimp only
    rw [show lhs.isEmpty = (lhs.map prettyPatTok).isEmpty by cases lhs <;> rfl,
      show rhs.isEmpty = (rhs.map prettyAction).isEmpty by cases rhs <;> rfl,
      (tokSplit_join_lhs_rhs _ hl_safe).1, (tokSplit_join_lhs_rhs _ hr_safe).2,
      list_mapM_ok_id parsePatTok prettyPatTok lhs (fun t ht => parsePatTok_pretty t (hlhs t ht)),
      list_mapM_ok_id parseAction prettyAction rhs (fun a ha => parseAction_pretty a (hrhs a ha))]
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
          List.mem_append, not_or]
        refine ⟨joinSpace_no_chars '>' (by decide) _ ?_, by decide⟩
        intro s hs; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
        exact (patStrOk_patTok u (hlhs u hu)).2.2
    have harrow : splitFirstStr "->"
        ((if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ") ++ "->" ++
          (if rhs.isEmpty then "" else " " ++ joinWith " " (rhs.map prettyAction))) =
        some (if lhs.isEmpty then "" else joinWith " " (lhs.map prettyPatTok) ++ " ",
          if rhs.isEmpty then "" else " " ++ joinWith " " (rhs.map prettyAction)) := by
      simpa [show String.ofList ['-', '>'] = "->" by decide] using
        splitFirstStr_two_of_snd_not_mem (c1 := '-') (c2 := '>') (by decide) hnb_gt
    unfold prettyRule parseRule
    simp only [↓reduceIte, harrow]
    rw [show lhs.isEmpty = (lhs.map prettyPatTok).isEmpty by cases lhs <;> rfl,
      show rhs.isEmpty = (rhs.map prettyAction).isEmpty by cases rhs <;> rfl,
      (tokSplit_join_lhs_rhs _ hl_safe).1, (tokSplit_join_lhs_rhs _ hr_safe).2,
      list_mapM_ok_id parsePatTok prettyPatTok lhs (fun t ht => parsePatTok_pretty t (hlhs t ht)),
      list_mapM_ok_id parseAction prettyAction rhs (fun a ha => parseAction_pretty a (hrhs a ha))]
    rfl

private theorem parsePatHeader_pretty (nt : NtDef) (hnt : NtDefWf nt.isEnc nt) :
    parsePatHeader (prettyPatHeader nt) = .ok (nt.retType, nt.name) ∧
    endsWithStr (prettyPatHeader nt) "()::" = true ∧
    CanonicalLine (prettyPatHeader nt) := by
  obtain ⟨_, hnm, _, _, hrt, _⟩ := hnt
  cases h : nt.retType with
  | none =>
    simp only [prettyPatHeader, h, endsWithStr_eq, true_and]
    refine ⟨?_, CanonicalLine.append (.of_safeTok hnm.1) .of_decide⟩
    unfold parsePatHeader
    rw [stripSuffixStr_eq]; dsimp only
    have htok : tokSplit nt.name = [nt.name] :=
      tokSplit_join_canonical [nt.name] (fun s hs => by simp at hs; subst hs; exact hnm.1.1)
    rw [htok]; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hnm.1.1.1]; rfl
  | some rt =>
    have hrt_wf := (hrt rt h).1
    simp only [prettyPatHeader, h, endsWithStr_eq, true_and]
    refine ⟨?_, CanonicalLine.append
      (CanonicalLine.append_mid (.of_safeTok hrt_wf.1) (.of_safeTok hnm.1)) .of_decide⟩
    unfold parsePatHeader
    rw [show rt ++ " " ++ nt.name ++ "()::" = (rt ++ " " ++ nt.name) ++ "()::" from rfl,
      stripSuffixStr_eq]; dsimp only
    have htok : tokSplit (rt ++ " " ++ nt.name) = [rt, nt.name] :=
      tokSplit_join_canonical [rt, nt.name] (fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hrt_wf.1.1
        · simp at hs; subst hs; exact hnm.1.1)
    rw [htok]; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hrt_wf.1.1.1,
      String.isEmpty_eq_false_iff.mpr hnm.1.1.1]; rfl

private theorem seqHeader_props (s : SeqDef) (hs : SeqDefWf s) :
    endsWithStr ("SEQUENCE " ++ s.name) "()::" = false ∧
    startsWithStr ("SEQUENCE " ++ s.name) "SEQUENCE " = true ∧
    stripPrefixStr "SEQUENCE " ("SEQUENCE " ++ s.name) = some s.name ∧
    tokSplit s.name = [s.name] ∧ s.name ≠ "" ∧ CanonicalLine ("SEQUENCE " ++ s.name) := by
  obtain ⟨hnm, _⟩ := hs
  refine ⟨endsWithStr_false_of_char_not_mem (c := ':') (by decide)
      (by simp [String.toList_append, hnm.2.2]),
    startsWithStr_eq _ _, stripPrefixStr_eq _ _,
    tokSplit_join_canonical [s.name] (fun x hx => by simp at hx; subst hx; exact hnm.1.1),
    hnm.1.1.1, ?_⟩
  simpa using CanonicalLine.append_mid (a := "SEQUENCE") (mid := " ")
    CanonicalLine.of_decide (.of_safeTok hnm.1)

private theorem collectPatBody_exact (body rest : List String)
    (hbody : ∀ l ∈ body, isPatBlockStart l = false)
    (hrest : match rest with | [] => True | h :: _ => isPatBlockStart h = true) :
    collectPatBody (body ++ rest) = (body, rest) := by
  induction body with
  | nil =>
    cases rest with
    | nil => rfl
    | cons h hs =>
      dsimp only [List.nil_append, collectPatBody]
      rw [hrest, ite_eq_left rfl]
  | cons b bs ih =>
    dsimp only [List.cons_append, collectPatBody]
    rw [hbody b List.mem_cons_self, ite_eq_right Bool.noConfusion,
      ih (fun l hl => hbody l (List.mem_cons_of_mem b hl))]

private theorem parseLineList_mapM_id {α : Type} (parse : String → Except String α)
    (pretty : α → String) (xs : List α) (h : ∀ x ∈ xs, parse (pretty x) = .ok x) :
    parseLineList parse (xs.map pretty) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, parseLineList, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy)), bind, Except.bind]

private theorem patItem_lines_info (isEnc : Bool) (it : PatItem) (hit : PatItemWf isEnc it) :
    match prettyPatItemLines it with
    | [] => False
    | hdr :: body =>
      isPatBlockStart hdr = true ∧ (∀ l ∈ body, isPatBlockStart l = false) ∧
      CanonicalLine hdr ∧ (∀ l ∈ body, CanonicalLine l) := by
  match it, hit with
  | .nt d, hnt =>
    obtain ⟨_, hhsuf, hcanon⟩ := parsePatHeader_pretty d (hnt.1 ▸ hnt)
    refine ⟨by simp [isPatBlockStart, hhsuf], ?_, hcanon, ?_⟩ <;>
    · intro l hl; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      have hp := parseRule_pretty isEnc r (hnt.2.2.2.2.2 r hr)
      first | exact hp.2.2 | exact hp.2.1
  | .seq s, hsq =>
    obtain ⟨_, hpre, _, _, _, hcanon⟩ := seqHeader_props s hsq
    refine ⟨by simp [isPatBlockStart, hpre], ?_, hcanon,
      fun l hl => CanonicalLine.of_safeTok (hsq.2 l hl).1⟩
    intro l hl
    have hsf := hsq.2 l hl
    have hnot_nt := endsWithStr_false_of_char_not_mem (suf := "()::") (c := ':')
      (by decide) hsf.2.2
    have hnot_seq := startsWithStr_false_of_char_not_mem (pre := "SEQUENCE ") (c := ' ')
      (by decide) (fun hm => by have := hsf.1.1.2 ' ' hm; revert this; decide)
    simp [isPatBlockStart, hnot_nt, hnot_seq]

private theorem parsePatLines_pretty (isEnc : Bool) (items : List PatItem)
    (hitems : ∀ it ∈ items, PatItemWf isEnc it) :
    parsePatLines isEnc (items.flatMap prettyPatItemLines) = .ok items ∧
    ∀ l ∈ items.flatMap prettyPatItemLines, CanonicalLine l := by
  induction items with
  | nil => exact ⟨by simp [parsePatLines], fun _ hm => by simp at hm⟩
  | cons it its ih =>
    have hit := hitems it List.mem_cons_self
    obtain ⟨ih_parse, ih_canon⟩ := ih (fun x hx => hitems x (List.mem_cons_of_mem it hx))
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
        | cons h2 b2 => rw [hp2] at hi2; simp [List.flatMap_cons, hp2, hi2.1]
    change parsePatLines isEnc (prettyPatItemLines it ++ its.flatMap prettyPatItemLines) = _ ∧
      ∀ l ∈ prettyPatItemLines it ++ its.flatMap prettyPatItemLines, CanonicalLine l
    have hl_it := patItem_lines_info isEnc it hit
    match it, hit with
    | .nt d, hnt =>
      obtain ⟨hheq, hhsuf, hcanon⟩ := parsePatHeader_pretty d (hnt.1 ▸ hnt)
      simp only [prettyPatItemLines, List.cons_append]
      rw [prettyPatItemLines] at hl_it
      unfold parsePatLines
      rw [hhsuf]; simp only [↓reduceIte, hheq,
        collectPatBody_exact (d.rules.map prettyRule) _ hl_it.2.1 hnext,
        parseLineList_mapM_id (parseRule isEnc) prettyRule d.rules
          (fun r hr => (parseRule_pretty isEnc r (hnt.2.2.2.2.2 r hr)).1),
        ih_parse]
      have hdec : (⟨d.retType, d.name, isEnc, d.rules⟩ : NtDef) = d := by
        cases d; cases hnt.1; rfl
      refine ⟨by simp [bind, Except.bind, hdec], fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hcanon
      · exact (List.mem_append.mp hl).elim (hl_it.2.2.2 l) (ih_canon l)
    | .seq s, hsq =>
      obtain ⟨hnot_nt, hpre, hstrip, htok, _, hcanon⟩ := seqHeader_props s hsq
      simp only [prettyPatItemLines, List.cons_append]
      rw [prettyPatItemLines] at hl_it
      unfold parsePatLines
      rw [hnot_nt, hpre]; simp only [Bool.false_eq_true, ↓reduceIte, hstrip, htok,
        String.isEmpty_eq_false_iff.mpr hsq.1.1.1.1,
        collectPatBody_exact s.items _ hl_it.2.1 hnext]
      have hitems_ok : parseLineList parseSeqItem s.items = .ok s.items := by
        simpa using parseLineList_mapM_id parseSeqItem id s.items (fun x hx => by
          dsimp only [id, parseSeqItem]
          have h1 : tokSplit x = [x] := tokSplit_join_canonical [x]
            (fun z hz => by simp at hz; subst hz; exact (hsq.2 z hx).1.1)
          rw [h1])
      rw [hitems_ok, ih_parse]
      refine ⟨by simp [bind, Except.bind], fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hcanon
      · exact (List.mem_append.mp hl).elim (hl_it.2.2.2 l) (ih_canon l)

/-- Constructive lossless round-trip theorem for pattern/spine/encoder-pattern files (`<= std3`). -/
public theorem parsePatItems_pretty (isEnc : Bool) (items : List PatItem)
    (hitems : ∀ it ∈ items, PatItemWf isEnc it) :
    parsePatItems isEnc (prettyPatItems items) = .ok items := by
  obtain ⟨hp, hc⟩ := parsePatLines_pretty isEnc items hitems
  unfold parsePatItems prettyPatItems
  rw [preprocessString_canonical false _ hc]
  exact hp

end LeanQbe.T.Examples.Xed.Spec.PatParser
