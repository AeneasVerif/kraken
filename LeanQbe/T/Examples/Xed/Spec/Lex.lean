/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Intel XED `ByteArray`-Slice Lexer (`Lex.lean`)

Structurally terminating lexer over `ByteSlice` (`stop - pos` measure) implementing:
- Line splitting (`\r?\n`) and `#` comment stripping before `\` line continuations
- `///<` Doxygen comment retention in `metaenum` mode (`keepDoxygen = true`)
- `tokSplit` (ASCII whitespace splitting), `shlexSplit` (single/double quotes for
  `all-map-descriptions.txt`), and `kvSplit` (first `:` rejecting `::`)
- Canonical line/token round-trip lemmas (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.Lex

/-- Half-open slice `[pos, stop)` of a `ByteArray`. -/
public structure ByteSlice where
  buf : ByteArray
  pos : Nat
  stop : Nat

/-- Construct a `ByteSlice` covering the entire `ByteArray`. -/
@[expose] public def ByteSlice.ofByteArray (b : ByteArray) : ByteSlice :=
  { buf := b, pos := 0, stop := b.size }

/-- Construct a `ByteSlice` covering a UTF-8 `String`. -/
@[expose] public def ByteSlice.ofString (s : String) : ByteSlice :=
  ByteSlice.ofByteArray s.toUTF8

/-- Effective clamped upper bound of a `ByteSlice`. -/
@[expose] public def ByteSlice.endPos (s : ByteSlice) : Nat :=
  min s.stop s.buf.size

/-- Extract the underlying `ByteArray` for `[pos, endPos)`. -/
@[expose] public def ByteSlice.toByteArray (s : ByteSlice) : ByteArray :=
  s.buf.extract s.pos s.endPos

/-- Decode a `ByteSlice` as UTF-8 `String` if valid. -/
@[expose] public def ByteSlice.toString? (s : ByteSlice) : Option String :=
  String.fromUTF8? s.toByteArray

@[expose] public def splitLinesAux (buf : ByteArray) (stop lineStart i : Nat)
    (acc : List ByteSlice) : List ByteSlice :=
  if _h : i < stop then
    if buf[i]! == (10 : UInt8) then
      let lineEnd :=
        if lineStart < i && buf[i - 1]! == (13 : UInt8) then i - 1 else i
      let sl : ByteSlice := { buf := buf, pos := lineStart, stop := lineEnd }
      splitLinesAux buf stop (i + 1) (i + 1) (sl :: acc)
    else
      splitLinesAux buf stop lineStart (i + 1) acc
  else
    let lineEnd :=
      if lineStart < stop && buf[stop - 1]! == (13 : UInt8) then stop - 1 else stop
    let sl : ByteSlice := { buf := buf, pos := lineStart, stop := lineEnd }
    (sl :: acc).reverse
termination_by stop - i

/-- Split a `ByteSlice` into line slices on `\n` (stripping optional `\r`). -/
@[expose] public def splitLinesSlice (s : ByteSlice) : List ByteSlice :=
  let ep := s.endPos
  if s.pos ≤ ep then
    splitLinesAux s.buf ep s.pos s.pos []
  else
    []

/-- Test whether a `Char` is ASCII whitespace (`' '`, `\t`, `\r`, `\n`, `\x0b`, `\x0c`). -/
@[expose] public def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '\x0b' || c == '\x0c'

@[expose] public def stripHashChars : List Char → List Char
  | [] => []
  | c :: cs => if c == '#' then [] else c :: stripHashChars cs

/-- Drop any `#` comment to the end of a line. -/
@[expose] public def stripHashComment (s : String) : String :=
  String.ofList (stripHashChars s.toList)

@[expose] public def dropLeadingWs : List Char → List Char
  | [] => []
  | c :: cs => if isAsciiWs c then dropLeadingWs cs else c :: cs

@[expose] public def dropTrailingWs (cs : List Char) : List Char :=
  (dropLeadingWs cs.reverse).reverse

/-- Trim leading and trailing ASCII whitespace. -/
@[expose] public def trimAscii (s : String) : String :=
  String.ofList (dropTrailingWs (dropLeadingWs s.toList))

/-- Test whether a string ends with `\`. -/
@[expose] public def endsWithBackslash (s : String) : Bool :=
  s.toList.getLast? == some '\\'

/-- Test whether `s` ends with `suf` via `List Char`. -/
@[expose] public def endsWithStr (s suf : String) : Bool :=
  s.toList.reverse.take suf.toList.length == suf.toList.reverse

@[expose] public def dropLastChar (s : String) : String :=
  String.ofList s.toList.dropLast

/-- Join consecutive lines ending with `\` (dropping `\` without adding space). -/
@[expose] public def joinContinuations : List String → List String
  | [] => []
  | l :: ls =>
    if endsWithBackslash l then
      match ls with
      | [] =>
        let t := trimAscii (dropLastChar l)
        if t.isEmpty then [] else [t]
      | next :: rest =>
        let combined := dropLastChar l ++ next
        joinContinuations (combined :: rest)
    else
      let t := trimAscii l
      if t.isEmpty then joinContinuations ls else t :: joinContinuations ls
termination_by lines => lines.length

/-- Preprocess a list of raw lines into effective trimmed lines. -/
@[expose] public def preprocessStringLines (keepDoxygen : Bool) (rawLines : List String) :
    List String :=
  let cleaned := rawLines.filterMap fun l =>
    let s := trimAscii (stripHashComment l)
    if s.isEmpty then none else some s
  if keepDoxygen then cleaned else joinContinuations cleaned

/-- Split on a single character delimiter, preserving empty fields. -/
@[expose] public def splitOnChar (sep : Char) (s : String) : List String :=
  let rec go (cur : List Char) : List Char → List String
    | [] => [String.ofList cur.reverse]
    | c :: cs =>
      if c == sep then String.ofList cur.reverse :: go [] cs
      else go (c :: cur) cs
  go [] s.toList

/-- Join a list of strings with separator `sep`. -/
@[expose] public def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

@[expose] public def decodeSlices : List ByteSlice → Except String (List String)
  | [] => .ok []
  | sl :: rest =>
    match sl.toString? with
    | none => .error "invalid UTF-8 sequence in XED datafile"
    | some s => do
      let rs ← decodeSlices rest
      .ok (s :: rs)

/-- Preprocess a raw `ByteArray` into effective trimmed lines via `ByteSlice`. -/
@[expose] public def preprocessBytes (keepDoxygen : Bool) (raw : ByteArray) :
    Except String (List String) := do
  let slices := splitLinesSlice (ByteSlice.ofByteArray raw)
  let rawLines ← decodeSlices slices
  .ok (preprocessStringLines keepDoxygen rawLines)

/-- Preprocess a `String` into effective trimmed lines. -/
@[expose] public def preprocessString (keepDoxygen : Bool) (s : String) : List String :=
  if s.isEmpty then [] else preprocessStringLines keepDoxygen (splitOnChar '\n' s)

@[expose] public def tokSplitChars (cur : List Char) : List Char → List String
  | [] => if cur.isEmpty then [] else [String.ofList cur.reverse]
  | c :: cs =>
    if isAsciiWs c then
      if cur.isEmpty then tokSplitChars [] cs
      else String.ofList cur.reverse :: tokSplitChars [] cs
    else
      tokSplitChars (c :: cur) cs

/-- Split a string on ASCII whitespace, dropping empty tokens. -/
@[expose] public def tokSplit (s : String) : List String :=
  tokSplitChars [] s.toList

public inductive ShlexMode where
  | normal
  | inSingle
  | inDouble
  deriving DecidableEq

@[expose] public def shlexChars (mode : ShlexMode) (hasTok : Bool) (cur : List Char)
    (acc : List String) : List Char → Except String (List String)
  | [] =>
    match mode with
    | .normal =>
      let acc' := if hasTok then String.ofList cur.reverse :: acc else acc
      .ok acc'.reverse
    | .inSingle | .inDouble => .error "unclosed quote in shlexSplit"
  | c :: cs =>
    match mode with
    | .normal =>
      if isAsciiWs c then
        let acc' := if hasTok then String.ofList cur.reverse :: acc else acc
        shlexChars .normal false [] acc' cs
      else if c == '\'' then
        shlexChars .inSingle true cur acc cs
      else if c == '"' then
        shlexChars .inDouble true cur acc cs
      else
        shlexChars .normal true (c :: cur) acc cs
    | .inSingle =>
      if c == '\'' then shlexChars .normal true cur acc cs
      else shlexChars .inSingle true (c :: cur) acc cs
    | .inDouble =>
      if c == '"' then shlexChars .normal true cur acc cs
      else shlexChars .inDouble true (c :: cur) acc cs

/-- Shell-like whitespace/quote splitter (`all-map-descriptions.txt`). -/
@[expose] public def shlexSplit (s : String) : Except String (List String) :=
  shlexChars .normal false [] [] s.toList

@[expose] public def kvSplitChars (lhsRev : List Char) : List Char → Option (String × String)
  | [] => none
  | c :: cs =>
    if c == ':' then
      match cs with
      | ':' :: _ => none
      | _ => some (trimAscii (String.ofList lhsRev.reverse), trimAscii (String.ofList cs))
    else
      kvSplitChars (c :: lhsRev) cs

/-- Split `k : v` on the first `:`, rejecting `::` (per `generator.py:1236`). -/
@[expose] public def kvSplit (s : String) : Option (String × String) :=
  kvSplitChars [] s.toList

@[expose] public def splitFirstChars (sep : List Char) (lhsRev : List Char) :
    List Char → Option (String × String)
  | [] => none
  | c :: cs =>
    if (c :: cs).take sep.length == sep then
      some (String.ofList lhsRev.reverse, String.ofList ((c :: cs).drop sep.length))
    else
      splitFirstChars sep (c :: lhsRev) cs

/-- Split on the first occurrence of separator string `sep`. -/
@[expose] public def splitFirstStr (sep s : String) : Option (String × String) :=
  if sep.isEmpty then none else splitFirstChars sep.toList [] s.toList

/-- Predicate: `s` has no `#`, no `\n`, no `\r`, does not end with `\`, is trimmed & non-empty. -/
@[expose] public def CanonicalLine (s : String) : Prop :=
  s ≠ "" ∧ '#' ∉ s.toList ∧ '\n' ∉ s.toList ∧ '\r' ∉ s.toList ∧
    trimAscii s = s ∧ ¬ endsWithBackslash s

/-- Predicate: `t` is non-empty and contains no ASCII whitespace. -/
@[expose] public def CanonicalTok (t : String) : Prop :=
  t ≠ "" ∧ ∀ c ∈ t.toList, isAsciiWs c = false

-- ============================================================================
-- Round-trip and structural lemmas (`<= std3`)
-- ============================================================================

private theorem stripHashChars_no_hash {cs : List Char} (h : '#' ∉ cs) :
    stripHashChars cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hne : c ≠ '#' := fun hc => h (hc ▸ List.mem_cons_self)
    have hmem : '#' ∉ cs := fun hm => h (List.mem_cons_of_mem c hm)
    unfold stripHashChars
    have hbeq : (c == '#') = false := beq_eq_false_iff_ne.mpr hne
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (c :: ·) (ih hmem)

public theorem stripHashComment_no_hash {s : String} (h : '#' ∉ s.toList) :
    stripHashComment s = s := by
  unfold stripHashComment
  rw [stripHashChars_no_hash h, String.ofList_toList]

public theorem joinContinuations_of_no_bs {lines : List String}
    (h : ∀ l ∈ lines, trimAscii l = l ∧ l ≠ "" ∧ ¬ endsWithBackslash l) :
    joinContinuations lines = lines := by
  induction lines with
  | nil => rw [joinContinuations.eq_def]
  | cons l ls ih =>
    obtain ⟨htrim, hne, hnbs⟩ := h l List.mem_cons_self
    have hls : ∀ x ∈ ls, trimAscii x = x ∧ x ≠ "" ∧ ¬ endsWithBackslash x :=
      fun x hx => h x (List.mem_cons_of_mem l hx)
    rw [joinContinuations.eq_def]
    dsimp only
    have hbs : endsWithBackslash l = false := Bool.eq_false_iff.mpr hnbs
    rw [hbs]
    simp only [Bool.false_eq_true, ↓reduceIte, htrim]
    have hne_b : l.isEmpty = false := String.isEmpty_eq_false_iff.mpr hne
    rw [hne_b]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (l :: ·) (ih hls)

private theorem splitOnChar_go_append (sep : Char) (cur xs ys : List Char)
    (hx : sep ∉ xs) :
    splitOnChar.go sep cur (xs ++ ys) = splitOnChar.go sep (xs.reverse ++ cur) ys := by
  induction xs generalizing cur with
  | nil => rfl
  | cons c xs ih =>
    have hne : c ≠ sep := fun hc => hx (hc ▸ List.mem_cons_self)
    have hx' : sep ∉ xs := fun hm => hx (List.mem_cons_of_mem c hm)
    simp only [List.cons_append, splitOnChar.go]
    have hbeq : (c == sep) = false := beq_eq_false_iff_ne.mpr hne
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih (c :: cur) hx']
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

public theorem splitOnChar_go_cons_sep (sep : Char) (xs ys : List Char) (hx : sep ∉ xs) :
    splitOnChar.go sep [] (xs ++ sep :: ys) =
      String.ofList xs :: splitOnChar.go sep [] ys := by
  rw [splitOnChar_go_append sep [] xs (sep :: ys) hx]
  simp only [splitOnChar.go, beq_self_eq_true, ↓reduceIte, List.append_nil, List.reverse_reverse]

public theorem splitOnChar_go_nil (sep : Char) (xs : List Char) (hx : sep ∉ xs) :
    splitOnChar.go sep [] xs = [String.ofList xs] := by
  have h := splitOnChar_go_append sep [] xs [] hx
  simpa [splitOnChar.go] using h

public theorem splitOnChar_joinWith_nl :
    ∀ (lines : List String), (∀ l ∈ lines, '\n' ∉ l.toList) →
      lines ≠ [] →
      splitOnChar '\n' (joinWith "\n" lines) = lines
  | [], _, hne => False.elim (hne rfl)
  | [l], h, _ => by
    have hl := h l List.mem_cons_self
    unfold joinWith splitOnChar
    rw [splitOnChar_go_nil '\n' l.toList hl, String.ofList_toList]
  | l :: l2 :: ls, h, _ => by
    have hl : '\n' ∉ l.toList := h l List.mem_cons_self
    have hrest : ∀ x ∈ (l2 :: ls), '\n' ∉ x.toList :=
      fun x hx => h x (List.mem_cons_of_mem l hx)
    have ih := splitOnChar_joinWith_nl (l2 :: ls) hrest (by simp)
    unfold joinWith
    unfold splitOnChar at ih ⊢
    rw [String.toList_append, String.toList_append]
    have hnl : ("\n" : String).toList = ['\n'] := by decide
    rw [hnl, List.append_assoc, List.singleton_append]
    rw [splitOnChar_go_cons_sep '\n' l.toList _ hl, String.ofList_toList]
    exact congrArg (l :: ·) ih

private theorem joinWith_nl_nonempty :
    ∀ (lines : List String), (∀ l ∈ lines, l ≠ "") → lines ≠ [] →
      (joinWith "\n" lines).isEmpty = false
  | [], _, hne => False.elim (hne rfl)
  | [l], h, _ => String.isEmpty_eq_false_iff.mpr (h l List.mem_cons_self)
  | l :: l2 :: ls, h, _ => by
    unfold joinWith
    have hl : l ≠ "" := h l List.mem_cons_self
    rw [String.isEmpty_eq_false_iff]
    intro heq
    have h1 : (l ++ "\n").toList ++ (joinWith "\n" (l2 :: ls)).toList = [] := by
      have h0 := congrArg String.toList heq
      rw [String.toList_append] at h0
      exact h0
    have h2 : (l ++ "\n").toList = [] := (List.append_eq_nil_iff.mp h1).1
    have h3 : l.toList ++ ("\n" : String).toList = [] := by
      rw [← String.toList_append]; exact h2
    have h4 : l.toList = [] := (List.append_eq_nil_iff.mp h3).1
    exact hl (by rw [← String.ofList_toList (s := l), h4])

private theorem filterMap_canonical_lines :
    ∀ (lines : List String), (∀ l ∈ lines, CanonicalLine l) →
      lines.filterMap (fun l =>
        let s := trimAscii (stripHashComment l)
        if s.isEmpty then none else some s) = lines
  | [], _ => rfl
  | l :: ls, h => by
    obtain ⟨hne, hhash, _, _, htrim, _⟩ := h l List.mem_cons_self
    have hls : ∀ x ∈ ls, CanonicalLine x := fun x hx => h x (List.mem_cons_of_mem l hx)
    have ih := filterMap_canonical_lines ls hls
    simp only [List.filterMap_cons, stripHashComment_no_hash hhash, htrim]
    have hne_b : l.isEmpty = false := String.isEmpty_eq_false_iff.mpr hne
    rw [hne_b]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (l :: ·) ih

public theorem preprocessString_canonical (keepDoxygen : Bool) (lines : List String)
    (h : ∀ l ∈ lines, CanonicalLine l) :
    preprocessString keepDoxygen (joinWith "\n" lines) = lines := by
  cases lines with
  | nil => simp [preprocessString, joinWith]
  | cons l ls =>
    have hne_all : ∀ x ∈ (l :: ls), x ≠ "" := fun x hx => (h x hx).1
    have hnl_all : ∀ x ∈ (l :: ls), '\n' ∉ x.toList := fun x hx => (h x hx).2.2.1
    have hne_str := joinWith_nl_nonempty (l :: ls) hne_all (by simp)
    unfold preprocessString preprocessStringLines
    rw [hne_str]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [splitOnChar_joinWith_nl (l :: ls) hnl_all (by simp)]
    rw [filterMap_canonical_lines (l :: ls) h]
    cases keepDoxygen with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact joinContinuations_of_no_bs fun x hx =>
        let ⟨hne, _, _, _, htrim, hnbs⟩ := h x hx
        ⟨htrim, hne, hnbs⟩

private theorem tokSplitChars_append (xs ys : List Char)
    (hx : ∀ c ∈ xs, isAsciiWs c = false) :
    tokSplitChars [] (xs ++ ys) =
      tokSplitChars xs.reverse ys := by
  suffices ∀ cur, tokSplitChars cur (xs ++ ys) = tokSplitChars (xs.reverse ++ cur) ys by
    simpa using this []
  intro cur
  induction xs generalizing cur with
  | nil => rfl
  | cons c xs ih =>
    have hc := hx c List.mem_cons_self
    have hxs : ∀ d ∈ xs, isAsciiWs d = false := fun d hd => hx d (List.mem_cons_of_mem c hd)
    simp only [List.cons_append, tokSplitChars, hc, Bool.false_eq_true, ↓reduceIte]
    rw [ih hxs (c :: cur)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

public theorem tokSplitChars_cons_ws (xs ys : List Char) (w : Char) (hw : isAsciiWs w = true)
    (hne : xs ≠ []) (hx : ∀ c ∈ xs, isAsciiWs c = false) :
    tokSplitChars [] (xs ++ w :: ys) = String.ofList xs :: tokSplitChars [] ys := by
  rw [tokSplitChars_append xs (w :: ys) hx]
  simp only [tokSplitChars, hw, ↓reduceIte]
  have hr : xs.reverse.isEmpty = false := by
    cases hrev : xs.reverse with
    | nil => exact False.elim (hne (List.reverse_eq_nil_iff.mp hrev))
    | cons _ _ => rfl
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_reverse]

public theorem tokSplitChars_nil (xs : List Char) (hne : xs ≠ [])
    (hx : ∀ c ∈ xs, isAsciiWs c = false) :
    tokSplitChars [] xs = [String.ofList xs] := by
  have h := tokSplitChars_append xs [] hx
  simp only [List.append_nil] at h
  rw [h, tokSplitChars]
  have hr : xs.reverse.isEmpty = false := by
    cases hrev : xs.reverse with
    | nil => exact False.elim (hne (List.reverse_eq_nil_iff.mp hrev))
    | cons _ _ => rfl
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_reverse]

public theorem tokSplit_join_canonical :
    ∀ (toks : List String), (∀ t ∈ toks, CanonicalTok t) →
      tokSplit (joinWith " " toks) = toks
  | [], _ => rfl
  | [t], h => by
    obtain ⟨hne, hws⟩ := h t List.mem_cons_self
    have hne_l : t.toList ≠ [] := fun hl =>
      hne (by rw [← String.ofList_toList (s := t), hl])
    unfold joinWith tokSplit
    rw [tokSplitChars_nil t.toList hne_l hws, String.ofList_toList]
  | t :: t2 :: ts, h => by
    obtain ⟨hne, hws⟩ := h t List.mem_cons_self
    have hne_l : t.toList ≠ [] := fun hl =>
      hne (by rw [← String.ofList_toList (s := t), hl])
    have hrest : ∀ x ∈ (t2 :: ts), CanonicalTok x :=
      fun x hx => h x (List.mem_cons_of_mem t hx)
    have ih := tokSplit_join_canonical (t2 :: ts) hrest
    unfold joinWith
    unfold tokSplit at ih ⊢
    rw [String.toList_append, String.toList_append]
    have hsp : (" " : String).toList = [' '] := by decide
    rw [hsp, List.append_assoc, List.singleton_append]
    rw [tokSplitChars_cons_ws t.toList _ ' ' (by decide) hne_l hws, String.ofList_toList]
    exact congrArg (t :: ·) ih

public theorem kvSplitChars_canonical (lhs rhs : List Char)
    (hl : ':' ∉ lhs) (hr : match rhs with | ':' :: _ => False | _ => True) :
    kvSplitChars [] (lhs ++ ':' :: rhs) =
      some (trimAscii (String.ofList lhs), trimAscii (String.ofList rhs)) := by
  suffices ∀ acc, kvSplitChars acc (lhs ++ ':' :: rhs) =
      some (trimAscii (String.ofList (acc.reverse ++ lhs)), trimAscii (String.ofList rhs)) by
    simpa using this []
  intro acc
  induction lhs generalizing acc with
  | nil =>
    simp only [List.nil_append, kvSplitChars, beq_self_eq_true, ↓reduceIte]
    cases rhs with
    | nil => simp
    | cons r rs =>
      have hne : r ≠ ':' := fun heq => by subst heq; exact hr
      split
      · rename_i heq
        exact False.elim (hne (by injection heq))
      · simp
  | cons c cs ih =>
    have hc : c ≠ ':' := fun heq => hl (heq ▸ List.mem_cons_self)
    have hcs : ':' ∉ cs := fun hm => hl (List.mem_cons_of_mem c hm)
    have hbeq : (c == ':') = false := beq_eq_false_iff_ne.mpr hc
    simp only [List.cons_append, kvSplitChars, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih hcs (c :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

public theorem trimAscii_of_canonical {s : String} (h : CanonicalLine s) :
    trimAscii s = s := h.2.2.2.2.1

public theorem dropLeadingWs_of_hd {c : Char} {cs : List Char} (hc : isAsciiWs c = false) :
    dropLeadingWs (c :: cs) = c :: cs := by
  simp [dropLeadingWs, hc]

public theorem trimAscii_of_no_ws {s : String} (h : ∀ c ∈ s.toList, isAsciiWs c = false) :
    trimAscii s = s := by
  unfold trimAscii dropTrailingWs
  cases hcs : s.toList with
  | nil => simp [dropLeadingWs]; rw [← String.ofList_toList (s := s), hcs]
  | cons c cs =>
    have hc : isAsciiWs c = false := h c (hcs ▸ List.mem_cons_self)
    rw [dropLeadingWs_of_hd hc]
    cases hrev : (c :: cs).reverse with
    | nil =>
      have := congrArg List.reverse hrev
      simp at this
    | cons r rs =>
      have hr_mem : r ∈ (c :: cs) :=
        List.mem_reverse.mp (hrev ▸ List.mem_cons_self)
      have hr : isAsciiWs r = false := h r (hcs ▸ hr_mem)
      rw [dropLeadingWs_of_hd hr, ← hrev, List.reverse_reverse, ← hcs, String.ofList_toList]

public theorem splitOnChar_joinWith (sep : Char) :
    ∀ (parts : List String), parts ≠ [] → (∀ p ∈ parts, sep ∉ p.toList) →
      splitOnChar sep (joinWith (String.ofList [sep]) parts) = parts
  | [], hne, _ => False.elim (hne rfl)
  | [p], _, hp => by
    unfold joinWith splitOnChar
    rw [splitOnChar_go_nil sep p.toList (hp p List.mem_cons_self), String.ofList_toList]
  | p :: q :: rest, _, hp => by
    have hp0 : sep ∉ p.toList := hp p List.mem_cons_self
    have hrest : ∀ x ∈ q :: rest, sep ∉ x.toList :=
      fun x hx => hp x (List.mem_cons_of_mem p hx)
    have ih := splitOnChar_joinWith sep (q :: rest) (by simp) hrest
    unfold joinWith
    unfold splitOnChar at ih ⊢
    rw [String.toList_append, String.toList_append, String.toList_ofList,
        List.append_assoc, List.singleton_append]
    rw [splitOnChar_go_cons_sep sep p.toList _ hp0, String.ofList_toList]
    exact congrArg (p :: ·) ih

@[expose] public def FirstNotWs : List Char → Prop
  | [] => True
  | c :: _ => isAsciiWs c = false

@[expose] public def FirstNotWsNe : List Char → Prop
  | [] => False
  | c :: _ => isAsciiWs c = false

public theorem firstNotWs_of_ne {xs : List Char} (h : FirstNotWsNe xs) : FirstNotWs xs := by
  cases xs with
  | nil => exact False.elim h
  | cons _ _ => exact h

public theorem trimAscii_of_ends {s : String}
    (hhead : FirstNotWs s.toList) (hlast : FirstNotWs s.toList.reverse) :
    trimAscii s = s := by
  unfold trimAscii dropTrailingWs
  have h1 : dropLeadingWs s.toList = s.toList := by
    cases hl : s.toList with
    | nil => rfl
    | cons c cs =>
      rw [hl] at hhead
      exact dropLeadingWs_of_hd hhead
  rw [h1]
  cases hr : s.toList.reverse with
  | nil => simp [dropLeadingWs, ← hr, List.reverse_reverse, String.ofList_toList]
  | cons c cs =>
    rw [hr] at hlast
    rw [dropLeadingWs_of_hd hlast, ← hr, List.reverse_reverse, String.ofList_toList]

public theorem trimAscii_space_prepend (s : String) :
    trimAscii (" " ++ s) = trimAscii s := by
  unfold trimAscii dropTrailingWs
  rw [String.toList_append]
  have hsp : (" " : String).toList = [' '] := by decide
  rw [hsp, List.singleton_append]
  simp [dropLeadingWs, isAsciiWs]

-- ============================================================================
-- Shared Token, Prefix/Suffix, `splitFirstStr`, & `CanonicalLine` Algebra
-- ============================================================================

/-- Check whether `s` starts with prefix `pre`. -/
@[expose] public def startsWithStr (s pre : String) : Bool :=
  s.toList.take pre.toList.length == pre.toList

/-- Strip prefix `pre` if present. -/
@[expose] public def stripPrefixStr (pre s : String) : Option String :=
  if startsWithStr s pre then some (String.ofList (s.toList.drop pre.toList.length)) else none

/-- Strip suffix `suf` if present. -/
@[expose] public def stripSuffixStr (suf s : String) : Option String :=
  if endsWithStr s suf then
    some (String.ofList (s.toList.take (s.toList.length - suf.toList.length)))
  else none

/-- Decidable check for a safe token (non-empty, no whitespace, no `#`, no `\`). -/
@[expose] public def isSafeTok (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => !isAsciiWs c && c != '#' && c != '\\')

/-- Decidable check for a safe plain token (also no `/` or `:`). -/
@[expose] public def isSafePlainTok (s : String) : Bool :=
  isSafeTok s && s.toList.all (fun c => c != '/' && c != ':')

/-- Token with no ASCII whitespace, `#`, or `\`. -/
@[expose] public def SafeTok (s : String) : Prop :=
  CanonicalTok s ∧ '#' ∉ s.toList ∧ '\\' ∉ s.toList

/-- Token also free of `/` and `:`. -/
@[expose] public def SafePlainTok (s : String) : Prop :=
  SafeTok s ∧ '/' ∉ s.toList ∧ ':' ∉ s.toList

/-- Decidable Boolean check for `CanonicalLine`. -/
@[expose] public def isCanonicalLineBool (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c != '#' && c != '\n' && c != '\r') &&
    (trimAscii s == s) && !endsWithBackslash s

public theorem safeTok_of_isSafeTok {s : String} (h : isSafeTok s = true) : SafeTok s := by
  unfold isSafeTok at h
  rw [Bool.and_eq_true, Bool.not_eq_true', String.isEmpty_eq_false_iff, List.all_eq_true] at h
  obtain ⟨hne, hall⟩ := h
  refine ⟨⟨hne, fun c hc => ?_⟩, fun hm => ?_, fun hm => ?_⟩
  · have := hall c hc
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1
  · have := hall '#' hm; simp at this
  · have := hall '\\' hm; simp at this

public theorem safePlainTok_of_isSafePlainTok {s : String}
    (h : isSafePlainTok s = true) : SafePlainTok s := by
  unfold isSafePlainTok at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨safeTok_of_isSafeTok h.1, fun hm => ?_, fun hm => ?_⟩
  · have := h.2 '/' hm; simp at this
  · have := h.2 ':' hm; simp at this

public theorem append_ne_empty_left {a b : String} (ha : a ≠ "") : a ++ b ≠ "" := by
  intro h
  have h1 := congrArg String.toList h
  rw [String.toList_append] at h1
  have h2 := (List.append_eq_nil_iff.mp h1).1
  exact ha (by rw [← String.ofList_toList (s := a), h2])

public theorem append_ne_empty_right {a b : String} (hb : b ≠ "") : a ++ b ≠ "" := by
  intro h
  have h1 := congrArg String.toList h
  rw [String.toList_append] at h1
  have h2 := (List.append_eq_nil_iff.mp h1).2
  exact hb (by rw [← String.ofList_toList (s := b), h2])

@[grind →]
public theorem safeTok_append {a b : String} (ha : SafeTok a) (hb : SafeTok b) :
    SafeTok (a ++ b) := by
  refine ⟨⟨append_ne_empty_left ha.1.1, fun c hc => ?_⟩, ?_, ?_⟩
  · rw [String.toList_append, List.mem_append] at hc
    exact hc.elim (ha.1.2 c) (hb.1.2 c)
  · rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨ha.2.1, hb.2.1⟩
  · rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨ha.2.2, hb.2.2⟩

@[grind →]
public theorem safePlainTok_append {a b : String} (ha : SafePlainTok a) (hb : SafePlainTok b) :
    SafePlainTok (a ++ b) := by
  refine ⟨safeTok_append ha.1 hb.1, ?_, ?_⟩
  · rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨ha.2.1, hb.2.1⟩
  · rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨ha.2.2, hb.2.2⟩

private theorem dropLeadingWs_length_le : ∀ (cs : List Char), (dropLeadingWs cs).length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by
    unfold dropLeadingWs
    split
    · exact Nat.le_trans (dropLeadingWs_length_le cs) (Nat.le_succ _)
    · exact Nat.le_refl _

private theorem firstNotWs_of_dropLeadingWs_len :
    ∀ {xs : List Char}, (dropLeadingWs xs).length = xs.length →
      FirstNotWs xs ∧ dropLeadingWs xs = xs
  | [], _ => ⟨trivial, rfl⟩
  | c :: cs, hlen => by
    unfold dropLeadingWs at hlen ⊢
    cases hws : isAsciiWs c
    · exact ⟨hws, rfl⟩
    · rw [hws] at hlen
      simp only [↓reduceIte, List.length_cons] at hlen
      have := dropLeadingWs_length_le cs
      omega

public theorem CanonicalLine.first_last_nonws {s : String} (h : CanonicalLine s) :
    FirstNotWsNe s.toList ∧ FirstNotWsNe s.toList.reverse := by
  have hne_l : s.toList ≠ [] := fun hl => h.1 (by rw [← String.ofList_toList (s := s), hl])
  have htrim := congrArg String.toList h.2.2.2.2.1
  unfold trimAscii dropTrailingWs at htrim
  rw [String.toList_ofList] at htrim
  have hlen_tot : (dropLeadingWs (dropLeadingWs s.toList).reverse).length = s.toList.length := by
    have := congrArg List.length htrim
    simpa [List.length_reverse] using this
  have hle1 := dropLeadingWs_length_le (dropLeadingWs s.toList).reverse
  rw [List.length_reverse] at hle1
  have hle2 := dropLeadingWs_length_le s.toList
  have ⟨hf1, hdrop1⟩ := firstNotWs_of_dropLeadingWs_len (xs := s.toList) (by omega)
  rw [hdrop1] at hlen_tot
  have ⟨hf2, _⟩ := firstNotWs_of_dropLeadingWs_len (xs := s.toList.reverse)
    (by simpa [List.length_reverse] using hlen_tot)
  constructor
  · cases hl : s.toList with
    | nil => exact False.elim (hne_l hl)
    | cons _ _ => rw [hl] at hf1; exact hf1
  · cases hr : s.toList.reverse with
    | nil => exact False.elim (hne_l (List.reverse_eq_nil_iff.mp hr))
    | cons _ _ => rw [hr] at hf2; exact hf2

public theorem CanonicalLine.of_decide {s : String}
    (h : isCanonicalLineBool s = true := by decide) : CanonicalLine s := by
  unfold isCanonicalLineBool at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', String.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hne, hall⟩, htrim⟩, hnbs⟩
  refine ⟨hne, fun hm => ?_, fun hm => ?_, fun hm => ?_, htrim, fun hb => by simp [hb] at hnbs⟩
  · have := hall '#' hm; simp at this
  · have := hall '\n' hm; simp at this
  · have := hall '\r' hm; simp at this

public theorem CanonicalLine.of_safeTok {s : String} (h : SafeTok s) : CanonicalLine s := by
  refine ⟨h.1.1, h.2.1, fun hm => ?_, fun hm => ?_, trimAscii_of_no_ws h.1.2, fun hbs => ?_⟩
  · have := h.1.2 '\n' hm; simp [isAsciiWs] at this
  · have := h.1.2 '\r' hm; simp [isAsciiWs] at this
  · unfold endsWithBackslash at hbs
    rw [beq_iff_eq] at hbs
    exact h.2.2 (List.mem_of_getLast? hbs)

public theorem CanonicalLine.append_mid {a mid b : String}
    (ha : CanonicalLine a) (hb : CanonicalLine b)
    (hmid : mid.toList.all (fun c => c != '#' && c != '\n' && c != '\r') = true := by decide) :
    CanonicalLine (a ++ mid ++ b) := by
  rw [List.all_eq_true] at hmid
  have hm_hash : '#' ∉ mid.toList := fun hm => by have := hmid '#' hm; simp at this
  have hm_nl : '\n' ∉ mid.toList := fun hm => by have := hmid '\n' hm; simp at this
  have hm_cr : '\r' ∉ mid.toList := fun hm => by have := hmid '\r' hm; simp at this
  have ⟨ha_f, _⟩ := ha.first_last_nonws
  have ⟨_, hb_l⟩ := hb.first_last_nonws
  refine ⟨append_ne_empty_left (append_ne_empty_left ha.1), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨ha.2.1, hm_hash⟩, hb.2.1⟩
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨ha.2.2.1, hm_nl⟩, hb.2.2.1⟩
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨ha.2.2.2.1, hm_cr⟩, hb.2.2.2.1⟩
  · apply trimAscii_of_ends
    · simp only [String.toList_append, List.append_assoc]
      cases hl : a.toList with
      | nil => rw [hl] at ha_f; exact False.elim ha_f
      | cons c cs => rw [hl] at ha_f; exact ha_f
    · simp only [String.toList_append, List.reverse_append, List.append_assoc]
      cases hr : b.toList.reverse with
      | nil => rw [hr] at hb_l; exact False.elim hb_l
      | cons r rs => rw [hr] at hb_l; exact hb_l
  · unfold endsWithBackslash
    rw [List.getLast?_eq_head?_reverse]
    simp only [String.toList_append, List.reverse_append, List.append_assoc]
    cases hr : b.toList.reverse with
    | nil => rw [hr] at hb_l; exact False.elim hb_l
    | cons r rs =>
      have hbs := hb.2.2.2.2.2
      unfold endsWithBackslash at hbs
      rw [List.getLast?_eq_head?_reverse, hr] at hbs
      exact hbs

public theorem CanonicalLine.append {a b : String}
    (ha : CanonicalLine a) (hb : CanonicalLine b) : CanonicalLine (a ++ b) := by
  simpa using CanonicalLine.append_mid (mid := "") ha hb

public theorem joinWith_canonicalLine {sep : String} :
    ∀ {xs : List String}, xs ≠ [] → (∀ x ∈ xs, CanonicalLine x) →
      (hsep : sep.toList.all (fun c => c != '#' && c != '\n' && c != '\r') = true := by decide) →
      CanonicalLine (joinWith sep xs)
  | [], hne, _, _ => False.elim (hne rfl)
  | [x], _, hxs, _ => hxs x List.mem_cons_self
  | x :: y :: zs, _, hxs, hsep =>
    CanonicalLine.append_mid (hxs x List.mem_cons_self)
      (joinWith_canonicalLine (by simp) (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hsep) hsep

public theorem trimAscii_space_append {s : String} (hs : CanonicalLine s) :
    trimAscii (s ++ " ") = s := by
  have ⟨hf, hl⟩ := hs.first_last_nonws
  unfold trimAscii dropTrailingWs
  rw [String.toList_append]
  have hsp : (" " : String).toList = [' '] := by decide
  rw [hsp]
  cases hcs : s.toList with
  | nil => rw [hcs] at hf; exact False.elim hf
  | cons c cs =>
    rw [hcs] at hf
    have h1 : dropLeadingWs ((c :: cs) ++ [' ']) = (c :: cs) ++ [' '] := by
      rw [List.cons_append]
      exact dropLeadingWs_of_hd hf
    rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hdrop_sp : dropLeadingWs (' ' :: (c :: cs).reverse) = dropLeadingWs (c :: cs).reverse := by
      simp [dropLeadingWs, isAsciiWs]
    rw [hdrop_sp, ← hcs]
    cases hr : s.toList.reverse with
    | nil => rw [hr] at hl; exact False.elim hl
    | cons r rs =>
      rw [hr] at hl
      rw [dropLeadingWs_of_hd hl, ← hr, List.reverse_reverse, String.ofList_toList]

@[grind =] public theorem startsWithStr_eq (a b : String) :
    startsWithStr (a ++ b) a = true := by
  unfold startsWithStr
  simp [String.toList_append]

@[grind =] public theorem stripPrefixStr_eq (a b : String) :
    stripPrefixStr a (a ++ b) = some b := by
  unfold stripPrefixStr
  rw [startsWithStr_eq]
  simp [String.toList_append, String.ofList_toList]

@[grind =] public theorem endsWithStr_eq (a suf : String) :
    endsWithStr (a ++ suf) suf = true := by
  unfold endsWithStr
  simp [String.toList_append, List.reverse_append]

@[grind =] public theorem stripSuffixStr_eq (a suf : String) :
    stripSuffixStr suf (a ++ suf) = some a := by
  unfold stripSuffixStr
  rw [endsWithStr_eq]
  simp [String.toList_append, List.length_append, String.ofList_toList]

private theorem mem_of_mem_take {α : Type} :
    ∀ {n : Nat} {xs : List α} {x : α}, x ∈ xs.take n → x ∈ xs
  | 0, _, _, h => nomatch h
  | _ + 1, [], _, h => nomatch h
  | _ + 1, y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (mem_of_mem_take h')

public theorem startsWithStr_false_of_char_not_mem {s pre : String} {c : Char}
    (hpre : c ∈ pre.toList) (hs : c ∉ s.toList) : startsWithStr s pre = false := by
  unfold startsWithStr
  apply beq_false_of_ne
  intro heq
  exact hs (mem_of_mem_take (heq ▸ hpre))

public theorem stripPrefixStr_none_of_char_not_mem {s pre : String} {c : Char}
    (hpre : c ∈ pre.toList) (hs : c ∉ s.toList) : stripPrefixStr pre s = none := by
  unfold stripPrefixStr
  rw [startsWithStr_false_of_char_not_mem hpre hs]
  rfl

public theorem endsWithStr_false_of_char_not_mem {s suf : String} {c : Char}
    (hsuf : c ∈ suf.toList) (hs : c ∉ s.toList) : endsWithStr s suf = false := by
  unfold endsWithStr
  apply beq_false_of_ne
  intro heq
  have hmem : c ∈ s.toList.reverse.take suf.toList.length := heq ▸ List.mem_reverse.mpr hsuf
  exact hs (List.mem_reverse.mp (mem_of_mem_take hmem))

public theorem stripSuffixStr_none_of_char_not_mem {s suf : String} {c : Char}
    (hsuf : c ∈ suf.toList) (hs : c ∉ s.toList) : stripSuffixStr suf s = none := by
  unfold stripSuffixStr
  rw [endsWithStr_false_of_char_not_mem hsuf hs]
  rfl

public theorem endsWithStr_append_right {a b suf : String}
    (hlen : suf.toList.length ≤ b.toList.length) :
    endsWithStr (a ++ b) suf = endsWithStr b suf := by
  unfold endsWithStr
  rw [String.toList_append, List.reverse_append,
    List.take_append_of_le_length (by simpa using hlen)]

private theorem splitFirstChars_none_of_not_mem {sep : List Char} {c : Char} (hsep : c ∈ sep) :
    ∀ (acc rest : List Char), c ∉ rest → splitFirstChars sep acc rest = none
  | _, [], _ => rfl
  | acc, x :: xs, hnot => by
    unfold splitFirstChars
    have hneq : (x :: xs).take sep.length ≠ sep := fun heq =>
      hnot (mem_of_mem_take (heq ▸ hsep))
    rw [beq_false_of_ne hneq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact splitFirstChars_none_of_not_mem hsep (x :: acc) xs
      (fun hm => hnot (List.mem_cons_of_mem x hm))

public theorem splitFirstStr_none_of_char_not_mem {sep s : String} {c : Char}
    (hsep : c ∈ sep.toList) (hs : c ∉ s.toList) : splitFirstStr sep s = none := by
  unfold splitFirstStr
  split
  · rfl
  · exact splitFirstChars_none_of_not_mem hsep [] s.toList hs

private theorem splitFirstChars_of_head_not_mem (c : Char) (sepTail ys : List Char) :
    ∀ (xs acc : List Char), c ∉ xs →
      splitFirstChars (c :: sepTail) acc (xs ++ (c :: sepTail) ++ ys) =
        some (String.ofList (acc.reverse ++ xs), String.ofList ys)
  | [], acc, _ => by
    simp only [List.nil_append, List.cons_append, splitFirstChars, List.length_cons,
      List.take_succ_cons, List.take_left, beq_self_eq_true, ↓reduceIte, List.append_nil,
      List.drop_succ_cons, List.drop_left]
  | x :: xs, acc, hnot => by
    have hne : x ≠ c := fun h => hnot (h ▸ List.mem_cons_self)
    have hxs : c ∉ xs := fun hm => hnot (List.mem_cons_of_mem x hm)
    simp only [List.cons_append, List.append_assoc]
    unfold splitFirstChars
    have htake : (List.take (c :: sepTail).length (x :: (xs ++ (c :: (sepTail ++ ys)))) ==
        c :: sepTail) = false :=
      beq_false_of_ne (fun h => hne (List.cons.inj h).1)
    rw [htake]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ih := splitFirstChars_of_head_not_mem c sepTail ys xs (x :: acc) hxs
    simp only [List.append_assoc, List.cons_append] at ih
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

public theorem splitFirstStr_of_head_not_mem {sep a b : String} {c : Char}
    (hhd : sep.toList.head? = some c) (ha : c ∉ a.toList) :
    splitFirstStr sep (a ++ sep ++ b) = some (a, b) := by
  cases hsep : sep.toList with
  | nil => rw [hsep] at hhd; simp at hhd
  | cons c0 sepTail =>
    rw [hsep] at hhd
    injection hhd with hhd'
    subst hhd'
    have hne : sep.isEmpty = false := by
      rw [String.isEmpty_eq_false_iff]
      intro he; rw [he] at hsep; simp at hsep
    unfold splitFirstStr
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, String.toList_append, hsep]
    have h := splitFirstChars_of_head_not_mem c0 sepTail b.toList a.toList [] ha
    simpa [List.append_assoc, String.ofList_toList] using h

private theorem splitFirstChars_two_of_snd_not_mem (c1 c2 : Char) (hne : c1 ≠ c2)
    (ys : List Char) :
    ∀ (xs acc : List Char), c2 ∉ xs →
      splitFirstChars [c1, c2] acc (xs ++ [c1, c2] ++ ys) =
        some (String.ofList (acc.reverse ++ xs), String.ofList ys)
  | [], acc, _ => by
    simp [splitFirstChars]
  | [x], acc, _ => by
    have htake : (List.take ([c1, c2] : List Char).length (x :: c1 :: c2 :: ys) == [c1, c2]) =
        false :=
      beq_false_of_ne (fun h => hne (List.cons.inj (List.cons.inj h).2).1)
    simp only [List.cons_append, List.nil_append]
    unfold splitFirstChars
    rw [htake]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ih := splitFirstChars_two_of_snd_not_mem c1 c2 hne ys [] (x :: acc) (by simp)
    simp only [List.nil_append, List.cons_append] at ih
    rw [ih]
    simp only [List.reverse_cons, List.append_nil]
  | x1 :: x2 :: xs, acc, hnot => by
    have hx2 : x2 ≠ c2 := fun h => hnot (List.mem_cons_of_mem x1 (h ▸ List.mem_cons_self))
    have hrest : c2 ∉ x2 :: xs := fun hm => hnot (List.mem_cons_of_mem x1 hm)
    have htake : (List.take ([c1, c2] : List Char).length
        (x1 :: x2 :: (xs ++ c1 :: c2 :: ys)) == [c1, c2]) = false :=
      beq_false_of_ne (fun h => hx2 (List.cons.inj (List.cons.inj h).2).1)
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    unfold splitFirstChars
    rw [htake]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ih := splitFirstChars_two_of_snd_not_mem c1 c2 hne ys (x2 :: xs) (x1 :: acc) hrest
    simp only [List.cons_append, List.append_assoc, List.nil_append] at ih
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

public theorem splitFirstStr_two_of_snd_not_mem {c1 c2 : Char} {a b : String}
    (hne : c1 ≠ c2) (ha : c2 ∉ a.toList) :
    splitFirstStr (String.ofList [c1, c2]) (a ++ String.ofList [c1, c2] ++ b) = some (a, b) := by
  unfold splitFirstStr
  have hne_s : (String.ofList [c1, c2]).isEmpty = false := by
    rw [String.isEmpty_eq_false_iff]
    intro he
    have := congrArg String.toList he
    simp at this
  rw [hne_s]
  simp only [Bool.false_eq_true, ↓reduceIte, String.toList_append, String.toList_ofList]
  have h := splitFirstChars_two_of_snd_not_mem c1 c2 hne b.toList a.toList [] ha
  simpa [List.append_assoc, String.ofList_toList] using h

public theorem tokSplit_cons_space {t rest : String} (ht : CanonicalTok t) :
    tokSplit (t ++ " " ++ rest) = t :: tokSplit rest := by
  have hne_l : t.toList ≠ [] := fun hl => ht.1 (by rw [← String.ofList_toList (s := t), hl])
  unfold tokSplit
  rw [String.toList_append, String.toList_append]
  have hsp : (" " : String).toList = [' '] := by decide
  rw [hsp, List.append_assoc, List.singleton_append,
    tokSplitChars_cons_ws t.toList rest.toList ' ' (by decide) hne_l ht.2, String.ofList_toList]

public theorem tokSplit_append_space {a b : String} (ha : ∀ c ∈ a.toList, c ≠ ' ')
    (hne_a : a ≠ "") (haw : ∀ c ∈ a.toList, isAsciiWs c = false) :
    tokSplit (a ++ " " ++ b) = a :: tokSplit b :=
  let _ := ha
  tokSplit_cons_space ⟨hne_a, haw⟩

public theorem list_mapM_except_eq {α β : Type} (f : α → Except String β) (g : α → β)
    (xs : List α) (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.mapM_cons, hx, hxs, List.map_cons, bind, Except.bind, pure, Except.pure]

public theorem list_mapM_ok_id {α β : Type} (parse : β → Except String α) (pretty : α → β)
    (xs : List α) (h : ∀ x ∈ xs, parse (pretty x) = .ok x) :
    (xs.map pretty).mapM parse = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.mapM_cons, hx, hxs, bind, Except.bind, pure, Except.pure]

/-! ## Parametric Radix Formatting & Round-Trip Lemmas (`base > 1`) -/

/-- Parse digits in base `base` using `parseDigit`, accumulating into `acc`. -/
@[expose] public def parseRadixAux (base : Nat) (parseDigit : Char → Option Nat)
    (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match parseDigit c with
    | none => none
    | some d => parseRadixAux base parseDigit (acc * base + d) cs

/-- Format a positive natural number in base `base > 1` using `digitCh` (`0` maps to `[]`). -/
@[expose] public def natToRadixCharsPos (base : Nat) (hbase : 1 < base)
    (digitCh : Nat → Char) (n : Nat) : List Char :=
  if h : n = 0 then []
  else
    have _ : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) hbase
    natToRadixCharsPos base hbase digitCh (n / base) ++ [digitCh (n % base)]
termination_by n

public theorem parseRadixAux_append (base : Nat) (parseDigit : Char → Option Nat)
    (acc : Nat) (xs ys : List Char) :
    parseRadixAux base parseDigit acc (xs ++ ys) =
      match parseRadixAux base parseDigit acc xs with
      | none => none
      | some acc' => parseRadixAux base parseDigit acc' ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.cons_append, parseRadixAux]
    cases parseDigit c with
    | none => rfl
    | some d => exact ih (acc * base + d)

public theorem parseRadixAux_natToRadixCharsPos (base : Nat) (hbase : 1 < base)
    (parseDigit : Char → Option Nat) (digitCh : Nat → Char)
    (hrt : ∀ {d}, d < base → parseDigit (digitCh d) = some d)
    (n : Nat) (hn : n ≠ 0) (acc : Nat) :
    parseRadixAux base parseDigit acc (natToRadixCharsPos base hbase digitCh n) =
      some (acc * base ^ (natToRadixCharsPos base hbase digitCh n).length + n) := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    rw [natToRadixCharsPos.eq_def]
    simp only [hn, ↓reduceDIte]
    rw [parseRadixAux_append]
    by_cases hq : n / base = 0
    · have hpos : natToRadixCharsPos base hbase digitCh (n / base) = [] := by
        rw [natToRadixCharsPos.eq_def]; simp [hq]
      rw [hpos]
      have hmodLt : n % base < base := Nat.mod_lt n (by omega)
      simp only [List.nil_append, List.length_singleton, Nat.pow_one, parseRadixAux, hrt hmodLt]
      congr 1
      have hdm := Nat.div_add_mod n base
      rw [hq, Nat.mul_zero, Nat.zero_add] at hdm
      omega
    · have hdiv : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hbase
      rw [ih (n / base) hdiv hq acc]
      have hmodLt : n % base < base := Nat.mod_lt n (by omega)
      simp only [parseRadixAux, hrt hmodLt, List.length_append, List.length_singleton, Nat.pow_succ]
      congr 1
      have hdm : n / base * base + n % base = n := by
        have := Nat.div_add_mod n base; rw [Nat.mul_comm] at this; exact this
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, hdm]

public theorem natToRadixCharsPos_chars (base : Nat) (hbase : 1 < base)
    (digitCh : Nat → Char) (n : Nat) :
    ∀ c ∈ natToRadixCharsPos base hbase digitCh n, ∃ d, c = digitCh d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToRadixCharsPos.eq_def]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceDIte]; intro c hc; simp at hc
    · simp only [hn, ↓reduceDIte]
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · exact ih (n / base) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hbase) c hc1
      · simp only [List.mem_singleton] at hc2
        exact ⟨n % base, hc2⟩

end LeanQbe.T.Examples.Xed.Spec.Lex
