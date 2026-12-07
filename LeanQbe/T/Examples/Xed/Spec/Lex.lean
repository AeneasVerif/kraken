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

end LeanQbe.T.Examples.Xed.Spec.Lex
