/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex

/-!
# Intel XED Metadata Parsers (Part 1: `MetaParser1.lean`)

Total recursive-descent parsers, pretty-printers, and structural lossless
round-trip theorems (`parse (pretty ast) = .ok ast`, `<= std3`) for:
- `all-state.txt` (`StateMacro`)
- `all-fields.txt` (`FieldDecl`)
- `all-registers.txt` (`RegDecl`)
- `all-widths.txt` (`WidthDecl`)
- `all-extra-widths.txt` (`ExtraWidthDecl`)
- `all-element-types.txt` (`ElemType`)
- `all-pointer-names.txt` (`PtrName`)
- `metaenum` files (`*enum.txt`, `all-element-type-base.txt`, `all-errors.txt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.MetaParser1

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex

-- ============================================================================
-- 1. Numeric Helpers, Safe Token Predicates, and Line-List Combinators
-- ============================================================================

/-- Convert a decimal digit `< 10` to its ASCII character. -/
@[expose] public def digitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat ('0'.toNat + d) else '9'

/-- Parse an ASCII decimal digit character. -/
@[expose] public def parseDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else none

@[expose] public def parseDecAux (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match parseDigit? c with
    | none => none
    | some d => parseDecAux (acc * 10 + d) cs

/-- Parse a non-empty unsigned decimal integer string. -/
@[expose] public def parseNat? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => parseDecAux 0 cs

@[expose] public def natToDecCharsPos (n : Nat) : List Char :=
  if _h : n = 0 then []
  else natToDecCharsPos (n / 10) ++ [digitChar (n % 10)]
termination_by n

@[expose] public def natToDecChars (n : Nat) : List Char :=
  if n = 0 then ['0'] else natToDecCharsPos n

/-- Format a natural number as canonical decimal text. -/
@[expose] public def prettyNat (n : Nat) : String :=
  String.ofList (natToDecChars n)

/-- Parse a signed decimal integer string (optional leading `-`). -/
@[expose] public def parseInt? (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | c :: cs =>
    if c == '-' then
      match cs with
      | [] => none
      | _ => (parseDecAux 0 cs).map fun n => - (n : Int)
    else
      (parseDecAux 0 (c :: cs)).map fun n => (n : Int)

/-- Format a signed integer as canonical decimal text. -/
@[expose] public def prettyInt (i : Int) : String :=
  if i < 0 then "-" ++ prettyNat i.natAbs else prettyNat i.toNat

/-- Parse a list of lines using a per-line parser. -/
@[expose] public def parseLineList {α : Type} (p : String → Except String α) :
    List String → Except String (List α)
  | [] => .ok []
  | l :: ls => do
    let a ← p l
    let rest ← parseLineList p ls
    .ok (a :: rest)

export LeanQbe.T.Examples.Xed.Spec.Lex
  (isSafeTok isSafePlainTok SafeTok SafePlainTok
   safeTok_of_isSafeTok safePlainTok_of_isSafePlainTok)

private theorem digitChar_toNat {d : Nat} (hd : d < 10) : (digitChar d).toNat = 48 + d := by
  have hval : (48 + d).isValidChar := Or.inl (by omega)
  simp only [digitChar, hd, ↓reduceIte]; change (Char.ofNat (48 + d)).toNat = 48 + d
  simp only [Char.ofNat, hval, ↓reduceDIte, Char.toNat, Char.ofNatAux, UInt32.toNat]; rfl

private theorem digitChar_is_digit (d : Nat) :
    ('0' ≤ digitChar d && digitChar d ≤ '9') = true := by
  by_cases hd : d < 10
  · have hto := digitChar_toNat hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def]
    change 48 ≤ (digitChar d).toNat ∧ (digitChar d).toNat ≤ 57; omega
  · unfold digitChar; simp [hd]

public theorem parseDigit_digitChar {d : Nat} (hd : d < 10) :
    parseDigit? (digitChar d) = some d := by
  unfold parseDigit?; rw [digitChar_is_digit d]; simp only [↓reduceIte]
  have hto := digitChar_toNat hd; congr 1; change (digitChar d).toNat - 48 = d; omega

private theorem parseDecAux_append (acc : Nat) (xs ys : List Char) :
    parseDecAux acc (xs ++ ys) =
      match parseDecAux acc xs with
      | none => none
      | some acc' => parseDecAux acc' ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c xs ih =>
    dsimp only [List.cons_append, parseDecAux]
    cases parseDigit? c with
    | none => rfl
    | some d => exact ih (acc * 10 + d)

private theorem parseDecAux_natToDecCharsPos (n : Nat) (hn : n ≠ 0) (acc : Nat) :
    parseDecAux acc (natToDecCharsPos n) =
      some (acc * 10 ^ (natToDecCharsPos n).length + n) := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    rw [natToDecCharsPos.eq_def]
    simp only [hn, ↓reduceDIte]
    rw [parseDecAux_append]
    by_cases hq : n / 10 = 0
    · have hpos : natToDecCharsPos (n / 10) = [] := by
        rw [natToDecCharsPos.eq_def]; simp [hq]
      rw [hpos]; dsimp only [List.nil_append, parseDecAux]
      rw [parseDigit_digitChar (Nat.mod_lt n (by omega))]; dsimp only [parseDecAux]
      simp only [List.length_singleton, Nat.pow_one]; congr 1; omega
    · have hdiv : n / 10 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [ih (n / 10) hdiv hq acc]; dsimp only [parseDecAux]
      rw [parseDigit_digitChar (Nat.mod_lt n (by omega))]; dsimp only [parseDecAux]
      simp only [List.length_append, List.length_singleton, Nat.pow_succ]
      congr 1; have hdm : n / 10 * 10 + n % 10 = n := by omega
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, hdm]

public theorem parseNat_prettyNat (n : Nat) : parseNat? (prettyNat n) = some n := by
  unfold parseNat? prettyNat natToDecChars
  rw [String.toList_ofList]
  by_cases hn : n = 0
  · subst hn; decide
  · simp only [hn, ↓reduceIte]
    have hpos : natToDecCharsPos n ≠ [] := by
      rw [natToDecCharsPos.eq_def]; simp [hn]
    cases hcs : natToDecCharsPos n with
    | nil => exact False.elim (hpos hcs)
    | cons c cs =>
      have h1 := parseDecAux_natToDecCharsPos n hn 0
      rw [hcs] at h1
      simpa using h1

private theorem natToDecCharsPos_chars (n : Nat) :
    ∀ c ∈ natToDecCharsPos n, ∃ d, c = digitChar d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToDecCharsPos.eq_def]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceDIte]; intro c hc; simp at hc
    · simp only [hn, ↓reduceDIte]
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · exact ih (n / 10) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) c hc1
      · simp only [List.mem_singleton] at hc2
        exact ⟨n % 10, hc2⟩

public theorem prettyNat_chars (n : Nat) :
    ∀ c ∈ (prettyNat n).toList, ∃ d, c = digitChar d := by
  unfold prettyNat natToDecChars
  rw [String.toList_ofList]
  split
  · intro c hc; simp only [List.mem_singleton] at hc; exact ⟨0, hc⟩
  · exact natToDecCharsPos_chars n

public theorem prettyNat_not_mem (n : Nat) (c : Char)
    (h : ('0' ≤ c && c ≤ '9') = false := by decide) : c ∉ (prettyNat n).toList := by
  intro hm
  obtain ⟨d, rfl⟩ := prettyNat_chars n c hm
  rw [digitChar_is_digit d] at h
  contradiction

public theorem prettyNat_no_minus (n : Nat) : '-' ∉ (prettyNat n).toList :=
  prettyNat_not_mem n '-'

public theorem prettyNat_safe (n : Nat) : SafePlainTok (prettyNat n) := by
  have hne : prettyNat n ≠ "" := fun h => by
    have hp := parseNat_prettyNat n; rw [h] at hp; cases hp
  refine ⟨⟨⟨hne, fun c hc => ?_⟩, prettyNat_not_mem n '#', prettyNat_not_mem n '\\'⟩,
    prettyNat_not_mem n '/', prettyNat_not_mem n ':'⟩
  have hne' : ∀ k : Char, ('0' ≤ k && k ≤ '9') = false → c ≠ k :=
    fun k hk e => prettyNat_not_mem n k hk (e ▸ hc)
  simp only [isAsciiWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨⟨hne' ' ' (by decide), hne' '\t' (by decide)⟩, hne' '\r' (by decide)⟩,
    hne' '\n' (by decide)⟩, hne' '\x0b' (by decide)⟩, hne' '\x0c' (by decide)⟩

public theorem parseInt_prettyInt (i : Int) : parseInt? (prettyInt i) = some i := by
  unfold parseInt? prettyInt
  by_cases hlt : i < 0 <;> simp only [hlt, ↓reduceIte]
  · have hp := parseNat_prettyNat i.natAbs; rw [String.toList_append]
    cases hcs : (prettyNat i.natAbs).toList with
    | nil => unfold parseNat? at hp; rw [hcs] at hp; cases hp
    | cons c cs =>
      unfold parseNat? at hp; rw [hcs] at hp; dsimp only at hp
      rw [show ("-" : String).toList = ['-'] by decide, List.singleton_append]; dsimp only
      rw [beq_self_eq_true]; simp only [↓reduceIte]
      rw [hp]; exact congrArg some (by omega : -(i.natAbs : Int) = i)
  · have hp := parseNat_prettyNat i.toNat
    cases hcs : (prettyNat i.toNat).toList with
    | nil => unfold parseNat? at hp; rw [hcs] at hp; cases hp
    | cons c cs =>
      have hne : (c == '-') = false := beq_false_of_ne
        (fun hc => prettyNat_no_minus i.toNat (hcs ▸ hc ▸ List.mem_cons_self))
      unfold parseNat? at hp; rw [hcs] at hp; dsimp only at hp ⊢
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hp]; exact congrArg some (by omega : (i.toNat : Int) = i)

public theorem prettyInt_safe (i : Int) : SafePlainTok (prettyInt i) := by
  unfold prettyInt
  split
  · exact safePlainTok_append (safePlainTok_of_isSafePlainTok (by decide)) (prettyNat_safe _)
  · exact prettyNat_safe _

/-- Joining a non-empty `SafeTok` list with `" "` yields a `CanonicalLine`. -/
public theorem joinSpaces_canonicalLine {toks : List String} (hne : toks ≠ [])
    (h : ∀ t ∈ toks, SafeTok t) : CanonicalLine (joinWith " " toks) :=
  joinWith_canonicalLine hne (fun t ht => CanonicalLine.of_safeTok (h t ht))

public theorem parseLineList_pretty {α : Type} (wf : α → Prop)
    (p : String → Except String α) (pr : α → String)
    (hLine : ∀ a, wf a → p (pr a) = .ok a)
    (hCanon : ∀ a, wf a → CanonicalLine (pr a)) :
    ∀ xs, (∀ a ∈ xs, wf a) →
      parseLineList p (preprocessString false (joinWith "\n" (xs.map pr))) = .ok xs := by
  intro xs hxs
  rw [preprocessString_canonical false (xs.map pr) (fun l hl => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    exact hCanon a (hxs a ha))]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ xs, wf y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    dsimp only [List.map, parseLineList]
    rw [hLine x hx]
    simp only [bind, Except.bind, ih hrest]

private theorem tokSplit_join_safe {toks : List String} (h : ∀ t ∈ toks, SafeTok t) :
    tokSplit (joinWith " " toks) = toks :=
  tokSplit_join_canonical toks (fun t ht => (h t ht).1)

private theorem safeToks3 {a b c : String} (ha : SafeTok a) (hb : SafeTok b) (hc : SafeTok c) :
    ∀ t ∈ [a, b, c], SafeTok t := by
  simp [ha, hb, hc]

private theorem parseTokLines_pretty {α : Type} {wf : α → Prop}
    {p : String → Except String α} {toks : α → List String}
    (hLine : ∀ a, wf a → p (joinWith " " (toks a)) = .ok a)
    (hNe : ∀ a, wf a → toks a ≠ [])
    (hSafe : ∀ a, wf a → ∀ t ∈ toks a, SafeTok t)
    (xs : List α) (hxs : ∀ a ∈ xs, wf a) :
    parseLineList p (preprocessString false
      (joinWith "\n" (xs.map fun a => joinWith " " (toks a)))) = .ok xs :=
  parseLineList_pretty wf p (fun a => joinWith " " (toks a)) hLine
    (fun a ha => joinSpaces_canonicalLine (hNe a ha) (hSafe a ha)) xs hxs

-- ============================================================================
-- 2. `all-state.txt` Parser & Pretty-Printer
-- ============================================================================

@[expose] public def parseStateLine (l : String) : Except String StateMacro :=
  match tokSplit l with
  | k :: v :: vs => .ok { name := k, tokens := v :: vs }
  | _ => .error s!"invalid state macro line: {l}"

@[expose] public def prettyStateLine (m : StateMacro) : String :=
  joinWith " " (m.name :: m.tokens)

@[expose] public def parseStateLines (ls : List String) : Except String (List StateMacro) :=
  parseLineList parseStateLine ls

@[expose] public def parseState (s : String) : Except String (List StateMacro) :=
  parseStateLines (preprocessString false s)

@[expose] public def parseStateBytes (raw : ByteArray) : Except String (List StateMacro) := do
  let ls ← preprocessBytes false raw
  parseStateLines ls

@[expose] public def prettyState (ms : List StateMacro) : String :=
  joinWith "\n" (ms.map prettyStateLine)

@[expose] public def StateMacroWf (m : StateMacro) : Prop :=
  SafeTok m.name ∧ m.tokens ≠ [] ∧ ∀ t ∈ m.tokens, SafeTok t

private theorem stateToks_safe {m : StateMacro} (hm : StateMacroWf m) :
    ∀ t ∈ m.name :: m.tokens, SafeTok t :=
  List.forall_mem_cons.mpr ⟨hm.1, hm.2.2⟩

public theorem parseStateLine_pretty (m : StateMacro) (hm : StateMacroWf m) :
    parseStateLine (prettyStateLine m) = .ok m := by
  unfold parseStateLine prettyStateLine
  rw [tokSplit_join_safe (stateToks_safe hm)]
  rcases m with ⟨nm, _ | ⟨v, vs⟩⟩
  · exact False.elim (hm.2.1 rfl)
  · rfl

public theorem parseState_pretty (ms : List StateMacro) (hms : ∀ m ∈ ms, StateMacroWf m) :
    parseState (prettyState ms) = .ok ms :=
  parseTokLines_pretty parseStateLine_pretty (fun _ _ => by simp)
    (fun _ hm => stateToks_safe hm) ms hms

-- ============================================================================
-- 3. `all-fields.txt` Parser & Pretty-Printer
-- ============================================================================

@[expose] public def parseFieldVis (s : String) : Except String FieldVis :=
  if s == "SUPPRESSED" then .ok .suppressed else if s == "EXPLICIT" then .ok .explicit
  else .error s!"invalid field visibility: {s}"

@[expose] public def prettyFieldVis : FieldVis → String
  | .suppressed => "SUPPRESSED" | .explicit => "EXPLICIT"

@[expose] public def parseFieldPrint (s : String) : Except String FieldPrint :=
  if s == "NOPRINT" then .ok .noprint else if s == "PRINT" then .ok .print
  else .error s!"invalid field print: {s}"

@[expose] public def prettyFieldPrint : FieldPrint → String
  | .noprint => "NOPRINT" | .print => "PRINT"

@[expose] public def parseFieldScope (s : String) : Except String FieldScope :=
  if s == "INTERNAL" then .ok .internal else if s == "PUBLIC" then .ok .public_
  else .error s!"invalid field scope: {s}"

@[expose] public def prettyFieldScope : FieldScope → String
  | .internal => "INTERNAL" | .public_ => "PUBLIC"

@[expose] public def parseFieldIo (s : String) : Except String FieldIo :=
  match ([("DO", .do_), ("DI", .di), ("DS", .ds), ("EO", .eo), ("EI", .ei)] :
      List (String × FieldIo)).lookup s with
  | some io => .ok io | none => .error s!"invalid field IO: {s}"

@[expose] public def prettyFieldIo : FieldIo → String
  | .do_ => "DO" | .di => "DI" | .ds => "DS"
  | .eo => "EO" | .ei => "EI"

@[expose] public def parseFieldLine (l : String) : Except String FieldDecl := do
  match tokSplit l with
  | [nm, kindS, ctype, bitsS, visS, prS, scS, dIoS, eIoS] =>
    if kindS != "SCALAR" then .error s!"invalid field line: {l}"
    else
      let some bits := parseNat? bitsS | .error s!"invalid field bits: {bitsS}"
      let vis ← parseFieldVis visS
      let pm ← parseFieldPrint prS
      let sc ← parseFieldScope scS
      let dIo ← parseFieldIo dIoS
      let eIo ← parseFieldIo eIoS
      .ok { name := nm, ctype := ctype, bits := bits, vis := vis,
            printMode := pm, scope := sc, decIo := dIo, encIo := eIo }
  | _ => .error s!"invalid field line: {l}"

@[expose] public def prettyFieldLine (f : FieldDecl) : String :=
  joinWith " " [f.name, "SCALAR", f.ctype, prettyNat f.bits, prettyFieldVis f.vis,
    prettyFieldPrint f.printMode, prettyFieldScope f.scope,
    prettyFieldIo f.decIo, prettyFieldIo f.encIo]

@[expose] public def parseFields (s : String) : Except String (List FieldDecl) :=
  parseLineList parseFieldLine (preprocessString false s)

@[expose] public def parseFieldsBytes (raw : ByteArray) : Except String (List FieldDecl) := do
  let ls ← preprocessBytes false raw
  parseLineList parseFieldLine ls

@[expose] public def prettyFields (fs : List FieldDecl) : String :=
  joinWith "\n" (fs.map prettyFieldLine)

@[expose] public def FieldDeclWf (f : FieldDecl) : Prop :=
  SafeTok f.name ∧ SafeTok f.ctype

private theorem fieldToks_safe {f : FieldDecl} (hf : FieldDeclWf f) :
    ∀ t ∈ [f.name, "SCALAR", f.ctype, prettyNat f.bits, prettyFieldVis f.vis,
      prettyFieldPrint f.printMode, prettyFieldScope f.scope,
      prettyFieldIo f.decIo, prettyFieldIo f.encIo], SafeTok t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hf.1, safeTok_of_isSafeTok (by decide), hf.2, (prettyNat_safe f.bits).1,
    ?_, ?_, ?_, ?_, ?_⟩
  · cases f.vis <;> exact safeTok_of_isSafeTok (by decide)
  · cases f.printMode <;> exact safeTok_of_isSafeTok (by decide)
  · cases f.scope <;> exact safeTok_of_isSafeTok (by decide)
  · cases f.decIo <;> exact safeTok_of_isSafeTok (by decide)
  · cases f.encIo <;> exact safeTok_of_isSafeTok (by decide)

private theorem parseFieldVis_pretty (v : FieldVis) :
    parseFieldVis (prettyFieldVis v) = .ok v := by cases v <;> rfl

private theorem parseFieldPrint_pretty (p : FieldPrint) :
    parseFieldPrint (prettyFieldPrint p) = .ok p := by cases p <;> rfl

private theorem parseFieldScope_pretty (s : FieldScope) :
    parseFieldScope (prettyFieldScope s) = .ok s := by cases s <;> rfl

private theorem parseFieldIo_pretty (io : FieldIo) :
    parseFieldIo (prettyFieldIo io) = .ok io := by cases io <;> rfl

public theorem parseFieldLine_pretty (f : FieldDecl) (hf : FieldDeclWf f) :
    parseFieldLine (prettyFieldLine f) = .ok f := by
  unfold parseFieldLine prettyFieldLine; rw [tokSplit_join_safe (fieldToks_safe hf)]; dsimp only
  rw [show ("SCALAR" != "SCALAR") = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [parseNat_prettyNat, parseFieldVis_pretty, parseFieldPrint_pretty,
    parseFieldScope_pretty, parseFieldIo_pretty, parseFieldIo_pretty]; rfl

public theorem parseFields_pretty (fs : List FieldDecl) (hfs : ∀ f ∈ fs, FieldDeclWf f) :
    parseFields (prettyFields fs) = .ok fs :=
  parseTokLines_pretty parseFieldLine_pretty (fun _ _ => by simp)
    (fun _ hf => fieldToks_safe hf) fs hfs

-- ============================================================================
-- 4. `all-registers.txt` Parser & Pretty-Printer
-- ============================================================================

@[expose] public def parseRegWidth (s : String) : Except String RegWidth :=
  if s == "NA" then .ok .na
  else if s == "32/64" then .ok .pair32_64
  else match parseNat? s with
    | some n => .ok (.fixed n)
    | none => .error s!"invalid register width: {s}"

@[expose] public def prettyRegWidth : RegWidth → String
  | .fixed n => prettyNat n
  | .pair32_64 => "32/64"
  | .na => "NA"

@[expose] public def parseEnclosing (s : String) : Except String (String × Option String) :=
  match splitOnChar '/' s with
  | [a] => .ok (a, none)
  | [a, b] => .ok (a, some b)
  | _ => .error s!"invalid enclosing register spec: {s}"

@[expose] public def prettyEnclosing (e1 : String) (e2 : Option String) : String :=
  match e2 with
  | none => e1
  | some s2 => e1 ++ "/" ++ s2

@[expose] public def parseRegLine (l : String) : Except String RegDecl := do
  match tokSplit l with
  | nm :: cls :: wS :: rest =>
    if rest.length > 4 then .error s!"invalid register line: {l}"
    else
      let w ← parseRegWidth wS
      match rest with
      | [] => .ok ⟨nm, cls, w, none, none, none, none, none⟩
      | encS :: rest1 =>
        let (e1, e2) ← parseEnclosing encS
        match rest1 with
        | [] => .ok ⟨nm, cls, w, some e1, e2, none, none, none⟩
        | idS :: rest2 =>
          let some rid := parseNat? idS | .error s!"invalid reg id: {idS}"
          match rest2 with
          | [] => .ok ⟨nm, cls, w, some e1, e2, some rid, none, none⟩
          | [kindS] => .ok ⟨nm, cls, w, some e1, e2, some rid, some kindS, none⟩
          | [kindS, prS] => .ok ⟨nm, cls, w, some e1, e2, some rid, some kindS, some prS⟩
          | _ => .error s!"invalid register line: {l}"
  | _ => .error s!"invalid register line: {l}"

@[expose] public def prettyRegToks (r : RegDecl) : List String :=
  let base := [r.name, r.regClass, prettyRegWidth r.width]
  match r.enclosing with
  | none => base
  | some e1 =>
    let enc := prettyEnclosing e1 r.enclSecondary
    match r.regId with
    | none => cond (r.idKind.isNone && r.printName.isNone) (base ++ [enc]) base
    | some rid =>
      let rS := prettyNat rid
      match r.idKind with
      | none => cond r.printName.isNone (base ++ [enc, rS]) base
      | some k =>
        match r.printName with
        | none => base ++ [enc, rS, k]
        | some p => base ++ [enc, rS, k, p]

@[expose] public def prettyRegLine (r : RegDecl) : String :=
  joinWith " " (prettyRegToks r)

@[expose] public def parseRegisters (s : String) : Except String (List RegDecl) :=
  parseLineList parseRegLine (preprocessString false s)

@[expose] public def parseRegistersBytes (raw : ByteArray) : Except String (List RegDecl) := do
  let ls ← preprocessBytes false raw
  parseLineList parseRegLine ls

@[expose] public def prettyRegisters (rs : List RegDecl) : String :=
  joinWith "\n" (rs.map prettyRegLine)

@[expose] public def RegDeclWf (r : RegDecl) : Prop :=
  SafeTok r.name ∧ SafeTok r.regClass ∧
  (∀ e1, r.enclosing = some e1 → SafePlainTok e1) ∧
  (∀ e2, r.enclSecondary = some e2 → SafePlainTok e2) ∧
  (∀ k, r.idKind = some k → SafeTok k) ∧
  (∀ p, r.printName = some p → SafeTok p) ∧
  (r.enclSecondary.isSome → r.enclosing.isSome) ∧
  (r.regId.isSome → r.enclosing.isSome) ∧
  (r.idKind.isSome → r.regId.isSome) ∧
  (r.printName.isSome → r.idKind.isSome)

private theorem parseRegWidth_pretty (w : RegWidth) :
    parseRegWidth (prettyRegWidth w) = .ok w := by
  cases w with
  | pair32_64 | na => rfl
  | fixed n =>
    have hna : (prettyNat n == "NA") = false :=
      beq_false_of_ne (fun h => (prettyNat_not_mem n 'N') (by rw [h]; decide))
    have h32 : (prettyNat n == "32/64") = false :=
      beq_false_of_ne (fun h => (prettyNat_not_mem n '/') (by rw [h]; decide))
    unfold parseRegWidth prettyRegWidth
    rw [hna, h32]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [parseNat_prettyNat]

private theorem parseEnclosing_pretty (e1 : String) (e2 : Option String)
    (h1 : SafePlainTok e1) (h2 : ∀ s, e2 = some s → SafePlainTok s) :
    parseEnclosing (prettyEnclosing e1 e2) = .ok (e1, e2) := by
  cases e2 with
  | none =>
    have h := splitOnChar_joinWith '/' [e1] (by simp) (by simpa using h1.2.1)
    unfold joinWith at h
    unfold parseEnclosing prettyEnclosing; dsimp only; rw [h]
  | some s2 =>
    have h := splitOnChar_joinWith '/' [e1, s2] (by simp) (by simp [h1.2.1, (h2 s2 rfl).2.1])
    change splitOnChar '/' (e1 ++ "/" ++ s2) = [e1, s2] at h
    unfold parseEnclosing prettyEnclosing; dsimp only; rw [h]

private theorem prettyEnclosing_safe (e1 : String) (e2 : Option String)
    (h1 : SafePlainTok e1) (h2 : ∀ s, e2 = some s → SafePlainTok s) :
    SafeTok (prettyEnclosing e1 e2) := by
  cases e2 with
  | none => exact h1.1
  | some s2 =>
    exact safeTok_append (safeTok_append h1.1 (safeTok_of_isSafeTok (by decide))) (h2 s2 rfl).1

private theorem prettyRegToks_safe (r : RegDecl) (hr : RegDeclWf r) :
    prettyRegToks r ≠ [] ∧ ∀ t ∈ prettyRegToks r, SafeTok t := by
  rcases hr with ⟨hn, hc, he1, he2, hk, hp, _, _, _, _⟩
  have hw : SafeTok (prettyRegWidth r.width) := by
    cases r.width with
    | fixed n => exact (prettyNat_safe n).1
    | pair32_64 | na => exact safeTok_of_isSafeTok (by decide)
  unfold prettyRegToks
  cases he : r.enclosing with
  | none => simp [hn, hc, hw]
  | some e1 =>
    have henc := prettyEnclosing_safe e1 r.enclSecondary (he1 e1 he) he2
    cases hrid : r.regId with
    | none => cases r.idKind <;> cases r.printName <;> simp [hn, hc, hw, henc]
    | some rid =>
      cases hk' : r.idKind with
      | none => cases r.printName <;> simp [hn, hc, hw, henc, (prettyNat_safe rid).1]
      | some k =>
        cases hp' : r.printName with
        | none => simp [hn, hc, hw, henc, (prettyNat_safe rid).1, hk k hk']
        | some p => simp [hn, hc, hw, henc, (prettyNat_safe rid).1, hk k hk', hp p hp']

public theorem parseRegLine_pretty (r : RegDecl) (hr : RegDeclWf r) :
    parseRegLine (prettyRegLine r) = .ok r := by
  have ⟨_, hts⟩ := prettyRegToks_safe r hr
  rcases hr with ⟨_, _, he1, he2, _, _, hse, hre, hkr, hpk⟩
  unfold parseRegLine prettyRegLine
  rw [tokSplit_join_safe hts]
  rcases r with ⟨nm, cls, w, _ | e1, encl2, _ | n, _ | k, _ | p⟩
  · cases encl2 with
    | none =>
      dsimp only [prettyRegToks]
      rw [parseRegWidth_pretty]; rfl
    | some _ => simp at hse
  all_goals
    try (simp at hse hre hkr hpk; done)
  all_goals
    dsimp only [prettyRegToks, Option.isNone, Bool.and, cond,
      List.cons_append, List.nil_append]
    rw [parseRegWidth_pretty, parseEnclosing_pretty _ _ (he1 _ rfl) he2]
    try rw [parseNat_prettyNat]
    rfl

public theorem parseRegisters_pretty (rs : List RegDecl) (hrs : ∀ r ∈ rs, RegDeclWf r) :
    parseRegisters (prettyRegisters rs) = .ok rs :=
  parseTokLines_pretty parseRegLine_pretty (fun r hr => (prettyRegToks_safe r hr).1)
    (fun r hr => (prettyRegToks_safe r hr).2) rs hrs

-- ============================================================================
-- 5. `all-widths.txt`, `all-extra-widths.txt`, `all-element-types.txt`, `all-pointer-names.txt`
-- ============================================================================

@[expose] public def parseWidthAtom (s : String) : Except String WidthAtom :=
  if endsWithStr s "bits" then
    let pfx := String.ofList (s.toList.take (s.toList.length - 4))
    match parseNat? pfx with
    | some n => .ok (.bits n)
    | none => .error s!"invalid bit width atom: {s}"
  else
    match parseNat? s with
    | some n => .ok (.bytes n)
    | none => .error s!"invalid byte width atom: {s}"

@[expose] public def prettyWidthAtom : WidthAtom → String
  | .bits n => prettyNat n ++ "bits"
  | .bytes n => prettyNat n

@[expose] public def parseWidthLine (l : String) : Except String WidthDecl := do
  match tokSplit l with
  | [nm, xt, w16S] =>
    let w16 ← parseWidthAtom w16S
    .ok ⟨nm, xt, w16, none⟩
  | [nm, xt, w16S, w32S, w64S] =>
    let w16 ← parseWidthAtom w16S
    let w32 ← parseWidthAtom w32S
    let w64 ← parseWidthAtom w64S
    .ok ⟨nm, xt, w16, some (w32, w64)⟩
  | _ => .error s!"invalid width line: {l}"

@[expose] public def prettyWidthToks (w : WidthDecl) : List String :=
  match w.scaled with
  | none => [w.name, w.xtype, prettyWidthAtom w.w16]
  | some (w32, w64) =>
    [w.name, w.xtype, prettyWidthAtom w.w16, prettyWidthAtom w32, prettyWidthAtom w64]

@[expose] public def prettyWidthLine (w : WidthDecl) : String :=
  joinWith " " (prettyWidthToks w)

@[expose] public def parseWidths (s : String) : Except String (List WidthDecl) :=
  parseLineList parseWidthLine (preprocessString false s)

@[expose] public def parseWidthsBytes (raw : ByteArray) : Except String (List WidthDecl) := do
  let ls ← preprocessBytes false raw
  parseLineList parseWidthLine ls

@[expose] public def prettyWidths (ws : List WidthDecl) : String :=
  joinWith "\n" (ws.map prettyWidthLine)

@[expose] public def WidthDeclWf (w : WidthDecl) : Prop :=
  SafeTok w.name ∧ SafeTok w.xtype

private theorem prettyWidthAtom_safe (a : WidthAtom) : SafeTok (prettyWidthAtom a) := by
  cases a with
  | bytes n => exact (prettyNat_safe n).1
  | bits n => exact safeTok_append (prettyNat_safe n).1 (safeTok_of_isSafeTok (by decide))

private theorem parseWidthAtom_pretty (a : WidthAtom) :
    parseWidthAtom (prettyWidthAtom a) = .ok a := by
  unfold parseWidthAtom prettyWidthAtom
  cases a with
  | bytes n =>
    rw [endsWithStr_false_of_char_not_mem (c := 's') (by decide) (prettyNat_not_mem n 's')]
    simp [parseNat_prettyNat]
  | bits n =>
    rw [endsWithStr_eq]
    simp [String.toList_append, String.ofList_toList, parseNat_prettyNat]

private theorem widthToks_safe {w : WidthDecl} (hw : WidthDeclWf w) :
    prettyWidthToks w ≠ [] ∧ ∀ t ∈ prettyWidthToks w, SafeTok t := by
  unfold prettyWidthToks
  cases w.scaled with
  | none =>
    simp [hw.1, hw.2, prettyWidthAtom_safe]
  | some p =>
    rcases p with ⟨w32, w64⟩
    simp [hw.1, hw.2, prettyWidthAtom_safe]

public theorem parseWidthLine_pretty (w : WidthDecl) (hw : WidthDeclWf w) :
    parseWidthLine (prettyWidthLine w) = .ok w := by
  unfold parseWidthLine prettyWidthLine
  rw [tokSplit_join_safe (widthToks_safe hw).2]
  rcases w with ⟨nm, xt, w16, _ | ⟨w32, w64⟩⟩
  · dsimp only [prettyWidthToks]; rw [parseWidthAtom_pretty]; rfl
  · dsimp only [prettyWidthToks]
    rw [parseWidthAtom_pretty]; dsimp only [bind, Except.bind]
    rw [parseWidthAtom_pretty]; dsimp only [bind, Except.bind]
    rw [parseWidthAtom_pretty]

public theorem parseWidths_pretty (ws : List WidthDecl) (hws : ∀ w ∈ ws, WidthDeclWf w) :
    parseWidths (prettyWidths ws) = .ok ws :=
  parseTokLines_pretty parseWidthLine_pretty (fun _ hw => (widthToks_safe hw).1)
    (fun _ hw => (widthToks_safe hw).2) ws hws

-- `all-extra-widths.txt`

@[expose] public def parseExtraWidthKind (s : String) : Except String ExtraWidthKind :=
  match ([("nt", .nt), ("reg", .reg), ("imm_const", .immConst)] :
      List (String × ExtraWidthKind)).lookup s with
  | some k => .ok k | none => .error s!"invalid extra width kind: {s}"

@[expose] public def prettyExtraWidthKind : ExtraWidthKind → String
  | .nt => "nt" | .reg => "reg" | .immConst => "imm_const"

@[expose] public def parseExtraWidthLine (l : String) : Except String ExtraWidthDecl := do
  match tokSplit l with
  | [kS, nm, w] =>
    let k ← parseExtraWidthKind kS
    .ok ⟨k, nm, w⟩
  | _ => .error s!"invalid extra width line: {l}"

@[expose] public def prettyExtraWidthLine (e : ExtraWidthDecl) : String :=
  joinWith " " [prettyExtraWidthKind e.kind, e.name, e.width]

@[expose] public def parseExtraWidths (s : String) : Except String (List ExtraWidthDecl) :=
  parseLineList parseExtraWidthLine (preprocessString false s)

@[expose] public def parseExtraWidthsBytes (raw : ByteArray) :
    Except String (List ExtraWidthDecl) := do
  let ls ← preprocessBytes false raw
  parseLineList parseExtraWidthLine ls

@[expose] public def prettyExtraWidths (es : List ExtraWidthDecl) : String :=
  joinWith "\n" (es.map prettyExtraWidthLine)

@[expose] public def ExtraWidthDeclWf (e : ExtraWidthDecl) : Prop :=
  SafeTok e.name ∧ SafeTok e.width

private theorem extraWidthKind_safe (k : ExtraWidthKind) :
    SafeTok (prettyExtraWidthKind k) := by
  cases k <;> exact safeTok_of_isSafeTok (by decide)

public theorem parseExtraWidthLine_pretty (e : ExtraWidthDecl) (he : ExtraWidthDeclWf e) :
    parseExtraWidthLine (prettyExtraWidthLine e) = .ok e := by
  unfold parseExtraWidthLine prettyExtraWidthLine
  rw [tokSplit_join_safe (safeToks3 (extraWidthKind_safe e.kind) he.1 he.2)]
  rcases e with ⟨k, _, _⟩
  cases k <;> rfl

public theorem parseExtraWidths_pretty (es : List ExtraWidthDecl)
    (hes : ∀ e ∈ es, ExtraWidthDeclWf e) :
    parseExtraWidths (prettyExtraWidths es) = .ok es :=
  parseTokLines_pretty parseExtraWidthLine_pretty (fun _ _ => by simp)
    (fun e he => safeToks3 (extraWidthKind_safe e.kind) he.1 he.2) es hes

-- `all-element-types.txt`

@[expose] public def parseElemTypeLine (l : String) : Except String ElemType := do
  match tokSplit l with
  | [nm, bt, bS] =>
    let some bits := parseNat? bS | .error s!"invalid elem bits: {bS}"
    .ok ⟨nm, bt, bits⟩
  | _ => .error s!"invalid element type line: {l}"

@[expose] public def prettyElemTypeLine (e : ElemType) : String :=
  joinWith " " [e.name, e.baseType, prettyNat e.bits]

@[expose] public def parseElemTypes (s : String) : Except String (List ElemType) :=
  parseLineList parseElemTypeLine (preprocessString false s)

@[expose] public def parseElemTypesBytes (raw : ByteArray) :
    Except String (List ElemType) := do
  let ls ← preprocessBytes false raw
  parseLineList parseElemTypeLine ls

@[expose] public def prettyElemTypes (es : List ElemType) : String :=
  joinWith "\n" (es.map prettyElemTypeLine)

@[expose] public def ElemTypeWf (e : ElemType) : Prop :=
  SafeTok e.name ∧ SafeTok e.baseType

public theorem parseElemTypeLine_pretty (e : ElemType) (he : ElemTypeWf e) :
    parseElemTypeLine (prettyElemTypeLine e) = .ok e := by
  unfold parseElemTypeLine prettyElemTypeLine
  rw [tokSplit_join_safe (safeToks3 he.1 he.2 (prettyNat_safe e.bits).1)]
  dsimp only; rw [parseNat_prettyNat]

public theorem parseElemTypes_pretty (es : List ElemType) (hes : ∀ e ∈ es, ElemTypeWf e) :
    parseElemTypes (prettyElemTypes es) = .ok es :=
  parseTokLines_pretty parseElemTypeLine_pretty (fun _ _ => by simp)
    (fun e he => safeToks3 he.1 he.2 (prettyNat_safe e.bits).1) es hes

-- `all-pointer-names.txt`

@[expose] public def parsePtrNameLine (l : String) : Except String PtrName := do
  match tokSplit l with
  | [bS, intel, att] =>
    let some bytes := parseNat? bS | .error s!"invalid pointer bytes: {bS}"
    .ok ⟨bytes, intel, att⟩
  | _ => .error s!"invalid pointer name line: {l}"

@[expose] public def prettyPtrNameLine (p : PtrName) : String :=
  joinWith " " [prettyNat p.bytes, p.intelName, p.attSuffix]

@[expose] public def parsePtrNames (s : String) : Except String (List PtrName) :=
  parseLineList parsePtrNameLine (preprocessString false s)

@[expose] public def parsePtrNamesBytes (raw : ByteArray) : Except String (List PtrName) := do
  let ls ← preprocessBytes false raw
  parseLineList parsePtrNameLine ls

@[expose] public def prettyPtrNames (ps : List PtrName) : String :=
  joinWith "\n" (ps.map prettyPtrNameLine)

@[expose] public def PtrNameWf (p : PtrName) : Prop :=
  SafeTok p.intelName ∧ SafeTok p.attSuffix

public theorem parsePtrNameLine_pretty (p : PtrName) (hp : PtrNameWf p) :
    parsePtrNameLine (prettyPtrNameLine p) = .ok p := by
  unfold parsePtrNameLine prettyPtrNameLine
  rw [tokSplit_join_safe (safeToks3 (prettyNat_safe p.bytes).1 hp.1 hp.2)]
  dsimp only; rw [parseNat_prettyNat]

public theorem parsePtrNames_pretty (ps : List PtrName) (hps : ∀ p ∈ ps, PtrNameWf p) :
    parsePtrNames (prettyPtrNames ps) = .ok ps :=
  parseTokLines_pretty parsePtrNameLine_pretty (fun _ _ => by simp)
    (fun p hp => safeToks3 (prettyNat_safe p.bytes).1 hp.1 hp.2) ps hps

end LeanQbe.T.Examples.Xed.Spec.MetaParser1
