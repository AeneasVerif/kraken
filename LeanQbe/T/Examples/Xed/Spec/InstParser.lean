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
public import LeanQbe.T.Examples.Xed.Spec.InstOpParser

/-!
# Intel XED Instruction File Parser (`InstParser.lean`)

Total recursive-descent parser, pretty-printer, well-formedness predicates,
and constructive `<= std3` lossless round-trip proof (`parse (pretty ast) = .ok ast`)
for `all-dec-instructions.txt`, `all-enc-instructions.txt`, and `all-enc2-instructions.txt`.

Supports all 4 section headers (`INSTRUCTIONS`, `AVX_INSTRUCTIONS`, `EVEX_INSTRUCTIONS`,
`XOP_INSTRUCTIONS`), `UDELETE : <uname>`, multi-form `{ ... }` blocks (`1..9` forms),
and all 18 empirical keys in Intel XED `v2026.08.23`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.InstParser

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaParser2
open LeanQbe.T.Examples.Xed.Spec.PatTokParser
open LeanQbe.T.Examples.Xed.Spec.InstOpParser

-- ============================================================================
-- 1. Instruction Block & File Parsers
-- ============================================================================

/-- Accumulator while folding lines inside a `{ ... }` instruction block. -/
public structure InstBlockAcc where
  blk : InstBlock
  hasIclass : Bool := false
  curForm : Option InstForm := none
  revForms : List InstForm := []
  deriving DecidableEq, Repr

/-- Initialize a fresh block accumulator under section `secNt`. -/
@[expose] public def initBlockAcc (secNt : String) : InstBlockAcc :=
  { blk :=
      { sectionNt := secNt
      , iclass := ""
      , category := ""
      , extension := ""
      , isaSet := none
      , cpl := 3
      , attributes := []
      , exceptions := none
      , flags := []
      , uname := none
      , version := 0
      , realOpcode := false
      , disasm := none
      , disasmIntel := none
      , disasmAtt := none
      , forms := [] }
  , hasIclass := false
  , curForm := none
  , revForms := [] }

/-- Flush an open `InstForm` (if any) into `revForms`. -/
@[expose] public def flushCurForm (acc : InstBlockAcc) : InstBlockAcc :=
  match acc.curForm with
  | none => acc
  | some f => { acc with curForm := none, revForms := f :: acc.revForms }

/-- Step a single `KEY : VAL` line inside a `{ ... }` instruction block. -/
@[expose] public def stepInstBlockLine (acc : InstBlockAcc) (line : String) :
    Except String InstBlockAcc :=
  match kvSplit line with
  | none => .error s!"expected 'KEY : VAL' inside instruction block, got: {line}"
  | some (k, v) =>
    match k with
    | "ICLASS" =>
      if v.isEmpty then .error "empty ICLASS"
      else .ok { acc with blk := { acc.blk with iclass := v }, hasIclass := true }
    | "CATEGORY" =>
      .ok { acc with blk := { acc.blk with category := v } }
    | "EXTENSION" =>
      .ok { acc with blk := { acc.blk with extension := v } }
    | "ISA_SET" =>
      .ok { acc with blk := { acc.blk with isaSet := if v.isEmpty then none else some v } }
    | "CPL" =>
      match parseNat? v with
      | some n => .ok { acc with blk := { acc.blk with cpl := n } }
      | none => .error s!"invalid CPL '{v}'"
    | "ATTRIBUTES" =>
      .ok { acc with blk := { acc.blk with attributes := tokSplit v } }
    | "EXCEPTIONS" =>
      .ok { acc with blk := { acc.blk with exceptions := if v.isEmpty then none else some v } }
    | "FLAGS" => do
      let fs ← parseFlagsSpec v
      .ok { acc with blk := { acc.blk with flags := fs } }
    | "UNAME" =>
      .ok { acc with blk := { acc.blk with uname := if v.isEmpty then none else some v } }
    | "VERSION" =>
      match parseNat? v with
      | some n => .ok { acc with blk := { acc.blk with version := n } }
      | none => .error s!"invalid VERSION '{v}'"
    | "REAL_OPCODE" =>
      if v == "Y" then .ok { acc with blk := { acc.blk with realOpcode := true } }
      else if v == "N" then .ok { acc with blk := { acc.blk with realOpcode := false } }
      else .error s!"invalid REAL_OPCODE '{v}'"
    | "DISASM" =>
      .ok { acc with blk := { acc.blk with disasm := if v.isEmpty then none else some v } }
    | "DISASM_INTEL" =>
      .ok { acc with blk := { acc.blk with disasmIntel := if v.isEmpty then none else some v } }
    | "DISASM_ATTSV" =>
      .ok { acc with blk := { acc.blk with disasmAtt := if v.isEmpty then none else some v } }
    | "COMMENT" =>
      .ok acc
    | "PATTERN" => do
      let pats ← (tokSplit v).mapM parsePatTok
      let acc' := flushCurForm acc
      .ok { acc' with curForm := some { pattern := pats, operands := [], iform := none } }
    | "OPERANDS" => do
      match acc.curForm with
      | none => .error s!"OPERANDS before PATTERN: {line}"
      | some f =>
        let ops ← (tokSplit v).mapM parseOpSpec
        .ok { acc with curForm := some { f with operands := ops } }
    | "IFORM" =>
      match acc.curForm with
      | none => .error s!"IFORM before PATTERN: {line}"
      | some f =>
        if v.isEmpty then .error "empty IFORM"
        else .ok { acc with curForm := some { f with iform := some v } }
    | other =>
      .error s!"unknown instruction block key '{other}' in line: {line}"

/-- Fold all body lines inside `{ ... }` into an `InstBlockAcc`. -/
@[expose] public def foldInstBlockLines (acc : InstBlockAcc) :
    List String → Except String InstBlockAcc
  | [] => .ok acc
  | l :: ls => do
    let acc' ← stepInstBlockLine acc l
    foldInstBlockLines acc' ls

/-- Finalize a `{ ... }` block accumulator into an `InstBlock`. -/
@[expose] public def finishBlockAcc (acc : InstBlockAcc) : Except String InstBlock :=
  let acc' := flushCurForm acc
  let forms := acc'.revForms.reverse
  if !acc'.hasIclass then .error "instruction block missing ICLASS"
  else if forms.isEmpty then .error s!"instruction block {acc'.blk.iclass} missing PATTERN"
  else .ok { acc'.blk with forms := forms }

/-- Parse the interior lines of a single `{ ... }` block. -/
@[expose] public def parseInstBlockLines (secNt : String) (body : List String) :
    Except String InstBlock := do
  let acc ← foldInstBlockLines (initBlockAcc secNt) body
  finishBlockAcc acc

/-- Collect lines inside `{ ... }` up to the matching `}`. -/
@[expose] public def collectBraceBody : List String → Option (List String × List String)
  | [] => none
  | l :: ls =>
    if l == "}" then some ([], ls)
    else
      match collectBraceBody ls with
      | none => none
      | some (body, rest) => some (l :: body, rest)

private theorem collectBraceBody_rest_le :
    ∀ (ls body rest : List String),
      collectBraceBody ls = some (body, rest) → rest.length < ls.length
  | [], _, _, h => by simp [collectBraceBody] at h
  | l :: ls, body, rest, h => by
    unfold collectBraceBody at h
    split at h
    · injection h with hpair
      injection hpair with _ hrest
      subst hrest
      simp
    · cases hc : collectBraceBody ls with
      | none => rw [hc] at h; cases h
      | some pair =>
        rw [hc] at h
        injection h with hpair
        injection hpair with _ hrest
        subst hrest
        have ih := collectBraceBody_rest_le ls pair.1 pair.2 hc
        simp; omega

/-- Parse preprocessed lines of an instruction datafile into `List InstItem`. -/
@[expose] public def parseInstLines (curSec : String) :
    List String → Except String (List InstItem)
  | [] => .ok []
  | l :: ls =>
    if l == "{" then
      match _hcb : collectBraceBody ls with
      | none => .error "unclosed '{' in instruction file"
      | some (body, rest) => do
        let blk ← parseInstBlockLines curSec body
        let more ← parseInstLines curSec rest
        .ok (.block blk :: more)
    else
      match stripSuffixStr "()::" l with
      | some sec =>
        if sec.isEmpty then .error s!"empty section header: {l}"
        else parseInstLines sec ls
      | none =>
        match kvSplit l with
        | some ("UDELETE", u) =>
          if u.isEmpty then .error s!"empty UDELETE: {l}"
          else do
            let more ← parseInstLines curSec ls
            .ok (.udelete u :: more)
        | _ => .error s!"unexpected top-level line in instruction file: {l}"
termination_by lines => lines.length
decreasing_by
  · have hlt := collectBraceBody_rest_le ls body rest _hcb
    simp only [List.length_cons]
    omega
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega

/-- Parse an instruction datafile string into `List InstItem`. -/
@[expose] public def parseInstItems (s : String) : Except String (List InstItem) :=
  parseInstLines "" (preprocessString false s)

/-- Parse a raw UTF-8 `ByteArray` instruction datafile into `List InstItem`. -/
@[expose] public def parseInstItemsBytes (raw : ByteArray) : Except String (List InstItem) := do
  parseInstLines "" (← preprocessBytes false raw)

/-- Extract all `InstBlock`s from a parsed instruction file in order. -/
@[expose] public def extractInstBlocks (items : List InstItem) : List InstBlock :=
  items.filterMap fun | .block b => some b | .udelete _ => none

/-- Extract all `UDELETE` names from a parsed instruction file in order. -/
@[expose] public def extractUDeletes (items : List InstItem) : List String :=
  items.filterMap fun | .udelete u => some u | .block _ => none

-- ============================================================================
-- 2. Canonical Pretty-Printer
-- ============================================================================

/-- Pretty-print a single `InstForm` as canonical lines (`PATTERN`, `OPERANDS`, `IFORM`). -/
@[expose] public def prettyInstFormLines (f : InstForm) : List String :=
  let patLine :=
    if f.pattern.isEmpty then "PATTERN :"
    else "PATTERN : " ++ joinWith " " (f.pattern.map prettyPatTok)
  let opLine :=
    if f.operands.isEmpty then "OPERANDS :"
    else "OPERANDS : " ++ joinWith " " (f.operands.map prettyOpSpec)
  let ifmLines := match f.iform with
    | none => []
    | some s => ["IFORM : " ++ s]
  [patLine, opLine] ++ ifmLines

/-- Pretty-print the header lines of an `InstBlock` (before `forms`). -/
@[expose] public def prettyInstHeaderLines (b : InstBlock) : List String :=
  [ "ICLASS : " ++ b.iclass
  , if b.category.isEmpty then "CATEGORY :" else "CATEGORY : " ++ b.category
  , if b.extension.isEmpty then "EXTENSION :" else "EXTENSION : " ++ b.extension ] ++
  (match b.isaSet with | none => [] | some s => ["ISA_SET : " ++ s]) ++
  [ "CPL : " ++ prettyNat b.cpl ] ++
  (if b.attributes.isEmpty then [] else ["ATTRIBUTES : " ++ joinWith " " b.attributes]) ++
  (match b.exceptions with | none => [] | some s => ["EXCEPTIONS : " ++ s]) ++
  (if b.flags.isEmpty then [] else ["FLAGS : " ++ prettyFlagsSpec b.flags]) ++
  (match b.uname with | none => [] | some s => ["UNAME : " ++ s]) ++
  (if b.version == 0 then [] else ["VERSION : " ++ prettyNat b.version]) ++
  (if b.realOpcode then ["REAL_OPCODE : Y"] else []) ++
  (match b.disasm with | none => [] | some s => ["DISASM : " ++ s]) ++
  (match b.disasmIntel with | none => [] | some s => ["DISASM_INTEL : " ++ s]) ++
  (match b.disasmAtt with | none => [] | some s => ["DISASM_ATTSV : " ++ s])

/-- Pretty-print the full interior lines of a `{ ... }` block. -/
@[expose] public def prettyInstBlockBody (b : InstBlock) : List String :=
  prettyInstHeaderLines b ++ b.forms.flatMap prettyInstFormLines

/-- Pretty-print one top-level `InstItem` as canonical lines. -/
@[expose] public def prettyInstItemLines : InstItem → List String
  | .udelete u => ["UDELETE : " ++ u]
  | .block b => (b.sectionNt ++ "()::") :: "{" :: prettyInstBlockBody b ++ ["}"]

/-- Pretty-print `List InstItem` canonically. -/
@[expose] public def prettyInstItems (items : List InstItem) : String :=
  joinWith "\n" (items.flatMap prettyInstItemLines)

-- ============================================================================
-- 3. Well-Formedness Predicates & Constructive Round-Trip Proof (`<= std3`)
-- ============================================================================

/-- Safe single-line value for `KEY : VAL` lines (trimmed, no `#`, `\n`, `\r`, trailing `\`). -/
@[expose] public def SafeValStr (s : String) : Prop :=
  CanonicalLine s ∧ s ≠ "}" ∧
  match s.toList with | ':' :: _ => False | _ => True

/-- Safe value that may also be empty (used for `CATEGORY` / `EXTENSION` when blank). -/
@[expose] public def SafeOptValStr (s : String) : Prop :=
  s = "" ∨ SafeValStr s

@[expose] public def InstFormWf (f : InstForm) : Prop :=
  (∀ t ∈ f.pattern, PatTokWf t) ∧
  (∀ o ∈ f.operands, OpSpecWf o) ∧
  (∀ s, f.iform = some s → SafeValStr s)

@[expose] public def InstBlockWf (b : InstBlock) : Prop :=
  SafePlainTok b.sectionNt ∧
  SafeValStr b.iclass ∧
  SafeOptValStr b.category ∧
  SafeOptValStr b.extension ∧
  (∀ s, b.isaSet = some s → SafeValStr s) ∧
  (∀ a ∈ b.attributes, SafeTok a) ∧
  (∀ s, b.exceptions = some s → SafeValStr s) ∧
  (∀ fc ∈ b.flags, FlagClauseWf fc) ∧
  (∀ s, b.uname = some s → SafeValStr s) ∧
  (∀ s, b.disasm = some s → SafeValStr s) ∧
  (∀ s, b.disasmIntel = some s → SafeValStr s) ∧
  (∀ s, b.disasmAtt = some s → SafeValStr s) ∧
  b.forms ≠ [] ∧
  (∀ f ∈ b.forms, InstFormWf f)

@[expose] public def InstItemWf : InstItem → Prop
  | .udelete u => SafeValStr u ∧ ¬ endsWithStr ("UDELETE : " ++ u) "()::"
  | .block b => InstBlockWf b

-- Reusable KV-line helper lemmas

private theorem append_ne_empty {a b : String} (ha : a ≠ "") : a ++ b ≠ "" :=
  String.isEmpty_eq_false_iff.mp (isEmpty_append_false ha)

private theorem kvSplit_key_sp_val (k pfx v : String)
    (hpfx : pfx = k ++ " : ")
    (hk_no_col : ':' ∉ k.toList)
    (hk_trim : trimAscii (k ++ " ") = k)
    (hv_trim : trimAscii v = v) :
    kvSplit (pfx ++ v) = some (k, v) := by
  subst hpfx
  have h1 : k ++ " : " ++ v = (k ++ " ") ++ ":" ++ (" " ++ v) := by
    have hsp : (" : " : String) = " " ++ ":" ++ " " := by decide
    simp only [hsp, String.append_assoc]
  have hno : ':' ∉ (k ++ " ").toList := by
    rw [String.toList_append]; intro hm
    cases List.mem_append.mp hm with
    | inl h => exact hk_no_col h
    | inr h => exact absurd h (by decide)
  unfold kvSplit
  rw [h1, String.toList_append, String.toList_append]
  have hcol : (":" : String).toList = [':'] := by decide
  rw [hcol, List.append_assoc, List.singleton_append]
  have hr : match (" " ++ v).toList with | ':' :: _ => False | _ => True := by
    rw [String.toList_append]
    have hsp : (" " : String).toList = [' '] := by decide
    rw [hsp, List.singleton_append]
    trivial
  rw [kvSplitChars_canonical (k ++ " ").toList (" " ++ v).toList hno hr,
      String.ofList_toList, String.ofList_toList, hk_trim]
  have hspTrim : trimAscii (" " ++ v) = trimAscii v := by
    unfold trimAscii dropTrailingWs
    rw [String.toList_append]
    have hsp : (" " : String).toList = [' '] := by decide
    rw [hsp, List.singleton_append]
    simp [dropLeadingWs, isAsciiWs]
  rw [hspTrim, hv_trim]

private theorem kvSplit_key_empty (k pfx : String) (hpfx : pfx = k ++ " :")
    (hk_no_col : ':' ∉ k.toList) (hk_trim : trimAscii (k ++ " ") = k) :
    kvSplit pfx = some (k, "") := by
  subst hpfx
  have h1 : k ++ " :" = (k ++ " ") ++ ":" := by
    have hsp : (" :" : String) = " " ++ ":" := by decide
    simp only [hsp, String.append_assoc]
  have hno : ':' ∉ (k ++ " ").toList := by
    rw [String.toList_append]; intro hm
    cases List.mem_append.mp hm with
    | inl h => exact hk_no_col h
    | inr h => exact absurd h (by decide)
  unfold kvSplit
  rw [h1, String.toList_append]
  have hcol : (":" : String).toList = [':'] := by decide
  rw [hcol]
  have hr := kvSplitChars_canonical (k ++ " ").toList [] hno trivial
  rw [hr, String.ofList_toList, hk_trim]
  rfl

private theorem canonicalLine_key_val (k pfx v : String) (hpfx : pfx = k ++ " : ")
    (hk : CanonicalTok k) (hk_hash : '#' ∉ k.toList)
    (hv : CanonicalLine v) :
    CanonicalLine (pfx ++ v) := by
  subst hpfx
  have hne : k ++ " : " ++ v ≠ "" :=
    append_ne_empty (append_ne_empty hk.1)
  have noChar : ∀ ch, ch ∉ k.toList → ch ∉ (" : " : String).toList → ch ∉ v.toList →
      ch ∉ (k ++ " : " ++ v).toList := by
    intro ch h1 h2 h3 hm
    rw [String.toList_append, String.toList_append] at hm
    rcases List.mem_append.mp hm with ha | hb
    · rcases List.mem_append.mp ha with ha1 | ha2
      · exact h1 ha1
      · exact h2 ha2
    · exact h3 hb
  have hk_nl : '\n' ∉ k.toList := fun hm => by have := hk.2 '\n' hm; simp [isAsciiWs] at this
  have hk_cr : '\r' ∉ k.toList := fun hm => by have := hk.2 '\r' hm; simp [isAsciiWs] at this
  have htrim : trimAscii (k ++ " : " ++ v) = k ++ " : " ++ v := by
    unfold trimAscii dropTrailingWs
    have hlead : dropLeadingWs (k ++ " : " ++ v).toList = (k ++ " : " ++ v).toList := by
      rw [String.toList_append, String.toList_append, List.append_assoc]
      cases hks : k.toList with
      | nil => exact False.elim (hk.1 (by rw [← String.ofList_toList (s := k), hks]))
      | cons c cs =>
        exact dropLeadingWs_of_hd (hk.2 c (hks ▸ List.mem_cons_self))
    rw [hlead]
    have hv_last : match v.toList.reverse with
        | [] => False | c :: _ => isAsciiWs c = false := by
      cases hr : v.toList.reverse with
      | nil =>
        have hv0 : v.toList = [] := List.reverse_eq_nil_iff.mp hr
        exact False.elim (hv.1 (by rw [← String.ofList_toList (s := v), hv0]))
      | cons c cs =>
        cases htr : isAsciiWs c with
        | false => exact htr
        | true =>
          have hle_drop : ∀ l : List Char, (dropLeadingWs l).length ≤ l.length := by
            intro l; induction l with
            | nil => simp [dropLeadingWs]
            | cons x xs ih =>
              unfold dropLeadingWs; split
              · exact Nat.le_trans ih (Nat.le_succ _)
              · exact Nat.le_refl _
          have hlen : (trimAscii v).toList.length < v.toList.length := by
            unfold trimAscii dropTrailingWs
            have h2 : (dropLeadingWs (dropLeadingWs v.toList).reverse).length <
                v.toList.length := by
              cases hdl : (dropLeadingWs v.toList).reverse with
              | nil =>
                have hlen0 : (c :: cs).length > 0 := by simp
                rw [← hr, List.length_reverse] at hlen0
                simp [dropLeadingWs]; omega
              | cons d ds =>
                by_cases hlen_eq : (dropLeadingWs v.toList).length = v.toList.length
                · have hdl_eq : dropLeadingWs v.toList = v.toList := by
                    have hsub : ∀ l : List Char, (dropLeadingWs l).length = l.length →
                        dropLeadingWs l = l := by
                      intro l; induction l with
                      | nil => intro _; rfl
                      | cons x xs ih =>
                        intro hL; unfold dropLeadingWs at hL ⊢; split at hL
                        · have := hle_drop xs; simp at hL; omega
                        · rename_i hne; simp [hne]
                    exact hsub v.toList hlen_eq
                  rw [hdl_eq, hr] at hdl
                  injection hdl with hdc hds
                  subst hdc hds
                  simp only [dropLeadingWs, htr, ↓reduceIte]
                  have := hle_drop cs
                  have hvlen : v.toList.length = (c :: cs).length := by
                    rw [← List.length_reverse, hr]
                  simp [hvlen]; omega
                · have := hle_drop (d :: ds)
                  have h1 := hle_drop v.toList
                  have hdl_len : (d :: ds).length = (dropLeadingWs v.toList).length := by
                    rw [← hdl, List.length_reverse]
                  omega
            simpa [String.toList_ofList, List.length_reverse] using h2
          rw [hv.2.2.2.2.1] at hlen
          exact False.elim (Nat.lt_irrefl _ hlen)
    rw [String.toList_append, List.reverse_append]
    cases hr : v.toList.reverse with
    | nil => rw [hr] at hv_last; exact False.elim hv_last
    | cons c cs =>
      rw [hr] at hv_last
      rw [List.cons_append, dropLeadingWs_of_hd hv_last]
      rw [← List.cons_append, ← hr, ← List.reverse_append, ← String.toList_append,
          List.reverse_reverse, String.ofList_toList]
  have hnbs : ¬ endsWithBackslash (k ++ " : " ++ v) := by
    unfold endsWithBackslash
    rw [String.toList_append]
    have hv_ne : v.toList ≠ [] := fun h0 =>
      hv.1 (by rw [← String.ofList_toList (s := v), h0])
    have hlast : ∀ (xs ys : List Char), ys ≠ [] → (xs ++ ys).getLast? = ys.getLast? := by
      intro xs ys hys
      induction xs with
      | nil => rfl
      | cons x xs' ih =>
        have hne_app : xs' ++ ys ≠ [] := fun h => hys (List.append_eq_nil_iff.mp h).2
        simp only [List.cons_append, List.getLast?_cons, ih]
        cases hys' : ys.getLast? with
        | none =>
          cases ys with
          | nil => exact False.elim (hys rfl)
          | cons _ _ => simp at hys'
        | some _ => rfl
    rw [hlast _ v.toList hv_ne]
    exact hv.2.2.2.2.2
  exact ⟨hne, noChar '#' hk_hash (by decide) hv.2.1,
         noChar '\n' hk_nl (by decide) hv.2.2.1,
         noChar '\r' hk_cr (by decide) hv.2.2.2.1,
         htrim, hnbs⟩

private theorem canonicalLine_ne_rbrace (k v : String) (hk : k ≠ "" ∧ k.toList.head? ≠ some '}') :
    k ++ v ≠ "}" := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  rw [String.toList_append] at h0
  cases hks : k.toList with
  | nil => exact hk.1 (by rw [← String.ofList_toList (s := k), hks])
  | cons c cs =>
    rw [hks] at h0 hk
    simp only [List.cons_append, List.head?_cons] at h0
    have hrb : ("}" : String).toList.head? = some '}' := by decide
    rw [hrb] at h0
    exact hk.2 h0

private theorem mapM_parsePatTok_pretty :
    ∀ (ps : List PatTok), (∀ t ∈ ps, PatTokWf t) →
      (ps.map prettyPatTok).mapM parsePatTok = .ok ps
  | [], _ => rfl
  | t :: ts, h => by
    have ht := parsePatTok_pretty t (h t List.mem_cons_self)
    have hrest := mapM_parsePatTok_pretty ts (fun x hx => h x (List.mem_cons_of_mem t hx))
    simp only [List.map_cons, List.mapM_cons, ht, bind, Except.bind]
    rw [hrest]; rfl

private theorem mapM_parseOpSpec_pretty :
    ∀ (os : List OpSpec), (∀ o ∈ os, OpSpecWf o) →
      (os.map prettyOpSpec).mapM parseOpSpec = .ok os
  | [], _ => rfl
  | o :: os, h => by
    have ho := parseOpSpec_pretty o (h o List.mem_cons_self)
    have hrest := mapM_parseOpSpec_pretty os (fun x hx => h x (List.mem_cons_of_mem o hx))
    simp only [List.map_cons, List.mapM_cons, ho, bind, Except.bind]
    rw [hrest]; rfl

private theorem foldInstBlockLines_append (acc : InstBlockAcc) (l1 l2 : List String) :
    foldInstBlockLines acc (l1 ++ l2) =
      (foldInstBlockLines acc l1).bind (fun acc' => foldInstBlockLines acc' l2) := by
  induction l1 generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.cons_append, foldInstBlockLines]
    cases stepInstBlockLine acc l with
    | error e => rfl
    | ok acc' => exact ih acc'

private theorem foldInstForm_pretty (acc : InstBlockAcc) (f : InstForm) (hf : InstFormWf f) :
    foldInstBlockLines acc (prettyInstFormLines f) =
      .ok { flushCurForm acc with curForm := some f } := by
  obtain ⟨hpats, hops, hifm⟩ := hf
  unfold prettyInstFormLines
  have hpat_step : stepInstBlockLine acc
      (if f.pattern.isEmpty then "PATTERN :"
       else "PATTERN : " ++ joinWith " " (f.pattern.map prettyPatTok)) =
      .ok { flushCurForm acc with
            curForm := some { pattern := f.pattern, operands := [], iform := none } } := by
    unfold stepInstBlockLine
    cases hp : f.pattern with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      have hkv : kvSplit "PATTERN :" = some ("PATTERN", "") := by decide
      rw [hkv]; rfl
    | cons t ts =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have htoks : ∀ s ∈ ((t :: ts).map prettyPatTok), SafeTok s := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
        exact (patStrOk_patTok x (hpats x (hp ▸ hx))).1
      have hcl := joinSpaces_canonicalLine (by simp) htoks
      have hkv := kvSplit_key_sp_val "PATTERN" "PATTERN : "
        (joinWith " " ((t :: ts).map prettyPatTok)) (by decide) (by decide) (by decide)
        hcl.2.2.2.2.1
      rw [hkv]
      dsimp only
      have hts := tokSplit_join_canonical ((t :: ts).map prettyPatTok)
        (fun s hs => (htoks s hs).1)
      rw [hts, mapM_parsePatTok_pretty (t :: ts) (fun x hx => hpats x (hp ▸ hx))]
      rfl
  have hop_step : ∀ (a : InstBlockAcc),
      a.curForm = some { pattern := f.pattern, operands := [], iform := none } →
      stepInstBlockLine a
        (if f.operands.isEmpty then "OPERANDS :"
         else "OPERANDS : " ++ joinWith " " (f.operands.map prettyOpSpec)) =
      .ok { a with
            curForm := some { pattern := f.pattern, operands := f.operands, iform := none } } := by
    intro a ha
    unfold stepInstBlockLine
    cases ho : f.operands with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      have hkv : kvSplit "OPERANDS :" = some ("OPERANDS", "") := by decide
      rw [hkv, ha]; rfl
    | cons o os =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have htoks : ∀ s ∈ ((o :: os).map prettyOpSpec), SafeTok s := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
        exact prettyOpSpec_safeTok x (hops x (ho ▸ hx))
      have hcl := joinSpaces_canonicalLine (by simp) htoks
      have hkv := kvSplit_key_sp_val "OPERANDS" "OPERANDS : "
        (joinWith " " ((o :: os).map prettyOpSpec)) (by decide) (by decide) (by decide)
        hcl.2.2.2.2.1
      rw [hkv, ha]
      dsimp only
      have hts := tokSplit_join_canonical ((o :: os).map prettyOpSpec)
        (fun s hs => (htoks s hs).1)
      rw [hts, mapM_parseOpSpec_pretty (o :: os) (fun x hx => hops x (ho ▸ hx))]
      rfl
  simp only [List.cons_append, List.nil_append, foldInstBlockLines]
  rw [hpat_step]
  simp only [bind, Except.bind]
  rw [hop_step _ rfl]
  cases hi : f.iform with
  | none =>
    simp only [foldInstBlockLines]
    cases f; simp_all
  | some s =>
    have hs := hifm s hi
    have hkv := kvSplit_key_sp_val "IFORM" "IFORM : " s
      (by decide) (by decide) (by decide) hs.1.2.2.2.2.1
    have hne : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hs.1.1
    simp only [bind, Except.bind, foldInstBlockLines, stepInstBlockLine, hkv, hne,
               Bool.false_eq_true, ↓reduceIte]
    cases f; simp_all

private theorem foldInstForms_pretty_cons (f : InstForm) (rest : List InstForm)
    (hfs : ∀ x ∈ (f :: rest), InstFormWf x) :
    ∀ acc : InstBlockAcc,
      foldInstBlockLines acc ((f :: rest).flatMap prettyInstFormLines) =
        .ok { (flushCurForm acc) with
              curForm := (f :: rest).getLast?
              revForms := (f :: rest).dropLast.reverse ++ (flushCurForm acc).revForms } := by
  induction rest generalizing f with
  | nil =>
    intro acc
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [foldInstForm_pretty acc f (hfs f List.mem_cons_self)]
    simp
  | cons g gs ih =>
    intro acc
    rw [List.flatMap_cons, foldInstBlockLines_append,
        foldInstForm_pretty acc f (hfs f List.mem_cons_self)]
    simp only [Except.bind]
    rw [ih g (fun x hx => hfs x (List.mem_cons_of_mem f hx))]
    simp only [List.getLast?_cons_cons, List.dropLast_cons_of_ne_nil (by simp : g :: gs ≠ []),
               List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
               flushCurForm]

private theorem foldInstHeader_pretty (b : InstBlock) (hb : InstBlockWf b) :
    foldInstBlockLines (initBlockAcc b.sectionNt) (prettyInstHeaderLines b) =
      .ok { blk := { b with forms := [] }
          , hasIclass := true, curForm := none, revForms := [] } := by
  obtain ⟨_, hic, hcat, hext, hisa, hattr, hexc, hflg, hunm, hdis, hdisI, hdisA, _, _⟩ := hb
  have stepKv : ∀ (k pfx v : String) (hv : CanonicalLine v),
      pfx = k ++ " : " → ':' ∉ k.toList → trimAscii (k ++ " ") = k →
      kvSplit (pfx ++ v) = some (k, v) :=
    fun k pfx v hv hpfx hk hkt => kvSplit_key_sp_val k pfx v hpfx hk hkt hv.2.2.2.2.1
  have stepOptVal : ∀ (k pfxE pfxV v : String), SafeOptValStr v →
      pfxE = k ++ " :" → pfxV = k ++ " : " → ':' ∉ k.toList → trimAscii (k ++ " ") = k →
      kvSplit (if v.isEmpty then pfxE else pfxV ++ v) = some (k, v) := by
    intro k pfxE pfxV v hv hpE hpV hk hkt
    rcases hv with rfl | hv'
    · have he : ("" : String).isEmpty = true := rfl
      simp only [he, ↓reduceIte]
      exact kvSplit_key_empty k pfxE hpE hk hkt
    · have hne : v.isEmpty = false := String.isEmpty_eq_false_iff.mpr hv'.1.1
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact kvSplit_key_sp_val k pfxV v hpV hk hkt hv'.1.2.2.2.2.1
  unfold prettyInstHeaderLines
  repeat rw [foldInstBlockLines_append]
  -- 1. ICLASS, CATEGORY, EXTENSION
  have h1 : foldInstBlockLines (initBlockAcc b.sectionNt)
      [ "ICLASS : " ++ b.iclass
      , if b.category.isEmpty then "CATEGORY :" else "CATEGORY : " ++ b.category
      , if b.extension.isEmpty then "EXTENSION :" else "EXTENSION : " ++ b.extension ] =
      .ok { initBlockAcc b.sectionNt with
            blk := { (initBlockAcc b.sectionNt).blk with
                     iclass := b.iclass, category := b.category, extension := b.extension }
            hasIclass := true } := by
    have hic_ne : b.iclass.isEmpty = false := String.isEmpty_eq_false_iff.mpr hic.1.1
    simp only [foldInstBlockLines, stepInstBlockLine,
      stepKv "ICLASS" "ICLASS : " b.iclass hic.1 (by decide) (by decide) (by decide),
      stepOptVal "CATEGORY" "CATEGORY :" "CATEGORY : " b.category hcat
        (by decide) (by decide) (by decide) (by decide),
      stepOptVal "EXTENSION" "EXTENSION :" "EXTENSION : " b.extension hext
        (by decide) (by decide) (by decide) (by decide),
      hic_ne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  rw [h1]; dsimp only [Except.bind]
  -- 2. ISA_SET
  have h2 : ∀ (acc : InstBlockAcc), acc.blk.isaSet = none →
      foldInstBlockLines acc (match b.isaSet with | none => [] | some s => ["ISA_SET : " ++ s]) =
      .ok { acc with blk := { acc.blk with isaSet := b.isaSet } } := by
    intro acc h0
    cases hs : b.isaSet with
    | none => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | some s =>
      have hss := hisa s hs
      have hne : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hss.1.1
      simp only [foldInstBlockLines, stepInstBlockLine,
        stepKv "ISA_SET" "ISA_SET : " s hss.1 (by decide) (by decide) (by decide),
        hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  rw [h2 _ rfl]; dsimp only [Except.bind]
  -- 3. CPL
  have h3 : ∀ (acc : InstBlockAcc),
      foldInstBlockLines acc ["CPL : " ++ prettyNat b.cpl] =
      .ok { acc with blk := { acc.blk with cpl := b.cpl } } := by
    intro acc
    have hpn := prettyNat_safe b.cpl
    have hkv := kvSplit_key_sp_val "CPL" "CPL : " (prettyNat b.cpl)
      (by decide) (by decide) (by decide) (trimAscii_of_no_ws hpn.1.1.2)
    simp only [foldInstBlockLines, stepInstBlockLine, hkv, parseNat_prettyNat, bind, Except.bind]
  rw [h3]; dsimp only [Except.bind]
  -- 4. ATTRIBUTES
  have h4 : ∀ (acc : InstBlockAcc), acc.blk.attributes = [] →
      foldInstBlockLines acc
        (if b.attributes.isEmpty then [] else ["ATTRIBUTES : " ++ joinWith " " b.attributes]) =
      .ok { acc with blk := { acc.blk with attributes := b.attributes } } := by
    intro acc ha0
    cases ha : b.attributes with
    | nil => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | cons a as =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hcl := joinSpaces_canonicalLine (by simp) (fun x hx => hattr x (ha ▸ hx))
      have hkv := stepKv "ATTRIBUTES" "ATTRIBUTES : " (joinWith " " (a :: as)) hcl
        (by decide) (by decide) (by decide)
      have hts := tokSplit_join_canonical (a :: as) (fun x hx => (hattr x (ha ▸ hx)).1)
      simp only [foldInstBlockLines, stepInstBlockLine, hkv, hts, bind, Except.bind]
  rw [h4 _ rfl]; dsimp only [Except.bind]
  -- 5. EXCEPTIONS
  have h5 : ∀ (acc : InstBlockAcc), acc.blk.exceptions = none →
      foldInstBlockLines acc
        (match b.exceptions with | none => [] | some s => ["EXCEPTIONS : " ++ s]) =
      .ok { acc with blk := { acc.blk with exceptions := b.exceptions } } := by
    intro acc h0
    cases hs : b.exceptions with
    | none => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | some s =>
      have hss := hexc s hs
      have hne : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hss.1.1
      simp only [foldInstBlockLines, stepInstBlockLine,
        stepKv "EXCEPTIONS" "EXCEPTIONS : " s hss.1 (by decide) (by decide) (by decide),
        hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  rw [h5 _ rfl]; dsimp only [Except.bind]
  -- 6. FLAGS
  have h6 : ∀ (acc : InstBlockAcc), acc.blk.flags = [] →
      foldInstBlockLines acc
        (if b.flags.isEmpty then [] else ["FLAGS : " ++ prettyFlagsSpec b.flags]) =
      .ok { acc with blk := { acc.blk with flags := b.flags } } := by
    intro acc hf0
    cases hf : b.flags with
    | nil => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | cons fc fcs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have htr := prettyFlagsSpec_trim (fc :: fcs) (fun x hx => hflg x (hf ▸ hx))
      have hkv := kvSplit_key_sp_val "FLAGS" "FLAGS : " (prettyFlagsSpec (fc :: fcs))
        (by decide) (by decide) (by decide) htr
      have hpf := parseFlagsSpec_pretty (fc :: fcs) (fun x hx => hflg x (hf ▸ hx))
      simp only [foldInstBlockLines, stepInstBlockLine, hkv, hpf, bind, Except.bind]
  rw [h6 _ rfl]; dsimp only [Except.bind]
  -- 7. UNAME
  have h7 : ∀ (acc : InstBlockAcc), acc.blk.uname = none →
      foldInstBlockLines acc (match b.uname with | none => [] | some s => ["UNAME : " ++ s]) =
      .ok { acc with blk := { acc.blk with uname := b.uname } } := by
    intro acc h0
    cases hs : b.uname with
    | none => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | some s =>
      have hss := hunm s hs
      have hne : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hss.1.1
      simp only [foldInstBlockLines, stepInstBlockLine,
        stepKv "UNAME" "UNAME : " s hss.1 (by decide) (by decide) (by decide),
        hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  rw [h7 _ rfl]; dsimp only [Except.bind]
  -- 8. VERSION
  have h8 : ∀ (acc : InstBlockAcc), acc.blk.version = 0 →
      foldInstBlockLines acc
        (if b.version == 0 then [] else ["VERSION : " ++ prettyNat b.version]) =
      .ok { acc with blk := { acc.blk with version := b.version } } := by
    intro acc hv0
    cases hv : b.version with
    | zero => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | succ n =>
      have hpn := prettyNat_safe (n + 1)
      have hkv := kvSplit_key_sp_val "VERSION" "VERSION : " (prettyNat (n + 1))
        (by decide) (by decide) (by decide) (trimAscii_of_no_ws hpn.1.1.2)
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, foldInstBlockLines, stepInstBlockLine,
        hkv, parseNat_prettyNat, bind, Except.bind]
  rw [h8 _ rfl]; dsimp only [Except.bind]
  -- 9. REAL_OPCODE
  have h9 : ∀ (acc : InstBlockAcc), acc.blk.realOpcode = false →
      foldInstBlockLines acc (if b.realOpcode then ["REAL_OPCODE : Y"] else []) =
      .ok { acc with blk := { acc.blk with realOpcode := b.realOpcode } } := by
    intro acc hr0
    cases hr : b.realOpcode with
    | false => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | true =>
      have hkv : kvSplit "REAL_OPCODE : Y" = some ("REAL_OPCODE", "Y") := by decide
      simp only [↓reduceIte, foldInstBlockLines, stepInstBlockLine, hkv, beq_self_eq_true,
        bind, Except.bind]
  rw [h9 _ rfl]; dsimp only [Except.bind]
  -- 10..12. DISASM, DISASM_INTEL, DISASM_ATTSV
  have h10 : ∀ (acc : InstBlockAcc), acc.blk.disasm = none →
      foldInstBlockLines acc (match b.disasm with | none => [] | some s => ["DISASM : " ++ s]) =
      .ok { acc with blk := { acc.blk with disasm := b.disasm } } := by
    intro acc h0
    cases hs : b.disasm with
    | none => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | some s =>
      have hss := hdis s hs
      have hne : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hss.1.1
      simp only [foldInstBlockLines, stepInstBlockLine,
        stepKv "DISASM" "DISASM : " s hss.1 (by decide) (by decide) (by decide),
        hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  have h11 : ∀ (acc : InstBlockAcc), acc.blk.disasmIntel = none →
      foldInstBlockLines acc
        (match b.disasmIntel with | none => [] | some s => ["DISASM_INTEL : " ++ s]) =
      .ok { acc with blk := { acc.blk with disasmIntel := b.disasmIntel } } := by
    intro acc h0
    cases hs : b.disasmIntel with
    | none => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | some s =>
      have hss := hdisI s hs
      have hne : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hss.1.1
      simp only [foldInstBlockLines, stepInstBlockLine,
        stepKv "DISASM_INTEL" "DISASM_INTEL : " s hss.1 (by decide) (by decide) (by decide),
        hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  have h12 : ∀ (acc : InstBlockAcc), acc.blk.disasmAtt = none →
      foldInstBlockLines acc
        (match b.disasmAtt with | none => [] | some s => ["DISASM_ATTSV : " ++ s]) =
      .ok { acc with blk := { acc.blk with disasmAtt := b.disasmAtt } } := by
    intro acc h0
    cases hs : b.disasmAtt with
    | none => cases acc with | mk blk _ _ _ => cases blk; simp_all [foldInstBlockLines]
    | some s =>
      have hss := hdisA s hs
      have hne : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hss.1.1
      simp only [foldInstBlockLines, stepInstBlockLine,
        stepKv "DISASM_ATTSV" "DISASM_ATTSV : " s hss.1 (by decide) (by decide) (by decide),
        hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  rw [h10 _ rfl]; dsimp only [Except.bind]
  rw [h11 _ rfl]; dsimp only [Except.bind]
  rw [h12 _ rfl]; dsimp only [Except.bind]
  cases b; rfl

private theorem dropLast_append_getLast_eq {α : Type} :
    ∀ (x : α) (xs : List α), (x :: xs).dropLast ++ [(x :: xs).getLast (by simp)] = x :: xs
  | x, [] => rfl
  | x, y :: ys => by
    simp only [List.dropLast_cons_of_ne_nil (by simp : y :: ys ≠ []),
               List.getLast_cons (by simp : y :: ys ≠ []), List.cons_append]
    exact congrArg (x :: ·) (dropLast_append_getLast_eq y ys)

public theorem parseInstBlockLines_pretty (b : InstBlock) (hb : InstBlockWf b) :
    parseInstBlockLines b.sectionNt (prettyInstBlockBody b) = .ok b := by
  unfold parseInstBlockLines prettyInstBlockBody
  rw [foldInstBlockLines_append, foldInstHeader_pretty b hb]
  simp only [Except.bind]
  have hforms := hb.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hne := hb.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases hf : b.forms with
  | nil => exact False.elim (hne hf)
  | cons f fs =>
    rw [foldInstForms_pretty_cons f fs (fun x hx => hforms x (hf ▸ hx))]
    simp only [bind, Except.bind, finishBlockAcc, flushCurForm, List.append_nil]
    have hlast : (f :: fs).getLast? = some ((f :: fs).getLast (by simp)) :=
      List.getLast?_eq_some_getLast (by simp)
    rw [hlast]
    have hrec : ((f :: fs).getLast (by simp) :: (f :: fs).dropLast.reverse).reverse = f :: fs := by
      simp only [List.reverse_cons, List.reverse_reverse, dropLast_append_getLast_eq]
    rw [hrec]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
    cases b; simp_all

private theorem collectBraceBody_append (body rest : List String)
    (hno : ∀ l ∈ body, l ≠ "}") :
    collectBraceBody (body ++ "}" :: rest) = some (body, rest) := by
  induction body with
  | nil => simp [collectBraceBody]
  | cons l ls ih =>
    have hl : (l == "}") = false := beq_eq_false_iff_ne.mpr (hno l List.mem_cons_self)
    simp only [List.cons_append, collectBraceBody, hl, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun x hx => hno x (List.mem_cons_of_mem l hx))]

private theorem prettyInstBlockBody_no_rbrace (b : InstBlock) :
    ∀ l ∈ prettyInstBlockBody b, l ≠ "}" := by
  intro l hl
  unfold prettyInstBlockBody at hl
  rcases List.mem_append.mp hl with h1 | h2
  · unfold prettyInstHeaderLines at h1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with
      (((((((((((rfl | rfl | rfl) | h) | rfl) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact canonicalLine_ne_rbrace "ICLASS : " b.iclass (by decide)
    · split
      · decide
      · exact canonicalLine_ne_rbrace "CATEGORY : " b.category (by decide)
    · split
      · decide
      · exact canonicalLine_ne_rbrace "EXTENSION : " b.extension (by decide)
    · cases hs : b.isaSet with
      | none => simp [hs] at h
      | some _ => simp [hs] at h; subst h; exact canonicalLine_ne_rbrace "ISA_SET : " _ (by decide)
    · exact canonicalLine_ne_rbrace "CPL : " (prettyNat b.cpl) (by decide)
    · split at h
      · simp at h
      · simp only [List.mem_singleton] at h; subst h
        exact canonicalLine_ne_rbrace "ATTRIBUTES : " _ (by decide)
    · cases hs : b.exceptions with
      | none => simp [hs] at h
      | some _ =>
        simp [hs] at h; subst h; exact canonicalLine_ne_rbrace "EXCEPTIONS : " _ (by decide)
    · split at h
      · simp at h
      · simp only [List.mem_singleton] at h; subst h
        exact canonicalLine_ne_rbrace "FLAGS : " _ (by decide)
    · cases hs : b.uname with
      | none => simp [hs] at h
      | some _ => simp [hs] at h; subst h; exact canonicalLine_ne_rbrace "UNAME : " _ (by decide)
    · split at h
      · simp at h
      · simp only [List.mem_singleton] at h; subst h
        exact canonicalLine_ne_rbrace "VERSION : " _ (by decide)
    · split at h
      · simp only [List.mem_singleton] at h; subst h; decide
      · simp at h
    · cases hs : b.disasm with
      | none => simp [hs] at h
      | some _ => simp [hs] at h; subst h; exact canonicalLine_ne_rbrace "DISASM : " _ (by decide)
    · cases hs : b.disasmIntel with
      | none => simp [hs] at h
      | some _ =>
        simp [hs] at h; subst h; exact canonicalLine_ne_rbrace "DISASM_INTEL : " _ (by decide)
    · cases hs : b.disasmAtt with
      | none => simp [hs] at h
      | some _ =>
        simp [hs] at h; subst h; exact canonicalLine_ne_rbrace "DISASM_ATTSV : " _ (by decide)
  · rcases List.mem_flatMap.mp h2 with ⟨f, _, hfl⟩
    unfold prettyInstFormLines at hfl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with (rfl | rfl) | h3
    · split
      · decide
      · exact canonicalLine_ne_rbrace "PATTERN : " _ (by decide)
    · split
      · decide
      · exact canonicalLine_ne_rbrace "OPERANDS : " _ (by decide)
    · cases hs : f.iform with
      | none => simp [hs] at h3
      | some _ => simp [hs] at h3; subst h3; exact canonicalLine_ne_rbrace "IFORM : " _ (by decide)

private theorem canonicalLine_flagsSpec (cs : List FlagClause)
    (hne : cs ≠ []) (hcs : ∀ c ∈ cs, FlagClauseWf c) :
    CanonicalLine (prettyFlagsSpec cs) := by
  have htrim := prettyFlagsSpec_trim cs hcs
  have hne_s : prettyFlagsSpec cs ≠ "" := by
    cases cs with
    | nil => exact False.elim (hne rfl)
    | cons c rest =>
      have hne_c : prettyFlagClause c ≠ "" := by
        unfold prettyFlagClause; intro h1
        have h2 := congrArg String.toList h1; simp [String.toList_append] at h2
      cases rest with
      | nil => simpa [prettyFlagsSpec, joinWith] using hne_c
      | cons c2 rest2 =>
        have h := append_ne_empty
          (b := ", " ++ joinWith ", " (prettyFlagClause c2 :: rest2.map prettyFlagClause)) hne_c
        simp only [prettyFlagsSpec, List.map_cons, joinWith, String.append_assoc]
        exact h
  have noChar : ∀ ch, ch ≠ ',' → ch ≠ ' ' →
      (∀ fc ∈ cs, ch ∉ (prettyFlagClause fc).toList) →
      ch ∉ (prettyFlagsSpec cs).toList := by
    intro ch hcm hsp hall
    unfold prettyFlagsSpec
    suffices ∀ xs : List String, (∀ x ∈ xs, ch ∉ x.toList) → ch ∉ (joinWith ", " xs).toList by
      apply this
      intro x hx; rcases List.mem_map.mp hx with ⟨fc, hfc, rfl⟩; exact hall fc hfc
    intro xs
    induction xs with
    | nil => intro _; simp [joinWith]
    | cons x ys ih =>
      intro hxs
      cases ys with
      | nil => exact hxs x List.mem_cons_self
      | cons y zs =>
        unfold joinWith; rw [String.toList_append, String.toList_append]
        intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · exact hxs x List.mem_cons_self h1a
          · have hsep : (", " : String).toList = [',', ' '] := by decide
            rw [hsep] at h1b
            rcases List.mem_cons.mp h1b with rfl | hrest
            · exact hcm rfl
            · simp only [List.mem_singleton] at hrest; exact hsp hrest
        · exact ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) h2
  have hnbs : ¬ endsWithBackslash (prettyFlagsSpec cs) := by
    unfold endsWithBackslash
    intro h0
    have hmem : '\\' ∈ (prettyFlagsSpec cs).toList :=
      List.mem_of_getLast? (beq_iff_eq.mp h0)
    exact noChar '\\' (by decide) (by decide)
      (fun fc hfc => (prettyFlagClause_no_comma fc (hcs fc hfc)).2.2.1) hmem
  exact ⟨hne_s,
    noChar '#' (by decide) (by decide)
      (fun fc hfc => (prettyFlagClause_no_comma fc (hcs fc hfc)).2.1),
    noChar '\n' (by decide) (by decide)
      (fun fc hfc => (prettyFlagClause_no_comma fc (hcs fc hfc)).2.2.2.1),
    noChar '\r' (by decide) (by decide)
      (fun fc hfc => (prettyFlagClause_no_comma fc (hcs fc hfc)).2.2.2.2),
    htrim, hnbs⟩

private theorem canonicalLine_nat (n : Nat) : CanonicalLine (prettyNat n) := by
  have h := prettyNat_safe n
  have hcl := joinSpaces_canonicalLine (toks := [prettyNat n]) (by simp)
    (fun t ht => by simp at ht; subst ht; exact h.1)
  simpa [joinWith] using hcl

private theorem canonicalLine_sectionHdr (sec : String) (hsec : SafePlainTok sec) :
    CanonicalLine (sec ++ "()::") := by
  have hsuf : CanonicalTok "()::" := ⟨by decide, by decide⟩
  have hne : sec ++ "()::" ≠ "" := append_ne_empty hsec.1.1.1
  have hnoWs : ∀ c ∈ (sec ++ "()::").toList, isAsciiWs c = false := by
    intro c hc; rw [String.toList_append] at hc
    cases List.mem_append.mp hc with
    | inl h => exact hsec.1.1.2 c h
    | inr h => exact hsuf.2 c h
  have noCh : ∀ ch, ch ∉ sec.toList → ch ∉ ("()::" : String).toList →
      ch ∉ (sec ++ "()::").toList := by
    intro ch h1 h2 hm; rw [String.toList_append] at hm
    cases List.mem_append.mp hm with | inl h => exact h1 h | inr h => exact h2 h
  have hnbs : ¬ endsWithBackslash (sec ++ "()::") := by
    unfold endsWithBackslash; intro h0
    exact noCh '\\' hsec.1.2.2 (by decide) (List.mem_of_getLast? (beq_iff_eq.mp h0))
  exact ⟨hne, noCh '#' hsec.1.2.1 (by decide),
    fun hm => by have := hnoWs '\n' hm; simp [isAsciiWs] at this,
    fun hm => by have := hnoWs '\r' hm; simp [isAsciiWs] at this,
    trimAscii_of_no_ws hnoWs, hnbs⟩

private theorem prettyInstItemLines_canonical (it : InstItem) (hit : InstItemWf it) :
    ∀ l ∈ prettyInstItemLines it, CanonicalLine l := by
  have hcl_kv := canonicalLine_key_val
  cases it with
  | udelete u =>
    intro l hl; simp only [prettyInstItemLines, List.mem_singleton] at hl; subst hl
    exact hcl_kv "UDELETE" "UDELETE : " u (by decide) ⟨by decide, by decide⟩ (by decide) hit.1.1
  | block b =>
    obtain ⟨hsec, hic, hcat, hext, hisa, hattr, hexc, hflg, hunm, hdis, hdisI, hdisA, _, hfs⟩ := hit
    intro l hl
    unfold prettyInstItemLines at hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | rfl | hbody) | rfl
    · exact canonicalLine_sectionHdr b.sectionNt hsec
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · unfold prettyInstBlockBody at hbody
      rcases List.mem_append.mp hbody with hhdr | hforms
      · unfold prettyInstHeaderLines at hhdr
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hhdr
        rcases hhdr with
          (((((((((((rfl | rfl | rfl) | h) | rfl) | h) | h) | h) | h) | h) | h) | h) | h) | h
        · exact hcl_kv "ICLASS" "ICLASS : " b.iclass
            (by decide) ⟨by decide, by decide⟩ (by decide) hic.1
        · rcases hcat with h0 | h1
          · rw [h0]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
          · have hne : b.category.isEmpty = false := String.isEmpty_eq_false_iff.mpr h1.1.1
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact hcl_kv "CATEGORY" "CATEGORY : " b.category
              (by decide) ⟨by decide, by decide⟩ (by decide) h1.1
        · rcases hext with h0 | h1
          · rw [h0]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
          · have hne : b.extension.isEmpty = false := String.isEmpty_eq_false_iff.mpr h1.1.1
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact hcl_kv "EXTENSION" "EXTENSION : " b.extension
              (by decide) ⟨by decide, by decide⟩ (by decide) h1.1
        · cases hs : b.isaSet with
          | none => simp [hs] at h
          | some s =>
            simp [hs] at h; subst h
            exact hcl_kv "ISA_SET" "ISA_SET : " s
              (by decide) ⟨by decide, by decide⟩ (by decide) (hisa s hs).1
        · exact hcl_kv "CPL" "CPL : " (prettyNat b.cpl)
            (by decide) ⟨by decide, by decide⟩ (by decide) (canonicalLine_nat b.cpl)
        · cases ha : b.attributes with
          | nil => simp [ha] at h
          | cons a as =>
            simp [ha] at h; subst h
            exact hcl_kv "ATTRIBUTES" "ATTRIBUTES : " (joinWith " " (a :: as))
              (by decide) ⟨by decide, by decide⟩ (by decide)
              (joinSpaces_canonicalLine (by simp) (fun x hx => hattr x (ha ▸ hx)))
        · cases hs : b.exceptions with
          | none => simp [hs] at h
          | some s =>
            simp [hs] at h; subst h
            exact hcl_kv "EXCEPTIONS" "EXCEPTIONS : " s
              (by decide) ⟨by decide, by decide⟩ (by decide) (hexc s hs).1
        · cases hf : b.flags with
          | nil => simp [hf] at h
          | cons fc fcs =>
            simp [hf] at h; subst h
            exact hcl_kv "FLAGS" "FLAGS : " (prettyFlagsSpec (fc :: fcs))
              (by decide) ⟨by decide, by decide⟩ (by decide)
              (canonicalLine_flagsSpec (fc :: fcs) (by simp) (fun x hx => hflg x (hf ▸ hx)))
        · cases hs : b.uname with
          | none => simp [hs] at h
          | some s =>
            simp [hs] at h; subst h
            exact hcl_kv "UNAME" "UNAME : " s
              (by decide) ⟨by decide, by decide⟩ (by decide) (hunm s hs).1
        · cases hv : b.version with
          | zero => simp [hv] at h
          | succ n =>
            simp [hv] at h; subst h
            exact hcl_kv "VERSION" "VERSION : " (prettyNat (n + 1))
              (by decide) ⟨by decide, by decide⟩ (by decide) (canonicalLine_nat (n + 1))
        · cases hr : b.realOpcode with
          | false => simp [hr] at h
          | true =>
            simp [hr] at h; subst h
            exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        · cases hs : b.disasm with
          | none => simp [hs] at h
          | some s =>
            simp [hs] at h; subst h
            exact hcl_kv "DISASM" "DISASM : " s
              (by decide) ⟨by decide, by decide⟩ (by decide) (hdis s hs).1
        · cases hs : b.disasmIntel with
          | none => simp [hs] at h
          | some s =>
            simp [hs] at h; subst h
            exact hcl_kv "DISASM_INTEL" "DISASM_INTEL : " s
              (by decide) ⟨by decide, by decide⟩ (by decide) (hdisI s hs).1
        · cases hs : b.disasmAtt with
          | none => simp [hs] at h
          | some s =>
            simp [hs] at h; subst h
            exact hcl_kv "DISASM_ATTSV" "DISASM_ATTSV : " s
              (by decide) ⟨by decide, by decide⟩ (by decide) (hdisA s hs).1
      · rcases List.mem_flatMap.mp hforms with ⟨f, hf_mem, hfl⟩
        obtain ⟨hpats, hops, hifm⟩ := hfs f hf_mem
        unfold prettyInstFormLines at hfl
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfl
        rcases hfl with (rfl | rfl) | h3
        · cases hp : f.pattern with
          | nil => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
          | cons t ts =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            exact hcl_kv "PATTERN" "PATTERN : " (joinWith " " ((t :: ts).map prettyPatTok))
              (by decide) ⟨by decide, by decide⟩ (by decide)
              (joinSpaces_canonicalLine (by simp) fun s hs => by
                rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
                exact (patStrOk_patTok x (hpats x (hp ▸ hx))).1)
        · cases ho : f.operands with
          | nil => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
          | cons o os =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            exact hcl_kv "OPERANDS" "OPERANDS : " (joinWith " " ((o :: os).map prettyOpSpec))
              (by decide) ⟨by decide, by decide⟩ (by decide)
              (joinSpaces_canonicalLine (by simp) fun s hs => by
                rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
                exact prettyOpSpec_safeTok x (hops x (ho ▸ hx)))
        · cases hi : f.iform with
          | none => simp [hi] at h3
          | some s =>
            simp [hi] at h3; subst h3
            exact hcl_kv "IFORM" "IFORM : " s
              (by decide) ⟨by decide, by decide⟩ (by decide) (hifm s hi).1
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

public theorem parseInstLines_pretty (items : List InstItem)
    (hit : ∀ it ∈ items, InstItemWf it) :
    ∀ curSec, parseInstLines curSec (items.flatMap prettyInstItemLines) = .ok items := by
  induction items with
  | nil => intro curSec; simp [parseInstLines]
  | cons it rest ih =>
    intro curSec
    have hit0 := hit it List.mem_cons_self
    have hrest := ih (fun x hx => hit x (List.mem_cons_of_mem it hx))
    cases it with
    | udelete u =>
      obtain ⟨hu, hnosuf⟩ := hit0
      simp only [List.flatMap_cons, prettyInstItemLines, List.singleton_append]
      rw [parseInstLines]
      have hne_lb : (("UDELETE : " ++ u) == "{") = false := by
        apply beq_eq_false_iff_ne.mpr
        intro h0
        have h1 := congrArg (fun s => s.toList.head?) h0
        rw [String.toList_append] at h1
        have h2 : ("UDELETE : " : String).toList =
            ['U','D','E','L','E','T','E',' ',':',' '] := by decide
        rw [h2] at h1; simp at h1
      have hsuf : stripSuffixStr "()::" ("UDELETE : " ++ u) = none := by
        unfold stripSuffixStr
        have hfalse : endsWithStr ("UDELETE : " ++ u) "()::" = false :=
          Bool.eq_false_iff.mpr hnosuf
        rw [hfalse]; rfl
      have hkv := kvSplit_key_sp_val "UDELETE" "UDELETE : " u
        (by decide) (by decide) (by decide) hu.1.2.2.2.2.1
      have hne_u : u.isEmpty = false := String.isEmpty_eq_false_iff.mpr hu.1.1
      simp only [hne_lb, Bool.false_eq_true, ↓reduceIte, hsuf, hkv, hne_u, hrest curSec,
                 bind, Except.bind]
    | block b =>
      simp only [List.flatMap_cons, prettyInstItemLines, List.cons_append]
      rw [parseInstLines]
      have hsec := hit0.1
      have hne_lb : ((b.sectionNt ++ "()::") == "{") = false := by
        apply beq_eq_false_iff_ne.mpr
        intro h0
        have hlen := congrArg (fun s => s.toList.length) h0
        rw [String.toList_append] at hlen
        have h4 : ("()::" : String).toList.length = 4 := by decide
        have h1 : ("{" : String).toList.length = 1 := by decide
        rw [List.length_append, h4, h1] at hlen
        omega
      have hsuf : stripSuffixStr "()::" (b.sectionNt ++ "()::") = some b.sectionNt := by
        unfold stripSuffixStr endsWithStr
        simp [String.toList_append, List.reverse_append,
              List.length_append, Nat.add_sub_cancel, String.ofList_toList]
      have hsec_ne : b.sectionNt.isEmpty = false := String.isEmpty_eq_false_iff.mpr hsec.1.1.1
      simp only [hne_lb, Bool.false_eq_true, ↓reduceIte, hsuf, hsec_ne]
      rw [parseInstLines]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hcb := collectBraceBody_append (prettyInstBlockBody b)
        (rest.flatMap prettyInstItemLines) (prettyInstBlockBody_no_rbrace b)
      rw [List.append_assoc, List.singleton_append, hcb]
      simp only [parseInstBlockLines_pretty b hit0, hrest b.sectionNt, bind, Except.bind]

/-- Lossless round-trip theorem for instruction files (`<= std3`). -/
public theorem parseInstItems_pretty (items : List InstItem)
    (hit : ∀ it ∈ items, InstItemWf it) :
    parseInstItems (prettyInstItems items) = .ok items := by
  unfold parseInstItems prettyInstItems
  rw [preprocessString_canonical false (items.flatMap prettyInstItemLines) (by
    intro l hl
    rcases List.mem_flatMap.mp hl with ⟨it, hit_mem, hline⟩
    exact prettyInstItemLines_canonical it (hit it hit_mem) l hline)]
  exact parseInstLines_pretty items hit ""

end LeanQbe.T.Examples.Xed.Spec.InstParser
