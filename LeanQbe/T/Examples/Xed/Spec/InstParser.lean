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
    · injection h with hp; injection hp with _ hr; subst hr; simp
    · cases hc : collectBraceBody ls with
      | none => rw [hc] at h; cases h
      | some p =>
        rw [hc] at h; injection h with hp; injection hp with _ hr; subst hr
        have := collectBraceBody_rest_le ls p.1 p.2 hc; simp; omega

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

private theorem kvSplit_key_sp_val (k pfx v : String) (hv_trim : trimAscii v = v)
    (hpfx : pfx = k ++ " : " := by decide) (hk : isSafePlainTok k = true := by decide) :
    kvSplit (pfx ++ v) = some (k, v) := by
  subst hpfx
  have hks := safePlainTok_of_isSafePlainTok hk
  have h1 : (k ++ " : " ++ v).toList = (k ++ " ").toList ++ ':' :: (" " ++ v).toList := by
    rw [show (" : " : String) = " " ++ ":" ++ " " by decide]
    simp [String.toList_append, List.append_assoc]
  have hno : ':' ∉ (k ++ " ").toList := by simp [String.toList_append, hks.2.2]
  have hr : match (" " ++ v).toList with | ':' :: _ => False | _ => True := by
    rw [String.toList_append, show (" " : String).toList = [' '] by decide]; trivial
  unfold kvSplit
  rw [h1, kvSplitChars_canonical _ _ hno hr, String.ofList_toList, String.ofList_toList,
    trimAscii_space_append (.of_safeTok hks.1), trimAscii_space_prepend, hv_trim]

private theorem foldInstBlockLines_append (acc : InstBlockAcc) (l1 l2 : List String) :
    foldInstBlockLines acc (l1 ++ l2) =
      (foldInstBlockLines acc l1).bind (fun acc' => foldInstBlockLines acc' l2) := by
  induction l1 generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.cons_append, foldInstBlockLines]
    cases stepInstBlockLine acc l with | error _ => rfl | ok acc' => exact ih acc'

private theorem kvSplit_tokList {α : Type} (k pfxE pfxV : String) (xs : List α)
    (pr : α → String) (hSafe : ∀ x ∈ xs, SafeTok (pr x))
    (hpE : kvSplit pfxE = some (k, "") := by decide)
    (hpV : pfxV = k ++ " : " := by decide) (hk : isSafePlainTok k = true := by decide) :
    let v := if xs.isEmpty then "" else joinWith " " (xs.map pr)
    kvSplit (if xs.isEmpty then pfxE else pfxV ++ joinWith " " (xs.map pr)) = some (k, v) ∧
    tokSplit v = xs.map pr := by
  cases xs with
  | nil => exact ⟨hpE, rfl⟩
  | cons x rest =>
    have htoks : ∀ s ∈ (x :: rest).map pr, SafeTok s := by
      intro s hs; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs; exact hSafe y hy
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact ⟨kvSplit_key_sp_val k pfxV _ (joinSpaces_canonicalLine (by simp) htoks).2.2.2.2.1 hpV hk,
      tokSplit_join_canonical _ (fun s hs => (htoks s hs).1)⟩

private theorem foldInstForm_pretty (acc : InstBlockAcc) (f : InstForm) (hf : InstFormWf f) :
    foldInstBlockLines acc (prettyInstFormLines f) =
      .ok { flushCurForm acc with curForm := some f } := by
  obtain ⟨hpats, hops, hifm⟩ := hf
  obtain ⟨hkv_p, hts_p⟩ := kvSplit_tokList "PATTERN" "PATTERN :" "PATTERN : " f.pattern
    prettyPatTok (fun x hx => (patStrOk_patTok x (hpats x hx)).1)
  obtain ⟨hkv_o, hts_o⟩ := kvSplit_tokList "OPERANDS" "OPERANDS :" "OPERANDS : " f.operands
    prettyOpSpec (fun x hx => prettyOpSpec_safeTok x (hops x hx))
  unfold prettyInstFormLines
  simp only [List.cons_append, List.nil_append, foldInstBlockLines, stepInstBlockLine,
    hkv_p, hts_p, list_mapM_ok_id parsePatTok prettyPatTok f.pattern
      (fun x hx => parsePatTok_pretty x (hpats x hx)),
    hkv_o, hts_o, list_mapM_ok_id parseOpSpec prettyOpSpec f.operands
      (fun x hx => parseOpSpec_pretty x (hops x hx)), bind, Except.bind]
  cases hi : f.iform with
  | none => simp only [foldInstBlockLines]; cases f; simp_all
  | some s =>
    have hs := hifm s hi
    simp only [foldInstBlockLines, stepInstBlockLine,
      kvSplit_key_sp_val "IFORM" "IFORM : " s hs.1.2.2.2.2.1,
      String.isEmpty_eq_false_iff.mpr hs.1.1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    cases f; simp_all

private theorem foldInstForms_pretty_cons (f : InstForm) (rest : List InstForm)
    (hfs : ∀ x ∈ (f :: rest), InstFormWf x) :
    ∀ acc : InstBlockAcc,
      foldInstBlockLines acc ((f :: rest).flatMap prettyInstFormLines) =
        .ok { (flushCurForm acc) with
              curForm := (f :: rest).getLast?
              revForms := (f :: rest).dropLast.reverse ++ (flushCurForm acc).revForms } := by
  induction rest generalizing f with
  | nil => intro acc; simp [foldInstForm_pretty acc f (hfs f List.mem_cons_self)]
  | cons g gs ih =>
    intro acc
    rw [List.flatMap_cons, foldInstBlockLines_append,
        foldInstForm_pretty acc f (hfs f List.mem_cons_self)]
    simp only [Except.bind, ih g (fun x hx => hfs x (List.mem_cons_of_mem f hx)),
      List.getLast?_cons_cons, List.dropLast_cons_of_ne_nil (by simp : g :: gs ≠ []),
      List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, flushCurForm]

private theorem foldBind {acc acc' res : InstBlockAcc} {l1 l2 : List String}
    (h1 : foldInstBlockLines acc l1 = .ok acc') (h2 : foldInstBlockLines acc' l2 = .ok res) :
    foldInstBlockLines acc (l1 ++ l2) = .ok res := by
  rw [foldInstBlockLines_append, h1]; exact h2

private theorem foldOptKv_step (k pfx : String) (o : Option String)
    (upd : InstBlock → Option String → InstBlock) {acc res : InstBlockAcc} {rest : List String}
    (hstep : ∀ (a : InstBlockAcc) (s : String),
      kvSplit (pfx ++ s) = some (k, s) → s.isEmpty = false →
      stepInstBlockLine a (pfx ++ s) = .ok { a with blk := upd a.blk (some s) } := by
        intro a s hkv hne; simp [stepInstBlockLine, hkv, hne])
    (h0 : upd acc.blk none = acc.blk := by rfl)
    (hpfx : pfx = k ++ " : " := by decide) (hk : isSafePlainTok k = true := by decide) :
    (∀ s, o = some s → SafeValStr s) →
    foldInstBlockLines { acc with blk := upd acc.blk o } rest = .ok res →
    foldInstBlockLines acc ((match o with | none => [] | some s => [pfx ++ s]) ++ rest) =
      .ok res := by
  intro ho hnext; refine foldBind ?_ hnext
  cases o with
  | none => cases acc; simp [foldInstBlockLines, h0]
  | some s =>
    have hs := ho s rfl
    simp [foldInstBlockLines, hstep acc s (kvSplit_key_sp_val k pfx s hs.1.2.2.2.2.1 hpfx hk)
      (String.isEmpty_eq_false_iff.mpr hs.1.1), bind, Except.bind]

private theorem foldIfFalse_step {c : Bool} {l : String} (upd : InstBlock → InstBlock)
    {acc res : InstBlockAcc} {rest : List String}
    (h0 : c = true → upd acc.blk = acc.blk)
    (h1 : c = false → stepInstBlockLine acc l = .ok { acc with blk := upd acc.blk })
    (hnext : foldInstBlockLines { acc with blk := upd acc.blk } rest = .ok res) :
    foldInstBlockLines acc ((if c then [] else [l]) ++ rest) = .ok res := by
  refine foldBind ?_ hnext
  cases hc : c with
  | true => cases acc; simp [foldInstBlockLines, h0 hc]
  | false => simp [foldInstBlockLines, h1 hc, bind, Except.bind]

private theorem foldOne_step {l : String} (upd : InstBlock → InstBlock)
    {acc res : InstBlockAcc} {rest : List String}
    (h1 : stepInstBlockLine acc l = .ok { acc with blk := upd acc.blk })
    (hnext : foldInstBlockLines { acc with blk := upd acc.blk } rest = .ok res) :
    foldInstBlockLines acc ([l] ++ rest) = .ok res :=
  foldBind (by simp [foldInstBlockLines, h1, bind, Except.bind]) hnext

private theorem foldInstHeader_pretty (b : InstBlock) (hb : InstBlockWf b) :
    foldInstBlockLines (initBlockAcc b.sectionNt) (prettyInstHeaderLines b) =
      .ok { blk := { b with forms := [] }
          , hasIclass := true, curForm := none, revForms := [] } := by
  obtain ⟨_, hic, hcat, hext, hisa, hattr, hexc, hflg, hunm, hdis, hdisI, hdisA, _, _⟩ := hb
  have stepOptVal : ∀ (k pfxE pfxV v : String), SafeOptValStr v →
      kvSplit pfxE = some (k, "") → pfxV = k ++ " : " → isSafePlainTok k = true →
      kvSplit (if v.isEmpty then pfxE else pfxV ++ v) = some (k, v) := by
    intro k pfxE pfxV v hv hpE hpV hk
    rcases hv with rfl | hv'
    · exact hpE
    · simp only [String.isEmpty_eq_false_iff.mpr hv'.1.1, Bool.false_eq_true, ↓reduceIte]
      exact kvSplit_key_sp_val k pfxV v hv'.1.2.2.2.2.1 hpV hk
  unfold prettyInstHeaderLines
  rw [← List.append_nil (match b.disasmAtt with | none => [] | some s => ["DISASM_ATTSV : " ++ s]),
    show (if b.realOpcode then ["REAL_OPCODE : Y"] else []) =
      if !b.realOpcode then [] else ["REAL_OPCODE : Y"] by cases b.realOpcode <;> rfl]
  simp only [List.append_assoc]
  refine foldBind (l1 := [_, _, _]) (acc' := { initBlockAcc b.sectionNt with
      blk := { (initBlockAcc b.sectionNt).blk with
               iclass := b.iclass, category := b.category, extension := b.extension }
      hasIclass := true }) ?_ ?_
  · simp only [foldInstBlockLines, stepInstBlockLine, bind, Except.bind,
      String.isEmpty_eq_false_iff.mpr hic.1.1, Bool.false_eq_true, ↓reduceIte,
      kvSplit_key_sp_val "ICLASS" "ICLASS : " b.iclass hic.1.2.2.2.2.1,
      stepOptVal "CATEGORY" "CATEGORY :" "CATEGORY : " b.category hcat
        (by decide) (by decide) (by decide),
      stepOptVal "EXTENSION" "EXTENSION :" "EXTENSION : " b.extension hext
        (by decide) (by decide) (by decide)]
  apply foldOptKv_step "ISA_SET" "ISA_SET : " b.isaSet
    (fun blk v => { blk with isaSet := v }) <;> try exact hisa
  refine foldOne_step (fun blk => { blk with cpl := b.cpl }) ?_ ?_
  · simp [stepInstBlockLine, parseNat_prettyNat,
      kvSplit_key_sp_val "CPL" "CPL : " _ (trimAscii_of_no_ws (prettyNat_safe b.cpl).1.1.2)]
  apply foldIfFalse_step (fun blk => { blk with attributes := b.attributes })
    (by cases b.attributes <;> simp [initBlockAcc]) (fun hc => by
      cases ha : b.attributes with
      | nil => simp [ha] at hc
      | cons a as =>
        have hcl := joinSpaces_canonicalLine (by simp) (fun x hx => hattr x (ha ▸ hx))
        simp [stepInstBlockLine, kvSplit_key_sp_val "ATTRIBUTES" "ATTRIBUTES : " _ hcl.2.2.2.2.1,
          tokSplit_join_canonical (a :: as) (fun x hx => (hattr x (ha ▸ hx)).1)])
  apply foldOptKv_step "EXCEPTIONS" "EXCEPTIONS : " b.exceptions
    (fun blk v => { blk with exceptions := v }) <;> try exact hexc
  apply foldIfFalse_step (fun blk => { blk with flags := b.flags })
    (by cases b.flags <;> simp [initBlockAcc]) (fun hc => by
      cases hf : b.flags with
      | nil => simp [hf] at hc
      | cons fc fcs =>
        have hwf : ∀ x ∈ fc :: fcs, FlagClauseWf x := fun x hx => hflg x (hf ▸ hx)
        simp [stepInstBlockLine, parseFlagsSpec_pretty _ hwf, bind, Except.bind,
          kvSplit_key_sp_val "FLAGS" "FLAGS : " _ (prettyFlagsSpec_trim _ hwf)])
  apply foldOptKv_step "UNAME" "UNAME : " b.uname
    (fun blk v => { blk with uname := v }) <;> try exact hunm
  apply foldIfFalse_step (fun blk => { blk with version := b.version })
    (by simp [initBlockAcc]) (fun _ => by
      simp [stepInstBlockLine, parseNat_prettyNat,
        kvSplit_key_sp_val "VERSION" "VERSION : " _
          (trimAscii_of_no_ws (prettyNat_safe b.version).1.1.2)])
  apply foldIfFalse_step (fun blk => { blk with realOpcode := b.realOpcode })
    (by simp [initBlockAcc]) (fun h => by
      simp at h
      simp [h, stepInstBlockLine,
        show kvSplit "REAL_OPCODE : Y" = some ("REAL_OPCODE", "Y") by decide])
  apply foldOptKv_step "DISASM" "DISASM : " b.disasm
    (fun blk v => { blk with disasm := v }) <;> try exact hdis
  apply foldOptKv_step "DISASM_INTEL" "DISASM_INTEL : " b.disasmIntel
    (fun blk v => { blk with disasmIntel := v }) <;> try exact hdisI
  apply foldOptKv_step "DISASM_ATTSV" "DISASM_ATTSV : " b.disasmAtt
    (fun blk v => { blk with disasmAtt := v }) <;> try exact hdisA
  cases b; rfl

public theorem parseInstBlockLines_pretty (b : InstBlock) (hb : InstBlockWf b) :
    parseInstBlockLines b.sectionNt (prettyInstBlockBody b) = .ok b := by
  unfold parseInstBlockLines prettyInstBlockBody
  rw [foldInstBlockLines_append, foldInstHeader_pretty b hb]; dsimp only [Except.bind]
  cases hf : b.forms with
  | nil => exact False.elim (hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hf)
  | cons f fs =>
    rw [foldInstForms_pretty_cons f fs (fun x hx => hb.2.2.2.2.2.2.2.2.2.2.2.2.2 x (hf ▸ hx))]
    simp only [bind, Except.bind, finishBlockAcc, flushCurForm, List.append_nil,
      List.getLast?_eq_some_getLast (by simp : f :: fs ≠ []),
      List.reverse_cons, List.reverse_reverse,
      List.dropLast_concat_getLast (by simp : f :: fs ≠ []),
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
    cases b; simp_all

private theorem collectBraceBody_append (body rest : List String)
    (hno : ∀ l ∈ body, l ≠ "}") :
    collectBraceBody (body ++ "}" :: rest) = some (body, rest) := by
  induction body with
  | nil => simp [collectBraceBody]
  | cons l ls ih =>
    simp only [List.cons_append, collectBraceBody,
      beq_eq_false_iff_ne.mpr (hno l List.mem_cons_self), Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => hno x (List.mem_cons_of_mem l hx))]

private theorem canonicalLine_flagsSpec (cs : List FlagClause)
    (hne : cs ≠ []) (hcs : ∀ c ∈ cs, FlagClauseWf c) :
    CanonicalLine (prettyFlagsSpec cs) := by
  refine joinWith_canonicalLine (sep := ", ") (by cases cs <;> simp_all) fun s hs => ?_
  obtain ⟨fc, hfc, rfl⟩ := List.mem_map.mp hs
  have hnc := prettyFlagClause_no_comma fc (hcs fc hfc)
  have hne_fc : prettyFlagClause fc ≠ "" := by
    unfold prettyFlagClause; exact append_ne_empty_right (by decide)
  have hnbs : ¬ endsWithBackslash (prettyFlagClause fc) := fun h0 =>
    hnc.2.2.1 (List.mem_of_getLast? (beq_iff_eq.mp h0))
  exact ⟨hne_fc, hnc.2.1, hnc.2.2.2.1, hnc.2.2.2.2, prettyFlagClause_trim fc (hcs fc hfc), hnbs⟩

private def IsBlockKvLine (l : String) : Prop :=
  ∃ k, isSafePlainTok k = true ∧
    (l = k ++ " :" ∨ ∃ v, CanonicalLine v ∧ l = k ++ " : " ++ v)

private theorem isBlockKvLine_props {l : String} (h : IsBlockKvLine l) :
    CanonicalLine l ∧ l ≠ "}" := by
  obtain ⟨k, hk_b, hform⟩ := h
  have hk := (safePlainTok_of_isSafePlainTok hk_b).1
  have hne : ∀ s : String, ':' ∈ s.toList → s ≠ "}" :=
    fun s hm heq => absurd (heq ▸ hm) (by decide)
  rcases hform with rfl | ⟨v, hv, rfl⟩
  · refine ⟨?_, hne _ (by simp [String.toList_append])⟩
    rw [show (" :" : String) = " " ++ ":" by decide, ← String.append_assoc]
    exact CanonicalLine.append_mid (.of_safeTok hk) (CanonicalLine.of_decide (s := ":"))
  · exact ⟨CanonicalLine.append_mid (.of_safeTok hk) hv, hne _ (by simp [String.toList_append])⟩

private theorem kvLine_val (k pfx v : String) (hv : CanonicalLine v)
    (hk : isSafePlainTok k = true := by decide) (hp : pfx = k ++ " : " := by decide) :
    IsBlockKvLine (pfx ++ v) := ⟨k, hk, Or.inr ⟨v, hv, by rw [hp]⟩⟩

private theorem kvLine_optVal (k pfxE pfxV v : String) (hv : SafeOptValStr v)
    (hk : isSafePlainTok k = true := by decide)
    (hpE : pfxE = k ++ " :" := by decide) (hpV : pfxV = k ++ " : " := by decide) :
    IsBlockKvLine (if v.isEmpty then pfxE else pfxV ++ v) := by
  rcases hv with rfl | hv'
  · exact ⟨k, hk, Or.inl hpE⟩
  · simpa [String.isEmpty_eq_false_iff.mpr hv'.1.1] using kvLine_val k pfxV v hv'.1 hk hpV

private theorem kvLine_opt (k : String) {pfx : String} {o : Option String}
    (ho : ∀ s, o = some s → SafeValStr s) {l : String}
    (hl : l ∈ (match o with | none => [] | some s => [pfx ++ s]))
    (hk : isSafePlainTok k = true := by decide) (hp : pfx = k ++ " : " := by decide) :
    IsBlockKvLine l := by
  cases hs : o <;> simp [hs] at hl
  subst hl; exact kvLine_val k pfx _ (ho _ hs).1 hk hp

private theorem kvLine_toks {α : Type} (k pfxE pfxV : String) (xs : List α) (pr : α → String)
    (hSafe : ∀ x ∈ xs, SafeTok (pr x)) (hk : isSafePlainTok k = true := by decide)
    (hpE : pfxE = k ++ " :" := by decide) (hpV : pfxV = k ++ " : " := by decide) :
    IsBlockKvLine (if xs.isEmpty then pfxE else pfxV ++ joinWith " " (xs.map pr)) := by
  cases xs with
  | nil => exact ⟨k, hk, Or.inl hpE⟩
  | cons x rest =>
    refine kvLine_val k pfxV _ (joinSpaces_canonicalLine (by simp) fun s hs => ?_) hk hpV
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs; exact hSafe y hy

private theorem kvLine_ifFalse (k : String) {c : Bool} {pfx v l : String}
    (hl : l ∈ if c then [] else [pfx ++ v]) (hv : c = false → CanonicalLine v)
    (hk : isSafePlainTok k = true := by decide) (hp : pfx = k ++ " : " := by decide) :
    IsBlockKvLine l := by
  cases hc : c <;> simp [hc] at hl
  subst hl; exact kvLine_val k pfx v (hv hc) hk hp

private theorem prettyInstBlockBody_kv (b : InstBlock) (hb : InstBlockWf b) :
    ∀ l ∈ prettyInstBlockBody b, IsBlockKvLine l := by
  obtain ⟨_, hic, hcat, hext, hisa, hattr, hexc, hflg, hunm, hdis, hdisI, hdisA, _, hfs⟩ := hb
  intro l hl
  rcases List.mem_append.mp hl with hhdr | hforms
  · unfold prettyInstHeaderLines at hhdr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hhdr
    rcases hhdr with
      (((((((((((rfl | rfl | rfl) | h) | rfl) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact kvLine_val "ICLASS" "ICLASS : " b.iclass hic.1
    · exact kvLine_optVal "CATEGORY" "CATEGORY :" "CATEGORY : " b.category hcat
    · exact kvLine_optVal "EXTENSION" "EXTENSION :" "EXTENSION : " b.extension hext
    · exact kvLine_opt "ISA_SET" hisa h
    · exact kvLine_val "CPL" "CPL : " _ (.of_safeTok (prettyNat_safe b.cpl).1)
    · exact kvLine_ifFalse "ATTRIBUTES" h (fun hc =>
        joinSpaces_canonicalLine (by intro e; simp [e] at hc) hattr)
    · exact kvLine_opt "EXCEPTIONS" hexc h
    · exact kvLine_ifFalse "FLAGS" h (fun hc =>
        canonicalLine_flagsSpec b.flags (by intro e; simp [e] at hc) hflg)
    · exact kvLine_opt "UNAME" hunm h
    · exact kvLine_ifFalse "VERSION" h (fun _ => .of_safeTok (prettyNat_safe b.version).1)
    · cases hr : b.realOpcode <;> simp [hr] at h
      subst h; exact kvLine_val "REAL_OPCODE" "REAL_OPCODE : " "Y" .of_decide
    · exact kvLine_opt "DISASM" hdis h
    · exact kvLine_opt "DISASM_INTEL" hdisI h
    · exact kvLine_opt "DISASM_ATTSV" hdisA h
  · obtain ⟨f, hf_mem, hfl⟩ := List.mem_flatMap.mp hforms
    obtain ⟨hpats, hops, hifm⟩ := hfs f hf_mem
    unfold prettyInstFormLines at hfl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with (rfl | rfl) | h3
    · exact kvLine_toks "PATTERN" "PATTERN :" "PATTERN : " f.pattern prettyPatTok
        (fun x hx => (patStrOk_patTok x (hpats x hx)).1)
    · exact kvLine_toks "OPERANDS" "OPERANDS :" "OPERANDS : " f.operands prettyOpSpec
        (fun x hx => prettyOpSpec_safeTok x (hops x hx))
    · exact kvLine_opt "IFORM" hifm h3

private theorem prettyInstItemLines_canonical (it : InstItem) (hit : InstItemWf it) :
    ∀ l ∈ prettyInstItemLines it, CanonicalLine l := by
  cases it with
  | udelete u =>
    intro l hl; simp only [prettyInstItemLines, List.mem_singleton] at hl; subst hl
    exact CanonicalLine.append_mid (a := "UDELETE") (mid := " : ") .of_decide hit.1.1
  | block b =>
    intro l hl; unfold prettyInstItemLines at hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | rfl | hbody) | rfl
    · exact CanonicalLine.append (.of_safeTok hit.1.1) .of_decide
    · exact CanonicalLine.of_decide
    · exact (isBlockKvLine_props (prettyInstBlockBody_kv b hit l hbody)).1
    · exact CanonicalLine.of_decide

public theorem parseInstLines_pretty (items : List InstItem)
    (hit : ∀ it ∈ items, InstItemWf it) :
    ∀ curSec, parseInstLines curSec (items.flatMap prettyInstItemLines) = .ok items := by
  have neLb : ∀ s : String, ':' ∈ s.toList → (s == "{") = false :=
    fun s hm => beq_false_of_ne (fun h0 => absurd (h0 ▸ hm) (by decide))
  induction items with
  | nil => intro _; simp [parseInstLines]
  | cons it rest ih =>
    intro curSec
    have hit0 := hit it List.mem_cons_self
    have hrest := ih (fun x hx => hit x (List.mem_cons_of_mem it hx))
    cases it with
    | udelete u =>
      obtain ⟨hu, hnosuf⟩ := hit0
      simp only [List.flatMap_cons, prettyInstItemLines, List.singleton_append]
      rw [parseInstLines]
      have hsuf : stripSuffixStr "()::" ("UDELETE : " ++ u) = none := by
        unfold stripSuffixStr; rw [Bool.eq_false_iff.mpr hnosuf]; rfl
      simp only [neLb ("UDELETE : " ++ u) (by simp [String.toList_append]),
        Bool.false_eq_true, ↓reduceIte, hsuf,
        kvSplit_key_sp_val "UDELETE" "UDELETE : " u hu.1.2.2.2.2.1,
        String.isEmpty_eq_false_iff.mpr hu.1.1, hrest curSec, bind, Except.bind]
    | block b =>
      simp only [List.flatMap_cons, prettyInstItemLines, List.cons_append]
      rw [parseInstLines]
      simp only [neLb (b.sectionNt ++ "()::") (by simp [String.toList_append]),
        Bool.false_eq_true, ↓reduceIte,
        stripSuffixStr_eq, String.isEmpty_eq_false_iff.mpr hit0.1.1.1.1]
      rw [parseInstLines]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hcb := collectBraceBody_append (prettyInstBlockBody b)
        (rest.flatMap prettyInstItemLines)
        (fun l hl => (isBlockKvLine_props (prettyInstBlockBody_kv b hit0 l hl)).2)
      rw [List.append_assoc, List.singleton_append, hcb]
      simp only [parseInstBlockLines_pretty b hit0, hrest b.sectionNt, bind, Except.bind]

/-- Lossless round-trip theorem for instruction files (`<= std3`). -/
public theorem parseInstItems_pretty (items : List InstItem)
    (hit : ∀ it ∈ items, InstItemWf it) :
    parseInstItems (prettyInstItems items) = .ok items := by
  unfold parseInstItems prettyInstItems
  rw [preprocessString_canonical false (items.flatMap prettyInstItemLines) (by
    intro l hl; obtain ⟨it, hit_mem, hline⟩ := List.mem_flatMap.mp hl
    exact prettyInstItemLines_canonical it (hit it hit_mem) l hline)]
  exact parseInstLines_pretty items hit ""

end LeanQbe.T.Examples.Xed.Spec.InstParser
