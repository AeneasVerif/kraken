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
# Intel XED Instruction Operand & Flag Parsers (`InstOpParser.lean`)

Total recursive-descent parsers, pretty-printers, well-formedness predicates,
and constructive `<= std3` lossless round-trip proofs (`parse (pretty ast) = .ok ast`)
for `OPERANDS:` (`OpSpec`, all 12 empirical colon-chunk schemas) and `FLAGS:`
(`FlagClause`, `FlagsSpec`) in `all-{dec,enc,enc2}-instructions.txt`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.InstOpParser

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaParser2
open LeanQbe.T.Examples.Xed.Spec.PatTokParser

-- ============================================================================
-- 1. Operand Access, Visibility, Multi-Reg & LHS/RHS Parsers
-- ============================================================================

/-- Parse an `OPERANDS:` read/write access mode (`r`, `w`, `rw`, `cr`, `cw`, `crw`, `rcw`). -/
@[expose] public def parseOpRw? (s : String) : Option OpRw :=
  match s with
  | "r" => some .r
  | "w" => some .w
  | "rw" => some .rw
  | "cr" => some .cr
  | "cw" => some .cw
  | "crw" => some .crw
  | "rcw" => some .rcw
  | _ => none

/-- Pretty-print an `OpRw`. -/
@[expose] public def prettyOpRw : OpRw → String
  | .r => "r"
  | .w => "w"
  | .rw => "rw"
  | .cr => "cr"
  | .cw => "cw"
  | .crw => "crw"
  | .rcw => "rcw"

/-- Parse an explicit `OPERANDS:` visibility modifier (`EXPL`, `IMPL`, `SUPP`, `ECOND`). -/
@[expose] public def parseOpVis? (s : String) : Option OpVis :=
  match s with
  | "EXPL" => some .expl
  | "IMPL" => some .impl
  | "SUPP" => some .supp
  | "ECOND" => some .econd
  | _ => none

/-- Pretty-print an `OpVis` (returns `none` for `.default`). -/
@[expose] public def prettyOpVis? : OpVis → Option String
  | .default => none
  | .expl => some "EXPL"
  | .impl => some "IMPL"
  | .supp => some "SUPP"
  | .econd => some "ECOND"

/-- Parse a `MULTI{SOURCE,DEST,SOURCEDEST}<n>` operand modifier. -/
@[expose] public def parseMultiReg? (s : String) : Option MultiRegKind :=
  match stripPrefixStr "MULTISOURCEDEST" s with
  | some rest => (parseNat? rest).map .sourceDest
  | none =>
    match stripPrefixStr "MULTISOURCE" s with
    | some rest => (parseNat? rest).map .source
    | none =>
      match stripPrefixStr "MULTIDEST" s with
      | some rest => (parseNat? rest).map .dest
      | none => none

/-- Pretty-print a `MultiRegKind`. -/
@[expose] public def prettyMultiReg : MultiRegKind → String
  | .source n => "MULTISOURCE" ++ prettyNat n
  | .dest n => "MULTIDEST" ++ prettyNat n
  | .sourceDest n => "MULTISOURCEDEST" ++ prettyNat n

/-- Parse `OpName[=(NT() | XED_REG_<r> | <nat>)]`. -/
@[expose] public def parseOpLhs (s : String) : Except String (String × OpRhs) :=
  match splitFirstStr "=" s with
  | none =>
    if s.isEmpty then .error "empty operand LHS" else .ok (s, .bare)
  | some (lhs, rhs) =>
    if lhs.isEmpty || rhs.isEmpty then .error s!"malformed operand binding: {s}"
    else
      match stripSuffixStr "()" rhs with
      | some nt =>
        if nt.isEmpty then .error s!"empty operand NT: {s}"
        else .ok (lhs, .nt nt)
      | none =>
        match stripPrefixStr "XED_REG_" rhs with
        | some reg =>
          if reg.isEmpty then .error s!"empty operand reg: {s}"
          else .ok (lhs, .reg reg)
        | none =>
          match parseNat? rhs with
          | some n => .ok (lhs, .imm n)
          | none => .error s!"unrecognized operand RHS '{rhs}' in {s}"

/-- Pretty-print `(lhs, rhs)` of an `OpSpec`. -/
@[expose] public def prettyOpLhs (lhs : String) : OpRhs → String
  | .bare => lhs
  | .nt nm => lhs ++ "=" ++ nm ++ "()"
  | .reg nm => lhs ++ "=XED_REG_" ++ nm
  | .imm n => lhs ++ "=" ++ prettyNat n

/-- Fold colon-separated modifiers after `lhs:rw` into an `OpSpec`. -/
@[expose] public def parseOpMods (op : OpSpec) : List String → Except String OpSpec
  | [] => .ok op
  | m :: ms =>
    if m.isEmpty then .error "empty operand modifier"
    else
      match parseOpVis? m with
      | some v => parseOpMods { op with vis := v } ms
      | none =>
        match stripPrefixStr "TXT=" m with
        | some cvt =>
          if cvt.isEmpty then .error "empty TXT= converter"
          else parseOpMods { op with txtCvt := some cvt } ms
        | none =>
          match parseMultiReg? m with
          | some mr => parseOpMods { op with multiReg := some mr } ms
          | none =>
            match op.oc2 with
            | none => parseOpMods { op with oc2 := some m } ms
            | some _ =>
              match op.xtype with
              | none => parseOpMods { op with xtype := some m } ms
              | some _ => .error s!"excess operand modifier '{m}'"

/-- Parse a single `OPERANDS:` token into an `OpSpec`. -/
@[expose] public def parseOpSpec (tok : String) : Except String OpSpec :=
  if tok.isEmpty then .error "empty operand token"
  else
    match splitOnChar ':' tok with
    | [] => .error "empty operand token"
    | [lhsStr] => do
      let (lhs, rhs) ← parseOpLhs lhsStr
      .ok { lhs := lhs, rhs := rhs, rw := none, vis := .default,
            oc2 := none, xtype := none, txtCvt := none, multiReg := none }
    | lhsStr :: rwStr :: mods => do
      let (lhs, rhs) ← parseOpLhs lhsStr
      match parseOpRw? rwStr with
      | none => .error s!"invalid operand rw '{rwStr}' in {tok}"
      | some rwMode =>
        let base : OpSpec :=
          { lhs := lhs, rhs := rhs, rw := some rwMode, vis := .default,
            oc2 := none, xtype := none, txtCvt := none, multiReg := none }
        parseOpMods base mods

/-- Canonical colon-separated chunks of an `OpSpec`. -/
@[expose] public def prettyOpParts (op : OpSpec) : List String :=
  let head := prettyOpLhs op.lhs op.rhs
  match op.rw with
  | none => [head]
  | some rwMode =>
    let visL := match prettyOpVis? op.vis with | some v => [v] | none => []
    let oc2L := match op.oc2 with | some w => [w] | none => []
    let xtL := match op.xtype with | some x => [x] | none => []
    let txtL := match op.txtCvt with | some t => ["TXT=" ++ t] | none => []
    let mrL := match op.multiReg with | some m => [prettyMultiReg m] | none => []
    [head, prettyOpRw rwMode] ++ visL ++ oc2L ++ xtL ++ txtL ++ mrL

/-- Pretty-print an `OpSpec` canonically. -/
@[expose] public def prettyOpSpec (op : OpSpec) : String :=
  joinWith ":" (prettyOpParts op)

-- ============================================================================
-- 2. `FLAGS:` Clause & Spec Parsers
-- ============================================================================

/-- Parse a flag effect tag (accepts upstream lowercase and uppercase spellings). -/
@[expose] public def parseFlagActionKind? (s : String) : Option FlagActionKind :=
  match s with
  | "mod" | "MOD" => some .mod
  | "0" => some .zero
  | "1" => some .one
  | "u" | "U" => some .undef
  | "tst" | "TST" => some .tst
  | "pop" | "POP" => some .pop
  | "ah" | "AH" => some .ah
  | _ => none

/-- Pretty-print a `FlagActionKind` in canonical lowercase. -/
@[expose] public def prettyFlagActionKind : FlagActionKind → String
  | .mod => "mod"
  | .zero => "0"
  | .one => "1"
  | .undef => "u"
  | .tst => "tst"
  | .pop => "pop"
  | .ah => "ah"

/-- Parse a single `<flag>-<action>` token inside `[ ... ]`. -/
@[expose] public def parseFlagPair (tok : String) : Except String (String × FlagActionKind) :=
  match splitFirstStr "-" tok with
  | none => .error s!"missing '-' in flag action: {tok}"
  | some (fn, actS) =>
    if fn.isEmpty then .error s!"empty flag name: {tok}"
    else
      match parseFlagActionKind? actS with
      | some a => .ok (fn, a)
      | none => .error s!"invalid flag action '{actS}' in {tok}"

/-- Pretty-print one `<flag>-<action>` pair. -/
@[expose] public def prettyFlagPair (p : String × FlagActionKind) : String :=
  p.1 ++ "-" ++ prettyFlagActionKind p.2

/-- Parse a single comma-separated clause inside `FLAGS:`. -/
@[expose] public def parseFlagClause (raw : String) : Except String FlagClause := do
  let s := trimAscii raw
  match splitFirstStr "[" s with
  | none => .error s!"missing '[' in FLAGS clause: {s}"
  | some (hdrS, rest) =>
    match stripSuffixStr "]" (trimAscii rest) with
    | none => .error s!"missing ']' in FLAGS clause: {s}"
    | some inner =>
      let (cond, mode) ← match tokSplit hdrS with
        | [m] => Except.ok (none, m)
        | [c, m] => Except.ok (some c, m)
        | _ => Except.error s!"invalid FLAGS clause header: {hdrS}"
      let toks := tokSplit inner
      if toks == ["nothing"] then
        .ok { cond := cond, mode := mode, flags := [], nothing := true }
      else
        let pairs ← toks.mapM parseFlagPair
        .ok { cond := cond, mode := mode, flags := pairs, nothing := false }

/-- Pretty-print a single `FlagClause`. -/
@[expose] public def prettyFlagClause (fc : FlagClause) : String :=
  let hdr := match fc.cond with
    | none => fc.mode
    | some c => c ++ " " ++ fc.mode
  let body :=
    if fc.nothing then "nothing"
    else joinWith " " (fc.flags.map prettyFlagPair)
  hdr ++ " [" ++ body ++ "]"

/-- Parse a full `FLAGS:` value (comma-separated clauses). -/
@[expose] public def parseFlagsSpec (s : String) : Except String (List FlagClause) :=
  let trimmed := trimAscii s
  if trimmed.isEmpty then .ok []
  else (splitOnChar ',' trimmed).mapM parseFlagClause

/-- Pretty-print a `List FlagClause` canonically. -/
@[expose] public def prettyFlagsSpec (cs : List FlagClause) : String :=
  joinWith ", " (cs.map prettyFlagClause)

-- ============================================================================
-- 3. Well-Formedness Predicates & Constructive Round-Trip Proofs (`<= std3`)
-- ============================================================================

/-- Token safe inside colon-delimited `OPERANDS:` fields (no whitespace, `#`, `\`, `:`, `=`). -/
@[expose] public def OpIdentWf (s : String) : Prop :=
  SafePlainTok s ∧ '=' ∉ s.toList ∧ '(' ∉ s.toList ∧ ')' ∉ s.toList

/-- Modifier token that will not collide with visibility, `TXT=`, or `MULTI*` prefixes. -/
@[expose] public def OpCodeTokWf (s : String) : Prop :=
  SafePlainTok s ∧
  parseOpVis? s = none ∧
  stripPrefixStr "TXT=" s = none ∧
  parseMultiReg? s = none

@[expose] public def OpRhsWf : OpRhs → Prop
  | .bare => True
  | .nt nm => OpIdentWf nm
  | .reg nm => OpIdentWf nm
  | .imm _ => True

@[expose] public def OpSpecWf (op : OpSpec) : Prop :=
  OpIdentWf op.lhs ∧
  OpRhsWf op.rhs ∧
  (op.rw = none →
    op.vis = .default ∧ op.oc2 = none ∧ op.xtype = none ∧
    op.txtCvt = none ∧ op.multiReg = none) ∧
  (op.oc2 = none → op.xtype = none) ∧
  (∀ w, op.oc2 = some w → OpCodeTokWf w) ∧
  (∀ x, op.xtype = some x → OpCodeTokWf x) ∧
  (∀ t, op.txtCvt = some t → SafePlainTok t)

@[expose] public def FlagTokenWf (s : String) : Prop :=
  SafePlainTok s ∧ '[' ∉ s.toList ∧ ']' ∉ s.toList ∧ ',' ∉ s.toList ∧ '-' ∉ s.toList

@[expose] public def FlagClauseWf (fc : FlagClause) : Prop :=
  FlagTokenWf fc.mode ∧
  (∀ c, fc.cond = some c → FlagTokenWf c) ∧
  (fc.nothing = true → fc.flags = []) ∧
  (∀ p ∈ fc.flags, FlagTokenWf p.1)

-- Small reusable string/list lemmas

private theorem append_ne_empty {a b : String} (ha : a ≠ "") : a ++ b ≠ "" :=
  String.isEmpty_eq_false_iff.mp (isEmpty_append_false ha)

private theorem digitChar_ne (d : Nat) (c : Char) (h : ¬('0' ≤ c ∧ c ≤ '9')) :
    digitChar d ≠ c := by
  have hd : '0' ≤ digitChar d ∧ digitChar d ≤ '9' := by
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
    | _ + 9 => simp only [digitChar]; decide
  intro heq; subst heq; exact h hd

private theorem stripPrefixStr_append (pre rest : String) :
    stripPrefixStr pre (pre ++ rest) = some rest := by
  unfold stripPrefixStr startsWithStr
  simp [String.toList_append, String.ofList_toList]

private theorem stripPrefixStr_none_of_hd_ne {pre s : String}
    (hpre : pre.toList ≠ []) (hs : s.toList ≠ [])
    (hne : pre.toList.head hpre ≠ s.toList.head hs) :
    stripPrefixStr pre s = none := by
  unfold stripPrefixStr startsWithStr
  cases hp : pre.toList with
  | nil => exact False.elim (hpre hp)
  | cons p ps =>
    cases hst : s.toList with
    | nil => exact False.elim (hs hst)
    | cons c cs =>
      have hpc : p ≠ c := by simpa [hp, hst] using hne
      have hfalse : (List.take (p :: ps).length (c :: cs) == p :: ps) = false := by
        simp [List.take_succ_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)]
      rw [hfalse]; rfl

private theorem stripSuffixStr_append (a suf : String) :
    stripSuffixStr suf (a ++ suf) = some a := by
  unfold stripSuffixStr endsWithStr
  simp [String.toList_append, List.reverse_append,
        List.length_append, Nat.add_sub_cancel, String.ofList_toList]

private theorem splitFirstStr_char_append (c : Char) (a b : String) (ha : c ∉ a.toList) :
    splitFirstStr (String.ofList [c]) (a ++ String.ofList [c] ++ b) = some (a, b) := by
  unfold splitFirstStr
  have hne : (String.ofList [c]).isEmpty = false := by
    rw [String.isEmpty_eq_false_iff]
    intro h
    have h0 := congrArg String.toList h
    simp at h0
  simp only [hne, Bool.false_eq_true, ↓reduceIte, String.toList_ofList,
             String.toList_append, List.append_assoc, List.singleton_append]
  suffices ∀ (xs : List Char) (acc : List Char), c ∉ xs →
      splitFirstChars [c] acc (xs ++ c :: b.toList) =
      some (String.ofList (acc.reverse ++ xs), b) by
    simpa [String.ofList_toList] using this a.toList [] ha
  intro xs
  induction xs with
  | nil =>
    intro acc _
    simp [splitFirstChars, String.ofList_toList]
  | cons x xs ih =>
    intro acc hmem
    have hx : x ≠ c := fun h => hmem (h ▸ List.mem_cons_self)
    have hxs : c ∉ xs := fun h => hmem (List.mem_cons_of_mem x h)
    have hbeq : ([x] == [c]) = false := by
      simp [beq_eq_false_iff_ne.mpr hx]
    simp only [List.cons_append, splitFirstChars, List.length_singleton,
               List.take_succ_cons, List.take_zero, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih (x :: acc) hxs]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem splitOnChar_joinWith (sep : Char) :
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

public theorem parseOpRw_pretty (rwMode : OpRw) : parseOpRw? (prettyOpRw rwMode) = some rwMode := by
  cases rwMode <;> rfl

public theorem parseOpVis_pretty (v : OpVis) (s : String) (h : prettyOpVis? v = some s) :
    parseOpVis? s = some v := by
  cases v <;> simp [prettyOpVis?] at h <;> subst h <;> rfl

public theorem parseMultiReg_pretty (m : MultiRegKind) :
    parseMultiReg? (prettyMultiReg m) = some m := by
  cases m with
  | source n =>
    unfold prettyMultiReg parseMultiReg?
    dsimp only
    have h1 : stripPrefixStr "MULTISOURCEDEST" ("MULTISOURCE" ++ prettyNat n) = none := by
      unfold stripPrefixStr startsWithStr
      have hlen : ("MULTISOURCEDEST" : String).toList.length = 15 := by decide
      have hdigits := prettyNat_chars n
      have hne : (("MULTISOURCE" ++ prettyNat n).toList.take 15 ==
          ("MULTISOURCEDEST" : String).toList) = false := by
        rw [String.toList_append]
        have hm : ("MULTISOURCE" : String).toList =
            ['M','U','L','T','I','S','O','U','R','C','E'] := by decide
        have hd : ("MULTISOURCEDEST" : String).toList =
            ['M','U','L','T','I','S','O','U','R','C','E','D','E','S','T'] := by decide
        rw [hm, hd]
        cases hpn : (prettyNat n).toList with
        | nil => decide
        | cons d ds =>
          obtain ⟨k, hk⟩ := hdigits d (hpn ▸ List.mem_cons_self)
          have hneD : d ≠ 'D' := hk ▸ digitChar_ne k 'D' (by decide)
          simp [List.take_succ_cons, beq_eq_false_iff_ne.mpr hneD]
      rw [hlen, hne]; rfl
    rw [h1]
    dsimp only
    rw [stripPrefixStr_append]
    dsimp only
    rw [parseNat_prettyNat]
    rfl
  | dest n =>
    unfold prettyMultiReg parseMultiReg?
    dsimp only
    have h1 : stripPrefixStr "MULTISOURCEDEST" ("MULTIDEST" ++ prettyNat n) = none := by
      unfold stripPrefixStr startsWithStr
      rw [String.toList_append]
      have h1' : ("MULTIDEST" : String).toList = ['M','U','L','T','I','D','E','S','T'] := by decide
      have h2' : ("MULTISOURCEDEST" : String).toList =
          ['M','U','L','T','I','S','O','U','R','C','E','D','E','S','T'] := by decide
      rw [h1', h2']; simp [List.take_succ_cons]
    have h2 : stripPrefixStr "MULTISOURCE" ("MULTIDEST" ++ prettyNat n) = none := by
      unfold stripPrefixStr startsWithStr
      rw [String.toList_append]
      have h1' : ("MULTIDEST" : String).toList = ['M','U','L','T','I','D','E','S','T'] := by decide
      have h2' : ("MULTISOURCE" : String).toList =
          ['M','U','L','T','I','S','O','U','R','C','E'] := by decide
      rw [h1', h2']; simp [List.take_succ_cons]
    rw [h1]; dsimp only
    rw [h2]; dsimp only
    rw [stripPrefixStr_append]; dsimp only
    rw [parseNat_prettyNat]
    rfl
  | sourceDest n =>
    unfold prettyMultiReg parseMultiReg?
    dsimp only
    rw [stripPrefixStr_append]; dsimp only
    rw [parseNat_prettyNat]
    rfl

public theorem parseOpLhs_pretty (lhs : String) (rhs : OpRhs)
    (hl : OpIdentWf lhs) (hr : OpRhsWf rhs) :
    parseOpLhs (prettyOpLhs lhs rhs) = .ok (lhs, rhs) := by
  have hl_ne : lhs.isEmpty = false := String.isEmpty_eq_false_iff.mpr hl.1.1.1.1
  have hl_noeq : '=' ∉ lhs.toList := hl.2.1
  cases rhs with
  | bare =>
    unfold prettyOpLhs parseOpLhs
    dsimp only
    have hnone := splitFirstStr_none_char '=' lhs hl_noeq
    have heq : (String.ofList ['=']) = "=" := by decide
    rw [heq] at hnone
    rw [hnone]; dsimp only; rw [hl_ne]; rfl
  | nt nm =>
    have hsp := splitFirstStr_char_append '=' lhs (nm ++ "()") hl_noeq
    have heq : (String.ofList ['=']) = "=" := by decide
    rw [heq] at hsp
    have hnm_ne : nm.isEmpty = false := String.isEmpty_eq_false_iff.mpr hr.1.1.1.1
    have hne2 : (nm ++ "()").isEmpty = false := isEmpty_append_false hr.1.1.1.1
    have hstr : prettyOpLhs lhs (.nt nm) = lhs ++ "=" ++ (nm ++ "()") := by
      simp [prettyOpLhs, String.append_assoc]
    rw [hstr]; unfold parseOpLhs
    rw [hsp]; dsimp only; rw [hl_ne, hne2]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [stripSuffixStr_append nm "()"]; dsimp only; rw [hnm_ne]
    rfl
  | reg nm =>
    have hsp := splitFirstStr_char_append '=' lhs ("XED_REG_" ++ nm) hl_noeq
    have heq : (String.ofList ['=']) = "=" := by decide
    rw [heq] at hsp
    have hnm_ne : nm.isEmpty = false := String.isEmpty_eq_false_iff.mpr hr.1.1.1.1
    have hne2 : ("XED_REG_" ++ nm).isEmpty = false := isEmpty_append_false (by decide)
    have hnsuf : stripSuffixStr "()" ("XED_REG_" ++ nm) = none := by
      have hrp : ')' ∉ ("XED_REG_" ++ nm).toList := by
        rw [String.toList_append]
        intro hm
        cases List.mem_append.mp hm with
        | inl h => exact absurd h (by decide)
        | inr h => exact hr.2.2.2 h
      unfold stripSuffixStr endsWithStr
      cases hrev : ("XED_REG_" ++ nm).toList.reverse with
      | nil => simp
      | cons c cs =>
        have hc_mem : c ∈ ("XED_REG_" ++ nm).toList :=
          List.mem_reverse.mp (hrev ▸ List.mem_cons_self)
        have hc : c ≠ ')' := fun he => hrp (he ▸ hc_mem)
        have hpar : ("()" : String).toList.reverse = [')', '('] := by decide
        have hlen : ("()" : String).toList.length = 2 := by decide
        have hne_eq : (List.take 2 (c :: cs) == [')', '(']) = false := by
          simp [List.take_succ_cons, beq_eq_false_iff_ne.mpr hc]
        rw [hpar, hlen, hne_eq]; rfl
    have hreg_eq : prettyOpLhs lhs (.reg nm) = lhs ++ "=" ++ ("XED_REG_" ++ nm) := by
      unfold prettyOpLhs; dsimp only
      have h1 : ("=XED_REG_" : String) = "=" ++ "XED_REG_" := by decide
      rw [h1, ← String.append_assoc, String.append_assoc]
    rw [hreg_eq]; unfold parseOpLhs
    rw [hsp]; dsimp only; rw [hl_ne, hne2]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hnsuf]; dsimp only; rw [stripPrefixStr_append]; dsimp only; rw [hnm_ne]; rfl
  | imm n =>
    unfold prettyOpLhs parseOpLhs
    dsimp only
    have hsp := splitFirstStr_char_append '=' lhs (prettyNat n) hl_noeq
    have heq : (String.ofList ['=']) = "=" := by decide
    rw [heq] at hsp
    have hpn_safe := prettyNat_safe n
    have hne2 : (prettyNat n).isEmpty = false := String.isEmpty_eq_false_iff.mpr hpn_safe.1.1.1
    have hdigits := prettyNat_chars n
    have hnsuf : stripSuffixStr "()" (prettyNat n) = none := by
      unfold stripSuffixStr endsWithStr
      cases hrev : (prettyNat n).toList.reverse with
      | nil => simp
      | cons c cs =>
        have hc_mem : c ∈ (prettyNat n).toList :=
          List.mem_reverse.mp (hrev ▸ List.mem_cons_self)
        obtain ⟨k, hk⟩ := hdigits c hc_mem
        have hc : c ≠ ')' := hk ▸ digitChar_ne k ')' (by decide)
        have hpar : ("()" : String).toList = ['(', ')'] := by decide
        rw [hpar]
        simp [List.take_succ_cons, beq_eq_false_iff_ne.mpr hc]
    have hnpfx : stripPrefixStr "XED_REG_" (prettyNat n) = none := by
      have hneL : (prettyNat n).toList ≠ [] := fun hl =>
        hpn_safe.1.1.1 (by rw [← String.ofList_toList (s := prettyNat n), hl])
      apply stripPrefixStr_none_of_hd_ne (by decide) hneL
      have hhd_mem : (prettyNat n).toList.head hneL ∈ (prettyNat n).toList :=
        List.head_mem hneL
      obtain ⟨k, hk⟩ := hdigits _ hhd_mem
      have hX : ("XED_REG_" : String).toList.head (by decide) = 'X' := by decide
      rw [hX, hk]
      exact Ne.symm (digitChar_ne k 'X' (by decide))
    rw [hsp]; dsimp only; rw [hl_ne, hne2]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hnsuf]; dsimp only; rw [hnpfx]; dsimp only; rw [parseNat_prettyNat]

private theorem prettyOpLhs_safePlain (lhs : String) (rhs : OpRhs)
    (hl : OpIdentWf lhs) (hr : OpRhsWf rhs) : SafePlainTok (prettyOpLhs lhs rhs) := by
  have noWsEq : ∀ c ∈ ("=" : String).toList, isAsciiWs c = false ∧ c ≠ '#' ∧ c ≠ '\\' ∧
      c ≠ '/' ∧ c ≠ ':' := by decide
  have mkSafe : ∀ {a b}, SafePlainTok a → SafePlainTok b → SafePlainTok (a ++ b) := by
    intro a b ha hb
    refine ⟨⟨⟨append_ne_empty ha.1.1.1, fun c hc => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [String.toList_append] at hc
      cases List.mem_append.mp hc with
      | inl h => exact ha.1.1.2 c h
      | inr h => exact hb.1.1.2 c h
    · rw [String.toList_append]; intro hm
      cases List.mem_append.mp hm with | inl h => exact ha.1.2.1 h | inr h => exact hb.1.2.1 h
    · rw [String.toList_append]; intro hm
      cases List.mem_append.mp hm with | inl h => exact ha.1.2.2 h | inr h => exact hb.1.2.2 h
    · rw [String.toList_append]; intro hm
      cases List.mem_append.mp hm with | inl h => exact ha.2.1 h | inr h => exact hb.2.1 h
    · rw [String.toList_append]; intro hm
      cases List.mem_append.mp hm with | inl h => exact ha.2.2 h | inr h => exact hb.2.2 h
  have safeEq : SafePlainTok "=" := by
    refine ⟨⟨⟨by decide, fun c hc => (noWsEq c hc).1⟩, by decide, by decide⟩, by decide, by decide⟩
  have safePar : SafePlainTok "()" := by
    refine ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, by decide, by decide⟩
  have safeRegPfx : SafePlainTok "=XED_REG_" := by
    refine ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, by decide, by decide⟩
  cases rhs with
  | bare => exact hl.1
  | nt nm => exact mkSafe (mkSafe (mkSafe hl.1 safeEq) hr.1) safePar
  | reg nm => exact mkSafe (mkSafe hl.1 safeRegPfx) hr.1
  | imm n => exact mkSafe (mkSafe hl.1 safeEq) (prettyNat_safe n)

private theorem parseOpVis_none_of_hd {s : String} {c : Char}
    (hhead : s.toList.head? = some c) (hE : c ≠ 'E') (hI : c ≠ 'I') (hS : c ≠ 'S') :
    parseOpVis? s = none := by
  have hne : ∀ (k : String) (d : Char), k.toList.head? = some d → c ≠ d → s ≠ k := by
    intro k d hk hcd heq
    subst heq; rw [hhead] at hk; exact hcd (Option.some.inj hk)
  have h1 : s ≠ "EXPL" := hne "EXPL" 'E' (by decide) hE
  have h2 : s ≠ "IMPL" := hne "IMPL" 'I' (by decide) hI
  have h3 : s ≠ "SUPP" := hne "SUPP" 'S' (by decide) hS
  have h4 : s ≠ "ECOND" := hne "ECOND" 'E' (by decide) hE
  unfold parseOpVis?
  split
  · exact False.elim (h1 rfl)
  · exact False.elim (h2 rfl)
  · exact False.elim (h3 rfl)
  · exact False.elim (h4 rfl)
  · rfl

private theorem head?_append_of_head? {a b : String} {c : Char}
    (ha : a.toList.head? = some c) : (a ++ b).toList.head? = some c := by
  rw [String.toList_append]
  cases h : a.toList with
  | nil => rw [h] at ha; cases ha
  | cons x xs => rw [h] at ha; simpa using ha

private theorem stripPrefixStr_none_of_head? {pre s : String} {p c : Char}
    (hpre : pre.toList.head? = some p) (hs : s.toList.head? = some c) (hne : p ≠ c) :
    stripPrefixStr pre s = none := by
  cases hp : pre.toList with
  | nil => rw [hp] at hpre; cases hpre
  | cons p' ps =>
    cases hst : s.toList with
    | nil => rw [hst] at hs; cases hs
    | cons c' cs =>
      rw [hp] at hpre; rw [hst] at hs
      injection hpre with hp_eq; injection hs with hc_eq
      subst hp_eq hc_eq
      unfold stripPrefixStr startsWithStr
      rw [hp, hst]
      simp [List.take_succ_cons, beq_eq_false_iff_ne.mpr (Ne.symm hne)]

private def optTxtList : Option String → List String
  | some t => ["TXT=" ++ t]
  | none => []

private def optMrList : Option MultiRegKind → List String
  | some m => [prettyMultiReg m]
  | none => []

private theorem parseOpMods_txt_multi (op : OpSpec)
    (txtOpt : Option String) (mrOpt : Option MultiRegKind)
    (htxtOpt : ∀ t, txtOpt = some t → SafePlainTok t) :
    parseOpMods op (optTxtList txtOpt ++ optMrList mrOpt) =
      .ok { op with
            txtCvt := match txtOpt with | some t => some t | none => op.txtCvt
            multiReg := match mrOpt with | some m => some m | none => op.multiReg } := by
  have doMr : ∀ (o : OpSpec),
      parseOpMods o (optMrList mrOpt) =
      .ok { o with multiReg := match mrOpt with | some m => some m | none => o.multiReg } := by
    intro o
    cases mrOpt with
    | none => rfl
    | some m =>
      have hne : (prettyMultiReg m).isEmpty = false := by
        cases m <;> exact isEmpty_append_false (by decide)
      have hhdM : (prettyMultiReg m).toList.head? = some 'M' := by
        cases m with
        | source n => exact head?_append_of_head? (a := "MULTISOURCE") (c := 'M') (by decide)
        | dest n => exact head?_append_of_head? (a := "MULTIDEST") (c := 'M') (by decide)
        | sourceDest n =>
          exact head?_append_of_head? (a := "MULTISOURCEDEST") (c := 'M') (by decide)
      have hnv : parseOpVis? (prettyMultiReg m) = none :=
        parseOpVis_none_of_hd hhdM (by decide) (by decide) (by decide)
      have hntxt : stripPrefixStr "TXT=" (prettyMultiReg m) = none :=
        stripPrefixStr_none_of_head? (p := 'T') (by decide) hhdM (by decide)
      unfold optMrList parseOpMods
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hnv, hntxt, parseMultiReg_pretty]
      rfl
  cases txtOpt with
  | none => simpa [optTxtList] using doMr op
  | some t =>
    have ht := htxtOpt t rfl
    have ht_ne : t.isEmpty = false := String.isEmpty_eq_false_iff.mpr ht.1.1.1
    have hm_ne : ("TXT=" ++ t).isEmpty = false := isEmpty_append_false (by decide)
    have hhdT : ("TXT=" ++ t).toList.head? = some 'T' :=
      head?_append_of_head? (a := "TXT=") (c := 'T') (by decide)
    have hnv : parseOpVis? ("TXT=" ++ t) = none :=
      parseOpVis_none_of_hd hhdT (by decide) (by decide) (by decide)
    unfold optTxtList
    rw [List.singleton_append, parseOpMods]
    simp only [hm_ne, Bool.false_eq_true, ↓reduceIte, hnv, stripPrefixStr_append, ht_ne]
    simpa using doMr { op with txtCvt := some t }

private theorem prettyOpParts_safePlain (op : OpSpec) (hop : OpSpecWf op) :
    ∀ p ∈ prettyOpParts op, SafePlainTok p := by
  obtain ⟨hl, hr, _, _, hoc2, hxt, htxt⟩ := hop
  unfold prettyOpParts
  cases op.rw with
  | none =>
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact prettyOpLhs_safePlain op.lhs op.rhs hl hr
  | some rwMode =>
    intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((((rfl | rfl) | hvis) | hoc) | hxo) | htx) | hmr
    · exact prettyOpLhs_safePlain op.lhs op.rhs hl hr
    · cases rwMode <;> exact ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, by decide, by decide⟩
    · cases hv : op.vis <;> simp [prettyOpVis?, hv] at hvis
      all_goals
        subst hvis
        exact ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, by decide, by decide⟩
    · cases ho : op.oc2 with
      | none => simp only [ho, List.not_mem_nil] at hoc
      | some w =>
        simp only [ho, List.mem_singleton] at hoc
        rw [hoc]; exact (hoc2 w ho).1
    · cases hx : op.xtype with
      | none => simp only [hx, List.not_mem_nil] at hxo
      | some x =>
        simp only [hx, List.mem_singleton] at hxo
        rw [hxo]; exact (hxt x hx).1
    · cases ht : op.txtCvt with
      | none => simp [ht] at htx
      | some t =>
        simp [ht] at htx; subst htx
        have hts := htxt t ht
        have htxt_ok : ∀ c ∈ ("TXT=" : String).toList, isAsciiWs c = false := by decide
        refine ⟨⟨⟨append_ne_empty (by decide), fun c hc => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
        · rw [String.toList_append] at hc
          cases List.mem_append.mp hc with
          | inl h => exact htxt_ok c h
          | inr h => exact hts.1.1.2 c h
        · rw [String.toList_append]; intro h
          cases List.mem_append.mp h with
          | inl h => exact absurd h (by decide)
          | inr h => exact hts.1.2.1 h
        · rw [String.toList_append]; intro h
          cases List.mem_append.mp h with
          | inl h => exact absurd h (by decide)
          | inr h => exact hts.1.2.2 h
        · rw [String.toList_append]; intro h
          cases List.mem_append.mp h with
          | inl h => exact absurd h (by decide)
          | inr h => exact hts.2.1 h
        · rw [String.toList_append]; intro h
          cases List.mem_append.mp h with
          | inl h => exact absurd h (by decide)
          | inr h => exact hts.2.2 h
    · cases hm : op.multiReg with
      | none => simp [hm] at hmr
      | some m =>
        simp [hm] at hmr; subst hmr
        have mkMr : ∀ pre n, SafePlainTok pre → SafePlainTok (pre ++ prettyNat n) := by
          intro pre n hpre
          have hpn := prettyNat_safe n
          refine ⟨⟨⟨append_ne_empty hpre.1.1.1, fun c hc => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
          · rw [String.toList_append] at hc
            cases List.mem_append.mp hc with
            | inl h => exact hpre.1.1.2 c h
            | inr h => exact hpn.1.1.2 c h
          · rw [String.toList_append]; intro h
            cases List.mem_append.mp h with
            | inl h => exact hpre.1.2.1 h | inr h => exact hpn.1.2.1 h
          · rw [String.toList_append]; intro h
            cases List.mem_append.mp h with
            | inl h => exact hpre.1.2.2 h | inr h => exact hpn.1.2.2 h
          · rw [String.toList_append]; intro h
            cases List.mem_append.mp h with | inl h => exact hpre.2.1 h | inr h => exact hpn.2.1 h
          · rw [String.toList_append]; intro h
            cases List.mem_append.mp h with | inl h => exact hpre.2.2 h | inr h => exact hpn.2.2 h
        cases m with
        | source n =>
          exact mkMr "MULTISOURCE" n
            ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, by decide, by decide⟩
        | dest n =>
          exact mkMr "MULTIDEST" n
            ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, by decide, by decide⟩
        | sourceDest n =>
          exact mkMr "MULTISOURCEDEST" n
            ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, by decide, by decide⟩

public theorem prettyOpSpec_safeTok (op : OpSpec) (hop : OpSpecWf op) :
    SafeTok (prettyOpSpec op) := by
  have hparts := prettyOpParts_safePlain op hop
  have hne : prettyOpParts op ≠ [] := by
    unfold prettyOpParts; cases op.rw <;> simp
  unfold prettyOpSpec
  have hjoin : ∀ ps : List String, ps ≠ [] → (∀ p ∈ ps, SafePlainTok p) →
      SafeTok (joinWith ":" ps) := by
    intro ps
    induction ps with
    | nil => intro h; exact False.elim (h rfl)
    | cons p rest ih =>
      intro _ hp
      cases rest with
      | nil => exact (hp p List.mem_cons_self).1
      | cons q qs =>
        have hp0 := (hp p List.mem_cons_self).1
        have hrest := ih (by simp) (fun x hx => hp x (List.mem_cons_of_mem p hx))
        have hcol_ok : ∀ c ∈ (":" : String).toList, isAsciiWs c = false := by decide
        unfold joinWith
        refine ⟨⟨append_ne_empty (append_ne_empty hp0.1.1), fun c hc => ?_⟩, ?_, ?_⟩
        · rw [String.toList_append, String.toList_append] at hc
          rcases List.mem_append.mp hc with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · exact hp0.1.2 c h1a
            · exact hcol_ok c h1b
          · exact hrest.1.2 c h2
        · rw [String.toList_append, String.toList_append]; intro h
          rcases List.mem_append.mp h with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · exact hp0.2.1 h1a
            · exact absurd h1b (by decide)
          · exact hrest.2.1 h2
        · rw [String.toList_append, String.toList_append]; intro h
          rcases List.mem_append.mp h with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · exact hp0.2.2 h1a
            · exact absurd h1b (by decide)
          · exact hrest.2.2 h2
  exact hjoin (prettyOpParts op) hne hparts

/-- Lossless round-trip theorem for `OPERANDS:` tokens (`<= std3`). -/
public theorem parseOpSpec_pretty (op : OpSpec) (hop : OpSpecWf op) :
    parseOpSpec (prettyOpSpec op) = .ok op := by
  have hsafe := prettyOpSpec_safeTok op hop
  have htok_ne : (prettyOpSpec op).isEmpty = false := String.isEmpty_eq_false_iff.mpr hsafe.1.1
  have hparts := prettyOpParts_safePlain op hop
  have hne : prettyOpParts op ≠ [] := by unfold prettyOpParts; cases op.rw <;> simp
  have hsplit := splitOnChar_joinWith ':' (prettyOpParts op) hne (fun p hp => (hparts p hp).2.2)
  have hcol : String.ofList [':'] = ":" := by decide
  rw [hcol] at hsplit
  obtain ⟨hl, hr, hrwNone, hoc2None, hoc2, hxt, htxt⟩ := hop
  unfold parseOpSpec
  simp only [htok_ne, Bool.false_eq_true, ↓reduceIte]
  unfold prettyOpSpec
  rw [hsplit]
  cases hrw : op.rw with
  | none =>
    obtain ⟨hv, ho, hx, ht, hm⟩ := hrwNone hrw
    simp only [prettyOpParts, hrw]
    rw [parseOpLhs_pretty op.lhs op.rhs hl hr]
    simp only [bind, Except.bind]
    cases op; simp_all
  | some rwMode =>
    simp only [prettyOpParts, hrw, List.cons_append, List.nil_append]
    rw [parseOpLhs_pretty op.lhs op.rhs hl hr]
    simp only [bind, Except.bind, parseOpRw_pretty]
    let base : OpSpec :=
      { lhs := op.lhs, rhs := op.rhs, rw := some rwMode, vis := .default,
        oc2 := none, xtype := none, txtCvt := none, multiReg := none }
    have stepVis : ∀ (rest : List String),
        parseOpMods base ((match prettyOpVis? op.vis with | some v => [v] | none => []) ++ rest) =
          parseOpMods { base with vis := op.vis } rest := by
      intro rest
      cases hv : op.vis with
      | default => rfl
      | expl | impl | supp | econd =>
        simp [prettyOpVis?, parseOpMods, parseOpVis?]
    change parseOpMods base _ = _
    rw [List.append_assoc, List.append_assoc, List.append_assoc, stepVis]
    cases ho : op.oc2 with
    | none =>
      have hx : op.xtype = none := hoc2None ho
      simp only [hx, List.nil_append]
      have hfin := parseOpMods_txt_multi { base with vis := op.vis } op.txtCvt op.multiReg htxt
      change parseOpMods { base with vis := op.vis }
        (optTxtList op.txtCvt ++ optMrList op.multiReg) = _
      rw [hfin]
      cases op with | mk _ _ _ _ _ _ t m =>
        simp only [base] at hrw ho hx ⊢; subst hrw ho hx; cases t <;> cases m <;> rfl
    | some w =>
      obtain ⟨hw_safe, hw_nv, hw_ntxt, hw_nmr⟩ := hoc2 w ho
      have hw_ne : w.isEmpty = false := String.isEmpty_eq_false_iff.mpr hw_safe.1.1.1
      simp only [List.singleton_append]
      rw [parseOpMods]
      simp only [hw_ne, Bool.false_eq_true, ↓reduceIte, hw_nv, hw_ntxt, hw_nmr]
      cases hx : op.xtype with
      | none =>
        simp only [List.nil_append]
        have hfin := parseOpMods_txt_multi { base with vis := op.vis, oc2 := some w }
            op.txtCvt op.multiReg htxt
        change parseOpMods { base with vis := op.vis, oc2 := some w }
            (optTxtList op.txtCvt ++ optMrList op.multiReg) = _
        rw [hfin]
        cases op with | mk _ _ _ _ _ _ t m =>
          simp only [base] at hrw ho hx ⊢; subst hrw ho hx; cases t <;> cases m <;> rfl
      | some x =>
        obtain ⟨hx_safe, hx_nv, hx_ntxt, hx_nmr⟩ := hxt x hx
        have hx_ne : x.isEmpty = false := String.isEmpty_eq_false_iff.mpr hx_safe.1.1.1
        simp only [List.singleton_append]
        rw [parseOpMods]
        simp only [hx_ne, Bool.false_eq_true, ↓reduceIte, hx_nv, hx_ntxt, hx_nmr]
        have hfin := parseOpMods_txt_multi
            { base with vis := op.vis, oc2 := some w, xtype := some x }
            op.txtCvt op.multiReg htxt
        change parseOpMods { base with vis := op.vis, oc2 := some w, xtype := some x }
            (optTxtList op.txtCvt ++ optMrList op.multiReg) = _
        rw [hfin]
        cases op with | mk _ _ _ _ _ _ t m =>
          simp only [base] at hrw ho hx ⊢; subst hrw ho hx; cases t <;> cases m <;> rfl

-- ============================================================================
-- 4. `FLAGS:` Round-Trip Proofs (`<= std3`)
-- ============================================================================

public theorem parseFlagActionKind_pretty (a : FlagActionKind) :
    parseFlagActionKind? (prettyFlagActionKind a) = some a := by
  cases a <;> rfl

public theorem parseFlagPair_pretty (p : String × FlagActionKind) (hp : FlagTokenWf p.1) :
    parseFlagPair (prettyFlagPair p) = .ok p := by
  unfold prettyFlagPair parseFlagPair
  have hsp := splitFirstStr_char_append '-' p.1 (prettyFlagActionKind p.2) hp.2.2.2.2
  have hdash : String.ofList ['-'] = "-" := by decide
  rw [hdash] at hsp
  have hne : p.1.isEmpty = false := String.isEmpty_eq_false_iff.mpr hp.1.1.1.1
  rw [hsp]; dsimp only
  simp only [hne, Bool.false_eq_true, ↓reduceIte, parseFlagActionKind_pretty]

private theorem prettyFlagPair_canonicalTok (p : String × FlagActionKind) (hp : FlagTokenWf p.1) :
    CanonicalTok (prettyFlagPair p) := by
  have hdash_ok : ∀ c ∈ ("-" : String).toList, isAsciiWs c = false := by decide
  have hact_ok : ∀ c ∈ (prettyFlagActionKind p.2).toList, isAsciiWs c = false := by
    cases p.2 <;> decide
  unfold prettyFlagPair
  refine ⟨append_ne_empty (append_ne_empty hp.1.1.1.1), fun c hc => ?_⟩
  rw [String.toList_append, String.toList_append] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact hp.1.1.1.2 c h1a
    · exact hdash_ok c h1b
  · exact hact_ok c h2

private theorem prettyFlagPair_no_special (p : String × FlagActionKind) (hp : FlagTokenWf p.1) :
    '[' ∉ (prettyFlagPair p).toList ∧ ']' ∉ (prettyFlagPair p).toList ∧
    ',' ∉ (prettyFlagPair p).toList ∧ '#' ∉ (prettyFlagPair p).toList ∧
    '\\' ∉ (prettyFlagPair p).toList ∧ '\n' ∉ (prettyFlagPair p).toList ∧
    '\r' ∉ (prettyFlagPair p).toList := by
  have act_ok : ∀ c ∈ (prettyFlagActionKind p.2).toList,
      c ≠ '[' ∧ c ≠ ']' ∧ c ≠ ',' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '\n' ∧ c ≠ '\r' := by
    cases p.2 <;> decide
  have dash_ok : ∀ c ∈ ("-" : String).toList,
      c ≠ '[' ∧ c ≠ ']' ∧ c ≠ ',' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '\n' ∧ c ≠ '\r' := by decide
  have step : ∀ ch, (ch ∉ p.1.toList) → (∀ c ∈ ("-" : String).toList, c ≠ ch) →
      (∀ c ∈ (prettyFlagActionKind p.2).toList, c ≠ ch) → ch ∉ (prettyFlagPair p).toList := by
    intro ch h1 h2 h3 hm
    unfold prettyFlagPair at hm
    rw [String.toList_append, String.toList_append] at hm
    rcases List.mem_append.mp hm with ha | hb
    · rcases List.mem_append.mp ha with ha1 | ha2
      · exact h1 ha1
      · exact h2 ch ha2 rfl
    · exact h3 ch hb rfl
  refine ⟨step '[' hp.2.1 (fun c hc => (dash_ok c hc).1) (fun c hc => (act_ok c hc).1),
          step ']' hp.2.2.1 (fun c hc => (dash_ok c hc).2.1) (fun c hc => (act_ok c hc).2.1),
          step ',' hp.2.2.2.1 (fun c hc => (dash_ok c hc).2.2.1) (fun c hc => (act_ok c hc).2.2.1),
          step '#' hp.1.1.2.1 (fun c hc => (dash_ok c hc).2.2.2.1)
            (fun c hc => (act_ok c hc).2.2.2.1),
          step '\\' hp.1.1.2.2 (fun c hc => (dash_ok c hc).2.2.2.2.1)
            (fun c hc => (act_ok c hc).2.2.2.2.1),
          step '\n' (fun hm => by have := hp.1.1.1.2 '\n' hm; simp [isAsciiWs] at this)
            (fun c hc => (dash_ok c hc).2.2.2.2.2.1) (fun c hc => (act_ok c hc).2.2.2.2.2.1),
          step '\r' (fun hm => by have := hp.1.1.1.2 '\r' hm; simp [isAsciiWs] at this)
            (fun c hc => (dash_ok c hc).2.2.2.2.2.2) (fun c hc => (act_ok c hc).2.2.2.2.2.2)⟩

private theorem joinWith_sp_no_char (ch : Char) (hsp : ch ≠ ' ') :
    ∀ (xs : List String), (∀ x ∈ xs, ch ∉ x.toList) → ch ∉ (joinWith " " xs).toList
  | [], _ => by simp [joinWith]
  | [x], hx => hx x List.mem_cons_self
  | x :: y :: rest, hx => by
    unfold joinWith
    rw [String.toList_append, String.toList_append]
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact hx x List.mem_cons_self h1a
      · have hspL : (" " : String).toList = [' '] := by decide
        rw [hspL] at h1b; simp only [List.mem_singleton] at h1b; exact hsp h1b
    · exact joinWith_sp_no_char ch hsp (y :: rest)
        (fun z hz => hx z (List.mem_cons_of_mem x hz)) h2

private def FirstNotWs : List Char → Prop
  | [] => True
  | c :: _ => isAsciiWs c = false

private def FirstNotWsNe : List Char → Prop
  | [] => False
  | c :: _ => isAsciiWs c = false

private theorem firstNotWs_of_ne {xs : List Char} (h : FirstNotWsNe xs) : FirstNotWs xs := by
  cases xs with
  | nil => exact False.elim h
  | cons _ _ => exact h

private theorem trimAscii_of_ends {s : String}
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

private theorem trimAscii_space_prepend (s : String) :
    trimAscii (" " ++ s) = trimAscii s := by
  unfold trimAscii dropTrailingWs
  rw [String.toList_append]
  have hsp : (" " : String).toList = [' '] := by decide
  rw [hsp, List.singleton_append]
  simp [dropLeadingWs, isAsciiWs]

private theorem mapM_parseFlagPair_pretty :
    ∀ (ps : List (String × FlagActionKind)), (∀ p ∈ ps, FlagTokenWf p.1) →
      (ps.map prettyFlagPair).mapM parseFlagPair = .ok ps
  | [], _ => rfl
  | p :: ps, hp => by
    have hp0 := parseFlagPair_pretty p (hp p List.mem_cons_self)
    have hrest := mapM_parseFlagPair_pretty ps (fun x hx => hp x (List.mem_cons_of_mem p hx))
    simp only [List.map_cons, List.mapM_cons, hp0, bind, Except.bind]
    rw [hrest]; rfl

private theorem tokSplit_append_space (s : String) :
    tokSplit (s ++ " ") = tokSplit s := by
  unfold tokSplit
  rw [String.toList_append]
  have hsp : (" " : String).toList = [' '] := by decide
  rw [hsp]
  suffices ∀ cur cs, tokSplitChars cur (cs ++ [' ']) = tokSplitChars cur cs from this [] s.toList
  intro cur cs
  induction cs generalizing cur with
  | nil =>
    simp [tokSplitChars, isAsciiWs]
  | cons c cs ih =>
    simp only [List.cons_append, tokSplitChars]
    split
    · split
      · exact ih []
      · exact congrArg (_ :: ·) (ih [])
    · exact ih (c :: cur)

public theorem prettyFlagClause_no_comma (fc : FlagClause) (hfc : FlagClauseWf fc) :
    ',' ∉ (prettyFlagClause fc).toList ∧ '#' ∉ (prettyFlagClause fc).toList ∧
    '\\' ∉ (prettyFlagClause fc).toList ∧ '\n' ∉ (prettyFlagClause fc).toList ∧
    '\r' ∉ (prettyFlagClause fc).toList := by
  obtain ⟨hmode, hcond, _, hfls⟩ := hfc
  have body_no : ∀ ch, ch ≠ ' ' → (ch ∉ ("nothing" : String).toList) →
      (∀ p ∈ fc.flags, ch ∉ (prettyFlagPair p).toList) →
      ch ∉ (if fc.nothing then "nothing"
            else joinWith " " (fc.flags.map prettyFlagPair)).toList := by
    intro ch hsp hnoth hps
    cases fc.nothing with
    | true => simpa using hnoth
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply joinWith_sp_no_char ch hsp
      intro s hs
      rcases List.mem_map.mp hs with ⟨p, hp, rfl⟩
      exact hps p hp
  have hdr_no : ∀ ch, ch ≠ ' ' → ch ∉ fc.mode.toList →
      (∀ c, fc.cond = some c → ch ∉ c.toList) →
      ch ∉ (match fc.cond with | none => fc.mode | some c => c ++ " " ++ fc.mode).toList := by
    intro ch hsp hm hc
    cases hco : fc.cond with
    | none => exact hm
    | some c =>
      simp only [String.toList_append]
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · exact hc c hco h1a
        · have hspL : (" " : String).toList = [' '] := by decide
          rw [hspL] at h1b; simp only [List.mem_singleton] at h1b; exact hsp h1b
      · exact hm h2
  have combine : ∀ ch, ch ≠ ' ' → ch ≠ '[' → ch ≠ ']' → ch ∉ ("nothing" : String).toList →
      ch ∉ fc.mode.toList → (∀ c, fc.cond = some c → ch ∉ c.toList) →
      (∀ p ∈ fc.flags, ch ∉ (prettyFlagPair p).toList) →
      ch ∉ (prettyFlagClause fc).toList := by
    intro ch hsp hlb hrb hn hm hc hps hmem
    unfold prettyFlagClause at hmem
    simp only [String.toList_append] at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · rcases List.mem_append.mp h1a with h1a1 | h1a2
        · exact hdr_no ch hsp hm hc h1a1
        · have hL : (" [" : String).toList = [' ', '['] := by decide
          rw [hL] at h1a2
          rcases List.mem_cons.mp h1a2 with rfl | hrest
          · exact hsp rfl
          · simp only [List.mem_singleton] at hrest; exact hlb hrest
      · exact body_no ch hsp hn hps h1b
    · have hR : ("]" : String).toList = [']'] := by decide
      rw [hR] at h2; simp only [List.mem_singleton] at h2; exact hrb h2
  refine ⟨combine ',' (by decide) (by decide) (by decide) (by decide) hmode.2.2.2.1
            (fun c hc => (hcond c hc).2.2.2.1)
            (fun p hp => (prettyFlagPair_no_special p (hfls p hp)).2.2.1),
          combine '#' (by decide) (by decide) (by decide) (by decide) hmode.1.1.2.1
            (fun c hc => (hcond c hc).1.1.2.1)
            (fun p hp => (prettyFlagPair_no_special p (hfls p hp)).2.2.2.1),
          combine '\\' (by decide) (by decide) (by decide) (by decide) hmode.1.1.2.2
            (fun c hc => (hcond c hc).1.1.2.2)
            (fun p hp => (prettyFlagPair_no_special p (hfls p hp)).2.2.2.2.1),
          combine '\n' (by decide) (by decide) (by decide) (by decide)
            (fun hm => by have := hmode.1.1.1.2 '\n' hm; simp [isAsciiWs] at this)
            (fun c hc hm => by have := (hcond c hc).1.1.1.2 '\n' hm; simp [isAsciiWs] at this)
            (fun p hp => (prettyFlagPair_no_special p (hfls p hp)).2.2.2.2.2.1),
          combine '\r' (by decide) (by decide) (by decide) (by decide)
            (fun hm => by have := hmode.1.1.1.2 '\r' hm; simp [isAsciiWs] at this)
            (fun c hc hm => by have := (hcond c hc).1.1.1.2 '\r' hm; simp [isAsciiWs] at this)
            (fun p hp => (prettyFlagPair_no_special p (hfls p hp)).2.2.2.2.2.2)⟩

private theorem first_not_ws_append (s suf : String) (hs : CanonicalTok s) :
    FirstNotWsNe (s ++ suf).toList := by
  rw [String.toList_append]
  cases hcs : s.toList with
  | nil => exact False.elim (hs.1 (by rw [← String.ofList_toList (s := s), hcs]))
  | cons c cs => exact hs.2 c (hcs ▸ List.mem_cons_self)

private theorem last_not_ws_rbracket (pre : String) :
    FirstNotWsNe (pre ++ "]").toList.reverse := by
  rw [String.toList_append]
  have hR : ("]" : String).toList = [']'] := by decide
  rw [hR, List.reverse_append]
  simp [FirstNotWsNe, isAsciiWs]

public theorem prettyFlagClause_trim (fc : FlagClause) (hfc : FlagClauseWf fc) :
    trimAscii (prettyFlagClause fc) = prettyFlagClause fc := by
  apply trimAscii_of_ends
  · apply firstNotWs_of_ne
    unfold prettyFlagClause
    cases hc : fc.cond with
    | none =>
      have h := first_not_ws_append fc.mode
        (" [" ++ (if fc.nothing then "nothing"
          else joinWith " " (fc.flags.map prettyFlagPair)) ++ "]")
        hfc.1.1.1.1
      simpa only [String.append_assoc] using h
    | some c =>
      have h := first_not_ws_append c
        (" " ++ fc.mode ++ " [" ++
          (if fc.nothing then "nothing" else joinWith " " (fc.flags.map prettyFlagPair)) ++ "]")
        (hfc.2.1 c hc).1.1.1
      simpa only [String.append_assoc] using h
  · exact firstNotWs_of_ne (last_not_ws_rbracket _)

public theorem parseFlagClause_pretty (fc : FlagClause) (hfc : FlagClauseWf fc) :
    parseFlagClause (prettyFlagClause fc) = .ok fc := by
  unfold parseFlagClause
  dsimp only
  rw [prettyFlagClause_trim fc hfc]
  obtain ⟨hmode, hcond, hnoth, hfls⟩ := hfc
  let hdr := match fc.cond with | none => fc.mode | some c => c ++ " " ++ fc.mode
  let body := if fc.nothing then "nothing" else joinWith " " (fc.flags.map prettyFlagPair)
  have hhdr_no_lb : '[' ∉ (hdr ++ " ").toList := by
    rw [String.toList_append]
    intro hm
    cases List.mem_append.mp hm with
    | inr h => exact absurd h (by decide)
    | inl h =>
      cases hc : fc.cond with
      | none =>
        have h' : '[' ∈ fc.mode.toList := by simpa [hdr, hc] using h
        exact hmode.2.1 h'
      | some c =>
        have h' : '[' ∈ (c ++ " " ++ fc.mode).toList := by simpa [hdr, hc] using h
        rw [String.toList_append, String.toList_append] at h'
        rcases List.mem_append.mp h' with h1 | h3
        · rcases List.mem_append.mp h1 with h1a | h2
          · exact (hcond c hc).2.1 h1a
          · exact absurd h2 (by decide)
        · exact hmode.2.1 h3
  have hstr : prettyFlagClause fc = (hdr ++ " ") ++ "[" ++ (body ++ "]") := by
    unfold prettyFlagClause
    have h1 : (" [" : String) = " " ++ "[" := by decide
    simp only [hdr, body, h1, String.append_assoc]
  rw [hstr]
  have hsp := splitFirstStr_char_append '[' (hdr ++ " ") (body ++ "]") hhdr_no_lb
  have hlb : String.ofList ['['] = "[" := by decide
  rw [hlb] at hsp
  rw [hsp]
  dsimp only
  have htrim_rest : trimAscii (body ++ "]") = body ++ "]" := by
    apply trimAscii_of_ends
    · apply firstNotWs_of_ne
      cases hb : fc.nothing with
      | true =>
        have hbn : body = "nothing" := by simp [body, hb]
        rw [hbn]; exact first_not_ws_append "nothing" "]" ⟨by decide, by decide⟩
      | false =>
        cases hf : fc.flags with
        | nil =>
          have hbn : body = "" := by simp [body, hb, hf, joinWith]
          rw [hbn]; simp [FirstNotWsNe, isAsciiWs]
        | cons p ps =>
          have hct := prettyFlagPair_canonicalTok p (hfls p (hf ▸ List.mem_cons_self))
          have hbn : body = joinWith " " (prettyFlagPair p :: ps.map prettyFlagPair) := by
            simp [body, hb, hf]
          rw [hbn]
          cases ps with
          | nil =>
            simpa [joinWith] using first_not_ws_append (prettyFlagPair p) "]" hct
          | cons q qs =>
            have h := first_not_ws_append (prettyFlagPair p)
              (" " ++ joinWith " " (prettyFlagPair q :: qs.map prettyFlagPair) ++ "]") hct
            simpa only [List.map_cons, joinWith, String.append_assoc] using h
    · exact firstNotWs_of_ne (last_not_ws_rbracket body)
  rw [htrim_rest, stripSuffixStr_append body "]"]
  dsimp only
  have hhdr_toks : tokSplit (hdr ++ " ") =
      match fc.cond with | none => [fc.mode] | some c => [c, fc.mode] := by
    rw [tokSplit_append_space]
    cases hc : fc.cond with
    | none =>
      have h1 := tokSplit_join_canonical [fc.mode] (by
        intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hmode.1.1.1)
      simpa [hdr, hc, joinWith] using h1
    | some c =>
      have h1 := tokSplit_join_canonical [c, fc.mode] (by
        intro t ht; rcases List.mem_cons.mp ht with h | ht
        · rw [h]; exact (hcond c hc).1.1.1
        · simp only [List.mem_singleton] at ht; rw [ht]; exact hmode.1.1.1)
      simpa [hdr, hc, joinWith, String.append_assoc] using h1
  rw [hhdr_toks]
  cases hb : fc.nothing with
  | true =>
    have hf0 : fc.flags = [] := hnoth hb
    have hbn : body = "nothing" := by simp [body, hb]
    have ht : tokSplit "nothing" = ["nothing"] := by decide
    rw [hbn, ht]
    simp only [beq_self_eq_true, ↓reduceIte]
    cases fc with | mk cond mode flags nothing =>
      simp only at hf0 hb; subst hf0 hb
      cases cond <;> rfl
  | false =>
    have hbn : body = joinWith " " (fc.flags.map prettyFlagPair) := by simp [body, hb]
    have htoks : tokSplit body = fc.flags.map prettyFlagPair := by
      rw [hbn]
      apply tokSplit_join_canonical
      intro t ht
      rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
      exact prettyFlagPair_canonicalTok p (hfls p hp)
    have hne_noth : (fc.flags.map prettyFlagPair == ["nothing"]) = false := by
      cases hf : fc.flags with
      | nil => decide
      | cons p ps =>
        cases ps with
        | nil =>
          simp only [List.map_cons, List.map_nil]
          have hmem : '-' ∈ (prettyFlagPair p).toList := by
            unfold prettyFlagPair
            rw [String.toList_append, String.toList_append]
            apply List.mem_append_left
            apply List.mem_append_right
            decide
          have hne : prettyFlagPair p ≠ "nothing" := by
            intro heq; rw [heq] at hmem; exact absurd hmem (by decide)
          simp [beq_eq_false_iff_ne.mpr hne]
        | cons _ _ => simp
    rw [htoks, hne_noth]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mapM_parseFlagPair_pretty fc.flags hfls]
    cases fc with | mk cond mode flags nothing =>
      simp only at hb; subst hb
      cases cond <;> rfl

private theorem prettyFlagsSpec_last_not_ws :
    ∀ (xs : List FlagClause), xs ≠ [] → FirstNotWsNe (prettyFlagsSpec xs).toList.reverse
  | [], h => False.elim (h rfl)
  | [x], _ => by
    unfold prettyFlagsSpec joinWith prettyFlagClause
    exact last_not_ws_rbracket _
  | x :: y :: zs, _ => by
    have ih := prettyFlagsSpec_last_not_ws (y :: zs) (by simp)
    unfold prettyFlagsSpec at ih ⊢
    simp only [List.map_cons, joinWith, String.toList_append, List.reverse_append] at ih ⊢
    cases hR : (joinWith ", " (prettyFlagClause y :: zs.map prettyFlagClause)).toList.reverse with
    | nil => rw [hR] at ih; exact False.elim ih
    | cons ch restR => rw [hR] at ih; exact ih

public theorem prettyFlagsSpec_trim (cs : List FlagClause) (hcs : ∀ c ∈ cs, FlagClauseWf c) :
    trimAscii (prettyFlagsSpec cs) = prettyFlagsSpec cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    apply trimAscii_of_ends
    · apply firstNotWs_of_ne
      have hc0 := hcs c List.mem_cons_self
      have hfirst : FirstNotWsNe (prettyFlagClause c).toList := by
        unfold prettyFlagClause
        cases hco : c.cond with
        | none =>
          have h := first_not_ws_append c.mode
            (" [" ++ (if c.nothing then "nothing"
              else joinWith " " (c.flags.map prettyFlagPair)) ++ "]")
            hc0.1.1.1.1
          simpa only [String.append_assoc] using h
        | some cond =>
          have h := first_not_ws_append cond
            (" " ++ c.mode ++ " [" ++
              (if c.nothing then "nothing" else joinWith " " (c.flags.map prettyFlagPair)) ++ "]")
            (hc0.2.1 cond hco).1.1.1
          simpa only [String.append_assoc] using h
      cases rest with
      | nil => exact hfirst
      | cons c2 rest2 =>
        unfold prettyFlagsSpec
        simp only [List.map_cons, joinWith, String.toList_append]
        cases hL : (prettyFlagClause c).toList with
        | nil => rw [hL] at hfirst; exact False.elim hfirst
        | cons ch _ => rw [hL] at hfirst; exact hfirst
    · exact firstNotWs_of_ne (prettyFlagsSpec_last_not_ws (c :: rest) (by simp))

private theorem splitOnChar_comma_joinWith :
    ∀ (xs : List String), xs ≠ [] → (∀ x ∈ xs, ',' ∉ x.toList) →
      splitOnChar ',' (joinWith ", " xs) =
        match xs with
        | [] => []
        | x :: rest => x :: rest.map (" " ++ ·)
  | [], hne, _ => False.elim (hne rfl)
  | [x], _, hx => by
    unfold joinWith splitOnChar
    rw [splitOnChar_go_nil ',' x.toList (hx x List.mem_cons_self), String.ofList_toList]
    rfl
  | x :: y :: rest, _, hx => by
    have hx0 : ',' ∉ x.toList := hx x List.mem_cons_self
    have hrest : ∀ z ∈ y :: rest, ',' ∉ z.toList :=
      fun z hz => hx z (List.mem_cons_of_mem x hz)
    have ih := splitOnChar_comma_joinWith (y :: rest) (by simp) hrest
    unfold joinWith
    unfold splitOnChar at ih ⊢
    rw [String.toList_append, String.toList_append]
    have hcs : (", " : String).toList = [',', ' '] := by decide
    rw [hcs, List.append_assoc]
    have hcons : [',', ' '] ++ (joinWith ", " (y :: rest)).toList =
        ',' :: (' ' :: (joinWith ", " (y :: rest)).toList) := rfl
    rw [hcons, splitOnChar_go_cons_sep ',' x.toList _ hx0, String.ofList_toList]
    have hny : ',' ∉ (" " ++ y).toList := by
      rw [String.toList_append]; intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact absurd h1 (by decide)
      · exact hrest y List.mem_cons_self h2
    cases rest with
    | nil =>
      simp only [joinWith]
      have hsp' : (' ' :: y.toList) = (" " ++ y).toList := by
        rw [String.toList_append, show (" " : String).toList = [' '] from by decide]; rfl
      rw [hsp', splitOnChar_go_nil ',' (" " ++ y).toList hny, String.ofList_toList]; rfl
    | cons z zs =>
      simp only [List.map_cons]
      have hgo : splitOnChar.go ',' [] (' ' :: (joinWith ", " (y :: z :: zs)).toList) =
          (" " ++ y) :: splitOnChar.go ',' [] (' ' :: (joinWith ", " (z :: zs)).toList) := by
        simp only [joinWith, String.toList_append, hcs]
        have hre : ' ' :: (y.toList ++ [',', ' '] ++ (joinWith ", " (z :: zs)).toList) =
            (" " ++ y).toList ++ ',' :: (' ' :: (joinWith ", " (z :: zs)).toList) := by
          rw [String.toList_append]; simp [List.append_assoc]
        rw [hre, splitOnChar_go_cons_sep ',' (" " ++ y).toList _ hny, String.ofList_toList]
      rw [hgo]
      have ih_eq : splitOnChar.go ',' [] (joinWith ", " (y :: z :: zs)).toList =
          y :: (" " ++ z) :: zs.map (" " ++ ·) := ih
      simp only [joinWith, String.toList_append, hcs] at ih_eq
      have hre2 : y.toList ++ [',', ' '] ++ (joinWith ", " (z :: zs)).toList =
          y.toList ++ ',' :: (' ' :: (joinWith ", " (z :: zs)).toList) := by
        simp [List.append_assoc]
      rw [hre2, splitOnChar_go_cons_sep ',' y.toList _ (hrest y List.mem_cons_self),
          String.ofList_toList] at ih_eq
      injection ih_eq with _ htail
      rw [htail]

/-- Lossless round-trip theorem for `FLAGS:` specs (`<= std3`). -/
public theorem parseFlagsSpec_pretty (cs : List FlagClause)
    (hcs : ∀ c ∈ cs, FlagClauseWf c) :
    parseFlagsSpec (prettyFlagsSpec cs) = .ok cs := by
  unfold parseFlagsSpec
  dsimp only
  rw [prettyFlagsSpec_trim cs hcs]
  cases cs with
  | nil => rfl
  | cons c rest =>
    have hne_str : (prettyFlagsSpec (c :: rest)).isEmpty = false := by
      rw [String.isEmpty_eq_false_iff]
      intro h0
      have hne_c : prettyFlagClause c ≠ "" := by
        unfold prettyFlagClause
        intro h1
        have h2 := congrArg String.toList h1
        simp [String.toList_append] at h2
      cases rest with
      | nil => exact hne_c (by simpa [prettyFlagsSpec, joinWith] using h0)
      | cons c2 rest2 =>
        have hne_all : prettyFlagClause c ++
            (", " ++ joinWith ", " (prettyFlagClause c2 :: rest2.map prettyFlagClause)) ≠ "" :=
          append_ne_empty hne_c
        simp only [prettyFlagsSpec, List.map_cons, joinWith, String.append_assoc] at h0
        exact hne_all h0
    simp only [hne_str, Bool.false_eq_true, ↓reduceIte]
    unfold prettyFlagsSpec
    have hsplit := splitOnChar_comma_joinWith ((c :: rest).map prettyFlagClause) (by simp) (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨fc, hfc, rfl⟩
      exact (prettyFlagClause_no_comma fc (hcs fc hfc)).1)
    rw [hsplit]
    simp only [List.map_cons, List.mapM_cons]
    rw [parseFlagClause_pretty c (hcs c List.mem_cons_self)]
    simp only [bind, Except.bind]
    have hmap : ∀ (xs : List FlagClause), (∀ x ∈ xs, FlagClauseWf x) →
        ((xs.map prettyFlagClause).map (" " ++ ·)).mapM parseFlagClause = .ok xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x ys ih =>
        intro hxs
        simp only [List.map_cons, List.mapM_cons]
        have hx : parseFlagClause (" " ++ prettyFlagClause x) = .ok x := by
          unfold parseFlagClause; dsimp only
          rw [trimAscii_space_prepend]
          exact parseFlagClause_pretty x (hxs x List.mem_cons_self)
        rw [hx]
        simp only [bind, Except.bind]
        rw [ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
        rfl
    rw [hmap rest (fun y hy => hcs y (List.mem_cons_of_mem c hy))]
    rfl

end LeanQbe.T.Examples.Xed.Spec.InstOpParser
