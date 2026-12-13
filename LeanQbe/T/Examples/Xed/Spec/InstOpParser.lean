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
  ([("r", .r), ("w", .w), ("rw", .rw), ("cr", .cr),
    ("cw", .cw), ("crw", .crw), ("rcw", .rcw)] : List (String × OpRw)).lookup s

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
  ([("EXPL", .expl), ("IMPL", .impl), ("SUPP", .supp), ("ECOND", .econd)] :
    List (String × OpVis)).lookup s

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
  ([("mod", .mod), ("MOD", .mod), ("0", .zero), ("1", .one), ("u", .undef), ("U", .undef),
    ("tst", .tst), ("TST", .tst), ("pop", .pop), ("POP", .pop), ("ah", .ah), ("AH", .ah)] :
    List (String × FlagActionKind)).lookup s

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

private theorem parseOpRw_pretty (rwMode : OpRw) :
    parseOpRw? (prettyOpRw rwMode) = some rwMode := by
  cases rwMode <;> rfl

private theorem parseOpVis_pretty (v : OpVis) (s : String) (h : prettyOpVis? v = some s) :
    parseOpVis? s = some v := by
  cases v with
  | default => cases h
  | expl | impl | supp | econd =>
    dsimp only [prettyOpVis?] at h; injection h with hs; subst hs; rfl

private theorem parseMultiReg_pretty (m : MultiRegKind) :
    parseMultiReg? (prettyMultiReg m) = some m := by
  cases m with
  | source n =>
    unfold prettyMultiReg parseMultiReg?
    rw [stripPrefixStr_none_of_char_not_mem (c := 'D') (by decide)
      (by simp [String.toList_append, prettyNat_not_mem])]; dsimp only
    rw [stripPrefixStr_eq]; dsimp only
    rw [parseNat_prettyNat]; rfl
  | dest n =>
    have hnoO : 'O' ∉ ("MULTIDEST" ++ prettyNat n).toList := by
      simp [String.toList_append, prettyNat_not_mem]
    unfold prettyMultiReg parseMultiReg?
    rw [stripPrefixStr_none_of_char_not_mem (c := 'O') (by decide) hnoO]; dsimp only
    rw [stripPrefixStr_none_of_char_not_mem (c := 'O') (by decide) hnoO]; dsimp only
    rw [stripPrefixStr_eq]; dsimp only
    rw [parseNat_prettyNat]; rfl
  | sourceDest n =>
    unfold prettyMultiReg parseMultiReg?; dsimp only
    rw [stripPrefixStr_eq]; dsimp only
    rw [parseNat_prettyNat]; rfl

private theorem parseOpLhs_pretty (lhs : String) (rhs : OpRhs)
    (hl : OpIdentWf lhs) (hr : OpRhsWf rhs) :
    parseOpLhs (prettyOpLhs lhs rhs) = .ok (lhs, rhs) := by
  have hl_ne : lhs.isEmpty = false := String.isEmpty_eq_false_iff.mpr hl.1.1.1.1
  cases rhs with
  | bare =>
    unfold prettyOpLhs parseOpLhs
    rw [splitFirstStr_none_of_char_not_mem (c := '=') (by decide) hl.2.1]
    simp [hl_ne]
  | nt nm =>
    rw [show prettyOpLhs lhs (.nt nm) = lhs ++ "=" ++ (nm ++ "()") by
      unfold prettyOpLhs; simp only [String.append_assoc]]
    unfold parseOpLhs
    rw [splitFirstStr_of_head_not_mem (c := '=') (by decide) hl.2.1]; dsimp only
    simp [hl_ne, isEmpty_append_false hr.1.1.1.1, stripSuffixStr_eq,
      String.isEmpty_eq_false_iff.mpr hr.1.1.1.1]
  | reg nm =>
    have hnsuf : stripSuffixStr "()" ("XED_REG_" ++ nm) = none :=
      stripSuffixStr_none_of_char_not_mem (c := ')') (by decide)
        (by simp [String.toList_append, hr.2.2.2])
    rw [show prettyOpLhs lhs (.reg nm) = lhs ++ "=" ++ ("XED_REG_" ++ nm) by
      unfold prettyOpLhs; dsimp only
      rw [show ("=XED_REG_" : String) = "=" ++ "XED_REG_" by decide]
      simp only [String.append_assoc]]
    unfold parseOpLhs
    rw [splitFirstStr_of_head_not_mem (c := '=') (by decide) hl.2.1]; dsimp only
    simp [hl_ne, isEmpty_append_false (a := "XED_REG_") (by decide), hnsuf, stripPrefixStr_eq,
      String.isEmpty_eq_false_iff.mpr hr.1.1.1.1]
  | imm n =>
    unfold prettyOpLhs parseOpLhs
    rw [splitFirstStr_of_head_not_mem (c := '=') (by decide) hl.2.1]; dsimp only
    rw [hl_ne, String.isEmpty_eq_false_iff.mpr (prettyNat_safe n).1.1.1]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      stripSuffixStr_none_of_char_not_mem (suf := "()") (c := ')') (by decide)
        (prettyNat_not_mem n ')'),
      stripPrefixStr_none_of_char_not_mem (pre := "XED_REG_") (c := 'X') (by decide)
        (prettyNat_not_mem n 'X'),
      parseNat_prettyNat]

private theorem prettyOpLhs_safePlain (lhs : String) (rhs : OpRhs)
    (hl : OpIdentWf lhs) (hr : OpRhsWf rhs) : SafePlainTok (prettyOpLhs lhs rhs) := by
  have mk := @Lex.safePlainTok_append
  cases rhs with
  | bare => exact hl.1
  | nt _ =>
    exact mk (mk (mk hl.1 (safePlainTok_of_isSafePlainTok (by decide))) hr.1)
      (safePlainTok_of_isSafePlainTok (by decide))
  | reg _ => exact mk (mk hl.1 (safePlainTok_of_isSafePlainTok (by decide))) hr.1
  | imm n => exact mk (mk hl.1 (safePlainTok_of_isSafePlainTok (by decide))) (prettyNat_safe n)

private theorem parseOpVis_none_of_mem_T {s : String} (h : 'T' ∈ s.toList) :
    parseOpVis? s = none := by
  have hne : ∀ k : String, 'T' ∉ k.toList → (s == k) = false :=
    fun k hk => beq_false_of_ne (fun e => hk (e ▸ h))
  unfold parseOpVis?
  dsimp only [List.lookup]
  rw [hne "EXPL" (by decide), hne "IMPL" (by decide),
    hne "SUPP" (by decide), hne "ECOND" (by decide)]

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
      have hnv : parseOpVis? (prettyMultiReg m) = none :=
        parseOpVis_none_of_mem_T (by
          cases m <;> (dsimp only [prettyMultiReg]; simp [String.toList_append]))
      have hntxt : stripPrefixStr "TXT=" (prettyMultiReg m) = none :=
        stripPrefixStr_none_of_char_not_mem (c := '=') (by decide) (by
          cases m <;> (dsimp only [prettyMultiReg]; simp [String.toList_append, prettyNat_not_mem]))
      dsimp only [optMrList, parseOpMods]
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hnv]; dsimp only; rw [hntxt]; dsimp only; rw [parseMultiReg_pretty]
  cases txtOpt with
  | none => exact doMr op
  | some t =>
    have ht := htxtOpt t rfl
    have hnv : parseOpVis? ("TXT=" ++ t) = none :=
      parseOpVis_none_of_mem_T (by simp [String.toList_append])
    dsimp only [optTxtList, List.singleton_append, parseOpMods]
    rw [isEmpty_append_false (a := "TXT=") (by decide)]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hnv]; dsimp only; rw [stripPrefixStr_eq]; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr ht.1.1.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact doMr { op with txtCvt := some t }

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
    · cases rwMode <;> exact safePlainTok_of_isSafePlainTok (by decide)
    · cases hv : op.vis with
      | default => rw [hv] at hvis; cases hvis
      | expl | impl | supp | econd =>
        rw [hv] at hvis; dsimp only [prettyOpVis?] at hvis
        simp only [List.mem_singleton] at hvis; subst hvis
        exact safePlainTok_of_isSafePlainTok (by decide)
    · cases ho : op.oc2 with
      | none => simp [ho] at hoc
      | some w => simp only [ho, List.mem_singleton] at hoc; rw [hoc]; exact (hoc2 w ho).1
    · cases hx : op.xtype with
      | none => simp [hx] at hxo
      | some x => simp only [hx, List.mem_singleton] at hxo; rw [hxo]; exact (hxt x hx).1
    · cases ht : op.txtCvt with
      | none => simp [ht] at htx
      | some t =>
        simp [ht] at htx; subst htx
        exact Lex.safePlainTok_append (safePlainTok_of_isSafePlainTok (by decide)) (htxt t ht)
    · cases hm : op.multiReg with
      | none => simp [hm] at hmr
      | some m =>
        simp [hm] at hmr; subst hmr
        cases m <;> exact Lex.safePlainTok_append
          (safePlainTok_of_isSafePlainTok (by decide)) (prettyNat_safe _)

public theorem prettyOpSpec_safeTok (op : OpSpec) (hop : OpSpecWf op) :
    SafeTok (prettyOpSpec op) := by
  have hparts := prettyOpParts_safePlain op hop
  have hne : prettyOpParts op ≠ [] := by unfold prettyOpParts; cases op.rw <;> simp
  unfold prettyOpSpec
  have hcol : SafeTok ":" := safeTok_of_isSafeTok (by decide)
  suffices ∀ ps : List String, ps ≠ [] → (∀ p ∈ ps, SafePlainTok p) → SafeTok (joinWith ":" ps) from
    this (prettyOpParts op) hne hparts
  intro ps; induction ps with
  | nil => intro h; exact False.elim (h rfl)
  | cons p rest ih =>
    intro _ hp
    cases rest with
    | nil => exact (hp p List.mem_cons_self).1
    | cons q qs =>
      exact Lex.safeTok_append (Lex.safeTok_append (hp p List.mem_cons_self).1 hcol)
        (ih (by simp) (fun x hx => hp x (List.mem_cons_of_mem p hx)))

/-- Lossless round-trip theorem for `OPERANDS:` tokens (`<= std3`). -/
public theorem parseOpSpec_pretty (op : OpSpec) (hop : OpSpecWf op) :
    parseOpSpec (prettyOpSpec op) = .ok op := by
  have htok_ne := String.isEmpty_eq_false_iff.mpr (prettyOpSpec_safeTok op hop).1.1
  have hparts := prettyOpParts_safePlain op hop
  have hne : prettyOpParts op ≠ [] := by unfold prettyOpParts; cases op.rw <;> simp
  have hsplit : splitOnChar ':' (joinWith ":" (prettyOpParts op)) = prettyOpParts op := by
    simpa [show String.ofList [':'] = ":" by decide] using
      splitOnChar_joinWith ':' (prettyOpParts op) hne (fun p hp => (hparts p hp).2.2)
  obtain ⟨hl, hr, hrwNone, hoc2None, hoc2, hxt, htxt⟩ := hop
  unfold parseOpSpec
  rw [htok_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold prettyOpSpec; rw [hsplit]
  cases hrw : op.rw with
  | none =>
    obtain ⟨hv, ho, hx, ht, hm⟩ := hrwNone hrw
    dsimp only [prettyOpParts]; rw [hrw]; dsimp only
    rw [parseOpLhs_pretty op.lhs op.rhs hl hr]; dsimp only [bind, Except.bind]
    cases op; dsimp only at hrw hv ho hx ht hm; subst hrw hv ho hx ht hm; rfl
  | some rwMode =>
    dsimp only [prettyOpParts]; rw [hrw]; dsimp only [List.cons_append, List.nil_append]
    rw [parseOpLhs_pretty op.lhs op.rhs hl hr]; simp only [bind, Except.bind]
    rw [parseOpRw_pretty]; dsimp only
    let base : OpSpec :=
      { lhs := op.lhs, rhs := op.rhs, rw := some rwMode, vis := .default,
        oc2 := none, xtype := none, txtCvt := none, multiReg := none }
    have stepVis : ∀ (rest : List String),
        parseOpMods base ((match prettyOpVis? op.vis with | some v => [v] | none => []) ++ rest) =
          parseOpMods { base with vis := op.vis } rest := by
      intro rest
      cases op.vis with
      | default => rfl
      | expl | impl | supp | econd => rfl
    have stepCode : ∀ (rest : List String),
        parseOpMods { base with vis := op.vis }
          ((match op.oc2 with | some w => [w] | none => []) ++
           ((match op.xtype with | some x => [x] | none => []) ++ rest)) =
          parseOpMods { base with vis := op.vis, oc2 := op.oc2, xtype := op.xtype } rest := by
      intro rest
      cases ho : op.oc2 with
      | none =>
        have hx0 := hoc2None ho; rw [hx0]; rfl
      | some w =>
        obtain ⟨hw_s, hw_nv, hw_nt, hw_nm⟩ := hoc2 w ho
        dsimp only [List.singleton_append, parseOpMods]
        rw [String.isEmpty_eq_false_iff.mpr hw_s.1.1.1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hw_nv]; dsimp only; rw [hw_nt]; dsimp only; rw [hw_nm]; dsimp only
        cases hx : op.xtype with
        | none => rfl
        | some x =>
          obtain ⟨hx_s, hx_nv, hx_nt, hx_nm⟩ := hxt x hx
          dsimp only [List.singleton_append, parseOpMods]
          rw [String.isEmpty_eq_false_iff.mpr hx_s.1.1.1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hx_nv]; dsimp only; rw [hx_nt]; dsimp only; rw [hx_nm]
    change parseOpMods base _ = _
    rw [List.append_assoc, List.append_assoc, List.append_assoc, stepVis, stepCode]
    change parseOpMods { base with vis := op.vis, oc2 := op.oc2, xtype := op.xtype }
      (optTxtList op.txtCvt ++ optMrList op.multiReg) = _
    rw [parseOpMods_txt_multi _ op.txtCvt op.multiReg htxt]
    cases op with | mk _ _ _ _ _ _ t m =>
      simp only [base] at hrw ⊢; subst hrw; cases t <;> cases m <;> rfl

-- ============================================================================
-- 4. `FLAGS:` Round-Trip Proofs (`<= std3`)
-- ============================================================================

private theorem parseFlagActionKind_pretty (a : FlagActionKind) :
    parseFlagActionKind? (prettyFlagActionKind a) = some a := by
  cases a <;> rfl

private theorem parseFlagPair_pretty (p : String × FlagActionKind) (hp : FlagTokenWf p.1) :
    parseFlagPair (prettyFlagPair p) = .ok p := by
  unfold prettyFlagPair parseFlagPair
  rw [splitFirstStr_of_head_not_mem (c := '-') (by decide) hp.2.2.2.2]
  simp [String.isEmpty_eq_false_iff.mpr hp.1.1.1.1, parseFlagActionKind_pretty]

private theorem prettyFlagPair_safeTok (p : String × FlagActionKind) (hp : FlagTokenWf p.1) :
    SafeTok (prettyFlagPair p) := by
  have hact : SafeTok (prettyFlagActionKind p.2) := by
    cases p.2 <;> exact safeTok_of_isSafeTok (by decide)
  exact Lex.safeTok_append (Lex.safeTok_append hp.1.1 (safeTok_of_isSafeTok (by decide))) hact

private theorem joinWith_sp_no_char (ch : Char) (hsp : ch ≠ ' ') :
    ∀ (xs : List String), (∀ x ∈ xs, ch ∉ x.toList) → ch ∉ (joinWith " " xs).toList
  | [], _ => by simp [joinWith]
  | [x], hx => hx x List.mem_cons_self
  | x :: y :: rest, hx => by
    change ch ∉ (x ++ " " ++ joinWith " " (y :: rest)).toList
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨hx x List.mem_cons_self, by intro h; simp at h; exact hsp h⟩,
      joinWith_sp_no_char ch hsp (y :: rest) (fun z hz => hx z (List.mem_cons_of_mem x hz))⟩

private theorem flagClauseBody_rb_canonical (fc : FlagClause)
    (hfls : ∀ p ∈ fc.flags, FlagTokenWf p.1) :
    CanonicalLine ((if fc.nothing then "nothing"
      else joinWith " " (fc.flags.map prettyFlagPair)) ++ "]") := by
  cases fc.nothing with
  | true => simp only [↓reduceIte]; exact CanonicalLine.of_decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hf : fc.flags with
    | nil => simp only [List.map_nil, joinWith, String.empty_append]; exact CanonicalLine.of_decide
    | cons p ps =>
      refine CanonicalLine.append (joinSpaces_canonicalLine (by simp) ?_) .of_decide
      intro s hs; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
      exact prettyFlagPair_safeTok q (hfls q (hf ▸ hq))

private theorem prettyFlagClause_canonicalLine (fc : FlagClause) (hfc : FlagClauseWf fc) :
    CanonicalLine (prettyFlagClause fc) := by
  obtain ⟨hmode, hcond, _, hfls⟩ := hfc
  have hhdr : CanonicalLine
      (match fc.cond with | none => fc.mode | some c => c ++ " " ++ fc.mode) := by
    cases hc : fc.cond with
    | none => exact CanonicalLine.of_safeTok hmode.1.1
    | some c =>
      exact CanonicalLine.append_mid (.of_safeTok (hcond c hc).1.1) (.of_safeTok hmode.1.1)
  unfold prettyFlagClause
  rw [String.append_assoc]
  exact CanonicalLine.append_mid hhdr (flagClauseBody_rb_canonical fc hfls)

public theorem prettyFlagClause_no_comma (fc : FlagClause) (hfc : FlagClauseWf fc) :
    ',' ∉ (prettyFlagClause fc).toList ∧ '#' ∉ (prettyFlagClause fc).toList ∧
    '\\' ∉ (prettyFlagClause fc).toList ∧ '\n' ∉ (prettyFlagClause fc).toList ∧
    '\r' ∉ (prettyFlagClause fc).toList := by
  have hcl := prettyFlagClause_canonicalLine fc hfc
  obtain ⟨hmode, hcond, _, hfls⟩ := hfc
  have noCh : ∀ ch, ch ≠ ' ' → ch ≠ '[' → ch ≠ ']' → ch ∉ ("nothing" : String).toList →
      ch ∉ fc.mode.toList → (∀ c, fc.cond = some c → ch ∉ c.toList) →
      (∀ p ∈ fc.flags, ch ∉ (prettyFlagPair p).toList) →
      ch ∉ (prettyFlagClause fc).toList := by
    intro ch hsp hlb hrb hn hm hc hps
    have hhdr : ch ∉
        (match fc.cond with | none => fc.mode | some c => c ++ " " ++ fc.mode).toList := by
      cases hco : fc.cond with
      | none => exact hm
      | some c =>
        simp only [String.toList_append, List.mem_append, not_or]
        exact ⟨⟨hc c hco, by intro h; simp at h; exact hsp h⟩, hm⟩
    have hbody : ch ∉ (if fc.nothing then "nothing"
        else joinWith " " (fc.flags.map prettyFlagPair)).toList := by
      cases fc.nothing with
      | true => exact hn
      | false =>
        exact joinWith_sp_no_char ch hsp _ (fun s hs => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hps p hp)
    unfold prettyFlagClause
    simp only [String.toList_append, List.mem_append, not_or]
    refine ⟨⟨⟨hhdr, ?_⟩, hbody⟩, by intro h; simp at h; exact hrb h⟩
    rw [show (" [" : String).toList = [' ', '['] by decide]; simp [hsp, hlb]
  have hcm : ',' ∉ (prettyFlagClause fc).toList :=
    noCh ',' (by decide) (by decide) (by decide) (by decide) hmode.2.2.2.1
      (fun c hc => (hcond c hc).2.2.2.1) (fun p hp => by
        have hfn := (hfls p hp).2.2.2.1
        have hfk : ',' ∉ (prettyFlagActionKind p.2).toList := by cases p.2 <;> decide
        simp [prettyFlagPair, String.toList_append, hfn, hfk])
  have hbs : '\\' ∉ (prettyFlagClause fc).toList :=
    noCh '\\' (by decide) (by decide) (by decide) (by decide) hmode.1.1.2.2
      (fun c hc => (hcond c hc).1.1.2.2)
      (fun p hp => (prettyFlagPair_safeTok p (hfls p hp)).2.2)
  exact ⟨hcm, hcl.2.1, hbs, hcl.2.2.1, hcl.2.2.2.1⟩

public theorem prettyFlagClause_trim (fc : FlagClause) (hfc : FlagClauseWf fc) :
    trimAscii (prettyFlagClause fc) = prettyFlagClause fc :=
  (prettyFlagClause_canonicalLine fc hfc).2.2.2.2.1

private theorem parseFlagClause_pretty (fc : FlagClause) (hfc : FlagClauseWf fc) :
    parseFlagClause (prettyFlagClause fc) = .ok fc := by
  unfold parseFlagClause; dsimp only
  rw [prettyFlagClause_trim fc hfc]
  obtain ⟨hmode, hcond, hnoth, hfls⟩ := hfc
  let hdr := match fc.cond with | none => fc.mode | some c => c ++ " " ++ fc.mode
  let body := if fc.nothing then "nothing" else joinWith " " (fc.flags.map prettyFlagPair)
  have hhdr_no_lb : '[' ∉ (hdr ++ " ").toList := by
    cases hc : fc.cond with
    | none => simp [hdr, hc, String.toList_append, hmode.2.1]
    | some c => simp [hdr, hc, String.toList_append, (hcond c hc).2.1, hmode.2.1]
  rw [show prettyFlagClause fc = (hdr ++ " ") ++ "[" ++ (body ++ "]") by
    unfold prettyFlagClause; rw [show (" [" : String) = " " ++ "[" from rfl]
    simp [hdr, body, String.append_assoc]]
  rw [splitFirstStr_of_head_not_mem (c := '[') (by decide) hhdr_no_lb]; dsimp only
  rw [(flagClauseBody_rb_canonical fc hfls).2.2.2.2.1, stripSuffixStr_eq body "]"]; dsimp only
  have hhdr_toks : tokSplit (hdr ++ " ") =
      match fc.cond with | none => [fc.mode] | some c => [c, fc.mode] := by
    cases hc : fc.cond with
    | none =>
      simpa [hdr, hc, tokSplit, tokSplitChars] using
        tokSplit_cons_space (rest := "") hmode.1.1.1
    | some c =>
      simp only [hdr, hc]
      rw [show (c ++ " " ++ fc.mode) ++ " " = c ++ " " ++ (fc.mode ++ " ") by
          simp [String.append_assoc],
        tokSplit_cons_space (hcond c hc).1.1.1]
      simpa [tokSplit, tokSplitChars] using tokSplit_cons_space (rest := "") hmode.1.1.1
  rw [hhdr_toks]
  have hstep : ∀ (cond : Option String), fc.cond = cond →
      (if (tokSplit body == ["nothing"]) = true then
        Except.ok { cond := cond, mode := fc.mode, flags := [], nothing := true }
      else do
        let pairs ← (tokSplit body).mapM parseFlagPair
        Except.ok { cond := cond, mode := fc.mode, flags := pairs, nothing := false }) =
      .ok fc := by
    intro cond hco
    cases hb : fc.nothing with
    | true =>
      have hf0 := hnoth hb
      have ht : tokSplit "nothing" = ["nothing"] := by decide
      simp only [body, hb, ↓reduceIte, ht, beq_self_eq_true]
      cases fc; dsimp only at hco hb hf0; subst hco hb hf0; rfl
    | false =>
      have htoks : tokSplit body = fc.flags.map prettyFlagPair := by
        simp only [body, hb, Bool.false_eq_true, ↓reduceIte]
        refine tokSplit_join_canonical _ fun t ht => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact (prettyFlagPair_safeTok p (hfls p hp)).1
      have hne_noth : (fc.flags.map prettyFlagPair == ["nothing"]) = false := by
        cases hf : fc.flags with
        | nil => decide
        | cons p ps =>
          cases ps with
          | nil =>
            have hmem : '-' ∈ (prettyFlagPair p).toList := by
              simp [prettyFlagPair, String.toList_append]
            have hne : prettyFlagPair p ≠ "nothing" := fun heq => by
              rw [heq] at hmem; exact absurd hmem (by decide)
            simp [beq_false_of_ne hne]
          | cons _ _ => simp
      rw [htoks, hne_noth]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [list_mapM_ok_id parseFlagPair prettyFlagPair fc.flags
        (fun p hp => parseFlagPair_pretty p (hfls p hp))]
      dsimp only [bind, Except.bind]
      cases fc; dsimp only at hco hb; subst hco hb; rfl
  cases hco : fc.cond with
  | none => exact hstep none hco
  | some c => exact hstep (some c) hco

public theorem prettyFlagsSpec_trim (cs : List FlagClause) (hcs : ∀ c ∈ cs, FlagClauseWf c) :
    trimAscii (prettyFlagsSpec cs) = prettyFlagsSpec cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    refine (joinWith_canonicalLine (sep := ", ") (by simp) ?_).2.2.2.2.1
    intro s hs; obtain ⟨fc, hfc, rfl⟩ := List.mem_map.mp hs
    exact prettyFlagClause_canonicalLine fc (hcs fc hfc)

private theorem joinWith_comma_space_tail :
    ∀ (y : String) (ys : List String),
      joinWith "," ((" " ++ y) :: ys.map (" " ++ ·)) = " " ++ joinWith ", " (y :: ys)
  | _, [] => rfl
  | y, z :: zs => by
    change (" " ++ y) ++ "," ++ joinWith "," ((" " ++ z) :: zs.map (" " ++ ·)) =
      " " ++ (y ++ ", " ++ joinWith ", " (z :: zs))
    rw [joinWith_comma_space_tail z zs]
    simp only [String.append_assoc]
    rw [← String.append_assoc (s₁ := ","), show ("," ++ " " : String) = ", " by decide]

private theorem joinWith_comma_space_eq (x : String) :
    ∀ (rest : List String),
      joinWith ", " (x :: rest) = joinWith "," (x :: rest.map (" " ++ ·))
  | [] => rfl
  | y :: ys => by
    change x ++ ", " ++ joinWith ", " (y :: ys) =
      x ++ "," ++ joinWith "," ((" " ++ y) :: ys.map (" " ++ ·))
    rw [joinWith_comma_space_tail y ys, show (", " : String) = "," ++ " " by decide]
    simp only [String.append_assoc]

/-- Lossless round-trip theorem for `FLAGS:` specs (`<= std3`). -/
public theorem parseFlagsSpec_pretty (cs : List FlagClause)
    (hcs : ∀ c ∈ cs, FlagClauseWf c) :
    parseFlagsSpec (prettyFlagsSpec cs) = .ok cs := by
  unfold parseFlagsSpec; dsimp only
  rw [prettyFlagsSpec_trim cs hcs]
  cases cs with
  | nil => rfl
  | cons c rest =>
    have hcl_all : CanonicalLine (prettyFlagsSpec (c :: rest)) := by
      refine joinWith_canonicalLine (sep := ", ") (by simp) fun s hs => ?_
      obtain ⟨fc, hfc, rfl⟩ := List.mem_map.mp hs
      exact prettyFlagClause_canonicalLine fc (hcs fc hfc)
    simp only [String.isEmpty_eq_false_iff.mpr hcl_all.1, Bool.false_eq_true, ↓reduceIte]
    unfold prettyFlagsSpec
    simp only [List.map_cons, joinWith_comma_space_eq, List.map_map]
    have hsplit := splitOnChar_joinWith ','
      (prettyFlagClause c :: rest.map ((" " ++ ·) ∘ prettyFlagClause)) (by simp) (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (prettyFlagClause_no_comma c (hcs c List.mem_cons_self)).1
        · obtain ⟨fc, hfc, rfl⟩ := List.mem_map.mp hp
          dsimp only [Function.comp]
          simp [String.toList_append,
            (prettyFlagClause_no_comma fc (hcs fc (List.mem_cons_of_mem c hfc))).1])
    rw [show String.ofList [','] = "," by decide] at hsplit
    rw [hsplit, List.mapM_cons, parseFlagClause_pretty c (hcs c List.mem_cons_self)]
    simp only [bind, Except.bind]
    rw [list_mapM_ok_id parseFlagClause ((" " ++ ·) ∘ prettyFlagClause) rest (fun fc hfc => by
      dsimp only [Function.comp]
      unfold parseFlagClause; dsimp only
      rw [trimAscii_space_prepend]
      exact parseFlagClause_pretty fc (hcs fc (List.mem_cons_of_mem c hfc)))]
    rfl

end LeanQbe.T.Examples.Xed.Spec.InstOpParser
