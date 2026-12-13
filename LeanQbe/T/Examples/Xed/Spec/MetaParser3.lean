/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex
public import LeanQbe.T.Examples.Xed.Spec.MetaParser1
public import LeanQbe.T.Examples.Xed.Spec.MetaParser2

/-!
# Intel XED Metadata Parsers (Part 3: `MetaParser3.lean`)

Total recursive-descent parsers, pretty-printers, and structural lossless
round-trip theorems (`parse (pretty ast) = .ok ast`, `<= std3`) for:
- `all-cpuid.txt` (`CpuidEntry`)
- `all-map-descriptions.txt` (`MapDesc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.MetaParser3

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaParser2

-- ============================================================================
-- 1. Small Local Helpers
-- ============================================================================

private theorem tokSplit_space_join (ts : List String) (hs : ∀ t ∈ ts, SafeTok t) :
    tokSplit (" " ++ joinWith " " ts) = ts := by
  have hws : (" " ++ joinWith " " ts).toList = ' ' :: (joinWith " " ts).toList := by
    rw [String.toList_append]; simp
  unfold tokSplit
  rw [hws]
  simp only [tokSplitChars, show isAsciiWs ' ' = true by decide, ↓reduceIte]
  exact tokSplit_join_canonical ts (fun t ht => (hs t ht).1)

-- ============================================================================
-- 2. CPUID Parser (`all-cpuid.txt`)
-- ============================================================================

/-- Parse a `feat.leaf.subleaf.reg(.bit | [bit] | [hi:lo]=val)` token. -/
private def parseCpuidRec (tok : String) : Except String CpuidRec := do
  match splitOnChar '.' tok with
  | [feat, leaf, subleaf, reg, bitStr] =>
    match parseNat? bitStr with
    | some b => .ok ⟨feat, leaf, subleaf, reg, .dotBit b⟩
    | none => .error s!"invalid cpuid bit index in {tok}"
  | [feat, leaf, subleaf, tail] =>
    match splitFirstStr "[" tail with
    | none => .error s!"missing '[' in cpuid record: {tok}"
    | some (reg, rest) =>
      match splitFirstStr "]=" rest with
      | some (rng, valStr) =>
        match splitFirstStr ":" rng with
        | some (hiStr, loStr) =>
          match parseNat? hiStr, parseNat? loStr, parseNat? valStr with
          | some hi, some lo, some v => .ok ⟨feat, leaf, subleaf, reg, .rangeEq hi lo v⟩
          | _, _, _ => .error s!"invalid cpuid range/value in {tok}"
        | none => .error s!"invalid cpuid range (missing ':'): {tok}"
      | none =>
        match stripSuffixStr "]" rest with
        | some bitStr =>
          match parseNat? bitStr with
          | some b => .ok ⟨feat, leaf, subleaf, reg, .bracketBit b⟩
          | none => .error s!"invalid cpuid bracket bit in {tok}"
        | none => .error s!"missing ']' in cpuid record: {tok}"
  | _ => .error s!"invalid cpuid record segment count: {tok}"

/-- Pretty-print a `CpuidRec`. -/
private def prettyCpuidRec (r : CpuidRec) : String :=
  let base := r.feat ++ "." ++ r.leaf ++ "." ++ r.subleaf ++ "." ++ r.reg
  match r.bits with
  | .dotBit b => base ++ "." ++ prettyNat b
  | .bracketBit b => base ++ "[" ++ prettyNat b ++ "]"
  | .rangeEq hi lo v => base ++ "[" ++ prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v

/-- Parse optional `, AVX10` / `, FBIT` flag in `all-cpuid.txt` LHS. -/
private def parseCpuidFlag (s : String) : Except String CpuidFlag :=
  match s with
  | "FBIT" => .ok .fbit
  | "AVX10" => .ok .avx10
  | _ => .error s!"invalid cpuid flag '{s}'"

/-- Parse one preprocessed line from `all-cpuid.txt`. -/
private def parseCpuidLine (line : String) : Except String CpuidEntry := do
  match splitFirstStr ":" line with
  | none => .error s!"missing ':' in cpuid line: {line}"
  | some (lhsRaw, rhsRaw) =>
    let lhs := trimAscii lhsRaw
    let (isaSet, flag) ←
      match splitFirstStr "," lhs with
      | none => .ok (lhs, none)
      | some (a, b) => do
        let fl ← parseCpuidFlag (trimAscii b)
        .ok (trimAscii a, some fl)
    if isaSet.isEmpty then .error s!"empty isaSet in cpuid line: {line}"
    else
      let toks := tokSplit rhsRaw
      if toks == ["n/a"] then .ok ⟨isaSet, flag, []⟩
      else if toks.isEmpty then .error s!"empty rhs in cpuid line: {line}"
      else
        let recs ← toks.mapM parseCpuidRec
        .ok ⟨isaSet, flag, recs⟩

/-- Pretty-print LHS of a `CpuidEntry`. -/
private def prettyCpuidLhs (isaSet : String) : Option CpuidFlag → String
  | none => isaSet
  | some .fbit => isaSet ++ ", FBIT"
  | some .avx10 => isaSet ++ ", AVX10"

/-- Pretty-print one `CpuidEntry`. -/
private def prettyCpuidEntry (e : CpuidEntry) : String :=
  let lhs := prettyCpuidLhs e.isaSet e.flag
  if e.recs.isEmpty then lhs ++ ": n/a"
  else lhs ++ ": " ++ joinWith " " (e.recs.map prettyCpuidRec)

/-- Parse `all-cpuid.txt` text. -/
public def parseCpuidEntries (s : String) : Except String (List CpuidEntry) :=
  parseLineList parseCpuidLine (preprocessString false s)

/-- Parse `all-cpuid.txt` raw bytes. -/
public def parseCpuidEntriesBytes (raw : ByteArray) :
    Except String (List CpuidEntry) := do
  parseLineList parseCpuidLine (← preprocessBytes false raw)

/-- Pretty-print a list of `CpuidEntry` items. -/
public def prettyCpuidEntries (es : List CpuidEntry) : String :=
  joinWith "\n" (es.map prettyCpuidEntry)

@[expose] public def CpuidPartWf (s : String) : Prop :=
  SafePlainTok s ∧ '.' ∉ s.toList ∧ '[' ∉ s.toList ∧ ']' ∉ s.toList ∧ '=' ∉ s.toList

@[expose] public def CpuidRecWf (r : CpuidRec) : Prop :=
  CpuidPartWf r.feat ∧ CpuidPartWf r.leaf ∧ CpuidPartWf r.subleaf ∧ CpuidPartWf r.reg

@[expose] public def CpuidEntryWf (e : CpuidEntry) : Prop :=
  SafePlainTok e.isaSet ∧ ',' ∉ e.isaSet.toList ∧ ∀ r ∈ e.recs, CpuidRecWf r

private theorem parseCpuidRec_pretty (r : CpuidRec) (hr : CpuidRecWf r) :
    parseCpuidRec (prettyCpuidRec r) = .ok r ∧ SafeTok (prettyCpuidRec r) ∧
      prettyCpuidRec r ≠ "n/a" := by
  have hne_na : prettyCpuidRec r ≠ "n/a" := fun heq => by
    have hmem : '.' ∈ (prettyCpuidRec r).toList := by
      unfold prettyCpuidRec
      cases r.bits <;> simp [String.toList_append]
    rw [heq] at hmem; revert hmem; decide
  rcases r with ⟨feat, leaf, subleaf, reg, bits⟩
  obtain ⟨hf, hl, hs, hrg⟩ := hr
  dsimp only at hf hl hs hrg
  have hdotS : SafeTok "." := safeTok_of_isSafeTok (by decide)
  have hbase_safe : SafeTok (feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg) :=
    Lex.safeTok_append (Lex.safeTok_append (Lex.safeTok_append (Lex.safeTok_append
      (Lex.safeTok_append (Lex.safeTok_append hf.1.1 hdotS) hl.1.1) hdotS) hs.1.1) hdotS) hrg.1.1
  cases bits with
  | dotBit b =>
    refine ⟨?_, Lex.safeTok_append (Lex.safeTok_append hbase_safe hdotS)
      (prettyNat_safe b).1, hne_na⟩
    have hsp := splitOnChar_joinWith '.' [feat, leaf, subleaf, reg, prettyNat b] (by simp)
      (by simp [hf.2.1, hl.2.1, hs.2.1, hrg.2.1, prettyNat_not_mem b '.'])
    have hjw : joinWith (String.ofList ['.']) [feat, leaf, subleaf, reg, prettyNat b] =
        feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg ++ "." ++ prettyNat b := by
      simp [joinWith, show String.ofList ['.'] = "." by decide, String.append_assoc]
    rw [hjw] at hsp
    unfold prettyCpuidRec parseCpuidRec; dsimp only
    rw [hsp]; dsimp only
    rw [parseNat_prettyNat]
  | bracketBit b =>
    refine ⟨?_, Lex.safeTok_append (Lex.safeTok_append (Lex.safeTok_append hbase_safe
      (safeTok_of_isSafeTok (by decide))) (prettyNat_safe b).1)
      (safeTok_of_isSafeTok (by decide)), hne_na⟩
    let tail := reg ++ "[" ++ prettyNat b ++ "]"
    have hndot : '.' ∉ tail.toList := by
      simp [tail, String.toList_append, hrg.2.1, prettyNat_not_mem b '.']
    have hsp0 := splitOnChar_joinWith '.' [feat, leaf, subleaf, tail] (by simp)
      (by simp [hf.2.1, hl.2.1, hs.2.1, hndot])
    have hjw : joinWith (String.ofList ['.']) [feat, leaf, subleaf, tail] =
        feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg ++ "[" ++ prettyNat b ++ "]" := by
      simp [tail, joinWith, show String.ofList ['.'] = "." by decide, String.append_assoc]
    rw [hjw] at hsp0
    have hsp1 : splitFirstStr "[" tail = some (reg, prettyNat b ++ "]") := by
      simpa [tail, String.append_assoc] using
        splitFirstStr_of_head_not_mem (sep := "[") (b := prettyNat b ++ "]")
          (c := '[') (by decide) hrg.2.2.1
    have hno_eq : splitFirstStr "]=" (prettyNat b ++ "]") = none :=
      splitFirstStr_none_of_char_not_mem (c := '=') (by decide)
        (by simp [String.toList_append, prettyNat_not_mem b '='])
    unfold prettyCpuidRec parseCpuidRec; dsimp only
    rw [hsp0]; dsimp only
    rw [hsp1]; dsimp only
    rw [hno_eq]; dsimp only
    rw [stripSuffixStr_eq]; dsimp only
    rw [parseNat_prettyNat]
  | rangeEq hi lo v =>
    refine ⟨?_, Lex.safeTok_append (Lex.safeTok_append (Lex.safeTok_append (Lex.safeTok_append
      (Lex.safeTok_append (Lex.safeTok_append hbase_safe (safeTok_of_isSafeTok (by decide)))
        (prettyNat_safe hi).1) (safeTok_of_isSafeTok (by decide))) (prettyNat_safe lo).1)
      (safeTok_of_isSafeTok (by decide))) (prettyNat_safe v).1, hne_na⟩
    let rest := prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v
    let tail := reg ++ "[" ++ rest
    have hndot : '.' ∉ tail.toList := by
      simp [tail, rest, String.toList_append, hrg.2.1, prettyNat_not_mem hi '.',
        prettyNat_not_mem lo '.', prettyNat_not_mem v '.']
    have hsp0 := splitOnChar_joinWith '.' [feat, leaf, subleaf, tail] (by simp)
      (by simp [hf.2.1, hl.2.1, hs.2.1, hndot])
    have hjw : joinWith (String.ofList ['.']) [feat, leaf, subleaf, tail] =
        feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg ++ "[" ++ prettyNat hi ++ ":" ++
          prettyNat lo ++ "]=" ++ prettyNat v := by
      simp [tail, rest, joinWith, show String.ofList ['.'] = "." by decide, String.append_assoc]
    rw [hjw] at hsp0
    have hsp1 : splitFirstStr "[" tail = some (reg, rest) :=
      splitFirstStr_of_head_not_mem (c := '[') (by decide) hrg.2.2.1
    have hsp2 : splitFirstStr "]=" rest = some (prettyNat hi ++ ":" ++ prettyNat lo, prettyNat v) :=
      splitFirstStr_of_head_not_mem (c := ']') (by decide)
        (by simp [String.toList_append, prettyNat_not_mem hi ']', prettyNat_not_mem lo ']'])
    have hsp3 : splitFirstStr ":" (prettyNat hi ++ ":" ++ prettyNat lo) =
        some (prettyNat hi, prettyNat lo) :=
      splitFirstStr_of_head_not_mem (c := ':') (by decide) (prettyNat_not_mem hi ':')
    unfold prettyCpuidRec parseCpuidRec; dsimp only
    rw [show feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg ++ "[" ++ prettyNat hi ++ ":" ++
        prettyNat lo ++ "]=" ++ prettyNat v =
      joinWith (String.ofList ['.']) [feat, leaf, subleaf, tail] from hjw.symm]
    rw [hjw, hsp0]; dsimp only
    rw [hsp1]; dsimp only
    rw [hsp2]; dsimp only
    rw [hsp3]; dsimp only
    simp [parseNat_prettyNat]

private theorem parseCpuidLine_pretty (e : CpuidEntry) (he : CpuidEntryWf e) :
    parseCpuidLine (prettyCpuidEntry e) = .ok e ∧ CanonicalLine (prettyCpuidEntry e) := by
  rcases e with ⟨isa, flag, recs⟩
  obtain ⟨hisa, hcomma, hrecs⟩ := he
  dsimp only at hisa hcomma hrecs
  have hcanIsa : CanonicalLine isa := CanonicalLine.of_safeTok hisa.1
  have hneIsa : isa.isEmpty = false := String.isEmpty_eq_false_iff.mpr hisa.1.1.1
  let lhs := prettyCpuidLhs isa flag
  have hcanL : CanonicalLine lhs := by
    cases flag with
    | none => exact hcanIsa
    | some fl =>
      cases fl
      · dsimp only [lhs, prettyCpuidLhs]
        rw [show (", FBIT" : String) = ", " ++ "FBIT" from rfl, ← String.append_assoc]
        exact hcanIsa.append_mid CanonicalLine.of_decide
      · dsimp only [lhs, prettyCpuidLhs]
        rw [show (", AVX10" : String) = ", " ++ "AVX10" from rfl, ← String.append_assoc]
        exact hcanIsa.append_mid CanonicalLine.of_decide
  have hcolL : ':' ∉ lhs.toList := by
    cases flag with
    | none => exact hisa.2.2
    | some fl =>
      cases fl <;> dsimp only [lhs, prettyCpuidLhs] <;> simp [String.toList_append, hisa.2.2]
  have hlhs_sp : match flag with
      | none => splitFirstStr "," lhs = none
      | some .fbit => splitFirstStr "," lhs = some (isa, " FBIT")
      | some .avx10 => splitFirstStr "," lhs = some (isa, " AVX10") := by
    cases flag with
    | none =>
      exact splitFirstStr_none_of_char_not_mem (sep := ",") (c := ',') (by decide) hcomma
    | some fl =>
      cases fl
      · dsimp only [lhs, prettyCpuidLhs]
        rw [show (", FBIT" : String) = "," ++ " FBIT" from rfl, ← String.append_assoc]
        exact splitFirstStr_of_head_not_mem (c := ',') (by decide) hcomma
      · dsimp only [lhs, prettyCpuidLhs]
        rw [show (", AVX10" : String) = "," ++ " AVX10" from rfl, ← String.append_assoc]
        exact splitFirstStr_of_head_not_mem (c := ',') (by decide) hcomma
  have htr1 : trimAscii " FBIT" = "FBIT" := by decide
  have htr2 : trimAscii " AVX10" = "AVX10" := by decide
  have hpf1 : parseCpuidFlag "FBIT" = .ok .fbit := rfl
  have hpf2 : parseCpuidFlag "AVX10" = .ok .avx10 := rfl
  cases recs with
  | nil =>
    unfold prettyCpuidEntry
    simp only [List.isEmpty_nil, ↓reduceIte]
    change parseCpuidLine (lhs ++ ": n/a") = .ok ⟨isa, flag, []⟩ ∧ CanonicalLine (lhs ++ ": n/a")
    refine ⟨?_, ?_⟩
    · have hsp : splitFirstStr ":" (lhs ++ ": n/a") = some (lhs, " n/a") := by
        rw [show (": n/a" : String) = ":" ++ " n/a" from rfl, ← String.append_assoc]
        exact splitFirstStr_of_head_not_mem (c := ':') (by decide) hcolL
      have hts : tokSplit " n/a" = ["n/a"] := by decide
      unfold parseCpuidLine
      rw [hsp]; dsimp only
      rw [hcanL.2.2.2.2.1, hts]
      rcases flag with _ | (_ | _) <;>
        (dsimp only [lhs, prettyCpuidLhs] at hlhs_sp ⊢
         rw [hlhs_sp]; dsimp only
         simp only [hcanIsa.2.2.2.2.1, htr1, htr2, hpf1, hpf2, bind, Except.bind, hneIsa,
           Bool.false_eq_true, ↓reduceIte, beq_self_eq_true])
    · rw [show (": n/a" : String) = ": " ++ "n/a" from rfl, ← String.append_assoc]
      exact hcanL.append_mid CanonicalLine.of_decide
  | cons r rs =>
    let toks := (r :: rs).map prettyCpuidRec
    have htoks_safe : ∀ t ∈ toks, SafeTok t := by
      intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact (parseCpuidRec_pretty x (hrecs x hx)).2.1
    unfold prettyCpuidEntry
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    change parseCpuidLine (lhs ++ ": " ++ joinWith " " toks) = .ok ⟨isa, flag, r :: rs⟩ ∧
      CanonicalLine (lhs ++ ": " ++ joinWith " " toks)
    refine ⟨?_, hcanL.append_mid (joinSpaces_canonicalLine (List.cons_ne_nil _ _) htoks_safe)⟩
    have hsp : splitFirstStr ":" (lhs ++ ": " ++ joinWith " " toks) =
        some (lhs, " " ++ joinWith " " toks) := by
      rw [show (": " : String) = ":" ++ " " from rfl, ← String.append_assoc, String.append_assoc]
      exact splitFirstStr_of_head_not_mem (c := ':') (by decide) hcolL
    have hnot_na : (toks == ["n/a"]) = false :=
      beq_false_of_ne fun heq =>
        (parseCpuidRec_pretty r (hrecs r List.mem_cons_self)).2.2
          (by have := congrArg List.head? heq; simpa [toks] using this)
    have hmap : toks.mapM parseCpuidRec = .ok (r :: rs) :=
      list_mapM_ok_id parseCpuidRec prettyCpuidRec (r :: rs)
        (fun x hx => (parseCpuidRec_pretty x (hrecs x hx)).1)
    unfold parseCpuidLine
    rw [hsp]; dsimp only
    rw [hcanL.2.2.2.2.1, tokSplit_space_join toks htoks_safe]
    have htoks_ne : toks.isEmpty = false := by simp [toks]
    rcases flag with _ | (_ | _) <;>
      (dsimp only [lhs, prettyCpuidLhs] at hlhs_sp ⊢
       rw [hlhs_sp]; dsimp only
       simp only [hcanIsa.2.2.2.2.1, htr1, htr2, hpf1, hpf2, bind, Except.bind,
         hneIsa, hnot_na, htoks_ne, hmap, Bool.false_eq_true, ↓reduceIte])

public theorem parseCpuidEntries_pretty (es : List CpuidEntry)
    (hes : ∀ e ∈ es, CpuidEntryWf e) :
    parseCpuidEntries (prettyCpuidEntries es) = .ok es := by
  apply parseLineList_pretty CpuidEntryWf parseCpuidLine prettyCpuidEntry
  · intro e he; exact (parseCpuidLine_pretty e he).1
  · intro e he; exact (parseCpuidLine_pretty e he).2
  · exact hes

-- ============================================================================
-- 3. Opcode Map Description Parser (`all-map-descriptions.txt`)
-- ============================================================================

private def parseMapSpace : String → Except String MapSpace
  | "legacy" => .ok .legacy
  | "vex" => .ok .vex
  | "evex" => .ok .evex
  | "xop" => .ok .xop
  | s => .error s!"invalid map space: {s}"

private def prettyMapSpace : MapSpace → String
  | .legacy => "legacy"
  | .vex => "vex"
  | .evex => "evex"
  | .xop => "xop"

private def parseMapNo (s : String) : Except String MapNo :=
  if s == "AMD3DNOW" then .ok .amd3dnow
  else if startsWithStr s "0x" || startsWithStr s "0X" then
    match parseHexNat? s with
    | some n => .ok (.num n true)
    | none => .error s!"invalid hex mapNo: {s}"
  else
    match parseNat? s with
    | some n => .ok (.num n false)
    | none => .error s!"invalid mapNo: {s}"

private def prettyMapNo : MapNo → String
  | .amd3dnow => "AMD3DNOW"
  | .num n true => prettyHexNat n
  | .num n false => prettyNat n

private def parseMapModrmHint : String → Except String MapModrmHint
  | "var" => .ok .var
  | "yes" => .ok .yes
  | "no" => .ok .no
  | s => .error s!"invalid modrm hint: {s}"

private def prettyMapModrmHint : MapModrmHint → String
  | .var => "var"
  | .yes => "yes"
  | .no => "no"

private def parseMapDispHint : String → Except String MapDispHint
  | "var" => .ok .var
  | "no" => .ok .no
  | s => .error s!"invalid disp hint: {s}"

private def prettyMapDispHint : MapDispHint → String
  | .var => "var"
  | .no => "no"

private def parseMapImmHint (s : String) : Except String MapImmHint :=
  if s == "var" then .ok .var
  else
    match parseNat? s with
    | some n => .ok (.const n)
    | none => .error s!"invalid imm hint: {s}"

private def prettyMapImmHint : MapImmHint → String
  | .var => "var"
  | .const n => prettyNat n

/-- Parse one preprocessed line from `all-map-descriptions.txt`. -/
private def parseMapDescLine (line : String) : Except String MapDesc := do
  match ← shlexSplit line with
  | [nm, spS, escS, moS, mnS, mdS, dpS, imS, posS, pat] => do
    let sp ← parseMapSpace spS
    let esc := if escS == "N/A" then none else some escS
    let mo := if moS == "N/A" then none else some moS
    let mn ← parseMapNo mnS
    let md ← parseMapModrmHint mdS
    let dp ← parseMapDispHint dpS
    let im ← parseMapImmHint imS
    let pos ←
      match parseInt? posS with
      | some i => .ok i
      | none => .error s!"invalid opc_pos: {posS}"
    .ok ⟨nm, sp, esc, mo, mn, md, dp, im, pos, pat⟩
  | toks => .error s!"expected 10 fields in map description, got {toks.length}: {line}"

/-- Pretty-print one `MapDesc`. -/
private def prettyMapDesc (m : MapDesc) : String :=
  joinWith " "
    [ m.name
    , prettyMapSpace m.space
    , m.esc.getD "N/A"
    , m.mapOpc.getD "N/A"
    , prettyMapNo m.mapNo
    , prettyMapModrmHint m.modrm
    , prettyMapDispHint m.disp
    , prettyMapImmHint m.imm
    , prettyInt m.opcPos
    , "'" ++ m.pattern ++ "'" ]

/-- Parse `all-map-descriptions.txt` text. -/
public def parseMapDescs (s : String) : Except String (List MapDesc) :=
  parseLineList parseMapDescLine (preprocessString false s)

/-- Parse `all-map-descriptions.txt` raw bytes. -/
public def parseMapDescsBytes (raw : ByteArray) : Except String (List MapDesc) := do
  parseLineList parseMapDescLine (← preprocessBytes false raw)

/-- Pretty-print a list of `MapDesc`s. -/
public def prettyMapDescs (ms : List MapDesc) : String :=
  joinWith "\n" (ms.map prettyMapDesc)

@[expose] public def ShlexPlainTok (s : String) : Prop :=
  SafeTok s ∧ '\'' ∉ s.toList ∧ '"' ∉ s.toList

@[expose] public def MapDescWf (m : MapDesc) : Prop :=
  ShlexPlainTok m.name ∧
  (∀ e, m.esc = some e → ShlexPlainTok e ∧ e ≠ "N/A") ∧
  (∀ o, m.mapOpc = some o → ShlexPlainTok o ∧ o ≠ "N/A") ∧
  '\'' ∉ m.pattern.toList ∧ '#' ∉ m.pattern.toList ∧
  '\n' ∉ m.pattern.toList ∧ '\r' ∉ m.pattern.toList

private theorem shlexChars_plain_acc (cs rest cur : List Char) (acc : List String)
    (hcs : ∀ c ∈ cs, isAsciiWs c = false ∧ c ≠ '\'' ∧ c ≠ '"') :
    shlexChars .normal true cur acc (cs ++ ' ' :: rest) =
      shlexChars .normal false []
        (String.ofList (cs.reverse ++ cur).reverse :: acc) rest := by
  induction cs generalizing cur with
  | nil =>
    dsimp only [List.nil_append, shlexChars]
    rw [show isAsciiWs ' ' = true by decide]
    simp only [↓reduceIte, List.reverse_nil, List.nil_append]
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    rw [List.cons_append]
    dsimp only [shlexChars]
    simp only [hc.1, Bool.false_eq_true, ↓reduceIte,
      beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2]
    rw [ih (c :: cur) (fun x hx => hcs x (List.mem_cons_of_mem c hx))]
    simp [List.append_assoc]

private theorem shlexChars_plain_tok (tok : String) (rest : List Char)
    (acc : List String) (ht : ShlexPlainTok tok) :
    shlexChars .normal false [] acc (tok.toList ++ ' ' :: rest) =
      shlexChars .normal false [] (tok :: acc) rest := by
  cases htl : tok.toList with
  | nil => exact False.elim (ht.1.1.1 (by rw [← String.ofList_toList (s := tok), htl]))
  | cons c cs =>
    have hc_mem : c ∈ tok.toList := by rw [htl]; exact List.mem_cons_self
    have hc_ws : isAsciiWs c = false := ht.1.1.2 c hc_mem
    have hc_q1 : c ≠ '\'' := fun eq => ht.2.1 (eq ▸ hc_mem)
    have hc_q2 : c ≠ '"' := fun eq => ht.2.2 (eq ▸ hc_mem)
    rw [List.cons_append]
    dsimp only [shlexChars]
    simp only [hc_ws, Bool.false_eq_true, ↓reduceIte,
      beq_false_of_ne hc_q1, beq_false_of_ne hc_q2]
    rw [shlexChars_plain_acc cs rest [c] acc (fun x hx => by
      have hm : x ∈ tok.toList := by rw [htl]; exact List.mem_cons_of_mem c hx
      exact ⟨ht.1.1.2 x hm, fun eq => ht.2.1 (eq ▸ hm), fun eq => ht.2.2 (eq ▸ hm)⟩)]
    have hrev : String.ofList (cs.reverse ++ [c]).reverse = tok := by
      rw [List.reverse_append, List.reverse_reverse, List.reverse_singleton,
        List.singleton_append, ← htl, String.ofList_toList]
    rw [hrev]

private theorem shlexChars_inSingle_end (cs cur : List Char) (acc : List String)
    (hcs : '\'' ∉ cs) :
    shlexChars .inSingle true cur acc (cs ++ ['\'']) =
      .ok (String.ofList (cs.reverse ++ cur).reverse :: acc).reverse := by
  induction cs generalizing cur with
  | nil =>
    dsimp only [List.nil_append, shlexChars]
    simp only [beq_self_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append]
  | cons c cs ih =>
    have hc : c ≠ '\'' := fun eq => hcs (eq ▸ List.mem_cons_self)
    rw [List.cons_append]
    dsimp only [shlexChars]
    simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    rw [ih (c :: cur) (fun hm => hcs (List.mem_cons_of_mem c hm))]
    simp [List.append_assoc]

private theorem shlexChars_single_end (p : String) (acc : List String) (hp : '\'' ∉ p.toList) :
    shlexChars .normal false [] acc ('\'' :: p.toList ++ ['\'']) =
      .ok (p :: acc).reverse := by
  have hws : isAsciiWs '\'' = false := by decide
  rw [List.cons_append]
  dsimp only [shlexChars]
  simp only [hws, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  rw [shlexChars_inSingle_end p.toList [] acc hp]
  simp

private theorem shlexChars_space_list (toks : List String) (lastP : String)
    (htoks : ∀ t ∈ toks, ShlexPlainTok t) (hlast : '\'' ∉ lastP.toList) :
    shlexSplit (joinWith " " (toks ++ ["'" ++ lastP ++ "'"])) = .ok (toks ++ [lastP]) := by
  unfold shlexSplit
  have hgo : ∀ (ts : List String) (acc : List String),
      (∀ t ∈ ts, ShlexPlainTok t) →
      shlexChars .normal false [] acc (joinWith " " (ts ++ ["'" ++ lastP ++ "'"])).toList =
        .ok (acc.reverse ++ ts ++ [lastP]) := by
    intro ts acc hts
    induction ts generalizing acc with
    | nil =>
      simp only [List.nil_append, joinWith, String.toList_append]
      have hl : ("'".toList ++ lastP.toList ++ "'".toList) = '\'' :: lastP.toList ++ ['\''] := by
        simp
      rw [hl, shlexChars_single_end lastP acc hlast]
      simp
    | cons t ts ih =>
      have hjw : joinWith " " ((t :: ts) ++ ["'" ++ lastP ++ "'"]) =
          t ++ " " ++ joinWith " " (ts ++ ["'" ++ lastP ++ "'"]) := by
        cases ts with
        | nil => rfl
        | cons _ _ => rfl
      rw [hjw, String.toList_append, String.toList_append]
      have hws : (" ".toList ++ (joinWith " " (ts ++ ["'" ++ lastP ++ "'"])).toList) =
          ' ' :: (joinWith " " (ts ++ ["'" ++ lastP ++ "'"])).toList := by simp
      rw [List.append_assoc, hws]
      rw [shlexChars_plain_tok t _ acc (hts t List.mem_cons_self)]
      rw [ih (t :: acc) (fun x hx => hts x (List.mem_cons_of_mem t hx))]
      simp
  simpa using hgo toks [] htoks

private theorem shlexPlain_of_decide {s : String}
    (h1 : isSafeTok s = true := by decide) (h2 : '\'' ∉ s.toList := by decide)
    (h3 : '"' ∉ s.toList := by decide) : ShlexPlainTok s :=
  ⟨safeTok_of_isSafeTok h1, h2, h3⟩

private theorem shlexPlain_nat (n : Nat) : ShlexPlainTok (prettyNat n) :=
  ⟨(prettyNat_safe n).1, prettyNat_not_mem n '\'', prettyNat_not_mem n '"'⟩

private theorem shlexPlain_int (i : Int) : ShlexPlainTok (prettyInt i) := by
  refine ⟨(prettyInt_safe i).1, ?_, ?_⟩ <;>
  · unfold prettyInt; split
    · simp [String.toList_append, (shlexPlain_nat i.natAbs).2.1, (shlexPlain_nat i.natAbs).2.2]
    · first | exact (shlexPlain_nat i.toNat).2.1 | exact (shlexPlain_nat i.toNat).2.2

private theorem parseMapNo_pretty (mn : MapNo) :
    parseMapNo (prettyMapNo mn) = .ok mn ∧ ShlexPlainTok (prettyMapNo mn) := by
  cases mn with
  | amd3dnow => exact ⟨rfl, shlexPlain_of_decide⟩
  | num n isHex =>
    cases isHex with
    | true =>
      have hs := prettyHexNat_safe n
      refine ⟨?_, ⟨hs.1.1, hs.2.1, hs.2.2⟩⟩
      unfold prettyMapNo parseMapNo; dsimp only
      have hne_amd : (prettyHexNat n == "AMD3DNOW") = false :=
        beq_false_of_ne fun h => by
          have hhd := congrArg (·.toList.head?) h; simp [prettyHexNat] at hhd
      have hpre : startsWithStr (prettyHexNat n) "0x" = true := by
        unfold prettyHexNat startsWithStr; simp
      simp [hne_amd, hpre, parseHexNat_prettyHexNat n]
    | false =>
      refine ⟨?_, shlexPlain_nat n⟩
      unfold prettyMapNo parseMapNo; dsimp only
      have hnot_amd : (prettyNat n == "AMD3DNOW") = false :=
        beq_false_of_ne fun h => (prettyNat_not_mem n 'A') (by rw [h]; decide)
      rw [hnot_amd,
        startsWithStr_false_of_char_not_mem (c := 'x') (by decide) (prettyNat_not_mem n 'x'),
        startsWithStr_false_of_char_not_mem (c := 'X') (by decide) (prettyNat_not_mem n 'X')]
      simp [parseNat_prettyNat n]

private theorem parseMapDescLine_pretty (m : MapDesc) (hm : MapDescWf m) :
    parseMapDescLine (prettyMapDesc m) = .ok m ∧ CanonicalLine (prettyMapDesc m) := by
  rcases m with ⟨nm, sp, esc, mo, mn, md, dp, im, pos, pat⟩
  obtain ⟨hnm, hesc, hmo, hpq, hph, hpn, hpr⟩ := hm
  dsimp only at hnm hesc hmo hpq hph hpn hpr
  let toks := [nm, prettyMapSpace sp, esc.getD "N/A", mo.getD "N/A", prettyMapNo mn,
    prettyMapModrmHint md, prettyMapDispHint dp, prettyMapImmHint im, prettyInt pos]
  have htoks_shlex : ∀ t ∈ toks, ShlexPlainTok t := by
    simp only [toks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hnm, ?_, ?_, ?_, (parseMapNo_pretty mn).2, ?_, ?_, ?_, shlexPlain_int pos⟩
    · cases sp <;> exact shlexPlain_of_decide
    · cases esc with | none => exact shlexPlain_of_decide | some e => exact (hesc e rfl).1
    · cases mo with | none => exact shlexPlain_of_decide | some o => exact (hmo o rfl).1
    · cases md <;> exact shlexPlain_of_decide
    · cases dp <;> exact shlexPlain_of_decide
    · cases im with | var => exact shlexPlain_of_decide | const n => exact shlexPlain_nat n
  have hpretty_eq : prettyMapDesc ⟨nm, sp, esc, mo, mn, md, dp, im, pos, pat⟩ =
      joinWith " " (toks ++ ["'" ++ pat ++ "'"]) := rfl
  rw [hpretty_eq]
  refine ⟨?_, ?_⟩
  · unfold parseMapDescLine
    rw [shlexChars_space_list toks pat htoks_shlex hpq]
    simp only [toks, List.cons_append, List.nil_append, bind, Except.bind,
      (parseMapNo_pretty mn).1, parseInt_prettyInt pos]
    have hsp' : parseMapSpace (prettyMapSpace sp) = .ok sp := by cases sp <;> rfl
    have hesc' : (if esc.getD "N/A" == "N/A" then none else some (esc.getD "N/A")) = esc := by
      cases esc with
      | none => rfl
      | some e => simp [beq_false_of_ne (hesc e rfl).2]
    have hmo' : (if mo.getD "N/A" == "N/A" then none else some (mo.getD "N/A")) = mo := by
      cases mo with
      | none => rfl
      | some o => simp [beq_false_of_ne (hmo o rfl).2]
    have hmd' : parseMapModrmHint (prettyMapModrmHint md) = .ok md := by cases md <;> rfl
    have hdp' : parseMapDispHint (prettyMapDispHint dp) = .ok dp := by cases dp <;> rfl
    have him' : parseMapImmHint (prettyMapImmHint im) = .ok im := by
      cases im with
      | var => rfl
      | const n =>
        have hne : (prettyNat n == "var") = false :=
          beq_false_of_ne fun h => (prettyNat_not_mem n 'v') (by rw [h]; decide)
        dsimp only [prettyMapImmHint, parseMapImmHint]
        simp [hne, parseNat_prettyNat n]
    simp only [hsp', hesc', hmo', hmd', hdp', him']
  · have hpat_all : pat.toList.all (fun c => c != '#' && c != '\n' && c != '\r') = true := by
      rw [List.all_eq_true]
      intro c hc
      have h1 : c ≠ '#' := fun h => hph (h ▸ hc)
      have h2 : c ≠ '\n' := fun h => hpn (h ▸ hc)
      have h3 : c ≠ '\r' := fun h => hpr (h ▸ hc)
      simp [h1, h2, h3]
    apply joinWith_canonicalLine (by simp)
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact CanonicalLine.of_safeTok (htoks_shlex x hx1).1
    · exact CanonicalLine.append_mid CanonicalLine.of_decide CanonicalLine.of_decide hpat_all

public theorem parseMapDescs_pretty (ms : List MapDesc) (hms : ∀ m ∈ ms, MapDescWf m) :
    parseMapDescs (prettyMapDescs ms) = .ok ms := by
  apply parseLineList_pretty MapDescWf parseMapDescLine prettyMapDesc
  · intro m hm; exact (parseMapDescLine_pretty m hm).1
  · intro m hm; exact (parseMapDescLine_pretty m hm).2
  · exact hms

end LeanQbe.T.Examples.Xed.Spec.MetaParser3
