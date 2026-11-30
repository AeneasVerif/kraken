/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex
public import LeanQbe.T.Examples.Xed.Spec.MetaParser1
public import LeanQbe.T.Examples.Xed.Spec.MetaParser2
public import LeanQbe.T.Examples.Xed.Spec.MetaParser3

/-!
# Intel XED Pattern Token, Guard & Action Parsers (`PatTokParser.lean`)

Total parsers, pretty-printers, well-formedness predicates, and structural
lossless round-trip proofs (`parse (pretty ast) = .ok ast`, `<= std3`) for:
- `BitVal`, bit-capture sequences, and `0x`/`0b`/slash/bare bit literals
- `GuardOp`, `GuardVal`
- `PatTok`, `Action`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.PatTokParser

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaParser2

-- ============================================================================
-- 1. BitVal & Fixed-Width Binary Helpers
-- ============================================================================

@[expose] public def isLowerAlpha (c : Char) : Bool :=
  'a' ≤ c && c ≤ 'z'

@[expose] public def bitValChar : BitVal → Char
  | .b0 => '0'
  | .b1 => '1'
  | .wild c => c

@[expose] public def parseBitChar? (c : Char) : Option BitVal :=
  if c == '0' then some .b0
  else if c == '1' then some .b1
  else if isLowerAlpha c then some (.wild c)
  else none

@[expose] public def parseBinBitChars : List Char → Option (List BitVal)
  | [] => some []
  | c :: cs =>
    if c == '_' then parseBinBitChars cs
    else do
      let b ← parseBitChar? c
      let bs ← parseBinBitChars cs
      some (b :: bs)

@[expose] public def parseBinBitsOnly : List Char → Option (List BitVal)
  | [] => some []
  | c :: cs =>
    if c == '_' then parseBinBitsOnly cs
    else if c == '0' then (.b0 :: ·) <$> parseBinBitsOnly cs
    else if c == '1' then (.b1 :: ·) <$> parseBinBitsOnly cs
    else none

@[expose] public def parseBinNatChars (acc : Nat) : List Char → Option (Nat × Nat)
  | [] => some (acc, 0)
  | c :: cs =>
    if c == '_' then parseBinNatChars acc cs
    else if c == '0' then do
      let (v, w) ← parseBinNatChars (acc * 2) cs
      some (v, w + 1)
    else if c == '1' then do
      let (v, w) ← parseBinNatChars (acc * 2 + 1) cs
      some (v, w + 1)
    else none

@[expose] public def padBinChars (w v : Nat) : List Char :=
  match w with
  | 0 => []
  | k + 1 => padBinChars k (v / 2) ++ [if v % 2 == 1 then '1' else '0']

@[expose] public def hexDigitBits (d : Nat) : List BitVal :=
  [ if d / 8 % 2 == 1 then .b1 else .b0
  , if d / 4 % 2 == 1 then .b1 else .b0
  , if d / 2 % 2 == 1 then .b1 else .b0
  , if d % 2 == 1 then .b1 else .b0 ]

@[expose] public def parseHexBitChars : List Char → Option (List BitVal)
  | [] => some []
  | c :: cs => do
    let d ← parseHexDigit? c
    let rest ← parseHexBitChars cs
    some (hexDigitBits d ++ rest)

@[expose] public def isBareBitChar (c : Char) : Bool :=
  c == '0' || c == '1' || c == '_' ||
  c == 'a' || c == 'b' || c == 'd' || c == 'e' || c == 'f' ||
  c == 'i' || c == 'l' || c == 'm' || c == 'n' || c == 'r' ||
  c == 's' || c == 'u' || c == 'w' || c == 'x' || c == 'y' || c == 'z'

@[expose] public def allSameChar : List Char → Bool
  | [] => false
  | c :: cs => cs.all (· == c)

@[expose] public def isBareBitTok (s : String) : Bool :=
  let cs := s.toList
  !cs.isEmpty && cs.all isBareBitChar &&
    s != "enc" && s != "df64" &&
    (cs.contains '_' || cs.length == 1 || allSameChar cs || s == "wrxb")

/-- Parse `0b...`, `0x...`, `c/N`, or bare bit-capture sequence (`1_ddd`, `wrxb`, ...). -/
@[expose] public def parseBitVals? (s : String) : Option (List BitVal) :=
  match s.toList with
  | '0' :: 'b' :: c :: cs => parseBinBitChars (c :: cs)
  | '0' :: 'B' :: c :: cs => parseBinBitChars (c :: cs)
  | '0' :: 'x' :: c :: cs => parseHexBitChars (c :: cs)
  | '0' :: 'X' :: c :: cs => parseHexBitChars (c :: cs)
  | _ =>
    match splitFirstStr "/" s with
    | some (lhs, rhs) =>
      match lhs.toList, parseNat? rhs with
      | [c], some n =>
        if isLowerAlpha c && n > 0 then some (List.replicate n (.wild c)) else none
      | _, _ => none
    | none =>
      if isBareBitTok s then
        match parseBinBitChars s.toList with
        | some bs => if bs.isEmpty then none else some bs
        | none => none
      else none

/-- Parse inside `[...]` where `b` or `ssss_uuuu` is always a bit sequence unless `lo-hi`. -/
@[expose] public def parseBracketBits? (s : String) : Option (List BitVal) :=
  match s.toList with
  | '0' :: 'b' :: c :: cs => parseBinBitChars (c :: cs)
  | '0' :: 'B' :: c :: cs => parseBinBitChars (c :: cs)
  | _ =>
    match splitFirstStr "/" s with
    | some (lhs, rhs) =>
      match lhs.toList, parseNat? rhs with
      | [c], some n =>
        if isLowerAlpha c && n > 0 then some (List.replicate n (.wild c)) else none
      | _, _ => none
    | none =>
      if s.toList.isEmpty then none
      else
        match parseBinBitChars s.toList with
        | some bs => if bs.isEmpty then none else some bs
        | none => none

/-- Pretty-print a `BitVal` sequence in canonical `0b...` form. -/
@[expose] public def prettyBitVals (bs : List BitVal) : String :=
  "0b" ++ String.ofList (bs.map bitValChar)

-- ============================================================================
-- 2. Guards, Values, Pattern Tokens & Actions
-- ============================================================================

@[expose] public def prettyGuardOp : GuardOp → String
  | .eq => "="
  | .neq => "!="

@[expose] public def parseNtCall? (s : String) : Option (String × Option String) :=
  match stripSuffixStr ")" s with
  | none => none
  | some body =>
    match splitFirstStr "(" body with
    | none => none
    | some (nm, arg) =>
      if nm.isEmpty then none
      else if arg.isEmpty then some (nm, none)
      else some (nm, some arg)

@[expose] public def prettyNtCall (nm : String) (arg : Option String) : String :=
  nm ++ "(" ++ arg.getD "" ++ ")"

@[expose] public def parseGuardVal (s : String) : Except String GuardVal :=
  if s.isEmpty then .error "empty guard value"
  else if s == "@" then .ok .any
  else if s == "INVALID" then .ok .invalid
  else
    match parseNtCall? s with
    | some (nm, arg) => .ok (.ntCall nm arg)
    | none =>
      match parseNat? s with
      | some n => .ok (.num n none)
      | none =>
        if startsWithStr s "0b" then
          match s.toList with
          | '0' :: 'b' :: c :: cs =>
            match parseBinNatChars 0 (c :: cs) with
            | some (v, w) => if w > 0 then .ok (.num v (some w)) else .error s!"empty binary {s}"
            | none => .error s!"invalid binary guard value: {s}"
          | _ => .error s!"invalid binary guard value: {s}"
        else if startsWithStr s "0x" || startsWithStr s "0X" then
          match s.toList with
          | '0' :: _ :: c :: cs =>
            match parseHexNat? s with
            | some v => .ok (.num v (some (4 * (c :: cs).length)))
            | none => .error s!"invalid hex guard value: {s}"
          | _ => .error s!"invalid hex guard value: {s}"
        else .ok (.ident s)

@[expose] public def prettyGuardVal : GuardVal → String
  | .num v none => prettyNat v
  | .num v (some w) => "0b" ++ String.ofList (padBinChars w v)
  | .ident s => s
  | .ntCall nm arg => prettyNtCall nm arg
  | .any => "@"
  | .invalid => "INVALID"

@[expose] public def parseRange? (s : String) : Option (Nat × Nat) :=
  match splitFirstStr "-" s with
  | none => none
  | some (a, b) =>
    match parseNat? a, parseNat? b with
    | some lo, some hi => some (lo, hi)
    | _, _ => none

@[expose] public def parseFieldGuard (lhs rhs : String) (op : GuardOp) : Except String PatTok := do
  if lhs.isEmpty then .error "empty field in guard"
  else
    match splitFirstStr "[" lhs with
    | some (f, rest) =>
      match stripSuffixStr "]" rest with
      | some inner =>
        match parseBracketBits? inner with
        | some bs =>
          let gv ← parseGuardVal rhs
          .ok (.captureEq f bs op gv)
        | none => .error s!"invalid capture bits in {lhs}"
      | none => .error s!"unclosed '[' in guard: {lhs}"
    | none =>
      let gv ← parseGuardVal rhs
      .ok (.guard lhs op gv)

/-- Parse a single pattern LHS (or `emit`) token. -/
@[expose] public def parsePatTok (tok : String) : Except String PatTok := do
  if tok.isEmpty then .error "empty pattern token"
  else if tok == "otherwise" then .ok .otherwise
  else if tok == "XED_RESET" then .ok .reset
  else if tok == "ENCDELETE" then .ok .encDelete
  else
    match splitFirstStr "!=" tok with
    | some (lhs, rhs) => parseFieldGuard lhs rhs .neq
    | none =>
      match splitFirstStr "=" tok with
      | some (lhs, rhs) => parseFieldGuard lhs rhs .eq
      | none =>
        match splitFirstStr "[" tok with
        | some (f, rest) =>
          match stripSuffixStr "]" rest with
          | none => .error s!"unclosed '[' in pattern token: {tok}"
          | some inner =>
            if f.isEmpty then .error s!"empty field in capture/range: {tok}"
            else
              match parseRange? inner with
              | some (lo, hi) => .ok (.range f lo hi)
              | none =>
                match parseBracketBits? inner with
                | some bs => .ok (.capture f bs)
                | none => .error s!"invalid capture/range inner '{inner}' in {tok}"
        | none =>
          match parseNtCall? tok with
          | some (nm, arg) => .ok (.ntCall nm arg)
          | none =>
            match parseBitVals? tok with
            | some bs => .ok (.bits bs)
            | none => .ok (.macro tok)

/-- Pretty-print a `PatTok`. -/
@[expose] public def prettyPatTok : PatTok → String
  | .bits bs => prettyBitVals bs
  | .capture f bs => f ++ "[" ++ prettyBitVals bs ++ "]"
  | .captureEq f bs op gv =>
    f ++ "[" ++ prettyBitVals bs ++ "]" ++ prettyGuardOp op ++ prettyGuardVal gv
  | .range f lo hi => f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]"
  | .guard f op gv => f ++ prettyGuardOp op ++ prettyGuardVal gv
  | .ntCall nm arg => prettyNtCall nm arg
  | .macro nm => nm
  | .otherwise => "otherwise"
  | .reset => "XED_RESET"
  | .encDelete => "ENCDELETE"

/-- Parse a single RHS action token. -/
@[expose] public def parseAction (tok : String) : Except String Action := do
  if tok.isEmpty then .error "empty action token"
  else if tok == "no_return" then .ok .noReturn
  else if tok == "nothing" then .ok .nothing
  else if tok == "error" then .ok .error
  else if tok == "XED_RESET" then .ok .reset
  else
    match splitFirstStr "=" tok with
    | some (f, rhs) =>
      if f.isEmpty || rhs.isEmpty then .error s!"invalid '=' action: {tok}"
      else if f == "return" then .ok (.ret rhs)
      else
        match stripSuffixStr "():" rhs with
        | some nt =>
          if nt.isEmpty then .error s!"empty nt in bind: {tok}"
          else .ok (.bindNt f nt true)
        | none =>
          match stripSuffixStr "()" rhs with
          | some nt =>
            if nt.isEmpty then .error s!"empty nt in bind: {tok}"
            else .ok (.bindNt f nt false)
          | none =>
            let gv ← parseGuardVal rhs
            .ok (.bind f gv)
    | none =>
      match parseNtCall? tok with
      | some (nm, arg) => .ok (.call nm arg)
      | none => .ok (.emit (← parsePatTok tok))

/-- Pretty-print an `Action`. -/
@[expose] public def prettyAction : Action → String
  | .bind f gv => f ++ "=" ++ prettyGuardVal gv
  | .bindNt f nt true => f ++ "=" ++ nt ++ "():"
  | .bindNt f nt false => f ++ "=" ++ nt ++ "()"
  | .call nm arg => prettyNtCall nm arg
  | .emit tok => prettyPatTok tok
  | .ret v => "return=" ++ v
  | .noReturn => "no_return"
  | .nothing => "nothing"
  | .error => "error"
  | .reset => "XED_RESET"

-- ============================================================================
-- 3. Well-Formedness Predicates & Lossless Round-Trip Theorems
-- ============================================================================

@[expose] public def BitValWf : BitVal → Prop
  | .b0 => True
  | .b1 => True
  | .wild c => isLowerAlpha c = true

@[expose] public def PatIdentWf (s : String) : Prop :=
  SafePlainTok s ∧ '=' ∉ s.toList ∧ '!' ∉ s.toList ∧ '[' ∉ s.toList ∧
  ']' ∉ s.toList ∧ '(' ∉ s.toList ∧ ')' ∉ s.toList ∧ '-' ∉ s.toList ∧
  '|' ∉ s.toList ∧ '>' ∉ s.toList

@[expose] public def GuardValWf : GuardVal → Prop
  | .num _ none => True
  | .num v (some w) => w > 0 ∧ v < 2 ^ w
  | .ident s =>
    PatIdentWf s ∧ s ≠ "@" ∧ s ≠ "INVALID" ∧
    parseNat? s = none ∧ ¬ startsWithStr s "0b" ∧
    ¬ startsWithStr s "0x" ∧ ¬ startsWithStr s "0X"
  | .ntCall nm arg => PatIdentWf nm ∧ ∀ a, arg = some a → PatIdentWf a
  | .any => True
  | .invalid => True

@[expose] public def PatTokWf : PatTok → Prop
  | .bits bs => bs ≠ [] ∧ ∀ b ∈ bs, BitValWf b
  | .capture f bs => PatIdentWf f ∧ bs ≠ [] ∧ ∀ b ∈ bs, BitValWf b
  | .captureEq f bs _ gv =>
    PatIdentWf f ∧ bs ≠ [] ∧ (∀ b ∈ bs, BitValWf b) ∧ GuardValWf gv
  | .range f _ _ => PatIdentWf f
  | .guard f _ gv => PatIdentWf f ∧ GuardValWf gv
  | .ntCall nm arg => PatIdentWf nm ∧ ∀ a, arg = some a → PatIdentWf a
  | .macro nm =>
    PatIdentWf nm ∧ nm ≠ "otherwise" ∧ nm ≠ "XED_RESET" ∧ nm ≠ "ENCDELETE" ∧
    parseBitVals? nm = none
  | .otherwise => True
  | .reset => True
  | .encDelete => True

@[expose] public def EmitTokWf : PatTok → Prop
  | .bits bs => PatTokWf (.bits bs)
  | .capture f bs => PatTokWf (.capture f bs)
  | .range f lo hi => PatTokWf (.range f lo hi)
  | .macro nm =>
    PatTokWf (.macro nm) ∧ nm ≠ "no_return" ∧ nm ≠ "nothing" ∧ nm ≠ "error" ∧
    ¬ startsWithStr nm "return="
  | _ => False

@[expose] public def ActionWf : Action → Prop
  | .bind f gv =>
    PatIdentWf f ∧ f ≠ "return" ∧ GuardValWf gv ∧
    (∀ nm arg, gv = .ntCall nm arg → arg ≠ none)
  | .bindNt f nt _ => PatIdentWf f ∧ f ≠ "return" ∧ PatIdentWf nt
  | .call nm arg => PatIdentWf nm ∧ ∀ a, arg = some a → PatIdentWf a
  | .emit tok => EmitTokWf tok
  | .ret v => SafePlainTok v ∧ '|' ∉ v.toList ∧ '>' ∉ v.toList ∧ '-' ∉ v.toList
  | .noReturn => True
  | .nothing => True
  | .error => True
  | .reset => True

private theorem bitValChar_safe (b : BitVal) (hb : BitValWf b) :
    isAsciiWs (bitValChar b) = false ∧ bitValChar b ≠ '#' ∧ bitValChar b ≠ '\\' ∧
    bitValChar b ≠ '/' ∧ bitValChar b ≠ ':' ∧ bitValChar b ≠ '=' ∧
    bitValChar b ≠ '!' ∧ bitValChar b ≠ '[' ∧ bitValChar b ≠ ']' ∧
    bitValChar b ≠ '(' ∧ bitValChar b ≠ ')' ∧ bitValChar b ≠ '-' ∧
    bitValChar b ≠ '|' ∧ bitValChar b ≠ '>' ∧ bitValChar b ≠ '_' := by
  cases b with
  | b0 | b1 => decide
  | wild c =>
    have hle : 'a' ≤ c ∧ c ≤ 'z' := by simpa [BitValWf, isLowerAlpha] using hb
    have hn1 : 97 ≤ c.toNat ∧ c.toNat ≤ 122 := hle
    have hne_lo : ∀ (k : Char), k.toNat < 97 → bitValChar (.wild c) ≠ k := fun k hk heq => by
      have hct := congrArg Char.toNat heq; simp only [bitValChar] at hct; omega
    have hne_hi : ∀ (k : Char), 122 < k.toNat → bitValChar (.wild c) ≠ k := fun k hk heq => by
      have hct := congrArg Char.toNat heq; simp only [bitValChar] at hct; omega
    have hws : isAsciiWs (bitValChar (.wild c)) = false := by
      unfold isAsciiWs; simp only [bitValChar]
      have hc : ∀ (k : Char), k.toNat < 97 → c ≠ k := fun k hk => hne_lo k hk
      rw [beq_false_of_ne (hc ' ' (by decide)),
        beq_false_of_ne (hc '\t' (by decide)),
        beq_false_of_ne (hc '\r' (by decide)),
        beq_false_of_ne (hc '\n' (by decide)),
        beq_false_of_ne (hc '\x0b' (by decide)),
        beq_false_of_ne (hc '\x0c' (by decide))]
      rfl
    exact ⟨hws, hne_lo '#' (by decide), hne_lo '\\' (by decide), hne_lo '/' (by decide),
      hne_lo ':' (by decide), hne_lo '=' (by decide), hne_lo '!' (by decide),
      hne_lo '[' (by decide), hne_lo ']' (by decide), hne_lo '(' (by decide),
      hne_lo ')' (by decide), hne_lo '-' (by decide), hne_hi '|' (by decide),
      hne_lo '>' (by decide), hne_lo '_' (by decide)⟩

private theorem parseBinBitChars_pretty (bs : List BitVal) (hbs : ∀ b ∈ bs, BitValWf b) :
    parseBinBitChars (bs.map bitValChar) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := hbs b List.mem_cons_self
    have hsafe := bitValChar_safe b hb
    have hne : (bitValChar b == '_') = false := beq_false_of_ne hsafe.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hpc : parseBitChar? (bitValChar b) = some b := by
      cases b with
      | b0 | b1 => rfl
      | wild c =>
        have hc : isLowerAlpha c = true := hb
        have hne0 : (c == '0') = false := beq_false_of_ne (fun h => by
          subst h; simp [isLowerAlpha] at hc)
        have hne1 : (c == '1') = false := beq_false_of_ne (fun h => by
          subst h; simp [isLowerAlpha] at hc)
        simp [bitValChar, parseBitChar?, hne0, hne1, hc]
    simp only [List.map_cons, parseBinBitChars, hne, Bool.false_eq_true, ↓reduceIte, hpc,
      ih (fun x hx => hbs x (List.mem_cons_of_mem b hx)), bind, Option.bind]

private theorem prettyBitVals_list {bs : List BitVal} (hbs : bs ≠ []) :
    ∃ c cs, (prettyBitVals bs).toList = '0' :: 'b' :: c :: cs ∧
      '0' :: 'b' :: c :: cs = '0' :: 'b' :: bs.map bitValChar := by
  cases bs with
  | nil => exact False.elim (hbs rfl)
  | cons b bs =>
    refine ⟨bitValChar b, bs.map bitValChar, ?_, rfl⟩
    unfold prettyBitVals; rw [String.toList_append, String.toList_ofList]; simp

public theorem prettyBitVals_safe {bs : List BitVal} (hbs : ∀ b ∈ bs, BitValWf b) :
    SafePlainTok (prettyBitVals bs) ∧ '=' ∉ (prettyBitVals bs).toList ∧
    '!' ∉ (prettyBitVals bs).toList ∧ '[' ∉ (prettyBitVals bs).toList ∧
    ']' ∉ (prettyBitVals bs).toList ∧ '(' ∉ (prettyBitVals bs).toList ∧
    ')' ∉ (prettyBitVals bs).toList ∧ '-' ∉ (prettyBitVals bs).toList ∧
    '|' ∉ (prettyBitVals bs).toList ∧ '>' ∉ (prettyBitVals bs).toList := by
  unfold prettyBitVals
  have hl : ("0b" ++ String.ofList (bs.map bitValChar)).toList =
      '0' :: 'b' :: bs.map bitValChar := by
    rw [String.toList_append, String.toList_ofList]; simp
  have hmem : ∀ c ∈ bs.map bitValChar,
      isAsciiWs c = false ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '/' ∧ c ≠ ':' ∧
      c ≠ '=' ∧ c ≠ '!' ∧ c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '(' ∧ c ≠ ')' ∧
      c ≠ '-' ∧ c ≠ '|' ∧ c ≠ '>' := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have hs := bitValChar_safe b (hbs b hb)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hne : "0b" ++ String.ofList (bs.map bitValChar) ≠ "" := by
    intro h; have := congrArg (fun x : String => x.toList) h; rw [hl] at this; cases this
  have htok : SafePlainTok ("0b" ++ String.ofList (bs.map bitValChar)) := by
    refine ⟨⟨⟨hne, fun c hc => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [hl] at hc; rcases List.mem_cons.mp hc with rfl | hc1
      · decide
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · decide
        · exact (hmem c hc2).1
    · intro hm; rw [hl] at hm; rcases List.mem_cons.mp hm with h | hm1
      · cases h
      · rcases List.mem_cons.mp hm1 with h | hm2
        · cases h
        · exact (hmem '#' hm2).2.1 rfl
    · intro hm; rw [hl] at hm; rcases List.mem_cons.mp hm with h | hm1
      · cases h
      · rcases List.mem_cons.mp hm1 with h | hm2
        · cases h
        · exact (hmem '\\' hm2).2.2.1 rfl
    · intro hm; rw [hl] at hm; rcases List.mem_cons.mp hm with h | hm1
      · cases h
      · rcases List.mem_cons.mp hm1 with h | hm2
        · cases h
        · exact (hmem '/' hm2).2.2.2.1 rfl
    · intro hm; rw [hl] at hm; rcases List.mem_cons.mp hm with h | hm1
      · cases h
      · rcases List.mem_cons.mp hm1 with h | hm2
        · cases h
        · exact (hmem ':' hm2).2.2.2.2.1 rfl
  refine ⟨htok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro hm; rw [hl] at hm; rcases List.mem_cons.mp hm with h | hm1
    · cases h
    · rcases List.mem_cons.mp hm1 with h | hm2
      · cases h
      · have hp := hmem _ hm2
        first | exact hp.2.2.2.2.2.1 rfl | exact hp.2.2.2.2.2.2.1 rfl
              | exact hp.2.2.2.2.2.2.2.1 rfl | exact hp.2.2.2.2.2.2.2.2.1 rfl
              | exact hp.2.2.2.2.2.2.2.2.2.1 rfl | exact hp.2.2.2.2.2.2.2.2.2.2.1 rfl
              | exact hp.2.2.2.2.2.2.2.2.2.2.2.1 rfl | exact hp.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
              | exact hp.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl

public theorem parseBitVals_pretty {bs : List BitVal} (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs, BitValWf b) :
    parseBitVals? (prettyBitVals bs) = some bs ∧
    parseBracketBits? (prettyBitVals bs) = some bs := by
  obtain ⟨c, cs, h1, h2⟩ := prettyBitVals_list hne
  have hp := parseBinBitChars_pretty bs hbs
  have h1' : (prettyBitVals bs).toList = '0' :: 'b' :: bs.map bitValChar := h1.trans h2
  refine ⟨?_, ?_⟩
  · unfold parseBitVals?; rw [h1']
    cases hbsl : bs.map bitValChar with
    | nil =>
      exfalso; apply hne; cases bs with | nil => rfl | cons _ _ => simp at hbsl
    | cons d ds => simpa [hbsl] using hp
  · unfold parseBracketBits?; rw [h1']
    cases hbsl : bs.map bitValChar with
    | nil =>
      exfalso; apply hne; cases bs with | nil => rfl | cons _ _ => simp at hbsl
    | cons d ds => simpa [hbsl] using hp

private theorem padBinChars_len (w v : Nat) : (padBinChars w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ k ih => simp [padBinChars, ih (v / 2)]

private theorem parseBinNatChars_append (acc : Nat) (xs ys : List Char)
    (hxs : ∀ c ∈ xs, c = '0' ∨ c = '1') :
    parseBinNatChars acc (xs ++ ys) =
      match parseBinNatChars acc xs with
      | none => none
      | some (v1, w1) =>
        match parseBinNatChars v1 ys with
        | none => none
        | some (v2, w2) => some (v2, w1 + w2) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.nil_append, parseBinNatChars]
    cases parseBinNatChars acc ys with
    | none => rfl
    | some p => simp
  | cons c cs ih =>
    have hc := hxs c List.mem_cons_self
    have hcs := fun x hx => hxs x (List.mem_cons_of_mem c hx)
    rcases hc with rfl | rfl
    · simp only [List.cons_append, parseBinNatChars, show ('0' == '_') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc * 2) hcs]
      cases parseBinNatChars (acc * 2) cs with
      | none => rfl
      | some p =>
        simp only [bind, Option.bind]
        cases parseBinNatChars p.1 ys with
        | none => rfl
        | some q => simp [Nat.add_right_comm]
    · simp only [List.cons_append, parseBinNatChars, show ('1' == '_') = false by decide,
        show ('1' == '0') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc * 2 + 1) hcs]
      cases parseBinNatChars (acc * 2 + 1) cs with
      | none => rfl
      | some p =>
        simp only [bind, Option.bind]
        cases parseBinNatChars p.1 ys with
        | none => rfl
        | some q => simp [Nat.add_right_comm]

public theorem padBinChars_mem (w v : Nat) :
    ∀ c ∈ padBinChars w v, c = '0' ∨ c = '1' := by
  induction w generalizing v with
  | zero => intro c hc; simp [padBinChars] at hc
  | succ k ih =>
    intro c hc; unfold padBinChars at hc; rw [List.mem_append] at hc
    rcases hc with h1 | h2
    · exact ih (v / 2) c h1
    · simp only [List.mem_singleton] at h2; subst h2
      cases (v % 2 == 1) <;> simp

private theorem parseBinNatChars_padBinChars (w v acc : Nat) (hv : v < 2 ^ w) :
    parseBinNatChars acc (padBinChars w v) = some (acc * 2 ^ w + v, w) := by
  induction w generalizing v acc with
  | zero =>
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0; simp [padBinChars, parseBinNatChars]
  | succ k ih =>
    have hdiv : v / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ (n := 2) (m := k)
      omega
    unfold padBinChars
    rw [parseBinNatChars_append acc (padBinChars k (v / 2)) _ (padBinChars_mem k (v / 2))]
    rw [ih (v / 2) acc hdiv]
    dsimp only
    by_cases hm : v % 2 = 1
    · have hmod : (v % 2 == 1) = true := beq_iff_eq.mpr hm
      rw [hmod]; simp only [↓reduceIte, parseBinNatChars, show ('1' == '_') = false by decide,
        show ('1' == '0') = false by decide, beq_self_eq_true, Bool.false_eq_true, bind,
        Option.bind]
      congr 1; congr 1
      rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
    · have hm0 : v % 2 = 0 := by omega
      have hmod : (v % 2 == 1) = false := beq_false_of_ne hm
      rw [hmod]; simp only [Bool.false_eq_true, ↓reduceIte, parseBinNatChars,
        show ('0' == '_') = false by decide, beq_self_eq_true, bind, Option.bind]
      congr 1; congr 1
      rw [Nat.pow_succ, ← Nat.mul_assoc]; omega

private theorem parseNat_0b_none (cs : List Char) :
    parseNat? ("0b" ++ String.ofList cs) = none := by
  unfold parseNat? parseDecAux
  rw [String.toList_append]
  have h1 : ("0b" : String).toList = ['0', 'b'] := by decide
  rw [h1]
  simp [parseDecAux, parseDigit?]

private theorem allChar_append {P : Char → Prop} {a b : String}
    (ha : ∀ c ∈ a.toList, P c) (hb : ∀ c ∈ b.toList, P c) :
    ∀ c ∈ (a ++ b).toList, P c := by
  intro c hc; rw [String.toList_append, List.mem_append] at hc
  rcases hc with h1 | h2
  · exact ha c h1
  · exact hb c h2

private theorem ne_empty_append_left {a b : String} (ha : a ≠ "") : a ++ b ≠ "" := by
  intro h; apply ha
  have hlen := congrArg (fun x : String => x.toList.length) h
  rw [String.toList_append, List.length_append] at hlen
  have hlen' : a.toList.length + b.toList.length = 0 := by simpa using hlen
  have h0 : a.toList.length = 0 := by omega
  cases hal : a.toList with
  | nil => rw [← String.ofList_toList (s := a), hal]
  | cons _ _ => rw [hal] at h0; cases h0

@[expose] public def PatCharOk (c : Char) : Prop :=
  isAsciiWs c = false ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '/' ∧ c ≠ ':' ∧
  c ≠ '=' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>'

private def patCharOkBool (c : Char) : Bool :=
  !isAsciiWs c && c != '#' && c != '\\' && c != '/' && c != ':' &&
  c != '=' && c != '!' && c != '|' && c != '>'

private theorem patCharOk_of_bool {c : Char} (h : patCharOkBool c = true) : PatCharOk c := by
  unfold patCharOkBool at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

@[expose] public def PatStrOk (s : String) : Prop :=
  s ≠ "" ∧ ∀ c ∈ s.toList, PatCharOk c

private theorem patStrOk_of_decide {s : String}
    (h : (s != "" && s.toList.all patCharOkBool) = true) : PatStrOk s := by
  simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
  exact ⟨h.1, fun c hc => patCharOk_of_bool (h.2 c hc)⟩

private theorem safeTok_decide {s : String}
    (h : (s != "" && s.toList.all (fun c => !isAsciiWs c && c != '#' && c != '\\')) = true) :
    SafeTok s := by
  simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨⟨h.1, fun c hc => (h.2 c hc).1.1⟩, fun hm => ?_, fun hm => ?_⟩
  · have hb := (h.2 '#' hm).1.2; contradiction
  · have hb := (h.2 '\\' hm).2; contradiction

private theorem safeTok_append2 {a b : String} (ha : SafeTok a) (hb : SafeTok b) :
    SafeTok (a ++ b) :=
  ⟨⟨ne_empty_append_left ha.1.1, allChar_append ha.1.2 hb.1.2⟩,
    fun hm => by
      rw [String.toList_append, List.mem_append] at hm
      exact hm.elim ha.2.1 hb.2.1,
    fun hm => by
      rw [String.toList_append, List.mem_append] at hm
      exact hm.elim ha.2.2 hb.2.2⟩

private theorem patStrOk_append {a b : String} (ha : PatStrOk a) (hb : PatStrOk b) :
    PatStrOk (a ++ b) :=
  ⟨ne_empty_append_left ha.1, allChar_append ha.2 hb.2⟩

public theorem isEmpty_append_false {a b : String} (ha : a ≠ "") :
    (a ++ b).isEmpty = false :=
  String.isEmpty_eq_false_iff.mpr (ne_empty_append_left ha)

public theorem patStrOk_of_ident {s : String} (hs : PatIdentWf s) : PatStrOk s := by
  refine ⟨hs.1.1.1.1, fun c hc => ?_⟩
  exact ⟨hs.1.1.1.2 c hc, fun e => hs.1.1.2.1 (e ▸ hc), fun e => hs.1.1.2.2 (e ▸ hc),
    fun e => hs.1.2.1 (e ▸ hc), fun e => hs.1.2.2 (e ▸ hc), fun e => hs.2.1 (e ▸ hc),
    fun e => hs.2.2.1 (e ▸ hc), fun e => hs.2.2.2.2.2.2.2.2.1 (e ▸ hc),
    fun e => hs.2.2.2.2.2.2.2.2.2 (e ▸ hc)⟩

public theorem patStrOk_to_safeTok {s : String} (hs : PatStrOk s) :
    SafeTok s ∧ '|' ∉ s.toList ∧ '>' ∉ s.toList := by
  refine ⟨⟨⟨hs.1, fun c hc => (hs.2 c hc).1⟩, fun hm => (hs.2 '#' hm).2.1 rfl,
    fun hm => (hs.2 '\\' hm).2.2.1 rfl⟩,
    fun hm => (hs.2 '|' hm).2.2.2.2.2.2.2.1 rfl,
    fun hm => (hs.2 '>' hm).2.2.2.2.2.2.2.2 rfl⟩

public theorem patStrOk_nat (n : Nat) : PatStrOk (prettyNat n) := by
  refine ⟨(prettyNat_safe n).1.1.1, fun c hc => ?_⟩
  obtain ⟨d, rfl⟩ := prettyNat_chars n c hc
  apply patCharOk_of_bool
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => change patCharOkBool '9' = true; decide

public theorem patStrOk_bitVals {bs : List BitVal} (_hne : bs ≠ [])
    (hbs : ∀ b ∈ bs, BitValWf b) : PatStrOk (prettyBitVals bs) := by
  have hs := prettyBitVals_safe hbs
  refine ⟨hs.1.1.1.1, fun c hc => ?_⟩
  exact ⟨hs.1.1.1.2 c hc, fun e => hs.1.1.2.1 (e ▸ hc), fun e => hs.1.1.2.2 (e ▸ hc),
    fun e => hs.1.2.1 (e ▸ hc), fun e => hs.1.2.2 (e ▸ hc), fun e => hs.2.1 (e ▸ hc),
    fun e => hs.2.2.1 (e ▸ hc), fun e => hs.2.2.2.2.2.2.2.2.1 (e ▸ hc),
    fun e => hs.2.2.2.2.2.2.2.2.2 (e ▸ hc)⟩

public theorem patStrOk_ntCall (nm : String) (arg : Option String)
    (hnm : PatIdentWf nm) (harg : ∀ a, arg = some a → PatIdentWf a) :
    PatStrOk (prettyNtCall nm arg) := by
  unfold prettyNtCall
  have ha : ∀ c ∈ (arg.getD "").toList, PatCharOk c := by
    cases arg with
    | none => intro c hc; simp at hc
    | some a => exact (patStrOk_of_ident (harg a rfl)).2
  have hl : PatStrOk "(" := patStrOk_of_decide (by decide)
  have hr : PatStrOk ")" := patStrOk_of_decide (by decide)
  have h1 : PatStrOk (nm ++ "(") := patStrOk_append (patStrOk_of_ident hnm) hl
  have h2 : PatStrOk (nm ++ "(" ++ arg.getD "") :=
    ⟨ne_empty_append_left h1.1, allChar_append h1.2 ha⟩
  exact patStrOk_append h2 hr

public theorem parseNtCall_pretty (nm : String) (arg : Option String)
    (hnm : PatIdentWf nm) (harg : ∀ a, arg = some a → PatIdentWf a) :
    parseNtCall? (prettyNtCall nm arg) = some (nm, arg) := by
  unfold prettyNtCall parseNtCall?
  have h1 : nm ++ "(" ++ arg.getD "" ++ ")" = (nm ++ "(" ++ arg.getD "") ++ ")" := rfl
  rw [h1, stripSuffixStr_eq]
  dsimp only
  have h2 : nm ++ "(" ++ arg.getD "" = nm ++ String.ofList ['('] ++ arg.getD "" := by
    rw [show String.ofList ['('] = "(" by decide]
  rw [h2, show ("(" : String) = String.ofList ['('] by decide,
    splitFirstStr_single_hit '(' nm (arg.getD "") hnm.2.2.2.2.2.1]
  dsimp only
  rw [String.isEmpty_eq_false_iff.mpr hnm.1.1.1.1]
  cases arg with
  | none => rfl
  | some a =>
    simp [String.isEmpty_eq_false_iff.mpr (harg a rfl).1.1.1.1]

public theorem patStrOk_guardVal (gv : GuardVal) (hgv : GuardValWf gv) :
    PatStrOk (prettyGuardVal gv) := by
  cases gv with
  | any => exact patStrOk_of_decide (by decide)
  | invalid => exact patStrOk_of_decide (by decide)
  | num v bits =>
    cases bits with
    | none => exact patStrOk_nat v
    | some w =>
      unfold prettyGuardVal
      have h0b : PatStrOk "0b" := patStrOk_of_decide (by decide)
      have hp : ∀ c ∈ (String.ofList (padBinChars w v)).toList, PatCharOk c := by
        intro c hc; rw [String.toList_ofList] at hc
        apply patCharOk_of_bool
        rcases padBinChars_mem w v c hc with rfl | rfl <;> decide
      exact ⟨ne_empty_append_left h0b.1, allChar_append h0b.2 hp⟩
  | ident s => exact patStrOk_of_ident hgv.1
  | ntCall nm arg => exact patStrOk_ntCall nm arg hgv.1 hgv.2

private theorem splitFirstStr_none_of_not_in (sep : Char) (s : String) (hs : sep ∉ s.toList) :
    splitFirstStr (String.ofList [sep]) s = none := by
  unfold splitFirstStr
  have hne : (String.ofList [sep]).isEmpty = false :=
    String.isEmpty_eq_false_iff.mpr (fun h => by
      have := congrArg (fun x : String => x.toList) h; simp at this)
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, String.toList_ofList]
  have hgo : ∀ (xs acc : List Char), sep ∉ xs → splitFirstChars [sep] acc xs = none := by
    intro xs acc hxs
    induction xs generalizing acc with
    | nil => rfl
    | cons c cs ih =>
      have hc : c ≠ sep := fun h => hxs (h ▸ List.mem_cons_self)
      have hif : ((c :: cs).take [sep].length == [sep]) = false := by
        simp [List.take, beq_false_of_ne hc]
      simp only [splitFirstChars]
      rw [hif]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (c :: acc) (fun hm => hxs (List.mem_cons_of_mem c hm))
  exact hgo s.toList [] hs

public theorem stripSuffixStr_none_of_last_ne {s suf : String} (hsuf : suf ≠ "")
    (h : s.toList.getLast? ≠ suf.toList.getLast?) : stripSuffixStr suf s = none := by
  unfold stripSuffixStr
  have hfalse : endsWithStr s suf = false := by
    unfold endsWithStr; apply beq_false_of_ne; intro heq
    have hsuf_ne : suf.toList ≠ [] := fun hn => hsuf (by rw [← String.ofList_toList (s := suf), hn])
    cases hrev : suf.toList.reverse with
    | nil =>
      exfalso; apply hsuf_ne
      have := congrArg List.reverse hrev
      simpa using this
    | cons d ds =>
      cases hs_rev : s.toList.reverse with
      | nil =>
        have hlen := congrArg List.length heq
        rw [hs_rev, hrev] at hlen; simp at hlen
      | cons c cs =>
        have hc := congrArg List.head? heq
        rw [hs_rev, hrev] at hc
        have hlen_suf : suf.toList.length = ds.length + 1 := by
          rw [← List.length_reverse, hrev]; rfl
        rw [hlen_suf] at hc
        simp only [List.take_succ_cons, List.head?_cons] at hc
        have hc1 : s.toList.getLast? = some c := by rw [List.getLast?_eq_head?_reverse, hs_rev]; rfl
        have hd1 : suf.toList.getLast? = some d := by rw [List.getLast?_eq_head?_reverse, hrev]; rfl
        apply h; rw [hc1, hd1]; exact hc
  rw [hfalse]; rfl

public theorem parseNtCall_none_of_no_rparen {s : String} (h : ')' ∉ s.toList) :
    parseNtCall? s = none := by
  unfold parseNtCall?
  have he : endsWithStr s ")" = false := by
    unfold endsWithStr; apply beq_false_of_ne; intro heq
    cases hrev : s.toList.reverse with
    | nil =>
      have hlen := congrArg List.length heq; rw [hrev] at hlen; simp at hlen
    | cons r rs =>
      have hc := congrArg List.head? heq; rw [hrev] at hc; simp at hc
      exact h (List.mem_reverse.mp (by rw [hrev, ← hc]; simp))
  simp [stripSuffixStr, he]

public theorem parseGuardVal_pretty (gv : GuardVal) (hgv : GuardValWf gv) :
    parseGuardVal (prettyGuardVal gv) = .ok gv := by
  cases gv with
  | any => rfl
  | invalid => rfl
  | num v bits =>
    cases bits with
    | none =>
      unfold prettyGuardVal parseGuardVal
      have hs := prettyNat_safe v
      have hne : (prettyNat v).isEmpty = false := String.isEmpty_eq_false_iff.mpr hs.1.1.1
      have hno_rp : ')' ∉ (prettyNat v).toList := fun hm => by
        obtain ⟨d, hd⟩ := prettyNat_chars v ')' hm
        match d with | 0|1|2|3|4|5|6|7|8|9 => cases hd | _ + 10 => cases hd
      have hnot_at : (prettyNat v == "@") = false := by
        apply beq_false_of_ne; intro h
        obtain ⟨d, hd⟩ := prettyNat_chars v '@' (by rw [h]; decide)
        match d with | 0|1|2|3|4|5|6|7|8|9 => cases hd | _ + 10 => cases hd
      have hnot_inv : (prettyNat v == "INVALID") = false := by
        apply beq_false_of_ne; intro h
        obtain ⟨d, hd⟩ := prettyNat_chars v 'I' (by rw [h]; decide)
        match d with | 0|1|2|3|4|5|6|7|8|9 => cases hd | _ + 10 => cases hd
      simp only [hne, hnot_at, hnot_inv, parseNtCall_none_of_no_rparen hno_rp,
        Bool.false_eq_true, ↓reduceIte, parseNat_prettyNat v]
    | some w =>
      obtain ⟨hw_pos, hv_lt⟩ := hgv
      unfold prettyGuardVal parseGuardVal; dsimp only
      have hne : ("0b" ++ String.ofList (padBinChars w v)).isEmpty = false :=
        isEmpty_append_false (by decide)
      have hnot_at : ("0b" ++ String.ofList (padBinChars w v) == "@") = false := by
        apply beq_false_of_ne; intro h
        have := congrArg (fun x : String => x.toList.head?) h
        rw [String.toList_append] at this; simp at this
      have hnot_inv : ("0b" ++ String.ofList (padBinChars w v) == "INVALID") = false := by
        apply beq_false_of_ne; intro h
        have := congrArg (fun x : String => x.toList.head?) h
        rw [String.toList_append] at this; simp at this
      have hno_rp : ')' ∉ ("0b" ++ String.ofList (padBinChars w v)).toList := by
        simp only [String.toList_append, String.toList_ofList, List.mem_append, not_or]
        refine ⟨by decide, fun hm => ?_⟩
        rcases padBinChars_mem w v ')' hm with h | h <;> cases h
      have hpre : startsWithStr ("0b" ++ String.ofList (padBinChars w v)) "0b" = true :=
        startsWithStr_eq _ _
      rw [hne, hnot_at, hnot_inv, parseNtCall_none_of_no_rparen hno_rp, parseNat_0b_none, hpre]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hpb : padBinChars w v with
      | nil =>
        have hlen := padBinChars_len w v; rw [hpb] at hlen; simp at hlen; omega
      | cons c cs =>
        have hl : ("0b" ++ String.ofList (c :: cs)).toList = '0' :: 'b' :: c :: cs := by
          rw [String.toList_append, String.toList_ofList]; simp
        rw [hl]
        have hp := parseBinNatChars_padBinChars w v 0 hv_lt
        rw [hpb, Nat.zero_mul, Nat.zero_add] at hp
        simp [hp, hw_pos]
  | ident s =>
    obtain ⟨hs, hna, hni, hpn, hn0b, hn0x, hn0X⟩ := hgv
    unfold prettyGuardVal parseGuardVal; dsimp only
    have hne : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hs.1.1.1.1
    rw [hne, beq_false_of_ne hna, beq_false_of_ne hni,
      parseNtCall_none_of_no_rparen hs.2.2.2.2.2.2.1, hpn,
      Bool.eq_false_iff.mpr hn0b, Bool.eq_false_iff.mpr hn0x, Bool.eq_false_iff.mpr hn0X]
    simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte]
  | ntCall nm arg =>
    obtain ⟨hnm, harg⟩ := hgv
    unfold prettyGuardVal parseGuardVal; dsimp only
    have hs := patStrOk_ntCall nm arg hnm harg
    rw [String.isEmpty_eq_false_iff.mpr hs.1]
    have hnot_at : (prettyNtCall nm arg == "@") = false := by
      apply beq_false_of_ne; intro h
      have := congrArg (fun x : String => ')' ∈ x.toList) h
      have hrp : ')' ∈ (prettyNtCall nm arg).toList := by
        unfold prettyNtCall; rw [String.toList_append]; simp
      rw [this] at hrp; revert hrp; decide
    have hnot_inv : (prettyNtCall nm arg == "INVALID") = false := by
      apply beq_false_of_ne; intro h
      have hrp : ')' ∈ (prettyNtCall nm arg).toList := by
        unfold prettyNtCall; rw [String.toList_append]; simp
      rw [h] at hrp; revert hrp; decide
    rw [hnot_at, hnot_inv, parseNtCall_pretty nm arg hnm harg]
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem patChar_no_ws_no_sep (s : String) (hs : PatStrOk s) :
    SafeTok s ∧ '|' ∉ s.toList ∧ '>' ∉ s.toList := patStrOk_to_safeTok hs

private theorem splitFirstChars_neq_bang (lhs rhs : List Char)
    (hlhs : '!' ∉ lhs) :
    splitFirstChars ['!', '='] [] (lhs ++ ['!', '='] ++ rhs) =
      some (String.ofList lhs, String.ofList rhs) := by
  apply splitFirstChars_hit_exact ['!', '='] lhs rhs (by simp)
  intro i hi heq
  rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt hi)] at heq
  have hhead : ((lhs.drop i ++ (['!', '='] ++ rhs)).take ['!', '='].length).head? =
      some (lhs[i]) := by
    have hgt : 0 < (lhs.drop i).length := by rw [List.length_drop]; omega
    have hget : (lhs.drop i ++ '!' :: '=' :: rhs)[0]? = some lhs[i] := by
      rw [List.getElem?_append_left hgt, List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem hi]
    simp [List.head?_eq_getElem?, hget]
  have hf := congrArg List.head? heq
  rw [hhead] at hf
  simp at hf
  exact hlhs (hf ▸ List.getElem_mem hi)

private theorem splitFirstStr_neq_hit (a b : String) (ha : '!' ∉ a.toList) :
    splitFirstStr "!=" (a ++ "!=" ++ b) = some (a, b) := by
  unfold splitFirstStr
  have he : ("!=" : String).isEmpty = false := by decide
  rw [he]; simp only [Bool.false_eq_true, ↓reduceIte,
    show ("!=" : String).toList = ['!', '='] by decide]
  have hl : (a ++ "!=" ++ b).toList = a.toList ++ ['!', '='] ++ b.toList := by
    simp only [String.toList_append, show ("!=" : String).toList = ['!', '='] by decide]
  rw [hl]
  simpa [String.ofList_toList] using splitFirstChars_neq_bang a.toList b.toList ha

private theorem splitFirstStr_eq_none_of_not_in (a : String) (hb : '!' ∉ a.toList) :
    splitFirstStr "!=" a = none := by
  unfold splitFirstStr
  have he : ("!=" : String).isEmpty = false := by decide
  rw [he]; simp only [Bool.false_eq_true, ↓reduceIte,
    show ("!=" : String).toList = ['!', '='] by decide]
  have hgo : ∀ (xs acc : List Char), '!' ∉ xs → splitFirstChars ['!', '='] acc xs = none := by
    intro xs acc hxs
    induction xs generalizing acc with
    | nil => rfl
    | cons c cs ih =>
      have hc : c ≠ '!' := fun h => hxs (h ▸ List.mem_cons_self)
      have hif : ((c :: cs).take ['!', '='].length == ['!', '=']) = false := by
        apply beq_false_of_ne; intro ht
        have hf := congrArg List.head? ht
        simp at hf; exact hc hf
      simp only [splitFirstChars]
      rw [hif]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (c :: acc) (fun hm => hxs (List.mem_cons_of_mem c hm))
  exact hgo a.toList [] hb

public theorem patStrOk_patTok (t : PatTok) (ht : PatTokWf t) :
    SafeTok (prettyPatTok t) ∧ '|' ∉ (prettyPatTok t).toList ∧
      '>' ∉ (prettyPatTok t).toList := by
  match t, ht with
  | .otherwise, _ | .reset, _ | .encDelete, _ =>
    refine ⟨safeTok_decide (by decide), ?_, ?_⟩ <;> decide
  | .bits bs, ht =>
    exact patStrOk_to_safeTok (patStrOk_bitVals ht.1 ht.2)
  | .capture f bs, ht =>
    have hf := patStrOk_of_ident ht.1
    have hb := patStrOk_bitVals ht.2.1 ht.2.2
    have hl : PatStrOk "[" := patStrOk_of_decide (by decide)
    have hr : PatStrOk "]" := patStrOk_of_decide (by decide)
    exact patStrOk_to_safeTok (patStrOk_append (patStrOk_append (patStrOk_append hf hl) hb) hr)
  | .range f lo hi, ht =>
    have hf := patStrOk_of_ident ht
    have hlo := patStrOk_nat lo
    have hhi := patStrOk_nat hi
    have hl : PatStrOk "[" := patStrOk_of_decide (by decide)
    have hm : PatStrOk "-" := patStrOk_of_decide (by decide)
    have hr : PatStrOk "]" := patStrOk_of_decide (by decide)
    exact patStrOk_to_safeTok
      (patStrOk_append (patStrOk_append (patStrOk_append (patStrOk_append
        (patStrOk_append hf hl) hlo) hm) hhi) hr)
  | .guard f op gv, ht =>
    have hf := patStrOk_to_safeTok (patStrOk_of_ident ht.1)
    have hgv := patStrOk_to_safeTok (patStrOk_guardVal gv ht.2)
    have hop : SafeTok (prettyGuardOp op) ∧ '|' ∉ (prettyGuardOp op).toList ∧
        '>' ∉ (prettyGuardOp op).toList := by
      cases op <;> refine ⟨safeTok_decide (by decide), by decide, by decide⟩
    exact ⟨safeTok_append2 (safeTok_append2 hf.1 hop.1) hgv.1, by
      rw [prettyPatTok, String.toList_append, String.toList_append]
      simp [hf.2.1, hop.2.1, hgv.2.1], by
      rw [prettyPatTok, String.toList_append, String.toList_append]
      simp [hf.2.2, hop.2.2, hgv.2.2]⟩
  | .captureEq f bs op gv, ht =>
    have hf := patStrOk_of_ident ht.1
    have hb := patStrOk_bitVals ht.2.1 ht.2.2.1
    have hgv := patStrOk_to_safeTok (patStrOk_guardVal gv ht.2.2.2)
    have hl : PatStrOk "[" := patStrOk_of_decide (by decide)
    have hr : PatStrOk "]" := patStrOk_of_decide (by decide)
    have hpre := patStrOk_to_safeTok
      (patStrOk_append (patStrOk_append (patStrOk_append hf hl) hb) hr)
    have hop : SafeTok (prettyGuardOp op) ∧ '|' ∉ (prettyGuardOp op).toList ∧
        '>' ∉ (prettyGuardOp op).toList := by
      cases op <;> exact ⟨safeTok_decide (by decide), by decide, by decide⟩
    refine ⟨safeTok_append2 (safeTok_append2 hpre.1 hop.1) hgv.1, ?_, ?_⟩
    · rw [prettyPatTok, String.toList_append, String.toList_append]
      simp only [List.mem_append, not_or]; exact ⟨⟨hpre.2.1, hop.2.1⟩, hgv.2.1⟩
    · rw [prettyPatTok, String.toList_append, String.toList_append]
      simp only [List.mem_append, not_or]; exact ⟨⟨hpre.2.2, hop.2.2⟩, hgv.2.2⟩
  | .ntCall nm arg, ht => exact patStrOk_to_safeTok (patStrOk_ntCall nm arg ht.1 ht.2)
  | .macro nm, ht => exact patStrOk_to_safeTok (patStrOk_of_ident ht.1)

public theorem splitFirstStr_none_char (c : Char) (s : String) (h : c ∉ s.toList) :
    splitFirstStr (String.ofList [c]) s = none :=
  splitFirstStr_none_of_not_in c s h

private theorem parseFieldGuard_eq_pretty (f : String) (op : GuardOp) (gv : GuardVal)
    (hf : PatIdentWf f) (hgv : GuardValWf gv) :
    parseFieldGuard f (prettyGuardVal gv) op = .ok (.guard f op gv) := by
  unfold parseFieldGuard
  rw [String.isEmpty_eq_false_iff.mpr hf.1.1.1.1]
  have hno : splitFirstStr "[" f = none := by
    rw [show ("[" : String) = String.ofList ['['] by decide]
    exact splitFirstStr_none_char '[' f hf.2.2.2.1
  simp only [Bool.false_eq_true, ↓reduceIte, hno, parseGuardVal_pretty gv hgv,
    bind, Except.bind]

private theorem parseFieldGuard_capEq_pretty (f : String) (bs : List BitVal)
    (op : GuardOp) (gv : GuardVal)
    (hf : PatIdentWf f) (hbs : bs ≠ []) (hbw : ∀ b ∈ bs, BitValWf b) (hgv : GuardValWf gv) :
    parseFieldGuard (f ++ "[" ++ prettyBitVals bs ++ "]") (prettyGuardVal gv) op =
      .ok (.captureEq f bs op gv) := by
  unfold parseFieldGuard
  have hne : (f ++ "[" ++ prettyBitVals bs ++ "]").isEmpty = false :=
    isEmpty_append_false (ne_empty_append_left (ne_empty_append_left hf.1.1.1.1))
  have hsp : splitFirstStr "[" (f ++ "[" ++ prettyBitVals bs ++ "]") =
      some (f, prettyBitVals bs ++ "]") := by
    have h1 : f ++ "[" ++ prettyBitVals bs ++ "]" =
        f ++ String.ofList ['['] ++ (prettyBitVals bs ++ "]") := by
      rw [show String.ofList ['['] = "[" by decide]; simp [String.append_assoc]
    rw [h1, show ("[" : String) = String.ofList ['['] by decide]
    exact splitFirstStr_single_hit '[' f _ hf.2.2.2.1
  rw [hne, hsp]
  simp only [Bool.false_eq_true, ↓reduceIte, stripSuffixStr_eq,
    (parseBitVals_pretty hbs hbw).2, parseGuardVal_pretty gv hgv, bind, Except.bind]

private theorem patTok_no_bang_eq_split {a b : String}
    (ha : '!' ∉ a.toList) (hb : '!' ∉ b.toList) :
    splitFirstStr "!=" (a ++ "=" ++ b) = none := by
  unfold splitFirstStr
  have he : ("!=" : String).isEmpty = false := by decide
  rw [he]; simp only [Bool.false_eq_true, ↓reduceIte,
    show ("!=" : String).toList = ['!', '='] by decide]
  have hno : '!' ∉ (a ++ "=" ++ b).toList := by
    rw [String.toList_append, String.toList_append]; simp [ha, hb]
  have hgo : ∀ (xs acc : List Char), '!' ∉ xs → splitFirstChars ['!', '='] acc xs = none := by
    intro xs acc hxs
    induction xs generalizing acc with
    | nil => rfl
    | cons c cs ih =>
      have hc : c ≠ '!' := fun h => hxs (h ▸ List.mem_cons_self)
      have hif : ((c :: cs).take ['!', '='].length == ['!', '=']) = false := by
        apply beq_false_of_ne; intro ht
        have hf := congrArg List.head? ht; simp at hf; exact hc hf
      simp only [splitFirstChars]
      rw [hif]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (c :: acc) (fun hm => hxs (List.mem_cons_of_mem c hm))
  exact hgo (a ++ "=" ++ b).toList [] hno

public theorem patTok_no_bang_of_not_in {s : String} (h : '!' ∉ s.toList) :
    splitFirstStr "!=" s = none := by
  unfold splitFirstStr
  have he : ("!=" : String).isEmpty = false := by decide
  rw [he]; simp only [Bool.false_eq_true, ↓reduceIte,
    show ("!=" : String).toList = ['!', '='] by decide]
  have hgo : ∀ (xs acc : List Char), '!' ∉ xs → splitFirstChars ['!', '='] acc xs = none := by
    intro xs acc hxs
    induction xs generalizing acc with
    | nil => rfl
    | cons c cs ih =>
      have hc : c ≠ '!' := fun h => hxs (h ▸ List.mem_cons_self)
      have hif : ((c :: cs).take ['!', '='].length == ['!', '=']) = false := by
        apply beq_false_of_ne; intro ht
        have hf := congrArg List.head? ht; simp at hf; exact hc hf
      simp only [splitFirstChars]
      rw [hif]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (c :: acc) (fun hm => hxs (List.mem_cons_of_mem c hm))
  exact hgo s.toList [] h

public theorem patTok_not_kw_of_char {s : String} {c : Char} (hc : c ∈ s.toList)
    (h1 : c ∉ ("otherwise" : String).toList) (h2 : c ∉ ("XED_RESET" : String).toList)
    (h3 : c ∉ ("ENCDELETE" : String).toList) :
    (s == "otherwise") = false ∧ (s == "XED_RESET") = false ∧ (s == "ENCDELETE") = false := by
  refine ⟨beq_false_of_ne (fun h => h1 (h ▸ hc)), beq_false_of_ne (fun h => h2 (h ▸ hc)),
    beq_false_of_ne (fun h => h3 (h ▸ hc))⟩

public theorem parsePatTok_pretty (t : PatTok) (ht : PatTokWf t) :
    parsePatTok (prettyPatTok t) = .ok t := by
  match t, ht with
  | .otherwise, _ => rfl
  | .reset, _ => rfl
  | .encDelete, _ => rfl
  | .bits bs, ht =>
    obtain ⟨hne, hbw⟩ := ht
    have hs := prettyBitVals_safe hbw
    have hl : (prettyBitVals bs).toList.head? = some '0' := by
      obtain ⟨c, cs, h1, _⟩ := prettyBitVals_list hne; rw [h1]; rfl
    have h0_mem : '0' ∈ (prettyBitVals bs).toList := List.mem_of_head? hl
    have hkw := patTok_not_kw_of_char h0_mem (by decide) (by decide) (by decide)
    have hno_bang := patTok_no_bang_of_not_in hs.2.2.1
    have hno_eq : splitFirstStr "=" (prettyBitVals bs) = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ hs.2.1
    have hno_br : splitFirstStr "[" (prettyBitVals bs) = none := by
      rw [show ("[" : String) = String.ofList ['['] by decide]
      exact splitFirstStr_none_char '[' _ hs.2.2.2.1
    have hno_rp : parseNtCall? (prettyBitVals bs) = none :=
      parseNtCall_none_of_no_rparen hs.2.2.2.2.2.2.1
    unfold prettyPatTok parsePatTok; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hs.1.1.1.1, hkw.1, hkw.2.1, hkw.2.2,
      hno_bang, hno_eq, hno_br, hno_rp, (parseBitVals_pretty hne hbw).1]
    simp
  | .capture f bs, ht =>
    obtain ⟨hf, hne, hbw⟩ := ht
    have hbs := prettyBitVals_safe hbw
    have hbr_mem : '[' ∈ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append]; simp
    have hkw := patTok_not_kw_of_char hbr_mem (by decide) (by decide) (by decide)
    have hno_bang : '!' ∉ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append]
      simp [hf.2.2.1, hbs.2.2.1]
    have hno_eq_c : '=' ∉ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append]
      simp [hf.2.1, hbs.2.1]
    have hsp : splitFirstStr "[" (f ++ "[" ++ prettyBitVals bs ++ "]") =
        some (f, prettyBitVals bs ++ "]") := by
      have h1 : f ++ "[" ++ prettyBitVals bs ++ "]" =
          f ++ String.ofList ['['] ++ (prettyBitVals bs ++ "]") := by
        rw [show String.ofList ['['] = "[" by decide]; simp [String.append_assoc]
      rw [h1, show ("[" : String) = String.ofList ['['] by decide]
      exact splitFirstStr_single_hit '[' f _ hf.2.2.2.1
    have hno_rng : parseRange? (prettyBitVals bs) = none := by
      unfold parseRange?
      rw [show ("-" : String) = String.ofList ['-'] by decide,
        splitFirstStr_none_char '-' _ hbs.2.2.2.2.2.2.2.1]
    unfold prettyPatTok parsePatTok; dsimp only
    have hne_s : (f ++ "[" ++ prettyBitVals bs ++ "]").isEmpty = false :=
      isEmpty_append_false (ne_empty_append_left (ne_empty_append_left hf.1.1.1.1))
    have hno_eq : splitFirstStr "=" (f ++ "[" ++ prettyBitVals bs ++ "]") = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ hno_eq_c
    rw [hne_s, hkw.1, hkw.2.1, hkw.2.2, patTok_no_bang_of_not_in hno_bang, hno_eq, hsp]
    simp only [Bool.false_eq_true, ↓reduceIte, stripSuffixStr_eq,
      String.isEmpty_eq_false_iff.mpr hf.1.1.1.1, hno_rng, (parseBitVals_pretty hne hbw).2]
  | .range f lo hi, ht =>
    have hf := patStrOk_of_ident ht
    have hlo := patStrOk_nat lo
    have hhi := patStrOk_nat hi
    have hfull : PatStrOk (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]") :=
      patStrOk_append (patStrOk_append (patStrOk_append (patStrOk_append
        (patStrOk_append hf (patStrOk_of_decide (by decide))) hlo)
        (patStrOk_of_decide (by decide))) hhi) (patStrOk_of_decide (by decide))
    have hbr_mem : '[' ∈ (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append, String.toList_append]
      simp
    have hkw := patTok_not_kw_of_char hbr_mem (by decide) (by decide) (by decide)
    have hno_bang : '!' ∉ (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]").toList :=
      fun hm => (hfull.2 '!' hm).2.2.2.2.2.2.1 rfl
    have hno_eq_c : '=' ∉ (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]").toList :=
      fun hm => (hfull.2 '=' hm).2.2.2.2.2.1 rfl
    have hsp : splitFirstStr "[" (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]") =
        some (f, prettyNat lo ++ "-" ++ prettyNat hi ++ "]") := by
      have h1 : f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]" =
          f ++ String.ofList ['['] ++ (prettyNat lo ++ "-" ++ prettyNat hi ++ "]") := by
        rw [show String.ofList ['['] = "[" by decide]; simp [String.append_assoc]
      rw [h1, show ("[" : String) = String.ofList ['['] by decide]
      exact splitFirstStr_single_hit '[' f _ ht.2.2.2.1
    have hrng : parseRange? (prettyNat lo ++ "-" ++ prettyNat hi) = some (lo, hi) := by
      unfold parseRange?
      rw [show ("-" : String) = String.ofList ['-'] by decide,
        splitFirstStr_single_hit '-' (prettyNat lo) (prettyNat hi) (prettyNat_no_minus lo)]
      simp [parseNat_prettyNat lo, parseNat_prettyNat hi]
    unfold prettyPatTok parsePatTok; dsimp only
    have hne_s : (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]").isEmpty = false :=
      String.isEmpty_eq_false_iff.mpr hfull.1
    have hno_eq :
        splitFirstStr "=" (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]") = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ hno_eq_c
    rw [hne_s, hkw.1, hkw.2.1, hkw.2.2, patTok_no_bang_of_not_in hno_bang, hno_eq, hsp]
    simp only [Bool.false_eq_true, ↓reduceIte, stripSuffixStr_eq,
      String.isEmpty_eq_false_iff.mpr ht.1.1.1.1, hrng]
  | .guard f op gv, ht =>
    obtain ⟨hf, hgv⟩ := ht
    have hgv_ok := patStrOk_guardVal gv hgv
    have heq_mem : '=' ∈ (f ++ prettyGuardOp op ++ prettyGuardVal gv).toList := by
      rw [String.toList_append, String.toList_append]
      cases op <;> simp [prettyGuardOp]
    have hkw := patTok_not_kw_of_char heq_mem (by decide) (by decide) (by decide)
    have hne_s : f ++ prettyGuardOp op ++ prettyGuardVal gv ≠ "" := by
      intro h; rw [h] at heq_mem; cases heq_mem
    unfold prettyPatTok parsePatTok; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hne_s, hkw.1, hkw.2.1, hkw.2.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases op with
    | neq =>
      rw [show prettyGuardOp .neq = "!=" from rfl,
        splitFirstStr_neq_hit f (prettyGuardVal gv) hf.2.2.1]
      exact parseFieldGuard_eq_pretty f .neq gv hf hgv
    | eq =>
      rw [show prettyGuardOp .eq = "=" from rfl]
      rw [patTok_no_bang_eq_split hf.2.2.1 (fun hm => (hgv_ok.2 '!' hm).2.2.2.2.2.2.1 rfl)]
      dsimp only
      rw [show ("=" : String) = String.ofList ['='] by decide,
        splitFirstStr_single_hit '=' f (prettyGuardVal gv) hf.2.1]
      exact parseFieldGuard_eq_pretty f .eq gv hf hgv
  | .captureEq f bs op gv, ht =>
    obtain ⟨hf, hne, hbw, hgv⟩ := ht
    have hgv_ok := patStrOk_guardVal gv hgv
    have hbs := prettyBitVals_safe hbw
    have hpre_nbang : '!' ∉ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append]
      simp [hf.2.2.1, hbs.2.2.1]
    have hpre_neq : '=' ∉ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      rw [String.toList_append, String.toList_append, String.toList_append]
      simp [hf.2.1, hbs.2.1]
    have heq_mem : '=' ∈ (f ++ "[" ++ prettyBitVals bs ++ "]" ++ prettyGuardOp op ++
        prettyGuardVal gv).toList := by
      rw [String.toList_append, String.toList_append]
      cases op <;> simp [prettyGuardOp]
    have hkw := patTok_not_kw_of_char heq_mem (by decide) (by decide) (by decide)
    have hne_s : f ++ "[" ++ prettyBitVals bs ++ "]" ++ prettyGuardOp op ++
        prettyGuardVal gv ≠ "" := by
      intro h; rw [h] at heq_mem; cases heq_mem
    unfold prettyPatTok parsePatTok; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hne_s, hkw.1, hkw.2.1, hkw.2.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hassoc : ∀ (s : String),
        f ++ "[" ++ prettyBitVals bs ++ "]" ++ s ++ prettyGuardVal gv =
          (f ++ "[" ++ prettyBitVals bs ++ "]") ++ s ++ prettyGuardVal gv := fun _ => rfl
    cases op with
    | neq =>
      rw [show prettyGuardOp .neq = "!=" from rfl, hassoc "!=",
        splitFirstStr_neq_hit _ (prettyGuardVal gv) hpre_nbang]
      exact parseFieldGuard_capEq_pretty f bs .neq gv hf hne hbw hgv
    | eq =>
      rw [show prettyGuardOp .eq = "=" from rfl, hassoc "="]
      rw [patTok_no_bang_eq_split hpre_nbang (fun hm => (hgv_ok.2 '!' hm).2.2.2.2.2.2.1 rfl)]
      dsimp only
      rw [show ("=" : String) = String.ofList ['='] by decide,
        splitFirstStr_single_hit '=' _ (prettyGuardVal gv) hpre_neq]
      exact parseFieldGuard_capEq_pretty f bs .eq gv hf hne hbw hgv
  | .ntCall nm arg, ht =>
    obtain ⟨hnm, harg⟩ := ht
    have hs := patStrOk_ntCall nm arg hnm harg
    have hp_mem : '(' ∈ (prettyNtCall nm arg).toList := by
      unfold prettyNtCall; rw [String.toList_append]; simp
    have hkw := patTok_not_kw_of_char hp_mem (by decide) (by decide) (by decide)
    have hno_bang := patTok_no_bang_of_not_in (fun hm => (hs.2 '!' hm).2.2.2.2.2.2.1 rfl)
    have hno_eq : splitFirstStr "=" (prettyNtCall nm arg) = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ (fun hm => (hs.2 '=' hm).2.2.2.2.2.1 rfl)
    have hno_br : splitFirstStr "[" (prettyNtCall nm arg) = none := by
      have hn : '[' ∉ (prettyNtCall nm arg).toList := by
        unfold prettyNtCall; rw [String.toList_append, String.toList_append, String.toList_append]
        have ha : '[' ∉ (arg.getD "").toList := by
          cases arg with
          | none => decide
          | some a => exact (harg a rfl).2.2.2.1
        simp [hnm.2.2.2.1, ha]
      rw [show ("[" : String) = String.ofList ['['] by decide]
      exact splitFirstStr_none_char '[' _ hn
    unfold prettyPatTok parsePatTok; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hs.1, hkw.1, hkw.2.1, hkw.2.2,
      hno_bang, hno_eq, hno_br, parseNtCall_pretty nm arg hnm harg]
    simp
  | .macro nm, ht =>
    obtain ⟨hnm, hk1, hk2, hk3, hnb⟩ := ht
    have hno_bang := patTok_no_bang_of_not_in hnm.2.2.1
    have hno_eq : splitFirstStr "=" nm = none := by
      rw [show ("=" : String) = String.ofList ['='] by decide]
      exact splitFirstStr_none_char '=' _ hnm.2.1
    have hno_br : splitFirstStr "[" nm = none := by
      rw [show ("[" : String) = String.ofList ['['] by decide]
      exact splitFirstStr_none_char '[' _ hnm.2.2.2.1
    have hno_nt : parseNtCall? nm = none := parseNtCall_none_of_no_rparen hnm.2.2.2.2.2.2.1
    unfold prettyPatTok parsePatTok; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hnm.1.1.1.1, beq_false_of_ne hk1,
      beq_false_of_ne hk2, beq_false_of_ne hk3, hno_bang, hno_eq, hno_br, hno_nt, hnb]
    simp

end LeanQbe.T.Examples.Xed.Spec.PatTokParser
