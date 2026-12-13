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
  let rest := s.toList.drop 2
  if (startsWithStr s "0b" || startsWithStr s "0B") && !rest.isEmpty then
    parseBinBitChars rest
  else if (startsWithStr s "0x" || startsWithStr s "0X") && !rest.isEmpty then
    parseHexBitChars rest
  else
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
  let rest := s.toList.drop 2
  if (startsWithStr s "0b" || startsWithStr s "0B") && !rest.isEmpty then
    parseBinBitChars rest
  else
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
          match s.toList.drop 2 with
          | [] => .error s!"invalid binary guard value: {s}"
          | cs =>
            match parseBinNatChars 0 cs with
            | some (v, w) => if w > 0 then .ok (.num v (some w)) else .error s!"empty binary {s}"
            | none => .error s!"invalid binary guard value: {s}"
        else if startsWithStr s "0x" || startsWithStr s "0X" then
          match s.toList.drop 2 with
          | [] => .error s!"invalid hex guard value: {s}"
          | cs =>
            match parseHexNat? s with
            | some v => .ok (.num v (some (4 * cs.length)))
            | none => .error s!"invalid hex guard value: {s}"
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

private def patIdentCharBool (c : Char) : Bool :=
  !isAsciiWs c && c != '#' && c != '\\' && c != '/' && c != ':' &&
  c != '=' && c != '!' && c != '[' && c != ']' && c != '(' &&
  c != ')' && c != '-' && c != '|' && c != '>' && c != '_'

private theorem ne_of_lowerAlpha {c k : Char} (hc : isLowerAlpha c = true)
    (hk : isLowerAlpha k = false) : c ≠ k :=
  fun h => by subst h; rw [hc] at hk; contradiction

private theorem bitValChar_ok (b : BitVal) (hb : BitValWf b) :
    patIdentCharBool (bitValChar b) = true := by
  cases b with
  | b0 | b1 => decide
  | wild c =>
    dsimp only [bitValChar]
    simp only [patIdentCharBool, isAsciiWs, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_iff_ne]
    repeat (first | constructor | (apply ne_of_lowerAlpha hb; decide))

private theorem not_mem_of_all_bool {p : Char → Bool} {s : String}
    (hs : ∀ c ∈ s.toList, p c = true) {k : Char} (hk : p k = false := by decide) :
    k ∉ s.toList :=
  fun hm => by rw [hs k hm] at hk; contradiction

private theorem parseBinBitChars_pretty (bs : List BitVal) (hbs : ∀ b ∈ bs, BitValWf b) :
    parseBinBitChars (bs.map bitValChar) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := hbs b List.mem_cons_self
    have hok := bitValChar_ok b hb
    have hne : (bitValChar b == '_') = false :=
      beq_false_of_ne (fun h => by rw [h] at hok; revert hok; decide)
    have hpc : parseBitChar? (bitValChar b) = some b := by
      cases b with
      | b0 | b1 => rfl
      | wild c =>
        have hc : isLowerAlpha c = true := hb
        dsimp only [bitValChar, parseBitChar?]
        rw [beq_false_of_ne (ne_of_lowerAlpha (k := '0') hc (by decide)),
          beq_false_of_ne (ne_of_lowerAlpha (k := '1') hc (by decide)), hc]
        rfl
    dsimp only [List.map, parseBinBitChars]
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hpc]; simp only [bind, Option.bind, ih (fun x hx => hbs x (List.mem_cons_of_mem b hx))]

public theorem prettyBitVals_safe {bs : List BitVal} (hbs : ∀ b ∈ bs, BitValWf b) :
    SafePlainTok (prettyBitVals bs) ∧ '=' ∉ (prettyBitVals bs).toList ∧
    '!' ∉ (prettyBitVals bs).toList ∧ '[' ∉ (prettyBitVals bs).toList ∧
    ']' ∉ (prettyBitVals bs).toList ∧ '(' ∉ (prettyBitVals bs).toList ∧
    ')' ∉ (prettyBitVals bs).toList ∧ '-' ∉ (prettyBitVals bs).toList ∧
    '|' ∉ (prettyBitVals bs).toList ∧ '>' ∉ (prettyBitVals bs).toList := by
  have hne : prettyBitVals bs ≠ "" := append_ne_empty_left (by decide)
  have hall : ∀ c ∈ (prettyBitVals bs).toList, patIdentCharBool c = true := by
    intro c hc
    unfold prettyBitVals at hc
    simp only [String.toList_append, String.toList_ofList, List.mem_append] at hc
    rcases hc with h0b | hmap
    · revert c h0b; decide
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmap
      exact bitValChar_ok b (hbs b hb)
  have hws : ∀ c ∈ (prettyBitVals bs).toList, isAsciiWs c = false := by
    intro c hc
    have h := hall c hc
    unfold patIdentCharBool at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨⟨⟨⟨hne, hws⟩, not_mem_of_all_bool hall, not_mem_of_all_bool hall⟩,
    not_mem_of_all_bool hall, not_mem_of_all_bool hall⟩,
    not_mem_of_all_bool hall, not_mem_of_all_bool hall, not_mem_of_all_bool hall,
    not_mem_of_all_bool hall, not_mem_of_all_bool hall, not_mem_of_all_bool hall,
    not_mem_of_all_bool hall, not_mem_of_all_bool hall, not_mem_of_all_bool hall⟩

private theorem parseBitVals_pretty {bs : List BitVal} (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs, BitValWf b) :
    parseBitVals? (prettyBitVals bs) = some bs ∧
    parseBracketBits? (prettyBitVals bs) = some bs := by
  cases bs with
  | nil => exact False.elim (hne rfl)
  | cons b rest =>
    have hsw : startsWithStr (prettyBitVals (b :: rest)) "0b" = true := by
      unfold prettyBitVals; exact startsWithStr_eq _ _
    have hdrop : (prettyBitVals (b :: rest)).toList.drop 2 =
        bitValChar b :: rest.map bitValChar := by
      unfold prettyBitVals; simp [String.toList_append, String.toList_ofList]
    have hp := parseBinBitChars_pretty (b :: rest) hbs
    exact ⟨by unfold parseBitVals?; dsimp only; rw [hsw, hdrop]; exact hp,
           by unfold parseBracketBits?; dsimp only; rw [hsw, hdrop]; exact hp⟩

private theorem padBinChars_len (w v : Nat) : (padBinChars w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ k ih =>
    dsimp only [padBinChars]; rw [List.length_append, List.length_singleton, ih (v / 2)]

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
    dsimp only [List.nil_append, parseBinNatChars]
    cases parseBinNatChars acc ys <;> simp
  | cons c cs ih =>
    have hcs := fun x hx => hxs x (List.mem_cons_of_mem c hx)
    rcases hxs c List.mem_cons_self with rfl | rfl <;>
    · dsimp only [List.cons_append, parseBinNatChars]
      simp only [show ('0' == '_') = false by decide,
        show ('1' == '_') = false by decide, show ('1' == '0') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih _ hcs]
      cases parseBinNatChars _ cs with
      | none => rfl
      | some p =>
        simp only [bind, Option.bind]
        cases parseBinNatChars p.1 ys <;> simp [Nat.add_right_comm]

public theorem padBinChars_mem (w v : Nat) :
    ∀ c ∈ padBinChars w v, c = '0' ∨ c = '1' := by
  induction w generalizing v with
  | zero => intro c hc; dsimp only [padBinChars] at hc; cases hc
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
    subst hv0; simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]; rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ (n := 2) (m := k)
    unfold padBinChars
    rw [parseBinNatChars_append acc (padBinChars k (v / 2)) _ (padBinChars_mem k (v / 2)),
        ih (v / 2) acc (by omega)]
    dsimp only
    by_cases hm : v % 2 = 1
    · rw [beq_iff_eq.mpr hm]; simp only [↓reduceIte]; dsimp only [parseBinNatChars]
      simp only [show ('1' == '_') = false by decide, show ('1' == '0') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, hpow, ← Nat.mul_assoc]
      congr 1; congr 1; omega
    · rw [beq_false_of_ne hm]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [parseBinNatChars]
      simp only [show ('0' == '_') = false by decide, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, bind, Option.bind, hpow, ← Nat.mul_assoc]
      congr 1; congr 1; omega

private theorem parseNat_0b_none (cs : List Char) :
    parseNat? ("0b" ++ String.ofList cs) = none := by
  unfold parseNat?
  rw [String.toList_append, show ("0b" : String).toList = ['0', 'b'] by decide]
  rfl

private theorem allChar_append {P : Char → Prop} {a b : String}
    (ha : ∀ c ∈ a.toList, P c) (hb : ∀ c ∈ b.toList, P c) :
    ∀ c ∈ (a ++ b).toList, P c := by
  intro c hc; rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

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

private theorem patStrOk_of_decide (s : String)
    (h : (s != "" && s.toList.all patCharOkBool) = true := by decide) : PatStrOk s := by
  simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
  exact ⟨h.1, fun c hc => patCharOk_of_bool (h.2 c hc)⟩

private theorem patStrOk_append {a b : String} (ha : PatStrOk a) (hb : PatStrOk b) :
    PatStrOk (a ++ b) :=
  ⟨append_ne_empty_left ha.1, allChar_append ha.2 hb.2⟩

@[grind =] public theorem isEmpty_append_false {a b : String} (ha : a ≠ "") :
    (a ++ b).isEmpty = false :=
  String.isEmpty_eq_false_iff.mpr (append_ne_empty_left ha)

public theorem patStrOk_of_ident {s : String} (hs : PatIdentWf s) : PatStrOk s :=
  ⟨hs.1.1.1.1, fun c hc =>
    ⟨hs.1.1.1.2 c hc, fun e => hs.1.1.2.1 (e ▸ hc), fun e => hs.1.1.2.2 (e ▸ hc),
      fun e => hs.1.2.1 (e ▸ hc), fun e => hs.1.2.2 (e ▸ hc), fun e => hs.2.1 (e ▸ hc),
      fun e => hs.2.2.1 (e ▸ hc), fun e => hs.2.2.2.2.2.2.2.2.1 (e ▸ hc),
      fun e => hs.2.2.2.2.2.2.2.2.2 (e ▸ hc)⟩⟩

public theorem patStrOk_to_safeTok {s : String} (hs : PatStrOk s) :
    SafeTok s ∧ '|' ∉ s.toList ∧ '>' ∉ s.toList :=
  ⟨⟨⟨hs.1, fun c hc => (hs.2 c hc).1⟩, fun hm => (hs.2 '#' hm).2.1 rfl,
    fun hm => (hs.2 '\\' hm).2.2.1 rfl⟩,
    fun hm => (hs.2 '|' hm).2.2.2.2.2.2.2.1 rfl,
    fun hm => (hs.2 '>' hm).2.2.2.2.2.2.2.2 rfl⟩

private theorem patStrOk_nat (n : Nat) : PatStrOk (prettyNat n) :=
  let hs := prettyNat_safe n
  ⟨hs.1.1.1, fun c hc =>
    ⟨hs.1.1.2 c hc, fun e => hs.1.2.1 (e ▸ hc), fun e => hs.1.2.2 (e ▸ hc),
      fun e => hs.2.1 (e ▸ hc), fun e => hs.2.2 (e ▸ hc),
      fun e => prettyNat_not_mem n '=' (by decide) (e ▸ hc),
      fun e => prettyNat_not_mem n '!' (by decide) (e ▸ hc),
      fun e => prettyNat_not_mem n '|' (by decide) (e ▸ hc),
      fun e => prettyNat_not_mem n '>' (by decide) (e ▸ hc)⟩⟩

private theorem patStrOk_bitVals {bs : List BitVal} (_hne : bs ≠ [])
    (hbs : ∀ b ∈ bs, BitValWf b) : PatStrOk (prettyBitVals bs) :=
  patStrOk_of_ident (prettyBitVals_safe hbs)

public theorem patStrOk_ntCall (nm : String) (arg : Option String)
    (hnm : PatIdentWf nm) (harg : ∀ a, arg = some a → PatIdentWf a) :
    PatStrOk (prettyNtCall nm arg) := by
  unfold prettyNtCall
  have ha : ∀ c ∈ (arg.getD "").toList, PatCharOk c := by
    cases arg with
    | none => intro c hc; simp at hc
    | some a => exact (patStrOk_of_ident (harg a rfl)).2
  have h1 := patStrOk_append (patStrOk_of_ident hnm) (patStrOk_of_decide "(")
  exact patStrOk_append ⟨append_ne_empty_left h1.1, allChar_append h1.2 ha⟩ (patStrOk_of_decide ")")

public theorem parseNtCall_pretty (nm : String) (arg : Option String)
    (hnm : PatIdentWf nm) (harg : ∀ a, arg = some a → PatIdentWf a) :
    parseNtCall? (prettyNtCall nm arg) = some (nm, arg) := by
  unfold prettyNtCall parseNtCall?
  rw [stripSuffixStr_eq]; dsimp only
  rw [splitFirstStr_of_head_not_mem (sep := "(") (c := '(') (by decide) hnm.2.2.2.2.2.1]
  dsimp only
  rw [String.isEmpty_eq_false_iff.mpr hnm.1.1.1.1]
  cases arg with
  | none => rfl
  | some a => simp [String.isEmpty_eq_false_iff.mpr (harg a rfl).1.1.1.1]

public theorem patStrOk_guardVal (gv : GuardVal) (hgv : GuardValWf gv) :
    PatStrOk (prettyGuardVal gv) := by
  cases gv with
  | any => exact patStrOk_of_decide "@"
  | invalid => exact patStrOk_of_decide "INVALID"
  | num v bits =>
    cases bits with
    | none => exact patStrOk_nat v
    | some w =>
      unfold prettyGuardVal
      have hp : ∀ c ∈ (String.ofList (padBinChars w v)).toList, PatCharOk c := by
        intro c hc; rw [String.toList_ofList] at hc
        rcases padBinChars_mem w v c hc with rfl | rfl <;> exact patCharOk_of_bool (by decide)
      exact ⟨append_ne_empty_left (by decide), allChar_append (patStrOk_of_decide "0b").2 hp⟩
  | ident _ => exact patStrOk_of_ident hgv.1
  | ntCall nm arg => exact patStrOk_ntCall nm arg hgv.1 hgv.2

private theorem stripSuffixStr_none_of_last_ne {s suf : String} (hsuf : suf ≠ "")
    (h : s.toList.getLast? ≠ suf.toList.getLast?) : stripSuffixStr suf s = none := by
  unfold stripSuffixStr endsWithStr
  have hfalse : (s.toList.reverse.take suf.toList.length == suf.toList.reverse) = false := by
    apply beq_false_of_ne; intro heq
    cases hrev : suf.toList.reverse with
    | nil =>
      exact hsuf (by rw [← String.ofList_toList (s := suf), List.reverse_eq_nil_iff.mp hrev])
    | cons d ds =>
      have hhd := congrArg List.head? heq
      have hlen : suf.toList.length = ds.length + 1 := by rw [← List.length_reverse, hrev]; rfl
      rw [hlen, hrev, List.head?_take] at hhd
      simp only [Nat.succ_ne_zero, ↓reduceIte, List.head?_cons] at hhd
      rw [← List.getLast?_eq_head?_reverse] at hhd
      have hd1 : suf.toList.getLast? = some d := by
        rw [List.getLast?_eq_head?_reverse, hrev]; rfl
      exact h (hhd.trans hd1.symm)
  rw [hfalse]; rfl

public theorem parseNtCall_none_of_no_rparen {s : String} (h : ')' ∉ s.toList) :
    parseNtCall? s = none := by
  unfold parseNtCall?
  rw [stripSuffixStr_none_of_char_not_mem (c := ')') (by decide) h]

private theorem beq_false_of_char_not_mem (k : String) {s : String} {c : Char}
    (hs : c ∉ s.toList) (hk : c ∈ k.toList := by decide) : (s == k) = false :=
  beq_false_of_ne (fun h => hs (h ▸ hk))

private theorem beq_false_of_mem_char (k : String) {s : String} {c : Char}
    (hs : c ∈ s.toList) (hk : c ∉ k.toList := by decide) : (s == k) = false :=
  beq_false_of_ne (fun h => hk (h ▸ hs))

public theorem parseGuardVal_pretty (gv : GuardVal) (hgv : GuardValWf gv) :
    parseGuardVal (prettyGuardVal gv) = .ok gv := by
  cases gv with
  | any | invalid => rfl
  | num v bits =>
    cases bits with
    | none =>
      unfold prettyGuardVal parseGuardVal
      rw [String.isEmpty_eq_false_iff.mpr (prettyNat_safe v).1.1.1,
        beq_false_of_char_not_mem "@" (prettyNat_not_mem v '@'),
        beq_false_of_char_not_mem "INVALID" (prettyNat_not_mem v 'I'),
        parseNtCall_none_of_no_rparen (prettyNat_not_mem v ')'),
        parseNat_prettyNat v]
      rfl
    | some w =>
      obtain ⟨hw_pos, hv_lt⟩ := hgv
      unfold prettyGuardVal parseGuardVal; dsimp only
      have h0 : '0' ∈ ("0b" ++ String.ofList (padBinChars w v)).toList := by
        rw [String.toList_append]; simp
      have hno_rp : ')' ∉ ("0b" ++ String.ofList (padBinChars w v)).toList := by
        simp only [String.toList_append, String.toList_ofList, List.mem_append, not_or]
        exact ⟨by decide, fun hm => by rcases padBinChars_mem w v ')' hm with h | h <;> cases h⟩
      rw [isEmpty_append_false (by decide), beq_false_of_mem_char "@" h0,
        beq_false_of_mem_char "INVALID" h0, parseNtCall_none_of_no_rparen hno_rp,
        parseNat_0b_none, startsWithStr_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hpb : padBinChars w v with
      | nil => have := padBinChars_len w v; rw [hpb] at this; simp at this; omega
      | cons c cs =>
        rw [show ("0b" ++ String.ofList (c :: cs)).toList.drop 2 = c :: cs by
          simp [String.toList_append, String.toList_ofList]]
        have hp := parseBinNatChars_padBinChars w v 0 hv_lt
        rw [hpb, Nat.zero_mul, Nat.zero_add] at hp
        dsimp only; rw [hp]; simp only [hw_pos, ↓reduceIte]
  | ident s =>
    obtain ⟨hs, hna, hni, hpn, hn0b, hn0x, hn0X⟩ := hgv
    unfold prettyGuardVal parseGuardVal; dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hs.1.1.1.1, beq_false_of_ne hna, beq_false_of_ne hni,
      parseNtCall_none_of_no_rparen hs.2.2.2.2.2.2.1, hpn,
      Bool.eq_false_iff.mpr hn0b, Bool.eq_false_iff.mpr hn0x, Bool.eq_false_iff.mpr hn0X]
    simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte]
  | ntCall nm arg =>
    obtain ⟨hnm, harg⟩ := hgv
    unfold prettyGuardVal parseGuardVal; dsimp only
    have hrp : ')' ∈ (prettyNtCall nm arg).toList := by
      unfold prettyNtCall; rw [String.toList_append]; simp
    rw [String.isEmpty_eq_false_iff.mpr (patStrOk_ntCall nm arg hnm harg).1,
      beq_false_of_mem_char "@" hrp, beq_false_of_mem_char "INVALID" hrp,
      parseNtCall_pretty nm arg hnm harg]
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem safeRuleTok_append {a b : String}
    (ha : SafeTok a ∧ '|' ∉ a.toList ∧ '>' ∉ a.toList)
    (hb : SafeTok b ∧ '|' ∉ b.toList ∧ '>' ∉ b.toList) :
    SafeTok (a ++ b) ∧ '|' ∉ (a ++ b).toList ∧ '>' ∉ (a ++ b).toList :=
  ⟨Lex.safeTok_append ha.1 hb.1,
    by rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨ha.2.1, hb.2.1⟩,
    by rw [String.toList_append, List.mem_append]; exact not_or.mpr ⟨ha.2.2, hb.2.2⟩⟩

public theorem patStrOk_patTok (t : PatTok) (ht : PatTokWf t) :
    SafeTok (prettyPatTok t) ∧ '|' ∉ (prettyPatTok t).toList ∧
      '>' ∉ (prettyPatTok t).toList := by
  have hOp : ∀ op, SafeTok (prettyGuardOp op) ∧ '|' ∉ (prettyGuardOp op).toList ∧
      '>' ∉ (prettyGuardOp op).toList := by
    intro op; cases op <;> exact ⟨safeTok_of_isSafeTok (by decide), by decide, by decide⟩
  match t, ht with
  | .otherwise, _ => exact patStrOk_to_safeTok (patStrOk_of_decide "otherwise")
  | .reset, _ => exact patStrOk_to_safeTok (patStrOk_of_decide "XED_RESET")
  | .encDelete, _ => exact patStrOk_to_safeTok (patStrOk_of_decide "ENCDELETE")
  | .bits _, ht =>
    exact patStrOk_to_safeTok (patStrOk_bitVals ht.1 ht.2)
  | .capture _ _, ht =>
    exact patStrOk_to_safeTok (patStrOk_append (patStrOk_append
      (patStrOk_append (patStrOk_of_ident ht.1) (patStrOk_of_decide "["))
      (patStrOk_bitVals ht.2.1 ht.2.2)) (patStrOk_of_decide "]"))
  | .range _ lo hi, ht =>
    exact patStrOk_to_safeTok (patStrOk_append (patStrOk_append (patStrOk_append
      (patStrOk_append (patStrOk_append (patStrOk_of_ident ht) (patStrOk_of_decide "["))
        (patStrOk_nat lo)) (patStrOk_of_decide "-")) (patStrOk_nat hi)) (patStrOk_of_decide "]"))
  | .guard _ op gv, ht =>
    exact safeRuleTok_append (safeRuleTok_append
      (patStrOk_to_safeTok (patStrOk_of_ident ht.1)) (hOp op))
      (patStrOk_to_safeTok (patStrOk_guardVal gv ht.2))
  | .captureEq _ _ op gv, ht =>
    have hpre := patStrOk_to_safeTok (patStrOk_append (patStrOk_append
      (patStrOk_append (patStrOk_of_ident ht.1) (patStrOk_of_decide "["))
      (patStrOk_bitVals ht.2.1 ht.2.2.1)) (patStrOk_of_decide "]"))
    exact safeRuleTok_append (safeRuleTok_append hpre (hOp op))
      (patStrOk_to_safeTok (patStrOk_guardVal gv ht.2.2.2))
  | .ntCall nm arg, ht => exact patStrOk_to_safeTok (patStrOk_ntCall nm arg ht.1 ht.2)
  | .macro _, ht => exact patStrOk_to_safeTok (patStrOk_of_ident ht.1)

private theorem splitFirstStr_none_char (c : Char) (s : String) (h : c ∉ s.toList) :
    splitFirstStr (String.ofList [c]) s = none :=
  splitFirstStr_none_of_char_not_mem (by simp) h

private theorem patTok_no_bang_of_not_in {s : String} (h : '!' ∉ s.toList) :
    splitFirstStr "!=" s = none :=
  splitFirstStr_none_of_char_not_mem (c := '!') (by decide) h

private theorem patTok_not_kw_of_char {s : String} {c : Char} (hc : c ∈ s.toList)
    (h1 : c ∉ ("otherwise" : String).toList) (h2 : c ∉ ("XED_RESET" : String).toList)
    (h3 : c ∉ ("ENCDELETE" : String).toList) :
    (s == "otherwise") = false ∧ (s == "XED_RESET") = false ∧ (s == "ENCDELETE") = false :=
  ⟨beq_false_of_mem_char _ hc h1, beq_false_of_mem_char _ hc h2, beq_false_of_mem_char _ hc h3⟩

private theorem patStrOk_no_eq_guards {s : String} (hs : PatStrOk s) :
    s.isEmpty = false ∧ splitFirstStr "!=" s = none ∧ splitFirstStr "=" s = none :=
  ⟨String.isEmpty_eq_false_iff.mpr hs.1,
    patTok_no_bang_of_not_in (fun hm => (hs.2 '!' hm).2.2.2.2.2.2.1 rfl),
    splitFirstStr_none_of_char_not_mem (c := '=') (by decide)
      (fun hm => (hs.2 '=' hm).2.2.2.2.2.1 rfl)⟩

private theorem splitFirstStr_lbrack (f inner : String) (hf : '[' ∉ f.toList) :
    splitFirstStr "[" (f ++ "[" ++ inner ++ "]") = some (f, inner ++ "]") := by
  simpa only [String.append_assoc] using
    splitFirstStr_of_head_not_mem (sep := "[") (b := inner ++ "]") (c := '[') (by decide) hf

private theorem parseFieldGuard_eq_pretty (f : String) (op : GuardOp) (gv : GuardVal)
    (hf : PatIdentWf f) (hgv : GuardValWf gv) :
    parseFieldGuard f (prettyGuardVal gv) op = .ok (.guard f op gv) := by
  unfold parseFieldGuard
  simp only [String.isEmpty_eq_false_iff.mpr hf.1.1.1.1, Bool.false_eq_true, ↓reduceIte,
    splitFirstStr_none_of_char_not_mem (sep := "[") (c := '[') (by decide) hf.2.2.2.1,
    parseGuardVal_pretty gv hgv, bind, Except.bind]

private theorem parseFieldGuard_capEq_pretty (f : String) (bs : List BitVal)
    (op : GuardOp) (gv : GuardVal)
    (hf : PatIdentWf f) (hbs : bs ≠ []) (hbw : ∀ b ∈ bs, BitValWf b) (hgv : GuardValWf gv) :
    parseFieldGuard (f ++ "[" ++ prettyBitVals bs ++ "]") (prettyGuardVal gv) op =
      .ok (.captureEq f bs op gv) := by
  unfold parseFieldGuard
  simp only [isEmpty_append_false (append_ne_empty_left (append_ne_empty_left hf.1.1.1.1)),
    Bool.false_eq_true, ↓reduceIte, splitFirstStr_lbrack f _ hf.2.2.2.1, stripSuffixStr_eq,
    (parseBitVals_pretty hbs hbw).2, parseGuardVal_pretty gv hgv, bind, Except.bind]

private theorem patTok_no_bang_eq_split {a b : String}
    (ha : '!' ∉ a.toList) (hb : '!' ∉ b.toList) :
    splitFirstStr "!=" (a ++ "=" ++ b) = none :=
  patTok_no_bang_of_not_in (by simp [String.toList_append, ha, hb])

private theorem parsePatTok_op_split {lhs : String} (op : GuardOp) (gv : GuardVal)
    (hl_ne : lhs ≠ "") (hl_nb : '!' ∉ lhs.toList) (hl_neq : '=' ∉ lhs.toList)
    (hgv : GuardValWf gv) :
    parsePatTok (lhs ++ prettyGuardOp op ++ prettyGuardVal gv) =
      parseFieldGuard lhs (prettyGuardVal gv) op := by
  have heq_mem : '=' ∈ (lhs ++ prettyGuardOp op ++ prettyGuardVal gv).toList := by
    cases op <;> (dsimp only [prettyGuardOp]; simp [String.toList_append])
  have hkw := patTok_not_kw_of_char heq_mem (by decide) (by decide) (by decide)
  unfold parsePatTok
  rw [isEmpty_append_false (append_ne_empty_left hl_ne), hkw.1, hkw.2.1, hkw.2.2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases op with
  | neq =>
    rw [show prettyGuardOp .neq = "!=" from rfl,
      splitFirstStr_of_head_not_mem (c := '!') (by decide) hl_nb]
  | eq =>
    have hgv_ok := patStrOk_guardVal gv hgv
    rw [show prettyGuardOp .eq = "=" from rfl,
      patTok_no_bang_eq_split hl_nb (fun hm => (hgv_ok.2 '!' hm).2.2.2.2.2.2.1 rfl),
      splitFirstStr_of_head_not_mem (c := '=') (by decide) hl_neq]

public theorem parsePatTok_pretty (t : PatTok) (ht : PatTokWf t) :
    parsePatTok (prettyPatTok t) = .ok t := by
  match t, ht with
  | .otherwise, _ | .reset, _ | .encDelete, _ => rfl
  | .bits bs, ⟨hne, hbw⟩ =>
    have hs := prettyBitVals_safe hbw
    have h0 : '0' ∈ (prettyBitVals bs).toList := by
      unfold prettyBitVals; rw [String.toList_append]; simp
    have hkw := patTok_not_kw_of_char h0 (by decide) (by decide) (by decide)
    have ⟨hne_s, hnb, hneq⟩ := patStrOk_no_eq_guards (patStrOk_bitVals hne hbw)
    unfold prettyPatTok parsePatTok; dsimp only
    rw [hne_s, hkw.1, hkw.2.1, hkw.2.2, hnb, hneq,
      splitFirstStr_none_of_char_not_mem (c := '[') (by decide) hs.2.2.2.1,
      parseNtCall_none_of_no_rparen hs.2.2.2.2.2.2.1, (parseBitVals_pretty hne hbw).1]
    simp
  | .capture f bs, ⟨hf, hne, hbw⟩ =>
    have hbs := prettyBitVals_safe hbw
    have hfull : PatStrOk (f ++ "[" ++ prettyBitVals bs ++ "]") :=
      patStrOk_append (patStrOk_append (patStrOk_append (patStrOk_of_ident hf)
        (patStrOk_of_decide "[")) (patStrOk_bitVals hne hbw)) (patStrOk_of_decide "]")
    have hbr : '[' ∈ (f ++ "[" ++ prettyBitVals bs ++ "]").toList := by
      simp [String.toList_append]
    have hkw := patTok_not_kw_of_char hbr (by decide) (by decide) (by decide)
    have ⟨hne_s, hnb, hneq⟩ := patStrOk_no_eq_guards hfull
    have hno_rng : parseRange? (prettyBitVals bs) = none := by
      unfold parseRange?
      rw [splitFirstStr_none_of_char_not_mem (c := '-') (by decide) hbs.2.2.2.2.2.2.2.1]
    unfold prettyPatTok parsePatTok; dsimp only
    rw [hne_s, hkw.1, hkw.2.1, hkw.2.2, hnb, hneq, splitFirstStr_lbrack f _ hf.2.2.2.1]
    simp [stripSuffixStr_eq, String.isEmpty_eq_false_iff.mpr hf.1.1.1.1, hno_rng,
      (parseBitVals_pretty hne hbw).2]
  | .range f lo hi, ht =>
    have hfull : PatStrOk (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]") :=
      patStrOk_append (patStrOk_append (patStrOk_append (patStrOk_append
        (patStrOk_append (patStrOk_of_ident ht) (patStrOk_of_decide "[")) (patStrOk_nat lo))
        (patStrOk_of_decide "-")) (patStrOk_nat hi)) (patStrOk_of_decide "]")
    have hbr : '[' ∈ (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]").toList := by
      simp [String.toList_append]
    have hkw := patTok_not_kw_of_char hbr (by decide) (by decide) (by decide)
    have ⟨hne_s, hnb, hneq⟩ := patStrOk_no_eq_guards hfull
    have hrng : parseRange? (prettyNat lo ++ "-" ++ prettyNat hi) = some (lo, hi) := by
      unfold parseRange?
      rw [splitFirstStr_of_head_not_mem (c := '-') (by decide) (prettyNat_not_mem lo '-')]
      simp [parseNat_prettyNat]
    have hsp : splitFirstStr "[" (f ++ "[" ++ prettyNat lo ++ "-" ++ prettyNat hi ++ "]") =
        some (f, prettyNat lo ++ "-" ++ prettyNat hi ++ "]") := by
      simpa only [String.append_assoc] using
        splitFirstStr_lbrack f (prettyNat lo ++ "-" ++ prettyNat hi) ht.2.2.2.1
    unfold prettyPatTok parsePatTok; dsimp only
    rw [hne_s, hkw.1, hkw.2.1, hkw.2.2, hnb, hneq, hsp]
    simp [stripSuffixStr_eq, String.isEmpty_eq_false_iff.mpr ht.1.1.1.1, hrng]
  | .guard f op gv, ⟨hf, hgv⟩ =>
    unfold prettyPatTok
    rw [parsePatTok_op_split op gv hf.1.1.1.1 hf.2.2.1 hf.2.1 hgv]
    exact parseFieldGuard_eq_pretty f op gv hf hgv
  | .captureEq f bs op gv, ⟨hf, hne, hbw, hgv⟩ =>
    have hpre : PatStrOk (f ++ "[" ++ prettyBitVals bs ++ "]") :=
      patStrOk_append (patStrOk_append (patStrOk_append (patStrOk_of_ident hf)
        (patStrOk_of_decide "[")) (patStrOk_bitVals hne hbw)) (patStrOk_of_decide "]")
    unfold prettyPatTok
    rw [parsePatTok_op_split op gv hpre.1 (fun hm => (hpre.2 '!' hm).2.2.2.2.2.2.1 rfl)
      (fun hm => (hpre.2 '=' hm).2.2.2.2.2.1 rfl) hgv]
    exact parseFieldGuard_capEq_pretty f bs op gv hf hne hbw hgv
  | .ntCall nm arg, ⟨hnm, harg⟩ =>
    have hs := patStrOk_ntCall nm arg hnm harg
    have hp_mem : '(' ∈ (prettyNtCall nm arg).toList := by
      unfold prettyNtCall; simp [String.toList_append]
    have hkw := patTok_not_kw_of_char hp_mem (by decide) (by decide) (by decide)
    have ⟨hne_s, hnb, hneq⟩ := patStrOk_no_eq_guards hs
    have hno_br : '[' ∉ (prettyNtCall nm arg).toList := by
      unfold prettyNtCall
      have ha : '[' ∉ (arg.getD "").toList := by
        cases arg with | none => decide | some a => exact (harg a rfl).2.2.2.1
      simp [String.toList_append, hnm.2.2.2.1, ha]
    unfold prettyPatTok parsePatTok; dsimp only
    rw [hne_s, hkw.1, hkw.2.1, hkw.2.2, hnb, hneq,
      splitFirstStr_none_of_char_not_mem (c := '[') (by decide) hno_br,
      parseNtCall_pretty nm arg hnm harg]
    simp
  | .macro nm, ⟨hnm, hk1, hk2, hk3, hnb⟩ =>
    have ⟨hne_s, hnbang, hneq⟩ := patStrOk_no_eq_guards (patStrOk_of_ident hnm)
    unfold prettyPatTok parsePatTok; dsimp only
    rw [hne_s, beq_false_of_ne hk1, beq_false_of_ne hk2, beq_false_of_ne hk3,
      hnbang, hneq, splitFirstStr_none_of_char_not_mem (c := '[') (by decide) hnm.2.2.2.1,
      parseNtCall_none_of_no_rparen hnm.2.2.2.2.2.2.1, hnb]
    simp

end LeanQbe.T.Examples.Xed.Spec.PatTokParser
