/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec

namespace LeanQbe.T.Examples.Codecs

@[expose] public section

/-- Sentinel 64-bit unsigned error code returned by zero-alloc JSON scanning primitives. -/
def jsonErrU64 : UInt64 := 0xffffffffffffffff

/-- Parser mode constants shared between the Lean spec and Extended C0 engine. -/
def jsonModeVal : Nat := 0
def jsonModeAfter : Nat := 1
def jsonModeObjKey : Nat := 2

/-- Frame kind tags stored 1 byte per nesting level in the caller workspace. -/
def jsonFrmArr : UInt8 := 0
def jsonFrmObj : UInt8 := 1

/-- Root JSON value kind tags reported by `json_scan_stats`. -/
def jsonKindNull : Nat := 1
def jsonKindBool : Nat := 2
def jsonKindNum : Nat := 3
def jsonKindStr : Nat := 4
def jsonKindArr : Nat := 5
def jsonKindObj : Nat := 6

/-- Extract byte slice `bs[lo .. hi)`. -/
def jsonSliceRange (bs : List UInt8) (lo hi : Nat) : List UInt8 :=
  (bs.drop lo).take (hi - lo)

/-- RFC 8259 §2 insignificant JSON whitespace: SP, HTAB, LF, CR (`0x20, 0x09, 0x0A, 0x0D`). -/
def isJsonWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d

/-- ASCII decimal digit `'0'..'9'`. -/
def isAsciiDigit (b : UInt8) : Bool :=
  0x30 ≤ b && b ≤ 0x39

/-- ASCII hexadecimal digit `'0'..'9'`, `'A'..'F'`, `'a'..'f'`. -/
def isAsciiHex (b : UInt8) : Bool :=
  isAsciiDigit b || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66)

/-- RFC 8259 §7 single-character JSON escapes after `\`: `" \ / b f n r t`. -/
def isJsonSimpleEsc (b : UInt8) : Bool :=
  b == 0x22 || b == 0x5c || b == 0x2f || b == 0x62 ||
  b == 0x66 || b == 0x6e || b == 0x72 || b == 0x74

/-- Advance `pos` past contiguous bytes satisfying `pred`, bounded by `fuel`. -/
def jsonSkipWhileLoop (pred : UInt8 → Bool) (bs : List UInt8) : Nat → Nat → Nat
  | 0, pos => pos
  | fuel + 1, pos =>
      if h : pos < bs.length then
        if pred bs[pos] then jsonSkipWhileLoop pred bs fuel (pos + 1) else pos
      else pos

/-- Advance `pos` past contiguous RFC 8259 whitespace bytes in `bs`. -/
def jsonSkipWsAt (bs : List UInt8) (pos : Nat) : Nat :=
  jsonSkipWhileLoop isJsonWs bs (bs.length - pos) pos

/-- Advance `pos` past 0 or more ASCII digits `'0'..'9'`. -/
def jsonSkipDigitsAt (bs : List UInt8) (pos : Nat) : Nat :=
  jsonSkipWhileLoop isAsciiDigit bs (bs.length - pos) pos

/-- Scan optional fractional `[ '.' 1*DIGIT ]` part of a JSON number. -/
def jsonScanFracAt (bs : List UInt8) (p2 : Nat) : Option Nat :=
  if hf : p2 < bs.length then
    if bs[p2] == 0x2e then
      if h3 : p2 + 1 < bs.length then
        if isAsciiDigit bs[p2 + 1] then some (jsonSkipDigitsAt bs (p2 + 2)) else none
      else none
    else some p2
  else some p2

/-- First exponent digit position after `'e'`/`'E'` at `p3` and optional `'+'`/`'-'`. -/
def jsonExpDigitPos (bs : List UInt8) (p3 : Nat) : Nat :=
  if hs : p3 + 1 < bs.length then
    if bs[p3 + 1] == 0x2b || bs[p3 + 1] == 0x2d then p3 + 2 else p3 + 1
  else p3 + 1

/-- Scan optional exponent `[ [eE][+-]? 1*DIGIT ]` part of a JSON number. -/
def jsonScanExpAt (bs : List UInt8) (p3 : Nat) : Option Nat :=
  if he : p3 < bs.length then
    if bs[p3] == 0x65 || bs[p3] == 0x45 then
      if h5 : jsonExpDigitPos bs p3 < bs.length then
        if isAsciiDigit bs[jsonExpDigitPos bs p3] then
          some (jsonSkipDigitsAt bs (jsonExpDigitPos bs p3 + 1))
        else none
      else none
    else some p3
  else some p3

/-- Scan optional fractional and exponent tail of a JSON number. -/
def jsonScanNumberTail (bs : List UInt8) (p2 : Nat) : Option Nat :=
  match jsonScanFracAt bs p2 with
  | none => none
  | some p3 => jsonScanExpAt bs p3

/-- Start of integer digits after optional leading `'-'` at `pos`. -/
def jsonNumIntStart (bs : List UInt8) (pos : Nat) : Nat :=
  if h : pos < bs.length then
    if bs[pos] == 0x2d then pos + 1 else pos
  else pos

/-- Scan an RFC 8259 §6 JSON number starting at `pos`:
`[ '-' ] ( '0' | [1-9][0-9]* ) [ '.' [0-9]+ ] [ [eE] [+-]? [0-9]+ ]`.
Rejects leading zeroes (`00`, `01`, `-01`), bare signs, and trailing `.` / `e`. -/
def jsonScanNumberAt (bs : List UInt8) (pos : Nat) : Option Nat :=
  if h0 : pos < bs.length then
    if h1 : jsonNumIntStart bs pos < bs.length then
      if bs[jsonNumIntStart bs pos] == 0x30 then
        if h2 : jsonNumIntStart bs pos + 1 < bs.length then
          if isAsciiDigit bs[jsonNumIntStart bs pos + 1] then none
          else jsonScanNumberTail bs (jsonNumIntStart bs pos + 1)
        else jsonScanNumberTail bs (jsonNumIntStart bs pos + 1)
      else if 0x31 ≤ bs[jsonNumIntStart bs pos] && bs[jsonNumIntStart bs pos] ≤ 0x39 then
        jsonScanNumberTail bs (jsonSkipDigitsAt bs (jsonNumIntStart bs pos + 1))
      else none
    else none
  else none

/-- Scan a `\` escape sequence at `p` (where `bs[p] == 0x5c`) and pass continuation offset. -/
def jsonScanStrEscape (bs : List UInt8) (next : Nat → Option Nat) (p : Nat) : Option Nat :=
  if h1 : p + 1 < bs.length then
    if isJsonSimpleEsc bs[p + 1] then next (p + 2)
    else if bs[p + 1] == 0x75 then
      if h5 : p + 5 < bs.length then
        if isAsciiHex bs[p + 2] && isAsciiHex bs[p + 3] &&
           isAsciiHex bs[p + 4] && isAsciiHex bs[p + 5] then
          next (p + 6)
        else none
      else none
    else none
  else none

/-- Scan interior of a strict RFC 8259 + RFC 3629 UTF-8 JSON string after opening `"`,
bounded by `fuel`. -/
def jsonScanStrLoop (bs : List UInt8) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, p, state =>
      if h : p < bs.length then
        if state == 0 then
          if bs[p] == 0x22 then some (p + 1)
          else if bs[p] == 0x5c then
            jsonScanStrEscape bs (fun q => jsonScanStrLoop bs fuel q 0) p
          else if bs[p] < 0x20 then none
          else if utf8DfaStep 0 (utf8ByteClass bs[p]) == 1 then none
          else jsonScanStrLoop bs fuel (p + 1) (utf8DfaStep 0 (utf8ByteClass bs[p]))
        else
          if utf8DfaStep state (utf8ByteClass bs[p]) == 1 then none
          else jsonScanStrLoop bs fuel (p + 1) (utf8DfaStep state (utf8ByteClass bs[p]))
      else none

/-- Scan interior starting at `p` in DFA state `state` with full remaining byte budget. -/
def jsonScanStrAtPos (bs : List UInt8) (p state : Nat) : Option Nat :=
  jsonScanStrLoop bs (bs.length - p) p state

/-- Scan a complete strict UTF-8 JSON string beginning with `"` at `pos`. -/
def jsonScanStringAt (bs : List UInt8) (pos : Nat) : Option Nat :=
  if h : pos < bs.length then
    if bs[pos] == 0x22 then jsonScanStrAtPos bs (pos + 1) 0 else none
  else none

/-- Match literal ASCII byte sequence `pat` at `pos`. -/
def jsonMatchLit (bs pat : List UInt8) (pos : Nat) : Bool :=
  pos + pat.length ≤ bs.length && jsonSliceRange bs pos (pos + pat.length) == pat

/-- Parser state for bounded iterative RFC 8259 JSON scanner/validator. -/
structure JsonScanSt where
  pos : Nat
  mode : Nat
  stk : List UInt8
  valCount : Nat
  maxDepth : Nat
  rootKind : Nat
  done : Bool
  deriving DecidableEq, Repr

def jsonRecordVal (st : JsonScanSt) (kind : Nat) : Nat × Nat :=
  (st.valCount + 1, if st.rootKind == 0 then kind else st.rootKind)

def jsonPushFrame (maxCap : Nat) (st : JsonScanSt) (frm : UInt8) (nextPos : Nat)
    (nextMode kind : Nat) : Option JsonScanSt :=
  if st.stk.length < maxCap then
    let stk' := frm :: st.stk
    let md' := if stk'.length > st.maxDepth then stk'.length else st.maxDepth
    let (vc', rk') := jsonRecordVal st kind
    some ⟨nextPos, nextMode, stk', vc', md', rk', st.done⟩
  else none

def jsonFinishVal (st : JsonScanSt) (nextPos kind : Nat) (emptyCont : Bool) : JsonScanSt :=
  let (vc', rk') := jsonRecordVal st kind
  let md' :=
    if emptyCont && st.stk.length + 1 > st.maxDepth then st.stk.length + 1 else st.maxDepth
  ⟨nextPos, jsonModeAfter, st.stk, vc', md', rk', st.done⟩

/-- One step of the iterative RFC 8259 JSON parser/scanner. -/
def jsonStep (maxCap : Nat) (bs : List UInt8) (st : JsonScanSt) : Option JsonScanSt :=
  let p := jsonSkipWsAt bs st.pos
  if st.mode == jsonModeVal then
    if h : p < bs.length then
      let b := bs[p]
      if b == 0x7b then
        let p2 := jsonSkipWsAt bs (p + 1)
        if h2 : p2 < bs.length then
          if bs[p2] == 0x7d then some (jsonFinishVal st (p2 + 1) jsonKindObj true)
          else jsonPushFrame maxCap st jsonFrmObj p2 jsonModeObjKey jsonKindObj
        else none
      else if b == 0x5b then
        let p2 := jsonSkipWsAt bs (p + 1)
        if h2 : p2 < bs.length then
          if bs[p2] == 0x5d then some (jsonFinishVal st (p2 + 1) jsonKindArr true)
          else jsonPushFrame maxCap st jsonFrmArr p2 jsonModeVal jsonKindArr
        else none
      else if b == 0x22 then
        match jsonScanStringAt bs p with
        | none => none
        | some p2 => some (jsonFinishVal st p2 jsonKindStr false)
      else if b == 0x74 then
        if jsonMatchLit bs [0x74, 0x72, 0x75, 0x65] p then
          some (jsonFinishVal st (p + 4) jsonKindBool false)
        else none
      else if b == 0x66 then
        if jsonMatchLit bs [0x66, 0x61, 0x6c, 0x73, 0x65] p then
          some (jsonFinishVal st (p + 5) jsonKindBool false)
        else none
      else if b == 0x6e then
        if jsonMatchLit bs [0x6e, 0x75, 0x6c, 0x6c] p then
          some (jsonFinishVal st (p + 4) jsonKindNull false)
        else none
      else if b == 0x2d || isAsciiDigit b then
        match jsonScanNumberAt bs p with
        | none => none
        | some p2 => some (jsonFinishVal st p2 jsonKindNum false)
      else none
    else none
  else if st.mode == jsonModeAfter then
    match st.stk with
    | [] =>
        if p == bs.length then some { st with pos := p, done := true } else none
    | frm :: rest =>
        if h : p < bs.length then
          let b := bs[p]
          if frm == jsonFrmArr then
            if b == 0x5d then
              some { st with pos := p + 1, mode := jsonModeAfter, stk := rest }
            else if b == 0x2c then
              some { st with pos := p + 1, mode := jsonModeVal }
            else none
          else
            if b == 0x7d then
              some { st with pos := p + 1, mode := jsonModeAfter, stk := rest }
            else if b == 0x2c then
              some { st with pos := p + 1, mode := jsonModeObjKey }
            else none
        else none
  else
    match jsonScanStringAt bs p with
    | none => none
    | some p2 =>
        let p3 := jsonSkipWsAt bs p2
        if h3 : p3 < bs.length then
          if bs[p3] == 0x3a then
            some { st with pos := p3 + 1, mode := jsonModeVal }
          else none
        else none

/-- Fuel-bounded `jsonStep` execution returning `(valCount, maxDepth, rootKind)` on valid JSON. -/
def jsonRun (maxCap : Nat) (bs : List UInt8) :
    Nat → JsonScanSt → Option (Nat × Nat × Nat)
  | 0, _ => none
  | fuel + 1, st =>
      match jsonStep maxCap bs st with
      | none => none
      | some st' =>
          if st'.done then some (st'.valCount, st'.maxDepth, st'.rootKind)
          else jsonRun maxCap bs fuel st'

/-- Full strict UTF-8 RFC 8259 scanner with stack depth limit `maxCap`, returning
`some (valCount, maxDepthUsed, rootKind)` on valid `JSON-text` and `none` on invalid JSON. -/
def jsonScanStatsSpec (maxCap : Nat) (bs : List UInt8) : Option (Nat × Nat × Nat) :=
  jsonRun maxCap bs (bs.length + 2) ⟨0, jsonModeVal, [], 0, 0, 0, false⟩

/-- Depth-bounded RFC 8259 validator (`true` iff valid strict UTF-8 JSON within `maxCap`). -/
def jsonValidDepth (maxCap : Nat) (bs : List UInt8) : Bool :=
  (jsonScanStatsSpec maxCap bs).isSome

/-- Unbounded-depth RFC 8259 strict UTF-8 validator (`maxCap = bs.length`). -/
def jsonValid (bs : List UInt8) : Bool :=
  jsonValidDepth bs.length bs

mutual

/-- Recursive-descent parser for one RFC 8259 JSON value at `pos`. -/
def jsonParseVal (bs : List UInt8) (pos : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
      if h : pos < bs.length then
        let b := bs[pos]
        if b == 0x7b then
          let p2 := jsonSkipWsAt bs (pos + 1)
          if h2 : p2 < bs.length then
            if bs[p2] == 0x7d then some (p2 + 1)
            else jsonParseMembers bs p2 fuel
          else none
        else if b == 0x5b then
          let p2 := jsonSkipWsAt bs (pos + 1)
          if h2 : p2 < bs.length then
            if bs[p2] == 0x5d then some (p2 + 1)
            else jsonParseElems bs p2 fuel
          else none
        else if b == 0x22 then jsonScanStringAt bs pos
        else if b == 0x74 then
          if jsonMatchLit bs [0x74, 0x72, 0x75, 0x65] pos then some (pos + 4) else none
        else if b == 0x66 then
          if jsonMatchLit bs [0x66, 0x61, 0x6c, 0x73, 0x65] pos then some (pos + 5) else none
        else if b == 0x6e then
          if jsonMatchLit bs [0x6e, 0x75, 0x6c, 0x6c] pos then some (pos + 4) else none
        else if b == 0x2d || isAsciiDigit b then jsonScanNumberAt bs pos
        else none
      else none

def jsonParseElems (bs : List UInt8) (pos : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
      match jsonParseVal bs pos fuel with
      | none => none
      | some p1 =>
          let p2 := jsonSkipWsAt bs p1
          if h2 : p2 < bs.length then
            if bs[p2] == 0x5d then some (p2 + 1)
            else if bs[p2] == 0x2c then
              jsonParseElems bs (jsonSkipWsAt bs (p2 + 1)) fuel
            else none
          else none

def jsonParseMembers (bs : List UInt8) (pos : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
      match jsonScanStringAt bs pos with
      | none => none
      | some p1 =>
          let p2 := jsonSkipWsAt bs p1
          if h2 : p2 < bs.length then
            if bs[p2] == 0x3a then
              let p3 := jsonSkipWsAt bs (p2 + 1)
              match jsonParseVal bs p3 fuel with
              | none => none
              | some p4 =>
                  let p5 := jsonSkipWsAt bs p4
                  if h5 : p5 < bs.length then
                    if bs[p5] == 0x7d then some (p5 + 1)
                    else if bs[p5] == 0x2c then
                      jsonParseMembers bs (jsonSkipWsAt bs (p5 + 1)) fuel
                    else none
                  else none
            else none
          else none

end

/-- Reference recursive-descent RFC 8259 `JSON-text = ws value ws` checker. -/
def jsonGrammarValid (bs : List UInt8) : Bool :=
  let p0 := jsonSkipWsAt bs 0
  match jsonParseVal bs p0 (bs.length + 1) with
  | none => false
  | some p1 => jsonSkipWsAt bs p1 == bs.length

end

public section

theorem jsonSkipWhileLoop_ge (pred : UInt8 → Bool) (bs : List UInt8) :
    ∀ fuel pos : Nat, pos ≤ jsonSkipWhileLoop pred bs fuel pos
  | 0, _ => Nat.le_refl _
  | fuel + 1, pos => by
      unfold jsonSkipWhileLoop
      split
      · split
        · have ih := jsonSkipWhileLoop_ge pred bs fuel (pos + 1)
          omega
        · exact Nat.le_refl _
      · exact Nat.le_refl _

theorem jsonSkipWhileLoop_le (pred : UInt8 → Bool) (bs : List UInt8) :
    ∀ fuel pos : Nat, pos ≤ bs.length → jsonSkipWhileLoop pred bs fuel pos ≤ bs.length
  | 0, _, h => h
  | fuel + 1, pos, h => by
      unfold jsonSkipWhileLoop
      split
      · split
        · exact jsonSkipWhileLoop_le pred bs fuel (pos + 1) (by omega)
        · exact h
      · exact h

theorem jsonSkipWhileLoop_fuel_indep (pred : UInt8 → Bool) (bs : List UInt8) :
    ∀ f1 f2 pos : Nat, bs.length - pos ≤ f1 → bs.length - pos ≤ f2 →
      jsonSkipWhileLoop pred bs f1 pos = jsonSkipWhileLoop pred bs f2 pos
  | 0, f2, pos, h1, _ => by
      have hge : bs.length ≤ pos := by omega
      cases f2 with
      | zero => rfl
      | succ k =>
          unfold jsonSkipWhileLoop
          split
          · omega
          · rfl
  | f1 + 1, 0, pos, _, h2 => by
      have hge : bs.length ≤ pos := by omega
      unfold jsonSkipWhileLoop
      split
      · omega
      · rfl
  | f1 + 1, f2 + 1, pos, h1, h2 => by
      unfold jsonSkipWhileLoop
      split
      · split
        · exact jsonSkipWhileLoop_fuel_indep pred bs f1 f2 (pos + 1) (by omega) (by omega)
        · rfl
      · rfl

theorem jsonSkipWhileLoop_step (pred : UInt8 → Bool) (bs : List UInt8) (pos : Nat)
    (hp : pos < bs.length) :
    jsonSkipWhileLoop pred bs (bs.length - pos) pos =
      if pred bs[pos] then
        jsonSkipWhileLoop pred bs (bs.length - (pos + 1)) (pos + 1)
      else pos := by
  have hk : bs.length - pos = (bs.length - (pos + 1)) + 1 := by omega
  have hlhs : jsonSkipWhileLoop pred bs (bs.length - pos) pos =
      jsonSkipWhileLoop pred bs ((bs.length - (pos + 1)) + 1) pos := by rw [hk]
  rw [hlhs]
  dsimp [jsonSkipWhileLoop]
  rw [dite_eq_left hp]

theorem jsonSkipWsAt_ge (bs : List UInt8) (pos : Nat) : pos ≤ jsonSkipWsAt bs pos :=
  jsonSkipWhileLoop_ge isJsonWs bs (bs.length - pos) pos

theorem jsonSkipWsAt_le (bs : List UInt8) (pos : Nat) (h : pos ≤ bs.length) :
    jsonSkipWsAt bs pos ≤ bs.length :=
  jsonSkipWhileLoop_le isJsonWs bs (bs.length - pos) pos h

theorem jsonSkipDigitsAt_ge (bs : List UInt8) (pos : Nat) : pos ≤ jsonSkipDigitsAt bs pos :=
  jsonSkipWhileLoop_ge isAsciiDigit bs (bs.length - pos) pos

theorem jsonSkipDigitsAt_le (bs : List UInt8) (pos : Nat) (h : pos ≤ bs.length) :
    jsonSkipDigitsAt bs pos ≤ bs.length :=
  jsonSkipWhileLoop_le isAsciiDigit bs (bs.length - pos) pos h

theorem jsonScanStrEscape_gt {bs : List UInt8} {next : Nat → Option Nat} {p endPos : Nat}
    (hnext : ∀ q, p + 1 < q → next q = some endPos → q < endPos ∧ endPos ≤ bs.length)
    (h : jsonScanStrEscape bs next p = some endPos) :
    p < endPos ∧ endPos ≤ bs.length := by
  unfold jsonScanStrEscape at h
  split at h
  · split at h
    · have hn := hnext (p + 2) (by omega) h; omega
    · split at h
      · split at h
        · split at h
          · have hn := hnext (p + 6) (by omega) h; omega
          · cases h
        · cases h
      · cases h
  · cases h

theorem jsonScanStrEscape_congr {bs : List UInt8} {n1 n2 : Nat → Option Nat} {p : Nat}
    (hc : ∀ q, p + 2 ≤ q → n1 q = n2 q) :
    jsonScanStrEscape bs n1 p = jsonScanStrEscape bs n2 p := by
  unfold jsonScanStrEscape
  split <;> try split <;> try split <;> try split <;> try split
  all_goals first | rfl | exact hc _ (by omega)

theorem jsonScanStrLoop_gt {bs : List UInt8} :
    ∀ {fuel p state endPos : Nat},
      jsonScanStrLoop bs fuel p state = some endPos →
      p < endPos ∧ endPos ≤ bs.length
  | 0, _, _, _, h => by simp [jsonScanStrLoop] at h
  | fuel + 1, p, state, endPos, h => by
      unfold jsonScanStrLoop at h
      split at h
      · split at h
        · split at h
          · cases h; omega
          · split at h
            · have he := jsonScanStrEscape_gt (fun _ hq hn =>
                let ih := jsonScanStrLoop_gt hn; ⟨ih.1, ih.2⟩) h
              exact he
            · split at h
              · cases h
              · split at h
                · cases h
                · have ih := jsonScanStrLoop_gt h; omega
        · split at h
          · cases h
          · have ih := jsonScanStrLoop_gt h; omega
      · cases h

theorem jsonScanStrLoop_fuel_indep (bs : List UInt8) :
    ∀ f1 f2 p state : Nat, bs.length - p ≤ f1 → bs.length - p ≤ f2 →
      jsonScanStrLoop bs f1 p state = jsonScanStrLoop bs f2 p state
  | 0, f2, p, state, h1, _ => by
      cases f2 with
      | zero => rfl
      | succ k =>
          unfold jsonScanStrLoop
          split
          · omega
          · rfl
  | f1 + 1, 0, p, state, _, h2 => by
      unfold jsonScanStrLoop
      split
      · omega
      · rfl
  | f1 + 1, f2 + 1, p, state, h1, h2 => by
      unfold jsonScanStrLoop
      split
      · split
        · split
          · rfl
          · split
            · exact jsonScanStrEscape_congr (fun q hq =>
                jsonScanStrLoop_fuel_indep bs f1 f2 q 0 (by omega) (by omega))
            · split
              · rfl
              · split
                · rfl
                · exact jsonScanStrLoop_fuel_indep bs f1 f2 (p + 1) _ (by omega) (by omega)
        · split
          · rfl
          · exact jsonScanStrLoop_fuel_indep bs f1 f2 (p + 1) _ (by omega) (by omega)
      · rfl

theorem jsonScanStringAt_gt {bs : List UInt8} {pos endPos : Nat}
    (h : jsonScanStringAt bs pos = some endPos) :
    pos + 1 < endPos ∧ endPos ≤ bs.length := by
  unfold jsonScanStringAt jsonScanStrAtPos at h
  split at h
  · split at h
    · have ht := jsonScanStrLoop_gt h; omega
    · cases h
  · cases h

theorem jsonScanFracAt_ge {bs : List UInt8} {p2 p3 : Nat}
    (hp2 : p2 ≤ bs.length) (h : jsonScanFracAt bs p2 = some p3) :
    p2 ≤ p3 ∧ p3 ≤ bs.length := by
  unfold jsonScanFracAt at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          have hge := jsonSkipDigitsAt_ge bs (p2 + 2)
          have hle := jsonSkipDigitsAt_le bs (p2 + 2) (by omega)
          omega
        · cases h
      · cases h
    · cases h; exact ⟨Nat.le_refl _, hp2⟩
  · cases h; exact ⟨Nat.le_refl _, hp2⟩

theorem jsonExpDigitPos_ge (bs : List UInt8) (p3 : Nat) :
    p3 + 1 ≤ jsonExpDigitPos bs p3 := by
  unfold jsonExpDigitPos
  split <;> try split
  all_goals omega

theorem jsonScanExpAt_ge {bs : List UInt8} {p3 p4 : Nat}
    (hp3 : p3 ≤ bs.length) (h : jsonScanExpAt bs p3 = some p4) :
    p3 ≤ p4 ∧ p4 ≤ bs.length := by
  unfold jsonScanExpAt at h
  split at h
  · split at h
    · have hp5 := jsonExpDigitPos_ge bs p3
      split at h
      · split at h
        · cases h
          have hge := jsonSkipDigitsAt_ge bs (jsonExpDigitPos bs p3 + 1)
          have hle := jsonSkipDigitsAt_le bs (jsonExpDigitPos bs p3 + 1) (by omega)
          omega
        · cases h
      · cases h
    · cases h; exact ⟨Nat.le_refl _, hp3⟩
  · cases h; exact ⟨Nat.le_refl _, hp3⟩

theorem jsonScanNumberTail_ge {bs : List UInt8} {p2 endPos : Nat}
    (hp2 : p2 ≤ bs.length) (h : jsonScanNumberTail bs p2 = some endPos) :
    p2 ≤ endPos ∧ endPos ≤ bs.length := by
  unfold jsonScanNumberTail at h
  cases hf : jsonScanFracAt bs p2 with
  | none => simp [hf] at h
  | some p3 =>
      simp [hf] at h
      have h1 := jsonScanFracAt_ge hp2 hf
      have h2 := jsonScanExpAt_ge h1.2 h
      omega

theorem jsonNumIntStart_ge (bs : List UInt8) (pos : Nat) :
    pos ≤ jsonNumIntStart bs pos := by
  unfold jsonNumIntStart
  split <;> try split
  all_goals omega

theorem jsonScanNumberAt_gt {bs : List UInt8} {pos endPos : Nat}
    (h : jsonScanNumberAt bs pos = some endPos) :
    pos < endPos ∧ endPos ≤ bs.length := by
  unfold jsonScanNumberAt at h
  have hp1ge := jsonNumIntStart_ge bs pos
  split at h
  · split at h
    · next h1 =>
      split at h
      · split at h
        · split at h
          · cases h
          · have htail := jsonScanNumberTail_ge (by omega) h
            omega
        · have htail := jsonScanNumberTail_ge (by omega) h
          omega
      · split at h
        · have hle := jsonSkipDigitsAt_le bs (jsonNumIntStart bs pos + 1) (by omega)
          have htail := jsonScanNumberTail_ge hle h
          have hge := jsonSkipDigitsAt_ge bs (jsonNumIntStart bs pos + 1)
          omega
        · cases h
    · cases h
  · cases h

theorem jsonRecordVal_bounds (st : JsonScanSt) (kind : Nat)
    (hk : 1 ≤ kind ∧ kind ≤ 6) (hrk : st.rootKind = 0 ∨ (1 ≤ st.rootKind ∧ st.rootKind ≤ 6)) :
    0 < (jsonRecordVal st kind).1 ∧
    1 ≤ (jsonRecordVal st kind).2 ∧ (jsonRecordVal st kind).2 ≤ 6 := by
  unfold jsonRecordVal
  rcases hrk with hr0 | hr
  · simp [hr0]; omega
  · split <;> omega

/-- Inductive state invariant tracked across `jsonStep` transitions. -/
def JsonInv (maxCap : Nat) (st : JsonScanSt) : Prop :=
  st.stk.length ≤ maxCap ∧
  st.maxDepth ≤ maxCap + 1 ∧
  ((st.mode ≠ jsonModeVal ∨ st.stk ≠ [] ∨ st.done = true) →
    0 < st.valCount ∧ 1 ≤ st.rootKind ∧ st.rootKind ≤ 6) ∧
  (st.rootKind = 0 ∨ (1 ≤ st.rootKind ∧ st.rootKind ≤ 6))

theorem jsonPushFrame_inv {maxCap : Nat} {st st' : JsonScanSt} {frm : UInt8}
    {nextPos nextMode kind : Nat}
    (hk : 1 ≤ kind ∧ kind ≤ 6) (hinv : JsonInv maxCap st)
    (h : jsonPushFrame maxCap st frm nextPos nextMode kind = some st') :
    JsonInv maxCap st' := by
  unfold jsonPushFrame at h
  split at h
  · cases h
    have hb := jsonRecordVal_bounds st kind hk hinv.2.2.2
    refine ⟨by simp; omega, ?_, fun _ => ⟨hb.1, hb.2⟩, Or.inr hb.2⟩
    have hmd : st.maxDepth ≤ maxCap + 1 := hinv.2.1
    simp; split <;> omega
  · cases h

theorem jsonFinishVal_inv {maxCap : Nat} {st : JsonScanSt} {nextPos kind : Nat}
    {emptyCont : Bool} (hk : 1 ≤ kind ∧ kind ≤ 6) (hinv : JsonInv maxCap st) :
    JsonInv maxCap (jsonFinishVal st nextPos kind emptyCont) := by
  unfold jsonFinishVal
  have hb := jsonRecordVal_bounds st kind hk hinv.2.2.2
  refine ⟨hinv.1, ?_, fun _ => ⟨hb.1, hb.2⟩, Or.inr hb.2⟩
  dsimp only
  split
  · have := hinv.1; omega
  · exact hinv.2.1

theorem jsonStep_inv {maxCap : Nat} {bs : List UInt8} {st st' : JsonScanSt}
    (hinv : JsonInv maxCap st) (h : jsonStep maxCap bs st = some st') :
    JsonInv maxCap st' := by
  unfold jsonStep at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h; exact jsonFinishVal_inv (by decide) hinv
          · exact jsonPushFrame_inv (by decide) hinv h
        · cases h
      · split at h
        · split at h
          · split at h
            · cases h; exact jsonFinishVal_inv (by decide) hinv
            · exact jsonPushFrame_inv (by decide) hinv h
          · cases h
        · split at h
          · cases hx : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) with
            | none => simp [hx] at h
            | some _ => simp [hx] at h; cases h; exact jsonFinishVal_inv (by decide) hinv
          · split at h
            · split at h
              · cases h; exact jsonFinishVal_inv (by decide) hinv
              · cases h
            · split at h
              · split at h
                · cases h; exact jsonFinishVal_inv (by decide) hinv
                · cases h
              · split at h
                · split at h
                  · cases h; exact jsonFinishVal_inv (by decide) hinv
                  · cases h
                · split at h
                  · cases hx : jsonScanNumberAt bs (jsonSkipWsAt bs st.pos) with
                    | none => simp [hx] at h
                    | some _ => simp [hx] at h; cases h; exact jsonFinishVal_inv (by decide) hinv
                  · cases h
    · cases h
  · split at h
    · next hm =>
      have hne : st.mode ≠ jsonModeVal := by
        have := beq_iff_eq.mp hm; simp [this, jsonModeAfter, jsonModeVal]
      have hb := hinv.2.2.1 (Or.inl hne)
      cases hstk : st.stk with
      | nil =>
          simp [hstk] at h
          rcases h with ⟨_, h⟩
          cases h
          exact ⟨by simp, hinv.2.1, fun _ => hb, Or.inr hb.2⟩
      | cons frm rest =>
          simp [hstk] at h
          rcases h with ⟨_, h⟩
          split at h
          · split at h
            · cases h
              have hlen : rest.length ≤ maxCap := by
                have := hinv.1; simp [hstk] at this; omega
              exact ⟨hlen, hinv.2.1, fun _ => hb, Or.inr hb.2⟩
            · split at h
              · cases h; exact ⟨by simpa [hstk] using hinv.1, hinv.2.1, fun _ => hb, Or.inr hb.2⟩
              · cases h
          · split at h
            · cases h
              have hlen : rest.length ≤ maxCap := by
                have := hinv.1; simp [hstk] at this; omega
              exact ⟨hlen, hinv.2.1, fun _ => hb, Or.inr hb.2⟩
            · split at h
              · cases h; exact ⟨by simpa [hstk] using hinv.1, hinv.2.1, fun _ => hb, Or.inr hb.2⟩
              · cases h
    · next hm1 _ =>
      have hne : st.mode ≠ jsonModeVal := fun he => by simp [he] at hm1
      have hb := hinv.2.2.1 (Or.inl hne)
      cases hx : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) with
      | none => simp [hx] at h
      | some p2 =>
          simp [hx] at h
          rcases h with ⟨_, h⟩
          cases h
          exact ⟨hinv.1, hinv.2.1, fun _ => hb, Or.inr hb.2⟩

theorem jsonRun_bounds {maxCap : Nat} {bs : List UInt8} :
    ∀ {fuel : Nat} {st : JsonScanSt} {vc md rk : Nat},
      JsonInv maxCap st →
      jsonRun maxCap bs fuel st = some (vc, md, rk) →
      0 < vc ∧ md ≤ maxCap + 1 ∧ 1 ≤ rk ∧ rk ≤ 6
  | 0, _, _, _, _, _, h => by simp [jsonRun] at h
  | fuel + 1, st, vc, md, rk, hinv, h => by
      unfold jsonRun at h
      cases hs : jsonStep maxCap bs st with
      | none => simp [hs] at h
      | some st' =>
          simp [hs] at h
          have hinv' := jsonStep_inv hinv hs
          split at h
          · next hdone =>
            cases h
            have hb := hinv'.2.2.1 (Or.inr (Or.inr hdone))
            exact ⟨hb.1, hinv'.2.1, hb.2⟩
          · exact jsonRun_bounds hinv' h

/-- Output bounds guaranteed whenever `jsonScanStatsSpec` succeeds. -/
theorem jsonScanStatsSpec_bounds {maxCap : Nat} {bs : List UInt8} {vc md rk : Nat}
    (h : jsonScanStatsSpec maxCap bs = some (vc, md, rk)) :
    0 < vc ∧ md ≤ maxCap + 1 ∧ 1 ≤ rk ∧ rk ≤ 6 :=
  jsonRun_bounds
    ⟨Nat.zero_le _, Nat.zero_le _, by simp, Or.inl rfl⟩ h

/-- ASCII helper (kernel-reducible under `decide`) mapping characters to bytes. -/
def jsonAscii (cs : List Char) : List UInt8 :=
  cs.map (fun c => UInt8.ofNat c.toNat)

theorem jsonValid_empty : jsonValid [] = false := by
  decide

theorem jsonValid_ws_only : jsonValid [0x20, 0x09, 0x0a, 0x0d] = false := by
  decide

theorem jsonValid_kat_valid :
    jsonValid (jsonAscii ['{', '}']) = true ∧
    jsonValid (jsonAscii ['[', ']']) = true ∧
    jsonValid (jsonAscii ['0']) = true ∧
    jsonValid (jsonAscii ['-', '1', '2', '.', '3', '4', 'e', '+', '5']) = true ∧
    jsonValid (jsonAscii ['"', 'a', '\\', 'u', '0', '0', '4', '1', '"']) = true ∧
    jsonValid (jsonAscii ['[', 't', 'r', 'u', 'e', ',', 'f', 'a', 'l', 's', 'e', ',',
      'n', 'u', 'l', 'l', ']']) = true ∧
    jsonGrammarValid (jsonAscii ['{', '"', 'a', '"', ':', '[', '1', ',', '2', ']', '}']) =
      true := by
  decide

theorem jsonValid_rejects_trailing_comma :
    jsonValid (jsonAscii ['[', '1', ',', ']']) = false ∧
    jsonValid (jsonAscii ['{', '"', 'a', '"', ':', '1', ',', '}']) = false := by
  decide

theorem jsonValid_rejects_leading_zero :
    jsonValid (jsonAscii ['0', '1']) = false ∧
    jsonValid (jsonAscii ['-', '0', '1']) = false := by
  decide

theorem jsonValid_rejects_bad_utf8_and_ctrl :
    jsonValid [0x22, 0xff, 0x22] = false ∧
    jsonValid [0x22, 0xed, 0xa0, 0x80, 0x22] = false ∧
    jsonValid [0x22, 0x09, 0x22] = false := by
  decide

theorem jsonValid_rejects_depth_overflow :
    jsonValidDepth 1 (jsonAscii ['[', '[', '1', ']', ']']) = false ∧
    jsonValidDepth 2 (jsonAscii ['[', '[', '1', ']', ']']) = true := by
  decide

end

end LeanQbe.T.Examples.Codecs
