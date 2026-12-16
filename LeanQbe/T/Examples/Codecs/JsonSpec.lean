/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
import LeanQbe.T.Native.Std3Guard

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
  pos + pat.length ≤ bs.length && sliceRange bs pos (pos + pat.length) == pat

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

/-! ## Declarative RFC 8259 Grammar Bridge (`jsonValidDepth` / `jsonValid` ↔ `jsonGrammarValid`) -/

@[expose] public section

/-- Mode tag for single-function structural-`Nat` depth-bounded RFC 8259 parsing. -/
inductive JsonParseKind where
  | val | elems | members
  deriving DecidableEq, Repr

/-- Single-function structural-`Nat` depth-bounded RFC 8259 recursive-descent parser allowing at
most `depth` active non-empty container frames (empty `{}`/`[]` require `0` frames, matching
`jsonValidDepth`; `0` `_unsafe_rec`). -/
def jsonParseDepthAux (bs : List UInt8) : Nat → JsonParseKind → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, .val, depth, pos =>
      if h : pos < bs.length then
        let b := bs[pos]
        if b == 0x7b then
          let p2 := jsonSkipWsAt bs (pos + 1)
          if h2 : p2 < bs.length then
            if bs[p2] == 0x7d then some (p2 + 1)
            else match depth with
              | 0 => none
              | d + 1 => jsonParseDepthAux bs fuel .members d p2
          else none
        else if b == 0x5b then
          let p2 := jsonSkipWsAt bs (pos + 1)
          if h2 : p2 < bs.length then
            if bs[p2] == 0x5d then some (p2 + 1)
            else match depth with
              | 0 => none
              | d + 1 => jsonParseDepthAux bs fuel .elems d p2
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
  | fuel + 1, .elems, depth, pos =>
      match jsonParseDepthAux bs fuel .val depth pos with
      | none => none
      | some p1 =>
          let p2 := jsonSkipWsAt bs p1
          if h2 : p2 < bs.length then
            if bs[p2] == 0x5d then some (p2 + 1)
            else if bs[p2] == 0x2c then
              jsonParseDepthAux bs fuel .elems depth (jsonSkipWsAt bs (p2 + 1))
            else none
          else none
  | fuel + 1, .members, depth, pos =>
      match jsonScanStringAt bs pos with
      | none => none
      | some p1 =>
          let p2 := jsonSkipWsAt bs p1
          if h2 : p2 < bs.length then
            if bs[p2] == 0x3a then
              let p3 := jsonSkipWsAt bs (p2 + 1)
              match jsonParseDepthAux bs fuel .val depth p3 with
              | none => none
              | some p4 =>
                  let p5 := jsonSkipWsAt bs p4
                  if h5 : p5 < bs.length then
                    if bs[p5] == 0x7d then some (p5 + 1)
                    else if bs[p5] == 0x2c then
                      jsonParseDepthAux bs fuel .members depth (jsonSkipWsAt bs (p5 + 1))
                    else none
                  else none
            else none
          else none

/-- Depth-bounded recursive-descent RFC 8259 value parser (`≤ std3`, `0` `_unsafe_rec`). -/
abbrev jsonParseValDepth (depth : Nat) (bs : List UInt8) (pos fuel : Nat) : Option Nat :=
  jsonParseDepthAux bs fuel .val depth pos

/-- Depth-bounded recursive-descent RFC 8259 array-element parser (`≤ std3`, `0` `_unsafe_rec`). -/
abbrev jsonParseElemsDepth (depth : Nat) (bs : List UInt8) (pos fuel : Nat) : Option Nat :=
  jsonParseDepthAux bs fuel .elems depth pos

/-- Depth-bounded recursive-descent RFC 8259 object-member parser (`≤ std3`, `0` `_unsafe_rec`). -/
abbrev jsonParseMembersDepth (depth : Nat) (bs : List UInt8) (pos fuel : Nat) : Option Nat :=
  jsonParseDepthAux bs fuel .members depth pos

/-- Depth-bounded recursive-descent RFC 8259 `JSON-text = ws value ws` checker. -/
def jsonGrammarValidDepth (maxCap : Nat) (bs : List UInt8) : Bool :=
  let p0 := jsonSkipWsAt bs 0
  match jsonParseValDepth maxCap bs p0 (bs.length + 1) with
  | none => false
  | some p1 => jsonSkipWsAt bs p1 == bs.length

end

public section

private theorem jsonSkipWhileLoop_stop (pred : UInt8 → Bool) (bs : List UInt8) :
    ∀ fuel pos : Nat, bs.length - pos ≤ fuel →
      (h : jsonSkipWhileLoop pred bs fuel pos < bs.length) →
      pred (bs[jsonSkipWhileLoop pred bs fuel pos]'h) = false
  | 0, pos, hle, hlt => by simp [jsonSkipWhileLoop] at hlt; omega
  | fuel + 1, pos, hle, hlt => by
      unfold jsonSkipWhileLoop at hlt ⊢
      by_cases hp : pos < bs.length
      · simp only [dite_eq_left hp] at hlt ⊢
        by_cases hpr : pred bs[pos] = true
        · simp only [hpr, ↓reduceIte] at hlt ⊢
          exact jsonSkipWhileLoop_stop pred bs fuel (pos + 1) (by omega) hlt
        · simp [Bool.eq_false_iff.mpr hpr]
      · simp only [dite_eq_right hp] at hlt; exact absurd hlt hp

theorem jsonSkipWsAt_idemp (bs : List UInt8) (pos : Nat) :
    jsonSkipWsAt bs (jsonSkipWsAt bs pos) = jsonSkipWsAt bs pos := by
  let q := jsonSkipWsAt bs pos
  change jsonSkipWsAt bs q = q
  unfold jsonSkipWsAt
  by_cases hq : q < bs.length
  · rw [jsonSkipWhileLoop_step isJsonWs bs q hq]
    have hstop : isJsonWs bs[q] = false :=
      jsonSkipWhileLoop_stop isJsonWs bs (bs.length - pos) pos (Nat.le_refl _) hq
    simp [hstop]
  · have h0 : bs.length - q = 0 := by omega
    rw [h0]; rfl

private theorem jsonMatchLit_le {bs pat : List UInt8} {pos : Nat}
    (h : jsonMatchLit bs pat pos = true) : pos + pat.length ≤ bs.length :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

private theorem jsonParseDepth_bounds (bs : List UInt8) :
    ∀ fuel : Nat,
      (∀ d pos e, jsonParseValDepth d bs pos fuel = some e → pos < e ∧ e ≤ bs.length) ∧
      (∀ d pos e, jsonParseElemsDepth d bs pos fuel = some e → pos + 1 < e ∧ e ≤ bs.length) ∧
      (∀ d pos e, jsonParseMembersDepth d bs pos fuel = some e → pos + 1 < e ∧ e ≤ bs.length)
  | 0 => ⟨fun _ _ _ h => by simp [jsonParseDepthAux] at h,
          fun _ _ _ h => by simp [jsonParseDepthAux] at h,
          fun _ _ _ h => by simp [jsonParseDepthAux] at h⟩
  | fuel + 1 => by
      obtain ⟨ihV, ihE, ihM⟩ := jsonParseDepth_bounds bs fuel
      refine ⟨?_, ?_, ?_⟩
      · intro d pos e h
        unfold jsonParseDepthAux at h
        split at h
        · next hpos =>
          dsimp only at h
          split at h
          · split at h
            · next h2 =>
              have hge := jsonSkipWsAt_ge bs (pos + 1)
              split at h
              · cases h; omega
              · cases d with
                | zero => simp at h
                | succ d' => have hm := ihM d' _ _ h; omega
            · cases h
          · split at h
            · split at h
              · next h2 =>
                have hge := jsonSkipWsAt_ge bs (pos + 1)
                split at h
                · cases h; omega
                · cases d with
                  | zero => simp at h
                  | succ d' => have he := ihE d' _ _ h; omega
              · cases h
            · split at h
              · have hs := jsonScanStringAt_gt h; omega
              · split at h
                · split at h
                  · next hm => cases h; have := jsonMatchLit_le hm; simp at this; omega
                  · cases h
                · split at h
                  · split at h
                    · next hm => cases h; have := jsonMatchLit_le hm; simp at this; omega
                    · cases h
                  · split at h
                    · split at h
                      · next hm => cases h; have := jsonMatchLit_le hm; simp at this; omega
                      · cases h
                    · split at h
                      · exact jsonScanNumberAt_gt h
                      · cases h
        · cases h
      · intro d pos e h
        unfold jsonParseDepthAux at h
        cases hv : jsonParseValDepth d bs pos fuel with
        | none => simp [hv] at h
        | some p1 =>
            simp only [hv] at h
            have hb1 := ihV d pos p1 hv
            have hge := jsonSkipWsAt_ge bs p1
            split at h
            · next h2 =>
              split at h
              · cases h; omega
              · split at h
                · have hge2 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs p1 + 1)
                  have hb2 := ihE d _ e h; omega
                · cases h
            · cases h
      · intro d pos e h
        unfold jsonParseDepthAux at h
        cases hs : jsonScanStringAt bs pos with
        | none => simp [hs] at h
        | some p1 =>
            simp only [hs] at h
            have hbs := jsonScanStringAt_gt hs
            have hge2 := jsonSkipWsAt_ge bs p1
            split at h
            · next h2 =>
              split at h
              · have hge3 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs p1 + 1)
                cases hv :
                  jsonParseValDepth d bs (jsonSkipWsAt bs (jsonSkipWsAt bs p1 + 1)) fuel with
                | none => simp [hv] at h
                | some p4 =>
                    simp only [hv] at h
                    have hbv := ihV d _ p4 hv
                    have hge5 := jsonSkipWsAt_ge bs p4
                    split at h
                    · next h5 =>
                      split at h
                      · cases h; omega
                      · split at h
                        · have hge6 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs p4 + 1)
                          have hbm := ihM d _ e h; omega
                        · cases h
                    · cases h
              · cases h
            · cases h

private theorem jsonParseDepth_fuel_mono (bs : List UInt8) :
    ∀ fuel : Nat,
      (∀ d pos e, jsonParseValDepth d bs pos fuel = some e →
        ∀ f', e - pos ≤ f' → jsonParseValDepth d bs pos f' = some e) ∧
      (∀ d pos e, jsonParseElemsDepth d bs pos fuel = some e →
        ∀ f', e - pos ≤ f' → jsonParseElemsDepth d bs pos f' = some e) ∧
      (∀ d pos e, jsonParseMembersDepth d bs pos fuel = some e →
        ∀ f', e - pos ≤ f' → jsonParseMembersDepth d bs pos f' = some e)
  | 0 => ⟨fun _ _ _ h => by simp [jsonParseDepthAux] at h,
          fun _ _ _ h => by simp [jsonParseDepthAux] at h,
          fun _ _ _ h => by simp [jsonParseDepthAux] at h⟩
  | fuel + 1 => by
      obtain ⟨ihV, ihE, ihM⟩ := jsonParseDepth_fuel_mono bs fuel
      obtain ⟨bV, bE, bM⟩ := jsonParseDepth_bounds bs fuel
      refine ⟨?_, ?_, ?_⟩
      · intro d pos e h f' hf'
        have hbe := (jsonParseDepth_bounds bs (fuel + 1)).1 d pos e h
        cases f' with
        | zero => omega
        | succ k =>
            unfold jsonParseDepthAux at h ⊢
            split at h
            · next hpos =>
              simp only [dite_eq_left hpos] at h ⊢
              by_cases hb1 : (bs[pos] == 0x7b) = true
              · simp only [hb1, ↓reduceIte] at h ⊢
                split at h
                · next h2 =>
                  simp only [dite_eq_left h2] at h ⊢
                  by_cases hc : (bs[jsonSkipWsAt bs (pos + 1)] == 0x7d) = true
                  · simpa [hc] using h
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    cases d with
                    | zero => cases h
                    | succ d' =>
                        have hge := jsonSkipWsAt_ge bs (pos + 1)
                        have hm := bM d' _ e h
                        exact ihM d' _ e h k (by omega)
                · cases h
              · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hb2 : (bs[pos] == 0x5b) = true
                · simp only [hb2, ↓reduceIte] at h ⊢
                  split at h
                  · next h2 =>
                    simp only [dite_eq_left h2] at h ⊢
                    by_cases hc : (bs[jsonSkipWsAt bs (pos + 1)] == 0x5d) = true
                    · simpa [hc] using h
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      cases d with
                      | zero => cases h
                      | succ d' =>
                          have hge := jsonSkipWsAt_ge bs (pos + 1)
                          have he := bE d' _ e h
                          exact ihE d' _ e h k (by omega)
                  · cases h
                · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
            · cases h
      · intro d pos e h f' hf'
        have hbe := (jsonParseDepth_bounds bs (fuel + 1)).2.1 d pos e h
        cases f' with
        | zero => omega
        | succ k =>
            unfold jsonParseDepthAux at h ⊢
            cases hv : jsonParseValDepth d bs pos fuel with
            | none => simp [hv] at h
            | some p1 =>
                simp only [hv] at h
                have hbv := bV d pos p1 hv
                have hge := jsonSkipWsAt_ge bs p1
                split at h
                · next h2 =>
                  by_cases hc1 : (bs[jsonSkipWsAt bs p1] == 0x5d) = true
                  · simp only [hc1, ↓reduceIte, Option.some.injEq] at h; subst e
                    have hv' : jsonParseDepthAux bs k .val d pos = some p1 :=
                      ihV d pos p1 hv k (by omega)
                    simp [hv', dite_eq_left h2, hc1]
                  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases hc2 : (bs[jsonSkipWsAt bs p1] == 0x2c) = true
                    · simp only [hc2, ↓reduceIte] at h
                      have hge2 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs p1 + 1)
                      have hbe2 := bE d _ e h
                      have hv' : jsonParseDepthAux bs k .val d pos = some p1 :=
                        ihV d pos p1 hv k (by omega)
                      simp only [hv', dite_eq_left h2, hc1, hc2, Bool.false_eq_true, ↓reduceIte]
                      exact ihE d _ e h k (by omega)
                    · simp [hc2] at h
                · cases h
      · intro d pos e h f' hf'
        have hbe := (jsonParseDepth_bounds bs (fuel + 1)).2.2 d pos e h
        cases f' with
        | zero => omega
        | succ k =>
            unfold jsonParseDepthAux at h ⊢
            cases hs : jsonScanStringAt bs pos with
            | none => simp [hs] at h
            | some p1 =>
                simp only [hs] at h ⊢
                have hbs := jsonScanStringAt_gt hs
                have hge2 := jsonSkipWsAt_ge bs p1
                split at h
                · next h2 =>
                  simp only [dite_eq_left h2] at h ⊢
                  by_cases hcol : (bs[jsonSkipWsAt bs p1] == 0x3a) = true
                  · simp only [hcol, ↓reduceIte] at h ⊢
                    have hge3 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs p1 + 1)
                    cases hv :
                      jsonParseValDepth d bs (jsonSkipWsAt bs (jsonSkipWsAt bs p1 + 1)) fuel with
                    | none => simp [hv] at h
                    | some p4 =>
                        simp only [hv] at h
                        have hbv := bV d _ p4 hv
                        have hge5 := jsonSkipWsAt_ge bs p4
                        split at h
                        · next h5 =>
                          by_cases hc1 : (bs[jsonSkipWsAt bs p4] == 0x7d) = true
                          · simp only [hc1, ↓reduceIte, Option.some.injEq] at h; subst e
                            have hv' : jsonParseDepthAux bs k .val d _ = some p4 :=
                              ihV d _ p4 hv k (by omega)
                            simp [hv', dite_eq_left h5, hc1]
                          · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases hc2 : (bs[jsonSkipWsAt bs p4] == 0x2c) = true
                            · simp only [hc2, ↓reduceIte] at h
                              have hge6 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs p4 + 1)
                              have hbm := bM d _ e h
                              have hv' : jsonParseDepthAux bs k .val d _ = some p4 :=
                                ihV d _ p4 hv k (by omega)
                              simp only [hv', dite_eq_left h5, hc1, hc2, Bool.false_eq_true,
                                ↓reduceIte]
                              exact ihM d _ e h k (by omega)
                            · simp [hc2] at h
                        · cases h
                  · simp [hcol] at h
                · cases h

private theorem jsonParseDepth_to_parse (bs : List UInt8) :
    ∀ fuel : Nat,
      (∀ d pos e, jsonParseValDepth d bs pos fuel = some e → jsonParseVal bs pos fuel = some e) ∧
      (∀ d pos e, jsonParseElemsDepth d bs pos fuel = some e →
        jsonParseElems bs pos fuel = some e) ∧
      (∀ d pos e, jsonParseMembersDepth d bs pos fuel = some e →
        jsonParseMembers bs pos fuel = some e)
  | 0 => ⟨fun _ _ _ h => by simp [jsonParseDepthAux] at h,
          fun _ _ _ h => by simp [jsonParseDepthAux] at h,
          fun _ _ _ h => by simp [jsonParseDepthAux] at h⟩
  | fuel + 1 => by
      obtain ⟨ihV, ihE, ihM⟩ := jsonParseDepth_to_parse bs fuel
      refine ⟨?_, ?_, ?_⟩
      · intro d pos e h
        unfold jsonParseDepthAux at h; unfold jsonParseVal
        split at h
        · next hpos =>
          simp only [dite_eq_left hpos] at h ⊢
          by_cases hb1 : (bs[pos] == 0x7b) = true
          · simp only [hb1, ↓reduceIte] at h ⊢
            split at h
            · next h2 =>
              simp only [dite_eq_left h2] at h ⊢
              by_cases hc : (bs[jsonSkipWsAt bs (pos + 1)] == 0x7d) = true
              · simpa [hc] using h
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases d with | zero => cases h | succ d' => exact ihM d' _ e h
            · cases h
          · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hb2 : (bs[pos] == 0x5b) = true
            · simp only [hb2, ↓reduceIte] at h ⊢
              split at h
              · next h2 =>
                simp only [dite_eq_left h2] at h ⊢
                by_cases hc : (bs[jsonSkipWsAt bs (pos + 1)] == 0x5d) = true
                · simpa [hc] using h
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases d with | zero => cases h | succ d' => exact ihE d' _ e h
              · cases h
            · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
        · cases h
      · intro d pos e h
        unfold jsonParseDepthAux at h; unfold jsonParseElems
        cases hv : jsonParseValDepth d bs pos fuel with
        | none => simp [hv] at h
        | some p1 =>
            simp only [hv] at h; rw [ihV d pos p1 hv]
            split at h
            · next h2 =>
              simp only [dite_eq_left h2] at h ⊢
              by_cases hc1 : (bs[jsonSkipWsAt bs p1] == 0x5d) = true
              · simpa [hc1] using h
              · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hc2 : (bs[jsonSkipWsAt bs p1] == 0x2c) = true
                · simp only [hc2, ↓reduceIte] at h ⊢; exact ihE d _ e h
                · simp [hc2] at h
            · cases h
      · intro d pos e h
        unfold jsonParseDepthAux at h; unfold jsonParseMembers
        cases hs : jsonScanStringAt bs pos with
        | none => simp [hs] at h
        | some p1 =>
            simp only [hs] at h ⊢
            split at h
            · next h2 =>
              simp only [dite_eq_left h2] at h ⊢
              by_cases hcol : (bs[jsonSkipWsAt bs p1] == 0x3a) = true
              · simp only [hcol, ↓reduceIte] at h ⊢
                cases hv :
                  jsonParseValDepth d bs (jsonSkipWsAt bs (jsonSkipWsAt bs p1 + 1)) fuel with
                | none => simp [hv] at h
                | some p4 =>
                    simp only [hv] at h; rw [ihV d _ p4 hv]
                    split at h
                    · next h5 =>
                      simp only [dite_eq_left h5] at h ⊢
                      by_cases hc1 : (bs[jsonSkipWsAt bs p4] == 0x7d) = true
                      · simpa [hc1] using h
                      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        by_cases hc2 : (bs[jsonSkipWsAt bs p4] == 0x2c) = true
                        · simp only [hc2, ↓reduceIte] at h ⊢; exact ihM d _ e h
                        · simp [hc2] at h
                    · cases h
              · simp [hcol] at h
            · cases h

private theorem jsonParse_to_depth (bs : List UInt8) :
    ∀ fuel : Nat,
      (∀ pos e, jsonParseVal bs pos fuel = some e →
        pos < e ∧ e ≤ bs.length ∧
        ∀ d, (e - pos) / 2 ≤ d → jsonParseValDepth d bs pos fuel = some e) ∧
      (∀ pos e, jsonParseElems bs pos fuel = some e →
        pos + 1 < e ∧ e ≤ bs.length ∧
        ∀ d, (e - pos - 1) / 2 ≤ d → jsonParseElemsDepth d bs pos fuel = some e) ∧
      (∀ pos e, jsonParseMembers bs pos fuel = some e →
        pos + 1 < e ∧ e ≤ bs.length ∧
        ∀ d, (e - pos - 1) / 2 ≤ d → jsonParseMembersDepth d bs pos fuel = some e)
  | 0 => ⟨fun _ _ h => by simp [jsonParseVal] at h,
          fun _ _ h => by simp [jsonParseElems] at h,
          fun _ _ h => by simp [jsonParseMembers] at h⟩
  | fuel + 1 => by
      obtain ⟨ihV, ihE, ihM⟩ := jsonParse_to_depth bs fuel
      refine ⟨?_, ?_, ?_⟩
      · intro pos e h
        unfold jsonParseVal at h
        split at h
        · next hpos =>
          dsimp only at h
          by_cases hb1 : (bs[pos] == 0x7b) = true
          · simp only [hb1, ↓reduceIte] at h
            split at h
            · next h2 =>
              have hge := jsonSkipWsAt_ge bs (pos + 1)
              by_cases hc : (bs[jsonSkipWsAt bs (pos + 1)] == 0x7d) = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst e
                refine ⟨by omega, by omega, fun d _ => ?_⟩
                unfold jsonParseDepthAux
                simp [dite_eq_left hpos, hb1, dite_eq_left h2, hc]
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨h1, hle, hmd⟩ := ihM _ e h
                refine ⟨by omega, hle, fun d hd => ?_⟩
                cases d with
                | zero => omega
                | succ d' =>
                    simp only [jsonParseDepthAux, dite_eq_left hpos, hb1, dite_eq_left h2, hc,
                      Bool.false_eq_true, ↓reduceIte]
                    exact hmd d' (by omega)
            · cases h
          · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hb2 : (bs[pos] == 0x5b) = true
            · simp only [hb2, ↓reduceIte] at h
              split at h
              · next h2 =>
                have hge := jsonSkipWsAt_ge bs (pos + 1)
                by_cases hc : (bs[jsonSkipWsAt bs (pos + 1)] == 0x5d) = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst e
                  refine ⟨by omega, by omega, fun d _ => ?_⟩
                  unfold jsonParseDepthAux
                  simp [dite_eq_left hpos, hb1, hb2, dite_eq_left h2, hc]
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨h1, hle, hed⟩ := ihE _ e h
                  refine ⟨by omega, hle, fun d hd => ?_⟩
                  cases d with
                  | zero => omega
                  | succ d' =>
                      simp only [jsonParseDepthAux, dite_eq_left hpos, hb1, hb2, dite_eq_left h2,
                        hc, Bool.false_eq_true, ↓reduceIte]
                      exact hed d' (by omega)
              · cases h
            · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
              have hbounds : pos < e ∧ e ≤ bs.length := by
                split at h
                · have := jsonScanStringAt_gt h; omega
                · split at h
                  · split at h
                    · next hm => cases h; have := jsonMatchLit_le hm; simp at this; omega
                    · cases h
                  · split at h
                    · split at h
                      · next hm => cases h; have := jsonMatchLit_le hm; simp at this; omega
                      · cases h
                    · split at h
                      · split at h
                        · next hm => cases h; have := jsonMatchLit_le hm; simp at this; omega
                        · cases h
                      · split at h
                        · exact jsonScanNumberAt_gt h
                        · cases h
              refine ⟨hbounds.1, hbounds.2, fun d _ => ?_⟩
              unfold jsonParseDepthAux
              simp only [dite_eq_left hpos, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
              exact h
        · cases h
      · intro pos e h
        unfold jsonParseElems at h
        cases hv : jsonParseVal bs pos fuel with
        | none => simp [hv] at h
        | some p1 =>
            simp only [hv] at h
            obtain ⟨h1, hle1, hvd⟩ := ihV pos p1 hv
            have hge := jsonSkipWsAt_ge bs p1
            split at h
            · next h2 =>
              by_cases hc1 : (bs[jsonSkipWsAt bs p1] == 0x5d) = true
              · simp only [hc1, ↓reduceIte, Option.some.injEq] at h; subst e
                refine ⟨by omega, by omega, fun d hd => ?_⟩
                have hv' : jsonParseDepthAux bs fuel .val d pos = some p1 := hvd d (by omega)
                unfold jsonParseDepthAux; simp [hv', dite_eq_left h2, hc1]
              · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hc2 : (bs[jsonSkipWsAt bs p1] == 0x2c) = true
                · simp only [hc2, ↓reduceIte] at h
                  have hge2 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs p1 + 1)
                  obtain ⟨h3, hle3, hed⟩ := ihE _ e h
                  refine ⟨by omega, hle3, fun d hd => ?_⟩
                  have hv' : jsonParseDepthAux bs fuel .val d pos = some p1 := hvd d (by omega)
                  unfold jsonParseDepthAux
                  simp only [hv', dite_eq_left h2, hc1, hc2, Bool.false_eq_true, ↓reduceIte]
                  exact hed d (by omega)
                · simp [hc2] at h
            · cases h
      · intro pos e h
        unfold jsonParseMembers at h
        cases hs : jsonScanStringAt bs pos with
        | none => simp [hs] at h
        | some p1 =>
            simp only [hs] at h
            have hbs := jsonScanStringAt_gt hs
            have hge2 := jsonSkipWsAt_ge bs p1
            split at h
            · next h2 =>
              by_cases hcol : (bs[jsonSkipWsAt bs p1] == 0x3a) = true
              · simp only [hcol, ↓reduceIte] at h
                have hge3 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs p1 + 1)
                cases hv : jsonParseVal bs (jsonSkipWsAt bs (jsonSkipWsAt bs p1 + 1)) fuel with
                | none => simp [hv] at h
                | some p4 =>
                    simp only [hv] at h
                    obtain ⟨h4, hle4, hvd⟩ := ihV _ p4 hv
                    have hge5 := jsonSkipWsAt_ge bs p4
                    split at h
                    · next h5 =>
                      by_cases hc1 : (bs[jsonSkipWsAt bs p4] == 0x7d) = true
                      · simp only [hc1, ↓reduceIte, Option.some.injEq] at h; subst e
                        refine ⟨by omega, by omega, fun d hd => ?_⟩
                        have hv' : jsonParseDepthAux bs fuel .val d _ = some p4 := hvd d (by omega)
                        unfold jsonParseDepthAux
                        simp [hs, dite_eq_left h2, hcol, hv', dite_eq_left h5, hc1]
                      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases hc2 : (bs[jsonSkipWsAt bs p4] == 0x2c) = true
                        · simp only [hc2, ↓reduceIte] at h
                          have hge6 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs p4 + 1)
                          obtain ⟨h6, hle6, hmd⟩ := ihM _ e h
                          refine ⟨by omega, hle6, fun d hd => ?_⟩
                          have hv' : jsonParseDepthAux bs fuel .val d _ = some p4 :=
                            hvd d (by omega)
                          unfold jsonParseDepthAux
                          simp only [hs, dite_eq_left h2, hcol, hv', dite_eq_left h5, hc1, hc2,
                            Bool.false_eq_true, ↓reduceIte]
                          exact hmd d (by omega)
                        · simp [hc2] at h
                    · cases h
              · simp [hcol] at h
            · cases h

private theorem jsonStep_progress {maxCap : Nat} {bs : List UInt8} {st st' : JsonScanSt}
    (hnd : st.done = false) (h : jsonStep maxCap bs st = some st') :
    (st'.done = true ∧ st'.pos = bs.length) ∨
    (st'.done = false ∧ st.pos < st'.pos ∧ st'.pos ≤ bs.length) := by
  have hge := jsonSkipWsAt_ge bs st.pos
  unfold jsonStep at h; dsimp only at h
  by_cases hm0 : (st.mode == jsonModeVal) = true
  · simp only [hm0, ↓reduceIte] at h
    split at h
    · next hp =>
      split at h
      · split at h
        · next hp2 =>
          have hge2 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs st.pos + 1)
          split at h
          · cases h
            exact Or.inr ⟨hnd, by simp [jsonFinishVal]; omega, by simp [jsonFinishVal]; omega⟩
          · unfold jsonPushFrame at h; split at h
            · cases h; exact Or.inr ⟨hnd, by dsimp only; omega, by dsimp only; omega⟩
            · cases h
        · cases h
      · split at h
        · split at h
          · next hp2 =>
            have hge2 := jsonSkipWsAt_ge bs (jsonSkipWsAt bs st.pos + 1)
            split at h
            · cases h
              exact Or.inr ⟨hnd, by simp [jsonFinishVal]; omega, by simp [jsonFinishVal]; omega⟩
            · unfold jsonPushFrame at h; split at h
              · cases h; exact Or.inr ⟨hnd, by dsimp only; omega, by dsimp only; omega⟩
              · cases h
          · cases h
        · split at h
          · cases hs : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) with
            | none => simp [hs] at h
            | some p2 =>
                simp [hs] at h; cases h; have := jsonScanStringAt_gt hs
                exact Or.inr ⟨hnd, by simp [jsonFinishVal]; omega, by simp [jsonFinishVal]; omega⟩
          · split at h
            · split at h
              · next hm => cases h; have := jsonMatchLit_le hm; simp at this
                           exact Or.inr ⟨hnd, by simp [jsonFinishVal]; omega,
                             by simp [jsonFinishVal]; omega⟩
              · cases h
            · split at h
              · split at h
                · next hm => cases h; have := jsonMatchLit_le hm; simp at this
                             exact Or.inr ⟨hnd, by simp [jsonFinishVal]; omega,
                               by simp [jsonFinishVal]; omega⟩
                · cases h
              · split at h
                · split at h
                  · next hm => cases h; have := jsonMatchLit_le hm; simp at this
                               exact Or.inr ⟨hnd, by simp [jsonFinishVal]; omega,
                                 by simp [jsonFinishVal]; omega⟩
                  · cases h
                · split at h
                  · cases hn : jsonScanNumberAt bs (jsonSkipWsAt bs st.pos) with
                    | none => simp [hn] at h
                    | some p2 =>
                        simp [hn] at h; cases h; have := jsonScanNumberAt_gt hn
                        exact Or.inr ⟨hnd, by simp [jsonFinishVal]; omega,
                          by simp [jsonFinishVal]; omega⟩
                  · cases h
    · cases h
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hm1 : (st.mode == jsonModeAfter) = true
    · simp only [hm1, ↓reduceIte] at h
      cases hstk : st.stk with
      | nil =>
          simp only [hstk] at h
          split at h
          · next heq => cases h; exact Or.inl ⟨rfl, beq_iff_eq.mp heq⟩
          · cases h
      | cons frm rest =>
          simp only [hstk] at h
          split at h
          · next hp =>
            split at h
            · split at h
              · cases h; exact Or.inr ⟨hnd, by dsimp only; omega, by dsimp only; omega⟩
              · split at h
                · cases h; exact Or.inr ⟨hnd, by dsimp only; omega, by dsimp only; omega⟩
                · cases h
            · split at h
              · cases h; exact Or.inr ⟨hnd, by dsimp only; omega, by dsimp only; omega⟩
              · split at h
                · cases h; exact Or.inr ⟨hnd, by dsimp only; omega, by dsimp only; omega⟩
                · cases h
          · cases h
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) with
      | none => simp [hs] at h
      | some p2 =>
          simp only [hs] at h
          have hbs := jsonScanStringAt_gt hs
          have hge3 := jsonSkipWsAt_ge bs p2
          split at h
          · next hp3 =>
            split at h
            · cases h; exact Or.inr ⟨hnd, by dsimp only; omega, by dsimp only; omega⟩
            · cases h
          · cases h

private theorem jsonRun_fuel_irrel (maxCap : Nat) (bs : List UInt8) :
    ∀ f1 f2 (st : JsonScanSt), st.done = false → st.pos ≤ bs.length →
      bs.length - st.pos + 1 ≤ f1 → bs.length - st.pos + 1 ≤ f2 →
      jsonRun maxCap bs f1 st = jsonRun maxCap bs f2 st
  | 0, _, _, _, _, hf1, _ => by omega
  | _, 0, _, _, _, _, hf2 => by omega
  | f1 + 1, f2 + 1, st, hnd, hle, hf1, hf2 => by
      unfold jsonRun
      cases hs : jsonStep maxCap bs st with
      | none => rfl
      | some st' =>
          simp only
          rcases jsonStep_progress hnd hs with ⟨hd, _⟩ | ⟨hnd', hgt, hle'⟩
          · simp [hd]
          · simp only [hnd', Bool.false_eq_true, ↓reduceIte]
            exact jsonRun_fuel_irrel maxCap bs f1 f2 st' hnd' hle' (by omega) (by omega)

private theorem jsonStep_stats_irrel (maxCap : Nat) (bs : List UInt8) (st1 st2 : JsonScanSt)
    (hp : st1.pos = st2.pos) (hm : st1.mode = st2.mode)
    (hs : st1.stk = st2.stk) (hd : st1.done = st2.done) :
    match jsonStep maxCap bs st1, jsonStep maxCap bs st2 with
    | none, none => True
    | some a, some b => a.pos = b.pos ∧ a.mode = b.mode ∧ a.stk = b.stk ∧ a.done = b.done
    | _, _ => False := by
  unfold jsonStep
  simp only [hp, hm, hs]
  by_cases hm0 : (st2.mode == jsonModeVal) = true
  · simp only [hm0, ↓reduceIte]
    by_cases hlt : jsonSkipWsAt bs st2.pos < bs.length
    · simp only [dite_eq_left hlt]
      by_cases hb1 : (bs[jsonSkipWsAt bs st2.pos] == 0x7b) = true
      · simp only [hb1, ↓reduceIte]
        by_cases h2 : jsonSkipWsAt bs (jsonSkipWsAt bs st2.pos + 1) < bs.length
        · simp only [dite_eq_left h2]
          by_cases hc : (bs[jsonSkipWsAt bs (jsonSkipWsAt bs st2.pos + 1)] == 0x7d) = true
          · simp [hc, jsonFinishVal, hs, hd]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, jsonPushFrame, hs]
            by_cases hcap : st2.stk.length < maxCap <;> simp [hcap, hd]
        · simp [dite_eq_right h2]
      · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hb2 : (bs[jsonSkipWsAt bs st2.pos] == 0x5b) = true
        · simp only [hb2, ↓reduceIte]
          by_cases h2 : jsonSkipWsAt bs (jsonSkipWsAt bs st2.pos + 1) < bs.length
          · simp only [dite_eq_left h2]
            by_cases hc : (bs[jsonSkipWsAt bs (jsonSkipWsAt bs st2.pos + 1)] == 0x5d) = true
            · simp [hc, jsonFinishVal, hs, hd]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, jsonPushFrame, hs]
              by_cases hcap : st2.stk.length < maxCap <;> simp [hcap, hd]
          · simp [dite_eq_right h2]
        · simp only [hb2, Bool.false_eq_true, ↓reduceIte]
          by_cases hb3 : (bs[jsonSkipWsAt bs st2.pos] == 0x22) = true
          · simp only [hb3, ↓reduceIte]
            cases jsonScanStringAt bs (jsonSkipWsAt bs st2.pos) <;> simp [jsonFinishVal, hs, hd]
          · simp only [hb3, Bool.false_eq_true, ↓reduceIte]
            by_cases hb4 : (bs[jsonSkipWsAt bs st2.pos] == 0x74) = true
            · simp only [hb4, ↓reduceIte]
              by_cases hm' : jsonMatchLit bs [0x74, 0x72, 0x75, 0x65] (jsonSkipWsAt bs st2.pos) =
                  true <;> simp [hm', jsonFinishVal, hs, hd]
            · simp only [hb4, Bool.false_eq_true, ↓reduceIte]
              by_cases hb5 : (bs[jsonSkipWsAt bs st2.pos] == 0x66) = true
              · simp only [hb5, ↓reduceIte]
                by_cases hm' : jsonMatchLit bs [0x66, 0x61, 0x6c, 0x73, 0x65]
                    (jsonSkipWsAt bs st2.pos) = true <;> simp [hm', jsonFinishVal, hs, hd]
              · simp only [hb5, Bool.false_eq_true, ↓reduceIte]
                by_cases hb6 : (bs[jsonSkipWsAt bs st2.pos] == 0x6e) = true
                · simp only [hb6, ↓reduceIte]
                  by_cases hm' : jsonMatchLit bs [0x6e, 0x75, 0x6c, 0x6c]
                      (jsonSkipWsAt bs st2.pos) = true <;> simp [hm', jsonFinishVal, hs, hd]
                · simp only [hb6, Bool.false_eq_true, ↓reduceIte]
                  by_cases hb7 : (bs[jsonSkipWsAt bs st2.pos] == 0x2d ||
                      isAsciiDigit bs[jsonSkipWsAt bs st2.pos]) = true
                  · simp only [hb7, ↓reduceIte]
                    cases jsonScanNumberAt bs (jsonSkipWsAt bs st2.pos) <;>
                      simp [jsonFinishVal, hs, hd]
                  · simp [hb7]
    · simp [dite_eq_right hlt]
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    by_cases hm1 : (st2.mode == jsonModeAfter) = true
    · simp only [hm1, ↓reduceIte]
      cases hstk : st2.stk with
      | nil => by_cases heq : (jsonSkipWsAt bs st2.pos == bs.length) = true <;>
                 simp [heq]
      | cons frm rest =>
          by_cases hlt : jsonSkipWsAt bs st2.pos < bs.length
          · simp only [dite_eq_left hlt]
            by_cases hfa : (frm == jsonFrmArr) = true
            · simp only [hfa, ↓reduceIte]
              by_cases h1 : (bs[jsonSkipWsAt bs st2.pos] == 0x5d) = true
              · simp [h1, hd]
              · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                by_cases h2 : (bs[jsonSkipWsAt bs st2.pos] == 0x2c) = true <;>
                  simp [h2, hd]
            · simp only [hfa, Bool.false_eq_true, ↓reduceIte]
              by_cases h1 : (bs[jsonSkipWsAt bs st2.pos] == 0x7d) = true
              · simp [h1, hd]
              · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                by_cases h2 : (bs[jsonSkipWsAt bs st2.pos] == 0x2c) = true <;>
                  simp [h2, hd]
          · simp [dite_eq_right hlt]
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
      cases jsonScanStringAt bs (jsonSkipWsAt bs st2.pos) with
      | none => trivial
      | some p2 =>
          by_cases h3 : jsonSkipWsAt bs p2 < bs.length
          · simp only [dite_eq_left h3]
            by_cases hcol : (bs[jsonSkipWsAt bs p2] == 0x3a) = true <;> simp [hcol, hd]
          · simp [dite_eq_right h3]

private theorem jsonRun_isSome_stats_irrel (maxCap : Nat) (bs : List UInt8) :
    ∀ fuel (st1 st2 : JsonScanSt),
      st1.pos = st2.pos → st1.mode = st2.mode → st1.stk = st2.stk → st1.done = st2.done →
      (jsonRun maxCap bs fuel st1).isSome = (jsonRun maxCap bs fuel st2).isSome
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, st1, st2, hp, hm, hs, hd => by
      have hst := jsonStep_stats_irrel maxCap bs st1 st2 hp hm hs hd
      unfold jsonRun
      cases h1 : jsonStep maxCap bs st1 with
      | none =>
          cases h2 : jsonStep maxCap bs st2 with
          | none => rfl
          | some _ => simp [h1, h2] at hst
      | some a =>
          cases h2 : jsonStep maxCap bs st2 with
          | none => simp [h1, h2] at hst
          | some b =>
              simp only [h1, h2] at hst
              rcases hst with ⟨hp', hm', hs', hd'⟩
              simp only [hd']
              cases hbd : b.done with
              | true => rfl
              | false => exact jsonRun_isSome_stats_irrel maxCap bs fuel a b hp' hm' hs' hd'

/-- Remaining RFC 8259 syntax expected after finishing a value at `pos` with open stack `stk`. -/
private def JsonAfter (maxCap : Nat) (bs : List UInt8) : Nat → List UInt8 → Prop
  | pos, [] => jsonSkipWsAt bs pos = bs.length
  | pos, frm :: rest =>
      let d := maxCap - (frm :: rest).length
      let p := jsonSkipWsAt bs pos
      ∃ h : p < bs.length,
        if frm == jsonFrmArr then
          (bs[p] = 0x5d ∧ JsonAfter maxCap bs (p + 1) rest) ∨
          (bs[p] = 0x2c ∧ ∃ endPos,
            jsonParseElemsDepth d bs (jsonSkipWsAt bs (p + 1)) (bs.length + 1) = some endPos ∧
            JsonAfter maxCap bs endPos rest)
        else
          (bs[p] = 0x7d ∧ JsonAfter maxCap bs (p + 1) rest) ∨
          (bs[p] = 0x2c ∧ ∃ endPos,
            jsonParseMembersDepth d bs (jsonSkipWsAt bs (p + 1)) (bs.length + 1) = some endPos ∧
            JsonAfter maxCap bs endPos rest)

private theorem jsonParseElemsDepth_of_val_after {maxCap d : Nat} {bs : List UInt8}
    {pos p1 : Nat} {rest : List UInt8}
    (hd : d = maxCap - (rest.length + 1))
    (hv : jsonParseValDepth d bs pos (bs.length + 1) = some p1)
    (ha : JsonAfter maxCap bs p1 (jsonFrmArr :: rest)) :
    ∃ endPos, jsonParseElemsDepth d bs pos (bs.length + 1) = some endPos ∧
      JsonAfter maxCap bs endPos rest := by
  obtain ⟨hp1lt, hp1le⟩ := (jsonParseDepth_bounds bs (bs.length + 1)).1 d pos p1 hv
  unfold JsonAfter at ha
  simp only [beq_self_eq_true, ↓reduceIte, List.length_cons] at ha
  obtain ⟨h2, hcase⟩ := ha
  have hv' : jsonParseValDepth d bs pos bs.length = some p1 :=
    (jsonParseDepth_fuel_mono bs (bs.length + 1)).1 d pos p1 hv bs.length (by omega)
  rcases hcase with ⟨hbr, hrest⟩ | ⟨hcom, endPos, htail, hrest⟩
  · refine ⟨jsonSkipWsAt bs p1 + 1, ?_, hrest⟩
    unfold jsonParseDepthAux
    simp [hv', dite_eq_left h2, hbr]
  · obtain ⟨helt, hele⟩ := (jsonParseDepth_bounds bs (bs.length + 1)).2.1
      (maxCap - (rest.length + 1)) _ endPos htail
    have htail' : jsonParseElemsDepth d bs (jsonSkipWsAt bs (jsonSkipWsAt bs p1 + 1)) bs.length =
        some endPos := by
      rw [hd]; exact (jsonParseDepth_fuel_mono bs (bs.length + 1)).2.1 _ _ endPos htail
        bs.length (by omega)
    refine ⟨endPos, ?_, hrest⟩
    unfold jsonParseDepthAux
    simp [hv', dite_eq_left h2, hcom, htail']

private theorem jsonRun_sound {maxCap : Nat} {bs : List UInt8} :
    ∀ {fuel : Nat} {st : JsonScanSt},
      (jsonRun maxCap bs fuel st).isSome = true →
      st.stk.length ≤ maxCap → st.done = false →
      (st.mode ≠ jsonModeVal → st.mode ≠ jsonModeAfter →
        ∃ frm rest, st.stk = frm :: rest ∧ frm ≠ jsonFrmArr) →
      (st.mode = jsonModeVal →
        ∃ endPos,
          jsonParseValDepth (maxCap - st.stk.length) bs (jsonSkipWsAt bs st.pos) (bs.length + 1) =
            some endPos ∧
          JsonAfter maxCap bs endPos st.stk) ∧
      (st.mode = jsonModeAfter → JsonAfter maxCap bs st.pos st.stk) ∧
      (st.mode ≠ jsonModeVal → st.mode ≠ jsonModeAfter →
        ∃ rest endPos, st.stk.tail = rest ∧
          jsonParseMembersDepth (maxCap - st.stk.length) bs (jsonSkipWsAt bs st.pos)
            (bs.length + 1) = some endPos ∧
          JsonAfter maxCap bs endPos rest)
  | 0, _, h, _, _, _ => by simp [jsonRun] at h
  | fuel + 1, st, h, hdep, hnd, hkeyInv => by
      unfold jsonRun at h
      cases hst : jsonStep maxCap bs st with
      | none => simp [hst] at h
      | some st' =>
          simp only [hst] at h
          unfold jsonStep at hst; dsimp only at hst
          by_cases hm0 : (st.mode == jsonModeVal) = true
          · have hmv : st.mode = jsonModeVal := beq_iff_eq.mp hm0
            simp only [hm0, ↓reduceIte] at hst
            refine ⟨fun _ => ?_, (fun ha => by rw [hmv] at ha; cases ha),
              fun hnv _ => absurd hmv hnv⟩
            split at hst
            · next hp =>
              have finishAtom : ∀ p2 kind ec, st' = jsonFinishVal st p2 kind ec →
                  jsonParseValDepth (maxCap - st.stk.length) bs (jsonSkipWsAt bs st.pos)
                    (bs.length + 1) = some p2 →
                  ∃ endPos, jsonParseValDepth (maxCap - st.stk.length) bs (jsonSkipWsAt bs st.pos)
                    (bs.length + 1) = some endPos ∧ JsonAfter maxCap bs endPos st.stk := by
                intro p2 kind ec hstEq hvEq
                subst hstEq
                simp only [jsonFinishVal, hnd, Bool.false_eq_true, ↓reduceIte] at h
                have ih := (jsonRun_sound h hdep rfl (fun _ hna => absurd rfl hna)).2.1 rfl
                exact ⟨p2, hvEq, ih⟩
              by_cases hb1 : (bs[jsonSkipWsAt bs st.pos] == 0x7b) = true
              · simp only [hb1, ↓reduceIte] at hst
                split at hst
                · next hp2 =>
                  by_cases hc : (bs[jsonSkipWsAt bs (jsonSkipWsAt bs st.pos + 1)] == 0x7d) = true
                  · simp only [hc, ↓reduceIte, Option.some.injEq] at hst
                    exact finishAtom _ _ _ hst.symm
                      (by unfold jsonParseDepthAux
                          simp [dite_eq_left hp, hb1, dite_eq_left hp2, hc])
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hst
                    unfold jsonPushFrame at hst
                    split at hst
                    · next hlt =>
                      cases hst
                      simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
                      have ih := (jsonRun_sound h (by simp; omega) rfl
                        (fun _ _ => ⟨jsonFrmObj, st.stk, rfl, by decide⟩)).2.2
                        (by dsimp only; decide) (by dsimp only; decide)
                      obtain ⟨rest, endPos, htl, hmem, ha⟩ := ih
                      simp only [List.tail_cons, List.length_cons] at htl hmem
                      subst rest
                      rw [jsonSkipWsAt_idemp] at hmem
                      obtain ⟨_, hle⟩ := (jsonParseDepth_bounds bs (bs.length + 1)).2.2 _ _ _ hmem
                      have hmem' := (jsonParseDepth_fuel_mono bs (bs.length + 1)).2.2 _ _ endPos
                        hmem bs.length (by omega)
                      refine ⟨endPos, ?_, ha⟩
                      have hdEq : maxCap - st.stk.length = maxCap - (st.stk.length + 1) + 1 := by
                        omega
                      rw [hdEq]; unfold jsonParseDepthAux
                      simp [dite_eq_left hp, hb1, dite_eq_left hp2, hc, hmem']
                    · cases hst
                · cases hst
              · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hst
                by_cases hb2 : (bs[jsonSkipWsAt bs st.pos] == 0x5b) = true
                · simp only [hb2, ↓reduceIte] at hst
                  split at hst
                  · next hp2 =>
                    by_cases hc : (bs[jsonSkipWsAt bs (jsonSkipWsAt bs st.pos + 1)] == 0x5d) = true
                    · simp only [hc, ↓reduceIte, Option.some.injEq] at hst
                      exact finishAtom _ _ _ hst.symm
                        (by unfold jsonParseDepthAux
                            simp [dite_eq_left hp, hb1, hb2, dite_eq_left hp2, hc])
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hst
                      unfold jsonPushFrame at hst
                      split at hst
                      · next hlt =>
                        cases hst
                        simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
                        have ih := (jsonRun_sound h (by simp; omega) rfl
                          (fun hnv _ => absurd rfl hnv)).1 rfl
                        obtain ⟨p1, hv1, ha1⟩ := ih
                        simp only [List.length_cons] at hv1
                        rw [jsonSkipWsAt_idemp] at hv1
                        obtain ⟨endPos, hel, ha⟩ := jsonParseElemsDepth_of_val_after rfl hv1 ha1
                        obtain ⟨_, hle⟩ := (jsonParseDepth_bounds bs (bs.length + 1)).2.1 _ _ _ hel
                        have hel' := (jsonParseDepth_fuel_mono bs (bs.length + 1)).2.1 _ _ endPos
                          hel bs.length (by omega)
                        refine ⟨endPos, ?_, ha⟩
                        have hdEq : maxCap - st.stk.length = maxCap - (st.stk.length + 1) + 1 := by
                          omega
                        rw [hdEq]; unfold jsonParseDepthAux
                        simp [dite_eq_left hp, hb1, hb2, dite_eq_left hp2, hc, hel']
                      · cases hst
                  · cases hst
                · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hst
                  by_cases hb3 : (bs[jsonSkipWsAt bs st.pos] == 0x22) = true
                  · simp only [hb3, ↓reduceIte] at hst
                    cases hs : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) with
                    | none => simp [hs] at hst
                    | some p2 =>
                        simp only [hs, Option.some.injEq] at hst
                        exact finishAtom p2 _ _ hst.symm
                          (by unfold jsonParseDepthAux
                              simp [dite_eq_left hp, hb1, hb2, hb3, hs])
                  · simp only [hb3, Bool.false_eq_true, ↓reduceIte] at hst
                    by_cases hb4 : (bs[jsonSkipWsAt bs st.pos] == 0x74) = true
                    · simp only [hb4, ↓reduceIte] at hst
                      split at hst
                      · next hm =>
                        cases hst
                        exact finishAtom _ _ _ rfl
                          (by unfold jsonParseDepthAux
                              simp [dite_eq_left hp, hb1, hb2, hb3, hb4, hm])
                      · cases hst
                    · simp only [hb4, Bool.false_eq_true, ↓reduceIte] at hst
                      by_cases hb5 : (bs[jsonSkipWsAt bs st.pos] == 0x66) = true
                      · simp only [hb5, ↓reduceIte] at hst
                        split at hst
                        · next hm =>
                          cases hst
                          exact finishAtom _ _ _ rfl
                            (by unfold jsonParseDepthAux
                                simp [dite_eq_left hp, hb1, hb2, hb3, hb4, hb5, hm])
                        · cases hst
                      · simp only [hb5, Bool.false_eq_true, ↓reduceIte] at hst
                        by_cases hb6 : (bs[jsonSkipWsAt bs st.pos] == 0x6e) = true
                        · simp only [hb6, ↓reduceIte] at hst
                          split at hst
                          · next hm =>
                            cases hst
                            exact finishAtom _ _ _ rfl
                              (by unfold jsonParseDepthAux
                                  simp [dite_eq_left hp, hb1, hb2, hb3, hb4, hb5, hb6, hm])
                          · cases hst
                        · simp only [hb6, Bool.false_eq_true, ↓reduceIte] at hst
                          by_cases hb7 : (bs[jsonSkipWsAt bs st.pos] == 0x2d ||
                              isAsciiDigit bs[jsonSkipWsAt bs st.pos]) = true
                          · simp only [hb7, ↓reduceIte] at hst
                            cases hn : jsonScanNumberAt bs (jsonSkipWsAt bs st.pos) with
                            | none => simp [hn] at hst
                            | some p2 =>
                                simp only [hn, Option.some.injEq] at hst
                                exact finishAtom p2 _ _ hst.symm
                                  (by unfold jsonParseDepthAux
                                      simp [dite_eq_left hp, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hn])
                          · simp [hb7] at hst
            · cases hst
          · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hst
            by_cases hm1 : (st.mode == jsonModeAfter) = true
            · have hma : st.mode = jsonModeAfter := beq_iff_eq.mp hm1
              simp only [hm1, ↓reduceIte] at hst
              refine ⟨(fun hv => by rw [hma] at hv; cases hv), fun _ => ?_,
                fun _ hna => absurd hma hna⟩
              cases hstk : st.stk with
              | nil =>
                  simp only [hstk] at hst
                  split at hst
                  · next heq => exact beq_iff_eq.mp heq
                  · cases hst
              | cons frm rest =>
                  simp only [hstk] at hst
                  split at hst
                  · next hp =>
                    unfold JsonAfter; refine ⟨hp, ?_⟩
                    by_cases hfa : (frm == jsonFrmArr) = true
                    · simp only [hfa, ↓reduceIte] at hst ⊢
                      by_cases hbr : (bs[jsonSkipWsAt bs st.pos] == 0x5d) = true
                      · simp only [hbr, ↓reduceIte, Option.some.injEq] at hst; subst hst
                        simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
                        have hdep' : rest.length ≤ maxCap := by simp [hstk] at hdep; omega
                        exact Or.inl ⟨beq_iff_eq.mp hbr,
                          (jsonRun_sound h hdep' rfl (fun _ hna => absurd rfl hna)).2.1 rfl⟩
                      · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hst
                        by_cases hcom : (bs[jsonSkipWsAt bs st.pos] == 0x2c) = true
                        · simp only [hcom, ↓reduceIte, Option.some.injEq] at hst; subst hst
                          simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
                          have ih := (jsonRun_sound h (by simpa [hstk] using hdep) rfl
                            (fun hnv _ => absurd rfl hnv)).1 rfl
                          obtain ⟨p1, hv1, ha1⟩ := ih
                          have hfaEq : frm = jsonFrmArr := beq_iff_eq.mp hfa
                          dsimp only at hv1 ha1
                          rw [hfaEq] at hv1 ha1
                          obtain ⟨endPos, hel, ha⟩ :=
                            jsonParseElemsDepth_of_val_after rfl hv1 ha1
                          exact Or.inr ⟨beq_iff_eq.mp hcom, endPos, hel, ha⟩
                        · simp [hcom] at hst
                    · simp only [hfa, Bool.false_eq_true, ↓reduceIte] at hst ⊢
                      by_cases hbr : (bs[jsonSkipWsAt bs st.pos] == 0x7d) = true
                      · simp only [hbr, ↓reduceIte, Option.some.injEq] at hst; subst hst
                        simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
                        have hdep' : rest.length ≤ maxCap := by simp [hstk] at hdep; omega
                        exact Or.inl ⟨beq_iff_eq.mp hbr,
                          (jsonRun_sound h hdep' rfl (fun _ hna => absurd rfl hna)).2.1 rfl⟩
                      · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hst
                        by_cases hcom : (bs[jsonSkipWsAt bs st.pos] == 0x2c) = true
                        · simp only [hcom, ↓reduceIte, Option.some.injEq] at hst; subst hst
                          simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
                          have hne : frm ≠ jsonFrmArr := fun e => by simp [e] at hfa
                          have ih := (jsonRun_sound h (by simpa [hstk] using hdep) rfl
                            (fun _ _ => ⟨frm, rest, rfl, hne⟩)).2.2
                            (by dsimp only; decide) (by dsimp only; decide)
                          obtain ⟨rest', endPos, htl, hmem, ha⟩ := ih
                          dsimp only at htl hmem
                          simp only [List.tail_cons, List.length_cons] at htl hmem
                          subst rest'
                          exact Or.inr ⟨beq_iff_eq.mp hcom, endPos, hmem, ha⟩
                        · simp [hcom] at hst
                  · cases hst
            · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hst
              have hnv : st.mode ≠ jsonModeVal := fun e => by simp [e] at hm0
              have hna : st.mode ≠ jsonModeAfter := fun e => by simp [e] at hm1
              refine ⟨fun hv => absurd hv hnv, fun ha => absurd ha hna, fun _ _ => ?_⟩
              obtain ⟨frm, rest, hstk, hne⟩ := hkeyInv hnv hna
              cases hs : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) with
              | none => simp [hs] at hst
              | some p2 =>
                  simp only [hs] at hst
                  split at hst
                  · next hp3 =>
                    by_cases hcol : (bs[jsonSkipWsAt bs p2] == 0x3a) = true
                    · simp only [hcol, ↓reduceIte, Option.some.injEq] at hst; subst hst
                      simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨p4, hv4, ha4⟩ :=
                        (jsonRun_sound h hdep rfl (fun hnv _ => absurd rfl hnv)).1 rfl
                      obtain ⟨_, _⟩ := (jsonParseDepth_bounds bs (bs.length + 1)).1 _ _ p4 hv4
                      have hv4' := (jsonParseDepth_fuel_mono bs (bs.length + 1)).1 _ _ p4 hv4
                        bs.length (by omega)
                      dsimp only at ha4 hv4'
                      rw [hstk] at ha4 hv4'
                      simp only [List.length_cons] at hv4'
                      unfold JsonAfter at ha4
                      have hfaf : (frm == jsonFrmArr) = false := beq_false_of_ne hne
                      simp only [hfaf, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ha4
                      obtain ⟨h5, hcase⟩ := ha4
                      rcases hcase with ⟨hbr, hrest⟩ | ⟨hcom, endPos, htail, hrest⟩
                      · refine ⟨rest, jsonSkipWsAt bs p4 + 1, by simp [hstk], ?_, hrest⟩
                        rw [hstk]; unfold jsonParseDepthAux
                        simp [hs, dite_eq_left hp3, hcol, hv4', dite_eq_left h5, hbr]
                      · obtain ⟨_, _⟩ :=
                          (jsonParseDepth_bounds bs (bs.length + 1)).2.2 _ _ endPos htail
                        have htail' := (jsonParseDepth_fuel_mono bs (bs.length + 1)).2.2 _ _
                          endPos htail bs.length (by omega)
                        refine ⟨rest, endPos, by simp [hstk], ?_, hrest⟩
                        rw [hstk]; unfold jsonParseDepthAux
                        simp [hs, dite_eq_left hp3, hcol, hv4', dite_eq_left h5, hcom, htail']
                    · simp [hcol] at hst
                  · cases hst

private theorem jsonRun_step_cont {maxCap : Nat} {bs : List UInt8}
    {st st1 st2 : JsonScanSt}
    (hnd : st.done = false)
    (hnext : (jsonRun maxCap bs (bs.length - st2.pos + 1) st2).isSome = true)
    (hp : st1.pos = st2.pos) (hm : st1.mode = st2.mode)
    (hs : st1.stk = st2.stk) (hd : st1.done = false) (hd2 : st2.done = false)
    (hst : jsonStep maxCap bs st = some st1) :
    (jsonRun maxCap bs (bs.length - st.pos + 1) st).isSome = true := by
  have hprog := jsonStep_progress hnd hst
  rcases hprog with ⟨ht, _⟩ | ⟨_, hgt, hle⟩
  · rw [hd] at ht; cases ht
  · unfold jsonRun; rw [hst]; simp only [hd, Bool.false_eq_true, ↓reduceIte]
    rw [jsonRun_fuel_irrel maxCap bs (bs.length - st.pos) (bs.length - st1.pos + 1)
      st1 hd hle (by omega) (Nat.le_refl _)]
    rw [jsonRun_isSome_stats_irrel maxCap bs (bs.length - st1.pos + 1) st1 st2 hp hm hs
      (hd.trans hd2.symm), hp]
    exact hnext

private theorem jsonRun_step_finish {maxCap : Nat} {bs : List UInt8}
    {st : JsonScanSt} {p2 : Nat} (kind : Nat) (ec : Bool)
    (hnd : st.done = false)
    (hnext : (jsonRun maxCap bs (bs.length - p2 + 1)
      { st with pos := p2, mode := jsonModeAfter }).isSome = true)
    (hst : jsonStep maxCap bs st = some (jsonFinishVal st p2 kind ec)) :
    (jsonRun maxCap bs (bs.length - st.pos + 1) st).isSome = true :=
  jsonRun_step_cont (st1 := jsonFinishVal st p2 kind ec)
    (st2 := { st with pos := p2, mode := jsonModeAfter }) hnd hnext rfl rfl rfl hnd hnd hst

private theorem jsonParseDepth_run (maxCap : Nat) (bs : List UInt8) :
    ∀ fuel : Nat,
      (∀ d pos e (st : JsonScanSt),
        jsonParseValDepth d bs pos fuel = some e →
        st.mode = jsonModeVal → st.done = false → jsonSkipWsAt bs st.pos = pos →
        st.stk.length + d ≤ maxCap →
        (jsonRun maxCap bs (bs.length - e + 1) { st with pos := e, mode := jsonModeAfter }).isSome =
          true →
        (jsonRun maxCap bs (bs.length - st.pos + 1) st).isSome = true) ∧
      (∀ d pos e (st : JsonScanSt) (rest : List UInt8),
        jsonParseElemsDepth d bs pos fuel = some e →
        st.mode = jsonModeVal → st.done = false → jsonSkipWsAt bs st.pos = pos →
        st.stk = jsonFrmArr :: rest → st.stk.length + d ≤ maxCap →
        (jsonRun maxCap bs (bs.length - e + 1)
          { st with pos := e, mode := jsonModeAfter, stk := rest }).isSome = true →
        (jsonRun maxCap bs (bs.length - st.pos + 1) st).isSome = true) ∧
      (∀ d pos e (st : JsonScanSt) (rest : List UInt8),
        jsonParseMembersDepth d bs pos fuel = some e →
        st.mode = jsonModeObjKey → st.done = false → jsonSkipWsAt bs st.pos = pos →
        st.stk = jsonFrmObj :: rest → st.stk.length + d ≤ maxCap →
        (jsonRun maxCap bs (bs.length - e + 1)
          { st with pos := e, mode := jsonModeAfter, stk := rest }).isSome = true →
        (jsonRun maxCap bs (bs.length - st.pos + 1) st).isSome = true)
  | 0 => ⟨fun _ _ _ _ h => by simp [jsonParseDepthAux] at h,
          fun _ _ _ _ _ h => by simp [jsonParseDepthAux] at h,
          fun _ _ _ _ _ h => by simp [jsonParseDepthAux] at h⟩
  | fuel + 1 => by
      obtain ⟨ihV, ihE, ihM⟩ := jsonParseDepth_run maxCap bs fuel
      refine ⟨?_, ?_, ?_⟩
      · intro d pos e st hv hmv hnd hws hdep hcont
        unfold jsonParseDepthAux at hv
        split at hv
        · next hp =>
          dsimp only at hv
          by_cases hb1 : (bs[pos] == 0x7b) = true
          · simp only [hb1, ↓reduceIte] at hv
            split at hv
            · next hp2 =>
              by_cases hc : (bs[jsonSkipWsAt bs (pos + 1)] == 0x7d) = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at hv; subst e
                exact jsonRun_step_finish jsonKindObj true hnd hcont
                  (by simp [jsonStep, hmv, hws, dite_eq_left hp, hb1, dite_eq_left hp2, hc])
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv
                cases d with
                | zero => cases hv
                | succ d' =>
                    have hlt : st.stk.length < maxCap := by omega
                    let st1 : JsonScanSt :=
                      ⟨jsonSkipWsAt bs (pos + 1), jsonModeObjKey, jsonFrmObj :: st.stk,
                        (jsonRecordVal st jsonKindObj).1,
                        if (jsonFrmObj :: st.stk).length > st.maxDepth
                        then (jsonFrmObj :: st.stk).length else st.maxDepth,
                        (jsonRecordVal st jsonKindObj).2, false⟩
                    have hnext := ihM d' _ e st1 st.stk hv rfl rfl (jsonSkipWsAt_idemp bs (pos + 1))
                      rfl (by simp [st1]; omega)
                      (by rw [jsonRun_isSome_stats_irrel maxCap bs (bs.length - e + 1)
                            { st1 with pos := e, mode := jsonModeAfter, stk := st.stk }
                            { st with pos := e, mode := jsonModeAfter } rfl rfl rfl hnd.symm]
                          exact hcont)
                    exact jsonRun_step_cont hnd hnext rfl rfl rfl rfl rfl
                      (by simp [jsonStep, hmv, hws, dite_eq_left hp, hb1, dite_eq_left hp2, hc,
                            jsonPushFrame, hlt, st1, hnd])
            · cases hv
          · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hv
            by_cases hb2 : (bs[pos] == 0x5b) = true
            · simp only [hb2, ↓reduceIte] at hv
              split at hv
              · next hp2 =>
                by_cases hc : (bs[jsonSkipWsAt bs (pos + 1)] == 0x5d) = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at hv; subst e
                  exact jsonRun_step_finish jsonKindArr true hnd hcont
                    (by simp [jsonStep, hmv, hws, dite_eq_left hp, hb1, hb2, dite_eq_left hp2, hc])
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv
                  cases d with
                  | zero => cases hv
                  | succ d' =>
                      have hlt : st.stk.length < maxCap := by omega
                      let st1 : JsonScanSt :=
                        ⟨jsonSkipWsAt bs (pos + 1), jsonModeVal, jsonFrmArr :: st.stk,
                          (jsonRecordVal st jsonKindArr).1,
                          if (jsonFrmArr :: st.stk).length > st.maxDepth
                          then (jsonFrmArr :: st.stk).length else st.maxDepth,
                          (jsonRecordVal st jsonKindArr).2, false⟩
                      have hnext := ihE d' _ e st1 st.stk hv rfl rfl
                        (jsonSkipWsAt_idemp bs (pos + 1)) rfl (by simp [st1]; omega)
                        (by rw [jsonRun_isSome_stats_irrel maxCap bs (bs.length - e + 1)
                              { st1 with pos := e, mode := jsonModeAfter, stk := st.stk }
                              { st with pos := e, mode := jsonModeAfter } rfl rfl rfl hnd.symm]
                            exact hcont)
                      exact jsonRun_step_cont hnd hnext rfl rfl rfl rfl rfl
                        (by simp [jsonStep, hmv, hws, dite_eq_left hp, hb1, hb2, dite_eq_left hp2,
                              hc, jsonPushFrame, hlt, st1, hnd])
              · cases hv
            · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hv
              by_cases hb3 : (bs[pos] == 0x22) = true
              · simp only [hb3, ↓reduceIte] at hv
                exact jsonRun_step_finish jsonKindStr false hnd hcont
                  (by simp [jsonStep, hmv, hws, dite_eq_left hp, hb1, hb2, hb3, hv])
              · simp only [hb3, Bool.false_eq_true, ↓reduceIte] at hv
                by_cases hb4 : (bs[pos] == 0x74) = true
                · simp only [hb4, ↓reduceIte] at hv
                  split at hv
                  · next hm =>
                    cases hv
                    exact jsonRun_step_finish jsonKindBool false hnd hcont
                      (by simp [jsonStep, hmv, hws, dite_eq_left hp, hb1, hb2, hb3, hb4, hm])
                  · cases hv
                · simp only [hb4, Bool.false_eq_true, ↓reduceIte] at hv
                  by_cases hb5 : (bs[pos] == 0x66) = true
                  · simp only [hb5, ↓reduceIte] at hv
                    split at hv
                    · next hm =>
                      cases hv
                      exact jsonRun_step_finish jsonKindBool false hnd hcont
                        (by simp [jsonStep, hmv, hws, dite_eq_left hp, hb1, hb2, hb3, hb4, hb5, hm])
                    · cases hv
                  · simp only [hb5, Bool.false_eq_true, ↓reduceIte] at hv
                    by_cases hb6 : (bs[pos] == 0x6e) = true
                    · simp only [hb6, ↓reduceIte] at hv
                      split at hv
                      · next hm =>
                        cases hv
                        exact jsonRun_step_finish jsonKindNull false hnd hcont
                          (by simp [jsonStep, hmv, hws, dite_eq_left hp, hb1, hb2, hb3, hb4, hb5,
                                hb6, hm])
                      · cases hv
                    · simp only [hb6, Bool.false_eq_true, ↓reduceIte] at hv
                      by_cases hb7 : (bs[pos] == 0x2d || isAsciiDigit bs[pos]) = true
                      · simp only [hb7, ↓reduceIte] at hv
                        exact jsonRun_step_finish jsonKindNum false hnd hcont
                          (by simp [jsonStep, hmv, hws, dite_eq_left hp, hb1, hb2, hb3, hb4, hb5,
                                hb6, hb7, hv])
                      · simp [hb7] at hv
        · cases hv
      · intro d pos e st rest he hmv hnd hws hstk hdep hcont
        unfold jsonParseDepthAux at he
        cases hv : jsonParseValDepth d bs pos fuel with
        | none => simp [hv] at he
        | some p1 =>
            simp only [hv] at he
            refine ihV d pos p1 st hv hmv hnd hws hdep ?_
            split at he
            · next h2 =>
              by_cases hc1 : (bs[jsonSkipWsAt bs p1] == 0x5d) = true
              · simp only [hc1, ↓reduceIte, Option.some.injEq] at he; subst e
                exact jsonRun_step_cont hnd hcont rfl rfl rfl hnd hnd
                  (by simp [jsonStep, jsonModeAfter, jsonModeVal, hstk, dite_eq_left h2, hc1])
              · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at he
                by_cases hc2 : (bs[jsonSkipWsAt bs p1] == 0x2c) = true
                · simp only [hc2, ↓reduceIte] at he
                  let stN : JsonScanSt :=
                    { st with pos := jsonSkipWsAt bs p1 + 1, mode := jsonModeVal }
                  have hnext := ihE d _ e stN rest he rfl hnd rfl hstk hdep hcont
                  exact jsonRun_step_cont hnd hnext rfl rfl rfl hnd hnd
                    (by simp [jsonStep, jsonModeAfter, jsonModeVal, hstk, dite_eq_left h2,
                          hc1, hc2, stN])
                · simp [hc2] at he
            · cases he
      · intro d pos e st rest hm hmk hnd hws hstk hdep hcont
        unfold jsonParseDepthAux at hm
        cases hs : jsonScanStringAt bs pos with
        | none => simp [hs] at hm
        | some p1 =>
            simp only [hs] at hm
            split at hm
            · next h2 =>
              by_cases hcol : (bs[jsonSkipWsAt bs p1] == 0x3a) = true
              · simp only [hcol, ↓reduceIte] at hm
                let stV : JsonScanSt :=
                  { st with pos := jsonSkipWsAt bs p1 + 1, mode := jsonModeVal }
                refine jsonRun_step_cont hnd (st1 := stV) (st2 := stV) ?_ rfl rfl rfl hnd hnd
                  (by simp [jsonStep, hmk, jsonModeObjKey, jsonModeVal, jsonModeAfter, hws, hs,
                        dite_eq_left h2, hcol, stV])
                cases hv :
                  jsonParseValDepth d bs (jsonSkipWsAt bs (jsonSkipWsAt bs p1 + 1)) fuel with
                | none => simp [hv] at hm
                | some p4 =>
                    simp only [hv] at hm
                    refine ihV d _ p4 stV hv rfl hnd rfl hdep ?_
                    split at hm
                    · next h5 =>
                      by_cases hc1 : (bs[jsonSkipWsAt bs p4] == 0x7d) = true
                      · simp only [hc1, ↓reduceIte, Option.some.injEq] at hm; subst e
                        exact jsonRun_step_cont hnd hcont rfl rfl rfl hnd hnd
                          (by simp [jsonStep, jsonModeAfter, jsonModeVal, hstk, jsonFrmObj,
                                jsonFrmArr, dite_eq_left h5, hc1, stV])
                      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hm
                        by_cases hc2 : (bs[jsonSkipWsAt bs p4] == 0x2c) = true
                        · simp only [hc2, ↓reduceIte] at hm
                          let stK : JsonScanSt :=
                            { st with pos := jsonSkipWsAt bs p4 + 1, mode := jsonModeObjKey }
                          have hnext := ihM d _ e stK rest hm rfl hnd rfl hstk hdep hcont
                          exact jsonRun_step_cont hnd hnext rfl rfl rfl hnd hnd
                            (by simp [jsonStep, jsonModeAfter, jsonModeVal, hstk, jsonFrmObj,
                                  jsonFrmArr, dite_eq_left h5, hc1, hc2, stV, stK])
                        · simp [hc2] at hm
                    · cases hm
              · simp [hcol] at hm
            · cases hm

/-- Exact equivalence between the bounded iterative validator `jsonValidDepth` and the
depth-bounded recursive-descent RFC 8259 grammar `jsonGrammarValidDepth` (`≤ std3`). -/
theorem jsonValidDepth_iff_jsonGrammarValidDepth (maxCap : Nat) (bs : List UInt8) :
    jsonValidDepth maxCap bs = true ↔ jsonGrammarValidDepth maxCap bs = true := by
  constructor
  · intro h
    unfold jsonValidDepth jsonScanStatsSpec at h
    have ih := (jsonRun_sound h (Nat.zero_le maxCap) rfl (fun hnv _ => absurd rfl hnv)).1 rfl
    obtain ⟨endPos, hv, ha⟩ := ih
    simp only [List.length_nil, Nat.sub_zero] at hv
    have hend : jsonSkipWsAt bs endPos = bs.length := ha
    simp [jsonGrammarValidDepth, hv, hend]
  · intro h
    unfold jsonGrammarValidDepth at h
    cases hv : jsonParseValDepth maxCap bs (jsonSkipWsAt bs 0) (bs.length + 1) with
    | none => simp [hv] at h
    | some p1 =>
        simp only [hv, beq_iff_eq] at h
        let st0 : JsonScanSt := ⟨0, jsonModeVal, [], 0, 0, 0, false⟩
        have hcont : (jsonRun maxCap bs (bs.length - p1 + 1)
            { st0 with pos := p1, mode := jsonModeAfter }).isSome = true := by
          simp [jsonRun, jsonStep, jsonModeAfter, jsonModeVal, st0, h]
        have hrun := (jsonParseDepth_run maxCap bs (bs.length + 1)).1 maxCap (jsonSkipWsAt bs 0) p1
          st0 hv rfl rfl rfl (by simp [st0]) hcont
        simp only [st0, Nat.sub_zero] at hrun
        unfold jsonValidDepth jsonScanStatsSpec
        rw [jsonRun_fuel_irrel maxCap bs (bs.length + 2) (bs.length + 1) st0 rfl
          (Nat.zero_le _) (by omega) (by omega)]
        exact hrun

/-- Soundness of `jsonValidDepth` against the recursive-descent RFC 8259 reference grammar
`jsonGrammarValid` (`≤ std3`). -/
theorem jsonValidDepth_sound {maxCap : Nat} {bs : List UInt8}
    (h : jsonValidDepth maxCap bs = true) : jsonGrammarValid bs = true := by
  have hg := (jsonValidDepth_iff_jsonGrammarValidDepth maxCap bs).mp h
  unfold jsonGrammarValidDepth at hg; unfold jsonGrammarValid; dsimp only at hg ⊢
  cases hv : jsonParseValDepth maxCap bs (jsonSkipWsAt bs 0) (bs.length + 1) with
  | none => simp [hv] at hg
  | some p1 =>
      simp only [hv] at hg
      rw [(jsonParseDepth_to_parse bs (bs.length + 1)).1 maxCap (jsonSkipWsAt bs 0) p1 hv]
      exact hg

/-- Soundness of `jsonScanStatsSpec` against the RFC 8259 reference grammar `jsonGrammarValid`
(`≤ std3`). -/
theorem jsonScanStatsSpec_sound {maxCap : Nat} {bs : List UInt8} {stats : Nat × Nat × Nat}
    (h : jsonScanStatsSpec maxCap bs = some stats) : jsonGrammarValid bs = true :=
  jsonValidDepth_sound (maxCap := maxCap) (by simp [jsonValidDepth, h])

/-- Completeness of `jsonValidDepth` against `jsonGrammarValid` whenever `bs.length / 2 ≤ maxCap`
(`≤ std3`). -/
theorem jsonValidDepth_complete_of_len {maxCap : Nat} {bs : List UInt8}
    (hg : jsonGrammarValid bs = true) (hcap : bs.length / 2 ≤ maxCap) :
    jsonValidDepth maxCap bs = true := by
  refine (jsonValidDepth_iff_jsonGrammarValidDepth maxCap bs).mpr ?_
  unfold jsonGrammarValid at hg; unfold jsonGrammarValidDepth; dsimp only at hg ⊢
  cases hv : jsonParseVal bs (jsonSkipWsAt bs 0) (bs.length + 1) with
  | none => simp [hv] at hg
  | some p1 =>
      simp only [hv] at hg
      obtain ⟨_, hle, hd⟩ := (jsonParse_to_depth bs (bs.length + 1)).1 (jsonSkipWsAt bs 0) p1 hv
      rw [hd maxCap (by omega)]
      exact hg

/-- Unconditional equivalence between the iterative validator `jsonValid` and the
recursive-descent RFC 8259 reference grammar `jsonGrammarValid` (`≤ std3`). -/
theorem jsonValid_eq_jsonGrammarValid (bs : List UInt8) :
    jsonValid bs = jsonGrammarValid bs := by
  cases h : jsonGrammarValid bs with
  | true => exact jsonValidDepth_complete_of_len h (Nat.div_le_self _ _)
  | false =>
      cases hv : jsonValid bs with
      | false => rfl
      | true => have := jsonValidDepth_sound hv; rw [h] at this; cases this

#assert_std3 jsonValidDepth_iff_jsonGrammarValidDepth
#assert_std3 jsonValidDepth_sound
#assert_std3 jsonScanStatsSpec_sound
#assert_std3 jsonValidDepth_complete_of_len
#assert_std3 jsonValid_eq_jsonGrammarValid

end

end LeanQbe.T.Examples.Codecs
