/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import LeanQbe.T.Examples.Sundance.Tactic.Form
public meta import SundanceTactic.Preprocess
public meta import SundanceTactic.Reify
public meta import SundanceTactic.Solve

/-!
# SAT countermodel decoder and pretty-printer for `by sundance` (`SundanceTactic/Model.lean`)

Pure `MetaM` decoder and formatter for the validated binary SAT models emitted by Sundance's
engines (`SUND_FLAG_MODEL_CHECKED`):
* `SATM` (`0x4D544153`): propositional assignments (`vals[s + 1] != 0`);
* `LRMD` (`0x444D524C`) + optional 8-byte-aligned `UFT1` (`0x31544655`): `Bool`/`Int`/`Real`
  entries and `QF_UFLIA` function tables;
* `BVMD` (`0x444D5642`): fixed-width `BitVec w` (and `Bool`) multi-limb assignments;
* `UFMD` (`0x444D4655`): uninterpreted-sort domain elements and congruence-closed UF tables;
* `DTMD` (`0x444D5444`): `UFMD` entries preceded by datatype classes (constructor symbol and
  argument classes of each class), rendered as constructor terms;
* `ABVM` (`0x4D564241`): `BvTheoryElim` concrete `Bool`/`BitVec` values and `QF_UFBV` tables.

`formatCountermodel` maps each symbol ID back to `Reified.symInfo`, unwraps `Preprocess` and
`propInd` helpers, translates lowered `mixUflia` uninterpreted-sort integers back to `u!{z}`, and
renders `propInd` / `natLiftPred` predicates as `True`/`False`.
-/

set_option autoImplicit false

namespace SundanceTactic

public meta section

open Lean Meta LeanQbe.T.Examples.Sundance.Tactic

/-- `"SATM"` model magic (`0x4D544153`). -/
def satmMagic : Nat := 0x4D544153

/-- `"BVMD"` model magic (`0x444D5642`). -/
def bvmdMagic : Nat := 0x444D5642

/-- `"LRMD"` model magic (`0x444D524C`). -/
def lrmdMagic : Nat := 0x444D524C

/-- `"UFT1"` trailing function-table magic (`0x31544655`). -/
def uft1Magic : Nat := 0x31544655

/-- `"UFMD"` model magic (`0x444D4655`). -/
def ufmdMagic : Nat := 0x444D4655

/-- `"ABVM"` model magic (`0x4D564241`). -/
def abvmMagic : Nat := 0x4D564241

/-- Decoded value of one `CPC1` symbol entry across `SATM`, `LRMD`+`UFT1`, `BVMD`, `UFMD`, and
`ABVM`. -/
inductive ModelVal where
  | bool (b : Bool)
  | int (z : Int)
  | rat (num : Int) (den : Nat)
  | bv (w val : Nat)
  | dom (id : Nat)
  | fnTable (rows : Array (Array ModelVal × ModelVal))
  | abvFnTable (arity : Nat) (rows : Array (Array UInt64))
  deriving Repr, BEq, Inhabited

/-- Round `n` up to the next multiple of 8. -/
def align8 (n : Nat) : Nat :=
  ((n + 7) / 8) * 8

/-- Little-endian `u64` at byte offset `o`. -/
def rdU64 (b : ByteArray) (o : Nat) : UInt64 :=
  (rdU32 b o).toUInt64 ||| ((rdU32 b (o + 4)).toUInt64 <<< 32)

/-- Unsigned `Nat` from `n` little-endian `u64` limbs starting at byte offset `off`. -/
def rdLimbsNat (b : ByteArray) (off n : Nat) : Nat := Id.run do
  let mut acc : Nat := 0
  let mut k := n
  while k > 0 do
    k := k - 1
    acc := (acc <<< 64) + (rdU64 b (off + k * 8)).toNat
  return acc

/-- Decode a `"SATM"` propositional model (`vals[s + 1] != 0` for symbol `s`). -/
def parseSatm (b : ByteArray) : Option (Array (Nat × ModelVal)) := do
  guard (b.size ≥ 8 && rdU32 b 0 == satmMagic)
  let mv := rdU32 b 4
  guard (mv > 0 && 8 + mv ≤ b.size)
  let mut out : Array (Nat × ModelVal) := Array.mkEmpty (mv - 1)
  for s in [:mv - 1] do
    out := out.push (s, .bool (b[8 + s + 1]! != 0))
  return out

/-- Decode one `LRMD` / `UFT1` `sundance_lira_write_rat_entry` record at `pos < tot`. -/
def parseRatRecord (b : ByteArray) (tot pos : Nat) : Option (Nat × ModelVal × Nat) := do
  guard (pos + 16 ≤ tot)
  let sid := rdU32 b pos
  let sk := rdU32 b (pos + 4)
  let w2 := rdU32 b (pos + 8)
  let w3 := rdU32 b (pos + 12)
  let pos := pos + 16
  if sk == 0 then
    return (sid, .bool (w2 != 0), pos)
  guard (sk == 1 || sk == 2)
  let neg := (w2 &&& 0x80000000) != 0
  let nNum := w2 &&& 0x7FFFFFFF
  let nDen := w3
  guard (nDen > 0 && pos + (nNum + nDen) * 8 ≤ tot)
  let numMag := rdLimbsNat b pos nNum
  let denMag := rdLimbsNat b (pos + nNum * 8) nDen
  guard (denMag > 0)
  if sk == 1 then guard (denMag == 1)
  let num : Int := if neg && numMag != 0 then -Int.ofNat numMag else Int.ofNat numMag
  let val : ModelVal := if denMag == 1 then .int num else .rat num denMag
  return (sid, val, pos + (nNum + nDen) * 8)

/-- Decode an `"LRMD"` arithmetic model together with any trailing `"UFT1"` function tables. -/
def parseLrmd (b : ByteArray) : Option (Array (Nat × ModelVal)) := do
  guard (b.size ≥ 16 && rdU32 b 0 == lrmdMagic && rdU32 b 4 == 1)
  let nEnt := rdU32 b 8
  let tot := rdU32 b 12
  guard (16 ≤ tot && tot ≤ b.size)
  let mut pos := 16
  let mut out : Array (Nat × ModelVal) := Array.mkEmpty nEnt
  for _ in [:nEnt] do
    let (sid, val, pos') ← parseRatRecord b tot pos
    out := out.push (sid, val)
    pos := pos'
  let apos := align8 pos
  if apos + 8 ≤ tot && rdU32 b apos == uft1Magic then
    let nUf := rdU32 b (apos + 4)
    pos := apos + 8
    for _ in [:nUf] do
      guard (pos + 16 ≤ tot)
      let symId := rdU32 b pos
      let ar := rdU32 b (pos + 4)
      let rsk := rdU32 b (pos + 8)
      let nRows := rdU32 b (pos + 12)
      guard (ar > 0 && (rsk == 1 || rsk == 2))
      pos := pos + 16
      let mut rows : Array (Array ModelVal × ModelVal) := Array.mkEmpty nRows
      for _ in [:nRows] do
        let mut args : Array ModelVal := Array.mkEmpty ar
        for _ in [:ar] do
          let (_, aval, pos') ← parseRatRecord b tot pos
          args := args.push aval
          pos := pos'
        let (_, rval, pos') ← parseRatRecord b tot pos
        pos := pos'
        rows := rows.push (args, rval)
      out := out.push (symId, .fnTable rows)
  guard (pos ≤ tot)
  return out

/-- Decode a `"BVMD"` bitvector model. -/
def parseBvmd (b : ByteArray) : Option (Array (Nat × ModelVal)) := do
  guard (b.size ≥ 16 && rdU32 b 0 == bvmdMagic && rdU32 b 4 == 1)
  let nv := rdU32 b 8
  let tot := rdU32 b 12
  guard (16 ≤ tot && tot ≤ b.size)
  let mut pos := 16
  let mut out : Array (Nat × ModelVal) := Array.mkEmpty nv
  for _ in [:nv] do
    guard (pos + 16 ≤ tot)
    let sid := rdU32 b pos
    let vw := rdU32 b (pos + 4)
    let nl := rdU32 b (pos + 8)
    pos := pos + 16
    guard (vw > 0 && nl == (vw + 63) / 64 && pos + nl * 8 ≤ tot)
    let val := (rdLimbsNat b pos nl) % (2 ^ vw)
    out := out.push (sid, .bv vw val)
    pos := pos + nl * 8
  guard (pos == tot)
  return out

/-- Resolve a scalar `UFMD` `.dom id` against `kind = 5` rational domain IDs. -/
def resolveDomAtom (domRats : Std.HashMap Nat ModelVal) : ModelVal → ModelVal
  | .dom id => domRats.getD id (.dom id)
  | v => v

/-- Resolve `UFMD` `kind = 5` rational domain IDs inside `ModelVal`. -/
def resolveDomVal (domRats : Std.HashMap Nat ModelVal) : ModelVal → ModelVal
  | .dom id => domRats.getD id (.dom id)
  | .fnTable rows =>
    .fnTable (rows.map fun (args, ret) =>
      (args.map (resolveDomAtom domRats), resolveDomAtom domRats ret))
  | v => v

/-- `"DTMD"` model magic (`0x444D5444`). -/
def dtmdMagic : Nat := 0x444D5444

/-- Decode `nEnt` `UFMD` entries starting at byte `pos0` (of `tot` bytes), with the values of
the numeric domain elements. -/
def parseUfEntries (b : ByteArray) (pos0 nEnt tot : Nat) :
    Option (Array (Nat × ModelVal) × Std.HashMap Nat ModelVal) := do
  let mut pos := pos0
  let mut out : Array (Nat × ModelVal) := Array.mkEmpty nEnt
  let mut domRats : Std.HashMap Nat ModelVal := {}
  for _ in [:nEnt] do
    guard (pos + 16 ≤ tot)
    let sid := rdU32 b pos
    let kind := rdU32 b (pos + 4)
    let w2 := rdU32 b (pos + 8)
    let w3 := rdU32 b (pos + 12)
    pos := pos + 16
    if kind == 0 then
      out := out.push (sid, .bool (w2 != 0))
    else if kind == 1 then
      out := out.push (sid, .dom w2)
    else if kind == 2 then
      let ar := w2 &&& 0xFFFF
      let nRows := w2 >>> 16
      let abytes := align8 (nRows * (ar + 1) * 4)
      guard (ar > 0 && pos + abytes ≤ tot)
      let mut rows : Array (Array ModelVal × ModelVal) := Array.mkEmpty nRows
      for r in [:nRows] do
        let base := pos + r * (ar + 1) * 4
        let mut args : Array ModelVal := Array.mkEmpty ar
        for c in [:ar] do
          args := args.push (.dom (rdU32 b (base + c * 4)))
        let ret := ModelVal.dom (rdU32 b (base + ar * 4))
        rows := rows.push (args, ret)
      out := out.push (sid, .fnTable rows)
      pos := pos + abytes
    else if kind == 3 then
      guard (pos + w2 * 8 ≤ tot)
      pos := pos + w2 * 8
    else if kind == 4 then
      pure ()
    else if kind == 5 then
      let neg := (w2 &&& 0x80000000) != 0
      let nNum := w2 &&& 0x7FFFFFFF
      let nDen := w3
      guard (nDen > 0 && pos + (nNum + nDen) * 8 ≤ tot)
      let numMag := rdLimbsNat b pos nNum
      let denMag := rdLimbsNat b (pos + nNum * 8) nDen
      guard (denMag > 0)
      let num : Int := if neg && numMag != 0 then -Int.ofNat numMag else Int.ofNat numMag
      let rval : ModelVal := if denMag == 1 then .int num else .rat num denMag
      domRats := domRats.insert sid rval
      pos := pos + (nNum + nDen) * 8
    else
      failure
  guard (pos ≤ tot)
  if domRats.isEmpty then return (out, domRats)
  return (out.map fun (sid, v) => (sid, resolveDomVal domRats v), domRats)

/-- Decode a `"UFMD"` uninterpreted-function model. -/
def parseUfmd (b : ByteArray) : Option (Array (Nat × ModelVal)) := do
  guard (b.size ≥ 16 && rdU32 b 0 == ufmdMagic && rdU32 b 4 == 1)
  let tot := rdU32 b 12
  guard (16 ≤ tot && tot ≤ b.size)
  return (← parseUfEntries b 16 (rdU32 b 8) tot).1

/-- A datatype class of a `DTMD` model: constructor symbol and argument classes. -/
structure DtClass where
  csym : Nat
  args : Array Nat

/-- Decode a `"DTMD"` model: `UFMD` entries, datatype classes, numeric domain values. -/
def parseDtmd (b : ByteArray) :
    Option (Array (Nat × ModelVal) × Std.HashMap Nat DtClass × Std.HashMap Nat ModelVal) := do
  guard (b.size ≥ 24 && rdU32 b 0 == dtmdMagic && rdU32 b 4 == 1)
  let tot := rdU32 b 12
  guard (24 ≤ tot && tot ≤ b.size)
  let nCls := rdU32 b 16
  let mut pos := 24
  let mut cls : Std.HashMap Nat DtClass := {}
  for _ in [:nCls] do
    guard (pos + 16 ≤ tot)
    let eid := rdU32 b pos
    let csym := rdU32 b (pos + 8)
    let car := rdU32 b (pos + 12)
    pos := pos + 16
    guard (pos + car * 4 ≤ tot)
    let args := (Array.range car).map fun j => rdU32 b (pos + j * 4)
    pos := pos + car * 4
    cls := cls.insert eid { csym, args }
  let (out, domRats) ← parseUfEntries b (align8 pos) (rdU32 b 8) tot
  return (out, cls, domRats)

/-- Decode an `"ABVM"` (`QF_UFBV` / `QF_ABV`) model. -/
def parseAbvm (b : ByteArray) : Option (Array (Nat × ModelVal)) := do
  guard (b.size ≥ 16 && rdU32 b 0 == abvmMagic && rdU32 b 4 == 1)
  let nEnt := rdU32 b 8
  let tot := rdU32 b 12
  guard (16 ≤ tot && tot ≤ b.size && tot % 8 == 0)
  let mut pos := 16
  let mut out : Array (Nat × ModelVal) := Array.mkEmpty nEnt
  for _ in [:nEnt] do
    guard (pos + 16 ≤ tot)
    let sy := rdU32 b pos
    let kind := rdU32 b (pos + 4)
    let w2 := rdU32 b (pos + 8)
    let w3 := rdU32 b (pos + 12)
    pos := pos + 16
    if kind == 0 then
      guard (w2 ≤ 1 && w3 == 0)
      out := out.push (sy, .bool (w2 != 0))
    else if kind == 1 then
      let nl := (w2 + 63) / 64
      guard (w2 > 0 && w3 == nl && pos + nl * 8 ≤ tot)
      let val := (rdLimbsNat b pos nl) % (2 ^ w2)
      out := out.push (sy, .bv w2 val)
      pos := pos + nl * 8
    else if kind == 2 then
      let ar := w2 &&& 0xFFFF
      let nr := w2 >>> 16
      let rowLimbs := w3
      guard (ar > 0 && rowLimbs > 0 && pos + nr * rowLimbs * 8 ≤ tot)
      let mut rows : Array (Array UInt64) := Array.mkEmpty nr
      for _ in [:nr] do
        let mut row : Array UInt64 := Array.mkEmpty rowLimbs
        for l in [:rowLimbs] do
          row := row.push (rdU64 b (pos + l * 8))
        rows := rows.push row
        pos := pos + rowLimbs * 8
      out := out.push (sy, .abvFnTable ar rows)
    else if kind == 3 then
      guard (pos + w3 * 8 ≤ tot)
      pos := pos + w3 * 8
    else
      failure
  guard (pos == tot)
  return out

/-- Decode a Sundance binary SAT model (`SATM`, `LRMD`+`UFT1`, `BVMD`, `UFMD`, or `ABVM`). -/
def parseModel (bytes : ByteArray) : Option (Array (Nat × ModelVal)) := do
  guard (bytes.size ≥ 8)
  let magic := rdU32 bytes 0
  if magic == satmMagic then parseSatm bytes
  else if magic == lrmdMagic then parseLrmd bytes
  else if magic == bvmdMagic then parseBvmd bytes
  else if magic == ufmdMagic then parseUfmd bytes
  else if magic == dtmdMagic then (parseDtmd bytes).map (·.1)
  else if magic == abvmMagic then parseAbvm bytes
  else none

/-- Return-value translation mode for a symbol (handling `propInd` and `natLiftPred` indicators). -/
inductive RetMode where
  | srt (s : Srt)
  | propInd
  | natPred

/-- Default rendered value of a sort (matching `Driver.lean` unassigned-symbol defaults). -/
def defaultSrtStr : Srt → String
  | .bool => "False"
  | .int => "0"
  | .usort _ => "u!0"
  | .dt _ => "dt!0"
  | .bv w => reprStr (BitVec.ofNat w 0)

/-- Default rendered return value for `RetMode`. -/
def defaultRetStr : RetMode → String
  | .srt s => defaultSrtStr s
  | .propInd | .natPred => "False"

/-- Render a scalar `ModelVal` at unlowered goal sort `s`. -/
def formatScalar (v : ModelVal) (s : Srt) : Option String :=
  match s, v with
  | .bool, .bool b => some (if b then "True" else "False")
  | .bool, .bv 1 val => some (if val != 0 then "True" else "False")
  | .bool, .dom id => some (if id != 0 then "True" else "False")
  | .bool, .int z => some (if z != 0 then "True" else "False")
  | .int, .int z => some s!"{z}"
  | .int, .rat num den => some (if den == 1 then s!"{num}" else s!"{num}/{den}")
  | .int, .dom id => some s!"{id}"
  | .usort _, .dom id => some s!"u!{id}"
  | .usort _, .int z => some s!"u!{z}"
  | .usort _, .rat num 1 => some s!"u!{num}"
  | .bv w, .bv _ val => some (reprStr (BitVec.ofNat w val))
  | _, _ => none

/-- Render a function-table return cell under `RetMode`. -/
def formatRetCell (v : ModelVal) : RetMode → Option String
  | .srt s => formatScalar v s
  | .propInd =>
    match v with
    | .int z => some (if z == 1 then "True" else "False")
    | .rat num 1 => some (if num == 1 then "True" else "False")
    | _ => none
  | .natPred =>
    match v with
    | .int z => some (if 1 ≤ z then "True" else "False")
    | .rat num 1 => some (if 1 ≤ num then "True" else "False")
    | _ => none

/-- Unwrap `fun x₁ … xₖ => propInd (head x₁ … xₖ)` back to `head`. -/
def unwrapPropInd? (e : Expr) (arity : Nat) : Option Expr := do
  guard (arity > 0)
  let mut cur := e
  for _ in [:arity] do
    let .lam _ _ b _ := cur | failure
    cur := b
  let_expr propInd app := cur | failure
  let mut fn := app
  for i in [:arity] do
    let .app f (.bvar idx) := fn | failure
    guard (idx == i)
    fn := f
  guard (!fn.hasLooseBVars)
  return fn

/-- Unwrap `Preprocess` and `propInd` wrappers on `info`, returning `(displayExpr, retMode)`. -/
def unwrapSym (info : SymInfo) : Expr × RetMode :=
  let e := info.expr
  if info.isAtom then
    if e.isAppOfArity ``natAtom 1 || e.isAppOfArity ``natPropAtom 1 ||
        e.isAppOfArity ``natIntAtom 1 then
      (e.appArg!, .srt info.sig.ret)
    else
      (e, .srt info.sig.ret)
  else if let some fn := unwrapPropInd? e info.sig.args.length then
    (fn, .propInd)
  else if e.isAppOfArity ``natLiftPred 1 then
    (e.appArg!, .natPred)
  else if e.isAppOfArity ``natLiftNatFn 1 || e.isAppOfArity ``natLiftIntFn 1 then
    (e.appArg!, .srt info.sig.ret)
  else
    (e, .srt info.sig.ret)

/-- Number of `u64` limbs used by `ABVM` for `s`. -/
def abvLimbsForSrt : Srt → Option Nat
  | .bool => some 1
  | .bv w => if w > 0 then some ((w + 63) / 64) else none
  | _ => none

/-- Unsigned `Nat` from `n` little-endian `u64` limbs in `limbs[off .. off + n)`. -/
def sliceLimbsNat (limbs : Array UInt64) (off n : Nat) : Nat := Id.run do
  let mut acc : Nat := 0
  let mut k := n
  while k > 0 do
    k := k - 1
    acc := (acc <<< 64) + limbs[off + k]!.toNat
  return acc

/-- Render one `ABVM` `u64`-limb cell at sort `s`, returning `(rendered, nextOff)`. -/
def formatAbvCell (limbs : Array UInt64) (off : Nat) (s : Srt) : Option (String × Nat) := do
  let nl ← abvLimbsForSrt s
  guard (off + nl ≤ limbs.size)
  let str ← match s with
    | .bool => some (if limbs[off]! != 0 then "True" else "False")
    | .bv w => some (reprStr (BitVec.ofNat w ((sliceLimbsNat limbs off nl) % (2 ^ w))))
    | _ => none
  return (str, off + nl)

/-- Format deduplicated `(args ↦ ret)` table rows (capped at `maxRows`). -/
def joinFnRows (pairs : Array (Array String × String)) (retMode : RetMode)
    (maxRows : Nat := 16) : String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut entries : Array String := #[]
  for (args, ret) in pairs do
    let lhs := if h : args.size = 1 then args[0] else s!"({", ".intercalate args.toList})"
    let item := s!"{lhs} ↦ {ret}"
    unless seen.contains item do
      seen := seen.insert item
      entries := entries.push item
  if entries.isEmpty then
    return s!"[_ ↦ {defaultRetStr retMode}]"
  let shown := if entries.size > maxRows then
      (entries.extract 0 maxRows).toList ++ ["…"]
    else
      entries.toList
  return s!"[{", ".intercalate shown}]"

/-- Render a function symbol's `ModelVal` against its signature and `RetMode`. -/
def formatFnVal (v : ModelVal) (sig : FnSig) (retMode : RetMode) : Option String := do
  match v with
  | .fnTable rows =>
    let mut pairs : Array (Array String × String) := Array.mkEmpty rows.size
    for (aval, rval) in rows do
      guard (aval.size == sig.args.length)
      let mut argStrs : Array String := Array.mkEmpty aval.size
      for (a, s) in aval.toList.zip sig.args do
        argStrs := argStrs.push (← formatScalar a s)
      let retStr ← formatRetCell rval retMode
      pairs := pairs.push (argStrs, retStr)
    return joinFnRows pairs retMode
  | .abvFnTable arity rows =>
    guard (arity == sig.args.length)
    let .srt retSrt := retMode | failure
    let mut pairs : Array (Array String × String) := Array.mkEmpty rows.size
    for row in rows do
      let mut off := 0
      let mut argStrs : Array String := Array.mkEmpty arity
      for s in sig.args do
        let (astr, off') ← formatAbvCell row off s
        argStrs := argStrs.push astr
        off := off'
      let (rstr, endOff) ← formatAbvCell row off retSrt
      guard (endOff == row.size)
      pairs := pairs.push (argStrs, rstr)
    return joinFnRows pairs retMode
  | _ => none

/-- The value of class `v` at sort `s` as a term: constructors from `r.symInfo` applied to their
argument values (`fuel` bounds the depth); `v!k` is an `Int` class `k` without a value in the
model. -/
def dtValExpr (r : Reified) (cls : Std.HashMap Nat DtClass) (domRats : Std.HashMap Nat ModelVal) :
    Nat → Srt → ModelVal → Option Expr
  | 0, _, _ => none
  | fuel + 1, s, v =>
    match s, v with
    | .dt _, .dom eid => do
      let c ← cls[eid]?
      let info ← r.symInfo[c.csym]?
      guard (info.sig.args.length == c.args.size)
      let args ← (c.args.toList.zip info.sig.args).mapM fun (a, s) =>
        dtValExpr r cls domRats fuel s (.dom a)
      return mkAppN info.expr args.toArray
    | .int, .dom eid =>
      match domRats[eid]? with
      | some (.int z) => some (toExpr z)
      | _ => some (mkConst (.mkSimple s!"v!{eid}"))
    | .int, .int z => some (toExpr z)
    | .bv w, .bv _ val => some (toExpr (BitVec.ofNat w val))
    | .usort _, .dom id => some (mkConst (.mkSimple s!"u!{id}"))
    | _, _ => none

/-- Pretty-print a binary SAT model against `r.symInfo` (atoms first, then function tables). -/
def formatCountermodel (r : Reified) (model : ByteArray) (maxEntries : Nat := 32) :
    MetaM (Option MessageData) := do
  if r.symInfo.isEmpty then return none
  let some entries := parseModel model | return none
  let (cls, domRats) := (parseDtmd model).map (fun (_, c, d) => (c, d)) |>.getD ({}, {})
  let mut bySid : Std.HashMap Nat ModelVal := {}
  for (sid, v) in entries do
    if sid < r.symInfo.size then
      bySid := bySid.insert sid v
  let mut lines : Array MessageData := #[]
  for (info, sid) in r.symInfo.zipIdx do
    if !info.isAtom then continue
    let (dispE, _) := unwrapSym info
    if let (.dt _, some v) := (info.sig.ret, bySid[sid]?) then
      if let some e := dtValExpr r cls domRats 16 info.sig.ret v then
        let fmt ← withOptions (·.set `pp.fieldNotation.generalized false) (ppExpr e)
        lines := lines.push m!"  {dispE} := {fmt}"
        continue
    let valStr := match bySid[sid]? with
      | some v => (formatScalar v info.sig.ret).getD (defaultSrtStr info.sig.ret)
      | none => defaultSrtStr info.sig.ret
    lines := lines.push m!"  {dispE} := {valStr}"
  for (info, sid) in r.symInfo.zipIdx do
    if info.isAtom || info.isDtFn then continue
    let (dispE, retMode) := unwrapSym info
    let valStr := match bySid[sid]? with
      | some v => (formatFnVal v info.sig retMode).getD s!"[_ ↦ {defaultRetStr retMode}]"
      | none => s!"[_ ↦ {defaultRetStr retMode}]"
    lines := lines.push m!"  {dispE} := {valStr}"
  if lines.isEmpty then return none
  let outLines := if lines.size > maxEntries then
      (lines.extract 0 maxEntries).toList ++ [m!"  … ({lines.size - maxEntries} more)"]
    else
      lines.toList
  return some (MessageData.joinSep outLines "\n")

end

end SundanceTactic
