module

public import BvDecideQbe.Encode
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit
public import Std.Data.HashMap

/-!
# Untrusted `BVLogicalExpr` -> `CEC2` AIG Problem Encoder (`BvDecideQbe.CecEncode`)

Bitblasts `Std.Tactic.BVDecide.BVLogicalExpr` via `BVExpr.bitblast.go` / `BVLogicalExpr.bitblast`
into the `CEC2` combinational equivalence problem format (`magic = 0x32434543`, `ver = 2`):
- For unconditional `BitVec w` equality miters (`.not (.literal (.bin (w := w) lhs .eq rhs))`
  with `1 ≤ w ≤ 65536`), bitblasts `lhs` and `rhs` into one shared AIG and emits `w` output
  literal pairs `[(lhs[i], rhs[i])]`.
- For general `BVLogicalExpr`, bitblasts `bvExpr.bitblast` and emits single output pair
  `[(rootLit, 0)]` asserting `root ≡ false`.
- Assigns `CEC2` primary inputs `1 .. nPi` in 1-to-1 correspondence with `Encode.encodeForProver`'s
  `(varTable, atomBase)` so `OP_CEX_PI` counterexamples map straight into
  `Counterexample.reconstructValidatedCounterExampleCore`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe

open Std.Tactic.BVDecide
open Std.Internal.Sat

def cec2Magic : UInt32 := 0x32434543
def cec2Version : UInt32 := 2
def cecMaxOut : Nat := 65536
def cecWireMaxOut : Nat := 1048576
def aigerMaxM : Nat := 0x03FFFFFE
def bvp1MagicVal : Nat := 0x31505642
def bvp1VersionVal : Nat := 1
def bvpU32Bound : Nat := 4294967296

/-- Encoded `CEC2` problem ready for `CecHints` and verified `cec_check_bytes`. -/
structure CecProbData where
  nPi : Nat
  gates : Array (UInt32 × UInt32)
  outs : Array (UInt32 × UInt32)
  bytes : ByteArray
  deriving Inhabited

@[inline] private def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  (((ba.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
    (w >>> 24).toUInt8

private def packCec2Prob (nPi : Nat) (gates outs : Array (UInt32 × UInt32)) : ByteArray := Id.run do
  let nWords := 5 + 2 * gates.size + 2 * outs.size
  let mut ba := ByteArray.emptyWithCapacity (nWords * 4)
  ba := pushU32LE ba cec2Magic
  ba := pushU32LE ba cec2Version
  ba := pushU32LE ba nPi.toUInt32
  ba := pushU32LE ba gates.size.toUInt32
  ba := pushU32LE ba outs.size.toUInt32
  for (l0, l1) in gates do
    ba := pushU32LE ba l0
    ba := pushU32LE ba l1
  for (ol, or_) in outs do
    ba := pushU32LE ba ol
    ba := pushU32LE ba or_
  return ba

private structure PiAssignState where
  piMap : Std.HashMap (Nat × Nat × Nat) Nat := {}
  nextPi : Nat := 1

private def initPiAssign (varTable : Array (Nat × Nat)) (atomBase : Array Nat)
    (totalAtomBits : Nat) : PiAssignState := Id.run do
  let mut mp : Std.HashMap (Nat × Nat × Nat) Nat :=
    Std.HashMap.emptyWithCapacity totalAtomBits
  let n := min varTable.size atomBase.size
  for h : k in [:n] do
    have hk1 : k < varTable.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_left _ _)
    have hk2 : k < atomBase.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _)
    let (bvIdx, w) := varTable[k]
    let base := atomBase[k]
    for j in [:w] do
      mp := mp.insert (bvIdx, w, j) (base + j)
  return { piMap := mp, nextPi := totalAtomBits + 1 }

private def remapAigDecls (decls : Array (AIG.Decl BVBit)) (piInit : PiAssignState) :
    Nat × Array (UInt32 × UInt32) × Array UInt32 := Id.run do
  let mut st := piInit
  let mut piCount := piInit.nextPi - 1
  -- Pre-scan atoms first so all PIs have IDs ≤ nPi before allocating gate IDs `nPi + 1 + gIdx`.
  for d in decls do
    if let .atom b := d then
      let key := (b.var, b.w, b.idx.val)
      if !st.piMap.contains key then
        let piId := st.nextPi
        st := { piMap := st.piMap.insert key piId, nextPi := piId + 1 }
        piCount := piId
  let mut nodeLit : Array UInt32 := Array.emptyWithCapacity decls.size
  let mut gates : Array (UInt32 × UInt32) := Array.emptyWithCapacity decls.size
  for d in decls do
    match d with
    | .false =>
      nodeLit := nodeLit.push 0
    | .atom b =>
      let piId := st.piMap.getD (b.var, b.w, b.idx.val) 0
      nodeLit := nodeLit.push (UInt32.ofNat (2 * piId))
    | .gate l r =>
      let lBase := nodeLit.getD l.gate 0
      let rBase := nodeLit.getD r.gate 0
      let lLit := if l.invert then lBase ^^^ 1 else lBase
      let rLit := if r.invert then rBase ^^^ 1 else rBase
      let gid := piCount + 1 + gates.size
      gates := gates.push (lLit, rLit)
      nodeLit := nodeLit.push (UInt32.ofNat (2 * gid))
  return (piCount, gates, nodeLit)

@[inline] private def mapFaninLit (nodeLit : Array UInt32) (f : AIG.Fanin) : UInt32 :=
  let b := nodeLit.getD f.gate 0
  if f.invert then b ^^^ 1 else b

/-- Encode `bvExpr` into `CEC2` bytes + AIG vectors using `(varTable, atomBase, totalAtomBits)`
from `Encode.encodeForProver`. -/
def encodeBVExprToCec2 (bvExpr : BVLogicalExpr) (varTable : Array (Nat × Nat))
    (atomBase : Array Nat) (totalAtomBits : Nat) : CecProbData :=
  let piInit := initPiAssign varTable atomBase totalAtomBits
  match bvExpr with
  | .not (.literal (.bin (w := w) lhs .eq rhs)) =>
    if _hPos : 1 ≤ w ∧ w ≤ cecMaxOut then
      let r1 := BVExpr.bitblast.go AIG.empty lhs BVExpr.Cache.empty
      let r2 := BVExpr.bitblast.go r1.result.val.aig rhs r1.cache
      let aig2 := r2.result.val.aig
      let (nPi, gates, nodeLit) := remapAigDecls aig2.decls piInit
      let lhsRefs := r1.result.val.vec.refs
      let rhsRefs := r2.result.val.vec.refs
      let outs : Array (UInt32 × UInt32) := Id.run do
        let mut acc := Array.emptyWithCapacity w
        for h : i in [:w] do
          let lf := lhsRefs[i]'h.upper
          let rf := rhsRefs[i]'h.upper
          acc := acc.push (mapFaninLit nodeLit lf, mapFaninLit nodeLit rf)
        return acc
      { nPi := nPi, gates := gates, outs := outs, bytes := packCec2Prob nPi gates outs }
    else
      let ep := bvExpr.bitblast
      let (nPi, gates, nodeLit) := remapAigDecls ep.aig.decls piInit
      let rootLit :=
        let b := nodeLit.getD ep.ref.gate 0
        if ep.ref.invert then b ^^^ 1 else b
      let outs := #[(rootLit, 0)]
      { nPi := nPi, gates := gates, outs := outs, bytes := packCec2Prob nPi gates outs }
  | _ =>
    let ep := bvExpr.bitblast
    let (nPi, gates, nodeLit) := remapAigDecls ep.aig.decls piInit
    let rootLit :=
      let b := nodeLit.getD ep.ref.gate 0
      if ep.ref.invert then b ^^^ 1 else b
    let outs := #[(rootLit, 0)]
    { nPi := nPi, gates := gates, outs := outs, bytes := packCec2Prob nPi gates outs }

/-! ## Certified `BVP1` Word-Array → `CEC2` & Binary `AIGER` Miter Encoders (`T2a`) -/

private structure FastAig where
  nPi : Nat
  gates : Array (UInt32 × UInt32) := #[]

@[inline] private def FastAig.mkAnd (g : FastAig) (a b : UInt32) : Option (FastAig × UInt32) :=
  if g.nPi + 1 + g.gates.size < aigerMaxM then
    if a == 0 || b == 0 then some (g, 0)
    else if a == 1 then some (g, b)
    else if b == 1 then some (g, a)
    else if a == b then some (g, a)
    else if a == (b ^^^ 1) then some (g, 0)
    else
      let (l, r) := if a > b then (b, a) else (a, b)
      let nid := g.nPi + 1 + g.gates.size
      some ({ g with gates := g.gates.push (l, r) }, UInt32.ofNat (2 * nid))
  else
    none

private theorem FastAig.mkAnd_none_of_ge_aigerMaxM (g : FastAig) (a b : UInt32)
    (h : aigerMaxM ≤ g.nPi + 1 + g.gates.size) :
    g.mkAnd a b = none := by
  unfold FastAig.mkAnd
  have hnot : ¬ (g.nPi + 1 + g.gates.size < aigerMaxM) := Nat.not_lt.mpr h
  simp [hnot]

@[inline] private def FastAig.mkOr (g : FastAig) (a b : UInt32) : Option (FastAig × UInt32) :=
  match g.mkAnd (a ^^^ 1) (b ^^^ 1) with
  | some (g1, n) => some (g1, n ^^^ 1)
  | none => none

@[inline] private def FastAig.mkXor (g : FastAig) (a b : UInt32) : Option (FastAig × UInt32) := do
  let (g1, p1) ← g.mkAnd a b
  let (g2, p2) ← g1.mkAnd (a ^^^ 1) (b ^^^ 1)
  g2.mkAnd (p1 ^^^ 1) (p2 ^^^ 1)

@[inline] private def FastAig.mkBeq (g : FastAig) (a b : UInt32) : Option (FastAig × UInt32) :=
  match g.mkXor a b with
  | some (g1, x) => some (g1, x ^^^ 1)
  | none => none

@[inline] private def FastAig.mkIte (g : FastAig) (c t f : UInt32) :
    Option (FastAig × UInt32) := do
  let (g1, p1) ← g.mkAnd c t
  let (g2, p2) ← g1.mkAnd (c ^^^ 1) f
  g2.mkOr p1 p2

private def fastConstVec (w : Nat) (v : BitVec w) : Array UInt32 :=
  Array.ofFn fun j : Fin w => if v.getLsbD j.val then 1 else 0

private def fastNotVec (w : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => src.getD j.val 0 ^^^ 1

private def fastShlConst (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => if s ≤ j.val then src.getD (j.val - s) 0 else 0

private def fastUshrConst (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => if j.val + s < w then src.getD (j.val + s) 0 else 0

private def fastAshrConst (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => src.getD (if j.val + s < w then j.val + s else w - 1) 0

private def fastShiftConcat (w : Nat) (src : Array UInt32) (bit : UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => if j.val == 0 then bit else src.getD (j.val - 1) 0

private def fastZipVec (step : FastAig → UInt32 → UInt32 → Option (FastAig × UInt32))
    (g0 : FastAig) (w : Nat) (lhs rhs : Array UInt32) : Option (FastAig × Array UInt32) := Id.run do
  let mut g := g0
  let mut out := Array.emptyWithCapacity w
  for idx in [:w] do
    match step g (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => return none
    | some (g1, bit) =>
      g := g1
      out := out.push bit
  return some (g, out)

private def fastMuxVec (g : FastAig) (w : Nat) (cond : UInt32) (tVec fVec : Array UInt32) :
    Option (FastAig × Array UInt32) :=
  fastZipVec (fun gCur t f => gCur.mkIte cond t f) g w tVec fVec

private def fastEqVec (g0 : FastAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (FastAig × UInt32) := Id.run do
  let mut g := g0
  let mut acc : UInt32 := 1
  for idx in [:w] do
    match g.mkBeq (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => return none
    | some (g1, eqBit) =>
      match g1.mkAnd acc eqBit with
      | none => return none
      | some (g2, acc') =>
        g := g2
        acc := acc'
  return some (g, acc)

private def fastAddCarry (g0 : FastAig) (w : Nat) (lhs rhs : Array UInt32) (cin : UInt32) :
    Option (FastAig × Array UInt32 × UInt32) := Id.run do
  let mut g := g0
  let mut carry := cin
  let mut out := Array.emptyWithCapacity w
  for idx in [:w] do
    let a := lhs.getD idx 0
    let b := rhs.getD idx 0
    let step? : Option (FastAig × UInt32 × UInt32) := do
      let (g1, axb) ← g.mkXor a b
      let (g2, sumBit) ← g1.mkXor axb carry
      let (g3, ab) ← g2.mkAnd a b
      let (g4, axbCin) ← g3.mkAnd axb carry
      let (g5, cout) ← g4.mkOr ab axbCin
      some (g5, sumBit, cout)
    match step? with
    | none => return none
    | some (g', sBit, cout) =>
      g := g'
      carry := cout
      out := out.push sBit
  return some (g, out, carry)

private def fastAddVec (g : FastAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (FastAig × Array UInt32) :=
  (fastAddCarry g w lhs rhs 0).map fun (g', s, _) => (g', s)

private def fastSubBorrow (g : FastAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (FastAig × Array UInt32 × UInt32) :=
  (fastAddCarry g w lhs (fastNotVec w rhs) 1).map fun (g', d, cout) => (g', d, cout ^^^ 1)

private def fastMulVec (g0 : FastAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (FastAig × Array UInt32) := Id.run do
  if w == 0 then return some (g0, #[])
  let zeros := Array.replicate w (0 : UInt32)
  let some (gInit, acc0) := fastMuxVec g0 w (rhs.getD 0 0) lhs zeros | return none
  let mut g := gInit
  let mut acc := acc0
  for k in [:w - 1] do
    let shifted := fastShlConst w (k + 1) lhs
    let some (g1, term) := fastMuxVec g w (rhs.getD (k + 1) 0) shifted zeros | return none
    let some (g2, acc') := fastAddVec g1 w acc term | return none
    g := g2
    acc := acc'
  return some (g, acc)

private def fastDivModVec (g0 : FastAig) (w : Nat) (nVec dVec : Array UInt32) :
    Option (FastAig × Array UInt32 × Array UInt32) := Id.run do
  let zeros := Array.replicate w (0 : UInt32)
  let mut g := g0
  let mut qVec := zeros
  let mut rVec := zeros
  for k in [:w] do
    let rPrime := fastShiftConcat w rVec (nVec.getD (w - 1 - k) 0)
    let some (g1, diff, borrow) := fastSubBorrow g w rPrime dVec | return none
    let some (g2, rNext) := fastMuxVec g1 w borrow rPrime diff | return none
    g := g2
    rVec := rNext
    qVec := fastShiftConcat w qVec (borrow ^^^ 1)
  let some (g3, dZero) := fastEqVec g w dVec zeros | return none
  let some (g4, qOut) := fastMuxVec g3 w dZero zeros qVec | return none
  let some (g5, rOut) := fastMuxVec g4 w dZero nVec rVec | return none
  return some (g5, qOut, rOut)

private def fastClzVec (g0 : FastAig) (w : Nat) (src : Array UInt32) :
    Option (FastAig × Array UInt32) := Id.run do
  let mut g := g0
  let mut acc := fastConstVec w (BitVec.ofNat w w)
  for k in [:w] do
    let kVec := fastConstVec w (BitVec.ofNat w (w - 1 - k))
    let some (g1, acc') := fastMuxVec g w (src.getD k 0) kVec acc | return none
    g := g1
    acc := acc'
  return some (g, acc)

private def fastCpopVec (g0 : FastAig) (w : Nat) (src : Array UInt32) :
    Option (FastAig × Array UInt32) := Id.run do
  let mut g := g0
  let mut acc := Array.replicate w (0 : UInt32)
  for k in [:w] do
    let bit := src.getD k 0
    let ob := Array.ofFn fun j : Fin w => if j.val == 0 then bit else 0
    let some (g1, acc') := fastAddVec g w acc ob | return none
    g := g1
    acc := acc'
  return some (g, acc)

private def fastVarShiftVec (kind : UInt8) (g0 : FastAig) (w nw : Nat)
    (lhs rhs : Array UInt32) : Option (FastAig × Array UInt32) := Id.run do
  let mut g := g0
  let mut cur := lhs
  for p in [:nw] do
    let s := 1 <<< p
    let shifted :=
      if kind == 0 then fastShlConst w s cur
      else if kind == 1 then fastUshrConst w s cur
      else fastAshrConst w s cur
    let some (g1, cur') := fastMuxVec g w (rhs.getD p 0) shifted cur | return none
    g := g1
    cur := cur'
  return some (g, cur)

private inductive FastBlastNode where
  | bv (w : Nat) (lits : Array UInt32)
  | bool (lit : UInt32)
  | boolEq (w : Nat) (lit : UInt32) (lhs rhs : Array UInt32)
  | boolNeq (w : Nat) (lit : UInt32) (lhs rhs : Array UInt32)

private def FastBlastNode.boolLit? : FastBlastNode → Option UInt32
  | .bool l | .boolEq _ l _ _ | .boolNeq _ l _ _ => some l
  | .bv _ _ => none

private def readConstNatSlice (cwords : Array Nat) (base : Nat) : Nat → Nat → Option Nat
  | 0, acc => some acc
  | k + 1, acc =>
    if h : base + k < cwords.size then
      readConstNatSlice cwords base k (acc * bvpU32Bound + cwords[base + k])
    else
      none

private def decodeFastNode (g : FastAig) (varInfo : Array (Nat × Nat)) (cwords : Array Nat)
    (bnodes : Array FastBlastNode) (op w a b c : Nat) : Option (FastAig × FastBlastNode) :=
  let getNode? := fun (idx : Nat) => if h : idx < bnodes.size then some bnodes[idx] else none
  match op with
  | 0 =>
    if h : a < varInfo.size then
      let (vw, vbase) := varInfo[a]
      if vw == w then
        some (g, .bv w (Array.ofFn fun j : Fin w => UInt32.ofNat (2 * (vbase + j.val))))
      else none
    else none
  | 1 =>
    let nw := (w + 31) / 32
    (readConstNatSlice cwords a nw 0).map fun val =>
      (g, .bv w (fastConstVec w (BitVec.ofNat w val)))
  | 2 =>
    match getNode? b with
    | some (.bv _ src) =>
      let ex := Array.ofFn fun j : Fin w =>
        if a + j.val < src.size then src.getD (a + j.val) 0 else 0
      some (g, .bv w ex)
    | _ => none
  | 3 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w && rw == w then
        (fastZipVec FastAig.mkAnd g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      else none
    | _, _ => none
  | 4 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w && rw == w then
        (fastZipVec FastAig.mkOr g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      else none
    | _, _ => none
  | 5 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w && rw == w then
        (fastZipVec FastAig.mkXor g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      else none
    | _, _ => none
  | 6 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w && rw == w then (fastAddVec g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      else none
    | _, _ => none
  | 7 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w && rw == w then (fastMulVec g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      else none
    | _, _ => none
  | 8 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w && rw == w then (fastDivModVec g w lhs rhs).map fun (g1, q, _) => (g1, .bv w q)
      else none
    | _, _ => none
  | 9 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w && rw == w then (fastDivModVec g w lhs rhs).map fun (g1, _, r) => (g1, .bv w r)
      else none
    | _, _ => none
  | 10 =>
    match getNode? a with
    | some (.bv ew src) => if ew == w then some (g, .bv w (fastNotVec w src)) else none
    | _ => none
  | 11 =>
    match getNode? a with
    | some (.bv ew src) =>
      if ew == w then
        let rot := Array.ofFn fun j : Fin w =>
          let r := b % w
          src.getD (if j.val < r then w - r + j.val else j.val - r) 0
        some (g, .bv w rot)
      else none
    | _ => none
  | 12 =>
    match getNode? a with
    | some (.bv ew src) =>
      if ew == w then
        let rot := Array.ofFn fun j : Fin w =>
          let r := b % w
          src.getD (if j.val < w - r then r + j.val else j.val - (w - r)) 0
        some (g, .bv w rot)
      else none
    | _ => none
  | 13 =>
    match getNode? a with
    | some (.bv ew src) =>
      if ew == w then
        let sh := Array.ofFn fun j : Fin w =>
          src.getD (if b + j.val < w then b + j.val else w - 1) 0
        some (g, .bv w sh)
      else none
    | _ => none
  | 14 =>
    match getNode? a with
    | some (.bv ew src) =>
      if ew == w then
        some (g, .bv w (Array.ofFn fun j : Fin w => src.getD (w - 1 - j.val) 0))
      else none
    | _ => none
  | 15 =>
    match getNode? a with
    | some (.bv ew src) =>
      if ew == w then (fastClzVec g w src).map fun (g1, o) => (g1, .bv w o) else none
    | _ => none
  | 16 =>
    match getNode? a with
    | some (.bv ew src) =>
      if ew == w then (fastCpopVec g w src).map fun (g1, o) => (g1, .bv w o) else none
    | _ => none
  | 17 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if w == lw + rw then
        let app := Array.ofFn fun j : Fin (lw + rw) =>
          if j.val < rw then rhs.getD j.val 0 else lhs.getD (j.val - rw) 0
        some (g, .bv (lw + rw) app)
      else none
    | _, _ => none
  | 18 =>
    match getNode? a with
    | some (.bv ew src) =>
      if w == ew * b then
        let rep := Array.ofFn fun j : Fin (ew * b) =>
          if ew == 0 then 0 else src.getD (j.val % ew) 0
        some (g, .bv (ew * b) rep)
      else none
    | _ => none
  | 19 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w then (fastVarShiftVec 0 g w rw lhs rhs).map fun (g1, o) => (g1, .bv w o)
      else none
    | _, _ => none
  | 20 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w then (fastVarShiftVec 1 g w rw lhs rhs).map fun (g1, o) => (g1, .bv w o)
      else none
    | _, _ => none
  | 21 =>
    match getNode? a, getNode? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if lw == w then (fastVarShiftVec 2 g w rw lhs rhs).map fun (g1, o) => (g1, .bv w o)
      else none
    | _, _ => none
  | 22 =>
    if w == 1 then
      match getNode? a, getNode? b with
      | some (.bv lw lhs), some (.bv rw rhs) =>
        if rw == lw then
          (fastEqVec g lw lhs rhs).map fun (g1, eqLit) => (g1, .boolEq lw eqLit lhs rhs)
        else none
      | _, _ => none
    else none
  | 23 =>
    if w == 1 then
      match getNode? a, getNode? b with
      | some (.bv lw lhs), some (.bv rw rhs) =>
        if rw == lw then
          (fastSubBorrow g lw lhs rhs).map fun (g1, _, ultLit) => (g1, .bool ultLit)
        else none
      | _, _ => none
    else none
  | 24 =>
    if w == 1 then
      match getNode? a with
      | some (.bv ew src) => some (g, .bool (if b < ew then src.getD b 0 else 0))
      | _ => none
    else none
  | 25 =>
    if w == 1 && a < 2 then some (g, .bool (if a == 1 then 1 else 0)) else none
  | 26 =>
    if w == 1 then
      match getNode? a with
      | some (.boolEq ew eqLit lhs rhs) => some (g, .boolNeq ew (eqLit ^^^ 1) lhs rhs)
      | some bn => bn.boolLit?.map fun lit => (g, .bool (lit ^^^ 1))
      | none => none
    else none
  | 27 =>
    if w == 1 then
      match (getNode? a).bind FastBlastNode.boolLit?, (getNode? b).bind FastBlastNode.boolLit? with
      | some la, some lb => (g.mkAnd la lb).map fun (g1, o) => (g1, .bool o)
      | _, _ => none
    else none
  | 28 =>
    if w == 1 then
      match (getNode? a).bind FastBlastNode.boolLit?, (getNode? b).bind FastBlastNode.boolLit? with
      | some la, some lb => (g.mkXor la lb).map fun (g1, o) => (g1, .bool o)
      | _, _ => none
    else none
  | 29 =>
    if w == 1 then
      match (getNode? a).bind FastBlastNode.boolLit?, (getNode? b).bind FastBlastNode.boolLit? with
      | some la, some lb => (g.mkBeq la lb).map fun (g1, o) => (g1, .bool o)
      | _, _ => none
    else none
  | 30 =>
    if w == 1 then
      match (getNode? a).bind FastBlastNode.boolLit?, (getNode? b).bind FastBlastNode.boolLit? with
      | some la, some lb => (g.mkOr la lb).map fun (g1, o) => (g1, .bool o)
      | _, _ => none
    else none
  | 31 =>
    if w == 1 then
      match (getNode? a).bind FastBlastNode.boolLit?,
            (getNode? b).bind FastBlastNode.boolLit?,
            (getNode? c).bind FastBlastNode.boolLit? with
      | some ld, some ll, some lr => (g.mkIte ld ll lr).map fun (g1, o) => (g1, .bool o)
      | _, _, _ => none
    else none
  | _ => none

private def blastBvpWordsArrayCore (words : Array Nat) :
    Option (Nat × Array (UInt32 × UInt32) × Array UInt32 × Array UInt32) := Id.run do
  if words.size < 8 then return none
  for i in [:words.size] do
    if words[i]! >= bvpU32Bound then return none
  let magic := words[0]!
  let ver := words[1]!
  let nVars := words[2]!
  let nNodes := words[3]!
  let nCwords := words[4]!
  let root := words[5]!
  if magic != bvp1MagicVal || ver != bvp1VersionVal || nNodes == 0 || root >= nNodes then
    return none
  let expectedWords := 8 + 2 * nVars + nCwords + 5 * nNodes
  if words.size != expectedWords then return none
  let mut varInfo : Array (Nat × Nat) := Array.emptyWithCapacity nVars
  let mut curAtom : Nat := 1
  for k in [:nVars] do
    let w := words[8 + 2 * k + 1]!
    varInfo := varInfo.push (w, curAtom)
    curAtom := curAtom + w
  if curAtom >= aigerMaxM then return none
  let nPi := curAtom - 1
  let cwOff := 8 + 2 * nVars
  let cwords := words.extract cwOff (cwOff + nCwords)
  let ndOff := cwOff + nCwords
  let mut g : FastAig := { nPi := nPi, gates := Array.emptyWithCapacity (nNodes * 4) }
  let mut bnodes : Array FastBlastNode := Array.emptyWithCapacity nNodes
  for idx in [:nNodes] do
    let p := ndOff + 5 * idx
    let some (g1, bn) :=
      decodeFastNode g varInfo cwords bnodes words[p]! words[p + 1]!
        words[p + 2]! words[p + 3]! words[p + 4]!
      | return none
    g := g1
    bnodes := bnodes.push bn
  let some rootBn := (if h : root < bnodes.size then some bnodes[root] else none)
    | return none
  match rootBn with
  | .boolNeq w lit lhs rhs =>
    if 0 < w && w <= cecWireMaxOut then
      return some (g.nPi, g.gates, lhs, rhs)
    else
      return some (g.nPi, g.gates, #[lit], #[0])
  | _ =>
    match rootBn.boolLit? with
    | some lit => return some (g.nPi, g.gates, #[lit], #[0])
    | none => return none

/-- Certified `BVP1` word-array → `CEC2` encoder matching `Cec.blastWordsToCecProb` +
`Cec.Seq.encodeCecProbOf` gate-for-gate and byte-for-byte. -/
def encodeBvpWordsToCec2 (words : Array Nat) : Option CecProbData := do
  let (nPi, gates, lhs, rhs) ← blastBvpWordsArrayCore words
  let outs := Array.ofFn fun j : Fin lhs.size => (lhs[j], rhs.getD j.val 0)
  some {
    nPi := nPi
    gates := gates
    outs := outs
    bytes := packCec2Prob nPi gates outs
  }

private def pushAsciiDec (ba : ByteArray) (n : Nat) : ByteArray := Id.run do
  if n == 0 then return ba.push 48
  let mut x := n
  let mut digits : Array UInt8 := Array.emptyWithCapacity 10
  while x > 0 do
    digits := digits.push (UInt8.ofNat (48 + (x % 10)))
    x := x / 10
  let mut out := ba
  let mut i := digits.size
  while i > 0 do
    i := i - 1
    out := out.push digits[i]!
  return out

private def pushVarint32 (ba : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut x := n
  let mut out := ba
  for _ in [:5] do
    if x < 128 then
      return out.push (UInt8.ofNat x)
    out := out.push (UInt8.ofNat ((x % 128) + 128))
    x := x / 128
  return out

/-- Certified `T2a` `BVP1` word-array → binary AIGER 1.0 miter encoder matching
`Cec.blastWordsToAigerMiter` + `Cec.Seq.encodeAigerSeq` byte-for-byte (`1 ≤ w ≤ 128`). -/
def encodeBvpWordsToAigerMiter (words : Array Nat) : Option ByteArray := do
  let (nPi, gates, lhs, rhs) ← blastBvpWordsArrayCore words
  let w := lhs.size
  if 0 < w && w <= 128 then Id.run do
    let m := nPi + gates.size
    let o := 2 * w
    let a := gates.size
    let mut ba := ByteArray.emptyWithCapacity (32 + 12 * o + 4 * a)
    ba := (((ba.push 97).push 105).push 103).push 32
    ba := (pushAsciiDec ba m).push 32
    ba := (pushAsciiDec ba nPi).push 32
    ba := (ba.push 48).push 32
    ba := (pushAsciiDec ba o).push 32
    ba := (pushAsciiDec ba a).push 10
    for l in lhs do
      ba := (pushAsciiDec ba l.toNat).push 10
    for r in rhs do
      ba := (pushAsciiDec ba r.toNat).push 10
    for j in [:a] do
      let (r1, r0) := gates[j]!
      let lhsGate := 2 * (nPi + 1 + j)
      ba := pushVarint32 ba (lhsGate - r0.toNat)
      ba := pushVarint32 ba (r0.toNat - r1.toNat)
    return some ba
  else
    none

-- S5-06 regression: at exact `aigerMaxM` nodes followed by a trivial folded AND (`false && false`),
-- `encodeBvpWordsToCec2` and `encodeBvpWordsToAigerMiter` must both return `none` in exact
-- lockstep with `Cec.BvAigOps.mkAndChecked` / `Cec.blastWordsTo{CecProb,AigerMiter}`.
private def aigerMaxMBoundaryWords : Array Nat :=
  #[bvp1MagicVal, bvp1VersionVal, 2, 6, 0, 5, 0, 0,
    0, aigerMaxM - 4,
    1, 2,
    0, 2, 1, 0, 0,
    24, 1, 0, 0, 0,
    24, 1, 0, 1, 0,
    27, 1, 1, 2, 0,
    25, 1, 0, 0, 0,
    27, 1, 4, 4, 0]

#guard (encodeBvpWordsToCec2 aigerMaxMBoundaryWords).isNone
#guard (encodeBvpWordsToAigerMiter aigerMaxMBoundaryWords).isNone

end BvDecideQbe
