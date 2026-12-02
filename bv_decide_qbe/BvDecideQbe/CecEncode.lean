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
open Std.Sat

def cec2Magic : UInt32 := 0x32434543
def cec2Version : UInt32 := 2
def cecMaxOut : Nat := 65536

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

end BvDecideQbe
