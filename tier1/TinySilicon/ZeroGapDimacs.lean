/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Model.Checker
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Native.Std3Guard
public import Tier1.PostKit
public meta import Lean
public meta import Tier1.PostKit
public meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public meta import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public meta import LeanQbe.T.Examples.Cec.Model.Strash
public meta import LeanQbe.T.Examples.Cec.Model.Checker
public meta import LeanQbe.T.Examples.Native.LratBytes
public meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure `<= std3` GMP `SizedBytes` -> DIMACS Tseitin & Binary LRAT Bridges
(`TinySilicon.ZeroGapDimacs`)

Split out of `TinySilicon.ZeroGapCert` (under `namespace ZeroGapCert` so all call sites keep the
exact same names) to keep every Tier-1 module cleanly `< 2,000` LOC:

1. **O(1) GMP `SizedBytes` Primitives & `CEC2` -> DIMACS Encoder (`@[expose]`):**
   - `sbRdU32`, `checkRangeAux`, `checkRange`, `sbParseCecProb`, `gateSliceSb`, `outSliceSb`,
     `encodeMiterDimacsSb`, `checkSubSbTrivial`, `checkMiterDimBounds`, `checkSubSbMatchesCnfSb`,
     and `checkMutantCex`.
2. **Pure `<= std3` Soundness & Lifting Theorems (`#assert_std3`):**
   - `rdU32At_sb_toList`, `checkRange_sound`, `parseCecProb_sb_eq`, `encodeMiterDimacsSb_toList`,
     `gateSliceSb_combine`, `encodeMiterDimacsSb_eq_of_parts`, `miterEquiv_of_subSbTrivial`,
     `miterEquiv_of_lratRunExec`, `miterEquiv_of_lratRunExec_eq`,
     `miterNonEquiv_of_checkMutantCex`, and `mutantProbOfCex`.
3. **Chunked `O(N)`-RAM `MetaM` Prover & Mutant CEX Finder:**
   - `findMutantCexMask`, `packMiterCoiMarksMask`, `encodeMiterDimacsMeta`, `isTrivialMiterMeta`,
     `lratWorkLenFor`, and `proveMiterDimacsEq`.
-/

set_option autoImplicit false

namespace ZeroGapCert

open Std.Internal.Sat
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.Quartz.Backend

/-! ## 1. Pure `<= std3` GMP `SizedBytes` Word Reads, `CEC2` Parser & DIMACS Encoder -/

@[expose] public section

/-- `O(1)` GMP little-endian `u32` read directly from a `SizedBytes` literal (`<= std3`). -/
def sbRdU32 (b : SizedBytes) (off : Nat) : UInt32 :=
  if off + 4 ≤ b.len then UInt32.ofNat (Nat.land (Nat.shiftRight b.n (Nat.mul 8 off)) 4294967295)
  else 0

/-- Divide-and-conquer range predicate checker (recursion depth `≤ fuel`, zero stack blowup). -/
def checkRangeAux (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, len => len == 0
  | _ + 1, _, 0 => true
  | _ + 1, lo, 1 => f lo
  | fuel + 1, lo, len =>
    let half := len / 2
    checkRangeAux f fuel lo half && checkRangeAux f fuel (lo + half) (len - half)

/-- Check `f i = true` for all `i < n` (supports `n ≤ 65,536` at recursion depth `≤ 16`). -/
def checkRange (n : Nat) (f : Nat → Bool) : Bool :=
  checkRangeAux f 16 0 n

/-- `O(1)` GMP `UInt32` reader matching `Cec.Ref.rd32LE b.toList pos`. -/
def sbRd32LE (b : SizedBytes) (pos : Nat) : Option (UInt32 × Nat) :=
  if pos + 4 ≤ b.len then some (sbRdU32 b pos, pos + 4) else none

/-- Read `k` consecutive little-endian `UInt32` words directly from `SizedBytes`. -/
def sbRd32List (b : SizedBytes) : Nat → Nat → Array UInt32 → Option (Array UInt32 × Nat)
  | 0, pos, acc => some (acc, pos)
  | k + 1, pos, acc =>
    match sbRd32LE b pos with
    | some (w, pos') => sbRd32List b k pos' (acc.push w)
    | none => none

/-- Structurally recursive helper for `sbParseGatesRev` (pure `Nat` recursion). -/
def sbParseGatesRevAux (b : SizedBytes) (nPi pos idx : Nat)
    (accRev : List (UInt32 × UInt32)) : Nat → Option (Array (UInt32 × UInt32) × Nat)
  | 0 => some (Array.mk accRev.reverse, pos)
  | rem + 1 =>
    match sbRd32LE b pos with
    | none => none
    | some (lhs, pos1) =>
      match sbRd32LE b pos1 with
      | none => none
      | some (rhs, pos2) =>
        let nd := nPi + 1 + idx
        if (lhs >>> 1).toNat < nd && (rhs >>> 1).toNat < nd then
          sbParseGatesRevAux b nPi pos2 (idx + 1) ((lhs, rhs) :: accRev) rem
        else
          none

/-- Linear-time reversed-list `CEC2` gate parser directly over `SizedBytes` (used for tiny mutants).
-/
def sbParseGatesRev (b : SizedBytes) (nPi total pos idx : Nat)
    (accRev : List (UInt32 × UInt32)) : Option (Array (UInt32 × UInt32) × Nat) :=
  sbParseGatesRevAux b nPi pos idx accRev (total - idx)

/-- Linear-time `CEC2` output-pair parser directly over `SizedBytes`. -/
def sbParseOutPairs (b : SizedBytes) (origLen : Nat) :
    Nat → Nat → List (UInt32 × UInt32) → Option (List (UInt32 × UInt32) × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | k + 1, pos, acc =>
    match sbRd32LE b pos with
    | none => none
    | some (lhs, pos1) =>
      match sbRd32LE b pos1 with
      | none => none
      | some (rhs, pos2) =>
        if (lhs >>> 1).toNat < origLen && (rhs >>> 1).toNat < origLen then
          sbParseOutPairs b origLen k pos2 ((lhs, rhs) :: acc)
        else
          none

/-- `O(N)` GMP `CEC2` problem parser directly over `SizedBytes`, proved equal to
`parseCecProb b.toList`. -/
noncomputable def sbParseCecProb (b : SizedBytes) : Option CecProb :=
  match sbRd32List b 5 0 #[] with
  | none => none
  | some (hdr, pos0) =>
    let magic := hdr.getD 0 0
    let ver := hdr.getD 1 0
    let nPi := (hdr.getD 2 0).toNat
    let nGates := (hdr.getD 3 0).toNat
    let nOut := (hdr.getD 4 0).toNat
    let origLen := nPi + 1 + nGates
    if magic == cec2Magic && ver == cec2Version &&
        origLen < cecMaxNodes && 1 ≤ nOut && nOut ≤ cecMaxOut then
      match sbParseGatesRev b nPi nGates pos0 0 [] with
      | none => none
      | some (gates, pos1) =>
        match sbParseOutPairs b origLen nOut pos1 [] with
        | none => none
        | some (outs, pos2) =>
          if pos2 == b.len then
            some { orig := { A := nPi, nodes := gates }, outs := outs }
          else
            none
    else
      none

/-- Raw 3-clause Tseitin AND encoding (pure `List (List (Literal Nat))`, `@[expose]`). -/
def andClausesRaw (outNode : Nat) (lhs rhs : UInt32) : List (List (Literal Nat)) :=
  let o := outNode + 1
  let l := Tseitin.litToDimacs lhs
  let r := Tseitin.litToDimacs rhs
  [ [(o, false), (l.1, l.2)],
    [(o, false), (r.1, r.2)],
    [(o, true), (l.1, !l.2), (r.1, !r.2)] ]

/-- Raw 2-clause output difference implication `d → (l1 ≠ l2)`. -/
noncomputable def outXorClausesRaw (dVar : Nat) (l1 l2 : UInt32) : List (List (Literal Nat)) :=
  let a := Tseitin.litToDimacs l1
  let b := Tseitin.litToDimacs l2
  [ [(dVar, false), a, b],
    [(dVar, false), (a.1, !a.2), (b.1, !b.2)] ]

/-- Pure `@[expose]` DIMACS clause byte encoder directly over `List (Literal Nat)`. -/
def encodeDimacsClauseRaw (cl : List (Literal Nat)) : List UInt8 :=
  (cl.flatMap LeanQbe.T.Examples.LratBytes.encodeDimacsLit) ++
    [LeanQbe.T.Examples.LratBytes.asciiZero, LeanQbe.T.Examples.LratBytes.asciiNewline]

/-- Logical Tseitin gate clauses emitted by the divide-and-conquer range `[lo, lo + len)`. -/
def gateRangeClauses (subSb : SizedBytes) (nPi marksMask : Nat) :
    Nat → Nat → Nat → List (List (Literal Nat))
  | 0, lo, len =>
    if len == 1 && marksMask.testBit (nPi + 1 + lo) then
      andClausesRaw (nPi + 1 + lo) (sbRdU32 subSb (20 + 8 * lo)) (sbRdU32 subSb (20 + 8 * lo + 4))
    else []
  | _ + 1, _, 0 => []
  | _ + 1, lo, 1 =>
    if marksMask.testBit (nPi + 1 + lo) then
      andClausesRaw (nPi + 1 + lo) (sbRdU32 subSb (20 + 8 * lo)) (sbRdU32 subSb (20 + 8 * lo + 4))
    else []
  | fuel + 1, lo, len =>
    let half := len / 2
    gateRangeClauses subSb nPi marksMask fuel lo half ++
      gateRangeClauses subSb nPi marksMask fuel (lo + half) (len - half)

/-- Depth-`≤ 18` divide-and-conquer `SizedBytes` encoder for selected AIG gates `[lo, lo + len)`,
reading directly from `subSb` via `O(1)` GMP `sbRdU32` and combining via `O(1)` GMP `sbConcat`. -/
def gateRangeSb (subSb : SizedBytes) (nPi marksMask : Nat) :
    Nat → Nat → Nat → Nat × SizedBytes
  | 0, lo, len =>
    if len == 1 && marksMask.testBit (nPi + 1 + lo) then
      let cls := andClausesRaw (nPi + 1 + lo)
        (sbRdU32 subSb (20 + 8 * lo)) (sbRdU32 subSb (20 + 8 * lo + 4))
      (3, SizedBytes.ofList (cls.flatMap encodeDimacsClauseRaw))
    else (0, sbEmpty)
  | _ + 1, _, 0 => (0, sbEmpty)
  | _ + 1, lo, 1 =>
    if marksMask.testBit (nPi + 1 + lo) then
      let cls := andClausesRaw (nPi + 1 + lo)
        (sbRdU32 subSb (20 + 8 * lo)) (sbRdU32 subSb (20 + 8 * lo + 4))
      (3, SizedBytes.ofList (cls.flatMap encodeDimacsClauseRaw))
    else (0, sbEmpty)
  | fuel + 1, lo, len =>
    let half := len / 2
    let (c1, s1) := gateRangeSb subSb nPi marksMask fuel lo half
    let (c2, s2) := gateRangeSb subSb nPi marksMask fuel (lo + half) (len - half)
    (c1 + c2, sbConcat s1 s2)

/-- Logical output-XOR clauses for output pairs `[lo, lo + len)`. -/
noncomputable def outRangeXorClauses (subSb : SizedBytes) (nGates baseVar : Nat) :
    Nat → Nat → Nat → List (List (Literal Nat))
  | 0, lo, len =>
    let l1 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo)
    let l2 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4)
    if len == 1 && l1 != l2 then outXorClausesRaw (baseVar + 1 + lo) l1 l2 else []
  | _ + 1, _, 0 => []
  | _ + 1, lo, 1 =>
    let l1 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo)
    let l2 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4)
    if l1 != l2 then outXorClausesRaw (baseVar + 1 + lo) l1 l2 else []
  | fuel + 1, lo, len =>
    let half := len / 2
    outRangeXorClauses subSb nGates baseVar fuel lo half ++
      outRangeXorClauses subSb nGates baseVar fuel (lo + half) (len - half)

/-- Logical big-OR difference literals for output pairs `[lo, lo + len)`. -/
def outRangeOrLits (subSb : SizedBytes) (nGates baseVar : Nat) :
    Nat → Nat → Nat → List (Literal Nat)
  | 0, lo, len =>
    let l1 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo)
    let l2 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4)
    if len == 1 && l1 != l2 then [(baseVar + 1 + lo, true)] else []
  | _ + 1, _, 0 => []
  | _ + 1, lo, 1 =>
    let l1 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo)
    let l2 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4)
    if l1 != l2 then [(baseVar + 1 + lo, true)] else []
  | fuel + 1, lo, len =>
    let half := len / 2
    outRangeOrLits subSb nGates baseVar fuel lo half ++
      outRangeOrLits subSb nGates baseVar fuel (lo + half) (len - half)

/-- Depth-`≤ 18` divide-and-conquer `SizedBytes` encoder for output-XOR clauses and big-OR literals.
-/
noncomputable def outRangeSb (subSb : SizedBytes) (nGates baseVar : Nat) :
    Nat → Nat → Nat → Nat × SizedBytes × SizedBytes
  | 0, lo, len =>
    let l1 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo)
    let l2 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4)
    if len == 1 && l1 != l2 then
      let cls := outXorClausesRaw (baseVar + 1 + lo) l1 l2
      (2, SizedBytes.ofList (cls.flatMap encodeDimacsClauseRaw),
        SizedBytes.ofList (LeanQbe.T.Examples.LratBytes.encodeDimacsLit (baseVar + 1 + lo, true)))
    else (0, sbEmpty, sbEmpty)
  | _ + 1, _, 0 => (0, sbEmpty, sbEmpty)
  | _ + 1, lo, 1 =>
    let l1 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo)
    let l2 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4)
    if l1 != l2 then
      let cls := outXorClausesRaw (baseVar + 1 + lo) l1 l2
      (2, SizedBytes.ofList (cls.flatMap encodeDimacsClauseRaw),
        SizedBytes.ofList (LeanQbe.T.Examples.LratBytes.encodeDimacsLit (baseVar + 1 + lo, true)))
    else (0, sbEmpty, sbEmpty)
  | fuel + 1, lo, len =>
    let half := len / 2
    let (c1, x1, o1) := outRangeSb subSb nGates baseVar fuel lo half
    let (c2, x2, o2) := outRangeSb subSb nGates baseVar fuel (lo + half) (len - half)
    (c1 + c2, sbConcat x1 x2, sbConcat o1 o2)

/-- Complete logical raw clause list for a `CEC2` buffer `subSb` and gate mask `marksMask`. -/
noncomputable def miterAllClausesRaw (subSb : SizedBytes) (marksMask : Nat) :
    List (List (Literal Nat)) :=
  let nPi := (sbRdU32 subSb 8).toNat
  let nGates := (sbRdU32 subSb 12).toNat
  let nOut := (sbRdU32 subSb 16).toNat
  let baseVar := nPi + 1 + nGates
  [(1, false)] ::
    gateRangeClauses subSb nPi marksMask 18 0 nGates ++
    outRangeXorClauses subSb nGates baseVar 18 0 nOut ++
    [outRangeOrLits subSb nGates baseVar 18 0 nOut]

/-- Extract the low `bits` bits of `n` in one GMP op (shrinks big-ints 2× per tree level). -/
def natLowBits (n bits : Nat) : Nat :=
  Nat.land n (Nat.sub (Nat.shiftLeft 1 bits) 1)

/-- O(N log N) halving depth-`≤ 18` `SizedBytes` encoder for AIG gates `[lo, lo + len)`: splits
`gateBits` and `marksBits` in half at every recursion level so leaves operate on 8-byte ints
instead of shifting the full `subSb` at every gate (eliminating `O(N^2)` GMP blowup). -/
def gateSliceSb (nPi : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × SizedBytes
  | 0, lo, len, gateBits, marksBits =>
    if len == 1 && (Nat.land marksBits 1 == 1) then
      let lhs := UInt32.ofNat (Nat.land gateBits 4294967295)
      let rhs := UInt32.ofNat (Nat.land (Nat.shiftRight gateBits 32) 4294967295)
      let cls := andClausesRaw (nPi + 1 + lo) lhs rhs
      (3, SizedBytes.ofList (cls.flatMap encodeDimacsClauseRaw))
    else (0, sbEmpty)
  | _ + 1, _, 0, _, _ => (0, sbEmpty)
  | _ + 1, lo, 1, gateBits, marksBits =>
    if Nat.land marksBits 1 == 1 then
      let lhs := UInt32.ofNat (Nat.land gateBits 4294967295)
      let rhs := UInt32.ofNat (Nat.land (Nat.shiftRight gateBits 32) 4294967295)
      let cls := andClausesRaw (nPi + 1 + lo) lhs rhs
      (3, SizedBytes.ofList (cls.flatMap encodeDimacsClauseRaw))
    else (0, sbEmpty)
  | fuel + 1, lo, len, gateBits, marksBits =>
    let half := len / 2
    let (c1, s1) := gateSliceSb nPi fuel lo half
      (natLowBits gateBits (64 * half)) (natLowBits marksBits half)
    let (c2, s2) := gateSliceSb nPi fuel (lo + half) (len - half)
      (Nat.shiftRight gateBits (64 * half)) (Nat.shiftRight marksBits half)
    (c1 + c2, sbConcat s1 s2)

/-- O(N log N) halving depth-`≤ 18` `SizedBytes` encoder for output-XOR clauses and big-OR
literals: splits `outBits` in half at every level. -/
noncomputable def outSliceSb (baseVar : Nat) : Nat → Nat → Nat → Nat → Nat × SizedBytes × SizedBytes
  | 0, lo, len, outBits =>
    let l1 := UInt32.ofNat (Nat.land outBits 4294967295)
    let l2 := UInt32.ofNat (Nat.land (Nat.shiftRight outBits 32) 4294967295)
    if len == 1 && l1 != l2 then
      let cls := outXorClausesRaw (baseVar + 1 + lo) l1 l2
      (2, SizedBytes.ofList (cls.flatMap encodeDimacsClauseRaw),
        SizedBytes.ofList (LeanQbe.T.Examples.LratBytes.encodeDimacsLit (baseVar + 1 + lo, true)))
    else (0, sbEmpty, sbEmpty)
  | _ + 1, _, 0, _ => (0, sbEmpty, sbEmpty)
  | _ + 1, lo, 1, outBits =>
    let l1 := UInt32.ofNat (Nat.land outBits 4294967295)
    let l2 := UInt32.ofNat (Nat.land (Nat.shiftRight outBits 32) 4294967295)
    if l1 != l2 then
      let cls := outXorClausesRaw (baseVar + 1 + lo) l1 l2
      (2, SizedBytes.ofList (cls.flatMap encodeDimacsClauseRaw),
        SizedBytes.ofList (LeanQbe.T.Examples.LratBytes.encodeDimacsLit (baseVar + 1 + lo, true)))
    else (0, sbEmpty, sbEmpty)
  | fuel + 1, lo, len, outBits =>
    let half := len / 2
    let (c1, x1, o1) := outSliceSb baseVar fuel lo half (natLowBits outBits (64 * half))
    let (c2, x2, o2) := outSliceSb baseVar fuel (lo + half) (len - half)
      (Nat.shiftRight outBits (64 * half))
    (c1 + c2, sbConcat x1 x2, sbConcat o1 o2)

/-- Direct depth-`≤ 18` halving `SizedBytes` → DIMACS `SizedBytes` encoder for a `CEC2` miter
(zero `Array` construction, zero `O(N^2)` GMP shifts, works under default `maxRecDepth`!). -/
noncomputable def encodeMiterDimacsSb (subSb : SizedBytes) (marksMask : Nat) : SizedBytes :=
  let nPi := (sbRdU32 subSb 8).toNat
  let nGates := (sbRdU32 subSb 12).toNat
  let nOut := (sbRdU32 subSb 16).toNat
  let baseVar := nPi + 1 + nGates
  let nv := baseVar + nOut
  let gateBits0 := natLowBits (Nat.shiftRight subSb.n 160) (64 * nGates)
  let marksBits0 := natLowBits (Nat.shiftRight marksMask (nPi + 1)) nGates
  let outBits0 := natLowBits (Nat.shiftRight subSb.n (8 * (20 + 8 * nGates))) (64 * nOut)
  let (gCnt, gSb) := gateSliceSb nPi 18 0 nGates gateBits0 marksBits0
  let (xCnt, xSb, orSb) := outSliceSb baseVar 18 0 nOut outBits0
  let nc := 1 + gCnt + xCnt + 1
  let hdrSb := SizedBytes.ofList (
    LeanQbe.T.Examples.LratBytes.dimacsHeaderPrefix ++
    LeanQbe.T.Examples.LratBytes.natToBytes nv ++
    [LeanQbe.T.Examples.LratBytes.asciiSpace] ++
    LeanQbe.T.Examples.LratBytes.natToBytes nc ++
    [LeanQbe.T.Examples.LratBytes.asciiNewline])
  let c0Sb := SizedBytes.ofList (encodeDimacsClauseRaw [(1, false)])
  let orEndSb := SizedBytes.ofList
    [LeanQbe.T.Examples.LratBytes.asciiZero, LeanQbe.T.Examples.LratBytes.asciiNewline]
  sbConcat hdrSb (sbConcat c0Sb (sbConcat gSb (sbConcat xSb (sbConcat orSb orEndSb))))

/-- Pure `<= std3` depth-`≤ 16` fast-path predicate: every output pair is structurally identical. -/
def checkSubSbTrivial (subSb : SizedBytes) : Bool :=
  let nGates := (sbRdU32 subSb 12).toNat
  let nOut := (sbRdU32 subSb 16).toNat
  decide (nOut ≤ 65536) &&
  checkRange nOut fun k =>
    sbRdU32 subSb (20 + 8 * nGates + 8 * k) == sbRdU32 subSb (20 + 8 * nGates + 8 * k + 4)

/-- Scalar dimension bounds for `miterEquiv_of_lratRunExec_eq` (`O(1)` GMP `rfl`). -/
def checkMiterDimBounds (subSb : SizedBytes) : Bool :=
  let nPi := (sbRdU32 subSb 8).toNat
  let nGates := (sbRdU32 subSb 12).toNat
  let nOut := (sbRdU32 subSb 16).toNat
  decide (nGates ≤ 262144) &&
  decide (nOut ≤ 262144) &&
  decide (nPi + 1 + nGates + nOut < dimacsBound) &&
  decide (1 + 3 * nGates + 2 * nOut + 1 < dimacsBound)

/-- Pure `<= std3` depth-`≤ 18` kernel-fast checker verifying `cnfSb` equals the DIMACS encoding of
the miter CNF directly from `subSb` via `O(1)` GMP word reads and balanced `sbConcat`. -/
noncomputable def checkSubSbMatchesCnfSb (subSb cnfSb : SizedBytes) (marksMask : Nat) : Bool :=
  checkMiterDimBounds subSb &&
  let sb := encodeMiterDimacsSb subSb marksMask
  sb.len == cnfSb.len && sb.n == cnfSb.n

/-- Pure `<= std3` counterexample evaluator for a negative-control mutant `CEC2` buffer under
primary-input bitmask `piMask` (`ρ k := piMask.testBit k`). -/
noncomputable def checkMutantCex (mutSb : SizedBytes) (piMask : Nat) : Bool :=
  match sbParseCecProb mutSb with
  | none => false
  | some p =>
    let vals := p.orig.evalNodes (fun k => piMask.testBit k)
    p.outs.any fun q => Aig.evalLitIn vals q.1 != Aig.evalLitIn vals q.2

end

/-! ## 2. Pure `<= std3` Depth-18 `SizedBytes` -> DIMACS -> Binary LRAT & Mutant CEX Bridges -/

public section

private theorem u8_mod256_toUInt32_toNat (n : Nat) :
    (UInt8.ofNat (n % 256)).toUInt32.toNat = n % 2 ^ 8 := by
  rw [UInt8.toNat_toUInt32, UInt8.toNat_ofNat', Nat.mod_mod]

/-- Exact equivalence between `ShardCoverNative.rdU32At b.toList off` and `O(1)` GMP `sbRdU32`. -/
theorem rdU32At_sb_toList (b : SizedBytes) (off : Nat) :
    rdU32At b.toList off = sbRdU32 b off := by
  unfold rdU32At sbRdU32
  have hLen : b.toList.length = b.len := SizedBytes.toList_length b
  by_cases h : off + 4 ≤ b.len
  · have h' : off + 4 ≤ b.toList.length := by omega
    simp only [h, h', ↓reduceDIte, ↓reduceIte]
    have h0 := SizedBytes.getElem_toList b off (by omega)
    have h1 := SizedBytes.getElem_toList b (off + 1) (by omega)
    have h2 := SizedBytes.getElem_toList b (off + 2) (by omega)
    have h3 := SizedBytes.getElem_toList b (off + 3) (by omega)
    rw [h0, h1, h2, h3]
    unfold getByteRaw
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    change ((UInt8.ofNat ((b.n >>> (8 * off)) % 256)).toUInt32 |||
      ((UInt8.ofNat ((b.n >>> (8 * (off + 1))) % 256)).toUInt32 <<< 8) |||
      ((UInt8.ofNat ((b.n >>> (8 * (off + 2))) % 256)).toUInt32 <<< 16) |||
      ((UInt8.ofNat ((b.n >>> (8 * (off + 3))) % 256)).toUInt32 <<< 24)).toNat.testBit i =
      (UInt32.ofNat (Nat.land (Nat.shiftRight b.n (Nat.mul 8 off)) 4294967295)).toNat.testBit i
    have hLand : Nat.land (Nat.shiftRight b.n (Nat.mul 8 off)) 4294967295 =
        (b.n >>> (8 * off)) % 2 ^ 32 := by
      change (b.n >>> (8 * off)) &&& (2 ^ 32 - 1) = (b.n >>> (8 * off)) % 2 ^ 32
      exact Nat.and_two_pow_sub_one_eq_mod _ _
    rw [hLand, UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft,
      UInt32.toNat_ofNat', Nat.mod_mod]
    simp only [show (8 : UInt32).toNat % 32 = 8 from rfl,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (24 : UInt32).toNat % 32 = 24 from rfl,
      u8_mod256_toUInt32_toNat, Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h32 : i < 32
    · by_cases h8 : i < 8
      · simp [h8, h32, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega,
          show ¬(24 ≤ i) by omega]
      · by_cases h16 : i < 16
        · simp [h8, h32, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
            show 8 * (off + 1) + (i - 8) = 8 * off + i by omega]
        · by_cases h24 : i < 24
          · simp [h8, h32, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
              show 16 ≤ i by omega, show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega,
              show 8 * (off + 2) + (i - 16) = 8 * off + i by omega]
          · simp [h8, h32, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
              show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega,
              show 24 ≤ i by omega, show i - 24 < 8 by omega,
              show 8 * (off + 3) + (i - 24) = 8 * off + i by omega]
    · simp [h32, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
        show ¬(i - 16 < 8) by omega, show ¬(i - 24 < 8) by omega]
  · simp [h, hLen]

private theorem checkRangeAux_sound (f : Nat → Bool) :
    ∀ (fuel lo len : Nat), checkRangeAux f fuel lo len = true →
      ∀ i, lo ≤ i → i < lo + len → f i = true
  | 0, lo, len, h, i, hlo, hhi => by
    simp only [checkRangeAux, beq_iff_eq] at h
    omega
  | _ + 1, lo, 0, _, i, hlo, hhi => by omega
  | _ + 1, lo, 1, h, i, hlo, hhi => by
    have hi : i = lo := by omega
    subst hi; exact h
  | fuel + 1, lo, len + 2, h, i, hlo, hhi => by
    change (checkRangeAux f fuel lo ((len + 2) / 2) &&
      checkRangeAux f fuel (lo + (len + 2) / 2) ((len + 2) - (len + 2) / 2)) = true at h
    rw [Bool.and_eq_true] at h
    by_cases hLeft : i < lo + (len + 2) / 2
    · exact checkRangeAux_sound f fuel lo ((len + 2) / 2) h.1 i hlo hLeft
    · exact checkRangeAux_sound f fuel (lo + (len + 2) / 2) ((len + 2) - (len + 2) / 2) h.2 i
        (by omega) (by omega)

theorem checkRange_sound {n : Nat} {f : Nat → Bool} (h : checkRange n f = true) :
    ∀ i < n, f i = true := fun i hi =>
  checkRangeAux_sound f 16 0 n h i (Nat.zero_le i) (by omega)

theorem rd32LE_sb_toList (b : SizedBytes) (pos : Nat) :
    rd32LE b.toList pos = sbRd32LE b pos := by
  unfold rd32LE sbRd32LE
  have hLen : b.toList.length = b.len := SizedBytes.toList_length b
  by_cases h : pos + 4 ≤ b.len
  · have h' : pos + 4 ≤ b.toList.length := by omega
    simp only [h, h', ↓reduceDIte, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
    have hEq : rdU32At b.toList pos = sbRdU32 b pos := rdU32At_sb_toList b pos
    unfold rdU32At at hEq
    simp only [h', ↓reduceDIte] at hEq
    exact hEq
  · have h' : ¬ (pos + 4 ≤ b.toList.length) := by omega
    simp [h, h']

private theorem rd32List_sb_toList (b : SizedBytes) :
    ∀ (k pos : Nat) (acc : Array UInt32),
      rd32List b.toList k pos acc = sbRd32List b k pos acc
  | 0, _, _ => rfl
  | k + 1, pos, acc => by
    simp only [rd32List, sbRd32List, rd32LE_sb_toList]
    cases sbRd32LE b pos with
    | none => rfl
    | some wp => exact rd32List_sb_toList b k wp.2 (acc.push wp.1)

private theorem parseGates_sb_toList (b : SizedBytes) (nPi total pos idx : Nat)
    (acc : Array (UInt32 × UInt32)) (accRev : List (UInt32 × UInt32))
    (hAcc : acc.toList = accRev.reverse) :
    parseGates b.toList nPi total pos idx acc =
      sbParseGatesRev b nPi total pos idx accRev := by
  unfold parseGates sbParseGatesRev
  by_cases hlt : idx < total
  · have hsub : total - idx = (total - (idx + 1)) + 1 := by omega
    rw [hsub]
    dsimp only [sbParseGatesRevAux]
    simp only [hlt, ↓reduceIte, rd32LE_sb_toList]
    cases sbRd32LE b pos with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨lhs, pos1⟩
      dsimp only
      cases sbRd32LE b pos1 with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨rhs, pos2⟩
        dsimp only
        split
        · exact parseGates_sb_toList b nPi total pos2 (idx + 1) (acc.push (lhs, rhs))
            ((lhs, rhs) :: accRev) (by simp [hAcc])
        · rfl
  · have hsub : total - idx = 0 := by omega
    rw [hsub]
    dsimp only [sbParseGatesRevAux]
    simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
    cases acc with
    | mk l => exact congrArg Array.mk hAcc
termination_by total - idx

private theorem parseOutPairs_sb_toList (b : SizedBytes) (origLen : Nat) :
    ∀ (k pos : Nat) (acc : List (UInt32 × UInt32)),
      parseOutPairs b.toList origLen k pos acc = sbParseOutPairs b origLen k pos acc
  | 0, _, _ => rfl
  | k + 1, pos, acc => by
    simp only [parseOutPairs, sbParseOutPairs, rd32LE_sb_toList]
    cases sbRd32LE b pos with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨lhs, pos1⟩
      dsimp only
      cases sbRd32LE b pos1 with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨rhs, pos2⟩
        dsimp only
        split
        · exact parseOutPairs_sb_toList b origLen k pos2 ((lhs, rhs) :: acc)
        · rfl

theorem parseCecProb_sb_eq (b : SizedBytes) :
    parseCecProb b.toList = sbParseCecProb b := by
  unfold parseCecProb sbParseCecProb
  rw [rd32List_sb_toList]
  cases sbRd32List b 5 0 #[] with
  | none => rfl
  | some hp =>
    dsimp only
    split
    · rw [parseGates_sb_toList b _ _ _ 0 #[] [] rfl]
      cases sbParseGatesRev b _ _ _ 0 [] with
      | none => rfl
      | some gp =>
        dsimp only
        rw [parseOutPairs_sb_toList]
        cases sbParseOutPairs b _ _ _ [] with
        | none => rfl
        | some op => simp [SizedBytes.toList_length]
    · rfl

private theorem gateRangeSb_spec (subSb : SizedBytes) (nPi marksMask : Nat) :
    ∀ (fuel lo len : Nat),
      let res := gateRangeSb subSb nPi marksMask fuel lo len
      let cls := gateRangeClauses subSb nPi marksMask fuel lo len
      res.2.Valid ∧ res.1 = cls.length ∧
      res.2.toList = cls.flatMap encodeDimacsClauseRaw ∧
      cls.length ≤ 3 * len ∧
      (∀ cl ∈ cls, ∃ i, lo ≤ i ∧ i < lo + len ∧
        cl ∈ andClausesRaw (nPi + 1 + i)
          (sbRdU32 subSb (20 + 8 * i)) (sbRdU32 subSb (20 + 8 * i + 4)))
  | 0, lo, len => by
    unfold gateRangeSb gateRangeClauses
    by_cases h : (len == 1 && marksMask.testBit (nPi + 1 + lo)) = true
    · simp only [h, ↓reduceIte]
      have hlen : len = 1 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
      refine ⟨SizedBytes.ofList_valid _, by simp [andClausesRaw], SizedBytes.toList_ofList _,
        by simp [andClausesRaw, hlen], fun cl hcl => ⟨lo, Nat.le_refl _, by omega, hcl⟩⟩
    · have hf : (len == 1 && marksMask.testBit (nPi + 1 + lo)) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨sbEmpty_valid, rfl, rfl, Nat.zero_le _, fun _ hcl => by cases hcl⟩
  | _ + 1, _, 0 =>
    ⟨sbEmpty_valid, rfl, rfl, Nat.zero_le _, fun _ hcl => by cases hcl⟩
  | _ + 1, lo, 1 => by
    unfold gateRangeSb gateRangeClauses
    by_cases h : marksMask.testBit (nPi + 1 + lo) = true
    · simp only [h, ↓reduceIte]
      refine ⟨SizedBytes.ofList_valid _, by simp [andClausesRaw], SizedBytes.toList_ofList _,
        by simp [andClausesRaw], fun cl hcl => ⟨lo, Nat.le_refl _, by omega, hcl⟩⟩
    · have hf : marksMask.testBit (nPi + 1 + lo) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨sbEmpty_valid, rfl, rfl, Nat.zero_le _, fun _ hcl => by cases hcl⟩
  | fuel + 1, lo, len + 2 => by
    have hL := gateRangeSb_spec subSb nPi marksMask fuel lo ((len + 2) / 2)
    have hR := gateRangeSb_spec subSb nPi marksMask fuel (lo + (len + 2) / 2)
      ((len + 2) - (len + 2) / 2)
    have hSb : gateRangeSb subSb nPi marksMask (fuel + 1) lo (len + 2) =
        let (c1, s1) := gateRangeSb subSb nPi marksMask fuel lo ((len + 2) / 2)
        let (c2, s2) := gateRangeSb subSb nPi marksMask fuel (lo + (len + 2) / 2)
          ((len + 2) - (len + 2) / 2)
        (c1 + c2, sbConcat s1 s2) := rfl
    have hCl : gateRangeClauses subSb nPi marksMask (fuel + 1) lo (len + 2) =
        gateRangeClauses subSb nPi marksMask fuel lo ((len + 2) / 2) ++
          gateRangeClauses subSb nPi marksMask fuel (lo + (len + 2) / 2)
            ((len + 2) - (len + 2) / 2) := rfl
    dsimp only at hL hR ⊢
    rw [hSb, hCl]
    dsimp only
    refine ⟨sbConcat_valid hL.1 hR.1, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hL.2.1, hR.2.1]
    · rw [toList_sbConcat hL.1 hR.1, List.flatMap_append, hL.2.2.1, hR.2.2.1]
    · rw [List.length_append]; have := hL.2.2.2.1; have := hR.2.2.2.1; omega
    · intro cl hcl
      rcases List.mem_append.mp hcl with hcl | hcl
      · obtain ⟨i, h1, h2, h3⟩ := hL.2.2.2.2 cl hcl
        exact ⟨i, h1, by omega, h3⟩
      · obtain ⟨i, h1, h2, h3⟩ := hR.2.2.2.2 cl hcl
        exact ⟨i, by omega, by omega, h3⟩

private theorem outRangeSb_spec (subSb : SizedBytes) (nGates baseVar : Nat) :
    ∀ (fuel lo len : Nat),
      let res := outRangeSb subSb nGates baseVar fuel lo len
      let xcls := outRangeXorClauses subSb nGates baseVar fuel lo len
      let olits := outRangeOrLits subSb nGates baseVar fuel lo len
      res.2.1.Valid ∧ res.2.2.Valid ∧
      res.1 = xcls.length ∧
      res.2.1.toList = xcls.flatMap encodeDimacsClauseRaw ∧
      res.2.2.toList = olits.flatMap LeanQbe.T.Examples.LratBytes.encodeDimacsLit ∧
      xcls.length ≤ 2 * len ∧
      (∀ cl ∈ xcls, ∃ k, lo ≤ k ∧ k < lo + len ∧
        cl ∈ outXorClausesRaw (baseVar + 1 + k)
          (sbRdU32 subSb (20 + 8 * nGates + 8 * k))
          (sbRdU32 subSb (20 + 8 * nGates + 8 * k + 4))) ∧
      (∀ l ∈ olits, ∃ k, lo ≤ k ∧ k < lo + len ∧ l = (baseVar + 1 + k, true)) ∧
      (len ≤ 2 ^ fuel → ∀ k, lo ≤ k → k < lo + len →
        sbRdU32 subSb (20 + 8 * nGates + 8 * k) ≠
          sbRdU32 subSb (20 + 8 * nGates + 8 * k + 4) →
        (baseVar + 1 + k, true) ∈ olits)
  | 0, lo, len => by
    unfold outRangeSb outRangeXorClauses outRangeOrLits
    dsimp only
    by_cases h : (len == 1 && (sbRdU32 subSb (20 + 8 * nGates + 8 * lo) !=
        sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4))) = true
    · simp only [h, ↓reduceIte]
      have hlen : len = 1 := by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
      refine ⟨SizedBytes.ofList_valid _, SizedBytes.ofList_valid _, by simp [outXorClausesRaw],
        SizedBytes.toList_ofList _,
        by rw [SizedBytes.toList_ofList]; simp,
        by simp [outXorClausesRaw, hlen],
        fun cl hcl => ⟨lo, Nat.le_refl _, by omega, hcl⟩,
        fun l hl => ⟨lo, Nat.le_refl _, by omega, List.mem_singleton.mp hl⟩,
        fun _ k hk1 hk2 _ => by
          have hk : k = lo := by omega
          subst hk; exact List.mem_singleton_self _⟩
    · have hf : (len == 1 && (sbRdU32 subSb (20 + 8 * nGates + 8 * lo) !=
          sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4))) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨sbEmpty_valid, sbEmpty_valid, rfl, rfl, rfl, Nat.zero_le _,
        (fun _ hcl => by cases hcl), (fun _ hl => by cases hl),
        fun hpow k hk1 hk2 hne => ?_⟩
      have hlen1 : len = 1 := by simp at hpow; omega
      have hk : k = lo := by omega
      subst hk
      have hbne : (sbRdU32 subSb (20 + 8 * nGates + 8 * k) !=
          sbRdU32 subSb (20 + 8 * nGates + 8 * k + 4)) = true := bne_iff_ne.mpr hne
      simp [hlen1, hbne] at hf
  | _ + 1, _, 0 =>
    ⟨sbEmpty_valid, sbEmpty_valid, rfl, rfl, rfl, Nat.zero_le _,
      (fun _ hcl => by cases hcl), (fun _ hl => by cases hl), fun _ _ h1 h2 _ => by omega⟩
  | _ + 1, lo, 1 => by
    unfold outRangeSb outRangeXorClauses outRangeOrLits
    dsimp only
    by_cases h : (sbRdU32 subSb (20 + 8 * nGates + 8 * lo) !=
        sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4)) = true
    · simp only [h, ↓reduceIte]
      refine ⟨SizedBytes.ofList_valid _, SizedBytes.ofList_valid _, by simp [outXorClausesRaw],
        SizedBytes.toList_ofList _,
        by rw [SizedBytes.toList_ofList]; simp,
        by simp [outXorClausesRaw],
        fun cl hcl => ⟨lo, Nat.le_refl _, by omega, hcl⟩,
        fun l hl => ⟨lo, Nat.le_refl _, by omega, List.mem_singleton.mp hl⟩,
        fun _ k hk1 hk2 _ => by
          have hk : k = lo := by omega
          subst hk; exact List.mem_singleton_self _⟩
    · have hf : (sbRdU32 subSb (20 + 8 * nGates + 8 * lo) !=
          sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4)) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨sbEmpty_valid, sbEmpty_valid, rfl, rfl, rfl, Nat.zero_le _,
        (fun _ hcl => by cases hcl), (fun _ hl => by cases hl),
        fun _ k hk1 hk2 hne => ?_⟩
      have hk : k = lo := by omega
      subst hk
      exact absurd (bne_iff_ne.mpr hne) (by rw [hf]; decide)
  | fuel + 1, lo, len + 2 => by
    have hL := outRangeSb_spec subSb nGates baseVar fuel lo ((len + 2) / 2)
    have hR := outRangeSb_spec subSb nGates baseVar fuel (lo + (len + 2) / 2)
      ((len + 2) - (len + 2) / 2)
    have hSb : outRangeSb subSb nGates baseVar (fuel + 1) lo (len + 2) =
        let (c1, x1, o1) := outRangeSb subSb nGates baseVar fuel lo ((len + 2) / 2)
        let (c2, x2, o2) := outRangeSb subSb nGates baseVar fuel (lo + (len + 2) / 2)
          ((len + 2) - (len + 2) / 2)
        (c1 + c2, sbConcat x1 x2, sbConcat o1 o2) := rfl
    have hXc : outRangeXorClauses subSb nGates baseVar (fuel + 1) lo (len + 2) =
        outRangeXorClauses subSb nGates baseVar fuel lo ((len + 2) / 2) ++
          outRangeXorClauses subSb nGates baseVar fuel (lo + (len + 2) / 2)
            ((len + 2) - (len + 2) / 2) := rfl
    have hOl : outRangeOrLits subSb nGates baseVar (fuel + 1) lo (len + 2) =
        outRangeOrLits subSb nGates baseVar fuel lo ((len + 2) / 2) ++
          outRangeOrLits subSb nGates baseVar fuel (lo + (len + 2) / 2)
            ((len + 2) - (len + 2) / 2) := rfl
    dsimp only at hL hR ⊢
    rw [hSb, hXc, hOl]
    dsimp only
    refine ⟨sbConcat_valid hL.1 hR.1, sbConcat_valid hL.2.1 hR.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hL.2.2.1, hR.2.2.1]
    · rw [toList_sbConcat hL.1 hR.1, List.flatMap_append, hL.2.2.2.1, hR.2.2.2.1]
    · rw [toList_sbConcat hL.2.1 hR.2.1, List.flatMap_append, hL.2.2.2.2.1, hR.2.2.2.2.1]
    · rw [List.length_append]; have := hL.2.2.2.2.2.1; have := hR.2.2.2.2.2.1; omega
    · intro cl hcl
      rcases List.mem_append.mp hcl with hcl | hcl
      · obtain ⟨k, h1, h2, h3⟩ := hL.2.2.2.2.2.2.1 cl hcl
        exact ⟨k, h1, by omega, h3⟩
      · obtain ⟨k, h1, h2, h3⟩ := hR.2.2.2.2.2.2.1 cl hcl
        exact ⟨k, by omega, by omega, h3⟩
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨k, h1, h2, h3⟩ := hL.2.2.2.2.2.2.2.1 l hl
        exact ⟨k, h1, by omega, h3⟩
      · obtain ⟨k, h1, h2, h3⟩ := hR.2.2.2.2.2.2.2.1 l hl
        exact ⟨k, by omega, by omega, h3⟩
    · intro hpow k hk1 hk2 hne
      have hpow' : len + 2 ≤ 2 * 2 ^ fuel := by
        simpa [Nat.pow_succ, Nat.mul_comm] using hpow
      rw [List.mem_append]
      by_cases hLeft : k < lo + (len + 2) / 2
      · exact Or.inl (hL.2.2.2.2.2.2.2.2 (by omega) k hk1 hLeft hne)
      · exact Or.inr (hR.2.2.2.2.2.2.2.2 (by omega) k (by omega) (by omega) hne)

private theorem natLowBits_eq_mod (n bits : Nat) : natLowBits n bits = n % 2 ^ bits := by
  unfold natLowBits
  change n &&& (1 <<< bits - 1) = n % 2 ^ bits
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem nat_land_u32_eq_mod (n : Nat) : Nat.land n 4294967295 = n % 2 ^ 32 := by
  change n &&& (2 ^ 32 - 1) = n % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod n 32

private theorem nat_shiftRight_mod_lt (n k s w : Nat) (h : s + w ≤ k) :
    ((n % 2 ^ k) >>> s) % 2 ^ w = (n >>> s) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < w
  · simp [hi, show s + i < k by omega]
  · simp [hi]

private theorem nat_shr_shr (n a b : Nat) : (n >>> a) >>> b = n >>> (a + b) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_shiftRight, Nat.add_assoc]

private theorem nat_land1_beq1_eq_testBit0 (m : Nat) :
    (Nat.land m 1 == 1) = m.testBit 0 := by
  have h1 : Nat.land m 1 = m % 2 := by
    change m &&& (2 ^ 1 - 1) = m % 2 ^ 1
    exact Nat.and_two_pow_sub_one_eq_mod m 1
  rw [h1, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]

private theorem gateSliceSb_eq_gateRangeSb (subSb : SizedBytes) (nPi marksMask : Nat) :
    ∀ (fuel lo len gateBits marksBits : Nat),
      (∀ j < len,
        UInt32.ofNat ((gateBits >>> (64 * j)) % 2 ^ 32) = sbRdU32 subSb (20 + 8 * (lo + j)) ∧
        UInt32.ofNat ((gateBits >>> (64 * j + 32)) % 2 ^ 32) =
          sbRdU32 subSb (20 + 8 * (lo + j) + 4)) →
      (∀ j < len, marksBits.testBit j = marksMask.testBit (nPi + 1 + (lo + j))) →
      gateSliceSb nPi fuel lo len gateBits marksBits =
        gateRangeSb subSb nPi marksMask fuel lo len
  | 0, lo, len, gateBits, marksBits, hG, hM => by
    unfold gateSliceSb gateRangeSb
    by_cases h1 : len = 1
    · subst h1
      have hG0 := hG 0 (by omega)
      have hM0 := hM 0 (by omega)
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.shiftRight_zero] at hG0 hM0
      rw [nat_land1_beq1_eq_testBit0, hM0]
      change (if (1 == 1 && marksMask.testBit (nPi + 1 + lo)) = true then
        let lhs := UInt32.ofNat (Nat.land gateBits 4294967295)
        let rhs := UInt32.ofNat (Nat.land (gateBits >>> 32) 4294967295)
        (3, SizedBytes.ofList
          ((andClausesRaw (nPi + 1 + lo) lhs rhs).flatMap encodeDimacsClauseRaw))
        else (0, sbEmpty)) = _
      rw [nat_land_u32_eq_mod, nat_land_u32_eq_mod, hG0.1, hG0.2]
    · have hne : (len == 1) = false := beq_false_of_ne h1
      dsimp only; simp [hne]
  | _ + 1, _, 0, _, _, _, _ => rfl
  | _ + 1, lo, 1, gateBits, marksBits, hG, hM => by
    have hG0 := hG 0 (by omega)
    have hM0 := hM 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.shiftRight_zero] at hG0 hM0
    change (if (Nat.land marksBits 1 == 1) = true then
      let lhs := UInt32.ofNat (Nat.land gateBits 4294967295)
      let rhs := UInt32.ofNat (Nat.land (gateBits >>> 32) 4294967295)
      (3, SizedBytes.ofList
        ((andClausesRaw (nPi + 1 + lo) lhs rhs).flatMap encodeDimacsClauseRaw))
      else (0, sbEmpty)) =
      (if marksMask.testBit (nPi + 1 + lo) = true then
        let cls := andClausesRaw (nPi + 1 + lo)
          (sbRdU32 subSb (20 + 8 * lo)) (sbRdU32 subSb (20 + 8 * lo + 4))
        (3, SizedBytes.ofList (cls.flatMap encodeDimacsClauseRaw))
      else (0, sbEmpty))
    rw [nat_land1_beq1_eq_testBit0, hM0, nat_land_u32_eq_mod, nat_land_u32_eq_mod, hG0.1, hG0.2]
  | fuel + 1, lo, len + 2, gateBits, marksBits, hG, hM => by
    have hSl : gateSliceSb nPi (fuel + 1) lo (len + 2) gateBits marksBits =
        let half := (len + 2) / 2
        let (c1, s1) := gateSliceSb nPi fuel lo half
          (natLowBits gateBits (64 * half)) (natLowBits marksBits half)
        let (c2, s2) := gateSliceSb nPi fuel (lo + half) (len + 2 - half)
          (Nat.shiftRight gateBits (64 * half)) (Nat.shiftRight marksBits half)
        (c1 + c2, sbConcat s1 s2) := rfl
    have hRg : gateRangeSb subSb nPi marksMask (fuel + 1) lo (len + 2) =
        let half := (len + 2) / 2
        let (c1, s1) := gateRangeSb subSb nPi marksMask fuel lo half
        let (c2, s2) := gateRangeSb subSb nPi marksMask fuel (lo + half) (len + 2 - half)
        (c1 + c2, sbConcat s1 s2) := rfl
    rw [hSl, hRg]
    dsimp only
    rw [gateSliceSb_eq_gateRangeSb subSb nPi marksMask fuel lo ((len + 2) / 2) _ _
          (fun j hj => by
            rw [natLowBits_eq_mod, nat_shiftRight_mod_lt _ _ _ _ (by omega),
              nat_shiftRight_mod_lt _ _ _ _ (by omega)]
            exact hG j (by omega))
          (fun j hj => by
            rw [natLowBits_eq_mod, Nat.testBit_mod_two_pow,
              show decide (j < (len + 2) / 2) = true from decide_eq_true hj, Bool.true_and]
            exact hM j (by omega)),
        gateSliceSb_eq_gateRangeSb subSb nPi marksMask fuel (lo + (len + 2) / 2)
          (len + 2 - (len + 2) / 2) _ _
          (fun j hj => by
            have h1 : (gateBits.shiftRight (64 * ((len + 2) / 2)) >>> (64 * j)) =
                gateBits >>> (64 * ((len + 2) / 2 + j)) := by
              change (gateBits >>> (64 * ((len + 2) / 2))) >>> (64 * j) = _
              rw [nat_shr_shr, show 64 * ((len + 2) / 2) + 64 * j =
                64 * ((len + 2) / 2 + j) by omega]
            have h2 : (gateBits.shiftRight (64 * ((len + 2) / 2)) >>> (64 * j + 32)) =
                gateBits >>> (64 * ((len + 2) / 2 + j) + 32) := by
              change (gateBits >>> (64 * ((len + 2) / 2))) >>> (64 * j + 32) = _
              rw [nat_shr_shr, show 64 * ((len + 2) / 2) + (64 * j + 32) =
                64 * ((len + 2) / 2 + j) + 32 by omega]
            rw [h1, h2, show lo + (len + 2) / 2 + j = lo + ((len + 2) / 2 + j) by omega]
            exact hG ((len + 2) / 2 + j) (by omega))
          (fun j hj => by
            change (marksBits >>> ((len + 2) / 2)).testBit j = _
            rw [Nat.testBit_shiftRight, show lo + (len + 2) / 2 + j =
              lo + ((len + 2) / 2 + j) by omega]
            exact hM ((len + 2) / 2 + j) (by omega))]

private theorem outSliceSb_eq_outRangeSb (subSb : SizedBytes) (nGates baseVar : Nat) :
    ∀ (fuel lo len outBits : Nat),
      (∀ j < len,
        UInt32.ofNat ((outBits >>> (64 * j)) % 2 ^ 32) =
          sbRdU32 subSb (20 + 8 * nGates + 8 * (lo + j)) ∧
        UInt32.ofNat ((outBits >>> (64 * j + 32)) % 2 ^ 32) =
          sbRdU32 subSb (20 + 8 * nGates + 8 * (lo + j) + 4)) →
      outSliceSb baseVar fuel lo len outBits =
        outRangeSb subSb nGates baseVar fuel lo len
  | 0, lo, len, outBits, hO => by
    unfold outSliceSb outRangeSb
    by_cases h1 : len = 1
    · subst h1
      have hO0 := hO 0 (by omega)
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.shiftRight_zero] at hO0
      change (let l1 := UInt32.ofNat (Nat.land outBits 4294967295)
        let l2 := UInt32.ofNat (Nat.land (outBits >>> 32) 4294967295)
        if (1 == 1 && l1 != l2) = true then
          (2, SizedBytes.ofList ((outXorClausesRaw (baseVar + 1 + lo) l1 l2).flatMap
            encodeDimacsClauseRaw),
           SizedBytes.ofList
             (LeanQbe.T.Examples.LratBytes.encodeDimacsLit (baseVar + 1 + lo, true)))
        else (0, sbEmpty, sbEmpty)) = _
      rw [nat_land_u32_eq_mod, nat_land_u32_eq_mod, hO0.1, hO0.2]
    · have hne : (len == 1) = false := beq_false_of_ne h1
      dsimp only; simp [hne]
  | _ + 1, _, 0, _, _ => rfl
  | _ + 1, lo, 1, outBits, hO => by
    have hO0 := hO 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.shiftRight_zero] at hO0
    change (let l1 := UInt32.ofNat (Nat.land outBits 4294967295)
      let l2 := UInt32.ofNat (Nat.land (outBits >>> 32) 4294967295)
      if (l1 != l2) = true then
        (2, SizedBytes.ofList ((outXorClausesRaw (baseVar + 1 + lo) l1 l2).flatMap
          encodeDimacsClauseRaw),
         SizedBytes.ofList
           (LeanQbe.T.Examples.LratBytes.encodeDimacsLit (baseVar + 1 + lo, true)))
      else (0, sbEmpty, sbEmpty)) =
      (let l1 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo)
       let l2 := sbRdU32 subSb (20 + 8 * nGates + 8 * lo + 4)
       if (l1 != l2) = true then
         (2, SizedBytes.ofList ((outXorClausesRaw (baseVar + 1 + lo) l1 l2).flatMap
           encodeDimacsClauseRaw),
          SizedBytes.ofList
            (LeanQbe.T.Examples.LratBytes.encodeDimacsLit (baseVar + 1 + lo, true)))
       else (0, sbEmpty, sbEmpty))
    rw [nat_land_u32_eq_mod, nat_land_u32_eq_mod, hO0.1, hO0.2]
  | fuel + 1, lo, len + 2, outBits, hO => by
    have hSl : outSliceSb baseVar (fuel + 1) lo (len + 2) outBits =
        let half := (len + 2) / 2
        let (c1, x1, o1) := outSliceSb baseVar fuel lo half (natLowBits outBits (64 * half))
        let (c2, x2, o2) := outSliceSb baseVar fuel (lo + half) (len + 2 - half)
          (Nat.shiftRight outBits (64 * half))
        (c1 + c2, sbConcat x1 x2, sbConcat o1 o2) := rfl
    have hRg : outRangeSb subSb nGates baseVar (fuel + 1) lo (len + 2) =
        let half := (len + 2) / 2
        let (c1, x1, o1) := outRangeSb subSb nGates baseVar fuel lo half
        let (c2, x2, o2) := outRangeSb subSb nGates baseVar fuel (lo + half) (len + 2 - half)
        (c1 + c2, sbConcat x1 x2, sbConcat o1 o2) := rfl
    rw [hSl, hRg]
    dsimp only
    rw [outSliceSb_eq_outRangeSb subSb nGates baseVar fuel lo ((len + 2) / 2) _
          (fun j hj => by
            rw [natLowBits_eq_mod, nat_shiftRight_mod_lt _ _ _ _ (by omega),
              nat_shiftRight_mod_lt _ _ _ _ (by omega)]
            exact hO j (by omega)),
        outSliceSb_eq_outRangeSb subSb nGates baseVar fuel (lo + (len + 2) / 2)
          (len + 2 - (len + 2) / 2) _
          (fun j hj => by
            have h1 : (outBits.shiftRight (64 * ((len + 2) / 2)) >>> (64 * j)) =
                outBits >>> (64 * ((len + 2) / 2 + j)) := by
              change (outBits >>> (64 * ((len + 2) / 2))) >>> (64 * j) = _
              rw [nat_shr_shr, show 64 * ((len + 2) / 2) + 64 * j =
                64 * ((len + 2) / 2 + j) by omega]
            have h2 : (outBits.shiftRight (64 * ((len + 2) / 2)) >>> (64 * j + 32)) =
                outBits >>> (64 * ((len + 2) / 2 + j) + 32) := by
              change (outBits >>> (64 * ((len + 2) / 2))) >>> (64 * j + 32) = _
              rw [nat_shr_shr, show 64 * ((len + 2) / 2) + (64 * j + 32) =
                64 * ((len + 2) / 2 + j) + 32 by omega]
            rw [h1, h2, show lo + (len + 2) / 2 + j = lo + ((len + 2) / 2 + j) by omega]
            exact hO ((len + 2) / 2 + j) (by omega))]

theorem encodeMiterDimacsSb_toList (subSb : SizedBytes) (marksMask : Nat)
    (hLenBnd : 20 + 8 * (sbRdU32 subSb 12).toNat + 8 * (sbRdU32 subSb 16).toNat ≤ subSb.len) :
    (encodeMiterDimacsSb subSb marksMask).toList =
      LeanQbe.T.Examples.Dimacs.encodeDimacsWithMv
        ((sbRdU32 subSb 8).toNat + 1 + (sbRdU32 subSb 12).toNat + (sbRdU32 subSb 16).toNat)
        ((miterAllClausesRaw subSb marksMask).map CNF.Clause.ofLiterals) := by
  unfold encodeMiterDimacsSb miterAllClausesRaw LeanQbe.T.Examples.Dimacs.encodeDimacsWithMv
  dsimp only
  let nPi := (sbRdU32 subSb 8).toNat
  let nGates := (sbRdU32 subSb 12).toNat
  let nOut := (sbRdU32 subSb 16).toNat
  let baseVar := nPi + 1 + nGates
  have hGSl :
      gateSliceSb nPi 18 0 nGates
        (natLowBits (Nat.shiftRight subSb.n 160) (64 * nGates))
        (natLowBits (Nat.shiftRight marksMask (nPi + 1)) nGates) =
      gateRangeSb subSb nPi marksMask 18 0 nGates :=
    gateSliceSb_eq_gateRangeSb subSb nPi marksMask 18 0 nGates _ _
      (fun j hj => by
        rw [natLowBits_eq_mod, nat_shiftRight_mod_lt _ _ _ _ (by omega),
          nat_shiftRight_mod_lt _ _ _ _ (by omega)]
        change UInt32.ofNat (((subSb.n >>> 160) >>> (64 * j)) % 2 ^ 32) = _ ∧
          UInt32.ofNat (((subSb.n >>> 160) >>> (64 * j + 32)) % 2 ^ 32) = _
        rw [nat_shr_shr, nat_shr_shr]
        have hb1 : 20 + 8 * (0 + j) + 4 ≤ subSb.len := by dsimp only [nGates] at hj; omega
        have hb2 : 20 + 8 * (0 + j) + 4 + 4 ≤ subSb.len := by dsimp only [nGates] at hj; omega
        constructor
        · unfold sbRdU32; simp only [hb1, ↓reduceIte]
          rw [nat_land_u32_eq_mod]
          change UInt32.ofNat ((subSb.n >>> (160 + 64 * j)) % 2 ^ 32) =
            UInt32.ofNat ((subSb.n >>> (8 * (20 + 8 * (0 + j)))) % 2 ^ 32)
          rw [show 160 + 64 * j = 8 * (20 + 8 * (0 + j)) by omega]
        · unfold sbRdU32; simp only [hb2, ↓reduceIte]
          rw [nat_land_u32_eq_mod]
          change UInt32.ofNat ((subSb.n >>> (160 + (64 * j + 32))) % 2 ^ 32) =
            UInt32.ofNat ((subSb.n >>> (8 * (20 + 8 * (0 + j) + 4))) % 2 ^ 32)
          rw [show 160 + (64 * j + 32) = 8 * (20 + 8 * (0 + j) + 4) by omega])
      (fun j hj => by
        rw [natLowBits_eq_mod, Nat.testBit_mod_two_pow,
          show decide (j < nGates) = true by simp [hj], Bool.true_and]
        change (marksMask >>> (nPi + 1)).testBit j = _
        rw [Nat.testBit_shiftRight, Nat.zero_add])
  have hOSl :
      outSliceSb baseVar 18 0 nOut
        (natLowBits (Nat.shiftRight subSb.n (8 * (20 + 8 * nGates))) (64 * nOut)) =
      outRangeSb subSb nGates baseVar 18 0 nOut :=
    outSliceSb_eq_outRangeSb subSb nGates baseVar 18 0 nOut _
      (fun j hj => by
        rw [natLowBits_eq_mod, nat_shiftRight_mod_lt _ _ _ _ (by omega),
          nat_shiftRight_mod_lt _ _ _ _ (by omega)]
        change UInt32.ofNat (((subSb.n >>> (8 * (20 + 8 * nGates))) >>> (64 * j)) % 2 ^ 32) = _ ∧
          UInt32.ofNat (((subSb.n >>> (8 * (20 + 8 * nGates))) >>> (64 * j + 32)) % 2 ^ 32) = _
        rw [nat_shr_shr, nat_shr_shr]
        have hb1 : 20 + 8 * nGates + 8 * (0 + j) + 4 ≤ subSb.len := by
          dsimp only [nGates, nOut] at hj ⊢; omega
        have hb2 : 20 + 8 * nGates + 8 * (0 + j) + 4 + 4 ≤ subSb.len := by
          dsimp only [nGates, nOut] at hj ⊢; omega
        constructor
        · unfold sbRdU32; simp only [hb1, ↓reduceIte]
          rw [nat_land_u32_eq_mod]
          change UInt32.ofNat ((subSb.n >>> (8 * (20 + 8 * nGates) + 64 * j)) % 2 ^ 32) =
            UInt32.ofNat ((subSb.n >>> (8 * (20 + 8 * nGates + 8 * (0 + j)))) % 2 ^ 32)
          rw [show 8 * (20 + 8 * nGates) + 64 * j = 8 * (20 + 8 * nGates + 8 * (0 + j)) by omega]
        · unfold sbRdU32; simp only [hb2, ↓reduceIte]
          rw [nat_land_u32_eq_mod]
          change UInt32.ofNat ((subSb.n >>> (8 * (20 + 8 * nGates) + (64 * j + 32))) % 2 ^ 32) =
            UInt32.ofNat ((subSb.n >>> (8 * (20 + 8 * nGates + 8 * (0 + j) + 4))) % 2 ^ 32)
          rw [show 8 * (20 + 8 * nGates) + (64 * j + 32) =
            8 * (20 + 8 * nGates + 8 * (0 + j) + 4) by omega])
  rw [hGSl, hOSl]
  have hG := gateRangeSb_spec subSb nPi marksMask 18 0 nGates
  have hO := outRangeSb_spec subSb nGates baseVar 18 0 nOut
  dsimp only at hG hO
  have hV_orEnd : (SizedBytes.ofList
      [LeanQbe.T.Examples.LratBytes.asciiZero, LeanQbe.T.Examples.LratBytes.asciiNewline]).Valid :=
    SizedBytes.ofList_valid _
  have hV_orCl := sbConcat_valid hO.2.1 hV_orEnd
  have hV_xOr := sbConcat_valid hO.1 hV_orCl
  have hV_gxOr := sbConcat_valid hG.1 hV_xOr
  have hV_c0 := SizedBytes.ofList_valid (encodeDimacsClauseRaw [(1, false)])
  have hV_body := sbConcat_valid hV_c0 hV_gxOr
  have hV_hdr := SizedBytes.ofList_valid
    (LeanQbe.T.Examples.LratBytes.dimacsHeaderPrefix ++
     LeanQbe.T.Examples.LratBytes.natToBytes (baseVar + nOut) ++
     [LeanQbe.T.Examples.LratBytes.asciiSpace] ++
     LeanQbe.T.Examples.LratBytes.natToBytes
       (1 + (gateRangeSb subSb nPi marksMask 18 0 nGates).1 +
         (outRangeSb subSb nGates baseVar 18 0 nOut).1 + 1) ++
     [LeanQbe.T.Examples.LratBytes.asciiNewline])
  rw [toList_sbConcat hV_hdr hV_body, toList_sbConcat hV_c0 hV_gxOr,
      toList_sbConcat hG.1 hV_xOr, toList_sbConcat hO.1 hV_orCl,
      toList_sbConcat hO.2.1 hV_orEnd,
      SizedBytes.toList_ofList, SizedBytes.toList_ofList, SizedBytes.toList_ofList,
      hG.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1]
  have hLenEq :
      1 + (gateRangeSb subSb nPi marksMask 18 0 nGates).1 +
        (outRangeSb subSb nGates baseVar 18 0 nOut).1 + 1 =
      ((((1, false) :: [] : List (Literal Nat)) ::
        gateRangeClauses subSb nPi marksMask 18 0 nGates ++
        outRangeXorClauses subSb nGates baseVar 18 0 nOut ++
        [outRangeOrLits subSb nGates baseVar 18 0 nOut]).map CNF.Clause.ofLiterals).length := by
    simp only [List.length_map, List.length_cons, List.length_append, List.length_nil]
    rw [hG.2.1, hO.2.2.1]; omega
  rw [hLenEq]
  have hFlatMap : ∀ cls : List (List (Literal Nat)),
      (cls.map CNF.Clause.ofLiterals).flatMap LeanQbe.T.Examples.Dimacs.encodeDimacsClause =
        cls.flatMap encodeDimacsClauseRaw := by
    intro cls
    rw [List.flatMap_map]
    congr 1; funext cl
    unfold LeanQbe.T.Examples.Dimacs.encodeDimacsClause encodeDimacsClauseRaw
    rw [CNF.Clause.literals_ofLiterals]
  rw [hFlatMap]
  simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
    encodeDimacsClauseRaw, List.append_assoc]
  rfl

/-- Discharge a structurally identical miter (`∀ k, l1_k == l2_k`) in pure `<= std3` (`0` obs). -/
theorem miterEquiv_of_subSbTrivial {subSb : SizedBytes}
    (hTriv : checkSubSbTrivial subSb = true) :
    ∀ p : CecProb, parseCecProb subSb.toList = some p → MiterEquiv p.toMiter := by
  intro p hParse
  have hLay := parseCecProb_layout hParse
  unfold checkSubSbTrivial at hTriv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hTriv
  have hNOut : (sbRdU32 subSb 16).toNat = p.outs.length := by
    rw [← rdU32At_sb_toList]; exact hLay.nOut_eq
  have hNGates : (sbRdU32 subSb 12).toNat = p.orig.nodes.size := by
    rw [← rdU32At_sb_toList]; exact hLay.nGates_eq
  dsimp only [MiterEquiv, CecProb.toMiter]
  intro ρ q hq
  obtain ⟨k, hk, hqEq⟩ := List.mem_iff_getElem.mp hq
  have hChk := beq_iff_eq.mp (checkRange_sound hTriv.2 k (by omega))
  have hOutK := hLay.outs_eq k hk
  rw [rdU32At_sb_toList, rdU32At_sb_toList, ← hNGates] at hOutK
  rw [← hqEq, hOutK, hChk]

private theorem foldl_cnf_sat_raw {α : Nat → Bool} {cls : List (CNF.Clause Nat)} {init : CNF Nat}
    (hinit : CNF.Sat α init) (hcls : ∀ cl ∈ cls, CNF.Clause.Sat α cl) :
    CNF.Sat α (cls.foldl CNF.add init) := by
  induction cls generalizing init with
  | nil => exact hinit
  | cons cl cls ih =>
    simp only [List.foldl_cons]
    exact ih (CNF.sat_add.mpr ⟨hcls cl List.mem_cons_self, hinit⟩)
      (fun c hc => hcls c (List.mem_cons_of_mem _ hc))

private theorem clause_sat_of_mem_lit {α : Nat → Bool} {ls : List (Literal Nat)}
    {l : Literal Nat} (hl : l ∈ ls) (heq : α l.1 = l.2) :
    CNF.Clause.Sat α (CNF.Clause.ofLiterals ls) :=
  CNF.Clause.sat_of_mem_of_eq
    (CNF.Clause.mem_literals_iff.mp (by rw [CNF.Clause.literals_ofLiterals]; exact hl)) heq

private theorem litToDimacs_bd {l : UInt32} {N : Nat} (hl : (l >>> 1).toNat < N) :
    1 ≤ (Tseitin.litToDimacs l).1 ∧ (Tseitin.litToDimacs l).1 ≤ N := by
  simp only [Tseitin.litToDimacs]; omega

private theorem litToDimacs_eval_eq (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    (g.evalNode ρ ((Tseitin.litToDimacs l).1 - 1) == (Tseitin.litToDimacs l).2) =
      g.evalLit ρ l := by
  simp only [Tseitin.litToDimacs, Nat.add_sub_cancel, Aig.evalLit]
  have hne : ((l &&& 1) != 0) = !((l &&& 1) == 0) := rfl
  rw [hne]
  cases g.evalNode ρ (l >>> 1).toNat <;> cases ((l &&& 1) == 0) <;> rfl

private theorem eq_not_of_beq_false {a b : Bool} (h : (a == b) = false) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Lift a passing `lratProc` (`rc = 1#64`) `runExec` postcondition + depth-18
`checkSubSbMatchesCnfSb` directly to `MiterEquiv` (`<= std3`, zero `cecProc` dependency!). -/
theorem miterEquiv_of_lratRunExec {workLen : Nat} {subSb cnfSb prfSb : SizedBytes}
    {outs : NativeOutputs} (marksMask : Nat)
    (hLrat : NativeProc.post (lratProc workLen) (sizedInputs #[cnfSb, prfSb])
      (NativeObs.mk 1#64 outs))
    (hMatch : checkSubSbMatchesCnfSb subSb cnfSb marksMask = true) :
    ∀ p : CecProb, parseCecProb subSb.toList = some p → MiterEquiv p.toMiter := by
  intro p hParse
  have hLay := parseCecProb_layout hParse
  have hpWf := parseCecProb_wf hParse
  have hNPi : (sbRdU32 subSb 8).toNat = p.orig.A := by
    rw [← rdU32At_sb_toList]; exact hLay.nPi_eq
  have hNGates : (sbRdU32 subSb 12).toNat = p.orig.nodes.size := by
    rw [← rdU32At_sb_toList]; exact hLay.nGates_eq
  have hNOut : (sbRdU32 subSb 16).toNat = p.outs.length := by
    rw [← rdU32At_sb_toList]; exact hLay.nOut_eq
  unfold checkSubSbMatchesCnfSb checkMiterDimBounds at hMatch
  dsimp only at hMatch
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨⟨⟨_, hOutCap⟩, hNvBd⟩, hNcBd⟩, hLenEq, hNEq⟩
  have hSbEq : encodeMiterDimacsSb subSb marksMask = cnfSb := by
    cases hB : encodeMiterDimacsSb subSb marksMask with
    | mk l1 n1 =>
      cases cnfSb with
      | mk l2 n2 =>
        rw [hB] at hLenEq hNEq
        simp only at hLenEq hNEq
        subst hLenEq; subst hNEq; rfl
  let nPi := (sbRdU32 subSb 8).toNat
  let nGates := (sbRdU32 subSb 12).toNat
  let nOut := (sbRdU32 subSb 16).toNat
  let baseVar := nPi + 1 + nGates
  let cls := (miterAllClausesRaw subSb marksMask).map CNF.Clause.ofLiterals
  have hNPi' : nPi = p.orig.A := hNPi
  have hNGates' : nGates = p.orig.nodes.size := hNGates
  have hNOut' : nOut = p.outs.length := hNOut
  have hBaseEq : baseVar = p.orig.A + 1 + p.orig.nodes.size := by
    change nPi + 1 + nGates = _; omega
  have hOutCap' : nOut ≤ 262144 := hOutCap
  have hNvBd' : baseVar + nOut < dimacsBound := hNvBd
  have hNcBd' : 1 + 3 * nGates + 2 * nOut + 1 < dimacsBound := hNcBd
  have hG := gateRangeSb_spec subSb nPi marksMask 18 0 nGates
  have hO := outRangeSb_spec subSb nGates baseVar 18 0 nOut
  dsimp only at hG hO
  have hClsLen : cls.length < dimacsBound := by
    simp only [cls, miterAllClausesRaw, List.length_map, List.length_cons, List.length_append,
      List.length_nil]
    have h1 := hG.2.2.2.1
    have h2 := hO.2.2.2.2.2.1
    dsimp only [nPi, nGates, nOut, baseVar] at h1 h2
    omega
  have hClsBd : ∀ cl ∈ cls, ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ baseVar + nOut := by
    intro cl hcl l hl
    rcases List.mem_map.mp hcl with ⟨raw, hRaw, rfl⟩
    rw [CNF.Clause.literals_ofLiterals] at hl
    unfold miterAllClausesRaw at hRaw
    rcases List.mem_cons.mp hRaw with rfl | hRaw
    · simp only [List.mem_singleton] at hl; subst hl; omega
    · rcases List.mem_append.mp hRaw with hRaw | hRaw
      · rcases List.mem_append.mp hRaw with hRaw | hRaw
        · obtain ⟨i, _, hi, hIn⟩ := hG.2.2.2.2 raw hRaw
          have hi' : i < p.orig.nodes.size := by omega
          have hGate := hLay.gates_eq i hi'
          rw [rdU32At_sb_toList, rdU32At_sb_toList] at hGate
          have hWfI := hLay.orig_wf i hi'
          have hG1 : p.orig.nodes[i].1 = sbRdU32 subSb (20 + 8 * i) := congrArg Prod.fst hGate
          have hG2 : p.orig.nodes[i].2 = sbRdU32 subSb (20 + 8 * i + 4) := congrArg Prod.snd hGate
          have hL1 : ((sbRdU32 subSb (20 + 8 * i)) >>> 1).toNat < p.orig.A + 1 + i := by
            rw [← hG1]; exact hWfI.1
          have hL2 : ((sbRdU32 subSb (20 + 8 * i + 4)) >>> 1).toNat < p.orig.A + 1 + i := by
            rw [← hG2]; exact hWfI.2
          have hb1 := litToDimacs_bd (N := baseVar)
            (by omega : ((sbRdU32 subSb (20 + 8 * i)) >>> 1).toNat < _)
          have hb2 := litToDimacs_bd (N := baseVar)
            (by omega : ((sbRdU32 subSb (20 + 8 * i + 4)) >>> 1).toNat < _)
          unfold andClausesRaw at hIn
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
          rcases hIn with rfl | rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl | rfl <;> omega
        · obtain ⟨k, _, hk, hIn⟩ := hO.2.2.2.2.2.2.1 raw hRaw
          have hk' : k < p.outs.length := by omega
          have hOutK := hLay.outs_eq k hk'
          rw [rdU32At_sb_toList, rdU32At_sb_toList, ← hNGates'] at hOutK
          have hMemK : p.outs[k]'hk' ∈ p.outs := List.getElem_mem hk'
          have hBdK := hpWf.outs_bd _ hMemK
          rw [hOutK] at hBdK
          dsimp only at hBdK
          have hb1 := litToDimacs_bd (N := baseVar)
            (by omega : ((sbRdU32 subSb (20 + 8 * nGates + 8 * k)) >>> 1).toNat < _)
          have hb2 := litToDimacs_bd (N := baseVar)
            (by omega : ((sbRdU32 subSb (20 + 8 * nGates + 8 * k + 4)) >>> 1).toNat < _)
          unfold outXorClausesRaw at hIn
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
          rcases hIn with rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl | rfl <;> omega
      · rw [List.mem_singleton] at hRaw
        subst hRaw
        obtain ⟨k, _, hk, rfl⟩ := hO.2.2.2.2.2.2.2.1 l hl
        omega
  have hCnfBytes :
      cnfSb.toList = LeanQbe.T.Examples.Dimacs.encodeDimacsWithMv (baseVar + nOut) cls := by
    have hLenEqSb : subSb.toList.length = subSb.len := SizedBytes.toList_length subSb
    have hLenBnd :
        20 + 8 * (sbRdU32 subSb 12).toNat + 8 * (sbRdU32 subSb 16).toNat ≤ subSb.len := by
      have := hLay.len_eq; omega
    rw [← hSbEq, encodeMiterDimacsSb_toList subSb marksMask hLenBnd]
  have hLratRaw : lratPost #[cnfSb.toList, prfSb.toList] (NativeObs.mk 1#64 outs) := by
    simpa [lratProc, sizedInputs] using hLrat
  obtain ⟨cnf', hParseCnf, hUnsat'⟩ := hLratRaw.2 rfl (by simp)
  have h0 : (#[cnfSb.toList, prfSb.toList] : NativeInputs)[0] = cnfSb.toList := rfl
  rw [h0, hCnfBytes] at hParseCnf
  have hRt : LeanQbe.T.Examples.LratBytes.parseDimacs
      (LeanQbe.T.Examples.Dimacs.encodeDimacsWithMv (baseVar + nOut) cls) =
      some (cls.foldl CNF.add CNF.empty) :=
    LeanQbe.T.Examples.Dimacs.parseDimacs_encodeDimacsWithMv (baseVar + nOut) cls hNvBd' hClsLen
      hClsBd
  rw [hRt] at hParseCnf
  cases Option.some.inj hParseCnf
  -- Prove `MiterEquiv p.toMiter` by contradiction against `(cls.foldl CNF.add CNF.empty).Unsat`
  dsimp only [MiterEquiv, CecProb.toMiter]
  intro ρ q hq
  by_cases hNeq : p.orig.evalLit ρ q.1 = p.orig.evalLit ρ q.2
  · exact hNeq
  · exfalso
    obtain ⟨kStar, hkStar, hqEq⟩ := List.mem_iff_getElem.mp hq
    let α : Nat → Bool := fun v =>
      if v ≤ baseVar then p.orig.evalNode ρ (v - 1)
      else
        let k := v - (baseVar + 1)
        if hk : k < p.outs.length then
          p.orig.evalLit ρ (p.outs[k]'hk).1 != p.orig.evalLit ρ (p.outs[k]'hk).2
        else false
    have hAlphaNode : ∀ l : UInt32, (l >>> 1).toNat < baseVar →
        (α (Tseitin.litToDimacs l).1 == (Tseitin.litToDimacs l).2) = p.orig.evalLit ρ l := by
      intro l hl
      have hLe : (Tseitin.litToDimacs l).1 ≤ baseVar := (litToDimacs_bd hl).2
      simp only [α, hLe, ↓reduceIte]
      exact litToDimacs_eval_eq p.orig ρ l
    have hSatAll : ∀ cl ∈ cls, CNF.Clause.Sat α cl := by
      intro cl hcl
      rcases List.mem_map.mp hcl with ⟨raw, hRaw, rfl⟩
      unfold miterAllClausesRaw at hRaw
      rcases List.mem_cons.mp hRaw with rfl | hRaw
      · exact clause_sat_of_mem_lit List.mem_cons_self
          (by simp [α, show 1 ≤ baseVar by omega, Aig.evalNode_zero])
      · rcases List.mem_append.mp hRaw with hRaw | hRaw
        · rcases List.mem_append.mp hRaw with hRaw | hRaw
          · obtain ⟨i, _, hi, hIn⟩ := hG.2.2.2.2 raw hRaw
            have hi' : i < p.orig.nodes.size := by omega
            have hGate := hLay.gates_eq i hi'
            rw [rdU32At_sb_toList, rdU32At_sb_toList] at hGate
            have hWfI := hLay.orig_wf i hi'
            have hEvGate := Aig.evalNode_gate hLay.orig_wf ρ hi'
            have hG1 : p.orig.nodes[i].1 = sbRdU32 subSb (20 + 8 * i) := congrArg Prod.fst hGate
            have hG2 : p.orig.nodes[i].2 = sbRdU32 subSb (20 + 8 * i + 4) := congrArg Prod.snd hGate
            have hLeI : nPi + 1 + i + 1 ≤ baseVar := by omega
            have ho : α (nPi + 1 + i + 1) =
                (p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * i)) &&
                 p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * i + 4))) := by
              simp only [α, hLeI, ↓reduceIte, Nat.add_sub_cancel]
              rw [hNPi', hEvGate, hG1, hG2]
            have hL1 : ((sbRdU32 subSb (20 + 8 * i)) >>> 1).toNat < baseVar := by
              rw [← hG1]; have := hWfI.1; omega
            have hL2 : ((sbRdU32 subSb (20 + 8 * i + 4)) >>> 1).toNat < baseVar := by
              rw [← hG2]; have := hWfI.2; omega
            have hl1 := hAlphaNode _ hL1
            have hl2 := hAlphaNode _ hL2
            unfold andClausesRaw at hIn
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
            rcases hIn with rfl | rfl | rfl
            · cases hv1 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * i)) <;>
              cases hv2 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * i + 4))
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [ho, hv1, hv2])
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [ho, hv1, hv2])
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [ho, hv1, hv2])
              · exact clause_sat_of_mem_lit (List.mem_cons_of_mem _ List.mem_cons_self)
                  (beq_iff_eq.mp (by rw [hl1, hv1]))
            · cases hv1 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * i)) <;>
              cases hv2 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * i + 4))
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [ho, hv1, hv2])
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [ho, hv1, hv2])
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [ho, hv1, hv2])
              · exact clause_sat_of_mem_lit (List.mem_cons_of_mem _ List.mem_cons_self)
                  (beq_iff_eq.mp (by rw [hl2, hv2]))
            · cases hv1 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * i)) <;>
              cases hv2 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * i + 4))
              · exact clause_sat_of_mem_lit (List.mem_cons_of_mem _ List.mem_cons_self)
                  (eq_not_of_beq_false (by rw [hl1, hv1]))
              · exact clause_sat_of_mem_lit (List.mem_cons_of_mem _ List.mem_cons_self)
                  (eq_not_of_beq_false (by rw [hl1, hv1]))
              · exact clause_sat_of_mem_lit
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  (eq_not_of_beq_false (by rw [hl2, hv2]))
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [ho, hv1, hv2])
          · obtain ⟨k, _, hk, hIn⟩ := hO.2.2.2.2.2.2.1 raw hRaw
            have hk' : k < p.outs.length := by omega
            have hOutK := hLay.outs_eq k hk'
            rw [rdU32At_sb_toList, rdU32At_sb_toList, ← hNGates'] at hOutK
            have hBdK := hpWf.outs_bd _ (List.getElem_mem hk')
            rw [hOutK] at hBdK
            dsimp only at hBdK
            have hL1 : ((sbRdU32 subSb (20 + 8 * nGates + 8 * k)) >>> 1).toNat < baseVar := by
              omega
            have hL2 : ((sbRdU32 subSb (20 + 8 * nGates + 8 * k + 4)) >>> 1).toNat < baseVar := by
              omega
            have hl1 := hAlphaNode _ hL1
            have hl2 := hAlphaNode _ hL2
            have hd : α (baseVar + 1 + k) =
                (p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * nGates + 8 * k)) !=
                 p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * nGates + 8 * k + 4))) := by
              simp only [α, show ¬(baseVar + 1 + k ≤ baseVar) by omega, ↓reduceIte,
                show baseVar + 1 + k - (baseVar + 1) = k by omega, hk', ↓reduceDIte, hOutK]
            unfold outXorClausesRaw at hIn
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
            rcases hIn with rfl | rfl
            · cases hv1 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * nGates + 8 * k)) <;>
              cases hv2 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * nGates + 8 * k + 4))
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [hd, hv1, hv2])
              · exact clause_sat_of_mem_lit
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  (beq_iff_eq.mp (by rw [hl2, hv2]))
              · exact clause_sat_of_mem_lit (List.mem_cons_of_mem _ List.mem_cons_self)
                  (beq_iff_eq.mp (by rw [hl1, hv1]))
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [hd, hv1, hv2])
            · cases hv1 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * nGates + 8 * k)) <;>
              cases hv2 : p.orig.evalLit ρ (sbRdU32 subSb (20 + 8 * nGates + 8 * k + 4))
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [hd, hv1, hv2])
              · exact clause_sat_of_mem_lit (List.mem_cons_of_mem _ List.mem_cons_self)
                  (eq_not_of_beq_false (by rw [hl1, hv1]))
              · exact clause_sat_of_mem_lit
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  (eq_not_of_beq_false (by rw [hl2, hv2]))
              · exact clause_sat_of_mem_lit List.mem_cons_self (by simp [hd, hv1, hv2])
        · rw [List.mem_singleton] at hRaw
          subst hRaw
          have hOutS := hLay.outs_eq kStar hkStar
          rw [rdU32At_sb_toList, rdU32At_sb_toList, ← hNGates'] at hOutS
          have hLitNe : sbRdU32 subSb (20 + 8 * nGates + 8 * kStar) ≠
              sbRdU32 subSb (20 + 8 * nGates + 8 * kStar + 4) := by
            intro hEq
            apply hNeq
            rw [← hqEq, hOutS, hEq]
          have hMemOr : (baseVar + 1 + kStar, true) ∈
              outRangeOrLits subSb nGates baseVar 18 0 nOut :=
            hO.2.2.2.2.2.2.2.2 (by omega) kStar (Nat.zero_le _) (by omega) hLitNe
          refine clause_sat_of_mem_lit hMemOr ?_
          simp only [α, show ¬(baseVar + 1 + kStar ≤ baseVar) by omega, ↓reduceIte,
            show baseVar + 1 + kStar - (baseVar + 1) = kStar by omega, hkStar, ↓reduceDIte]
          rw [hqEq]
          exact bne_iff_ne.mpr hNeq
    exact (CNF.unsat_iff_not_sat.mp hUnsat' α) (foldl_cnf_sat_raw CNF.sat_empty hSatAll)

/-- Combine two already-checked half-ranges of `gateSliceSb` with concrete GMP literals
(enables chunked `≤ 512`-gate `addDecl` kernel proofs with bounded `whnf` cache RAM). -/
theorem gateSliceSb_combine {nPi fuel lo len gateBits marksBits lowG lowM hiG hiM c1 c2 cTot : Nat}
    {s1 s2 sTot : SizedBytes} (hLen : 2 ≤ len)
    (hLoG : natLowBits gateBits (64 * (len / 2)) = lowG)
    (hLoM : natLowBits marksBits (len / 2) = lowM)
    (hHiG : Nat.shiftRight gateBits (64 * (len / 2)) = hiG)
    (hHiM : Nat.shiftRight marksBits (len / 2) = hiM)
    (h1 : gateSliceSb nPi fuel lo (len / 2) lowG lowM = (c1, s1))
    (h2 : gateSliceSb nPi fuel (lo + len / 2) (len - len / 2) hiG hiM = (c2, s2))
    (hC : c1 + c2 = cTot) (hS : sbConcat s1 s2 = sTot) :
    gateSliceSb nPi (fuel + 1) lo len gateBits marksBits = (cTot, sTot) := by
  rcases len with _ | _ | k
  · omega
  · omega
  · have hDef : gateSliceSb nPi (fuel + 1) lo (k + 2) gateBits marksBits =
        let half := (k + 2) / 2
        let (a, b) := gateSliceSb nPi fuel lo half
          (natLowBits gateBits (64 * half)) (natLowBits marksBits half)
        let (c, d) := gateSliceSb nPi fuel (lo + half) (k + 2 - half)
          (Nat.shiftRight gateBits (64 * half)) (Nat.shiftRight marksBits half)
        (a + c, sbConcat b d) := rfl
    rw [hDef]; dsimp only
    rw [hLoG, hLoM, hHiG, hHiM, h1, h2]
    dsimp only; rw [hC, hS]

/-- Assemble `encodeMiterDimacsSb subSb marksMask = cnfSb` from chunked `gateSliceSb` and
`outSliceSb` proofs + O(1) GMP header/concat equalities (`<= std3`). -/
theorem encodeMiterDimacsSb_eq_of_parts
    {subSb cnfSb gSb xSb orSb : SizedBytes}
    {marksMask nPi nGates nOut gateBits0 marksBits0 outBits0 gCnt xCnt : Nat}
    (hPi : (sbRdU32 subSb 8).toNat = nPi)
    (hG : (sbRdU32 subSb 12).toNat = nGates)
    (hO : (sbRdU32 subSb 16).toNat = nOut)
    (hG0 : natLowBits (Nat.shiftRight subSb.n 160) (64 * nGates) = gateBits0)
    (hM0 : natLowBits (Nat.shiftRight marksMask (nPi + 1)) nGates = marksBits0)
    (hO0 : natLowBits (Nat.shiftRight subSb.n (8 * (20 + 8 * nGates))) (64 * nOut) = outBits0)
    (hGate : gateSliceSb nPi 18 0 nGates gateBits0 marksBits0 = (gCnt, gSb))
    (hOut : outSliceSb (nPi + 1 + nGates) 18 0 nOut outBits0 = (xCnt, xSb, orSb))
    (hAsm :
      let nv := nPi + 1 + nGates + nOut
      let nc := 1 + gCnt + xCnt + 1
      let hdrSb := SizedBytes.ofList (
        LeanQbe.T.Examples.LratBytes.dimacsHeaderPrefix ++
        LeanQbe.T.Examples.LratBytes.natToBytes nv ++
        [LeanQbe.T.Examples.LratBytes.asciiSpace] ++
        LeanQbe.T.Examples.LratBytes.natToBytes nc ++
        [LeanQbe.T.Examples.LratBytes.asciiNewline])
      let c0Sb := SizedBytes.ofList (encodeDimacsClauseRaw [(1, false)])
      let orEndSb := SizedBytes.ofList
        [LeanQbe.T.Examples.LratBytes.asciiZero, LeanQbe.T.Examples.LratBytes.asciiNewline]
      sbConcat hdrSb (sbConcat c0Sb (sbConcat gSb (sbConcat xSb (sbConcat orSb orEndSb)))) =
        cnfSb) :
    encodeMiterDimacsSb subSb marksMask = cnfSb := by
  unfold encodeMiterDimacsSb
  dsimp only
  rw [hPi, hG, hO, hG0, hM0, hO0, hGate, hOut]
  exact hAsm

/-- Lift a passing `lratProc` (`rc = 1#64`) postcondition + direct `encodeMiterDimacsSb = cnfSb`
proof (constructed chunked in `O(N)` RAM) directly to `MiterEquiv` (`<= std3`). -/
theorem miterEquiv_of_lratRunExec_eq {workLen : Nat} {subSb cnfSb prfSb : SizedBytes}
    {outs : NativeOutputs} (marksMask : Nat)
    (hLrat : NativeProc.post (lratProc workLen) (sizedInputs #[cnfSb, prfSb])
      (NativeObs.mk 1#64 outs))
    (hBounds : checkMiterDimBounds subSb = true)
    (hSbEq : encodeMiterDimacsSb subSb marksMask = cnfSb) :
    ∀ p : CecProb, parseCecProb subSb.toList = some p → MiterEquiv p.toMiter := by
  refine miterEquiv_of_lratRunExec marksMask hLrat ?_
  unfold checkSubSbMatchesCnfSb
  rw [hBounds, hSbEq]
  simp

/-- Pure `<= std3` mutant non-equivalence proof from kernel-checked `checkMutantCex` (`0` obs). -/
theorem miterNonEquiv_of_checkMutantCex {mutSb : SizedBytes} {piMask : Nat}
    (hChk : checkMutantCex mutSb piMask = true) :
    ∃ p : CecProb, parseCecProb mutSb.toList = some p ∧ MiterNonEquiv p.toMiter := by
  unfold checkMutantCex at hChk
  cases hp : sbParseCecProb mutSb with
  | none => rw [hp] at hChk; simp at hChk
  | some p =>
    rw [hp] at hChk
    dsimp only at hChk
    refine ⟨p, (parseCecProb_sb_eq mutSb).trans hp, fun k => piMask.testBit k, ?_⟩
    obtain ⟨q, hqMem, hNe⟩ := List.any_eq_true.mp hChk
    exact ⟨q, hqMem, bne_iff_ne.mp hNe⟩

/-- Canonical mutant `CecProb` extracted from a kernel-checked `checkMutantCex` (`<= std3`). -/
@[expose] noncomputable def mutantProbOfCex {mutSb : SizedBytes} {piMask : Nat}
    (hChk : checkMutantCex mutSb piMask = true) : CecProb :=
  Classical.choose (miterNonEquiv_of_checkMutantCex hChk)

theorem mutantProbOfCex_parse {mutSb : SizedBytes} {piMask : Nat}
    (hChk : checkMutantCex mutSb piMask = true) :
    parseCecProb mutSb.toList = some (mutantProbOfCex hChk) :=
  (Classical.choose_spec (miterNonEquiv_of_checkMutantCex hChk)).1

theorem mutantProbOfCex_nonEquiv {mutSb : SizedBytes} {piMask : Nat}
    (hChk : checkMutantCex mutSb piMask = true) :
    MiterNonEquiv (mutantProbOfCex hChk).toMiter :=
  (Classical.choose_spec (miterNonEquiv_of_checkMutantCex hChk)).2

#assert_std3 rdU32At_sb_toList
#assert_std3 checkRange_sound
#assert_std3 rd32LE_sb_toList
#assert_std3 parseCecProb_sb_eq
#assert_std3 encodeMiterDimacsSb_toList
#assert_std3 gateSliceSb_combine
#assert_std3 encodeMiterDimacsSb_eq_of_parts
#assert_std3 miterEquiv_of_subSbTrivial
#assert_std3 miterEquiv_of_lratRunExec
#assert_std3 miterEquiv_of_lratRunExec_eq
#assert_std3 miterNonEquiv_of_checkMutantCex
#assert_std3 mutantProbOfCex_parse
#assert_std3 mutantProbOfCex_nonEquiv

end

/-! ## 3. Chunked `O(N)`-RAM `MetaM` DIMACS Prover & Mutant CEX Helpers -/

public meta section

open Lean Meta

/-- Fast 64-way bit-parallel simulator finding a `piMask : Nat` (`ρ k := piMask.testBit k`)
distinguishing a non-equivalent mutant `CecProb` (tries `0` first). -/
public def findMutantCexMask (p : CecProb) : Option Nat := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let total := nPi + 1 + nG
  let mut vals : Array UInt64 := Array.replicate total 0
  let mut rng : UInt64 := 0x9E3779B97F4A7C15
  let nextRand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
  for round in [0:16] do
    vals := vals.set! 0 0
    for k in [0:nPi] do
      rng := nextRand rng
      let w : UInt64 := if round == 0 then 0 else rng
      vals := vals.set! (k + 1) w
    for i in [0:nG] do
      let (la, lb) := p.orig.nodes[i]!
      let va := vals[(la >>> 1).toNat]!
      let vb := vals[(lb >>> 1).toNat]!
      let ea := if (la &&& 1) == 1 then ~~~va else va
      let eb := if (lb &&& 1) == 1 then ~~~vb else vb
      vals := vals.set! (nPi + 1 + i) (ea &&& eb)
    let mut diff : UInt64 := 0
    for (l1, l2) in p.outs do
      let v1 := vals[(l1 >>> 1).toNat]!
      let v2 := vals[(l2 >>> 1).toNat]!
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      let e2 := if (l2 &&& 1) == 1 then ~~~v2 else v2
      diff := diff ||| (e1 ^^^ e2)
    if diff != 0 then
      if round == 0 then return some 0
      let mut lane : Nat := 0
      for b in [0:64] do
        if ((diff >>> b.toUInt64) &&& 1) == 1 then
          lane := b; break
      let mut mask : Nat := 0
      for k in [0:nPi] do
        let w := vals[k + 1]!
        if ((w >>> lane.toUInt64) &&& 1) == 1 then
          mask := mask ||| (1 <<< (k + 1))
      return some mask
  return none

/-- Balanced binary packing of 64-bit mask words into a single `Nat`. -/
private def packMaskWords (words : Array UInt64) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0
  else if hi - lo ≤ 1 then words[lo]!.toNat
  else
    let mid := (lo + hi) / 2
    let left := packMaskWords words lo mid
    let right := packMaskWords words mid hi
    left + (right <<< (64 * (mid - lo)))
termination_by hi - lo

/-- Plain backward-sweep COI marking for pure 3-clause AND Tseitin over all non-identical
output pairs of `p : CecProb`, packed into a GMP `Nat` bitmask (`O(1)` `Nat.testBit` in kernel). -/
public def packMiterCoiMarksMask (p : CecProb) : Nat := Id.run do
  let g := p.orig
  let sz := g.A + 1 + g.nodes.size
  let mut marks : Array Bool := Array.replicate sz false
  for (l1, l2) in p.outs do
    if l1 != l2 then
      marks := marks.setIfInBounds (l1 >>> 1).toNat true
      marks := marks.setIfInBounds (l2 >>> 1).toNat true
  let mut idx := g.nodes.size
  while idx > 0 do
    idx := idx - 1
    if marks.getD (g.A + 1 + idx) false then
      let gate := g.nodes[idx]!
      marks := marks.setIfInBounds (gate.1 >>> 1).toNat true
      marks := marks.setIfInBounds (gate.2 >>> 1).toNat true
  let nWords := (sz + 63) / 64
  let mut words : Array UInt64 := Array.replicate nWords 0
  for i in [0:g.nodes.size] do
    let nd := g.A + 1 + i
    if marks.getD nd false then
      let wi := nd / 64
      let bi := (nd % 64).toUInt64
      words := words.set! wi (words[wi]! ||| ((1 : UInt64) <<< bi))
  return packMaskWords words 0 nWords

/-- Fast native `MetaM` emitter producing the EXACT byte-for-byte DIMACS buffer matching
`encodeMiterDimacsSb`. -/
public def encodeMiterDimacsMeta (p : CecProb) (marksMask : Nat) : ByteArray := Id.run do
  let g := p.orig
  let nPi := g.A
  let nGates := g.nodes.size
  let nOut := p.outs.length
  let baseVar := nPi + 1 + nGates
  let nv := baseVar + nOut
  let pushBytes (ba : ByteArray) (bs : List UInt8) : ByteArray :=
    bs.foldl (fun a b => a.push b) ba
  let pushLit (ba : ByteArray) (l : Literal Nat) : ByteArray :=
    pushBytes ba (LeanQbe.T.Examples.LratBytes.encodeDimacsLit l)
  let pushClause (ba : ByteArray) (cl : List (Literal Nat)) : ByteArray :=
    let ba1 := cl.foldl pushLit ba
    (ba1.push LeanQbe.T.Examples.LratBytes.asciiZero).push
      LeanQbe.T.Examples.LratBytes.asciiNewline
  let mut body := ByteArray.emptyWithCapacity (48 * nGates + 32 * nOut + 64)
  body := pushClause body [(1, false)]
  let mut gCnt : Nat := 0
  for i in [0:nGates] do
    let nd := nPi + 1 + i
    if marksMask.testBit nd then
      let (lhs, rhs) := g.nodes[i]!
      let o := nd + 1
      let l := Tseitin.litToDimacs lhs
      let r := Tseitin.litToDimacs rhs
      body := pushClause body [(o, false), (l.1, l.2)]
      body := pushClause body [(o, false), (r.1, r.2)]
      body := pushClause body [(o, true), (l.1, !l.2), (r.1, !r.2)]
      gCnt := gCnt + 3
  let mut xCnt : Nat := 0
  let mut orLits := ByteArray.emptyWithCapacity (12 * nOut + 16)
  let outsArr := p.outs.toArray
  for k in [0:nOut] do
    let (l1, l2) := outsArr[k]!
    if l1 != l2 then
      let d := baseVar + 1 + k
      let a := Tseitin.litToDimacs l1
      let b := Tseitin.litToDimacs l2
      body := pushClause body [(d, false), a, b]
      body := pushClause body [(d, false), (a.1, !a.2), (b.1, !b.2)]
      orLits := pushLit orLits (d, true)
      xCnt := xCnt + 2
  orLits := (orLits.push LeanQbe.T.Examples.LratBytes.asciiZero).push
    LeanQbe.T.Examples.LratBytes.asciiNewline
  let nc := 1 + gCnt + xCnt + 1
  let hdr :=
    LeanQbe.T.Examples.LratBytes.dimacsHeaderPrefix ++
    LeanQbe.T.Examples.LratBytes.natToBytes nv ++
    [LeanQbe.T.Examples.LratBytes.asciiSpace] ++
    LeanQbe.T.Examples.LratBytes.natToBytes nc ++
    [LeanQbe.T.Examples.LratBytes.asciiNewline]
  let mut out := ByteArray.emptyWithCapacity (hdr.length + body.size + orLits.size)
  out := pushBytes out hdr
  out := out.append body
  out := out.append orLits
  return out

public def isTrivialMiterMeta (p : CecProb) : Bool :=
  p.outs.all fun (l1, l2) => l1 == l2

public def lratWorkLenFor (cnfSz prfSz : Nat) : Nat :=
  max 4194304 (24 * (cnfSz + prfSz) + 65536)

/-- Compute the exact `(clauseCount, rawBytes)` produced by `gateSliceSb` over `[lo, lo + len)`
in compiled native `MetaM`. -/
private def evalGateRangeMeta (g : Aig) (marksMask lo len : Nat) : Nat × ByteArray := Id.run do
  let nPi := g.A
  let pushBytes (ba : ByteArray) (bs : List UInt8) : ByteArray := bs.foldl (·.push ·) ba
  let pushLit (ba : ByteArray) (l : Literal Nat) : ByteArray :=
    pushBytes ba (LeanQbe.T.Examples.LratBytes.encodeDimacsLit l)
  let pushClause (ba : ByteArray) (cl : List (Literal Nat)) : ByteArray :=
    (cl.foldl pushLit ba |>.push LeanQbe.T.Examples.LratBytes.asciiZero).push
      LeanQbe.T.Examples.LratBytes.asciiNewline
  let mut ba := ByteArray.emptyWithCapacity (48 * len)
  let mut cnt : Nat := 0
  for off in [0:len] do
    let i := lo + off
    let nd := nPi + 1 + i
    if marksMask.testBit nd then
      let (lhs, rhs) := g.nodes[i]!
      let o := nd + 1
      let l := Tseitin.litToDimacs lhs
      let r := Tseitin.litToDimacs rhs
      ba := pushClause ba [(o, false), (l.1, l.2)]
      ba := pushClause ba [(o, false), (r.1, r.2)]
      ba := pushClause ba [(o, true), (l.1, !l.2), (r.1, !r.2)]
      cnt := cnt + 3
  return (cnt, ba)

/-- Compute the exact `(xorCount, xorBytes, orLitsBytes)` produced by `outSliceSb` over `p.outs`
in compiled native `MetaM`. -/
private def evalOutRangeMeta (p : CecProb) : Nat × ByteArray × ByteArray := Id.run do
  let nPi := p.orig.A
  let nGates := p.orig.nodes.size
  let nOut := p.outs.length
  let baseVar := nPi + 1 + nGates
  let pushBytes (ba : ByteArray) (bs : List UInt8) : ByteArray := bs.foldl (·.push ·) ba
  let pushLit (ba : ByteArray) (l : Literal Nat) : ByteArray :=
    pushBytes ba (LeanQbe.T.Examples.LratBytes.encodeDimacsLit l)
  let pushClause (ba : ByteArray) (cl : List (Literal Nat)) : ByteArray :=
    (cl.foldl pushLit ba |>.push LeanQbe.T.Examples.LratBytes.asciiZero).push
      LeanQbe.T.Examples.LratBytes.asciiNewline
  let mut xBa := ByteArray.emptyWithCapacity (32 * nOut + 16)
  let mut oBa := ByteArray.emptyWithCapacity (12 * nOut + 16)
  let mut xCnt : Nat := 0
  let outsArr := p.outs.toArray
  for k in [0:nOut] do
    let (l1, l2) := outsArr[k]!
    if l1 != l2 then
      let d := baseVar + 1 + k
      let a := Tseitin.litToDimacs l1
      let b := Tseitin.litToDimacs l2
      xBa := pushClause xBa [(d, false), a, b]
      xBa := pushClause xBa [(d, false), (a.1, !a.2), (b.1, !b.2)]
      oBa := pushLit oBa (d, true)
      xCnt := xCnt + 2
  return (xCnt, xBa, oBa)

/-- Build a chunked `<= 512`-gate proof of `gateSliceSb nPi fuel lo len gateBits marksBits = (c, s)`
using separate `addDecl` leaf theorems so Lean frees each `type_checker` `whnf` cache immediately
(keeping peak RAM `< 1 GB` even on `100,000`-gate chips!). -/
private partial def proveGateSliceSb (ns : Name) (tag : String) (g : Aig) (marksMask : Nat)
    (fuel lo len gateBits marksBits : Nat) : MetaM (Nat × ByteArray × Lean.Expr) := do
  let natTy := mkConst ``Nat
  let sbTy := mkConst ``SizedBytes
  let nPiE := mkNatLit g.A
  let loE := mkNatLit lo
  let lenE := mkNatLit len
  let gBitsE := mkNatLit gateBits
  let mBitsE := mkNatLit marksBits
  if fuel == 0 || len ≤ 512 then
    let (cnt, ba) := evalGateRangeMeta g marksMask lo len
    let sbE := Tier1.PostKit.mkSbLit ba
    let lhsE := mkAppN (mkConst ``gateSliceSb) #[nPiE, mkNatLit fuel, loE, lenE, gBitsE, mBitsE]
    let rhsE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy sbTy (mkNatLit cnt) sbE
    let thmNm := ns ++ Name.mkSimple s!"_gslice_{tag}_{lo}_{len}"
    let ty ← mkEq lhsE rhsE
    addDecl <| .thmDecl { name := thmNm, levelParams := [], type := ty, value := ← mkEqRefl rhsE }
    return (cnt, ba, mkConst thmNm)
  else
    let fuel' := fuel - 1
    let half := len / 2
    let lowG := gateBits &&& ((1 <<< (64 * half)) - 1)
    let lowM := marksBits &&& ((1 <<< half) - 1)
    let hiG := gateBits >>> (64 * half)
    let hiM := marksBits >>> half
    let (c1, ba1, h1) ← proveGateSliceSb ns tag g marksMask fuel' lo half lowG lowM
    let (c2, ba2, h2) ←
      proveGateSliceSb ns tag g marksMask fuel' (lo + half) (len - half) hiG hiM
    let cTot := c1 + c2
    let baTot := ba1.append ba2
    let s1E := Tier1.PostKit.mkSbLit ba1
    let s2E := Tier1.PostKit.mkSbLit ba2
    let sTotE := Tier1.PostKit.mkSbLit baTot
    let divE ← mkAppM ``HDiv.hDiv #[lenE, mkNatLit 2]
    let mul64E ← mkMul (mkNatLit 64) divE
    let lowGE := mkNatLit lowG
    let lowME := mkNatLit lowM
    let hiGE := mkNatLit hiG
    let hiME := mkNatLit hiM
    let hLen ← mkDecideProof (← mkLe (mkNatLit 2) lenE)
    let hLoG := Tier1.PostKit.mkDefEqRefl natTy (mkApp2 (mkConst ``natLowBits) gBitsE mul64E) lowGE
    let hLoM := Tier1.PostKit.mkDefEqRefl natTy (mkApp2 (mkConst ``natLowBits) mBitsE divE) lowME
    let hHiG :=
      Tier1.PostKit.mkDefEqRefl natTy (mkApp2 (mkConst ``Nat.shiftRight) gBitsE mul64E) hiGE
    let hHiM :=
      Tier1.PostKit.mkDefEqRefl natTy (mkApp2 (mkConst ``Nat.shiftRight) mBitsE divE) hiME
    let hC := Tier1.PostKit.mkDefEqRefl natTy (← mkAdd (mkNatLit c1) (mkNatLit c2)) (mkNatLit cTot)
    let hS := Tier1.PostKit.mkDefEqRefl sbTy (mkApp2 (mkConst ``sbConcat) s1E s2E) sTotE
    let prf := mkAppN (mkConst ``gateSliceSb_combine)
      #[nPiE, mkNatLit fuel', loE, lenE, gBitsE, mBitsE, lowGE, lowME, hiGE, hiME,
        mkNatLit c1, mkNatLit c2, mkNatLit cTot, s1E, s2E, sTotE,
        hLen, hLoG, hLoM, hHiG, hHiM, h1, h2, hC, hS]
    let lhsE := mkAppN (mkConst ``gateSliceSb) #[nPiE, mkNatLit fuel, loE, lenE, gBitsE, mBitsE]
    let rhsE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy sbTy (mkNatLit cTot) sTotE
    let thmNm := ns ++ Name.mkSimple s!"_gcomb_{tag}_{lo}_{len}"
    let ty ← mkEq lhsE rhsE
    addDecl <| .thmDecl { name := thmNm, levelParams := [], type := ty, value := prf }
    return (cTot, baTot, mkConst thmNm)

/-- Construct a chunked `O(N)`-RAM proof of `encodeMiterDimacsSb subSb marksMask = cnfSb` +
scalar dimension bounds ready for `miterEquiv_of_lratRunExec_eq`. -/
public def proveMiterDimacsEq (ns : Name) (tag : String) (p : CecProb)
    (subBA : ByteArray) (subSb cnfSb : Lean.Expr) (marksMask : Nat) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let natTy := mkConst ``Nat
  let sbTy := mkConst ``SizedBytes
  let boolTy := mkConst ``Bool
  let nPi := p.orig.A
  let nGates := p.orig.nodes.size
  let nOut := p.outs.length
  let baseVar := nPi + 1 + nGates
  let subN := LeanQbe.T.Native.encodeByteArray subBA
  let gateBits0 := (subN >>> 160) &&& ((1 <<< (64 * nGates)) - 1)
  let marksBits0 := (marksMask >>> (nPi + 1)) &&& ((1 <<< nGates) - 1)
  let outBits0 := (subN >>> (8 * (20 + 8 * nGates))) &&& ((1 <<< (64 * nOut)) - 1)
  let (gCnt, gBa, hGate) ← proveGateSliceSb ns tag p.orig marksMask 18 0 nGates gateBits0 marksBits0
  let (xCnt, xBa, oBa) := evalOutRangeMeta p
  let gSbE := Tier1.PostKit.mkSbLit gBa
  let xSbE := Tier1.PostKit.mkSbLit xBa
  let oSbE := Tier1.PostKit.mkSbLit oBa
  let outLhsE := mkAppN (mkConst ``outSliceSb)
    #[mkNatLit baseVar, mkNatLit 18, mkNatLit 0, mkNatLit nOut, mkNatLit outBits0]
  let outInnerE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy sbTy xSbE oSbE
  let outRhsE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy
    (mkApp2 (mkConst ``Prod [.zero, .zero]) sbTy sbTy) (mkNatLit xCnt) outInnerE
  let outThmNm := ns ++ Name.mkSimple s!"_oslice_{tag}"
  addDecl <| .thmDecl
    { name := outThmNm, levelParams := [], type := ← mkEq outLhsE outRhsE
    , value := ← mkEqRefl outRhsE }
  let nPiE := mkNatLit nPi
  let nGatesE := mkNatLit nGates
  let nOutE := mkNatLit nOut
  let rd8 := mkApp (mkConst ``UInt32.toNat) (mkApp2 (mkConst ``sbRdU32) subSb (mkNatLit 8))
  let rd12 := mkApp (mkConst ``UInt32.toNat) (mkApp2 (mkConst ``sbRdU32) subSb (mkNatLit 12))
  let rd16 := mkApp (mkConst ``UInt32.toNat) (mkApp2 (mkConst ``sbRdU32) subSb (mkNatLit 16))
  let hPi := Tier1.PostKit.mkDefEqRefl natTy rd8 nPiE
  let hG := Tier1.PostKit.mkDefEqRefl natTy rd12 nGatesE
  let hO := Tier1.PostKit.mkDefEqRefl natTy rd16 nOutE
  let subNE := mkApp (mkConst ``SizedBytes.n) subSb
  let marksE := mkNatLit marksMask
  let g0Lhs := mkApp2 (mkConst ``natLowBits)
    (mkApp2 (mkConst ``Nat.shiftRight) subNE (mkNatLit 160)) (← mkMul (mkNatLit 64) nGatesE)
  let m0Lhs := mkApp2 (mkConst ``natLowBits)
    (mkApp2 (mkConst ``Nat.shiftRight) marksE (← mkAdd nPiE (mkNatLit 1))) nGatesE
  let o0Off ← mkMul (mkNatLit 8) (← mkAdd (mkNatLit 20) (← mkMul (mkNatLit 8) nGatesE))
  let o0Lhs := mkApp2 (mkConst ``natLowBits)
    (mkApp2 (mkConst ``Nat.shiftRight) subNE o0Off) (← mkMul (mkNatLit 64) nOutE)
  let hG0 := Tier1.PostKit.mkDefEqRefl natTy g0Lhs (mkNatLit gateBits0)
  let hM0 := Tier1.PostKit.mkDefEqRefl natTy m0Lhs (mkNatLit marksBits0)
  let hO0 := Tier1.PostKit.mkDefEqRefl natTy o0Lhs (mkNatLit outBits0)
  let asmTy ← do
    let nvE ← mkAdd (← mkAdd (← mkAdd nPiE (mkNatLit 1)) nGatesE) nOutE
    let ncE ← mkAdd (← mkAdd (← mkAdd (mkNatLit 1) (mkNatLit gCnt)) (mkNatLit xCnt)) (mkNatLit 1)
    let u8Ty := mkConst ``UInt8
    let nilU8 := mkApp (mkConst ``List.nil [.zero]) u8Ty
    let mkSingU8 (c : Name) := mkApp3 (mkConst ``List.cons [.zero]) u8Ty (mkConst c) nilU8
    let p1 ← mkAppM ``HAppend.hAppend
      #[mkConst ``LeanQbe.T.Examples.LratBytes.dimacsHeaderPrefix,
        mkApp (mkConst ``LeanQbe.T.Examples.LratBytes.natToBytes) nvE]
    let p2 ← mkAppM ``HAppend.hAppend #[p1, mkSingU8 ``LeanQbe.T.Examples.LratBytes.asciiSpace]
    let p3 ← mkAppM ``HAppend.hAppend
      #[p2, mkApp (mkConst ``LeanQbe.T.Examples.LratBytes.natToBytes) ncE]
    let hdrListE ← mkAppM ``HAppend.hAppend
      #[p3, mkSingU8 ``LeanQbe.T.Examples.LratBytes.asciiNewline]
    let hdrSbE := mkApp (mkConst ``SizedBytes.ofList) hdrListE
    let litTy := mkApp2 (mkConst ``Prod [.zero, .zero]) natTy boolTy
    let c0Lit := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy boolTy
      (mkNatLit 1) (mkConst ``Bool.false)
    let c0List := mkApp3 (mkConst ``List.cons [.zero]) litTy c0Lit
      (mkApp (mkConst ``List.nil [.zero]) litTy)
    let c0SbE :=
      mkApp (mkConst ``SizedBytes.ofList) (mkApp (mkConst ``encodeDimacsClauseRaw) c0List)
    let orEndList := mkApp3 (mkConst ``List.cons [.zero]) u8Ty
      (mkConst ``LeanQbe.T.Examples.LratBytes.asciiZero)
      (mkSingU8 ``LeanQbe.T.Examples.LratBytes.asciiNewline)
    let orEndSbE := mkApp (mkConst ``SizedBytes.ofList) orEndList
    let t1 := mkApp2 (mkConst ``sbConcat) oSbE orEndSbE
    let t2 := mkApp2 (mkConst ``sbConcat) xSbE t1
    let t3 := mkApp2 (mkConst ``sbConcat) gSbE t2
    let t4 := mkApp2 (mkConst ``sbConcat) c0SbE t3
    let t5 := mkApp2 (mkConst ``sbConcat) hdrSbE t4
    mkEq t5 cnfSb
  let hAsm := mkApp2 (mkConst ``id [.zero]) asmTy (← mkEqRefl cnfSb)
  let hSbEq := mkAppN (mkConst ``encodeMiterDimacsSb_eq_of_parts)
    #[subSb, cnfSb, gSbE, xSbE, oSbE, marksE, nPiE, nGatesE, nOutE,
      mkNatLit gateBits0, mkNatLit marksBits0, mkNatLit outBits0,
      mkNatLit gCnt, mkNatLit xCnt,
      hPi, hG, hO, hG0, hM0, hO0, hGate, mkConst outThmNm, hAsm]
  let hBounds := Tier1.PostKit.mkDefEqRefl boolTy
    (mkApp (mkConst ``checkMiterDimBounds) subSb) (mkConst ``Bool.true)
  return (hBounds, hSbEq)

end

end ZeroGapCert
