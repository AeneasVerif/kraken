/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Sweep

/-!
# Binary `CNF1` Clause-Buffer Format & Executable Encoders (`Vibesat.Xor.Cnf1`)

Shared 32-bit word binary CNF format (`CNF1`, magic `0x31464E43`) used by both `VSB1`
(`Vibesat.Sym`) and `VXG2` (`Vibesat.Xor`):
- Header words `[0 ..< 4)`: `[0x31464E43, n_vars, n_cls, total_words]`.
- Payload words `[4 ..< total_words)`: `n_cls` contiguous clause records
  `[len, lit_0, ..., lit_{len - 1}]` using Kissat 0-based literals `2 * v + sign`
  (`0` = positive `v`, `1` = negative `¬v`, `< 2 * n_vars`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref

@[expose] public section

/-- Little-endian `"CNF1"` magic word (`0x31464E43`). -/
def cnf1Magic : BitVec 32 := 0x31464E43#32

/-- Sub-slice of `len` 32-bit words starting at word index `off`. -/
def slice32 (xs : List (BitVec 32)) (off len : Nat) : List (BitVec 32) :=
  (xs.drop off).take len

/-- Evaluate a 0-based Kissat literal `l = 2 * v + sign` under valuation `α : Nat → Bool`. -/
def litEval (α : Nat → Bool) (l : Nat) : Bool :=
  if l % 2 == 0 then α (l / 2) else !(α (l / 2))

/-- Clause satisfaction over a list of 0-based Kissat literals. -/
def ClauseSat (α : Nat → Bool) (c : List Nat) : Prop :=
  ∃ l ∈ c, litEval α l = true

/-- Formula satisfaction over a list of clauses. -/
def ClausesSat (α : Nat → Bool) (cls : List (List Nat)) : Prop :=
  ∀ c ∈ cls, ClauseSat α c

/-- Satisfiability predicate over a clause list (`∃ α, ClausesSat α cls`). -/
def SatExists (cls : List (List Nat)) : Prop :=
  ∃ α : Nat → Bool, ClausesSat α cls

/-- Decode the literal list of the clause record starting at word offset `pos` in `ws`. -/
def decodeClauseAt (ws : List (BitVec 32)) (pos : Nat) : List Nat :=
  (slice32 ws (pos + 1) (ws.getD pos 0#32).toNat).map BitVec.toNat

/-- Relational specification of contiguous clause records in `ws[pos ..< posEnd)` with literals
strictly below `twoNv`, recording clause start offsets `offs` and decoded clauses `cls`. -/
inductive ScanClausesRel (ws : List (BitVec 32)) (twoNv : Nat) :
    Nat → Nat → List (BitVec 32) → List (List Nat) → Prop where
  | nil (pos : Nat) : ScanClausesRel ws twoNv pos pos [] []
  | cons {pos posEnd : Nat} {offs : List (BitVec 32)} {cls : List (List Nat)} :
      pos < ws.length →
      pos + 1 + (ws.getD pos 0#32).toNat ≤ ws.length →
      pos < 2 ^ 32 →
      (∀ l ∈ decodeClauseAt ws pos, l < twoNv) →
      ScanClausesRel ws twoNv (pos + 1 + (ws.getD pos 0#32).toNat) posEnd offs cls →
      ScanClausesRel ws twoNv pos posEnd
        (BitVec.ofNat 32 pos :: offs) (decodeClauseAt ws pos :: cls)

/-- Well-formed `CNF1` word buffer decoding to `(nv, cls)` within its declared `total_words`
prefix `ws.take totW`. -/
def Cnf1Decoded (ws : List (BitVec 32)) (nv : Nat) (cls : List (List Nat)) : Prop :=
  4 ≤ ws.length ∧
  ws.getD 0 0#32 = cnf1Magic ∧
  nv = (ws.getD 1 0#32).toNat ∧
  nv < 2 ^ 28 ∧
  let nCls := (ws.getD 2 0#32).toNat
  let totW := (ws.getD 3 0#32).toNat
  4 ≤ totW ∧ totW ≤ ws.length ∧
  ∃ offs : List (BitVec 32),
    offs.length = nCls ∧
    ScanClausesRel (ws.take totW) (2 * nv) 4 totW offs cls

/-- Encode `(nv, cls)` into a flat `CNF1` `u32` word list. -/
def encodeCnf1Words (nv : Nat) (cls : List (List Nat)) : List (BitVec 32) :=
  let body := cls.flatMap fun c =>
    BitVec.ofNat 32 c.length :: c.map (BitVec.ofNat 32)
  let totW := 4 + body.length
  [cnf1Magic, BitVec.ofNat 32 nv, BitVec.ofNat 32 cls.length, BitVec.ofNat 32 totW] ++ body

/-- Push one little-endian `u32` onto a `ByteArray`. -/
def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  let b0 := UInt8.ofNat (w.toNat % 256)
  let b1 := UInt8.ofNat ((w.toNat / 256) % 256)
  let b2 := UInt8.ofNat ((w.toNat / 65536) % 256)
  let b3 := UInt8.ofNat ((w.toNat / 16777216) % 256)
  (((ba.push b0).push b1).push b2).push b3

/-- Read one little-endian `u32` at byte offset `off` from `ba`. -/
def readU32LEBA (ba : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (ba[off]?.getD 0).toNat
  let b1 := (ba[off + 1]?.getD 0).toNat
  let b2 := (ba[off + 2]?.getD 0).toNat
  let b3 := (ba[off + 3]?.getD 0).toNat
  UInt32.ofNat (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)

/-- Serialize `(nv, cls)` into a little-endian `CNF1` `ByteArray`. -/
def encodeCnf1Bytes (nv : Nat) (cls : List (List Nat)) : ByteArray :=
  (encodeCnf1Words nv cls).foldl (fun acc w => pushU32LE acc (UInt32.ofNat w.toNat))
    ByteArray.empty

/-- Executable loop decoding `rem` clauses from a `ByteArray` at word cursor `wpos`. -/
def decodeCnf1ClausesBA (ba : ByteArray) (totW twoNv : Nat) :
    Nat → Nat → List (List Nat) → Option (List (List Nat))
  | 0, wpos, acc =>
    if wpos == totW then some acc.reverse else none
  | rem + 1, wpos, acc =>
    if wpos < totW then
      let len := (readU32LEBA ba (4 * wpos)).toNat
      if wpos + 1 + len ≤ totW then
        let lits := (List.range len).map fun j => (readU32LEBA ba (4 * (wpos + 1 + j))).toNat
        if lits.all (· < twoNv) then
          decodeCnf1ClausesBA ba totW twoNv rem (wpos + 1 + len) (lits :: acc)
        else none
      else none
    else none

/-- Decode the `CNF1` prefix stored at offset `0` of a `ByteArray` (ignoring trailing workspace
bytes beyond `4 * total_words`). -/
def decodeCnf1Bytes? (ba : ByteArray) : Option (Nat × List (List Nat)) :=
  if ba.size < 16 then none
  else
    let magic := readU32LEBA ba 0
    let nv := (readU32LEBA ba 4).toNat
    let nCls := (readU32LEBA ba 8).toNat
    let totW := (readU32LEBA ba 12).toNat
    if magic != 0x31464E43 || nv >= 2 ^ 28 || totW < 4 || 4 * totW > ba.size then none
    else
      match decodeCnf1ClausesBA ba totW (2 * nv) nCls 4 [] with
      | some cls => some (nv, cls)
      | none => none

/-- Render a 0-based `(nv, cls)` formula into standard 1-based ASCII DIMACS text. -/
def cnf1ToDimacsString (nv : Nat) (cls : List (List Nat)) : String :=
  let hdr := s!"p cnf {nv} {cls.length}\n"
  cls.foldl (init := hdr) fun acc c =>
    let line := c.foldl (init := "") fun s l =>
      let v1 := l / 2 + 1
      let tok := if l % 2 == 0 then s!"{v1} " else s!"-{v1} "
      s ++ tok
    acc ++ line ++ "0\n"

end

end LeanQbe.T.Examples.Vibesat.Xor
