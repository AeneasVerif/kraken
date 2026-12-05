/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Aiger19

/-!
# Trusted HWMCC Safety-Witness Specification (`Cec/Witness/Spec/Model.lean`)

Defines the trusted HWMCC safety-witness grammar (`parseWitness19`), grounding defaults
(`x -> reset` for init, `x -> false` for inputs; rejects `j<i>`, multi-property lines,
status `0`/`2`, and leading `c` comments), and witness hit semantics (`WitnessHits`).

Strictly pure (`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Witness.Spec

open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Trusted Witness Grammar (`parseWitness19`) -/

/-- Trusted. Parsed HWMCC single-property safety witness (`b<prop>`, init vector, input frames). -/
structure Witness19 where
  prop : Nat
  init : Array (Option Bool)
  frames : Array (Array (Option Bool))
  deriving DecidableEq, Repr

/-- Parse one witness bit character: `'0' ↦ some false`, `'1' ↦ some true`, `'x' ↦ none`. -/
def parseWitBit (b : UInt8) : Option (Option Bool) :=
  if b == 48 then some (some false)
  else if b == 49 then some (some true)
  else if b == 120 then some none
  else none

/-- Parse `rem` witness bit characters starting at `pos`, accumulating into `acc`. -/
def parseWitBitsAux (bs : List UInt8) :
    Nat → Nat → Array (Option Bool) → Option (Array (Option Bool) × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    if h : pos < bs.length then
      match parseWitBit bs[pos] with
      | none => none
      | some bit => parseWitBitsAux bs rem (pos + 1) (acc.push bit)
    else
      none

/-- Parse a `cnt`-bit line terminated by `'\n'`. -/
def parseWitBitsLine (bs : List UInt8) (cnt pos : Nat) :
    Option (Array (Option Bool) × Nat) := do
  let (bits, pos1) ← parseWitBitsAux bs cnt pos #[]
  let pos2 ← parseCh bs pos1 10
  some (bits, pos2)

/-- Parse one or more input frames (`bit^I "\n"`) terminated by `'.'` (ignoring trailing bytes). -/
def parseWitnessFramesAux (bs : List UInt8) (I pos : Nat)
    (acc : Array (Array (Option Bool))) : Option (Array (Array (Option Bool))) :=
  if h : pos < bs.length then
    if bs[pos] == 46 then
      if acc.size == 0 then none else some acc
    else
      match parseWitBitsLine bs I pos with
      | none => none
      | some (bits, pos1) =>
        if hgt : pos < pos1 then
          parseWitnessFramesAux bs I pos1 (acc.push bits)
        else
          none
  else
    none
termination_by bs.length - pos

/-- Trusted. HWMCC safety-witness parser:
`"1\n" "b" dec "\n" bit^L "\n" (bit^I "\n")+ "." ("\n")? <ignored-tail>`.
Rejects status `0`/`2`, `j<i>`, multi-property lines, leading `c`, and empty frame lists. -/
def parseWitness19 (bs : List UInt8) (I L : Nat) : Option Witness19 := do
  let p1 ← parseCh bs 0 49
  let p2 ← parseCh bs p1 10
  let p3 ← parseCh bs p2 98
  let (prop32, p4) ← parseDec bs p3
  let p5 ← parseCh bs p4 10
  let (init, p6) ← parseWitBitsLine bs L p5
  let frames ← parseWitnessFramesAux bs I p6 #[]
  some { prop := prop32.toNat, init := init, frames := frames }

/-! ## 2. Grounding Semantics & `WitnessHits` -/

/-- Compatibility of `w.init` with `g`'s latch resets: explicit `'0'`/`'1'` bits must match
constant `.zero`/`.one` resets, while `'x'` (`none`) grounds to the latch reset (or `false`). -/
def Witness19.initCompat (g : Aiger19) (w : Witness19) : Prop :=
  w.init.size = g.base.L ∧
  ∀ j : Fin g.base.L,
    match g.base.latchReset.getD j.val .undef, w.init.getD j.val none with
    | .zero, some true => False
    | .one, some false => False
    | _, _ => True

/-- Grounded initial latch state for witness `w` on model `g`. -/
def Witness19.groundInit (g : Aiger19) (w : Witness19) : Bits g.base.L :=
  fun j =>
    match w.init.getD j.val none with
    | some b => b
    | none =>
      match g.base.latchReset.getD j.val .undef with
      | .one => true
      | _ => false

/-- Grounded primary-input trace for witness `w` on model `g` (`'x'` maps to `false`). -/
def Witness19.groundTrace (g : Aiger19) (w : Witness19) : Nat → Bits g.base.I :=
  fun t i =>
    match (w.frames.getD t #[]).getD i.val none with
    | some b => b
    | none => false

/-- Trusted. Grounded `(initial state, input trace)` induced by witness `w` on model `g`. -/
def Witness19.trace (g : Aiger19) (w : Witness19) :
    Bits g.base.L × (Nat → Bits g.base.I) :=
  (w.groundInit g, w.groundTrace g)

/-- Trusted. Witness `w` reaches bad property `w.prop` on model `g` at frame `t`,
with reset-compatible initial state and all constraints holding across cycles `0 .. t`. -/
def WitnessHits (g : Aiger19) (w : Witness19) (t : Nat) : Prop :=
  ∃ hProp : w.prop < g.badLits.size,
    t < w.frames.size ∧
    w.initCompat g ∧
    let (s0, tr) := w.trace g
    (∀ u ≤ t, ∀ c ∈ g.cons.toList,
      g.base.evalLit (tr u) (stateAt g.base.toSeqCircuit s0 tr u) c = true) ∧
    g.base.evalLit (tr t) (stateAt g.base.toSeqCircuit s0 tr t) g.badLits[w.prop] = true

/-! ## 3. Pure Byte-Level Encoding Helpers for C0 Memory Representation -/

/-- Encode a `Bool` as a `0`/`1` byte. -/
def wcBoolByte (b : Bool) : UInt8 :=
  if b then 1 else 0

/-- Encode a `LatchReset` as a C0 byte class (`0` = `.zero`, `1` = `.one`, `2` = `.undef`). -/
def wcRstByte : LatchReset → UInt8
  | .zero => 0
  | .one => 1
  | .undef => 2

/-- Grounded byte representation of an input-bit line (`some true ↦ 1`, else `0`). -/
def wcBitsToBytes (bits : Array (Option Bool)) : List UInt8 :=
  bits.toList.map fun ob => match ob with | some true => 1 | _ => 0

/-- Grounded `Bits n` vector encoded as `n` `0`/`1` bytes. -/
def wcBitsVecBytes {n : Nat} (v : Bits n) : List UInt8 :=
  List.ofFn fun i : Fin n => wcBoolByte (v i)

/-- Convert an `Array UInt32` to a `List (BitVec 32)`. -/
def wcU32List (a : Array UInt32) : List (BitVec 32) :=
  a.toList.map UInt32.toBitVec

/-- Flatten `ands : Array (UInt32 × UInt32)` into `[r1_0, r0_0, r1_1, r0_1, ...]`. -/
def wcAndsFlat (ands : Array (UInt32 × UInt32)) : List (BitVec 32) :=
  ands.toList.flatMap fun (r1, r0) => [r1.toBitVec, r0.toBitVec]

/-- Encode `Array LatchReset` as a list of `0/1/2` bytes. -/
def wcRstBytes (lrst : Array LatchReset) : List UInt8 :=
  lrst.toList.map wcRstByte

/-- Pure `val[0 .. M]` byte array computed by `wc_eval_frame` on `(g, inp, st)`. -/
def wcEvalVals (g : AigerSeq) (inp : Bits g.I) (st : Bits g.L) : List UInt8 :=
  List.ofFn fun i : Fin (g.M + 1) =>
    wcBoolByte (g.toAig.evalNode (AigerSeq.aigEnv inp st) i.val)

end

end LeanQbe.T.Examples.Cec.Witness.Spec
