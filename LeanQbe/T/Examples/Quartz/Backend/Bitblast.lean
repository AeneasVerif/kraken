/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.BvAigOps
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist

/-!
# Direct `WordModule` → AIGER 1.0/1.9 Bitblaster (`Quartz.Backend.Bitblast`)

Lowers flat first-order `WordOp` and `WordModule` circuits directly to `Bitblast.Ref.Aig`,
`Cec.Seq.AigerSeq`, and `Cec.Seq.Aiger19` by reusing `Cec.BvAigOps`:
- Checked AIG operators for `slt` (`blastSltVec`), `zext` (`blastZextVec`), `sext`
  (`blastSextVec`), `sub` (`blastSubVec`), and 1-bit flags (`bitToVec1`, `blastOfBoolVec`).
- `compileWordOp`, `compileWordRange`: linear-time DAG-preserving bitblaster over `WordOp` slices.
- `compileWordToAigSeq`, `compileWordToAig19`: allocate primary-input atoms `1..In.sum` and
  register atoms `In.sum+1..In.sum+Reg.sum` matching `AigerSeq.aigEnv` identically, populating
  `Aiger19.bad` directly from `WordModule.badSlots`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Additional Checked BitVec AIG Operators (`slt`, `zext`, `sext`, `sub`, `ofBool`) -/

/-- Flip the most-significant bit (index `w - 1`) of a `w`-bit literal vector (zero AND gates). -/
def flipMsbVec (w : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w =>
    if j.val == w - 1 then src.getD j.val 0 ^^^ 1 else src.getD j.val 0

/-- Checked signed less-than predicate (`BitVec.slt lhs rhs`) via MSB flip + `blastUltVec`. -/
def blastSltVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × UInt32) :=
  if w == 0 then
    some (g, 0)
  else
    blastUltVec g w (flipMsbVec w lhs) (flipMsbVec w rhs)

/-- Zero-extension / truncation `BitVec.setWidth w'` (zero AND gates). -/
def blastZextVec (w' : Nat) (src : Array UInt32) : Array UInt32 :=
  blastExtractVec 0 w' src

/-- Sign-extension / truncation `BitVec.signExtend w'` (zero AND gates). -/
def blastSextVec (w w' : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w' =>
    if j.val < w then
      src.getD j.val 0
    else if 0 < w then
      src.getD (w - 1) 0
    else
      0

/-- Checked `w`-bit subtraction `lhs - rhs` reusing `blastSubBorrow`. -/
def blastSubVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × Array UInt32) :=
  match blastSubBorrow g w lhs rhs with
  | some (g', diff, _) => some (g', diff)
  | none => none

/-- Package a single AIG literal as a 1-bit literal vector. -/
def bitToVec1 (lit : UInt32) : Array UInt32 := #[lit]

/-- Constant 1-bit Boolean literal vector (`BitVec.ofBool b`). -/
def blastOfBoolVec (b : Bool) : Array UInt32 := #[if b then 1 else 0]

/-! ## 2. Direct `WordOp` & Range Bitblaster -/

/-- Width-tagged AIG literal array stored per `WordModule` slot. -/
abbrev LitVec (_w : Nat) : Type := Array UInt32

/-- Look up slot `idx` of expected width `w` in a compiled literal environment `env`. -/
def lookupLitVec (env : Array (Σ w : Nat, LitVec w)) (w idx : Nat) : Array UInt32 :=
  match env[idx]? with
  | some ⟨w', lv⟩ => if w' = w then lv else blastConstVec w 0#w
  | none => blastConstVec w 0#w

/-- Compile a single `WordOp` directly against `env`. -/
def compileWordOp (g : Aig) (env : Array (Σ w : Nat, LitVec w)) :
    WordOp → Option (Aig × Array UInt32)
  | .const w val => some (g, blastConstVec w val)
  | .not w a => some (g, blastNotVec w (lookupLitVec env w a))
  | .and w a b => blastAndVec g w (lookupLitVec env w a) (lookupLitVec env w b)
  | .or w a b => blastOrVec g w (lookupLitVec env w a) (lookupLitVec env w b)
  | .xor w a b => blastXorVec g w (lookupLitVec env w a) (lookupLitVec env w b)
  | .add w a b => blastAddVec g w (lookupLitVec env w a) (lookupLitVec env w b)
  | .sub w a b => blastSubVec g w (lookupLitVec env w a) (lookupLitVec env w b)
  | .mul w a b => blastMulVec g w (lookupLitVec env w a) (lookupLitVec env w b)
  | .shl w nw a s =>
    blastVarShiftVec .shl g w nw (lookupLitVec env w a) (lookupLitVec env nw s)
  | .lshr w nw a s =>
    blastVarShiftVec .ushr g w nw (lookupLitVec env w a) (lookupLitVec env nw s)
  | .ashr w nw a s =>
    blastVarShiftVec .ashr g w nw (lookupLitVec env w a) (lookupLitVec env nw s)
  | .eq w a b =>
    (blastEqVec g w (lookupLitVec env w a) (lookupLitVec env w b)).map fun (g1, bit) =>
      (g1, bitToVec1 bit)
  | .ult w a b =>
    (blastUltVec g w (lookupLitVec env w a) (lookupLitVec env w b)).map fun (g1, bit) =>
      (g1, bitToVec1 bit)
  | .slt w a b =>
    (blastSltVec g w (lookupLitVec env w a) (lookupLitVec env w b)).map fun (g1, bit) =>
      (g1, bitToVec1 bit)
  | .extract aw lo len a => some (g, blastExtractVec lo len (lookupLitVec env aw a))
  | .concat w1 w2 hi lo =>
    some (g, blastAppendVec w1 w2 (lookupLitVec env w1 hi) (lookupLitVec env w2 lo))
  | .zext aw w' a => some (g, blastZextVec w' (lookupLitVec env aw a))
  | .sext aw w' a => some (g, blastSextVec aw w' (lookupLitVec env aw a))
  | .rep ew n a => some (g, blastReplicateVec ew n (lookupLitVec env ew a))
  | .ite w c t f =>
    blastMuxVec g w ((lookupLitVec env 1 c).getD 0 0)
      (lookupLitVec env w t) (lookupLitVec env w f)

/-- Compile a slice of `WordOp`s sequentially, threading `(g, env)`. -/
def compileWordRange :
    List WordOp → Aig → Array (Σ w : Nat, LitVec w) →
      Option (Aig × Array (Σ w : Nat, LitVec w))
  | [], g, env => some (g, env)
  | op :: rest, g, env =>
    match compileWordOp g env op with
    | none => none
    | some (g1, lv) => compileWordRange rest g1 (env.push ⟨op.outWidth, lv⟩)

/-! ## 3. Atom Allocation, Flattening & `compileWordToAigSeq` / `compileWordToAig19` -/

/-- Allocate contiguous 1-based AIG atoms starting at `base` for each signal width in `ws`. -/
def allocHVec (base : Nat) : (ws : List Nat) → HVec LitVec ws
  | [] => ()
  | w :: ws =>
    (Array.ofFn fun j : Fin w => UInt32.ofNat (2 * (base + j.val)),
     allocHVec (base + w) ws)

/-- Flatten an `HVec LitVec ws` into a contiguous `Array UInt32` of size `ws.sum`. -/
def flattenHVecLits : {ws : List Nat} → HVec LitVec ws → Array UInt32
  | [], () => #[]
  | _ :: _, (lv, rest) => lv ++ flattenHVecLits rest

/-- Read an `HVec LitVec ws` directly from compiled `env` via `slots`. -/
def readHVecLits (env : Array (Σ w : Nat, LitVec w)) (slots : Array Nat) :
    (ws : List Nat) → Nat → HVec LitVec ws
  | [], _ => ()
  | w :: ws, k => (lookupLitVec env w (slots.getD k 0), readHVecLits env slots ws (k + 1))

/-- Extract 1-bit AIG literals for each slot in `badSlots`. -/
def readBadLits (env : Array (Σ w : Nat, LitVec w)) (badSlots : Array Nat) : Array UInt32 :=
  badSlots.map fun s => (lookupLitVec env 1 s).getD 0 0

/-- Shared core bitblaster returning `(g', env')` after compiling all `m.stmts`. -/
def compileWordCore {In Reg Out : List Nat} (m : WordModule In Reg Out) :
    Option (Aig × Array (Σ w : Nat, LitVec w)) :=
  let nIn := In.sum
  let nReg := Reg.sum
  if Nat.ble (nIn + nReg + 1) aigerMaxM then
    let g0 : Aig := { A := nIn + nReg, nodes := #[] }
    let env0 := pushHVec (allocHVec (1 + nIn) Reg) (pushHVec (allocHVec 1 In) #[])
    compileWordRange m.stmts.toList g0 env0
  else
    none

/-- Assemble an `AigerSeq` from compiled `(g', env')` of `m : WordModule In Reg Out`. -/
def mkAigerSeqOfEnv {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (g' : Aig) (env' : Array (Σ w : Nat, LitVec w)) : AigerSeq where
  I := In.sum
  L := Reg.sum
  O := Out.sum
  A := g'.nodes.size
  latchNext := flattenHVecLits (readHVecLits env' m.nextRegSlots Reg 0)
  latchReset := m.latchReset
  outs := flattenHVecLits (readHVecLits env' m.outSlots Out 0)
  ands := g'.nodes

/-- Compile a `WordModule` directly to a binary AIGER 1.0/1.9 `AigerSeq`. -/
def compileWordToAigSeq {In Reg Out : List Nat} (m : WordModule In Reg Out) : Option AigerSeq :=
  match compileWordCore m with
  | none => none
  | some (g', env') => some (mkAigerSeqOfEnv m g' env')

/-- Compile a `WordModule` directly to `Aiger19`, populating `Aiger19.bad` from `m.badSlots`. -/
def compileWordToAig19 {In Reg Out : List Nat} (m : WordModule In Reg Out) : Option Aiger19 :=
  match compileWordCore m with
  | none => none
  | some (g', env') =>
    let bads := readBadLits env' m.badSlots
    some {
      base := mkAigerSeqOfEnv m g' env'
      bad := bads
      cons := #[]
      justice := #[]
      fair := #[]
      nFields := if bads.size == 0 then 5 else 6
    }

end

end LeanQbe.T.Examples.Quartz.Backend
