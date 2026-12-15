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
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option compiler.reuse false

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
  if w == 0 then some (g, 0) else blastUltVec g w (flipMsbVec w lhs) (flipMsbVec w rhs)

/-- Zero-extension / truncation `BitVec.setWidth w'` (zero AND gates). -/
def blastZextVec (w' : Nat) (src : Array UInt32) : Array UInt32 :=
  blastExtractVec 0 w' src

/-- Sign-extension / truncation `BitVec.signExtend w'` (zero AND gates). -/
def blastSextVec (w w' : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w' =>
    if j.val < w then src.getD j.val 0
    else if 0 < w then src.getD (w - 1) 0
    else 0

/-- Checked `w`-bit subtraction `lhs - rhs` reusing `blastSubBorrow`. -/
def blastSubVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × Array UInt32) :=
  Option.casesOn (blastSubBorrow g w lhs rhs) none fun p => some (p.1, p.2.1)

/-- Package a single AIG literal as a 1-bit literal vector. -/
def bitToVec1 (lit : UInt32) : Array UInt32 := #[lit]

/-- Constant 1-bit Boolean literal vector (`BitVec.ofBool b`). -/
def blastOfBoolVec (b : Bool) : Array UInt32 := #[if b then 1 else 0]

/-! ## 2. Direct `WordOp` & Range Bitblaster -/

/-- Width-tagged AIG literal array stored per `WordModule` slot. -/
abbrev LitVec (_w : Nat) : Type := Array UInt32

/-- Look up slot `idx` of expected width `w` in a compiled literal environment `env`. -/
def lookupLitVec (env : Array (Σ w : Nat, LitVec w)) (w idx : Nat) : Array UInt32 :=
  Option.casesOn env[idx]? (blastConstVec w 0#w) fun s =>
    if s.1 = w then s.2 else blastConstVec w 0#w

/-- Compile a single `WordOp` directly against `env`. -/
def compileWordOp (g : Aig) (env : Array (Σ w : Nat, LitVec w)) (op : WordOp) :
    Option (Aig × Array UInt32) :=
  let lk (w s : Nat) : Array UInt32 := lookupLitVec env w s
  let cmp (r : Option (Aig × UInt32)) : Option (Aig × Array UInt32) :=
    Option.map (fun p => (p.1, bitToVec1 p.2)) r
  WordOp.casesOn op
    (fun w val => some (g, blastConstVec w val))
    (fun w a => some (g, blastNotVec w (lk w a)))
    (fun w a b => blastAndVec g w (lk w a) (lk w b))
    (fun w a b => blastOrVec g w (lk w a) (lk w b))
    (fun w a b => blastXorVec g w (lk w a) (lk w b))
    (fun w a b => blastAddVec g w (lk w a) (lk w b))
    (fun w a b => blastSubVec g w (lk w a) (lk w b))
    (fun w a b => blastMulVec g w (lk w a) (lk w b))
    (fun w nw a s => blastVarShiftVec .shl g w nw (lk w a) (lk nw s))
    (fun w nw a s => blastVarShiftVec .ushr g w nw (lk w a) (lk nw s))
    (fun w nw a s => blastVarShiftVec .ashr g w nw (lk w a) (lk nw s))
    (fun w a b => cmp (blastEqVec g w (lk w a) (lk w b)))
    (fun w a b => cmp (blastUltVec g w (lk w a) (lk w b)))
    (fun w a b => cmp (blastSltVec g w (lk w a) (lk w b)))
    (fun aw lo len a => some (g, blastExtractVec lo len (lk aw a)))
    (fun w1 w2 hi lo => some (g, blastAppendVec w1 w2 (lk w1 hi) (lk w2 lo)))
    (fun aw w' a => some (g, blastZextVec w' (lk aw a)))
    (fun aw w' a => some (g, blastSextVec aw w' (lk aw a)))
    (fun ew n a => some (g, blastReplicateVec ew n (lk ew a)))
    (fun w c t f => blastMuxVec g w ((lk 1 c).getD 0 0) (lk w t) (lk w f))

/-- Compile a slice of `WordOp`s sequentially, threading `(g, env)`. -/
def compileWordRange (ops : List WordOp) (g : Aig) (env : Array (Σ w : Nat, LitVec w)) :
    Option (Aig × Array (Σ w : Nat, LitVec w)) :=
  List.casesOn ops (some (g, env)) fun op rest =>
    Option.casesOn (compileWordOp g env op) none fun p =>
      compileWordRange rest p.1 (env.push ⟨op.outWidth, p.2⟩)
termination_by structural ops

/-! ## 3. Atom Allocation, Flattening & `compileWordToAigSeq` / `compileWordToAig19` -/

/-- Allocate contiguous 1-based AIG atoms starting at `base` for each signal width in `ws`. -/
def allocHVec (base : Nat) (ws : List Nat) : HVec LitVec ws :=
  List.casesOn (motive := fun ws => Nat → HVec LitVec ws) ws
    (fun _ => ())
    (fun w ws b =>
      (Array.ofFn fun j : Fin w => UInt32.ofNat (2 * (b + j.val)),
       allocHVec (b + w) ws)) base
termination_by structural ws

/-- Flatten an `HVec LitVec ws` into a contiguous `Array UInt32` of size `ws.sum`. -/
def flattenHVecLits {ws : List Nat} (ls : HVec LitVec ws) : Array UInt32 :=
  List.casesOn (motive := fun ws => HVec LitVec ws → Array UInt32) ws
    (fun _ => #[])
    (fun _ _ ls => ls.1 ++ flattenHVecLits ls.2) ls
termination_by structural ws

/-- Read an `HVec LitVec ws` directly from compiled `env` via `slots`. -/
def readHVecLits (env : Array (Σ w : Nat, LitVec w)) (slots : Array Nat)
    (ws : List Nat) (k : Nat) : HVec LitVec ws :=
  List.casesOn (motive := fun ws => Nat → HVec LitVec ws) ws
    (fun _ => ())
    (fun w ws k => (lookupLitVec env w (slots.getD k 0), readHVecLits env slots ws (k + 1))) k
termination_by structural ws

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
  else none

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
  Option.casesOn (compileWordCore m) none fun p => some (mkAigerSeqOfEnv m p.1 p.2)

/-- Compile a `WordModule` directly to `Aiger19`, populating `Aiger19.bad` from `m.badSlots`. -/
def compileWordToAig19 {In Reg Out : List Nat} (m : WordModule In Reg Out) : Option Aiger19 :=
  Option.casesOn (compileWordCore m) none fun p =>
    let bads := readBadLits p.2 m.badSlots
    some {
      base := mkAigerSeqOfEnv m p.1 p.2
      bad := bads, cons := #[], justice := #[], fair := #[]
      nFields := if bads.size == 0 then 5 else 6
    }

end

end LeanQbe.T.Examples.Quartz.Backend
