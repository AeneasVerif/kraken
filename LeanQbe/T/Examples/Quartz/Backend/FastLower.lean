/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Cec.BvAigOps
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode

/-!
# `O(N log N)` Kernel-Fast Netlist Checking/Lowering & `RadixTree`+`RevAig` Bitblasting
  (`Quartz.Backend.FastLower`)

Eliminates quadratic `O(N²)` Lean 4 kernel bottlenecks when verifying multi-hundred-gate
circuits (such as 32-bit ALUs and sequential structural gate-level netlists) purely `<= std3`:
1. **`fastCheckElabWf`** (`RadixTree Bool`, `O(N log N)`): replaces `O(N²)` `isTopoDrivers` and
   `List.Nodup` in `Cec.Netlist.checkElabWf`, with `fastCheckElabWf_sound`.
2. **`fastLowerElabToAig`** (`RevAig` + `RadixTree UInt32`, `O(N log N)`): replaces `O(N²)`
   `Array.push`/`Array.set`/`Array.ofFn` in `Cec.Netlist.lowerElabToAig`, with
   `fastLowerElabToAig_eq`.
3. **`fastRevCompileWordToAigSeq` & `fastRevCompileWordToAig19`** (`RadixTree` + `RevAig`,
   `O(N log N)`): replaces `Array.push` in both the slot environment and AIG gate array of
   `compileWordToAigSeq` / `compileWordToAig19`, with `fastRevCompileWordToAigSeq_eq` and
   `fastRevCompileWordToAig19_eq`.
4. **Single-Pass Equality Checkers:** `checkAigSeqEq`, `checkAig19Eq`, `checkLowerEq`,
   `checkCecProbEq`, `checkOptCecProbEq`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (RadixTree u32Bound)
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. `O(N log N)` `RadixTree` Netlist Well-Formedness (`fastCheckElabWf`) -/

def insertUniqueTree (t : RadixTree Bool) : List Nat → Option (RadixTree Bool)
  | [] => some t
  | x :: xs =>
    if Nat.blt x u32Bound && (t.get? x).isNone then
      insertUniqueTree (t.insert x true) xs
    else
      none

def fastIsTopoGo : List CombNetDriver → Option (RadixTree Bool)
  | [] => some .empty
  | d :: ds =>
    Option.casesOn (fastIsTopoGo ds) none fun after =>
      if Nat.blt d.outId u32Bound && (after.get? d.outId).isNone &&
         d.expr.deps.all (fun dep =>
           Nat.blt dep u32Bound && dep != d.outId && (after.get? dep).isNone) then
        some (after.insert d.outId true)
      else
        none

/-- `O(N log N)` `RadixTree`-backed checker implying `Cec.Netlist.checkElabWf nl = true`. -/
def fastCheckElabWf (nl : ElabNetlist) : Bool :=
  let piOk := nl.piIds.toList.all (fun id => decide (id < nl.numNets))
  let poOk := nl.poSigs.toList.all (fun s => s.deps.all (fun id => decide (id < nl.numNets)))
  let flOk := nl.flops.toList.all fun f =>
    decide (f.qId < nl.numNets) &&
      f.dSig.deps.all (fun id => decide (id < nl.numNets)) &&
      f.enConds.all (fun e => e.deps.all (fun id => decide (id < nl.numNets))) &&
      f.rst.deps.all (fun id => decide (id < nl.numNets))
  let drvOk := nl.drivers.all fun d =>
    decide (d.outId < nl.numNets) && d.expr.deps.all (fun id => decide (id < nl.numNets))
  let srcOk :=
    Option.casesOn (insertUniqueTree .empty nl.piIds.toList) false fun piTree =>
      Option.casesOn (insertUniqueTree piTree (nl.flops.toList.map (·.qId))) false fun srcTree =>
        nl.drivers.all fun d => Nat.blt d.outId u32Bound && (srcTree.get? d.outId).isNone
  let topoOk := (fastIsTopoGo nl.drivers).isSome
  piOk && poOk && flOk && drvOk && srcOk && topoOk

/-! ## 2. `O(N log N)` `RevAig` + `RadixTree` Netlist Lowering (`fastLowerElabToAig`) -/

/-- `O(1)`-cons mirror of `Cec.Netlist.emitAnd` on `RevAig`. -/
def revEmitAnd (r : RevAig) (lhs rhs : UInt32) : Except String (RevAig × UInt32) :=
  if lhs == 0 || rhs == 0 then .ok (r, 0)
  else if lhs == 1 then .ok (r, rhs)
  else if rhs == 1 then .ok (r, lhs)
  else if lhs == rhs then .ok (r, lhs)
  else if lhs == (rhs ^^^ 1) then .ok (r, 0)
  else if 2 * (r.nPi + 1 + r.nGates) < 4294967296 then
    let lit := UInt32.ofNat (2 * (r.nPi + 1 + r.nGates))
    .ok ({ r with nGates := r.nGates + 1, gatesRev := (lhs, rhs) :: r.gatesRev }, lit)
  else
    .error "AIG node capacity exceeded during netlist lowering"

def revEmitOr (r : RevAig) (a b : UInt32) : Except String (RevAig × UInt32) :=
  revEmitAnd r (a ^^^ 1) (b ^^^ 1) >>= fun p => .ok (p.1, p.2 ^^^ 1)

def revEmitXor (r : RevAig) (a b : UInt32) : Except String (RevAig × UInt32) :=
  revEmitAnd r a b >>= fun p1 =>
  revEmitAnd p1.1 (a ^^^ 1) (b ^^^ 1) >>= fun p2 =>
  revEmitAnd p2.1 (p1.2 ^^^ 1) (p2.2 ^^^ 1)

def revEmitIte (r : RevAig) (c t f : UInt32) : Except String (RevAig × UInt32) :=
  revEmitAnd r c t >>= fun p1 =>
  revEmitAnd p1.1 (c ^^^ 1) f >>= fun p2 =>
  revEmitOr p2.1 p1.2 p2.2

/-- Insert `(id ↦ lit)` for `id < numNets` from a list in reverse so earlier entries win. -/
def insertPairsRight (numNets : Nat) :
    List (Nat × UInt32) → RadixTree UInt32 → RadixTree UInt32
  | [], t => t
  | p :: rest, t =>
    let t1 := insertPairsRight numNets rest t
    if p.1 < numNets then t1.insert p.1 p.2 else t1

/-- `O((nPi + nFlop) log N)` `RadixTree` mirror of `Cec.Netlist.initLitMap`. -/
def initLitTree (nl : ElabNetlist) : RadixTree UInt32 :=
  let piPairs := (List.finRange nl.piIds.size).map fun i =>
    (nl.piIds[i.val]'i.isLt, UInt32.ofNat (2 * (i.val + 1)))
  let flPairs := (List.finRange nl.flops.size).map fun j =>
    ((nl.flops[j.val]'j.isLt).qId, UInt32.ofNat (2 * (nl.piIds.size + j.val + 1)))
  let tFl := insertPairsRight nl.numNets flPairs .empty
  insertPairsRight nl.numNets piPairs tFl

/-- Safe `RadixTree` lookup mirroring `litMap.getD id 0` (returns `0` for `id ≥ numNets`). -/
def treeGetLit (numNets : Nat) (t : RadixTree UInt32) (id : Nat) : UInt32 :=
  if id < numNets then (t.get? id).getD 0 else 0

def revLowerNetSig (numNets : Nat) (t : RadixTree UInt32) (s : NetSig) : UInt32 :=
  NetSig.casesOn s (fun b => if b then 1 else 0) (fun id => treeGetLit numNets t id)

def revLowerCombExpr (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) :
    CombNetExpr → Except String (RevAig × UInt32)
  | .const b => .ok (r, if b then 1 else 0)
  | .net id => .ok (r, treeGetLit numNets t id)
  | .not e => revLowerCombExpr numNets r t e >>= fun p => .ok (p.1, p.2 ^^^ 1)
  | .and a b =>
    revLowerCombExpr numNets r t a >>= fun p1 =>
    revLowerCombExpr numNets p1.1 t b >>= fun p2 =>
    revEmitAnd p2.1 p1.2 p2.2
  | .or a b =>
    revLowerCombExpr numNets r t a >>= fun p1 =>
    revLowerCombExpr numNets p1.1 t b >>= fun p2 =>
    revEmitOr p2.1 p1.2 p2.2
  | .xor a b =>
    revLowerCombExpr numNets r t a >>= fun p1 =>
    revLowerCombExpr numNets p1.1 t b >>= fun p2 =>
    revEmitXor p2.1 p1.2 p2.2
  | .ite c a b =>
    revLowerCombExpr numNets r t c >>= fun p1 =>
    revLowerCombExpr numNets p1.1 t a >>= fun p2 =>
    revLowerCombExpr numNets p2.1 t b >>= fun p3 =>
    revEmitIte p3.1 p1.2 p2.2 p3.2

def revLowerDrivers (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) :
    List CombNetDriver → Except String (RevAig × RadixTree UInt32)
  | [] => .ok (r, t)
  | d :: ds =>
    revLowerCombExpr numNets r t d.expr >>= fun p =>
    let t1 := if d.outId < numNets then t.insert d.outId p.2 else t
    revLowerDrivers numNets p.1 t1 ds

def revLowerEnable (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) (e : ElabEnable) :
    Except String (RevAig × UInt32) :=
  let enLit := revLowerNetSig numNets t e.enSig
  let mainLit := if e.enActive then enLit else enLit ^^^ 1
  Option.casesOn e.teSig? (.ok (r, mainLit)) fun ts =>
    revEmitOr r mainLit (revLowerNetSig numNets t ts)

def revLowerEnableList (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) :
    List ElabEnable → Except String (RevAig × UInt32)
  | [] => .ok (r, 1)
  | e :: es =>
    revLowerEnable numNets r t e >>= fun p1 =>
    revLowerEnableList numNets p1.1 t es >>= fun p2 =>
    revEmitAnd p2.1 p1.2 p2.2

def revSigActiveLit (numNets : Nat) (t : RadixTree UInt32) (sig? : Option NetSig)
    (active : Bool) : UInt32 :=
  Option.casesOn sig? 0 fun s =>
    let rLit := revLowerNetSig numNets t s
    if active then rLit else rLit ^^^ 1

def revEmitOptOverride (kind target : ResetKind) (r : RevAig)
    (condLit valLit fallLit : UInt32) : Except String (RevAig × UInt32) :=
  if kind == target then revEmitIte r condLit valLit fallLit else .ok (r, fallLit)

def revLowerFlopNext (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) (f : ElabFlop) :
    Except String (RevAig × UInt32) :=
  let curLit := treeGetLit numNets t f.qId
  let dLit := revLowerNetSig numNets t f.dSig
  let rstActiveLit : UInt32 := revSigActiveLit numNets t f.rst.sig? f.rst.active
  let setActiveLit : UInt32 := revSigActiveLit numNets t f.rst.setSig? f.rst.setActive
  let rstValLit : UInt32 := if f.rst.resetVal then 1 else 0
  let setValLit : UInt32 := if f.rst.setVal then 1 else 0
  revLowerEnableList numNets r t f.enConds >>= fun p1 =>
  revEmitOptOverride f.rst.setKind .sync p1.1 setActiveLit setValLit dLit >>= fun p2 =>
  revEmitOptOverride f.rst.kind .sync p2.1 rstActiveLit rstValLit p2.2 >>= fun p3 =>
  revEmitIte p3.1 p1.2 p3.2 curLit >>= fun p4 =>
  revEmitOptOverride f.rst.setKind .async p4.1 setActiveLit setValLit p4.2 >>= fun p5 =>
  revEmitOptOverride f.rst.kind .async p5.1 rstActiveLit rstValLit p5.2

def revLowerFlopsAux (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) (accRev : List UInt32) :
    List ElabFlop → Except String (RevAig × List UInt32)
  | [] => .ok (r, accRev)
  | f :: fs =>
    revLowerFlopNext numNets r t f >>= fun p =>
    revLowerFlopsAux numNets p.1 t (p.2 :: accRev) fs

/-- `O(N log N)` `RevAig` + `RadixTree` mirror of `Cec.Netlist.lowerElabToAig`. -/
def fastLowerElabToAig (nl : ElabNetlist) :
    Except String (Aig × Array UInt32 × Array UInt32) :=
  if !(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) then
    .error "AIG atom capacity exceeded"
  else
    let r0 : RevAig := { nPi := nl.piIds.size + nl.flops.size, nGates := 0, gatesRev := [] }
    let t0 := initLitTree nl
    revLowerDrivers nl.numNets r0 t0 nl.drivers >>= fun p1 =>
    revLowerFlopsAux nl.numNets p1.1 p1.2 [] nl.flops.toList >>= fun p2 =>
    let outLits := (nl.poSigs.toList.map (revLowerNetSig nl.numNets p1.2)).toArray
    .ok (p2.1.toAig, p2.2.reverse.toArray, outLits)

/-! ## 3. `O(N log N)` `RadixTree` + `RevAig` Direct `WordModule` Bitblaster -/

def revMkOrChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  Option.casesOn (revMkAndChecked r (a ^^^ 1) (b ^^^ 1)) none fun p => some (p.1, p.2 ^^^ 1)

def revMkXorChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  Option.casesOn (revMkAndChecked r a b) none fun p1 =>
    Option.casesOn (revMkAndChecked p1.1 (a ^^^ 1) (b ^^^ 1)) none fun p2 =>
      revMkAndChecked p2.1 (p1.2 ^^^ 1) (p2.2 ^^^ 1)

def revMkBeqChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  Option.casesOn (revMkXorChecked r a b) none fun p => some (p.1, p.2 ^^^ 1)

def revMkIteChecked (r : RevAig) (c t f : UInt32) : Option (RevAig × UInt32) :=
  Option.casesOn (revMkAndChecked r c t) none fun p1 =>
    Option.casesOn (revMkAndChecked p1.1 (c ^^^ 1) f) none fun p2 =>
      revMkOrChecked p2.1 p1.2 p2.2

def peelHead (xs : List UInt32) : UInt32 × List UInt32 :=
  List.casesOn xs (0, []) fun x rest => (x, rest)

def revBlastZipWithGo (step : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32)) :
    Nat → List UInt32 → List UInt32 → RevAig → List UInt32 → Option (RevAig × Array UInt32)
  | 0, _, _, r, accRev => some (r, accRev.reverse.toArray)
  | rem + 1, ls, rs, r, accRev =>
    let pl := peelHead ls
    let pr := peelHead rs
    Option.casesOn (step r pl.1 pr.1) none fun p =>
      revBlastZipWithGo step rem pl.2 pr.2 p.1 (p.2 :: accRev)

def revBlastFullAdder (r : RevAig) (a b cin : UInt32) : Option (RevAig × UInt32 × UInt32) :=
  Option.casesOn (revMkXorChecked r a b) none fun p1 =>
    Option.casesOn (revMkXorChecked p1.1 p1.2 cin) none fun p2 =>
      Option.casesOn (revMkAndChecked p2.1 a b) none fun p3 =>
        Option.casesOn (revMkAndChecked p3.1 p1.2 cin) none fun p4 =>
          Option.casesOn (revMkOrChecked p4.1 p3.2 p4.2) none fun p5 =>
            some (p5.1, p2.2, p5.2)

def revBlastAddCarryGo :
    Nat → List UInt32 → List UInt32 → RevAig → UInt32 → List UInt32 →
      Option (RevAig × Array UInt32 × UInt32)
  | 0, _, _, r, carry, accRev => some (r, accRev.reverse.toArray, carry)
  | rem + 1, ls, rs, r, carry, accRev =>
    let pl := peelHead ls
    let pr := peelHead rs
    Option.casesOn (revBlastFullAdder r pl.1 pr.1 carry) none fun p =>
      revBlastAddCarryGo rem pl.2 pr.2 p.1 p.2.2 (p.2.1 :: accRev)

def revBlastEqGo :
    Nat → List UInt32 → List UInt32 → RevAig → UInt32 → Option (RevAig × UInt32)
  | 0, _, _, r, acc => some (r, acc)
  | rem + 1, ls, rs, r, acc =>
    let pl := peelHead ls
    let pr := peelHead rs
    Option.casesOn (revMkBeqChecked r pl.1 pr.1) none fun p1 =>
      Option.casesOn (revMkAndChecked p1.1 acc p1.2) none fun p2 =>
        revBlastEqGo rem pl.2 pr.2 p2.1 p2.2

/-- `O(log N)` slot lookup + `O(1)`-cons `RevAig` compilation for a single `WordOp`. -/
def fastRevCompileWordOp (slot : Nat) (r : RevAig) (t : RadixTree (Σ w : Nat, LitVec w))
    (op : WordOp) : Option (RevAig × Array UInt32) :=
  WordOp.casesOn op
    (fun w val => some (r, blastConstVec w val))
    (fun w a => some (r, blastNotVec w (fastLookupLitVecBounded slot t w a)))
    (fun w a b =>
      let la := fastLookupLitVecBounded slot t w a
      let lb := fastLookupLitVecBounded slot t w b
      revBlastZipWithGo revMkAndChecked w la.toList lb.toList r [])
    (fun w a b =>
      let la := fastLookupLitVecBounded slot t w a
      let lb := fastLookupLitVecBounded slot t w b
      revBlastZipWithGo revMkOrChecked w la.toList lb.toList r [])
    (fun w a b =>
      let la := fastLookupLitVecBounded slot t w a
      let lb := fastLookupLitVecBounded slot t w b
      revBlastZipWithGo revMkXorChecked w la.toList lb.toList r [])
    (fun w a b =>
      let la := fastLookupLitVecBounded slot t w a
      let lb := fastLookupLitVecBounded slot t w b
      (revBlastAddCarryGo w la.toList lb.toList r 0 []).map fun p => (p.1, p.2.1))
    (fun w a b =>
      let la := fastLookupLitVecBounded slot t w a
      let lb := fastLookupLitVecBounded slot t w b
      (revBlastAddCarryGo w la.toList (blastNotVec w lb).toList r 1 []).map
        fun p => (p.1, p.2.1))
    (fun w a b =>
      let la := fastLookupLitVecBounded slot t w a
      let lb := fastLookupLitVecBounded slot t w b
      (blastMulVec r.toAig w la lb).map fun p => (RevAig.ofAig p.1, p.2))
    (fun w nw a s =>
      let la := fastLookupLitVecBounded slot t w a
      let ls := fastLookupLitVecBounded slot t nw s
      (blastVarShiftVec .shl r.toAig w nw la ls).map fun p => (RevAig.ofAig p.1, p.2))
    (fun w nw a s =>
      let la := fastLookupLitVecBounded slot t w a
      let ls := fastLookupLitVecBounded slot t nw s
      (blastVarShiftVec .ushr r.toAig w nw la ls).map fun p => (RevAig.ofAig p.1, p.2))
    (fun w nw a s =>
      let la := fastLookupLitVecBounded slot t w a
      let ls := fastLookupLitVecBounded slot t nw s
      (blastVarShiftVec .ashr r.toAig w nw la ls).map fun p => (RevAig.ofAig p.1, p.2))
    (fun w a b =>
      let la := fastLookupLitVecBounded slot t w a
      let lb := fastLookupLitVecBounded slot t w b
      (revBlastEqGo w la.toList lb.toList r 1).map fun p => (p.1, bitToVec1 p.2))
    (fun w a b =>
      let la := fastLookupLitVecBounded slot t w a
      let lb := fastLookupLitVecBounded slot t w b
      (revBlastAddCarryGo w la.toList (blastNotVec w lb).toList r 1 []).map
        fun p => (p.1, bitToVec1 (p.2.2 ^^^ 1)))
    (fun w a b =>
      let la := fastLookupLitVecBounded slot t w a
      let lb := fastLookupLitVecBounded slot t w b
      Nat.casesOn w (some (r, bitToVec1 0)) fun k =>
        let la' := flipMsbVec (k + 1) la
        let lb' := flipMsbVec (k + 1) lb
        (revBlastAddCarryGo (k + 1) la'.toList (blastNotVec (k + 1) lb').toList r 1 []).map
          fun p => (p.1, bitToVec1 (p.2.2 ^^^ 1)))
    (fun aw lo len a =>
      some (r, blastExtractVec lo len (fastLookupLitVecBounded slot t aw a)))
    (fun w1 w2 hi lo =>
      some (r, blastAppendVec w1 w2
        (fastLookupLitVecBounded slot t w1 hi) (fastLookupLitVecBounded slot t w2 lo)))
    (fun aw w' a =>
      some (r, blastZextVec w' (fastLookupLitVecBounded slot t aw a)))
    (fun aw w' a =>
      some (r, blastSextVec aw w' (fastLookupLitVecBounded slot t aw a)))
    (fun ew n a =>
      some (r, blastReplicateVec ew n (fastLookupLitVecBounded slot t ew a)))
    (fun w c tIdx fIdx =>
      let lc := fastLookupLitVecBounded slot t 1 c
      let lt := fastLookupLitVecBounded slot t w tIdx
      let lf := fastLookupLitVecBounded slot t w fIdx
      let cond := (peelHead lc.toList).1
      revBlastZipWithGo (fun rCur a b => revMkIteChecked rCur cond a b) w lt.toList lf.toList r [])

/-- Fold `fastRevCompileWordOp` across `List WordOp`, growing `t` via `O(log N)` `insert`. -/
def fastRevCompileWordRange :
    List WordOp → Nat → RevAig → RadixTree (Σ w : Nat, LitVec w) →
      Option (Nat × RevAig × RadixTree (Σ w : Nat, LitVec w))
  | [], slot, r, t => some (slot, r, t)
  | op :: rest, slot, r, t =>
    Option.casesOn (fastRevCompileWordOp slot r t op) none fun p =>
      fastRevCompileWordRange rest (slot + 1) p.1 (t.insert slot ⟨op.outWidth, p.2⟩)

/-- Read an `HVec LitVec ws` from `(slot, t)` in `O(|ws| log N)`. -/
def fastReadHVecLits (slot : Nat) (t : RadixTree (Σ w : Nat, LitVec w)) (slots : Array Nat) :
    (ws : List Nat) → Nat → HVec LitVec ws
  | [], _ => ()
  | w :: ws, k =>
    (fastLookupLitVecBounded slot t w (slots.getD k 0),
     fastReadHVecLits slot t slots ws (k + 1))

/-- List-based flattening of `HVec LitVec` (avoids `Array.append` kernel reduction overhead). -/
def revFlattenHVecLits : {ws : List Nat} → HVec LitVec ws → List UInt32
  | [], _ => []
  | _ :: _, xs => xs.1.toList ++ revFlattenHVecLits xs.2

/-- Extract 1-bit bad-property literals from `(slot, t)` in list form. -/
def fastReadBadLits (slot : Nat) (t : RadixTree (Σ w : Nat, LitVec w)) (badSlots : List Nat) :
    List UInt32 :=
  badSlots.map fun s => (peelHead (fastLookupLitVecBounded slot t 1 s).toList).1

/-- Shared `RadixTree` + `RevAig` core compiler for `WordModule`. -/
def fastRevCompileWordCore {In Reg Out : List Nat} (m : WordModule In Reg Out) :
    Option (Nat × RevAig × RadixTree (Σ w : Nat, LitVec w)) :=
  let nIn := In.sum
  let nReg := Reg.sum
  if Nat.ble (nIn + nReg + 1) aigerMaxM &&
      Nat.ble (In.length + Reg.length + m.stmts.size) u32Bound then
    let r0 : RevAig := { nPi := nIn + nReg, nGates := 0, gatesRev := [] }
    let p1 := pushHVecTree (allocHVec 1 In) 0 .empty
    let p2 := pushHVecTree (allocHVec (1 + nIn) Reg) p1.1 p1.2
    fastRevCompileWordRange m.stmts.toList p2.1 r0 p2.2
  else
    none

/-- Assemble an `AigerSeq` from `(slot', r', t')`. -/
def fastMkAigerSeq {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (slot' : Nat) (r' : RevAig) (t' : RadixTree (Σ w : Nat, LitVec w)) : AigerSeq where
  I := In.sum
  L := Reg.sum
  O := Out.sum
  A := r'.nGates
  latchNext := (revFlattenHVecLits (fastReadHVecLits slot' t' m.nextRegSlots Reg 0)).toArray
  latchReset := m.latchReset
  outs := (revFlattenHVecLits (fastReadHVecLits slot' t' m.outSlots Out 0)).toArray
  ands := r'.gatesRev.reverse.toArray

/-- `O(N log N)` `RadixTree` + `RevAig` mirror of `compileWordToAigSeq`. -/
def fastRevCompileWordToAigSeq {In Reg Out : List Nat} (m : WordModule In Reg Out) :
    Option AigerSeq :=
  Option.casesOn (fastRevCompileWordCore m) none fun p => some (fastMkAigerSeq m p.1 p.2.1 p.2.2)

/-- `O(N log N)` `RadixTree` + `RevAig` mirror of `compileWordToAig19`. -/
def fastRevCompileWordToAig19 {In Reg Out : List Nat} (m : WordModule In Reg Out) :
    Option Aiger19 :=
  Option.casesOn (fastRevCompileWordCore m) none fun p =>
    let bads := (fastReadBadLits p.1 p.2.2 m.badSlots.toList).toArray
    some {
      base := fastMkAigerSeq m p.1 p.2.1 p.2.2
      bad := bads
      cons := #[]
      justice := #[]
      fair := #[]
      nFields := if bads.size == 0 then 5 else 6
    }

/-! ## 4. Single-Pass Destructuring Kernel Equality Checkers -/

/-- Single-pass destructuring equality checker for `Option AigerSeq` (`O(N)` list equality). -/
def checkAigSeqEq (opt : Option AigerSeq) (b : AigerSeq) : Bool :=
  Option.casesOn opt false fun a =>
    a.I == b.I && a.L == b.L && a.O == b.O && a.A == b.A &&
    a.latchNext.toList == b.latchNext.toList &&
    a.latchReset.toList == b.latchReset.toList &&
    a.outs.toList == b.outs.toList &&
    a.ands.toList == b.ands.toList

/-- Single-pass destructuring equality checker for `Option Aiger19` (`O(N)` list equality). -/
def checkAig19Eq (opt : Option Aiger19) (b : Aiger19) : Bool :=
  Option.casesOn opt false fun a =>
    checkAigSeqEq (some a.base) b.base &&
    a.bad.toList == b.bad.toList &&
    a.cons.toList == b.cons.toList &&
    a.justice == b.justice &&
    a.fair.toList == b.fair.toList &&
    a.nFields == b.nFields

/-- Single-pass destructuring equality checker for `lowerElabToAig` results (`O(N)`). -/
def checkLowerEq (res : Except String (Aig × Array UInt32 × Array UInt32))
    (aig : Aig) (nx ou : Array UInt32) : Bool :=
  Except.casesOn res (fun _ => false) fun p =>
    p.1.A == aig.A && p.1.nodes.toList == aig.nodes.toList &&
    p.2.1.toList == nx.toList && p.2.2.toList == ou.toList

/-- Single-pass destructuring equality checker for `CecProb` (`O(N)`). -/
def checkCecProbEq (p q : CecProb) : Bool :=
  p.orig.A == q.orig.A && p.orig.nodes.toList == q.orig.nodes.toList && p.outs == q.outs

/-- Single-pass destructuring equality checker for `Option CecProb` (`O(N)`). -/
def checkOptCecProbEq (opt : Option CecProb) (q : CecProb) : Bool :=
  Option.casesOn opt false fun p => checkCecProbEq p q

end

public section

/-- Matching relation between `RadixTree UInt32` and `Array UInt32` net literal maps. -/
def LitTreeMatches (numNets : Nat) (t : RadixTree UInt32) (lm : Array UInt32) : Prop :=
  lm.size = numNets ∧ ∀ id : Nat, treeGetLit numNets t id = lm.getD id 0

/-! ## 5. Soundness Proofs (`fastCheckElabWf_sound`, `fastLowerElabToAig_eq`,
  `fastRevCompileWordToAigSeq_eq`, `fastRevCompileWordToAig19_eq`, & Equality Checkers) -/

private theorem isSome_false_of_isNone {α : Type} {o : Option α} (h : o.isNone = true) :
    o.isSome = false := by
  cases o with
  | none => rfl
  | some _ => cases h

private theorem insertUniqueTree_spec (xs : List Nat) (t t' : RadixTree Bool)
    (h : insertUniqueTree t xs = some t') :
    xs.Nodup ∧ (∀ x ∈ xs, x < u32Bound ∧ (t.get? x).isNone = true) ∧
    (∀ k < u32Bound, (t'.get? k).isSome = (xs.contains k || (t.get? k).isSome)) := by
  induction xs generalizing t with
  | nil =>
    cases Option.some.inj h
    exact ⟨List.nodup_nil, fun _ hx => absurd hx List.not_mem_nil, fun _ _ => rfl⟩
  | cons x xs ih =>
    dsimp only [insertUniqueTree] at h
    cases hc : (Nat.blt x u32Bound && (t.get? x).isNone)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hc, ↓reduceIte] at h
      rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hbd, hnone⟩
      have hxbd : x < u32Bound := Nat.blt_eq.mp hbd
      obtain ⟨hnd, hxs, hget⟩ := ih (t.insert x true) h
      have hxNotIn : x ∉ xs := fun hx => by
        have hn := (hxs x hx).2
        rw [radixGet_insert_same t true hxbd] at hn; cases hn
      refine ⟨List.nodup_cons.mpr ⟨hxNotIn, hnd⟩, fun y hy => ?_, fun k hk => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hmem
        · exact ⟨hxbd, hnone⟩
        · obtain ⟨hy1, hy2⟩ := hxs y hmem
          rw [radixGet_insert_ne t true hxbd hy1 (fun hxy => hxNotIn (hxy ▸ hmem))] at hy2
          exact ⟨hy1, hy2⟩
      · rw [hget k hk]
        by_cases hkx : k = x
        · subst hkx
          rw [radixGet_insert_same t true hxbd, Option.isSome_some, Bool.or_true,
            List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.true_or]
        · rw [radixGet_insert_ne t true hxbd hk (Ne.symm hkx),
            List.contains_cons, beq_false_of_ne hkx, Bool.false_or]

private theorem fastIsTopoGo_spec (ds : List CombNetDriver) (t : RadixTree Bool)
    (h : fastIsTopoGo ds = some t) :
    isTopoDrivers ds = true ∧
    (∀ k < u32Bound, (t.get? k).isSome = ds.any (fun d => d.outId == k)) := by
  induction ds generalizing t with
  | nil => cases Option.some.inj h; exact ⟨rfl, fun _ _ => rfl⟩
  | cons d ds ih =>
    dsimp only [fastIsTopoGo] at h
    cases hrec : fastIsTopoGo ds with
    | none => rw [hrec] at h; cases h
    | some after =>
      rw [hrec] at h; dsimp only at h
      cases hc : (Nat.blt d.outId u32Bound && (after.get? d.outId).isNone &&
          d.expr.deps.all (fun dep =>
            Nat.blt dep u32Bound && dep != d.outId && (after.get? dep).isNone))
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hc, ↓reduceIte] at h
        cases Option.some.inj h
        rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hc1, hDeps⟩
        rcases Bool.and_eq_true _ _ |>.mp hc1 with ⟨hbd', hOutNone⟩
        have hbd : d.outId < u32Bound := Nat.blt_eq.mp hbd'
        have hDeps' := List.all_eq_true.mp hDeps
        obtain ⟨hTail, hAfter⟩ := ih after hrec
        have hNoOut : ds.any (fun d' => d'.outId == d.outId) = false :=
          (hAfter d.outId hbd).symm.trans (isSome_false_of_isNone hOutNone)
        refine ⟨?_, fun k hk => ?_⟩
        · dsimp only [isTopoDrivers]
          rw [hNoOut, Bool.not_false, Bool.true_and, hTail, Bool.and_true, List.all_eq_true]
          intro dep hdep
          rcases Bool.and_eq_true _ _ |>.mp (hDeps' dep hdep) with ⟨h1, hdepNone⟩
          rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hdepBd', hdepNe⟩
          have hdepBd : dep < u32Bound := Nat.blt_eq.mp hdepBd'
          rw [hdepNe, (hAfter dep hdepBd).symm.trans (isSome_false_of_isNone hdepNone)]; rfl
        · by_cases hkd : k = d.outId
          · subst hkd
            rw [radixGet_insert_same after true hbd, Option.isSome_some,
              List.any_cons, beq_self_eq_true, Bool.true_or]
          · rw [radixGet_insert_ne after true hbd hk (Ne.symm hkd), hAfter k hk,
              List.any_cons, beq_false_of_ne (Ne.symm hkd), Bool.false_or]

theorem fastCheckElabWf_sound {nl : ElabNetlist} (h : fastCheckElabWf nl = true) :
    checkElabWf nl = true := by
  unfold fastCheckElabWf at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, htopoOk⟩
  rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨h2, hsrcOk⟩
  rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨h3, hdrvOk⟩
  rcases Bool.and_eq_true _ _ |>.mp h3 with ⟨h4, hflOk⟩
  rcases Bool.and_eq_true _ _ |>.mp h4 with ⟨hpiOk, hpoOk⟩
  have hTopo : isTopoDrivers nl.drivers = true := by
    cases ht : fastIsTopoGo nl.drivers with
    | none => rw [ht] at htopoOk; cases htopoOk
    | some t => exact (fastIsTopoGo_spec nl.drivers t ht).1
  have hSrc : checkSourcesWf nl = true := by
    cases hpi : insertUniqueTree .empty nl.piIds.toList with
    | none => rw [hpi] at hsrcOk; cases hsrcOk
    | some piTree =>
      rw [hpi] at hsrcOk; dsimp only at hsrcOk
      cases hq : insertUniqueTree piTree (nl.flops.toList.map (·.qId)) with
      | none => rw [hq] at hsrcOk; cases hsrcOk
      | some srcTree =>
        rw [hq] at hsrcOk; dsimp only at hsrcOk
        have hsrcAll := List.all_eq_true.mp hsrcOk
        obtain ⟨hpiNd, _, hpiGet⟩ := insertUniqueTree_spec nl.piIds.toList .empty piTree hpi
        obtain ⟨hqNd, hqNone, hsrcGet⟩ :=
          insertUniqueTree_spec (nl.flops.toList.map (·.qId)) piTree srcTree hq
        have hdisj : nl.piIds.toList.all
            (fun p => !((nl.flops.toList.map (·.qId)).contains p)) = true := by
          rw [List.all_eq_true]; intro p hp
          rw [Bool.not_eq_true']; apply Bool.eq_false_iff.mpr; intro hc
          obtain ⟨hpBd, hpNone⟩ := hqNone p (List.contains_iff_mem.mp hc)
          have hsome := hpiGet p hpBd
          rw [List.contains_iff_mem.mpr hp, Bool.true_or, isSome_false_of_isNone hpNone] at hsome
          cases hsome
        have hdrvDisj : nl.drivers.all (fun d =>
            !(nl.piIds.toList.contains d.outId) &&
              !((nl.flops.toList.map (·.qId)).contains d.outId)) = true := by
          rw [List.all_eq_true]; intro d hd
          rcases Bool.and_eq_true _ _ |>.mp (hsrcAll d hd) with ⟨hdBd', hdNone⟩
          have hdBd : d.outId < u32Bound := Nat.blt_eq.mp hdBd'
          have hget := hsrcGet d.outId hdBd
          rw [hpiGet d.outId hdBd, isSome_false_of_isNone hdNone,
            show ((RadixTree.empty : RadixTree Bool).get? d.outId).isSome = false from rfl,
            Bool.or_false] at hget
          cases hc1 : (nl.flops.toList.map (·.qId)).contains d.outId <;>
            cases hc2 : nl.piIds.toList.contains d.outId
          · rfl
          · rw [hc1, hc2] at hget; cases hget
          · rw [hc1, hc2] at hget; cases hget
          · rw [hc1, hc2] at hget; cases hget
        unfold checkSourcesWf
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          decide_eq_true hpiNd, decide_eq_true hqNd]
        exact ⟨⟨⟨rfl, rfl⟩, hdisj⟩, hdrvDisj⟩
  unfold checkElabWf
  rw [hpiOk, hpoOk, hflOk, hdrvOk, hSrc, hTopo]; rfl

/-! ### Private Monadic `RevAig ↔ Aig` Lockstep Simulation Combinators -/

private def ExceptToAig {α : Type}
    (rm : Except String (RevAig × α)) (am : Except String (Aig × α)) : Prop :=
  ∀ (r' : RevAig) (v : α), rm = .ok (r', v) →
    r'.gatesRev.length = r'.nGates ∧ am = .ok (r'.toAig, v)

private theorem except_pure_toAig {α : Type} {r : RevAig} {v : α}
    (hl : r.gatesRev.length = r.nGates) :
    ExceptToAig (.ok (r, v)) (.ok (r.toAig, v)) := by
  rintro _ _ ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩

private theorem except_bind_toAig {α β : Type}
    {rm : Except String (RevAig × α)} {am : Except String (Aig × α)}
    {rk : RevAig × α → Except String (RevAig × β)}
    {ak : Aig × α → Except String (Aig × β)}
    (h1 : ExceptToAig rm am)
    (h2 : ∀ {r1 : RevAig} {v : α}, r1.gatesRev.length = r1.nGates →
      ExceptToAig (rk (r1, v)) (ak (r1.toAig, v))) :
    ExceptToAig (rm >>= rk) (am >>= ak) := by
  intro r' out h
  cases hrm : rm with
  | error _ => rw [hrm] at h; cases h
  | ok p =>
    rcases p with ⟨r1, v⟩
    rw [hrm] at h
    obtain ⟨hl1, ham⟩ := h1 r1 v hrm
    rw [ham]; exact h2 hl1 r' out h

private def OptToAig {α : Type}
    (rm : Option (RevAig × α)) (am : Option (Aig × α)) : Prop :=
  ∀ (r' : RevAig) (v : α), rm = some (r', v) →
    r'.gatesRev.length = r'.nGates ∧ am = some (r'.toAig, v)

private theorem option_pure_toAig {α : Type} {r : RevAig} {v : α}
    (hl : r.gatesRev.length = r.nGates) :
    OptToAig (some (r, v)) (some (r.toAig, v)) := by
  rintro _ _ ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩

@[elab_as_elim]
private theorem option_bind_toAig {α : Type}
    {rm : Option (RevAig × α)} {am : Option (Aig × α)}
    {P : Option (RevAig × α) → Option (Aig × α) → Prop}
    (h1 : OptToAig rm am)
    (h0 : ∀ x, P none x)
    (h2 : ∀ (r1 : RevAig) (v : α), r1.gatesRev.length = r1.nGates →
      P (some (r1, v)) (some (r1.toAig, v))) :
    P rm am := by
  cases hrm : rm with
  | none => exact h0 am
  | some p =>
    obtain ⟨hl1, ham⟩ := h1 p.1 p.2 hrm
    rw [ham]; exact h2 p.1 p.2 hl1

private theorem option_map_toAig {α β : Type}
    {rm : Option (RevAig × α)} {am : Option (Aig × α)} (f : α → β)
    (h1 : OptToAig rm am) :
    OptToAig (rm.map fun p => (p.1, f p.2)) (am.map fun p => (p.1, f p.2)) := by
  intro r' out h
  cases hrm : rm with
  | none => rw [hrm] at h; cases h
  | some p =>
    rcases p with ⟨r1, v⟩
    rw [hrm] at h
    rcases Option.some.inj h with ⟨rfl, rfl⟩
    obtain ⟨hl1, ham⟩ := h1 r1 v hrm
    rw [ham]; exact ⟨hl1, rfl⟩

private theorem revOfAig_map_toAig {α : Type} (am : Option (Aig × α)) :
    OptToAig (am.map fun p => (RevAig.ofAig p.1, p.2)) am := by
  intro r' out h
  cases ham : am with
  | none => rw [ham] at h; cases h
  | some p =>
    rcases p with ⟨g1, v⟩
    rw [ham] at h
    rcases Option.some.inj h with ⟨rfl, rfl⟩
    obtain ⟨hl1, ht1⟩ := RevAig.ofAig_props g1
    rw [ht1]; exact ⟨hl1, rfl⟩

/-! ### `fastLowerElabToAig_eq` Lockstep Simulation -/

private theorem except_ite_toAig {c : Bool} {r : RevAig} {x : UInt32}
    {rk : Except String (RevAig × UInt32)} {ak : Except String (Aig × UInt32)}
    (hl : r.gatesRev.length = r.nGates) (hk : ExceptToAig rk ak) :
    ExceptToAig (if c = true then .ok (r, x) else rk)
      (if c = true then .ok (r.toAig, x) else ak) := by
  cases c with
  | true =>
    simp only [↓reduceIte]; exact except_pure_toAig hl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; exact hk

private theorem revEmitAnd_toAig {r : RevAig} (lhs rhs : UInt32)
    (hlen : r.gatesRev.length = r.nGates) :
    ExceptToAig (revEmitAnd r lhs rhs) (emitAnd r.toAig lhs rhs) := by
  have hsz : r.toAig.nodes.size = r.nGates := by
    dsimp only [RevAig.toAig]; rw [List.size_toArray, List.length_reverse, hlen]
  unfold revEmitAnd emitAnd
  rw [show r.toAig.A = r.nPi from rfl, hsz]
  refine except_ite_toAig hlen (except_ite_toAig hlen (except_ite_toAig hlen
    (except_ite_toAig hlen (except_ite_toAig hlen ?_))))
  intro r' out h
  by_cases hcap : 2 * (r.nPi + 1 + r.nGates) < 4294967296
  · simp only [hcap, ↓reduceIte] at h ⊢
    rcases Except.ok.inj h with ⟨rfl, rfl⟩
    refine ⟨by rw [List.length_cons, hlen], ?_⟩
    dsimp only [RevAig.toAig, Aig.pushNode]
    rw [List.size_toArray, List.length_reverse, hlen]
    congr 1; congr 1; congr 1
    apply Array.toList_inj.mp
    rw [List.toList_toArray, Array.toList_push, List.toList_toArray, List.reverse_cons]
  · simp only [hcap, ↓reduceIte] at h; cases h

private theorem revEmitOr_toAig {r : RevAig} (a b : UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    ExceptToAig (revEmitOr r a b) (emitOr r.toAig a b) :=
  except_bind_toAig (revEmitAnd_toAig _ _ hl) fun hl1 => except_pure_toAig hl1

private theorem revEmitXor_toAig {r : RevAig} (a b : UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    ExceptToAig (revEmitXor r a b) (emitXor r.toAig a b) :=
  except_bind_toAig (revEmitAnd_toAig _ _ hl) fun hl1 =>
  except_bind_toAig (revEmitAnd_toAig _ _ hl1) fun hl2 =>
  revEmitAnd_toAig _ _ hl2

private theorem revEmitIte_toAig {r : RevAig} (c t f : UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    ExceptToAig (revEmitIte r c t f) (emitIte r.toAig c t f) :=
  except_bind_toAig (revEmitAnd_toAig _ _ hl) fun hl1 =>
  except_bind_toAig (revEmitAnd_toAig _ _ hl1) fun hl2 =>
  revEmitOr_toAig _ _ hl2

private theorem insertPairsRight_get (numNets : Nat) (hbd : numNets < u32Bound)
    (ps : List (Nat × UInt32)) (t : RadixTree UInt32) (id : Nat) (hid : id < numNets) :
    (insertPairsRight numNets ps t).get? id =
      match ps.find? (fun p => p.1 == id) with
      | some p => some p.2
      | none => t.get? id := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    dsimp only [insertPairsRight]
    by_cases hkid : k = id
    · subst hkid
      simp only [hid, ↓reduceIte]
      rw [List.find?_cons_of_pos (p := fun p : Nat × UInt32 => p.1 == k) (beq_self_eq_true k)]
      exact radixGet_insert_same _ v (Nat.lt_trans hid hbd)
    · rw [List.find?_cons_of_neg (p := fun p : Nat × UInt32 => p.1 == id)
        (Bool.eq_false_iff.mp (beq_false_of_ne hkid))]
      by_cases hk : k < numNets
      · simp only [hk, ↓reduceIte]
        rw [radixGet_insert_ne _ v (Nat.lt_trans hk hbd) (Nat.lt_trans hid hbd) hkid, ih]
      · simp only [hk, ↓reduceIte]; exact ih

private theorem list_find_map_eq {α : Type} (xs : List α) (key : α → Nat) (val : α → UInt32)
    (id : Nat) :
    (xs.map fun x => (key x, val x)).find? (fun p => p.1 == id) =
      (xs.find? fun x => key x == id).map fun x => (key x, val x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (key x == id) with
    | true =>
      rw [List.map_cons,
        List.find?_cons_of_pos (p := fun p : Nat × UInt32 => p.1 == id) h,
        List.find?_cons_of_pos (p := fun x => key x == id) h]; rfl
    | false =>
      have hf := Bool.eq_false_iff.mp h
      rw [List.map_cons,
        List.find?_cons_of_neg (p := fun p : Nat × UInt32 => p.1 == id) hf,
        List.find?_cons_of_neg (p := fun x => key x == id) hf, ih]

private theorem initLitTree_matches (nl : ElabNetlist) (hbd : nl.numNets < u32Bound) :
    LitTreeMatches nl.numNets (initLitTree nl) (initLitMap nl) := by
  refine ⟨by unfold initLitMap; exact Array.size_ofFn, fun id => ?_⟩
  unfold treeGetLit
  by_cases hid : id < nl.numNets
  · simp only [hid, ↓reduceIte]
    have hsz : id < (initLitMap nl).size := by unfold initLitMap; rw [Array.size_ofFn]; exact hid
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
    simp only [initLitTree, initLitMap, Array.getElem_ofFn,
      insertPairsRight_get nl.numNets hbd _ _ id hid, list_find_map_eq]
    cases (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
    | some _ => rfl
    | none =>
      cases (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
      | none => rfl
      | some _ => rfl
  · simp only [hid, ↓reduceIte]
    have hge : (initLitMap nl).size ≤ id := by
      unfold initLitMap; rw [Array.size_ofFn]; exact Nat.le_of_not_lt hid
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]; rfl

private theorem revLowerNetSig_eq {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) (s : NetSig) :
    revLowerNetSig numNets t s = lowerNetSig lm s := by
  cases s with
  | const b => cases b <;> rfl
  | net id => exact hm.2 id

private theorem revLowerCombExpr_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) (e : CombNetExpr) {r : RevAig}
    (hl : r.gatesRev.length = r.nGates) :
    ExceptToAig (revLowerCombExpr numNets r t e) (lowerCombExpr r.toAig lm e) := by
  induction e generalizing r with
  | const b => cases b <;> exact except_pure_toAig hl
  | net id =>
    dsimp only [revLowerCombExpr, lowerCombExpr]; rw [hm.2 id]; exact except_pure_toAig hl
  | not e ih => exact except_bind_toAig (ih hl) fun hl1 => except_pure_toAig hl1
  | and a b iha ihb =>
    exact except_bind_toAig (iha hl) fun hl1 =>
      except_bind_toAig (ihb hl1) fun hl2 => revEmitAnd_toAig _ _ hl2
  | or a b iha ihb =>
    exact except_bind_toAig (iha hl) fun hl1 =>
      except_bind_toAig (ihb hl1) fun hl2 => revEmitOr_toAig _ _ hl2
  | xor a b iha ihb =>
    exact except_bind_toAig (iha hl) fun hl1 =>
      except_bind_toAig (ihb hl1) fun hl2 => revEmitXor_toAig _ _ hl2
  | ite c a b ihc iha ihb =>
    exact except_bind_toAig (ihc hl) fun hl1 =>
      except_bind_toAig (iha hl1) fun hl2 =>
      except_bind_toAig (ihb hl2) fun hl3 => revEmitIte_toAig _ _ _ hl3

private theorem litTreeMatches_set {numNets : Nat} (hbd : numNets < u32Bound)
    {t : RadixTree UInt32} {lm : Array UInt32} (hm : LitTreeMatches numNets t lm)
    (outId : Nat) (lit : UInt32) :
    LitTreeMatches numNets (if outId < numNets then t.insert outId lit else t)
      (if hlt : outId < lm.size then lm.set outId lit hlt else lm) := by
  by_cases hlt : outId < numNets
  · have hltLm : outId < lm.size := hm.1 ▸ hlt
    refine ⟨by simp only [hltLm, ↓reduceDIte, Array.size_set]; exact hm.1, fun id => ?_⟩
    simp only [hlt, hltLm, ↓reduceIte, ↓reduceDIte, treeGetLit]
    by_cases hid : id < numNets
    · simp only [hid, ↓reduceIte]
      have hidLm : id < (lm.set outId lit hltLm).size := by rw [Array.size_set, hm.1]; exact hid
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidLm, Option.getD_some]
      by_cases heq : id = outId
      · subst heq
        rw [radixGet_insert_same t lit (Nat.lt_trans hid hbd), Option.getD_some,
          Array.getElem_set_self]
      · rw [radixGet_insert_ne t lit (Nat.lt_trans hlt hbd) (Nat.lt_trans hid hbd) (Ne.symm heq),
          Array.getElem_set_ne hltLm (hm.1 ▸ hid) (Ne.symm heq)]
        have hprev := hm.2 id; simp only [treeGetLit, hid, ↓reduceIte] at hprev
        rw [hprev, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hm.1 ▸ hid)]; rfl
    · simp only [hid, ↓reduceIte]
      have hge : (lm.set outId lit hltLm).size ≤ id := by
        rw [Array.size_set, hm.1]; exact Nat.le_of_not_lt hid
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]; rfl
  · have hltLm : ¬ (outId < lm.size) := hm.1 ▸ hlt
    simp only [hlt, hltLm, ↓reduceIte, ↓reduceDIte]
    exact hm

private theorem revLowerDrivers_toAig (numNets : Nat) (hbd : numNets < u32Bound)
    (ds : List CombNetDriver) {r r' : RevAig} {t t' : RadixTree UInt32} {lm : Array UInt32}
    (hl : r.gatesRev.length = r.nGates) (hm : LitTreeMatches numNets t lm)
    (h : revLowerDrivers numNets r t ds = .ok (r', t')) :
    ∃ lm', r'.gatesRev.length = r'.nGates ∧ LitTreeMatches numNets t' lm' ∧
      lowerDrivers r.toAig lm ds = .ok (r'.toAig, lm') := by
  induction ds generalizing r t lm with
  | nil => rcases Except.ok.inj h with ⟨rfl, rfl⟩; exact ⟨lm, hl, hm, rfl⟩
  | cons d ds ih =>
    dsimp only [revLowerDrivers] at h; dsimp only [lowerDrivers]
    cases h1 : revLowerCombExpr numNets r t d.expr with
    | error _ => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h; dsimp only [bind, Except.bind] at h
      obtain ⟨hl1, he1⟩ := revLowerCombExpr_toAig hm d.expr hl p1.1 p1.2 h1
      obtain ⟨lm', hl', hm', hrec⟩ := ih hl1 (litTreeMatches_set hbd hm d.outId p1.2) h
      rw [he1]; exact ⟨lm', hl', hm', hrec⟩

private theorem revLowerEnable_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) {r : RevAig} (e : ElabEnable)
    (hl : r.gatesRev.length = r.nGates) :
    ExceptToAig (revLowerEnable numNets r t e) (lowerEnable r.toAig lm e) := by
  dsimp only [revLowerEnable, lowerEnable]
  rw [revLowerNetSig_eq hm]
  cases e.teSig? with
  | none => exact except_pure_toAig hl
  | some _ => dsimp only; rw [revLowerNetSig_eq hm]; exact revEmitOr_toAig _ _ hl

private theorem revLowerEnableList_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) (es : List ElabEnable) {r : RevAig}
    (hl : r.gatesRev.length = r.nGates) :
    ExceptToAig (revLowerEnableList numNets r t es) (lowerEnableList r.toAig lm es) := by
  induction es generalizing r with
  | nil => exact except_pure_toAig hl
  | cons e es ih =>
    exact except_bind_toAig (revLowerEnable_toAig hm e hl) fun hl1 =>
      except_bind_toAig (ih hl1) fun hl2 => revEmitAnd_toAig _ _ hl2

private theorem revSigActiveLit_eq {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) (sig? : Option NetSig) (active : Bool) :
    revSigActiveLit numNets t sig? active = sigActiveLit lm sig? active := by
  cases sig? with
  | none => rfl
  | some s => dsimp only [revSigActiveLit, sigActiveLit]; rw [revLowerNetSig_eq hm s]

private theorem revEmitOptOverride_toAig (kind target : ResetKind) {r : RevAig}
    (condLit valLit fallLit : UInt32) (hl : r.gatesRev.length = r.nGates) :
    ExceptToAig (revEmitOptOverride kind target r condLit valLit fallLit)
                (emitOptOverride kind target r.toAig condLit valLit fallLit) := by
  unfold revEmitOptOverride emitOptOverride
  cases (kind == target) with
  | true => simp only [↓reduceIte]; exact revEmitIte_toAig _ _ _ hl
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact except_pure_toAig hl

private theorem revLowerFlopNext_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) {r : RevAig} (f : ElabFlop)
    (hl : r.gatesRev.length = r.nGates) :
    ExceptToAig (revLowerFlopNext numNets r t f) (lowerFlopNext r.toAig lm f) := by
  dsimp only [revLowerFlopNext, lowerFlopNext]
  rw [hm.2 f.qId, revLowerNetSig_eq hm, revSigActiveLit_eq hm, revSigActiveLit_eq hm]
  exact
    except_bind_toAig (revLowerEnableList_toAig hm f.enConds hl) fun hl1 =>
    except_bind_toAig (revEmitOptOverride_toAig _ _ _ _ _ hl1) fun hl2 =>
    except_bind_toAig (revEmitOptOverride_toAig _ _ _ _ _ hl2) fun hl3 =>
    except_bind_toAig (revEmitIte_toAig _ _ _ hl3) fun hl4 =>
    except_bind_toAig (revEmitOptOverride_toAig _ _ _ _ _ hl4) fun hl5 =>
    revEmitOptOverride_toAig _ _ _ _ _ hl5

private theorem push_rev_toArray (accRev : List UInt32) (x : UInt32) :
    accRev.reverse.toArray.push x = (x :: accRev).reverse.toArray := by
  apply Array.toList_inj.mp
  rw [Array.toList_push, List.toList_toArray, List.toList_toArray, List.reverse_cons]

private theorem revLowerFlopsAux_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) (fs : List ElabFlop) {r r' : RevAig}
    {accRev outRev : List UInt32} (hl : r.gatesRev.length = r.nGates)
    (h : revLowerFlopsAux numNets r t accRev fs = .ok (r', outRev)) :
    r'.gatesRev.length = r'.nGates ∧
      lowerFlopsAux r.toAig lm accRev.reverse.toArray fs =
        .ok (r'.toAig, outRev.reverse.toArray) := by
  induction fs generalizing r accRev with
  | nil => rcases Except.ok.inj h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | cons f fs ih =>
    dsimp only [revLowerFlopsAux] at h; dsimp only [lowerFlopsAux]
    cases h1 : revLowerFlopNext numNets r t f with
    | error _ => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h; dsimp only [bind, Except.bind] at h
      obtain ⟨hl1, he1⟩ := revLowerFlopNext_toAig hm f hl p1.1 p1.2 h1
      obtain ⟨hl2, he2⟩ := ih hl1 h
      rw [he1]; dsimp only [bind, Except.bind]; rw [push_rev_toArray]
      exact ⟨hl2, he2⟩

theorem fastLowerElabToAig_eq {nl : ElabNetlist} (hbd : nl.numNets < u32Bound)
    {res : Aig × Array UInt32 × Array UInt32}
    (h : fastLowerElabToAig nl = .ok res) :
    lowerElabToAig nl = .ok res := by
  unfold fastLowerElabToAig at h; unfold lowerElabToAig
  cases hcap : (!(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296)) with
  | true => simp only [hcap, ↓reduceIte] at h; cases h
  | false =>
    simp only [hcap, Bool.false_eq_true, ↓reduceIte] at h ⊢
    let r0 : RevAig := { nPi := nl.piIds.size + nl.flops.size, nGates := 0, gatesRev := [] }
    cases h1 : revLowerDrivers nl.numNets r0 (initLitTree nl) nl.drivers with
    | error _ => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h; dsimp only [bind, Except.bind] at h
      obtain ⟨lm1, hl1, hm1, he1⟩ :=
        revLowerDrivers_toAig nl.numNets hbd nl.drivers rfl (initLitTree_matches nl hbd) h1
      cases h2 : revLowerFlopsAux nl.numNets p1.1 p1.2 [] nl.flops.toList with
      | error _ => rw [h2] at h; cases h
      | ok p2 =>
        rw [h2] at h; dsimp only [bind, Except.bind] at h
        have hEq := Except.ok.inj h
        obtain ⟨_, he2⟩ := revLowerFlopsAux_toAig hm1 nl.flops.toList hl1 h2
        have h0 : r0.toAig = ({ A := nl.piIds.size + nl.flops.size, nodes := #[] } : Aig) := rfl
        rw [h0] at he1; rw [he1]; dsimp only [bind, Except.bind]
        rw [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he2
        rw [he2]; dsimp only [bind, Except.bind]
        rw [← hEq]; congr 1; congr 1; congr 1
        apply Array.toList_inj.mp
        rw [List.toList_toArray, Array.toList_map]
        exact List.map_congr_left fun s _ => (revLowerNetSig_eq hm1 s).symm

/-! ### `fastRevCompileWordToAigSeq_eq` & `fastRevCompileWordToAig19_eq` Lockstep Simulation -/

private theorem optToAig_none {α : Type} {am : Option (Aig × α)} : OptToAig none am :=
  fun _ _ h => by cases h

local macro "opt_bind" h:term " with " r:term:max v:term:max hl:term:max : tactic =>
  `(tactic| (
    refine option_bind_toAig $h (fun _ => optToAig_none) fun $r $v $hl => ?_
    dsimp only))

private theorem revMkAndChecked_sim {r : RevAig} (a b : UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revMkAndChecked r a b) (mkAndChecked r.toAig a b) :=
  fun _ _ h => revMkAndChecked_toAig hl h

private theorem revMkOrChecked_toAig {r : RevAig} (a b : UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revMkOrChecked r a b) (mkOrChecked r.toAig a b) := by
  unfold revMkOrChecked mkOrChecked
  opt_bind (revMkAndChecked_sim (a ^^^ 1) (b ^^^ 1) hl) with _ _ hl1
  exact option_pure_toAig hl1

private theorem revMkXorChecked_toAig {r : RevAig} (a b : UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revMkXorChecked r a b) (mkXorChecked r.toAig a b) := by
  unfold revMkXorChecked mkXorChecked
  opt_bind (revMkAndChecked_sim a b hl) with _ p1 hl1
  opt_bind (revMkAndChecked_sim (a ^^^ 1) (b ^^^ 1) hl1) with _ p2 hl2
  exact revMkAndChecked_sim (p1 ^^^ 1) (p2 ^^^ 1) hl2

private theorem revMkBeqChecked_toAig {r : RevAig} (a b : UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revMkBeqChecked r a b) (mkBeqChecked r.toAig a b) := by
  unfold revMkBeqChecked mkBeqChecked
  opt_bind (revMkXorChecked_toAig a b hl) with _ _ hl1
  exact option_pure_toAig hl1

private theorem revMkIteChecked_toAig {r : RevAig} (c t f : UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revMkIteChecked r c t f) (mkIteChecked r.toAig c t f) := by
  unfold revMkIteChecked mkIteChecked
  opt_bind (revMkAndChecked_sim c t hl) with _ p1 hl1
  opt_bind (revMkAndChecked_sim (c ^^^ 1) f hl1) with _ p2 hl2
  exact revMkOrChecked_toAig p1 p2 hl2

private theorem peel_drop_eq (arr : Array UInt32) (idx : Nat) :
    peelHead (arr.toList.drop idx) = (arr.getD idx 0, arr.toList.drop (idx + 1)) := by
  by_cases h : idx < arr.size
  · have hlen : idx < arr.toList.length := Array.length_toList ▸ h
    rw [List.drop_eq_getElem_cons hlen]
    dsimp only [peelHead]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some,
      Array.getElem_toList]
  · have hge : arr.size ≤ idx := Nat.le_of_not_lt h
    have hgeL : arr.toList.length ≤ idx := Array.length_toList ▸ hge
    rw [List.drop_eq_nil_of_le hgeL,
      List.drop_eq_nil_of_le (Nat.le_trans hgeL (Nat.le_succ idx))]
    dsimp only [peelHead]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge, Option.getD_none]

private theorem revBlastZipWithGo_toAig
    {rStep : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32)}
    {aStep : Aig → UInt32 → UInt32 → Option (Aig × UInt32)}
    (hStep : ∀ {r : RevAig} (a b : UInt32), r.gatesRev.length = r.nGates →
      OptToAig (rStep r a b) (aStep r.toAig a b))
    (lhs rhs : Array UInt32) (rem idx : Nat) {r : RevAig} (accRev : List UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revBlastZipWithGo rStep rem (lhs.toList.drop idx) (rhs.toList.drop idx) r accRev)
             (blastZipWithGo aStep lhs rhs rem idx r.toAig accRev.reverse.toArray) := by
  induction rem generalizing idx r accRev with
  | zero => exact option_pure_toAig hl
  | succ rem ih =>
    intro r' out h
    dsimp only [revBlastZipWithGo] at h; dsimp only [blastZipWithGo]
    rw [peel_drop_eq lhs idx, peel_drop_eq rhs idx] at h; dsimp only at h
    cases h1 : rStep r (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h
      obtain ⟨hl1, he1⟩ := hStep _ _ hl p1.1 p1.2 h1
      rw [he1]; dsimp only
      rw [push_rev_toArray]
      exact ih (idx + 1) (p1.2 :: accRev) hl1 r' out h

private theorem revBlastFullAdder_toAig {r : RevAig} (a b cin : UInt32)
    (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revBlastFullAdder r a b cin) (blastFullAdder r.toAig a b cin) := by
  unfold revBlastFullAdder blastFullAdder
  opt_bind (revMkXorChecked_toAig a b hl) with _ axb hl1
  opt_bind (revMkXorChecked_toAig axb cin hl1) with _ _ hl2
  opt_bind (revMkAndChecked_sim a b hl2) with _ ab hl3
  opt_bind (revMkAndChecked_sim axb cin hl3) with _ axbCin hl4
  opt_bind (revMkOrChecked_toAig ab axbCin hl4) with _ _ hl5
  exact option_pure_toAig hl5

private theorem revBlastAddCarryGo_toAig (lhs rhs : Array UInt32) (rem idx : Nat) {r : RevAig}
    (carry : UInt32) (accRev : List UInt32) (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revBlastAddCarryGo rem (lhs.toList.drop idx) (rhs.toList.drop idx) r carry accRev)
             (blastAddCarryGo lhs rhs rem idx r.toAig carry accRev.reverse.toArray) := by
  induction rem generalizing idx r carry accRev with
  | zero => exact option_pure_toAig hl
  | succ rem ih =>
    intro r' out h
    dsimp only [revBlastAddCarryGo] at h; dsimp only [blastAddCarryGo]
    rw [peel_drop_eq lhs idx, peel_drop_eq rhs idx] at h; dsimp only at h
    cases h1 : revBlastFullAdder r (lhs.getD idx 0) (rhs.getD idx 0) carry with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h
      obtain ⟨hl1, he1⟩ := revBlastFullAdder_toAig _ _ _ hl p1.1 p1.2 h1
      rw [he1]; dsimp only
      rw [push_rev_toArray]
      exact ih (idx + 1) p1.2.2 (p1.2.1 :: accRev) hl1 r' out h

private theorem revBlastEqGo_toAig (lhs rhs : Array UInt32) (rem idx : Nat) {r : RevAig}
    (acc : UInt32) (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revBlastEqGo rem (lhs.toList.drop idx) (rhs.toList.drop idx) r acc)
             (blastEqGo lhs rhs rem idx r.toAig acc) := by
  induction rem generalizing idx r acc with
  | zero => exact option_pure_toAig hl
  | succ rem ih =>
    dsimp only [revBlastEqGo, blastEqGo]
    rw [peel_drop_eq lhs idx, peel_drop_eq rhs idx]; dsimp only
    opt_bind (revMkBeqChecked_toAig (lhs.getD idx 0) (rhs.getD idx 0) hl) with _ eqBit hl1
    opt_bind (revMkAndChecked_sim acc eqBit hl1) with _ acc' hl2
    exact ih (idx + 1) acc' hl2

private theorem blastAddVec_eq_map (g : Aig) (w : Nat) (la lb : Array UInt32) :
    blastAddVec g w la lb = (blastAddCarryGo la lb w 0 g 0 #[]).map fun p => (p.1, p.2.1) := by
  unfold blastAddVec; cases blastAddCarryGo la lb w 0 g 0 #[] <;> rfl

private theorem blastSubVec_eq_map (g : Aig) (w : Nat) (la lb : Array UInt32) :
    blastSubVec g w la lb =
      (blastAddCarryGo la (blastNotVec w lb) w 0 g 1 #[]).map fun p => (p.1, p.2.1) := by
  unfold blastSubVec blastSubBorrow; cases blastAddCarryGo la (blastNotVec w lb) w 0 g 1 #[] <;> rfl

private theorem blastUltVec_map_eq (g : Aig) (w : Nat) (la lb : Array UInt32) :
    (blastUltVec g w la lb).map (fun (g1, bit) => (g1, bitToVec1 bit)) =
      (blastAddCarryGo la (blastNotVec w lb) w 0 g 1 #[]).map
        fun p => (p.1, bitToVec1 (p.2.2 ^^^ 1)) := by
  unfold blastUltVec blastSubBorrow; cases blastAddCarryGo la (blastNotVec w lb) w 0 g 1 #[] <;> rfl

private theorem revZip_sim {rStep : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32)}
    {aStep : Aig → UInt32 → UInt32 → Option (Aig × UInt32)}
    (hStep : ∀ {r : RevAig} (a b : UInt32), r.gatesRev.length = r.nGates →
      OptToAig (rStep r a b) (aStep r.toAig a b))
    (la lb : Array UInt32) (w : Nat) {r : RevAig} (hl : r.gatesRev.length = r.nGates) :
    OptToAig (revBlastZipWithGo rStep w la.toList lb.toList r [])
             (blastZipWithGo aStep la lb w 0 r.toAig #[]) := by
  have h := revBlastZipWithGo_toAig hStep la lb w 0 [] hl
  rwa [List.drop_zero, List.drop_zero, show ([] : List UInt32).reverse.toArray = #[] from rfl] at h

private theorem revAdd_map_sim {β : Type} (f : Array UInt32 × UInt32 → β)
    (la lb : Array UInt32) (w : Nat) {r : RevAig} (c : UInt32) (hl : r.gatesRev.length = r.nGates) :
    OptToAig ((revBlastAddCarryGo w la.toList lb.toList r c []).map fun p => (p.1, f p.2))
             ((blastAddCarryGo la lb w 0 r.toAig c #[]).map fun p => (p.1, f p.2)) := by
  have h := option_map_toAig f (revBlastAddCarryGo_toAig la lb w 0 c [] hl)
  rwa [List.drop_zero, List.drop_zero, show ([] : List UInt32).reverse.toArray = #[] from rfl] at h

private theorem fastRevCompileWordOp_toAig {slot : Nat} {t : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound)
    {r : RevAig} (op : WordOp) (hl : r.gatesRev.length = r.nGates) :
    OptToAig (fastRevCompileWordOp slot r t op) (compileWordOp r.toAig env op) := by
  have hlk := fun w idx => fastLookupLitVecBounded_eq hm hslot hbd w idx
  cases op <;> dsimp only [fastRevCompileWordOp, compileWordOp]
  case const => exact option_pure_toAig hl
  case not | extract | zext | sext | rep =>
    rw [hlk]; exact option_pure_toAig hl
  case concat =>
    rw [hlk, hlk]; exact option_pure_toAig hl
  case and =>
    rw [hlk, hlk, blastAndVec]; exact revZip_sim revMkAndChecked_sim _ _ _ hl
  case or =>
    rw [hlk, hlk, blastOrVec]; exact revZip_sim revMkOrChecked_toAig _ _ _ hl
  case xor =>
    rw [hlk, hlk, blastXorVec]; exact revZip_sim revMkXorChecked_toAig _ _ _ hl
  case add =>
    rw [hlk, hlk, blastAddVec_eq_map]; exact revAdd_map_sim Prod.fst _ _ _ 0 hl
  case sub =>
    rw [hlk, hlk, blastSubVec_eq_map]; exact revAdd_map_sim Prod.fst _ _ _ 1 hl
  case mul | shl | lshr | ashr =>
    rw [hlk, hlk]; exact revOfAig_map_toAig _
  case eq w a b =>
    rw [hlk, hlk, blastEqVec]
    have h := option_map_toAig bitToVec1
      (revBlastEqGo_toAig (lookupLitVec env w a) (lookupLitVec env w b) w 0 1 hl)
    rwa [List.drop_zero, List.drop_zero] at h
  case ult =>
    rw [hlk, hlk, blastUltVec_map_eq]
    exact revAdd_map_sim (fun p => bitToVec1 (p.2 ^^^ 1)) _ _ _ 1 hl
  case slt w a b =>
    cases w with
    | zero => dsimp only [blastSltVec]; exact option_pure_toAig hl
    | succ k =>
      dsimp only [blastSltVec]
      rw [beq_false_of_ne (Nat.succ_ne_zero k)]
      simp only [Bool.false_eq_true, ↓reduceIte, blastUltVec_map_eq, hlk]
      exact revAdd_map_sim (fun p => bitToVec1 (p.2 ^^^ 1)) _ _ _ 1 hl
  case ite w c tIdx fIdx =>
    have hcond : (peelHead (lookupLitVec env 1 c).toList).1 = (lookupLitVec env 1 c).getD 0 0 := by
      have hp := congrArg Prod.fst (peel_drop_eq (lookupLitVec env 1 c) 0)
      rwa [List.drop_zero] at hp
    rw [hlk, hlk, hlk, hcond, blastMuxVec]
    exact revZip_sim
      (aStep := fun gCur a b => mkIteChecked gCur ((lookupLitVec env 1 c).getD 0 0) a b)
      (fun a b hr => revMkIteChecked_toAig _ a b hr) _ _ _ hl

private theorem fastRevCompileWordRange_toAig (ops : List WordOp) {slot slot' : Nat}
    {r r' : RevAig} {t t' : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)}
    (hl : r.gatesRev.length = r.nGates) (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size + ops.length ≤ u32Bound)
    (h : fastRevCompileWordRange ops slot r t = some (slot', r', t')) :
    ∃ env',
      r'.gatesRev.length = r'.nGates ∧
      slot' = env'.size ∧
      env'.size ≤ u32Bound ∧
      TreeMatchesEnv t' env' ∧
      compileWordRange ops r.toAig env = some (r'.toAig, env') := by
  induction ops generalizing slot r t env with
  | nil =>
    rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
    rw [List.length_nil, Nat.add_zero] at hbd
    exact ⟨env, hl, hslot, hbd, hm, rfl⟩
  | cons op rest ih =>
    dsimp only [fastRevCompileWordRange] at h; dsimp only [compileWordRange]
    rw [List.length_cons] at hbd
    have hlt : env.size < u32Bound :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos rest.length)) hbd
    cases h1 : fastRevCompileWordOp slot r t op with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h
      obtain ⟨hl1, he1⟩ := fastRevCompileWordOp_toAig hm hslot (Nat.le_of_lt hlt) op hl p1.1 p1.2 h1
      rw [he1]; dsimp only
      have hpush : TreeMatchesEnv (t.insert slot ⟨op.outWidth, p1.2⟩)
          (env.push ⟨op.outWidth, p1.2⟩) :=
        hslot ▸ treeMatchesEnv_push hm hlt ⟨op.outWidth, p1.2⟩
      have hbd' : (env.push ⟨op.outWidth, p1.2⟩).size + rest.length ≤ u32Bound := by
        rw [Array.size_push, Nat.add_assoc, Nat.add_comm 1 rest.length, ← Nat.add_assoc]; exact hbd
      exact ih hl1 hpush (by rw [Array.size_push, hslot]) hbd' h

private theorem revFlattenHVecLits_toArray {ws : List Nat} (lvs : HVec LitVec ws) :
    (revFlattenHVecLits lvs).toArray = flattenHVecLits lvs := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    rcases lvs with ⟨lv, rest⟩
    apply Array.toList_inj.mp
    dsimp only [revFlattenHVecLits, flattenHVecLits]
    rw [List.toList_toArray, Array.toList_append, ← ih rest, List.toList_toArray]

private theorem fastReadHVecLits_eq {slot : Nat} {t : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound) (slots : Array Nat)
    (ws : List Nat) (k : Nat) :
    fastReadHVecLits slot t slots ws k = readHVecLits env slots ws k := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    dsimp only [fastReadHVecLits, readHVecLits]
    rw [fastLookupLitVecBounded_eq hm hslot hbd, ih (k + 1)]

private theorem fastReadBadLits_toArray {slot : Nat} {t : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound) (badSlots : Array Nat) :
    (fastReadBadLits slot t badSlots.toList).toArray = readBadLits env badSlots := by
  apply Array.toList_inj.mp
  dsimp only [fastReadBadLits, readBadLits]
  rw [List.toList_toArray, Array.toList_map]
  refine List.map_congr_left fun s _ => ?_
  rw [fastLookupLitVecBounded_eq hm hslot hbd]
  have hp := congrArg Prod.fst (peel_drop_eq (lookupLitVec env 1 s) 0)
  rwa [List.drop_zero] at hp

private theorem fastRevCompileWordCore_toAig {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {slot' : Nat} {r' : RevAig}
    {t' : RadixTree (Σ w : Nat, LitVec w)}
    (h : fastRevCompileWordCore m = some (slot', r', t')) :
    ∃ env',
      r'.gatesRev.length = r'.nGates ∧
      slot' = env'.size ∧
      env'.size ≤ u32Bound ∧
      TreeMatchesEnv t' env' ∧
      compileWordCore m = some (r'.toAig, env') := by
  unfold fastRevCompileWordCore at h; unfold compileWordCore
  dsimp only at h ⊢
  cases hc : (Nat.ble (In.sum + Reg.sum + 1) aigerMaxM &&
      Nat.ble (In.length + Reg.length + m.stmts.size) u32Bound)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h
    rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hleAig', hleSlots'⟩
    have hleSlots : In.length + Reg.length + m.stmts.size ≤ u32Bound := Nat.ble_eq.mp hleSlots'
    simp only [hleAig', ↓reduceIte]
    have hInBd : (#[] : Array (Σ w, LitVec w)).size + In.length ≤ u32Bound := by
      rw [Array.size_empty, Nat.zero_add]
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hleSlots
    have hp1 := pushHVecTree_matches (allocHVec 1 In) .empty (#[] : Array (Σ w, LitVec w))
      treeMatchesEnv_empty hInBd
    dsimp only [Array.size_empty] at hp1
    let pIn := pushHVecTree (allocHVec 1 In) 0 .empty
    let envIn := pushHVec (allocHVec 1 In) (#[] : Array (Σ w, LitVec w))
    have hRegBd : envIn.size + Reg.length ≤ u32Bound := by
      rw [hp1.2.1, Nat.zero_add]
      exact Nat.le_trans (Nat.le_add_right _ _) hleSlots
    have hp2 := pushHVecTree_matches (allocHVec (1 + In.sum) Reg) pIn.2 envIn hp1.2.2 hRegBd
    rw [← hp1.1] at hp2
    have hStBd : (pushHVec (allocHVec (1 + In.sum) Reg) envIn).size + m.stmts.toList.length ≤
        u32Bound := by
      rw [hp2.2.1, hp1.1, hp1.2.1, Nat.zero_add, Array.length_toList]; exact hleSlots
    exact fastRevCompileWordRange_toAig m.stmts.toList
      (r := { nPi := In.sum + Reg.sum, nGates := 0, gatesRev := [] })
      rfl hp2.2.2 hp2.1 hStBd h

private theorem fastMkAigerSeq_eq {In Reg Out : List Nat} (m : WordModule In Reg Out)
    {slot' : Nat} {r' : RevAig} {t' : RadixTree (Σ w : Nat, LitVec w)}
    {env' : Array (Σ w : Nat, LitVec w)}
    (hl' : r'.gatesRev.length = r'.nGates) (hslot' : slot' = env'.size)
    (hbd' : env'.size ≤ u32Bound) (hm' : TreeMatchesEnv t' env') :
    fastMkAigerSeq m slot' r' t' = mkAigerSeqOfEnv m r'.toAig env' := by
  dsimp only [fastMkAigerSeq, mkAigerSeqOfEnv, RevAig.toAig]
  rw [List.size_toArray, List.length_reverse, hl',
    revFlattenHVecLits_toArray, revFlattenHVecLits_toArray,
    fastReadHVecLits_eq hm' hslot' hbd', fastReadHVecLits_eq hm' hslot' hbd']

theorem fastRevCompileWordToAigSeq_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {g : AigerSeq}
    (h : fastRevCompileWordToAigSeq m = some g) :
    compileWordToAigSeq m = some g := by
  unfold fastRevCompileWordToAigSeq at h; unfold compileWordToAigSeq
  cases hcore : fastRevCompileWordCore m with
  | none => rw [hcore] at h; cases h
  | some p =>
    rcases p with ⟨slot', r', t'⟩
    rw [hcore] at h; dsimp only at h; cases Option.some.inj h
    obtain ⟨env', hl', hslot', hbd', hm', heCore⟩ := fastRevCompileWordCore_toAig m hcore
    rw [heCore]; dsimp only [Option.map]
    exact congrArg some (fastMkAigerSeq_eq m hl' hslot' hbd' hm').symm

theorem fastRevCompileWordToAig19_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {h19 : Aiger19}
    (h : fastRevCompileWordToAig19 m = some h19) :
    compileWordToAig19 m = some h19 := by
  unfold fastRevCompileWordToAig19 at h; unfold compileWordToAig19
  cases hcore : fastRevCompileWordCore m with
  | none => rw [hcore] at h; cases h
  | some p =>
    rcases p with ⟨slot', r', t'⟩
    rw [hcore] at h; dsimp only at h
    have hEq := Option.some.inj h
    obtain ⟨env', hl', hslot', hbd', hm', heCore⟩ := fastRevCompileWordCore_toAig m hcore
    rw [heCore, ← hEq]; dsimp only [Option.map]
    rw [fastMkAigerSeq_eq m hl' hslot' hbd' hm', fastReadBadLits_toArray hm' hslot' hbd']

/-! ### Soundness of Single-Pass Destructuring Equality Checkers -/

theorem checkAigSeqEq_sound {opt : Option AigerSeq} {b : AigerSeq}
    (h : checkAigSeqEq opt b = true) : opt = some b := by
  cases opt with
  | none => cases h
  | some a =>
    cases a; cases b
    dsimp only [checkAigSeqEq] at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have h3 := (Bool.and_eq_true _ _).mp h2.1
    have h4 := (Bool.and_eq_true _ _).mp h3.1
    have h5 := (Bool.and_eq_true _ _).mp h4.1
    have h6 := (Bool.and_eq_true _ _).mp h5.1
    have h7 := (Bool.and_eq_true _ _).mp h6.1
    rw [beq_iff_eq.mp h7.1, beq_iff_eq.mp h7.2, beq_iff_eq.mp h6.2, beq_iff_eq.mp h5.2,
      Array.toList_inj.mp (beq_iff_eq.mp h4.2), Array.toList_inj.mp (beq_iff_eq.mp h3.2),
      Array.toList_inj.mp (beq_iff_eq.mp h2.2), Array.toList_inj.mp (beq_iff_eq.mp h1.2)]

theorem checkAig19Eq_sound {opt : Option Aiger19} {b : Aiger19}
    (h : checkAig19Eq opt b = true) : opt = some b := by
  cases opt with
  | none => cases h
  | some a =>
    cases a; cases b
    dsimp only [checkAig19Eq] at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have h3 := (Bool.and_eq_true _ _).mp h2.1
    have h4 := (Bool.and_eq_true _ _).mp h3.1
    have h5 := (Bool.and_eq_true _ _).mp h4.1
    rw [Option.some.inj (checkAigSeqEq_sound h5.1),
      Array.toList_inj.mp (beq_iff_eq.mp h5.2), Array.toList_inj.mp (beq_iff_eq.mp h4.2),
      beq_iff_eq.mp h3.2, Array.toList_inj.mp (beq_iff_eq.mp h2.2), beq_iff_eq.mp h1.2]

theorem checkLowerEq_sound {res : Except String (Aig × Array UInt32 × Array UInt32)}
    {aig : Aig} {nx ou : Array UInt32} (h : checkLowerEq res aig nx ou = true) :
    res = .ok (aig, nx, ou) := by
  cases res with
  | error _ => cases h
  | ok p =>
    rcases p with ⟨⟨_, _⟩, _, _⟩
    cases aig
    dsimp only [checkLowerEq] at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have h3 := (Bool.and_eq_true _ _).mp h2.1
    rw [beq_iff_eq.mp h3.1, Array.toList_inj.mp (beq_iff_eq.mp h3.2),
      Array.toList_inj.mp (beq_iff_eq.mp h2.2), Array.toList_inj.mp (beq_iff_eq.mp h1.2)]

theorem checkCecProbEq_sound {p q : CecProb} (h : checkCecProbEq p q = true) : p = q := by
  rcases p with ⟨⟨_, _⟩, _⟩; rcases q with ⟨⟨_, _⟩, _⟩
  dsimp only [checkCecProbEq] at h
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  rw [beq_iff_eq.mp h2.1, Array.toList_inj.mp (beq_iff_eq.mp h2.2), beq_iff_eq.mp h1.2]

theorem checkOptCecProbEq_sound {opt : Option CecProb} {q : CecProb}
    (h : checkOptCecProbEq opt q = true) : opt = some q := by
  cases opt with
  | none => cases h
  | some p => exact congrArg some (checkCecProbEq_sound h)

end

end LeanQbe.T.Examples.Quartz.Backend
