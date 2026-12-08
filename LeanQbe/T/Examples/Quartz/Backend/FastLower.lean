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
    match fastIsTopoGo ds with
    | none => none
    | some after =>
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
    match insertUniqueTree .empty nl.piIds.toList with
    | none => false
    | some piTree =>
      match insertUniqueTree piTree (nl.flops.toList.map (·.qId)) with
      | none => false
      | some srcTree =>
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

def revEmitOr (r : RevAig) (a b : UInt32) : Except String (RevAig × UInt32) := do
  let (r1, nand) ← revEmitAnd r (a ^^^ 1) (b ^^^ 1)
  .ok (r1, nand ^^^ 1)

def revEmitXor (r : RevAig) (a b : UInt32) : Except String (RevAig × UInt32) := do
  let (r1, nab) ← revEmitAnd r a b
  let (r2, nanb) ← revEmitAnd r1 (a ^^^ 1) (b ^^^ 1)
  revEmitAnd r2 (nab ^^^ 1) (nanb ^^^ 1)

def revEmitIte (r : RevAig) (c t f : UInt32) : Except String (RevAig × UInt32) := do
  let (r1, ct) ← revEmitAnd r c t
  let (r2, ncf) ← revEmitAnd r1 (c ^^^ 1) f
  revEmitOr r2 ct ncf

/-- Insert `(id ↦ lit)` for `id < numNets` from a list in reverse so earlier entries win. -/
def insertPairsRight (numNets : Nat) :
    List (Nat × UInt32) → RadixTree UInt32 → RadixTree UInt32
  | [], t => t
  | (id, lit) :: rest, t =>
    let t1 := insertPairsRight numNets rest t
    if id < numNets then t1.insert id lit else t1

/-- `O((nPi + nFlop) log N)` `RadixTree` mirror of `Cec.Netlist.initLitMap`. -/
def initLitTree (nl : ElabNetlist) : RadixTree UInt32 :=
  let piPairs := (List.finRange nl.piIds.size).map fun i =>
    (nl.piIds[i], UInt32.ofNat (2 * (i.val + 1)))
  let flPairs := (List.finRange nl.flops.size).map fun j =>
    (nl.flops[j].qId, UInt32.ofNat (2 * (nl.piIds.size + j.val + 1)))
  let tFl := insertPairsRight nl.numNets flPairs .empty
  insertPairsRight nl.numNets piPairs tFl

/-- Safe `RadixTree` lookup mirroring `litMap.getD id 0` (returns `0` for `id ≥ numNets`). -/
def treeGetLit (numNets : Nat) (t : RadixTree UInt32) (id : Nat) : UInt32 :=
  if id < numNets then (t.get? id).getD 0 else 0

/-- Matching relation between `RadixTree UInt32` and `Array UInt32` net literal maps. -/
def LitTreeMatches (numNets : Nat) (t : RadixTree UInt32) (lm : Array UInt32) : Prop :=
  lm.size = numNets ∧ ∀ id : Nat, treeGetLit numNets t id = lm.getD id 0

def revLowerNetSig (numNets : Nat) (t : RadixTree UInt32) : NetSig → UInt32
  | .const false => 0
  | .const true => 1
  | .net id => treeGetLit numNets t id

def revLowerCombExpr (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) :
    CombNetExpr → Except String (RevAig × UInt32)
  | .const false => .ok (r, 0)
  | .const true => .ok (r, 1)
  | .net id => .ok (r, treeGetLit numNets t id)
  | .not e => do
    let (r1, l) ← revLowerCombExpr numNets r t e
    .ok (r1, l ^^^ 1)
  | .and a b => do
    let (r1, la) ← revLowerCombExpr numNets r t a
    let (r2, lb) ← revLowerCombExpr numNets r1 t b
    revEmitAnd r2 la lb
  | .or a b => do
    let (r1, la) ← revLowerCombExpr numNets r t a
    let (r2, lb) ← revLowerCombExpr numNets r1 t b
    revEmitOr r2 la lb
  | .xor a b => do
    let (r1, la) ← revLowerCombExpr numNets r t a
    let (r2, lb) ← revLowerCombExpr numNets r1 t b
    revEmitXor r2 la lb
  | .ite c a b => do
    let (r1, lc) ← revLowerCombExpr numNets r t c
    let (r2, la) ← revLowerCombExpr numNets r1 t a
    let (r3, lb) ← revLowerCombExpr numNets r2 t b
    revEmitIte r3 lc la lb

def revLowerDrivers (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) :
    List CombNetDriver → Except String (RevAig × RadixTree UInt32)
  | [] => .ok (r, t)
  | d :: ds => do
    let (r1, outLit) ← revLowerCombExpr numNets r t d.expr
    let t1 := if d.outId < numNets then t.insert d.outId outLit else t
    revLowerDrivers numNets r1 t1 ds

def revLowerEnable (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) (e : ElabEnable) :
    Except String (RevAig × UInt32) := do
  let enLit := revLowerNetSig numNets t e.enSig
  let mainLit := if e.enActive then enLit else enLit ^^^ 1
  match e.teSig? with
  | none => .ok (r, mainLit)
  | some ts => revEmitOr r mainLit (revLowerNetSig numNets t ts)

def revLowerEnableList (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) :
    List ElabEnable → Except String (RevAig × UInt32)
  | [] => .ok (r, 1)
  | e :: es => do
    let (r1, le) ← revLowerEnable numNets r t e
    let (r2, les) ← revLowerEnableList numNets r1 t es
    revEmitAnd r2 le les

def revSigActiveLit (numNets : Nat) (t : RadixTree UInt32) (sig? : Option NetSig)
    (active : Bool) : UInt32 :=
  match sig? with
  | none => 0
  | some s =>
    let rLit := revLowerNetSig numNets t s
    if active then rLit else rLit ^^^ 1

def revEmitOptOverride (kind target : ResetKind) (r : RevAig)
    (condLit valLit fallLit : UInt32) : Except String (RevAig × UInt32) :=
  if kind == target then revEmitIte r condLit valLit fallLit else .ok (r, fallLit)

def revLowerFlopNext (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) (f : ElabFlop) :
    Except String (RevAig × UInt32) := do
  let curLit := treeGetLit numNets t f.qId
  let dLit := revLowerNetSig numNets t f.dSig
  let (r1, effEnLit) ← revLowerEnableList numNets r t f.enConds
  let rstActiveLit : UInt32 := revSigActiveLit numNets t f.rst.sig? f.rst.active
  let setActiveLit : UInt32 := revSigActiveLit numNets t f.rst.setSig? f.rst.setActive
  let rstValLit : UInt32 := if f.rst.resetVal then 1 else 0
  let setValLit : UInt32 := if f.rst.setVal then 1 else 0
  let (r2, d1Lit) ← revEmitOptOverride f.rst.setKind .sync r1 setActiveLit setValLit dLit
  let (r3, syncLit) ← revEmitOptOverride f.rst.kind .sync r2 rstActiveLit rstValLit d1Lit
  let (r4, clkLit) ← revEmitIte r3 effEnLit syncLit curLit
  let (r5, afterAsyncSet) ← revEmitOptOverride f.rst.setKind .async r4 setActiveLit setValLit clkLit
  revEmitOptOverride f.rst.kind .async r5 rstActiveLit rstValLit afterAsyncSet

def revLowerFlopsAux (numNets : Nat) (r : RevAig) (t : RadixTree UInt32) (accRev : List UInt32) :
    List ElabFlop → Except String (RevAig × List UInt32)
  | [] => .ok (r, accRev)
  | f :: fs => do
    let (r1, nl) ← revLowerFlopNext numNets r t f
    revLowerFlopsAux numNets r1 t (nl :: accRev) fs

/-- `O(N log N)` `RevAig` + `RadixTree` mirror of `Cec.Netlist.lowerElabToAig`. -/
def fastLowerElabToAig (nl : ElabNetlist) :
    Except String (Aig × Array UInt32 × Array UInt32) := do
  if !(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) then
    .error "AIG atom capacity exceeded"
  let r0 : RevAig := { nPi := nl.piIds.size + nl.flops.size, nGates := 0, gatesRev := [] }
  let t0 := initLitTree nl
  let (r1, t1) ← revLowerDrivers nl.numNets r0 t0 nl.drivers
  let (r2, nextRev) ← revLowerFlopsAux nl.numNets r1 t1 [] nl.flops.toList
  let outLits := (nl.poSigs.toList.map (revLowerNetSig nl.numNets t1)).toArray
  .ok (r2.toAig, nextRev.reverse.toArray, outLits)

/-! ## 3. `O(N log N)` `RadixTree` + `RevAig` Direct `WordModule` Bitblaster -/

def revMkOrChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  match revMkAndChecked r (a ^^^ 1) (b ^^^ 1) with
  | some (r1, n) => some (r1, n ^^^ 1)
  | none => none

def revMkXorChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  match revMkAndChecked r a b with
  | none => none
  | some (r1, p1) =>
    match revMkAndChecked r1 (a ^^^ 1) (b ^^^ 1) with
    | none => none
    | some (r2, p2) => revMkAndChecked r2 (p1 ^^^ 1) (p2 ^^^ 1)

def revMkBeqChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  match revMkXorChecked r a b with
  | some (r1, x) => some (r1, x ^^^ 1)
  | none => none

def revMkIteChecked (r : RevAig) (c t f : UInt32) : Option (RevAig × UInt32) :=
  match revMkAndChecked r c t with
  | none => none
  | some (r1, p1) =>
    match revMkAndChecked r1 (c ^^^ 1) f with
    | none => none
    | some (r2, p2) => revMkOrChecked r2 p1 p2

def peelHead : List UInt32 → UInt32 × List UInt32
  | x :: xs => (x, xs)
  | [] => (0, [])

def revBlastZipWithGo (step : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32)) :
    Nat → List UInt32 → List UInt32 → RevAig → List UInt32 → Option (RevAig × Array UInt32)
  | 0, _, _, r, accRev => some (r, accRev.reverse.toArray)
  | rem + 1, ls, rs, r, accRev =>
    let (a, ls') := peelHead ls
    let (b, rs') := peelHead rs
    match step r a b with
    | none => none
    | some (r1, bit) => revBlastZipWithGo step rem ls' rs' r1 (bit :: accRev)

def revBlastFullAdder (r : RevAig) (a b cin : UInt32) : Option (RevAig × UInt32 × UInt32) :=
  match revMkXorChecked r a b with
  | none => none
  | some (r1, axb) =>
    match revMkXorChecked r1 axb cin with
    | none => none
    | some (r2, sumBit) =>
      match revMkAndChecked r2 a b with
      | none => none
      | some (r3, ab) =>
        match revMkAndChecked r3 axb cin with
        | none => none
        | some (r4, axbCin) =>
          match revMkOrChecked r4 ab axbCin with
          | none => none
          | some (r5, cout) => some (r5, sumBit, cout)

def revBlastAddCarryGo :
    Nat → List UInt32 → List UInt32 → RevAig → UInt32 → List UInt32 →
      Option (RevAig × Array UInt32 × UInt32)
  | 0, _, _, r, carry, accRev => some (r, accRev.reverse.toArray, carry)
  | rem + 1, ls, rs, r, carry, accRev =>
    let (a, ls') := peelHead ls
    let (b, rs') := peelHead rs
    match revBlastFullAdder r a b carry with
    | none => none
    | some (r1, sBit, cout) => revBlastAddCarryGo rem ls' rs' r1 cout (sBit :: accRev)

def revBlastEqGo :
    Nat → List UInt32 → List UInt32 → RevAig → UInt32 → Option (RevAig × UInt32)
  | 0, _, _, r, acc => some (r, acc)
  | rem + 1, ls, rs, r, acc =>
    let (a, ls') := peelHead ls
    let (b, rs') := peelHead rs
    match revMkBeqChecked r a b with
    | none => none
    | some (r1, eqBit) =>
      match revMkAndChecked r1 acc eqBit with
      | none => none
      | some (r2, acc') => revBlastEqGo rem ls' rs' r2 acc'

/-- `O(log N)` slot lookup + `O(1)`-cons `RevAig` compilation for a single `WordOp`. -/
def fastRevCompileWordOp (slot : Nat) (r : RevAig) (t : RadixTree (Σ w : Nat, LitVec w)) :
    WordOp → Option (RevAig × Array UInt32)
  | .const w val => some (r, blastConstVec w val)
  | .not w a => some (r, blastNotVec w (fastLookupLitVecBounded slot t w a))
  | .and w a b =>
    let la := fastLookupLitVecBounded slot t w a
    let lb := fastLookupLitVecBounded slot t w b
    revBlastZipWithGo revMkAndChecked w la.toList lb.toList r []
  | .or w a b =>
    let la := fastLookupLitVecBounded slot t w a
    let lb := fastLookupLitVecBounded slot t w b
    revBlastZipWithGo revMkOrChecked w la.toList lb.toList r []
  | .xor w a b =>
    let la := fastLookupLitVecBounded slot t w a
    let lb := fastLookupLitVecBounded slot t w b
    revBlastZipWithGo revMkXorChecked w la.toList lb.toList r []
  | .add w a b =>
    let la := fastLookupLitVecBounded slot t w a
    let lb := fastLookupLitVecBounded slot t w b
    (revBlastAddCarryGo w la.toList lb.toList r 0 []).map fun (r1, sum, _) => (r1, sum)
  | .sub w a b =>
    let la := fastLookupLitVecBounded slot t w a
    let lb := fastLookupLitVecBounded slot t w b
    (revBlastAddCarryGo w la.toList (blastNotVec w lb).toList r 1 []).map
      fun (r1, sum, _) => (r1, sum)
  | .mul w a b =>
    let la := fastLookupLitVecBounded slot t w a
    let lb := fastLookupLitVecBounded slot t w b
    (blastMulVec r.toAig w la lb).map fun (g1, lv) => (RevAig.ofAig g1, lv)
  | .shl w nw a s =>
    let la := fastLookupLitVecBounded slot t w a
    let ls := fastLookupLitVecBounded slot t nw s
    (blastVarShiftVec .shl r.toAig w nw la ls).map fun (g1, lv) => (RevAig.ofAig g1, lv)
  | .lshr w nw a s =>
    let la := fastLookupLitVecBounded slot t w a
    let ls := fastLookupLitVecBounded slot t nw s
    (blastVarShiftVec .ushr r.toAig w nw la ls).map fun (g1, lv) => (RevAig.ofAig g1, lv)
  | .ashr w nw a s =>
    let la := fastLookupLitVecBounded slot t w a
    let ls := fastLookupLitVecBounded slot t nw s
    (blastVarShiftVec .ashr r.toAig w nw la ls).map fun (g1, lv) => (RevAig.ofAig g1, lv)
  | .eq w a b =>
    let la := fastLookupLitVecBounded slot t w a
    let lb := fastLookupLitVecBounded slot t w b
    (revBlastEqGo w la.toList lb.toList r 1).map fun (r1, bit) => (r1, bitToVec1 bit)
  | .ult w a b =>
    let la := fastLookupLitVecBounded slot t w a
    let lb := fastLookupLitVecBounded slot t w b
    (revBlastAddCarryGo w la.toList (blastNotVec w lb).toList r 1 []).map
      fun (r1, _, cout) => (r1, bitToVec1 (cout ^^^ 1))
  | .slt w a b =>
    let la := fastLookupLitVecBounded slot t w a
    let lb := fastLookupLitVecBounded slot t w b
    match w with
    | 0 => some (r, bitToVec1 0)
    | k + 1 =>
      let la' := flipMsbVec (k + 1) la
      let lb' := flipMsbVec (k + 1) lb
      (revBlastAddCarryGo (k + 1) la'.toList (blastNotVec (k + 1) lb').toList r 1 []).map
        fun (r1, _, cout) => (r1, bitToVec1 (cout ^^^ 1))
  | .extract aw lo len a =>
    some (r, blastExtractVec lo len (fastLookupLitVecBounded slot t aw a))
  | .concat w1 w2 hi lo =>
    some (r, blastAppendVec w1 w2
      (fastLookupLitVecBounded slot t w1 hi) (fastLookupLitVecBounded slot t w2 lo))
  | .zext aw w' a =>
    some (r, blastZextVec w' (fastLookupLitVecBounded slot t aw a))
  | .sext aw w' a =>
    some (r, blastSextVec aw w' (fastLookupLitVecBounded slot t aw a))
  | .rep ew n a =>
    some (r, blastReplicateVec ew n (fastLookupLitVecBounded slot t ew a))
  | .ite w c tIdx fIdx =>
    let lc := fastLookupLitVecBounded slot t 1 c
    let lt := fastLookupLitVecBounded slot t w tIdx
    let lf := fastLookupLitVecBounded slot t w fIdx
    let cond := (peelHead lc.toList).1
    revBlastZipWithGo (fun rCur a b => revMkIteChecked rCur cond a b) w lt.toList lf.toList r []

/-- Fold `fastRevCompileWordOp` across `List WordOp`, growing `t` via `O(log N)` `insert`. -/
def fastRevCompileWordRange :
    List WordOp → Nat → RevAig → RadixTree (Σ w : Nat, LitVec w) →
      Option (Nat × RevAig × RadixTree (Σ w : Nat, LitVec w))
  | [], slot, r, t => some (slot, r, t)
  | op :: rest, slot, r, t =>
    match fastRevCompileWordOp slot r t op with
    | none => none
    | some (r1, lv) =>
      fastRevCompileWordRange rest (slot + 1) r1 (t.insert slot ⟨op.outWidth, lv⟩)

/-- Read an `HVec LitVec ws` from `(slot, t)` in `O(|ws| log N)`. -/
def fastReadHVecLits (slot : Nat) (t : RadixTree (Σ w : Nat, LitVec w)) (slots : Array Nat) :
    (ws : List Nat) → Nat → HVec LitVec ws
  | [], _ => ()
  | w :: ws, k =>
    (fastLookupLitVecBounded slot t w (slots.getD k 0),
     fastReadHVecLits slot t slots ws (k + 1))

/-- List-based flattening of `HVec LitVec` (avoids `Array.append` kernel reduction overhead). -/
def revFlattenHVecLits : {ws : List Nat} → HVec LitVec ws → List UInt32
  | [], () => []
  | _ :: _, (lv, rest) => lv.toList ++ revFlattenHVecLits rest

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
    let (s1, t1) := pushHVecTree (allocHVec 1 In) 0 .empty
    let (s2, t2) := pushHVecTree (allocHVec (1 + nIn) Reg) s1 t1
    fastRevCompileWordRange m.stmts.toList s2 r0 t2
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
  match fastRevCompileWordCore m with
  | none => none
  | some (slot', r', t') => some (fastMkAigerSeq m slot' r' t')

/-- `O(N log N)` `RadixTree` + `RevAig` mirror of `compileWordToAig19`. -/
def fastRevCompileWordToAig19 {In Reg Out : List Nat} (m : WordModule In Reg Out) :
    Option Aiger19 :=
  match fastRevCompileWordCore m with
  | none => none
  | some (slot', r', t') =>
    let bads := (fastReadBadLits slot' t' m.badSlots.toList).toArray
    some {
      base := fastMkAigerSeq m slot' r' t'
      bad := bads
      cons := #[]
      justice := #[]
      fair := #[]
      nFields := if bads.size == 0 then 5 else 6
    }

/-- Alias for `fastRevCompileWordToAigSeq`. -/
abbrev revCompileWordToAigSeq {In Reg Out : List Nat} (m : WordModule In Reg Out) :
    Option AigerSeq :=
  fastRevCompileWordToAigSeq m

/-- Alias for `fastRevCompileWordToAig19`. -/
abbrev revCompileWordToAig19 {In Reg Out : List Nat} (m : WordModule In Reg Out) :
    Option Aiger19 :=
  fastRevCompileWordToAig19 m

/-! ## 4. Single-Pass Destructuring Kernel Equality Checkers -/

/-- Single-pass destructuring equality checker for `Option AigerSeq` (`O(N)` list equality). -/
def checkAigSeqEq (opt : Option AigerSeq) (b : AigerSeq) : Bool :=
  match opt with
  | none => false
  | some ⟨i, l, o, a, ln, lr, os, an⟩ =>
    i == b.I && l == b.L && o == b.O && a == b.A &&
    ln.toList == b.latchNext.toList &&
    lr.toList == b.latchReset.toList &&
    os.toList == b.outs.toList &&
    an.toList == b.ands.toList

/-- Single-pass destructuring equality checker for `Option Aiger19` (`O(N)` list equality). -/
def checkAig19Eq (opt : Option Aiger19) (b : Aiger19) : Bool :=
  match opt with
  | none => false
  | some ⟨base, bad, cons, justice, fair, nf⟩ =>
    checkAigSeqEq (some base) b.base &&
    bad.toList == b.bad.toList &&
    cons.toList == b.cons.toList &&
    justice == b.justice &&
    fair.toList == b.fair.toList &&
    nf == b.nFields

/-- Single-pass destructuring equality checker for `lowerElabToAig` results (`O(N)`). -/
def checkLowerEq (res : Except String (Aig × Array UInt32 × Array UInt32))
    (aig : Aig) (nx ou : Array UInt32) : Bool :=
  match res with
  | .error _ => false
  | .ok (⟨nPi, nodes⟩, nx', ou') =>
    nPi == aig.A && nodes.toList == aig.nodes.toList &&
    nx'.toList == nx.toList && ou'.toList == ou.toList

/-- Single-pass destructuring equality checker for `CecProb` (`O(N)`). -/
def checkCecProbEq (p q : CecProb) : Bool :=
  match p, q with
  | ⟨⟨a1, ns1⟩, os1⟩, ⟨⟨a2, ns2⟩, os2⟩ =>
    a1 == a2 && ns1.toList == ns2.toList && os1 == os2

/-- Single-pass destructuring equality checker for `Option CecProb` (`O(N)`). -/
def checkOptCecProbEq (opt : Option CecProb) (q : CecProb) : Bool :=
  match opt with
  | none => false
  | some p => checkCecProbEq p q

end

public section

/-! ## 5. Soundness Proofs (`fastCheckElabWf_sound`, `fastLowerElabToAig_eq`,
  `fastRevCompileWordToAigSeq_eq`, `fastRevCompileWordToAig19_eq`, & Equality Checkers) -/

private theorem insertUniqueTree_spec :
    ∀ (xs : List Nat) (t t' : RadixTree Bool),
      insertUniqueTree t xs = some t' →
      xs.Nodup ∧ (∀ x ∈ xs, x < u32Bound ∧ (t.get? x).isNone = true) ∧
      (∀ k < u32Bound, (t'.get? k).isSome = (xs.contains k || (t.get? k).isSome))
  | [], _, t', h => by
    simp only [insertUniqueTree, Option.some.injEq] at h; subst h
    exact ⟨by simp, fun _ hx => (nomatch hx), fun _ _ => by simp⟩
  | x :: xs, t, t', h => by
    unfold insertUniqueTree at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
      obtain ⟨hnd, hxs, hget⟩ := insertUniqueTree_spec xs (t.insert x true) t' h
      have hxNotIn : x ∉ xs := by
        intro hx
        have hnone := (hxs x hx).2
        rw [radixGet_insert_same t true hcond.1] at hnone
        simp at hnone
      refine ⟨List.nodup_cons.mpr ⟨hxNotIn, hnd⟩, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact hcond
        · have hy' := hxs y hmem
          refine ⟨hy'.1, ?_⟩
          have hne : x ≠ y := fun hxy => hxNotIn (hxy ▸ hmem)
          have hnone := hy'.2
          rw [radixGet_insert_ne t true hcond.1 hy'.1 hne] at hnone
          exact hnone
      · intro k hk
        rw [hget k hk]
        by_cases hkx : k = x
        · subst hkx
          rw [radixGet_insert_same t true hcond.1]
          simp only [Option.isSome_some, List.contains_cons, beq_self_eq_true, Bool.true_or,
            Bool.or_true]
        · rw [radixGet_insert_ne t true hcond.1 hk (Ne.symm hkx)]
          simp only [List.contains_cons, beq_eq_false_iff_ne.mpr hkx, Bool.false_or]
    · cases h

private theorem fastIsTopoGo_spec :
    ∀ (ds : List CombNetDriver) (t : RadixTree Bool),
      fastIsTopoGo ds = some t →
      isTopoDrivers ds = true ∧
      (∀ k < u32Bound, (t.get? k).isSome = ds.any (fun d => d.outId == k))
  | [], t, h => by
    simp only [fastIsTopoGo, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | d :: ds, t, h => by
    unfold fastIsTopoGo at h
    cases hrec : fastIsTopoGo ds with
    | none => simp [hrec] at h
    | some after =>
      simp only [hrec] at h
      split at h
      · next hcond =>
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hcond
        rcases hcond with ⟨⟨hbd, hOutNone⟩, hDeps⟩
        obtain ⟨hTail, hAfter⟩ := fastIsTopoGo_spec ds after hrec
        have hNoOut : ds.any (fun d' => d'.outId == d.outId) = false := by
          rw [← hAfter d.outId hbd]
          cases hg : after.get? d.outId <;> simp [hg] at hOutNone ⊢
        refine ⟨?_, ?_⟩
        · simp only [isTopoDrivers, hNoOut, Bool.not_false, Bool.true_and, hTail, Bool.and_true,
            List.all_eq_true]
          intro dep hdep
          have hd := hDeps dep hdep
          have hfalse : ds.any (fun d' => d'.outId == dep) = false := by
            rw [← hAfter dep hd.1.1]
            cases hg : after.get? dep with
            | none => rfl
            | some _ => exact absurd hd.2 (by rw [hg]; simp)
          rw [hd.1.2, hfalse]; rfl
        · intro k hk
          by_cases hkd : k = d.outId
          · subst hkd
            rw [radixGet_insert_same after true hbd]
            simp
          · rw [radixGet_insert_ne after true hbd hk (Ne.symm hkd), hAfter k hk]
            have hne : (d.outId == k) = false := beq_false_of_ne (Ne.symm hkd)
            simp [List.any_cons, hne]
      · cases h

theorem fastCheckElabWf_sound {nl : ElabNetlist} (h : fastCheckElabWf nl = true) :
    checkElabWf nl = true := by
  unfold fastCheckElabWf at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hpiOk, hpoOk⟩, hflOk⟩, hdrvOk⟩, hsrcOk⟩, htopoOk⟩
  have hTopo : isTopoDrivers nl.drivers = true := by
    cases ht : fastIsTopoGo nl.drivers with
    | none => simp [ht] at htopoOk
    | some t => exact (fastIsTopoGo_spec nl.drivers t ht).1
  have hSrc : checkSourcesWf nl = true := by
    cases hpi : insertUniqueTree .empty nl.piIds.toList with
    | none => simp [hpi] at hsrcOk
    | some piTree =>
      simp only [hpi] at hsrcOk
      cases hq : insertUniqueTree piTree (nl.flops.toList.map (·.qId)) with
      | none => simp [hq] at hsrcOk
      | some srcTree =>
        simp only [hq, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at hsrcOk
        obtain ⟨hpiNd, _, hpiGet⟩ := insertUniqueTree_spec nl.piIds.toList .empty piTree hpi
        obtain ⟨hqNd, hqNone, hsrcGet⟩ :=
          insertUniqueTree_spec (nl.flops.toList.map (·.qId)) piTree srcTree hq
        have hdisj : nl.piIds.toList.all
            (fun p => !((nl.flops.toList.map (·.qId)).contains p)) = true := by
          rw [List.all_eq_true]
          intro p hp
          by_cases hmem : p ∈ nl.flops.toList.map (·.qId)
          · exfalso
            obtain ⟨hpBd, hpNone⟩ := hqNone p hmem
            have hsome := hpiGet p hpBd
            have hcont : nl.piIds.toList.contains p = true := List.contains_iff_mem.mpr hp
            rw [hcont, Bool.true_or] at hsome
            cases hg : piTree.get? p <;> simp [hg] at hpNone hsome
          · have hfc : (nl.flops.toList.map (·.qId)).contains p = false := by
              cases hc : (nl.flops.toList.map (·.qId)).contains p
              · rfl
              · exact absurd (List.contains_iff_mem.mp hc) hmem
            rw [hfc]; rfl
        have hdrvDisj : nl.drivers.all (fun d =>
            !(nl.piIds.toList.contains d.outId) &&
              !((nl.flops.toList.map (·.qId)).contains d.outId)) = true := by
          rw [List.all_eq_true]
          intro d hd
          obtain ⟨hdBd, hdNone⟩ := hsrcOk d hd
          have hget := hsrcGet d.outId hdBd
          have hpiG := hpiGet d.outId hdBd
          rw [hpiG] at hget
          have hEmpty : ((RadixTree.empty : RadixTree Bool).get? d.outId).isSome = false := rfl
          rw [hEmpty, Bool.or_false] at hget
          have hFalse : (srcTree.get? d.outId).isSome = false := by
            cases hg : srcTree.get? d.outId <;> simp [hg] at hdNone ⊢
          rw [hFalse] at hget
          have hboth : (nl.flops.toList.map (·.qId)).contains d.outId = false ∧
              nl.piIds.toList.contains d.outId = false := by
            cases hc1 : (nl.flops.toList.map (·.qId)).contains d.outId <;>
              cases hc2 : nl.piIds.toList.contains d.outId
            · exact ⟨rfl, rfl⟩
            · rw [hc1, hc2] at hget; cases hget
            · rw [hc1, hc2] at hget; cases hget
            · rw [hc1, hc2] at hget; cases hget
          rw [hboth.1, hboth.2]; rfl
        unfold checkSourcesWf
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hpiNd, hqNd⟩, hdisj⟩, hdrvDisj⟩
  unfold checkElabWf
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hpiOk, hpoOk⟩, hflOk⟩, hdrvOk⟩, hSrc⟩, hTopo⟩

private theorem revEmitAnd_toAig {r r' : RevAig} {lhs rhs out : UInt32}
    (hlen : r.gatesRev.length = r.nGates)
    (h : revEmitAnd r lhs rhs = .ok (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ emitAnd r.toAig lhs rhs = .ok (r'.toAig, out) := by
  have hsz : r.toAig.nodes.size = r.nGates := by simp [RevAig.toAig, hlen]
  unfold revEmitAnd at h; unfold emitAnd
  rw [show r.toAig.A = r.nPi from rfl, hsz]
  by_cases c0 : (lhs == 0 || rhs == 0) = true
  · simp only [c0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩; exact ⟨hlen, rfl, rfl⟩
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c1 : (lhs == 1) = true
  · simp only [c1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩; exact ⟨hlen, rfl, rfl⟩
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c2 : (rhs == 1) = true
  · simp only [c2, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩; exact ⟨hlen, rfl, rfl⟩
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c3 : (lhs == rhs) = true
  · simp only [c3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩; exact ⟨hlen, rfl, rfl⟩
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c4 : (lhs == (rhs ^^^ 1)) = true
  · simp only [c4, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩; exact ⟨hlen, rfl, rfl⟩
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c5 : 2 * (r.nPi + 1 + r.nGates) < 4294967296
  · simp only [c5, ↓reduceIte, Aig.pushNode, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩
    refine ⟨by simp [hlen], ?_, ?_⟩
    · simp only [RevAig.toAig, List.reverse_cons, Aig.mk.injEq, true_and]
      apply Array.toList_inj.mp; simp
    · simp [RevAig.toAig, hlen]
  · simp [c5] at h

private theorem revEmitOr_toAig {r r' : RevAig} {a b out : UInt32}
    (hlen : r.gatesRev.length = r.nGates) (h : revEmitOr r a b = .ok (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ emitOr r.toAig a b = .ok (r'.toAig, out) := by
  unfold revEmitOr at h; unfold emitOr
  cases h1 : revEmitAnd r (a ^^^ 1) (b ^^^ 1) with
  | error _ => simp [h1, bind, Except.bind] at h
  | ok p =>
    simp only [h1, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hl1, he1⟩ := revEmitAnd_toAig hlen h1
    simp [he1, bind, Except.bind, hl1]

private theorem revEmitXor_toAig {r r' : RevAig} {a b out : UInt32}
    (hlen : r.gatesRev.length = r.nGates) (h : revEmitXor r a b = .ok (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ emitXor r.toAig a b = .ok (r'.toAig, out) := by
  unfold revEmitXor at h; unfold emitXor
  cases h1 : revEmitAnd r a b with
  | error _ => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind] at h
    obtain ⟨hl1, he1⟩ := revEmitAnd_toAig hlen h1
    cases h2 : revEmitAnd p1.1 (a ^^^ 1) (b ^^^ 1) with
    | error _ => simp [h2] at h
    | ok p2 =>
      simp only [h2] at h
      obtain ⟨hl2, he2⟩ := revEmitAnd_toAig hl1 h2
      obtain ⟨hl3, he3⟩ := revEmitAnd_toAig hl2 h
      simp [he1, he2, he3, bind, Except.bind, hl3]

private theorem revEmitIte_toAig {r r' : RevAig} {c t f out : UInt32}
    (hlen : r.gatesRev.length = r.nGates) (h : revEmitIte r c t f = .ok (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ emitIte r.toAig c t f = .ok (r'.toAig, out) := by
  unfold revEmitIte at h; unfold emitIte
  cases h1 : revEmitAnd r c t with
  | error _ => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind] at h
    obtain ⟨hl1, he1⟩ := revEmitAnd_toAig hlen h1
    cases h2 : revEmitAnd p1.1 (c ^^^ 1) f with
    | error _ => simp [h2] at h
    | ok p2 =>
      simp only [h2] at h
      obtain ⟨hl2, he2⟩ := revEmitAnd_toAig hl1 h2
      obtain ⟨hl3, he3⟩ := revEmitOr_toAig hl2 h
      simp [he1, he2, he3, bind, Except.bind, hl3]

private theorem insertPairsRight_get (numNets : Nat) (hbd : numNets < u32Bound) :
    ∀ (ps : List (Nat × UInt32)) (t : RadixTree UInt32) (id : Nat),
      id < numNets →
      (insertPairsRight numNets ps t).get? id =
        match ps.find? (fun p => p.1 == id) with
        | some p => some p.2
        | none => t.get? id
  | [], _, _, _ => rfl
  | (k, v) :: rest, t, id, hid => by
    unfold insertPairsRight
    by_cases hkid : k == id
    · have heq : k = id := beq_iff_eq.mp hkid
      subst heq
      simp only [hid, ↓reduceIte]
      rw [List.find?_cons_of_pos (p := fun p : Nat × UInt32 => p.1 == k) (by simp)]
      exact radixGet_insert_same _ v (Nat.lt_trans hid hbd)
    · have hkf : (k == id) = false := Bool.eq_false_iff.mpr hkid
      have hne : k ≠ id := fun h => by subst h; simp at hkf
      rw [List.find?_cons_of_neg (by simpa using hkf)]
      split
      · next hklt =>
        rw [radixGet_insert_ne _ v (by omega) (by omega) hne]
        exact insertPairsRight_get numNets hbd rest t id hid
      · exact insertPairsRight_get numNets hbd rest t id hid

private theorem list_find_map_eq {α : Type} (xs : List α) (key : α → Nat) (val : α → UInt32)
    (id : Nat) :
    (xs.map fun x => (key x, val x)).find? (fun p => p.1 == id) =
      (xs.find? fun x => key x == id).map fun x => (key x, val x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (key x == id) = true
    · simp [List.find?_cons_of_pos, h]
    · simp [List.find?_cons_of_neg, h, ih]

private theorem initLitTree_matches (nl : ElabNetlist) (hbd : nl.numNets < u32Bound) :
    LitTreeMatches nl.numNets (initLitTree nl) (initLitMap nl) := by
  refine ⟨by simp [initLitMap], fun id => ?_⟩
  unfold treeGetLit
  by_cases hid : id < nl.numNets
  · simp only [hid, ↓reduceIte]
    have hsz : id < (initLitMap nl).size := by simp [initLitMap, hid]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
    simp only [initLitTree, initLitMap, Array.getElem_ofFn]
    rw [insertPairsRight_get nl.numNets hbd _ _ id hid, list_find_map_eq]
    cases hpi : (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
    | some _ => simp
    | none =>
      simp only [Option.map_none]
      rw [insertPairsRight_get nl.numNets hbd _ _ id hid, list_find_map_eq]
      cases hfl : (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
      | some _ => simp
      | none => rfl
  · simp only [hid, ↓reduceIte]
    have hge : (initLitMap nl).size ≤ id := by simp [initLitMap]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge, Option.getD_none]

private theorem revLowerNetSig_eq {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) (s : NetSig) :
    revLowerNetSig numNets t s = lowerNetSig lm s := by
  cases s with
  | const b => cases b <;> rfl
  | net id => exact hm.2 id

private theorem revLowerCombExpr_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) :
    ∀ (e : CombNetExpr) {r r' : RevAig} {out : UInt32},
      r.gatesRev.length = r.nGates →
      revLowerCombExpr numNets r t e = .ok (r', out) →
      r'.gatesRev.length = r'.nGates ∧ lowerCombExpr r.toAig lm e = .ok (r'.toAig, out)
  | .const false, _, _, _, hl, h => by
    simp only [revLowerCombExpr, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | .const true, _, _, _, hl, h => by
    simp only [revLowerCombExpr, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | .net id, _, _, _, hl, h => by
    simp only [revLowerCombExpr, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, by simp [lowerCombExpr, hm.2 id]⟩
  | .not e, r, _, _, hl, h => by
    unfold revLowerCombExpr at h; unfold lowerCombExpr
    cases h1 : revLowerCombExpr numNets r t e with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok p =>
      simp only [h1, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl1, he1⟩ := revLowerCombExpr_toAig hm e hl h1
      simp [he1, bind, Except.bind, hl1]
  | .and a b, r, _, _, hl, h => by
    unfold revLowerCombExpr at h; unfold lowerCombExpr
    cases h1 : revLowerCombExpr numNets r t a with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      obtain ⟨hl1, he1⟩ := revLowerCombExpr_toAig hm a hl h1
      cases h2 : revLowerCombExpr numNets p1.1 t b with
      | error _ => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h
        obtain ⟨hl2, he2⟩ := revLowerCombExpr_toAig hm b hl1 h2
        obtain ⟨hl3, he3⟩ := revEmitAnd_toAig hl2 h
        simp [he1, he2, he3, bind, Except.bind, hl3]
  | .or a b, r, _, _, hl, h => by
    unfold revLowerCombExpr at h; unfold lowerCombExpr
    cases h1 : revLowerCombExpr numNets r t a with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      obtain ⟨hl1, he1⟩ := revLowerCombExpr_toAig hm a hl h1
      cases h2 : revLowerCombExpr numNets p1.1 t b with
      | error _ => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h
        obtain ⟨hl2, he2⟩ := revLowerCombExpr_toAig hm b hl1 h2
        obtain ⟨hl3, he3⟩ := revEmitOr_toAig hl2 h
        simp [he1, he2, he3, bind, Except.bind, hl3]
  | .xor a b, r, _, _, hl, h => by
    unfold revLowerCombExpr at h; unfold lowerCombExpr
    cases h1 : revLowerCombExpr numNets r t a with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      obtain ⟨hl1, he1⟩ := revLowerCombExpr_toAig hm a hl h1
      cases h2 : revLowerCombExpr numNets p1.1 t b with
      | error _ => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h
        obtain ⟨hl2, he2⟩ := revLowerCombExpr_toAig hm b hl1 h2
        obtain ⟨hl3, he3⟩ := revEmitXor_toAig hl2 h
        simp [he1, he2, he3, bind, Except.bind, hl3]
  | .ite c a b, r, _, _, hl, h => by
    unfold revLowerCombExpr at h; unfold lowerCombExpr
    cases h1 : revLowerCombExpr numNets r t c with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      obtain ⟨hl1, he1⟩ := revLowerCombExpr_toAig hm c hl h1
      cases h2 : revLowerCombExpr numNets p1.1 t a with
      | error _ => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h
        obtain ⟨hl2, he2⟩ := revLowerCombExpr_toAig hm a hl1 h2
        cases h3 : revLowerCombExpr numNets p2.1 t b with
        | error _ => simp [h3] at h
        | ok p3 =>
          simp only [h3] at h
          obtain ⟨hl3, he3⟩ := revLowerCombExpr_toAig hm b hl2 h3
          obtain ⟨hl4, he4⟩ := revEmitIte_toAig hl3 h
          simp [he1, he2, he3, he4, bind, Except.bind, hl4]

private theorem revLowerDrivers_toAig (numNets : Nat) (hbd : numNets < u32Bound) :
    ∀ (ds : List CombNetDriver) {r r' : RevAig} {t t' : RadixTree UInt32} {lm : Array UInt32},
      r.gatesRev.length = r.nGates →
      LitTreeMatches numNets t lm →
      revLowerDrivers numNets r t ds = .ok (r', t') →
      ∃ lm', r'.gatesRev.length = r'.nGates ∧ LitTreeMatches numNets t' lm' ∧
        lowerDrivers r.toAig lm ds = .ok (r'.toAig, lm')
  | [], _, _, _, _, lm, hl, hm, h => by
    simp only [revLowerDrivers, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨lm, hl, hm, rfl⟩
  | d :: ds, r, _, t, _, lm, hl, hm, h => by
    unfold revLowerDrivers at h; unfold lowerDrivers
    cases h1 : revLowerCombExpr numNets r t d.expr with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      obtain ⟨hl1, he1⟩ := revLowerCombExpr_toAig hm d.expr hl h1
      let lm1 := if hlt : d.outId < lm.size then lm.set d.outId p1.2 hlt else lm
      let t1 := if d.outId < numNets then t.insert d.outId p1.2 else t
      have hm1 : LitTreeMatches numNets t1 lm1 := by
        by_cases hlt : d.outId < numNets
        · have hltLm : d.outId < lm.size := by rw [hm.1]; exact hlt
          refine ⟨by dsimp only [lm1]; rw [dite_eq_left hltLm, Array.size_set, hm.1], fun id => ?_⟩
          simp only [t1, lm1, hlt, hltLm, ↓reduceIte, ↓reduceDIte, treeGetLit]
          by_cases hid : id < numNets
          · simp only [hid, ↓reduceIte]
            have hidLm : id < (lm.set d.outId p1.2 hltLm).size := by simp [hm.1, hid]
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidLm, Option.getD_some]
            by_cases heq : id = d.outId
            · subst heq
              rw [radixGet_insert_same t p1.2 (Nat.lt_trans hid hbd), Option.getD_some,
                Array.getElem_set_self]
            · rw [radixGet_insert_ne t p1.2 (Nat.lt_trans hlt hbd) (Nat.lt_trans hid hbd)
                  (Ne.symm heq),
                Array.getElem_set_ne hltLm (by rw [hm.1]; exact hid) (Ne.symm heq)]
              have hprev := hm.2 id
              simp only [treeGetLit, hid, ↓reduceIte] at hprev
              rw [hprev, Array.getD_eq_getD_getElem?,
                Array.getElem?_eq_getElem (by rw [hm.1]; exact hid), Option.getD_some]
          · simp only [hid, ↓reduceIte]
            have hge : (lm.set d.outId p1.2 hltLm).size ≤ id := by simp [hm.1]; omega
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge, Option.getD_none]
        · have hltLm : ¬ d.outId < lm.size := by rw [hm.1]; exact hlt
          simpa [t1, lm1, hlt, hltLm] using hm
      obtain ⟨lm', hl', hm', hrec⟩ := revLowerDrivers_toAig numNets hbd ds hl1 hm1 h
      refine ⟨lm', hl', hm', ?_⟩
      simp only [he1, bind, Except.bind]
      exact hrec

private theorem revLowerEnable_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) {r r' : RevAig} {e : ElabEnable} {out : UInt32}
    (hl : r.gatesRev.length = r.nGates) (h : revLowerEnable numNets r t e = .ok (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ lowerEnable r.toAig lm e = .ok (r'.toAig, out) := by
  unfold revLowerEnable at h; unfold lowerEnable
  rw [revLowerNetSig_eq hm e.enSig] at h
  cases hte : e.teSig? with
  | none =>
    simp only [hte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl, rfl⟩
  | some ts =>
    simp only [hte] at h ⊢
    rw [revLowerNetSig_eq hm ts] at h
    exact revEmitOr_toAig hl h

private theorem revLowerEnableList_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) :
    ∀ (es : List ElabEnable) {r r' : RevAig} {out : UInt32},
      r.gatesRev.length = r.nGates →
      revLowerEnableList numNets r t es = .ok (r', out) →
      r'.gatesRev.length = r'.nGates ∧ lowerEnableList r.toAig lm es = .ok (r'.toAig, out)
  | [], _, _, _, hl, h => by
    simp only [revLowerEnableList, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | e :: es, r, _, _, hl, h => by
    unfold revLowerEnableList at h; unfold lowerEnableList
    cases h1 : revLowerEnable numNets r t e with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      obtain ⟨hl1, he1⟩ := revLowerEnable_toAig hm hl h1
      cases h2 : revLowerEnableList numNets p1.1 t es with
      | error _ => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h
        obtain ⟨hl2, he2⟩ := revLowerEnableList_toAig hm es hl1 h2
        obtain ⟨hl3, he3⟩ := revEmitAnd_toAig hl2 h
        simp [he1, he2, he3, bind, Except.bind, hl3]

private theorem revSigActiveLit_eq {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) (sig? : Option NetSig) (active : Bool) :
    revSigActiveLit numNets t sig? active = sigActiveLit lm sig? active := by
  cases sig? with
  | none => rfl
  | some s => simp [revSigActiveLit, sigActiveLit, revLowerNetSig_eq hm s]

private theorem revEmitOptOverride_toAig {kind target : ResetKind} {r r' : RevAig}
    {condLit valLit fallLit out : UInt32} (hl : r.gatesRev.length = r.nGates)
    (h : revEmitOptOverride kind target r condLit valLit fallLit = .ok (r', out)) :
    r'.gatesRev.length = r'.nGates ∧
      emitOptOverride kind target r.toAig condLit valLit fallLit = .ok (r'.toAig, out) := by
  unfold revEmitOptOverride at h; unfold emitOptOverride
  by_cases hk : (kind == target) = true
  · simp only [hk, ↓reduceIte] at h ⊢
    exact revEmitIte_toAig hl h
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl, rfl⟩

private theorem revLowerFlopNext_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) {r r' : RevAig} {f : ElabFlop} {out : UInt32}
    (hl : r.gatesRev.length = r.nGates) (h : revLowerFlopNext numNets r t f = .ok (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ lowerFlopNext r.toAig lm f = .ok (r'.toAig, out) := by
  unfold revLowerFlopNext at h; unfold lowerFlopNext
  rw [hm.2 f.qId, revLowerNetSig_eq hm f.dSig,
    revSigActiveLit_eq hm f.rst.sig? f.rst.active,
    revSigActiveLit_eq hm f.rst.setSig? f.rst.setActive] at h
  cases h1 : revLowerEnableList numNets r t f.enConds with
  | error _ => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind] at h
    obtain ⟨hl1, he1⟩ := revLowerEnableList_toAig hm f.enConds hl h1
    simp only [he1, bind, Except.bind]
    cases h2 : revEmitOptOverride f.rst.setKind .sync p1.1
        (sigActiveLit lm f.rst.setSig? f.rst.setActive)
        (if f.rst.setVal then 1 else 0) (lowerNetSig lm f.dSig) with
    | error _ => rw [h2] at h; cases h
    | ok p2 =>
      rw [h2] at h; dsimp only at h
      obtain ⟨hl2, he2⟩ := revEmitOptOverride_toAig hl1 h2
      simp only [he2]
      cases h3 : revEmitOptOverride f.rst.kind .sync p2.1
          (sigActiveLit lm f.rst.sig? f.rst.active)
          (if f.rst.resetVal then 1 else 0) p2.2 with
      | error _ => rw [h3] at h; cases h
      | ok p3 =>
        rw [h3] at h; dsimp only at h
        obtain ⟨hl3, he3⟩ := revEmitOptOverride_toAig hl2 h3
        simp only [he3]
        cases h4 : revEmitIte p3.1 p1.2 p3.2 (lm.getD f.qId 0) with
        | error _ => rw [h4] at h; cases h
        | ok p4 =>
          rw [h4] at h; dsimp only at h
          obtain ⟨hl4, he4⟩ := revEmitIte_toAig hl3 h4
          simp only [he4]
          cases h5 : revEmitOptOverride f.rst.setKind .async p4.1
              (sigActiveLit lm f.rst.setSig? f.rst.setActive)
              (if f.rst.setVal then 1 else 0) p4.2 with
          | error _ => rw [h5] at h; cases h
          | ok p5 =>
            rw [h5] at h; dsimp only at h
            obtain ⟨hl5, he5⟩ := revEmitOptOverride_toAig hl4 h5
            simp only [he5]
            exact revEmitOptOverride_toAig hl5 h

private theorem revLowerFlopsAux_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) :
    ∀ (fs : List ElabFlop) {r r' : RevAig} {accRev outRev : List UInt32},
      r.gatesRev.length = r.nGates →
      revLowerFlopsAux numNets r t accRev fs = .ok (r', outRev) →
      r'.gatesRev.length = r'.nGates ∧
        lowerFlopsAux r.toAig lm accRev.reverse.toArray fs =
          .ok (r'.toAig, outRev.reverse.toArray)
  | [], _, _, _, _, hl, h => by
    simp only [revLowerFlopsAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | f :: fs, r, _, accRev, _, hl, h => by
    unfold revLowerFlopsAux at h; unfold lowerFlopsAux
    cases h1 : revLowerFlopNext numNets r t f with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      obtain ⟨hl1, he1⟩ := revLowerFlopNext_toAig hm hl h1
      obtain ⟨hl2, he2⟩ := revLowerFlopsAux_toAig hm fs hl1 h
      have hpush : accRev.reverse.toArray.push p1.2 = (p1.2 :: accRev).reverse.toArray := by
        apply Array.toList_inj.mp; simp
      rw [he1]; simp only [bind, Except.bind, hpush]
      exact ⟨hl2, he2⟩

theorem fastLowerElabToAig_eq {nl : ElabNetlist} (hbd : nl.numNets < u32Bound)
    {res : Aig × Array UInt32 × Array UInt32}
    (h : fastLowerElabToAig nl = .ok res) :
    lowerElabToAig nl = .ok res := by
  unfold fastLowerElabToAig at h; unfold lowerElabToAig
  by_cases hcap : !(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296)
  · simp [hcap, bind, Except.bind] at h
  simp only [hcap, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h ⊢
  let r0 : RevAig := { nPi := nl.piIds.size + nl.flops.size, nGates := 0, gatesRev := [] }
  cases h1 : revLowerDrivers nl.numNets r0 (initLitTree nl) nl.drivers with
  | error _ => simp [r0, h1] at h
  | ok p1 =>
    simp only [r0, h1] at h
    obtain ⟨lm1, hl1, hm1, he1⟩ :=
      revLowerDrivers_toAig nl.numNets hbd nl.drivers rfl (initLitTree_matches nl hbd) h1
    cases h2 : revLowerFlopsAux nl.numNets p1.1 p1.2 [] nl.flops.toList with
    | error _ => simp [h2] at h
    | ok p2 =>
      simp only [h2, Except.ok.injEq] at h
      obtain ⟨_, he2⟩ := revLowerFlopsAux_toAig hm1 nl.flops.toList hl1 h2
      have h0 : r0.toAig = ({ A := nl.piIds.size + nl.flops.size, nodes := #[] } : Aig) := rfl
      rw [h0] at he1
      rw [he1]; dsimp only
      simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he2
      rw [he2]; dsimp only
      have hout : (nl.poSigs.toList.map (revLowerNetSig nl.numNets p1.2)).toArray =
          nl.poSigs.map (lowerNetSig lm1) := by
        apply Array.toList_inj.mp
        simp only [Array.toList_map]
        exact List.map_congr_left fun s _ => revLowerNetSig_eq hm1 s
      rw [← h, hout]

private theorem revMkOrChecked_toAig {r r' : RevAig} {a b out : UInt32}
    (hl : r.gatesRev.length = r.nGates) (h : revMkOrChecked r a b = some (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ mkOrChecked r.toAig a b = some (r'.toAig, out) := by
  unfold revMkOrChecked at h; unfold mkOrChecked
  cases h1 : revMkAndChecked r (a ^^^ 1) (b ^^^ 1) with
  | none => simp [h1] at h
  | some p =>
    simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hl1, he1⟩ := revMkAndChecked_toAig hl h1
    simp [he1, hl1]

private theorem revMkXorChecked_toAig {r r' : RevAig} {a b out : UInt32}
    (hl : r.gatesRev.length = r.nGates) (h : revMkXorChecked r a b = some (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ mkXorChecked r.toAig a b = some (r'.toAig, out) := by
  unfold revMkXorChecked at h; unfold mkXorChecked
  cases h1 : revMkAndChecked r a b with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h
    obtain ⟨hl1, he1⟩ := revMkAndChecked_toAig hl h1
    cases h2 : revMkAndChecked p1.1 (a ^^^ 1) (b ^^^ 1) with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h
      obtain ⟨hl2, he2⟩ := revMkAndChecked_toAig hl1 h2
      obtain ⟨hl3, he3⟩ := revMkAndChecked_toAig hl2 h
      simp [he1, he2, he3, hl3]

private theorem revMkBeqChecked_toAig {r r' : RevAig} {a b out : UInt32}
    (hl : r.gatesRev.length = r.nGates) (h : revMkBeqChecked r a b = some (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ mkBeqChecked r.toAig a b = some (r'.toAig, out) := by
  unfold revMkBeqChecked at h; unfold mkBeqChecked
  cases h1 : revMkXorChecked r a b with
  | none => simp [h1] at h
  | some p =>
    simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hl1, he1⟩ := revMkXorChecked_toAig hl h1
    simp [he1, hl1]

private theorem revMkIteChecked_toAig {r r' : RevAig} {c t f out : UInt32}
    (hl : r.gatesRev.length = r.nGates) (h : revMkIteChecked r c t f = some (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ mkIteChecked r.toAig c t f = some (r'.toAig, out) := by
  unfold revMkIteChecked at h; unfold mkIteChecked
  cases h1 : revMkAndChecked r c t with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h
    obtain ⟨hl1, he1⟩ := revMkAndChecked_toAig hl h1
    cases h2 : revMkAndChecked p1.1 (c ^^^ 1) f with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h
      obtain ⟨hl2, he2⟩ := revMkAndChecked_toAig hl1 h2
      obtain ⟨hl3, he3⟩ := revMkOrChecked_toAig hl2 h
      simp [he1, he2, he3, hl3]

private theorem peel_drop_eq (arr : Array UInt32) (idx : Nat) :
    peelHead (arr.toList.drop idx) = (arr.getD idx 0, arr.toList.drop (idx + 1)) := by
  by_cases h : idx < arr.size
  · have hlt : idx < arr.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons hlt, peelHead, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem h, Option.getD_some, Array.getElem_toList]
  · have hge : arr.toList.length ≤ idx := by simp; omega
    rw [List.drop_eq_nil_of_le hge, List.drop_eq_nil_of_le (by omega), peelHead,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]

private theorem revBlastZipWithGo_toAig
    {rStep : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32)}
    {aStep : Aig → UInt32 → UInt32 → Option (Aig × UInt32)}
    (hStep : ∀ {r r' : RevAig} {a b out : UInt32}, r.gatesRev.length = r.nGates →
      rStep r a b = some (r', out) →
      r'.gatesRev.length = r'.nGates ∧ aStep r.toAig a b = some (r'.toAig, out))
    (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) {r r' : RevAig} {accRev : List UInt32} {out : Array UInt32},
      r.gatesRev.length = r.nGates →
      revBlastZipWithGo rStep rem (lhs.toList.drop idx) (rhs.toList.drop idx) r accRev =
        some (r', out) →
      r'.gatesRev.length = r'.nGates ∧
        blastZipWithGo aStep lhs rhs rem idx r.toAig accRev.reverse.toArray = some (r'.toAig, out)
  | 0, _, _, _, _, _, hl, h => by
    simp only [revBlastZipWithGo, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | rem + 1, idx, r, _, accRev, _, hl, h => by
    unfold revBlastZipWithGo at h; unfold blastZipWithGo
    rw [peel_drop_eq lhs idx, peel_drop_eq rhs idx] at h
    dsimp only at h
    cases h1 : rStep r (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h
      obtain ⟨hl1, he1⟩ := hStep hl h1
      obtain ⟨hl2, he2⟩ := revBlastZipWithGo_toAig hStep lhs rhs rem (idx + 1) hl1 h
      have hpush : accRev.reverse.toArray.push p1.2 = (p1.2 :: accRev).reverse.toArray := by
        apply Array.toList_inj.mp; simp
      rw [he1]; dsimp only; rw [hpush]
      exact ⟨hl2, he2⟩

private theorem revBlastFullAdder_toAig {r r' : RevAig} {a b cin s c : UInt32}
    (hl : r.gatesRev.length = r.nGates) (h : revBlastFullAdder r a b cin = some (r', s, c)) :
    r'.gatesRev.length = r'.nGates ∧ blastFullAdder r.toAig a b cin = some (r'.toAig, s, c) := by
  unfold revBlastFullAdder at h; unfold blastFullAdder
  cases h1 : revMkXorChecked r a b with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h; obtain ⟨hl1, he1⟩ := revMkXorChecked_toAig hl h1
    cases h2 : revMkXorChecked p1.1 p1.2 cin with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h; obtain ⟨hl2, he2⟩ := revMkXorChecked_toAig hl1 h2
      cases h3 : revMkAndChecked p2.1 a b with
      | none => simp [h3] at h
      | some p3 =>
        simp only [h3] at h; obtain ⟨hl3, he3⟩ := revMkAndChecked_toAig hl2 h3
        cases h4 : revMkAndChecked p3.1 p1.2 cin with
        | none => simp [h4] at h
        | some p4 =>
          simp only [h4] at h; obtain ⟨hl4, he4⟩ := revMkAndChecked_toAig hl3 h4
          cases h5 : revMkOrChecked p4.1 p3.2 p4.2 with
          | none => simp [h5] at h
          | some p5 =>
            simp only [h5, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨hl5, he5⟩ := revMkOrChecked_toAig hl4 h5
            simp [he1, he2, he3, he4, he5, hl5]

private theorem revBlastAddCarryGo_toAig (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) {r r' : RevAig} {carry cout : UInt32} {accRev : List UInt32}
      {out : Array UInt32},
      r.gatesRev.length = r.nGates →
      revBlastAddCarryGo rem (lhs.toList.drop idx) (rhs.toList.drop idx) r carry accRev =
        some (r', out, cout) →
      r'.gatesRev.length = r'.nGates ∧
        blastAddCarryGo lhs rhs rem idx r.toAig carry accRev.reverse.toArray =
          some (r'.toAig, out, cout)
  | 0, _, _, _, _, _, _, _, hl, h => by
    simp only [revBlastAddCarryGo, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hl, rfl⟩
  | rem + 1, idx, r, _, carry, _, accRev, _, hl, h => by
    unfold revBlastAddCarryGo at h; unfold blastAddCarryGo
    rw [peel_drop_eq lhs idx, peel_drop_eq rhs idx] at h
    dsimp only at h
    cases h1 : revBlastFullAdder r (lhs.getD idx 0) (rhs.getD idx 0) carry with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h
      obtain ⟨hl1, he1⟩ := revBlastFullAdder_toAig hl h1
      obtain ⟨hl2, he2⟩ := revBlastAddCarryGo_toAig lhs rhs rem (idx + 1) hl1 h
      have hpush : accRev.reverse.toArray.push p1.2.1 = (p1.2.1 :: accRev).reverse.toArray := by
        apply Array.toList_inj.mp; simp
      rw [he1]; dsimp only; rw [hpush]
      exact ⟨hl2, he2⟩

private theorem revBlastEqGo_toAig (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) {r r' : RevAig} {acc out : UInt32},
      r.gatesRev.length = r.nGates →
      revBlastEqGo rem (lhs.toList.drop idx) (rhs.toList.drop idx) r acc = some (r', out) →
      r'.gatesRev.length = r'.nGates ∧
        blastEqGo lhs rhs rem idx r.toAig acc = some (r'.toAig, out)
  | 0, _, _, _, _, _, hl, h => by
    simp only [revBlastEqGo, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | rem + 1, idx, r, _, acc, _, hl, h => by
    unfold revBlastEqGo at h; unfold blastEqGo
    rw [peel_drop_eq lhs idx, peel_drop_eq rhs idx] at h
    dsimp only at h
    cases h1 : revMkBeqChecked r (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h; obtain ⟨hl1, he1⟩ := revMkBeqChecked_toAig hl h1
      cases h2 : revMkAndChecked p1.1 acc p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; dsimp only at h; obtain ⟨hl2, he2⟩ := revMkAndChecked_toAig hl1 h2
        obtain ⟨hl3, he3⟩ := revBlastEqGo_toAig lhs rhs rem (idx + 1) hl2 h
        rw [he1]; dsimp only; rw [he2]; dsimp only
        exact ⟨hl3, he3⟩

private theorem fastRevCompileWordOp_toAig {slot : Nat} {t : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound)
    {r r' : RevAig} {lv : Array UInt32} (op : WordOp)
    (hl : r.gatesRev.length = r.nGates)
    (h : fastRevCompileWordOp slot r t op = some (r', lv)) :
    r'.gatesRev.length = r'.nGates ∧ compileWordOp r.toAig env op = some (r'.toAig, lv) := by
  have hlk := fun w idx => fastLookupLitVecBounded_eq hm hslot hbd w idx
  cases op with
  | const _ _ =>
    simp only [fastRevCompileWordOp, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | not w a =>
    simp only [fastRevCompileWordOp, hlk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | and w a b =>
    simp only [fastRevCompileWordOp, hlk] at h
    obtain ⟨hl1, he1⟩ := revBlastZipWithGo_toAig revMkAndChecked_toAig
      (lookupLitVec env w a) (lookupLitVec env w b) w 0 hl (by simpa using h)
    simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he1
    exact ⟨hl1, by simpa [compileWordOp, blastAndVec] using he1⟩
  | or w a b =>
    simp only [fastRevCompileWordOp, hlk] at h
    obtain ⟨hl1, he1⟩ := revBlastZipWithGo_toAig revMkOrChecked_toAig
      (lookupLitVec env w a) (lookupLitVec env w b) w 0 hl (by simpa using h)
    simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he1
    exact ⟨hl1, by simpa [compileWordOp, blastOrVec] using he1⟩
  | xor w a b =>
    simp only [fastRevCompileWordOp, hlk] at h
    obtain ⟨hl1, he1⟩ := revBlastZipWithGo_toAig revMkXorChecked_toAig
      (lookupLitVec env w a) (lookupLitVec env w b) w 0 hl (by simpa using h)
    simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he1
    exact ⟨hl1, by simpa [compileWordOp, blastXorVec] using he1⟩
  | add w a b =>
    simp only [fastRevCompileWordOp, hlk] at h
    cases h1 : revBlastAddCarryGo w (lookupLitVec env w a).toList
        (lookupLitVec env w b).toList r 0 [] with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl1, he1⟩ := revBlastAddCarryGo_toAig
        (lookupLitVec env w a) (lookupLitVec env w b) w 0 hl (by simpa using h1)
      simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he1
      exact ⟨hl1, by simp [compileWordOp, blastAddVec, he1]⟩
  | sub w a b =>
    simp only [fastRevCompileWordOp, hlk] at h
    cases h1 : revBlastAddCarryGo w (lookupLitVec env w a).toList
        (blastNotVec w (lookupLitVec env w b)).toList r 1 [] with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl1, he1⟩ := revBlastAddCarryGo_toAig
        (lookupLitVec env w a) (blastNotVec w (lookupLitVec env w b)) w 0 hl (by simpa using h1)
      simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he1
      exact ⟨hl1, by simp [compileWordOp, blastSubVec, blastSubBorrow, he1]⟩
  | mul w a b =>
    simp only [fastRevCompileWordOp, hlk] at h
    cases h1 : blastMulVec r.toAig w (lookupLitVec env w a) (lookupLitVec env w b) with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl1, ht1⟩ := RevAig.ofAig_props p1.1
      exact ⟨hl1, by simp [compileWordOp, h1, ht1]⟩
  | shl w nw a s =>
    simp only [fastRevCompileWordOp, hlk] at h
    cases h1 : blastVarShiftVec .shl r.toAig w nw
        (lookupLitVec env w a) (lookupLitVec env nw s) with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl1, ht1⟩ := RevAig.ofAig_props p1.1
      exact ⟨hl1, by simp [compileWordOp, h1, ht1]⟩
  | lshr w nw a s =>
    simp only [fastRevCompileWordOp, hlk] at h
    cases h1 : blastVarShiftVec .ushr r.toAig w nw
        (lookupLitVec env w a) (lookupLitVec env nw s) with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl1, ht1⟩ := RevAig.ofAig_props p1.1
      exact ⟨hl1, by simp [compileWordOp, h1, ht1]⟩
  | ashr w nw a s =>
    simp only [fastRevCompileWordOp, hlk] at h
    cases h1 : blastVarShiftVec .ashr r.toAig w nw
        (lookupLitVec env w a) (lookupLitVec env nw s) with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl1, ht1⟩ := RevAig.ofAig_props p1.1
      exact ⟨hl1, by simp [compileWordOp, h1, ht1]⟩
  | eq w a b =>
    simp only [fastRevCompileWordOp, hlk] at h
    cases h1 : revBlastEqGo w (lookupLitVec env w a).toList
        (lookupLitVec env w b).toList r 1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl1, he1⟩ := revBlastEqGo_toAig
        (lookupLitVec env w a) (lookupLitVec env w b) w 0 hl (by simpa using h1)
      exact ⟨hl1, by simp [compileWordOp, blastEqVec, he1]⟩
  | ult w a b =>
    simp only [fastRevCompileWordOp, hlk] at h
    cases h1 : revBlastAddCarryGo w (lookupLitVec env w a).toList
        (blastNotVec w (lookupLitVec env w b)).toList r 1 [] with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl1, he1⟩ := revBlastAddCarryGo_toAig
        (lookupLitVec env w a) (blastNotVec w (lookupLitVec env w b)) w 0 hl (by simpa using h1)
      simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he1
      exact ⟨hl1, by simp [compileWordOp, blastUltVec, blastSubBorrow, he1]⟩
  | slt w a b =>
    simp only [fastRevCompileWordOp, hlk] at h
    cases w with
    | zero =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hl, by simp [compileWordOp, blastSltVec]⟩
    | succ k =>
      dsimp only at h
      cases h1 : revBlastAddCarryGo (k + 1)
          (flipMsbVec (k + 1) (lookupLitVec env (k + 1) a)).toList
          (blastNotVec (k + 1) (flipMsbVec (k + 1) (lookupLitVec env (k + 1) b))).toList
          r 1 [] with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hl1, he1⟩ := revBlastAddCarryGo_toAig
          (flipMsbVec (k + 1) (lookupLitVec env (k + 1) a))
          (blastNotVec (k + 1) (flipMsbVec (k + 1) (lookupLitVec env (k + 1) b)))
          (k + 1) 0 hl (by simpa using h1)
        simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he1
        exact ⟨hl1, by simp [compileWordOp, blastSltVec, blastUltVec, blastSubBorrow, he1]⟩
  | extract _ _ _ _ =>
    simp only [fastRevCompileWordOp, hlk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | concat _ _ _ _ =>
    simp only [fastRevCompileWordOp, hlk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | zext _ _ _ =>
    simp only [fastRevCompileWordOp, hlk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | sext _ _ _ =>
    simp only [fastRevCompileWordOp, hlk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | rep _ _ _ =>
    simp only [fastRevCompileWordOp, hlk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | ite w c tIdx fIdx =>
    simp only [fastRevCompileWordOp, hlk] at h
    have hcond : (peelHead (lookupLitVec env 1 c).toList).1 = (lookupLitVec env 1 c).getD 0 0 := by
      have := congrArg Prod.fst (peel_drop_eq (lookupLitVec env 1 c) 0)
      simpa only [List.drop_zero] using this
    rw [hcond] at h
    obtain ⟨hl1, he1⟩ := revBlastZipWithGo_toAig
      (aStep := fun gCur a b => mkIteChecked gCur ((lookupLitVec env 1 c).getD 0 0) a b)
      (fun hr hs => revMkIteChecked_toAig hr hs)
      (lookupLitVec env w tIdx) (lookupLitVec env w fIdx) w 0 hl (by simpa using h)
    simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he1
    exact ⟨hl1, by simpa [compileWordOp, blastMuxVec] using he1⟩

private theorem fastRevCompileWordRange_toAig :
    ∀ (ops : List WordOp) {slot slot' : Nat} {r r' : RevAig}
      {t t' : RadixTree (Σ w : Nat, LitVec w)} {env : Array (Σ w : Nat, LitVec w)},
      r.gatesRev.length = r.nGates →
      TreeMatchesEnv t env →
      slot = env.size →
      env.size + ops.length ≤ u32Bound →
      fastRevCompileWordRange ops slot r t = some (slot', r', t') →
      ∃ env',
        r'.gatesRev.length = r'.nGates ∧
        slot' = env'.size ∧
        env'.size ≤ u32Bound ∧
        TreeMatchesEnv t' env' ∧
        compileWordRange ops r.toAig env = some (r'.toAig, env')
  | [], _, _, _, _, _, _, env, hl, hm, hslot, hbd, h => by
    simp only [fastRevCompileWordRange, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨env, hl, hslot, by simpa using hbd, hm, rfl⟩
  | op :: rest, slot, _, r, _, t, _, env, hl, hm, hslot, hbd, h => by
    unfold fastRevCompileWordRange at h; unfold compileWordRange
    simp only [List.length_cons] at hbd
    cases h1 : fastRevCompileWordOp slot r t op with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h
      obtain ⟨hl1, he1⟩ := fastRevCompileWordOp_toAig hm hslot (by omega) op hl h1
      rw [he1]; dsimp only
      have hszLt : env.size < u32Bound := by omega
      have hpush : TreeMatchesEnv (t.insert slot ⟨op.outWidth, p1.2⟩)
          (env.push ⟨op.outWidth, p1.2⟩) := by
        rw [hslot]; exact treeMatchesEnv_push hm hszLt ⟨op.outWidth, p1.2⟩
      exact fastRevCompileWordRange_toAig rest hl1 hpush
        (by simp [hslot]) (by simp only [Array.size_push]; omega) h

private theorem revFlattenHVecLits_toArray :
    {ws : List Nat} → (lvs : HVec LitVec ws) →
      (revFlattenHVecLits lvs).toArray = flattenHVecLits lvs
  | [], () => rfl
  | _ :: _, (_, rest) => by
    apply Array.toList_inj.mp
    simp [revFlattenHVecLits, flattenHVecLits, ← revFlattenHVecLits_toArray rest]

private theorem fastReadHVecLits_eq {slot : Nat} {t : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound) (slots : Array Nat) :
    ∀ (ws : List Nat) (k : Nat),
      fastReadHVecLits slot t slots ws k = readHVecLits env slots ws k
  | [], _ => rfl
  | w :: ws, k => by
    simp only [fastReadHVecLits, readHVecLits, fastLookupLitVecBounded_eq hm hslot hbd,
      fastReadHVecLits_eq hm hslot hbd slots ws (k + 1)]

private theorem fastReadBadLits_toArray {slot : Nat} {t : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound) (badSlots : Array Nat) :
    (fastReadBadLits slot t badSlots.toList).toArray = readBadLits env badSlots := by
  apply Array.toList_inj.mp
  simp only [fastReadBadLits, readBadLits, Array.toList_map]
  refine List.map_congr_left fun s _ => ?_
  rw [fastLookupLitVecBounded_eq hm hslot hbd]
  have := congrArg Prod.fst (peel_drop_eq (lookupLitVec env 1 s) 0)
  simpa only [List.drop_zero] using this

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
  split at h
  · next hcond =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
    rcases hcond with ⟨hleAig, hleSlots⟩
    have hleAigB : Nat.ble (In.sum + Reg.sum + 1) aigerMaxM = true := Nat.ble_eq.mpr hleAig
    simp only [hleAigB, ↓reduceIte]
    have hp1 := pushHVecTree_matches (allocHVec 1 In) .empty (#[] : Array (Σ w, LitVec w))
      treeMatchesEnv_empty (by simp; omega)
    dsimp only [Array.size_empty] at hp1
    let pIn := pushHVecTree (allocHVec 1 In) 0 .empty
    let envIn := pushHVec (allocHVec 1 In) (#[] : Array (Σ w, LitVec w))
    have hp2 := pushHVecTree_matches (allocHVec (1 + In.sum) Reg) pIn.2 envIn
      hp1.2.2 (by rw [hp1.2.1]; omega)
    rw [← hp1.1] at hp2
    let pReg := pushHVecTree (allocHVec (1 + In.sum) Reg) pIn.1 pIn.2
    let envReg := pushHVec (allocHVec (1 + In.sum) Reg) envIn
    let r0 : RevAig := { nPi := In.sum + Reg.sum, nGates := 0, gatesRev := [] }
    have hlenReg : envReg.size + m.stmts.toList.length ≤ u32Bound := by
      rw [hp2.2.1, hp1.1, hp1.2.1]; simpa using hleSlots
    exact fastRevCompileWordRange_toAig m.stmts.toList (r := r0) rfl hp2.2.2 hp2.1 hlenReg h
  · cases h

theorem fastRevCompileWordToAigSeq_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {g : AigerSeq}
    (h : fastRevCompileWordToAigSeq m = some g) :
    compileWordToAigSeq m = some g := by
  unfold fastRevCompileWordToAigSeq at h; unfold compileWordToAigSeq
  rcases hcore : fastRevCompileWordCore m with _ | ⟨slot', r', t'⟩
  · simp [hcore] at h
  simp only [hcore, Option.some.injEq] at h
  obtain ⟨env', hl', hslot', hbd', hm', heCore⟩ := fastRevCompileWordCore_toAig m hcore
  rw [heCore, Option.some.injEq, ← h]
  simp [mkAigerSeqOfEnv, fastMkAigerSeq, RevAig.toAig, hl',
    revFlattenHVecLits_toArray, fastReadHVecLits_eq hm' hslot' hbd']

theorem fastRevCompileWordToAig19_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {h19 : Aiger19}
    (h : fastRevCompileWordToAig19 m = some h19) :
    compileWordToAig19 m = some h19 := by
  unfold fastRevCompileWordToAig19 at h; unfold compileWordToAig19
  rcases hcore : fastRevCompileWordCore m with _ | ⟨slot', r', t'⟩
  · simp [hcore] at h
  simp only [hcore, Option.some.injEq] at h
  obtain ⟨env', hl', hslot', hbd', hm', heCore⟩ := fastRevCompileWordCore_toAig m hcore
  rw [heCore, Option.some.injEq, ← h]
  simp [mkAigerSeqOfEnv, fastMkAigerSeq, RevAig.toAig, hl',
    revFlattenHVecLits_toArray, fastReadHVecLits_eq hm' hslot' hbd',
    fastReadBadLits_toArray hm' hslot' hbd']

theorem revCompileWordToAigSeq_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {g : AigerSeq}
    (h : revCompileWordToAigSeq m = some g) :
    compileWordToAigSeq m = some g :=
  fastRevCompileWordToAigSeq_eq m h

theorem revCompileWordToAig19_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {h19 : Aiger19}
    (h : revCompileWordToAig19 m = some h19) :
    compileWordToAig19 m = some h19 :=
  fastRevCompileWordToAig19_eq m h

theorem checkAigSeqEq_sound {opt : Option AigerSeq} {b : AigerSeq}
    (h : checkAigSeqEq opt b = true) : opt = some b := by
  cases opt with
  | none => cases h
  | some g =>
    cases g; cases b
    simp only [checkAigSeqEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hln⟩, hlr⟩, hos⟩, han⟩
    congr 1; congr 1
    · exact Array.toList_inj.mp hln
    · exact Array.toList_inj.mp hlr
    · exact Array.toList_inj.mp hos
    · exact Array.toList_inj.mp han

theorem checkAig19Eq_sound {opt : Option Aiger19} {b : Aiger19}
    (h : checkAig19Eq opt b = true) : opt = some b := by
  cases opt with
  | none => cases h
  | some g =>
    cases g; cases b
    simp only [checkAig19Eq, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨hbase, hbad⟩, hcons⟩, hjust⟩, hfair⟩, hnf⟩
    have hbase' : _ = _ := Option.some.inj (checkAigSeqEq_sound hbase)
    simp only [beq_iff_eq] at hbad hcons hjust hfair hnf
    have h1 := Array.toList_inj.mp hbad
    have h2 := Array.toList_inj.mp hcons
    have h3 := Array.toList_inj.mp hfair
    subst hbase' h1 h2 hjust h3 hnf
    rfl

theorem checkLowerEq_sound {res : Except String (Aig × Array UInt32 × Array UInt32)}
    {aig : Aig} {nx ou : Array UInt32} (h : checkLowerEq res aig nx ou = true) :
    res = .ok (aig, nx, ou) := by
  cases res with
  | error _ => cases h
  | ok p =>
    rcases p with ⟨⟨nPi, nodes⟩, nx', ou'⟩; cases aig
    simp only [checkLowerEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, hnd⟩, hnx⟩, hou⟩
    have h1 := Array.toList_inj.mp hnd
    have h2 := Array.toList_inj.mp hnx
    have h3 := Array.toList_inj.mp hou
    subst h1 h2 h3; rfl

theorem checkCecProbEq_sound {p q : CecProb} (h : checkCecProbEq p q = true) : p = q := by
  cases p with | mk g1 os1 =>
  cases q with | mk g2 os2 =>
  cases g1; cases g2
  simp only [checkCecProbEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, hns⟩, rfl⟩
  have h1 := Array.toList_inj.mp hns
  subst h1; rfl

theorem checkOptCecProbEq_sound {opt : Option CecProb} {q : CecProb}
    (h : checkOptCecProbEq opt q = true) : opt = some q := by
  cases opt with
  | none => cases h
  | some _ => exact congrArg some (checkCecProbEq_sound h)

end

end LeanQbe.T.Examples.Quartz.Backend
