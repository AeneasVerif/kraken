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

private theorem isSome_false_of_isNone {α : Type} {o : Option α} (h : o.isNone = true) :
    o.isSome = false := by
  cases o <;> simp_all

private theorem insertUniqueTree_spec :
    ∀ (xs : List Nat) (t t' : RadixTree Bool),
      insertUniqueTree t xs = some t' →
      xs.Nodup ∧ (∀ x ∈ xs, x < u32Bound ∧ (t.get? x).isNone = true) ∧
      (∀ k < u32Bound, (t'.get? k).isSome = (xs.contains k || (t.get? k).isSome))
  | [], _, t', h => by
    cases Option.some.inj h
    exact ⟨List.nodup_nil, fun _ hx => (by cases hx), fun _ _ => rfl⟩
  | x :: xs, t, t', h => by
    dsimp only [insertUniqueTree] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
      obtain ⟨hnd, hxs, hget⟩ := insertUniqueTree_spec xs (t.insert x true) t' h
      have hxNotIn : x ∉ xs := fun hx => by
        have hnone := (hxs x hx).2
        rw [radixGet_insert_same t true hcond.1] at hnone; simp at hnone
      refine ⟨List.nodup_cons.mpr ⟨hxNotIn, hnd⟩, fun y hy => ?_, fun k hk => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hmem
        · exact hcond
        · obtain ⟨hy1, hy2⟩ := hxs y hmem
          rw [radixGet_insert_ne t true hcond.1 hy1 (fun hxy => hxNotIn (hxy ▸ hmem))] at hy2
          exact ⟨hy1, hy2⟩
      · rw [hget k hk]
        by_cases hkx : k = x
        · subst hkx; simp [radixGet_insert_same t true hcond.1]
        · rw [radixGet_insert_ne t true hcond.1 hk (Ne.symm hkx)]; simp [hkx]
    · cases h

private theorem fastIsTopoGo_spec :
    ∀ (ds : List CombNetDriver) (t : RadixTree Bool),
      fastIsTopoGo ds = some t →
      isTopoDrivers ds = true ∧
      (∀ k < u32Bound, (t.get? k).isSome = ds.any (fun d => d.outId == k))
  | [], _, h => by cases Option.some.inj h; exact ⟨rfl, fun _ _ => rfl⟩
  | d :: ds, t, h => by
    dsimp only [fastIsTopoGo] at h
    rcases hrec : fastIsTopoGo ds with _ | after
    · rw [hrec] at h; cases h
    rw [hrec] at h; dsimp only at h
    split at h
    · next hcond =>
      cases Option.some.inj h
      simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hcond
      rcases hcond with ⟨⟨hbd, hOutNone⟩, hDeps⟩
      obtain ⟨hTail, hAfter⟩ := fastIsTopoGo_spec ds after hrec
      have hNoOut : ds.any (fun d' => d'.outId == d.outId) = false :=
        (hAfter d.outId hbd).symm.trans (isSome_false_of_isNone hOutNone)
      refine ⟨?_, fun k hk => ?_⟩
      · simp only [isTopoDrivers, hNoOut, Bool.not_false, Bool.true_and, hTail, Bool.and_true,
          List.all_eq_true]
        intro dep hdep
        have ⟨⟨hdepBd, hdepNe⟩, hdepNone⟩ := hDeps dep hdep
        rw [hdepNe, (hAfter dep hdepBd).symm.trans (isSome_false_of_isNone hdepNone)]; rfl
      · by_cases hkd : k = d.outId
        · subst hkd; simp [radixGet_insert_same after true hbd]
        · rw [radixGet_insert_ne after true hbd hk (Ne.symm hkd), hAfter k hk]
          simp [List.any_cons, beq_false_of_ne (Ne.symm hkd)]
    · cases h

theorem fastCheckElabWf_sound {nl : ElabNetlist} (h : fastCheckElabWf nl = true) :
    checkElabWf nl = true := by
  unfold fastCheckElabWf at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hpiOk, hpoOk⟩, hflOk⟩, hdrvOk⟩, hsrcOk⟩, htopoOk⟩
  have hTopo : isTopoDrivers nl.drivers = true := by
    rcases ht : fastIsTopoGo nl.drivers with _ | t
    · simp [ht] at htopoOk
    · exact (fastIsTopoGo_spec nl.drivers t ht).1
  have hSrc : checkSourcesWf nl = true := by
    rcases hpi : insertUniqueTree .empty nl.piIds.toList with _ | piTree
    · simp [hpi] at hsrcOk
    simp only [hpi] at hsrcOk
    rcases hq : insertUniqueTree piTree (nl.flops.toList.map (·.qId)) with _ | srcTree
    · simp [hq] at hsrcOk
    simp only [hq, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at hsrcOk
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
      obtain ⟨hdBd, hdNone⟩ := hsrcOk d hd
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
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hpiNd, hqNd⟩, hdisj⟩, hdrvDisj⟩
  unfold checkElabWf
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hpiOk, hpoOk⟩, hflOk⟩, hdrvOk⟩, hSrc⟩, hTopo⟩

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
  | error _ => simp [hrm, bind, Except.bind] at h
  | ok p =>
    rcases p with ⟨r1, v⟩
    simp only [hrm, bind, Except.bind] at h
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
  | none => simp [hrm] at h
  | some p =>
    rcases p with ⟨r1, v⟩
    rcases (by simpa [hrm] using h : r1 = r' ∧ f v = out) with ⟨rfl, rfl⟩
    obtain ⟨hl1, ham⟩ := h1 r1 v hrm
    exact ⟨hl1, by simp [ham]⟩

private theorem revOfAig_map_toAig {α : Type} (am : Option (Aig × α)) :
    OptToAig (am.map fun p => (RevAig.ofAig p.1, p.2)) am := by
  intro r' out h
  cases ham : am with
  | none => simp [ham] at h
  | some p =>
    rcases p with ⟨g1, v⟩
    rcases (by simpa [ham] using h : RevAig.ofAig g1 = r' ∧ v = out) with ⟨rfl, rfl⟩
    obtain ⟨hl1, ht1⟩ := RevAig.ofAig_props g1
    exact ⟨hl1, by simp [ht1]⟩

/-! ### `fastLowerElabToAig_eq` Lockstep Simulation -/

private theorem revEmitAnd_toAig {r : RevAig} (lhs rhs : UInt32)
    (hlen : r.gatesRev.length = r.nGates) :
    ExceptToAig (revEmitAnd r lhs rhs) (emitAnd r.toAig lhs rhs) := by
  intro r' out h
  have hsz : r.toAig.nodes.size = r.nGates := by simp [RevAig.toAig, hlen]
  unfold revEmitAnd at h; unfold emitAnd
  rw [show r.toAig.A = r.nPi from rfl, hsz]
  repeat (first
    | split at h
    | (cases h; try simp_all [RevAig.toAig, Aig.pushNode]))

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

private theorem insertPairsRight_get (numNets : Nat) (hbd : numNets < u32Bound) :
    ∀ (ps : List (Nat × UInt32)) (t : RadixTree UInt32) (id : Nat),
      id < numNets →
      (insertPairsRight numNets ps t).get? id =
        match ps.find? (fun p => p.1 == id) with
        | some p => some p.2
        | none => t.get? id
  | [], _, _, _ => rfl
  | (k, v) :: rest, t, id, hid => by
    dsimp only [insertPairsRight]
    by_cases hkid : k == id
    · cases (beq_iff_eq.mp hkid)
      simp only [hid, ↓reduceIte]
      rw [List.find?_cons_of_pos (p := fun p : Nat × UInt32 => p.1 == k) (by simp)]
      exact radixGet_insert_same _ v (Nat.lt_trans hid hbd)
    · have hkf : (k == id) = false := Bool.eq_false_iff.mpr hkid
      have hne : k ≠ id := fun h => by subst h; simp at hkf
      rw [List.find?_cons_of_neg (by simpa using hkf)]
      split
      · rw [radixGet_insert_ne _ v (by omega) (by omega) hne]
        exact insertPairsRight_get numNets hbd rest t id hid
      · exact insertPairsRight_get numNets hbd rest t id hid

private theorem list_find_map_eq {α : Type} (xs : List α) (key : α → Nat) (val : α → UInt32)
    (id : Nat) :
    (xs.map fun x => (key x, val x)).find? (fun p => p.1 == id) =
      (xs.find? fun x => key x == id).map fun x => (key x, val x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (key x == id) = true <;>
      simp [List.find?_cons_of_pos, List.find?_cons_of_neg, h, ih]

private theorem initLitTree_matches (nl : ElabNetlist) (hbd : nl.numNets < u32Bound) :
    LitTreeMatches nl.numNets (initLitTree nl) (initLitMap nl) := by
  refine ⟨by simp [initLitMap], fun id => ?_⟩
  unfold treeGetLit
  by_cases hid : id < nl.numNets
  · simp only [hid, ↓reduceIte]
    have hsz : id < (initLitMap nl).size := by simp [initLitMap, hid]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
    simp only [initLitTree, initLitMap, Array.getElem_ofFn,
      insertPairsRight_get nl.numNets hbd _ _ id hid, list_find_map_eq]
    cases (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
    | some _ => simp
    | none =>
      cases (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
      | none => rfl
      | some _ => simp
  · simp only [hid, ↓reduceIte]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp [initLitMap]; omega)]; rfl

private theorem revLowerNetSig_eq {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) (s : NetSig) :
    revLowerNetSig numNets t s = lowerNetSig lm s := by
  cases s with
  | const b => cases b <;> rfl
  | net id => exact hm.2 id

private theorem revLowerCombExpr_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) :
    ∀ (e : CombNetExpr) {r : RevAig}, r.gatesRev.length = r.nGates →
      ExceptToAig (revLowerCombExpr numNets r t e) (lowerCombExpr r.toAig lm e)
  | .const false, _, hl => except_pure_toAig hl
  | .const true, _, hl => except_pure_toAig hl
  | .net id, _, hl => by
    dsimp only [revLowerCombExpr, lowerCombExpr]; rw [hm.2 id]; exact except_pure_toAig hl
  | .not e, _, hl =>
    except_bind_toAig (revLowerCombExpr_toAig hm e hl) fun hl1 => except_pure_toAig hl1
  | .and a b, _, hl =>
    except_bind_toAig (revLowerCombExpr_toAig hm a hl) fun hl1 =>
    except_bind_toAig (revLowerCombExpr_toAig hm b hl1) fun hl2 => revEmitAnd_toAig _ _ hl2
  | .or a b, _, hl =>
    except_bind_toAig (revLowerCombExpr_toAig hm a hl) fun hl1 =>
    except_bind_toAig (revLowerCombExpr_toAig hm b hl1) fun hl2 => revEmitOr_toAig _ _ hl2
  | .xor a b, _, hl =>
    except_bind_toAig (revLowerCombExpr_toAig hm a hl) fun hl1 =>
    except_bind_toAig (revLowerCombExpr_toAig hm b hl1) fun hl2 => revEmitXor_toAig _ _ hl2
  | .ite c a b, _, hl =>
    except_bind_toAig (revLowerCombExpr_toAig hm c hl) fun hl1 =>
    except_bind_toAig (revLowerCombExpr_toAig hm a hl1) fun hl2 =>
    except_bind_toAig (revLowerCombExpr_toAig hm b hl2) fun hl3 => revEmitIte_toAig _ _ _ hl3

private theorem revLowerDrivers_toAig (numNets : Nat) (hbd : numNets < u32Bound) :
    ∀ (ds : List CombNetDriver) {r r' : RevAig} {t t' : RadixTree UInt32} {lm : Array UInt32},
      r.gatesRev.length = r.nGates →
      LitTreeMatches numNets t lm →
      revLowerDrivers numNets r t ds = .ok (r', t') →
      ∃ lm', r'.gatesRev.length = r'.nGates ∧ LitTreeMatches numNets t' lm' ∧
        lowerDrivers r.toAig lm ds = .ok (r'.toAig, lm')
  | [], _, _, _, _, lm, hl, hm, h => by
    rcases Except.ok.inj h with ⟨rfl, rfl⟩; exact ⟨lm, hl, hm, rfl⟩
  | d :: ds, r, _, t, _, lm, hl, hm, h => by
    dsimp only [revLowerDrivers] at h; dsimp only [lowerDrivers]
    rcases h1 : revLowerCombExpr numNets r t d.expr with _ | p1
    · rw [h1] at h; cases h
    rw [h1] at h; dsimp only [bind, Except.bind] at h
    obtain ⟨hl1, he1⟩ := revLowerCombExpr_toAig hm d.expr hl p1.1 p1.2 h1
    let lm1 := if hlt : d.outId < lm.size then lm.set d.outId p1.2 hlt else lm
    let t1 := if d.outId < numNets then t.insert d.outId p1.2 else t
    have hm1 : LitTreeMatches numNets t1 lm1 := by
      by_cases hlt : d.outId < numNets
      · have hltLm : d.outId < lm.size := hm.1 ▸ hlt
        refine ⟨by simp [lm1, hlt, hm.1], fun id => ?_⟩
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
                (Ne.symm heq), Array.getElem_set_ne hltLm (hm.1 ▸ hid) (Ne.symm heq)]
            have hprev := hm.2 id; simp only [treeGetLit, hid, ↓reduceIte] at hprev
            rw [hprev, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hm.1 ▸ hid)]; rfl
        · simp only [hid, ↓reduceIte]
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp [hm.1]; omega)]; rfl
      · simpa [t1, lm1, hlt, hm.1] using hm
    obtain ⟨lm', hl', hm', hrec⟩ := revLowerDrivers_toAig numNets hbd ds hl1 hm1 h
    exact ⟨lm', hl', hm', by simpa [he1, bind, Except.bind] using hrec⟩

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
    (hm : LitTreeMatches numNets t lm) :
    ∀ (es : List ElabEnable) {r : RevAig}, r.gatesRev.length = r.nGates →
      ExceptToAig (revLowerEnableList numNets r t es) (lowerEnableList r.toAig lm es)
  | [], _, hl => except_pure_toAig hl
  | e :: es, _, hl =>
    except_bind_toAig (revLowerEnable_toAig hm e hl) fun hl1 =>
    except_bind_toAig (revLowerEnableList_toAig hm es hl1) fun hl2 =>
    revEmitAnd_toAig _ _ hl2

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
  split
  · exact revEmitIte_toAig _ _ _ hl
  · exact except_pure_toAig hl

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

private theorem revLowerFlopsAux_toAig {numNets : Nat} {t : RadixTree UInt32} {lm : Array UInt32}
    (hm : LitTreeMatches numNets t lm) :
    ∀ (fs : List ElabFlop) {r r' : RevAig} {accRev outRev : List UInt32},
      r.gatesRev.length = r.nGates →
      revLowerFlopsAux numNets r t accRev fs = .ok (r', outRev) →
      r'.gatesRev.length = r'.nGates ∧
        lowerFlopsAux r.toAig lm accRev.reverse.toArray fs =
          .ok (r'.toAig, outRev.reverse.toArray)
  | [], _, _, _, _, hl, h => by rcases Except.ok.inj h with ⟨rfl, rfl⟩; exact ⟨hl, rfl⟩
  | f :: fs, r, _, accRev, _, hl, h => by
    dsimp only [revLowerFlopsAux] at h; dsimp only [lowerFlopsAux]
    rcases h1 : revLowerFlopNext numNets r t f with _ | p1
    · rw [h1] at h; cases h
    rw [h1] at h; dsimp only [bind, Except.bind] at h
    obtain ⟨hl1, he1⟩ := revLowerFlopNext_toAig hm f hl p1.1 p1.2 h1
    obtain ⟨hl2, he2⟩ := revLowerFlopsAux_toAig hm fs hl1 h
    have hpush : accRev.reverse.toArray.push p1.2 = (p1.2 :: accRev).reverse.toArray := by
      apply Array.toList_inj.mp; simp
    rw [he1]; dsimp only [bind, Except.bind]; rw [hpush]
    exact ⟨hl2, he2⟩

theorem fastLowerElabToAig_eq {nl : ElabNetlist} (hbd : nl.numNets < u32Bound)
    {res : Aig × Array UInt32 × Array UInt32}
    (h : fastLowerElabToAig nl = .ok res) :
    lowerElabToAig nl = .ok res := by
  unfold fastLowerElabToAig at h; unfold lowerElabToAig
  by_cases hcap : !(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcap)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcap)] at h ⊢; dsimp only [bind, Except.bind] at h ⊢
  let r0 : RevAig := { nPi := nl.piIds.size + nl.flops.size, nGates := 0, gatesRev := [] }
  rcases h1 : revLowerDrivers nl.numNets r0 (initLitTree nl) nl.drivers with _ | p1
  · change (revLowerDrivers nl.numNets r0 (initLitTree nl) nl.drivers >>= _) = _ at h
    rw [h1] at h; cases h
  change (revLowerDrivers nl.numNets r0 (initLitTree nl) nl.drivers >>= _) = _ at h
  rw [h1] at h; dsimp only [bind, Except.bind] at h
  obtain ⟨lm1, hl1, hm1, he1⟩ :=
    revLowerDrivers_toAig nl.numNets hbd nl.drivers rfl (initLitTree_matches nl hbd) h1
  rcases h2 : revLowerFlopsAux nl.numNets p1.1 p1.2 [] nl.flops.toList with _ | p2
  · rw [h2] at h; cases h
  rw [h2] at h; dsimp only [bind, Except.bind] at h
  cases Except.ok.inj h
  obtain ⟨_, he2⟩ := revLowerFlopsAux_toAig hm1 nl.flops.toList hl1 h2
  have h0 : r0.toAig = ({ A := nl.piIds.size + nl.flops.size, nodes := #[] } : Aig) := rfl
  rw [h0] at he1; rw [he1]; dsimp only
  simp only [show ([] : List UInt32).reverse.toArray = #[] from rfl] at he2
  rw [he2]; dsimp only
  congr 1; congr 1; congr 1; apply Array.toList_inj.mp; simp only [Array.toList_map]
  exact List.map_congr_left fun s _ => (revLowerNetSig_eq hm1 s).symm

/-! ### `fastRevCompileWordToAigSeq_eq` & `fastRevCompileWordToAig19_eq` Lockstep Simulation -/

local macro "opt_bind" h:term " with " r:term:max v:term:max hl:term:max : tactic =>
  `(tactic| (
    refine option_bind_toAig $h (fun _ _ _ => nofun) fun $r $v $hl => ?_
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
  · rw [List.drop_eq_getElem_cons (by simpa using h)]
    dsimp only [peelHead]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some,
      Array.getElem_toList]
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    dsimp only [peelHead]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]

private theorem revBlastZipWithGo_toAig
    {rStep : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32)}
    {aStep : Aig → UInt32 → UInt32 → Option (Aig × UInt32)}
    (hStep : ∀ {r : RevAig} (a b : UInt32), r.gatesRev.length = r.nGates →
      OptToAig (rStep r a b) (aStep r.toAig a b))
    (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) {r : RevAig} (accRev : List UInt32),
      r.gatesRev.length = r.nGates →
      OptToAig (revBlastZipWithGo rStep rem (lhs.toList.drop idx) (rhs.toList.drop idx) r accRev)
               (blastZipWithGo aStep lhs rhs rem idx r.toAig accRev.reverse.toArray)
  | 0, _, _, _, hl => option_pure_toAig hl
  | rem + 1, idx, r, accRev, hl => by
    intro r' out h
    dsimp only [revBlastZipWithGo] at h; dsimp only [blastZipWithGo]
    rw [peel_drop_eq lhs idx, peel_drop_eq rhs idx] at h; dsimp only at h
    rcases h1 : rStep r (lhs.getD idx 0) (rhs.getD idx 0) with _ | p1
    · rw [h1] at h; cases h
    rw [h1] at h; dsimp only at h
    obtain ⟨hl1, he1⟩ := hStep _ _ hl p1.1 p1.2 h1
    rw [he1]; dsimp only
    rw [show accRev.reverse.toArray.push p1.2 = (p1.2 :: accRev).reverse.toArray by
      apply Array.toList_inj.mp; simp]
    exact revBlastZipWithGo_toAig hStep lhs rhs rem (idx + 1) (p1.2 :: accRev) hl1 r' out h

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

private theorem revBlastAddCarryGo_toAig (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) {r : RevAig} (carry : UInt32) (accRev : List UInt32),
      r.gatesRev.length = r.nGates →
      OptToAig (revBlastAddCarryGo rem (lhs.toList.drop idx) (rhs.toList.drop idx) r carry accRev)
               (blastAddCarryGo lhs rhs rem idx r.toAig carry accRev.reverse.toArray)
  | 0, _, _, _, _, hl => option_pure_toAig hl
  | rem + 1, idx, r, carry, accRev, hl => by
    intro r' out h
    dsimp only [revBlastAddCarryGo] at h; dsimp only [blastAddCarryGo]
    rw [peel_drop_eq lhs idx, peel_drop_eq rhs idx] at h; dsimp only at h
    rcases h1 : revBlastFullAdder r (lhs.getD idx 0) (rhs.getD idx 0) carry with _ | p1
    · rw [h1] at h; cases h
    rw [h1] at h; dsimp only at h
    obtain ⟨hl1, he1⟩ := revBlastFullAdder_toAig _ _ _ hl p1.1 p1.2 h1
    rw [he1]; dsimp only
    rw [show accRev.reverse.toArray.push p1.2.1 = (p1.2.1 :: accRev).reverse.toArray by
      apply Array.toList_inj.mp; simp]
    exact revBlastAddCarryGo_toAig lhs rhs rem (idx + 1) p1.2.2 (p1.2.1 :: accRev) hl1 r' out h

private theorem revBlastEqGo_toAig (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) {r : RevAig} (acc : UInt32),
      r.gatesRev.length = r.nGates →
      OptToAig (revBlastEqGo rem (lhs.toList.drop idx) (rhs.toList.drop idx) r acc)
               (blastEqGo lhs rhs rem idx r.toAig acc)
  | 0, _, _, _, hl => option_pure_toAig hl
  | rem + 1, idx, _, acc, hl => by
    dsimp only [revBlastEqGo, blastEqGo]
    rw [peel_drop_eq lhs idx, peel_drop_eq rhs idx]; dsimp only
    opt_bind (revMkBeqChecked_toAig (lhs.getD idx 0) (rhs.getD idx 0) hl) with _ eqBit hl1
    opt_bind (revMkAndChecked_sim acc eqBit hl1) with _ acc' hl2
    exact revBlastEqGo_toAig lhs rhs rem (idx + 1) acc' hl2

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

private theorem fastRevCompileWordOp_toAig {slot : Nat} {t : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound)
    {r : RevAig} (op : WordOp) (hl : r.gatesRev.length = r.nGates) :
    OptToAig (fastRevCompileWordOp slot r t op) (compileWordOp r.toAig env op) := by
  have hlk := fun w idx => fastLookupLitVecBounded_eq hm hslot hbd w idx
  have hnil : ([] : List UInt32).reverse.toArray = #[] := rfl
  cases op <;> dsimp only [fastRevCompileWordOp, compileWordOp]
  case const => exact option_pure_toAig hl
  case not | extract | concat | zext | sext | rep =>
    simp only [hlk]; exact option_pure_toAig hl
  case and w a b =>
    simpa only [blastAndVec, hlk, hnil, List.drop_zero] using
      revBlastZipWithGo_toAig revMkAndChecked_sim
        (lookupLitVec env w a) (lookupLitVec env w b) w 0 [] hl
  case or w a b =>
    simpa only [blastOrVec, hlk, hnil, List.drop_zero] using
      revBlastZipWithGo_toAig revMkOrChecked_toAig
        (lookupLitVec env w a) (lookupLitVec env w b) w 0 [] hl
  case xor w a b =>
    simpa only [blastXorVec, hlk, hnil, List.drop_zero] using
      revBlastZipWithGo_toAig revMkXorChecked_toAig
        (lookupLitVec env w a) (lookupLitVec env w b) w 0 [] hl
  case add w a b =>
    simpa only [blastAddVec_eq_map, hlk, hnil, List.drop_zero] using
      option_map_toAig (fun p => p.1)
        (revBlastAddCarryGo_toAig (lookupLitVec env w a) (lookupLitVec env w b) w 0 0 [] hl)
  case sub w a b =>
    simpa only [blastSubVec_eq_map, hlk, hnil, List.drop_zero] using
      option_map_toAig (fun p => p.1)
        (revBlastAddCarryGo_toAig (lookupLitVec env w a)
          (blastNotVec w (lookupLitVec env w b)) w 0 1 [] hl)
  case mul | shl | lshr | ashr =>
    simp only [hlk]; exact revOfAig_map_toAig _
  case eq w a b =>
    simpa only [blastEqVec, hlk, List.drop_zero] using
      option_map_toAig bitToVec1
        (revBlastEqGo_toAig (lookupLitVec env w a) (lookupLitVec env w b) w 0 1 hl)
  case ult w a b =>
    simpa only [blastUltVec_map_eq, hlk, hnil, List.drop_zero] using
      option_map_toAig (fun p => bitToVec1 (p.2 ^^^ 1))
        (revBlastAddCarryGo_toAig (lookupLitVec env w a)
          (blastNotVec w (lookupLitVec env w b)) w 0 1 [] hl)
  case slt w a b =>
    cases w with
    | zero =>
      dsimp only [blastSltVec]; exact option_pure_toAig hl
    | succ k =>
      dsimp only
      simpa only [blastSltVec, beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, blastUltVec_map_eq,
        hlk, hnil, List.drop_zero] using
        option_map_toAig (fun p => bitToVec1 (p.2 ^^^ 1))
          (revBlastAddCarryGo_toAig (flipMsbVec (k + 1) (lookupLitVec env (k + 1) a))
            (blastNotVec (k + 1) (flipMsbVec (k + 1) (lookupLitVec env (k + 1) b)))
            (k + 1) 0 1 [] hl)
  case ite w c tIdx fIdx =>
    have hcond : (peelHead (lookupLitVec env 1 c).toList).1 = (lookupLitVec env 1 c).getD 0 0 := by
      simpa only [List.drop_zero] using congrArg Prod.fst (peel_drop_eq (lookupLitVec env 1 c) 0)
    simpa only [blastMuxVec, hlk, hcond, hnil, List.drop_zero] using
      revBlastZipWithGo_toAig
        (aStep := fun gCur a b => mkIteChecked gCur ((lookupLitVec env 1 c).getD 0 0) a b)
        (fun a b hr => revMkIteChecked_toAig _ a b hr)
        (lookupLitVec env w tIdx) (lookupLitVec env w fIdx) w 0 [] hl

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
    rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
    exact ⟨env, hl, hslot, by simpa using hbd, hm, rfl⟩
  | op :: rest, slot, _, r, _, t, _, env, hl, hm, hslot, hbd, h => by
    dsimp only [fastRevCompileWordRange] at h; dsimp only [compileWordRange]
    simp only [List.length_cons] at hbd
    rcases h1 : fastRevCompileWordOp slot r t op with _ | p1
    · rw [h1] at h; cases h
    rw [h1] at h; dsimp only at h
    obtain ⟨hl1, he1⟩ := fastRevCompileWordOp_toAig hm hslot (by omega) op hl p1.1 p1.2 h1
    rw [he1]; dsimp only
    have hpush : TreeMatchesEnv (t.insert slot ⟨op.outWidth, p1.2⟩)
        (env.push ⟨op.outWidth, p1.2⟩) :=
      hslot ▸ treeMatchesEnv_push hm (by omega) ⟨op.outWidth, p1.2⟩
    exact fastRevCompileWordRange_toAig rest hl1 hpush
      (by simp [hslot]) (by simp only [Array.size_push]; omega) h

private theorem revFlattenHVecLits_toArray :
    {ws : List Nat} → (lvs : HVec LitVec ws) →
      (revFlattenHVecLits lvs).toArray = flattenHVecLits lvs
  | [], () => rfl
  | _ :: _, (_, rest) => by
    apply Array.toList_inj.mp
    dsimp only [revFlattenHVecLits, flattenHVecLits]
    simp [← revFlattenHVecLits_toArray rest]

private theorem fastReadHVecLits_eq {slot : Nat} {t : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound) (slots : Array Nat) :
    ∀ (ws : List Nat) (k : Nat),
      fastReadHVecLits slot t slots ws k = readHVecLits env slots ws k
  | [], _ => rfl
  | w :: ws, k => by
    dsimp only [fastReadHVecLits, readHVecLits]
    rw [fastLookupLitVecBounded_eq hm hslot hbd,
      fastReadHVecLits_eq hm hslot hbd slots ws (k + 1)]

private theorem fastReadBadLits_toArray {slot : Nat} {t : RadixTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound) (badSlots : Array Nat) :
    (fastReadBadLits slot t badSlots.toList).toArray = readBadLits env badSlots := by
  apply Array.toList_inj.mp
  simp only [fastReadBadLits, readBadLits, Array.toList_map]
  refine List.map_congr_left fun s _ => ?_
  rw [fastLookupLitVecBounded_eq hm hslot hbd]
  simpa only [List.drop_zero] using congrArg Prod.fst (peel_drop_eq (lookupLitVec env 1 s) 0)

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
    simp only [Nat.ble_eq.mpr hleAig, ↓reduceIte]
    have hp1 := pushHVecTree_matches (allocHVec 1 In) .empty (#[] : Array (Σ w, LitVec w))
      treeMatchesEnv_empty (by simp; omega)
    dsimp only [Array.size_empty] at hp1
    let pIn := pushHVecTree (allocHVec 1 In) 0 .empty
    let envIn := pushHVec (allocHVec 1 In) (#[] : Array (Σ w, LitVec w))
    have hp2 := pushHVecTree_matches (allocHVec (1 + In.sum) Reg) pIn.2 envIn
      hp1.2.2 (by rw [hp1.2.1]; omega)
    rw [← hp1.1] at hp2
    exact fastRevCompileWordRange_toAig m.stmts.toList
      (r := { nPi := In.sum + Reg.sum, nGates := 0, gatesRev := [] })
      rfl hp2.2.2 hp2.1 (by rw [hp2.2.1, hp1.1, hp1.2.1]; simpa using hleSlots) h
  · cases h

theorem fastRevCompileWordToAigSeq_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {g : AigerSeq}
    (h : fastRevCompileWordToAigSeq m = some g) :
    compileWordToAigSeq m = some g := by
  unfold fastRevCompileWordToAigSeq at h; unfold compileWordToAigSeq
  rcases hcore : fastRevCompileWordCore m with _ | ⟨slot', r', t'⟩
  · rw [hcore] at h; cases h
  rw [hcore] at h; dsimp only at h; cases Option.some.inj h
  obtain ⟨env', hl', hslot', hbd', hm', heCore⟩ := fastRevCompileWordCore_toAig m hcore
  rw [heCore, Option.some.injEq]
  simp [mkAigerSeqOfEnv, fastMkAigerSeq, RevAig.toAig, hl',
    revFlattenHVecLits_toArray, fastReadHVecLits_eq hm' hslot' hbd']

theorem fastRevCompileWordToAig19_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {h19 : Aiger19}
    (h : fastRevCompileWordToAig19 m = some h19) :
    compileWordToAig19 m = some h19 := by
  unfold fastRevCompileWordToAig19 at h; unfold compileWordToAig19
  rcases hcore : fastRevCompileWordCore m with _ | ⟨slot', r', t'⟩
  · rw [hcore] at h; cases h
  rw [hcore] at h; dsimp only at h; cases Option.some.inj h
  obtain ⟨env', hl', hslot', hbd', hm', heCore⟩ := fastRevCompileWordCore_toAig m hcore
  rw [heCore, Option.some.injEq]
  simp [mkAigerSeqOfEnv, fastMkAigerSeq, RevAig.toAig, hl',
    revFlattenHVecLits_toArray, fastReadHVecLits_eq hm' hslot' hbd',
    fastReadBadLits_toArray hm' hslot' hbd']

/-! ### Soundness of Single-Pass Destructuring Equality Checkers -/

theorem checkAigSeqEq_sound {opt : Option AigerSeq} {b : AigerSeq}
    (h : checkAigSeqEq opt b = true) : opt = some b := by
  rcases opt with _ | ⟨i, l, o, a, ln, lr, os, an⟩
  · cases h
  cases b; dsimp only [checkAigSeqEq] at h; simp_all

theorem checkAig19Eq_sound {opt : Option Aiger19} {b : Aiger19}
    (h : checkAig19Eq opt b = true) : opt = some b := by
  rcases opt with _ | ⟨base, bad, cons, justice, fair, nf⟩
  · cases h
  cases b
  dsimp only [checkAig19Eq] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hbase, hbad⟩, hcons⟩, hjust⟩, hfair⟩, hnf⟩
  cases Option.some.inj (checkAigSeqEq_sound hbase)
  simp_all

theorem checkLowerEq_sound {res : Except String (Aig × Array UInt32 × Array UInt32)}
    {aig : Aig} {nx ou : Array UInt32} (h : checkLowerEq res aig nx ou = true) :
    res = .ok (aig, nx, ou) := by
  rcases res with _ | ⟨⟨nPi, nodes⟩, nx', ou'⟩
  · cases h
  cases aig; dsimp only [checkLowerEq] at h; simp_all

theorem checkCecProbEq_sound {p q : CecProb} (h : checkCecProbEq p q = true) : p = q := by
  rcases p with ⟨⟨_, _⟩, _⟩; rcases q with ⟨⟨_, _⟩, _⟩
  dsimp only [checkCecProbEq] at h; simp_all

theorem checkOptCecProbEq_sound {opt : Option CecProb} {q : CecProb}
    (h : checkOptCecProbEq opt q = true) : opt = some q := by
  rcases opt with _ | p
  · cases h
  exact congrArg some (checkCecProbEq_sound h)

end

end LeanQbe.T.Examples.Quartz.Backend
