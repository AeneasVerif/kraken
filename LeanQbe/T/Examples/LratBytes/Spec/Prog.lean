/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Unit
public import LeanQbe.T.Examples.LratBytes.Ref.Format
public import LeanQbe.T.Logic.ZeroTerm
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Data.HashMap.Basic

/-!
# Coalesced Pure Specification & Executable Mirror for `LratBytes` (`LratBytes.Spec.Prog`)

Defines (`0` theorems, `0` `[P-Spec]` violations):
1. Structural executable mirror `runLratCheckBytes` (`parseClausePure`, `parseBodyPure`,
   `readLeb128Pure`, `decodeZigZag`, `readAddLitsPure`, `rupPhase1Pure`, `rupInnerPure`,
   `consumeHintsPure`, `rupPhase2Aux`, `rupCheckPure`, `ratExhaustivePure`, `ratCheckPure`,
   `clausePhase2Aux`, `clauseCheckPure`, `delLoopAux`, `checkPrfPure`, `initClauseTable`).
2. Workspace geometry and memory invariants (`WorkCfg`, `TableRel`, `WorkState`, `wsFixed`,
   `PState`).
3. All `8` per-function `: Spec` contracts (`lbParseDimacsHeaderSpec`, `lbParseDimacsBodySpec`,
   `lbReadAddLitsSpec`, `lbRatExhaustiveSpec`, `lbRatCheckSpec`, `lbRupCheckSpec`,
   `lbCheckPrfSpec`, `lratCheckBytesExactSpec`) and the canonical `Spec.Prog.specs` table.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.ProofUtil

/-! ## 0. Literal Representation & Partial Boolean Assignments -/

/-- Partial Boolean assignment mapping atom indices to `Bool`. -/
structure Assignment where
  assign : Std.HashMap Nat Bool

namespace Assignment

def empty : Assignment := ⟨{}⟩

def get? (a : Assignment) (atom : Nat) : Option Bool :=
  a.assign[atom]?

def insert (a : Assignment) (atom : Nat) (b : Bool) : Assignment :=
  ⟨a.assign.insert atom b⟩

def toCNF (a : Assignment) : CNF Nat :=
  a.assign.toList.foldl (init := .empty) fun acc p =>
    acc.add (.unit p.1 p.2)

end Assignment

/-- Absolute value of a signed 64-bit word (`lit < 0 ? -lit : lit`). -/
def bvAbs (lit : BitVec 64) : BitVec 64 :=
  if lit.slt 0 then -lit else lit

/-- Sign byte of a 64-bit word (`(lit .>> 63) | 1`: `-1` if `lit < 0`, `1` if `lit ≥ 0`). -/
def bvSignByte (lit : BitVec 64) : BitVec 64 :=
  (lit.sshiftRight 63) ||| 1

/-- `lit` represents a valid non-zero 32-bit signed DIMACS literal with var in `1..max_var`. -/
def IsValidLit (max_var : Nat) (lit : BitVec 64) : Prop :=
  IsInt32 lit ∧ lit ≠ 0 ∧ (bvAbs lit).toNat ≤ max_var ∧ max_var < 2 ^ 31

/-- Map a signed 64-bit literal to `Std.Internal.Sat.Literal Nat`. -/
def toLiteral (lit : BitVec 64) : Literal Nat :=
  ((bvAbs lit).toNat, !lit.slt 0)

/-- Map a list of signed 64-bit literals to `Std.Internal.Sat.CNF.Clause Nat`. -/
def toClause (lits : List (BitVec 64)) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals (lits.map toLiteral)

/-- Byte value stored at `values_begin + i` for atom `i` under `assign`. -/
def assignByte (assign : Assignment) (i : Nat) : BitVec 64 :=
  if i = 0 then 0
  else match assign.get? i with
  | none => 0
  | some true => 1
  | some false => -1

/-- List of `max_var + 1` bytes at `values_begin[0 .. max_var]` representing `assign`. -/
def assignBytes (max_var : Nat) (assign : Assignment) : List (BitVec 64) :=
  (List.range (max_var + 1)).map (assignByte assign)

/-- Value computed by `assignedLit` (`if lit < 0 then -b else b`) on `b = assignByte ...`. -/
def evalAssignedLit (b lit : BitVec 64) : BitVec 64 :=
  if lit.slt 0 then -b else b

/-- Effect of backtracking `bs[(bvAbs tlit).toNat] := 0` for each `tlit ∈ trail`. -/
def clearTrailBytes (bs : List (BitVec 64)) (trail : List (BitVec 64)) : List (BitVec 64) :=
  trail.foldl (fun acc tlit => acc.set (bvAbs tlit).toNat 0) bs

/-- Invariant relating trail `trail` to `assign`: every assigned atom appears in `trail`. -/
def TrailCoversAssign (max_var : Nat) (assign : Assignment)
    (trail : List (BitVec 64)) : Prop :=
  ∀ i : Nat, i < max_var + 1 → assignByte assign i ≠ 0 →
    ∃ tlit ∈ trail, (bvAbs tlit).toNat = i

/-! ## 1. Pure executable mirror (`runLratCheckBytes`) -/

/-- Structural mirror of `@lit_loop` in `lbParseDimacsBody`. -/
def parseClausePure : Nat → Nat → Nat → List (BitVec 64) → List UInt8 →
    Option (List (BitVec 64) × Nat × List UInt8)
  | 0, _, _, _, _ => none
  | fuel + 1, mv, poolRem, acc, bs =>
    match skipWsComments bs with
    | [] => none
    | 45 :: rest =>
      if poolRem == 0 then none
      else match parseNat rest with
      | none => none
      | some (v, rest') =>
        if v == 0 || mv < v then none
        else parseClausePure fuel mv (poolRem - 1) (-BitVec.ofNat 64 v :: acc) rest'
    | b :: rest =>
      if poolRem == 0 then none
      else match parseNat (b :: rest) with
      | none => none
      | some (v, rest') =>
        if v == 0 then some (acc.reverse, poolRem - 1, rest')
        else if mv < v then none
        else parseClausePure fuel mv (poolRem - 1) (BitVec.ofNat 64 v :: acc) rest'

/-- Structural mirror of `@cl_loop` in `lbParseDimacsBody`. -/
def parseBodyPure (mv : Nat) : Nat → Nat → List (List (BitVec 64)) → List UInt8 →
    Option (List (List (BitVec 64)) × Nat)
  | 0, poolRem, revClauses, bs =>
    if (skipWsComments bs).isEmpty then some (revClauses.reverse, poolRem) else none
  | k + 1, poolRem, revClauses, bs => do
    let (clits, poolRem', bs') ← parseClausePure (bs.length + 1) mv poolRem [] bs
    parseBodyPure mv k poolRem' (clits :: revClauses) bs'

/-- Structural mirror of `readLeb128` (1..4 bytes, `< 2^28`). -/
def readLeb128Aux : Nat → Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | fuel + 1, acc, sh, b :: bs =>
    let acc2 := acc ||| ((b.toNat &&& 127) <<< sh)
    if (b.toNat &&& 128) != 0 then
      let sh2 := sh + 7
      if sh2 < 28 then readLeb128Aux fuel acc2 sh2 bs else none
    else
      some (acc2, bs)

def readLeb128Pure (bs : List UInt8) : Option (Nat × List UInt8) :=
  readLeb128Aux 4 0 0 bs

/-- Decode non-zero zig-zag integer `u` (`v = u / 2`, negative iff `u % 2 == 1`). -/
def decodeZigZag (u : Nat) : BitVec 64 :=
  let v : BitVec 64 := BitVec.ofNat 64 (u / 2)
  if u % 2 == 1 then -v else v

/-- Structural mirror of `lbReadAddLits`. -/
def readAddLitsAux : Nat → Nat → Nat → List (BitVec 64) → List UInt8 →
    Option (List (BitVec 64) × Nat × List UInt8)
  | 0, _, _, _, _ => none
  | fuel + 1, mv, poolRem, acc, bs =>
    if poolRem == 0 then none
    else match readLeb128Pure bs with
    | none => none
    | some (0, bs') => some (acc.reverse, poolRem - 1, bs')
    | some (u, bs') =>
      let v := u / 2
      if v == 0 || mv < v then none
      else readAddLitsAux fuel mv (poolRem - 1) (decodeZigZag u :: acc) bs'

def readAddLitsPure (mv poolRem : Nat) (bs : List UInt8) :
    Option (List (BitVec 64) × Nat × List UInt8) :=
  readAddLitsAux (bs.length + 1) mv poolRem [] bs

/-- Outcome of `rupPhase1`. -/
inductive Phase1Res
  | fail
  | taut
  | ok (vals : List (BitVec 64)) (trailLen : Nat)

/-- Structural mirror of `rupPhase1` over `vals : List (BitVec 64)` (`length = mv + 1`). -/
def rupPhase1Pure (mv : Nat) : List (BitVec 64) → List (BitVec 64) → Nat → Phase1Res
  | [], vals, trailLen => .ok vals trailLen
  | lit :: lits, vals, trailLen =>
    let idx := (bvAbs lit).toNat
    let val := evalAssignedLit (vals.getD idx 0) lit
    if val.slt 0 then
      rupPhase1Pure mv lits vals trailLen
    else if (0 : BitVec 64).slt val then
      .taut
    else if trailLen == mv + 1 then
      .fail
    else
      let nlit := -lit
      let vals' := vals.set idx (bvSignByte nlit)
      rupPhase1Pure mv lits vals' (trailLen + 1)

/-- Structural mirror of `rupInner` over `vals : List (BitVec 64)`. -/
def rupInnerPure (mv : Nat) : List (BitVec 64) → BitVec 64 → List (BitVec 64) → Nat →
    Option (BitVec 64 × List (BitVec 64) × Nat)
  | [], unit, vals, trailLen => some (unit, vals, trailLen)
  | lit :: lits, unit, vals, trailLen =>
    let idx := (bvAbs lit).toNat
    let val := evalAssignedLit (vals.getD idx 0) lit
    if val.slt 0 then
      if unit == -lit then none
      else rupInnerPure mv lits unit vals trailLen
    else
      let stepUnit : Option (BitVec 64 × List (BitVec 64) × Nat) :=
        if val == 0 then
          if trailLen == mv + 1 then none
          else
            let vals' := vals.set idx (bvSignByte lit)
            rupInnerPure mv lits lit vals' (trailLen + 1)
        else
          rupInnerPure mv lits lit vals trailLen
      if unit != 0 then
        if unit == lit then stepUnit else none
      else
        stepUnit

/-- Structural mirror of `@consume` in `lbRupCheck`. -/
def consumeHintsAux : Nat → Nat → List (Option (List (BitVec 64))) → List UInt8 →
    Option (List UInt8)
  | 0, _, _, _ => none
  | fuel + 1, id, table, bs =>
    match readLeb128Pure bs with
    | none => none
    | some (0, bs') => some bs'
    | some (u, bs') =>
      if u % 2 != 0 then none
      else
        let aid := u / 2
        if aid < id then
          match table[aid]? with
          | some (some _) => consumeHintsAux fuel id table bs'
          | _ => none
        else none

def consumeHintsPure (id : Nat) (table : List (Option (List (BitVec 64)))) (bs : List UInt8) :
    Option (List UInt8) :=
  consumeHintsAux (bs.length + 1) id table bs

/-- Structural mirror of `@ph2` in `lbRupCheck`. -/
def rupPhase2Aux : Nat → Nat → Nat → List (Option (List (BitVec 64))) → List (BitVec 64) → Nat →
    List UInt8 → Option (List UInt8)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, mv, id, table, vals, trailLen, bs =>
    match readLeb128Pure bs with
    | none => none
    | some (0, _) => none
    | some (u, bs') =>
      if u % 2 != 0 then none
      else
        let aid := u / 2
        if aid < id then
          match table[aid]? with
          | some (some alits) =>
            match rupInnerPure mv alits 0 vals trailLen with
            | none => none
            | some (unit, vals', trailLen') =>
              if unit != 0 then
                rupPhase2Aux fuel mv id table vals' trailLen' bs'
              else
                consumeHintsPure id table bs'
          | _ => none
        else none

/-- Structural mirror of `lbRupCheck` (RUP only, retained for `RupSound` lemmas). -/
def rupCheckPure (mv id : Nat) (clits : List (BitVec 64))
    (table : List (Option (List (BitVec 64)))) (bs : List UInt8) : Option (List UInt8) :=
  match rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 with
  | .fail => none
  | .taut => consumeHintsPure id table bs
  | .ok vals trailLen => rupPhase2Aux (bs.length + 1) mv id table vals trailLen bs

/-- Structural mirror of `@litloop` in `lbRatExhaustive`: check if `lit` occurs in `alits`. -/
def clauseContainsPure (lit : BitVec 64) : List (BitVec 64) → Bool
  | [] => false
  | x :: xs => if x == lit then true else clauseContainsPure lit xs

/-- Structural mirror of `@hloop` in `lbRatExhaustive`: search `bs` up to `0` for hint `target`. -/
def hintHasNegAux : Nat → Nat → List UInt8 → Bool
  | 0, _, _ => false
  | fuel + 1, target, bs =>
    match readLeb128Pure bs with
    | none => false
    | some (0, _) => false
    | some (u, bs') => if u == target then true else hintHasNegAux fuel target bs'

def hintHasNegPure (target : Nat) (bs : List UInt8) : Bool :=
  hintHasNegAux (bs.length + 1) target bs

/-- Structural mirror of `@kloop` in `lbRatExhaustive`. -/
def ratExhaustiveAux (cap : Nat) (negPivot : BitVec 64)
    (table : List (Option (List (BitVec 64)))) (bs : List UInt8) : Nat → Bool
  | k =>
    if _ : k < cap then
      match table[k]? with
      | some (some alits) =>
        if clauseContainsPure negPivot alits then
          if hintHasNegPure (2 * k + 1) bs then
            ratExhaustiveAux cap negPivot table bs (k + 1)
          else false
        else ratExhaustiveAux cap negPivot table bs (k + 1)
      | _ => ratExhaustiveAux cap negPivot table bs (k + 1)
    else true
termination_by k => cap - k

/-- Structural mirror of `lbRatExhaustive`. -/
def ratExhaustivePure (cap : Nat) (negPivot : BitVec 64)
    (table : List (Option (List (BitVec 64)))) (bs : List UInt8) : Bool :=
  ratExhaustiveAux cap negPivot table bs 1

/-- Structural mirror of `@rext` in `lbRatCheck`: extend `vals` with `¬(D \ {negPivot})`. -/
def ratExtendPure (mv : Nat) (negPivot : BitVec 64) :
    List (BitVec 64) → List (BitVec 64) → Nat → Phase1Res
  | [], vals, trailLen => .ok vals trailLen
  | lit :: lits, vals, trailLen =>
    if lit == negPivot then
      ratExtendPure mv negPivot lits vals trailLen
    else
      let idx := (bvAbs lit).toNat
      let val := evalAssignedLit (vals.getD idx 0) lit
      if val.slt 0 then
        ratExtendPure mv negPivot lits vals trailLen
      else if (0 : BitVec 64).slt val then
        .taut
      else if trailLen == mv + 1 then
        .fail
      else
        let nlit := -lit
        let vals' := vals.set idx (bvSignByte nlit)
        ratExtendPure mv negPivot lits vals' (trailLen + 1)

/-- Structural mirror of `@sub_rup` in `lbRatCheck`: require conflict before `0` or odd hint. -/
def ratSubRupAux : Nat → Nat → Nat → List (Option (List (BitVec 64))) →
    List (BitVec 64) → Nat → List UInt8 → Option (List UInt8)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, mv, cap, table, vals, trailLen, bs =>
    match readLeb128Pure bs with
    | none => none
    | some (0, _) => none
    | some (u, bs') =>
      if u % 2 != 0 then none
      else
        let aid := u / 2
        if aid < cap then
          match table[aid]? with
          | some (some alits) =>
            match rupInnerPure mv alits 0 vals trailLen with
            | none => none
            | some (unit, vals', trailLen') =>
              if unit != 0 then
                ratSubRupAux fuel mv cap table vals' trailLen' bs'
              else
                some bs'
          | _ => none
        else none

/-- Structural mirror of `@rat_loop` in `lbRatCheck`. -/
def ratLoopAux : Nat → Nat → Nat → BitVec 64 → List (Option (List (BitVec 64))) →
    List (BitVec 64) → Nat → List UInt8 → List UInt8 → Option (List UInt8)
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, mv, cap, pivot, table, baseVals, baseTrailLen, bsStart, bs =>
    match readLeb128Pure bs with
    | none => none
    | some (0, bs') =>
      if ratExhaustivePure cap (-pivot) table bsStart then some bs' else none
    | some (u, bs') =>
      if u % 2 == 0 then
        let aid := u / 2
        if aid < cap then
          match table[aid]? with
          | some (some _) =>
            ratLoopAux fuel mv cap pivot table baseVals baseTrailLen bsStart bs'
          | _ => none
        else none
      else
        let rid := u / 2
        if rid < cap then
          match table[rid]? with
          | some (some dlits) =>
            match ratExtendPure mv (-pivot) dlits baseVals baseTrailLen with
            | .fail => none
            | .taut => ratLoopAux fuel mv cap pivot table baseVals baseTrailLen bsStart bs'
            | .ok extVals extLen =>
              match ratSubRupAux (bs'.length + 1) mv cap table extVals extLen bs' with
              | none => none
              | some bs'' =>
                ratLoopAux fuel mv cap pivot table baseVals baseTrailLen bsStart bs''
          | _ => none
        else none

/-- Structural mirror of `lbRatCheck`. -/
def ratCheckPure (mv cap : Nat) (pivot : BitVec 64)
    (table : List (Option (List (BitVec 64)))) (baseVals : List (BitVec 64))
    (baseTrailLen : Nat) (bsStart : List UInt8) : Option (List UInt8) :=
  ratLoopAux (bsStart.length + 1) mv cap pivot table baseVals baseTrailLen bsStart bsStart

/-- Structural mirror of `@ph2` in full-LRAT `lbRupCheck` (RUP with RAT fallback). -/
def clausePhase2Aux : Nat → Nat → Nat → List (BitVec 64) →
    List (Option (List (BitVec 64))) → List (BitVec 64) → Nat → Bool →
    List UInt8 → Option (List UInt8)
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, mv, id, clits, table, vals, trailLen, allowEmpty, bs =>
    match readLeb128Pure bs with
    | none => none
    | some (0, bs') =>
      if allowEmpty then
        match clits with
        | [] => none
        | pivot :: _ =>
          if ratExhaustivePure table.length (-pivot) table bs then some bs' else none
      else none
    | some (u, bs') =>
      if u % 2 != 0 then
        match clits with
        | [] => none
        | pivot :: _ => ratCheckPure mv table.length pivot table vals trailLen bs
      else
        let aid := u / 2
        if aid < id then
          match table[aid]? with
          | some (some alits) =>
            match rupInnerPure mv alits 0 vals trailLen with
            | none => none
            | some (unit, vals', trailLen') =>
              if unit != 0 then
                clausePhase2Aux fuel mv id clits table vals' trailLen' false bs'
              else
                consumeHintsPure id table bs'
          | _ => none
        else none

/-- Structural mirror of `lbRupCheck` (supports both RUP and RAT addition steps). -/
def clauseCheckPure (mv id : Nat) (clits : List (BitVec 64))
    (table : List (Option (List (BitVec 64)))) (bs : List UInt8) : Option (List UInt8) :=
  match rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 with
  | .fail => none
  | .taut => consumeHintsPure id table bs
  | .ok vals trailLen =>
    clausePhase2Aux (bs.length + 1) mv id clits table vals trailLen true bs

/-- Structural mirror of `@del_loop` in `lbCheckPrf`. -/
def delLoopAux : Nat → Nat → List (Option (List (BitVec 64))) → List UInt8 →
    Option (List (Option (List (BitVec 64))) × List UInt8)
  | 0, _, _, _ => none
  | fuel + 1, cap, table, bs =>
    match readLeb128Pure bs with
    | none => none
    | some (0, bs') => some (table, bs')
    | some (u, bs') =>
      if u % 2 != 0 then none
      else
        let did := u / 2
        if did == 0 || !(did < cap) then none
        else match table[did]? with
        | some (some _) => delLoopAux fuel cap (table.set did none) bs'
        | _ => none

/-- Structural mirror of `lbCheckPrf`. -/
def checkPrfAux : Nat → Nat → Nat → Nat → List (Option (List (BitVec 64))) → List UInt8 → Bool
  | 0, _, _, _, _, _ => false
  | _, _, _, _, _, [] => false
  | fuel + 1, mv, nc, poolRem, table, tag :: bs1 =>
    let cap := table.length
    if tag == 97 then
      match readLeb128Pure bs1 with
      | none => false
      | some (uid, bs2) =>
        if uid % 2 != 0 then false
        else
          let id := uid / 2
          if !(nc < id) || !(id < cap) then false
          else match table[id]? with
          | some none =>
            match readAddLitsPure mv poolRem bs2 with
            | none => false
            | some (clits, poolRem', bs3) =>
              match clauseCheckPure mv id clits table bs3 with
              | none => false
              | some bs4 =>
                if clits.isEmpty then true
                else checkPrfAux fuel mv nc poolRem' (table.set id (some clits)) bs4
          | _ => false
    else if tag == 100 then
      match delLoopAux (bs1.length + 1) cap table bs1 with
      | none => false
      | some (table', bs2) => checkPrfAux fuel mv nc poolRem table' bs2
    else false

def checkPrfPure (mv nc poolRem : Nat) (table : List (Option (List (BitVec 64))))
    (bs : List UInt8) : Bool :=
  checkPrfAux (bs.length + 1) mv nc poolRem table bs

/-- Initial `List (Option (List (BitVec 64)))` table of length `cap` (`none` at `0`, `some cl` at
`1..nc`, `none` at `nc + 1 .. cap - 1`). -/
def initClauseTable (cap : Nat) (clauses : List (List (BitVec 64))) :
    List (Option (List (BitVec 64))) :=
  none :: clauses.map some ++ List.replicate (cap - (clauses.length + 1)) none

/-- Total executable mirror of `lrat_check_bytes(cnfBytes, prfBytes, work_len)`. -/
def runLratCheckBytes (cnfBytes prfBytes : List UInt8) (work_len : Nat) : Bool :=
  if work_len < 128 then false
  else match parseHeader cnfBytes with
  | none => false
  | some (mv, nc, bodyRest) =>
    let v_bytes := ((mv + 8) / 8) * 8
    let t_raw := 4 * (mv + 1)
    let t_bytes := ((t_raw + 7) / 8) * 8
    let fixed := 80 + v_bytes + t_bytes
    if work_len < fixed then false
    else
      let rem := work_len - fixed
      let c_half := rem / 16
      let p_cap := prfBytes.length % 268435456
      let want := nc + p_cap + 32
      let cap := if c_half < want then c_half else want
      if cap ≤ nc then false
      else
        let cb_bytes := 8 * cap
        let pool_rem := rem - cb_bytes
        let pool_ints := pool_rem / 4
        match parseBodyPure mv nc pool_ints [] bodyRest with
        | none => false
        | some (clauses, pool_ints') =>
          checkPrfPure mv nc pool_ints' (initClauseTable cap clauses) prfBytes

/-! ## 2. Workspace layout definitions (`WorkCfg`, `TableRel`, `WorkState`, `wsFixed`, `PState`) -/

/-- Static workspace geometry computed by `lrat_check_bytes` after `lb_parse_dimacs_header`. -/
structure WorkCfg where
  hdr : BitVec 64
  mv : Nat
  nc : Nat
  cap : Nat
  poolInts : Nat
  hmv : mv < dimacsBound
  hnc : nc < dimacsBound
  hnc_cap : nc < cap
  hfit : hdr.toNat + (80 + ((mv + 8) / 8) * 8 + ((4 * (mv + 1) + 7) / 8) * 8 +
    8 * cap + 4 * poolInts) < 2 ^ 64

namespace WorkCfg

def vBytes (c : WorkCfg) : Nat := ((c.mv + 8) / 8) * 8
def tRaw (c : WorkCfg) : Nat := 4 * (c.mv + 1)
def tBytes (c : WorkCfg) : Nat := ((c.tRaw + 7) / 8) * 8
def activeBytes (c : WorkCfg) : Nat := 80 + c.vBytes + c.tBytes + 8 * c.cap + 4 * c.poolInts

def vb (c : WorkCfg) : BitVec 64 := c.hdr + 80
def tb (c : WorkCfg) : BitVec 64 := c.vb + BitVec.ofNat 64 c.vBytes
def tlim (c : WorkCfg) : BitVec 64 := c.tb + BitVec.ofNat 64 c.tRaw
def cb (c : WorkCfg) : BitVec 64 := c.tb + BitVec.ofNat 64 c.tBytes
def pbase (c : WorkCfg) : BitVec 64 := c.cb + BitVec.ofNat 64 (8 * c.cap)
def plim (c : WorkCfg) : BitVec 64 := c.pbase + BitVec.ofNat 64 (4 * c.poolInts)

def hdrWords (c : WorkCfg) (pcur cur : BitVec 64) : List (BitVec 64) :=
  [BitVec.ofNat 64 c.mv, BitVec.ofNat 64 c.nc, BitVec.ofNat 64 c.cap,
   c.vb, c.tb, c.tlim, c.cb, c.plim, pcur, cur]

end WorkCfg

/-- Agreement between physical `ptrs : List (BitVec 64)`, logical `table`, and `PoolUsed`. -/
def TableRel (mv cap : Nat) (ptrs : List (BitVec 64)) (table : List (Option (List (BitVec 64))))
    (PoolUsed : Mem 64 → Prop) : Prop :=
  ∃ (hplen : ptrs.length = cap) (htlen : table.length = cap),
    ∀ i (hi : i < cap),
      match table[i]'(htlen ▸ hi) with
      | none => ptrs[i]'(hplen ▸ hi) = 0
      | some lits =>
        ptrs[i]'(hplen ▸ hi) ≠ 0 ∧
        (∀ x ∈ lits, IsValidLit mv x) ∧
        (∃ R, PoolUsed = (ZeroTermInts (ptrs[i]'(hplen ▸ hi)) lits ⋆ R))

/-- Full workspace memory state over `[c.hdr, c.hdr + c.activeBytes)`. -/
def WorkState (c : WorkCfg) (poolUsedInts poolRemInts : Nat) (cur : BitVec 64)
    (ptrs : List (BitVec 64)) (table : List (Option (List (BitVec 64))))
    (PoolUsed : Mem 64 → Prop) : Mem 64 → Prop := fun m =>
  poolUsedInts + poolRemInts = c.poolInts ∧
  TableRel c.mv c.cap ptrs table PoolUsed ∧
  (∀ f, PoolUsed f → region c.pbase (4 * poolUsedInts) f) ∧
  let pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)
  (word8Array c.hdr (c.hdrWords pcur cur) ⋆
    byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
    region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
    region c.tb c.tRaw ⋆
    region c.tlim (c.tBytes - c.tRaw) ⋆
    word8Array c.cb ptrs ⋆
    PoolUsed ⋆
    region pcur (4 * poolRemInts)) m

/-- Fixed interior slice of `WorkState` between the header and the active literal pool tail. -/
def wsFixed (c : WorkCfg) (ptrs : List (BitVec 64)) (PoolUsed : Mem 64 → Prop) : Mem 64 → Prop :=
  byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
  region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
  region c.tb c.tRaw ⋆
  region c.tlim (c.tBytes - c.tRaw) ⋆
  word8Array c.cb ptrs ⋆
  PoolUsed

/-- Propagation trail state: `values` holds `assign`, `trail` holds `trail ++ tf` (length `N`),
and `te` points just after `trail`. -/
def PState (mv : Nat) (vb tb te : BitVec 64) (assign : Assignment)
    (trail tf : List (BitVec 64)) (N : Nat) : Mem 64 → Prop := fun m =>
  te = tb + BitVec.ofNat 64 (4 * trail.length) ∧ TrailCoversAssign mv assign trail ∧
    (∀ t ∈ trail, IsValidLit mv t) ∧ trail.length + tf.length = N ∧
    (byte1Array vb (assignBytes mv assign) ⋆ int4Array tb (trail ++ tf)) m

/-! ## 3. Per-function `: Spec` contracts (`8` functions) -/

/-- Exact contract for `lb_parse_dimacs_header(cnf_ptr, cnf_end, hdr)`. -/
def lbParseDimacsHeaderSpec : Spec [i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (cnf_ptr hdr : BitVec 64) (cnfBytes : List UInt8) (R : Mem 64 → Prop),
    args = (cnf_ptr, cnf_ptr + BitVec.ofNat 64 cnfBytes.length, hdr, ()) ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    hdr.toNat + 80 < 2 ^ 64 ∧
    (Eq (cnfBytes.At cnf_ptr) ⋆ region hdr 80 ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match parseHeader cnfBytes with
       | none =>
         r = 0 ∧ (Eq (cnfBytes.At cnf_ptr) ⋆ region hdr 80 ⋆ R) m'
       | some (mv, nc, rest) =>
         r = 1 ∧ mv < dimacsBound ∧ nc < dimacsBound ∧
         rest = cnfBytes.drop (cnfBytes.length - rest.length) ∧
         rest.length ≤ cnfBytes.length ∧
         ∃ w2 w3 w4 w5 w6 w7 w8 : BitVec 64,
           (Eq (cnfBytes.At cnf_ptr) ⋆
             word8Array hdr
               [BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, w2, w3, w4, w5, w6, w7, w8,
                cnf_ptr + BitVec.ofNat 64 (cnfBytes.length - rest.length)] ⋆ R) m') →
      Q (r, ()) m'

/-- Exact contract for `lb_parse_dimacs_body(cnf_end, hdr)`. -/
def lbParseDimacsBodySpec : Spec [i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (idx0 : Nat)
    (R : Mem 64 → Prop),
    args = (cnf_ptr + BitVec.ofNat 64 cnfBytes.length, c.hdr, ()) ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    idx0 ≤ cnfBytes.length ∧
    (Eq (cnfBytes.At cnf_ptr) ⋆
      WorkState c 0 c.poolInts (cnf_ptr + BitVec.ofNat 64 idx0)
        (List.replicate c.cap 0) (List.replicate c.cap none) emp ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match parseBodyPure c.mv c.nc c.poolInts [] (cnfBytes.drop idx0) with
       | none =>
         r = 0 ∧ (Eq (cnfBytes.At cnf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m'
       | some (clauses, poolRem') =>
         r = 1 ∧ clauses.length = c.nc ∧ poolRem' ≤ c.poolInts ∧
         ∃ (ptrs : List (BitVec 64)) (PoolUsed : Mem 64 → Prop),
           (Eq (cnfBytes.At cnf_ptr) ⋆
             WorkState c (c.poolInts - poolRem') poolRem'
               (cnf_ptr + BitVec.ofNat 64 idx0)
               ptrs (initClauseTable c.cap clauses) PoolUsed ⋆ R) m') →
      Q (r, ()) m'

/-- Exact contract for `lb_read_add_lits(hdr, prf_end)`. -/
def lbReadAddLitsSpec : Spec [i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (prf_ptr : BitVec 64) (prfBytes : List UInt8) (idx0 poolUsed poolRem : Nat)
    (ptrs : List (BitVec 64)) (table : List (Option (List (BitVec 64))))
    (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    idx0 ≤ prfBytes.length ∧
    (Eq (prfBytes.At prf_ptr) ⋆
      WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx0) ptrs table PoolUsed ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match readAddLitsPure c.mv poolRem (prfBytes.drop idx0) with
       | none =>
         r = 0 ∧ (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m'
       | some (clits, poolRem', bs') =>
         let c_ptr := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
         let idx' := prfBytes.length - bs'.length
         r = (if clits.isEmpty then 2 else 1) ∧
         bs' = prfBytes.drop idx' ∧ idx' ≤ prfBytes.length ∧
         clits.length + 1 + poolRem' = poolRem ∧
         c_ptr ≠ 0 ∧
         (∀ x ∈ clits, IsValidLit c.mv x) ∧
         (Eq (prfBytes.At prf_ptr) ⋆
           WorkState c (poolUsed + (clits.length + 1)) poolRem'
             (prf_ptr + BitVec.ofNat 64 idx')
             ptrs table (PoolUsed ⋆ ZeroTermInts c_ptr clits) ⋆ R) m') →
      Q (r, ()) m'

/-- Exact read-only contract for `lb_rat_exhaustive(hdr, neg_pivot, rat_start, prf_end)`. -/
def lbRatExhaustiveSpec : Spec [i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (idx_rs : Nat) (neg_pivot prf_ptr pcur cur : BitVec 64)
    (prfBytes : List UInt8) (ptrs : List (BitVec 64))
    (table : List (Option (List (BitVec 64)))) (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, neg_pivot,
      prf_ptr + BitVec.ofNat 64 idx_rs,
      prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    idx_rs ≤ prfBytes.length ∧
    neg_pivot ≠ 0 ∧
    TableRel c.mv c.cap ptrs table PoolUsed ∧
    (Eq (prfBytes.At prf_ptr) ⋆
      word8Array c.hdr (c.hdrWords pcur cur) ⋆
      word8Array c.cb ptrs ⋆
      PoolUsed ⋆ R) m ∧
    ∀ (r : BitVec 64),
      r = (if ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) then 1 else 0) →
      Q (r, ()) m

/-- Exact contract for `lb_rat_check(hdr, pivot, te_base, rat_start, prf_end)`. -/
def lbRatCheckSpec : Spec [i64, i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (idx_rs poolUsed poolRem : Nat) (pivot te_base prf_ptr cur0 : BitVec 64)
    (prfBytes : List UInt8) (baseAssign : Assignment) (baseTrail tf : List (BitVec 64))
    (ptrs : List (BitVec 64)) (table : List (Option (List (BitVec 64))))
    (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, pivot, te_base,
      prf_ptr + BitVec.ofNat 64 idx_rs,
      prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    idx_rs ≤ prfBytes.length ∧
    IsValidLit c.mv pivot ∧
    poolUsed + poolRem = c.poolInts ∧
    TableRel c.mv c.cap ptrs table PoolUsed ∧
    (∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f) ∧
    let pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
    (Eq (prfBytes.At prf_ptr) ⋆
      word8Array c.hdr (c.hdrWords pcur cur0) ⋆
      PState c.mv c.vb c.tb te_base baseAssign baseTrail tf (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tlim (c.tBytes - c.tRaw) ⋆
      word8Array c.cb ptrs ⋆
      PoolUsed ⋆
      region pcur (4 * poolRem) ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match ratCheckPure c.mv c.cap pivot table (assignBytes c.mv baseAssign)
          baseTrail.length (prfBytes.drop idx_rs) with
       | none =>
         r = 0 ∧ (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m'
       | some bs' =>
         let idx' := prfBytes.length - bs'.length
         r = 1 ∧ bs' = prfBytes.drop idx' ∧ idx' ≤ prfBytes.length ∧
         (Eq (prfBytes.At prf_ptr) ⋆
           WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx')
             ptrs table PoolUsed ⋆ R) m') →
      Q (r, ()) m'

/-- Exact RUP/RAT check contract for `lb_rup_check(hdr, id, c_ptr, prf_end)`. -/
def lbRupCheckSpec : Spec [i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (id : Nat) (c_ptr prf_ptr : BitVec 64) (prfBytes : List UInt8)
    (idx0 poolUsed poolRem : Nat) (clits ptrs : List (BitVec 64))
    (table : List (Option (List (BitVec 64)))) (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, BitVec.ofNat 64 id, c_ptr, prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    id < c.cap ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    idx0 ≤ prfBytes.length ∧
    (∀ x ∈ clits, IsValidLit c.mv x) ∧
    (∃ R_c, PoolUsed = (ZeroTermInts c_ptr clits ⋆ R_c)) ∧
    (Eq (prfBytes.At prf_ptr) ⋆
      WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx0) ptrs table PoolUsed ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match clauseCheckPure c.mv id clits table (prfBytes.drop idx0) with
       | none =>
         r = 0 ∧ (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m'
       | some bs' =>
         let idx' := prfBytes.length - bs'.length
         r = 1 ∧ bs' = prfBytes.drop idx' ∧ idx' ≤ prfBytes.length ∧
         (Eq (prfBytes.At prf_ptr) ⋆
           WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx')
             ptrs table PoolUsed ⋆ R) m') →
      Q (r, ()) m'

/-- Exact contract for `lb_check_prf(hdr, prf_end)`. -/
def lbCheckPrfSpec : Spec [i64, i64] [i64] := fun args m Q _ =>
  ∃ (c : WorkCfg) (prf_ptr : BitVec 64) (prfBytes : List UInt8) (poolUsed poolRem : Nat)
    (ptrs : List (BitVec 64)) (table : List (Option (List (BitVec 64))))
    (PoolUsed R : Mem 64 → Prop),
    args = (c.hdr, prf_ptr + BitVec.ofNat 64 prfBytes.length, ()) ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    (Eq (prfBytes.At prf_ptr) ⋆
      WorkState c poolUsed poolRem prf_ptr ptrs table PoolUsed ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      r = (if checkPrfPure c.mv c.nc poolRem table prfBytes then 1 else 0) →
      (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m' →
      Q (r, ()) m'

/-- Exact contract for `lrat_check_bytes` (`cnf`, `prf`, `work` buffers). -/
def lratCheckBytesExactSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (cnf_ptr prf_ptr work_ptr : BitVec 64) (cnfBytes prfBytes : List UInt8) (work_len : Nat)
    (R_mem : Mem 64 → Prop),
    args = (cnf_ptr, BitVec.ofNat 64 cnfBytes.length,
            prf_ptr, BitVec.ofNat 64 prfBytes.length,
            work_ptr, BitVec.ofNat 64 work_len, ()) ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    work_ptr.toNat + work_len < 2 ^ 64 ∧
    ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆ R_mem) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      r = (if runLratCheckBytes cnfBytes prfBytes work_len then 1 else 0) →
      ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆
        region work_ptr work_len) ⋆ R_mem) m' →
      Q (r, ()) m'

namespace Spec.Prog

/-- Canonical `8`-row `SpecEntry` table matching `lratBytesFns` 1-to-1 (`noExit = true`). -/
def specs : List SpecEntry :=
  [ ⟨"lb_parse_dimacs_header", [i64, i64, i64], [i64], lbParseDimacsHeaderSpec, true⟩
  , ⟨"lb_parse_dimacs_body", [i64, i64], [i64], lbParseDimacsBodySpec, true⟩
  , ⟨"lb_read_add_lits", [i64, i64], [i64], lbReadAddLitsSpec, true⟩
  , ⟨"lb_rat_exhaustive", [i64, i64, i64, i64], [i64], lbRatExhaustiveSpec, true⟩
  , ⟨"lb_rat_check", [i64, i64, i64, i64, i64], [i64], lbRatCheckSpec, true⟩
  , ⟨"lb_rup_check", [i64, i64, i64, i64], [i64], lbRupCheckSpec, true⟩
  , ⟨"lb_check_prf", [i64, i64], [i64], lbCheckPrfSpec, true⟩
  , ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytesExactSpec, true⟩ ]

end Spec.Prog

end LeanQbe.T.Examples.LratBytes

end
