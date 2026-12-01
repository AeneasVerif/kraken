/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Ref.Format
public import LeanQbe.T.Logic.ZeroTerm
public import LeanQbe.T.Logic.Rules
public import Kraken.Bedrock2.Test.LratTrimCheckProof

/-!
# Shared Executable Mirror & Workspace State Definitions (`LratBytes.Spec.Prog.Base`)

Defines (`0` `: Spec` contracts, `0` theorems):
1. Structural executable mirror `runLratCheckBytes` (`parseClausePure`, `parseBodyPure`,
   `readLeb128Pure`, `decodeZigZag`, `readAddLitsPure`, `rupPhase1Pure`, `rupInnerPure`,
   `consumeHintsPure`, `rupPhase2Aux`, `rupCheckPure`, `delLoopAux`, `checkPrfPure`,
   `initClauseTable`).
2. Workspace geometry and memory invariants (`WorkCfg`, `TableRel`, `WorkState`, `wsFixed`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil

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

/-- Structural mirror of `lbRupCheck`. -/
def rupCheckPure (mv id : Nat) (clits : List (BitVec 64))
    (table : List (Option (List (BitVec 64)))) (bs : List UInt8) : Option (List UInt8) :=
  match rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 with
  | .fail => none
  | .taut => consumeHintsPure id table bs
  | .ok vals trailLen => rupPhase2Aux (bs.length + 1) mv id table vals trailLen bs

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
              match rupCheckPure mv id clits table bs3 with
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

/-! ## 2. Workspace layout definitions (`WorkCfg`, `TableRel`, `WorkState`, `wsFixed`) -/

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

end LeanQbe.T.Examples.LratBytes
