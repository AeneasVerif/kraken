/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.FuseLive
public import LeanQbe.T.FastInterp.LimbKernel
public import LeanQbe.T.FastInterp.Pack64NatDiv
public import LeanQbe.T.FastInterp.Pack64NatGcd
public import LeanQbe.T.FastInterp.Pack64StdKernel

/-!
# Verified Block-Local CISC Address-Mode Folding & Dead-Temp Elimination (`FuseAmode`)

Implements `fuseAmode : Prog → Prog`, a two-stage verified post-fusion pass that folds block-local
`addI` / `shlI` / `addM` address arithmetic (including 2-level affine `addI` chains and indexed
base/index displacements) into CISC scaled/displaced memory instructions (`ld8x`, `st8x`, `ld4x`,
`st4x`, `ld1x`, `st1x`, `ld8d`, `st8d`, `ld4d`, `st4d`, `ld1d`, `st1d`), normalizes signed 8-bit
immediate comparisons + zero branches into `.jsgt8` / `.jslt8` (`JS8-NORM`), rewrites redundant
narrow-store value truncations (`trunc32 → st4*`, `trunc8 → st1*`), and eliminates dead pure
temporaries via backward liveness:

1. **Stage 1 (`foldAmodeProg`)**: 1-to-1 instruction replacement with identical PCs, CFG, and
   frame/memory state after every step (`checkFoldSlice`), guarded by an untrusted profitability
   filter that only folds an address, store truncation, or `cmpI` branch when its temporary dies.
2. **Stage 2 (`elimDeadProg1`, iterated up to 4 rounds)**: liveness-validated elimination of dead
   pure `.addM` / `.addI` / `.shlI` / `.trunc` / `.andI` / `.cmpI` instructions, adjacent in-place
   narrow-store self-truncations, and self-coalesced `JS8-NORM` pairs (`verifyDeadElim0`),
   remapping branch targets cleanly.
3. **Kernel preservation**: Untrusted heuristic respects already-recognized macro-kernel regions
   (`LimbKernel`, `NatDivKernel`, `StdKernel` families) so existing C-speed kernels never lose
   recognition. Soundness relies purely on the trusted Boolean validators `checkFoldSlice` and
   `verifyDeadElim0`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

/-! ## 1. Symbolic Address Expressions & Trusted Stage-1 Validator (`checkFoldSlice`) -/

/-- Block-local symbolic address expression tracked per slot. -/
inductive AddrExpr where
  /-- `(frame[idx] <<< scale) + disp` (`scale ∈ {2, 3}`). -/
  | scaled (idx : Slot) (scale : UInt8) (disp : UInt64)
  /-- `frame[base] + off`. -/
  | disp (base : Slot) (off : UInt64)
  /-- `frame[base] + (frame[idx] <<< scale) + off` (`scale ∈ {0, 2, 3}`). -/
  | baseIdx (base idx : Slot) (scale : UInt8) (off : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Check that every slot in `e` is `< ns` and its shift scale is valid. -/
def AddrExpr.valid (ns : Nat) : AddrExpr → Bool
  | .scaled i sh _ => decide (i.toNat < ns) && (sh == 2 || sh == 3)
  | .disp b _ => decide (b.toNat < ns)
  | .baseIdx b i sh _ =>
    decide (b.toNat < ns) && decide (i.toNat < ns) && (sh == 0 || sh == 2 || sh == 3)

/-- Check whether `e` references slot index `v`. -/
def AddrExpr.usesSlot (v : Nat) : AddrExpr → Bool
  | .scaled i _ _ => v == i.toNat
  | .disp b _ => v == b.toNat
  | .baseIdx b i _ _ => v == b.toNat || v == i.toNat

/-- True iff `ins` ends a straight-line basic block (branch, jump, call, ret, trap). -/
def isAmodeBarrier : Instr → Bool
  | .jmp _ | .jnz .. | .jeq .. | .jne .. | .jult .. | .juge ..
  | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. | .incjlt ..
  | .call .. | .ret _ | .trap => true
  | _ => false

/-- Invalidate any binding in `env` defined at `v` or depending on `v`. -/
def killAmodeSlot (env : Array (Option AddrExpr)) (v : Nat) : Array (Option AddrExpr) :=
  env.mapIdx fun r oe =>
    if r == v then none
    else match oe with
      | none => none
      | some e => if e.usesSlot v then none else some e

/-- Invalidate all entries in `env` affected by the destination slot(s) of a non-barrier `ins`. -/
def killAmodeDefs (fns : Array FnInfo) (env : Array (Option AddrExpr)) (ins : Instr) :
    Array (Option AddrExpr) :=
  env.mapIdx fun r oe =>
    if isDefSlot fns ins r then none
    else match oe with
      | none => none
      | some (.scaled i _ _) => if isDefSlot fns ins i.toNat then none else oe
      | some (.disp b _) => if isDefSlot fns ins b.toNat then none else oe
      | some (.baseIdx b i _ _) =>
        if isDefSlot fns ins b.toNat || isDefSlot fns ins i.toNat then none else oe

/-- Full 64-bit mask constant. -/
def amodeFullMask64 : UInt64 := 0xffffffffffffffff

/-- Compute any new symbolic address binding produced by `ins` from pre-state `env`. -/
def amodeNewDef? (env : Array (Option AddrExpr)) (ins : Instr) : Option (Slot × AddrExpr) :=
  match ins with
  | .mov d a | .zext d a =>
    match env.getD a.toNat none with
    | some e => some (d, e)
    | none => none
  | .shlI d a amt m =>
    if m == amodeFullMask64 && (amt == 2 || amt == 3) then
      match env.getD a.toNat none with
      | some (.disp b off) => some (d, .scaled b amt (off <<< amt.toUInt64))
      | _ => some (d, .scaled a amt 0)
    else none
  | .addI d a imm m =>
    if m == amodeFullMask64 then
      match env.getD a.toNat none with
      | some (.disp b off) => some (d, .disp b (off + imm))
      | some (.scaled i sh off) => some (d, .scaled i sh (off + imm))
      | some (.baseIdx b i sh off) => some (d, .baseIdx b i sh (off + imm))
      | none => some (d, .disp a imm)
    else none
  | .addM d a b m =>
    if m == amodeFullMask64 then
      match env.getD a.toNat none, env.getD b.toNat none with
      | some (.disp base off1), some (.scaled i sh off2) =>
        some (d, .baseIdx base i sh (off1 + off2))
      | some (.scaled i sh off2), some (.disp base off1) =>
        some (d, .baseIdx base i sh (off1 + off2))
      | _, some (.scaled i sh off) => some (d, .baseIdx a i sh off)
      | some (.scaled i sh off), _ => some (d, .baseIdx b i sh off)
      | some (.disp base1 off1), some (.disp base2 off2) =>
        some (d, .baseIdx base1 base2 0 (off1 + off2))
      | some (.disp base off), _ => some (d, .baseIdx base b 0 off)
      | _, some (.disp base off) => some (d, .baseIdx base a 0 off)
      | _, _ => some (d, .baseIdx a b 0 0)
    else none
  | _ => none

/-- Advance symbolic address environment `env` across `ins` (clearing at barriers). -/
def amodeStepEnv (fns : Array FnInfo) (ns : Nat) (env : Array (Option AddrExpr))
    (ins : Instr) : Array (Option AddrExpr) :=
  if isAmodeBarrier ins then
    Array.replicate ns none
  else
    let nd := amodeNewDef? env ins
    let env1 := killAmodeDefs fns env ins
    match nd with
    | some (d, e) =>
      if d.toNat < ns && e.valid ns && !e.usesSlot d.toNat then
        env1.setIfInBounds d.toNat (some e)
      else env1
    | none => env1

/-- Check slot fits in packed 1-byte register operand (`< 256`). -/
@[inline] def amodeRegOk (s : Slot) : Bool := s.toNat < 256

/-- Check unsigned displacement fits in packed 32-bit immediate (`≤ 0xffffffff`). -/
@[inline] def amodeDispOk (off : UInt64) : Bool := off ≤ 0xffffffff

/-- Attempt to fold a memory instruction `ins` using symbolic address environment `env`. -/
def foldInstrWithEnv (env : Array (Option AddrExpr)) (ins : Instr) : Option Instr :=
  match ins with
  | .ld8 d p m =>
    if amodeRegOk d && m == amodeFullMask64 then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.ld8x d b i off m) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.ld8d d b off m) else none
      | _ => none
    else none
  | .st8 v p =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.st8x v b i off) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.st8d v b off) else none
      | _ => none
    else none
  | .ld8d d p off0 m =>
    if amodeRegOk d && m == amodeFullMask64 then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.ld8x d b i tot m) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.ld8d d b tot m) else none
      | _ => none
    else none
  | .st8d v p off0 =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.st8x v b i tot) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.st8d v b tot) else none
      | _ => none
    else none
  | .ld4 d p m =>
    if amodeRegOk d && m == 0xffffffff then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.ld4x d b i off m) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.ld4d d b off m) else none
      | _ => none
    else none
  | .st4 v p =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.st4x v b i off) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.st4d v b off) else none
      | _ => none
    else none
  | .ld4d d p off0 m =>
    if amodeRegOk d && m == 0xffffffff then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.ld4x d b i tot m) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.ld4d d b tot m) else none
      | _ => none
    else none
  | .st4d v p off0 =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.st4x v b i tot) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.st4d v b tot) else none
      | _ => none
    else none
  | .ld1 d p m =>
    if amodeRegOk d && m == 0xff then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.ld1x d b i off m) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.ld1d d b off m) else none
      | _ => none
    else none
  | .st1 v p =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        if amodeRegOk b && amodeRegOk i && amodeDispOk off then some (.st1x v b i off) else none
      | some (.disp b off) =>
        if amodeRegOk b && amodeDispOk off then some (.st1d v b off) else none
      | _ => none
    else none
  | .ld1d d p off0 m =>
    if amodeRegOk d && m == 0xff then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.ld1x d b i tot m) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.ld1d d b tot m) else none
      | _ => none
    else none
  | .st1d v p off0 =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then some (.st1x v b i tot) else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.st1d v b tot) else none
      | _ => none
    else none
  | _ => none

/-- Fold an `AddrExpr.disp` binding on the index operand of an indexed memory instruction. -/
def foldIndexedIdxWithEnv (env : Array (Option AddrExpr)) (ins : Instr) : Option Instr :=
  match ins with
  | .ld8x d b i off0 m =>
    if amodeRegOk d && amodeRegOk b && m == amodeFullMask64 then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := (offI <<< 3) + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.ld8x d b i0 tot m) else none
      | _ => none
    else none
  | .st8x v b i off0 =>
    if amodeRegOk v && amodeRegOk b then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := (offI <<< 3) + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.st8x v b i0 tot) else none
      | _ => none
    else none
  | .ld4x d b i off0 m =>
    if amodeRegOk d && amodeRegOk b && m == 0xffffffff then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := (offI <<< 2) + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.ld4x d b i0 tot m) else none
      | _ => none
    else none
  | .st4x v b i off0 =>
    if amodeRegOk v && amodeRegOk b then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := (offI <<< 2) + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.st4x v b i0 tot) else none
      | _ => none
    else none
  | .ld1x d b i off0 m =>
    if amodeRegOk d && amodeRegOk b && m == 0xff then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := offI + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.ld1x d b i0 tot m) else none
      | _ => none
    else none
  | .st1x v b i off0 =>
    if amodeRegOk v && amodeRegOk b then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := offI + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.st1x v b i0 tot) else none
      | _ => none
    else none
  | _ => none

/-- Fold an `AddrExpr.disp` binding on the base operand of an indexed memory instruction. -/
def foldIndexedBaseWithEnv (env : Array (Option AddrExpr)) (ins : Instr) : Option Instr :=
  match ins with
  | .ld8x d b i off0 m =>
    if amodeRegOk d && amodeRegOk i && m == amodeFullMask64 then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.ld8x d b0 i tot m) else none
      | _ => none
    else none
  | .st8x v b i off0 =>
    if amodeRegOk v && amodeRegOk i then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.st8x v b0 i tot) else none
      | _ => none
    else none
  | .ld4x d b i off0 m =>
    if amodeRegOk d && amodeRegOk i && m == 0xffffffff then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.ld4x d b0 i tot m) else none
      | _ => none
    else none
  | .st4x v b i off0 =>
    if amodeRegOk v && amodeRegOk i then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.st4x v b0 i tot) else none
      | _ => none
    else none
  | .ld1x d b i off0 m =>
    if amodeRegOk d && amodeRegOk i && m == 0xff then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.ld1x d b0 i tot m) else none
      | _ => none
    else none
  | .st1x v b i off0 =>
    if amodeRegOk v && amodeRegOk i then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.st1x v b0 i tot) else none
      | _ => none
    else none
  | _ => none

/-- Compute the pre-state symbolic address environment at each local offset `k` of `slice`. -/
def amodeEnvLoop (fns : Array FnInfo) (ns : Nat) (targets : Array Bool)
    (slice : Array Instr) : Nat → Array (Option AddrExpr) → Array (Array (Option AddrExpr)) →
    Array (Array (Option AddrExpr))
  | k, env, acc =>
    if hk : k < slice.size then
      let envIn := if k == 0 || targets.getD k false then Array.replicate ns none else env
      let envNext := amodeStepEnv fns ns envIn slice[k]
      amodeEnvLoop fns ns targets slice (k + 1) envNext (acc.push envIn)
    else acc
termination_by k => slice.size - k

/-- Pre-state symbolic address environments for all offsets in `slice`. -/
def computeAmodeEnvs (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array (Array (Option AddrExpr)) :=
  let targets := computeTargets fn.entry.toNat slice
  amodeEnvLoop fns fn.numSlots.toNat targets slice 0
    (Array.replicate fn.numSlots.toNat none) (Array.mkEmpty slice.size)

/-- Block-local redundant store-truncation binding (`frame[r] = frame[src] &&& mask` with all low
`8 * width` bits intact, `width ∈ {1, 4}`). -/
structure TruncExpr where
  src : Slot
  width : UInt8
  deriving DecidableEq, Repr, Inhabited

/-- Check that `e.src < ns` and `e.width ∈ {1, 4}`. -/
def TruncExpr.valid (ns : Nat) (e : TruncExpr) : Bool :=
  decide (e.src.toNat < ns) && (e.width == 1 || e.width == 4)

/-- Invalidate all entries in `tenv` affected by destination slot(s) of a non-barrier `ins`. -/
def killTruncDefs (fns : Array FnInfo) (tenv : Array (Option TruncExpr)) (ins : Instr) :
    Array (Option TruncExpr) :=
  tenv.mapIdx fun r oe =>
    if isDefSlot fns ins r then none
    else match oe with
      | none => none
      | some e => if isDefSlot fns ins e.src.toNat then none else oe

/-- Compute any new non-self store-truncation binding `(d, ⟨src, width⟩)` produced by `ins`. -/
def truncNewDef? (ins : Instr) : Option (Slot × TruncExpr) :=
  match ins with
  | .trunc d a m | .andI d a m =>
    if d != a && amodeRegOk d && amodeRegOk a then
      if m == 0xffffffff then some (d, ⟨a, 4⟩)
      else if m == 0xff then some (d, ⟨a, 1⟩)
      else none
    else none
  | _ => none

/-- Advance symbolic truncation environment `tenv` across `ins` (clearing at barriers). -/
def truncStepEnv (fns : Array FnInfo) (ns : Nat) (tenv : Array (Option TruncExpr))
    (ins : Instr) : Array (Option TruncExpr) :=
  if isAmodeBarrier ins then
    Array.replicate ns none
  else
    let tenv1 := killTruncDefs fns tenv ins
    match truncNewDef? ins with
    | some (d, e) =>
      if d.toNat < ns && e.valid ns && e.src != d then
        tenv1.setIfInBounds d.toNat (some e)
      else tenv1
    | none => tenv1

/-- Rewrite the value operand of a 4-byte or 1-byte store if defined by a redundant truncation. -/
def foldStoreTruncWithEnv (tenv : Array (Option TruncExpr)) (ins : Instr) : Option Instr :=
  match ins with
  | .st4 v p =>
    match tenv.getD v.toNat none with
    | some e => if amodeRegOk e.src && e.width == 4 then some (.st4 e.src p) else none
    | none => none
  | .st4x v b i disp =>
    match tenv.getD v.toNat none with
    | some e => if amodeRegOk e.src && e.width == 4 then some (.st4x e.src b i disp) else none
    | none => none
  | .st4d v b disp =>
    match tenv.getD v.toNat none with
    | some e => if amodeRegOk e.src && e.width == 4 then some (.st4d e.src b disp) else none
    | none => none
  | .st1 v p =>
    match tenv.getD v.toNat none with
    | some e =>
      if amodeRegOk e.src && (e.width == 1 || e.width == 4) then some (.st1 e.src p) else none
    | none => none
  | .st1x v b i disp =>
    match tenv.getD v.toNat none with
    | some e =>
      if amodeRegOk e.src && (e.width == 1 || e.width == 4) then
        some (.st1x e.src b i disp)
      else none
    | none => none
  | .st1d v b disp =>
    match tenv.getD v.toNat none with
    | some e =>
      if amodeRegOk e.src && (e.width == 1 || e.width == 4) then
        some (.st1d e.src b disp)
      else none
    | none => none
  | _ => none

/-- Classify a signed 8-bit `cmpI o _ _ imm 56` predicate as `(isSgt, inv)` where
`evalCmpBool o 56 x imm == ((if isSgt then isSgt8 x else isSlt8 x) != inv)`. -/
def evalJs8CmpKind? (o : CmpCode) (imm : UInt64) : Option (Bool × Bool) :=
  let b := imm &&& 0xff
  if (o == 8 && b == 0) || (o == 9 && b == 1) then some (true, false)
  else if (o == 6 && b == 1) || (o == 7 && b == 0) then some (true, true)
  else if (o == 6 && b == 0) || (o == 7 && b == 0xff) then some (false, false)
  else if (o == 9 && b == 0) || (o == 8 && b == 0xff) then some (false, true)
  else none

/-- Block-local non-self signed 8-bit comparison binding (`JS8-NORM`). -/
structure Cmp8Expr where
  src : Slot
  isSgt : Bool
  inv : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Check that `e.src < ns`. -/
def Cmp8Expr.valid (ns : Nat) (e : Cmp8Expr) : Bool :=
  decide (e.src.toNat < ns)

/-- Invalidate all entries in `cenv` affected by destination slot(s) of a non-barrier `ins`. -/
def killCmp8Defs (fns : Array FnInfo) (cenv : Array (Option Cmp8Expr)) (ins : Instr) :
    Array (Option Cmp8Expr) :=
  cenv.mapIdx fun r oe =>
    if isDefSlot fns ins r then none
    else match oe with
      | none => none
      | some e => if isDefSlot fns ins e.src.toNat then none else oe

/-- Compute any new non-self signed-8-bit comparison binding produced by `ins`. -/
def cmp8NewDef? (ins : Instr) : Option (Slot × Cmp8Expr) :=
  match ins with
  | .cmpI o d a imm 56 =>
    if d != a && amodeRegOk d && amodeRegOk a then
      match evalJs8CmpKind? o imm with
      | some (isSgt, inv) => some (d, ⟨a, isSgt, inv⟩)
      | none => none
    else none
  | _ => none

/-- Advance symbolic signed-8-bit comparison environment `cenv` across `ins`. -/
def cmp8StepEnv (fns : Array FnInfo) (ns : Nat) (cenv : Array (Option Cmp8Expr))
    (ins : Instr) : Array (Option Cmp8Expr) :=
  if isAmodeBarrier ins then
    Array.replicate ns none
  else
    let cenv1 := killCmp8Defs fns cenv ins
    match cmp8NewDef? ins with
    | some (d, e) =>
      if d.toNat < ns && e.valid ns && e.src != d then
        cenv1.setIfInBounds d.toNat (some e)
      else cenv1
    | none => cenv1

/-- Match a single-register zero/nonzero conditional branch `(slot, branchOnNonzero, tgt)`. -/
def amodeZeroBr? : Instr → Option (Slot × Bool × UInt32)
  | .jnz c tgt => some (c, true, tgt)
  | .jneI c 0 tgt => some (c, true, tgt)
  | .jeqI c 0 tgt => some (c, false, tgt)
  | _ => none

/-- Rewrite a zero/nonzero conditional branch reading `c` into `.jsgt8` / `.jslt8` via `cenv`. -/
def foldBrCmp8WithEnv (cenv : Array (Option Cmp8Expr)) (ins : Instr) : Option Instr :=
  match amodeZeroBr? ins with
  | some (c, pos, tgt) =>
    match cenv.getD c.toNat none with
    | some e =>
      if amodeRegOk e.src && pos != e.inv then
        some (if e.isSgt then .jsgt8 e.src tgt else .jslt8 e.src tgt)
      else none
    | none => none
  | none => none

/-- Compute pre-state symbolic signed-8-bit comparison environments across `slice`. -/
def cmp8EnvLoop (fns : Array FnInfo) (ns : Nat) (targets : Array Bool)
    (slice : Array Instr) : Nat → Array (Option Cmp8Expr) → Array (Array (Option Cmp8Expr)) →
    Array (Array (Option Cmp8Expr))
  | k, cenv, acc =>
    if hk : k < slice.size then
      let cenvIn := if k == 0 || targets.getD k false then Array.replicate ns none else cenv
      let cenvNext := cmp8StepEnv fns ns cenvIn slice[k]
      cmp8EnvLoop fns ns targets slice (k + 1) cenvNext (acc.push cenvIn)
    else acc
termination_by k => slice.size - k

/-- Pre-state symbolic signed-8-bit comparison environments for all offsets in `slice`. -/
def computeCmp8Envs (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array (Array (Option Cmp8Expr)) :=
  let targets := computeTargets fn.entry.toNat slice
  cmp8EnvLoop fns fn.numSlots.toNat targets slice 0
    (Array.replicate fn.numSlots.toNat none) (Array.mkEmpty slice.size)

/-- Compositional optional-step reachability helper for `checkFoldInstrAt`. -/
@[inline] def optStepReach (step : Instr → Option Instr) (next : Instr → Bool) (x : Instr) : Bool :=
  next x || match step x with | some y => next y | none => false

/-- Check whether `ins'` is reachable from `ins` by optional address folding (`env`), indexed
displacement folding (`env`), store-truncation value folding (`tenv`), and `JS8-NORM` branch
folding (`cenv`). -/
def checkFoldInstrAt (env : Array (Option AddrExpr)) (tenv : Array (Option TruncExpr))
    (cenv : Array (Option Cmp8Expr)) (ins ins' : Instr) : Bool :=
  optStepReach (foldInstrWithEnv env)
    (optStepReach (foldIndexedIdxWithEnv env)
      (optStepReach (foldIndexedBaseWithEnv env)
        (optStepReach (foldStoreTruncWithEnv tenv)
          (optStepReach (foldBrCmp8WithEnv cenv) (· == ins')))))
    ins

/-- Compute the pre-state symbolic truncation environment at each local offset `k` of `slice`. -/
def truncEnvLoop (fns : Array FnInfo) (ns : Nat) (targets : Array Bool)
    (slice : Array Instr) : Nat → Array (Option TruncExpr) → Array (Array (Option TruncExpr)) →
    Array (Array (Option TruncExpr))
  | k, tenv, acc =>
    if hk : k < slice.size then
      let tenvIn := if k == 0 || targets.getD k false then Array.replicate ns none else tenv
      let tenvNext := truncStepEnv fns ns tenvIn slice[k]
      truncEnvLoop fns ns targets slice (k + 1) tenvNext (acc.push tenvIn)
    else acc
termination_by k => slice.size - k

/-- Pre-state symbolic truncation environments for all offsets in `slice`. -/
def computeTruncEnvs (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array (Array (Option TruncExpr)) :=
  let targets := computeTargets fn.entry.toNat slice
  truncEnvLoop fns fn.numSlots.toNat targets slice 0
    (Array.replicate fn.numSlots.toNat none) (Array.mkEmpty slice.size)

/-- Trusted Boolean validator for Stage-1 1-to-1 address-mode, store-truncation, and `JS8-NORM`
branch folding on a single function slice. -/
def checkFoldSlice (fns : Array FnInfo) (fn : FnInfo) (slice out : Array Instr) : Bool :=
  let n := slice.size
  out.size == n &&
  let envs := computeAmodeEnvs fns fn slice
  let tenvs := computeTruncEnvs fns fn slice
  let cenvs := computeCmp8Envs fns fn slice
  allBelow n fun k =>
    let ins := slice.getD k .trap
    let ins' := out.getD k .trap
    checkFoldInstrAt (envs.getD k #[]) (tenvs.getD k #[]) (cenvs.getD k #[]) ins ins'

/-- Check that every function in `P'` is a valid Stage-1 address-mode fold of `P`. -/
def checkFoldProg (P P' : Prog) : Bool :=
  P'.fns == P.fns &&
  P'.fnNames == P.fnNames &&
  P'.code.size == P.code.size &&
  allBelow P.fns.size fun i =>
    match P.fns[i]? with
    | none => false
    | some fn =>
      checkFoldSlice P.fns fn (extractSlice P.code fn) (extractSlice P'.code fn)

/-! ## 2. Trusted Stage-2 Dead Pure Address-Op Elimination (`verifyDeadElim0`) -/

/-- Pure single-def address-arithmetic instructions tracked for address-fold profitability. -/
def isAddrElimPure : Instr → Option Slot
  | .addM d .. | .addI d .. | .shlI d .. => some d
  | _ => none

/-- Non-cold 32-bit/8-bit truncations eligible for dead-trunc elimination across non-`wholeFn`
functions (even inside over-approximated loop-kernel `prot` spans). -/
def isTruncElimPure : Instr → Option Slot
  | .trunc d a m | .andI d a m =>
    if amodeRegOk d && amodeRegOk a && (m == 0xffffffff || m == 0xff) then some d else none
  | _ => none

/-- Non-self signed-8-bit `cmpI` temporaries eligible for dead-def elimination (`JS8-NORM`). -/
def isCmp8ElimPure : Instr → Option Slot
  | .cmpI o d a imm 56 =>
    if d != a && amodeRegOk d && amodeRegOk a && (evalJs8CmpKind? o imm).isSome then
      some d
    else none
  | _ => none

/-- Pure single-def instructions eligible for Stage-2 dead-def elimination. -/
def isElimPure : Instr → Option Slot
  | .addM d .. | .addI d .. | .shlI d .. => some d
  | .trunc d a m | .andI d a m =>
    if amodeRegOk d && amodeRegOk a && (m == 0xffffffff || m == 0xff) then some d else none
  | .cmpI o d a imm 56 =>
    if d != a && amodeRegOk d && amodeRegOk a && (evalJs8CmpKind? o imm).isSome then
      some d
    else none
  | _ => none

/-- In-place non-cold 32-bit or 8-bit self-truncation `(d, widthBytes)` (`d == a`). -/
def selfTruncWidth? : Instr → Option (Slot × UInt8)
  | .trunc d a m | .andI d a m =>
    if d == a && amodeRegOk d then
      if m == 0xffffffff then some (d, 4)
      else if m == 0xff then some (d, 1)
      else none
    else none
  | _ => none

/-- True iff `ins` is a narrow store of slot `d` (`bytes ≤ width`) whose address operands do not
read `d`. -/
def isNarrowStoreOf (d : Slot) (width : UInt8) : Instr → Bool
  | .st4 v p => width == 4 && v == d && p != d
  | .st4x v b i _ => width == 4 && v == d && b != d && i != d
  | .st4d v b _ => width == 4 && v == d && b != d
  | .st1 v p => (width == 1 || width == 4) && v == d && p != d
  | .st1x v b i _ => (width == 1 || width == 4) && v == d && b != d && i != d
  | .st1d v b _ => (width == 1 || width == 4) && v == d && b != d
  | _ => false

/-- Return `some d` iff `ins1` is an in-place self-truncation of `d` immediately feeding narrow
store `ins2` of `d` (with `d` not read by `ins2`'s address calculation). -/
def isSelfTruncStorePair (ins1 ins2 : Instr) : Option Slot :=
  match selfTruncWidth? ins1 with
  | some (d, w) => if isNarrowStoreOf d w ins2 then some d else none
  | none => none

/-- Match an in-place self signed-8-bit `cmpI o d d imm 56` immediately feeding zero/nonzero
branch `ins2` on `d` (`JS8-NORM`), returning `(d, fusedJsBr, tgt)`. -/
def isSelfJs8BrPair (ins1 ins2 : Instr) : Option (Slot × Instr × UInt32) :=
  match ins1, amodeZeroBr? ins2 with
  | .cmpI o d a imm 56, some (c, pos, tgt) =>
    if d == a && c == d && amodeRegOk d then
      match evalJs8CmpKind? o imm with
      | some (isSgt, inv) =>
        if pos != inv then
          some (d, if isSgt then .jsgt8 d tgt else .jslt8 d tgt, tgt)
        else none
      | none => none
    else none
  | _, _ => none

/-- Check that `(k, k + 1)` in `0`-based `slice` is a valid 2-to-1 self-`JS8-NORM` branch fusion in
`out` (requiring `k + 1` not to be a local jump target and `d` dead on both branch exits). -/
def isValidSelfJs8At (slice out : Array Instr) (targets : Array Bool)
    (liveIn : Array (Array Bool)) (pcMap : Array Nat) (k : Nat) : Bool :=
  let n := slice.size
  let j := pcMap.getD k out.size
  k + 2 < n && j + 1 < out.size &&
  !(targets.getD (k + 1) true) &&
  match isSelfJs8BrPair (slice.getD k .trap) (slice.getD (k + 1) .trap) with
  | some (d, repBr, tgt) =>
    tgt.toNat < n &&
    deadAt liveIn (k + 2) d && deadAt liveIn tgt.toNat d &&
    pcMap.getD (k + 1) out.size == j &&
    pcMap.getD (k + 2) out.size == j + 1 &&
    pcMap.getD tgt.toNat out.size < out.size &&
    out[j]! == remapInstr pcMap 0 0 repBr
  | none => false

/-- Trusted Boolean validator for one round of dead pure-instruction elimination on a `0`-based
function slice `slice → out` with backward liveness `liveIn` and mapping `pcMap`. -/
def verifyDeadElim0 (fns : Array FnInfo) (fn : FnInfo) (slice out : Array Instr)
    (liveIn : Array (Array Bool)) (pcMap : Array Nat) : Bool :=
  let n := slice.size
  let fn0 : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat n }
  let fnOut : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat out.size }
  let targets := computeTargets 0 slice
  0 < n && 0 < out.size && out.size ≤ n &&
  pcMap.size == n &&
  checkFnLive fns fn0 slice liveIn &&
  pcMap.getD 0 1 == 0 &&
  isTerm (out.getD (out.size - 1) .trap) &&
  wfRange out fns fnOut 0 out.size &&
  allBelow n fun k =>
    let j := pcMap.getD k out.size
    if !(j < out.size) then false
    else if k > 0 && isValidSelfJs8At slice out targets liveIn pcMap (k - 1) then
      true
    else if isValidSelfJs8At slice out targets liveIn pcMap k then
      true
    else
      let ins := slice[k]!
      let dropped :=
        (match isElimPure ins with
         | some d =>
           k + 1 < n && deadAt liveIn (k + 1) d && pcMap.getD (k + 1) out.size == j
         | none => false) ||
        (k + 2 < n &&
         match isSelfTruncStorePair ins (slice.getD (k + 1) .trap) with
         | some d => deadAt liveIn (k + 2) d && pcMap.getD (k + 1) out.size == j
         | none => false)
      if dropped then true
      else
        let fallOk :=
          if isTerm ins then true
          else k + 1 < n && j + 1 < out.size && pcMap.getD (k + 1) out.size == j + 1
        let tgtOk :=
          match instrTgt? ins with
          | none => true
          | some tgt => tgt.toNat < n && pcMap.getD tgt.toNat out.size < out.size
        out[j]! == remapInstr pcMap 0 0 ins && fallOk && tgtOk

/-- Untrusted single-round dead pure-instruction elimination and self-`JS8-NORM` branch fusion on
a `0`-based slice, never dropping address ops marked in `prot`. -/
def elimDeadSlice0Raw (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot : Array Bool) : Array Instr × Array (Array Bool) × Array Nat × Bool :=
  let n := slice.size
  let fn0 : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat n }
  let liveIn := (computeLiveHintsBits fns fn0 slice).map (bitsToRow fn.numSlots.toNat)
  let targets := computeTargets 0 slice
  let (kept, pcMap, didDrop) := Id.run do
    let mut out : Array Instr := Array.mkEmpty n
    let mut pm : Array Nat := Array.replicate n 0
    let mut droppedAny := false
    let mut replaceNext : Option Instr := none
    for k in [:n] do
      let ins := slice.getD k .trap
      pm := pm.setIfInBounds k out.size
      match replaceNext with
      | some repIns =>
        replaceNext := none
        out := out.push repIns
      | none =>
        let selfJs8? : Option Instr :=
          if !(prot.getD k false) && k + 2 < n &&
              !(targets.getD (k + 1) true) && !(prot.getD (k + 1) false) then
            match isSelfJs8BrPair ins (slice.getD (k + 1) .trap) with
            | some (d, repBr, tgt) =>
              if tgt.toNat < n && deadAt liveIn (k + 2) d && deadAt liveIn tgt.toNat d then
                some repBr
              else none
            | none => none
          else none
        match selfJs8? with
        | some repBr =>
          droppedAny := true
          replaceNext := some repBr
        | none =>
          let dropAddr :=
            !(prot.getD k false) &&
            match isAddrElimPure ins with
            | some d => k + 1 < n && deadAt liveIn (k + 1) d
            | none => false
          let dropCmp8 :=
            !(prot.getD k false) &&
            match isCmp8ElimPure ins with
            | some d => k + 1 < n && deadAt liveIn (k + 1) d
            | none => false
          let dropTrunc :=
            (match isTruncElimPure ins with
             | some d => k + 1 < n && deadAt liveIn (k + 1) d
             | none => false) ||
            (k + 2 < n &&
             match isSelfTruncStorePair ins (slice.getD (k + 1) .trap) with
             | some d => deadAt liveIn (k + 2) d
             | none => false)
          if dropAddr || dropCmp8 || dropTrunc then
            droppedAny := true
          else
            out := out.push ins
    return (out, pm, droppedAny)
  if !didDrop then (slice, liveIn, Array.range n, false)
  else (kept.map (remapInstr pcMap 0 0), liveIn, pcMap, true)

/-- Checked single-round dead pure-instruction elimination on a `0`-based slice. -/
def elimDeadSlice0Checked (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot : Array Bool) : Array Instr × Array Bool × Bool :=
  let (out, liveIn, pcMap, didDrop) := elimDeadSlice0Raw fns fn slice prot
  if didDrop && verifyDeadElim0 fns fn slice out liveIn pcMap then
    let prot' := Id.run do
      let mut p := Array.replicate out.size false
      for k in [:slice.size] do
        if prot.getD k false then
          let j := pcMap.getD k out.size
          if j < out.size then p := p.setIfInBounds j true
      return p
    (out, prot', true)
  else
    (slice, prot, false)

/-! ## 3. Kernel-Region Protection & Profitability-Filtered Driver (`fuseAmode`) -/

/-- Mark `[lo, hi]` inclusive in `arr` (clamped to `arr.size`). -/
def markRange (arr : Array Bool) (lo hi : Nat) : Array Bool := Id.run do
  let mut a := arr
  let hi' := min hi (a.size - 1)
  if a.size == 0 || lo > hi' then return a
  for k in [lo : hi' + 1] do
    a := a.setIfInBounds k true
  return a

/-- Find the maximum offset in `slice` whose jump target lands on `entry + hdr` or `entry + lo`,
ensuring loop bodies whose `exitOff < headerOff` are protected through their back-edge latch. -/
def findBackEdgeHi (entry : Nat) (slice : Array Instr) (hdr lo hi : Nat) : Nat :=
  Id.run do
    let mut best := hi
    for k in [:slice.size] do
      match instrTgt? (slice.getD k .trap) with
      | some tgt =>
        let t := tgt.toNat
        if t == entry + hdr || t == entry + lo then
          if k > best then best := k
      | none => pure ()
    return best

/-- Extract `(headerOff, lo, hi)` for a recognized `StdKernelDesc`. -/
def stdKernelSpan : StdKernelDesc → Option (Nat × Nat × Nat)
  | .mem d =>
    let lo := min d.headerOff d.bodyOff
    let hi := max (max d.headerOff d.bodyOff) d.exitOff
    some (d.headerOff, lo, hi)
  | .limbAdd d => some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .addMul d => some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .scan (.u64AndNz d) =>
    some (d.headerOff, min d.headerOff (min d.foundOff d.exitOff),
      max (max d.headerOff d.foundOff) d.exitOff)
  | .scan (.u8Ws d) =>
    some (d.headerOff, min d.headerOff (min d.eofOff d.nonWsOff),
      max (max d.headerOff d.eofOff) d.nonWsOff)
  | .scan (.u8WsRot d) =>
    some (d.headerOff, min d.headerOff (min d.eofOff d.nonWsOff),
      max (max d.headerOff d.eofOff) d.nonWsOff)
  | .scan (.u8Dec d) =>
    some (d.headerOff, min d.headerOff (min d.nonDigOff (min d.ovfOff d.eofOff)),
      max (max d.headerOff d.nonDigOff) (max d.ovfOff d.eofOff))
  | .scan (.u32OrEq d) =>
    some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .scan (.u32ShlEq d) =>
    some (d.headerOff, min d.headerOff (min d.foundOff d.exitOff),
      max (max d.headerOff d.foundOff) d.exitOff)
  | .leb128 d =>
    let lo := min (min d.headerOff d.contOff) (min d.doneOff d.failOff)
    let hi := max (max d.headerOff d.contOff) (max d.doneOff d.failOff)
    some (d.headerOff, lo, hi)
  | .memBit d =>
    let lo := min (min d.headerOff d.bodyOff) d.exitOff
    let hi := max (max d.headerOff d.bodyOff) d.exitOff
    some (d.headerOff, lo, hi)
  | .indirectScan (.u32U8 d) =>
    some (d.headerOff, min d.headerOff (min d.foundOff d.exitOff),
      max (max d.headerOff d.foundOff) d.exitOff)
  | .indirectScan (.i32AbsScan d) =>
    some (d.headerOff, min d.headerOff (min d.nonNegOff (min d.zeroOff d.failOff)),
      max (max d.headerOff d.nonNegOff) (max d.zeroOff d.failOff))
  | .indirectScan (.i32AbsClear d) =>
    some (d.headerOff, min d.headerOff d.exitOff, max d.headerOff d.exitOff)
  | .indirectScan (.u32U32Count d) =>
    some (d.headerOff, min d.headerOff (min d.exitSkipOff d.exitHitOff),
      max (max d.headerOff d.exitSkipOff) d.exitHitOff)
  | .indirectScan (.link32U8 d) =>
    some (d.headerOff, min d.headerOff (min d.breakOff d.endOff),
      max (max d.headerOff d.breakOff) d.endOff)
  | .sortShift d =>
    some (d.headerOff, min d.headerOff d.exitOff, max (d.headerOff + 11) d.exitOff)
  | .natGcd | .float64 _ => none

/-- Compute per-function protection masks for all already-recognized macro-kernels in `P`,
plus a boolean array marking functions that contain whole-function or loop kernels. -/
def computeKernelProt (P : Prog) : Array (Array Bool) × Array Bool := Id.run do
  let mut prot : Array (Array Bool) :=
    P.fns.map fun fn => Array.replicate fn.codeLen.toNat false
  let mut wholeFn : Array Bool := Array.replicate P.fns.size false
  let wfClosed := P.wf && progClosed P
  if !wfClosed then return (prot, wholeFn)
  -- 1. Whole-function canonical `bn_divmod` (`natDivOpcode`)
  for fnIdx in findBnDivModFns P do
    if fnIdx < P.fns.size then
      wholeFn := wholeFn.setIfInBounds fnIdx true
      prot := prot.setIfInBounds fnIdx (Array.replicate P.fns[fnIdx]!.codeLen.toNat true)
  -- 2. `LimbKernel` (`limbOpcode`) loop ranges
  let mut skipPcs := Array.replicate P.code.size false
  for (fnIdx, d) in recognizeProgLimbKernels P do
    if fnIdx < P.fns.size then
      let fn := P.fns[fnIdx]!
      let sl := extractSlice P.code fn
      let lo := min d.headerOff (min d.bodyOff d.exitOff)
      let hi := findBackEdgeHi fn.entry.toNat sl d.headerOff lo
        (max (max d.headerOff d.bodyOff) d.exitOff)
      prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi + 1))
      let pc := fn.entry.toNat + d.headerOff
      if pc < skipPcs.size then skipPcs := skipPcs.setIfInBounds pc true
  for fnIdx in findBnDivModFns P do
    if fnIdx < P.fns.size then
      let pc := P.fns[fnIdx]!.entry.toNat
      if pc < skipPcs.size then skipPcs := skipPcs.setIfInBounds pc true
  -- 3. Unified `StdKernel` (`stdKernelOpcode`) functions & loop ranges
  for (_, ent) in recognizeProgStdKernels P skipPcs do
    let fnIdx := ent.fnIdx.toNat
    if fnIdx < P.fns.size then
      match ent.desc with
      | .natGcd =>
        for cIdx in collectCallClosure P fnIdx do
          if cIdx < P.fns.size then
            wholeFn := wholeFn.setIfInBounds cIdx true
            prot := prot.setIfInBounds cIdx (Array.replicate P.fns[cIdx]!.codeLen.toNat true)
      | .float64 _ =>
        wholeFn := wholeFn.setIfInBounds fnIdx true
        prot := prot.setIfInBounds fnIdx (Array.replicate P.fns[fnIdx]!.codeLen.toNat true)
      | .indirectScan (.i32AbsScan d) =>
        let fn := P.fns[fnIdx]!
        let sl := extractSlice P.code fn
        match d.watchSkip? with
        | some ws =>
          -- `watchSkip` only inspects the 4 compact watch-compactor blocks (`st`, `kl`, `bin`,
          -- `bl`), not the 240+ outer BCP propagation instructions between `st` and `endOff`.
          let kl := ws.headerOff
          let st := ws.largeUnsatOff - 5
          let bin := ws.binUnsatOff - 7
          prot := prot.modify fnIdx fun a =>
            let a1 := markRange a (st - 1) (st + 5)
            let a2 := markRange a1 (kl - 1) (kl + 5)
            let a3 := markRange a2 (bin - 1) (bin + 7)
            match sl[bin + 6]? with
            | some (.jsgt8 _ blPc) =>
              if fn.entry.toNat ≤ blPc.toNat then
                let bl := blPc.toNat - fn.entry.toNat
                markRange a3 (bl - 1) (bl + 2)
              else a3
            | _ => a3
        | none =>
          match stdKernelSpan ent.desc with
          | some (hdr, lo, hi) =>
            let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
            prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
          | none => pure ()
      | other =>
        match stdKernelSpan other with
        | some (hdr, lo, hi) =>
          let fn := P.fns[fnIdx]!
          let sl := extractSlice P.code fn
          let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
          -- Expand loop range conservatively by 2 ops before header in case of setup/latch ops.
          prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
        | none => pure ()
  -- 4. Also protect standalone `MemBitKernel` and `ScanKernel` loops (including
  --    un-slot-allocated programs tested directly by `MemBitKernelTest` / `ScanLimbKernelTest`).
  for (fnIdx, d) in recognizeProgMemBitKernels P do
    if fnIdx < P.fns.size then
      if let some (hdr, lo, hi) := stdKernelSpan (.memBit d) then
        let fn := P.fns[fnIdx]!
        let sl := extractSlice P.code fn
        let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
        prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
  for (fnIdx, d) in recognizeProgScanKernels P do
    if fnIdx < P.fns.size then
      if let some (hdr, lo, hi) := stdKernelSpan (.scan d) then
        let fn := P.fns[fnIdx]!
        let sl := extractSlice P.code fn
        let hi' := findBackEdgeHi fn.entry.toNat sl hdr lo hi
        prot := prot.modify fnIdx (fun a => markRange a (lo - 2) (hi' + 1))
  return (prot, wholeFn)

/-- Extract the address register read by a foldable load/store instruction. -/
def memAddrSlot? : Instr → Option Slot
  | .ld8 _ p _ | .st8 _ p | .ld8d _ p _ _ | .st8d _ p _
  | .ld4 _ p _ | .st4 _ p | .ld4d _ p _ _ | .st4d _ p _
  | .ld1 _ p _ | .st1 _ p | .ld1d _ p _ _ | .st1d _ p _ => some p
  | _ => none

/-- Extract the index register of an indexed load/store instruction. -/
def indexedIdxSlot? : Instr → Option Slot
  | .ld8x _ _ i _ _ | .st8x _ _ i _
  | .ld4x _ _ i _ _ | .st4x _ _ i _
  | .ld1x _ _ i _ _ | .st1x _ _ i _ => some i
  | _ => none

/-- Extract the base register of an indexed load/store instruction. -/
def indexedBaseSlot? : Instr → Option Slot
  | .ld8x _ b _ _ _ | .st8x _ b _ _
  | .ld4x _ b _ _ _ | .st4x _ b _ _
  | .ld1x _ b _ _ _ | .st1x _ b _ _ => some b
  | _ => none

/-- Check whether a folded address-mode instruction packs inline into `Pack64` via flat `PackOp`
dispatch without `coldOpcode` (`255`) escape (`ld8x` = 137, `st8x` = 138, `ld8d` = 18,
`st8d` = 95, `ld4x` = 4, `st4x` = 22, `ld4d` = 139, `st4d` = 140, `ld1x` = 66, `st1x` = 102,
`ld1d` = 141, `st1d` = 142; guarded below against cannibalizing chained superops). -/
def isPrimaryPackableAmode : Instr → Bool
  | .ld8x d b i disp m =>
    amodeRegOk d && amodeRegOk b && amodeRegOk i && amodeDispOk disp && m == amodeFullMask64
  | .st8x v b i disp | .st4x v b i disp | .st1x v b i disp =>
    amodeRegOk v && amodeRegOk b && amodeRegOk i && amodeDispOk disp
  | .ld4x d b i disp m =>
    amodeRegOk d && amodeRegOk b && amodeRegOk i && amodeDispOk disp && m == 0xffffffff
  | .ld1x d b i disp m =>
    amodeRegOk d && amodeRegOk b && amodeRegOk i && amodeDispOk disp && m == 0xff
  | .ld8d d b disp m =>
    amodeRegOk d && amodeRegOk b && amodeDispOk disp && m == amodeFullMask64
  | .ld4d d b disp m =>
    amodeRegOk d && amodeRegOk b && amodeDispOk disp && m == 0xffffffff
  | .ld1d d b disp m =>
    amodeRegOk d && amodeRegOk b && amodeDispOk disp && m == 0xff
  | .st8d v b disp | .st4d v b disp | .st1d v b disp =>
    amodeRegOk v && amodeRegOk b && amodeDispOk disp
  | _ => false

/-- True iff `slice[k0..k0+minTail]` stays in-bounds and neither `k0 + 1` nor `k0 + 2` is a jump
target. -/
def isNonTargetTripleAt (slice : Array Instr) (targets : Array Bool)
    (k0 minTail : Nat) : Bool :=
  k0 + minTail < slice.size &&
    !(targets.getD (k0 + 1) false) && !(targets.getD (k0 + 2) false)

/-- True iff both `d1` and `d2` are dead at `pc` in bitset liveness `origLive`. -/
def deadPairAt (origLive : Array (Array UInt64)) (pc : Nat) (d1 d2 : Slot) : Bool :=
  !(liveBitGet (origLive.getD pc #[]) d1.toNat) &&
    !(liveBitGet (origLive.getD pc #[]) d2.toNat)

/-- True iff `slice[k0..k0+2]` forms a non-target `Pack64` `op 60` (`addM64 + ld8 + subb`,
`triAddLdSubb`) single-dispatch chained superop. -/
def isOp60SuperAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  isNonTargetTripleAt slice targets k0 2 &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .addM d1 a1 a2 m1, .ld8 d2 p m2, .subb s1 s2 a b c m3 =>
      m1 == amodeFullMask64 && m2 == amodeFullMask64 && m3 == amodeFullMask64 &&
        amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 &&
        amodeRegOk d2 && amodeRegOk s1 && amodeRegOk s2 &&
        amodeRegOk a && amodeRegOk b && amodeRegOk c &&
        d1 == p && d2 == a && d2 != b && d2 != c && d1 != b && d1 != c
    | _, _, _ => false

/-- Syntactic check for a non-target `op 38` (`addM64 + ld8 + st8`, `triAddLdSt8`) triple. -/
def isOp38ShapeAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  isNonTargetTripleAt slice targets k0 3 &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .addM d1 a1 a2 m1, .ld8 d2 p m2, .st8 v dst =>
      m1 == amodeFullMask64 && m2 == amodeFullMask64 &&
        amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 &&
        amodeRegOk d2 && amodeRegOk v && amodeRegOk dst &&
        d1 == p && d2 == v && d2 != dst && d1 != dst
    | _, _, _ => false

/-- Exact `skipDead = 3` liveness-verified check for primary `op 38` (`addM64 + ld8 + st8`). -/
def isOp38SuperAt (slice : Array Instr) (targets : Array Bool)
    (origLive : Array (Array UInt64)) (k0 : Nat) : Bool :=
  isOp38ShapeAt slice targets k0 &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap with
    | .addM d1 .., .ld8 d2 .. => deadPairAt origLive (k0 + 3) d1 d2
    | _, _ => false

/-- Syntactic check for a non-target `op 14` (`shlI64 + or + st8`, `triShlOrSt8`) triple. -/
def isOp14ShapeAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  isNonTargetTripleAt slice targets k0 3 &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .shlI d1 a1 sh m1, .or d2 a2 b2, .st8 v dst =>
      m1 == amodeFullMask64 && sh.toNat < 64 &&
        amodeRegOk d1 && amodeRegOk a1 &&
        amodeRegOk d2 && amodeRegOk a2 && amodeRegOk b2 &&
        amodeRegOk v && amodeRegOk dst &&
        d1 == b2 && d2 == v && d1 != dst && d2 != dst
    | _, _, _ => false

/-- Exact `skipDead = 3` liveness-verified check for `op 14` (`shlI64 + or + st8`). -/
def isOp14SuperAt (slice : Array Instr) (targets : Array Bool)
    (origLive : Array (Array UInt64)) (k0 : Nat) : Bool :=
  isOp14ShapeAt slice targets k0 &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap with
    | .shlI d1 .., .or d2 .. => deadPairAt origLive (k0 + 3) d1 d2
    | _, _ => false

/-- True iff `slice[k0..k0+2]` forms a non-target `Pack64` `op 40` (`addM64 + movI32 + st1`,
`triAddMovSt1`) triple. -/
def isOp40SuperAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  isNonTargetTripleAt slice targets k0 2 &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .addM d1 a1 a2 m1, .movI d2 imm, .st1 v dst =>
      m1 == amodeFullMask64 && imm ≤ 0xffffffff &&
        amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 && amodeRegOk d2 &&
        d1 != d2 && d2 == v && d1 == dst
    | _, _, _ => false

/-- True iff `slice[k0..k0+2]` forms a non-target `Pack64` `op 54` (`addM64 + ld1 + jeqI8`) or
`op 158` (`addM64 + ld1 + jsgt8`) triple. -/
def isAddLd1BrSuperAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  isNonTargetTripleAt slice targets k0 2 &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .addM d1 a1 a2 m1, .ld1 d2 p m2, br =>
      m1 == amodeFullMask64 && m2 == 0xff &&
        amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 && amodeRegOk d2 && d1 == p &&
        match br with
        | .jeqI a imm _ => imm < 256 && d2 == a
        | .jsgt8 a _ => d2 == a
        | _ => false
    | _, _, _ => false

/-- True iff folding `ins` at `k` into `fIns` would cannibalize a chained `Pack64` superop
(`op 60` `addM64+ld8+subb`, `op 38` `addM64+ld8+st8`, `op 14` `shlI64+or+st8`, `op 40`
`addM64+movI32+st1`, `op 54` `addM64+ld1+jeqI8`, or `op 158` `addM64+ld1+jsgt8`). -/
def blocksChainedSuperOp (slice : Array Instr) (targets : Array Bool)
    (origLive : Array (Array UInt64)) (k : Nat) (ins fIns : Instr) : Bool :=
  match ins, fIns with
  | .ld8 .., .ld8x .. =>
    k > 0 && (isOp60SuperAt slice targets (k - 1) || isOp38SuperAt slice targets origLive (k - 1))
  | .st8 .., .st8x .. | .st8 .., .st8d .. =>
    k ≥ 2 &&
      (isOp38SuperAt slice targets origLive (k - 2) ||
        isOp14SuperAt slice targets origLive (k - 2))
  | .ld1 .., .ld1x .. | .ld1 .., .ld1d .. =>
    k > 0 && isAddLd1BrSuperAt slice targets (k - 1)
  | .st1 .., .st1x .. | .st1 .., .st1d .. =>
    k ≥ 2 && isOp40SuperAt slice targets (k - 2)
  | _, _ => false

/-- Extract the stored value register read by a narrow store instruction. -/
def storeValSlot? : Instr → Option Slot
  | .st4 v _ | .st4x v .. | .st4d v ..
  | .st1 v _ | .st1x v .. | .st1d v .. => some v
  | _ => none

/-- Replace only the stored value register of a narrow store instruction. -/
def replaceStoreVal (ins : Instr) (newV : Slot) : Instr :=
  match ins with
  | .st4 _ p => .st4 newV p
  | .st4x _ b i disp => .st4x newV b i disp
  | .st4d _ b disp => .st4d newV b disp
  | .st1 _ p => .st1 newV p
  | .st1x _ b i disp => .st1x newV b i disp
  | .st1d _ b disp => .st1d newV b disp
  | other => other

/-- Compute profitability-filtered Stage-1 folded slice for a single function:
1. Folds a load/store address only if (a) the folded instruction packs inline without `coldOpcode`
   escape (`isPrimaryPackableAmode`) and does not cannibalize a chained `Pack64` superop
   (`op 60`, `op 38`, `op 14`, `op 40`, `op 54`, `op 158`; `blocksChainedSuperOp`), (b) its address
   register's defining op in the same basic block is unprotected and becomes dead after folding,
   and (c) any adjacent feeding `shlI` (`op 2`/`op 5`/`op 7`) also becomes dead.
2. Rewrites a narrow-store value operand (`st4*` / `st1*`) through a redundant truncation in the
   same basic block when the truncation's defining instruction is unprotected and becomes dead. -/
def foldAmodeSliceRaw (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot : Array Bool) : Array Instr × Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let targets := computeTargets fn.entry.toNat slice
  let envs := computeAmodeEnvs fns fn slice
  let tenvs := computeTruncEnvs fns fn slice
  let cenvs := computeCmp8Envs fns fn slice
  let hasSkipDead3Cand : Bool := Id.run do
    for k0 in [:n] do
      if isOp38ShapeAt slice targets k0 || isOp14ShapeAt slice targets k0 then return true
    return false
  let origLive := if hasSkipDead3Cand then computeLiveHintsBits fns fn slice else #[]
  -- Tentative fold of eligible memory addresses, indexed displacements, narrow-store truncations,
  -- and `JS8-NORM` conditional branches.
  let (tent, addrOnly, defPc, idxDefPc, baseDefPc, valDefPc, brDefPc, anyTent) := Id.run do
    let mut out : Array Instr := Array.mkEmpty n
    let mut aOnly : Array Instr := Array.mkEmpty n
    let mut lastDef : Array (Option Nat) := Array.replicate ns none
    let mut truncDefPc : Array (Option Nat) := Array.replicate ns none
    let mut cmp8DefPc : Array (Option Nat) := Array.replicate ns none
    let mut addrDef : Array (Option Nat) := Array.replicate n none
    let mut idxDef : Array (Option Nat) := Array.replicate n none
    let mut baseDef : Array (Option Nat) := Array.replicate n none
    let mut valDef : Array (Option (Slot × Nat)) := Array.replicate n none
    let mut brDef : Array (Option (Instr × Nat)) := Array.replicate n none
    let mut anyF := false
    for k in [:n] do
      if k == 0 || targets.getD k false then
        lastDef := Array.replicate ns none
        truncDefPc := Array.replicate ns none
        cmp8DefPc := Array.replicate ns none
      let ins := slice.getD k .trap
      let envK := envs.getD k #[]
      let addrFolded? :=
        if prot.getD k false then none
        else
          match foldInstrWithEnv envK ins with
          | some fIns =>
            if isPrimaryPackableAmode fIns &&
                !(blocksChainedSuperOp slice targets origLive k ins fIns) then
              some fIns
            else none
          | none => none
      let mut ins1 := addrFolded?.getD ins
      aOnly := aOnly.push ins1
      if addrFolded?.isSome then
        anyF := true
        match memAddrSlot? ins with
        | some p => addrDef := addrDef.setIfInBounds k (lastDef.getD p.toNat none)
        | none => pure ()
      else if !(prot.getD k false) then
        match foldIndexedIdxWithEnv envK ins1 with
        | some iIns =>
          if isPrimaryPackableAmode iIns then
            anyF := true
            if let some iSlot := indexedIdxSlot? ins1 then
              idxDef := idxDef.setIfInBounds k (lastDef.getD iSlot.toNat none)
            ins1 := iIns
        | none => pure ()
        match foldIndexedBaseWithEnv envK ins1 with
        | some bIns =>
          if isPrimaryPackableAmode bIns then
            anyF := true
            if let some bSlot := indexedBaseSlot? ins1 then
              baseDef := baseDef.setIfInBounds k (lastDef.getD bSlot.toNat none)
            ins1 := bIns
        | none => pure ()
      let mut ins2 := ins1
      match storeValSlot? ins1, foldStoreTruncWithEnv (tenvs.getD k #[]) ins1 with
      | some oldV, some vIns =>
        match storeValSlot? vIns, truncDefPc.getD oldV.toNat none with
        | some newV, some vDpc =>
          anyF := true
          valDef := valDef.setIfInBounds k (some (newV, vDpc))
          ins2 := vIns
        | _, _ => pure ()
      | _, _ => pure ()
      if !(prot.getD k false) then
        match amodeZeroBr? ins2, foldBrCmp8WithEnv (cenvs.getD k #[]) ins2 with
        | some (c, _, _), some bIns =>
          if let some cDpc := cmp8DefPc.getD c.toNat none then
            anyF := true
            brDef := brDef.setIfInBounds k (some (bIns, cDpc))
            ins2 := bIns
        | _, _ => pure ()
      out := out.push ins2
      if isAmodeBarrier ins then
        lastDef := Array.replicate ns none
        truncDefPc := Array.replicate ns none
        cmp8DefPc := Array.replicate ns none
      else
        match isAddrElimPure ins with
        | some d => lastDef := lastDef.setIfInBounds d.toNat (some k)
        | none =>
          for v in [:ns] do
            if isDefSlot fns ins v then
              lastDef := lastDef.setIfInBounds v none
        match truncNewDef? ins with
        | some (d, _) => truncDefPc := truncDefPc.setIfInBounds d.toNat (some k)
        | none =>
          for v in [:ns] do
            if isDefSlot fns ins v then
              truncDefPc := truncDefPc.setIfInBounds v none
        match cmp8NewDef? ins with
        | some (d, _) => cmp8DefPc := cmp8DefPc.setIfInBounds d.toNat (some k)
        | none =>
          for v in [:ns] do
            if isDefSlot fns ins v then
              cmp8DefPc := cmp8DefPc.setIfInBounds v none
    return (out, aOnly, addrDef, idxDef, baseDef, valDef, brDef, anyF)
  if !anyTent then (slice, false)
  else
    -- Iterated dead-pure neutralization (up to 4 rounds) so multi-use 2-level affine `addI` chains
    -- and shared `shlI` temporaries accurately converge to dead.
    let liveFinal : Array (Array UInt64) := Id.run do
      let mut arr := tent
      let mut liveCur := computeLiveHintsBits fns fn arr
      for _ in [:4] do
        let mut chg := false
        for k in [:n] do
          if k + 1 < n then
            let curIns := arr.getD k .trap
            let cand? :=
              match isTruncElimPure curIns with
              | some d => some d
              | none =>
                if !(prot.getD k false) then
                  match isAddrElimPure curIns with
                  | some d => some d
                  | none => isCmp8ElimPure curIns
                else none
            match cand? with
            | some d =>
              if !(liveBitGet (liveCur.getD (k + 1) #[]) d.toNat) then
                arr := arr.setIfInBounds k (.movI d 0)
                chg := true
            | none => pure ()
        if chg then
          liveCur := computeLiveHintsBits fns fn arr
      return liveCur
    let isAddrDefDead (dpc? : Option Nat) : Bool :=
      match dpc? with
      | some dpc =>
        if prot.getD dpc false then false
        else
          match isAddrElimPure (slice.getD dpc .trap) with
          | some d => dpc + 1 < n && !(liveBitGet (liveFinal.getD (dpc + 1) #[]) d.toNat)
          | none => false
      | none => false
    let (finalOut, anyKept) := Id.run do
      let mut out : Array Instr := Array.mkEmpty n
      let mut keptAny := false
      for k in [:n] do
        let ins := slice.getD k .trap
        let aIns := addrOnly.getD k ins
        let envK := envs.getD k #[]
        let keepAddr :=
          if aIns == ins then false
          else if !(isAddrDefDead (defPc.getD k none)) then false
          else
            match defPc.getD k none with
            | some dpc =>
              -- Avoid stranding an adjacent `shlI` that `Pack64` fuses with `addM` into
              -- single-dispatch superops (`op 2`, `op 5`, `op 7`).
              match slice.getD dpc .trap with
              | .addM _ a1 a2 _ =>
                if dpc > 0 && !(targets.getD dpc false) then
                  match slice.getD (dpc - 1) .trap with
                  | .shlI shlD _ _ _ =>
                    if shlD == a1 || shlD == a2 then
                      !(prot.getD (dpc - 1) false) &&
                        !(liveBitGet (liveFinal.getD dpc #[]) shlD.toNat)
                    else true
                  | _ => true
                else true
              | _ => true
            | none => false
        let mut baseIns := if keepAddr then aIns else ins
        if keepAddr then keptAny := true
        else
          if isAddrDefDead (idxDefPc.getD k none) then
            if let some iIns := foldIndexedIdxWithEnv envK baseIns then
              baseIns := iIns
              keptAny := true
          if isAddrDefDead (baseDefPc.getD k none) then
            if let some bIns := foldIndexedBaseWithEnv envK baseIns then
              baseIns := bIns
              keptAny := true
        let mut finalIns := baseIns
        match valDefPc.getD k none with
        | some (newV, vDpc) =>
          let keepVal :=
            vDpc + 1 < n &&
            match isTruncElimPure (slice.getD vDpc .trap) with
            | some vd => !(liveBitGet (liveFinal.getD (vDpc + 1) #[]) vd.toNat)
            | none => false
          if keepVal then
            keptAny := true
            finalIns := replaceStoreVal baseIns newV
        | none => pure ()
        match brDefPc.getD k none with
        | some (bIns, cDpc) =>
          let keepBr :=
            !(prot.getD cDpc false) && cDpc + 1 < n &&
            match isCmp8ElimPure (slice.getD cDpc .trap) with
            | some cd => !(liveBitGet (liveFinal.getD (cDpc + 1) #[]) cd.toNat)
            | none => false
          if keepBr then
            keptAny := true
            finalIns := bIns
        | none => pure ()
        out := out.push finalIns
      return (out, keptAny)
    (finalOut, anyKept)

/-- Stage 1: Verified 1-to-1 block-local address-mode folding across `P`. -/
def foldAmodeProg (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else
    let (code', anyF) := Id.run do
      let mut c := P.code
      let mut anyChg := false
      for i in [:P.fns.size] do
        if !(wholeFn.getD i false) then
          let fn := P.fns[i]!
          let slice := extractSlice P.code fn
          let (folded, chg) := foldAmodeSliceRaw P.fns fn slice (prot.getD i #[])
          if chg && checkFoldSlice P.fns fn slice folded then
            let e := fn.entry.toNat
            if e + folded.size ≤ c.size then
              for k in [:folded.size] do
                c := c.setIfInBounds (e + k) (folded.getD k .trap)
              anyChg := true
      return (c, anyChg)
    if !anyF then P
    else
      let P' : Prog := { P with code := code' }
      if checkFoldProg P P' && P'.wf && progClosed P' then P' else P

/-- Remap every local branch target of `slice` from `oldEntry` to `newEntry` (`FuseAmode` copy). -/
def amodeRemapFnSlice (slice : Array Instr) (oldEntry newEntry : Nat) : Array Instr :=
  if oldEntry == newEntry then slice
  else
    slice.map fun ins =>
      match instrTgt? ins with
      | none => ins
      | some tgt =>
        let tn := tgt.toNat
        if tn ≥ oldEntry && tn - oldEntry < slice.size then
          let newTgt := UInt32.ofNat (newEntry + (tn - oldEntry))
          match ins with
          | .jmp _ => .jmp newTgt
          | .jnz c _ => .jnz c newTgt
          | .jeq a b _ => .jeq a b newTgt
          | .jne a b _ => .jne a b newTgt
          | .jult a b _ => .jult a b newTgt
          | .juge a b _ => .juge a b newTgt
          | .jeqI a imm _ => .jeqI a imm newTgt
          | .jneI a imm _ => .jneI a imm newTgt
          | .jtst a imm _ => .jtst a imm newTgt
          | .jntst a imm _ => .jntst a imm newTgt
          | .jvgt b i _ => .jvgt b i newTgt
          | .jvge b i _ => .jvge b i newTgt
          | .jsgt8 a _ => .jsgt8 a newTgt
          | .jslt8 a _ => .jslt8 a newTgt
          | .incjlt i lim _ => .incjlt i lim newTgt
          | other => other
        else ins

/-- Pack `0`-based slices into a contiguous `Prog` (`FuseAmode` copy). -/
def amodePackSlices0 (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) : Prog :=
  let rec go (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo) : Prog :=
    if hi : i < fns.size then
      let fn := fns[i]
      let sl := slices.getD i #[]
      let remapped := amodeRemapFnSlice sl 0 newEntry
      let fn' : FnInfo :=
        { fn with entry := UInt32.ofNat newEntry, codeLen := UInt32.ofNat remapped.size }
      go (i + 1) (newEntry + remapped.size)
        (remapped.foldl Array.push codeAcc) (fnsAcc.push fn')
    else
      { code := codeAcc, fns := fnsAcc, fnNames := fnNames }
  termination_by fns.size - i
  let tot := slices.foldl (fun acc s => acc + s.size) 0
  go 0 0 (Array.mkEmpty tot) (Array.mkEmpty fns.size)

/-- Per-function `0`-based dead-eliminated slices (`Array.ofFn` for clean proof indexing). -/
def elimDeadSlices0 (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool) :
    Array (Array Instr) :=
  Array.ofFn fun i : Fin P.fns.size =>
    let fn := P.fns[i.1]
    let s0 := amodeRemapFnSlice (extractSlice P.code fn) fn.entry.toNat 0
    if wholeFn.getD i.1 false then s0
    else (elimDeadSlice0Checked P.fns fn s0 (prot.getD i.1 #[])).1

/-- Per-function updated protection masks after one round of `elimDeadSlice0Checked`. -/
def elimDeadProt0 (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool) :
    Array (Array Bool) :=
  Array.ofFn fun i : Fin P.fns.size =>
    let fn := P.fns[i.1]
    let s0 := amodeRemapFnSlice (extractSlice P.code fn) fn.entry.toNat 0
    if wholeFn.getD i.1 false then prot.getD i.1 #[]
    else (elimDeadSlice0Checked P.fns fn s0 (prot.getD i.1 #[])).2.1

/-- Check whether any function dropped at least one instruction in `elimDeadSlices0`. -/
def elimDeadAnyDropped (P : Prog) (slices0 : Array (Array Instr)) : Bool :=
  allBelow P.fns.size (fun i =>
    match P.fns[i]?, slices0[i]? with
    | some fn, some sl => sl.size == fn.codeLen.toNat
    | _, _ => true) |> (! ·)

/-- Sum of `codeLen` across all functions in `P`. -/
def amodeTotalCodeLen (P : Prog) : Nat :=
  P.fns.foldl (fun acc fn => acc + fn.codeLen.toNat) 0

/-- Single round of verified dead pure-instruction elimination across `P`. -/
def elimDeadProg1 (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool) :
    Prog × Array (Array Bool) × Bool :=
  if !P.wf || !progClosed P || P.fns.size == 0 || 2 ^ 32 ≤ amodeTotalCodeLen P then (P, prot, false)
  else
    let slices0 := elimDeadSlices0 P prot wholeFn
    if !(elimDeadAnyDropped P slices0) then (P, prot, false)
    else
      let out := amodePackSlices0 P.fnNames P.fns slices0
      if out.wf && progClosed out then
        (out, elimDeadProt0 P prot wholeFn, true)
      else (P, prot, false)

/-- Top-level verified block-local CISC address-mode folding + dead-temp elimination pass
(Stage 1 `foldAmodeProg` + up to 4 rounds of Stage 2 `elimDeadProg1` for 2-level affine chains). -/
def fuseAmode (P : Prog) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else
    let (prot, wholeFn) := computeKernelProt P
    let P1 := foldAmodeProg P prot wholeFn
    let (P2, prot2, d1) := elimDeadProg1 P1 prot wholeFn
    if !d1 then P2
    else
      let (P3, prot3, d2) := elimDeadProg1 P2 prot2 wholeFn
      if !d2 then P3
      else
        let (P4, prot4, d3) := elimDeadProg1 P3 prot3 wholeFn
        if !d3 then P4
        else (elimDeadProg1 P4 prot4 wholeFn).1

end LeanQbe.T.FastInterp
