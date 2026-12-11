/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Fuse

/-!
# Slot-Allocator Copy/Constant Propagation Certificate & Analysis (`FastInterp.SlotAllocCopyProp`)

Helper definitions and trusted forward-dataflow certificate checker for `FastInterp.SlotAlloc`:
* Instruction def/copy/remap accessors (`isCopyInstr`, `instrDef0?`, `instrDef1?`, `remapSlots`,
  `slotReqOf`) and slice/operand checks (`checkSliceMap`, `checkExtraOperands`, `checkSuccMap`).
* Pure constant/comparison evaluators (`evalCmpU`, `swapCmpCode`, `evalConstInstr`,
  `constBranchDir`), `.movI` prefix stepper (`stepMovIPrefix`), and instruction specialization
  validator (`checkSpecWithUses`).
* Certificate types and trusted validator (`CopyPropCert`, `nextOutVC`, `nextOutPhys`,
  `checkCertSuccEdge`, `checkCertStep`, `checkCopyPropCert`, `checkFnCopyProp`, `checkSlotInst`),
  plus fast empty-row-aware validator (`checkCopyPropCertFast`) and sparse bounded fixed-point
  solver (`computeCopyPropCert`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

/-! ## 1. Instruction Def/Copy Accessors, Slot Remapping, and Required Slots -/

/-- Extract `(dst, src)` if `ins` is a zero-cost copy instruction (`.mov` or `.zext`). -/
def isCopyInstr : Instr → Option (Slot × Slot)
  | .mov d a | .zext d a => some (d, a)
  | _ => none

/-- Extract the primary destination slot of `ins` (`some i` for `.incjlt`, `none` for `call`/stores
and pure control flow). -/
def instrDef0? : Instr → Option Slot
  | .addM d .. | .subM d .. | .mulM d .. | .negM d .. | .and d .. | .or d .. | .xor d ..
  | .notM d .. | .shlM d .. | .lshr d .. | .ashr d .. | .rotl d .. | .rotr d ..
  | .addI d .. | .subI d .. | .mulI d .. | .andI d .. | .orI d .. | .xorI d ..
  | .shlI d .. | .lshrI d .. | .ashrI d .. | .rotlI d .. | .rotrI d ..
  | .mov d .. | .movI d .. | .cmp _ d .. | .cmpI _ d .. | .select d ..
  | .zext d .. | .sext d .. | .trunc d ..
  | .addc d .. | .subb d .. | .umulw d .. | .smulw d ..
  | .udiv d .. | .sdiv d .. | .urem d .. | .srem d .. | .udiv0 d .. | .sdiv0 d ..
  | .clz d .. | .ctz d .. | .popcnt d .. | .bswap d ..
  | .ld1 d .. | .ld2 d .. | .ld4 d .. | .ld8 d .. | .ldBool d ..
  | .ld4x d .. | .ld1x d .. | .ld8d d .. | .ld8x d .. | .ld4d d .. | .ld1d d ..
  | .incjlt d .. | .stackAddr d .. =>
    some d
  | .st1 .. | .st2 .. | .st4 .. | .st8 .. | .st4x .. | .st1x .. | .st8d ..
  | .st8x .. | .st4d .. | .st1d ..
  | .jmp _ | .jnz .. | .call .. | .callTable .. | .ret _ | .trap
  | .jeq .. | .jne .. | .jult .. | .juge ..
  | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. =>
    none

/-- Extract the secondary destination slot of a 2-result instruction (`addc`/`subb`/`umulw`/
`smulw`). -/
def instrDef1? : Instr → Option Slot
  | .addc _ d1 .. | .subb _ d1 .. | .umulw _ d1 .. | .smulw _ d1 .. => some d1
  | _ => none

/-- Extract `(argBase, retBase)` from `.call` / `.callTable`, or `(0, 0)` otherwise. -/
def instrCallBases : Instr → Slot × Slot
  | .call _ argBase retBase => (argBase, retBase)
  | .callTable _ _ argBase retBase _ _ => (argBase, retBase)
  | _ => (0, 0)

/-- Extract `resBase` from `.ret`, or `0` otherwise. -/
def instrRetBase : Instr → Slot
  | .ret resBase => resBase
  | _ => 0

/-- Rewrite all slot operands of `ins`: source operands via `src`, primary/secondary defs to
`d0`/`d1`, `.call` bases to `argB`/`retB`, `.ret` base to `resB`, preserving targets and
immediates. -/
def remapSlots (src : Slot → Slot) (d0 d1 argB retB resB : Slot) : Instr → Instr
  | .addM _ a b m => .addM d0 (src a) (src b) m
  | .subM _ a b m => .subM d0 (src a) (src b) m
  | .mulM _ a b m => .mulM d0 (src a) (src b) m
  | .negM _ a m => .negM d0 (src a) m
  | .and _ a b => .and d0 (src a) (src b)
  | .or _ a b => .or d0 (src a) (src b)
  | .xor _ a b => .xor d0 (src a) (src b)
  | .notM _ a m => .notM d0 (src a) m
  | .shlM _ a b n m => .shlM d0 (src a) (src b) n m
  | .lshr _ a b n => .lshr d0 (src a) (src b) n
  | .ashr _ a b n m => .ashr d0 (src a) (src b) n m
  | .rotl _ a b n m => .rotl d0 (src a) (src b) n m
  | .rotr _ a b n m => .rotr d0 (src a) (src b) n m
  | .addI _ a imm m => .addI d0 (src a) imm m
  | .subI _ a imm m => .subI d0 (src a) imm m
  | .mulI _ a imm m => .mulI d0 (src a) imm m
  | .andI _ a imm => .andI d0 (src a) imm
  | .orI _ a imm => .orI d0 (src a) imm
  | .xorI _ a imm => .xorI d0 (src a) imm
  | .shlI _ a amt m => .shlI d0 (src a) amt m
  | .lshrI _ a amt => .lshrI d0 (src a) amt
  | .ashrI _ a amt sh m => .ashrI d0 (src a) amt sh m
  | .rotlI _ a amt n m => .rotlI d0 (src a) amt n m
  | .rotrI _ a amt n m => .rotrI d0 (src a) amt n m
  | .mov _ a => .mov d0 (src a)
  | .movI _ imm => .movI d0 imm
  | .cmp o _ a b sh => .cmp o d0 (src a) (src b) sh
  | .cmpI o _ a imm sh => .cmpI o d0 (src a) imm sh
  | .select _ c a b => .select d0 (src c) (src a) (src b)
  | .zext _ a => .zext d0 (src a)
  | .sext _ a sh m => .sext d0 (src a) sh m
  | .trunc _ a m => .trunc d0 (src a) m
  | .addc _ _ a b c n m => .addc d0 d1 (src a) (src b) (src c) n m
  | .subb _ _ a b c m => .subb d0 d1 (src a) (src b) (src c) m
  | .umulw _ _ a b n m => .umulw d0 d1 (src a) (src b) n m
  | .smulw _ _ a b n sh m => .smulw d0 d1 (src a) (src b) n sh m
  | .udiv _ a b => .udiv d0 (src a) (src b)
  | .sdiv _ a b sh m => .sdiv d0 (src a) (src b) sh m
  | .urem _ a b => .urem d0 (src a) (src b)
  | .srem _ a b sh m => .srem d0 (src a) (src b) sh m
  | .udiv0 _ a b => .udiv0 d0 (src a) (src b)
  | .sdiv0 _ a b sh m => .sdiv0 d0 (src a) (src b) sh m
  | .clz _ a sh => .clz d0 (src a) sh
  | .ctz _ a n => .ctz d0 (src a) n
  | .popcnt _ a => .popcnt d0 (src a)
  | .bswap _ a sh => .bswap d0 (src a) sh
  | .ld1 _ a m => .ld1 d0 (src a) m
  | .ld2 _ a m => .ld2 d0 (src a) m
  | .ld4 _ a m => .ld4 d0 (src a) m
  | .ld8 _ a m => .ld8 d0 (src a) m
  | .ldBool _ a => .ldBool d0 (src a)
  | .st1 v a => .st1 (src v) (src a)
  | .st2 v a => .st2 (src v) (src a)
  | .st4 v a => .st4 (src v) (src a)
  | .st8 v a => .st8 (src v) (src a)
  | .jmp tgt => .jmp tgt
  | .jnz c tgt => .jnz (src c) tgt
  | .call fnIdx _ _ => .call fnIdx argB retB
  | .callTable tblIdx idxSlot _ _ arity retCount =>
    .callTable tblIdx (src idxSlot) argB retB arity retCount
  | .ret _ => .ret resB
  | .trap => .trap
  | .ld4x _ b i disp m => .ld4x d0 (src b) (src i) disp m
  | .st4x v b i disp => .st4x (src v) (src b) (src i) disp
  | .ld1x _ b i disp m => .ld1x d0 (src b) (src i) disp m
  | .st1x v b i disp => .st1x (src v) (src b) (src i) disp
  | .ld8d _ b disp m => .ld8d d0 (src b) disp m
  | .st8d v b disp => .st8d (src v) (src b) disp
  | .ld8x _ b i disp m => .ld8x d0 (src b) (src i) disp m
  | .st8x v b i disp => .st8x (src v) (src b) (src i) disp
  | .ld4d _ b disp m => .ld4d d0 (src b) disp m
  | .st4d v b disp => .st4d (src v) (src b) disp
  | .ld1d _ b disp m => .ld1d d0 (src b) disp m
  | .st1d v b disp => .st1d (src v) (src b) disp
  | .jeq a b tgt => .jeq (src a) (src b) tgt
  | .jne a b tgt => .jne (src a) (src b) tgt
  | .jult a b tgt => .jult (src a) (src b) tgt
  | .juge a b tgt => .juge (src a) (src b) tgt
  | .jeqI a imm tgt => .jeqI (src a) imm tgt
  | .jneI a imm tgt => .jneI (src a) imm tgt
  | .jtst a imm tgt => .jtst (src a) imm tgt
  | .jntst a imm tgt => .jntst (src a) imm tgt
  | .jvgt b i tgt => .jvgt (src b) (src i) tgt
  | .jvge b i tgt => .jvge (src b) (src i) tgt
  | .jsgt8 a tgt => .jsgt8 (src a) tgt
  | .jslt8 a tgt => .jslt8 (src a) tgt
  | .incjlt i lim tgt => .incjlt (src i) (src lim) tgt
  | .stackAddr _ off => .stackAddr d0 off

/-- Minimum `numSlots` required by a single instruction `ins`. -/
def slotReqOf (fns : Array FnInfo) (retCount : Nat) : Instr → Nat
  | .addM d a b _ | .subM d a b _ | .mulM d a b _
  | .and d a b | .or d a b | .xor d a b
  | .shlM d a b _ _ | .lshr d a b _ | .ashr d a b _ _
  | .rotl d a b _ _ | .rotr d a b _ _
  | .cmp _ d a b _ | .udiv d a b | .sdiv d a b _ _
  | .urem d a b | .srem d a b _ _ | .udiv0 d a b | .sdiv0 d a b _ _
  | .ld4x d a b _ _ | .st4x d a b _ | .ld1x d a b _ _ | .st1x d a b _
  | .ld8x d a b _ _ | .st8x d a b _ =>
    max (d.toNat + 1) (max (a.toNat + 1) (b.toNat + 1))
  | .negM d a _ | .notM d a _ | .addI d a _ _ | .subI d a _ _ | .mulI d a _ _
  | .andI d a _ | .orI d a _ | .xorI d a _
  | .shlI d a _ _ | .lshrI d a _ | .ashrI d a _ _ _
  | .rotlI d a _ _ _ | .rotrI d a _ _ _
  | .mov d a | .cmpI _ d a _ _ | .zext d a | .sext d a _ _ | .trunc d a _
  | .clz d a _ | .ctz d a _ | .popcnt d a | .bswap d a _
  | .ld1 d a _ | .ld2 d a _ | .ld4 d a _ | .ld8 d a _ | .ldBool d a
  | .st1 d a | .st2 d a | .st4 d a | .st8 d a
  | .ld8d d a _ _ | .st8d d a _ | .ld4d d a _ _ | .st4d d a _
  | .ld1d d a _ _ | .st1d d a _
  | .jeq d a _ | .jne d a _ | .jult d a _ | .juge d a _
  | .jvgt d a _ | .jvge d a _ | .incjlt d a _ =>
    max (d.toNat + 1) (a.toNat + 1)
  | .movI d _ | .stackAddr d _ | .jnz d _ | .jeqI d _ _ | .jneI d _ _ | .jtst d _ _ | .jntst d _ _
  | .jsgt8 d _ | .jslt8 d _ =>
    d.toNat + 1
  | .select d c a b | .umulw d c a b _ _ | .smulw d c a b _ _ _ =>
    max (max (d.toNat + 1) (c.toNat + 1)) (max (a.toNat + 1) (b.toNat + 1))
  | .addc d0 d1 a b c _ _ | .subb d0 d1 a b c _ =>
    max (max (d0.toNat + 1) (d1.toNat + 1))
      (max (a.toNat + 1) (max (b.toNat + 1) (c.toNat + 1)))
  | .jmp _ | .trap => 0
  | .call fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => 0
    | some callee =>
      max (argBase.toNat + callee.arity.toNat) (retBase.toNat + callee.retCount.toNat)
  | .callTable _ idxSlot argBase retBase arity retCount =>
    max (idxSlot.toNat + 1) (max (argBase.toNat + arity.toNat) (retBase.toNat + retCount.toNat))
  | .ret resBase => resBase.toNat + retCount

/-! ## 2. Trusted Boolean Validator (`checkFnSlotAlloc`) -/

/-- Check that contiguous source slice `[base, base + count)` maps to `[base', base' + count)`. -/
def checkSliceMap (row : Array Slot) (base count : Nat) (base' : Slot) : Bool :=
  count == 0 ||
    rangeAll 0 count fun i => (row.getD (base + i) 0).toNat == base'.toNat + i

/-- Check extra operand constraints for `incjlt`, 2-result ops, `call`, and `ret`. -/
def checkExtraOperands (fns : Array FnInfo) (fn : FnInfo) (ins : Instr)
    (row : Array Slot) (d0 d1 argB resB : Slot) : Bool :=
  match ins with
  | .incjlt i lim _ => i == lim || row.getD i.toNat 0 != row.getD lim.toNat 0
  | .addc sd0 sd1 .. | .subb sd0 sd1 .. | .umulw sd0 sd1 .. | .smulw sd0 sd1 .. =>
    if sd0 == sd1 then d0 == d1 else d0 != d1
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => checkSliceMap row argBase.toNat callee.arity.toNat argB
  | .callTable _ _ argBase _ arity _ => checkSliceMap row argBase.toNat arity.toNat argB
  | .ret resBase => checkSliceMap row resBase.toNat fn.retCount.toNat resB
  | _ => true

/-- Check color-map preservation and non-clobbering from `ins` (with `row`) to successor
`(nextLive, nextRow)`. -/
def checkSuccMap (fns : Array FnInfo) (ns : Nat) (ins : Instr) (row : Array Slot)
    (d0 d1 retB : Slot) (nextLive : Array Bool) (nextRow : Array Slot) : Bool :=
  allBelow ns fun v =>
    if !(nextLive.getD v false) then true
    else
      let cv' := nextRow.getD v 0
      match instrDef1? ins, instrDef0? ins with
      | some sd1, some sd0 =>
        if v == sd1.toNat then cv' == d1
        else if v == sd0.toNat then cv' == d0
        else
          let cv := row.getD v 0
          cv' == cv && cv != d0 && cv != d1
      | none, some sd0 =>
        if v == sd0.toNat then cv' == d0
        else
          let cv := row.getD v 0
          cv' == cv && cv != d0
      | _, _ =>
        match ins with
        | .call fnIdx _ retBase =>
          match fns[fnIdx.toNat]? with
          | none => false
          | some callee =>
            if inRange retBase.toNat callee.retCount.toNat v then
              cv'.toNat == retB.toNat + (v - retBase.toNat)
            else
              let cv := row.getD v 0
              cv' == cv && !(inRange retB.toNat callee.retCount.toNat cv.toNat)
        | .callTable _ _ _ retBase _ retCount =>
          if inRange retBase.toNat retCount.toNat v then
            cv'.toNat == retB.toNat + (v - retBase.toNat)
          else
            let cv := row.getD v 0
            cv' == cv && !(inRange retB.toNat retCount.toNat cv.toNat)
        | _ => cv' == row.getD v 0

/-- Unsigned/equality comparison evaluation (`o < 6`) for constant folding. -/
def evalCmpU (o : CmpCode) (a b : UInt64) : Option Bool :=
  match o with
  | 0 => some (a == b)
  | 1 => some (a != b)
  | 2 => some (a < b)
  | 3 => some (a ≤ b)
  | 4 => some (b < a)
  | 5 => some (b ≤ a)
  | _ => none

/-- Flip comparison predicate when swapping operands (`(a op b) ↔ (b (swapCmpCode op) a)`). -/
def swapCmpCode (o : CmpCode) : CmpCode :=
  match o with
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 4 => 2
  | 3 => 5
  | 5 => 3
  | 6 => 8
  | 8 => 6
  | 7 => 9
  | 9 => 7
  | _ => o

/-- Pure non-trapping single-result constant evaluation of `ins` under virtual constant map `vc`. -/
def evalConstInstr (vc : Slot → Option UInt64) (ins : Instr) : Option UInt64 :=
  match ins with
  | .mov _ a | .zext _ a => vc a
  | .movI _ c => some c
  | .negM _ a m => (vc a).map fun x => (0 - x) &&& m
  | .notM _ a m => (vc a).map fun x => (~~~x) &&& m
  | .trunc _ a m => (vc a).map fun x => x &&& m
  | .sext _ a sh m => (vc a).map (evalSext sh m)
  | .clz _ a sh => (vc a).map fun x => clz64 x - sh.toUInt64
  | .ctz _ a n => (vc a).map (evalCtz n)
  | .popcnt _ a => (vc a).map popcnt64
  | .bswap _ a sh => (vc a).map fun x => bswap64 x >>> sh.toUInt64
  | .addM _ a b m => match vc a, vc b with | some x, some y => some ((x + y) &&& m) | _, _ => none
  | .subM _ a b m =>
    if a == b then some 0
    else match vc a, vc b with | some x, some y => some ((x - y) &&& m) | _, _ => none
  | .mulM _ a b m =>
    match vc a, vc b with
    | some 0, _ | _, some 0 => some 0
    | some x, some y => some ((x * y) &&& m)
    | _, _ => none
  | .and _ a b =>
    match vc a, vc b with
    | some 0, _ | _, some 0 => some 0
    | some x, some y => some (x &&& y)
    | _, _ => none
  | .or _ a b =>
    match vc a, vc b with
    | some 0xffffffffffffffff, _ | _, some 0xffffffffffffffff => some 0xffffffffffffffff
    | some x, some y => some (x ||| y)
    | _, _ => none
  | .xor _ a b =>
    if a == b then some 0
    else match vc a, vc b with | some x, some y => some (x ^^^ y) | _, _ => none
  | .shlM _ a b n m =>
    match vc a, vc b with
    | some 0, _ => some 0
    | some x, some y => some ((x <<< (y % n.toUInt64)) &&& m)
    | _, _ => none
  | .lshr _ a b n =>
    match vc a, vc b with
    | some 0, _ => some 0
    | some x, some y => some (x >>> (y % n.toUInt64))
    | _, _ => none
  | .ashr _ a b n m =>
    match vc a, vc b with | some x, some y => some (evalAshr n m x y) | _, _ => none
  | .rotl _ a b n m =>
    match vc a, vc b with | some x, some y => some (evalRotl n m x y) | _, _ => none
  | .rotr _ a b n m =>
    match vc a, vc b with | some x, some y => some (evalRotr n m x y) | _, _ => none
  | .udiv _ a b =>
    match vc a, vc b with
    | some x, some y => if y != 0 then some (x / y) else none
    | _, _ => none
  | .urem _ a b =>
    match vc a, vc b with
    | some x, some y => if y != 0 then some (x % y) else none
    | _, _ => none
  | .sdiv _ a b sh m =>
    match vc a, vc b with | some x, some y => evalSdiv sh m x y | _, _ => none
  | .srem _ a b sh m =>
    match vc a, vc b with | some x, some y => evalSrem sh m x y | _, _ => none
  | .udiv0 _ a b =>
    match vc a, vc b with
    | _, some 0 => some 0
    | some x, some y => some (x / y)
    | _, _ => none
  | .sdiv0 _ a b sh m =>
    match vc a, vc b with
    | _, some 0 => some 0
    | some x, some y => some (evalSdiv0 sh m x y)
    | _, _ => none
  | .addI _ a imm m => (vc a).map fun x => (x + imm) &&& m
  | .subI _ a imm m => (vc a).map fun x => (x - imm) &&& m
  | .mulI _ a imm m =>
    if imm == 0 then some 0 else (vc a).map fun x => (x * imm) &&& m
  | .andI _ a imm =>
    if imm == 0 then some 0 else (vc a).map fun x => x &&& imm
  | .orI _ a imm =>
    if imm == 0xffffffffffffffff then some 0xffffffffffffffff else (vc a).map fun x => x ||| imm
  | .xorI _ a imm => (vc a).map fun x => x ^^^ imm
  | .shlI _ a amt m => (vc a).map fun x => (x <<< amt.toUInt64) &&& m
  | .lshrI _ a amt => (vc a).map fun x => x >>> amt.toUInt64
  | .ashrI _ a amt sh m => (vc a).map (evalAshrI amt sh m)
  | .rotlI _ a amt n m => (vc a).map (evalRotlI amt n m)
  | .rotrI _ a amt n m => (vc a).map (evalRotrI amt n m)
  | .cmp o _ a b sh =>
    if a == b && o.toNat < 10 then
      some (if o == 0 || o == 3 || o == 5 || o == 7 || o == 9 then 1 else 0)
    else match vc a, vc b with
    | some x, some y => if o.toNat < 10 then some (evalCmp o sh x y) else none
    | _, _ => none
  | .cmpI o _ a imm sh =>
    match vc a with
    | some x => if o.toNat < 10 then some (evalCmp o sh x imm) else none
    | none => none
  | .select _ c a b =>
    if a == b then vc a
    else match vc c with
    | some cv => if cv != 0 then vc a else vc b
    | none => none
  | _ => none

/-- Statically evaluate a constant-condition branch (`some true` = taken, `some false` = fall). -/
def constBranchDir (vc : Slot → Option UInt64) : Instr → Option Bool
  | .jnz c _ => (vc c).map (· != 0)
  | .jeq a b _ =>
    if a == b then some true
    else match vc a, vc b with | some x, some y => some (x == y) | _, _ => none
  | .jne a b _ =>
    if a == b then some false
    else match vc a, vc b with | some x, some y => some (x != y) | _, _ => none
  | .jult a b _ =>
    if a == b then some false
    else match vc a, vc b with | some x, some y => some (x < y) | _, _ => none
  | .juge a b _ =>
    if a == b then some true
    else match vc a, vc b with | some x, some y => some (x ≥ y) | _, _ => none
  | .jeqI a imm _ => (vc a).map (· == imm)
  | .jneI a imm _ => (vc a).map (· != imm)
  | .jtst a imm _ => if imm == 0 then some false else (vc a).map fun x => (x &&& imm) != 0
  | .jntst a imm _ => if imm == 0 then some true else (vc a).map fun x => (x &&& imm) == 0
  | .jsgt8 a _ => (vc a).map isSgt8
  | .jslt8 a _ => (vc a).map isSlt8
  | _ => none

/-- Clear all `pEq` entries equal to `dst` or targeting `dst`. -/
def peKill (dst : Slot) (pe : Array (Option Slot)) : Array (Option Slot) :=
  if !(pe.any Option.isSome) then pe
  else
    let pe1 := pe.map fun v =>
      match v with
      | some q => if q == dst then none else some q
      | none => none
    pe1.setIfInBounds dst.toNat none

/-- Clear all `pEq` entries touching `[base, base + count)`. -/
def peKillRange (base count : Nat) (pe : Array (Option Slot)) : Array (Option Slot) :=
  if !(pe.any Option.isSome) then pe
  else
    (Array.range pe.size).map fun i =>
      if inRange base count i then none
      else match pe.getD i none with
        | some q => if inRange base count q.toNat then none else some q
        | none => none

/-- Clear `Option` array entries inside `[base, base + count)`. -/
def clearOptRange {α : Type} (base count : Nat) (xs : Array (Option α)) : Array (Option α) :=
  if !(xs.any Option.isSome) then xs
  else
    (Array.range xs.size).map fun i =>
      if inRange base count i then none else xs.getD i none

/-- Pad an empty (`#[]`) `Option` row up to size `sz` (`none`-filled) for spec comparison. -/
def padOpt {α : Type} (sz : Nat) (xs : Array (Option α)) : Array (Option α) :=
  if xs.size == sz then xs else Array.replicate sz none

/-- Pad an empty (`#[]`) `Bool` row up to size `sz` (`false`-filled) for spec comparison. -/
def padBool (sz : Nat) (xs : Array Bool) : Array Bool :=
  if xs.size == sz then xs else Array.replicate sz false

/-- Expand an empty (`#[]`) `Option` row before indexed `setIfInBounds`. -/
@[inline] def ensureOpt {α : Type} (sz : Nat) (xs : Array (Option α)) : Array (Option α) :=
  if xs.size == sz then xs else Array.replicate sz none

/-- Execute a prefix of `.movI` instructions starting at `pre[j]`, expanding empty `pc` lazily. -/
def stepMovIPrefixFast (pre : Array Instr) (ns' j fuel : Nat)
    (pc : Array (Option UInt64)) (pe : Array (Option Slot)) (touched : Array Bool) :
    Nat × Array (Option UInt64) × Array (Option Slot) × Array Bool :=
  match fuel with
  | 0 => (j, pc, pe, touched)
  | f + 1 =>
    match pre[j]? with
    | some (.movI dst imm) =>
      let pe' := if pc.getD dst.toNat none == some imm then pe else peKill dst pe
      let pc' := (ensureOpt ns' pc).setIfInBounds dst.toNat (some imm)
      let touched' := touched.setIfInBounds dst.toNat true
      stepMovIPrefixFast pre ns' (j + 1) f pc' pe' touched'
    | _ => (j, pc, pe, touched)

/-- Execute a prefix of `.movI` instructions starting at `pre[j]`, updating `pConst`/`pEq`
and recording modified physical slots in `touched`. -/
def stepMovIPrefix (pre : Array Instr) (j fuel : Nat)
    (pc : Array (Option UInt64)) (pe : Array (Option Slot)) (touched : Array Bool) :
    Nat × Array (Option UInt64) × Array (Option Slot) × Array Bool :=
  match fuel with
  | 0 => (j, pc, pe, touched)
  | f + 1 =>
    match pre[j]? with
    | some (.movI dst imm) =>
      let pe' := if pc.getD dst.toNat none == some imm then pe else peKill dst pe
      let pc' := pc.setIfInBounds dst.toNat (some imm)
      let touched' := touched.setIfInBounds dst.toNat true
      stepMovIPrefix pre (j + 1) f pc' pe' touched'
    | _ => (j, pc, pe, touched)

/-- Validate one kept instruction `ins'` against source `ins` (exact remap, constant evaluation,
immediate/neg specialization, or folded branch) plus non-deferred read-operand guarantees. -/
def checkSpecWithUses (fns : Array FnInfo) (fn : FnInfo) (vc : Slot → Option UInt64)
    (matOk : Slot → Bool) (row : Array Slot) (d0 d1 argB retB resB : Slot)
    (ins ins' : Instr) : Bool :=
  let src (s : Slot) : Slot := row.getD s.toNat 0
  if ins' == remapSlots src d0 d1 argB retB resB ins then
    forEachUse fns fn ins (fun u => matOk (UInt16.ofNat u)) &&
    checkExtraOperands fns fn ins row d0 d1 argB resB
  else
    match evalConstInstr vc ins with
    | some imm => ins' == .movI d0 imm
    | none =>
      match ins, ins' with
      | .addM _ a b m, .addI d0' a' imm m' =>
        d0' == d0 && m' == m &&
          ((vc b == some imm && a' == src a && matOk a) ||
           (vc a == some imm && a' == src b && matOk b))
      | .subM _ a b m, .subI d0' a' imm m' =>
        d0' == d0 && m' == m && vc b == some imm && a' == src a && matOk a
      | .subM _ a b m, .negM d0' b' m' =>
        d0' == d0 && m' == m && vc a == some 0 && b' == src b && matOk b
      | .mulM _ a b m, .mulI d0' a' imm m' =>
        d0' == d0 && m' == m &&
          ((vc b == some imm && a' == src a && matOk a) ||
           (vc a == some imm && a' == src b && matOk b))
      | .and _ a b, .andI d0' a' imm =>
        d0' == d0 &&
          ((vc b == some imm && a' == src a && matOk a) ||
           (vc a == some imm && a' == src b && matOk b))
      | .or _ a b, .orI d0' a' imm =>
        d0' == d0 &&
          ((vc b == some imm && a' == src a && matOk a) ||
           (vc a == some imm && a' == src b && matOk b))
      | .xor _ a b, .xorI d0' a' imm =>
        d0' == d0 &&
          ((vc b == some imm && a' == src a && matOk a) ||
           (vc a == some imm && a' == src b && matOk b))
      | .shlM _ a b n m, .shlI d0' a' amt m' =>
        d0' == d0 && m' == m && n > 0 &&
          match vc b with
          | some y => (y % n.toUInt64).toNat == amt.toNat && a' == src a && matOk a
          | none => false
      | .lshr _ a b n, .lshrI d0' a' amt =>
        d0' == d0 && n > 0 &&
          match vc b with
          | some y => (y % n.toUInt64).toNat == amt.toNat && a' == src a && matOk a
          | none => false
      | .cmp o _ a b sh, .cmpI o' d0' a' imm sh' =>
        d0' == d0 && sh' == sh &&
          ((o' == o && vc b == some imm && a' == src a && matOk a) ||
           (o' == swapCmpCode o && vc a == some imm && a' == src b && matOk b))
      | .select _ c a b, .mov d0' x' | .select _ c a b, .zext d0' x' =>
        d0' == d0 &&
          match vc c with
          | some cv => if cv != 0 then x' == src a && matOk a else x' == src b && matOk b
          | none => false
      | .jeq a b tgt, .jeqI a' imm tgt' =>
        tgt' == tgt &&
          ((vc b == some imm && a' == src a && matOk a) ||
           (vc a == some imm && a' == src b && matOk b))
      | .jne a b tgt, .jneI a' imm tgt' =>
        tgt' == tgt &&
          ((vc b == some imm && a' == src a && matOk a) ||
           (vc a == some imm && a' == src b && matOk b))
      | _, .jmp tgt' =>
        constBranchDir vc ins == some true && instrTgt? ins == some tgt'
      | _, _ => false

/-- Untrusted forward dataflow certificate checked locally by `checkCopyPropCert`. -/
structure CopyPropCert where
  reach : Array Bool
  vConst : Array (Array (Option UInt64))
  defd : Array (Array Bool)
  pConst : Array (Array (Option UInt64))
  pEq : Array (Array (Option Slot))

/-- Expand all empty (`#[]`) rows in `cert` to dense `(ns, ns')` rows for spec matching. -/
def padCert (ns ns' : Nat) (cert : CopyPropCert) : CopyPropCert :=
  { reach := cert.reach
    vConst := cert.vConst.map (padOpt ns)
    defd := cert.defd.map (padBool ns)
    pConst := cert.pConst.map (padOpt ns')
    pEq := cert.pEq.map (padOpt ns') }

/-- Virtual constant map resulting after executing source `ins` from `vc`. -/
def nextOutVC (fns : Array FnInfo) (vc : Array (Option UInt64)) (ins : Instr) :
    Array (Option UInt64) :=
  let vcf (s : Slot) := vc.getD s.toNat none
  match ins with
  | .incjlt i _ _ => vc.setIfInBounds i.toNat none
  | .call fnIdx _ retBase =>
    match fns[fnIdx.toNat]? with
    | none => vc
    | some callee => clearOptRange retBase.toNat callee.retCount.toNat vc
  | .callTable _ _ _ retBase _ retCount => clearOptRange retBase.toNat retCount.toNat vc
  | _ =>
    match instrDef1? ins, instrDef0? ins with
    | some sd1, some sd0 =>
      (vc.setIfInBounds sd0.toNat none).setIfInBounds sd1.toNat none
    | none, some sd0 =>
      vc.setIfInBounds sd0.toNat (evalConstInstr vcf ins)
    | _, _ => vc

/-- Empty-row-aware `nextOutVC` fast path preserving `padOpt ns`. -/
def nextOutVCFast (fns : Array FnInfo) (ns : Nat) (vc : Array (Option UInt64)) (ins : Instr) :
    Array (Option UInt64) :=
  let vcf (s : Slot) := vc.getD s.toNat none
  match ins with
  | .incjlt i _ _ => if vc.isEmpty then vc else vc.setIfInBounds i.toNat none
  | .call fnIdx _ retBase =>
    if vc.isEmpty then vc
    else match fns[fnIdx.toNat]? with
      | none => vc
      | some callee => clearOptRange retBase.toNat callee.retCount.toNat vc
  | .callTable _ _ _ retBase _ retCount =>
    if vc.isEmpty then vc else clearOptRange retBase.toNat retCount.toNat vc
  | _ =>
    match instrDef1? ins, instrDef0? ins with
    | some sd1, some sd0 =>
      if vc.isEmpty then vc
      else (vc.setIfInBounds sd0.toNat none).setIfInBounds sd1.toNat none
    | none, some sd0 =>
      match evalConstInstr vcf ins with
      | some c => (ensureOpt ns vc).setIfInBounds sd0.toNat (some c)
      | none => if vc.isEmpty then vc else vc.setIfInBounds sd0.toNat none
    | _, _ => vc

/-- Target `pConst` and `pEq` maps resulting after executing `ins'` from `(pc, pe)`. -/
def nextOutPhys (fns : Array FnInfo) (pc : Array (Option UInt64)) (pe : Array (Option Slot))
    (ins' : Instr) : Array (Option UInt64) × Array (Option Slot) :=
  match ins' with
  | .movI d0 imm =>
    let pe' := if pc.getD d0.toNat none == some imm then pe else peKill d0 pe
    (pc.setIfInBounds d0.toNat (some imm), pe')
  | .mov d0 a' | .zext d0 a' =>
    let root := (pe.getD a'.toNat none).getD a'
    let c? := match pc.getD a'.toNat none with
      | some c => some c
      | none => match pc.getD root.toNat none with
        | some c => some c
        | none => if d0 == root then pc.getD d0.toNat none else none
    let pc' := pc.setIfInBounds d0.toNat c?
    let pe' := if d0 == root then pe else (peKill d0 pe).setIfInBounds d0.toNat (some root)
    (pc', pe')
  | .call fnIdx _ retB =>
    match fns[fnIdx.toNat]? with
    | none => (pc, pe)
    | some callee =>
      let rc := callee.retCount.toNat
      (clearOptRange retB.toNat rc pc, peKillRange retB.toNat rc pe)
  | .callTable _ _ _ retB _ retCount =>
    let rc := retCount.toNat
    (clearOptRange retB.toNat rc pc, peKillRange retB.toNat rc pe)
  | _ =>
    match instrDef1? ins', instrDef0? ins' with
    | some d1, some d0 =>
      ((pc.setIfInBounds d0.toNat none).setIfInBounds d1.toNat none, peKill d1 (peKill d0 pe))
    | none, some d0 =>
      (pc.setIfInBounds d0.toNat none, peKill d0 pe)
    | _, _ => (pc, pe)

/-- Empty-row-aware `nextOutPhys` fast path preserving `padOpt ns'`. -/
def nextOutPhysFast (fns : Array FnInfo) (ns' : Nat) (pc : Array (Option UInt64))
    (pe : Array (Option Slot)) (ins' : Instr) : Array (Option UInt64) × Array (Option Slot) :=
  match ins' with
  | .movI d0 imm =>
    let pe' := if pc.getD d0.toNat none == some imm then pe else peKill d0 pe
    ((ensureOpt ns' pc).setIfInBounds d0.toNat (some imm), pe')
  | .mov d0 a' | .zext d0 a' =>
    let root := (pe.getD a'.toNat none).getD a'
    let c? := match pc.getD a'.toNat none with
      | some c => some c
      | none => match pc.getD root.toNat none with
        | some c => some c
        | none => if d0 == root then pc.getD d0.toNat none else none
    let pc' := match c? with
      | some c => (ensureOpt ns' pc).setIfInBounds d0.toNat (some c)
      | none => if pc.isEmpty then pc else pc.setIfInBounds d0.toNat none
    let pe' :=
      if d0 == root then pe
      else (ensureOpt ns' (peKill d0 pe)).setIfInBounds d0.toNat (some root)
    (pc', pe')
  | .call fnIdx _ retB =>
    if pc.isEmpty && pe.isEmpty then (pc, pe)
    else match fns[fnIdx.toNat]? with
      | none => (pc, pe)
      | some callee =>
        let rc := callee.retCount.toNat
        (clearOptRange retB.toNat rc pc, peKillRange retB.toNat rc pe)
  | .callTable _ _ _ retB _ retCount =>
    if pc.isEmpty && pe.isEmpty then (pc, pe)
    else
      let rc := retCount.toNat
      (clearOptRange retB.toNat rc pc, peKillRange retB.toNat rc pe)
  | _ =>
    match instrDef1? ins', instrDef0? ins' with
    | some d1, some d0 =>
      let pc' :=
        if pc.isEmpty then pc else (pc.setIfInBounds d0.toNat none).setIfInBounds d1.toNat none
      let pe' := if pe.isEmpty then pe else peKill d1 (peKill d0 pe)
      (pc', pe')
    | none, some d0 =>
      (if pc.isEmpty then pc else pc.setIfInBounds d0.toNat none, peKill d0 pe)
    | _, _ => (pc, pe)

/-- Shared edge live-variable check body elaborated into `checkCertSuccEdge` and
`checkEdgeLiveVar`. -/
local macro "edgeLiveVarBody(" fns:term "," ins:term "," row:term "," dfPre:term ","
    outVC:term "," outPC:term "," outPE:term "," skipped:term "," isFoldBr:term ","
    d0:term "," d1:term "," retB:term "," nextRow:term "," v:term ")" : term => `(
    let cv' := ($nextRow).getD $v 0
    if $skipped then
      match isCopyInstr $ins with
      | some (d, a) =>
        if $v == d.toNat then
          (!($dfPre).getD a.toNat false &&
            let ca := ($row).getD a.toNat 0
            (cv' == ca ||
             ($outPE).getD cv'.toNat none == some ca ||
             ($outPE).getD ca.toNat none == some cv')) ||
          match ($outVC).getD d.toNat none, ($outPC).getD cv'.toNat none with
          | some c1, some c2 => c1 == c2
          | _, _ => false
        else
          !($dfPre).getD $v false && cv' == ($row).getD $v 0
      | none =>
        match instrDef0? $ins with
        | some sd0 =>
          if $v == sd0.toNat then
            match ($outVC).getD sd0.toNat none, ($outPC).getD cv'.toNat none with
            | some c1, some c2 => c1 == c2
            | _, _ => false
          else !($dfPre).getD $v false && cv' == ($row).getD $v 0
        | none => !($dfPre).getD $v false && cv' == ($row).getD $v 0
    else if $isFoldBr then
      !($dfPre).getD $v false && cv' == ($row).getD $v 0
    else
      match instrDef1? $ins, instrDef0? $ins with
      | some sd1, some sd0 =>
        if $v == sd1.toNat then cv' == $d1
        else if $v == sd0.toNat then cv' == $d0
        else
          let cv := ($row).getD $v 0
          !($dfPre).getD $v false && cv' == cv && cv != $d0 && cv != $d1
      | none, some sd0 =>
        if $v == sd0.toNat then cv' == $d0
        else
          let cv := ($row).getD $v 0
          (!($dfPre).getD $v false && cv' == cv &&
            (cv != $d0 ||
              match ($outVC).getD $v none, ($outPC).getD ($d0).toNat none with
              | some c1, some c2 => c1 == c2
              | _, _ => false)) ||
          match ($outVC).getD $v none, ($outPC).getD cv'.toNat none with
          | some c1, some c2 => c1 == c2
          | _, _ => false
      | _, _ =>
        match ($ins) with
        | .call fnIdx _ retBase =>
          match ($fns)[fnIdx.toNat]? with
          | none => false
          | some callee =>
            if inRange retBase.toNat callee.retCount.toNat $v then
              cv'.toNat == ($retB).toNat + ($v - retBase.toNat)
            else
              let cv := ($row).getD $v 0
              !($dfPre).getD $v false && cv' == cv &&
                !(inRange ($retB).toNat callee.retCount.toNat cv.toNat)
        | .callTable _ _ _ retBase _ retCount =>
          if inRange retBase.toNat retCount.toNat $v then
            cv'.toNat == ($retB).toNat + ($v - retBase.toNat)
          else
            let cv := ($row).getD $v 0
            !($dfPre).getD $v false && cv' == cv &&
              !(inRange ($retB).toNat retCount.toNat cv.toNat)
        | _ => !($dfPre).getD $v false && cv' == ($row).getD $v 0)

/-- Single live-variable frame preservation / copy-coalescing check across edge `k -> s`. -/
def checkEdgeLiveVar (fns : Array FnInfo) (ins : Instr) (row : Array Slot)
    (dfPre : Array Bool) (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (skipped isFoldBr : Bool) (d0 d1 retB : Slot) (nextDF : Array Bool)
    (nextRow : Array Slot) (v : Nat) : Bool :=
  if nextDF.getD v false then true
  else edgeLiveVarBody(fns, ins, row, dfPre, outVC, outPC, outPE, skipped, isFoldBr,
    d0, d1, retB, nextRow, v)

/-- Check forward edge consistency `(outVC, outPC, outPE)` and live non-deferred frame map
at successor `s`. -/
def checkCertSuccEdge (fns : Array FnInfo) (ns ns' : Nat) (liveIn : Array (Array Bool))
    (cmap : Array (Array Slot)) (cert : CopyPropCert)
    (ins : Instr) (row : Array Slot) (dfPre : Array Bool)
    (outVC : Array (Option UInt64)) (outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (skipped isFoldBr : Bool) (d0 d1 retB : Slot) (s : Nat) : Bool :=
  cert.reach.getD s false &&
  let nextLive := liveIn.getD s #[]
  let nextRow := cmap.getD s #[]
  let nextVC := cert.vConst.getD s #[]
  let nextDF := cert.defd.getD s #[]
  let nextPC := cert.pConst.getD s #[]
  let nextPE := cert.pEq.getD s #[]
  allBelow ns (fun v =>
    match nextVC.getD v none with
    | none => true
    | some c => outVC.getD v none == some c) &&
  allBelow ns' (fun p =>
    match nextPC.getD p none with
    | none => true
    | some c => outPC.getD p none == some c) &&
  allBelow ns' (fun p =>
    match nextPE.getD p none with
    | none => true
    | some q => outPE.getD p none == some q) &&
  allBelow ns fun v =>
    if !(nextLive.getD v false) || nextDF.getD v false then true
    else edgeLiveVarBody(fns, ins, row, dfPre, outVC, outPC, outPE, skipped, isFoldBr,
      d0, d1, retB, nextRow, v)

/-- Return `true` iff `o` holds a `.movI` instruction (`checkCertStep` prefix helper). -/
def isMovIOpt : Option Instr → Bool
  | some (.movI _ _) => true
  | _ => false

/-- Check one instruction `k` against `cert`, `pre`, `cmap`, and `pcMap`. -/
def checkCertStep (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat)
    (cert : CopyPropCert) (k : Nat) : Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let ns' := fn'.numSlots.toNat
  let entry := fn.entry.toNat
  let ins := slice.getD k .trap
  let j0 := pcMap.getD k 0
  let row := cmap.getD k #[]
  let vc := cert.vConst.getD k #[]
  let df := cert.defd.getD k #[]
  let pc := cert.pConst.getD k #[]
  let pe := cert.pEq.getD k #[]
  let vcf (s : Slot) := vc.getD s.toNat none
  if k + 1 < n && pcMap.getD (k + 1) 0 == j0 then
    let cDir := constBranchDir vcf ins
    let canSkip :=
      cDir == some false ||
      (isCopyInstr ins).isSome ||
      (evalConstInstr vcf ins).isSome
    let outVC := if cDir == some false then vc else nextOutVC fns vc ins
    canSkip &&
    checkCertSuccEdge fns ns ns' liveIn cmap cert ins row df outVC pc pe true false 0 0 0 (k + 1)
  else
    let hasMovIPfx := !(evalConstInstr vcf ins).isSome && constBranchDir vcf ins != some true &&
      isMovIOpt pre[j0]?
    let hasDf := df.any id
    let (j, pcA, peA, touched, hasTouched) :=
      if hasMovIPfx then
        let r := stepMovIPrefix pre j0 (pre.size - j0) pc pe (Array.replicate ns' false)
        (r.1, r.2.1, r.2.2.1, r.2.2.2, true)
      else (j0, pc, pe, #[], false)
    match pre[j]? with
    | none => false
    | some ins' =>
      let nonClobber :=
        if !hasTouched then true
        else allBelow ns fun v =>
          if (liveIn.getD k #[]).getD v false && !(df.getD v false) then
            !(touched.getD (row.getD v 0).toNat false)
          else true
      let dfPre :=
        if !hasDf then df
        else (Array.range ns).map fun v =>
          df.getD v false &&
            match vc.getD v none, pcA.getD (row.getD v 0).toNat none with
            | some c1, some c2 => c1 != c2
            | _, _ => true
      let matOk (s : Slot) : Bool := !(dfPre.getD s.toNat false)
      let d0 := (instrDef0? ins').getD 0
      let d1 := (instrDef1? ins').getD 0
      let (argB, retB) := instrCallBases ins'
      let resB := instrRetBase ins'
      let isFoldBr := constBranchDir vcf ins == some true && ins' == .jmp ((instrTgt? ins).getD 0)
      let succs :=
        if isFoldBr then
          match instrTgt? ins with | some tgt => [tgt.toNat - entry] | none => []
        else instrSuccs entry n k ins
      let outVC := nextOutVC fns vc ins
      let (outPC, outPE) := nextOutPhys fns pcA peA ins'
      nonClobber &&
      ins'.wf fns fn' &&
      checkSpecWithUses fns fn vcf matOk row d0 d1 argB retB resB ins ins' &&
      (match instrTgt? ins' with
        | none => true
        | some tgt => entry ≤ tgt.toNat && tgt.toNat - entry < n) &&
      (if k + 1 < n then (isTerm ins' || pcMap.getD (k + 1) 0 == j + 1) else isTerm ins') &&
      succs.all fun s =>
        s < n &&
        checkCertSuccEdge fns ns ns' liveIn cmap cert ins row dfPre outVC outPC outPE
          false isFoldBr d0 d1 retB s

/-- Validate a complete `CopyPropCert` over all local instructions `0 .. slice.size - 1`. -/
def checkCopyPropCert (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat)
    (cert : CopyPropCert) : Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let ns' := fn'.numSlots.toNat
  cert.reach.size == n &&
  cert.vConst.size == n &&
  cert.defd.size == n &&
  cert.pConst.size == n &&
  cert.pEq.size == n &&
  cert.reach.getD 0 false &&
  allBelow ns (fun v =>
    (cert.vConst.getD 0 #[]).getD v none == none && !((cert.defd.getD 0 #[]).getD v false)) &&
  allBelow ns' (fun p =>
    (cert.pConst.getD 0 #[]).getD p none == none && (cert.pEq.getD 0 #[]).getD p none == none) &&
  allBelow n fun k =>
    if !(cert.reach.getD k false) then true
    else
      let lrow := liveIn.getD k #[]
      let vc := cert.vConst.getD k #[]
      let df := cert.defd.getD k #[]
      let pc := cert.pConst.getD k #[]
      let pe := cert.pEq.getD k #[]
      vc.size == ns && df.size == ns && pc.size == ns' && pe.size == ns' &&
      allBelow ns (fun v =>
        if df.getD v false then lrow.getD v false && (vc.getD v none).isSome else true) &&
      allBelow ns' (fun p =>
        match pe.getD p none with | none => true | some q => q.toNat < ns') &&
      checkCertStep fns fn fn' slice pre liveIn cmap pcMap cert k

/-- Tail-recursive `sub[i] = some c → sup[i] = some c` check for `i < n`. -/
def optSubAux {α : Type} [BEq α] (sub sup : Array (Option α)) (i n : Nat) : Bool :=
  if _h : i < n then
    match sub.getD i none with
    | none => optSubAux sub sup (i + 1) n
    | some c => if sup.getD i none == some c then optSubAux sub sup (i + 1) n else false
  else true
termination_by n - i

/-- Check `sub` is pointwise `⊆ sup` over `0 .. n - 1` (`#[]` empty `sub` succeeds in `O(1)`). -/
@[inline] def optSub {α : Type} [BEq α] (sub sup : Array (Option α)) (n : Nat) : Bool :=
  sub.isEmpty || optSubAux sub sup 0 n

/-- Tail-recursive `df[i] → live[i] ∧ vc[i].isSome` check over `0 .. n - 1`. -/
def checkDefdAux (lrow : Array Bool) (vc : Array (Option UInt64)) (df : Array Bool)
    (i n : Nat) : Bool :=
  if _h : i < n then
    if df.getD i false && (!(lrow.getD i false) || (vc.getD i none).isNone) then false
    else checkDefdAux lrow vc df (i + 1) n
  else true
termination_by n - i

/-- Tail-recursive `pe[p] = some q → q.toNat < ns'` check over `0 .. ns' - 1`. -/
def checkPeBoundsAux (pe : Array (Option Slot)) (i ns' : Nat) : Bool :=
  if _h : i < ns' then
    match pe.getD i none with
    | none => checkPeBoundsAux pe (i + 1) ns'
    | some q => if q.toNat < ns' then checkPeBoundsAux pe (i + 1) ns' else false
  else true
termination_by ns' - i

/-- Collect all indices `i < n` with `lrow[i] = true` (trusted linear scan once per row). -/
def buildLiveListAux (lrow : Array Bool) (i n : Nat) (acc : Array Nat) : Array Nat :=
  if _h : i < n then
    buildLiveListAux lrow (i + 1) n (if lrow.getD i false then acc.push i else acc)
  else acc
termination_by n - i

/-- Verify no non-deferred live slot at `k` had its physical register clobbered by `.movI` pfx. -/
def checkTouchedAux (liveList : Array Nat) (df touched : Array Bool) (row : Array Slot)
    (idx : Nat) : Bool :=
  if _h : idx < liveList.size then
    let v := liveList[idx]
    if !(df.getD v false) && touched.getD (row.getD v 0).toNat false then false
    else checkTouchedAux liveList df touched row (idx + 1)
  else true
termination_by liveList.size - idx

/-- Clear `dfPre[v]` whenever `vc[v]` already matches `pcA[row[v]]`. -/
def dfPreClearAux (ns : Nat) (vc pcA : Array (Option UInt64)) (row : Array Slot)
    (i : Nat) (df : Array Bool) : Array Bool :=
  if _h : i < ns then
    let df' :=
      if df.getD i false then
        match vc.getD i none, pcA.getD (row.getD i 0).toNat none with
        | some c1, some c2 => if c1 == c2 then df.setIfInBounds i false else df
        | _, _ => df
      else df
    dfPreClearAux ns vc pcA row (i + 1) df'
  else df
termination_by ns - i

/-- Check live-slot frame invariance across `liveList` at successor `s`. -/
def checkFrameAux (fns : Array FnInfo) (liveList : Array Nat) (nextDF : Array Bool)
    (nextRow : Array Slot) (ins : Instr) (row : Array Slot) (dfPre : Array Bool)
    (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (skipped isFoldBr : Bool) (d0 d1 retB : Slot) (idx : Nat) : Bool :=
  if _h : idx < liveList.size then
    let v := liveList[idx]
    if checkEdgeLiveVar fns ins row dfPre outVC outPC outPE skipped isFoldBr
        d0 d1 retB nextDF nextRow v then
      checkFrameAux fns liveList nextDF nextRow ins row dfPre outVC outPC outPE
        skipped isFoldBr d0 d1 retB (idx + 1)
    else false
  else true
termination_by liveList.size - idx

/-- Fast successor-edge check using `#[]` row short-circuiting and `liveIdx[s]`. -/
def checkSuccEdgeFast (fns : Array FnInfo) (ns ns' : Nat) (liveList : Array Nat)
    (cmap : Array (Array Slot)) (cert : CopyPropCert)
    (ins : Instr) (row : Array Slot) (dfPre : Array Bool)
    (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (skipped isFoldBr : Bool) (d0 d1 retB : Slot) (s : Nat) : Bool :=
  cert.reach.getD s false &&
  optSub (cert.vConst.getD s #[]) outVC ns &&
  optSub (cert.pConst.getD s #[]) outPC ns' &&
  optSub (cert.pEq.getD s #[]) outPE ns' &&
  checkFrameAux fns liveList (cert.defd.getD s #[]) (cmap.getD s #[]) ins row dfPre
    outVC outPC outPE skipped isFoldBr d0 d1 retB 0

/-- Check `checkSuccEdgeFast` on every target `s ∈ succs` with `s < n`. -/
def checkSuccsFast (fns : Array FnInfo) (n ns ns' : Nat) (liveIdx : Array (Array Nat))
    (cmap : Array (Array Slot)) (cert : CopyPropCert) (ins : Instr) (row : Array Slot)
    (dfPre : Array Bool) (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (isFoldBr : Bool) (d0 d1 retB : Slot) : List Nat → Bool
  | [] => true
  | s :: rest =>
    s < n &&
    checkSuccEdgeFast fns ns ns' (liveIdx.getD s #[]) cmap cert ins row dfPre
      outVC outPC outPE false isFoldBr d0 d1 retB s &&
    checkSuccsFast fns n ns ns' liveIdx cmap cert ins row dfPre
      outVC outPC outPE isFoldBr d0 d1 retB rest

/-- Fast per-step validation for `checkCopyPropCertFast` (`#[]` empty-row aware). -/
def checkCertStepFast (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (liveIdx : Array (Array Nat))
    (cmap : Array (Array Slot)) (pcMap : Array Nat) (cert : CopyPropCert) (k : Nat) : Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let ns' := fn'.numSlots.toNat
  let entry := fn.entry.toNat
  let lrow := liveIn.getD k #[]
  let vc := cert.vConst.getD k #[]
  let df := cert.defd.getD k #[]
  let pc := cert.pConst.getD k #[]
  let pe := cert.pEq.getD k #[]
  (vc.isEmpty || vc.size == ns) && (df.isEmpty || df.size == ns) &&
  (pc.isEmpty || pc.size == ns') && (pe.isEmpty || pe.size == ns') &&
  (df.isEmpty || checkDefdAux lrow vc df 0 ns) &&
  (pe.isEmpty || checkPeBoundsAux pe 0 ns') &&
  let ins := slice.getD k .trap
  let j0 := pcMap.getD k 0
  let row := cmap.getD k #[]
  let vcf (s : Slot) := vc.getD s.toNat none
  if k + 1 < n && pcMap.getD (k + 1) 0 == j0 then
    let cDir := constBranchDir vcf ins
    let canSkip := cDir == some false || (isCopyInstr ins).isSome || (evalConstInstr vcf ins).isSome
    let outVC := if cDir == some false then vc else nextOutVCFast fns ns vc ins
    canSkip &&
    checkSuccEdgeFast fns ns ns' (liveIdx.getD (k + 1) #[]) cmap cert ins row df
      outVC pc pe true false 0 0 0 (k + 1)
  else
    let hasMovIPfx := !(evalConstInstr vcf ins).isSome && constBranchDir vcf ins != some true &&
      isMovIOpt pre[j0]?
    let (j, pcA, peA, touched, hasTouched) :=
      if hasMovIPfx then
        let r := stepMovIPrefixFast pre ns' j0 (pre.size - j0) pc pe (Array.replicate ns' false)
        (r.1, r.2.1, r.2.2.1, r.2.2.2, true)
      else (j0, pc, pe, #[], false)
    match pre[j]? with
    | none => false
    | some ins' =>
      (!hasTouched || checkTouchedAux (liveIdx.getD k #[]) df touched row 0) &&
      let dfPre := if df.isEmpty then df else dfPreClearAux ns vc pcA row 0 df
      let matOk (s : Slot) : Bool := !(dfPre.getD s.toNat false)
      let d0 := (instrDef0? ins').getD 0
      let d1 := (instrDef1? ins').getD 0
      let (argB, retB) := instrCallBases ins'
      let resB := instrRetBase ins'
      let isFoldBr := constBranchDir vcf ins == some true && ins' == .jmp ((instrTgt? ins).getD 0)
      let succs :=
        if isFoldBr then
          match instrTgt? ins with | some tgt => [tgt.toNat - entry] | none => []
        else instrSuccs entry n k ins
      let outVC := nextOutVCFast fns ns vc ins
      let (outPC, outPE) := nextOutPhysFast fns ns' pcA peA ins'
      ins'.wf fns fn' &&
      checkSpecWithUses fns fn vcf matOk row d0 d1 argB retB resB ins ins' &&
      (match instrTgt? ins' with
        | none => true
        | some tgt => entry ≤ tgt.toNat && tgt.toNat - entry < n) &&
      (if k + 1 < n then (isTerm ins' || pcMap.getD (k + 1) 0 == j + 1) else isTerm ins') &&
      checkSuccsFast fns n ns ns' liveIdx cmap cert ins row dfPre outVC outPC outPE
        isFoldBr d0 d1 retB succs

/-- Tail-recursive validation of all reachable PCs `k .. n - 1` in `checkCopyPropCertFast`. -/
def checkAllStepsFast (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (liveIdx : Array (Array Nat))
    (cmap : Array (Array Slot)) (pcMap : Array Nat) (cert : CopyPropCert)
    (k n : Nat) : Bool :=
  if _h : k < n then
    let okK :=
      if !(cert.reach.getD k false) then true
      else checkCertStepFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert k
    if okK then checkAllStepsFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert (k + 1) n
    else false
  else true
termination_by n - k

/-- Fast certificate validator equivalent to `checkCopyPropCert ... (padCert ns ns' cert)`. -/
def checkCopyPropCertFast (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat)
    (cert : CopyPropCert) : Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let ns' := fn'.numSlots.toNat
  let vc0 := cert.vConst.getD 0 #[]
  let df0 := cert.defd.getD 0 #[]
  let pc0 := cert.pConst.getD 0 #[]
  let pe0 := cert.pEq.getD 0 #[]
  cert.reach.size == n &&
  cert.vConst.size == n &&
  cert.defd.size == n &&
  cert.pConst.size == n &&
  cert.pEq.size == n &&
  cert.reach.getD 0 false &&
  (vc0.isEmpty || (vc0.size == ns && allBelow ns fun v => vc0.getD v none == none)) &&
  (df0.isEmpty || (df0.size == ns && allBelow ns fun v => !(df0.getD v false))) &&
  (pc0.isEmpty || (pc0.size == ns' && allBelow ns' fun p => pc0.getD p none == none)) &&
  (pe0.isEmpty || (pe0.size == ns' && allBelow ns' fun p => pe0.getD p none == none)) &&
  let liveIdx := liveIn.map fun lrow => buildLiveListAux lrow 0 ns #[]
  checkAllStepsFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert 0 n

/-- Lookup slot `k` in a sparse association array. -/
@[inline] def spGet {α : Type} (xs : Array (Nat × α)) (k : Nat) : Option α := Id.run do
  for (x, v) in xs do
    if x == k then return some v
  return none

/-- Insert or overwrite `(k, v)` in a sparse association array. -/
def spSet {α : Type} (xs : Array (Nat × α)) (k : Nat) (v : α) : Array (Nat × α) := Id.run do
  let mut out : Array (Nat × α) := Array.mkEmpty (xs.size + 1)
  let mut found := false
  for (x, old) in xs do
    if x == k then
      out := out.push (k, v)
      found := true
    else out := out.push (x, old)
  if !found then out := out.push (k, v)
  return out

/-- Remove entry `k` from a sparse association array. -/
@[inline] def spErase {α : Type} (xs : Array (Nat × α)) (k : Nat) : Array (Nat × α) :=
  if xs.isEmpty then xs else xs.filter fun (x, _) => x != k

/-- Remove entries in `[b, b + cnt)` from a sparse association array. -/
@[inline] def spEraseRange {α : Type} (xs : Array (Nat × α)) (b cnt : Nat) :
    Array (Nat × α) :=
  if xs.isEmpty || cnt == 0 then xs
  else xs.filter fun (x, _) => !(inRange b cnt x)

/-- Kill physical register `dst` as key or target in a sparse `pEq` map. -/
@[inline] def peKillSp (dst : Slot) (pe : Array (Nat × Slot)) : Array (Nat × Slot) :=
  if pe.isEmpty then pe else pe.filter fun (x, q) => x != dst.toNat && q != dst

/-- Kill physical register range `[b, b + cnt)` as keys or targets in sparse `pEq`. -/
@[inline] def peKillRangeSp (b cnt : Nat) (pe : Array (Nat × Slot)) : Array (Nat × Slot) :=
  if pe.isEmpty || cnt == 0 then pe
  else pe.filter fun (x, q) => !(inRange b cnt x) && !(inRange b cnt q.toNat)

/-- Intersect two sparse association maps elementwise, returning `(merged, changed)`. -/
def meetSp {α : Type} [BEq α] (cur out : Array (Nat × α)) : Array (Nat × α) × Bool :=
  if cur.isEmpty then (cur, false)
  else Id.run do
    let mut r : Array (Nat × α) := Array.mkEmpty cur.size
    let mut chg := false
    for (x, v) in cur do
      if spGet out x == some v then r := r.push (x, v) else chg := true
    return (r, chg)

/-- Intersect two sparse virtual constant maps masked by `sLive`. -/
def meetVCSp (cur out : Array (Nat × UInt64)) (sLive : Array Bool) :
    Array (Nat × UInt64) × Bool :=
  if cur.isEmpty then (cur, false)
  else Id.run do
    let mut r : Array (Nat × UInt64) := Array.mkEmpty cur.size
    let mut chg := false
    for (x, v) in cur do
      if sLive.getD x false && spGet out x == some v then r := r.push (x, v) else chg := true
    return (r, chg)

/-- Join two sparse `defd` slot lists masked by `sLive` and `sVC`. -/
def spJoinNat (cur out : Array Nat) (sLive : Array Bool) (sVC : Array (Nat × UInt64)) :
    Array Nat × Bool :=
  if cur.isEmpty && out.isEmpty then (cur, false)
  else Id.run do
    let mut r := cur.filter fun v => sLive.getD v false && (spGet sVC v).isSome
    let mut chg := r.size != cur.size
    for v in out do
      if sLive.getD v false && (spGet sVC v).isSome && !r.contains v then
        r := r.push v; chg := true
    return (r, chg)

/-- Sparse `nextOutVC` transition shared by `computeCopyPropCert` and `analyzeVirtCopyProp`. -/
def nextOutVCSp (fns : Array FnInfo) (vc : Array (Nat × UInt64)) (ins : Instr) :
    Array (Nat × UInt64) :=
  let vcf (s : Slot) := spGet vc s.toNat
  match ins with
  | .incjlt i _ _ => spErase vc i.toNat
  | .call fnIdx _ retBase =>
    match fns[fnIdx.toNat]? with
    | none => vc
    | some callee => spEraseRange vc retBase.toNat callee.retCount.toNat
  | .callTable _ _ _ retBase _ retCount => spEraseRange vc retBase.toNat retCount.toNat
  | _ =>
    match instrDef1? ins, instrDef0? ins with
    | some sd1, some sd0 => spErase (spErase vc sd0.toNat) sd1.toNat
    | none, some sd0 =>
      match evalConstInstr vcf ins with
      | some c => spSet vc sd0.toNat c
      | none => spErase vc sd0.toNat
    | _, _ => vc

/-- Untrusted sparse forward-dataflow solver reconstructing `CopyPropCert` (`#[]` for empty
rows). -/
def computeCopyPropCert (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat) :
    CopyPropCert :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let ns' := fn'.numSlots.toNat
  let entry := fn.entry.toNat
  if n == 0 then ⟨#[], #[], #[], #[], #[]⟩
  else Id.run do
    let mut reach := (Array.replicate n false).setIfInBounds 0 true
    let mut dirty := (Array.replicate n false).setIfInBounds 0 true
    let mut vConst : Array (Array (Nat × UInt64)) := Array.replicate n #[]
    let mut defd : Array (Array Nat) := Array.replicate n #[]
    let mut pConst : Array (Array (Nat × UInt64)) := Array.replicate n #[]
    let mut pEq : Array (Array (Nat × Slot)) := Array.replicate n #[]
    let nextOPhys (pc0 : Array (Nat × UInt64)) (pe0 : Array (Nat × Slot)) (ins' : Instr) :
        Array (Nat × UInt64) × Array (Nat × Slot) :=
      match ins' with
      | .movI d0 imm =>
        let pe1 := if spGet pc0 d0.toNat == some imm then pe0 else peKillSp d0 pe0
        (spSet pc0 d0.toNat imm, pe1)
      | .mov d0 a' | .zext d0 a' =>
        let root := (spGet pe0 a'.toNat).getD a'
        let c? := match spGet pc0 a'.toNat with
          | some c => some c
          | none => match spGet pc0 root.toNat with
            | some c => some c
            | none => if d0 == root then spGet pc0 d0.toNat else none
        let pc1 := match c? with
          | some c => spSet pc0 d0.toNat c
          | none => spErase pc0 d0.toNat
        let pe1 := if d0 == root then pe0 else spSet (peKillSp d0 pe0) d0.toNat root
        (pc1, pe1)
      | .call fnIdx _ retB =>
        match fns[fnIdx.toNat]? with
        | none => (pc0, pe0)
        | some callee =>
          let rc := callee.retCount.toNat
          (spEraseRange pc0 retB.toNat rc, peKillRangeSp retB.toNat rc pe0)
      | .callTable _ _ _ retB _ retCount =>
        let rc := retCount.toNat
        (spEraseRange pc0 retB.toNat rc, peKillRangeSp retB.toNat rc pe0)
      | _ =>
        match instrDef1? ins', instrDef0? ins' with
        | some d1, some d0 =>
          (spErase (spErase pc0 d0.toNat) d1.toNat, peKillSp d1 (peKillSp d0 pe0))
        | none, some d0 =>
          (spErase pc0 d0.toNat, peKillSp d0 pe0)
        | _, _ => (pc0, pe0)
    for _pass in [:64] do
      let mut anyDirty := false
      for k in [:n] do
        if reach.getD k false && dirty.getD k false then
          dirty := dirty.setIfInBounds k false
          let ins := slice.getD k .trap
          let j0 := pcMap.getD k 0
          let row := cmap.getD k #[]
          let vc := vConst.getD k #[]
          let df := defd.getD k #[]
          let pc := pConst.getD k #[]
          let pe := pEq.getD k #[]
          let vcf (s : Slot) := spGet vc s.toNat
          let isSkip := k + 1 < n && pcMap.getD (k + 1) 0 == j0
          let cDir := constBranchDir vcf ins
          let (outVC, outDF, outPC, outPE, succs) := Id.run do
            if isSkip then
              let ovc := if cDir == some false then vc else nextOutVCSp fns vc ins
              let mut odf := df
              if cDir != some false then
                match isCopyInstr ins with
                | some (d, a) =>
                  let nl := liveIn.getD (k + 1) #[]
                  let nr := cmap.getD (k + 1) #[]
                  if nl.getD d.toNat false then
                    let ca := row.getD a.toNat 0
                    let cv' := nr.getD d.toNat 0
                    let matCoal := !(df.contains a.toNat) &&
                      (cv' == ca || spGet pe cv'.toNat == some ca ||
                        spGet pe ca.toNat == some cv')
                    let matConst := match spGet ovc d.toNat, spGet pc cv'.toNat with
                      | some c1, some c2 => c1 == c2
                      | _, _ => false
                    if !(matCoal || matConst) then
                      if !odf.contains d.toNat then odf := odf.push d.toNat
                    else odf := odf.filter (· != d.toNat)
                  else odf := odf.filter (· != d.toNat)
                | none =>
                  if let some sd0 := instrDef0? ins then
                    let nl := liveIn.getD (k + 1) #[]
                    let nr := cmap.getD (k + 1) #[]
                    let cv' := nr.getD sd0.toNat 0
                    let matConst := nl.getD sd0.toNat false &&
                      match spGet ovc sd0.toNat, spGet pc cv'.toNat with
                      | some c1, some c2 => c1 == c2
                      | _, _ => false
                    if nl.getD sd0.toNat false && !matConst then
                      if !odf.contains sd0.toNat then odf := odf.push sd0.toNat
                    else odf := odf.filter (· != sd0.toNat)
              return (ovc, odf, pc, pe, [k + 1])
            else
              let hasMovIPfx := !(evalConstInstr vcf ins).isSome && cDir != some true &&
                isMovIOpt pre[j0]?
              let (j, pcA, peA) :=
                if hasMovIPfx then Id.run do
                  let mut jc := j0
                  let mut pcc := pc
                  let mut pec := pe
                  while jc < pre.size do
                    match pre[jc]? with
                    | some (.movI dst imm) =>
                      pec := if spGet pcc dst.toNat == some imm then pec else peKillSp dst pec
                      pcc := spSet pcc dst.toNat imm
                      jc := jc + 1
                    | _ => break
                  return (jc, pcc, pec)
                else (j0, pc, pe)
              let dfPre :=
                if df.isEmpty then df
                else df.filter fun v =>
                  match spGet vc v, spGet pcA (row.getD v 0).toNat with
                  | some c1, some c2 => c1 != c2
                  | _, _ => true
              let ins' := pre.getD j .trap
              let isFoldBr := cDir == some true && ins' == .jmp ((instrTgt? ins).getD 0)
              let ss :=
                if isFoldBr then
                  match instrTgt? ins with | some tgt => [tgt.toNat - entry] | none => []
                else instrSuccs entry n k ins
              let ovc := nextOutVCSp fns vc ins
              let (opc, ope) := nextOPhys pcA peA ins'
              let odf :=
                if dfPre.isEmpty then dfPre
                else match ins with
                | .incjlt i _ _ => dfPre.filter (· != i.toNat)
                | .call fnIdx _ retBase =>
                  match fns[fnIdx.toNat]? with
                  | none => dfPre
                  | some callee =>
                    let rc := callee.retCount.toNat
                    dfPre.filter fun v => !(inRange retBase.toNat rc v)
                | .callTable _ _ _ retBase _ retCount =>
                  dfPre.filter fun v => !(inRange retBase.toNat retCount.toNat v)
                | _ =>
                  match instrDef1? ins, instrDef0? ins with
                  | some sd1, some sd0 => dfPre.filter fun v => v != sd0.toNat && v != sd1.toNat
                  | none, some sd0 => dfPre.filter (· != sd0.toNat)
                  | _, _ => dfPre
              return (ovc, odf, opc, ope, ss)
          for s in succs do
            if s < n && s != 0 then
              let sLive := liveIn.getD s #[]
              if !(reach.getD s false) then
                reach := reach.setIfInBounds s true
                dirty := dirty.setIfInBounds s true
                anyDirty := true
                let sVC := outVC.filter fun (v, _) => sLive.getD v false
                let sDF := outDF.filter fun v => sLive.getD v false && (spGet sVC v).isSome
                vConst := vConst.setIfInBounds s sVC
                defd := defd.setIfInBounds s sDF
                pConst := pConst.setIfInBounds s outPC
                pEq := pEq.setIfInBounds s outPE
              else
                let curVC := vConst.getD s #[]
                vConst := vConst.setIfInBounds s #[]
                let (mVC, c1) := meetVCSp curVC outVC sLive
                vConst := vConst.setIfInBounds s mVC
                let curDF := defd.getD s #[]
                defd := defd.setIfInBounds s #[]
                let (mDF, c2) := spJoinNat curDF outDF sLive mVC
                defd := defd.setIfInBounds s mDF
                let curPC := pConst.getD s #[]
                pConst := pConst.setIfInBounds s #[]
                let (mPC, c3) := meetSp curPC outPC
                pConst := pConst.setIfInBounds s mPC
                let curPE := pEq.getD s #[]
                pEq := pEq.setIfInBounds s #[]
                let (mPE, c4) := meetSp curPE outPE
                pEq := pEq.setIfInBounds s mPE
                if c1 || c2 || c3 || c4 then
                  dirty := dirty.setIfInBounds s true
                  anyDirty := true
      if !anyDirty then break
    let toOpt {α : Type} (sz : Nat) (xs : Array (Nat × α)) : Array (Option α) :=
      if xs.isEmpty then #[]
      else Id.run do
        let mut arr := Array.replicate sz none
        for (k, v) in xs do arr := arr.setIfInBounds k (some v)
        return arr
    let toBool (sz : Nat) (xs : Array Nat) : Array Bool :=
      if xs.isEmpty then #[]
      else Id.run do
        let mut arr := Array.replicate sz false
        for k in xs do arr := arr.setIfInBounds k true
        return arr
    return ⟨reach, vConst.map (toOpt ns), defd.map (toBool ns),
      pConst.map (toOpt ns'), pEq.map (toOpt ns')⟩

/-- Reconstruct and validate copy/constant propagation & `movI` sinking certificate once per
function via `checkCopyPropCertFast`. -/
def checkFnCopyProp (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat) : Bool :=
  let cert := computeCopyPropCert fns fn fn' slice pre liveIn cmap pcMap
  checkCopyPropCertFast fns fn fn' slice pre liveIn cmap pcMap cert

/-- Check one local offset `k` (delegating full certificate validation to `k == 0`). -/
def checkSlotInst (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat)
    (k : Nat) : Bool :=
  if k == 0 then
    checkFnCopyProp fns fn fn' slice pre liveIn cmap pcMap
  else true

end LeanQbe.T.FastInterp
