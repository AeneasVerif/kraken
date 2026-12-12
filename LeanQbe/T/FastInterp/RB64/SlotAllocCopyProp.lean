/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live

/-!
# Native RB64 Copy/Constant Propagation Certificate & Validator (`RB64.SlotAllocCopyProp`)

M1-clean (`0` proof imports, `0` `FastInterp.Instr`/`CallBank` imports) direct-fast forward
dataflow certificate checker and sparse solver natively over the unified 4-family `RB64.Instr`:
* Strict 2-level 4-family slot remapping (`remapSlots`) and slot demand (`slotReqOf`).
* Pure constant/comparison evaluators (`swapCmpCode`, `evalConstInstr`, `constBranchDir`),
  `.movi` prefix stepper (`stepMovIPrefixFast`), and specialization validator (`checkSpecWithUses`).
* Single direct-fast empty-row-aware `#[]` certificate validator (`CopyPropCert`,
  `nextOutVCFast`, `nextOutPhysFast`, `checkEdgeLiveVar`, `checkSuccEdgeFast`, `checkCertStepFast`,
  `checkCopyPropCertFast`, `checkFnCopyProp`, `checkSlotInst`) — eliminating the legacy dense
  `padCert` bridge entirely — plus sparse fixed-point solver (`computeCopyPropCert`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-! ## 1. Strict 2-Level Slot Remapping & Slot Demand (`remapSlots`, `slotReqOf`) -/

/-- Rewrite all slot operands of a `CoreOp`. -/
def CoreOp.remapSlots (src : Slot → Slot) (d0 d1 argB retB resB : Slot) : CoreOp → CoreOp
  | .add _ a b => .add d0 (src a) (src b)
  | .sub _ a b => .sub d0 (src a) (src b)
  | .and _ a b => .and d0 (src a) (src b)
  | .or _ a b => .or d0 (src a) (src b)
  | .xor _ a b => .xor d0 (src a) (src b)
  | .sll _ a b => .sll d0 (src a) (src b)
  | .srl _ a b => .srl d0 (src a) (src b)
  | .sra _ a b => .sra d0 (src a) (src b)
  | .mul _ a b => .mul d0 (src a) (src b)
  | .rol _ a b => .rol d0 (src a) (src b)
  | .ror _ a b => .ror d0 (src a) (src b)
  | .addzw _ a b => .addzw d0 (src a) (src b)
  | .subzw _ a b => .subzw d0 (src a) (src b)
  | .mulzw _ a b => .mulzw d0 (src a) (src b)
  | .sllzw _ a b => .sllzw d0 (src a) (src b)
  | .srazw _ a b => .srazw d0 (src a) (src b)
  | .srlzw _ a b => .srlzw d0 (src a) (src b)
  | .addi _ a imm => .addi d0 (src a) imm
  | .andi _ a imm => .andi d0 (src a) imm
  | .ori _ a imm => .ori d0 (src a) imm
  | .xori _ a imm => .xori d0 (src a) imm
  | .addizw _ a imm => .addizw d0 (src a) imm
  | .sllizw _ a amt => .sllizw d0 (src a) amt
  | .sraiw _ a amt => .sraiw d0 (src a) amt
  | .slli _ a amt => .slli d0 (src a) amt
  | .srli _ a amt => .srli d0 (src a) amt
  | .srai _ a amt => .srai d0 (src a) amt
  | .rori _ a amt => .rori d0 (src a) amt
  | .mov _ a => .mov d0 (src a)
  | .movi _ imm => .movi d0 imm
  | .neg _ a => .neg d0 (src a)
  | .not _ a => .not d0 (src a)
  | .sextb _ a => .sextb d0 (src a)
  | .sexth _ a => .sexth d0 (src a)
  | .sextw _ a => .sextw d0 (src a)
  | .zextw _ a => .zextw d0 (src a)
  | .clz _ a => .clz d0 (src a)
  | .ctz _ a => .ctz d0 (src a)
  | .cpop _ a => .cpop d0 (src a)
  | .rev8 _ a => .rev8 d0 (src a)
  | .udivt _ a b => .udivt d0 (src a) (src b)
  | .uremt _ a b => .uremt d0 (src a) (src b)
  | .sdivt _ a b w => .sdivt d0 (src a) (src b) w
  | .sremt _ a b w => .sremt d0 (src a) (src b) w
  | .udivz _ a b => .udivz d0 (src a) (src b)
  | .sdivz _ a b w => .sdivz d0 (src a) (src b) w
  | .lbu _ b disp => .lbu d0 (src b) disp
  | .lhu _ b disp => .lhu d0 (src b) disp
  | .lwu _ b disp => .lwu d0 (src b) disp
  | .ld _ b disp => .ld d0 (src b) disp
  | .sb v b disp => .sb (src v) (src b) disp
  | .sh v b disp => .sh (src v) (src b) disp
  | .sw v b disp => .sw (src v) (src b) disp
  | .sd v b disp => .sd (src v) (src b) disp
  | .jmp tgt => .jmp tgt
  | .beqz c tgt => .beqz (src c) tgt
  | .bnez c tgt => .bnez (src c) tgt
  | .beq a b tgt => .beq (src a) (src b) tgt
  | .bne a b tgt => .bne (src a) (src b) tgt
  | .bltu a b tgt => .bltu (src a) (src b) tgt
  | .bgeu a b tgt => .bgeu (src a) (src b) tgt
  | .select _ c a b => .select d0 (src c) (src a) (src b)
  | .addc _ _ a b c => .addc d0 d1 (src a) (src b) (src c)
  | .subb _ _ a b c => .subb d0 d1 (src a) (src b) (src c)
  | .umulw _ _ a b => .umulw d0 d1 (src a) (src b)
  | .bcall fnIdx _ _ => .bcall fnIdx argB retB
  | .bcallt tblIdx idxSlot _ _ arity retCount =>
    .bcallt tblIdx (src idxSlot) argB retB arity retCount
  | .bcalli ptrSlot _ _ arity retCount =>
    .bcalli (src ptrSlot) argB retB arity retCount
  | .stackAddr _ off => .stackAddr d0 off
  | .roAddr _ off => .roAddr d0 off
  | .bret _ => .bret resB
  | .trap => .trap

/-- Rewrite all slot operands of an `OptOp`. -/
def OptOp.remapSlots (src : Slot → Slot) (d0 : Slot) : OptOp → OptOp
  | .cmp o _ a b w => .cmp o d0 (src a) (src b) w
  | .cmpi o _ a imm w => .cmpi o d0 (src a) imm w
  | .muli _ a imm => .muli d0 (src a) imm
  | .mulizw _ a imm => .mulizw d0 (src a) imm
  | .subi _ a imm => .subi d0 (src a) imm
  | .subizw _ a imm => .subizw d0 (src a) imm
  | .negzw _ a => .negzw d0 (src a)
  | .clzw _ a sh => .clzw d0 (src a) sh
  | .ctzw _ a n => .ctzw d0 (src a) n
  | .bswapw _ a sh => .bswapw d0 (src a) sh

/-- Rewrite all slot operands of an `AmodeOp`. -/
def AmodeOp.remapSlots (src : Slot → Slot) (d0 : Slot) : AmodeOp → AmodeOp
  | .ld1x _ b i disp => .ld1x d0 (src b) (src i) disp
  | .st1x v b i disp => .st1x (src v) (src b) (src i) disp
  | .ld4x _ b i disp => .ld4x d0 (src b) (src i) disp
  | .st4x v b i disp => .st4x (src v) (src b) (src i) disp
  | .ld8x _ b i disp => .ld8x d0 (src b) (src i) disp
  | .st8x v b i disp => .st8x (src v) (src b) (src i) disp

/-- Rewrite all slot operands of a `FbrOp`. -/
def FbrOp.remapSlots (src : Slot → Slot) : FbrOp → FbrOp
  | .jeqi a imm tgt => .jeqi (src a) imm tgt
  | .jnei a imm tgt => .jnei (src a) imm tgt
  | .jtst a imm tgt => .jtst (src a) imm tgt
  | .jntst a imm tgt => .jntst (src a) imm tgt
  | .jvgt b i tgt => .jvgt (src b) (src i) tgt
  | .jvge b i tgt => .jvge (src b) (src i) tgt
  | .jsgt8 a tgt => .jsgt8 (src a) tgt
  | .jslt8 a tgt => .jslt8 (src a) tgt
  | .incjlt i lim tgt => .incjlt (src i) (src lim) tgt

/-- Rewrite all slot operands of `ins` (strict 4-arm outer dispatch). -/
def remapSlots (src : Slot → Slot) (d0 d1 argB retB resB : Slot) : Instr → Instr
  | .core i => .core (i.remapSlots src d0 d1 argB retB resB)
  | .opt i => .opt (i.remapSlots src d0)
  | .amode i => .amode (i.remapSlots src d0)
  | .fbr i => .fbr (i.remapSlots src)

/-- Minimum `numSlots` required by one `CoreOp`. -/
def CoreOp.slotReqOf (fns : Array FnInfo) (retCount : Nat) : CoreOp → Nat
  | .add d a b | .sub d a b | .and d a b | .or d a b | .xor d a b
  | .sll d a b | .srl d a b | .sra d a b | .mul d a b | .rol d a b | .ror d a b
  | .addzw d a b | .subzw d a b | .mulzw d a b | .sllzw d a b | .srazw d a b | .srlzw d a b
  | .udivt d a b | .uremt d a b | .sdivt d a b _ | .sremt d a b _
  | .udivz d a b | .sdivz d a b _ =>
    max (d.toNat + 1) (max (a.toNat + 1) (b.toNat + 1))
  | .addi d a _ | .andi d a _ | .ori d a _ | .xori d a _ | .addizw d a _
  | .sllizw d a _ | .sraiw d a _ | .slli d a _ | .srli d a _ | .srai d a _ | .rori d a _
  | .mov d a | .neg d a | .not d a
  | .sextb d a | .sexth d a | .sextw d a | .zextw d a
  | .clz d a | .ctz d a | .cpop d a | .rev8 d a
  | .lbu d a _ | .lhu d a _ | .lwu d a _ | .ld d a _
  | .sb d a _ | .sh d a _ | .sw d a _ | .sd d a _
  | .beq d a _ | .bne d a _ | .bltu d a _ | .bgeu d a _ =>
    max (d.toNat + 1) (a.toNat + 1)
  | .movi d _ | .stackAddr d _ | .roAddr d _ | .beqz d _ | .bnez d _ =>
    d.toNat + 1
  | .select d c a b | .umulw d c a b =>
    max (max (d.toNat + 1) (c.toNat + 1)) (max (a.toNat + 1) (b.toNat + 1))
  | .addc d0 d1 a b c | .subb d0 d1 a b c =>
    max (max (d0.toNat + 1) (d1.toNat + 1))
      (max (a.toNat + 1) (max (b.toNat + 1) (c.toNat + 1)))
  | .jmp _ | .trap => 0
  | .bcall fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => 0
    | some callee =>
      max (argBase.toNat + callee.arity.toNat) (retBase.toNat + callee.retCount.toNat)
  | .bcallt _ idxSlot argBase retBase arity retCount =>
    max (idxSlot.toNat + 1)
      (max (argBase.toNat + arity.toNat) (retBase.toNat + retCount.toNat))
  | .bcalli ptrSlot argBase retBase arity retCount =>
    max (ptrSlot.toNat + 1)
      (max (argBase.toNat + arity.toNat) (retBase.toNat + retCount.toNat))
  | .bret resBase => resBase.toNat + retCount

/-- Minimum `numSlots` required by one `OptOp`. -/
def OptOp.slotReqOf : OptOp → Nat
  | .cmp _ d a b _ => max (d.toNat + 1) (max (a.toNat + 1) (b.toNat + 1))
  | .cmpi _ d a _ _ | .muli d a _ | .mulizw d a _ | .subi d a _ | .subizw d a _
  | .negzw d a | .clzw d a _ | .ctzw d a _ | .bswapw d a _ =>
    max (d.toNat + 1) (a.toNat + 1)

/-- Minimum `numSlots` required by one `AmodeOp`. -/
def AmodeOp.slotReqOf : AmodeOp → Nat
  | .ld1x d a b _ | .st1x d a b _ | .ld4x d a b _ | .st4x d a b _
  | .ld8x d a b _ | .st8x d a b _ =>
    max (d.toNat + 1) (max (a.toNat + 1) (b.toNat + 1))

/-- Minimum `numSlots` required by one `FbrOp`. -/
def FbrOp.slotReqOf : FbrOp → Nat
  | .jeqi a _ _ | .jnei a _ _ | .jtst a _ _ | .jntst a _ _
  | .jsgt8 a _ | .jslt8 a _ => a.toNat + 1
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ => max (a.toNat + 1) (b.toNat + 1)

/-- Minimum `numSlots` required by one `RB64.Instr` (strict 4-arm outer dispatch). -/
def slotReqOf (fns : Array FnInfo) (retCount : Nat) : Instr → Nat
  | .core i => i.slotReqOf fns retCount
  | .opt i => i.slotReqOf
  | .amode i => i.slotReqOf
  | .fbr i => i.slotReqOf

/-! ## 2. Slice/Extra-Operand Checks & Constant Evaluators -/

/-- Check that contiguous source slice `[base, base + count)` maps to `[base', base' + count)`. -/
def checkSliceMap (row : Array Slot) (base count : Nat) (base' : Slot) : Bool :=
  count == 0 ||
    rangeAll 0 count fun i => (row.getD (base + i) 0).toNat == base'.toNat + i

/-- Check extra operand constraints for `CoreOp` (2-result ops, `bcall`, `bret`). -/
def CoreOp.checkExtra (fns : Array FnInfo) (fn : FnInfo) (ins : CoreOp)
    (row : Array Slot) (d0 d1 argB resB : Slot) : Bool :=
  match ins with
  | .addc sd0 sd1 _ _ _ | .subb sd0 sd1 _ _ _ | .umulw sd0 sd1 _ _ =>
    if sd0 == sd1 then d0 == d1 else d0 != d1
  | .bcall fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => checkSliceMap row argBase.toNat callee.arity.toNat argB
  | .bcallt _ _ argBase _ arity _ =>
    checkSliceMap row argBase.toNat arity.toNat argB
  | .bcalli _ argBase _ arity _ =>
    checkSliceMap row argBase.toNat arity.toNat argB
  | .bret resBase => checkSliceMap row resBase.toNat fn.retCount.toNat resB
  | _ => true

/-- Check extra operand constraints for `FbrOp` (`incjlt` distinctness). -/
def FbrOp.checkExtra (ins : FbrOp) (row : Array Slot) : Bool :=
  match ins with
  | .incjlt i lim _ => i == lim || row.getD i.toNat 0 != row.getD lim.toNat 0
  | _ => true

/-- Check extra operand constraints for `incjlt`, 2-result ops, `bcall`, and `bret`
(strict 4-arm outer dispatch). -/
def checkExtraOperands (fns : Array FnInfo) (fn : FnInfo) (ins : Instr)
    (row : Array Slot) (d0 d1 argB resB : Slot) : Bool :=
  match ins with
  | .core i => i.checkExtra fns fn row d0 d1 argB resB
  | .opt _ => true
  | .amode _ => true
  | .fbr i => i.checkExtra row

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

/-- Pure non-trapping single-result constant evaluation of `CoreOp`
under virtual constant map `vc`. -/
def CoreOp.evalConst (vc : Slot → Option UInt64) (ins : CoreOp) : Option UInt64 :=
  match ins with
  | .mov _ a => vc a
  | .movi _ c => some c
  | .neg _ a => (vc a).map fun x => 0 - x
  | .not _ a => (vc a).map fun x => ~~~x
  | .sextb _ a => (vc a).map sext8U
  | .sexth _ a => (vc a).map sext16U
  | .sextw _ a => (vc a).map sext32U
  | .zextw _ a => (vc a).map zext32
  | .clz _ a => (vc a).map clz64
  | .ctz _ a => (vc a).map ctz64
  | .cpop _ a => (vc a).map popcnt64
  | .rev8 _ a => (vc a).map bswap64
  | .add _ a b => match vc a, vc b with | some x, some y => some (x + y) | _, _ => none
  | .sub _ a b =>
    if a == b then some 0
    else match vc a, vc b with | some x, some y => some (x - y) | _, _ => none
  | .mul _ a b =>
    match vc a, vc b with
    | some 0, _ | _, some 0 => some 0
    | some x, some y => some (x * y)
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
  | .sll _ a b =>
    match vc a, vc b with
    | some 0, _ => some 0
    | some x, some y => some (x <<< (y &&& 63))
    | _, _ => none
  | .srl _ a b =>
    match vc a, vc b with
    | some 0, _ => some 0
    | some x, some y => some (x >>> (y &&& 63))
    | _, _ => none
  | .sra _ a b =>
    match vc a, vc b with | some x, some y => some (evalSra64 x y) | _, _ => none
  | .rol _ a b =>
    match vc a, vc b with | some x, some y => some (evalRol64 x y) | _, _ => none
  | .ror _ a b =>
    match vc a, vc b with | some x, some y => some (evalRor64 x y) | _, _ => none
  | .addzw _ a b =>
    match vc a, vc b with | some x, some y => some ((x + y) &&& mask32) | _, _ => none
  | .subzw _ a b =>
    if a == b then some 0
    else match vc a, vc b with | some x, some y => some ((x - y) &&& mask32) | _, _ => none
  | .mulzw _ a b =>
    match vc a, vc b with
    | some 0, _ | _, some 0 => some 0
    | some x, some y => some ((x * y) &&& mask32)
    | _, _ => none
  | .sllzw _ a b =>
    match vc a, vc b with
    | some 0, _ => some 0
    | some x, some y => some ((x <<< (y &&& 31)) &&& mask32)
    | _, _ => none
  | .srazw _ a b =>
    match vc a, vc b with | some x, some y => some (evalSrazw x y) | _, _ => none
  | .srlzw _ a b =>
    match vc a, vc b with
    | some 0, _ => some 0
    | some x, some y => some (x >>> (y &&& 31))
    | _, _ => none
  | .udivt _ a b =>
    match vc a, vc b with
    | some x, some y => if y != 0 then some (x / y) else none
    | _, _ => none
  | .uremt _ a b =>
    match vc a, vc b with
    | some x, some y => if y != 0 then some (x % y) else none
    | _, _ => none
  | .sdivt _ a b w =>
    match vc a, vc b with | some x, some y => evalSdiv w.shift w.mask x y | _, _ => none
  | .sremt _ a b w =>
    match vc a, vc b with | some x, some y => evalSrem w.shift w.mask x y | _, _ => none
  | .udivz _ a b =>
    match vc a, vc b with
    | _, some 0 => some 0
    | some x, some y => some (x / y)
    | _, _ => none
  | .sdivz _ a b w =>
    match vc a, vc b with
    | _, some 0 => some 0
    | some x, some y => some (evalSdiv0 w.shift w.mask x y)
    | _, _ => none
  | .addi _ a imm => (vc a).map fun x => x + imm
  | .andi _ a imm => if imm == 0 then some 0 else (vc a).map fun x => x &&& imm
  | .ori _ a imm =>
    if imm == 0xffffffffffffffff then some 0xffffffffffffffff else (vc a).map fun x => x ||| imm
  | .xori _ a imm => (vc a).map fun x => x ^^^ imm
  | .addizw _ a imm => (vc a).map fun x => (x + imm) &&& mask32
  | .sllizw _ a amt => (vc a).map fun x => (x <<< (amt &&& 31).toUInt64) &&& mask32
  | .sraiw _ a amt => (vc a).map (evalSraiw amt)
  | .slli _ a amt => (vc a).map fun x => x <<< (amt &&& 63).toUInt64
  | .srli _ a amt => (vc a).map fun x => x >>> (amt &&& 63).toUInt64
  | .srai _ a amt => (vc a).map (evalSrai64 amt)
  | .rori _ a amt => (vc a).map (evalRori64 amt)
  | .select _ c a b =>
    if a == b then vc a
    else match vc c with
    | some cv => if cv != 0 then vc a else vc b
    | none => none
  | .lbu .. | .lhu .. | .lwu .. | .ld ..
  | .sb .. | .sh .. | .sw .. | .sd ..
  | .jmp _ | .beqz .. | .bnez .. | .beq .. | .bne .. | .bltu .. | .bgeu ..
  | .addc .. | .subb .. | .umulw .. | .bcall .. | .bcallt .. | .bcalli ..
  | .stackAddr .. | .roAddr .. | .bret _ | .trap => none

/-- Pure non-trapping single-result constant evaluation of `OptOp`
under virtual constant map `vc`. -/
def OptOp.evalConst (vc : Slot → Option UInt64) (ins : OptOp) : Option UInt64 :=
  match ins with
  | .cmp o _ a b w =>
    if a == b && o.toNat < 10 then
      some (if o == 0 || o == 3 || o == 5 || o == 7 || o == 9 then 1 else 0)
    else match vc a, vc b with
    | some x, some y => if o.toNat < 10 then some (evalCmp o w.shift x y) else none
    | _, _ => none
  | .cmpi o _ a imm w =>
    match vc a with
    | some x => if o.toNat < 10 then some (evalCmp o w.shift x imm) else none
    | none => none
  | .muli _ a imm => if imm == 0 then some 0 else (vc a).map fun x => x * imm
  | .mulizw _ a imm => if imm == 0 then some 0 else (vc a).map fun x => (x * imm) &&& mask32
  | .subi _ a imm => (vc a).map fun x => x - imm
  | .subizw _ a imm => (vc a).map fun x => (x - imm) &&& mask32
  | .negzw _ a => (vc a).map fun x => (0 - x) &&& mask32
  | .clzw _ a sh => (vc a).map fun x => clz64 x - sh.toUInt64
  | .ctzw _ a n => (vc a).map (evalCtz n)
  | .bswapw _ a sh => (vc a).map fun x => bswap64 x >>> sh.toUInt64

/-- Pure non-trapping single-result constant evaluation of `RB64.Instr`
(strict 4-arm outer dispatch). -/
def evalConstInstr (vc : Slot → Option UInt64) : Instr → Option UInt64
  | .core i => i.evalConst vc
  | .opt i => i.evalConst vc
  | .amode _ => none
  | .fbr _ => none

/-- Statically evaluate a constant-condition `CoreOp` branch. -/
def CoreOp.constBranchDir (vc : Slot → Option UInt64) : CoreOp → Option Bool
  | .beqz c _ => (vc c).map (· == 0)
  | .bnez c _ => (vc c).map (· != 0)
  | .beq a b _ =>
    if a == b then some true
    else match vc a, vc b with | some x, some y => some (x == y) | _, _ => none
  | .bne a b _ =>
    if a == b then some false
    else match vc a, vc b with | some x, some y => some (x != y) | _, _ => none
  | .bltu a b _ =>
    if a == b then some false
    else match vc a, vc b with | some x, some y => some (x < y) | _, _ => none
  | .bgeu a b _ =>
    if a == b then some true
    else match vc a, vc b with | some x, some y => some (x ≥ y) | _, _ => none
  | _ => none

/-- Statically evaluate a constant-condition `FbrOp` branch. -/
def FbrOp.constBranchDir (vc : Slot → Option UInt64) : FbrOp → Option Bool
  | .jeqi a imm _ => (vc a).map (· == imm)
  | .jnei a imm _ => (vc a).map (· != imm)
  | .jtst a imm _ => if imm == 0 then some false else (vc a).map fun x => (x &&& imm) != 0
  | .jntst a imm _ => if imm == 0 then some true else (vc a).map fun x => (x &&& imm) == 0
  | .jsgt8 a _ => (vc a).map isSgt8
  | .jslt8 a _ => (vc a).map isSlt8
  | .jvgt .. | .jvge .. | .incjlt .. => none

/-- Statically evaluate a constant-condition branch (`some true` = taken, `some false` = fall;
strict 4-arm outer dispatch). -/
def constBranchDir (vc : Slot → Option UInt64) : Instr → Option Bool
  | .core i => i.constBranchDir vc
  | .opt _ => none
  | .amode _ => none
  | .fbr i => i.constBranchDir vc

/-! ## 3. Direct-Fast Physical Maps, `.movi` Prefix Stepper, & Specialization Check -/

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

/-- Expand an empty (`#[]`) `Option` row before indexed `setIfInBounds`. -/
@[inline] def ensureOpt {α : Type} (sz : Nat) (xs : Array (Option α)) : Array (Option α) :=
  if xs.size == sz then xs else Array.replicate sz none

/-- Extract `(dst, imm)` if `ins` is `.core (.movi dst imm)`. -/
def isMovI? : Instr → Option (Slot × UInt64)
  | .core (.movi dst imm) => some (dst, imm)
  | _ => none

/-- Return `true` iff `o` holds a `.core (.movi _ _)` instruction. -/
def isMovIOpt : Option Instr → Bool
  | some ins => (isMovI? ins).isSome
  | none => false

/-- Extract `tgt` if `ins` is `.core (.jmp tgt)`. -/
def isJmp? : Instr → Option UInt32
  | .core (.jmp tgt) => some tgt
  | _ => none

/-- Execute a prefix of `.core (.movi ..)` instructions starting at `pre[j]`, expanding empty `pc`
lazily and recording modified physical slots in `touched`. -/
def stepMovIPrefixFast (pre : Array Instr) (ns' j fuel : Nat)
    (pc : Array (Option UInt64)) (pe : Array (Option Slot)) (touched : Array Bool) :
    Nat × Array (Option UInt64) × Array (Option Slot) × Array Bool :=
  match fuel with
  | 0 => (j, pc, pe, touched)
  | f + 1 =>
    match pre[j]? with
    | some ins =>
      match isMovI? ins with
      | some (dst, imm) =>
        let pe' := if pc.getD dst.toNat none == some imm then pe else peKill dst pe
        let pc' := (ensureOpt ns' pc).setIfInBounds dst.toNat (some imm)
        let touched' := touched.setIfInBounds dst.toNat true
        stepMovIPrefixFast pre ns' (j + 1) f pc' pe' touched'
      | none => (j, pc, pe, touched)
    | none => (j, pc, pe, touched)

/-- Check immediate/neg/branch specialization of a `CoreOp` source into `ins'`. -/
def checkCoreSpec (vc : Slot → Option UInt64) (matOk : Slot → Bool) (src : Slot → Slot)
    (d0 : Slot) (c : CoreOp) (ins' : Instr) : Bool :=
  let commCheck (a b : Slot) (d0' a' : Slot) (imm : UInt64) : Bool :=
    d0' == d0 &&
      ((vc b == some imm && a' == src a && matOk a) ||
       (vc a == some imm && a' == src b && matOk b))
  match c with
  | .add _ a b =>
    match ins' with | .core (.addi d0' a' imm) => commCheck a b d0' a' imm | _ => false
  | .addzw _ a b =>
    match ins' with | .core (.addizw d0' a' imm) => commCheck a b d0' a' imm | _ => false
  | .sub _ a b =>
    match ins' with
    | .opt (.subi d0' a' imm) => d0' == d0 && vc b == some imm && a' == src a && matOk a
    | .core (.neg d0' b') => d0' == d0 && vc a == some 0 && b' == src b && matOk b
    | _ => false
  | .subzw _ a b =>
    match ins' with
    | .opt (.subizw d0' a' imm) => d0' == d0 && vc b == some imm && a' == src a && matOk a
    | .opt (.negzw d0' b') => d0' == d0 && vc a == some 0 && b' == src b && matOk b
    | _ => false
  | .mul _ a b =>
    match ins' with | .opt (.muli d0' a' imm) => commCheck a b d0' a' imm | _ => false
  | .mulzw _ a b =>
    match ins' with | .opt (.mulizw d0' a' imm) => commCheck a b d0' a' imm | _ => false
  | .and _ a b =>
    match ins' with | .core (.andi d0' a' imm) => commCheck a b d0' a' imm | _ => false
  | .or _ a b =>
    match ins' with | .core (.ori d0' a' imm) => commCheck a b d0' a' imm | _ => false
  | .xor _ a b =>
    match ins' with | .core (.xori d0' a' imm) => commCheck a b d0' a' imm | _ => false
  | .sll _ a b =>
    match ins' with
    | .core (.slli d0' a' amt) =>
      d0' == d0 && match vc b with
        | some y => (y &&& 63).toNat == amt.toNat && a' == src a && matOk a
        | none => false
    | _ => false
  | .sllzw _ a b =>
    match ins' with
    | .core (.sllizw d0' a' amt) =>
      d0' == d0 && match vc b with
        | some y => (y &&& 31).toNat == amt.toNat && a' == src a && matOk a
        | none => false
    | _ => false
  | .srl _ a b =>
    match ins' with
    | .core (.srli d0' a' amt) =>
      d0' == d0 && match vc b with
        | some y => (y &&& 63).toNat == amt.toNat && a' == src a && matOk a
        | none => false
    | _ => false
  | .srlzw _ a b =>
    match ins' with
    | .core (.srli d0' a' amt) =>
      d0' == d0 && match vc b with
        | some y => (y &&& 31).toNat == amt.toNat && a' == src a && matOk a
        | none => false
    | _ => false
  | .select _ cond a b =>
    match ins' with
    | .core (.mov d0' x') =>
      d0' == d0 && match vc cond with
        | some cv => if cv != 0 then x' == src a && matOk a else x' == src b && matOk b
        | none => false
    | _ => false
  | .beq a b tgt =>
    match ins' with
    | .core (.beqz a' tgt') =>
      tgt' == tgt &&
        ((vc b == some 0 && a' == src a && matOk a) ||
         (vc a == some 0 && a' == src b && matOk b))
    | .fbr (.jeqi a' imm tgt') =>
      tgt' == tgt &&
        ((vc b == some imm && a' == src a && matOk a) ||
         (vc a == some imm && a' == src b && matOk b))
    | _ => false
  | .bne a b tgt =>
    match ins' with
    | .fbr (.jnei a' imm tgt') =>
      tgt' == tgt &&
        ((vc b == some imm && a' == src a && matOk a) ||
         (vc a == some imm && a' == src b && matOk b))
    | _ => false
  | _ => false

/-- Check `cmp → cmpi` specialization of an `OptOp` source into `ins'`. -/
def checkOptSpec (vc : Slot → Option UInt64) (matOk : Slot → Bool) (src : Slot → Slot)
    (d0 : Slot) (o : OptOp) (ins' : Instr) : Bool :=
  match o with
  | .cmp code _ a b w =>
    match ins' with
    | .opt (.cmpi code' d0' a' imm w') =>
      d0' == d0 && w' == w &&
        ((code' == code && vc b == some imm && a' == src a && matOk a) ||
         (code' == swapCmpCode code && vc a == some imm && a' == src b && matOk b))
    | _ => false
  | _ => false

/-- Validate one kept instruction `ins'` against source `ins` (exact remap, constant evaluation,
folded taken branch, or immediate/neg/select specialization) plus non-deferred operand checks. -/
def checkSpecWithUses (fns : Array FnInfo) (fn : FnInfo) (vc : Slot → Option UInt64)
    (matOk : Slot → Bool) (row : Array Slot) (d0 d1 argB retB resB : Slot)
    (ins ins' : Instr) : Bool :=
  let src (s : Slot) : Slot := row.getD s.toNat 0
  if ins' == remapSlots src d0 d1 argB retB resB ins then
    forEachUse fns fn ins (fun u => matOk (UInt16.ofNat u)) &&
    checkExtraOperands fns fn ins row d0 d1 argB resB
  else
    match evalConstInstr vc ins with
    | some imm => ins' == .core (.movi d0 imm)
    | none =>
      match isJmp? ins' with
      | some tgt' =>
        constBranchDir vc ins == some true && instrTgt? ins == some tgt'
      | none =>
        match ins with
        | .core c => checkCoreSpec vc matOk src d0 c ins'
        | .opt o => checkOptSpec vc matOk src d0 o ins'
        | .amode _ => false
        | .fbr _ => false

/-! ## 4. Direct-Fast `#[]`-Aware Certificate & Validator (`checkCopyPropCertFast`) -/

/-- Untrusted forward dataflow certificate checked directly
(empty `#[]` rows = all-`none`/false). -/
structure CopyPropCert where
  reach : Array Bool
  vConst : Array (Array (Option UInt64))
  defd : Array (Array Bool)
  pConst : Array (Array (Option UInt64))
  pEq : Array (Array (Option Slot))

/-- Extract `i` if `ins` is `.fbr (.incjlt i _ _)`. -/
def isIncjlt? : Instr → Option Slot
  | .fbr (.incjlt i _ _) => some i
  | _ => none

/-- Empty-row-aware virtual constant transfer after executing source `ins`. -/
def nextOutVCFast (fns : Array FnInfo) (ns : Nat) (vc : Array (Option UInt64)) (ins : Instr) :
    Array (Option UInt64) :=
  let vcf (s : Slot) := vc.getD s.toNat none
  match isIncjlt? ins with
  | some i => if vc.isEmpty then vc else vc.setIfInBounds i.toNat none
  | none =>
    match instrCallInfo? ins with
    | some (fnIdx, _, retBase) =>
      if vc.isEmpty then vc
      else match fns[fnIdx.toNat]? with
        | none => vc
        | some callee => clearOptRange retBase.toNat callee.retCount.toNat vc
    | none =>
      match instrCallTableInfo? ins with
      | some (_, _, _, retBase, _, retCount) =>
        if vc.isEmpty then vc else clearOptRange retBase.toNat retCount.toNat vc
      | none =>
        match instrCallIndInfo? ins with
        | some (_, _, retBase, _, retCount) =>
          if vc.isEmpty then vc else clearOptRange retBase.toNat retCount.toNat vc
        | none =>
          match instrDef1? ins, instrDef0? ins with
          | some sd1, some sd0 =>
            if vc.isEmpty then vc
            else (vc.setIfInBounds sd0.toNat none).setIfInBounds sd1.toNat none
          | none, some sd0 =>
            match evalConstInstr vcf ins with
            | some c => (ensureOpt ns vc).setIfInBounds sd0.toNat (some c)
            | none => if vc.isEmpty then vc else vc.setIfInBounds sd0.toNat none
          | _, _ => vc

/-- Empty-row-aware physical constant/equality transfer after executing target `ins'`. -/
def nextOutPhysFast (fns : Array FnInfo) (ns' : Nat) (pc : Array (Option UInt64))
    (pe : Array (Option Slot)) (ins' : Instr) : Array (Option UInt64) × Array (Option Slot) :=
  match isMovI? ins' with
  | some (d0, imm) =>
    let pe' := if pc.getD d0.toNat none == some imm then pe else peKill d0 pe
    ((ensureOpt ns' pc).setIfInBounds d0.toNat (some imm), pe')
  | none =>
    match isCopyInstr ins' with
    | some (d0, a') =>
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
    | none =>
      match instrCallInfo? ins' with
      | some (fnIdx, _, retB) =>
        if pc.isEmpty && pe.isEmpty then (pc, pe)
        else match fns[fnIdx.toNat]? with
          | none => (pc, pe)
          | some callee =>
            let rc := callee.retCount.toNat
            (clearOptRange retB.toNat rc pc, peKillRange retB.toNat rc pe)
      | none =>
        match instrCallTableInfo? ins' with
        | some (_, _, _, retB, _, retCount) =>
          if pc.isEmpty && pe.isEmpty then (pc, pe)
          else (clearOptRange retB.toNat retCount.toNat pc,
            peKillRange retB.toNat retCount.toNat pe)
        | none =>
          match instrCallIndInfo? ins' with
          | some (_, _, retB, _, retCount) =>
            if pc.isEmpty && pe.isEmpty then (pc, pe)
            else (clearOptRange retB.toNat retCount.toNat pc,
              peKillRange retB.toNat retCount.toNat pe)
          | none =>
            match instrDef1? ins', instrDef0? ins' with
            | some d1, some d0 =>
              let pc' :=
                if pc.isEmpty then pc
                else (pc.setIfInBounds d0.toNat none).setIfInBounds d1.toNat none
              let pe' := if pe.isEmpty then pe else peKill d1 (peKill d0 pe)
              (pc', pe')
            | none, some d0 =>
              (if pc.isEmpty then pc else pc.setIfInBounds d0.toNat none, peKill d0 pe)
            | _, _ => (pc, pe)

/-- Single live-variable frame preservation / copy-coalescing check across edge `k → s`. -/
def checkEdgeLiveVar (fns : Array FnInfo) (ins : Instr) (row : Array Slot)
    (dfPre : Array Bool) (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (skipped isFoldBr : Bool) (d0 d1 retB : Slot) (nextDF : Array Bool)
    (nextRow : Array Slot) (v : Nat) : Bool :=
  if nextDF.getD v false then true
  else
    let cv' := nextRow.getD v 0
    if skipped then
      match isCopyInstr ins with
      | some (d, a) =>
        if v == d.toNat then
          (!(dfPre.getD a.toNat false) &&
            let ca := row.getD a.toNat 0
            (cv' == ca ||
             outPE.getD cv'.toNat none == some ca ||
             outPE.getD ca.toNat none == some cv')) ||
          match outVC.getD d.toNat none, outPC.getD cv'.toNat none with
          | some c1, some c2 => c1 == c2
          | _, _ => false
        else
          !(dfPre.getD v false) && cv' == row.getD v 0
      | none =>
        match instrDef0? ins with
        | some sd0 =>
          if v == sd0.toNat then
            match outVC.getD sd0.toNat none, outPC.getD cv'.toNat none with
            | some c1, some c2 => c1 == c2
            | _, _ => false
          else !(dfPre.getD v false) && cv' == row.getD v 0
        | none =>
          match instrCallTableInfo? ins with
          | some (_, _, _, retBase, _, retCount) =>
            if inRange retBase.toNat retCount.toNat v then
              cv'.toNat == retB.toNat + (v - retBase.toNat)
            else
              let cv := row.getD v 0
              !(dfPre.getD v false) && cv' == cv &&
                !(inRange retB.toNat retCount.toNat cv.toNat)
          | none =>
            match instrCallIndInfo? ins with
            | some (_, _, retBase, _, retCount) =>
              if inRange retBase.toNat retCount.toNat v then
                cv'.toNat == retB.toNat + (v - retBase.toNat)
              else
                let cv := row.getD v 0
                !(dfPre.getD v false) && cv' == cv &&
                  !(inRange retB.toNat retCount.toNat cv.toNat)
            | none => !(dfPre.getD v false) && cv' == row.getD v 0
    else if isFoldBr then
      !(dfPre.getD v false) && cv' == row.getD v 0
    else
      match instrDef1? ins, instrDef0? ins with
      | some sd1, some sd0 =>
        if v == sd1.toNat then cv' == d1
        else if v == sd0.toNat then cv' == d0
        else
          let cv := row.getD v 0
          !(dfPre.getD v false) && cv' == cv && cv != d0 && cv != d1
      | none, some sd0 =>
        if v == sd0.toNat then cv' == d0
        else
          let cv := row.getD v 0
          (!(dfPre.getD v false) && cv' == cv &&
            (cv != d0 ||
              match outVC.getD v none, outPC.getD d0.toNat none with
              | some c1, some c2 => c1 == c2
              | _, _ => false)) ||
          match outVC.getD v none, outPC.getD cv'.toNat none with
          | some c1, some c2 => c1 == c2
          | _, _ => false
      | _, _ =>
        match instrCallInfo? ins with
        | some (fnIdx, _, retBase) =>
          match fns[fnIdx.toNat]? with
          | none => false
          | some callee =>
            if inRange retBase.toNat callee.retCount.toNat v then
              cv'.toNat == retB.toNat + (v - retBase.toNat)
            else
              let cv := row.getD v 0
              !(dfPre.getD v false) && cv' == cv &&
                !(inRange retB.toNat callee.retCount.toNat cv.toNat)
        | none =>
          match instrCallTableInfo? ins with
          | some (_, _, _, retBase, _, retCount) =>
            if inRange retBase.toNat retCount.toNat v then
              cv'.toNat == retB.toNat + (v - retBase.toNat)
            else
              let cv := row.getD v 0
              !(dfPre.getD v false) && cv' == cv &&
                !(inRange retB.toNat retCount.toNat cv.toNat)
          | none =>
            match instrCallIndInfo? ins with
            | some (_, _, retBase, _, retCount) =>
              if inRange retBase.toNat retCount.toNat v then
                cv'.toNat == retB.toNat + (v - retBase.toNat)
              else
                let cv := row.getD v 0
                !(dfPre.getD v false) && cv' == cv &&
                  !(inRange retB.toNat retCount.toNat cv.toNat)
            | none => !(dfPre.getD v false) && cv' == row.getD v 0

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

/-- Verify no non-deferred live slot at `k` had its physical register clobbered by `.movi` pfx. -/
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

/-- Direct-fast per-step validation (`#[]` empty-row aware). -/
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
      let isFoldBr :=
        constBranchDir vcf ins == some true && ins' == .core (.jmp ((instrTgt? ins).getD 0))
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

/-- Direct-fast certificate validator (`#[]` empty-row aware, zero dense padding). -/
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

/-! ## 5. Untrusted Sparse Forward-Dataflow Solver (`computeCopyPropCert`) -/

end LeanQbe.T.FastInterp.RB64

end

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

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
  match isIncjlt? ins with
  | some i => spErase vc i.toNat
  | none =>
    match instrCallInfo? ins with
    | some (fnIdx, _, retBase) =>
      match fns[fnIdx.toNat]? with
      | none => vc
      | some callee => spEraseRange vc retBase.toNat callee.retCount.toNat
    | none =>
      match instrCallTableInfo? ins with
      | some (_, _, _, retBase, _, retCount) =>
        spEraseRange vc retBase.toNat retCount.toNat
      | none =>
        match instrCallIndInfo? ins with
        | some (_, _, retBase, _, retCount) =>
          spEraseRange vc retBase.toNat retCount.toNat
        | none =>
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
      match isMovI? ins' with
      | some (d0, imm) =>
        let pe1 := if spGet pc0 d0.toNat == some imm then pe0 else peKillSp d0 pe0
        (spSet pc0 d0.toNat imm, pe1)
      | none =>
        match isCopyInstr ins' with
        | some (d0, a') =>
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
        | none =>
          match instrCallInfo? ins' with
          | some (fnIdx, _, retB) =>
            match fns[fnIdx.toNat]? with
            | none => (pc0, pe0)
            | some callee =>
              let rc := callee.retCount.toNat
              (spEraseRange pc0 retB.toNat rc, peKillRangeSp retB.toNat rc pe0)
          | none =>
            match instrCallTableInfo? ins' with
            | some (_, _, _, retB, _, retCount) =>
              (spEraseRange pc0 retB.toNat retCount.toNat,
               peKillRangeSp retB.toNat retCount.toNat pe0)
            | none =>
              match instrCallIndInfo? ins' with
              | some (_, _, retB, _, retCount) =>
                (spEraseRange pc0 retB.toNat retCount.toNat,
                 peKillRangeSp retB.toNat retCount.toNat pe0)
              | none =>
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
                  for _ in [j0:pre.size] do
                    match pre[jc]?.bind isMovI? with
                    | some (dst, imm) =>
                      pec := if spGet pcc dst.toNat == some imm then pec else peKillSp dst pec
                      pcc := spSet pcc dst.toNat imm
                      jc := jc + 1
                    | none => break
                  return (jc, pcc, pec)
                else (j0, pc, pe)
              let dfPre :=
                if df.isEmpty then df
                else df.filter fun v =>
                  match spGet vc v, spGet pcA (row.getD v 0).toNat with
                  | some c1, some c2 => c1 != c2
                  | _, _ => true
              let ins' := pre.getD j .trap
              let isFoldBr :=
                cDir == some true && ins' == .core (.jmp ((instrTgt? ins).getD 0))
              let ss :=
                if isFoldBr then
                  match instrTgt? ins with | some tgt => [tgt.toNat - entry] | none => []
                else instrSuccs entry n k ins
              let ovc := nextOutVCSp fns vc ins
              let (opc, ope) := nextOPhys pcA peA ins'
              let odf :=
                if dfPre.isEmpty then dfPre
                else match isIncjlt? ins with
                | some i => dfPre.filter (· != i.toNat)
                | none =>
                  match instrCallInfo? ins with
                  | some (fnIdx, _, retBase) =>
                    match fns[fnIdx.toNat]? with
                    | none => dfPre
                    | some callee =>
                      let rc := callee.retCount.toNat
                      dfPre.filter fun v => !(inRange retBase.toNat rc v)
                  | none =>
                    match instrCallTableInfo? ins with
                    | some (_, _, _, retBase, _, retCount) =>
                      dfPre.filter fun v => !(inRange retBase.toNat retCount.toNat v)
                    | none =>
                      match instrCallIndInfo? ins with
                      | some (_, _, retBase, _, retCount) =>
                        dfPre.filter fun v => !(inRange retBase.toNat retCount.toNat v)
                      | none =>
                        match instrDef1? ins, instrDef0? ins with
                        | some sd1, some sd0 =>
                          dfPre.filter fun v => v != sd0.toNat && v != sd1.toNat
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

/-- Reconstruct and validate copy/constant propagation & `movi` sinking certificate once per
function via `checkCopyPropCertFast`. -/
@[expose] public def checkFnCopyProp (fns : Array FnInfo) (fn fn' : FnInfo)
    (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat) : Bool :=
  let cert := computeCopyPropCert fns fn fn' slice pre liveIn cmap pcMap
  checkCopyPropCertFast fns fn fn' slice pre liveIn cmap pcMap cert

/-- Check one local offset `k` (delegating full certificate validation to `k == 0`). -/
@[expose] public def checkSlotInst (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat)
    (k : Nat) : Bool :=
  if k == 0 then
    checkFnCopyProp fns fn fn' slice pre liveIn cmap pcMap
  else true

end LeanQbe.T.FastInterp.RB64

end
