/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa

/-!
# Native Unified 4-Family RB64 Liveness & Def/Use Metadata (`LeanQbe.T.FastInterp.RB64.Live`)

M1-clean (`0` proof imports, `0` `FastInterp.Instr`/`CallBank` imports) liveness and control-flow
metadata natively over the unified 4-family `RB64.Instr` (`core | opt | amode | fbr`):
* Bounded quantifiers (`allBelow`, `rangeAll`, `inRange`) and slice extraction (`extractSlice`).
* Strict 2-level 4-family instruction metadata (`instrTgt?`, `isTerm`, `remapInstr`,
  `computeTargets`, `forEachUse`, `instrUses`, `instrDef0?`, `instrDef1?`, `isDefSlot`,
  `instrDefs`, `isCopyInstr`, `instrCallBases`, `instrRetBase`, `instrSuccs`).
* Packed `UInt64`-bitset backward liveness (`computeLiveHintsBits`, `checkInstLiveBits`,
  `checkFnLiveBits`, `checkEntryUninitBits`, `checkFnLiveEntryBits`, `checkProgLiveEntry`) and
  `Array (Array Bool)` liveness interface (`computeLiveHints`, `checkInstLive`, `checkFnLive`,
  `checkEntryUninit`, `checkFnLiveEntry`) shared by `RB64.SlotAlloc` and downstream mid-tier passes.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-! ## 1. Bounded Quantifiers & Slice Extraction -/

/-- Check `p i = true` for all `i < n`. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allBelow k p && p k

/-- Check `p i = true` for all `base ≤ i < base + count`. -/
def rangeAll (base count : Nat) (p : Nat → Bool) : Bool :=
  match count with
  | 0 => true
  | k + 1 => p base && rangeAll (base + 1) k p

/-- Check whether `v` lies in `[base, base + count)`. -/
def inRange (base count v : Nat) : Bool :=
  base ≤ v && v < base + count

/-- Fold `f` over consecutive slot indices `[base, base + count)`. -/
def foldRange {α : Type} (base : Nat) : Nat → α → (α → Nat → α) → α
  | 0, acc, _ => acc
  | k + 1, acc, f => foldRange (base + 1) k (f acc base) f

/-- Extract function body `[fn.entry, fn.entry + fn.codeLen)` as a local instruction array. -/
def extractSlice (code : Array Instr) (fn : FnInfo) : Array Instr :=
  (Array.range fn.codeLen.toNat).map fun k => code.getD (fn.entry.toNat + k) .trap

/-! ## 2. Strict 2-Level Instruction Metadata (`tgt?`, `remap`, `use`, `def`, `succs`) -/

/-- Alias for `Instr.tgt?` matching legacy liveness/optimizer naming. -/
abbrev instrTgt? := Instr.tgt?

/-- Alias for `Instr.isTerminator` matching legacy liveness/optimizer naming. -/
abbrev isTerm := Instr.isTerminator

/-- Remap a branch/jump target on `CoreOp` via `mapTgt`. -/
def CoreOp.remapTgt (mapTgt : UInt32 → UInt32) : CoreOp → CoreOp
  | .jmp tgt => .jmp (mapTgt tgt)
  | .beqz c tgt => .beqz c (mapTgt tgt)
  | .bnez c tgt => .bnez c (mapTgt tgt)
  | .beq a b tgt => .beq a b (mapTgt tgt)
  | .bne a b tgt => .bne a b (mapTgt tgt)
  | .bltu a b tgt => .bltu a b (mapTgt tgt)
  | .bgeu a b tgt => .bgeu a b (mapTgt tgt)
  | other => other

/-- Remap a branch target on `FbrOp` via `mapTgt`. -/
def FbrOp.remapTgt (mapTgt : UInt32 → UInt32) : FbrOp → FbrOp
  | .jeqi a imm tgt => .jeqi a imm (mapTgt tgt)
  | .jnei a imm tgt => .jnei a imm (mapTgt tgt)
  | .jtst a imm tgt => .jtst a imm (mapTgt tgt)
  | .jntst a imm tgt => .jntst a imm (mapTgt tgt)
  | .jvgt b i tgt => .jvgt b i (mapTgt tgt)
  | .jvge b i tgt => .jvge b i (mapTgt tgt)
  | .jsgt8 a tgt => .jsgt8 a (mapTgt tgt)
  | .jslt8 a tgt => .jslt8 a (mapTgt tgt)
  | .incjlt i lim tgt => .incjlt i lim (mapTgt tgt)

/-- Remap a branch/jump instruction's target PC via `pcMap` (strict 4-arm outer dispatch). -/
def remapInstr (pcMap : Array Nat) (entry newEntry : Nat) (ins : Instr) : Instr :=
  let mapTgt (tgt : UInt32) : UInt32 :=
    UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)
  match ins with
  | .core i => .core (i.remapTgt mapTgt)
  | .opt i => .opt i
  | .amode i => .amode i
  | .fbr i => .fbr (i.remapTgt mapTgt)

/-- Mark local offsets in `slice` that are branch/jump targets. -/
def computeTargets (entry : Nat) (slice : Array Instr) : Array Bool :=
  slice.foldl (init := Array.replicate slice.size false) fun arr ins =>
    match instrTgt? ins with
    | none => arr
    | some tgt => arr.setIfInBounds (tgt.toNat - entry) true

/-- Apply `p` to every slot index read by a `CoreOp` inside `caller`. -/
def CoreOp.forEachUse (fns : Array FnInfo) (caller : FnInfo) (ins : CoreOp)
    (p : Nat → Bool) : Bool :=
  match ins with
  | .add _ a b | .sub _ a b | .and _ a b | .or _ a b | .xor _ a b
  | .sll _ a b | .srl _ a b | .sra _ a b | .mul _ a b | .rol _ a b | .ror _ a b
  | .addzw _ a b | .subzw _ a b | .mulzw _ a b | .sllzw _ a b | .srazw _ a b | .srlzw _ a b
  | .udivt _ a b | .uremt _ a b | .sdivt _ a b _ | .sremt _ a b _
  | .udivz _ a b | .sdivz _ a b _
  | .sb a b _ | .sh a b _ | .sw a b _ | .sd a b _
  | .beq a b _ | .bne a b _ | .bltu a b _ | .bgeu a b _
  | .umulw _ _ a b =>
    p a.toNat && p b.toNat
  | .addi _ a _ | .andi _ a _ | .ori _ a _ | .xori _ a _ | .addizw _ a _
  | .sllizw _ a _ | .sraiw _ a _ | .slli _ a _ | .srli _ a _ | .srai _ a _ | .rori _ a _
  | .mov _ a | .neg _ a | .not _ a
  | .sextb _ a | .sexth _ a | .sextw _ a | .zextw _ a
  | .clz _ a | .ctz _ a | .cpop _ a | .rev8 _ a
  | .lbu _ a _ | .lhu _ a _ | .lwu _ a _ | .ld _ a _
  | .beqz a _ | .bnez a _ =>
    p a.toNat
  | .select _ c a b =>
    p c.toNat && p a.toNat && p b.toNat
  | .addc _ _ a b c | .subb _ _ a b c =>
    p a.toNat && p b.toNat && p c.toNat
  | .movi _ _ | .stackAddr _ _ | .roAddr _ _ | .jmp _ | .trap =>
    true
  | .bcall fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => rangeAll argBase.toNat callee.arity.toNat p
  | .bcallt _ idxSlot argBase _ arity _ =>
    p idxSlot.toNat && rangeAll argBase.toNat arity.toNat p
  | .bcalli ptrSlot argBase _ arity _ =>
    p ptrSlot.toNat && rangeAll argBase.toNat arity.toNat p
  | .bret resBase =>
    rangeAll resBase.toNat caller.retCount.toNat p

/-- Apply `p` to every slot index read by an `OptOp`. -/
def OptOp.forEachUse (ins : OptOp) (p : Nat → Bool) : Bool :=
  match ins with
  | .cmp _ _ a b _ => p a.toNat && p b.toNat
  | .cmpi _ _ a _ _ | .muli _ a _ | .mulizw _ a _ | .subi _ a _ | .subizw _ a _
  | .negzw _ a | .clzw _ a _ | .ctzw _ a _ | .bswapw _ a _ =>
    p a.toNat

/-- Apply `p` to every slot index read by an `AmodeOp`. -/
def AmodeOp.forEachUse (ins : AmodeOp) (p : Nat → Bool) : Bool :=
  match ins with
  | .ld1x _ a b _ | .ld4x _ a b _ | .ld8x _ a b _ => p a.toNat && p b.toNat
  | .st1x a b c _ | .st4x a b c _ | .st8x a b c _ => p a.toNat && p b.toNat && p c.toNat

/-- Apply `p` to every slot index read by a `FbrOp`. -/
def FbrOp.forEachUse (ins : FbrOp) (p : Nat → Bool) : Bool :=
  match ins with
  | .jeqi a _ _ | .jnei a _ _ | .jtst a _ _ | .jntst a _ _
  | .jsgt8 a _ | .jslt8 a _ =>
    p a.toNat
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ =>
    p a.toNat && p b.toNat

/-- Apply `p` to every slot index read by `ins` inside `caller` (strict 4-arm outer dispatch). -/
def forEachUse (fns : Array FnInfo) (caller : FnInfo) (ins : Instr) (p : Nat → Bool) : Bool :=
  match ins with
  | .core i => i.forEachUse fns caller p
  | .opt i => i.forEachUse p
  | .amode i => i.forEachUse p
  | .fbr i => i.forEachUse p

/-- Fold `f` over every slot index read by a `CoreOp` inside `caller`. -/
@[inline] def CoreOp.foldUses {α : Type} (fns : Array FnInfo) (caller : FnInfo) (ins : CoreOp)
    (init : α) (f : α → Nat → α) : α :=
  match ins with
  | .add _ a b | .sub _ a b | .and _ a b | .or _ a b | .xor _ a b
  | .sll _ a b | .srl _ a b | .sra _ a b | .mul _ a b | .rol _ a b | .ror _ a b
  | .addzw _ a b | .subzw _ a b | .mulzw _ a b | .sllzw _ a b | .srazw _ a b | .srlzw _ a b
  | .udivt _ a b | .uremt _ a b | .sdivt _ a b _ | .sremt _ a b _
  | .udivz _ a b | .sdivz _ a b _
  | .sb a b _ | .sh a b _ | .sw a b _ | .sd a b _
  | .beq a b _ | .bne a b _ | .bltu a b _ | .bgeu a b _
  | .umulw _ _ a b =>
    f (f init a.toNat) b.toNat
  | .addi _ a _ | .andi _ a _ | .ori _ a _ | .xori _ a _ | .addizw _ a _
  | .sllizw _ a _ | .sraiw _ a _ | .slli _ a _ | .srli _ a _ | .srai _ a _ | .rori _ a _
  | .mov _ a | .neg _ a | .not _ a
  | .sextb _ a | .sexth _ a | .sextw _ a | .zextw _ a
  | .clz _ a | .ctz _ a | .cpop _ a | .rev8 _ a
  | .lbu _ a _ | .lhu _ a _ | .lwu _ a _ | .ld _ a _
  | .beqz a _ | .bnez a _ =>
    f init a.toNat
  | .select _ c a b =>
    f (f (f init c.toNat) a.toNat) b.toNat
  | .addc _ _ a b c | .subb _ _ a b c =>
    f (f (f init a.toNat) b.toNat) c.toNat
  | .movi _ _ | .stackAddr _ _ | .roAddr _ _ | .jmp _ | .trap =>
    init
  | .bcall fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => init
    | some callee => foldRange argBase.toNat callee.arity.toNat init f
  | .bcallt _ idxSlot argBase _ arity _ =>
    foldRange argBase.toNat arity.toNat (f init idxSlot.toNat) f
  | .bcalli ptrSlot argBase _ arity _ =>
    foldRange argBase.toNat arity.toNat (f init ptrSlot.toNat) f
  | .bret resBase =>
    foldRange resBase.toNat caller.retCount.toNat init f

/-- Fold `f` over every slot index read by an `OptOp`. -/
@[inline] def OptOp.foldUses {α : Type} (ins : OptOp) (init : α) (f : α → Nat → α) : α :=
  match ins with
  | .cmp _ _ a b _ => f (f init a.toNat) b.toNat
  | .cmpi _ _ a _ _ | .muli _ a _ | .mulizw _ a _ | .subi _ a _ | .subizw _ a _
  | .negzw _ a | .clzw _ a _ | .ctzw _ a _ | .bswapw _ a _ =>
    f init a.toNat

/-- Fold `f` over every slot index read by an `AmodeOp`. -/
@[inline] def AmodeOp.foldUses {α : Type} (ins : AmodeOp) (init : α) (f : α → Nat → α) : α :=
  match ins with
  | .ld1x _ a b _ | .ld4x _ a b _ | .ld8x _ a b _ => f (f init a.toNat) b.toNat
  | .st1x a b c _ | .st4x a b c _ | .st8x a b c _ => f (f (f init a.toNat) b.toNat) c.toNat

/-- Fold `f` over every slot index read by a `FbrOp`. -/
@[inline] def FbrOp.foldUses {α : Type} (ins : FbrOp) (init : α) (f : α → Nat → α) : α :=
  match ins with
  | .jeqi a _ _ | .jnei a _ _ | .jtst a _ _ | .jntst a _ _
  | .jsgt8 a _ | .jslt8 a _ =>
    f init a.toNat
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ =>
    f (f init a.toNat) b.toNat

/-- Fold `f` over every slot index read by `ins` inside `caller` (strict 4-arm outer dispatch). -/
@[inline] def foldUses {α : Type} (fns : Array FnInfo) (caller : FnInfo) (ins : Instr)
    (init : α) (f : α → Nat → α) : α :=
  match ins with
  | .core i => i.foldUses fns caller init f
  | .opt i => i.foldUses init f
  | .amode i => i.foldUses init f
  | .fbr i => i.foldUses init f

/-- Collect slot indices read by `ins` in operand order. -/
def instrUses (fns : Array FnInfo) (caller : FnInfo) (ins : Instr) : List Nat :=
  (foldUses fns caller ins [] fun acc u => u :: acc).reverse

/-- Extract the primary destination slot of a `CoreOp`, if any. -/
def CoreOp.def0? : CoreOp → Option Slot
  | .add d .. | .sub d .. | .and d .. | .or d .. | .xor d ..
  | .sll d .. | .srl d .. | .sra d .. | .mul d .. | .rol d .. | .ror d ..
  | .addzw d .. | .subzw d .. | .mulzw d .. | .sllzw d .. | .srazw d .. | .srlzw d ..
  | .addi d .. | .andi d .. | .ori d .. | .xori d .. | .addizw d ..
  | .sllizw d .. | .sraiw d .. | .slli d .. | .srli d .. | .srai d .. | .rori d ..
  | .mov d .. | .movi d .. | .stackAddr d .. | .roAddr d .. | .neg d .. | .not d ..
  | .sextb d .. | .sexth d .. | .sextw d .. | .zextw d ..
  | .clz d .. | .ctz d .. | .cpop d .. | .rev8 d ..
  | .udivt d .. | .uremt d .. | .sdivt d .. | .sremt d .. | .udivz d .. | .sdivz d ..
  | .lbu d .. | .lhu d .. | .lwu d .. | .ld d ..
  | .select d .. | .addc d .. | .subb d .. | .umulw d .. =>
    some d
  | .sb .. | .sh .. | .sw .. | .sd ..
  | .jmp _ | .beqz .. | .bnez .. | .beq .. | .bne .. | .bltu .. | .bgeu ..
  | .bcall .. | .bcallt .. | .bcalli .. | .bret _ | .trap =>
    none

/-- Extract the primary destination slot of an `OptOp` (every `OptOp` defines `d`). -/
def OptOp.def0? : OptOp → Option Slot
  | .cmp _ d .. | .cmpi _ d ..
  | .muli d .. | .mulizw d .. | .subi d .. | .subizw d .. | .negzw d ..
  | .clzw d .. | .ctzw d .. | .bswapw d .. =>
    some d

/-- Extract the primary destination slot of an `AmodeOp` (`some d` for loads, `none` for stores). -/
def AmodeOp.def0? : AmodeOp → Option Slot
  | .ld1x d .. | .ld4x d .. | .ld8x d .. => some d
  | .st1x .. | .st4x .. | .st8x .. => none

/-- Extract the primary destination slot of a `FbrOp` (`some i` for `incjlt`). -/
def FbrOp.def0? : FbrOp → Option Slot
  | .incjlt i _ _ => some i
  | .jeqi .. | .jnei .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. => none

/-- Extract the primary destination slot of `ins` (strict 4-arm outer dispatch). -/
def instrDef0? : Instr → Option Slot
  | .core i => i.def0?
  | .opt i => i.def0?
  | .amode i => i.def0?
  | .fbr i => i.def0?

/-- Extract the secondary destination slot of a 2-result `CoreOp` (`addc`/`subb`/`umulw`). -/
def CoreOp.def1? : CoreOp → Option Slot
  | .addc _ d1 _ _ _ | .subb _ d1 _ _ _ | .umulw _ d1 _ _ => some d1
  | _ => none

/-- Extract the secondary destination slot of a 2-result instruction (strict 4-arm dispatch). -/
def instrDef1? : Instr → Option Slot
  | .core i => i.def1?
  | .opt _ => none
  | .amode _ => none
  | .fbr _ => none

/-- Extract `(dst, src)` if `CoreOp` is a copy (`.mov`). -/
def CoreOp.isCopy : CoreOp → Option (Slot × Slot)
  | .mov d a => some (d, a)
  | _ => none

/-- Extract `(dst, src)` if `ins` is a zero-cost copy instruction (`.core (.mov d a)`). -/
def isCopyInstr : Instr → Option (Slot × Slot)
  | .core i => i.isCopy
  | .opt _ => none
  | .amode _ => none
  | .fbr _ => none

/-- Extract `(fnIdx, argBase, retBase)` if `CoreOp` is `.bcall`. -/
def CoreOp.callInfo? : CoreOp → Option (UInt32 × Slot × Slot)
  | .bcall fnIdx argBase retBase => some (fnIdx, argBase, retBase)
  | _ => none

/-- Extract `(fnIdx, argBase, retBase)` if `ins` is `.core (.bcall ..)`. -/
def instrCallInfo? : Instr → Option (UInt32 × Slot × Slot)
  | .core i => i.callInfo?
  | .opt _ => none
  | .amode _ => none
  | .fbr _ => none

/-- Extract `(tblIdx, idxSlot, argBase, retBase, arity, retCount)` if `CoreOp` is `.bcallt`. -/
def CoreOp.callTableInfo? : CoreOp → Option (UInt32 × Slot × Slot × Slot × UInt16 × UInt16)
  | .bcallt tblIdx idxSlot argBase retBase arity retCount =>
    some (tblIdx, idxSlot, argBase, retBase, arity, retCount)
  | _ => none

/-- Extract `(tblIdx, idxSlot, argBase, retBase, arity, retCount)` if `ins` is
`.core (.bcallt ..)`. -/
def instrCallTableInfo? : Instr → Option (UInt32 × Slot × Slot × Slot × UInt16 × UInt16)
  | .core i => i.callTableInfo?
  | .opt _ => none
  | .amode _ => none
  | .fbr _ => none

/-- Extract `(ptrSlot, argBase, retBase, arity, retCount)` if `CoreOp` is `.bcalli`. -/
def CoreOp.callIndInfo? : CoreOp → Option (Slot × Slot × Slot × UInt16 × UInt16)
  | .bcalli ptrSlot argBase retBase arity retCount =>
    some (ptrSlot, argBase, retBase, arity, retCount)
  | _ => none

/-- Extract `(ptrSlot, argBase, retBase, arity, retCount)` if `ins` is `.core (.bcalli ..)`. -/
def instrCallIndInfo? : Instr → Option (Slot × Slot × Slot × UInt16 × UInt16)
  | .core i => i.callIndInfo?
  | .opt _ => none
  | .amode _ => none
  | .fbr _ => none

/-- Extract `(argBase, retBase)` from `.bcall`/`.bcallt`/`.bcalli`, or `(0, 0)`. -/
def instrCallBases (ins : Instr) : Slot × Slot :=
  match instrCallInfo? ins with
  | some (_, argBase, retBase) => (argBase, retBase)
  | none =>
    match instrCallTableInfo? ins with
    | some (_, _, argBase, retBase, _, _) => (argBase, retBase)
    | none =>
      match instrCallIndInfo? ins with
      | some (_, argBase, retBase, _, _) => (argBase, retBase)
      | none => (0, 0)

/-- Extract `resBase` from `.core (.bret ..)`, or `0` otherwise. -/
def CoreOp.retBase : CoreOp → Slot
  | .bret resBase => resBase
  | _ => 0

/-- Extract `resBase` from `.core (.bret ..)`, or `0` otherwise. -/
def instrRetBase : Instr → Slot
  | .core i => i.retBase
  | .opt _ => 0
  | .amode _ => 0
  | .fbr _ => 0

/-- Check whether slot index `v` is written by `ins`. -/
def isDefSlot (fns : Array FnInfo) (ins : Instr) (v : Nat) : Bool :=
  match instrCallInfo? ins with
  | some (fnIdx, _, retBase) =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => inRange retBase.toNat callee.retCount.toNat v
  | none =>
    match instrCallTableInfo? ins with
    | some (_, _, _, retBase, _, retCount) => inRange retBase.toNat retCount.toNat v
    | none =>
      match instrCallIndInfo? ins with
      | some (_, _, retBase, _, retCount) => inRange retBase.toNat retCount.toNat v
      | none =>
        match instrDef1? ins, instrDef0? ins with
        | some d1, some d0 => v == d0.toNat || v == d1.toNat
        | none, some d0 => v == d0.toNat
        | _, _ => false

/-- Collect slot indices written by `ins`. -/
def instrDefs (fns : Array FnInfo) (ins : Instr) : List Nat :=
  match instrCallInfo? ins with
  | some (fnIdx, _, retBase) =>
    match fns[fnIdx.toNat]? with
    | none => []
    | some callee => (List.range callee.retCount.toNat).map (retBase.toNat + ·)
  | none =>
    match instrCallTableInfo? ins with
    | some (_, _, _, retBase, _, retCount) =>
      (List.range retCount.toNat).map (retBase.toNat + ·)
    | none =>
      match instrCallIndInfo? ins with
      | some (_, _, retBase, _, retCount) =>
        (List.range retCount.toNat).map (retBase.toNat + ·)
      | none =>
        match instrDef1? ins, instrDef0? ins with
        | some d1, some d0 => [d0.toNat, d1.toNat]
        | none, some d0 => [d0.toNat]
        | _, _ => []

/-- Local successor offsets `[0, codeLen)` of instruction `ins` at local offset `k`. -/
def instrSuccs (entry codeLen k : Nat) (ins : Instr) : List Nat :=
  match ins.isTerminator, ins.tgt? with
  | true, some tgt => [tgt.toNat - entry]
  | true, none => []
  | false, some tgt =>
    if k + 1 < codeLen then [k + 1, tgt.toNat - entry] else [tgt.toNat - entry]
  | false, none =>
    if k + 1 < codeLen then [k + 1] else []

/-! ## 3. Packed `UInt64`-Bitset Backward Liveness -/

/-- Number of 64-bit words required to hold `ns` slot bits. -/
def liveWords (ns : Nat) : Nat := (ns + 63) / 64

/-- Read bit `v` from packed 64-bit word array `row`. -/
@[inline] def liveBitGet (row : Array UInt64) (v : Nat) : Bool :=
  ((row.getD (v / 64) 0) &&& ((1 : UInt64) <<< UInt64.ofNat (v % 64))) != 0

/-- Set bit `v` in packed 64-bit word array `row`. -/
@[inline] def liveBitSet (row : Array UInt64) (v : Nat) : Array UInt64 :=
  let w := v / 64
  row.setIfInBounds w ((row.getD w 0) ||| ((1 : UInt64) <<< UInt64.ofNat (v % 64)))

/-- Clear bit `v` in packed 64-bit word array `row`. -/
@[inline] def liveBitClear (row : Array UInt64) (v : Nat) : Array UInt64 :=
  let w := v / 64
  row.setIfInBounds w ((row.getD w 0) &&& ~~~((1 : UInt64) <<< UInt64.ofNat (v % 64)))

/-- Set bits `[base, base + cnt)` in packed 64-bit word array `row`. -/
def liveBitSetRange (row : Array UInt64) (base : Nat) : Nat → Array UInt64
  | 0 => row
  | k + 1 => liveBitSetRange (liveBitSet row base) (base + 1) k

/-- Clear bits `[base, base + cnt)` in packed 64-bit word array `row`. -/
def liveBitClearRange (row : Array UInt64) (base : Nat) : Nat → Array UInt64
  | 0 => row
  | k + 1 => liveBitClearRange (liveBitClear row base) (base + 1) k

/-- Expand a packed `Array UInt64` row into an `ns`-element `Array Bool`. -/
def bitsToRow (ns : Nat) (row : Array UInt64) : Array Bool :=
  Array.ofFn (n := ns) fun v => liveBitGet row v.1

/-- Bitwise OR of two `nw`-word bitset rows. -/
def orWordRows (nw : Nat) (a b : Array UInt64) : Array UInt64 :=
  if nw == 1 then
    #[a.getD 0 0 ||| b.getD 0 0]
  else
    let rec go (i : Nat) (acc : Array UInt64) : Array UInt64 :=
      if i < nw then
        go (i + 1) (acc.push (a.getD i 0 ||| b.getD i 0))
      else
        acc
    termination_by nw - i
    go 0 (Array.mkEmpty nw)

/-- Check `req ⊆ row` across the first `nw` 64-bit words. -/
def subsetWords (nw : Nat) (req row : Array UInt64) : Bool :=
  allBelow nw fun w => ((req.getD w 0) &&& ~~~(row.getD w 0)) == 0

/-- Set bits for all slots read by `ins` in packed bitset `row`. -/
def addUseWordBits (fns : Array FnInfo) (caller : FnInfo) (ins : Instr)
    (row : Array UInt64) : Array UInt64 :=
  foldUses fns caller ins row liveBitSet

/-- Clear bits for all slots written by `ins` in packed bitset `row`. -/
def clearDefWordBits (fns : Array FnInfo) (ins : Instr)
    (row : Array UInt64) : Array UInt64 :=
  match instrCallInfo? ins with
  | some (fnIdx, _, retBase) =>
    match fns[fnIdx.toNat]? with
    | none => row
    | some callee => liveBitClearRange row retBase.toNat callee.retCount.toNat
  | none =>
    match instrCallTableInfo? ins with
    | some (_, _, _, retBase, _, retCount) =>
      liveBitClearRange row retBase.toNat retCount.toNat
    | none =>
      match instrCallIndInfo? ins with
      | some (_, _, retBase, _, retCount) =>
        liveBitClearRange row retBase.toNat retCount.toNat
      | none =>
        match instrDef1? ins, instrDef0? ins with
        | some d1, some d0 => liveBitClear (liveBitClear row d0.toNat) d1.toNat
        | none, some d0 => liveBitClear row d0.toNat
        | _, _ => row

/-- Single backward bitset liveness sweep over `slice`. -/
def sweepLiveBackBits (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array UInt64)) : Array (Array UInt64) × Bool :=
  let nw := liveWords fn.numSlots.toNat
  let zeroRow := Array.replicate nw (0 : UInt64)
  let rec loop (rem : Nat) (cur : Array (Array UInt64)) (chg : Bool) :
      Array (Array UInt64) × Bool :=
    match rem with
    | 0 => (cur, chg)
    | k + 1 =>
      let ins := slice.getD k .trap
      let oldRow := cur.getD k zeroRow
      let outRow :=
        match instrSuccs fn.entry.toNat slice.size k ins with
        | [] => zeroRow
        | [s] => cur.getD s zeroRow
        | [s1, s2] => orWordRows nw (cur.getD s1 zeroRow) (cur.getD s2 zeroRow)
        | succs => succs.foldl (fun acc s => orWordRows nw acc (cur.getD s zeroRow)) zeroRow
      let newRow := addUseWordBits fns fn ins (clearDefWordBits fns ins outRow)
      let chg' := chg || (newRow != oldRow)
      loop k (cur.setIfInBounds k newRow) chg'
  loop slice.size liveIn false

/-- Fast untrusted backward iterative liveness hint generator using packed `UInt64` bitsets. -/
def computeLiveHintsBits (fns : Array FnInfo) (fn : FnInfo)
    (slice : Array Instr) : Array (Array UInt64) :=
  let nw := liveWords fn.numSlots.toNat
  let init := Array.replicate slice.size (Array.replicate nw (0 : UInt64))
  let rec iter (fuel : Nat) (cur : Array (Array UInt64)) : Array (Array UInt64) :=
    match fuel with
    | 0 => cur
    | n + 1 =>
      let (nxt, chg) := sweepLiveBackBits fns fn slice cur
      if chg then iter n nxt else nxt
  iter (slice.size + 2) init

/-- Verify local backward-liveness consistency at offset `k` on packed `UInt64` bitsets. -/
def checkInstLiveBits (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveBits : Array (Array UInt64)) (k : Nat) : Bool :=
  let row := liveBits.getD k #[]
  let ins := slice.getD k .trap
  let ns := fn.numSlots.toNat
  let nw := liveWords ns
  row.size == nw &&
  forEachUse fns fn ins (fun u => decide (u < ns) && liveBitGet row u) &&
  (instrSuccs fn.entry.toNat slice.size k ins).all fun s =>
    s < slice.size &&
    subsetWords nw (clearDefWordBits fns ins (liveBits.getD s #[])) row

/-- Verify `liveBits` is a valid packed bitset liveness assignment for `slice`. -/
def checkFnLiveBits (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveBits : Array (Array UInt64)) : Bool :=
  liveBits.size == slice.size &&
  allBelow slice.size (checkInstLiveBits fns fn slice liveBits)

/-- Verify that no uninitialized slot `v ∈ [fn.arity .. fn.numSlots)` is set at offset `0`. -/
def checkEntryUninitBits (fn : FnInfo) (liveBits : Array (Array UInt64)) : Bool :=
  let row0 := liveBits.getD 0 #[]
  let ns := fn.numSlots.toNat
  row0.size == liveWords ns &&
    allBelow ns fun v =>
      decide (v < fn.arity.toNat) || !(liveBitGet row0 v)

/-- Verify both local packed-bitset liveness consistency (`checkFnLiveBits`) and uninit-entry
`[fn.arity .. fn.numSlots)` gating (`checkEntryUninitBits`) for a non-empty function `slice`. -/
def checkFnLiveEntryBits (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveBits : Array (Array UInt64)) : Bool :=
  decide (0 < slice.size) && checkFnLiveBits fns fn slice liveBits &&
    checkEntryUninitBits fn liveBits

/-- Fast short-circuiting program-level liveness gate using packed `UInt64` bitsets,
certifying that every function passes `checkFnLiveEntryBits` (no uninitialized
`[arity .. numSlots)` slot read before def). -/
def checkProgLiveEntry (P : Prog) : Bool :=
  allBelow P.fns.size fun i =>
    match P.fns[i]? with
    | none => false
    | some fn =>
      let slice := extractSlice P.code fn
      let liveBits := computeLiveHintsBits P.fns fn slice
      checkFnLiveEntryBits P.fns fn slice liveBits

/-! ## 4. `Array (Array Bool)` Liveness Interface (Shared by `SlotAlloc` & Mid-Tier Passes) -/

/-- Query whether slot `s` is live at local offset `off`. -/
def liveAt (liveIn : Array (Array Bool)) (off : Nat) (s : Slot) : Bool :=
  (liveIn.getD off #[]).getD s.toNat false

/-- Query whether slot `s` is dead at local offset `off`. -/
def deadAt (liveIn : Array (Array Bool)) (off : Nat) (s : Slot) : Bool :=
  !(liveAt liveIn off s)

/-- Query whether slot `s` is dead at both branch fallthrough `o1` and target `o2`. -/
def deadBr (liveIn : Array (Array Bool)) (o1 o2 : Nat) (s : Slot) : Bool :=
  deadAt liveIn o1 s && deadAt liveIn o2 s

/-- Verify local backward-liveness consistency at local offset `k`. -/
def checkInstLive (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (k : Nat) : Bool :=
  let row := liveIn.getD k #[]
  let ins := slice.getD k .trap
  let ns := fn.numSlots.toNat
  row.size == ns &&
  forEachUse fns fn ins (fun u => row.getD u false) &&
  (instrSuccs fn.entry.toNat slice.size k ins).all fun s =>
    s < slice.size &&
    allBelow ns fun v =>
      if (liveIn.getD s #[]).getD v false && !(isDefSlot fns ins v) then
        row.getD v false
      else
        true

/-- Verify `liveIn` is a valid liveness assignment for `slice`. -/
def checkFnLive (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Bool :=
  liveIn.size == slice.size &&
  allBelow slice.size (checkInstLive fns fn slice liveIn)

/-- Verify that no uninitialized slot `v ∈ [fn.arity .. fn.numSlots)` is live at offset `0`. -/
def checkEntryUninit (fn : FnInfo) (liveIn : Array (Array Bool)) : Bool :=
  let row0 := liveIn.getD 0 #[]
  row0.size == fn.numSlots.toNat &&
    allBelow fn.numSlots.toNat fun v =>
      decide (v < fn.arity.toNat) || !(row0.getD v false)

/-- Verify both `checkFnLive` and `checkEntryUninit` for a non-empty function `slice`. -/
def checkFnLiveEntry (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Bool :=
  decide (0 < slice.size) && checkFnLive fns fn slice liveIn && checkEntryUninit fn liveIn

/-- Untrusted backward iterative liveness hint generator expanding `computeLiveHintsBits`
into `Array (Array Bool)` rows. -/
def computeLiveHints (fns : Array FnInfo) (fn : FnInfo)
    (slice : Array Instr) : Array (Array Bool) :=
  (computeLiveHintsBits fns fn slice).map (bitsToRow fn.numSlots.toNat)

/-! ## 5. Generic Target-Remapping Slice Emitter (`FnSliceBuild`, `emitAllSlices`) -/

/-- Per-function compiled slice ready for contiguous emission by `emitAllSlices`. -/
structure FnSliceBuild where
  fn : FnInfo
  newNumSlots : UInt16
  pre : Array Instr
  pcMap : Array Nat

/-- Total emitted instruction count of `builds[0 .. idx)`. -/
def prefixSliceSize (builds : Array FnSliceBuild) (idx : Nat) : Nat :=
  (builds.extract 0 idx).foldl (fun s b => s + b.pre.size) 0

/-- Emit target-remapped global bytecode and updated `FnInfo` table from per-function slices. -/
def emitAllSlices (fnNames : Array String) (builds : Array FnSliceBuild)
    (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo)
    (callTables : Array (Array UInt32) := #[]) : Prog :=
  if h : i < builds.size then
    let b := builds[i]
    let remapped := b.pre.map (remapInstr b.pcMap b.fn.entry.toNat newEntry)
    let fn' : FnInfo := {
      entry := UInt32.ofNat newEntry
      codeLen := UInt32.ofNat b.pre.size
      arity := b.fn.arity
      retCount := b.fn.retCount
      numSlots := b.newNumSlots
    }
    emitAllSlices fnNames builds (i + 1) (newEntry + b.pre.size)
      (codeAcc ++ remapped) (fnsAcc.push fn') callTables
  else
    { code := codeAcc, fns := fnsAcc, fnNames := fnNames, callTables := callTables }
  termination_by builds.size - i

end LeanQbe.T.FastInterp.RB64
