/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr

/-!
# FastInterp Bytecode Closure and Backward Liveness (`LeanQbe.T.FastInterp.FuseLive`)

Provides the M1-clean (`0` proof imports) function-closure predicates (`isTerm`, `fnClosed`,
`progClosed`), bounded quantifiers (`allBelow`, `rangeAll`, `inRange`), slice extraction
(`extractSlice`), instruction use/def/successor metadata (`forEachUse`, `isDefSlot`, `instrSuccs`),
untrusted backward liveness hint generators (`computeLiveHints`, `computeLiveHintsBits`), and
trusted Boolean liveness validators (`checkFnLive`, `checkFnLiveEntry`, `checkProgLiveEntry`)
shared by `Fuse`, `FuseAmode`, `SlotAlloc`, and all kernel recognizers.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

/-! ## 1. Function Closure & Bounded Quantifiers -/

/-- Instructions that never fall through sequentially to `pc + 1`. -/
def isTerm : Instr → Bool
  | .jmp _ | .ret _ | .trap => true
  | _ => false

/-- Check that `fn`'s last instruction is a terminator. -/
def fnClosed (code : Array Instr) (fn : FnInfo) : Bool :=
  match code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
  | some ins => isTerm ins
  | none => false

/-- Check that every function in `P` ends in a terminator. -/
def progClosed (P : Prog) : Bool :=
  P.fns.all (fnClosed P.code)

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

/-- Extract function body `[fn.entry, fn.entry + fn.codeLen)` as a local instruction array. -/
def extractSlice (code : Array Instr) (fn : FnInfo) : Array Instr :=
  (Array.range fn.codeLen.toNat).map fun k => code.getD (fn.entry.toNat + k) .trap

/-! ## 2. Liveness Metadata (`forEachUse`, `isDefSlot`, `instrSuccs`, `checkFnLive`) -/

/-- Apply `p` to every slot index read by `ins` inside `caller`. -/
def forEachUse (fns : Array FnInfo) (caller : FnInfo) (ins : Instr) (p : Nat → Bool) : Bool :=
  match ins with
  | .addM _ a b _ | .subM _ a b _ | .mulM _ a b _
  | .and _ a b | .or _ a b | .xor _ a b
  | .shlM _ a b _ _ | .lshr _ a b _ | .ashr _ a b _ _
  | .rotl _ a b _ _ | .rotr _ a b _ _ | .cmp _ _ a b _
  | .umulw _ _ a b _ _ | .smulw _ _ a b _ _ _
  | .udiv _ a b | .sdiv _ a b _ _ | .urem _ a b | .srem _ a b _ _
  | .udiv0 _ a b | .sdiv0 _ a b _ _
  | .st1 a b | .st2 a b | .st4 a b | .st8 a b
  | .ld4x _ a b _ _ | .ld1x _ a b _ _ | .ld8x _ a b _ _
  | .st8d a b _ | .st4d a b _ | .st1d a b _
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ =>
    p a.toNat && p b.toNat
  | .negM _ a _ | .notM _ a _ | .addI _ a _ _ | .subI _ a _ _ | .mulI _ a _ _
  | .andI _ a _ | .orI _ a _ | .xorI _ a _ | .shlI _ a _ _ | .lshrI _ a _
  | .ashrI _ a _ _ _ | .rotlI _ a _ _ _ | .rotrI _ a _ _ _ | .mov _ a
  | .cmpI _ _ a _ _ | .zext _ a | .sext _ a _ _ | .trunc _ a _
  | .clz _ a _ | .ctz _ a _ | .popcnt _ a | .bswap _ a _
  | .ld1 _ a _ | .ld2 _ a _ | .ld4 _ a _ | .ld8 _ a _ | .ldBool _ a
  | .ld8d _ a _ _ | .ld4d _ a _ _ | .ld1d _ a _ _
  | .jnz a _ | .jeqI a _ _ | .jneI a _ _
  | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    p a.toNat
  | .select _ c a b =>
    p c.toNat && p a.toNat && p b.toNat
  | .addc _ _ a b c _ _ | .subb _ _ a b c _
  | .st4x a b c _ | .st1x a b c _ | .st8x a b c _ =>
    p a.toNat && p b.toNat && p c.toNat
  | .movI _ _ | .stackAddr _ _ | .roAddr _ _ | .jmp _ | .trap =>
    true
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => rangeAll argBase.toNat callee.arity.toNat p
  | .callTable _ idxSlot argBase _ arity _ =>
    p idxSlot.toNat && rangeAll argBase.toNat arity.toNat p
  | .callInd ptrSlot argBase _ arity _ =>
    p ptrSlot.toNat && rangeAll argBase.toNat arity.toNat p
  | .ret resBase =>
    rangeAll resBase.toNat caller.retCount.toNat p

/-- Check whether slot index `v` is written by `ins`. -/
def isDefSlot (fns : Array FnInfo) (ins : Instr) (v : Nat) : Bool :=
  match ins with
  | .addM d .. | .subM d .. | .mulM d .. | .negM d .. | .and d .. | .or d .. | .xor d ..
  | .notM d .. | .shlM d .. | .lshr d .. | .ashr d .. | .rotl d .. | .rotr d ..
  | .addI d .. | .subI d .. | .mulI d .. | .andI d .. | .orI d .. | .xorI d ..
  | .shlI d .. | .lshrI d .. | .ashrI d .. | .rotlI d .. | .rotrI d ..
  | .mov d .. | .movI d .. | .cmp _ d .. | .cmpI _ d .. | .select d ..
  | .zext d .. | .sext d .. | .trunc d ..
  | .udiv d .. | .sdiv d .. | .urem d .. | .srem d .. | .udiv0 d .. | .sdiv0 d ..
  | .clz d .. | .ctz d .. | .popcnt d .. | .bswap d ..
  | .ld1 d .. | .ld2 d .. | .ld4 d .. | .ld8 d .. | .ldBool d ..
  | .ld4x d .. | .ld1x d .. | .ld8d d .. | .ld8x d .. | .ld4d d .. | .ld1d d ..
  | .incjlt d .. | .stackAddr d .. | .roAddr d .. =>
    v == d.toNat
  | .addc d0 d1 .. | .subb d0 d1 .. | .umulw d0 d1 .. | .smulw d0 d1 .. =>
    v == d0.toNat || v == d1.toNat
  | .call fnIdx _ retBase =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => inRange retBase.toNat callee.retCount.toNat v
  | .callTable _ _ _ retBase _ retCount =>
    inRange retBase.toNat retCount.toNat v
  | .callInd _ _ retBase _ retCount =>
    inRange retBase.toNat retCount.toNat v
  | .st1 .. | .st2 .. | .st4 .. | .st8 .. | .st4x .. | .st1x .. | .st8d ..
  | .st8x .. | .st4d .. | .st1d ..
  | .jmp _ | .jnz .. | .ret _ | .trap
  | .jeq .. | .jne .. | .jult .. | .juge ..
  | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. =>
    false

/-- Local successor offsets `[0, codeLen)` of instruction `ins` at local offset `k`. -/
def instrSuccs (entry codeLen k : Nat) (ins : Instr) : List Nat :=
  match ins with
  | .jmp tgt => [tgt.toNat - entry]
  | .jnz _ tgt | .jeq _ _ tgt | .jne _ _ tgt | .jult _ _ tgt | .juge _ _ tgt
  | .jeqI _ _ tgt | .jneI _ _ tgt | .jtst _ _ tgt | .jntst _ _ tgt
  | .jvgt _ _ tgt | .jvge _ _ tgt | .jsgt8 _ tgt | .jslt8 _ tgt
  | .incjlt _ _ tgt =>
    if k + 1 < codeLen then [k + 1, tgt.toNat - entry] else [tgt.toNat - entry]
  | .ret _ | .trap => []
  | _ => if k + 1 < codeLen then [k + 1] else []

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

/-- Verify that no uninitialized slot `v ∈ [fn.arity .. fn.numSlots)` is live at function entry
offset `0` in `liveIn` (hard soundness gate for unzeroed dirty pooled frames). -/
def checkEntryUninit (fn : FnInfo) (liveIn : Array (Array Bool)) : Bool :=
  let row0 := liveIn.getD 0 #[]
  row0.size == fn.numSlots.toNat &&
    allBelow fn.numSlots.toNat fun v =>
      decide (v < fn.arity.toNat) || !(row0.getD v false)

/-- Verify both local backward-liveness consistency (`checkFnLive`) and uninit-entry
`[fn.arity .. fn.numSlots)` gating (`checkEntryUninit`) for a non-empty function `slice`. -/
def checkFnLiveEntry (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Bool :=
  decide (0 < slice.size) && checkFnLive fns fn slice liveIn && checkEntryUninit fn liveIn

/-! ## 3. Untrusted Backward Liveness Hint Generator -/

/-- Set boolean bits for slots used by `ins` in `row`. -/
def addUseBits (fns : Array FnInfo) (caller : FnInfo) (ins : Instr)
    (row : Array Bool) : Array Bool :=
  let setBit (r : Array Bool) (s : Slot) := r.setIfInBounds s.toNat true
  let rec setRange (r : Array Bool) (base cnt : Nat) : Array Bool :=
    match cnt with
    | 0 => r
    | k + 1 => setRange (r.setIfInBounds base true) (base + 1) k
  match ins with
  | .addM _ a b _ | .subM _ a b _ | .mulM _ a b _
  | .and _ a b | .or _ a b | .xor _ a b
  | .shlM _ a b _ _ | .lshr _ a b _ | .ashr _ a b _ _
  | .rotl _ a b _ _ | .rotr _ a b _ _ | .cmp _ _ a b _
  | .umulw _ _ a b _ _ | .smulw _ _ a b _ _ _
  | .udiv _ a b | .sdiv _ a b _ _ | .urem _ a b | .srem _ a b _ _
  | .udiv0 _ a b | .sdiv0 _ a b _ _
  | .st1 a b | .st2 a b | .st4 a b | .st8 a b
  | .ld4x _ a b _ _ | .ld1x _ a b _ _ | .ld8x _ a b _ _
  | .st8d a b _ | .st4d a b _ | .st1d a b _
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ =>
    setBit (setBit row a) b
  | .negM _ a _ | .notM _ a _ | .addI _ a _ _ | .subI _ a _ _ | .mulI _ a _ _
  | .andI _ a _ | .orI _ a _ | .xorI _ a _ | .shlI _ a _ _ | .lshrI _ a _
  | .ashrI _ a _ _ _ | .rotlI _ a _ _ _ | .rotrI _ a _ _ _ | .mov _ a
  | .cmpI _ _ a _ _ | .zext _ a | .sext _ a _ _ | .trunc _ a _
  | .clz _ a _ | .ctz _ a _ | .popcnt _ a | .bswap _ a _
  | .ld1 _ a _ | .ld2 _ a _ | .ld4 _ a _ | .ld8 _ a _ | .ldBool _ a
  | .ld8d _ a _ _ | .ld4d _ a _ _ | .ld1d _ a _ _
  | .jnz a _ | .jeqI a _ _ | .jneI a _ _
  | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    setBit row a
  | .select _ c a b =>
    setBit (setBit (setBit row c) a) b
  | .addc _ _ a b c _ _ | .subb _ _ a b c _
  | .st4x a b c _ | .st1x a b c _ | .st8x a b c _ =>
    setBit (setBit (setBit row a) b) c
  | .movI _ _ | .stackAddr _ _ | .roAddr _ _ | .jmp _ | .trap =>
    row
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => row
    | some callee => setRange row argBase.toNat callee.arity.toNat
  | .callTable _ idxSlot argBase _ arity _ =>
    setRange (setBit row idxSlot) argBase.toNat arity.toNat
  | .callInd ptrSlot argBase _ arity _ =>
    setRange (setBit row ptrSlot) argBase.toNat arity.toNat
  | .ret resBase =>
    setRange row resBase.toNat caller.retCount.toNat

/-- Single backward dataflow sweep updating `liveIn`. -/
def sweepLiveBack (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Array (Array Bool) × Bool :=
  let ns := fn.numSlots.toNat
  let rec loop (rem : Nat) (cur : Array (Array Bool)) (chg : Bool) :
      Array (Array Bool) × Bool :=
    match rem with
    | 0 => (cur, chg)
    | k + 1 =>
      let ins := slice.getD k .trap
      let oldRow := cur.getD k #[]
      let succs := instrSuccs fn.entry.toNat slice.size k ins
      let baseRow := addUseBits fns fn ins oldRow
      let newRow := (Array.range ns).map fun v =>
        if baseRow.getD v false then true
        else if isDefSlot fns ins v then false
        else succs.any fun s => (cur.getD s #[]).getD v false
      let chg' := chg || (newRow != oldRow)
      loop k (cur.setIfInBounds k newRow) chg'
  loop slice.size liveIn false

/-- Untrusted backward iterative liveness hint generator (bounded by `slice.size + 2`). -/
def computeLiveHints (fns : Array FnInfo) (fn : FnInfo)
    (slice : Array Instr) : Array (Array Bool) :=
  let init := Array.replicate slice.size (Array.replicate fn.numSlots.toNat false)
  let rec iter (fuel : Nat) (cur : Array (Array Bool)) : Array (Array Bool) :=
    match fuel with
    | 0 => cur
    | n + 1 =>
      let (nxt, chg) := sweepLiveBack fns fn slice cur
      if chg then iter n nxt else nxt
  iter (slice.size + 2) init

/-- Compute per-function liveness hint tables for every function in `P`. -/
def computeProgLiveHints (P : Prog) : Array (Array (Array Bool)) :=
  P.fns.map fun fn => computeLiveHints P.fns fn (extractSlice P.code fn)

/-- Validate precomputed per-function liveness tables across all functions in `P`, enforcing
both `checkFnLive` and uninit-entry `[arity .. numSlots)` gating (`checkEntryUninit`). -/
def checkProgLiveTables (P : Prog) (tables : Array (Array (Array Bool))) : Bool :=
  tables.size == P.fns.size &&
    allBelow P.fns.size fun i =>
      match P.fns[i]?, tables[i]? with
      | some fn, some liveIn =>
        let slice := extractSlice P.code fn
        checkFnLiveEntry P.fns fn slice liveIn
      | _, _ => false

/-- Check that every function in `P` passes `checkFnLiveEntry` using `computeLiveHints`
(boxed `Array Bool` specification version). -/
def checkProgLiveEntrySlow (P : Prog) : Bool :=
  checkProgLiveTables P (computeProgLiveHints P)

/-! ### 3b. Packed `UInt64`-Bitset Liveness Gate (`checkProgLiveEntry`) -/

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

/-- Expand a packed `Array UInt64` row into an `ns`-element `Array Bool` (spec projection). -/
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
  match ins with
  | .addM _ a b _ | .subM _ a b _ | .mulM _ a b _
  | .and _ a b | .or _ a b | .xor _ a b
  | .shlM _ a b _ _ | .lshr _ a b _ | .ashr _ a b _ _
  | .rotl _ a b _ _ | .rotr _ a b _ _ | .cmp _ _ a b _
  | .umulw _ _ a b _ _ | .smulw _ _ a b _ _ _
  | .udiv _ a b | .sdiv _ a b _ _ | .urem _ a b | .srem _ a b _ _
  | .udiv0 _ a b | .sdiv0 _ a b _ _
  | .st1 a b | .st2 a b | .st4 a b | .st8 a b
  | .ld4x _ a b _ _ | .ld1x _ a b _ _ | .ld8x _ a b _ _
  | .st8d a b _ | .st4d a b _ | .st1d a b _
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ =>
    liveBitSet (liveBitSet row a.toNat) b.toNat
  | .negM _ a _ | .notM _ a _ | .addI _ a _ _ | .subI _ a _ _ | .mulI _ a _ _
  | .andI _ a _ | .orI _ a _ | .xorI _ a _ | .shlI _ a _ _ | .lshrI _ a _
  | .ashrI _ a _ _ _ | .rotlI _ a _ _ _ | .rotrI _ a _ _ _ | .mov _ a
  | .cmpI _ _ a _ _ | .zext _ a | .sext _ a _ _ | .trunc _ a _
  | .clz _ a _ | .ctz _ a _ | .popcnt _ a | .bswap _ a _
  | .ld1 _ a _ | .ld2 _ a _ | .ld4 _ a _ | .ld8 _ a _ | .ldBool _ a
  | .ld8d _ a _ _ | .ld4d _ a _ _ | .ld1d _ a _ _
  | .jnz a _ | .jeqI a _ _ | .jneI a _ _
  | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    liveBitSet row a.toNat
  | .select _ c a b =>
    liveBitSet (liveBitSet (liveBitSet row c.toNat) a.toNat) b.toNat
  | .addc _ _ a b c _ _ | .subb _ _ a b c _
  | .st4x a b c _ | .st1x a b c _ | .st8x a b c _ =>
    liveBitSet (liveBitSet (liveBitSet row a.toNat) b.toNat) c.toNat
  | .movI _ _ | .stackAddr _ _ | .roAddr _ _ | .jmp _ | .trap =>
    row
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => row
    | some callee => liveBitSetRange row argBase.toNat callee.arity.toNat
  | .callTable _ idxSlot argBase _ arity _ =>
    liveBitSetRange (liveBitSet row idxSlot.toNat) argBase.toNat arity.toNat
  | .callInd ptrSlot argBase _ arity _ =>
    liveBitSetRange (liveBitSet row ptrSlot.toNat) argBase.toNat arity.toNat
  | .ret resBase =>
    liveBitSetRange row resBase.toNat caller.retCount.toNat

/-- Clear bits for all slots written by `ins` in packed bitset `row`. -/
def clearDefWordBits (fns : Array FnInfo) (ins : Instr)
    (row : Array UInt64) : Array UInt64 :=
  match ins with
  | .addM d .. | .subM d .. | .mulM d .. | .negM d .. | .and d .. | .or d .. | .xor d ..
  | .notM d .. | .shlM d .. | .lshr d .. | .ashr d .. | .rotl d .. | .rotr d ..
  | .addI d .. | .subI d .. | .mulI d .. | .andI d .. | .orI d .. | .xorI d ..
  | .shlI d .. | .lshrI d .. | .ashrI d .. | .rotlI d .. | .rotrI d ..
  | .mov d .. | .movI d .. | .cmp _ d .. | .cmpI _ d .. | .select d ..
  | .zext d .. | .sext d .. | .trunc d ..
  | .udiv d .. | .sdiv d .. | .urem d .. | .srem d .. | .udiv0 d .. | .sdiv0 d ..
  | .clz d .. | .ctz d .. | .popcnt d .. | .bswap d ..
  | .ld1 d .. | .ld2 d .. | .ld4 d .. | .ld8 d .. | .ldBool d ..
  | .ld4x d .. | .ld1x d .. | .ld8d d .. | .ld8x d .. | .ld4d d .. | .ld1d d ..
  | .incjlt d .. | .stackAddr d .. | .roAddr d .. =>
    liveBitClear row d.toNat
  | .addc d0 d1 .. | .subb d0 d1 .. | .umulw d0 d1 .. | .smulw d0 d1 .. =>
    liveBitClear (liveBitClear row d0.toNat) d1.toNat
  | .call fnIdx _ retBase =>
    match fns[fnIdx.toNat]? with
    | none => row
    | some callee => liveBitClearRange row retBase.toNat callee.retCount.toNat
  | .callTable _ _ _ retBase _ retCount =>
    liveBitClearRange row retBase.toNat retCount.toNat
  | .callInd _ _ retBase _ retCount =>
    liveBitClearRange row retBase.toNat retCount.toNat
  | .st1 .. | .st2 .. | .st4 .. | .st8 .. | .st4x .. | .st1x .. | .st8d ..
  | .st8x .. | .st4d .. | .st1d ..
  | .jmp _ | .jnz .. | .ret _ | .trap
  | .jeq .. | .jne .. | .jult .. | .juge ..
  | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. =>
    row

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
certifying that every function passes `checkFnLiveEntry` (no uninitialized `[arity .. numSlots)`
slot read before def). -/
def checkProgLiveEntry (P : Prog) : Bool :=
  allBelow P.fns.size fun i =>
    match P.fns[i]? with
    | none => false
    | some fn =>
      let slice := extractSlice P.code fn
      let liveBits := computeLiveHintsBits P.fns fn slice
      checkFnLiveEntryBits P.fns fn slice liveBits

/-- Extract the branch target `UInt32` of `ins`, if `ins` is a jump or conditional branch. -/
def instrTgt? : Instr → Option UInt32
  | .jmp tgt | .jnz _ tgt | .jeq _ _ tgt | .jne _ _ tgt | .jult _ _ tgt | .juge _ _ tgt
  | .jeqI _ _ tgt | .jneI _ _ tgt | .jtst _ _ tgt | .jntst _ _ tgt
  | .jvgt _ _ tgt | .jvge _ _ tgt | .jsgt8 _ tgt | .jslt8 _ tgt
  | .incjlt _ _ tgt => some tgt
  | _ => none

/-- Remap a branch/jump instruction's target PC via `pcMap`. -/
def remapInstr (pcMap : Array Nat) (entry newEntry : Nat) (ins : Instr) : Instr :=
  let mapTgt (tgt : UInt32) : UInt32 :=
    UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)
  match ins with
  | .jmp tgt => .jmp (mapTgt tgt)
  | .jnz c tgt => .jnz c (mapTgt tgt)
  | .jeq a b tgt => .jeq a b (mapTgt tgt)
  | .jne a b tgt => .jne a b (mapTgt tgt)
  | .jult a b tgt => .jult a b (mapTgt tgt)
  | .juge a b tgt => .juge a b (mapTgt tgt)
  | .jeqI a imm tgt => .jeqI a imm (mapTgt tgt)
  | .jneI a imm tgt => .jneI a imm (mapTgt tgt)
  | .jtst a imm tgt => .jtst a imm (mapTgt tgt)
  | .jntst a imm tgt => .jntst a imm (mapTgt tgt)
  | .jvgt b i tgt => .jvgt b i (mapTgt tgt)
  | .jvge b i tgt => .jvge b i (mapTgt tgt)
  | .jsgt8 a tgt => .jsgt8 a (mapTgt tgt)
  | .jslt8 a tgt => .jslt8 a (mapTgt tgt)
  | .incjlt i lim tgt => .incjlt i lim (mapTgt tgt)
  | other => other

/-- Mark local offsets in `slice` that are branch/jump targets. -/
def computeTargets (entry : Nat) (slice : Array Instr) : Array Bool :=
  slice.foldl (init := Array.replicate slice.size false) fun arr ins =>
    match instrTgt? ins with
    | none => arr
    | some tgt => arr.setIfInBounds (tgt.toNat - entry) true

end LeanQbe.T.FastInterp
