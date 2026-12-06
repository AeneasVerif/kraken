/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr

/-!
# Verified Post-Compile Superinstruction Fusion (`LeanQbe.T.FastInterp.Fuse`)

Implements `fuse : Prog → Prog`, a post-compile bytecode peephole pass replacing dead-temp
instruction sequences within single basic blocks by scalar superinstructions (`ld4x`, `st4x`,
`ld1x`, `st1x`, `ld8d`, `st8d`, `jeq`, `jne`, `jult`, `juge`, `jeqI`, `jneI`, `jtst`, `jntst`,
`jvgt`, `jvge`, `jsgt8`, `jslt8`, `incjlt`).

Architecture:
* Completely decoupled from `Compile.lean` and `CodeLemmas.lean` (zero edits needed).
* Untrusted backward dataflow hint generator (`computeLiveHints`) + trusted local Boolean
  validator (`checkFnLive`), eliminating fixpoint soundness proofs.
* Untrusted greedy single-pass peephole scanner (`scanLoop`) + trusted Boolean chunk/target
  validator (`verifyScan`) sharing the exact same `tryMatch` pattern matcher.
* If `P` fails `wf`/`progClosed`/validation or zero fusions apply, returns `P` unchanged.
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
  | .ld4x _ a b _ _ | .ld1x _ a b _ _ | .st8d a b _
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ =>
    p a.toNat && p b.toNat
  | .negM _ a _ | .notM _ a _ | .addI _ a _ _ | .subI _ a _ _ | .mulI _ a _ _
  | .andI _ a _ | .orI _ a _ | .xorI _ a _ | .shlI _ a _ _ | .lshrI _ a _
  | .ashrI _ a _ _ _ | .rotlI _ a _ _ _ | .rotrI _ a _ _ _ | .mov _ a
  | .cmpI _ _ a _ _ | .zext _ a | .sext _ a _ _ | .trunc _ a _
  | .clz _ a _ | .ctz _ a _ | .popcnt _ a | .bswap _ a _
  | .ld1 _ a _ | .ld2 _ a _ | .ld4 _ a _ | .ld8 _ a _ | .ldBool _ a
  | .ld8d _ a _ _ | .jnz a _ | .jeqI a _ _ | .jneI a _ _
  | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    p a.toNat
  | .select _ c a b =>
    p c.toNat && p a.toNat && p b.toNat
  | .addc _ _ a b c _ _ | .subb _ _ a b c _
  | .st4x a b c _ | .st1x a b c _ =>
    p a.toNat && p b.toNat && p c.toNat
  | .movI _ _ | .jmp _ | .trap =>
    true
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => rangeAll argBase.toNat callee.arity.toNat p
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
  | .ld4x d .. | .ld1x d .. | .ld8d d .. | .incjlt d .. =>
    v == d.toNat
  | .addc d0 d1 .. | .subb d0 d1 .. | .umulw d0 d1 .. | .smulw d0 d1 .. =>
    v == d0.toNat || v == d1.toNat
  | .call fnIdx _ retBase =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => inRange retBase.toNat callee.retCount.toNat v
  | .st1 .. | .st2 .. | .st4 .. | .st8 .. | .st4x .. | .st1x .. | .st8d ..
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
  | .ld4x _ a b _ _ | .ld1x _ a b _ _ | .st8d a b _
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ =>
    setBit (setBit row a) b
  | .negM _ a _ | .notM _ a _ | .addI _ a _ _ | .subI _ a _ _ | .mulI _ a _ _
  | .andI _ a _ | .orI _ a _ | .xorI _ a _ | .shlI _ a _ _ | .lshrI _ a _
  | .ashrI _ a _ _ _ | .rotlI _ a _ _ _ | .rotrI _ a _ _ _ | .mov _ a
  | .cmpI _ _ a _ _ | .zext _ a | .sext _ a _ _ | .trunc _ a _
  | .clz _ a _ | .ctz _ a _ | .popcnt _ a | .bswap _ a _
  | .ld1 _ a _ | .ld2 _ a _ | .ld4 _ a _ | .ld8 _ a _ | .ldBool _ a
  | .ld8d _ a _ _ | .jnz a _ | .jeqI a _ _ | .jneI a _ _
  | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    setBit row a
  | .select _ c a b =>
    setBit (setBit (setBit row c) a) b
  | .addc _ _ a b c _ _ | .subb _ _ a b c _
  | .st4x a b c _ | .st1x a b c _ =>
    setBit (setBit (setBit row a) b) c
  | .movI _ _ | .jmp _ | .trap =>
    row
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => row
    | some callee => setRange row argBase.toNat callee.arity.toNat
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
  | .ld4x _ a b _ _ | .ld1x _ a b _ _ | .st8d a b _
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ =>
    liveBitSet (liveBitSet row a.toNat) b.toNat
  | .negM _ a _ | .notM _ a _ | .addI _ a _ _ | .subI _ a _ _ | .mulI _ a _ _
  | .andI _ a _ | .orI _ a _ | .xorI _ a _ | .shlI _ a _ _ | .lshrI _ a _
  | .ashrI _ a _ _ _ | .rotlI _ a _ _ _ | .rotrI _ a _ _ _ | .mov _ a
  | .cmpI _ _ a _ _ | .zext _ a | .sext _ a _ _ | .trunc _ a _
  | .clz _ a _ | .ctz _ a _ | .popcnt _ a | .bswap _ a _
  | .ld1 _ a _ | .ld2 _ a _ | .ld4 _ a _ | .ld8 _ a _ | .ldBool _ a
  | .ld8d _ a _ _ | .jnz a _ | .jeqI a _ _ | .jneI a _ _
  | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    liveBitSet row a.toNat
  | .select _ c a b =>
    liveBitSet (liveBitSet (liveBitSet row c.toNat) a.toNat) b.toNat
  | .addc _ _ a b c _ _ | .subb _ _ a b c _
  | .st4x a b c _ | .st1x a b c _ =>
    liveBitSet (liveBitSet (liveBitSet row a.toNat) b.toNat) c.toNat
  | .movI _ _ | .jmp _ | .trap =>
    row
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => row
    | some callee => liveBitSetRange row argBase.toNat callee.arity.toNat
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
  | .ld4x d .. | .ld1x d .. | .ld8d d .. | .incjlt d .. =>
    liveBitClear row d.toNat
  | .addc d0 d1 .. | .subb d0 d1 .. | .umulw d0 d1 .. | .smulw d0 d1 .. =>
    liveBitClear (liveBitClear row d0.toNat) d1.toNat
  | .call fnIdx _ retBase =>
    match fns[fnIdx.toNat]? with
    | none => row
    | some callee => liveBitClearRange row retBase.toNat callee.retCount.toNat
  | .st1 .. | .st2 .. | .st4 .. | .st8 .. | .st4x .. | .st1x .. | .st8d ..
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

/-! ## 4. Shared Peephole Pattern Matcher (`tryMatch`) -/

/-- Full 64-bit mask `-1#64`. -/
def fullMask64 : UInt64 := 0xffffffffffffffff

/-- Resolve commutative `addM p a1 a2 (-1)` when one operand equals `t`. -/
def matchAddComm (a1 a2 t : Slot) : Option Slot :=
  if a2 == t then some a1 else if a1 == t then some a2 else none

/-- Match a single-register zero/nonzero branch, returning `(slot, branchOnNonzero, target)`. -/
def matchZeroBr? : Instr → Option (Slot × Bool × UInt32)
  | .jnz c tgt => some (c, true, tgt)
  | .jneI c 0 tgt => some (c, true, tgt)
  | .jeqI c 0 tgt => some (c, false, tgt)
  | _ => none

/-- Match 4-instruction body (assumes `k + 4 < slice.size`). -/
def tryMatch4Body (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option Instr :=
  match slice[k]!, slice[k + 1]!, slice[k + 2]!, slice[k + 3]! with
  | .addI u i imm m0, .shlI t u' 2 m1, .addM p a1 a2 m2, .ld4 d p' m =>
    if u' == u && p' == p && m0 == fullMask64 && m1 == fullMask64 && m2 == fullMask64 then
      match matchAddComm a1 a2 t with
      | some b =>
        if u != b && t != b &&
            (u == d || deadAt liveIn (k + 4) u) &&
            (t == d || deadAt liveIn (k + 4) t) &&
            (p == d || deadAt liveIn (k + 4) p) then
          some (.ld4x d b i (imm <<< 2) m)
        else none
      | none => none
    else none
  | .addI u i imm m0, .shlI t u' 2 m1, .addM p a1 a2 m2, .st4 v p' =>
    if u' == u && p' == p && m0 == fullMask64 && m1 == fullMask64 && m2 == fullMask64 then
      match matchAddComm a1 a2 t with
      | some b =>
        if u != b && u != v && t != b && t != v && p != v &&
            deadAt liveIn (k + 4) u && deadAt liveIn (k + 4) t &&
            deadAt liveIn (k + 4) p then
          some (.st4x v b i (imm <<< 2))
        else none
      | none => none
    else none
  | .addM p b i m0, .ld1 v p' m1, .cmpI o c v' imm 56, .jnz c' tgt =>
    if p' == p && v' == v && c' == c && m0 == fullMask64 &&
        (m1 &&& 0xff) == 0xff &&
        ((imm == 0 && (o == 8 || o == 9)) || (o == 9 && imm == 1)) then
      let tgtOff := tgt.toNat - entry
      if deadBr liveIn (k + 4) tgtOff p &&
          deadBr liveIn (k + 4) tgtOff v &&
          deadBr liveIn (k + 4) tgtOff c then
        some (if o == 8 || imm == 1 then .jvgt b i tgt else .jvge b i tgt)
      else none
    else none
  | _, _, _, _ => none

/-- Match 4-instruction superinstructions (`ld4x`, `st4x`, `jvgt`, `jvge`). -/
def tryMatch4 (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option (Nat × Instr) :=
  if k + 4 < slice.size then (tryMatch4Body slice liveIn entry k).map (4, ·) else none

/-- Match 3-instruction body (assumes `k + 3 < slice.size`). -/
def tryMatch3Body (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option Instr :=
  match slice[k]!, slice[k + 1]!, slice[k + 2]! with
  | .shlI t i 2 m1, .addM p a1 a2 m2, .ld4 d p' m =>
    if p' == p && m1 == fullMask64 && m2 == fullMask64 then
      match matchAddComm a1 a2 t with
      | some b =>
        if t != b &&
            (t == d || deadAt liveIn (k + 3) t) &&
            (p == d || deadAt liveIn (k + 3) p) then
          some (.ld4x d b i 0 m)
        else none
      | none => none
    else none
  | .shlI t i 2 m1, .addM p a1 a2 m2, .st4 v p' =>
    if p' == p && m1 == fullMask64 && m2 == fullMask64 then
      match matchAddComm a1 a2 t with
      | some b =>
        if t != b && t != v && p != v &&
            deadAt liveIn (k + 3) t && deadAt liveIn (k + 3) p then
          some (.st4x v b i 0)
        else none
      | none => none
    else none
  | .addI u i imm m0, .addM p a1 a2 m1, .ld1 d p' m =>
    if p' == p && m0 == fullMask64 && m1 == fullMask64 then
      match matchAddComm a1 a2 u with
      | some b =>
        if u != b &&
            (u == d || deadAt liveIn (k + 3) u) &&
            (p == d || deadAt liveIn (k + 3) p) then
          some (.ld1x d b i imm m)
        else none
      | none => none
    else none
  | .addI u i imm m0, .addM p a1 a2 m1, .st1 v p' =>
    if p' == p && m0 == fullMask64 && m1 == fullMask64 then
      match matchAddComm a1 a2 u with
      | some b =>
        if u != b && u != v && p != v &&
            deadAt liveIn (k + 3) u && deadAt liveIn (k + 3) p then
          some (.st1x v b i imm)
        else none
      | none => none
    else none
  | .andI t a imm, .cmpI o c t' imm0 _, br =>
    if imm0 == 0 then
      match matchZeroBr? br with
      | some (c', pos, tgt) =>
        if t' == t && c' == c && (o == 1 || o == 0) then
          let tgtOff := tgt.toNat - entry
          if deadBr liveIn (k + 3) tgtOff t && deadBr liveIn (k + 3) tgtOff c then
            some (if pos == (o == 1) then .jtst a imm tgt else .jntst a imm tgt)
          else none
        else none
      | none => none
    else none
  | .addI i i' imm m0, .cmp o c a b _, br =>
    if imm == 1 then
      match matchZeroBr? br with
      | some (c', pos, tgt) =>
        if i' == i && m0 == fullMask64 && c' == c && c != i then
          let lim? :=
            if pos then
              if o == 2 && a == i then some b
              else if o == 4 && b == i then some a
              else none
            else
              if o == 5 && a == i then some b
              else if o == 3 && b == i then some a
              else none
          match lim? with
          | some lim =>
            if deadBr liveIn (k + 3) (tgt.toNat - entry) c then
              some (.incjlt i lim tgt)
            else none
          | none => none
        else none
      | none => none
    else none
  | _, _, _ => none

/-- Match 3-instruction superinstructions (`ld4x`, `st4x`, `ld1x`, `st1x`, `jtst`, `jntst`,
`incjlt`). -/
def tryMatch3 (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option (Nat × Instr) :=
  if k + 3 < slice.size then (tryMatch3Body slice liveIn entry k).map (3, ·) else none

/-- Match 2-instruction body (assumes `k + 2 < slice.size`). -/
def tryMatch2Body (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option Instr :=
  match slice[k]!, slice[k + 1]! with
  | .addM p b i m0, .ld1 d p' m =>
    if p' == p && m0 == fullMask64 && (p == d || deadAt liveIn (k + 2) p) then
      some (.ld1x d b i 0 m)
    else none
  | .addM p b i m0, .st1 v p' =>
    if p' == p && m0 == fullMask64 && p != v && deadAt liveIn (k + 2) p then
      some (.st1x v b i 0)
    else none
  | .addI p b disp m0, .ld8 d p' m =>
    if p' == p && m0 == fullMask64 && (p == d || deadAt liveIn (k + 2) p) then
      some (.ld8d d b disp m)
    else none
  | .addI p b disp m0, .st8 v p' =>
    if p' == p && m0 == fullMask64 && p != v && deadAt liveIn (k + 2) p then
      some (.st8d v b disp)
    else none
  | .andI t a imm, br =>
    match matchZeroBr? br with
    | some (t', pos, tgt) =>
      if t' == t && deadBr liveIn (k + 2) (tgt.toNat - entry) t then
        some (if pos then .jtst a imm tgt else .jntst a imm tgt)
      else none
    | none => none
  | .cmp o c a b _, br =>
    match matchZeroBr? br with
    | some (c', pos, tgt) =>
      if c' == c && deadBr liveIn (k + 2) (tgt.toNat - entry) c then
        if pos then
          match o with
          | 0 => some (.jeq a b tgt)
          | 1 => some (.jne a b tgt)
          | 2 => some (.jult a b tgt)
          | 3 => some (.juge b a tgt)
          | 4 => some (.jult b a tgt)
          | 5 => some (.juge a b tgt)
          | _ => none
        else
          match o with
          | 0 => some (.jne a b tgt)
          | 1 => some (.jeq a b tgt)
          | 2 => some (.juge a b tgt)
          | 3 => some (.jult b a tgt)
          | 4 => some (.juge b a tgt)
          | 5 => some (.jult a b tgt)
          | _ => none
      else none
    | none => none
  | .cmpI o c a imm sh, br =>
    match matchZeroBr? br with
    | some (c', pos, tgt) =>
      if c' == c && deadBr liveIn (k + 2) (tgt.toNat - entry) c then
        if pos then
          if o == 0 then some (.jeqI a imm tgt)
          else if o == 1 then some (.jneI a imm tgt)
          else if o == 3 && imm == 0 then some (.jeqI a 0 tgt)
          else if o == 4 && imm == 0 then some (.jneI a 0 tgt)
          else if ((o == 8 && imm == 0) || (o == 9 && imm == 1)) && sh == 56 then
            some (.jsgt8 a tgt)
          else if o == 6 && imm == 0 && sh == 56 then some (.jslt8 a tgt)
          else none
        else
          if o == 0 then some (.jneI a imm tgt)
          else if o == 1 then some (.jeqI a imm tgt)
          else if o == 3 && imm == 0 then some (.jneI a 0 tgt)
          else if o == 4 && imm == 0 then some (.jeqI a 0 tgt)
          else none
      else none
    | none => none
  | _, _ => none

/-- Match 2-instruction superinstructions (`ld1x`, `st1x`, `ld8d`, `st8d`, `jtst`, `jeq`, `jne`,
`jult`, `juge`, `jeqI`, `jneI`, `jsgt8`, `jslt8`). -/
def tryMatch2 (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option (Nat × Instr) :=
  if k + 2 < slice.size then (tryMatch2Body slice liveIn entry k).map (2, ·) else none

/-- Try matching a multi-instruction superinstruction at local offset `k`. -/
def tryMatch (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option (Nat × Instr) :=
  match tryMatch4 slice liveIn entry k with
  | some r => some r
  | none =>
    match tryMatch3 slice liveIn entry k with
    | some r => some r
    | none => tryMatch2 slice liveIn entry k

/-! ## 5. Target Remapping, Scanner, Validator, and Top-Level `fuse` -/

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

/-- Check that none of `k + 1 .. k + len - 1` is a branch target. -/
def noInteriorTargets (targets : Array Bool) (k len : Nat) : Bool :=
  match len with
  | 0 | 1 => true
  | 2 => !(targets.getD (k + 1) true)
  | 3 => !(targets.getD (k + 1) true) && !(targets.getD (k + 2) true)
  | _ => !(targets.getD (k + 1) true) && !(targets.getD (k + 2) true) &&
    !(targets.getD (k + 3) true)

/-- Result of scanning and fusing a single function body (pre-target-remap). -/
structure FusedSlice where
  pre : Array Instr
  pcMap : Array Nat
  bounds : Array Bool
  didFuse : Bool

/-- Greedy peephole scanner across `slice`, preserving all branch targets. -/
def scanSlice (targets : Array Bool) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (entry : Nat) : FusedSlice :=
  let rec loop (k : Nat) (pre : Array Instr) (pcMap : Array Nat) (bounds : Array Bool)
      (didFuse : Bool) : FusedSlice :=
    if h : k < slice.size then
      let pcMap' := pcMap.setIfInBounds k pre.size
      let bounds' := bounds.setIfInBounds k true
      match tryMatch slice liveIn entry k with
      | some (len, fused) =>
        if hlen : 1 < len && k + len < slice.size && noInteriorTargets targets k len then
          have : 1 < len := by simp_all
          loop (k + len) (pre.push fused) pcMap' bounds' true
        else
          loop (k + 1) (pre.push slice[k]) pcMap' bounds' didFuse
      | none =>
        loop (k + 1) (pre.push slice[k]) pcMap' bounds' didFuse
    else
      ⟨pre, pcMap, bounds, didFuse⟩
    termination_by slice.size - k
    decreasing_by all_goals omega
  loop 0 #[] (Array.replicate slice.size 0) (Array.replicate slice.size false) false

/-- Trusted Boolean validator for a scanned function slice `(pre, pcMap, bounds)`.
Guarantees boundary closure, valid `pcMap` indexing, chunk soundness via `tryMatch`, and `wf`. -/
def verifyScan (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (pre : Array Instr) (pcMap : Array Nat)
    (bounds : Array Bool) : Bool :=
  let n := slice.size
  let entry := fn.entry.toNat
  0 < n &&
  0 < pre.size &&
  bounds.size == n &&
  pcMap.size == n &&
  bounds.getD 0 false &&
  pcMap.getD 0 0 == 0 &&
  isTerm (pre.getD (pre.size - 1) .trap) &&
  allBelow pre.size (fun j =>
    let ins := pre.getD j .trap
    ins.wf fns fn &&
    match instrTgt? ins with
    | none => true
    | some tgt =>
      entry ≤ tgt.toNat &&
      let off := tgt.toNat - entry
      off < n && bounds.getD off false) &&
  allBelow n fun k =>
    if !(bounds.getD k false) then true
    else
      let j := pcMap.getD k 0
      match pre[j]? with
      | none => false
      | some ins =>
        let len? :=
          if ins == slice.getD k .trap then some 1
          else match tryMatch slice liveIn entry k with
            | some (len, fused) => if ins == fused then some len else none
            | none => none
        match len? with
        | none => false
        | some len =>
          0 < len &&
          k + len ≤ n &&
          (if k + len < n then
            bounds.getD (k + len) false && pcMap.getD (k + len) 0 == j + 1
          else isTerm ins) &&
          match instrTgt? ins with
          | none => true
          | some tgt =>
            entry ≤ tgt.toNat &&
            let off := tgt.toNat - entry
            off < n && bounds.getD off false

/-- Per-function validated fusion intermediate before global code-array concatenation. -/
structure FnBuild where
  fn : FnInfo
  slice : Array Instr
  liveIn : Array (Array Bool)
  pre : Array Instr
  pcMap : Array Nat
  bounds : Array Bool

/-- Process all functions in `P`, returning `none` if any invariant fails or no fusion occurs. -/
def buildAllFns (P : Prog) (i : Nat) (acc : Array FnBuild) (tot : Nat)
    (anyFused : Bool) : Option (Array FnBuild × Nat) :=
  if h : i < P.fns.size then
    let fn := P.fns[i]
    let slice := extractSlice P.code fn
    let liveIn := computeLiveHints P.fns fn slice
    if !(checkFnLive P.fns fn slice liveIn) then none
    else
      let targets := computeTargets fn.entry.toNat slice
      let fs := scanSlice targets slice liveIn fn.entry.toNat
      if !(verifyScan P.fns fn slice liveIn fs.pre fs.pcMap fs.bounds) then none
      else
        buildAllFns P (i + 1)
          (acc.push ⟨fn, slice, liveIn, fs.pre, fs.pcMap, fs.bounds⟩)
          (tot + fs.pre.size) (anyFused || fs.didFuse)
  else
    if anyFused && tot < 2 ^ 32 then some (acc, tot) else none
  termination_by P.fns.size - i

/-- Emit remapped global bytecode and updated `FnInfo` table from validated `builds`. -/
def emitAllFns (fnNames : Array String) (builds : Array FnBuild) (i newEntry : Nat)
    (codeAcc : Array Instr) (fnsAcc : Array FnInfo) : Prog :=
  if h : i < builds.size then
    let b := builds[i]
    let remapped := b.pre.map (remapInstr b.pcMap b.fn.entry.toNat newEntry)
    let fn' : FnInfo := {
      entry := UInt32.ofNat newEntry
      codeLen := UInt32.ofNat b.pre.size
      arity := b.fn.arity
      retCount := b.fn.retCount
      numSlots := b.fn.numSlots
    }
    emitAllFns fnNames builds (i + 1) (newEntry + b.pre.size)
      (codeAcc ++ remapped) (fnsAcc.push fn')
  else
    { code := codeAcc, fns := fnsAcc, fnNames := fnNames }
  termination_by builds.size - i

/-- Core post-compile verified superinstruction fusion pass (prior to `cleanProgJmps`).
Returns `P` unchanged when `P` is not well-formed/closed, validation fails, or no fusion fires. -/
def fuseCore (P : Prog) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else
    match buildAllFns P 0 #[] 0 false with
    | none => P
    | some (builds, _) => emitAllFns P.fnNames builds 0 0 #[] #[]

/-- Set the local/branch target PC of any jump or branch instruction `ins`. -/
def jmpSetTgt (ins : Instr) (tgt : UInt32) : Instr :=
  match ins with
  | .jmp _ => .jmp tgt
  | .jnz c _ => .jnz c tgt
  | .jeq a b _ => .jeq a b tgt
  | .jne a b _ => .jne a b tgt
  | .jult a b _ => .jult a b tgt
  | .juge a b _ => .juge a b tgt
  | .jeqI a imm _ => .jeqI a imm tgt
  | .jneI a imm _ => .jneI a imm tgt
  | .jtst a imm _ => .jtst a imm tgt
  | .jntst a imm _ => .jntst a imm tgt
  | .jvgt b i _ => .jvgt b i tgt
  | .jvge b i _ => .jvge b i tgt
  | .jsgt8 a _ => .jsgt8 a tgt
  | .jslt8 a _ => .jslt8 a tgt
  | .incjlt i lim _ => .incjlt i lim tgt
  | _ => ins

/-- Return `true` iff `ins` is an unconditional `.jmp`. -/
def isUncondJmp : Instr → Bool
  | .jmp _ => true
  | _ => false

/-- Return `true` iff `ins` is any conditional branch instruction. -/
def isCondBr : Instr → Bool
  | .jnz .. | .jeq .. | .jne .. | .jult .. | .juge ..
  | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. | .incjlt .. => true
  | _ => false

/-- Invert a conditional branch predicate and retarget it to `newTgt`, when supported. -/
def invertCond? (ins : Instr) (newTgt : UInt32) : Option Instr :=
  match ins with
  | .jnz c _ => some (.jeqI c 0 newTgt)
  | .jeqI a imm _ => if imm == 0 then some (.jnz a newTgt) else some (.jneI a imm newTgt)
  | .jneI a imm _ => some (.jeqI a imm newTgt)
  | .jeq a b _ => some (.jne a b newTgt)
  | .jne a b _ => some (.jeq a b newTgt)
  | .jult a b _ => some (.juge a b newTgt)
  | .juge a b _ => some (.jult a b newTgt)
  | .jtst a imm _ => some (.jntst a imm newTgt)
  | .jntst a imm _ => some (.jtst a imm newTgt)
  | _ => none

/-- If `ins` branches to an offset within `[entry, entry + len)`, return that local offset. -/
def jmpTgtLocal? (entry len : Nat) (ins : Instr) : Option Nat :=
  match instrTgt? ins with
  | some tgt =>
    let tn := tgt.toNat
    if tn >= entry && tn - entry < len then some (tn - entry) else none
  | none => none

/-- Remap a local branch/jump target of `ins` via `oldToNew` anchored at `entry`. -/
def remapLocal (oldToNew : Array Nat) (entry : Nat) (ins : Instr) : Instr :=
  match jmpTgtLocal? entry oldToNew.size ins with
  | some tOff => jmpSetTgt ins (UInt32.ofNat (entry + oldToNew.getD tOff tOff))
  | none => ins

/-- Follow up to `min slice.size 64` unconditional local `.jmp` hops starting from `start`. -/
def chaseLocal (entry : Nat) (slice : Array Instr) (start : Nat) : Nat :=
  let rec go (fuel cur : Nat) : Nat :=
    match fuel with
    | 0 => cur
    | fuel' + 1 =>
      match slice[cur]? with
      | some (.jmp tgt) =>
        let tn := tgt.toNat
        if tn >= entry then
          let nxt := tn - entry
          if nxt < slice.size && nxt != cur && nxt != start then go fuel' nxt else cur
        else cur
      | _ => cur
  go (min slice.size 64) start

/-- Redirect every local jump/branch target in `slice` to the end of its `.jmp` chain. -/
def threadLocalJmps (entry : Nat) (slice : Array Instr) : Array Instr :=
  let n := slice.size
  slice.map fun ins =>
    match jmpTgtLocal? entry n ins with
    | some tOff => jmpSetTgt ins (UInt32.ofNat (entry + chaseLocal entry slice tOff))
    | none => ins

/-- Mark which local instruction offsets have incoming edges (entry `0` or branch targets). -/
def computeHasIn (entry : Nat) (slice : Array Instr) : Array Bool :=
  let n := slice.size
  let init := (Array.replicate n false).setIfInBounds 0 true
  slice.foldl (fun acc ins =>
    match jmpTgtLocal? entry n ins with
    | some tOff => acc.setIfInBounds tOff true
    | none => acc) init

/-- Check that `m` is not the elided `.jmp` second half of an inverted conditional pair. -/
def notInvSecond (invPair : Array Bool) (m : Nat) : Bool :=
  m == 0 || !(invPair.getD (m - 1) false)

/-- Decidable validator verifying that `(out, o2n, reach, invPair)` is a sound local CFG
transformation of `0`-based `slice` preserving `wfRange`, `isTerm`, entry `0 ↦ 0`, calls,
fallthroughs, dropped `.jmp (k+1)`, and inverted `cond (k+2); .jmp E` pairs. -/
def checkCfgStep (fns : Array FnInfo) (fn : FnInfo) (slice out : Array Instr)
    (o2n : Array Nat) (reach invPair : Array Bool) : Bool :=
  let n := slice.size
  0 < n && 0 < out.size && out.size ≤ n &&
  o2n.size == n && reach.size == n && invPair.size == n &&
  reach.getD 0 false && o2n.getD 0 1 == 0 &&
  isTerm (out.getD (out.size - 1) .trap) &&
  wfRange out fns { fn with entry := 0, codeLen := UInt32.ofNat out.size } 0 out.size &&
  allBelow n fun k =>
    if !(reach.getD k false && notInvSecond invPair k) then true
    else
      let j := o2n.getD k out.size
      if !(j < out.size) then false
      else
        let ins := slice[k]!
        if invPair.getD k false then
          k + 2 < n && !(invPair.getD (k + 1) false) &&
          j + 1 < out.size && reach.getD (k + 2) false &&
          o2n.getD (k + 2) out.size == j + 1 &&
          jmpTgtLocal? 0 n ins == some (k + 2) &&
          match slice[k + 1]! with
          | .jmp tgtE =>
            let eOff := tgtE.toNat
            eOff < n && eOff != k + 1 && reach.getD eOff false &&
            notInvSecond invPair eOff &&
            let eNew := o2n.getD eOff out.size
            eNew < out.size &&
            match invertCond? ins (UInt32.ofNat eNew) with
            | some inv => out[j]! == inv
            | none => false
          | _ => false
        else
          let isDroppedJmp :=
            match ins with
            | .jmp tgt =>
              k + 1 < n && tgt.toNat == k + 1 &&
              reach.getD (k + 1) false && o2n.getD (k + 1) out.size == j
            | _ => false
          if isDroppedJmp then true
          else
            let tgtOk :=
              match jmpTgtLocal? 0 n ins with
              | some tOff =>
                tOff < n && reach.getD tOff false &&
                notInvSecond invPair tOff && o2n.getD tOff out.size < out.size
              | none => true
            let fallOk :=
              if isTerm ins then true
              else k + 1 < n && reach.getD (k + 1) false &&
                j + 1 < out.size && o2n.getD (k + 1) out.size == j + 1
            out[j]! == remapLocal o2n 0 ins && tgtOk && fallOk

/-- Untrusted peephole pass over a `0`-based slice returning `(out, o2n, invPair)`. -/
def peepholeJmpCleanup0Raw (slice : Array Instr) : Array Instr × Array Nat × Array Bool :=
  let n := slice.size
  let hasIn := computeHasIn 0 slice
  let rec go (k : Nat) (kept : Array Instr) (o2n : Array Nat) (invP : Array Bool) :
      Array Instr × Array Nat × Array Bool :=
    if hk : k < slice.size then
      let ins := slice[k]
      match ins with
      | .jmp tgt =>
        if tgt.toNat == k + 1 && k + 1 < slice.size then
          go (k + 1) kept (o2n.setIfInBounds k kept.size) invP
        else
          go (k + 1) (kept.push ins) (o2n.setIfInBounds k kept.size) invP
      | _ =>
        let fallback := fun () =>
          go (k + 1) (kept.push ins) (o2n.setIfInBounds k kept.size) invP
        if hk2 : k + 2 < slice.size then
          match jmpTgtLocal? 0 slice.size ins with
          | some tOff =>
            if tOff == k + 2 && !(hasIn.getD (k + 1) true) then
              match slice[k + 1] with
              | .jmp tgtE =>
                let eOff := tgtE.toNat
                if eOff < slice.size && eOff != k + 1 then
                  match invertCond? ins tgtE with
                  | some inv =>
                    let idx := kept.size
                    let o2n' := (o2n.setIfInBounds k idx).setIfInBounds (k + 1) (idx + 1)
                    let invP' := invP.setIfInBounds k true
                    go (k + 2) (kept.push inv) o2n' invP'
                  | none => fallback ()
                else fallback ()
              | _ => fallback ()
            else fallback ()
          | none => fallback ()
        else fallback ()
    else
      (kept, o2n, invP)
  termination_by slice.size - k
  let (kept, o2n, invP) :=
    go 0 (Array.mkEmpty n) (Array.replicate n 0) (Array.replicate n false)
  (kept.map (remapLocal o2n 0), o2n, invP)

/-- Verified-validator-guarded peephole jump cleanup on a `0`-based function slice. -/
def peepholeJmpCleanupChecked (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array Instr :=
  let n := slice.size
  if n ≤ 1 then slice
  else
    let (out, o2n, invP) := peepholeJmpCleanup0Raw slice
    let reach := Array.replicate n true
    if checkCfgStep fns fn slice out o2n reach invP then out else slice

/-- BFS reachability across basic blocks starting from block `0` in a `0`-based slice. -/
def bfsReachable0 (n numB : Nat) (slice : Array Instr)
    (blockEnds blockOf : Array Nat) : Array Bool :=
  let rec go (fuel head : Nat) (q : Array Nat) (reach : Array Bool) : Array Bool :=
    match fuel with
    | 0 => reach
    | fuel' + 1 =>
      if h : head < q.size then
        let b := q[head]
        let e := blockEnds.getD b n
        let last := slice.getD (e - 1) .trap
        let (q1, r1) :=
          if !(isTerm last) && e < n then
            let fb := blockOf.getD e 0
            if !(reach.getD fb false) then (q.push fb, reach.setIfInBounds fb true)
            else (q, reach)
          else (q, reach)
        let (q2, r2) :=
          match jmpTgtLocal? 0 n last with
          | some tOff =>
            let tb := blockOf.getD tOff 0
            if !(r1.getD tb false) then (q1.push tb, r1.setIfInBounds tb true)
            else (q1, r1)
          | none => (q1, r1)
        go fuel' (head + 1) q2 r2
      else reach
  go numB 0 #[0] ((Array.replicate numB false).setIfInBounds 0 true)

/-- Follow fallthrough-chain edges starting at block `start`. -/
def walkFallChain (numB : Nat) (fallNext : Array (Option Nat)) (start : Nat) : Array Nat :=
  let rec go (fuel cur : Nat) (acc : Array Nat) : Array Nat :=
    let acc' := acc.push cur
    match fuel with
    | 0 => acc'
    | fuel' + 1 =>
      match fallNext.getD cur none with
      | some nxt => if nxt != cur && nxt != start then go fuel' nxt acc' else acc'
      | none => acc'
  go numB start #[]

/-- Find the next unplaced chain index starting from `start`. -/
def findNextUnplaced (placed : Array Bool) (start : Nat) : Nat × Nat :=
  let rec go (i : Nat) : Nat :=
    if hi : i < placed.size then
      if !(placed[i]) then i else go (i + 1)
    else 0
  termination_by placed.size - i
  let res := go start
  (res, res + 1)

/-- Partition `0`-based `slice` into basic blocks `(blockStarts, blockEnds, blockOf)`. -/
def computeBlocks0 (slice : Array Instr) : Array Nat × Array Nat × Array Nat :=
  let n := slice.size
  let isLeader := Id.run do
    let mut ld := (Array.replicate n false).setIfInBounds 0 true
    for k in [0:n] do
      let ins := slice.getD k .trap
      match jmpTgtLocal? 0 n ins with
      | some tOff => ld := ld.setIfInBounds tOff true
      | none => pure ()
      if (isTerm ins || isCondBr ins) && k + 1 < n then
        ld := ld.setIfInBounds (k + 1) true
    return ld
  Id.run do
    let mut starts : Array Nat := #[]
    let mut ends : Array Nat := #[]
    let mut bOf : Array Nat := Array.replicate n 0
    let mut curStart := 0
    for k in [0:n] do
      if k > 0 && isLeader.getD k false then
        starts := starts.push curStart
        ends := ends.push k
        curStart := k
      bOf := bOf.setIfInBounds k starts.size
    starts := starts.push curStart
    ends := ends.push n
    return (starts, ends, bOf)

/-- Order fallthrough chains greedily to maximize consecutive jumps and invertible pairs. -/
def chooseChainOrder0 (slice : Array Instr) (blockStarts blockEnds blockOf : Array Nat)
    (chains : Array (Array Nat)) (chainIdxOfHead : Array (Option Nat)) : Array Nat :=
  let n := slice.size
  let numC := chains.size
  let hasIn := computeHasIn 0 slice
  Id.run do
    let mut placed := (Array.replicate numC false).setIfInBounds 0 true
    let mut ord : Array Nat := #[0]
    let mut curC := 0
    let mut scanIdx := 1
    for _ in [1:numC] do
      let ch := chains.getD curC #[]
      let lastB := ch.getD (ch.size - 1) 0
      let s := blockStarts.getD lastB 0
      let e := blockEnds.getD lastB n
      let last := slice.getD (e - 1) .trap
      let pref1? : Option Nat :=
        if isUncondJmp last then
          match jmpTgtLocal? 0 n last with
          | some tOff =>
            match chainIdxOfHead.getD (blockOf.getD tOff 0) none with
            | some nextC => if !(placed.getD nextC false) then some nextC else none
            | none => none
          | none => none
        else none
      let pref? : Option Nat :=
        match pref1? with
        | some c => some c
        | none =>
          if ch.size >= 2 && s + 1 == e && s > 0 && isUncondJmp last then
            let condIns := slice.getD (s - 1) .trap
            if isCondBr condIns && !(hasIn.getD s true) &&
                (invertCond? condIns 0).isSome then
              match jmpTgtLocal? 0 n condIns, jmpTgtLocal? 0 n last with
              | some tOff, some eOff =>
                if eOff != s then
                  match chainIdxOfHead.getD (blockOf.getD tOff 0) none with
                  | some tC => if !(placed.getD tC false) then some tC else none
                  | none => none
                else none
              | _, _ => none
            else none
          else none
      let (nextC, scanNext) :=
        match pref? with
        | some c => (c, scanIdx)
        | none => findNextUnplaced placed scanIdx
      placed := placed.setIfInBounds nextC true
      ord := ord.push nextC
      curC := nextC
      scanIdx := scanNext
    return ord

/-- Untrusted dead-block pruning and greedy fallthrough-chain layout on a `0`-based slice. -/
def pruneAndChainLayout0Raw (slice : Array Instr) : Array Instr × Array Nat × Array Bool :=
  let n := slice.size
  let (blockStarts, blockEnds, blockOf) := computeBlocks0 slice
  let numB := blockStarts.size
  let reachable := bfsReachable0 n numB slice blockEnds blockOf
  let (fallNext, hasFallPred) := Id.run do
    let mut fn : Array (Option Nat) := Array.replicate numB none
    let mut hfp : Array Bool := Array.replicate numB false
    for b in [0:numB] do
      if reachable.getD b false then
        let e := blockEnds.getD b n
        let last := slice.getD (e - 1) .trap
        if !(isTerm last) && e < n then
          let fb := blockOf.getD e 0
          if reachable.getD fb false && fb != b then
            fn := fn.setIfInBounds b (some fb)
            hfp := hfp.setIfInBounds fb true
    return (fn, hfp)
  let (chains, chainIdxOfHead) := Id.run do
    let mut chs : Array (Array Nat) := #[]
    let mut headMap : Array (Option Nat) := Array.replicate numB none
    for b in [0:numB] do
      if reachable.getD b false && !(hasFallPred.getD b false) then
        headMap := headMap.setIfInBounds b (some chs.size)
        chs := chs.push (walkFallChain numB fallNext b)
    return (chs, headMap)
  if chains.size == 0 then
    (slice, Array.ofFn (fun i : Fin n => i.1), Array.replicate n true)
  else
    let order := chooseChainOrder0 slice blockStarts blockEnds blockOf chains chainIdxOfHead
    let (out0, o2n, rInst) := Id.run do
      let mut acc : Array Instr := Array.mkEmpty n
      let mut o2n : Array Nat := Array.replicate n 0
      let mut rInst : Array Bool := Array.replicate n false
      for cIdx in order do
        let ch := chains.getD cIdx #[]
        for b in ch do
          let s := blockStarts.getD b 0
          let e := blockEnds.getD b n
          for k in [s:e] do
            rInst := rInst.setIfInBounds k true
            o2n := o2n.setIfInBounds k acc.size
            acc := acc.push (slice.getD k .trap)
      return (acc, o2n, rInst)
    (out0.map (remapLocal o2n 0), o2n, rInst)

/-- Verified-validator-guarded dead-block pruning and chain layout on a `0`-based slice. -/
def pruneAndChainLayoutChecked (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array Instr :=
  let n := slice.size
  if n ≤ 1 then slice
  else
    let (out, o2n, rInst) := pruneAndChainLayout0Raw slice
    let invP := Array.replicate n false
    if checkCfgStep fns fn slice out o2n rInst invP then out else slice

/-- Single CFG jump-cleanup round on a `0`-based function slice. -/
def cleanFnOnce0 (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) : Array Instr :=
  if slice.size ≤ 1 then slice
  else
    let s1 := threadLocalJmps 0 slice
    let s2 := peepholeJmpCleanupChecked fns fn s1
    let s3 := pruneAndChainLayoutChecked fns fn s2
    let s4 := threadLocalJmps 0 s3
    peepholeJmpCleanupChecked fns fn s4

/-- Remap every local branch target of `slice` from `oldEntry` to `newEntry`. -/
def remapFnSlice (slice : Array Instr) (oldEntry newEntry : Nat) : Array Instr :=
  if oldEntry == newEntry then slice
  else
    slice.map fun ins =>
      match jmpTgtLocal? oldEntry slice.size ins with
      | some tOff => jmpSetTgt ins (UInt32.ofNat (newEntry + tOff))
      | none => ins

/-- Rebase `raw` to `0` and apply two CFG cleanup rounds (`cleanFnOnce0` twice). -/
def cleanFnSlice0 (fns : Array FnInfo) (fn : FnInfo) (raw : Array Instr) : Array Instr :=
  let s0 := remapFnSlice raw fn.entry.toNat 0
  let s1 := cleanFnOnce0 fns fn s0
  if s1.size ≤ 1 then s1 else cleanFnOnce0 fns fn s1

/-- Sum of `codeLen` across all functions in `P`. -/
def totalCodeLen (P : Prog) : Nat :=
  P.fns.foldl (fun acc fn => acc + fn.codeLen.toNat) 0

/-- Sequentially compute `cleanFnSlice0` for every function in `P`. -/
def cleanSlicesSeq (P : Prog) : Array (Array Instr) :=
  Array.ofFn fun i : Fin P.fns.size =>
    let fn := P.fns[i.1]
    cleanFnSlice0 P.fns fn (extractSlice P.code fn)

/-- Pack `0`-based cleaned per-function slices sequentially into a `Prog`. -/
def packSlicesZero (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) : Prog :=
  let rec go (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo) : Prog :=
    if hi : i < fns.size then
      let fn := fns[i]
      let sl := slices.getD i #[]
      let remapped := remapFnSlice sl 0 newEntry
      let fn' : FnInfo :=
        { fn with
          entry := UInt32.ofNat newEntry
          codeLen := UInt32.ofNat remapped.size }
      go (i + 1) (newEntry + remapped.size)
        (remapped.foldl Array.push codeAcc) (fnsAcc.push fn')
    else
      { code := codeAcc, fns := fnsAcc, fnNames := fnNames }
  termination_by fns.size - i
  let tot := slices.foldl (fun acc s => acc + s.size) 0
  go 0 0 (Array.mkEmpty tot) (Array.mkEmpty fns.size)

/-- Post-compile CFG jump threading, peephole cleanup, dead-block pruning, and chain layout
across every function in `P` (with `wf && closed` guards). -/
def cleanProgJmps (P : Prog) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 || 2 ^ 32 ≤ totalCodeLen P then P
  else
    let slices := cleanSlicesSeq P
    let out := packSlicesZero P.fnNames P.fns slices
    if out.wf && progClosed out then out else P

/-- Post-compile verified superinstruction fusion pass (followed by `cleanProgJmps`).
Returns `P` unchanged when `P` is not well-formed/closed. -/
def fuse (P : Prog) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else cleanProgJmps (fuseCore P)

end LeanQbe.T.FastInterp
