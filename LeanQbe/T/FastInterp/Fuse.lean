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

/-! ## 4. Shared Peephole Pattern Matcher (`tryMatch`) -/

/-- Full 64-bit mask `-1#64`. -/
def fullMask64 : UInt64 := 0xffffffffffffffff

/-- Resolve commutative `addM p a1 a2 (-1)` when one operand equals `t`. -/
def matchAddComm (a1 a2 t : Slot) : Option Slot :=
  if a2 == t then some a1 else if a1 == t then some a2 else none

/-- Match 4-instruction body (assumes `k + 4 < slice.size`). -/
def tryMatch4Body (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option Instr :=
  match slice[k]!, slice[k + 1]!, slice[k + 2]!, slice[k + 3]! with
  | .addI u i imm m0, .shlI t u' 2 m1, .addM p a1 a2 m2, .ld4 d p' m =>
    if u' == u && p' == p && m0 == fullMask64 && m1 == fullMask64 && m2 == fullMask64 then
      match matchAddComm a1 a2 t with
      | some b =>
        if u != b && u != i && t != b && t != i &&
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
        if u != b && u != i && u != v && t != b && t != i && t != v && p != v &&
            deadAt liveIn (k + 4) u && deadAt liveIn (k + 4) t &&
            deadAt liveIn (k + 4) p then
          some (.st4x v b i (imm <<< 2))
        else none
      | none => none
    else none
  | .addM p b i m0, .ld1 v p' m1, .cmpI o c v' 0 56, .jnz c' tgt =>
    if p' == p && v' == v && c' == c && m0 == fullMask64 &&
        (m1 &&& 0xff) == 0xff && (o == 8 || o == 9) then
      let tgtOff := tgt.toNat - entry
      if deadBr liveIn (k + 4) tgtOff p &&
          deadBr liveIn (k + 4) tgtOff v &&
          deadBr liveIn (k + 4) tgtOff c then
        some (if o == 8 then .jvgt b i tgt else .jvge b i tgt)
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
        if t != b && t != i &&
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
        if t != b && t != i && t != v && p != v &&
            deadAt liveIn (k + 3) t && deadAt liveIn (k + 3) p then
          some (.st4x v b i 0)
        else none
      | none => none
    else none
  | .addI u i imm m0, .addM p a1 a2 m1, .ld1 d p' m =>
    if p' == p && m0 == fullMask64 && m1 == fullMask64 then
      match matchAddComm a1 a2 u with
      | some b =>
        if u != b && u != i &&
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
        if u != b && u != i && u != v && p != v &&
            deadAt liveIn (k + 3) u && deadAt liveIn (k + 3) p then
          some (.st1x v b i imm)
        else none
      | none => none
    else none
  | .andI t a imm, .cmpI o c t' 0 _, .jnz c' tgt =>
    if t' == t && c' == c && (o == 1 || o == 0) then
      let tgtOff := tgt.toNat - entry
      if deadBr liveIn (k + 3) tgtOff t && deadBr liveIn (k + 3) tgtOff c then
        some (if o == 1 then .jtst a imm tgt else .jntst a imm tgt)
      else none
    else none
  | .addI i i' 1 m0, .cmp o c a b _, .jnz c' tgt =>
    if i' == i && m0 == fullMask64 && c' == c && c != i then
      let lim? :=
        if o == 2 && a == i then some b
        else if o == 4 && b == i then some a
        else none
      match lim? with
      | some lim =>
        if deadBr liveIn (k + 3) (tgt.toNat - entry) c then
          some (.incjlt i lim tgt)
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
  | .andI t a imm, .jnz t' tgt =>
    if t' == t && deadBr liveIn (k + 2) (tgt.toNat - entry) t then
      some (.jtst a imm tgt)
    else none
  | .cmp o c a b _, .jnz c' tgt =>
    if c' == c && deadBr liveIn (k + 2) (tgt.toNat - entry) c then
      match o with
      | 0 => some (.jeq a b tgt)
      | 1 => some (.jne a b tgt)
      | 2 => some (.jult a b tgt)
      | 3 => some (.juge b a tgt)
      | 4 => some (.jult b a tgt)
      | 5 => some (.juge a b tgt)
      | _ => none
    else none
  | .cmpI o c a imm sh, .jnz c' tgt =>
    if c' == c && deadBr liveIn (k + 2) (tgt.toNat - entry) c then
      if o == 0 then some (.jeqI a imm tgt)
      else if o == 1 then some (.jneI a imm tgt)
      else if o == 8 && imm == 0 && sh == 56 then some (.jsgt8 a tgt)
      else if o == 6 && imm == 0 && sh == 56 then some (.jslt8 a tgt)
      else none
    else none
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

/-- Post-compile verified superinstruction fusion pass.
Returns `P` unchanged when `P` is not well-formed/closed, validation fails, or no fusion fires. -/
def fuse (P : Prog) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else
    match buildAllFns P 0 #[] 0 false with
    | none => P
    | some (builds, _) => emitAllFns P.fnNames builds 0 0 #[] #[]

end LeanQbe.T.FastInterp
