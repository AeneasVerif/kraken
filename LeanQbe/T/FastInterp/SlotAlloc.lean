/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Fuse

/-!
# Verified Bytecode Liveness Slot-Coloring & Copy/`zext` Coalescing (`FastInterp.SlotAlloc`)

Implements `slotAlloc : Prog → Prog`, a post-compile bytecode register-allocation and copy/`zext`
coalescing pass intended to compose BEFORE `FastInterp.fuse` (`fuse (slotAlloc P)`):
* Untrusted per-function heuristic (`allocFn`):
  - Reuses `Fuse.computeLiveHints` for backward liveness (`liveIn`).
  - Estimates per-PC dynamic weight via backward-edge loop nesting depth (`10 ^ min depth 6`).
  - Splits virtual de Bruijn slots into independent live-range webs via path-compressing
    union-find, avoiding false interferences across branches and sequential `call` slices.
  - Treats BOTH `.mov d a` and `.zext d a` as copy instructions (since `Instr.sem (.zext d a)` =
    `.un id d a`), eliminating coalesced identity copies and shifting PCs/jump targets.
  - Prioritizes hottest webs into unboxed `R16` physical registers `0..15` first, with soft
    anti-hints preserving `Fuse` address-mode superinstructions (`ld4x`/`st4x`/`ld1x`/`st1x`).
  - Shrinks `FnInfo.numSlots` to `max arity numColors` (eliminating `initSpill` `ByteArray`
    allocations whenever `numSlots ≤ 16`).
* Trusted local Boolean validator (`checkFnSlotAlloc`):
  - Verifies entry-slot identity, slot bounds, `Instr.wf`, operand remapping, contiguous
    `call`/`ret` slices, non-clobbering live-through preservation, and deleted copy soundness.
  - Per-function fail-safe fallback to identity (and whole-program fallback to `P` unchanged).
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
  | .ld4x d .. | .ld1x d .. | .ld8d d .. | .incjlt d .. =>
    some d
  | .st1 .. | .st2 .. | .st4 .. | .st8 .. | .st4x .. | .st1x .. | .st8d ..
  | .jmp _ | .jnz .. | .call .. | .ret _ | .trap
  | .jeq .. | .jne .. | .jult .. | .juge ..
  | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. =>
    none

/-- Extract the secondary destination slot of a 2-result instruction (`addc`/`subb`/`umulw`/
`smulw`). -/
def instrDef1? : Instr → Option Slot
  | .addc _ d1 .. | .subb _ d1 .. | .umulw _ d1 .. | .smulw _ d1 .. => some d1
  | _ => none

/-- Extract `(argBase, retBase)` from `.call`, or `(0, 0)` otherwise. -/
def instrCallBases : Instr → Slot × Slot
  | .call _ argBase retBase => (argBase, retBase)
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
  | .ret _ => .ret resB
  | .trap => .trap
  | .ld4x _ b i disp m => .ld4x d0 (src b) (src i) disp m
  | .st4x v b i disp => .st4x (src v) (src b) (src i) disp
  | .ld1x _ b i disp m => .ld1x d0 (src b) (src i) disp m
  | .st1x v b i disp => .st1x (src v) (src b) (src i) disp
  | .ld8d _ b disp m => .ld8d d0 (src b) disp m
  | .st8d v b disp => .st8d (src v) (src b) disp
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

/-- Minimum `numSlots` required by a single instruction `ins`. -/
def slotReqOf (fns : Array FnInfo) (retCount : Nat) : Instr → Nat
  | .addM d a b _ | .subM d a b _ | .mulM d a b _
  | .and d a b | .or d a b | .xor d a b
  | .shlM d a b _ _ | .lshr d a b _ | .ashr d a b _ _
  | .rotl d a b _ _ | .rotr d a b _ _
  | .cmp _ d a b _ | .udiv d a b | .sdiv d a b _ _
  | .urem d a b | .srem d a b _ _ | .udiv0 d a b | .sdiv0 d a b _ _
  | .ld4x d a b _ _ | .st4x d a b _ | .ld1x d a b _ _ | .st1x d a b _ =>
    max (d.toNat + 1) (max (a.toNat + 1) (b.toNat + 1))
  | .negM d a _ | .notM d a _ | .addI d a _ _ | .subI d a _ _ | .mulI d a _ _
  | .andI d a _ | .orI d a _ | .xorI d a _
  | .shlI d a _ _ | .lshrI d a _ | .ashrI d a _ _ _
  | .rotlI d a _ _ _ | .rotrI d a _ _ _
  | .mov d a | .cmpI _ d a _ _ | .zext d a | .sext d a _ _ | .trunc d a _
  | .clz d a _ | .ctz d a _ | .popcnt d a | .bswap d a _
  | .ld1 d a _ | .ld2 d a _ | .ld4 d a _ | .ld8 d a _ | .ldBool d a
  | .st1 d a | .st2 d a | .st4 d a | .st8 d a
  | .ld8d d a _ _ | .st8d d a _
  | .jeq d a _ | .jne d a _ | .jult d a _ | .juge d a _
  | .jvgt d a _ | .jvge d a _ | .incjlt d a _ =>
    max (d.toNat + 1) (a.toNat + 1)
  | .movI d _ | .jnz d _ | .jeqI d _ _ | .jneI d _ _ | .jtst d _ _ | .jntst d _ _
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
        | _ => cv' == row.getD v 0

/-- Check one kept instruction at local offset `k` against `pre[pcMap[k]]`. -/
def checkKeptInst (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat)
    (k : Nat) : Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let entry := fn.entry.toNat
  let ins := slice.getD k .trap
  let j := pcMap.getD k 0
  let row := cmap.getD k #[]
  match pre[j]? with
  | none => false
  | some ins' =>
    let d0 := (instrDef0? ins').getD 0
    let d1 := (instrDef1? ins').getD 0
    let (argB, retB) := instrCallBases ins'
    let resB := instrRetBase ins'
    ins'.wf fns fn' &&
    (ins' == remapSlots (fun s => row.getD s.toNat 0) d0 d1 argB retB resB ins) &&
    checkExtraOperands fns fn ins row d0 d1 argB resB &&
    (match instrTgt? ins with
      | none => true
      | some tgt => entry ≤ tgt.toNat && tgt.toNat - entry < n) &&
    (if k + 1 < n then (isTerm ins || pcMap.getD (k + 1) 0 == j + 1) else isTerm ins) &&
    (instrSuccs entry n k ins).all fun s =>
      s < n && checkSuccMap fns ns ins row d0 d1 retB (liveIn.getD s #[]) (cmap.getD s #[])

/-- Check one local offset `k` (either an eliminated `.mov`/`.zext` copy or a kept instruction). -/
def checkSlotInst (fns : Array FnInfo) (fn fn' : FnInfo) (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (pcMap : Array Nat)
    (k : Nat) : Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let ins := slice.getD k .trap
  let j := pcMap.getD k 0
  let row := cmap.getD k #[]
  match isCopyInstr ins with
  | some (d, a) =>
    if k + 1 < n && pcMap.getD (k + 1) 0 == j then
      let nextLive := liveIn.getD (k + 1) #[]
      let nextRow := cmap.getD (k + 1) #[]
      let ca := row.getD a.toNat 0
      allBelow ns fun v =>
        if !(nextLive.getD v false) then true
        else
          let cv' := nextRow.getD v 0
          if v == d.toNat then cv' == ca else cv' == row.getD v 0
    else
      checkKeptInst fns fn fn' slice pre liveIn cmap pcMap k
  | none =>
    checkKeptInst fns fn fn' slice pre liveIn cmap pcMap k

/-- Trusted Boolean validator for a per-function slot allocation `(newNumSlots, cmap, pre, pcMap)`.
Guarantees entry-arg preservation, slot bounds, `Instr.wf`, copy-elimination soundness, and
live-slot simulation across every control-flow edge. -/
def checkFnSlotAlloc (fns : Array FnInfo) (fn : FnInfo) (newNumSlots : UInt16)
    (slice : Array Instr) (liveIn : Array (Array Bool)) (cmap : Array (Array Slot))
    (pre : Array Instr) (pcMap : Array Nat) : Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let ns' := newNumSlots.toNat
  let entry := fn.entry.toNat
  let fn' : FnInfo := { fn with numSlots := newNumSlots }
  0 < n &&
  0 < pre.size &&
  fn.arity.toNat ≤ ns' &&
  pcMap.size == n &&
  cmap.size == n &&
  pcMap.getD 0 0 == 0 &&
  isTerm (pre.getD (pre.size - 1) .trap) &&
  allBelow n (fun k =>
    let row := cmap.getD k #[]
    let lrow := liveIn.getD k #[]
    pcMap.getD k 0 < pre.size &&
    row.size == ns &&
    allBelow ns fun v =>
      if lrow.getD v false then (row.getD v 0).toNat < ns' else true) &&
  allBelow ns (fun v =>
    if (liveIn.getD 0 #[]).getD v false then
      v < fn.arity.toNat && ((cmap.getD 0 #[]).getD v 0).toNat == v
    else true) &&
  allBelow pre.size (fun j =>
    let ins' := pre.getD j .trap
    ins'.wf fns fn' &&
    match instrTgt? ins' with
    | none => true
    | some tgt => entry ≤ tgt.toNat && tgt.toNat - entry < n) &&
  allBelow n (checkSlotInst fns fn fn' slice pre liveIn cmap pcMap)

/-! ## 3. Untrusted Heuristic Helpers: Weights, Union-Find, Webs, Coalescing, Coloring -/

/-- Estimate dynamic execution weight per local PC (`10 ^ min depth 6`) from backward jump
edges (collapsing multiple back-edges to the same loop header via `maxBack`). -/
def computePcWeights (entry : Nat) (slice : Array Instr) : Array Nat :=
  let n := slice.size
  let maxBack := Id.run do
    let mut mb := Array.replicate n 0
    for k in [:n] do
      match instrTgt? (slice.getD k .trap) with
      | some tgt =>
        if entry ≤ tgt.toNat then
          let t := tgt.toNat - entry
          if t ≤ k && t < n then
            let cur := mb.getD t 0
            if k + 1 > cur then mb := mb.setIfInBounds t (k + 1)
      | none => pure ()
    return mb
  let (dAdd, dSub) := Id.run do
    let mut a := Array.replicate (n + 1) 0
    let mut s := Array.replicate (n + 1) 0
    for t in [:n] do
      let e := maxBack.getD t 0
      if e > t && e ≤ n then
        a := a.setIfInBounds t (a.getD t 0 + 1)
        s := s.setIfInBounds e (s.getD e 0 + 1)
    return (a, s)
  Id.run do
    let mut out := Array.replicate n 1
    let mut depth := 0
    for k in [:n] do
      depth := depth + dAdd.getD k 0 - dSub.getD k 0
      let d := min depth 6
      out := out.setIfInBounds k (10 ^ d)
    return out

/-- Total fuel-bounded Union-Find root lookup (read-only, `O(log N)` under union-by-size). -/
def ufFindFuel : Nat → Array Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, par, x =>
    let p := par.getD x x
    if p == x then x else ufFindFuel fuel par p

/-- Total Union-Find root lookup with fuel bounded by `par.size`. -/
def ufFind (par : Array Nat) (x : Nat) : Nat :=
  ufFindFuel par.size par x

/-- Union-by-size on `(par, sz)`. -/
def ufUnion (par sz : Array Nat) (a b : Nat) : Array Nat × Array Nat :=
  let ra := ufFind par a
  let rb := ufFind par b
  if ra == rb then (par, sz)
  else
    let sa := sz.getD ra 1
    let sb := sz.getD rb 1
    if sa < sb then
      (par.setIfInBounds ra rb, sz.setIfInBounds rb (sa + sb))
    else
      (par.setIfInBounds rb ra, sz.setIfInBounds ra (sa + sb))

/-- Collect slot indices read by `ins` (small list for weight accounting). -/
def instrUses (fns : Array FnInfo) (caller : FnInfo) (ins : Instr) : List Nat :=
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
    [a.toNat, b.toNat]
  | .negM _ a _ | .notM _ a _ | .addI _ a _ _ | .subI _ a _ _ | .mulI _ a _ _
  | .andI _ a _ | .orI _ a _ | .xorI _ a _ | .shlI _ a _ _ | .lshrI _ a _
  | .ashrI _ a _ _ _ | .rotlI _ a _ _ _ | .rotrI _ a _ _ _ | .mov _ a
  | .cmpI _ _ a _ _ | .zext _ a | .sext _ a _ _ | .trunc _ a _
  | .clz _ a _ | .ctz _ a _ | .popcnt _ a | .bswap _ a _
  | .ld1 _ a _ | .ld2 _ a _ | .ld4 _ a _ | .ld8 _ a _ | .ldBool _ a
  | .ld8d _ a _ _ | .jnz a _ | .jeqI a _ _ | .jneI a _ _
  | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    [a.toNat]
  | .select _ c a b => [c.toNat, a.toNat, b.toNat]
  | .addc _ _ a b c _ _ | .subb _ _ a b c _
  | .st4x a b c _ | .st1x a b c _ => [a.toNat, b.toNat, c.toNat]
  | .movI _ _ | .jmp _ | .trap => []
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => []
    | some callee => (List.range callee.arity.toNat).map (argBase.toNat + ·)
  | .ret resBase => (List.range caller.retCount.toNat).map (resBase.toNat + ·)

/-- Check symmetric adjacency in `O(min(deg u, deg v))`. -/
def hasEdge (adj : Array (Array Nat)) (u v : Nat) : Bool :=
  let au := adj.getD u #[]
  let av := adj.getD v #[]
  if au.size ≤ av.size then au.contains v else av.contains u

/-- Add an undirected interference edge `(u, v)` (`u ≠ v`) if absent (in-place `RC = 1` push). -/
def addEdge (adj : Array (Array Nat)) (u v : Nat) : Array (Array Nat) :=
  if u == v || hasEdge adj u v then adj
  else
    let adj1 := adj.modify u (·.push v)
    adj1.modify v (·.push u)

/-- Push `v` onto `arr[u]` in-place (`RC = 1`) when `u < arr.size`. -/
def pushAt {α : Type} (arr : Array (Array α)) (u : Nat) (v : α) : Array (Array α) :=
  arr.modify u (·.push v)

/-- Live-range web decomposition of `(slice, liveIn)`. -/
structure WebInfo where
  liveVars : Array (Array Nat)
  webAt : Array (Array Nat)
  numWebs : Nat

/-- Partition live `(k, v)` pairs into connected live-range webs (`webAt[k][v] = 1 + w`, `0` =
dead). -/
def buildWebs (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : WebInfo :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let entry := fn.entry.toNat
  let (liveVars, nodeAt, numNodes) := Id.run do
    let mut lvs : Array (Array Nat) := Array.mkEmpty n
    let mut nAt : Array (Array Nat) := Array.mkEmpty n
    let mut nextId := 0
    for k in [:n] do
      let lrow := liveIn.getD k #[]
      let mut lv : Array Nat := #[]
      let mut nrow := Array.replicate ns 0
      for v in [:ns] do
        if lrow.getD v false then
          lv := lv.push v
          nrow := nrow.setIfInBounds v (nextId + 1)
          nextId := nextId + 1
      lvs := lvs.push lv
      nAt := nAt.push nrow
    return (lvs, nAt, nextId)
  let par := Id.run do
    let mut p := Array.range numNodes
    let mut sz := Array.replicate numNodes 1
    for k in [:n] do
      let ins := slice.getD k .trap
      let rowK := nodeAt.getD k #[]
      let incSlot? : Option Nat := match ins with
        | .incjlt i _ _ => some i.toNat
        | _ => none
      for s in instrSuccs entry n k ins do
        if s < n then
          let rowS := nodeAt.getD s #[]
          for v in liveVars.getD s #[] do
            if !(isDefSlot fns ins v) || incSlot? == some v then
              let n1 := rowK.getD v 0
              let n2 := rowS.getD v 0
              if n1 > 0 && n2 > 0 then
                let (p', sz') := ufUnion p sz (n1 - 1) (n2 - 1)
                p := p'
                sz := sz'
    return p
  let (rootToWeb, numWebs) := Id.run do
    let mut r2w := Array.replicate numNodes 0
    let mut cnt := 0
    for i in [:numNodes] do
      let r := ufFind par i
      if r2w.getD r 0 == 0 then
        r2w := r2w.setIfInBounds r (cnt + 1)
        cnt := cnt + 1
    return (r2w, cnt)
  let webAt := Id.run do
    let mut wAt : Array (Array Nat) := Array.mkEmpty n
    for k in [:n] do
      let rowK := nodeAt.getD k #[]
      let mut wrow := Array.replicate ns 0
      for v in liveVars.getD k #[] do
        let nid := rowK.getD v 0
        if nid > 0 then
          let r := ufFind par (nid - 1)
          wrow := wrow.setIfInBounds v (rootToWeb.getD r 0)
      wAt := wAt.push wrow
    return wAt
  ⟨liveVars, webAt, numWebs⟩

/-- Candidate copy instruction for coalescing. -/
structure CopyCand where
  weight : Nat
  isZext : Bool
  deadSrc : Bool
  wd : Nat
  wa : Nat

/-- Collected multi-slot slices, dummy return webs, and base interferences for one function. -/
structure GraphData where
  numWebs : Nat
  preColor : Array (Option Nat)
  webWeight : Array Nat
  adj : Array (Array Nat)
  prefHints : Array (Nat × Nat)
  copies : Array CopyCand
  slices : Array (Array Nat)
  inMultiSlice : Array Bool
  retSliceBaseWeb : Array (Option Nat)

/-- Construct the web interference graph, loop-weighted priorities, multi-slot slices, copy
candidates, and `Fuse` soft anti-hints. -/
def buildGraph (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (wi : WebInfo) (pcWeights : Array Nat) : GraphData :=
  let n := slice.size
  let entry := fn.entry.toNat
  let (numWebs, slices, retBaseW, extraEdges) := Id.run do
    let mut nw := wi.numWebs
    let mut sls : Array (Array Nat) := #[]
    let mut rbw : Array (Option Nat) := Array.replicate n none
    let mut ex : Array (Nat × Nat) := #[]
    for k in [:n] do
      let ins := slice.getD k .trap
      let wrowK := wi.webAt.getD k #[]
      match ins with
      | .call fnIdx argBase retBase =>
        match fns[fnIdx.toNat]? with
        | none => pure ()
        | some callee =>
          let ar := callee.arity.toNat
          if ar ≥ 2 then
            let mut arr := Array.mkEmpty ar
            let mut ok := true
            for i in [:ar] do
              let w1 := wrowK.getD (argBase.toNat + i) 0
              if w1 > 0 then arr := arr.push (w1 - 1) else ok := false
            if ok then sls := sls.push arr
          let rc := callee.retCount.toNat
          if rc ≥ 2 && k + 1 < n then
            let wrowN := wi.webAt.getD (k + 1) #[]
            let lvN := wi.liveVars.getD (k + 1) #[]
            let mut arr := Array.mkEmpty rc
            for i in [:rc] do
              let w1 := wrowN.getD (retBase.toNat + i) 0
              if w1 > 0 then
                arr := arr.push (w1 - 1)
              else
                let dw := nw
                nw := nw + 1
                arr := arr.push dw
                for v in lvN do
                  if !(inRange retBase.toNat rc v) then
                    let wv1 := wrowN.getD v 0
                    if wv1 > 0 then ex := ex.push (dw, wv1 - 1)
            sls := sls.push arr
            rbw := rbw.setIfInBounds k (arr[0]?)
      | .ret resBase =>
        let rc := fn.retCount.toNat
        if rc ≥ 2 then
          let mut arr := Array.mkEmpty rc
          let mut ok := true
          for i in [:rc] do
            let w1 := wrowK.getD (resBase.toNat + i) 0
            if w1 > 0 then arr := arr.push (w1 - 1) else ok := false
          if ok then sls := sls.push arr
      | _ => pure ()
    return (nw, sls, rbw, ex)
  let inMultiSlice := Id.run do
    let mut ms := Array.replicate numWebs false
    for sl in slices do
      for w in sl do
        ms := ms.setIfInBounds w true
    return ms
  let preColor := Id.run do
    let mut pc : Array (Option Nat) := Array.replicate numWebs none
    let wrow0 := wi.webAt.getD 0 #[]
    for v in wi.liveVars.getD 0 #[] do
      if v < fn.arity.toNat then
        let w1 := wrow0.getD v 0
        if w1 > 0 then pc := pc.setIfInBounds (w1 - 1) (some v)
    return pc
  let webWeight := Id.run do
    let mut wt := Array.replicate numWebs 0
    for k in [:n] do
      let ins := slice.getD k .trap
      let w := pcWeights.getD k 1
      let wrowK := wi.webAt.getD k #[]
      for u in instrUses fns fn ins do
        let wu1 := wrowK.getD u 0
        if wu1 > 0 then wt := wt.setIfInBounds (wu1 - 1) (wt.getD (wu1 - 1) 0 + w)
      if k + 1 < n then
        let wrowN := wi.webAt.getD (k + 1) #[]
        match instrDef0? ins with
        | some d0 =>
          let wd1 := wrowN.getD d0.toNat 0
          if wd1 > 0 then wt := wt.setIfInBounds (wd1 - 1) (wt.getD (wd1 - 1) 0 + w)
        | none => pure ()
        match instrDef1? ins with
        | some d1 =>
          let wd1 := wrowN.getD d1.toNat 0
          if wd1 > 0 then wt := wt.setIfInBounds (wd1 - 1) (wt.getD (wd1 - 1) 0 + w)
        | none => pure ()
        match ins with
        | .call fnIdx _ retBase =>
          match fns[fnIdx.toNat]? with
          | some callee =>
            for i in [:callee.retCount.toNat] do
              let wd1 := wrowN.getD (retBase.toNat + i) 0
              if wd1 > 0 then wt := wt.setIfInBounds (wd1 - 1) (wt.getD (wd1 - 1) 0 + w)
          | none => pure ()
        | _ => pure ()
    return wt
  let (adj, prefHints, copies) := Id.run do
    let mut g : Array (Array Nat) := Array.replicate numWebs #[]
    let mut ph : Array (Nat × Nat) := #[]
    let mut cps : Array CopyCand := #[]
    for (u, v) in extraEdges do
      g := addEdge g u v
    for sl in slices do
      for i in [:sl.size] do
        for j in [i + 1 : sl.size] do
          g := addEdge g (sl.getD i 0) (sl.getD j 0)
    let lv0 := wi.liveVars.getD 0 #[]
    let wrow0 := wi.webAt.getD 0 #[]
    for i in [:lv0.size] do
      let v1 := lv0.getD i 0
      if v1 < fn.arity.toNat then
        let w1 := wrow0.getD v1 0
        for j in [i + 1 : lv0.size] do
          let v2 := lv0.getD j 0
          if v2 < fn.arity.toNat then
            let w2 := wrow0.getD v2 0
            if w1 > 0 && w2 > 0 then g := addEdge g (w1 - 1) (w2 - 1)
    for k in [:n] do
      let ins := slice.getD k .trap
      let wrowK := wi.webAt.getD k #[]
      match isCopyInstr ins with
      | some (d, a) =>
        if k + 1 < n then
          let wrowN := wi.webAt.getD (k + 1) #[]
          let wd1 := wrowN.getD d.toNat 0
          let wa1 := wrowK.getD a.toNat 0
          if wd1 > 0 && wa1 > 0 then
            let isZ := match ins with | .zext _ _ => true | _ => false
            let deadS := !((liveIn.getD (k + 1) #[]).getD a.toNat false)
            cps := cps.push ⟨pcWeights.getD k 1, isZ, deadS, wd1 - 1, wa1 - 1⟩
            -- Add non-source live-out interferences up front so coalescing is always sound.
            for v in wi.liveVars.getD (k + 1) #[] do
              if v != d.toNat && v != a.toNat then
                let wv1 := wrowN.getD v 0
                if wv1 > 0 then g := addEdge g (wd1 - 1) (wv1 - 1)
      | none =>
        match ins with
        | .incjlt i lim _ =>
          let wi1 := wrowK.getD i.toNat 0
          let wl1 := wrowK.getD lim.toNat 0
          if i != lim && wi1 > 0 && wl1 > 0 then
            g := addEdge g (wi1 - 1) (wl1 - 1)
          if wi1 > 0 then
            for s in instrSuccs entry n k ins do
              if s < n then
                let wrowS := wi.webAt.getD s #[]
                for v in wi.liveVars.getD s #[] do
                  if v != i.toNat then
                    let wv1 := wrowS.getD v 0
                    if wv1 > 0 then g := addEdge g (wi1 - 1) (wv1 - 1)
        | .call fnIdx _ retBase =>
          if k + 1 < n then
            match fns[fnIdx.toNat]? with
            | none => pure ()
            | some callee =>
              let rc := callee.retCount.toNat
              let wrowN := wi.webAt.getD (k + 1) #[]
              let lvN := wi.liveVars.getD (k + 1) #[]
              for i in [:rc] do
                let wd1 := wrowN.getD (retBase.toNat + i) 0
                if wd1 > 0 then
                  for v in lvN do
                    if !(inRange retBase.toNat rc v) then
                      let wv1 := wrowN.getD v 0
                      if wv1 > 0 then g := addEdge g (wd1 - 1) (wv1 - 1)
        | _ =>
          if k + 1 < n then
            let wrowN := wi.webAt.getD (k + 1) #[]
            let lvN := wi.liveVars.getD (k + 1) #[]
            match instrDef1? ins, instrDef0? ins with
            | some d1, some d0 =>
              let w0 := wrowN.getD d0.toNat 0
              let w1 := wrowN.getD d1.toNat 0
              if d0 != d1 && w0 > 0 && w1 > 0 then
                g := addEdge g (w0 - 1) (w1 - 1)
              for wd1 in [w0, w1] do
                if wd1 > 0 then
                  for v in lvN do
                    if v != d0.toNat && v != d1.toNat then
                      let wv1 := wrowN.getD v 0
                      if wv1 > 0 then g := addEdge g (wd1 - 1) (wv1 - 1)
            | none, some d0 =>
              let wd1 := wrowN.getD d0.toNat 0
              if wd1 > 0 then
                for v in lvN do
                  if v != d0.toNat then
                    let wv1 := wrowN.getD v 0
                    if wv1 > 0 then g := addEdge g (wd1 - 1) (wv1 - 1)
            | _, _ => pure ()
            -- Preserve `Fuse` `ld4x`/`st4x`/`ld1x`/`st1x` patterns & unlock `incjlt`.
            match ins with
            | .addI u i imm m0 =>
              if m0 == fullMask64 then
                let wu1 := wrowN.getD u.toNat 0
                let wi1 := wrowK.getD i.toNat 0
                let nextIsCmp := match slice.getD (k + 1) .trap with
                  | .cmp .. => imm == 1
                  | _ => false
                if nextIsCmp then
                  if wu1 > 0 && wi1 > 0 && wu1 != wi1 then
                    ph := ph.push (wu1 - 1, wi1 - 1)
                else
                  let (k1, uSrc) := match slice.getD (k + 1) .trap with
                    | .zext u' a' | .mov u' a' =>
                      if a' == u && k + 2 < n then (k + 2, u') else (k + 1, u)
                    | _ => (k + 1, u)
                  match slice.getD k1 .trap with
                  | .shlI t u' 2 m1 =>
                    if u' == uSrc && m1 == fullMask64 && k1 + 2 < n then
                      let isMem : Bool :=
                        match slice.getD (k1 + 1) .trap, slice.getD (k1 + 2) .trap with
                        | .addM .., .ld4 .. | .addM .., .st4 .. => true
                        | _, _ => false
                      if isMem == true then
                        if wu1 > 0 && wi1 > 0 then g := addEdge g (wu1 - 1) (wi1 - 1)
                        let wt1 := (wi.webAt.getD (k1 + 1) #[]).getD t.toNat 0
                        if wt1 > 0 && wi1 > 0 then g := addEdge g (wt1 - 1) (wi1 - 1)
                  | .addM .. =>
                    let isMem1 : Bool := match slice.getD (k1 + 1) .trap with
                      | .ld1 .. | .st1 .. => true
                      | _ => false
                    if isMem1 == true && wu1 > 0 && wi1 > 0 then
                      g := addEdge g (wu1 - 1) (wi1 - 1)
                  | _ => pure ()
            | .shlI t i 2 m1 =>
              if m1 == fullMask64 && k + 2 < n then
                let isMem : Bool :=
                  match slice.getD (k + 1) .trap, slice.getD (k + 2) .trap with
                  | .addM .., .ld4 .. | .addM .., .st4 .. => true
                  | _, _ => false
                if isMem == true then
                  let wt1 := wrowN.getD t.toNat 0
                  let wi1 := wrowK.getD i.toNat 0
                  if wt1 > 0 && wi1 > 0 then g := addEdge g (wt1 - 1) (wi1 - 1)
            | _ => pure ()
    return (g, ph, cps)
  ⟨numWebs, preColor, webWeight, adj, prefHints, copies, slices, inMultiSlice, retBaseW⟩

/-- Result of copy/`zext` coalescing over webs. -/
structure CoalResult where
  par : Array Nat
  preColor : Array (Option Nat)
  weight : Array Nat
  adj : Array (Array Nat)
  hints : Array (Array Nat)

/-- Check conservative Briggs pressure guard when merging two high-degree non-`zext` webs whose
source stays live. -/
def briggsOk (adj : Array (Array Nat)) (par : Array Nat) (u v : Nat) : Bool :=
  let au := adj.getD u #[]
  let av := adj.getD v #[]
  if au.size + av.size < 16 then true
  else
    Id.run do
      let mut hi := 0
      for nb in au do
        let r := ufFind par nb
        if r != u && r != v && (adj.getD r #[]).size ≥ 16 then
          hi := hi + 1
      for nb in av do
        let r := ufFind par nb
        if r != u && r != v && !(hasEdge adj u r) && (adj.getD r #[]).size ≥ 16 then
          hi := hi + 1
      return hi < 16

/-- Greedily coalesce weighted `.mov`/`.zext` pairs using small-to-large adjacency merging. -/
def coalesceWebs (gd : GraphData) : CoalResult :=
  let sorted := gd.copies.qsort fun a b =>
    if a.weight != b.weight then a.weight > b.weight
    else if a.isZext != b.isZext then a.isZext
    else a.deadSrc && !b.deadSrc
  let (par, preC, wt, adj, hints) := Id.run do
    let mut p := Array.range gd.numWebs
    let mut pre := gd.preColor
    let mut wts := gd.webWeight
    let mut g := gd.adj
    let mut h : Array (Array Nat) := Array.replicate gd.numWebs #[]
    for c in sorted do
      let ru := ufFind p c.wd
      let rv := ufFind p c.wa
      if ru != rv then
        let multiOk := !(gd.inMultiSlice.getD ru false) && !(gd.inMultiSlice.getD rv false)
        let preOk := match pre.getD ru none, pre.getD rv none with
          | some p1, some p2 => p1 == p2
          | _, _ => true
        let noInt := !(hasEdge g ru rv)
        let pressOk := c.isZext || c.deadSrc || briggsOk g p ru rv
        if multiOk && preOk && noInt && pressOk then
          let (keep, drop) :=
            if (g.getD ru #[]).size ≥ (g.getD rv #[]).size then (ru, rv) else (rv, ru)
          p := p.setIfInBounds drop keep
          let newPre := match pre.getD keep none with
            | some x => some x
            | none => pre.getD drop none
          pre := pre.setIfInBounds keep newPre
          wts := wts.setIfInBounds keep (wts.getD keep 0 + wts.getD drop 0)
          for nb in g.getD drop #[] do
            let rnb := ufFind p nb
            if rnb != keep then
              g := addEdge g keep rnb
        else if noInt then
          h := pushAt h ru rv
          h := pushAt h rv ru
    -- Include `incjlt` soft preference hints on non-interfering roots.
    for (u, v) in gd.prefHints do
      let ru := ufFind p u
      let rv := ufFind p v
      if ru != rv && !(hasEdge g ru rv) then
        h := pushAt h ru rv
        h := pushAt h rv ru
    -- Flatten `par` and root-normalize `adj` once so coloring needs zero `ufFind` calls.
    let mut flatP := Array.replicate gd.numWebs 0
    for w in [:gd.numWebs] do
      flatP := flatP.setIfInBounds w (ufFind p w)
    let mut flatG : Array (Array Nat) := Array.replicate gd.numWebs #[]
    for w in [:gd.numWebs] do
      if flatP.getD w w == w then
        let mut nbs : Array Nat := #[]
        for nb in g.getD w #[] do
          let rnb := flatP.getD nb nb
          if rnb != w && !nbs.contains rnb then nbs := nbs.push rnb
        flatG := flatG.setIfInBounds w nbs
    return (flatP, pre, wts, flatG, h)
  ⟨par, preC, wt, adj, hints⟩

/-- A coloring unit: either a single coalesced web or a contiguous multi-slot slice group. -/
structure ColorUnit where
  members : Array (Nat × Nat)
  weight : Nat
  deg : Nat
  repId : Nat

/-- Fuel-bounded offset Union-Find lookup returning `(root, offset)`. -/
def findSliceOffFuel : Nat → Array Nat → Array Int → Nat → Int → Nat × Int
  | 0, _, _, cur, acc => (cur, acc)
  | f + 1, par, off, cur, acc =>
    let p := par.getD cur cur
    if p == cur then (cur, acc)
    else findSliceOffFuel f par off p (acc + off.getD cur 0)

/-- Group overlapping multi-slot slices into offset-consistent `ColorUnit`s, returning `none` if
contradictory slice offsets exist. -/
def buildColorUnits (gd : GraphData) (cr : CoalResult) : Option (Array ColorUnit) :=
  -- Assign each slice member an offset relative to its slice-group leader.
  let (gPar, gOff, ok) := Id.run do
    let mut gp := Array.range gd.numWebs
    let mut goff : Array Int := Array.replicate gd.numWebs 0
    let mut valid := true
    for sl in gd.slices do
      if sl.size ≥ 2 then
        let w0 := ufFind cr.par (sl.getD 0 0)
        for i in [1 : sl.size] do
          let wi := ufFind cr.par (sl.getD i 0)
          let (r0, o0) := findSliceOffFuel gp.size gp goff w0 0
          let (ri, oi) := findSliceOffFuel gp.size gp goff wi 0
          let delta : Int := o0 + (i : Int) - oi
          if r0 == ri then
            if delta != 0 then valid := false
          else
            gp := gp.setIfInBounds ri r0
            goff := goff.setIfInBounds ri delta
    return (gp, goff, valid)
  if !ok then none
  else
    let grouped := Id.run do
      let mut buckets : Array (Array (Nat × Int)) := Array.replicate gd.numWebs #[]
      for w in [:gd.numWebs] do
        if cr.par.getD w w == w then
          let (r, o) := findSliceOffFuel gPar.size gPar gOff w 0
          buckets := pushAt buckets r (w, o)
      let mut units : Array ColorUnit := #[]
      for r in [:gd.numWebs] do
        let b := buckets.getD r #[]
        if b.size > 0 then
          let mut minOff : Int := (b.getD 0 (0, 0)).2
          for (_, o) in b do
            if o < minOff then minOff := o
          let mut mems : Array (Nat × Nat) := Array.mkEmpty b.size
          let mut totW := 0
          let mut totD := 0
          for (w, o) in b do
            mems := mems.push (w, (o - minOff).toNat)
            totW := totW + cr.weight.getD w 0
            totD := totD + (cr.adj.getD w #[]).size
          units := units.push ⟨mems, totW, totD, r⟩
      return units
    some grouped

/-- Check whether assigning `base + off` to every `(w, off) ∈ mems` avoids all colored neighbors
(uses flattened `cr.adj` with zero `ufFind` calls). -/
def baseValid (cr : CoalResult) (colors : Array (Option Nat))
    (mems : Array (Nat × Nat)) (base : Nat) : Bool :=
  mems.all fun (w, off) =>
    let c := base + off
    (cr.adj.getD w #[]).all fun rnb =>
      colors.getD rnb none != some c

/-- Weighted greedy graph coloring prioritizing unboxed `R16` physical slots `0..15` first. -/
def colorUnits (gd : GraphData) (cr : CoalResult) (units : Array ColorUnit) :
    Option (Array Nat) :=
  let sorted := units.qsort fun a b =>
    if a.weight != b.weight then a.weight > b.weight
    else if a.deg != b.deg then a.deg > b.deg
    else a.repId < b.repId
  Id.run do
    let mut colors : Array (Option Nat) := Array.replicate gd.numWebs none
    let mut ok := true
    -- Pass 1: assign any unit containing a pre-colored entry argument.
    for u in sorted do
      let mut fixedBase : Option Nat := none
      for (w, off) in u.members do
        match cr.preColor.getD w none with
        | some p =>
          if p < off then ok := false
          else
            let b := p - off
            match fixedBase with
            | none => fixedBase := some b
            | some b0 => if b0 != b then ok := false
        | none => pure ()
      match fixedBase with
      | some b =>
        if !(baseValid cr colors u.members b) then ok := false
        else
          for (w, off) in u.members do
            colors := colors.setIfInBounds w (some (b + off))
      | none => pure ()
    if !ok then return none
    -- Pass 2: greedily color remaining units in decreasing dynamic-weight order.
    for u in sorted do
      let firstW := (u.members.getD 0 (0, 0)).1
      if (colors.getD firstW none).isNone then
        let mut maxOff := 0
        for (_, off) in u.members do
          if off > maxOff then maxOff := off
        let span := maxOff + 1
        -- Collect preferred base colors from copy & `incjlt` hints.
        let mut prefs : Array Nat := #[]
        for (w, off) in u.members do
          for hw in cr.hints.getD w #[] do
            let rhw := cr.par.getD hw hw
            match colors.getD rhw none with
            | some hc =>
              if hc ≥ off then
                let b := hc - off
                if !prefs.contains b then prefs := prefs.push b
            | none => pure ()
        -- Fast forbidden-base bitmask for `b < 64` + exact fallback for `b ≥ 64`.
        let mut forbMask : UInt64 := 0
        let mut hasHigh := false
        for (w, off) in u.members do
          for rnb in cr.adj.getD w #[] do
            match colors.getD rnb none with
            | some nc =>
              if nc ≥ off then
                let fb := nc - off
                if fb < 64 then forbMask := forbMask ||| (1 <<< (UInt64.ofNat fb))
                else hasHigh := true
            | none => pure ()
        let isValidB (b : Nat) : Bool :=
          if b < 64 then (forbMask &&& (1 <<< (UInt64.ofNat b))) == 0
          else if !hasHigh then true
          else baseValid cr colors u.members b
        let pickBase : Option Nat := Id.run do
          -- 1. Preferred base inside `R16` (`base + span ≤ 16`).
          for b in prefs do
            if b + span ≤ 16 && isValidB b then
              return some b
          -- 2. Smallest valid base inside `R16`.
          for b in [:16] do
            if b + span ≤ 16 && isValidB b then
              return some b
          -- 3. Preferred spill base (`≥ 16`).
          for b in prefs do
            if isValidB b then
              return some b
          -- 4. Smallest valid spill base (`0 .. gd.numWebs + span + 16`).
          let lim := gd.numWebs + span + 16
          for b in [:lim] do
            if isValidB b then
              return some b
          return none
        match pickBase with
        | none => ok := false
        | some b =>
          for (w, off) in u.members do
            colors := colors.setIfInBounds w (some (b + off))
    if !ok then return none
    let mut out := Array.replicate gd.numWebs 0
    for w in [:gd.numWebs] do
      let rw := cr.par.getD w w
      out := out.setIfInBounds w ((colors.getD rw none).getD 0)
    return some out

/-- Pick the smallest physical slot not appearing in `used` (up to `used.size + 1`). -/
def firstFreeColor (used : Array Nat) : Nat :=
  let rec loop (fuel c : Nat) : Nat :=
    match fuel with
    | 0 => c
    | f + 1 => if used.contains c then loop f (c + 1) else c
  loop (used.size + 2) 0

/-- Candidate per-function slot-allocation result (before validation). -/
structure AllocOut where
  newNumSlots : UInt16
  cmap : Array (Array Slot)
  pre : Array Instr
  pcMap : Array Nat

/-- Untrusted per-function slot allocator: computes loop-weighted live-range coloring, eliminates
coalesced `.mov`/`.zext` copies, emits `pre`/`pcMap`/`cmap`, and shrinks `numSlots`. -/
def allocFn (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Option AllocOut :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let pcWeights := computePcWeights fn.entry.toNat slice
  let wi := buildWebs fns fn slice liveIn
  let gd := buildGraph fns fn slice liveIn wi pcWeights
  let cr := coalesceWebs gd
  match buildColorUnits gd cr with
  | none => none
  | some units =>
    match colorUnits gd cr units with
    | none => none
    | some col =>
      let cmap := Id.run do
        let mut cm : Array (Array Slot) := Array.mkEmpty n
        for k in [:n] do
          let wrow := wi.webAt.getD k #[]
          let mut crow := Array.replicate ns (0 : Slot)
          for v in wi.liveVars.getD k #[] do
            let w1 := wrow.getD v 0
            if w1 > 0 then
              let c := col.getD (w1 - 1) 0
              crow := crow.setIfInBounds v (UInt16.ofNat c)
          cm := cm.push crow
        return cm
      let (pre, pcMap) := Id.run do
        let mut out : Array Instr := Array.mkEmpty n
        let mut pm := Array.replicate n 0
        for k in [:n] do
          let ins := slice.getD k .trap
          let row := cmap.getD k #[]
          pm := pm.setIfInBounds k out.size
          let elim := match isCopyInstr ins with
            | some (d, a) =>
              if k + 1 < n then
                let nextLive := liveIn.getD (k + 1) #[]
                let nextRow := cmap.getD (k + 1) #[]
                !(nextLive.getD d.toNat false) ||
                  nextRow.getD d.toNat 0 == row.getD a.toNat 0
              else false
            | none => false
          if !elim then
            let liveNextRow := if k + 1 < n then cmap.getD (k + 1) #[] else #[]
            let liveNextVars := if k + 1 < n then wi.liveVars.getD (k + 1) #[] else #[]
            let liveNextB := if k + 1 < n then liveIn.getD (k + 1) #[] else #[]
            let mkUsedThru : Unit → Array Nat := fun () => Id.run do
              let mut u : Array Nat := Array.mkEmpty liveNextVars.size
              for v in liveNextVars do
                if !(isDefSlot fns ins v) then
                  u := u.push (row.getD v 0).toNat
              return u
            let mut d0 : Slot := 0
            let mut d1 : Slot := 0
            let mut argB : Slot := 0
            let mut retB : Slot := 0
            let mut resB : Slot := 0
            match ins with
            | .incjlt i _ _ =>
              d0 := row.getD i.toNat 0
            | .call fnIdx argBase retBase =>
              match fns[fnIdx.toNat]? with
              | none => pure ()
              | some callee =>
                argB := if callee.arity.toNat == 0 then 0 else row.getD argBase.toNat 0
                let rc := callee.retCount.toNat
                if rc == 0 then
                  retB := 0
                else if rc == 1 then
                  if liveNextB.getD retBase.toNat false then
                    retB := liveNextRow.getD retBase.toNat 0
                  else
                    retB := UInt16.ofNat (firstFreeColor (mkUsedThru ()))
                else
                  match gd.retSliceBaseWeb.getD k none with
                  | some w0 => retB := UInt16.ofNat (col.getD w0 0)
                  | none => retB := 0
            | .ret resBase =>
              resB := if fn.retCount.toNat == 0 then 0 else row.getD resBase.toNat 0
            | _ =>
              match instrDef1? ins, instrDef0? ins with
              | some sd1, some sd0 =>
                let l0 := liveNextB.getD sd0.toNat false
                let l1 := liveNextB.getD sd1.toNat false
                if sd0 == sd1 then
                  let c := if l1 then liveNextRow.getD sd1.toNat 0
                    else UInt16.ofNat (firstFreeColor (mkUsedThru ()))
                  d0 := c
                  d1 := c
                else
                  let usedThru := if l0 && l1 then #[] else mkUsedThru ()
                  let c0 := if l0 then (liveNextRow.getD sd0.toNat 0).toNat
                    else
                      let excl := if l1 then
                        usedThru.push (liveNextRow.getD sd1.toNat 0).toNat
                      else usedThru
                      firstFreeColor excl
                  let c1 := if l1 then (liveNextRow.getD sd1.toNat 0).toNat
                    else firstFreeColor (usedThru.push c0)
                  d0 := UInt16.ofNat c0
                  d1 := UInt16.ofNat c1
              | none, some sd0 =>
                if liveNextB.getD sd0.toNat false then
                  d0 := liveNextRow.getD sd0.toNat 0
                else
                  d0 := UInt16.ofNat (firstFreeColor (mkUsedThru ()))
              | _, _ => pure ()
            let ins' := remapSlots (fun s => row.getD s.toNat 0) d0 d1 argB retB resB ins
            out := out.push ins'
        return (out, pm)
      let maxReq := Id.run do
        let mut mx := fn.arity.toNat
        for k in [:n] do
          let crow := cmap.getD k #[]
          for v in wi.liveVars.getD k #[] do
            mx := max mx ((crow.getD v 0).toNat + 1)
        for ins' in pre do
          mx := max mx (slotReqOf fns fn.retCount.toNat ins')
        return mx
      if maxReq < 65536 then
        some ⟨UInt16.ofNat maxReq, cmap, pre, pcMap⟩
      else
        none

/-! ## 4. Whole-Program Validated Pass (`slotAlloc`) -/

/-- Per-function validated slot-allocation result (keeps only compact emission arrays). -/
structure FnSlotBuild where
  fn : FnInfo
  newNumSlots : UInt16
  pre : Array Instr
  pcMap : Array Nat

/-- Identity fallback candidate for a single function `fn` (preserves slots and code verbatim). -/
def identityAlloc (fn : FnInfo) (slice : Array Instr) : AllocOut :=
  let idRow := (Array.range fn.numSlots.toNat).map UInt16.ofNat
  ⟨fn.numSlots, Array.replicate slice.size idRow, slice, Array.range slice.size⟩

/-- Select and validate the per-function slot allocation candidate (falling back to
`identityAlloc` if the heuristic fails validation). -/
def chooseSlotFn (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Option (AllocOut × Bool) :=
  let fallback : Option (AllocOut × Bool) :=
    let idOut := identityAlloc fn slice
    if checkFnSlotAlloc fns fn idOut.newNumSlots slice liveIn idOut.cmap idOut.pre idOut.pcMap then
      some (idOut, false)
    else none
  match allocFn fns fn slice liveIn with
  | some out =>
    if checkFnSlotAlloc fns fn out.newNumSlots slice liveIn out.cmap out.pre out.pcMap then
      let chg := out.pre.size < slice.size || out.newNumSlots < fn.numSlots || out.pre != slice
      some (out, chg)
    else fallback
  | none => fallback

/-- Validate and select per-function slot allocation with per-function fail-safe fallback. -/
def buildAllSlotFns (P : Prog) (i : Nat) (acc : Array FnSlotBuild) (tot : Nat)
    (anyChanged : Bool) : Option (Array FnSlotBuild × Nat) :=
  if h : i < P.fns.size then
    let fn := P.fns[i]
    let slice := extractSlice P.code fn
    let liveIn := computeLiveHints P.fns fn slice
    if !(checkFnLive P.fns fn slice liveIn) then none
    else
      match chooseSlotFn P.fns fn slice liveIn with
      | none => none
      | some (out, chg) =>
        buildAllSlotFns P (i + 1)
          (acc.push ⟨fn, out.newNumSlots, out.pre, out.pcMap⟩)
          (tot + out.pre.size) (anyChanged || chg)
  else
    if anyChanged && tot < 2 ^ 32 then some (acc, tot) else none
  termination_by P.fns.size - i

/-- Emit target-remapped global bytecode and updated `FnInfo` table (with shrunk `numSlots`). -/
def emitAllSlotFns (fnNames : Array String) (builds : Array FnSlotBuild) (i newEntry : Nat)
    (codeAcc : Array Instr) (fnsAcc : Array FnInfo) : Prog :=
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
    emitAllSlotFns fnNames builds (i + 1) (newEntry + b.pre.size)
      (codeAcc ++ remapped) (fnsAcc.push fn')
  else
    { code := codeAcc, fns := fnsAcc, fnNames := fnNames }
  termination_by builds.size - i

/-- Post-compile verified bytecode liveness slot-coloring & copy/`zext` coalescing pass.
Composes cleanly before `FastInterp.fuse` (`fuse (slotAlloc P)`). Returns `P` unchanged if
`P` is not well-formed/closed, validation fails, or no function improves. -/
def slotAlloc (P : Prog) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else
    match buildAllSlotFns P 0 #[] 0 false with
    | none => P
    | some (builds, _) => emitAllSlotFns P.fnNames builds 0 0 #[] #[]

end LeanQbe.T.FastInterp
