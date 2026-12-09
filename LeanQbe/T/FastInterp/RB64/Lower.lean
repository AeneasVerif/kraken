/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.Fuse

/-!
# Analysis-Free Exact Lowering `RB64 → FastInterp.Prog` (`LeanQbe.T.FastInterp.RB64.Lower`)

Implements the deterministic, liveness-free, constant-analysis-free lowering from `RB64.Prog`
into FastInterp LIR (`FastInterp.Prog`):
* `tryWindow` matches exact multi-instruction idioms (`W2`, `W2'`, `W2''`, `W3`, `W4`) using only
  strictly in-place destinations or syntactically validated window-private scratch slots in
  `[privBase, numSlots)`.
* `fnPrivOk` / `Prog.privOk` performs a linear syntactic scan checking that every slot `≥ privBase`
  is only touched inside a recognized window and never overlaps `bcall`/`bret` ranges. If a
  function fails `fnPrivOk`, `lowerFnSlice0` falls back cleanly to window-free lowering using a
  fresh scratch slot at `numSlots`.
* `lowerOne` maps all 81 `RB64.Instr` constructors 1:1 (or via exact 2–3 op sequences):
  - `sraizw` lowers to `[.ashrI d a amt 32 mask64, .trunc d d mask32]` (preserving hot opcodes and
    avoiding cold `op 255` escapes).
  - Division intrinsics (`udivt`, `uremt`, `sdivt`, `sremt`, `udivz`, `sdivz`) lower 1:1 onto
    FastInterp `.udiv`/`.urem`/`.sdiv`/`.srem`/`.udiv0`/`.sdiv0`.
* Guards both `outNumSlots < 65536` and total lowered `code.size < 2^32`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-- Errors returned by `RB64.lower` / `RB64.lowerPar`. -/
inductive LowerError where
  | badProg
  | invalidPrivBase (fnIdx : Nat)
  | slotOverflow (fnIdx : Nat)
  | codeOverflow
  deriving DecidableEq, Repr, Inhabited

/-- Window family tag for lowering diagnostics and static gates. -/
inductive WindowKind where
  | w2
  | w2p
  | w2pp
  | w3
  | w4
  deriving DecidableEq, Repr, Inhabited

/-- Per-window-family hit counters collected during `RB64` lowering. -/
structure WindowStats where
  w2 : Nat := 0
  w2p : Nat := 0
  w2pp : Nat := 0
  w3 : Nat := 0
  w4 : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Record one window hit of kind `k`. -/
def WindowStats.bump (st : WindowStats) : WindowKind → WindowStats
  | .w2 => { st with w2 := st.w2 + 1 }
  | .w2p => { st with w2p := st.w2p + 1 }
  | .w2pp => { st with w2pp := st.w2pp + 1 }
  | .w3 => { st with w3 := st.w3 + 1 }
  | .w4 => { st with w4 := st.w4 + 1 }

/-- Combine two `WindowStats` records componentwise. -/
def WindowStats.add (a b : WindowStats) : WindowStats :=
  { w2 := a.w2 + b.w2
    w2p := a.w2p + b.w2p
    w2pp := a.w2pp + b.w2pp
    w3 := a.w3 + b.w3
    w4 := a.w4 + b.w4 }

/-- Total number of window fusions recorded. -/
def WindowStats.total (st : WindowStats) : Nat :=
  st.w2 + st.w2p + st.w2pp + st.w3 + st.w4

/-- Extract function body `[fn.entry, fn.entry + fn.codeLen)` as a local instruction array. -/
def extractSlice (code : Array Instr) (fn : FnInfo) : Array Instr :=
  (Array.range fn.codeLen.toNat).map fun k => code.getD (fn.entry.toNat + k) .trap

/-- Mark local offsets in `slice` that are branch/jump targets within `[entry, entry + size)`. -/
def computeTargets (entry : Nat) (slice : Array Instr) : Array Bool :=
  slice.foldl (init := Array.replicate slice.size false) fun arr ins =>
    match ins.tgt? with
    | none => arr
    | some tgt =>
      if entry ≤ tgt.toNat then
        arr.setIfInBounds (tgt.toNat - entry) true
      else
        arr

/-- Check that offsets `(k + 1) .. (k + len - 1)` are not jump targets. -/
def noInteriorTgt (targets : Array Bool) (k len : Nat) : Bool :=
  match len with
  | 0 | 1 => true
  | 2 => !(targets.getD (k + 1) true)
  | 3 => !(targets.getD (k + 1) true) && !(targets.getD (k + 2) true)
  | 4 =>
    !(targets.getD (k + 1) true) &&
    !(targets.getD (k + 2) true) &&
    !(targets.getD (k + 3) true)
  | _ => false

/-- Instructions whose `lowerOne` expansion requires a scratch slot. -/
def needsScratch : Instr → Bool
  | .blt .. | .bge .. => true
  | .sh _ _ disp => disp != 0
  | _ => false

/-- Match sign-extension instruction, returning `(dst, src, fiShift, mask, loSigned, hiSigned)`. -/
def matchSext? : Instr → Option (Slot × Slot × UInt8 × UInt64 × Int64 × Int64)
  | .sextb d a => some (d, a, 56, 0xff, -128, 127)
  | .sexth d a => some (d, a, 48, 0xffff, -32768, 32767)
  | .sextw d a => some (d, a, 32, mask32, -2147483648, 2147483647)
  | _ => none

/-- Match a 4-instruction `W2'` signed reg-reg comparison window (`sge`/`sle` at width 8/16/32). -/
def tryWindow4 (slice : Array Instr) (targets : Array Bool) (privBase : Slot) (k : Nat) :
    Option (Nat × WindowKind × List FastInterp.Instr) :=
  let pb := privBase.toNat
  let isNorm (s : Slot) := s.toNat < pb
  let isPriv (s : Slot) := pb ≤ s.toNat
  if h4 : k + 4 ≤ slice.size then
    if noInteriorTgt targets k 4 then
      match matchSext? (slice[k]'(by omega)), matchSext? (slice[k + 1]'(by omega)),
          slice[k + 2]'(by omega), slice[k + 3]'(by omega) with
      | some (d, a, sh1, _, _, _), some (s, b, sh2, _, _, _),
        .slt d1 x y, .xori d2 d3 1 =>
        if sh1 == sh2 && d1 == d && d2 == d && d3 == d &&
            isNorm d && isNorm a && isNorm b && isPriv s && d != b then
          if x == d && y == s then
            some (4, .w2p, [.cmp 9 d a b sh1])
          else if x == s && y == d then
            some (4, .w2p, [.cmp 7 d a b sh1])
          else none
        else none
      | _, _, _, _ => none
    else none
  else none

/-- Match a 3-instruction window (`W2` signed-imm `sge`, `W2'` signed-reg `slt`/`sgt`,
or `W2''` sub-64 signed branch `blt`/`bge`). -/
def tryWindow3 (slice : Array Instr) (targets : Array Bool) (privBase : Slot) (k : Nat) :
    Option (Nat × WindowKind × List FastInterp.Instr) :=
  let pb := privBase.toNat
  let isNorm (s : Slot) := s.toNat < pb
  let isPriv (s : Slot) := pb ≤ s.toNat
  if h3 : k + 3 ≤ slice.size then
    if noInteriorTgt targets k 3 then
      let i0 := slice[k]'(by omega)
      let i1 := slice[k + 1]'(by omega)
      let i2 := slice[k + 2]'(by omega)
      match matchSext? i0 with
      | none => none
      | some (d0, a, sh1, mask1, lo1, hi1) =>
        match i1, i2 with
        | .slti d1 d2 imm, .xori d3 d4 1 =>
          if d1 == d0 && d2 == d0 && d3 == d0 && d4 == d0 &&
              isNorm d0 && isNorm a && lo1 ≤ imm.toInt64 && imm.toInt64 ≤ hi1 then
            some (3, .w2, [.cmpI 9 d0 a (imm &&& mask1) sh1])
          else none
        | _, _ =>
          match matchSext? i1 with
          | none => none
          | some (s, b, sh2, _, _, _) =>
            if sh1 != sh2 || !(isNorm a && isNorm b && isPriv s) then none
            else
              match i2 with
              | .slt d1 x y =>
                if d1 == d0 && isNorm d0 && d0 != b then
                  if x == d0 && y == s then some (3, .w2p, [.cmp 6 d0 a b sh1])
                  else if x == s && y == d0 then some (3, .w2p, [.cmp 8 d0 a b sh1])
                  else none
                else none
              | .blt x y tgt =>
                if isPriv d0 && d0 != s && x == d0 && y == s then
                  some (3, .w2pp, [.cmp 6 d0 a b sh1, .jnz d0 tgt])
                else none
              | .bge x y tgt =>
                if isPriv d0 && d0 != s && x == d0 && y == s then
                  some (3, .w2pp, [.cmp 9 d0 a b sh1, .jnz d0 tgt])
                else none
              | _ => none
    else none
  else none

/-- Match a 2-instruction in-place window (`W2` signed-imm `slt`, `W3` composites, `W4` Zbb). -/
def tryWindow2 (slice : Array Instr) (targets : Array Bool) (privBase : Slot) (k : Nat) :
    Option (Nat × WindowKind × List FastInterp.Instr) :=
  let pb := privBase.toNat
  let isNorm (s : Slot) := s.toNat < pb
  if h2 : k + 2 ≤ slice.size then
    if noInteriorTgt targets k 2 then
      let i0 := slice[k]'(by omega)
      let i1 := slice[k + 1]'(by omega)
      match matchSext? i0, i1 with
      | some (d, a, sh, mask, lo, hi), .slti d1 d2 imm =>
        if d1 == d && d2 == d && isNorm d && isNorm a &&
            lo ≤ imm.toInt64 && imm.toInt64 ≤ hi then
          some (2, .w2, [.cmpI 6 d a (imm &&& mask) sh])
        else none
      | _, _ =>
        match i0, i1 with
        | .sltu d a b, .xori d1 d2 1 =>
          if d1 == d && d2 == d && isNorm d && isNorm a && isNorm b then
            some (2, .w3, [.cmp 5 d a b 0])
          else none
        | .sltiu d a imm, .xori d1 d2 1 =>
          if d1 == d && d2 == d && isNorm d && isNorm a then
            if imm == 1 then some (2, .w3, [.cmpI 1 d a 0 0])
            else some (2, .w3, [.cmpI 5 d a imm 0])
          else none
        | .slt d a b, .xori d1 d2 1 =>
          if d1 == d && d2 == d && isNorm d && isNorm a && isNorm b then
            some (2, .w3, [.cmp 9 d a b 0])
          else none
        | .slti d a imm, .xori d1 d2 1 =>
          if d1 == d && d2 == d && isNorm d && isNorm a then
            some (2, .w3, [.cmpI 9 d a imm 0])
          else none
        | .xori d a imm, .sltiu d1 d2 1 =>
          if d1 == d && d2 == d && isNorm d && isNorm a then
            some (2, .w3, [.cmpI 0 d a imm 0])
          else none
        | .clz d a, .addi d1 d2 imm =>
          if d1 == d && d2 == d && isNorm d && isNorm a && (0 - imm) < 64 then
            some (2, .w4, [.clz d a (UInt8.ofNat (0 - imm).toNat)])
          else none
        | .ori d a imm, .ctz d1 d2 =>
          if d1 == d && d2 == d && isNorm d && isNorm a &&
              imm != 0 && (imm &&& (imm - 1)) == 0 then
            let bw := ctz64 imm
            if 1 ≤ bw && bw < 64 then
              some (2, .w4, [.ctz d a (UInt8.ofNat bw.toNat)])
            else none
          else none
        | .rev8 d a, .srli d1 d2 amt =>
          if d1 == d && d2 == d && isNorm d && isNorm a && amt < 64 then
            some (2, .w4, [.bswap d a amt])
          else none
        | _, _ => none
    else none
  else none

/-- Try matching the longest exact lowering window at local offset `k` (`4 → 3 → 2`). -/
def tryWindow (slice : Array Instr) (targets : Array Bool) (privBase : Slot) (k : Nat) :
    Option (Nat × WindowKind × List FastInterp.Instr) :=
  match tryWindow4 slice targets privBase k with
  | some r => some r
  | none =>
    match tryWindow3 slice targets privBase k with
    | some r => some r
    | none => tryWindow2 slice targets privBase k

/-- Linear syntactic scan verifying that outside recognized windows no instruction touches any
slot `≥ fn.privBase` (including `bcall`/`bret` ranges). -/
def fnPrivOkLoop (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (targets : Array Bool) (k : Nat) : Bool :=
  if hk : k < slice.size then
    match tryWindow slice targets fn.privBase k with
    | some (len, _, _) =>
      if 0 < len then
        fnPrivOkLoop fns fn slice targets (k + len)
      else
        false
    | none =>
      (slice[k]'hk).privFree fns fn && fnPrivOkLoop fns fn slice targets (k + 1)
  else
    true
termination_by slice.size - k

/-- Syntactic window-private slot discipline check for a single function `fn`. -/
def fnPrivOk (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (targets : Array Bool) : Bool :=
  fn.arity.toNat ≤ fn.privBase.toNat &&
  fn.privBase.toNat ≤ fn.numSlots.toNat &&
  fnPrivOkLoop fns fn slice targets 0

/-- Syntactic window-private slot discipline check across all functions in `P`. -/
def Prog.privOk (P : Prog) : Bool :=
  P.fns.all fun fn =>
    let slice := extractSlice P.code fn
    fnPrivOk P.fns fn slice (computeTargets fn.entry.toNat slice)

/-- Lower a single `RB64.Instr` to its exact `FastInterp.Instr` sequence using `scratch` only for
`blt`, `bge`, and `sh` with `disp ≠ 0`. -/
def lowerOne (scratch : Slot) (ins : Instr) : List FastInterp.Instr :=
  match ins with
  | .add d a b => [.addM d a b mask64]
  | .sub d a b => [.subM d a b mask64]
  | .and d a b => [.and d a b]
  | .or d a b => [.or d a b]
  | .xor d a b => [.xor d a b]
  | .sll d a b => [.shlM d a b 64 mask64]
  | .srl d a b => [.lshr d a b 64]
  | .sra d a b => [.ashr d a b 64 mask64]
  | .mul d a b => [.mulM d a b mask64]
  | .rol d a b => [.rotl d a b 64 mask64]
  | .ror d a b => [.rotr d a b 64 mask64]
  | .slt d a b => [.cmp 6 d a b 0]
  | .sltu d a b => [.cmp 2 d a b 0]
  | .seq d a b => [.cmp 0 d a b 0]
  | .sne d a b => [.cmp 1 d a b 0]
  | .addzw d a b => [.addM d a b mask32]
  | .subzw d a b => [.subM d a b mask32]
  | .mulzw d a b => [.mulM d a b mask32]
  | .sllzw d a b => [.shlM d a b 32 mask32]
  | .srazw d a b => [.ashr d a b 32 mask32]
  | .srlzw d a b => [.lshr d a b 32]
  | .addi d a imm =>
    if imm ≤ mask32 then [.addI d a imm mask64]
    else if (0 - imm) ≤ mask32 then [.subI d a (0 - imm) mask64]
    else [.addI d a imm mask64]
  | .andi d a imm => [.andI d a imm]
  | .ori d a imm => [.orI d a imm]
  | .xori d a imm =>
    if imm == mask64 then [.notM d a mask64]
    else [.xorI d a imm]
  | .slti d a imm => [.cmpI 6 d a imm 0]
  | .sltiu d a imm =>
    if imm == 1 then [.cmpI 0 d a 0 0]
    else [.cmpI 2 d a imm 0]
  | .addizw d a imm => [.addI d a (imm &&& mask32) mask32]
  | .sllizw d a amt => [.shlI d a amt mask32]
  | .sraizw d a amt => [.ashrI d a amt 32 mask64, .trunc d d mask32]
  | .srlizw d a amt => [.lshrI d a amt]
  | .slli d a amt => [.shlI d a amt mask64]
  | .srli d a amt => [.lshrI d a amt]
  | .srai d a amt => [.ashrI d a amt 0 mask64]
  | .rori d a amt => [.rotrI d a amt 64 mask64]
  | .mov d a => [.mov d a]
  | .movi d imm => [.movI d imm]
  | .neg d a => [.negM d a mask64]
  | .not d a => [.notM d a mask64]
  | .sextb d a => [.sext d a 56 mask64]
  | .sexth d a => [.sext d a 48 mask64]
  | .sextw d a => [.sext d a 32 mask64]
  | .zexth d a => [.andI d a 0xffff]
  | .zextw d a => [.trunc d a mask32]
  | .clz d a => [.clz d a 0]
  | .ctz d a => [.ctz d a 64]
  | .cpop d a => [.popcnt d a]
  | .rev8 d a => [.bswap d a 0]
  | .udivt d a b => [.udiv d a b]
  | .uremt d a b => [.urem d a b]
  | .sdivt d a b sh m => [.sdiv d a b sh m]
  | .sremt d a b sh m => [.srem d a b sh m]
  | .udivz d a b => [.udiv0 d a b]
  | .sdivz d a b sh m => [.sdiv0 d a b sh m]
  | .lb d b disp =>
    let ldIns : FastInterp.Instr := if disp == 0 then .ld1 d b 0xff else .ld1d d b disp 0xff
    [ldIns, .sext d d 56 mask64]
  | .lh d b disp =>
    if disp == 0 then [.ld2 d b 0xffff, .sext d d 48 mask64]
    else [.addI d b disp mask64, .ld2 d d 0xffff, .sext d d 48 mask64]
  | .lw d b disp =>
    let ldIns : FastInterp.Instr := if disp == 0 then .ld4 d b mask32 else .ld4d d b disp mask32
    [ldIns, .sext d d 32 mask64]
  | .lbu d b disp =>
    if disp == 0 then [.ld1 d b 0xff] else [.ld1d d b disp 0xff]
  | .lhu d b disp =>
    if disp == 0 then [.ld2 d b 0xffff] else [.addI d b disp mask64, .ld2 d d 0xffff]
  | .lwu d b disp =>
    if disp == 0 then [.ld4 d b mask32] else [.ld4d d b disp mask32]
  | .ld d b disp =>
    if disp == 0 then [.ld8 d b mask64] else [.ld8d d b disp mask64]
  | .sb v b disp =>
    if disp == 0 then [.st1 v b] else [.st1d v b disp]
  | .sh v b disp =>
    if disp == 0 then [.st2 v b] else [.addI scratch b disp mask64, .st2 v scratch]
  | .sw v b disp =>
    if disp == 0 then [.st4 v b] else [.st4d v b disp]
  | .sd v b disp =>
    if disp == 0 then [.st8 v b] else [.st8d v b disp]
  | .jmp tgt => [.jmp tgt]
  | .beqz c tgt => [.jeqI c 0 tgt]
  | .bnez c tgt => [.jnz c tgt]
  | .beq a b tgt => [.jeq a b tgt]
  | .bne a b tgt => [.jne a b tgt]
  | .blt a b tgt => [.cmp 6 scratch a b 0, .jnz scratch tgt]
  | .bge a b tgt => [.cmp 9 scratch a b 0, .jnz scratch tgt]
  | .bltu a b tgt => [.jult a b tgt]
  | .bgeu a b tgt => [.juge a b tgt]
  | .select d c a b => [.select d c a b]
  | .addc d0 d1 a b c => [.addc d0 d1 a b c 64 mask64]
  | .subb d0 d1 a b c => [.subb d0 d1 a b c mask64]
  | .umulw d0 d1 a b => [.umulw d0 d1 a b 64 mask64]
  | .bcall fn ab rb => [.call fn ab rb]
  | .bret rb => [.ret rb]
  | .trap => [.trap]

/-- Record `pcMap[k + j] := val` for `j < len`. -/
def fillPcMap (pm : Array Nat) (k len val : Nat) : Array Nat :=
  match len with
  | 0 => pm
  | r + 1 => fillPcMap (pm.setIfInBounds k val) (k + 1) r val

/-- Append a short list of instructions to an array accumulator. -/
def pushList (out : Array FastInterp.Instr) : List FastInterp.Instr → Array FastInterp.Instr
  | [] => out
  | x :: xs => pushList (out.push x) xs

/-- Core pure recursive loop lowering `slice` into a `0`-based `FastInterp.Instr` array,
producing `(rawOut, pcMap, stats)`. -/
def lowerSliceLoop (useWin : Bool) (slice : Array Instr) (targets : Array Bool)
    (privBase scratch : Slot) (k : Nat) (out : Array FastInterp.Instr)
    (pm : Array Nat) (st : WindowStats) :
    Array FastInterp.Instr × Array Nat × WindowStats :=
  if hk : k < slice.size then
    let curPc := out.size
    if useWin then
      match tryWindow slice targets privBase k with
      | some (len, kind, fis) =>
        if hpos : 0 < len then
          lowerSliceLoop useWin slice targets privBase scratch (k + len)
            (pushList out fis) (fillPcMap pm k len curPc) (st.bump kind)
        else
          lowerSliceLoop useWin slice targets privBase scratch (k + 1)
            (pushList out (lowerOne scratch (slice[k]'hk))) (pm.setIfInBounds k curPc) st
      | none =>
        lowerSliceLoop useWin slice targets privBase scratch (k + 1)
          (pushList out (lowerOne scratch (slice[k]'hk))) (pm.setIfInBounds k curPc) st
    else
      lowerSliceLoop useWin slice targets privBase scratch (k + 1)
        (pushList out (lowerOne scratch (slice[k]'hk))) (pm.setIfInBounds k curPc) st
  else
    (out, pm, st)
termination_by slice.size - k

/-- Lower one RB64 function slice into a `0`-based `FastInterp.Instr` slice, updated `numSlots`,
and window hit stats. Falls back to window-free lowering if `fnPrivOk` is false. -/
def lowerFnSlice0 (fns : Array FnInfo) (fnIdx : Nat) (fn : FnInfo) (slice : Array Instr) :
    Except LowerError (Array FastInterp.Instr × UInt16 × WindowStats) :=
  if !(fn.arity.toNat ≤ fn.privBase.toNat && fn.privBase.toNat ≤ fn.numSlots.toNat) then
    .error (.invalidPrivBase fnIdx)
  else
    let targets := computeTargets fn.entry.toNat slice
    let useWin := fnPrivOk fns fn slice targets
    let useScr := slice.any needsScratch
    let scratchSlot : Slot := if useWin then fn.privBase else fn.numSlots
    let outNumSlotsNat : Nat :=
      if useWin then
        if useScr && fn.privBase == fn.numSlots then fn.numSlots.toNat + 1 else fn.numSlots.toNat
      else
        if useScr then fn.numSlots.toNat + 1 else fn.numSlots.toNat
    if !(outNumSlotsNat < 65536) then
      .error (.slotOverflow fnIdx)
    else
      let (rawOut, pcMap, st) :=
        lowerSliceLoop useWin slice targets fn.privBase scratchSlot 0
          (Array.mkEmpty slice.size) (Array.replicate slice.size 0) {}
      let slice0 := rawOut.map (FastInterp.remapInstr pcMap fn.entry.toNat 0)
      .ok (slice0, UInt16.ofNat outNumSlotsNat, st)

/-- Pack `0`-based lowered slices into a `FastInterp.Prog`, enforcing `code.size < 2^32`. -/
def packLoweredSlices (fnNames : Array String) (origFns : Array FnInfo)
    (lowered : Array (Array FastInterp.Instr × UInt16 × WindowStats)) :
    Except LowerError (FastInterp.Prog × WindowStats) :=
  let tot := lowered.foldl (fun acc p => acc + p.1.size) 0
  if !(tot < 2 ^ 32 && origFns.size < 2 ^ 32) then
    .error .codeOverflow
  else
    let rec go (i entry : Nat) (codeAcc : Array FastInterp.Instr)
        (fnsAcc : Array FastInterp.FnInfo) (stAcc : WindowStats) :
        FastInterp.Prog × WindowStats :=
      if hi : i < origFns.size then
        let fn := origFns[i]'hi
        let (sl0, ns', st) := lowered.getD i (#[.trap], fn.numSlots, {})
        let remapped := FastInterp.remapFnSlice sl0 0 entry
        let fn' := fn.toFI (UInt32.ofNat entry) (UInt32.ofNat remapped.size) ns'
        go (i + 1) (entry + remapped.size)
          (remapped.foldl Array.push codeAcc) (fnsAcc.push fn') (stAcc.add st)
      else
        ({ code := codeAcc, fns := fnsAcc, fnNames := fnNames }, stAcc)
    termination_by origFns.size - i
    .ok (go 0 0 (Array.mkEmpty tot) (Array.mkEmpty origFns.size) {})

/-- Sequentially lower all functions in `P`, collecting `WindowStats`. -/
def lowerWithStats (P : Prog) : Except LowerError (FastInterp.Prog × WindowStats) :=
  if !P.wf then
    .error .badProg
  else
    let rec loop (i : Nat)
        (acc : Array (Array FastInterp.Instr × UInt16 × WindowStats)) :
        Except LowerError (Array (Array FastInterp.Instr × UInt16 × WindowStats)) :=
      if hi : i < P.fns.size then
        let fn := P.fns[i]'hi
        match lowerFnSlice0 P.fns i fn (extractSlice P.code fn) with
        | .error e => .error e
        | .ok res => loop (i + 1) (acc.push res)
      else
        .ok acc
    termination_by P.fns.size - i
    match loop 0 (Array.mkEmpty P.fns.size) with
    | .error e => .error e
    | .ok lowered => packLoweredSlices P.fnNames P.fns lowered

/-- Lower an `RB64.Prog` to `FastInterp.Prog` (analysis-free, exact). -/
def lower (P : Prog) : Except LowerError FastInterp.Prog :=
  (lowerWithStats P).map Prod.fst

/-- Greedy Longest-Processing-Time-first bucket scheduler (M1-clean, zero proof imports). -/
def lptAssignLocal (costs : Array Nat) (numBuckets : Nat) : Array (Array Nat) := Id.run do
  let k := max 1 numBuckets
  let n := costs.size
  let idxs := (Array.range n).qsort fun i j =>
    let ci := costs.getD i 0
    let cj := costs.getD j 0
    if ci != cj then ci > cj else i < j
  let mut bCosts := Array.replicate k 0
  let mut buckets : Array (Array Nat) := Array.replicate k #[]
  for idx in idxs do
    let mut best := 0
    let mut bestC := bCosts.getD 0 0
    for b in [1:k] do
      let c := bCosts.getD b 0
      if c < bestC then
        best := b
        bestC := c
    buckets := buckets.modify best (·.push idx)
    bCosts := bCosts.setIfInBounds best (bestC + costs.getD idx 0)
  return buckets

/-- Clone `RB64.FnInfo` scalar fields to isolate per-worker `Task.spawn` heaps. -/
def cloneFnInfo (fn : FnInfo) : FnInfo :=
  { entry := fn.entry + 0
    codeLen := fn.codeLen + 0
    arity := fn.arity + 0
    retCount := fn.retCount + 0
    numSlots := fn.numSlots + 0
    privBase := fn.privBase + 0 }

theorem cloneFnInfo_eq (fn : FnInfo) : cloneFnInfo fn = fn := by
  cases fn
  simp [cloneFnInfo]

theorem map_cloneFnInfo_eq (fns : Array FnInfo) : fns.map cloneFnInfo = fns := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp [cloneFnInfo_eq]

/-- Certified worker input item for `lowerParWithStats` (erased proofs, zero runtime checks). -/
structure LowerParIn (P : Prog) where
  idx : Fin P.fns.size
  fn : FnInfo
  slice : Array Instr
  hFn : fn = P.fns[idx.1]
  hSlice : slice = extractSlice P.code P.fns[idx.1]

/-- Certified worker output element for `lowerParWithStats`. -/
structure LowerParDone (P : Prog) where
  idx : Fin P.fns.size
  res : Except LowerError (Array FastInterp.Instr × UInt16 × WindowStats)
  hRes : res = lowerFnSlice0 P.fns idx.1 P.fns[idx.1] (extractSlice P.code P.fns[idx.1])

/-- Parallel `Task.spawn` lowering of `RB64.Prog` returning `(FastInterp.Prog, WindowStats)`.
Carries erased equality witnesses inside worker tasks so `lowerPar_eq` is provable in `<= std3`. -/
def lowerParWithStats (P : Prog) (workers : Nat := 24) (threshold : Nat := 16) :
    Except LowerError (FastInterp.Prog × WindowStats) :=
  if !P.wf then
    .error .badProg
  else if workers ≤ 1 || P.fns.size < threshold then
    lowerWithStats P
  else
    let n := P.fns.size
    let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
    let buckets := lptAssignLocal costs workers
    let tasks := buckets.map fun (rawB : Array Nat) =>
      let items : Array (LowerParIn P) := rawB.filterMap fun i =>
        if hi : i < n then
          let fi : Fin n := ⟨i, hi⟩
          some ⟨fi, cloneFnInfo P.fns[i], extractSlice P.code P.fns[i],
            cloneFnInfo_eq P.fns[i], rfl⟩
        else none
      Task.spawn fun () =>
        let fnsL := P.fns.map cloneFnInfo
        have hFns : fnsL = P.fns := map_cloneFnInfo_eq P.fns
        items.map fun (it : LowerParIn P) =>
          let r := lowerFnSlice0 fnsL it.idx.1 it.fn it.slice
          (⟨it.idx, r, by dsimp only [r]; rw [hFns, it.hFn, it.hSlice]⟩ : LowerParDone P)
    let results : Array (Option (LowerParDone P)) := Id.run do
      let mut out : Array (Option (LowerParDone P)) := Array.replicate n none
      for t in tasks do
        for d in t.get do
          out := out.setIfInBounds d.idx.1 (some d)
      return out
    let rec collect (i : Nat)
        (acc : Array (Array FastInterp.Instr × UInt16 × WindowStats)) :
        Except LowerError (Array (Array FastInterp.Instr × UInt16 × WindowStats)) :=
      if hi : i < P.fns.size then
        let res :=
          match results.getD i none with
          | some d =>
            if d.idx.1 == i then d.res
            else lowerFnSlice0 P.fns i (P.fns[i]'hi) (extractSlice P.code (P.fns[i]'hi))
          | none => lowerFnSlice0 P.fns i (P.fns[i]'hi) (extractSlice P.code (P.fns[i]'hi))
        match res with
        | .error e => .error e
        | .ok v => collect (i + 1) (acc.push v)
      else
        .ok acc
    termination_by P.fns.size - i
    match collect 0 (Array.mkEmpty n) with
    | .error e => .error e
    | .ok lowered => packLoweredSlices P.fnNames P.fns lowered

/-- Parallel `Task.spawn` lowering of `RB64.Prog` to `FastInterp.Prog`. -/
def lowerPar (P : Prog) (workers : Nat := 24) (threshold : Nat := 16) :
    Except LowerError FastInterp.Prog :=
  (lowerParWithStats P workers threshold).map Prod.fst

end LeanQbe.T.FastInterp.RB64
