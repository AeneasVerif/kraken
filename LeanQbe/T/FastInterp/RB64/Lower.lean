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
* `tryWindow` matches exact strictly in-place multi-instruction idioms (`W2`, `W3`, `W4`) across
  `tryWindow3` and `tryWindow2` (zero private scratch slots, zero window-free fallback).
* `lowerOne : Instr → FastInterp.Instr` is total and 1-to-1 across all 75 `RB64.Instr` constructors
  (no splits, no scratch slot):
  - `sraiw` lowers 1:1 to `.ashrI d a amt 32 mask64`.
  - Division intrinsics (`udivt`, `uremt`, `sdivt`, `sremt`, `udivz`, `sdivz`) lower 1:1 onto
    FastInterp `.udiv`/`.urem`/`.sdiv`/`.srem`/`.udiv0`/`.sdiv0` via `Width.shift`/`Width.mask`.
* Preserves `fn.numSlots` identically and guards total lowered `code.size < 2^32`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-- Errors returned by `RB64.lower` / `RB64.lowerPar`. -/
inductive LowerError where
  | badProg
  | codeOverflow
  deriving DecidableEq, Repr, Inhabited

/-- Window family tag for lowering diagnostics and static gates. -/
inductive WindowKind where
  | w2
  | w3
  | w4
  deriving DecidableEq, Repr, Inhabited

/-- Per-window-family hit counters collected during `RB64` lowering. -/
structure WindowStats where
  w2 : Nat := 0
  w3 : Nat := 0
  w4 : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Record one window hit of kind `k`. -/
def WindowStats.bump (st : WindowStats) : WindowKind → WindowStats
  | .w2 => { st with w2 := st.w2 + 1 }
  | .w3 => { st with w3 := st.w3 + 1 }
  | .w4 => { st with w4 := st.w4 + 1 }

/-- Combine two `WindowStats` records componentwise. -/
def WindowStats.add (a b : WindowStats) : WindowStats :=
  { w2 := a.w2 + b.w2
    w3 := a.w3 + b.w3
    w4 := a.w4 + b.w4 }

/-- Total number of window fusions recorded. -/
def WindowStats.total (st : WindowStats) : Nat :=
  st.w2 + st.w3 + st.w4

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
  | _ => false

/-- Match sign-extension instruction, returning `(dst, src, fiShift, mask, loSigned, hiSigned)`. -/
def matchSext? : Instr → Option (Slot × Slot × UInt8 × UInt64 × Int64 × Int64)
  | .sextb d a => some (d, a, 56, 0xff, -128, 127)
  | .sexth d a => some (d, a, 48, 0xffff, -32768, 32767)
  | .sextw d a => some (d, a, 32, mask32, -2147483648, 2147483647)
  | _ => none

/-- Match a 3-instruction in-place `W2` signed-immediate `sge` window. -/
def tryWindow3 (slice : Array Instr) (targets : Array Bool) (k : Nat) :
    Option (Nat × WindowKind × FastInterp.Instr) :=
  if h3 : k + 3 ≤ slice.size then
    if noInteriorTgt targets k 3 then
      let i0 := slice[k]'(by omega)
      let i1 := slice[k + 1]'(by omega)
      let i2 := slice[k + 2]'(by omega)
      match matchSext? i0, i1, i2 with
      | some (d0, a, sh1, mask1, lo1, hi1), .slti d1 d2 imm, .xori d3 d4 1 =>
        if d1 == d0 && d2 == d0 && d3 == d0 && d4 == d0 &&
            lo1 ≤ imm.toInt64 && imm.toInt64 ≤ hi1 then
          some (3, .w2, .cmpI 9 d0 a (imm &&& mask1) sh1)
        else none
      | _, _, _ => none
    else none
  else none

/-- Match a 2-instruction in-place window (`W2` signed-imm `slt`, `W3` composites, `W4` Zbb). -/
def tryWindow2 (slice : Array Instr) (targets : Array Bool) (k : Nat) :
    Option (Nat × WindowKind × FastInterp.Instr) :=
  if h2 : k + 2 ≤ slice.size then
    if noInteriorTgt targets k 2 then
      let i0 := slice[k]'(by omega)
      let i1 := slice[k + 1]'(by omega)
      match matchSext? i0, i1 with
      | some (d, a, sh, mask, lo, hi), .slti d1 d2 imm =>
        if d1 == d && d2 == d && lo ≤ imm.toInt64 && imm.toInt64 ≤ hi then
          some (2, .w2, .cmpI 6 d a (imm &&& mask) sh)
        else none
      | _, _ =>
        match i0, i1 with
        | .sltu d a b, .xori d1 d2 1 =>
          if d1 == d && d2 == d then some (2, .w3, .cmp 5 d a b 0) else none
        | .sltiu d a imm, .xori d1 d2 1 =>
          if d1 == d && d2 == d then
            if imm == 1 then some (2, .w3, .cmpI 1 d a 0 0)
            else some (2, .w3, .cmpI 5 d a imm 0)
          else none
        | .slt d a b, .xori d1 d2 1 =>
          if d1 == d && d2 == d then some (2, .w3, .cmp 9 d a b 0) else none
        | .slti d a imm, .xori d1 d2 1 =>
          if d1 == d && d2 == d then some (2, .w3, .cmpI 9 d a imm 0) else none
        | .xori d a imm, .sltiu d1 d2 1 =>
          if d1 == d && d2 == d then some (2, .w3, .cmpI 0 d a imm 0) else none
        | .clz d a, .addi d1 d2 imm =>
          if d1 == d && d2 == d && (0 - imm) < 64 then
            some (2, .w4, .clz d a (UInt8.ofNat (0 - imm).toNat))
          else none
        | .ori d a imm, .ctz d1 d2 =>
          if d1 == d && d2 == d && imm != 0 && (imm &&& (imm - 1)) == 0 then
            let bw := ctz64 imm
            if 1 ≤ bw && bw < 64 then
              some (2, .w4, .ctz d a (UInt8.ofNat bw.toNat))
            else none
          else none
        | .rev8 d a, .srli d1 d2 amt =>
          if d1 == d && d2 == d && amt < 64 then
            some (2, .w4, .bswap d a amt)
          else none
        | _, _ => none
    else none
  else none

/-- Try matching the longest exact in-place lowering window at local offset `k` (`3 → 2`). -/
def tryWindow (slice : Array Instr) (targets : Array Bool) (k : Nat) :
    Option (Nat × WindowKind × FastInterp.Instr) :=
  match tryWindow3 slice targets k with
  | some r => some r
  | none => tryWindow2 slice targets k

/-- Total 1-to-1 lowering of a single `RB64.Instr` to its exact `FastInterp.Instr` image
(no splits, no scratch slot). -/
def lowerOne (ins : Instr) : FastInterp.Instr :=
  match ins with
  | .add d a b => .addM d a b mask64
  | .sub d a b => .subM d a b mask64
  | .and d a b => .and d a b
  | .or d a b => .or d a b
  | .xor d a b => .xor d a b
  | .sll d a b => .shlM d a b 64 mask64
  | .srl d a b => .lshr d a b 64
  | .sra d a b => .ashr d a b 64 mask64
  | .mul d a b => .mulM d a b mask64
  | .rol d a b => .rotl d a b 64 mask64
  | .ror d a b => .rotr d a b 64 mask64
  | .slt d a b => .cmp 6 d a b 0
  | .sltu d a b => .cmp 2 d a b 0
  | .seq d a b => .cmp 0 d a b 0
  | .sne d a b => .cmp 1 d a b 0
  | .addzw d a b => .addM d a b mask32
  | .subzw d a b => .subM d a b mask32
  | .mulzw d a b => .mulM d a b mask32
  | .sllzw d a b => .shlM d a b 32 mask32
  | .srazw d a b => .ashr d a b 32 mask32
  | .srlzw d a b => .lshr d a b 32
  | .addi d a imm =>
    if imm ≤ mask32 then .addI d a imm mask64
    else if (0 - imm) ≤ mask32 then .subI d a (0 - imm) mask64
    else .addI d a imm mask64
  | .andi d a imm => .andI d a imm
  | .ori d a imm => .orI d a imm
  | .xori d a imm =>
    if imm == mask64 then .notM d a mask64
    else .xorI d a imm
  | .slti d a imm => .cmpI 6 d a imm 0
  | .sltiu d a imm =>
    if imm == 1 then .cmpI 0 d a 0 0
    else .cmpI 2 d a imm 0
  | .addizw d a imm => .addI d a (imm &&& mask32) mask32
  | .sllizw d a amt => .shlI d a amt mask32
  | .sraiw d a amt => .ashrI d a amt 32 mask64
  | .slli d a amt => .shlI d a amt mask64
  | .srli d a amt => .lshrI d a amt
  | .srai d a amt => .ashrI d a amt 0 mask64
  | .rori d a amt => .rotrI d a amt 64 mask64
  | .mov d a => .mov d a
  | .movi d imm => .movI d imm
  | .neg d a => .negM d a mask64
  | .not d a => .notM d a mask64
  | .sextb d a => .sext d a 56 mask64
  | .sexth d a => .sext d a 48 mask64
  | .sextw d a => .sext d a 32 mask64
  | .zexth d a => .andI d a 0xffff
  | .zextw d a => .trunc d a mask32
  | .clz d a => .clz d a 0
  | .ctz d a => .ctz d a 64
  | .cpop d a => .popcnt d a
  | .rev8 d a => .bswap d a 0
  | .udivt d a b => .udiv d a b
  | .uremt d a b => .urem d a b
  | .sdivt d a b w => .sdiv d a b w.shift w.mask
  | .sremt d a b w => .srem d a b w.shift w.mask
  | .udivz d a b => .udiv0 d a b
  | .sdivz d a b w => .sdiv0 d a b w.shift w.mask
  | .lbu d b disp =>
    if disp == 0 then .ld1 d b 0xff else .ld1d d b disp 0xff
  | .lhu d b _ => .ld2 d b 0xffff
  | .lwu d b disp =>
    if disp == 0 then .ld4 d b mask32 else .ld4d d b disp mask32
  | .ld d b disp =>
    if disp == 0 then .ld8 d b mask64 else .ld8d d b disp mask64
  | .sb v b disp =>
    if disp == 0 then .st1 v b else .st1d v b disp
  | .sh v b _ => .st2 v b
  | .sw v b disp =>
    if disp == 0 then .st4 v b else .st4d v b disp
  | .sd v b disp =>
    if disp == 0 then .st8 v b else .st8d v b disp
  | .jmp tgt => .jmp tgt
  | .beqz c tgt => .jeqI c 0 tgt
  | .bnez c tgt => .jnz c tgt
  | .beq a b tgt => .jeq a b tgt
  | .bne a b tgt => .jne a b tgt
  | .bltu a b tgt => .jult a b tgt
  | .bgeu a b tgt => .juge a b tgt
  | .select d c a b => .select d c a b
  | .addc d0 d1 a b c => .addc d0 d1 a b c 64 mask64
  | .subb d0 d1 a b c => .subb d0 d1 a b c mask64
  | .umulw d0 d1 a b => .umulw d0 d1 a b 64 mask64
  | .bcall fn ab rb => .call fn ab rb
  | .bret rb => .ret rb
  | .trap => .trap

/-- Record `pcMap[k + j] := val` for `j < len`. -/
def fillPcMap (pm : Array Nat) (k len val : Nat) : Array Nat :=
  match len with
  | 0 => pm
  | r + 1 => fillPcMap (pm.setIfInBounds k val) (k + 1) r val

/-- Core pure recursive loop lowering `slice` into a `0`-based `FastInterp.Instr` array,
producing `(rawOut, pcMap, stats)`. -/
def lowerSliceLoop (slice : Array Instr) (targets : Array Bool)
    (k : Nat) (out : Array FastInterp.Instr) (pm : Array Nat) (st : WindowStats) :
    Array FastInterp.Instr × Array Nat × WindowStats :=
  if hk : k < slice.size then
    let curPc := out.size
    match tryWindow slice targets k with
    | some (len, kind, fi) =>
      if _hpos : 0 < len then
        lowerSliceLoop slice targets (k + len)
          (out.push fi) (fillPcMap pm k len curPc) (st.bump kind)
      else
        lowerSliceLoop slice targets (k + 1)
          (out.push (lowerOne (slice[k]'hk))) (pm.setIfInBounds k curPc) st
    | none =>
      lowerSliceLoop slice targets (k + 1)
        (out.push (lowerOne (slice[k]'hk))) (pm.setIfInBounds k curPc) st
  else
    (out, pm, st)
termination_by slice.size - k

/-- Lower one RB64 function slice into a `0`-based `FastInterp.Instr` slice and window stats.
Preserves `fn.numSlots` identically (no private scratch slots, no failure cases). -/
def lowerFnSlice0 (fn : FnInfo) (slice : Array Instr) :
    Array FastInterp.Instr × WindowStats :=
  let targets := computeTargets fn.entry.toNat slice
  let (rawOut, pcMap, st) :=
    lowerSliceLoop slice targets 0 (Array.mkEmpty slice.size) (Array.replicate slice.size 0) {}
  let slice0 := rawOut.map (FastInterp.remapInstr pcMap fn.entry.toNat 0)
  (slice0, st)

/-- Pack `0`-based lowered slices into a `FastInterp.Prog`, enforcing `code.size < 2^32`. -/
def packLoweredSlices (fnNames : Array String) (origFns : Array FnInfo)
    (lowered : Array (Array FastInterp.Instr × WindowStats)) :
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
        let (sl0, st) := lowered.getD i (#[.trap], {})
        let remapped := FastInterp.remapFnSlice sl0 0 entry
        let fn' := fn.toFI (UInt32.ofNat entry) (UInt32.ofNat remapped.size) fn.numSlots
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
    let rec loop (i : Nat) (acc : Array (Array FastInterp.Instr × WindowStats)) :
        Array (Array FastInterp.Instr × WindowStats) :=
      if hi : i < P.fns.size then
        let fn := P.fns[i]'hi
        loop (i + 1) (acc.push (lowerFnSlice0 fn (extractSlice P.code fn)))
      else
        acc
    termination_by P.fns.size - i
    packLoweredSlices P.fnNames P.fns (loop 0 (Array.mkEmpty P.fns.size))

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
    numSlots := fn.numSlots + 0 }

theorem cloneFnInfo_eq (fn : FnInfo) : cloneFnInfo fn = fn := by
  cases fn
  simp [cloneFnInfo]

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
  res : Array FastInterp.Instr × WindowStats
  hRes : res = lowerFnSlice0 P.fns[idx.1] (extractSlice P.code P.fns[idx.1])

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
        items.map fun (it : LowerParIn P) =>
          let r := lowerFnSlice0 it.fn it.slice
          (⟨it.idx, r, by dsimp only [r]; rw [it.hFn, it.hSlice]⟩ : LowerParDone P)
    let results : Array (Option (LowerParDone P)) := Id.run do
      let mut out : Array (Option (LowerParDone P)) := Array.replicate n none
      for t in tasks do
        for d in t.get do
          out := out.setIfInBounds d.idx.1 (some d)
      return out
    let rec collect (i : Nat) (acc : Array (Array FastInterp.Instr × WindowStats)) :
        Array (Array FastInterp.Instr × WindowStats) :=
      if hi : i < P.fns.size then
        let res :=
          match results.getD i none with
          | some d =>
            if d.idx.1 == i then d.res
            else lowerFnSlice0 (P.fns[i]'hi) (extractSlice P.code (P.fns[i]'hi))
          | none => lowerFnSlice0 (P.fns[i]'hi) (extractSlice P.code (P.fns[i]'hi))
        collect (i + 1) (acc.push res)
      else
        acc
    termination_by P.fns.size - i
    packLoweredSlices P.fnNames P.fns (collect 0 (Array.mkEmpty n))

/-- Parallel `Task.spawn` lowering of `RB64.Prog` to `FastInterp.Prog`. -/
def lowerPar (P : Prog) (workers : Nat := 24) (threshold : Nat := 16) :
    Except LowerError FastInterp.Prog :=
  (lowerParWithStats P workers threshold).map Prod.fst

end LeanQbe.T.FastInterp.RB64
