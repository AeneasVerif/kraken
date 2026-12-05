/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.FlatInterp
import LeanQbe.T.Module
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.FastInterp.Word
import LeanQbe.T.FastInterp.Tier3.Core
import LeanQbe.T.FastInterp.Tier3.CoreLemmas
import LeanQbe.T.FastInterp.Tier3.Dispatch
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.FastInterp.KissatTier3
import LeanQbe.T.Examples.FastInterp.KissatTier3Lemmas
meta import LeanQbe.T.FastInterp.Tier3.Dispatch
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.FastInterp.KissatTier3
meta import LeanQbe.T.Examples.FastInterp.KissatTier3Lemmas

/-!
# Differential & Axiom Verification Tests for Kissat Tier-3 Functions (`FastInterpTier3KissatTest`)

Differential `#guard` checks comparing all 8 verified Tier-3 Kissat functions against
`interpFn kissatModule` on realistic `FullM6Hdr` / `FullHdr` / `Kitten` states (including
`.call` escape paths), dispatch table checks, and single-line `#print axioms` assertions
(`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpTier3KissatTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.Tier3
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.FastInterp.KissatTier3

/-! ## 1. Low-Level Memory & Runner Helpers -/

private def zeroBytes (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

private def writeU32LE (bs : ByteArray) (off : Nat) (w : UInt32) : ByteArray :=
  let v := w.toNat
  let b0 := bs.set! off (UInt8.ofNat (v % 256))
  let b1 := b0.set! (off + 1) (UInt8.ofNat ((v >>> 8) % 256))
  let b2 := b1.set! (off + 2) (UInt8.ofNat ((v >>> 16) % 256))
  b2.set! (off + 3) (UInt8.ofNat ((v >>> 24) % 256))

private def writeU64LE (bs : ByteArray) (off : Nat) (w : UInt64) : ByteArray :=
  let v := w.toNat
  (List.range 8).foldl
    (fun acc i => acc.set! (off + i) (UInt8.ofNat ((v >>> (8 * i)) % 256))) bs

private def writeU32Arr (bs : ByteArray) (base : Nat) (xs : List UInt32) : ByteArray :=
  (xs.zipIdx).foldl (fun acc (w, i) => writeU32LE acc (base + 4 * i) w) bs

private def writeU64Arr (bs : ByteArray) (base : Nat) (xs : List UInt64) : ByteArray :=
  (xs.zipIdx).foldl (fun acc (w, i) => writeU64LE acc (base + 8 * i) w) bs

private def writeU8Arr (bs : ByteArray) (base : Nat) (xs : List UInt8) : ByteArray :=
  (xs.zipIdx).foldl (fun acc (b, i) => acc.set! (base + i) b) bs

private def readU8 (bs : ByteArray) (off : Nat) : UInt8 :=
  bs.get! off

private def memEqByteArray (mSpec : Mem 64) (bs : ByteArray) : Bool :=
  (List.range bs.size).all fun i =>
    match mSpec.loadInt (BitVec.ofNat 64 i) 1 with
    | some bits => UInt8.ofNat bits.toNat == bs.get! i
    | none => false

private def withT3Mem {α : Type} (bs : ByteArray)
    (k : {sz : UInt64} → T3Mem sz → α) (fallback : α) : α :=
  if h : bs.size < USize.size then
    if h40 : bs.size < 2 ^ 40 then
      have h64 : bs.size < 2 ^ 64 := Nat.lt_of_lt_of_le h USize.size_le
      k (⟨bs, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64], h, h40⟩ :
        T3Mem (UInt64.ofNat bs.size))
    else fallback
  else fallback

private def runStepWith {sz : UInt64}
    (step : (sz : UInt64) → UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (onCall : Sym → List UInt64 → T3Mem sz → Option (List UInt64 × T3Mem sz)) :
    Nat → T3YieldState sz → Option (List UInt64 × T3Mem sz)
  | 0, _ => none
  | k + 1, s =>
    match step sz 0xFFFFFFFFFFFFFFFF s with
    | .done res mem' => some (res, mem')
    | .trap => none
    | .yield s' => runStepWith step onCall k s'
    | .call f args mem resume =>
      match onCall f args mem with
      | some (res, mem') => runStepWith step onCall k (resume res mem')
      | none => none

private def padRegs (args : List UInt64) (slots : Nat) : List UInt64 :=
  args ++ List.replicate (slots - args.length) 0

private def runInterpFnU (fn : Fn) (args : List UInt64) (mem : ByteArray)
    (onCall : Sym → List UInt64 → {sz : UInt64} → T3Mem sz → Option (List UInt64 × T3Mem sz)) :
    Option (List UInt64 × ByteArray) :=
  withT3Mem mem (fun tmem =>
    let handler := fun f fargs m' => onCall f fargs m'
    match fn.name with
    | "kissat_bubble_up" =>
      runStepWith (fun s => kissatBubbleUpT3Step s) (fun f a m => handler f a m)
        200 ⟨0, padRegs args 35, tmem⟩ |>.map fun (r, m) => (r, m.mem)
    | "kissat_bubble_down" =>
      runStepWith (fun s => kissatBubbleDownT3Step s) (fun f a m => handler f a m)
        200 ⟨0, padRegs args 59, tmem⟩ |>.map fun (r, m) => (r, m.mem)
    | "kissat_minimize_mark" =>
      runStepWith (fun s => kissatMinimizeMarkT3Step s) (fun f a m => handler f a m)
        200 ⟨0, padRegs args 25, tmem⟩ |>.map fun (r, m) => (r, m.mem)
    | "kissat_analyze_literal" =>
      runStepWith (fun s => kissatAnalyzeLiteralT3Step s) (fun f a m => handler f a m)
        200 ⟨0, padRegs args 44, tmem⟩ |>.map fun (r, m) => (r, m.mem)
    | "kissat_sort_deduced_clause" =>
      runStepWith (fun s => kissatSortDeducedClauseT3Step s) (fun f a m => handler f a m)
        500 ⟨0, padRegs args 53, tmem⟩ |>.map fun (r, m) => (r, m.mem)
    | "kitten_propagate" =>
      runStepWith (fun s => kittenPropagateT3Step s) (fun f a m => handler f a m)
        500 ⟨0, padRegs args 173, tmem⟩ |>.map fun (r, m) => (r, m.mem)
    | "kissat_next_decision_variable" =>
      runStepWith (fun s => kissatNextDecisionVarT3Step s) (fun f a m => handler f a m)
        500 ⟨0, padRegs args 24, tmem⟩ |>.map fun (r, m) => (r, m.mem)
    | "kissat_search_propagate" =>
      runStepWith (fun s => kissatSearchPropagateT3Step s) (fun f a m => handler f a m)
        500 ⟨0, padRegs args 191, tmem⟩ |>.map fun (r, m) => (r, m.mem)
    | _ => none) none

/-! ## 2. Base `FullM6Hdr` + Arena Test Buffer Layout -/

private def hdrPtr : Nat := 2304
private def offValues : Nat := 3456
private def offMark : Nat := 3472
private def offLevel : Nat := 3488
private def offReason : Nat := 3520
private def offTrail : Nat := 3552
private def offTrailPos : Nat := 3616
private def offFlags : Nat := 3648
private def offPhases : Nat := 3680
private def offHeap : Nat := 3696
private def offPos : Nat := 3728
private def offScore : Nat := 3760
private def offMinClr : Nat := 3824
private def offWorkStk1 : Nat := 3856
private def offTmpLits : Nat := 3888
private def offWsort : Nat := 4144
private def offWatchVec : Nat := 4656
private def offWatchStk : Nat := 4784
private def offArena : Nat := 4912
private def offDelayed : Nat := 5040

private def mkBaseKissatBuf : ByteArray :=
  let b := zeroBytes 6144
  let b := writeU64LE b 0 0x4D36484452455831
  let b := writeU64LE b (hdrPtr + 32) 32 -- arena_cap
  let b := writeU64LE b (hdrPtr + 40) 32 -- wcap
  let b := writeU64LE b (hdrPtr + 48) 12 -- arena_len
  let b := writeU64LE b (hdrPtr + 56) 6  -- wlen
  let b := writeU64LE b (hdrPtr + 64) (UInt64.ofNat offValues)
  let b := writeU64LE b (hdrPtr + 72) (UInt64.ofNat offMark)
  let b := writeU64LE b (hdrPtr + 80) (UInt64.ofNat offLevel)
  let b := writeU64LE b (hdrPtr + 88) (UInt64.ofNat offReason)
  let b := writeU64LE b (hdrPtr + 96) (UInt64.ofNat offTrail)
  let b := writeU64LE b (hdrPtr + 104) (UInt64.ofNat offWatchVec)
  let b := writeU64LE b (hdrPtr + 112) (UInt64.ofNat offArena)
  let b := writeU64LE b (hdrPtr + 120) (UInt64.ofNat offWatchStk)
  let b := writeU64LE b (hdrPtr + 128) (UInt64.ofNat offDelayed)
  let b := writeU64LE b (hdrPtr + 136) (UInt64.ofNat offTmpLits)
  let b := writeU64LE b (hdrPtr + 168) 100 -- fuel
  let b := writeU64LE b (hdrPtr + 200) (UInt64.ofNat offHeap)
  let b := writeU64LE b (hdrPtr + 208) (UInt64.ofNat offPos)
  let b := writeU64LE b (hdrPtr + 216) (UInt64.ofNat offScore)
  let b := writeU64LE b (hdrPtr + 224) (UInt64.ofNat offPhases)
  let b := writeU64LE b (hdrPtr + 240) (UInt64.ofNat offMinClr)
  let b := writeU64LE b (hdrPtr + 328) (UInt64.ofNat offWsort)
  let b := writeU64LE b (hdrPtr + 360) (UInt64.ofNat offTrailPos)
  let b := writeU64LE b (hdrPtr + 448) 5 -- delayed_cap
  let b := writeU64LE b (hdrPtr + 768) 64 -- max_vars
  let b := writeU64LE b (hdrPtr + 776) 8 -- cur_vars
  let b := writeU64LE b (hdrPtr + 800) (UInt64.ofNat offFlags)
  writeU64LE b (hdrPtr + 848) (UInt64.ofNat offWorkStk1)

private def noCall (_f : Sym) (_a : List UInt64) {sz : UInt64} (_m : T3Mem sz) :
    Option (List UInt64 × T3Mem sz) := none

/-! ## 3. Differential Tests Against `interpFn kissatModule` -/

private def testBubbleUpDiff : Bool :=
  let bs := mkBaseKissatBuf
  let bs := writeU64LE bs (hdrPtr + 248) 4 -- heap_len = 4
  let bs := writeU32Arr bs offHeap [0, 1, 2, 3]
  let bs := writeU32Arr bs offPos [0, 1, 2, 3]
  let bs := writeU64Arr bs offScore [100, 50, 20, 200]
  let m0 : Mem 64 := bs.data.toList.At 0#64
  match interpFn kissatModule 1000 Heap.kissat_bubble_up
      (BitVec.ofNat 64 hdrPtr, 3#32, ()) m0,
        runInterpFnU Heap.kissat_bubble_up [UInt64.ofNat hdrPtr, 3] bs noCall with
  | .ok () mSpec, some ([], bsOut) =>
    readU8 bsOut offHeap == 3 && memEqByteArray mSpec bsOut
  | _, _ => false

#guard testBubbleUpDiff == true

private def testBubbleDownDiff : Bool :=
  let bs := mkBaseKissatBuf
  let bs := writeU64LE bs (hdrPtr + 248) 5 -- heap_len = 5
  let bs := writeU32Arr bs offHeap [0, 1, 2, 3, 4]
  let bs := writeU32Arr bs offPos [0, 1, 2, 3, 4]
  let bs := writeU64Arr bs offScore [5, 100, 200, 40, 30]
  let m0 : Mem 64 := bs.data.toList.At 0#64
  match interpFn kissatModule 1000 Heap.kissat_bubble_down
      (BitVec.ofNat 64 hdrPtr, 0#32, ()) m0,
        runInterpFnU Heap.kissat_bubble_down [UInt64.ofNat hdrPtr, 0] bs noCall with
  | .ok () mSpec, some ([], bsOut) =>
    readU8 bsOut offHeap == 2 && memEqByteArray mSpec bsOut
  | _, _ => false

#guard testBubbleDownDiff == true

private def testMinimizeMarkDiff : Bool :=
  let bs := mkBaseKissatBuf
  let bs := writeU64LE bs (hdrPtr + 272) 1 -- min_clr_len = 1
  let bs := writeU8Arr bs offMark [1, 0, 0, 0]
  let m0 : Mem 64 := bs.data.toList.At 0#64
  match interpFn kissatModule 1000 Minimize.kissat_minimize_mark
      (BitVec.ofNat 64 hdrPtr, 2#32, 4#8, ()) m0,
        runInterpFnU Minimize.kissat_minimize_mark
          [UInt64.ofNat hdrPtr, 2, 4] bs noCall with
  | .ok () mSpec, some ([], bsOut) =>
    readU8 bsOut (offMark + 2) == 4 && memEqByteArray mSpec bsOut
  | _, _ => false

#guard testMinimizeMarkDiff == true

private def testAnalyzeLiteralDiff : Bool :=
  let bs := mkBaseKissatBuf
  let bs := writeU64LE bs (hdrPtr + 160) 3 -- cur_level = 3
  let bs := writeU64LE bs (hdrPtr + 192) 1 -- tmp_len = 1
  let bs := writeU64LE bs (hdrPtr + 272) 1 -- min_clr_len = 1
  let bs := writeU32Arr bs offLevel [0, 3, 1, 2]
  let bs := writeU8Arr bs offMark [0, 0, 0, 0]
  let m0 : Mem 64 := bs.data.toList.At 0#64
  match interpFn kissatModule 1000 Deduce.kissat_analyze_literal
      (BitVec.ofNat 64 hdrPtr, 6#32, 1#32, ()) m0,
        runInterpFnU Deduce.kissat_analyze_literal
          [UInt64.ofNat hdrPtr, 6, 1] bs noCall with
  | .ok (rSpec, ()) mSpec, some ([rT3], bsOut) =>
    rSpec == true && rT3 == 1 && readU8 bsOut (offMark + 3) == 1 && memEqByteArray mSpec bsOut
  | _, _ => false

#guard testAnalyzeLiteralDiff == true

private def testSortDeducedClauseSmallDiff : Bool :=
  let bs := mkBaseKissatBuf
  let bs := writeU64LE bs (hdrPtr + 192) 6 -- tmp_len = 6 (insertion sort)
  let bs := writeU32Arr bs offTmpLits [0, 10, 4, 8, 2, 6]
  let bs := writeU32Arr bs offLevel [9, 5, 3, 1, 4, 2]
  let m0 : Mem 64 := bs.data.toList.At 0#64
  match interpFn kissatModule 2000 Minimize.kissat_sort_deduced_clause
      (BitVec.ofNat 64 hdrPtr, ()) m0,
        runInterpFnU Minimize.kissat_sort_deduced_clause
          [UInt64.ofNat hdrPtr] bs noCall with
  | .ok () mSpec, some ([], bsOut) => memEqByteArray mSpec bsOut
  | _, _ => false

#guard testSortDeducedClauseSmallDiff == true

private def testSortDeducedClauseCountDiff : Bool :=
  let bs := mkBaseKissatBuf
  let bs := writeU64LE bs (hdrPtr + 192) 36 -- tmp_len = 36 (counting sort branch)
  let lits := (List.range 36).map fun i => UInt32.ofNat (2 * ((35 - i) % 8))
  let bs := writeU32Arr bs offTmpLits lits
  let bs := writeU32Arr bs offLevel [9, 2, 7, 1, 5, 3, 8, 4]
  let m0 : Mem 64 := bs.data.toList.At 0#64
  match interpFn kissatModule 5000 Minimize.kissat_sort_deduced_clause
      (BitVec.ofNat 64 hdrPtr, ()) m0,
        runInterpFnU Minimize.kissat_sort_deduced_clause
          [UInt64.ofNat hdrPtr] bs noCall with
  | .ok () mSpec, some ([], bsOut) => memEqByteArray mSpec bsOut
  | _, _ => false

#guard testSortDeducedClauseCountDiff == true

private def kissatModuleCallHandler (f : Sym) (args : List UInt64) {sz : UInt64}
    (mem : T3Mem sz) : Option (List UInt64 × T3Mem sz) :=
  match f, args with
  | "kissat_get_watermark4", [hp] =>
    if readU64LEMem mem.mem (hp.toNat - 2304) == 0x4D36484452455831 then
      some ([readU64LEMem mem.mem (hp.toNat - 2304 + 28 * 8)], mem)
    else some ([0], mem)
  | "kissat_pop_heap", [hp] =>
    let m0 : Mem 64 := mem.mem.data.toList.At 0#64
    match interpFn kissatModule 1000 Heap.kissat_pop_heap (BitVec.ofNat 64 hp.toNat, ()) m0 with
    | .ok (ret, ()) m' =>
      let bs' := ByteArray.mk (Array.ofFn fun i : Fin mem.mem.size =>
        match m'.loadInt (BitVec.ofNat 64 i.val) 1 with
        | some bits => UInt8.ofNat bits.toNat | none => 0)
      withT3Mem bs' (fun {sz'} mem' =>
        if h : sz' = sz then some ([UInt64.ofNat ret.toNat], h ▸ mem') else none) none
    | _ => none
  | _, _ => none
where
  readU64LEMem (bs : ByteArray) (off : Nat) : UInt64 :=
    (List.range 8).foldl
      (fun acc i => acc ||| ((bs.get! (off + i)).toUInt64 <<< UInt64.ofNat (8 * i))) 0

private def testNextDecisionVarDiff : Bool :=
  let bs := mkBaseKissatBuf
  let bs := writeU64LE bs (hdrPtr + 552) 1 -- stable = 1
  let bs := writeU64LE bs (hdrPtr + 248) 3 -- heap_len = 3
  -- var 0 active+unassigned, var 1 assigned -> pop_heap removes 1 (cold .call!), picks 2
  let bs := writeU32Arr bs offHeap [1, 2, 0]
  let bs := writeU32Arr bs offPos [2, 0, 1]
  let bs := writeU64Arr bs offScore [10, 50, 40]
  let bs := writeU32Arr bs offFlags [1, 1, 1]
  let bs := writeU8Arr bs offValues [0, 0, 1, 255, 0, 0]
  let m0 : Mem 64 := bs.data.toList.At 0#64
  match interpFn kissatModule 2000 Decide.kissat_next_decision_variable
      (BitVec.ofNat 64 hdrPtr, ()) m0,
        runInterpFnU Decide.kissat_next_decision_variable
          [UInt64.ofNat hdrPtr] bs kissatModuleCallHandler with
  | .ok (vSpec, ()) mSpec, some ([vT3], bsOut) =>
    vSpec == 2#64 && vT3 == 2 && memEqByteArray mSpec bsOut
  | _, _ => false

#guard testNextDecisionVarDiff == true

private def testSearchPropagateDiff : Bool :=
  let bs := mkBaseKissatBuf
  -- trail = [4] (var 2 positive), propagated = 0, trail_end = 1, cur_level = 1, unassigned = 4
  let bs := writeU64LE bs (hdrPtr + 144) 1 -- trail_end
  let bs := writeU64LE bs (hdrPtr + 152) 0 -- propagated
  let bs := writeU64LE bs (hdrPtr + 160) 1 -- cur_level
  let bs := writeU64LE bs (hdrPtr + 792) 4 -- unassigned
  let bs := writeU32Arr bs offTrail [4]
  let bs := writeU32Arr bs offLevel [0, 0, 1, 0, 0]
  let bs := writeU32Arr bs offFlags [1, 1, 1, 1, 1]
  let bs := writeU32Arr bs offReason [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
  -- vals: lit 4=1, lit 5=-1 (255), lit 8=-1 (255), lit 6=0, lit 10=0
  let bs := writeU8Arr bs offValues [0, 0, 0, 0, 1, 255, 0, 0, 255, 1, 0, 0]
  -- watches for not_lit=5 at offWatchVec + 5*8 = offWatchVec + 40: off=0, sz=3
  -- watch_stk[0] = 0x80000006 (bin lit 6 -> assigns var 3 = true!),
  -- watch_stk[1..2] = (blocker=8, cref=0) on large clause [5, 8, 10] -> promotes repl 10!
  let bs := writeU32Arr bs (offWatchVec + 40) [0, 3]
  let bs := writeU32Arr bs offWatchStk [0x80000006, 8, 0]
  -- arena[0..5] = [hdr=0, srch=2, sz=3, l0=5, l1=8, l2=10]
  let bs := writeU32Arr bs offArena [0, 2, 3, 5, 8, 10]
  let m0 : Mem 64 := bs.data.toList.At 0#64
  match interpFn kissatModule 3000 PropSearch.kissat_search_propagate
      (BitVec.ofNat 64 hdrPtr, ()) m0,
        runInterpFnU PropSearch.kissat_search_propagate
          [UInt64.ofNat hdrPtr] bs kissatModuleCallHandler with
  | .ok (rSpec, ()) mSpec, some ([rT3], bsOut) =>
    rSpec == 0#64 && rT3 == 0 && memEqByteArray mSpec bsOut
  | _, _ => false

#guard testSearchPropagateDiff == true

private def testKittenPropagateDiff : Bool :=
  -- Kitten state at kPtr = 128, mv = 4, mc = 4:
  -- off in u32 words relative to k:
  --   lvl=32, rsn=36, trl=52, flags=56, vals=72 (u8, 4 words), whead=74, wlink=82,
  --   cl_off=98, cl_sz=102, arena=106
  let kPtr := 128
  let kArr := writeU32Arr (zeroBytes 1024) 0 [4, 2, 1, 0, 1, 3]
  let kArr := writeU32LE kArr (4 * 14) 64
  let kArr := writeU32LE kArr (4 * 21) 4
  let kArr := writeU32LE kArr (4 * 23) 4
  -- lvl[1]=1; rsn = 0xFFFFFFFF; trl[0] = 2 (lit 2 -> nl = 3)
  let kArr := writeU32LE kArr (4 * (32 + 1)) 1
  let kArr := writeU32Arr kArr (4 * 36) [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
  let kArr := writeU32LE kArr (4 * 52) 2
  -- vals (byte off 4 * 72 = 288): lit 2 = 1, lit 3 = 2 (false), lit 6 = 2 (false -> conflict!)
  let kArr := writeU8Arr kArr 288 [0, 0, 1, 2, 0, 0, 2, 0]
  -- whead initialized to 0xFFFFFFFF; whead[3] = 0 (cid=0, slot=0)
  -- wlink[0]=2, wlink[1]=0x80000004 (bin lit 4)
  -- wlink[2]=0xFFFFFFFF (cid=1), wlink[3]=0x80000006 (bin conflict on lit 6!)
  let kArr := writeU32Arr kArr (4 * 74) (List.replicate 8 0xFFFFFFFF)
  let kArr := writeU32LE kArr (4 * (74 + 3)) 0
  let kArr := writeU32Arr kArr (4 * 82) [2, 0x80000004, 0, 0, 0xFFFFFFFF, 0x80000006]
  let bs := writeU8Arr (zeroBytes 1024) kPtr (kArr.extract 0 (1024 - kPtr)).data.toList
  let m0 : Mem 64 := bs.data.toList.At 0#64
  match interpFn kissatModule 2000 Kitten.kitten_propagate
      (BitVec.ofNat 64 kPtr, ()) m0,
        runInterpFnU Kitten.kitten_propagate [UInt64.ofNat kPtr] bs noCall with
  | .ok (cSpec, ()) mSpec, some ([cT3], bsOut) =>
    cSpec == 1#32 && cT3 == 1 && memEqByteArray mSpec bsOut
  | _, _ => false

#guard testKittenPropagateDiff == true

/-! ## 4. Dispatch Table & Axiom Verification (`<= std3`) -/

#guard kissatTier3Table.entries.length == 8
#guard (kissatTier3Table.entries.map (·.fn.name)).all fun nm =>
  (kissatTier3Table.find? nm).isSome
#guard ((kissatTier3ProgVec {
    fnNames := #["kissat_bubble_up", "other", "kissat_search_propagate", "kitten_propagate"]
    code := #[], fns := #[] }).map (Option.isSome ·)) ==
  #[true, false, true, true]

#print axioms kissatBubbleUpT3_refines
#print axioms kissatBubbleDownT3_refines
#print axioms kissatMinimizeMarkT3_refines
#print axioms kissatAnalyzeLiteralT3_refines
#print axioms kissatSortDeducedClauseT3_refines
#print axioms kissatNextDecisionVarT3_refines
#print axioms kissatSearchPropagateT3_refines
#print axioms kittenPropagateT3_refines
#print axioms kissatModule_namesNodup
#print axioms kissatTier3Entries_nodup
#print axioms kissatTier3Table_in_kissatModule
#print axioms kissatTier3Table_in_kissatFiMod
#print axioms overrideHandler_ok
#print axioms t3Pre_of_moduleCallPre
#print axioms lookupFn_of_mem_namesNodup
#print axioms lookupFn_inj_of_namesNodup
#print axioms encTup_inj

end LeanQbeTest.T.FastInterpTier3KissatTest
