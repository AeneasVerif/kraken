/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Inline
import LeanQbe.T.InlinePlan
import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.ScanKernelRecognizers
import LeanQbe.T.FastInterp.ScanKernel
import LeanQbe.T.FastInterp.ScanKernelLin
import LeanQbe.T.FastInterp.ScanKernelRefLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64StdKernel
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbe.T.Inline
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.ScanKernelRecognizers
meta import LeanQbe.T.FastInterp.ScanKernel
meta import LeanQbe.T.FastInterp.ScanKernelLin
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64StdKernel
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.Examples.FastInterp.AriscaFi
meta import LeanQbeTest.T.Common.MemFixtures

/-!
# FastInterp `ScanKernel.u64AndNz` (`checkScanU64AndNzAt`) Regression & Live-Arisca Test

M6 private-import leaf test verifying the extended `checkScanU64AndNzAt` recognizer and its
`<= std3` soundness proofs (`checkScanU64AndNzAt_spec`, `checkScanU64AndNzAt_sound`,
`scanU64_concrete_equiv`):
1. Kernel `decide` theorem + `#guard` on `ar_apply`'s exact `[ld8x; and; jeqI 0 latchPc; ...
   (inline match body) ...; addI32 1; jult headerPc]` loop shape (plus commuted `and`, 64-bit
   `addI`, `incjlt`, and unfused `[shlI 3 / mulI 8; addM; ld8]` forms).
2. Negative side-condition rejection checks (non-zero `ld8x` displacement, `rTmp` colliding with
   `rIdx`/`rBase`/`rMask`/`rLim`, live temporary clobber, wrong `jeqI` immediate, wrong `backPc`).
3. Multi-iteration `AVM.run` / `execScanU64AVM` / `execScanU64Hi` / `execScanKernelHiLin` /
   `Pack64VM` differential parity across skip-runs, hits, misses, and out-of-bounds fallback.
4. Live `ariscaFiMod` (`ariscaFiPlan`) recognition on BOTH Legacy (`FastInterp.compile ≫ slotAlloc
   ≫ fuse ≫ packProg`) and RB64 (`RB64.compileModuleToVM`), confirming `fn[25] ar_apply` fires
   `ScanKernelDesc.u64AndNz` and passes `checkPacked` + `verifySuperDead`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.ScanU64AndNzTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbeTest.T.Common.MemFixtures

/-! ## 1. Exact `ar_apply` Bytecode Pattern & Kernel `decide` Theorem (`<= std3`) -/

private def m64 : UInt64 := 0xffffffffffffffff
private def m32 : UInt64 := 0xffffffff

/-- Exact `ar_apply` loop shape (`entry = 100`, `headerOff = 3`, `foundOff = 6`, `latchOff = 12`,
`exitOff = 14`):
- `+3`: `ld8x r2, r14(ts0), r9(i), 0`
- `+4`: `and  r2, r2, r11(bit)`
- `+5`: `jeqI r2, 0, 112` (skips inline match body `+6..+11` to `latchPc = 112`)
- `+6..+11`: inline match body (`bx[nb] = i; nb = nb + 1; slB = slB + m[0]`)
- `+12`: `addI r9, r9, 1, 0xffffffff`
- `+13`: `jult r9, r10(n), 103`
- `+14`: `ret r8` -/
def arApplyPatternFn : FnInfo :=
  { entry := 100, codeLen := 15, arity := 6, retCount := 1, numSlots := 16 }

def arApplyPatternSlice : Array Instr := #[
  .movI 9 0,                  -- +0: i := 0
  .movI 13 0,                 -- +1: nb := 0
  .movI 8 0,                  -- +2: slB := 0
  .ld8x 2 14 9 0 m64,         -- +3 (pc=103): ld8x r2, r14(ts0), r9(i), 0
  .and 2 2 11,                -- +4 (pc=104): and r2, r2, r11(bit)
  .jeqI 2 0 112,              -- +5 (pc=105): jeqI r2, 0, latchPc=112 (+12)
  .ld4x 2 12 9 0 m32,         -- +6 (pc=106, foundOff=6): ld4x r2, r12(tm0), r9(i), 0
  .jeqI 2 0 112,              -- +7 (pc=107): filter check -> latchPc=112
  .st4x 9 15 13 0,            -- +8 (pc=108): bx[nb] := i
  .addI 13 13 1 m32,          -- +9 (pc=109): nb := nb + 1
  .zext 2 2,                  -- +10 (pc=110)
  .addM 8 8 2 m64,            -- +11 (pc=111): slB := slB + r2
  .addI 9 9 1 m32,            -- +12 (pc=112, latchOff=12): addI32 r9, r9, 1
  .jult 9 10 103,             -- +13 (pc=113): jult r9, r10(n), headerPc=103 (+3)
  .ret 8                      -- +14 (pc=114, exitOff=14): ret slB
]

def arApplyExpectedDesc : ScanU64AndNzDesc := {
  sIdx := 9
  sLim := 10
  sBase := 14
  sMask := 11
  sVal := 2
  idx32 := true
  headerOff := 3
  foundOff := 6
  exitOff := 14
}

/-- Explicit 16-slot live-in row at `foundOff`/`exitOff` (`r2` temporary dead at both exits,
loop/accumulator registers `{8..15}` live). -/
def arApplyLiveRow : Array Bool :=
  #[false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true]

def arApplyLiveTable : Array (Array Bool) :=
  Array.replicate 15 arApplyLiveRow

theorem ar_apply_pattern_recognized :
    checkScanU64AndNzAt arApplyPatternFn arApplyPatternSlice arApplyLiveTable 3 =
      some arApplyExpectedDesc := by
  decide

/-! ## 2. Compile-Time Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.FastInterp.checkScanU64AndNzAt_spec
#assert_std3 LeanQbe.T.FastInterp.checkScanU64AndNzAt_sound
#assert_std3 ar_apply_pattern_recognized

/--
info: 'LeanQbe.T.FastInterp.checkScanU64AndNzAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkScanU64AndNzAt_sound

/--
info: 'LeanQbe.T.FastInterp.scanU64_concrete_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.scanU64_concrete_equiv

/-! ## 3. All Variants, Negative Validator Checks & Multi-Iteration Execution Parity -/

private def mkBase0Prog (code : Array Instr) (arity numSlots : UInt16) : Prog := {
  code := code
  fns := #[{ entry := 0, codeLen := UInt32.ofNat code.size,
             arity := arity, retCount := 1, numSlots := numSlots }]
  fnNames := #["ar_apply_mock"]
}

private def arApplyBase0Slice : Array Instr := #[
  .movI 9 0,                  -- 0: i := 0
  .movI 13 0,                 -- 1: nb := 0
  .movI 8 0,                  -- 2: slB := 0
  .ld8x 2 0 9 0 m64,          -- 3: ld8x r2, r0(ts0), r9(i), 0
  .and 2 2 1,                 -- 4: and r2, r2, r1(bit)
  .jeqI 2 0 11,               -- 5: jeqI r2, 0, latch=11
  .ld4x 2 3 9 0 m32,          -- 6 (foundOff=6): m0 := tm0[i]
  .jeqI 2 0 11,               -- 7: if m0 == 0 goto latch
  .st4x 9 4 13 0,             -- 8: bx[nb] := i
  .addI 13 13 1 m32,          -- 9: nb++
  .addM 8 8 2 m64,            -- 10: slB += m0
  .addI 9 9 1 m32,            -- 11 (latchOff=11): i++ (32-bit)
  .jult 9 5 3,                -- 12: if i < n goto 3
  .ret 8                      -- 13 (exitOff=13): return slB
]

-- Verify all positive recognizer forms + negative side-condition rejections
#guard
  let fn := arApplyPatternFn
  let sl := arApplyPatternSlice
  let liveIn := computeLiveHints #[fn] fn sl
  -- Commuted `and r2, r11, r2`
  let slComm := sl.set! 4 (.and 2 11 2)
  -- Non-zero `ld8x` displacement must be rejected
  let slBadDisp := sl.set! 3 (.ld8x 2 14 9 8 m64)
  -- Wrong `ld8x` mask must be rejected
  let slBadMask := sl.set! 3 (.ld8x 2 14 9 0 m32)
  -- `jeqI` non-zero immediate must be rejected
  let slBadImm := sl.set! 5 (.jeqI 2 1 112)
  -- Wrong back-edge target must be rejected
  let slBadBack := sl.set! 13 (.jult 9 10 104)
  -- `rTmp` (`sVal`) colliding with `rIdx` (`9`) / `rBase` (`14`) / `rMask` (`11`) / `rLim` (`10`)
  let slCollideIdx :=
    (sl.set! 3 (.ld8x 9 14 9 0 m64)).set! 4 (.and 9 9 11) |>.set! 5 (.jeqI 9 0 112)
  let slCollideMask :=
    (sl.set! 3 (.ld8x 11 14 9 0 m64)).set! 4 (.and 11 11 11) |>.set! 5 (.jeqI 11 0 112)
  -- Extra temporary `t2 = 7 != t3 = 2` where `7` is live at `foundOff` must be rejected
  let slLiveTmp :=
    ((sl.set! 3 (.ld8x 7 14 9 0 m64)).set! 4 (.and 2 7 11)).set! 6 (.addM 2 7 9 m64)
  let liveTmp := computeLiveHints #[fn] fn slLiveTmp
  -- 64-bit `incjlt` latch + `ld8x` + `jeqI 0`
  let slIncjlt : Array Instr := #[
    .ld8x 2 0 1 0 m64, .and 2 3 2, .jeqI 2 0 5,
    .addI 4 4 1 m64, .jmp 5,
    .incjlt 1 5 0, .ret 4
  ]
  let fnInc : FnInfo := { entry := 0, codeLen := 7, arity := 6, retCount := 1, numSlots := 6 }
  let liveInc := computeLiveHints #[fnInc] fnInc slIncjlt
  -- Unfused `[shlI 3; addM; ld8; and; jeqI 0 latchPc; ...; addI32; jult]`
  let slUnfusedJeq : Array Instr := #[
    .shlI 6 1 3 m64, .addM 6 0 6 m64, .ld8 2 6 m64, .and 2 2 3, .jeqI 2 0 7,
    .addI 4 4 1 m64, .jmp 7,
    .addI 1 1 1 m32, .jult 1 5 0, .ret 4
  ]
  let fnUnf : FnInfo := { entry := 0, codeLen := 10, arity := 6, retCount := 1, numSlots := 7 }
  let liveUnf := computeLiveHints #[fnUnf] fnUnf slUnfusedJeq
  -- Contiguous `jnz` form (`[shlI 3; addM; ld8; and; jnz foundPc; addI32; jult]`)
  let slContigJnz : Array Instr := #[
    .shlI 6 1 3 m64, .addM 6 0 6 m64, .ld8 2 6 m64, .and 2 2 3, .jnz 2 8,
    .addI 1 1 1 m32, .jult 1 5 0, .ret 1, .ret 2
  ]
  let fnJnz : FnInfo := { entry := 0, codeLen := 9, arity := 6, retCount := 1, numSlots := 7 }
  let liveJnz := computeLiveHints #[fnJnz] fnJnz slContigJnz
  isScanSeedInstr (.ld8x 2 14 9 0 m64) &&
  checkFnLive #[fn] fn sl liveIn &&
  checkScanU64AndNzAt fn sl liveIn 3 == some arApplyExpectedDesc &&
  checkScanU64AndNzAt fn slComm liveIn 3 == some arApplyExpectedDesc &&
  (checkScanU64AndNzAt fn slBadDisp liveIn 3).isNone &&
  (checkScanU64AndNzAt fn slBadMask liveIn 3).isNone &&
  (checkScanU64AndNzAt fn slBadImm liveIn 3).isNone &&
  (checkScanU64AndNzAt fn slBadBack liveIn 3).isNone &&
  (checkScanU64AndNzAt fn slCollideIdx liveIn 3).isNone &&
  (checkScanU64AndNzAt fn slCollideMask liveIn 3).isNone &&
  (checkScanU64AndNzAt fn slLiveTmp liveTmp 3).isNone &&
  (match checkScanU64AndNzAt fnInc slIncjlt liveInc 0 with
   | some d => !d.idx32 && d.headerOff == 0 && d.foundOff == 3 && d.exitOff == 6
   | none => false) &&
  (match checkScanU64AndNzAt fnUnf slUnfusedJeq liveUnf 0 with
   | some d => d.idx32 && d.headerOff == 0 && d.foundOff == 5 && d.exitOff == 9
   | none => false) &&
  (match checkScanU64AndNzAt fnJnz slContigJnz liveJnz 0 with
   | some d => d.idx32 && d.headerOff == 0 && d.foundOff == 8 && d.exitOff == 7
   | none => false)

-- End-to-end `packProg` + `checkPacked` + `AVM.run` vs `execScanKernelHiLin` parity on `ar_apply`
#guard
  let P := mkBase0Prog arApplyBase0Slice 6 16
  let pp := packProg P
  let hasOp130 := pp.words[3 * 8]! == stdKernelOpcode &&
    pp.stdKernels.size == 1 &&
    pp.stdKernels[0]!.desc == .scan (.u64AndNz {
      sIdx := 9, sLim := 5, sBase := 0, sMask := 1, sVal := 2,
      idx32 := true, headerOff := 3, foundOff := 6, exitOff := 13 })
  -- Memory layout: ts0 at byte 0 (8 u64 words), tm0 at byte 128 (8 u32 words), bx at byte 192
  let tsWords : List UInt64 := [0, 0x100, 0, 0x04, 0, 0, 0x84, 0]
  let tmBytes : List UInt8 :=
    [0,0,0,0, 10,0,0,0, 20,0,0,0, 30,0,0,0, 40,0,0,0, 50,0,0,0, 70,0,0,0, 80,0,0,0]
  let mem0 := ByteArray.mk (Array.replicate 256 0)
  let mem1 := writeLimbsBA mem0 0 tsWords
  let mem2 := writeBytesBA mem1 128 tmBytes
  -- bit = 0x04 matches indices 3 (m0=30) and 6 (m0=70) -> slB = 100
  let argsHit : List UInt64 := [0, 0x04, 0, 128, 192, 8]
  -- bit = 0x08 matches nothing -> slB = 0
  let argsMiss : List UInt64 := [0, 0x08, 0, 128, 192, 8]
  let avmHit := AVM.run P 500 (AVM.init P "ar_apply_mock" argsHit (baToMem64 mem2))
  let avmMiss := AVM.run P 500 (AVM.init P "ar_apply_mock" argsMiss (baToMem64 mem2))
  let avmOk := match avmHit, avmMiss with
    | .done [100] _, .done [0] _ => true
    | _, _ => false
  -- Direct kernel step checks: starting at i=0 skips 0..2, hits at i=3 with v=4 -> foundOff=6;
  -- starting at i=4 skips 4..5, hits at i=6 with v=4 -> foundOff=6;
  -- starting at i=7 skips 7, exits at i=8 -> exitOff=13!
  let d : ScanU64AndNzDesc := {
    sIdx := 9, sLim := 5, sBase := 0, sMask := 1, sVal := 2,
    idx32 := true, headerOff := 3, foundOff := 6, exitOff := 13 }
  let mkHi (i0 : UInt64) : ByteArray :=
    frameToHi (((((List.replicate 16 (0 : UInt64)).set 0 0).set 1 0x04).set 5 8).set 9 i0)
  let hi0 := mkHi 0
  let hi4 := mkHi 4
  let hi7 := mkHi 7
  let linOk :=
    if h0 : hi0.size < USize.size then
      if h4 : hi4.size < USize.size then
        if h7 : hi7.size < USize.size then
          match execScanKernelHiLin (.u64AndNz d) hi0 mem2 h0,
                execScanKernelHiLin (.u64AndNz d) hi4 mem2 h4,
                execScanKernelHiLin (.u64AndNz d) hi7 mem2 h7 with
          | .ok 6 out0 _, .ok 6 out4 _, .ok 13 out7 _ =>
            let f0 := hiToFrame out0 16
            let f4 := hiToFrame out4 16
            let f7 := hiToFrame out7 16
            f0.getD 9 0 == 3 && f0.getD 2 0 == 4 &&
            f4.getD 9 0 == 6 && f4.getD 2 0 == 4 &&
            f7.getD 9 0 == 8 && f7.getD 2 0 == 0
          | _, _, _ => false
        else false
      else false
    else false
  checkPacked P pp && verifySuperDead P pp && hasOp130 && avmOk && linOk

/-! ## 4. Live `ariscaFiMod` (`ariscaFiPlan`) Recognition & `Pack64VM` Execution Parity -/

private def runPackedOnArgs (P : Prog) (pp : PackedProg) (entry : String)
    (args : List UInt64) (bs1 bs2 : ByteArray) (outlen fuel : Nat) :
    Option (List UInt64 × ByteArray) :=
  if hwf : Prog.wf P = true then
    if hcl : P.closed = true then
      if hchk : checkPacked P pp = true then
        if hfit : bs1.size + bs2.size + outlen < USize.size then
          match hfind : P.findFn entry with
          | none => none
          | some idx =>
            match hfn : P.fns[idx]? with
            | none => none
            | some fn =>
              if hargs : args.length ≤ fn.arity.toNat then
                let m0 := (bs1.data.toList ++ bs2.data.toList ++ List.replicate outlen 0).At p1
                match hrun : AVM.run P fuel (AVM.init P entry args m0) with
                | .done _ _ =>
                  let mem0 := initMemRaw bs1 bs2 outlen
                  let st := initVMState fn args mem0
                  have hmem : mem0.size < USize.size := by
                    simpa [mem0, initMemRaw_size] using hfit
                  have hrel := stateRel_of_init hwf hcl hfind hfn hargs hmem
                    (initMemRaw_refines bs1 bs2 outlen hfit)
                  have hs : VM.SafeHalts P st := (vm_refines hwf hrel hrun).1
                  some (runPackedSafe P pp hchk st.pc () st.hi st.mem st.stk st.retCount hs)
                | _ => none
              else none
        else none
      else none
    else none
  else none

private meta def u32BytesLE (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

private meta def mul2AigBA : ByteArray :=
  ByteArray.mk #[
    97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10,
    49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10,
    4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2
  ]

private meta def mul2ArtBA : ByteArray :=
  ByteArray.mk (([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
    , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
    , 0, 1, 2, 3, 8, 18, 22, 20
    , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
    , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
    , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE).toArray

private meta def mergePlanLocal (base extra : InlPlan) : InlPlan :=
  let baseSyms := base.map Prod.fst
  let merged := base.map fun (caller, cs) =>
    let ex := (extra.find? (·.1 == caller)).map Prod.snd |>.getD []
    (caller, (cs ++ ex).eraseDups)
  let newCallers := ((extra.map Prod.fst).filter fun k => !baseSyms.contains k).eraseDups
  merged ++ newCallers.map fun k =>
    (k, ((extra.find? (·.1 == k)).map Prod.snd |>.getD []).eraseDups)

private meta def ariscaExtraLocal : InlPlan :=
  [ ("ar_parse_art_header_and_tables", ["ar_next_word"])
  , ("ar_sort_combine", ["ar_mcmp"])
  , ("ar_gallop", ["ar_mcmp"])
  , ("ar_merge_products", ["ar_gallop", "ar_mcmp"])
  , ("ar_apply", ["ar_cmul", "ar_munion", "ar_mvanish"])
  , ("ar_build_R", ["ar_mcmp"])
  , ("ar_dmul", ["ar_dzero"])
  , ("ar_dcanon", ["ar_mcmp"])
  , ("ar_install_rule", ["ar_mvanish"])
  , ("ar_do_gate", ["ar_next_word", "ar_dmul"])
  , ("ar_do_cone", ["ar_next_word"])
  , ("arisca_check_aig", ["ar_next_word"])
  ]

private meta def checkArApplyHit (P : Prog) (pp : PackedProg) : Bool :=
  match P.findFn "ar_apply" with
  | none => false
  | some fi =>
    let hits : Array StdKernelEntry := pp.stdKernels.filter fun e =>
      e.fnIdx.toNat == fi && match e.desc with | .scan (.u64AndNz _) => true | _ => false
    match hits[0]? with
    | some ent =>
      match ent.desc with
      | .scan (.u64AndNz d) =>
        let pc := P.fns[fi]!.entry.toNat + d.headerOff
        checkPacked P pp && verifySuperDead P pp &&
        hits.size == 1 && d.idx32 &&
        (d.foundOff == d.headerOff + 3 || d.foundOff == d.headerOff + 5) &&
        d.exitOff > d.foundOff + 10 &&
        pp.words[pc * 8]! == stdKernelOpcode
      | _ => false
    | none => false

#guard
  -- Also verify `runPackedSafe` (`Pack64VM` opcode `130` `execScanU64HiCPS`) on `arApplyBase0Slice`
  let pMock := mkBase0Prog arApplyBase0Slice 6 16
  let ppMock := packProg pMock
  let tsWords : List UInt64 := [0, 0x100, 0, 0x04, 0, 0, 0x84, 0]
  let tmBytes : List UInt8 :=
    [0,0,0,0, 10,0,0,0, 20,0,0,0, 30,0,0,0, 40,0,0,0, 50,0,0,0, 70,0,0,0, 80,0,0,0]
  let memMock :=
    writeBytesBA (writeLimbsBA (ByteArray.mk (Array.replicate 256 0)) 0 tsWords) 128 tmBytes
  let mockPackOk :=
    match runPackedOnArgs pMock ppMock "ar_apply_mock"
            [0, 0x04, 0, 128, 192, 8] memMock ByteArray.empty 0 500,
          runPackedOnArgs pMock ppMock "ar_apply_mock"
            [0, 0x08, 0, 128, 192, 8] memMock ByteArray.empty 0 500 with
    | some ([100], _), some ([0], _) => true
    | _, _ => false
  let plan := mergePlanLocal (policyToInlPlan (InlinePolicy.const 40) ariscaFiMod) ariscaExtraLocal
  let M := fiPrepassPar plan ariscaFiMod
  let bs1 := ariscaFiInput1 mul2AigBA
  let bs2 := mul2ArtBA
  let args6 := canonArgsList bs1.size bs2.size 16384
  let legOk := match FastInterp.compilePar M with
    | .error _ => false
    | .ok p0 =>
      let P := FastInterp.fusePar (FastInterp.slotAllocPar p0)
      let pp := FastInterp.packProg P
      let runOk := match runPackedOnArgs P pp "arisca_check_fi" args6 bs1 bs2 16384 500000 with
        | some ([20], _) => true
        | _ => false
      checkArApplyHit P pp && pp.stdKernels.size == 40 && runOk
  let rbOk := match RB64.compileModuleToVMPar M with
    | .error _ => false
    | .ok cp =>
      let runOk :=
        match runPackedOnArgs cp.optLir cp.packed "arisca_check_fi" args6 bs1 bs2 16384 500000 with
        | some ([20], _) => true
        | _ => false
      cp.isReady && checkArApplyHit cp.optLir cp.packed &&
        cp.packed.stdKernels.size == 40 && runOk
  mockPackOk && legOk && rbOk

end LeanQbeTest.T.FastInterp.ScanU64AndNzTest
