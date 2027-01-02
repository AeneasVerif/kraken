/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Semantics
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivProofs
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Ultra-Compact Shared-Adder `FastMulDivSlim` Variants for `TV0Bio-Harvard`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivSlim`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
Pareto-optimal drop-in replacements for `qFastMulDiv8` sharing the exact `MulDivIn` (`70b`),
`MulDiv8State` (`110` Pure-FFs, zero dead FFs), and `MulDivOut` (`34b`) schemas:

Key area optimizations verified by SG13G2 Yosys synthesis ablation:
- **Operand commutation (`initAMag = bAbs`, `initAccLo = aAbs` across ALL 10 ops):** since
  `MUL*` and `CLMUL*` are commutative, `aMag` unconditionally loads `bAbs` and `accLo`
  unconditionally loads `aAbs`, eliminating two 32-bit start-muxes (`64` MUX2s) with zero
  extra cycles.
- **Folded `divByZero` hold:** `accLo` is unused when `divByZero = 1`, and `accHi` freezes via
  `holdHi = cntZero || (st.isDiv && st.divByZero)`, eliminating three 32-bit `divByZero` muxes.
- **Single shared main datapath adder (`aAbs` + `MUL` + `DIV`):** collapses `aAbs`, `MUL`, and
  `DIV` onto ONE carry-in adder (`(addA ++ addCin) + (addB ++ addCin)`), while keeping the tiny
  32-bit `negWord` incrementer cleanly separable so flattened `SocHarvard` (which pre-computes
  `mulResPre` to break the `Core <-> MulDiv` loop) dead-code-eliminates `out.result` completely.

Two verified options:
1. **`qFastMulDiv8Slim` (`8`-cycle `MUL*`/`CLMUL*`, `32`-cycle `DIV*`/`REM*`, `110` Pure-FFs):**
   Single shared 36-bit adder across `aAbs`, 3-stage `32×4` carry-gated DPCSA CPA, and `DIV`.
2. **`qFastMulDiv32Slim` (`32`-cycle `MUL*`/`CLMUL*`/`DIV*`/`REM*`, `110` Pure-FFs):**
   Single shared 33-bit adder across `aAbs`, 1-bit/cycle folded `MUL`, and `DIV` (zero CSA, zero
   partial-product array; 31-bit XOR + shared bit-0 adder output for `CLMUL*`). Strictly uniform
   `32`-cycle execution across ALL 10 ops (`qFastMulDiv32Slim_step_ct`, opcode- & operand-free).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivSlim

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivProofs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath

public section

-- Registered `M8Slim` shared-adder request bundle (`74` bits) emitted BEFORE `CoreHarvard`
-- so `M8Slim` can fold its 36-bit CPA/DIV adder onto `CoreHarvard`'s `qHcAdder36Cin` without any
-- combinational loop.
quartz_struct! MulAddReqBundle where
  mulAddReq : BitVec 1
  mulAddA   : BitVec 36
  mulAddB   : BitVec 36
  mulAddCin : BitVec 1

-- Extended `MulDiv` input (`138` bits) receiving the 36-bit sum `extSum` from `CoreHarvard`'s
-- shared `qHcAdder36Cin` and 32-bit `extNegB` (`0 - v2`) from `CoreHarvard`'s shared `effAddr`.
quartz_struct! MulDivSharedIn where
  rstN    : BitVec 1
  start   : BitVec 1
  isClmul : BitVec 1
  f3      : BitVec 3
  opA     : BitVec 32
  opB     : BitVec 32
  extSum  : BitVec 36
  extNegB : BitVec 32

end

@[expose] public section

/-! ## 1. Synthesizable `qFastMulDiv8Slim` (Single Shared 36-Bit Adder + Commuted Init) -/

/-- Area-optimized constant-time **`8`-cycle folded `32×4` carry-gated DPCSA multiplier + `Zbkc`
carryless multiplier + `32`-cycle restoring divider** on **`110` Pure-FFs** (`MulDiv8State`),
sharing **ONE single 36-bit adder** across `aAbs`, DPCSA final CPA, and `DIV` trial subtraction,
with commuted start loading (`aMag := bAbs`, `accLo := aAbs`) and folded `divByZero` hold. -/
def qFastMulDiv8Slim {var fn} :
    QFns var fn (.pair MulDiv8State.qtype MulDivIn.qtype)
      (.pair MulDiv8State.qtype MulDivOut.qtype) :=
  (quartz|
    fn fast_muldiv8_slim_step (arg) :=
      let (st, inp) := arg
      -- Start-cycle decode (`bAbs` is the sole standalone start negator)
      let stIsClm   := inp.isClmul
      let stIsDiv   := (!stIsClm) && inp.f3[2]
      let f3LoIn    := inp.f3[1:0]
      let stMulSgnA := (f3LoIn == 1#2) || (f3LoIn == 2#2)
      let stMulSgnB := f3LoIn == 1#2
      let stDivSgn  := !inp.f3[0]
      let aNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnA) && inp.opA[31]
      let bNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnB) && inp.opB[31]
      let bAbs := if bNeg then (0#32 - inp.opB) else inp.opB
      let divZ := stIsDiv && (inp.opB == 0#32)
      let stCnt := if stIsDiv then 32#6 else 8#6
      -- Shared 8-cycle 32x4 carry-gated DPCSA partial products (MUL* and CLMUL*)
      let n4      := st.accLo[3:0]
      let cp0     := if n4[0] then (0#3 ++ st.aMag) else 0#35
      let cp1     := if n4[1] then ((0#2 ++ st.aMag) ++ 0#1) else 0#35
      let cp2     := if n4[2] then ((0#1 ++ st.aMag) ++ 0#2) else 0#35
      let cp3     := if n4[3] then (st.aMag ++ 0#3) else 0#35
      let carryEn := !st.isClmul
      let a0      := 0#4 ++ st.accHi
      let p0      := 0#1 ++ cp0
      let p1      := 0#1 ++ cp1
      let p2      := 0#1 ++ cp2
      let p3      := 0#1 ++ cp3
      let x01     := a0 ^^^ p0
      let s1      := x01 ^^^ p1
      let c1      :=
        if carryEn then ((((a0 &&& p0) ||| (x01 &&& p1))[34:0]) ++ 0#1) else 0#36
      let x12     := s1 ^^^ c1
      let s2      := x12 ^^^ p2
      let c2      :=
        if carryEn then ((((s1 &&& c1) ||| (x12 &&& p2))[34:0]) ++ 0#1) else 0#36
      let x23     := s2 ^^^ c2
      let s3      := x23 ^^^ p3
      let c3      :=
        if carryEn then ((((s2 &&& c2) ||| (x23 &&& p3))[34:0]) ++ 0#1) else 0#36
      -- ONE SINGLE shared 36-bit datapath adder with carry-in (LSB doubling trick):
      --   !st.busy            -> aAbs:   (0#4 ++ ~~~inp.opA) + 0#36 + 1
      --   st.busy && st.isDiv -> divSub: (0#3 ++ trial33) + (0#3 ++ (1#1 ++ ~~~aMag)) + 1
      --   st.busy && !st.isDiv-> mulCpa: s3 + c3 + 0 (CLMUL has c3 = 0)
      let trial33 := st.accHi ++ st.accLo[31]
      let addA :=
        if !st.busy then (0#4 ++ ~~~inp.opA)
        else if st.isDiv then (0#3 ++ trial33)
        else s3
      let addB :=
        if !st.busy then 0#36
        else if st.isDiv then (0#3 ++ (1#1 ++ ~~~st.aMag))
        else c3
      let addCin := if !st.busy then 1#1 else st.isDiv
      let addSum := $(qHcAdder36Cin (quartz| addA) (quartz| addB) (quartz| addCin))
      -- Commuted start-cycle setup (`aMag := bAbs`, `accLo := aAbs` for ALL 10 ops!)
      let aAbs      := if aNeg then addSum[31:0] else inp.opA
      let initAccHi := if divZ then inp.opA else 0#32
      let initNeg   := aNeg ^^^ bNeg
      -- Active MUL / CLMUL & DIV step outputs from shared adder
      let mulClmHi' := addSum[35:4]
      let mulClmLo' := addSum[3:0] ++ st.accLo[31:4]
      let sub33     := addSum[32:0]
      let geDiv     := !sub33[32]
      let divHiStep := if geDiv then sub33[31:0] else trial33[31:0]
      let divLoStep := st.accLo[30:0] ++ geDiv
      -- Control & folded `divByZero` next-state transition
      let cntZero := st.cnt == 0#6
      let cntStep := st.cnt - 1#6
      let holdHi  := cntZero || (st.isDiv && st.divByZero)
      let stepHi  := if st.isDiv then divHiStep else mulClmHi'
      let stepLo  := if st.isDiv then divLoStep else mulClmLo'
      let busyHi  := if holdHi then st.accHi else stepHi
      let busyLo  := if cntZero then st.accLo else stepLo
      let stNext : MulDiv8State.qtype :=
        if !inp.rstN then const(mulDiv8StateReset.toQ)
        else if st.busy then
          { st with
            busy := !cntZero, cnt := if cntZero then st.cnt else cntStep
          , accHi := busyHi, accLo := busyLo }
        else if inp.start then
          { busy := 1#1, cnt := stCnt, f3Lo := f3LoIn, negOut := initNeg
          , remNeg := aNeg, divByZero := divZ, isDiv := stIsDiv, isClmul := stIsClm
          , aMag := bAbs, accHi := initAccHi, accLo := aAbs : MulDiv8State.qtype }
        else
          st
      -- Separable output sign restoration (cleanly DCE'd in flattened SoC `stonly` builds)
      let wantHi :=
        if st.isClmul || st.isDiv then st.f3Lo[1] else (st.f3Lo != 0#2)
      let rawWord := if wantHi then st.accHi else st.accLo
      let doNeg :=
        (!st.isClmul) &&
        (if st.isDiv then (if st.f3Lo[1] then st.remNeg else st.negOut) else st.negOut)
      let negCin     := if (!st.isDiv) && wantHi then (st.accLo == 0#32) else 1#1
      let negWord    := (~~~rawWord) + (0#31 ++ negCin)
      let signedWord := if doNeg then negWord else rawWord
      let resVal :=
        if st.isDiv && (!st.f3Lo[1]) && st.divByZero then 0xFFFFFFFF#32
        else if st.isDiv && st.f3Lo[1] && st.divByZero then st.accHi
        else signedWord
      let out : MulDivOut.qtype :=
        { busy   := inp.rstN && st.busy
        , done   := inp.rstN && st.busy && cntZero
        , result := resVal }
      (stNext, out))

/-! ## 1b. Core-Shared `HC36_cin` Acyclic Split (`qFastMulDiv8SlimPre` + `qFastMulDiv8SlimPost`) -/

/-- Purely registered pre-stage of `qFastMulDiv8Slim` (`32×4` carry-gated DPCSA + `DIV` trial
operand mux) emitting `MulAddReqBundle` (`mulAddReq = st.busy`, `mulAddA`, `mulAddB`, `mulAddCin`)
into `CoreHarvard`'s shared `qHcAdder36Cin`. -/
def qFastMulDiv8SlimPre {var fn} :
    QFns var fn MulDiv8State.qtype MulAddReqBundle.qtype :=
  (quartz|
    fn fast_muldiv8_slim_pre (st) :=
      let n4 := st.accLo[3:0]
      let cp0 := if n4[0] then (0#3 ++ st.aMag) else 0#35
      let cp1 := if n4[1] then ((0#2 ++ st.aMag) ++ 0#1) else 0#35
      let cp2 := if n4[2] then ((0#1 ++ st.aMag) ++ 0#2) else 0#35
      let cp3 := if n4[3] then (st.aMag ++ 0#3) else 0#35
      let carryEn := !st.isClmul; let a0 := 0#4 ++ st.accHi
      let p0 := 0#1 ++ cp0; let p1 := 0#1 ++ cp1; let p2 := 0#1 ++ cp2; let p3 := 0#1 ++ cp3
      let x01 := a0 ^^^ p0; let s1 := x01 ^^^ p1
      let c1 := if carryEn then ((((a0 &&& p0) ||| (x01 &&& p1))[34:0]) ++ 0#1) else 0#36
      let x12 := s1 ^^^ c1; let s2 := x12 ^^^ p2
      let c2 := if carryEn then ((((s1 &&& c1) ||| (x12 &&& p2))[34:0]) ++ 0#1) else 0#36
      let x23 := s2 ^^^ c2; let s3 := x23 ^^^ p3
      let c3 := if carryEn then ((((s2 &&& c2) ||| (x23 &&& p3))[34:0]) ++ 0#1) else 0#36
      let trial33 := st.accHi ++ st.accLo[31]
      -- Done-cycle (`cnt == 0`) sign restoration folded onto Core's shared `qHcAdder36Cin`!
      let cntZero := st.cnt == 0#6
      let wantHi := if st.isClmul || st.isDiv then st.f3Lo[1] else (st.f3Lo != 0#2)
      let rawWord := if wantHi then st.accHi else st.accLo
      let doNeg := (!st.isClmul) &&
        (if st.isDiv then (if st.f3Lo[1] then st.remNeg else st.negOut) else st.negOut)
      let negCin := if (!st.isDiv) && wantHi then (st.accLo == 0#32) else 1#1
      let divZ := st.isDiv && st.divByZero
      let doInv := (!divZ) && doNeg; let forceOnes := divZ && (!st.f3Lo[1])
      let finA := if forceOnes then 0xFFFFFFFF#32 else if doInv then (~~~rawWord) else rawWord
      let finCin := doInv && negCin
      let addA := if cntZero then (0#4 ++ finA) else if st.isDiv then (0#3 ++ trial33) else s3
      let rawB := if st.isDiv then (0#3 ++ (1#1 ++ ~~~st.aMag)) else c3
      let addB := if cntZero then 0#36 else rawB
      let addCin := if cntZero then finCin else st.isDiv
      { mulAddReq := st.busy, mulAddA := addA, mulAddB := addB, mulAddCin := addCin
        : MulAddReqBundle.qtype })

/-- Adder-free post-stage of `qFastMulDiv8Slim` consuming the 36-bit sum `inp.extSum` from
`CoreHarvard`'s shared `qHcAdder36Cin` across `aAbs`, `MUL*`/`CLMUL*`, and `DIV*`/`REM*`. -/
def qFastMulDiv8SlimPost {var fn} :
    QFns var fn (.pair MulDiv8State.qtype MulDivSharedIn.qtype)
      (.pair MulDiv8State.qtype MulDivOut.qtype) :=
  (quartz|
    fn fast_muldiv8_slim_post (arg) :=
      let (st, inp) := arg
      let stIsClm := inp.isClmul; let stIsDiv := (!stIsClm) && inp.f3[2]
      let f3LoIn := inp.f3[1:0]; let stMulSgnA := (f3LoIn == 1#2) || (f3LoIn == 2#2)
      let stMulSgnB := f3LoIn == 1#2; let stDivSgn := !inp.f3[0]
      let aNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnA) && inp.opA[31]
      let bNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnB) && inp.opB[31]
      -- M4_UNCOUPLE_MUL_ADDR (Patch 09 Lever a: standard `+ 1#32` saves ~1k um2 / 250 pins;
      -- ANY->MUL already has 82.07 MHz routed margin on 71.21 MHz Slow!)
      let negB := (~~~inp.opB) + 1#32
      let bAbs := if bNeg then negB else inp.opB
      let divZ := stIsDiv && (inp.opB == 0#32); let stCnt := if stIsDiv then 32#6 else 8#6
      let addSum := inp.extSum; let aAbs := if aNeg then addSum[31:0] else inp.opA
      let initAccHi := if divZ then inp.opA else 0#32; let initNeg := aNeg ^^^ bNeg
      let trial33 := st.accHi ++ st.accLo[31]
      let mulClmHi' := addSum[35:4]; let mulClmLo' := addSum[3:0] ++ st.accLo[31:4]
      let sub33 := addSum[32:0]; let geDiv := !sub33[32]
      let divHiStep := if geDiv then sub33[31:0] else trial33[31:0]
      let divLoStep := st.accLo[30:0] ++ geDiv
      let cntZero := st.cnt == 0#6; let cntStep := st.cnt - 1#6
      let holdHi := cntZero || (st.isDiv && st.divByZero)
      let stepHi := if st.isDiv then divHiStep else mulClmHi'
      let stepLo := if st.isDiv then divLoStep else mulClmLo'
      let busyHi := if holdHi then st.accHi else stepHi
      let busyLo := if cntZero then st.accLo else stepLo
      let stNext : MulDiv8State.qtype :=
        if !inp.rstN then const(mulDiv8StateReset.toQ)
        else if st.busy then
          { st with busy := !cntZero, cnt := if cntZero then st.cnt else cntStep
          , accHi := busyHi, accLo := busyLo }
        else if inp.start then
          { busy := 1#1, cnt := stCnt, f3Lo := f3LoIn, negOut := initNeg
          , remNeg := aNeg, divByZero := divZ, isDiv := stIsDiv, isClmul := stIsClm
          , aMag := bAbs, accHi := initAccHi, accLo := aAbs : MulDiv8State.qtype }
        else st
      let wantHi := if st.isClmul || st.isDiv then st.f3Lo[1] else (st.f3Lo != 0#2)
      let rawWord := if wantHi then st.accHi else st.accLo
      let doNeg := (!st.isClmul) &&
        (if st.isDiv then (if st.f3Lo[1] then st.remNeg else st.negOut) else st.negOut)
      let negCin := if (!st.isDiv) && wantHi then (st.accLo == 0#32) else 1#1
      let negWord := (~~~rawWord) + (0#31 ++ negCin)
      let signedWord := if doNeg then negWord else rawWord
      let resVal :=
        if st.isDiv && (!st.f3Lo[1]) && st.divByZero then 0xFFFFFFFF#32
        else if st.isDiv && st.f3Lo[1] && st.divByZero then st.accHi
        else signedWord
      let out : MulDivOut.qtype :=
        { busy := inp.rstN && st.busy, done := inp.rstN && st.busy && cntZero, result := resVal }
      (stNext, out))

/-! ## 2. Synthesizable `qFastMulDiv32Slim` (Single Shared 33-Bit Adder + Commuted Init) -/

/-- Ultra-minimal constant-time **`32`-cycle 1-bit/cycle folded `MUL*`/`CLMUL*`/`DIV*`/`REM*`**
unit on **`110` Pure-FFs** (`MulDiv8State`), sharing **ONE single 33-bit adder** across `aAbs`,
radix-2 `MUL`, and restoring `DIV` (zero CSA, zero partial-product array; 31-bit XOR + shared
adder LSB for `CLMUL*`), with commuted start loading (`aMag := bAbs`, `accLo := aAbs`) and
folded `divByZero` hold. Every operation executes in strictly uniform `32` cycles. -/
def qFastMulDiv32Slim {var fn} :
    QFns var fn (.pair MulDiv8State.qtype MulDivIn.qtype)
      (.pair MulDiv8State.qtype MulDivOut.qtype) :=
  (quartz|
    fn fast_muldiv32_slim_step (arg) :=
      let (st, inp) := arg
      -- Start-cycle decode (`bAbs` is the sole standalone start negator)
      let stIsClm   := inp.isClmul
      let stIsDiv   := (!stIsClm) && inp.f3[2]
      let f3LoIn    := inp.f3[1:0]
      let stMulSgnA := (f3LoIn == 1#2) || (f3LoIn == 2#2)
      let stMulSgnB := f3LoIn == 1#2
      let stDivSgn  := !inp.f3[0]
      let aNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnA) && inp.opA[31]
      let bNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnB) && inp.opB[31]
      let bAbs := if bNeg then (0#32 - inp.opB) else inp.opB
      let divZ := stIsDiv && (inp.opB == 0#32)
      -- ONE SINGLE shared 33-bit datapath adder with carry-in (LSB doubling trick):
      --   !st.busy             -> aAbs:   (0#1 ++ ~~~inp.opA) + 0#33 + 1
      --   st.busy && st.isDiv  -> divSub: trial33 + (1#1 ++ ~~~aMag) + 1
      --   st.busy && !st.isDiv -> mulAdd: (0#1 ++ accHi) + mulB33 + 0
      let trial33 := st.accHi ++ st.accLo[31]
      let mulA33  := 0#1 ++ st.accHi
      let mulB32  := if st.accLo[0] then st.aMag else 0#32
      let mulB33  := 0#1 ++ mulB32
      let addA :=
        if !st.busy then (0#1 ++ ~~~inp.opA)
        else if st.isDiv then trial33
        else mulA33
      let addB :=
        if !st.busy then 0#33
        else if st.isDiv then (1#1 ++ ~~~st.aMag)
        else mulB33
      let addCin := if !st.busy then 1#1 else st.isDiv
      let sum34  := (addA ++ addCin) + (addB ++ addCin)
      let addSum := sum34[33:1]
      -- Commuted start-cycle setup (`aMag := bAbs`, `accLo := aAbs` for ALL 10 ops!)
      let aAbs      := if aNeg then addSum[31:0] else inp.opA
      let initAccHi := if divZ then inp.opA else 0#32
      let initNeg   := aNeg ^^^ bNeg
      -- Active 1-bit/cycle MUL / CLMUL & DIV step outputs (CLMUL shares `addSum[0]`!)
      let clmX      := st.accHi ^^^ mulB32
      let clmHi     := 0#1 ++ clmX[31:1]
      let mulClmHi' := if st.isClmul then clmHi else addSum[32:1]
      let mulClmLo' := addSum[0] ++ st.accLo[31:1]
      let geDiv     := !addSum[32]
      let divHiStep := if geDiv then addSum[31:0] else trial33[31:0]
      let divLoStep := st.accLo[30:0] ++ geDiv
      -- Control & folded `divByZero` next-state transition (uniform 32 cycles for ALL 10 ops!)
      let cntZero := st.cnt == 0#6
      let cntStep := st.cnt - 1#6
      let holdHi  := cntZero || (st.isDiv && st.divByZero)
      let stepHi  := if st.isDiv then divHiStep else mulClmHi'
      let stepLo  := if st.isDiv then divLoStep else mulClmLo'
      let busyHi  := if holdHi then st.accHi else stepHi
      let busyLo  := if cntZero then st.accLo else stepLo
      let stNext : MulDiv8State.qtype :=
        if !inp.rstN then const(mulDiv8StateReset.toQ)
        else if st.busy then
          { st with
            busy := !cntZero, cnt := if cntZero then st.cnt else cntStep
          , accHi := busyHi, accLo := busyLo }
        else if inp.start then
          { busy := 1#1, cnt := 32#6, f3Lo := f3LoIn, negOut := initNeg
          , remNeg := aNeg, divByZero := divZ, isDiv := stIsDiv, isClmul := stIsClm
          , aMag := bAbs, accHi := initAccHi, accLo := aAbs : MulDiv8State.qtype }
        else
          st
      -- Separable output sign restoration (cleanly DCE'd in flattened SoC `stonly` builds)
      let wantHi :=
        if st.isClmul || st.isDiv then st.f3Lo[1] else (st.f3Lo != 0#2)
      let rawWord := if wantHi then st.accHi else st.accLo
      let doNeg :=
        (!st.isClmul) &&
        (if st.isDiv then (if st.f3Lo[1] then st.remNeg else st.negOut) else st.negOut)
      let negCin     := if (!st.isDiv) && wantHi then (st.accLo == 0#32) else 1#1
      let negWord    := (~~~rawWord) + (0#31 ++ negCin)
      let signedWord := if doNeg then negWord else rawWord
      let resVal :=
        if st.isDiv && (!st.f3Lo[1]) && st.divByZero then 0xFFFFFFFF#32
        else if st.isDiv && st.f3Lo[1] && st.divByZero then st.accHi
        else signedWord
      let out : MulDivOut.qtype :=
        { busy   := inp.rstN && st.busy
        , done   := inp.rstN && st.busy && cntZero
        , result := resVal }
      (stNext, out))

/-! ## 3. Typed Step & Multi-Cycle Runners -/

def mulDiv8SlimStep (st : MulDiv8State) (inp : MulDivIn) : MulDiv8State × MulDivOut :=
  let r := (qFastMulDiv8Slim (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (MulDiv8State.ofQ r.1, MulDivOut.ofQ r.2)

def mulDiv8SlimRun : Nat → MulDiv8State → MulDiv8State
  | 0, st => st
  | k + 1, st => mulDiv8SlimRun k (mulDiv8SlimStep st mulDivIdleIn).1

def runMulDiv8Slim (cycles : Nat) (isClmul : BitVec 1) (f3 : BitVec 3)
    (a b : BitVec 32) : BitVec 32 × Bool :=
  let st1 := (mulDiv8SlimStep mulDiv8StateReset
    { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := a, opB := b }).1
  let stN := mulDiv8SlimRun cycles st1
  let (_, out) := mulDiv8SlimStep stN mulDivIdleIn
  (out.result, out.done == 1#1)

def mulDiv32SlimStep (st : MulDiv8State) (inp : MulDivIn) : MulDiv8State × MulDivOut :=
  let r := (qFastMulDiv32Slim (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (MulDiv8State.ofQ r.1, MulDivOut.ofQ r.2)

def mulDiv32SlimRun : Nat → MulDiv8State → MulDiv8State
  | 0, st => st
  | k + 1, st => mulDiv32SlimRun k (mulDiv32SlimStep st mulDivIdleIn).1

def runMulDiv32Slim (isClmul : BitVec 1) (f3 : BitVec 3)
    (a b : BitVec 32) : BitVec 32 × Bool :=
  let st1 := (mulDiv32SlimStep mulDiv8StateReset
    { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := a, opB := b }).1
  let stN := mulDiv32SlimRun 32 st1
  let (_, out) := mulDiv32SlimStep stN mulDivIdleIn
  (out.result, out.done == 1#1)

/-! ## 4. PHOAS Well-Formedness (`<= std3`) -/

theorem qFastMulDiv8Slim_wf :
    QFns.Wf (fun var fn => qFastMulDiv8Slim (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qFastMulDiv8Slim (var := var) (fn := fn)) (fun _ _ => rfl)

theorem qFastMulDiv8SlimPre_wf :
    QFns.Wf (fun var fn => qFastMulDiv8SlimPre (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qFastMulDiv8SlimPre (var := var) (fn := fn)) (fun _ _ => rfl)

theorem qFastMulDiv8SlimPost_wf :
    QFns.Wf (fun var fn => qFastMulDiv8SlimPost (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qFastMulDiv8SlimPost (var := var) (fn := fn))
    (fun _ _ => rfl)

theorem mulDiv8Shared_sizes :
    MulAddReqBundle.qtype.size = 74 ∧ MulAddReqBundle.qtype.hasNoPadding = true ∧
    MulDivSharedIn.qtype.size = 138 ∧ MulDivSharedIn.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem qFastMulDiv32Slim_wf :
    QFns.Wf (fun var fn => qFastMulDiv32Slim (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qFastMulDiv32Slim (var := var) (fn := fn)) (fun _ _ => rfl)

/-! ## 5. Shared Adder Carry-In, BitVec, & `CLMUL` Commutativity Identities (`<= std3`) -/

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide

private theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  revert x; decide

private theorem bv3_cases (f : BitVec 3) :
    f = 0#3 ∨ f = 1#3 ∨ f = 2#3 ∨ f = 3#3 ∨ f = 4#3 ∨ f = 5#3 ∨ f = 6#3 ∨ f = 7#3 := by
  revert f; decide

private theorem bv1_ofBool_false_eq : BitVec.ofBool false = 0#1 := rfl
private theorem bv1_ofBool_true_eq  : BitVec.ofBool true  = 1#1 := rfl

private theorem bv1_ofBool_bne0 (a : Bool) : (BitVec.ofBool a != 0#1) = a := by
  cases a <;> rfl

private theorem bv1_zero_and (x : BitVec 1) : (0#1 &&& x) = 0#1 := by revert x; decide

private theorem bv4_extract_bit (n : BitVec 4) (k : Nat) (_hk : k < 4) :
    (n.extractLsb' k 1 != 0#1) = n.getLsbD k := by
  have h : n.extractLsb' k 1 = BitVec.ofBool (n.getLsbD k) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [BitVec.getLsbD_extractLsb']
    cases n.getLsbD k <;> simp
  rw [h]; exact bv1_ofBool_bne0 _

private theorem bv32_bit31_eq_ofBool_msb (x : BitVec 32) :
    x.extractLsb' 31 1 = BitVec.ofBool x.msb := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  rw [BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last]
  cases x.getLsbD 31 <;> rfl

private theorem bv32_bit0_bne0 (x : BitVec 32) :
    (x.extractLsb' 0 1 != 0#1) = x.getLsbD 0 := by
  have h : x.extractLsb' 0 1 = BitVec.ofBool (x.getLsbD 0) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [BitVec.getLsbD_extractLsb']
    cases x.getLsbD 0 <;> simp
  rw [h]; exact bv1_ofBool_bne0 _

private theorem bv33_bit32_eq_zero_iff (x : BitVec 33) :
    (BitVec.ofBool (x.extractLsb' 32 1 == 0#1)) = BitVec.ofBool (!x.getLsbD 32) := by
  have hb : x.extractLsb' 32 1 = BitVec.ofBool (x.getLsbD 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [BitVec.getLsbD_extractLsb']
    cases x.getLsbD 32 <;> rfl
  rw [hb]
  cases x.getLsbD 32 <;> rfl

private theorem bv64_extract_hi32 (hi lo : BitVec 32) :
    (hi ++ lo : BitVec 64).extractLsb' 32 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [h, show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega]

private theorem bv64_extract_lo32 (hi lo : BitVec 32) :
    (hi ++ lo : BitVec 64).extractLsb' 0 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [h]

private theorem bv64_lo32_mul (a b : BitVec 32) (p : BitVec 64)
    (hp : p.toNat = a.toNat * b.toNat) : p.extractLsb' 0 32 = a * b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hp, BitVec.toNat_mul]

private theorem nat_two_mul_or_one (n : Nat) : (2 * n) ||| 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero => simp
  | succ m =>
    have hm1 : (1 : Nat).testBit (m + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 / 2 ^ (m + 1) = 0 :=
        Nat.div_eq_of_lt (by have := Nat.one_le_two_pow (n := m); omega)
      simp [this]
    rw [Nat.testBit_or, hm1, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hd1 : (2 * n) / 2 = n := by omega
    have hd2 : (2 * n + 1) / 2 = n := by omega
    rw [hd1, hd2]

private theorem bv_append_cin0_toNat {w : Nat} (a : BitVec w) :
    (a ++ 0#1 : BitVec (w + 1)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero]
  omega

private theorem bv_append_cin1_toNat {w : Nat} (a : BitVec w) :
    (a ++ 1#1 : BitVec (w + 1)).toNat = 2 * a.toNat + 1 := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  have h1 : (1#1 : BitVec 1).toNat = 1 := rfl
  rw [h1, show a.toNat * 2 ^ 1 = 2 * a.toNat by omega]
  exact nat_two_mul_or_one a.toNat

/-- LSB carry-in doubling identity with `cin = 0#1`: `((a ++ 0) + (b ++ 0))[w:1] = a + b`. -/
theorem bv_add_cin0 {w : Nat} (a b : BitVec w) :
    (((a ++ 0#1) + (b ++ 0#1) : BitVec (w + 1)).extractLsb' 1 w) = a + b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    bv_append_cin0_toNat, bv_append_cin0_toNat, BitVec.toNat_add]
  have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  rw [hpow, show 2 * a.toNat + 2 * b.toNat = 2 * (a.toNat + b.toNat) by omega,
    Nat.mul_mod_mul_left, show (2 ^ 1 : Nat) = 2 from rfl,
    Nat.mul_div_cancel_left _ (by decide), Nat.mod_mod]

/-- LSB carry-in doubling identity with `cin = 1#1`: `((a ++ 1) + (b ++ 1))[w:1] = a + b + 1`. -/
theorem bv_add_cin1 {w : Nat} (a b : BitVec w) :
    (((a ++ 1#1) + (b ++ 1#1) : BitVec (w + 1)).extractLsb' 1 w) = a + b + BitVec.ofNat w 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    bv_append_cin1_toNat, bv_append_cin1_toNat, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  rw [hpow, show 2 * a.toNat + 1 + (2 * b.toNat + 1) = 2 * (a.toNat + b.toNat + 1) by omega,
    Nat.mul_mod_mul_left, show (2 ^ 1 : Nat) = 2 from rfl,
    Nat.mul_div_cancel_left _ (by decide), Nat.mod_mod, Nat.add_mod]

private theorem bv36_not_add_one (x : BitVec 32) :
    ((0#4 ++ ~~~x) + BitVec.ofNat 36 1).extractLsb' 0 32 = 0#32 - x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hnot : (~~~x).toNat = 2 ^ 32 - 1 - x.toNat := BitVec.toNat_not
  have hz : (0#4 ++ ~~~x : BitVec 36).toNat = (~~~x).toNat := by simp [BitVec.toNat_append]
  have h032 : (0#32 : BitVec 32).toNat = 0 := rfl
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ofNat, hz, h032, hnot, Nat.add_zero]
  omega

private theorem bv36_div_add_one (tr : BitVec 33) (d : BitVec 32) :
    ((0#3 ++ tr) + (0#3 ++ (1#1 ++ ~~~d)) + BitVec.ofNat 36 1).extractLsb' 0 33 =
      tr - (0#1 ++ d) := by
  apply BitVec.eq_of_toNat_eq
  have htr := tr.isLt
  have hd := d.isLt
  have hnot : (~~~d).toNat = 2 ^ 32 - 1 - d.toNat := BitVec.toNat_not
  have htr36 : (0#3 ++ tr : BitVec 36).toNat = tr.toNat := by simp [BitVec.toNat_append]
  have hd33 : (0#1 ++ d : BitVec 33).toNat = d.toNat := by simp [BitVec.toNat_append]
  have hnd33 : (1#1 ++ ~~~d : BitVec 33).toNat = 2 ^ 33 - 1 - d.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    have h1 : (1#1 : BitVec 1).toNat = 1 := rfl
    rw [h1, Nat.one_mul]
    have hor : 2 ^ 32 ||| (~~~d).toNat = 2 ^ 32 + (~~~d).toNat := by
      have hsub := bv64_append_toNat_eq 1#32 (~~~d)
      rw [BitVec.toNat_append, Nat.shiftLeft_eq] at hsub
      simpa using hsub
    rw [hor, hnot]; omega
  have hnd36 : (0#3 ++ (1#1 ++ ~~~d) : BitVec 36).toNat = 2 ^ 33 - 1 - d.toNat := by
    simp [BitVec.toNat_append, hnd33]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ofNat, htr36, hnd36, hd33]
  omega

private theorem bv33_not_add_one (x : BitVec 32) :
    ((0#1 ++ ~~~x) + BitVec.ofNat 33 1).extractLsb' 0 32 = 0#32 - x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hnot : (~~~x).toNat = 2 ^ 32 - 1 - x.toNat := BitVec.toNat_not
  have hz : (0#1 ++ ~~~x : BitVec 33).toNat = (~~~x).toNat := by simp [BitVec.toNat_append]
  have h032 : (0#32 : BitVec 32).toNat = 0 := rfl
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ofNat, hz, h032, hnot, Nat.add_zero]
  omega

private theorem bv33_div_add_one (tr : BitVec 33) (d : BitVec 32) :
    tr + (1#1 ++ ~~~d) + BitVec.ofNat 33 1 = tr - (0#1 ++ d) := by
  apply BitVec.eq_of_toNat_eq
  have htr := tr.isLt
  have hd := d.isLt
  have hnot : (~~~d).toNat = 2 ^ 32 - 1 - d.toNat := BitVec.toNat_not
  have hd33 : (0#1 ++ d : BitVec 33).toNat = d.toNat := by simp [BitVec.toNat_append]
  have hnd33 : (1#1 ++ ~~~d : BitVec 33).toNat = 2 ^ 33 - 1 - d.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    have h1 : (1#1 : BitVec 1).toNat = 1 := rfl
    rw [h1, Nat.one_mul]
    have hor : 2 ^ 32 ||| (~~~d).toNat = 2 ^ 32 + (~~~d).toNat := by
      have hsub := bv64_append_toNat_eq 1#32 (~~~d)
      rw [BitVec.toNat_append, Nat.shiftLeft_eq] at hsub
      simpa using hsub
    rw [hor, hnot]; omega
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hnd33, hd33]
  omega

private theorem bv33_add_bit0_eq_xor (a b : BitVec 33) :
    (a + b).extractLsb' 0 1 = (a ^^^ b).extractLsb' 0 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, Nat.add_zero, hi, decide_true,
    Bool.true_and]
  rw [BitVec.getLsbD, BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_add,
    Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.div_one,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 33)]
  by_cases ha : a.toNat % 2 = 1 <;> by_cases hb : b.toNat % 2 = 1
  · have hsum : (a.toNat + b.toNat) % 2 = 0 := by omega
    simp [ha, hb, hsum]
  · have hsum : (a.toNat + b.toNat) % 2 = 1 := by omega
    simp [ha, hb, hsum]
  · have hsum : (a.toNat + b.toNat) % 2 = 1 := by omega
    simp [ha, hb, hsum]
  · have hsum : (a.toNat + b.toNat) % 2 = 0 := by omega
    simp [ha, hb, hsum]

private theorem bv33_zero_append_if (b : Bool) (x : BitVec 32) :
    (0#1 ++ (if b then x else 0#32) : BitVec 33) = if b then (0#1 ++ x) else 0#33 := by
  cases b <;> simp

private theorem bv33_clmHi_eq (hi a : BitVec 32) (b : Bool) :
    (0#1 ++ (hi ^^^ (if b then a else 0#32)).extractLsb' 1 31 : BitVec 32) =
      ((0#1 ++ hi) ^^^ (if b then (0#1 ++ a) else 0#33)).extractLsb' 1 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    by_cases h31 : i < 31
    · simp [h31, show i < 32 by omega, show 1 + i < 32 by omega]
    · have hi31 : i = 31 := by omega
      subst hi31; simp
  · simp only [↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor]
    by_cases h31 : i < 31
    · simp [h31, show i < 32 by omega, show 1 + i < 32 by omega]
    · have hi31 : i = 31 := by omega
      subst hi31; simp

/-! ## 6. Exact 32-Cycle Radix-2 `MUL`, `CLMUL`, & `CLMUL` Commutativity Proofs (`<= std3`) -/

/-- One 1-bit/cycle radix-2 unsigned multiply step on `(hi, lo)` matching `qFastMulDiv32Slim`. -/
def mul1StepPair (a : BitVec 32) (p : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 :=
  let (hi, lo) := p
  let sum33 : BitVec 33 := (0#1 ++ hi) + (if lo.getLsbD 0 then (0#1 ++ a) else 0#33)
  (sum33.extractLsb' 1 32, sum33.extractLsb' 0 1 ++ lo.extractLsb' 1 31)

/-- `k` iterations of `mul1StepPair`. -/
def mul1StepIter (a : BitVec 32) : Nat → BitVec 32 × BitVec 32 → BitVec 32 × BitVec 32
  | 0, p => p
  | k + 1, p => mul1StepIter a k (mul1StepPair a p)

/-- Exact 1-bit/cycle radix-2 unsigned multiply step in `Nat`. -/
theorem mul1_step_nat (a hi lo : BitVec 32) :
    let (hi', lo') := mul1StepPair a (hi, lo)
    hi'.toNat * 2 + (lo'.extractLsb' 31 1).toNat =
      hi.toNat + a.toNat * (if lo.getLsbD 0 then 1 else 0) ∧
    lo'.extractLsb' 0 31 = lo.extractLsb' 1 31 := by
  dsimp only [mul1StepPair]
  let p0 : BitVec 33 := if lo.getLsbD 0 then (0#1 ++ a) else 0#33
  let sum33 : BitVec 33 := (0#1 ++ hi) + p0
  have ha := a.isLt
  have hhi := hi.isLt
  have hp0 : p0.toNat = a.toNat * (if lo.getLsbD 0 then 1 else 0) := by
    dsimp only [p0]; cases lo.getLsbD 0 <;> simp [BitVec.toNat_append]
  have ha0 : (0#1 ++ hi : BitVec 33).toNat = hi.toNat := by simp [BitVec.toNat_append]
  have hsum_lt : hi.toNat + a.toNat * (if lo.getLsbD 0 then 1 else 0) < 2 ^ 33 := by
    cases lo.getLsbD 0 <;> simp <;> omega
  have hsum33 : sum33.toNat = hi.toNat + a.toNat * (if lo.getLsbD 0 then 1 else 0) := by
    change ((0#1 ++ hi) + p0 : BitVec 33).toNat = _
    rw [BitVec.toNat_add, ha0, hp0]
    exact Nat.mod_eq_of_lt hsum_lt
  constructor
  · have hlo_hi : (sum33.extractLsb' 0 1 ++ lo.extractLsb' 1 31).extractLsb' 31 1 =
        sum33.extractLsb' 0 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      have hi0 : i = 0 := by omega
      subst hi0
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp
    change (sum33.extractLsb' 1 32).toNat * 2 +
      ((sum33.extractLsb' 0 1 ++ lo.extractLsb' 1 31).extractLsb' 31 1).toNat = _
    rw [hlo_hi, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, hsum33,
      Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
    have hdiv_lt : (hi.toNat + a.toNat * (if lo.getLsbD 0 then 1 else 0)) / 2 ^ 1 < 2 ^ 32 := by
      omega
    rw [Nat.mod_eq_of_lt hdiv_lt]
    omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']

private theorem mul1StepPair_inv (a b hi lo : BitVec 32) (m : Nat) (hm : m < 32)
    (hRem : lo.toNat % 2 ^ (32 - m) = b.toNat / 2 ^ m)
    (hAcc : hi.toNat * 2 ^ m + lo.toNat / 2 ^ (32 - m) = a.toNat * (b.toNat % 2 ^ m)) :
    let (hi', lo') := mul1StepPair a (hi, lo)
    lo'.toNat % 2 ^ (32 - (m + 1)) = b.toNat / 2 ^ (m + 1) ∧
    hi'.toNat * 2 ^ (m + 1) + lo'.toNat / 2 ^ (32 - (m + 1)) =
      a.toNat * (b.toNat % 2 ^ (m + 1)) := by
  have hStep := mul1_step_nat a hi lo
  generalize mul1StepPair a (hi, lo) = res at hStep ⊢
  rcases res with ⟨hi', lo'⟩
  rcases hStep with ⟨hStep1, hStep2⟩
  let q : BitVec 1 := lo'.extractLsb' 31 1
  let r : Nat := 32 - (m + 1)
  change lo'.toNat % 2 ^ r = b.toNat / 2 ^ (m + 1) ∧
    hi'.toNat * 2 ^ (m + 1) + lo'.toNat / 2 ^ r = a.toNat * (b.toNat % 2 ^ (m + 1))
  have hr1 : r + 1 = 32 - m := by omega
  have hr31 : r + m = 31 := by omega
  have hlo'_decomp : lo'.toNat = q.toNat * 2 ^ 31 + (lo'.extractLsb' 0 31).toNat := by
    have hlt := lo'.isLt
    simp only [q, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have hlo_shr1 : (lo.extractLsb' 1 31).toNat = lo.toNat / 2 := by
    have hlt := lo.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have hlo'Eq : lo'.toNat = 2 ^ r * (q.toNat * 2 ^ m) + lo.toNat / 2 := by
    rw [hlo'_decomp, hStep2, hlo_shr1]
    have hpow31 : 2 ^ 31 = 2 ^ r * 2 ^ m := by rw [← Nat.pow_add, hr31]
    rw [hpow31]; congr 1; ac_rfl
  have hpowR1 : 2 ^ (32 - m) = 2 * 2 ^ r := by
    rw [← hr1, Nat.pow_add, show (2 ^ 1 : Nat) = 2 from rfl, Nat.mul_comm]
  have hpowM1 : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
  have hbit0 : (if lo.getLsbD 0 then 1 else 0) = (b.toNat / 2 ^ m) % 2 := by
    have h1 : (if lo.getLsbD 0 then 1 else 0) = lo.toNat % 2 := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
      by_cases h : lo.toNat % 2 = 1 <;> simp [h] <;> omega
    have hdvd : 2 ∣ 2 ^ (32 - m) := by
      rw [show (2 : Nat) = 2 ^ 1 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
    rw [h1, ← Nat.mod_mod_of_dvd lo.toNat hdvd, hRem]
  have hloDiv2Mod : (lo.toNat / 2) % 2 ^ r = (lo.toNat % 2 ^ (32 - m)) / 2 := by
    have hdm : lo.toNat = 2 * (2 ^ r * (lo.toNat / 2 ^ (32 - m))) +
        lo.toNat % 2 ^ (32 - m) := by
      calc lo.toNat = 2 ^ (32 - m) * (lo.toNat / 2 ^ (32 - m)) +
            lo.toNat % 2 ^ (32 - m) := (Nat.div_add_mod lo.toNat (2 ^ (32 - m))).symm
        _ = 2 * (2 ^ r * (lo.toNat / 2 ^ (32 - m))) + lo.toNat % 2 ^ (32 - m) := by
          rw [hpowR1, Nat.mul_assoc]
    have hdiv : lo.toNat / 2 = 2 ^ r * (lo.toNat / 2 ^ (32 - m)) +
        (lo.toNat % 2 ^ (32 - m)) / 2 := by
      have hm2 := Nat.mul_add_div (by decide : 0 < 2)
        (2 ^ r * (lo.toNat / 2 ^ (32 - m))) (lo.toNat % 2 ^ (32 - m))
      rwa [← hdm] at hm2
    rw [hdiv, Nat.mul_add_mod]
    have hlt : (lo.toNat % 2 ^ (32 - m)) / 2 < 2 ^ r := by
      have hmod : lo.toNat % 2 ^ (32 - m) < 2 * 2 ^ r := by
        rw [← hpowR1]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact Nat.div_lt_of_lt_mul hmod
    exact Nat.mod_eq_of_lt hlt
  constructor
  · rw [hlo'Eq, Nat.mul_add_mod, hloDiv2Mod, hRem, Nat.div_div_eq_div_mul, ← hpowM1]
  · have hdivR : lo'.toNat / 2 ^ r = q.toNat * 2 ^ m + lo.toNat / 2 ^ (32 - m) := by
      rw [hlo'Eq, Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_div_eq_div_mul, ← hpowR1]
    have hbMod : b.toNat % 2 ^ (m + 1) =
        b.toNat % 2 ^ m + 2 ^ m * ((b.toNat / 2 ^ m) % 2) := by
      have h1 := (Nat.div_add_mod b.toNat (2 ^ m)).symm
      have h2 := (Nat.div_add_mod (b.toNat / 2 ^ m) 2).symm
      have h3 : b.toNat = (2 ^ m * 2) * ((b.toNat / 2 ^ m) / 2) +
          (b.toNat % 2 ^ m + 2 ^ m * ((b.toNat / 2 ^ m) % 2)) := by
        calc b.toNat = 2 ^ m * (b.toNat / 2 ^ m) + b.toNat % 2 ^ m := h1
          _ = 2 ^ m * (2 * ((b.toNat / 2 ^ m) / 2) + (b.toNat / 2 ^ m) % 2) +
                b.toNat % 2 ^ m := by rw [← h2]
          _ = (2 ^ m * 2) * ((b.toNat / 2 ^ m) / 2) +
                (b.toNat % 2 ^ m + 2 ^ m * ((b.toNat / 2 ^ m) % 2)) := by
            rw [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl
      rw [hpowM1]
      have hlt : b.toNat % 2 ^ m + 2 ^ m * ((b.toNat / 2 ^ m) % 2) < 2 ^ m * 2 := by
        have hlt1 : b.toNat % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hlt2 : (b.toNat / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hle : 2 ^ m * ((b.toNat / 2 ^ m) % 2) + 2 ^ m ≤ 2 ^ m * 2 := by
          have : 2 ^ m * ((b.toNat / 2 ^ m) % 2 + 1) ≤ 2 ^ m * 2 :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; exact this
        omega
      calc b.toNat % (2 ^ m * 2)
          = ((2 ^ m * 2) * ((b.toNat / 2 ^ m) / 2) +
              (b.toNat % 2 ^ m + 2 ^ m * ((b.toNat / 2 ^ m) % 2))) % (2 ^ m * 2) :=
              congrArg (· % (2 ^ m * 2)) h3
        _ = b.toNat % 2 ^ m + 2 ^ m * ((b.toNat / 2 ^ m) % 2) := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdivR, hbMod, hpowM1]
    calc hi'.toNat * (2 ^ m * 2) + (q.toNat * 2 ^ m + lo.toNat / 2 ^ (32 - m))
        = (hi'.toNat * 2 + q.toNat) * 2 ^ m + lo.toNat / 2 ^ (32 - m) := by
          rw [Nat.add_mul]; have : hi'.toNat * (2 ^ m * 2) = hi'.toNat * 2 * 2 ^ m := by ac_rfl
          rw [this, Nat.add_assoc]
      _ = (hi.toNat + a.toNat * (if lo.getLsbD 0 then 1 else 0)) * 2 ^ m +
            lo.toNat / 2 ^ (32 - m) := by rw [hStep1]
      _ = (hi.toNat * 2 ^ m + lo.toNat / 2 ^ (32 - m)) +
            a.toNat * (2 ^ m * ((b.toNat / 2 ^ m) % 2)) := by
          rw [hbit0, Nat.add_mul]
          have : a.toNat * ((b.toNat / 2 ^ m) % 2) * 2 ^ m =
              a.toNat * (2 ^ m * ((b.toNat / 2 ^ m) % 2)) := by ac_rfl
          rw [this]; ac_rfl
      _ = a.toNat * (b.toNat % 2 ^ m + 2 ^ m * ((b.toNat / 2 ^ m) % 2)) := by
          rw [hAcc, Nat.mul_add]

/-- Exact 32-step 1-bit/cycle unsigned multiply theorem (`32` cycles = exact `a * b`). -/
theorem mul1_32steps_exact (a b : BitVec 32) :
    let (h32, l32) := mul1StepIter a 32 (0#32, b)
    (h32 ++ l32 : BitVec 64).toNat = a.toNat * b.toNat := by
  have hInd : ∀ (rem m : Nat) (hi lo : BitVec 32),
      rem + m = 32 →
      lo.toNat % 2 ^ (32 - m) = b.toNat / 2 ^ m →
      hi.toNat * 2 ^ m + lo.toNat / 2 ^ (32 - m) = a.toNat * (b.toNat % 2 ^ m) →
      let (h32, l32) := mul1StepIter a rem (hi, lo)
      (h32 ++ l32 : BitVec 64).toNat = a.toNat * b.toNat := by
    intro rem
    induction rem with
    | zero =>
      intro m hi lo hm _ hAcc
      have hm32 : m = 32 := by omega
      subst hm32
      dsimp only [mul1StepIter]
      rw [bv64_append_toNat_eq]
      have hb := b.isLt
      simpa [Nat.mod_eq_of_lt hb] using hAcc
    | succ k ih =>
      intro m hi lo hm hRem hAcc
      dsimp only [mul1StepIter]
      obtain ⟨hRem', hAcc'⟩ := mul1StepPair_inv a b hi lo m (by omega) hRem hAcc
      exact ih (m + 1) _ _ (by omega) hRem' hAcc'
  have hb := b.isLt
  refine hInd 32 0 0#32 b rfl ?_ ?_
  · simp [Nat.mod_eq_of_lt hb]
  · simp [Nat.div_eq_of_lt hb, Nat.mod_one]

/-- One 1-bit/cycle pure-XOR carryless-multiply step on `(hi, lo)` matching `qFastMulDiv32Slim`. -/
def clmul1StepPair (a : BitVec 32) (p : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 :=
  let (hi, lo) := p
  let x33 : BitVec 33 := (0#1 ++ hi) ^^^ (if lo.getLsbD 0 then (0#1 ++ a) else 0#33)
  (x33.extractLsb' 1 32, x33.extractLsb' 0 1 ++ lo.extractLsb' 1 31)

/-- `k` iterations of `clmul1StepPair`. -/
def clmul1StepIter (a : BitVec 32) : Nat → BitVec 32 × BitVec 32 → BitVec 32 × BitVec 32
  | 0, p => p
  | k + 1, p => clmul1StepIter a k (clmul1StepPair a p)

private def clmul64Aux1 (a b : BitVec 32) : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 => (if b.getLsbD k then (0#32 ++ a) <<< k else 0#64) ^^^ clmul64Aux1 a b k

private theorem clmul64Aux1_lo32 (a b : BitVec 32) :
    ∀ k : Nat, (clmul64Aux1 a b k).extractLsb' 0 32 = rvClmulAux a b k
  | 0 => rfl
  | k + 1 => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold clmul64Aux1 rvClmulAux
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    have hih := congrArg (fun v => v.getLsbD i) (clmul64Aux1_lo32 a b k)
    rw [BitVec.getLsbD_extractLsb'] at hih
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add] at hih ⊢
    rw [hih]
    congr 1
    cases b.getLsbD k
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hi,
        show i < 64 by omega, decide_true, Bool.true_and]
      by_cases hki : i < k <;> simp [hki, show ¬(i < k) → i - k < 32 by omega]

private theorem clmul64Aux1_hi32 (a b : BitVec 32) :
    ∀ k : Nat, k ≤ 32 → (clmul64Aux1 a b k).extractLsb' 32 32 = rvClmulhAux a b k
  | 0, _ => by dsimp only [clmul64Aux1, rvClmulhAux]; decide
  | k + 1, hk => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold clmul64Aux1 rvClmulhAux
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    have hih := congrArg (fun v => v.getLsbD i) (clmul64Aux1_hi32 a b k (by omega))
    rw [BitVec.getLsbD_extractLsb'] at hih
    simp only [hi, decide_true, Bool.true_and] at hih ⊢
    rw [hih]
    congr 1
    by_cases hk0 : k = 0
    · subst hk0
      cases b.getLsbD 0
      · simp
      · simp only [↓reduceIte, BitVec.shiftLeft_zero, BitVec.getLsbD_append,
          show ¬(32 + i < 32) by omega, BitVec.getLsbD_zero]
    · simp only [hk0, ↓reduceIte]
      cases b.getLsbD k
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
          BitVec.getLsbD_ushiftRight, show 32 + i < 64 by omega, show ¬(32 + i < k) by omega,
          decide_true, decide_false, Bool.true_and]
        by_cases hlt : 32 + i - k < 32
        · simp [hlt, show 32 - k + i = 32 + i - k by omega]
        · have hge : 32 ≤ 32 - k + i := by omega
          simp [hlt, BitVec.getLsbD_of_ge a _ hge]

private theorem clmul64Aux1_getLsbD_lt (a b : BitVec 32) (k j : Nat) (hjk : j < k) :
    (clmul64Aux1 a b (k + 1)).getLsbD j = (clmul64Aux1 a b k).getLsbD j := by
  change ((if b.getLsbD k then (0#32 ++ a) <<< k else 0#64) ^^^ clmul64Aux1 a b k).getLsbD j = _
  rw [BitVec.getLsbD_xor]
  cases b.getLsbD k
  · simp
  · simp [BitVec.getLsbD_shiftLeft, hjk]

private theorem clmul64Aux1_getLsbD_ge (a b : BitVec 32) (m : Nat) :
    ∀ (k j : Nat), k ≤ m → m + 32 ≤ j → (clmul64Aux1 a b k).getLsbD j = false
  | 0, _, _, _ => by simp [clmul64Aux1]
  | k + 1, j, hk, hj => by
    unfold clmul64Aux1
    rw [BitVec.getLsbD_xor, clmul64Aux1_getLsbD_ge a b m k j (by omega) hj, Bool.xor_false]
    cases b.getLsbD k
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
      by_cases hlt : j < 64
      · simp [hlt, show ¬(j < k) by omega, show ¬(j - k < 32) by omega]
      · simp [hlt]

private def clmulXorRow (a b : BitVec 32) (k j : Nat) : Nat → Bool
  | 0 => false
  | i + 1 => (if i + j = k then a.getLsbD i && b.getLsbD j else false) ^^ clmulXorRow a b k j i

private def clmulXorGrid (a b : BitVec 32) (k : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, m => clmulXorRow a b k n m ^^ clmulXorGrid a b k n m

private theorem clmulXorRow_eq (a b : BitVec 32) (k j : Nat) (hk : k < 64) :
    ∀ m : Nat, m ≤ 32 →
      clmulXorRow a b k j m =
        (if j ≤ k ∧ k - j < m then a.getLsbD (k - j) && b.getLsbD j else false)
  | 0, _ => by simp [clmulXorRow]
  | i + 1, hm => by
    unfold clmulXorRow
    rw [clmulXorRow_eq a b k j hk i (by omega)]
    by_cases hEq : i + j = k
    · have hjle : j ≤ k := by omega
      have hsub : k - j = i := by omega
      simp [hEq, hjle, hsub]
    · have hlt : (j ≤ k ∧ k - j < i + 1) ↔ (j ≤ k ∧ k - j < i) := by omega
      simp [hEq, hlt]

private theorem clmulXorRow_comm (a b : BitVec 32) (k : Nat) :
    ∀ n m : Nat,
      clmulXorGrid a b k n m = clmulXorGrid b a k m n := by
  intro n
  induction n with
  | zero =>
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      unfold clmulXorGrid clmulXorRow
      rw [← ih]; rfl
  | succ n ihn =>
    intro m; induction m with
    | zero =>
      unfold clmulXorGrid clmulXorRow
      rw [ihn 0]; rfl
    | succ m ihm =>
      have h1 : clmulXorGrid a b k (n + 1) (m + 1) =
          ((if m + n = k then a.getLsbD m && b.getLsbD n else false) ^^
            (clmulXorRow a b k n m ^^ clmulXorGrid a b k n (m + 1))) :=
        Bool.xor_assoc _ _ _
      have h2 : clmulXorGrid b a k (m + 1) (n + 1) =
          ((if n + m = k then b.getLsbD n && a.getLsbD m else false) ^^
            (clmulXorRow b a k m n ^^ clmulXorGrid b a k m (n + 1))) :=
        Bool.xor_assoc _ _ _
      rw [h1, h2, ← ihm, ihn (m + 1)]
      have h3 : clmulXorGrid b a k (m + 1) n =
          (clmulXorRow b a k m n ^^ clmulXorGrid b a k m n) := rfl
      have h4 : clmulXorGrid a b k (n + 1) m =
          (clmulXorRow a b k n m ^^ clmulXorGrid a b k n m) := rfl
      rw [h3, h4, ihn m, Nat.add_comm m n, Bool.and_comm (a.getLsbD m) (b.getLsbD n)]
      generalize (if n + m = k then b.getLsbD n && a.getLsbD m else false) = c
      generalize clmulXorRow a b k n m = r1
      generalize clmulXorRow b a k m n = r2
      generalize clmulXorGrid b a k m n = g
      cases c <;> cases r1 <;> cases r2 <;> cases g <;> rfl

private theorem clmul64Aux1_eq_grid (a b : BitVec 32) (k : Nat) (hk : k < 64) :
    ∀ n : Nat, (clmul64Aux1 a b n).getLsbD k = clmulXorGrid a b k n 32
  | 0 => by simp [clmul64Aux1, clmulXorGrid]
  | n + 1 => by
    unfold clmul64Aux1 clmulXorGrid
    rw [BitVec.getLsbD_xor, clmul64Aux1_eq_grid a b k hk n,
      clmulXorRow_eq a b k n hk 32 (Nat.le_refl _)]
    congr 1
    cases hb : b.getLsbD n
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hk, decide_true,
        Bool.true_and, Bool.and_true]
      by_cases hnk : n ≤ k
      · have hnot : ¬(k < n) := by omega
        by_cases h32 : k - n < 32 <;> simp [hnk, hnot, h32]
      · simp [hnk, show k < n by omega]

/-- GF(2)[x] carryless-multiply commutativity (`<= std3`): `rvClmul b a = rvClmul a b` and
`rvClmulh b a = rvClmulh a b` for ALL `a, b : BitVec 32`. -/
theorem rvClmul_comm (a b : BitVec 32) :
    rvClmul b a = rvClmul a b ∧ rvClmulh b a = rvClmulh a b := by
  have h64 : clmul64Aux1 b a 32 = clmul64Aux1 a b 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [clmul64Aux1_eq_grid b a k hk 32, clmul64Aux1_eq_grid a b k hk 32,
      clmulXorRow_comm b a k 32 32]
  constructor
  · dsimp only [rvClmul]
    rw [← clmul64Aux1_lo32 b a 32, ← clmul64Aux1_lo32 a b 32, h64]
  · dsimp only [rvClmulh]
    rw [← clmul64Aux1_hi32 b a 32 (Nat.le_refl _), ← clmul64Aux1_hi32 a b 32 (Nat.le_refl _), h64]

private theorem clmul1StepPair_inv (a b hi lo : BitVec 32) (m : Nat) (hm : m < 32)
    (hB : ∀ j, j < 32 - m → lo.getLsbD j = b.getLsbD (m + j))
    (hLo : ∀ j, j < m → lo.getLsbD (32 - m + j) = (clmul64Aux1 a b m).getLsbD j)
    (hHi : ∀ j, j < 32 → hi.getLsbD j = (clmul64Aux1 a b m).getLsbD (m + j)) :
    let (hi', lo') := clmul1StepPair a (hi, lo)
    (∀ j, j < 32 - (m + 1) → lo'.getLsbD j = b.getLsbD (m + 1 + j)) ∧
    (∀ j, j < m + 1 → lo'.getLsbD (32 - (m + 1) + j) = (clmul64Aux1 a b (m + 1)).getLsbD j) ∧
    (∀ j, j < 32 → hi'.getLsbD j = (clmul64Aux1 a b (m + 1)).getLsbD (m + 1 + j)) := by
  dsimp only [clmul1StepPair]
  have hn0 : lo.getLsbD 0 = b.getLsbD m := by simpa using hB 0 (by omega)
  rw [hn0]
  have hx33 : ∀ u, u < 33 →
      ((0#1 ++ hi) ^^^ (if b.getLsbD m then (0#1 ++ a) else 0#33) : BitVec 33).getLsbD u =
        (clmul64Aux1 a b (m + 1)).getLsbD (m + u) := by
    intro u hu
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_append]
    have hhiU : (if u < 32 then hi.getLsbD u else (0#1 : BitVec 1).getLsbD (u - 32)) =
        (clmul64Aux1 a b m).getLsbD (m + u) := by
      by_cases h32 : u < 32
      · simp only [h32, ↓reduceIte]; exact hHi u h32
      · simp [h32, clmul64Aux1_getLsbD_ge a b m m (m + u) (Nat.le_refl _) (by omega)]
    rw [hhiU]
    have hStep : clmul64Aux1 a b (m + 1) =
        (if b.getLsbD m then (0#32 ++ a) <<< m else 0#64) ^^^ clmul64Aux1 a b m := rfl
    rw [hStep, BitVec.getLsbD_xor]
    cases b.getLsbD m
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
        show m + u < 64 by omega, show ¬(m + u < m) by omega,
        show m + u - m = u by omega, decide_true, decide_false, Bool.true_and,
        Bool.not_false, Bool.xor_comm]
      by_cases h32 : u < 32 <;> simp [h32]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [BitVec.getLsbD_append]
    simp only [show j < 31 by omega, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true,
      Bool.true_and]
    rw [hB (1 + j) (by omega)]
    congr 1; omega
  · intro j hj
    rw [BitVec.getLsbD_append]
    by_cases hlt : j < m
    · have h31 : 32 - (m + 1) + j < 31 := by omega
      simp only [h31, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      rw [show 1 + (32 - (m + 1) + j) = 32 - m + j by omega, hLo j hlt]
      exact (clmul64Aux1_getLsbD_lt a b m j hlt).symm
    · have hjm : j = m := by omega
      subst hjm
      simp only [show ¬(32 - (j + 1) + j < 31) by omega, ↓reduceIte, BitVec.getLsbD_extractLsb',
        show 32 - (j + 1) + j - 31 = 0 by omega, Nat.add_zero]
      simpa using hx33 0 (by decide)
  · intro j hj
    rw [BitVec.getLsbD_extractLsb']
    simp only [hj, decide_true, Bool.true_and]
    rw [hx33 (1 + j) (by omega), show m + (1 + j) = m + 1 + j by omega]

/-- Complete 32-cycle 1-bit/cycle pure-XOR carryless-multiply theorem (`<= std3`):
returns exact `(rvClmulh a b, rvClmul a b)` for ALL `a, b : BitVec 32`! -/
theorem clmul1_32steps_exact (a b : BitVec 32) :
    clmul1StepIter a 32 (0#32, b) = (rvClmulh a b, rvClmul a b) := by
  have hInd : ∀ (rem m : Nat) (hi lo : BitVec 32),
      rem + m = 32 →
      (∀ j, j < 32 - m → lo.getLsbD j = b.getLsbD (m + j)) →
      (∀ j, j < m → lo.getLsbD (32 - m + j) = (clmul64Aux1 a b m).getLsbD j) →
      (∀ j, j < 32 → hi.getLsbD j = (clmul64Aux1 a b m).getLsbD (m + j)) →
      clmul1StepIter a rem (hi, lo) = (rvClmulh a b, rvClmul a b) := by
    intro rem
    induction rem with
    | zero =>
      intro m hi lo hm _ hLo hHi
      have hm32 : m = 32 := by omega
      subst hm32
      dsimp only [clmul1StepIter]
      ext1
      · apply BitVec.eq_of_getLsbD_eq; intro i hi'
        dsimp only [rvClmulh]
        rw [hHi i hi', ← clmul64Aux1_hi32 a b 32 (Nat.le_refl 32), BitVec.getLsbD_extractLsb']
        simp [hi']
      · apply BitVec.eq_of_getLsbD_eq; intro i hi'
        dsimp only [rvClmul]
        have h := hLo i (by omega)
        simp only [show 32 - 32 + i = i by omega] at h
        rw [h, ← clmul64Aux1_lo32 a b 32, BitVec.getLsbD_extractLsb']
        simp [hi']
    | succ k ih =>
      intro m hi lo hm hB hLo hHi
      dsimp only [clmul1StepIter]
      obtain ⟨hB', hLo', hHi'⟩ := clmul1StepPair_inv a b hi lo m (by omega) hB hLo hHi
      exact ih (m + 1) _ _ (by omega) hB' hLo' hHi'
  refine hInd 32 0 0#32 b rfl ?_ ?_ ?_
  · intro j _; simp
  · intro j hj; omega
  · intro j _; simp [clmul64Aux1]

/-! ## 7. Shared End-of-Operation `Kraken.RISCV` Decode Helpers (`<= std3`) -/

private theorem finish_mul_case_slim (f3 : BitVec 3) (opA opB hi lo : BitVec 32)
    (hf : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3)
    (hProd : (hi ++ lo : BitVec 64).toNat =
      (if (f3 == 1#3 || f3 == 2#3) && opA.msb then 0#32 - opA else opA).toNat *
      (if (f3 == 1#3) && opB.msb then 0#32 - opB else opB).toNat) :
    let neg : Bool := ((f3 == 1#3 || f3 == 2#3) && opA.msb) ^^ ((f3 == 1#3) && opB.msb)
    let signedP : BitVec 64 := if neg then 0#64 - (hi ++ lo) else (hi ++ lo)
    (if f3.extractLsb' 0 2 == 0#2 then signedP.extractLsb' 0 32 else signedP.extractLsb' 32 32) =
      rvMulDivEval f3 opA opB := by
  dsimp only
  rcases hf with rfl | rfl | rfl | rfl
  · simp only [show (0#3 == 1#3) = false from rfl, show (0#3 == 2#3) = false from rfl,
      Bool.false_or, Bool.false_and, Bool.xor_self, Bool.false_eq_true, ↓reduceIte,
      show ((0#3 : BitVec 3).extractLsb' 0 2 == 0#2) = true from rfl, rvMulDivEval,
      show (0#3 == 0#3) = true from rfl] at hProd ⊢
    exact bv64_lo32_mul opA opB (hi ++ lo) hProd
  · simp only [show (1#3 == 1#3) = true from rfl, show (1#3 == 2#3) = false from rfl,
      Bool.true_or, Bool.true_and,
      show ((1#3 : BitVec 3).extractLsb' 0 2 == 0#2) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, rvMulDivEval, show (1#3 == 0#3) = false from rfl] at hProd ⊢
    rw [bv64_sign_restore_eq _ _ _ (hi ++ lo) hProd, bv32_abs_toNat opA, bv32_abs_toNat opB,
      signed_prod_sign_mag opA opB, rvMulh_eq_ofInt]
  · simp only [show (2#3 == 1#3) = false from rfl, show (2#3 == 2#3) = true from rfl,
      Bool.false_or, Bool.true_and, Bool.false_and, Bool.xor_false,
      show ((2#3 : BitVec 3).extractLsb' 0 2 == 0#2) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, rvMulDivEval, show (2#3 == 0#3) = false from rfl] at hProd ⊢
    rw [bv64_sign_restore_eq _ _ _ (hi ++ lo) hProd, bv32_abs_toNat opA,
      signed_unsigned_prod_sign_mag opA opB, rvMulhsu_eq_ofInt]
  · simp only [show (3#3 == 1#3) = false from rfl, show (3#3 == 2#3) = false from rfl,
      Bool.false_or, Bool.false_and, Bool.xor_self,
      show ((3#3 : BitVec 3).extractLsb' 0 2 == 0#2) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, rvMulDivEval, show (3#3 == 0#3) = false from rfl,
      show (3#3 == 3#3) = true from rfl] at hProd ⊢
    have hU := bv64_sign_restore_eq opA opB false (hi ++ lo) hProd
    simp only [Bool.false_eq_true, ↓reduceIte] at hU
    rw [hU, rvMulhu_eq_ofInt]

private theorem finish_div_case_slim (f3 : BitVec 3) (opA opB : BitVec 32)
    (hf : f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) :
    let isSgn := !f3.getLsbD 0
    let aNeg := isSgn && opA.msb
    let bNeg := isSgn && opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := opB == 0#32
    let (hi, lo) := if divZ then (opA, 0#32) else divStepIter bAbs 32 (0#32, aAbs)
    let qFinal := if divZ then 0xFFFFFFFF#32 else if aNeg ^^ bNeg then 0#32 - lo else lo
    let rFinal := if divZ then hi else if aNeg then 0#32 - hi else hi
    (if f3.extractLsb' 1 1 != 0#1 then rFinal else qFinal) = rvMulDivEval f3 opA opB := by
  dsimp only
  cases hdz : (opB == 0#32)
  · have hbnz : opB ≠ 0#32 := by intro h; simp [h] at hdz
    rcases hf with rfl | rfl | rfl | rfl
    · have hbPos : 0 < (if opB.msb then 0#32 - opB else opB).toNat := by
        rw [bv32_abs_toNat]
        refine Int.natAbs_pos.mpr fun h0 => hbnz (BitVec.eq_of_toInt_eq (by simpa using h0))
      have hDiv : (divStepIter (if opB.msb then 0#32 - opB else opB) 32
            (0#32, if opA.msb then 0#32 - opA else opA)).2 =
          (if opA.msb then 0#32 - opA else opA) / (if opB.msb then 0#32 - opB else opB) :=
        (divStepIter_32_exact _ _ hbPos).2
      simp only [show (4#3 : BitVec 3).getLsbD 0 = false from rfl, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte,
        show ((4#3 : BitVec 3).extractLsb' 1 1 != 0#1) = false from rfl,
        rvMulDivEval, show (4#3 == 0#3) = false from rfl, show (4#3 == 1#3) = false from rfl,
        show (4#3 == 2#3) = false from rfl, show (4#3 == 3#3) = false from rfl,
        show (4#3 == 4#3) = true from rfl]
      rw [hDiv]
      exact (signed_div_rem_of_sign_mag opA opB hbnz).1
    · have hbPos : 0 < opB.toNat := by
        cases h0 : opB.toNat
        · exact absurd (BitVec.eq_of_toNat_eq h0) hbnz
        · omega
      have hDiv := (divStepIter_32_exact opA opB hbPos).2
      simp only [Bool.false_eq_true, ↓reduceIte,
        show ((5#3 : BitVec 3).extractLsb' 1 1 != 0#1) = false from rfl,
        rvMulDivEval, rvDivu, hdz, show (5#3 == 0#3) = false from rfl,
        show (5#3 == 1#3) = false from rfl, show (5#3 == 2#3) = false from rfl,
        show (5#3 == 3#3) = false from rfl, show (5#3 == 4#3) = false from rfl,
        show (5#3 == 5#3) = true from rfl]
      exact hDiv
    · have hbPos : 0 < (if opB.msb then 0#32 - opB else opB).toNat := by
        rw [bv32_abs_toNat]
        refine Int.natAbs_pos.mpr fun h0 => hbnz (BitVec.eq_of_toInt_eq (by simpa using h0))
      have hDiv : (divStepIter (if opB.msb then 0#32 - opB else opB) 32
            (0#32, if opA.msb then 0#32 - opA else opA)).1 =
          (if opA.msb then 0#32 - opA else opA) % (if opB.msb then 0#32 - opB else opB) :=
        (divStepIter_32_exact _ _ hbPos).1
      simp only [show (6#3 : BitVec 3).getLsbD 0 = false from rfl, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte,
        show ((6#3 : BitVec 3).extractLsb' 1 1 != 0#1) = true from rfl,
        rvMulDivEval, show (6#3 == 0#3) = false from rfl, show (6#3 == 1#3) = false from rfl,
        show (6#3 == 2#3) = false from rfl, show (6#3 == 3#3) = false from rfl,
        show (6#3 == 4#3) = false from rfl, show (6#3 == 5#3) = false from rfl,
        show (6#3 == 6#3) = true from rfl]
      rw [hDiv]
      exact (signed_div_rem_of_sign_mag opA opB hbnz).2
    · have hbPos : 0 < opB.toNat := by
        cases h0 : opB.toNat
        · exact absurd (BitVec.eq_of_toNat_eq h0) hbnz
        · omega
      have hDiv := (divStepIter_32_exact opA opB hbPos).1
      simp only [Bool.false_eq_true, ↓reduceIte,
        show ((7#3 : BitVec 3).extractLsb' 1 1 != 0#1) = true from rfl,
        rvMulDivEval, rvRemu, hdz, show (7#3 == 0#3) = false from rfl,
        show (7#3 == 1#3) = false from rfl, show (7#3 == 2#3) = false from rfl,
        show (7#3 == 3#3) = false from rfl, show (7#3 == 4#3) = false from rfl,
        show (7#3 == 5#3) = false from rfl, show (7#3 == 6#3) = false from rfl]
      exact hDiv
  · have hbz : opB = 0#32 := beq_iff_eq.mp hdz
    subst hbz
    rcases hf with rfl | rfl | rfl | rfl <;> simp [rvMulDivEval, rvDiv, rvDivu, rvRem, rvRemu]

/-! ## 8. `qFastMulDiv8Slim` Reset, Constant-Time, & End-to-End Proofs (`<= std3`) -/

theorem qFastMulDiv8Slim_reset (st : MulDiv8State) (inp : MulDivIn) (hr : inp.rstN = 0#1) :
    let (st', out) := mulDiv8SlimStep st inp
    st' = mulDiv8StateReset ∧ out.busy = 0#1 ∧ out.done = 0#1 := by
  rcases st with ⟨busy, cnt, f3Lo, negOut, remNeg, divByZero, isDiv, isClmul, aMag, accHi, accLo⟩
  rcases inp with ⟨rstN, start, inClm, inf3, opA, opB⟩
  dsimp only at hr ⊢; subst hr
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, QFns.interp, MulDiv8State.toQ, MulDiv8State.ofQ,
    MulDivIn.toQ, MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default,
    QType.defaultStruct, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp only [bv1_zero_and]
  exact ⟨rfl, trivial, trivial⟩

theorem qFastMulDiv8Slim_step_ct (st₁ st₂ : MulDiv8State) (inp₁ inp₂ : MulDivIn)
    (hr : inp₁.rstN = inp₂.rstN) (hs : inp₁.start = inp₂.start)
    (hclm : inp₁.isClmul = inp₂.isClmul) (hf : inp₁.f3.getLsbD 2 = inp₂.f3.getLsbD 2)
    (hb : st₁.busy = st₂.busy) (hc : st₁.cnt = st₂.cnt) :
    let r₁ := mulDiv8SlimStep st₁ inp₁
    let r₂ := mulDiv8SlimStep st₂ inp₂
    r₁.1.busy = r₂.1.busy ∧ r₁.1.cnt = r₂.1.cnt ∧
    r₁.2.busy = r₂.2.busy ∧ r₁.2.done = r₂.2.done := by
  have hEx : inp₁.f3.extractLsb' 2 1 = inp₂.f3.extractLsb' 2 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [BitVec.getLsbD_extractLsb'] using hf
  rcases st₁ with ⟨b1, c1, f1, n1, rn1, dz1, id1, cl1, am1, ah1, al1⟩
  rcases st₂ with ⟨b2, c2, f2, n2, rn2, dz2, id2, cl2, am2, ah2, al2⟩
  rcases inp₁ with ⟨r1, s1, ic1, if1, a1, ob1⟩
  rcases inp₂ with ⟨r2, s2, ic2, if2, a2, ob2⟩
  dsimp only at hr hs hclm hf hb hc hEx
  subst hr; subst hs; subst hclm; subst hb; subst hc
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rw [hEx]
  by_cases h1 : (BitVec.ofBool (r1 == 0#1) != 0#1) = true
  · simp [h1]
  · by_cases h2 : (b1 != 0#1) = true
    · by_cases h3 : (BitVec.ofBool (c1 == 0#6) != 0#1) = true
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    · by_cases h4 : (s1 != 0#1) = true
      · simp [h1, h2, h4]
      · simp [h1, h2, h4]

private theorem mulDiv8SlimStep_active_status (st : MulDiv8State)
    (hb : st.busy = 1#1) (hcnt : st.cnt ≠ 0#6) :
    let (st', out) := mulDiv8SlimStep st mulDivIdleIn
    st'.busy = 1#1 ∧ st'.cnt = st.cnt - 1#6 ∧ out.busy = 1#1 ∧ out.done = 0#1 := by
  rcases st with ⟨busy, cnt, f3Lo, neg, rn, dz, id, cl, aMag, accHi, accLo⟩
  dsimp only at hb hcnt ⊢; subst hb
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn, QFns.interp, QEExpr.interp,
    QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ,
    MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, show (1#1 &&& 0#1) = 0#1 from rfl,
    bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte, and_self]

private theorem mulDiv8SlimRun_status (n : Nat) (hn : n ≤ 32) :
    ∀ (k : Nat) (st : MulDiv8State), k ≤ n → st.busy = 1#1 → st.cnt = BitVec.ofNat 6 n →
      (mulDiv8SlimRun k st).busy = 1#1 ∧ (mulDiv8SlimRun k st).cnt = BitVec.ofNat 6 (n - k) := by
  induction n with
  | zero =>
    intro k st hk hb hc
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨hb, hc⟩
  | succ m ih =>
    intro k st hk hb hc
    cases k with
    | zero => exact ⟨hb, hc⟩
    | succ j =>
      have hne : st.cnt ≠ 0#6 := by
        rw [hc]; intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; omega
      have hsub : st.cnt - 1#6 = BitVec.ofNat 6 m := by
        rw [hc]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      obtain ⟨hb', hc', _, _⟩ := mulDiv8SlimStep_active_status st hb hne
      rw [hsub] at hc'
      dsimp only [mulDiv8SlimRun]
      have hrec := ih (by omega) j (mulDiv8SlimStep st mulDivIdleIn).1 (by omega) hb' hc'
      simpa only [show m + 1 - (j + 1) = m - j by omega] using hrec

private theorem mulDiv8SlimStep_active_mul (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv8SlimStep ⟨1#1, cnt, f3Lo, neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3Lo, neg, rn, dz, 0#1, 0#1, aMag,
        (mul8StepPair aMag (accHi, accLo)).1, (mul8StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn, mul8StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  rw [qHcAdder36Cin_eq_spec]
  dsimp only [QExpr.interp, QBinop.interp, QUnop.interp]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (0#1 ||| 0#1) = 0#1 from rfl, bv1_zero_and, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq,
    show (0#1 : BitVec 1).zeroExtend 36 = 0#36 from rfl, BitVec.add_zero,
    bv4_extract_bit _ 0 (by decide), bv4_extract_bit _ 1 (by decide),
    bv4_extract_bit _ 2 (by decide), bv4_extract_bit _ 3 (by decide)]

private theorem mulDiv8SlimStep_active_clmul (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv8SlimStep ⟨1#1, cnt, f3Lo, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3Lo, neg, rn, dz, 0#1, 1#1, aMag,
        (clmul4StepPair aMag (accHi, accLo)).1, (clmul4StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn, clmul4StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  rw [qHcAdder36Cin_eq_spec]
  dsimp only [QExpr.interp, QBinop.interp, QUnop.interp]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (0#1 ||| 0#1) = 0#1 from rfl, bv1_zero_and, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq,
    show (0#1 : BitVec 1).zeroExtend 36 = 0#36 from rfl, BitVec.add_zero,
    bv4_extract_bit _ 0 (by decide), bv4_extract_bit _ 1 (by decide),
    bv4_extract_bit _ 2 (by decide), bv4_extract_bit _ 3 (by decide)]
  rw [clmul8_dpcsa_sum36_eq]

private theorem mulDiv8SlimStep_active_div0 (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv8SlimStep ⟨1#1, cnt, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag,
        (divStepPair aMag (accHi, accLo)).1, (divStepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn, divStepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  rw [qHcAdder36Cin_eq_spec]
  dsimp only [QExpr.interp, QBinop.interp, QUnop.interp]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 0#1) = 0#1 from rfl, show (0#1 ||| 0#1) = 0#1 from rfl,
    bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, show (1#1 : BitVec 1).zeroExtend 36 = BitVec.ofNat 36 1 from rfl,
    bv33_bit32_eq_zero_iff, bv1_ofBool_bne0]
  rw [bv36_div_add_one (accHi ++ BitVec.extractLsb' 31 1 accLo) aMag]

private theorem mulDiv8SlimStep_active_divZ (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    let st' := (mulDiv8SlimStep ⟨1#1, cnt, f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1
    st'.busy = 1#1 ∧ st'.cnt = cnt - 1#6 ∧ st'.f3Lo = f3Lo ∧ st'.negOut = neg ∧
    st'.remNeg = rn ∧ st'.divByZero = 1#1 ∧ st'.isDiv = 1#1 ∧ st'.isClmul = 0#1 ∧
    st'.aMag = aMag ∧ st'.accHi = accHi := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, show (0#1 ||| 1#1) = 1#1 from rfl,
    bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte, and_self]

private theorem mulDiv8SlimRun_mul_iter (n : Nat) (hn : n ≤ 8) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) :
    mulDiv8SlimRun n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩ =
      ⟨1#1, 0#6, f3Lo, neg, rn, dz, 0#1, 0#1, aMag,
        (mul8StepIter aMag n (accHi, accLo)).1, (mul8StepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero => rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDiv8SlimRun, mul8StepIter]
    rw [mulDiv8SlimStep_active_mul (BitVec.ofNat 6 (k + 1)) f3Lo neg rn dz aMag accHi accLo hne,
      hsub]
    exact ih (by omega) _ _

private theorem mulDiv8SlimRun_clmul_iter (n : Nat) (hn : n ≤ 8) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) :
    mulDiv8SlimRun n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ =
      ⟨1#1, 0#6, f3Lo, neg, rn, dz, 0#1, 1#1, aMag,
        (clmul4StepIter aMag n (accHi, accLo)).1, (clmul4StepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero => rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDiv8SlimRun, clmul4StepIter]
    rw [mulDiv8SlimStep_active_clmul (BitVec.ofNat 6 (k + 1)) f3Lo neg rn dz aMag accHi accLo hne,
      hsub]
    exact ih (by omega) _ _

private theorem mulDiv8SlimRun_div0_iter (n : Nat) (hn : n ≤ 32) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (aMag accHi accLo : BitVec 32) :
    mulDiv8SlimRun n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag, accHi, accLo⟩ =
      ⟨1#1, 0#6, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag,
        (divStepIter aMag n (accHi, accLo)).1, (divStepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero => rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDiv8SlimRun, divStepIter]
    rw [mulDiv8SlimStep_active_div0 (BitVec.ofNat 6 (k + 1)) f3Lo neg rn aMag accHi accLo hne, hsub]
    exact ih (by omega) _ _

private theorem mulDiv8SlimRun_divZ_iter (n : Nat) (hn : n ≤ 32) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (aMag accHi accLo : BitVec 32) :
    ∃ lo',
      mulDiv8SlimRun n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩ =
        ⟨1#1, 0#6, f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, lo'⟩ := by
  induction n generalizing accLo with
  | zero => exact ⟨accLo, rfl⟩
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hS := mulDiv8SlimStep_active_divZ
      (BitVec.ofNat 6 (k + 1)) f3Lo neg rn aMag accHi accLo hne
    dsimp only [mulDiv8SlimRun]
    generalize hst :
      (mulDiv8SlimStep
        ⟨1#1, BitVec.ofNat 6 (k + 1), f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
        mulDivIdleIn).1 = st' at hS ⊢
    rcases st' with ⟨b', c', fl', ng', rn', dz', id', cl', am', ah', al'⟩
    rcases hS with ⟨rfl, hc', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hsub] at hc'; subst hc'
    exact ih (by omega) al'

private theorem mulDiv8SlimStep_done_mul (f3Lo : BitVec 2) (neg : Bool) (rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv8SlimStep ⟨1#1, 0#6, f3Lo, BitVec.ofBool neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩
        mulDivIdleIn
    let prod64 : BitVec 64 := accHi ++ accLo
    let signedP : BitVec 64 := if neg then 0#64 - prod64 else prod64
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result =
      (if f3Lo == 0#2 then signedP.extractLsb' 0 32 else signedP.extractLsb' 32 32) := by
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn, QFns.interp, QEExpr.interp,
    QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ,
    MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rcases bv2_cases f3Lo with rfl | rfl | rfl | rfl <;> cases neg <;>
    simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
      show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
      show (1#1 &&& 0#1) = 0#1 from rfl, show (0#1 ||| 0#1) = 0#1 from rfl,
      bv1_zero_and, show (0#2 == 0#2) = true from rfl,
      show (1#2 == 0#2) = false from rfl, show (2#2 == 0#2) = false from rfl,
      show (3#2 == 0#2) = false from rfl, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
      Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq, true_and]
  · exact (bv64_extract_lo32 accHi accLo).symm
  · exact (bv64_neg_lo32_eq accHi accLo).symm
  · exact (bv64_extract_hi32 accHi accLo).symm
  · exact (bv64_neg_hi32_eq accHi accLo).symm
  · exact (bv64_extract_hi32 accHi accLo).symm
  · exact (bv64_neg_hi32_eq accHi accLo).symm
  · exact (bv64_extract_hi32 accHi accLo).symm
  · exact (bv64_neg_hi32_eq accHi accLo).symm

private theorem mulDiv8SlimStep_done_clmul (f3Lo : BitVec 2) (neg rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv8SlimStep ⟨1#1, 0#6, f3Lo, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3Lo.getLsbD 1 then accHi else accLo) := by
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn, QFns.interp, QEExpr.interp,
    QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ,
    MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rcases bv2_cases f3Lo with rfl | rfl | rfl | rfl <;>
    simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
      show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
      show (1#1 ||| 0#1) = 1#1 from rfl,
      show ((0#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((1#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((2#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      show ((3#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      show ((0#2 : BitVec 2).getLsbD 1) = false from rfl,
      show ((1#2 : BitVec 2).getLsbD 1) = false from rfl,
      show ((2#2 : BitVec 2).getLsbD 1) = true from rfl,
      show ((3#2 : BitVec 2).getLsbD 1) = true from rfl,
      bv1_ofBool_true_eq, bv1_ofBool_false_eq, bv1_zero_and, Bool.false_eq_true, ↓reduceIte,
      and_self]

private theorem mulDiv8SlimStep_done_div (f3Lo : BitVec 2) (neg rn divZ : Bool)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv8SlimStep ⟨1#1, 0#6, f3Lo, BitVec.ofBool neg, BitVec.ofBool rn, BitVec.ofBool divZ,
        1#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn
    let qFinal := if divZ then 0xFFFFFFFF#32 else if neg then 0#32 - accLo else accLo
    let rFinal := if divZ then accHi else if rn then 0#32 - accHi else accHi
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3Lo.extractLsb' 1 1 != 0#1 then rFinal else qFinal) := by
  dsimp only [mulDiv8SlimStep, qFastMulDiv8Slim, mulDivIdleIn, QFns.interp, QEExpr.interp,
    QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ,
    MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rcases bv2_cases f3Lo with rfl | rfl | rfl | rfl <;>
    cases divZ <;> cases neg <;> cases rn <;>
    simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
      show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
      show (1#1 &&& 0#1) = 0#1 from rfl, show (0#1 &&& 1#1) = 0#1 from rfl,
      show (0#1 &&& 0#1) = 0#1 from rfl, show (0#1 ||| 1#1) = 1#1 from rfl,
      show ((0#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((1#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((2#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      show ((3#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
      BitVec.cast_eq, bv32_not_add_one_eq_neg, and_self]

private theorem mulDiv8Slim_start_raw (c0 : BitVec 6) (f0 : BitVec 2)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) && opA.msb
    let bNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) && opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    let stCnt : BitVec 6 := if stIsDiv then 32#6 else 8#6
    ((qFastMulDiv8Slim (var := QType.interp) (fn := QType.interpFn)).interp
      (MulDiv8State.toQ ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩,
       MulDivIn.toQ ⟨1#1, 1#1, isClm, f3, opA, opB⟩)).1 =
      MulDiv8State.toQ
        ⟨1#1, stCnt, f3.extractLsb' 0 2, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg,
          BitVec.ofBool divZ, BitVec.ofBool stIsDiv, isClm, bAbs,
          if divZ then opA else 0#32, aAbs⟩ := by
  have ha : opA.extractLsb' 31 1 = BitVec.ofBool opA.msb := bv32_bit31_eq_ofBool_msb opA
  have hb : opB.extractLsb' 31 1 = BitVec.ofBool opB.msb := bv32_bit31_eq_ofBool_msb opB
  dsimp only [qFastMulDiv8Slim, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp,
    QUnop.interp, MulDiv8State.toQ, MulDivIn.toQ, MulDiv8State.qtype, QType.default,
    QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rw [qHcAdder36Cin_eq_spec]
  dsimp only [QExpr.interp, QBinop.interp, QUnop.interp]
  rw [ha, hb]
  clear ha hb
  simp only [show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (0#1 != 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, show (1#1 : BitVec 1).zeroExtend 36 = BitVec.ofNat 36 1 from rfl,
    BitVec.add_zero, bv36_not_add_one]
  generalize opA.msb = ma
  generalize opB.msb = mb
  generalize (opB == 0#32) = bz
  rcases bv1_cases isClm with rfl | rfl <;>
    rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ma <;> cases mb <;> cases bz <;> rfl

private theorem mulDiv8Slim_start_eq (c0 : BitVec 6) (f0 : BitVec 2)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) && opA.msb
    let bNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) && opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    let stCnt : BitVec 6 := if stIsDiv then 32#6 else 8#6
    (mulDiv8SlimStep ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
      ⟨1#1, 1#1, isClm, f3, opA, opB⟩).1 =
      ⟨1#1, stCnt, f3.extractLsb' 0 2, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg,
        BitVec.ofBool divZ, BitVec.ofBool stIsDiv, isClm, bAbs,
        if divZ then opA else 0#32, aAbs⟩ :=
  congrArg MulDiv8State.ofQ
    (mulDiv8Slim_start_raw c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClm f3 opA opB)

/-- **Master Theorem 1 (`qFastMulDiv8Slim_exact_kraken`, `<= std3`):**
For ALL idle `st₀ : MulDiv8State`, ALL 10 `RV32M + Zbkc` operations `(isClmul, f3)`, and ALL
`opA, opB : BitVec 32`, `qFastMulDiv8Slim` produces exact `Kraken.RISCV` (`rvMulDivClmulEval`) in
`8` cycles for `MUL*`/`CLMUL*` and `32` cycles for `DIV*`/`REM*`. -/
theorem qFastMulDiv8Slim_exact_kraken (st₀ : MulDiv8State) (isClmul : BitVec 1) (f3 : BitVec 3)
    (opA opB : BitVec 32) (hIdle : st₀.busy = 0#1) :
    let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8
    let st1 := (mulDiv8SlimStep st₀
      { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
    let stN := mulDiv8SlimRun cycles st1
    let (stDone, out) := mulDiv8SlimStep stN mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧
    out.result = rvMulDivClmulEval (isClmul == 1#1) f3 opA opB ∧ stDone.busy = 0#1 := by
  rcases st₀ with ⟨b0, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
  dsimp only at hIdle ⊢; subst hIdle
  rw [mulDiv8Slim_start_eq c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClmul f3 opA opB]
  rcases bv1_cases isClmul with rfl | rfl
  · simp only [show (0#1 == 1#1) = false from rfl, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, rvMulDivClmulEval]
    have hfSplit : (f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3) ∨
        (f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) := by
      rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hfSplit with hfMul | hfDiv
    · have hbit2 : f3.getLsbD 2 = false := by rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq1 : (f3.extractLsb' 0 2 == 1#2) = (f3 == 1#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq2 : (f3.extractLsb' 0 2 == 2#2) = (f3 == 2#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, hEq1, hEq2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        bv1_ofBool_false_eq]
      rw [show (8#6 : BitVec 6) = BitVec.ofNat 6 8 from rfl]
      rw [mulDiv8SlimRun_mul_iter 8 (Nat.le_refl 8)]
      obtain ⟨hb, hd, hst, hres⟩ := mulDiv8SlimStep_done_mul (f3.extractLsb' 0 2) _ _ 0#1 _ _ _
      refine ⟨hb, hd, ?_, hst⟩
      have hComm : ∀ u v : BitVec 32,
          ((mul8StepIter v 8 (0#32, u)).1 ++ (mul8StepIter v 8 (0#32, u)).2 : BitVec 64).toNat =
            u.toNat * v.toNat := fun u v =>
        (mul8_8steps_exact v u).trans (Nat.mul_comm _ _)
      exact hres.trans (finish_mul_case_slim f3 opA opB _ _ hfMul (hComm _ _))
    · have hbit2 : f3.getLsbD 2 = true := by rcases hfDiv with rfl | rfl | rfl | rfl <;> rfl
      have hEx1 : (f3.extractLsb' 0 2).extractLsb' 1 1 = f3.extractLsb' 1 1 := by
        rcases hfDiv with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, Bool.true_and, ↓reduceIte, bv1_ofBool_true_eq]
      cases hdz : (opB == 0#32)
      · simp only [Bool.false_eq_true, ↓reduceIte, bv1_ofBool_false_eq]
        rw [show (32#6 : BitVec 6) = BitVec.ofNat 6 32 from rfl]
        rw [mulDiv8SlimRun_div0_iter 32 (Nat.le_refl 32)]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let aAbs := if aNeg then 0#32 - opA else opA
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv8SlimStep_done_div (f3.extractLsb' 0 2)
          (aNeg ^^ bNeg) aNeg false bAbs
          (divStepIter bAbs 32 (0#32, aAbs)).1 (divStepIter bAbs 32 (0#32, aAbs)).2
        simp only [bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte, hEx1] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case_slim f3 opA opB hfDiv
        simp only [hdz, Bool.false_eq_true, ↓reduceIte] at hFin
        exact hres.trans hFin
      · simp only [↓reduceIte, bv1_ofBool_true_eq]
        rw [show (32#6 : BitVec 6) = BitVec.ofNat 6 32 from rfl]
        obtain ⟨lo', hRunZ⟩ := mulDiv8SlimRun_divZ_iter 32 (Nat.le_refl 32)
          (f3.extractLsb' 0 2) _ _ _ opA _
        rw [hRunZ]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv8SlimStep_done_div (f3.extractLsb' 0 2)
          (aNeg ^^ bNeg) aNeg true bAbs opA lo'
        simp only [bv1_ofBool_true_eq, ↓reduceIte, hEx1] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case_slim f3 opA opB hfDiv
        simp only [hdz, ↓reduceIte] at hFin
        exact hres.trans hFin
  · simp only [show (1#1 == 1#1) = true from rfl, Bool.not_true, Bool.false_and,
      Bool.xor_self, Bool.false_eq_true, ↓reduceIte, bv1_ofBool_false_eq, rvMulDivClmulEval]
    have hBit1 : (f3.extractLsb' 0 2).getLsbD 1 = f3.getLsbD 1 := by revert f3; decide
    rw [show (8#6 : BitVec 6) = BitVec.ofNat 6 8 from rfl]
    rw [mulDiv8SlimRun_clmul_iter 8 (Nat.le_refl 8), clmul4_8steps_exact opB opA]
    obtain ⟨hb, hd, hst, hres⟩ := mulDiv8SlimStep_done_clmul (f3.extractLsb' 0 2)
      0#1 0#1 0#1 opB (rvClmulh opB opA) (rvClmul opB opA)
    exact ⟨hb, hd,
      hres.trans (by rw [hBit1, (rvClmul_comm opA opB).1, (rvClmul_comm opA opB).2]), hst⟩

/-- **Master Theorem 2 (`qFastMulDiv8Slim_const_time`, `<= std3`):**
Strictly operand-independent constant-time cycle count for `qFastMulDiv8Slim`: stays busy with
`done = 0#1` for every `k < cycles` (`8` for `MUL*`/`CLMUL*`, `32` for `DIV*`/`REM*`), and asserts
`done = 1#1` on exact cycle `cycles`. -/
theorem qFastMulDiv8Slim_const_time (st₀ : MulDiv8State) (isClmul : BitVec 1) (f3 : BitVec 3)
    (opA opB : BitVec 32) (hIdle : st₀.busy = 0#1) :
    let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8
    let st1 := (mulDiv8SlimStep st₀
      { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
    (∀ k, k < cycles →
      let out := (mulDiv8SlimStep (mulDiv8SlimRun k st1) mulDivIdleIn).2
      out.busy = 1#1 ∧ out.done = 0#1) ∧
    (let (stDone, out) := mulDiv8SlimStep (mulDiv8SlimRun cycles st1) mulDivIdleIn
     out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1) := by
  have hExact := qFastMulDiv8Slim_exact_kraken st₀ isClmul f3 opA opB hIdle
  refine ⟨?_, ⟨hExact.1, hExact.2.1, hExact.2.2.2⟩⟩
  rcases st₀ with ⟨b0, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
  dsimp only at hIdle ⊢; subst hIdle
  intro k hk
  let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8
  let st1 := (mulDiv8SlimStep ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
    { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
  have hSt1 := mulDiv8Slim_start_eq c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClmul f3 opA opB
  have hCyclesLe : cycles ≤ 32 := by
    dsimp only [cycles]
    cases (isClmul == 1#1) <;> cases f3.getLsbD 2 <;> decide
  have hb1 : st1.busy = 1#1 := by dsimp only [st1]; rw [hSt1]
  have hc1 : st1.cnt = BitVec.ofNat 6 cycles := by
    dsimp only [st1]; rw [hSt1]; dsimp only [cycles]
    cases (isClmul == 1#1) <;> cases f3.getLsbD 2 <;> rfl
  obtain ⟨hbk, hck⟩ := mulDiv8SlimRun_status cycles hCyclesLe k st1 (by omega) hb1 hc1
  have hne : (mulDiv8SlimRun k st1).cnt ≠ 0#6 := by
    rw [hck]; intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; omega
  obtain ⟨_, _, hbo, hdo⟩ := mulDiv8SlimStep_active_status (mulDiv8SlimRun k st1) hbk hne
  exact ⟨hbo, hdo⟩

theorem runMulDiv8Slim_exact (isClmul : BitVec 1) (f3 : BitVec 3) (a b : BitVec 32) :
    let cycles := if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8
    runMulDiv8Slim cycles isClmul f3 a b =
      (rvMulDivClmulEval (isClmul == 1#1) f3 a b, true) := by
  have h := qFastMulDiv8Slim_exact_kraken mulDiv8StateReset isClmul f3 a b rfl
  dsimp only [runMulDiv8Slim] at h ⊢
  generalize mulDiv8SlimStep
    (mulDiv8SlimRun (if isClmul == 1#1 then 8 else if f3.getLsbD 2 then 32 else 8)
      (mulDiv8SlimStep mulDiv8StateReset
        { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := a, opB := b }).1)
    mulDivIdleIn = p at h ⊢
  rcases p with ⟨stDone, out⟩
  dsimp only at h ⊢
  rw [h.2.2.1, h.2.1]
  rfl

/-! ## 9. `qFastMulDiv32Slim` Reset, Constant-Time, & End-to-End Proofs (`<= std3`) -/

theorem qFastMulDiv32Slim_reset (st : MulDiv8State) (inp : MulDivIn) (hr : inp.rstN = 0#1) :
    let (st', out) := mulDiv32SlimStep st inp
    st' = mulDiv8StateReset ∧ out.busy = 0#1 ∧ out.done = 0#1 := by
  rcases st with ⟨busy, cnt, f3Lo, negOut, remNeg, divByZero, isDiv, isClmul, aMag, accHi, accLo⟩
  rcases inp with ⟨rstN, start, inClm, inf3, opA, opB⟩
  dsimp only at hr ⊢; subst hr
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, QFns.interp, MulDiv8State.toQ, MulDiv8State.ofQ,
    MulDivIn.toQ, MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default,
    QType.defaultStruct, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp only [bv1_zero_and]
  exact ⟨rfl, trivial, trivial⟩

/-- **Stronger Constant-Time Noninterference (`qFastMulDiv32Slim_step_ct`, `<= std3`):**
`busy`, `cnt`, and `done` depend ONLY on `(rstN, start, st.busy, st.cnt)` — completely
independent of `isClmul`, `f3`, `opA`, AND `opB`! -/
theorem qFastMulDiv32Slim_step_ct (st₁ st₂ : MulDiv8State) (inp₁ inp₂ : MulDivIn)
    (hr : inp₁.rstN = inp₂.rstN) (hs : inp₁.start = inp₂.start)
    (hb : st₁.busy = st₂.busy) (hc : st₁.cnt = st₂.cnt) :
    let r₁ := mulDiv32SlimStep st₁ inp₁
    let r₂ := mulDiv32SlimStep st₂ inp₂
    r₁.1.busy = r₂.1.busy ∧ r₁.1.cnt = r₂.1.cnt ∧
    r₁.2.busy = r₂.2.busy ∧ r₁.2.done = r₂.2.done := by
  rcases st₁ with ⟨b1, c1, f1, n1, rn1, dz1, id1, cl1, am1, ah1, al1⟩
  rcases st₂ with ⟨b2, c2, f2, n2, rn2, dz2, id2, cl2, am2, ah2, al2⟩
  rcases inp₁ with ⟨r1, s1, ic1, if1, a1, ob1⟩
  rcases inp₂ with ⟨r2, s2, ic2, if2, a2, ob2⟩
  dsimp only at hr hs hb hc
  subst hr; subst hs; subst hb; subst hc
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  by_cases h1 : (BitVec.ofBool (r1 == 0#1) != 0#1) = true
  · simp [h1]
  · by_cases h2 : (b1 != 0#1) = true
    · by_cases h3 : (BitVec.ofBool (c1 == 0#6) != 0#1) = true
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    · by_cases h4 : (s1 != 0#1) = true
      · simp [h1, h2, h4]
      · simp [h1, h2, h4]

private theorem mulDiv32SlimStep_active_status (st : MulDiv8State)
    (hb : st.busy = 1#1) (hcnt : st.cnt ≠ 0#6) :
    let (st', out) := mulDiv32SlimStep st mulDivIdleIn
    st'.busy = 1#1 ∧ st'.cnt = st.cnt - 1#6 ∧ out.busy = 1#1 ∧ out.done = 0#1 := by
  rcases st with ⟨busy, cnt, f3Lo, neg, rn, dz, id, cl, aMag, accHi, accLo⟩
  dsimp only at hb hcnt ⊢; subst hb
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, mulDivIdleIn, QFns.interp, QEExpr.interp,
    QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ,
    MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, show (1#1 &&& 0#1) = 0#1 from rfl,
    bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte, and_self]

private theorem mulDiv32SlimRun_status (n : Nat) (hn : n ≤ 32) :
    ∀ (k : Nat) (st : MulDiv8State), k ≤ n → st.busy = 1#1 → st.cnt = BitVec.ofNat 6 n →
      (mulDiv32SlimRun k st).busy = 1#1 ∧ (mulDiv32SlimRun k st).cnt = BitVec.ofNat 6 (n - k) := by
  induction n with
  | zero =>
    intro k st hk hb hc
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨hb, hc⟩
  | succ m ih =>
    intro k st hk hb hc
    cases k with
    | zero => exact ⟨hb, hc⟩
    | succ j =>
      have hne : st.cnt ≠ 0#6 := by
        rw [hc]; intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; omega
      have hsub : st.cnt - 1#6 = BitVec.ofNat 6 m := by
        rw [hc]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      obtain ⟨hb', hc', _, _⟩ := mulDiv32SlimStep_active_status st hb hne
      rw [hsub] at hc'
      dsimp only [mulDiv32SlimRun]
      have hrec := ih (by omega) j (mulDiv32SlimStep st mulDivIdleIn).1 (by omega) hb' hc'
      simpa only [show m + 1 - (j + 1) = m - j by omega] using hrec

private theorem mulDiv32SlimStep_active_mul (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv32SlimStep ⟨1#1, cnt, f3Lo, neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3Lo, neg, rn, dz, 0#1, 0#1, aMag,
        (mul1StepPair aMag (accHi, accLo)).1, (mul1StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, mulDivIdleIn, mul1StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (0#1 ||| 0#1) = 0#1 from rfl, bv1_zero_and, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq, bv_add_cin0, bv32_bit0_bne0,
    bv33_zero_append_if]

private theorem mulDiv32SlimStep_active_clmul (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv32SlimStep ⟨1#1, cnt, f3Lo, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3Lo, neg, rn, dz, 0#1, 1#1, aMag,
        (clmul1StepPair aMag (accHi, accLo)).1, (clmul1StepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, mulDivIdleIn, clmul1StepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (0#1 ||| 0#1) = 0#1 from rfl, bv1_zero_and, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
    Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq, bv_add_cin0, bv32_bit0_bne0,
    bv33_zero_append_if, bv33_add_bit0_eq_xor, bv33_clmHi_eq]

private theorem mulDiv32SlimStep_active_div0 (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    (mulDiv32SlimStep ⟨1#1, cnt, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1 =
      ⟨1#1, cnt - 1#6, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag,
        (divStepPair aMag (accHi, accLo)).1, (divStepPair aMag (accHi, accLo)).2⟩ := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, mulDivIdleIn, divStepPair, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 0#1) = 0#1 from rfl, show (0#1 ||| 0#1) = 0#1 from rfl,
    bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, bv_add_cin1, bv33_div_add_one, bv33_bit32_eq_zero_iff, bv1_ofBool_bne0]

private theorem mulDiv32SlimStep_active_divZ (cnt : BitVec 6) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (aMag accHi accLo : BitVec 32) (hcnt : cnt ≠ 0#6) :
    let st' := (mulDiv32SlimStep ⟨1#1, cnt, f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
      mulDivIdleIn).1
    st'.busy = 1#1 ∧ st'.cnt = cnt - 1#6 ∧ st'.f3Lo = f3Lo ∧ st'.negOut = neg ∧
    st'.remNeg = rn ∧ st'.divByZero = 1#1 ∧ st'.isDiv = 1#1 ∧ st'.isClmul = 0#1 ∧
    st'.aMag = aMag ∧ st'.accHi = accHi := by
  have hcz : (cnt == 0#6) = false := by
    cases h : (cnt == 0#6)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hcnt
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, mulDivIdleIn, QFns.interp,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDiv8State.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hcz, show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, show (0#1 ||| 1#1) = 1#1 from rfl,
    bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte, and_self]

private theorem mulDiv32SlimRun_mul_iter (n : Nat) (hn : n ≤ 32) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) :
    mulDiv32SlimRun n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩ =
      ⟨1#1, 0#6, f3Lo, neg, rn, dz, 0#1, 0#1, aMag,
        (mul1StepIter aMag n (accHi, accLo)).1, (mul1StepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero => rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDiv32SlimRun, mul1StepIter]
    rw [mulDiv32SlimStep_active_mul (BitVec.ofNat 6 (k + 1)) f3Lo neg rn dz aMag accHi accLo hne,
      hsub]
    exact ih (by omega) _ _

private theorem mulDiv32SlimRun_clmul_iter (n : Nat) (hn : n ≤ 32) (f3Lo : BitVec 2)
    (neg rn dz : BitVec 1) (aMag accHi accLo : BitVec 32) :
    mulDiv32SlimRun n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ =
      ⟨1#1, 0#6, f3Lo, neg, rn, dz, 0#1, 1#1, aMag,
        (clmul1StepIter aMag n (accHi, accLo)).1, (clmul1StepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero => rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDiv32SlimRun, clmul1StepIter]
    rw [mulDiv32SlimStep_active_clmul (BitVec.ofNat 6 (k + 1)) f3Lo neg rn dz aMag accHi accLo hne,
      hsub]
    exact ih (by omega) _ _

private theorem mulDiv32SlimRun_div0_iter (n : Nat) (hn : n ≤ 32) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (aMag accHi accLo : BitVec 32) :
    mulDiv32SlimRun n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag, accHi, accLo⟩ =
      ⟨1#1, 0#6, f3Lo, neg, rn, 0#1, 1#1, 0#1, aMag,
        (divStepIter aMag n (accHi, accLo)).1, (divStepIter aMag n (accHi, accLo)).2⟩ := by
  induction n generalizing accHi accLo with
  | zero => rfl
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    dsimp only [mulDiv32SlimRun, divStepIter]
    rw [mulDiv32SlimStep_active_div0
      (BitVec.ofNat 6 (k + 1)) f3Lo neg rn aMag accHi accLo hne, hsub]
    exact ih (by omega) _ _

private theorem mulDiv32SlimRun_divZ_iter (n : Nat) (hn : n ≤ 32) (f3Lo : BitVec 2)
    (neg rn : BitVec 1) (aMag accHi accLo : BitVec 32) :
    ∃ lo',
      mulDiv32SlimRun n ⟨1#1, BitVec.ofNat 6 n, f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩ =
        ⟨1#1, 0#6, f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, lo'⟩ := by
  induction n generalizing accLo with
  | zero => exact ⟨accLo, rfl⟩
  | succ k ih =>
    have hne : BitVec.ofNat 6 (k + 1) ≠ 0#6 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hsub : BitVec.ofNat 6 (k + 1) - 1#6 = BitVec.ofNat 6 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hS := mulDiv32SlimStep_active_divZ
      (BitVec.ofNat 6 (k + 1)) f3Lo neg rn aMag accHi accLo hne
    dsimp only [mulDiv32SlimRun]
    generalize hst :
      (mulDiv32SlimStep
        ⟨1#1, BitVec.ofNat 6 (k + 1), f3Lo, neg, rn, 1#1, 1#1, 0#1, aMag, accHi, accLo⟩
        mulDivIdleIn).1 = st' at hS ⊢
    rcases st' with ⟨b', c', fl', ng', rn', dz', id', cl', am', ah', al'⟩
    rcases hS with ⟨rfl, hc', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hsub] at hc'; subst hc'
    exact ih (by omega) al'

private theorem mulDiv32SlimStep_done_mul (f3Lo : BitVec 2) (neg : Bool) (rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv32SlimStep ⟨1#1, 0#6, f3Lo, BitVec.ofBool neg, rn, dz, 0#1, 0#1, aMag, accHi, accLo⟩
        mulDivIdleIn
    let prod64 : BitVec 64 := accHi ++ accLo
    let signedP : BitVec 64 := if neg then 0#64 - prod64 else prod64
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result =
      (if f3Lo == 0#2 then signedP.extractLsb' 0 32 else signedP.extractLsb' 32 32) := by
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, mulDivIdleIn, QFns.interp, QEExpr.interp,
    QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ,
    MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rcases bv2_cases f3Lo with rfl | rfl | rfl | rfl <;> cases neg <;>
    simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
      show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
      show (1#1 &&& 0#1) = 0#1 from rfl, show (0#1 ||| 0#1) = 0#1 from rfl,
      bv1_zero_and, show (0#2 == 0#2) = true from rfl,
      show (1#2 == 0#2) = false from rfl, show (2#2 == 0#2) = false from rfl,
      show (3#2 == 0#2) = false from rfl, bv1_ofBool_true_eq, bv1_ofBool_false_eq,
      Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq, true_and]
  · exact (bv64_extract_lo32 accHi accLo).symm
  · exact (bv64_neg_lo32_eq accHi accLo).symm
  · exact (bv64_extract_hi32 accHi accLo).symm
  · exact (bv64_neg_hi32_eq accHi accLo).symm
  · exact (bv64_extract_hi32 accHi accLo).symm
  · exact (bv64_neg_hi32_eq accHi accLo).symm
  · exact (bv64_extract_hi32 accHi accLo).symm
  · exact (bv64_neg_hi32_eq accHi accLo).symm

private theorem mulDiv32SlimStep_done_clmul (f3Lo : BitVec 2) (neg rn dz : BitVec 1)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv32SlimStep ⟨1#1, 0#6, f3Lo, neg, rn, dz, 0#1, 1#1, aMag, accHi, accLo⟩ mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3Lo.getLsbD 1 then accHi else accLo) := by
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, mulDivIdleIn, QFns.interp, QEExpr.interp,
    QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ,
    MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rcases bv2_cases f3Lo with rfl | rfl | rfl | rfl <;>
    simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
      show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
      show (1#1 ||| 0#1) = 1#1 from rfl,
      show ((0#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((1#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((2#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      show ((3#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      show ((0#2 : BitVec 2).getLsbD 1) = false from rfl,
      show ((1#2 : BitVec 2).getLsbD 1) = false from rfl,
      show ((2#2 : BitVec 2).getLsbD 1) = true from rfl,
      show ((3#2 : BitVec 2).getLsbD 1) = true from rfl,
      bv1_ofBool_true_eq, bv1_ofBool_false_eq, bv1_zero_and, Bool.false_eq_true, ↓reduceIte,
      and_self]

private theorem mulDiv32SlimStep_done_div (f3Lo : BitVec 2) (neg rn divZ : Bool)
    (aMag accHi accLo : BitVec 32) :
    let (stDone, out) :=
      mulDiv32SlimStep ⟨1#1, 0#6, f3Lo, BitVec.ofBool neg, BitVec.ofBool rn, BitVec.ofBool divZ,
        1#1, 0#1, aMag, accHi, accLo⟩ mulDivIdleIn
    let qFinal := if divZ then 0xFFFFFFFF#32 else if neg then 0#32 - accLo else accLo
    let rFinal := if divZ then accHi else if rn then 0#32 - accHi else accHi
    out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1 ∧
    out.result = (if f3Lo.extractLsb' 1 1 != 0#1 then rFinal else qFinal) := by
  dsimp only [mulDiv32SlimStep, qFastMulDiv32Slim, mulDivIdleIn, QFns.interp, QEExpr.interp,
    QExpr.interp, QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ,
    MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rcases bv2_cases f3Lo with rfl | rfl | rfl | rfl <;>
    cases divZ <;> cases neg <;> cases rn <;>
    simp only [show (0#6 == 0#6) = true from rfl, show (1#1 == 0#1) = false from rfl,
      show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
      show (1#1 &&& 0#1) = 0#1 from rfl, show (0#1 &&& 1#1) = 0#1 from rfl,
      show (0#1 &&& 0#1) = 0#1 from rfl, show (0#1 ||| 1#1) = 1#1 from rfl,
      show ((0#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((1#2 : BitVec 2).extractLsb' 1 1) = 0#1 from rfl,
      show ((2#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      show ((3#2 : BitVec 2).extractLsb' 1 1) = 1#1 from rfl,
      bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
      BitVec.cast_eq, bv32_not_add_one_eq_neg, and_self]

private theorem mulDiv32Slim_start_raw (c0 : BitVec 6) (f0 : BitVec 2)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) && opA.msb
    let bNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) && opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    ((qFastMulDiv32Slim (var := QType.interp) (fn := QType.interpFn)).interp
      (MulDiv8State.toQ ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩,
       MulDivIn.toQ ⟨1#1, 1#1, isClm, f3, opA, opB⟩)).1 =
      MulDiv8State.toQ
        ⟨1#1, 32#6, f3.extractLsb' 0 2, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg,
          BitVec.ofBool divZ, BitVec.ofBool stIsDiv, isClm, bAbs,
          if divZ then opA else 0#32, aAbs⟩ := by
  have ha : opA.extractLsb' 31 1 = BitVec.ofBool opA.msb := bv32_bit31_eq_ofBool_msb opA
  have hb : opB.extractLsb' 31 1 = BitVec.ofBool opB.msb := bv32_bit31_eq_ofBool_msb opB
  dsimp only [qFastMulDiv32Slim, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp,
    QUnop.interp, MulDiv8State.toQ, MulDivIn.toQ, MulDiv8State.qtype, QType.default,
    QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rw [ha, hb]
  clear ha hb
  simp only [show (1#1 == 0#1) = false from rfl, show (0#1 == 0#1) = true from rfl,
    show (0#1 != 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    bv1_ofBool_true_eq, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
    BitVec.cast_eq, bv_add_cin1, BitVec.add_zero, bv33_not_add_one]
  generalize opA.msb = ma
  generalize opB.msb = mb
  generalize (opB == 0#32) = bz
  rcases bv1_cases isClm with rfl | rfl <;>
    rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ma <;> cases mb <;> cases bz <;> rfl

private theorem mulDiv32Slim_start_eq (c0 : BitVec 6) (f0 : BitVec 2)
    (n0 rn0 dz0 id0 cl0 : BitVec 1) (am0 ah0 al0 : BitVec 32)
    (isClm : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let stIsClm := isClm == 1#1
    let stIsDiv := (!stIsClm) && f3.getLsbD 2
    let aNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0
       else (f3.extractLsb' 0 2 == 1#2 || f3.extractLsb' 0 2 == 2#2)) && opA.msb
    let bNeg := (!stIsClm) &&
      (if stIsDiv then !f3.getLsbD 0 else (f3.extractLsb' 0 2 == 1#2)) && opB.msb
    let aAbs := if aNeg then 0#32 - opA else opA
    let bAbs := if bNeg then 0#32 - opB else opB
    let divZ := stIsDiv && (opB == 0#32)
    (mulDiv32SlimStep ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
      ⟨1#1, 1#1, isClm, f3, opA, opB⟩).1 =
      ⟨1#1, 32#6, f3.extractLsb' 0 2, BitVec.ofBool (aNeg ^^ bNeg), BitVec.ofBool aNeg,
        BitVec.ofBool divZ, BitVec.ofBool stIsDiv, isClm, bAbs,
        if divZ then opA else 0#32, aAbs⟩ :=
  congrArg MulDiv8State.ofQ
    (mulDiv32Slim_start_raw c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClm f3 opA opB)

/-- **Master Theorem 3 (`qFastMulDiv32Slim_exact_kraken`, `<= std3`):**
For ALL idle `st₀ : MulDiv8State`, ALL 10 `RV32M + Zbkc` operations `(isClmul, f3)`, and ALL
`opA, opB : BitVec 32`, launching `qFastMulDiv32Slim` and stepping **EXACTLY `32` cycles**
produces `out.done = 1#1`, `out.result = rvMulDivClmulEval (isClmul == 1#1) f3 opA opB`
(EXACT `Kraken.RISCV`), and clears `stDone.busy = 0#1`! -/
theorem qFastMulDiv32Slim_exact_kraken (st₀ : MulDiv8State) (isClmul : BitVec 1) (f3 : BitVec 3)
    (opA opB : BitVec 32) (hIdle : st₀.busy = 0#1) :
    let st1 := (mulDiv32SlimStep st₀
      { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
    let stN := mulDiv32SlimRun 32 st1
    let (stDone, out) := mulDiv32SlimStep stN mulDivIdleIn
    out.busy = 1#1 ∧ out.done = 1#1 ∧
    out.result = rvMulDivClmulEval (isClmul == 1#1) f3 opA opB ∧ stDone.busy = 0#1 := by
  rcases st₀ with ⟨b0, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
  dsimp only at hIdle ⊢; subst hIdle
  rw [mulDiv32Slim_start_eq c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClmul f3 opA opB]
  rcases bv1_cases isClmul with rfl | rfl
  · simp only [show (0#1 == 1#1) = false from rfl, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, rvMulDivClmulEval]
    have hfSplit : (f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3) ∨
        (f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) := by
      rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hfSplit with hfMul | hfDiv
    · have hbit2 : f3.getLsbD 2 = false := by rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq1 : (f3.extractLsb' 0 2 == 1#2) = (f3 == 1#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      have hEq2 : (f3.extractLsb' 0 2 == 2#2) = (f3 == 2#3) := by
        rcases hfMul with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, hEq1, hEq2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        bv1_ofBool_false_eq]
      rw [show (32#6 : BitVec 6) = BitVec.ofNat 6 32 from rfl]
      rw [mulDiv32SlimRun_mul_iter 32 (Nat.le_refl 32)]
      obtain ⟨hb, hd, hst, hres⟩ := mulDiv32SlimStep_done_mul (f3.extractLsb' 0 2) _ _ 0#1 _ _ _
      refine ⟨hb, hd, ?_, hst⟩
      have hComm : ∀ u v : BitVec 32,
          ((mul1StepIter v 32 (0#32, u)).1 ++ (mul1StepIter v 32 (0#32, u)).2 : BitVec 64).toNat =
            u.toNat * v.toNat := fun u v =>
        (mul1_32steps_exact v u).trans (Nat.mul_comm _ _)
      exact hres.trans (finish_mul_case_slim f3 opA opB _ _ hfMul (hComm _ _))
    · have hbit2 : f3.getLsbD 2 = true := by rcases hfDiv with rfl | rfl | rfl | rfl <;> rfl
      have hEx1 : (f3.extractLsb' 0 2).extractLsb' 1 1 = f3.extractLsb' 1 1 := by
        rcases hfDiv with rfl | rfl | rfl | rfl <;> rfl
      simp only [hbit2, Bool.true_and, ↓reduceIte, bv1_ofBool_true_eq]
      cases hdz : (opB == 0#32)
      · simp only [Bool.false_eq_true, ↓reduceIte, bv1_ofBool_false_eq]
        rw [show (32#6 : BitVec 6) = BitVec.ofNat 6 32 from rfl]
        rw [mulDiv32SlimRun_div0_iter 32 (Nat.le_refl 32)]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let aAbs := if aNeg then 0#32 - opA else opA
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv32SlimStep_done_div (f3.extractLsb' 0 2)
          (aNeg ^^ bNeg) aNeg false bAbs
          (divStepIter bAbs 32 (0#32, aAbs)).1 (divStepIter bAbs 32 (0#32, aAbs)).2
        simp only [bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte, hEx1] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case_slim f3 opA opB hfDiv
        simp only [hdz, Bool.false_eq_true, ↓reduceIte] at hFin
        exact hres.trans hFin
      · simp only [↓reduceIte, bv1_ofBool_true_eq]
        rw [show (32#6 : BitVec 6) = BitVec.ofNat 6 32 from rfl]
        obtain ⟨lo', hRunZ⟩ := mulDiv32SlimRun_divZ_iter 32 (Nat.le_refl 32)
          (f3.extractLsb' 0 2) _ _ _ opA _
        rw [hRunZ]
        let aNeg := (!f3.getLsbD 0) && opA.msb
        let bNeg := (!f3.getLsbD 0) && opB.msb
        let bAbs := if bNeg then 0#32 - opB else opB
        obtain ⟨hb, hd, hst, hres⟩ := mulDiv32SlimStep_done_div (f3.extractLsb' 0 2)
          (aNeg ^^ bNeg) aNeg true bAbs opA lo'
        simp only [bv1_ofBool_true_eq, ↓reduceIte, hEx1] at hb hd hst hres
        refine ⟨hb, hd, ?_, hst⟩
        have hFin := finish_div_case_slim f3 opA opB hfDiv
        simp only [hdz, ↓reduceIte] at hFin
        exact hres.trans hFin
  · simp only [show (1#1 == 1#1) = true from rfl, Bool.not_true, Bool.false_and,
      Bool.xor_self, Bool.false_eq_true, ↓reduceIte, bv1_ofBool_false_eq, rvMulDivClmulEval]
    have hBit1 : (f3.extractLsb' 0 2).getLsbD 1 = f3.getLsbD 1 := by revert f3; decide
    rw [show (32#6 : BitVec 6) = BitVec.ofNat 6 32 from rfl]
    rw [mulDiv32SlimRun_clmul_iter 32 (Nat.le_refl 32), clmul1_32steps_exact opB opA]
    obtain ⟨hb, hd, hst, hres⟩ := mulDiv32SlimStep_done_clmul (f3.extractLsb' 0 2)
      0#1 0#1 0#1 opB (rvClmulh opB opA) (rvClmul opB opA)
    exact ⟨hb, hd,
      hres.trans (by rw [hBit1, (rvClmul_comm opA opB).1, (rvClmul_comm opA opB).2]), hst⟩

/-- **Master Theorem 4 (`qFastMulDiv32Slim_const_time`, `<= std3`):**
Uniform strictly constant-time `32`-cycle execution for **ALL 10** `RV32M + Zbkc` operations
and **ALL** 32-bit operands (even opcode-oblivious: `MUL*`, `CLMUL*`, `DIV*`, and `REM*` all
execute in exactly `32` cycles, never early-exiting on `0` or `INT_MIN / -1`). -/
theorem qFastMulDiv32Slim_const_time (st₀ : MulDiv8State) (isClmul : BitVec 1) (f3 : BitVec 3)
    (opA opB : BitVec 32) (hIdle : st₀.busy = 0#1) :
    let st1 := (mulDiv32SlimStep st₀
      { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
    (∀ k, k < 32 →
      let out := (mulDiv32SlimStep (mulDiv32SlimRun k st1) mulDivIdleIn).2
      out.busy = 1#1 ∧ out.done = 0#1) ∧
    (let (stDone, out) := mulDiv32SlimStep (mulDiv32SlimRun 32 st1) mulDivIdleIn
     out.busy = 1#1 ∧ out.done = 1#1 ∧ stDone.busy = 0#1) := by
  have hExact := qFastMulDiv32Slim_exact_kraken st₀ isClmul f3 opA opB hIdle
  refine ⟨?_, ⟨hExact.1, hExact.2.1, hExact.2.2.2⟩⟩
  rcases st₀ with ⟨b0, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
  dsimp only at hIdle ⊢; subst hIdle
  intro k hk
  let st1 := (mulDiv32SlimStep ⟨0#1, c0, f0, n0, rn0, dz0, id0, cl0, am0, ah0, al0⟩
    { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := opA, opB := opB }).1
  have hSt1 := mulDiv32Slim_start_eq c0 f0 n0 rn0 dz0 id0 cl0 am0 ah0 al0 isClmul f3 opA opB
  have hb1 : st1.busy = 1#1 := by dsimp only [st1]; rw [hSt1]
  have hc1 : st1.cnt = BitVec.ofNat 6 32 := by dsimp only [st1]; rw [hSt1]
  obtain ⟨hbk, hck⟩ := mulDiv32SlimRun_status 32 (Nat.le_refl 32) k st1 (by omega) hb1 hc1
  have hne : (mulDiv32SlimRun k st1).cnt ≠ 0#6 := by
    rw [hck]; intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; omega
  obtain ⟨_, _, hbo, hdo⟩ := mulDiv32SlimStep_active_status (mulDiv32SlimRun k st1) hbk hne
  exact ⟨hbo, hdo⟩

theorem runMulDiv32Slim_exact (isClmul : BitVec 1) (f3 : BitVec 3) (a b : BitVec 32) :
    runMulDiv32Slim isClmul f3 a b =
      (rvMulDivClmulEval (isClmul == 1#1) f3 a b, true) := by
  have h := qFastMulDiv32Slim_exact_kraken mulDiv8StateReset isClmul f3 a b rfl
  dsimp only [runMulDiv32Slim] at h ⊢
  generalize mulDiv32SlimStep
    (mulDiv32SlimRun 32
      (mulDiv32SlimStep mulDiv8StateReset
        { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := a, opB := b }).1)
    mulDivIdleIn = p at h ⊢
  rcases p with ⟨stDone, out⟩
  dsimp only at h ⊢
  rw [h.2.2.1, h.2.1]
  rfl

/-! ## 10. Core-Shared `HC36_cin` Exact Equivalence (`qFastMulDiv8SlimShared_eq_slim8`) -/

/-- Exact bit-for-bit equivalence between the adder-free Core-shared split
(`qFastMulDiv8SlimPre` → `CoreHarvard`'s `qHcAdder36Cin` → `qFastMulDiv8SlimPost`) and standalone
`qFastMulDiv8Slim`: whenever `extSum` equals `pre.mulAddA + pre.mulAddB + zext(36, pre.mulAddCin)`
while `st.busy = 1` and `(0#4 ++ ~~~inp.opA) + 1#36` (on low 32 bits) while `st.busy = 0`, the
next state and outputs match `qFastMulDiv8Slim` identically! -/
theorem qFastMulDiv8SlimShared_eq_slim8 (st : MulDiv8State) (inp : MulDivIn)
    (extSum : BitVec 36) (extNegB : BitVec 32)
    (hExt :
      let pre := MulAddReqBundle.ofQ
        ((qFastMulDiv8SlimPre (var := QType.interp) (fn := QType.interpFn)).interp st.toQ)
      (st.busy = 1#1 → extSum = pre.mulAddA + pre.mulAddB + pre.mulAddCin.zeroExtend 36) ∧
      (st.busy = 0#1 → extSum.extractLsb' 0 32 = 0#32 - inp.opA)) :
    let shIn : MulDivSharedIn :=
      { rstN := inp.rstN, start := inp.start, isClmul := inp.isClmul
      , f3 := inp.f3, opA := inp.opA, opB := inp.opB, extSum := extSum, extNegB := extNegB }
    (qFastMulDiv8SlimPost (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, shIn.toQ) =
      (qFastMulDiv8Slim (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ) := by
  rcases st with ⟨busy, cnt, f3Lo, negOut, remNeg, divByZero, isDiv, isClmul, aMag, accHi, accLo⟩
  rcases inp with ⟨rstN, start, inClm, inf3, opA, opB⟩
  rcases hExt with ⟨hBusy, hIdle⟩
  rcases bv1_cases busy with rfl | rfl
  · have hLow := hIdle rfl
    have hNegB : ~~~opB + 1#32 = 0#32 - opB := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := opB.isLt; omega
    dsimp only at hLow
    dsimp only [qFastMulDiv8SlimPost, qFastMulDiv8Slim, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDivIn.toQ, MulDivSharedIn.toQ,
      MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    rw [qHcAdder36Cin_eq_spec]
    dsimp only [QExpr.interp, QBinop.interp, QUnop.interp]
    simp only [show (0#1 == 0#1) = true from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, bv1_ofBool_true_eq, Bool.false_eq_true, ↓reduceIte,
      BitVec.cast_eq, show (1#1 : BitVec 1).zeroExtend 36 = BitVec.ofNat 36 1 from rfl,
      BitVec.add_zero, bv36_not_add_one, hLow, hNegB]
    rfl
  · have hEq := hBusy rfl
    dsimp only [qFastMulDiv8SlimPre, MulAddReqBundle.ofQ, MulAddReqBundle.qtype,
      QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
      MulDiv8State.toQ, MulDiv8State.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt] at hEq
    dsimp only [qFastMulDiv8SlimPost, qFastMulDiv8Slim, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, MulDiv8State.toQ, MulDivIn.toQ, MulDivSharedIn.toQ,
      MulDiv8State.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    rw [qHcAdder36Cin_eq_spec]
    dsimp only [QExpr.interp, QBinop.interp, QUnop.interp]
    simp only [show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
      show (0#1 != 0#1) = false from rfl, bv1_ofBool_false_eq, Bool.false_eq_true, ↓reduceIte,
      BitVec.cast_eq] at hEq ⊢
    cases hcz : (cnt == 0#6)
    · simp only [hcz, bv1_ofBool_false_eq, show (0#1 != 0#1) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hEq ⊢
      rw [← hEq]; rfl
    · simp only [bv1_ofBool_true_eq, show (1#1 != 0#1) = true from rfl,
        show ∀ x : BitVec 1, (1#1 ||| x) = 1#1 from by decide, ↓reduceIte]

/-! ## 11. Kernel-Checked Corner-Case Verification & `#assert_std3` Guards -/

theorem fastMulDivSlim_corner_cases :
    runMulDiv8Slim 8 0#1 0#3 0x12345678#32 0x9abcdef1#32 =
      (0x12345678#32 * 0x9abcdef1#32, true) ∧
    runMulDiv8Slim 8 0#1 1#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvMulh 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv8Slim 8 0#1 2#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvMulhsu 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv8Slim 8 0#1 3#3 0xFFFFFFFF#32 0xFFFFFFFF#32 =
      (rvMulhu 0xFFFFFFFF#32 0xFFFFFFFF#32, true) ∧
    runMulDiv8Slim 32 0#1 4#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvDiv 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv8Slim 32 0#1 4#3 0x12345678#32 0#32 =
      (rvDiv 0x12345678#32 0#32, true) ∧
    runMulDiv8Slim 32 0#1 6#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvRem 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv8Slim 8 1#1 1#3 0x12345678#32 0x9abcdef1#32 =
      (rvClmul 0x12345678#32 0x9abcdef1#32, true) ∧
    runMulDiv8Slim 8 1#1 3#3 0x12345678#32 0x9abcdef1#32 =
      (rvClmulh 0x12345678#32 0x9abcdef1#32, true) ∧
    runMulDiv32Slim 0#1 0#3 0x12345678#32 0x9abcdef1#32 =
      (0x12345678#32 * 0x9abcdef1#32, true) ∧
    runMulDiv32Slim 0#1 1#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvMulh 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv32Slim 0#1 2#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvMulhsu 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv32Slim 0#1 3#3 0xFFFFFFFF#32 0xFFFFFFFF#32 =
      (rvMulhu 0xFFFFFFFF#32 0xFFFFFFFF#32, true) ∧
    runMulDiv32Slim 0#1 4#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvDiv 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv32Slim 0#1 4#3 0x12345678#32 0#32 =
      (rvDiv 0x12345678#32 0#32, true) ∧
    runMulDiv32Slim 0#1 6#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvRem 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv32Slim 1#1 1#3 0x12345678#32 0x9abcdef1#32 =
      (rvClmul 0x12345678#32 0x9abcdef1#32, true) ∧
    runMulDiv32Slim 1#1 3#3 0x12345678#32 0x9abcdef1#32 =
      (rvClmulh 0x12345678#32 0x9abcdef1#32, true) := by
  exact ⟨
    (runMulDiv8Slim_exact 0#1 0#3 _ _).trans rfl,
    (runMulDiv8Slim_exact 0#1 1#3 _ _).trans rfl,
    (runMulDiv8Slim_exact 0#1 2#3 _ _).trans rfl,
    (runMulDiv8Slim_exact 0#1 3#3 _ _).trans rfl,
    (runMulDiv8Slim_exact 0#1 4#3 _ _).trans rfl,
    (runMulDiv8Slim_exact 0#1 4#3 _ _).trans rfl,
    (runMulDiv8Slim_exact 0#1 6#3 _ _).trans rfl,
    (runMulDiv8Slim_exact 1#1 1#3 _ _).trans rfl,
    (runMulDiv8Slim_exact 1#1 3#3 _ _).trans rfl,
    (runMulDiv32Slim_exact 0#1 0#3 _ _).trans rfl,
    (runMulDiv32Slim_exact 0#1 1#3 _ _).trans rfl,
    (runMulDiv32Slim_exact 0#1 2#3 _ _).trans rfl,
    (runMulDiv32Slim_exact 0#1 3#3 _ _).trans rfl,
    (runMulDiv32Slim_exact 0#1 4#3 _ _).trans rfl,
    (runMulDiv32Slim_exact 0#1 4#3 _ _).trans rfl,
    (runMulDiv32Slim_exact 0#1 6#3 _ _).trans rfl,
    (runMulDiv32Slim_exact 1#1 1#3 _ _).trans rfl,
    (runMulDiv32Slim_exact 1#1 3#3 _ _).trans rfl⟩

#assert_std3 qFastMulDiv8Slim_wf
#assert_std3 qFastMulDiv8SlimPre_wf
#assert_std3 qFastMulDiv8SlimPost_wf
#assert_std3 mulDiv8Shared_sizes
#assert_std3 qFastMulDiv8SlimShared_eq_slim8
#assert_std3 qFastMulDiv32Slim_wf
#assert_std3 bv_add_cin0
#assert_std3 bv_add_cin1
#assert_std3 mul1_step_nat
#assert_std3 mul1_32steps_exact
#assert_std3 rvClmul_comm
#assert_std3 clmul1_32steps_exact
#assert_std3 qFastMulDiv8Slim_reset
#assert_std3 qFastMulDiv8Slim_step_ct
#assert_std3 qFastMulDiv8Slim_exact_kraken
#assert_std3 qFastMulDiv8Slim_const_time
#assert_std3 runMulDiv8Slim_exact
#assert_std3 qFastMulDiv32Slim_reset
#assert_std3 qFastMulDiv32Slim_step_ct
#assert_std3 qFastMulDiv32Slim_exact_kraken
#assert_std3 qFastMulDiv32Slim_const_time
#assert_std3 runMulDiv32Slim_exact
#assert_std3 fastMulDivSlim_corner_cases

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivSlim
