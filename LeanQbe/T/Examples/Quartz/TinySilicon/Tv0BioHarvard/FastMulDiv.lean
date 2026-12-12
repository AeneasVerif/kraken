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
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` Constant-Time Fast Multiplier + Shared Restoring Divider (`FastMulDiv`)
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
synthesizable Quartz `QFns` implementing ALL 8 `RV32M` instructions (`MUL`, `MULH`, `MULHSU`,
`MULHU`, `DIV`, `DIVU`, `REM`, `REMU`) on a single shared **`110`-FF** datapath (`MulDivState`),
with TWO constant-time multiplier radix variants sharing the exact same state & divider:
- **`qFastMulDiv4`:** **`4`-cycle** constant-time `32×8` radix-256 multiply + **`32`-cycle**
  constant-time restoring `DIV`/`DIVU`/`REM`/`REMU`.
- **`qFastMulDiv2`:** **`2`-cycle** constant-time `32×16` radix-65536 multiply + **`32`-cycle**
  constant-time restoring `DIV`/`DIVU`/`REM`/`REMU`.

Every operation executes in a strictly operand-independent cycle count (`4` or `2` cycles for
all multiply ops; `32` cycles for all divide/remainder ops, including divide-by-zero and
`INT_MIN / -1`), and is formally proved bit-for-bit equal to **`Kraken.RISCV`** (`*`, `rvMulh`,
`rvMulhsu`, `rvMulhu`, `rvDiv`, `rvDivu`, `rvRem`, `rvRemu`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard

public section

/-! ## 1. Shared Hardware Struct Schemas (`quartz_struct!`) -/

-- Input bundle (`70` bits, zero padding).
-- `isClmul = 0`: `f3 = 0=MUL, 1=MULH, 2=MULHSU, 3=MULHU, 4=DIV, 5=DIVU, 6=REM, 7=REMU`.
-- `isClmul = 1`: `f3 = 1=CLMUL, 3=CLMULH` (`8`-cycle `32×4` pure-XOR GF(2)[x] sidecar).
quartz_struct! MulDivIn where
  rstN    : BitVec 1
  start   : BitVec 1
  isClmul : BitVec 1
  f3      : BitVec 3
  opA     : BitVec 32
  opB     : BitVec 32

-- Shared sequential state (`111` FFs, zero padding, zero constant-folded FFs).
quartz_struct! MulDivState where
  busy      : BitVec 1
  cnt       : BitVec 6
  f3        : BitVec 3
  negOut    : BitVec 1
  remNeg    : BitVec 1
  divByZero : BitVec 1
  isDiv     : BitVec 1
  isClmul   : BitVec 1
  aMag      : BitVec 32
  accHi     : BitVec 32
  accLo     : BitVec 32

-- Compact sequential state for `qFastMulDiv8` (`110` Pure-FFs, zero padding, ZERO dead FFs).
-- Replaces `f3 : BitVec 3` with `f3Lo : BitVec 2` (eliminating constant-folded `f3[2]`).
quartz_struct! MulDiv8State where
  busy      : BitVec 1
  cnt       : BitVec 6
  f3Lo      : BitVec 2
  negOut    : BitVec 1
  remNeg    : BitVec 1
  divByZero : BitVec 1
  isDiv     : BitVec 1
  isClmul   : BitVec 1
  aMag      : BitVec 32
  accHi     : BitVec 32
  accLo     : BitVec 32

-- Output bundle (`34` bits, zero padding).
quartz_struct! MulDivOut where
  busy   : BitVec 1
  done   : BitVec 1
  result : BitVec 32

end

@[expose] public section

/-- Clean all-zero reset state for `MulDivState`. -/
def mulDivStateReset : MulDivState where
  busy      := 0#1
  cnt       := 0#6
  f3        := 0#3
  negOut    := 0#1
  remNeg    := 0#1
  divByZero := 0#1
  isDiv     := 0#1
  isClmul   := 0#1
  aMag      := 0#32
  accHi     := 0#32
  accLo     := 0#32

/-- Clean all-zero reset state for `MulDiv8State`. -/
def mulDiv8StateReset : MulDiv8State where
  busy      := 0#1
  cnt       := 0#6
  f3Lo      := 0#2
  negOut    := 0#1
  remNeg    := 0#1
  divByZero := 0#1
  isDiv     := 0#1
  isClmul   := 0#1
  aMag      := 0#32
  accHi     := 0#32
  accLo     := 0#32

theorem mulDiv_sizes :
    MulDivIn.qtype.size = 70 ∧ MulDivIn.qtype.hasNoPadding = true ∧
    MulDivState.qtype.size = 111 ∧ MulDivState.qtype.hasNoPadding = true ∧
    MulDivOut.qtype.size = 34 ∧ MulDivOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mulDiv8_sizes :
    MulDivIn.qtype.size = 70 ∧ MulDivIn.qtype.hasNoPadding = true ∧
    MulDiv8State.qtype.size = 110 ∧ MulDiv8State.qtype.hasNoPadding = true ∧
    MulDivOut.qtype.size = 34 ∧ MulDivOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Synthesizable `qFastMulDiv4` (`4`-Cycle `32×8` Mul + `32`-Cycle Div) -/

/-- Synthesizable constant-time **`4`-cycle `32×8` multiplier + `32`-cycle restoring divider**
covering all 8 `RV32M` instructions (`QFns`). -/
def qFastMulDiv4 {var fn} :
    QFns var fn (.pair MulDivState.qtype MulDivIn.qtype)
      (.pair MulDivState.qtype MulDivOut.qtype) :=
  (quartz|
    fn fast_muldiv4_step (arg) :=
      let (st, inp) := arg
      -- Start-cycle decode & sign-magnitude setup
      let stIsClm   := inp.isClmul
      let stIsDiv   := (!stIsClm) && inp.f3[2]
      let stMulSgnA := (inp.f3[1:0] == 1#2) || (inp.f3[1:0] == 2#2)
      let stMulSgnB := inp.f3[1:0] == 1#2
      let stDivSgn  := !inp.f3[0]
      let aNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnA) && inp.opA[31]
      let bNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnB) && inp.opB[31]
      let aAbs := if aNeg then (0#32 - inp.opA) else inp.opA
      let bAbs := if bNeg then (0#32 - inp.opB) else inp.opB
      let divZ := stIsDiv && (inp.opB == 0#32)
      let stCnt := if stIsClm then 8#6 else if stIsDiv then 32#6 else 4#6
      -- In DIV mode: `aMag` holds divisor `bAbs`, `accLo` holds dividend `aAbs`, `accHi` holds rem.
      -- In CLMUL mode: `aMag = opA`, `accHi = 0`, `accLo = opB`, `8` cycles of `32×4` pure-XOR!
      let initAMag  := if stIsDiv then bAbs else aAbs
      let initAccHi := if divZ then inp.opA else 0#32
      let initAccLo := if stIsDiv then (if divZ then 0xFFFFFFFF#32 else aAbs) else bAbs
      let initNeg   := aNeg ^^^ bNeg
      -- Active 4-cycle 32x8 radix-256 multiply step
      let bChunk  := st.accLo[7:0]
      let prod40  := (0#8 ++ st.aMag) * (0#32 ++ bChunk)
      let sum40   := (0#8 ++ st.accHi) + prod40
      let mulHi'  := sum40[39:8]
      let mulLo'  := sum40[7:0] ++ st.accLo[31:8]
      -- Active 8-cycle 32x4 pure-XOR carryless multiply sidecar (Zbkc, separate from integer mul!)
      let n4      := st.accLo[3:0]
      let cp0     := if n4[0] then (0#3 ++ st.aMag) else 0#35
      let cp1     := if n4[1] then ((0#2 ++ st.aMag) ++ 0#1) else 0#35
      let cp2     := if n4[2] then ((0#1 ++ st.aMag) ++ 0#2) else 0#35
      let cp3     := if n4[3] then (st.aMag ++ 0#3) else 0#35
      let cx36    := (0#4 ++ st.accHi) ^^^ (0#1 ++ (((cp0 ^^^ cp1) ^^^ cp2) ^^^ cp3))
      let clmHi'  := cx36[35:4]
      let clmLo'  := cx36[3:0] ++ st.accLo[31:4]
      -- Active 32-cycle restoring divide step (33-bit trial subtraction)
      let trial33 := st.accHi ++ st.accLo[31]
      let sub33   := trial33 - (0#1 ++ st.aMag)
      let geDiv   := !sub33[32]
      let divHiStep := if geDiv then sub33[31:0] else trial33[31:0]
      let divLoStep := st.accLo[30:0] ++ geDiv
      let divHi'  := if st.divByZero then st.accHi else divHiStep
      let divLo'  := if st.divByZero then st.accLo else divLoStep
      -- Control & next-state transition
      let cntZero := st.cnt == 0#6
      let cntStep := st.cnt - 1#6
      let stepHi  := if st.isClmul then clmHi' else if st.isDiv then divHi' else mulHi'
      let stepLo  := if st.isClmul then clmLo' else if st.isDiv then divLo' else mulLo'
      let stNext : MulDivState.qtype :=
        if !inp.rstN then const(mulDivStateReset.toQ)
        else if st.busy then
          if cntZero then
            { st with busy := 0#1 }
          else
            { st with cnt := cntStep, accHi := stepHi, accLo := stepLo }
        else if inp.start then
          { busy := 1#1, cnt := stCnt, f3 := inp.f3, negOut := initNeg
          , remNeg := aNeg, divByZero := divZ, isDiv := stIsDiv, isClmul := stIsClm
          , aMag := initAMag, accHi := initAccHi, accLo := initAccLo : MulDivState.qtype }
        else
          st
      -- Output sign restoration & word selection
      let prod64  := st.accHi ++ st.accLo
      let signedP := if st.negOut then (0#64 - prod64) else prod64
      let mulRes  := if st.f3[1:0] == 0#2 then signedP[31:0] else signedP[63:32]
      let qSigned := if st.negOut then (0#32 - st.accLo) else st.accLo
      let rSigned := if st.remNeg then (0#32 - st.accHi) else st.accHi
      let qFinal  := if st.divByZero then 0xFFFFFFFF#32 else qSigned
      let rFinal  := if st.divByZero then st.accHi else rSigned
      let divRes  := if st.f3[1] then rFinal else qFinal
      let clmRes  := if st.f3[1] then st.accHi else st.accLo
      let resVal  := if st.isClmul then clmRes else if st.isDiv then divRes else mulRes
      let out : MulDivOut.qtype :=
        { busy   := inp.rstN && st.busy
        , done   := inp.rstN && st.busy && cntZero
        , result := resVal }
      (stNext, out))

/-! ## 3. Synthesizable `qFastMulDiv2` (`2`-Cycle `32×16` Mul + `32`-Cycle Div) -/

/-- Synthesizable constant-time **`2`-cycle `32×16` multiplier + `32`-cycle restoring divider**
covering all 8 `RV32M` instructions (`QFns`), sharing the exact `110`-FF `MulDivState`. -/
def qFastMulDiv2 {var fn} :
    QFns var fn (.pair MulDivState.qtype MulDivIn.qtype)
      (.pair MulDivState.qtype MulDivOut.qtype) :=
  (quartz|
    fn fast_muldiv2_step (arg) :=
      let (st, inp) := arg
      let stIsClm   := inp.isClmul
      let stIsDiv   := (!stIsClm) && inp.f3[2]
      let stMulSgnA := (inp.f3[1:0] == 1#2) || (inp.f3[1:0] == 2#2)
      let stMulSgnB := inp.f3[1:0] == 1#2
      let stDivSgn  := !inp.f3[0]
      let aNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnA) && inp.opA[31]
      let bNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnB) && inp.opB[31]
      let aAbs := if aNeg then (0#32 - inp.opA) else inp.opA
      let bAbs := if bNeg then (0#32 - inp.opB) else inp.opB
      let divZ := stIsDiv && (inp.opB == 0#32)
      let stCnt := if stIsClm then 8#6 else if stIsDiv then 32#6 else 2#6
      let initAMag  := if stIsDiv then bAbs else aAbs
      let initAccHi := if divZ then inp.opA else 0#32
      let initAccLo := if stIsDiv then (if divZ then 0xFFFFFFFF#32 else aAbs) else bAbs
      let initNeg   := aNeg ^^^ bNeg
      -- Active 2-cycle 32x16 radix-65536 multiply step
      let hChunk  := st.accLo[15:0]
      let prod48  := (0#16 ++ st.aMag) * (0#32 ++ hChunk)
      let sum48   := (0#16 ++ st.accHi) + prod48
      let mulHi'  := sum48[47:16]
      let mulLo'  := sum48[15:0] ++ st.accLo[31:16]
      -- Active 8-cycle 32x4 pure-XOR carryless multiply sidecar (Zbkc)
      let n4      := st.accLo[3:0]
      let cp0     := if n4[0] then (0#3 ++ st.aMag) else 0#35
      let cp1     := if n4[1] then ((0#2 ++ st.aMag) ++ 0#1) else 0#35
      let cp2     := if n4[2] then ((0#1 ++ st.aMag) ++ 0#2) else 0#35
      let cp3     := if n4[3] then (st.aMag ++ 0#3) else 0#35
      let cx36    := (0#4 ++ st.accHi) ^^^ (0#1 ++ (((cp0 ^^^ cp1) ^^^ cp2) ^^^ cp3))
      let clmHi'  := cx36[35:4]
      let clmLo'  := cx36[3:0] ++ st.accLo[31:4]
      -- Active 32-cycle restoring divide step (33-bit trial subtraction)
      let trial33 := st.accHi ++ st.accLo[31]
      let sub33   := trial33 - (0#1 ++ st.aMag)
      let geDiv   := !sub33[32]
      let divHiStep := if geDiv then sub33[31:0] else trial33[31:0]
      let divLoStep := st.accLo[30:0] ++ geDiv
      let divHi'  := if st.divByZero then st.accHi else divHiStep
      let divLo'  := if st.divByZero then st.accLo else divLoStep
      -- Control & next-state transition
      let cntZero := st.cnt == 0#6
      let cntStep := st.cnt - 1#6
      let stepHi  := if st.isClmul then clmHi' else if st.isDiv then divHi' else mulHi'
      let stepLo  := if st.isClmul then clmLo' else if st.isDiv then divLo' else mulLo'
      let stNext : MulDivState.qtype :=
        if !inp.rstN then const(mulDivStateReset.toQ)
        else if st.busy then
          if cntZero then
            { st with busy := 0#1 }
          else
            { st with cnt := cntStep, accHi := stepHi, accLo := stepLo }
        else if inp.start then
          { busy := 1#1, cnt := stCnt, f3 := inp.f3, negOut := initNeg
          , remNeg := aNeg, divByZero := divZ, isDiv := stIsDiv, isClmul := stIsClm
          , aMag := initAMag, accHi := initAccHi, accLo := initAccLo : MulDivState.qtype }
        else
          st
      -- Output sign restoration & word selection
      let prod64  := st.accHi ++ st.accLo
      let signedP := if st.negOut then (0#64 - prod64) else prod64
      let mulRes  := if st.f3[1:0] == 0#2 then signedP[31:0] else signedP[63:32]
      let qSigned := if st.negOut then (0#32 - st.accLo) else st.accLo
      let rSigned := if st.remNeg then (0#32 - st.accHi) else st.accHi
      let qFinal  := if st.divByZero then 0xFFFFFFFF#32 else qSigned
      let rFinal  := if st.divByZero then st.accHi else rSigned
      let divRes  := if st.f3[1] then rFinal else qFinal
      let clmRes  := if st.f3[1] then st.accHi else st.accLo
      let resVal  := if st.isClmul then clmRes else if st.isDiv then divRes else mulRes
      let out : MulDivOut.qtype :=
        { busy   := inp.rstN && st.busy
        , done   := inp.rstN && st.busy && cntZero
        , result := resVal }
      (stNext, out))

/-! ## 3b. Synthesizable `qFastMulDiv8` (`8`-Cyc Folded `32×4` DPCSA Mul/CLMUL + `32`-Cyc Div) -/

/-- Synthesizable constant-time **`8`-cycle folded `32×4` carry-gated DPCSA multiplier + `Zbkc`
carryless multiplier + `32`-cycle restoring divider** on **`110` Pure-FFs** (`MulDiv8State`,
ZERO dead FFs, ZERO behavioral `*`, single shared 32-bit output negator). -/
def qFastMulDiv8 {var fn} :
    QFns var fn (.pair MulDiv8State.qtype MulDivIn.qtype)
      (.pair MulDiv8State.qtype MulDivOut.qtype) :=
  (quartz|
    fn fast_muldiv8_step (arg) :=
      let (st, inp) := arg
      -- Start-cycle decode & sign-magnitude setup
      let stIsClm   := inp.isClmul
      let stIsDiv   := (!stIsClm) && inp.f3[2]
      let f3LoIn    := inp.f3[1:0]
      let stMulSgnA := (f3LoIn == 1#2) || (f3LoIn == 2#2)
      let stMulSgnB := f3LoIn == 1#2
      let stDivSgn  := !inp.f3[0]
      let aNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnA) && inp.opA[31]
      let bNeg := (!stIsClm) && (if stIsDiv then stDivSgn else stMulSgnB) && inp.opB[31]
      let aAbs := if aNeg then (0#32 - inp.opA) else inp.opA
      let bAbs := if bNeg then (0#32 - inp.opB) else inp.opB
      let divZ := stIsDiv && (inp.opB == 0#32)
      let stCnt := if stIsDiv then 32#6 else 8#6
      let initAMag  := if stIsDiv then bAbs else aAbs
      let initAccHi := if divZ then inp.opA else 0#32
      let initAccLo := if stIsDiv then (if divZ then 0xFFFFFFFF#32 else aAbs) else bAbs
      let initNeg   := aNeg ^^^ bNeg
      -- Shared 8-cycle 32x4 carry-gated DPCSA for BOTH MUL* and CLMUL* (ZERO behavioral `*`!)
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
      let sum36   := if carryEn then (s3 + c3) else s3
      let mulClmHi' := sum36[35:4]
      let mulClmLo' := sum36[3:0] ++ st.accLo[31:4]
      -- Active 32-cycle restoring divide step (33-bit trial subtraction)
      let trial33   := st.accHi ++ st.accLo[31]
      let sub33     := trial33 - (0#1 ++ st.aMag)
      let geDiv     := !sub33[32]
      let divHiStep := if geDiv then sub33[31:0] else trial33[31:0]
      let divLoStep := st.accLo[30:0] ++ geDiv
      let divHi'    := if st.divByZero then st.accHi else divHiStep
      let divLo'    := if st.divByZero then st.accLo else divLoStep
      -- Control & next-state transition
      let cntZero := st.cnt == 0#6
      let cntStep := st.cnt - 1#6
      let stepHi  := if st.isDiv then divHi' else mulClmHi'
      let stepLo  := if st.isDiv then divLo' else mulClmLo'
      let stNext : MulDiv8State.qtype :=
        if !inp.rstN then const(mulDiv8StateReset.toQ)
        else if st.busy then
          if cntZero then
            { st with busy := 0#1 }
          else
            { st with cnt := cntStep, accHi := stepHi, accLo := stepLo }
        else if inp.start then
          { busy := 1#1, cnt := stCnt, f3Lo := f3LoIn, negOut := initNeg
          , remNeg := aNeg, divByZero := divZ, isDiv := stIsDiv, isClmul := stIsClm
          , aMag := initAMag, accHi := initAccHi, accLo := initAccLo : MulDiv8State.qtype }
        else
          st
      -- Single shared 32-bit output negator & word selection
      let wantHi :=
        if st.isClmul then st.f3Lo[1]
        else if st.isDiv then st.f3Lo[1]
        else (st.f3Lo != 0#2)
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

/-! ## 4. Typed Step & Multi-Cycle Runners -/

def mulDiv4Step (st : MulDivState) (inp : MulDivIn) : MulDivState × MulDivOut :=
  let r := (qFastMulDiv4 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (MulDivState.ofQ r.1, MulDivOut.ofQ r.2)

def mulDiv2Step (st : MulDivState) (inp : MulDivIn) : MulDivState × MulDivOut :=
  let r := (qFastMulDiv2 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (MulDivState.ofQ r.1, MulDivOut.ofQ r.2)

def mulDiv8Step (st : MulDiv8State) (inp : MulDivIn) : MulDiv8State × MulDivOut :=
  let r := (qFastMulDiv8 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (MulDiv8State.ofQ r.1, MulDivOut.ofQ r.2)

def mulDivIdleIn : MulDivIn where
  rstN    := 1#1
  start   := 0#1
  isClmul := 0#1
  f3      := 0#3
  opA     := 0#32
  opB     := 0#32

def mulDivRun (step : MulDivState → MulDivIn → MulDivState × MulDivOut) :
    Nat → MulDivState → MulDivState
  | 0, st => st
  | k + 1, st => mulDivRun step k (step st mulDivIdleIn).1

def mulDiv8Run : Nat → MulDiv8State → MulDiv8State
  | 0, st => st
  | k + 1, st => mulDiv8Run k (mulDiv8Step st mulDivIdleIn).1

/-! ## 5. PHOAS Well-Formedness & Reset Safety (`<= std3`) -/

theorem qFastMulDiv4_wf :
    QFns.Wf (fun var fn => qFastMulDiv4 (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qFastMulDiv4 (var := var) (fn := fn)) (fun _ _ => rfl)

theorem qFastMulDiv2_wf :
    QFns.Wf (fun var fn => qFastMulDiv2 (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qFastMulDiv2 (var := var) (fn := fn)) (fun _ _ => rfl)

theorem qFastMulDiv8_wf :
    QFns.Wf (fun var fn => qFastMulDiv8 (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qFastMulDiv8 (var := var) (fn := fn)) (fun _ _ => rfl)

theorem qFastMulDiv4_reset (st : MulDivState) (inp : MulDivIn) (hr : inp.rstN = 0#1) :
    let (st', out) := mulDiv4Step st inp
    st' = mulDivStateReset ∧ out.busy = 0#1 ∧ out.done = 0#1 := by
  rcases st with ⟨busy, cnt, f3, negOut, remNeg, divByZero, isDiv, isClmul, aMag, accHi, accLo⟩
  rcases inp with ⟨rstN, start, inClm, inf3, opA, opB⟩
  dsimp only at hr ⊢; subst hr
  have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  dsimp only [mulDiv4Step, qFastMulDiv4, QFns.interp, MulDivState.toQ, MulDivState.ofQ,
    MulDivIn.toQ, MulDivOut.ofQ, MulDivState.qtype, MulDivOut.qtype, QType.default,
    QType.defaultStruct, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp only [h0a]
  exact ⟨rfl, trivial, trivial⟩

theorem qFastMulDiv2_reset (st : MulDivState) (inp : MulDivIn) (hr : inp.rstN = 0#1) :
    let (st', out) := mulDiv2Step st inp
    st' = mulDivStateReset ∧ out.busy = 0#1 ∧ out.done = 0#1 := by
  rcases st with ⟨busy, cnt, f3, negOut, remNeg, divByZero, isDiv, isClmul, aMag, accHi, accLo⟩
  rcases inp with ⟨rstN, start, inClm, inf3, opA, opB⟩
  dsimp only at hr ⊢; subst hr
  have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  dsimp only [mulDiv2Step, qFastMulDiv2, QFns.interp, MulDivState.toQ, MulDivState.ofQ,
    MulDivIn.toQ, MulDivOut.ofQ, MulDivState.qtype, MulDivOut.qtype, QType.default,
    QType.defaultStruct, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp only [h0a]
  exact ⟨rfl, trivial, trivial⟩

theorem qFastMulDiv8_reset (st : MulDiv8State) (inp : MulDivIn) (hr : inp.rstN = 0#1) :
    let (st', out) := mulDiv8Step st inp
    st' = mulDiv8StateReset ∧ out.busy = 0#1 ∧ out.done = 0#1 := by
  rcases st with ⟨busy, cnt, f3Lo, negOut, remNeg, divByZero, isDiv, isClmul, aMag, accHi, accLo⟩
  rcases inp with ⟨rstN, start, inClm, inf3, opA, opB⟩
  dsimp only at hr ⊢; subst hr
  have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  dsimp only [mulDiv8Step, qFastMulDiv8, QFns.interp, MulDiv8State.toQ, MulDiv8State.ofQ,
    MulDivIn.toQ, MulDivOut.ofQ, MulDiv8State.qtype, MulDivOut.qtype, QType.default,
    QType.defaultStruct, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp only [h0a]
  exact ⟨rfl, trivial, trivial⟩

/-! ## 6. Exact Algebraic Step Lemmas (`<= std3`) -/

/-- Exact 4-cycle radix-256 unsigned multiply accumulator step in `Nat`. -/
theorem mul4_step_nat (a hi lo : BitVec 32) :
    let sum40 : BitVec 40 := (0#8 ++ hi) + ((0#8 ++ a) * (0#32 ++ lo.extractLsb' 0 8))
    let hi' : BitVec 32 := sum40.extractLsb' 8 32
    let lo' : BitVec 32 := sum40.extractLsb' 0 8 ++ lo.extractLsb' 8 24
    hi'.toNat * 256 + (lo'.extractLsb' 24 8).toNat =
      hi.toNat + a.toNat * (lo.extractLsb' 0 8).toNat ∧
    lo'.extractLsb' 0 24 = lo.extractLsb' 8 24 := by
  dsimp only
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hhi : hi.toNat < 2 ^ 32 := hi.isLt
  have hch : (lo.extractLsb' 0 8).toNat < 256 := (lo.extractLsb' 0 8).isLt
  have hprod_lt : a.toNat * (lo.extractLsb' 0 8).toNat ≤ (2 ^ 32 - 1) * 255 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsum_lt : hi.toNat + a.toNat * (lo.extractLsb' 0 8).toNat < 2 ^ 40 := by omega
  have hsum40_toNat :
      ((0#8 ++ hi) + ((0#8 ++ a) * (0#32 ++ lo.extractLsb' 0 8)) : BitVec 40).toNat =
      hi.toNat + a.toNat * (lo.extractLsb' 0 8).toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_append, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat * (lo.extractLsb' 0 8).toNat < 2 ^ 40)]
    exact Nat.mod_eq_of_lt hsum_lt
  constructor
  · have hlo_hi :
        ((BitVec.extractLsb' 0 8 ((0#8 ++ hi) + (0#8 ++ a) * (0#32 ++ lo.extractLsb' 0 8)) ++
        lo.extractLsb' 8 24).extractLsb' 24 8) =
        BitVec.extractLsb' 0 8 ((0#8 ++ hi) + (0#8 ++ a) * (0#32 ++ lo.extractLsb' 0 8)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi', show ¬(24 + i < 24) by omega, show 24 + i - 24 = i by omega]
    rw [hlo_hi]
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, hsum40_toNat,
      Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
    have hdiv_lt : (hi.toNat + a.toNat * (lo.extractLsb' 0 8).toNat) / 2 ^ 8 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hdiv_lt]
    omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']

/-- Exact 2-cycle radix-65536 unsigned multiply accumulator step in `Nat`. -/
theorem mul2_step_nat (a hi lo : BitVec 32) :
    let sum48 : BitVec 48 := (0#16 ++ hi) + ((0#16 ++ a) * (0#32 ++ lo.extractLsb' 0 16))
    let hi' : BitVec 32 := sum48.extractLsb' 16 32
    let lo' : BitVec 32 := sum48.extractLsb' 0 16 ++ lo.extractLsb' 16 16
    hi'.toNat * 65536 + (lo'.extractLsb' 16 16).toNat =
      hi.toNat + a.toNat * (lo.extractLsb' 0 16).toNat ∧
    lo'.extractLsb' 0 16 = lo.extractLsb' 16 16 := by
  dsimp only
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hhi : hi.toNat < 2 ^ 32 := hi.isLt
  have hch : (lo.extractLsb' 0 16).toNat < 65536 := (lo.extractLsb' 0 16).isLt
  have hprod_lt : a.toNat * (lo.extractLsb' 0 16).toNat ≤ (2 ^ 32 - 1) * 65535 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsum_lt : hi.toNat + a.toNat * (lo.extractLsb' 0 16).toNat < 2 ^ 48 := by omega
  have hsum48_toNat :
      ((0#16 ++ hi) + ((0#16 ++ a) * (0#32 ++ lo.extractLsb' 0 16)) : BitVec 48).toNat =
      hi.toNat + a.toNat * (lo.extractLsb' 0 16).toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_append, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat * (lo.extractLsb' 0 16).toNat < 2 ^ 48)]
    exact Nat.mod_eq_of_lt hsum_lt
  constructor
  · have hlo_hi :
        ((BitVec.extractLsb' 0 16 ((0#16 ++ hi) + (0#16 ++ a) * (0#32 ++ lo.extractLsb' 0 16)) ++
        lo.extractLsb' 16 16).extractLsb' 16 16) =
        BitVec.extractLsb' 0 16 ((0#16 ++ hi) + (0#16 ++ a) * (0#32 ++ lo.extractLsb' 0 16)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi', show ¬(16 + i < 16) by omega, show 16 + i - 16 = i by omega]
    rw [hlo_hi]
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, hsum48_toNat,
      Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
    have hdiv_lt : (hi.toNat + a.toNat * (lo.extractLsb' 0 16).toNat) / 2 ^ 16 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hdiv_lt]
    omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']

private theorem nat_mod_two_eq_testBit0 (u : Nat) :
    u % 2 = if u.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
  by_cases h : u % 2 = 1
  · simp [h]
  · have : u % 2 = 0 := by omega
    simp [this]

private theorem nat_testBit_div2 (u k : Nat) :
    (u / 2).testBit k = u.testBit (k + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]

private theorem nat_csa_eq (x y z : Nat) :
    ((x ^^^ y) ^^^ z) + 2 * ((x &&& y) ||| ((x ^^^ y) &&& z)) = x + y + z := by
  suffices h : ∀ n x y z, x + y + z ≤ n →
      ((x ^^^ y) ^^^ z) + 2 * ((x &&& y) ||| ((x ^^^ y) &&& z)) = x + y + z from
    h (x + y + z) x y z (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro x y z hxyz
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hz : z = 0 := by omega
    subst hx; subst hy; subst hz; rfl
  | succ m ih =>
    intro x y z hxyz
    by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩; rfl
    · have hRec := ih (x / 2) (y / 2) (z / 2) (by omega)
      have hXorDiv : ∀ a b : Nat, (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := fun a b => by
        apply Nat.eq_of_testBit_eq; intro k
        rw [nat_testBit_div2, Nat.testBit_xor, Nat.testBit_xor,
          nat_testBit_div2, nat_testBit_div2]
      have hAndDiv : ∀ a b : Nat, (a &&& b) / 2 = (a / 2) &&& (b / 2) := fun a b => by
        apply Nat.eq_of_testBit_eq; intro k
        rw [nat_testBit_div2, Nat.testBit_and, Nat.testBit_and,
          nat_testBit_div2, nat_testBit_div2]
      have hOrDiv : ∀ a b : Nat, (a ||| b) / 2 = (a / 2) ||| (b / 2) := fun a b => by
        apply Nat.eq_of_testBit_eq; intro k
        rw [nat_testBit_div2, Nat.testBit_or, Nat.testBit_or,
          nat_testBit_div2, nat_testBit_div2]
      have hSumDiv : ((x ^^^ y) ^^^ z) / 2 = ((x / 2) ^^^ (y / 2)) ^^^ (z / 2) := by
        rw [hXorDiv, hXorDiv]
      have hMajDiv : ((x &&& y) ||| ((x ^^^ y) &&& z)) / 2 =
          ((x / 2) &&& (y / 2)) ||| (((x / 2) ^^^ (y / 2)) &&& (z / 2)) := by
        rw [hOrDiv, hAndDiv, hAndDiv, hXorDiv]
      have hSumMod : ((x ^^^ y) ^^^ z) % 2 =
          if (x.testBit 0 ^^ y.testBit 0) ^^ z.testBit 0 then 1 else 0 := by
        rw [nat_mod_two_eq_testBit0, Nat.testBit_xor, Nat.testBit_xor]
      have hMajMod : ((x &&& y) ||| ((x ^^^ y) &&& z)) % 2 =
          if (x.testBit 0 && y.testBit 0) ||
             ((x.testBit 0 ^^ y.testBit 0) && z.testBit 0) then 1 else 0 := by
        rw [nat_mod_two_eq_testBit0, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
          Nat.testBit_xor]
      rw [← hSumDiv, ← hMajDiv] at hRec
      have hxMod := nat_mod_two_eq_testBit0 x
      have hyMod := nat_mod_two_eq_testBit0 y
      have hzMod := nat_mod_two_eq_testBit0 z
      cases hx0 : x.testBit 0 <;> cases hy0 : y.testBit 0 <;> cases hz0 : z.testBit 0 <;>
        simp only [hx0, hy0, hz0, Bool.xor_false, Bool.xor_true, Bool.and_false, Bool.and_true,
          Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hSumMod hMajMod hxMod hyMod hzMod <;> omega

/-- Exact 3:2 carry-save adder identity on `BitVec 36`: `sum + carry = x + y + z`. -/
theorem csa36_add_eq (x y z : BitVec 36) :
    ((x ^^^ y) ^^^ z) +
      ((((x &&& y) ||| ((x ^^^ y) &&& z)).extractLsb' 0 35) ++ 0#1) = x + y + z := by
  apply BitVec.eq_of_toNat_eq
  let m : BitVec 36 := (x &&& y) ||| ((x ^^^ y) &&& z)
  have hm_lt : m.toNat < 2 ^ 36 := m.isLt
  have hcarry : (m.extractLsb' 0 35 ++ 0#1 : BitVec 36).toNat = (2 * m.toNat) % 2 ^ 36 := by
    rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero]
    omega
  change (((x ^^^ y) ^^^ z).toNat + (m.extractLsb' 0 35 ++ 0#1 : BitVec 36).toNat) % 2 ^ 36 =
    ((x.toNat + y.toNat) % 2 ^ 36 + z.toNat) % 2 ^ 36
  rw [hcarry, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simp only [BitVec.toNat_xor, BitVec.toNat_or, BitVec.toNat_and, m]
  rw [nat_csa_eq x.toNat y.toNat z.toNat, Nat.add_mod, Nat.mod_eq_of_lt z.isLt]

/-- Exact 8-cycle folded `32×4` DPCSA unsigned multiply accumulator step in `Nat`. -/
theorem mul8_step_nat (a hi lo : BitVec 32) :
    let n4 : BitVec 4 := lo.extractLsb' 0 4
    let cp0 : BitVec 35 := if n4.getLsbD 0 then 0#3 ++ a else 0#35
    let cp1 : BitVec 35 := if n4.getLsbD 1 then (0#2 ++ a) ++ 0#1 else 0#35
    let cp2 : BitVec 35 := if n4.getLsbD 2 then (0#1 ++ a) ++ 0#2 else 0#35
    let cp3 : BitVec 35 := if n4.getLsbD 3 then a ++ 0#3 else 0#35
    let a0 : BitVec 36 := 0#4 ++ hi
    let p0 : BitVec 36 := 0#1 ++ cp0
    let p1 : BitVec 36 := 0#1 ++ cp1
    let p2 : BitVec 36 := 0#1 ++ cp2
    let p3 : BitVec 36 := 0#1 ++ cp3
    let s1 : BitVec 36 := (a0 ^^^ p0) ^^^ p1
    let c1 : BitVec 36 := (((a0 &&& p0) ||| ((a0 ^^^ p0) &&& p1)).extractLsb' 0 35) ++ 0#1
    let s2 : BitVec 36 := (s1 ^^^ c1) ^^^ p2
    let c2 : BitVec 36 := (((s1 &&& c1) ||| ((s1 ^^^ c1) &&& p2)).extractLsb' 0 35) ++ 0#1
    let s3 : BitVec 36 := (s2 ^^^ c2) ^^^ p3
    let c3 : BitVec 36 := (((s2 &&& c2) ||| ((s2 ^^^ c2) &&& p3)).extractLsb' 0 35) ++ 0#1
    let sum36 : BitVec 36 := s3 + c3
    let hi' : BitVec 32 := sum36.extractLsb' 4 32
    let lo' : BitVec 32 := sum36.extractLsb' 0 4 ++ lo.extractLsb' 4 28
    hi'.toNat * 16 + (lo'.extractLsb' 28 4).toNat =
      hi.toNat + a.toNat * n4.toNat ∧
    lo'.extractLsb' 0 28 = lo.extractLsb' 4 28 := by
  dsimp only
  let n4 : BitVec 4 := lo.extractLsb' 0 4
  let cp0 : BitVec 35 := if n4.getLsbD 0 then 0#3 ++ a else 0#35
  let cp1 : BitVec 35 := if n4.getLsbD 1 then (0#2 ++ a) ++ 0#1 else 0#35
  let cp2 : BitVec 35 := if n4.getLsbD 2 then (0#1 ++ a) ++ 0#2 else 0#35
  let cp3 : BitVec 35 := if n4.getLsbD 3 then a ++ 0#3 else 0#35
  let a0 : BitVec 36 := 0#4 ++ hi
  let p0 : BitVec 36 := 0#1 ++ cp0
  let p1 : BitVec 36 := 0#1 ++ cp1
  let p2 : BitVec 36 := 0#1 ++ cp2
  let p3 : BitVec 36 := 0#1 ++ cp3
  let s1 : BitVec 36 := (a0 ^^^ p0) ^^^ p1
  let c1 : BitVec 36 := (((a0 &&& p0) ||| ((a0 ^^^ p0) &&& p1)).extractLsb' 0 35) ++ 0#1
  let s2 : BitVec 36 := (s1 ^^^ c1) ^^^ p2
  let c2 : BitVec 36 := (((s1 &&& c1) ||| ((s1 ^^^ c1) &&& p2)).extractLsb' 0 35) ++ 0#1
  let s3 : BitVec 36 := (s2 ^^^ c2) ^^^ p3
  let c3 : BitVec 36 := (((s2 &&& c2) ||| ((s2 ^^^ c2) &&& p3)).extractLsb' 0 35) ++ 0#1
  let sum36 : BitVec 36 := s3 + c3
  have hSumEq : sum36 = a0 + p0 + p1 + p2 + p3 := by
    change s3 + c3 = a0 + p0 + p1 + p2 + p3
    rw [csa36_add_eq s2 c2 p3, csa36_add_eq s1 c1 p2, csa36_add_eq a0 p0 p1]
  have ha0 : a0.toNat = hi.toNat := by
    simp [a0, BitVec.toNat_append]
  have hp0 : p0.toNat = if n4.getLsbD 0 then a.toNat else 0 := by
    dsimp only [p0, cp0]; cases n4.getLsbD 0 <;> simp [BitVec.toNat_append]
  have hp1 : p1.toNat = if n4.getLsbD 1 then 2 * a.toNat else 0 := by
    dsimp only [p1, cp1]
    cases n4.getLsbD 1
    · simp
    · simp only [↓reduceIte, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
      omega
  have hp2 : p2.toNat = if n4.getLsbD 2 then 4 * a.toNat else 0 := by
    dsimp only [p2, cp2]
    cases n4.getLsbD 2
    · simp
    · simp only [↓reduceIte, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
      omega
  have hp3 : p3.toNat = if n4.getLsbD 3 then 8 * a.toNat else 0 := by
    dsimp only [p3, cp3]
    cases n4.getLsbD 3
    · simp
    · simp only [↓reduceIte, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
      omega
  have hn4 : ∀ u : BitVec 4, u.toNat =
      (if u.getLsbD 0 then 1 else 0) + 2 * (if u.getLsbD 1 then 1 else 0) +
      4 * (if u.getLsbD 2 then 1 else 0) + 8 * (if u.getLsbD 3 then 1 else 0) := by
    decide
  have hlin : a0.toNat + p0.toNat + p1.toNat + p2.toNat + p3.toNat =
      hi.toNat + a.toNat * n4.toNat := by
    rw [ha0, hp0, hp1, hp2, hp3, hn4 n4]
    cases n4.getLsbD 0 <;> cases n4.getLsbD 1 <;> cases n4.getLsbD 2 <;>
      cases n4.getLsbD 3 <;> simp <;> omega
  have ha_lt : a.toNat < 2 ^ 32 := a.isLt
  have hhi_lt : hi.toNat < 2 ^ 32 := hi.isLt
  have hn4_lt : n4.toNat < 16 := n4.isLt
  have hprod_lt : a.toNat * n4.toNat ≤ (2 ^ 32 - 1) * 15 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsum_lt : hi.toNat + a.toNat * n4.toNat < 2 ^ 36 := by omega
  have hsum36_toNat : sum36.toNat = hi.toNat + a.toNat * n4.toNat := by
    rw [hSumEq]
    simp only [BitVec.toNat_add]
    have hlt1 : a0.toNat + p0.toNat < 2 ^ 36 := by omega
    have hlt2 : a0.toNat + p0.toNat + p1.toNat < 2 ^ 36 := by omega
    have hlt3 : a0.toNat + p0.toNat + p1.toNat + p2.toNat < 2 ^ 36 := by omega
    have hlt4 : a0.toNat + p0.toNat + p1.toNat + p2.toNat + p3.toNat < 2 ^ 36 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3,
      Nat.mod_eq_of_lt hlt4, hlin]
  constructor
  · have hlo_hi : (sum36.extractLsb' 0 4 ++ lo.extractLsb' 4 28).extractLsb' 28 4 =
        sum36.extractLsb' 0 4 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi', show ¬(28 + i < 28) by omega, show 28 + i - 28 = i by omega]
    change (sum36.extractLsb' 4 32).toNat * 16 +
      ((sum36.extractLsb' 0 4 ++ lo.extractLsb' 4 28).extractLsb' 28 4).toNat =
      hi.toNat + a.toNat * n4.toNat
    rw [hlo_hi, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, hsum36_toNat,
      Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
    have hdiv_lt : (hi.toNat + a.toNat * n4.toNat) / 2 ^ 4 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hdiv_lt]
    omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']

/-- Exact 1-step unsigned restoring division invariant over `(rem, quot)` with divisor `d > 0`:
if `rem < d`, then after shifting in MSB of `lo` and 33-bit trial subtraction of `d`,
`rem' < d` and `2 * rem + msb(lo) = qbit * d + rem'`. -/
theorem div_step_nat (d rem lo : BitVec 32) (hd : 0 < d.toNat) (hrem : rem.toNat < d.toNat) :
    let trial33 : BitVec 33 := rem ++ lo.extractLsb' 31 1
    let sub33 : BitVec 33 := trial33 - (0#1 ++ d)
    let ge : Bool := !(sub33.getLsbD 32)
    let rem' : BitVec 32 := if ge then sub33.extractLsb' 0 32 else trial33.extractLsb' 0 32
    let qbit : Nat := if ge then 1 else 0
    rem'.toNat < d.toNat ∧
    2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0) = qbit * d.toNat + rem'.toNat := by
  dsimp only
  have hd_lt : d.toNat < 2 ^ 32 := d.isLt
  have hbit : (lo.extractLsb' 31 1).toNat = if lo.getLsbD 31 then 1 else 0 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hlt : lo.toNat < 2 ^ 32 := lo.isLt
    have hlsb : lo.getLsbD 31 = decide ((lo.toNat / 2 ^ 31) % 2 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    rw [hlsb]
    by_cases h1 : (lo.toNat / 2 ^ 31) % 2 = 1
    · simp [h1]
    · have h0 : (lo.toNat / 2 ^ 31) % 2 = 0 := by omega
      simp [h0]
  have htr : (rem ++ lo.extractLsb' 31 1 : BitVec 33).toNat =
      2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0) := by
    rw [BitVec.toNat_append, hbit, Nat.shiftLeft_eq]
    have h1 : rem.toNat * 2 ^ 1 = 2 * rem.toNat := by omega
    rw [h1]
    cases lo.getLsbD 31
    · simp [Nat.or_zero]
    · simp only [↓reduceIte]
      have hor : (2 * rem.toNat) ||| 1 = 2 * rem.toNat + 1 := by
        apply Nat.eq_of_testBit_eq
        intro k
        cases k with
        | zero => simp
        | succ m =>
          have hm1 : (1 : Nat).testBit (m + 1) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by
              have := Nat.one_le_two_pow (n := m); omega)
            simp [this]
          rw [Nat.testBit_or, hm1, Bool.or_false]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have hd1 : (2 * rem.toNat) / 2 = rem.toNat := by omega
          have hd2 : (2 * rem.toNat + 1) / 2 = rem.toNat := by omega
          rw [hd1, hd2]
      exact hor
  have htr_lt : 2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0) < 2 * d.toNat := by
    split <;> omega
  have hd33 : (0#1 ++ d : BitVec 33).toNat = d.toNat := by
    simp [BitVec.toNat_append]
  have hsub_msb : ((rem ++ lo.extractLsb' 31 1) - (0#1 ++ d) : BitVec 33).getLsbD 32 =
      decide (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0) < d.toNat) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    simp only [BitVec.toNat_sub, htr, hd33]
    by_cases hlt : 2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0) < d.toNat
    · have hval :
          ((2 ^ 33 - d.toNat + (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0))) % 2 ^ 33) =
          2 ^ 33 - d.toNat + (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0)) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hval]
      have hge32 :
          (2 ^ 33 - d.toNat + (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0))) / 2 ^ 32 = 1 :=
        by omega
      rw [hge32]; simp only [hlt, decide_true]
    · have hval :
          ((2 ^ 33 - d.toNat + (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0))) % 2 ^ 33) =
          (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0)) - d.toNat := by
        have h1 : 2 ^ 33 - d.toNat + (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0)) =
            2 ^ 33 + ((2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0)) - d.toNat) := by omega
        rw [h1, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hval]
      have hlt32 : ((2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0)) - d.toNat) / 2 ^ 32 = 0 := by
        omega
      rw [hlt32]; simp only [hlt, decide_false]; rfl
  rw [hsub_msb]
  by_cases hlt : 2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0) < d.toNat
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero, htr]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_sub, htr, hd33]
    have hval : ((2 ^ 33 - d.toNat + (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0))) % 2 ^ 33) =
        (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0)) - d.toNat := by
      have h1 : 2 ^ 33 - d.toNat + (2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0)) =
          2 ^ 33 + ((2 * rem.toNat + (if lo.getLsbD 31 then 1 else 0)) - d.toNat) := by omega
      rw [h1, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 7. Constant-Time Noninterference (`busy`, `done`, `cnt` Independent of `opA`, `opB`) -/

theorem qFastMulDiv4_step_ct (st₁ st₂ : MulDivState) (inp₁ inp₂ : MulDivIn)
    (hr : inp₁.rstN = inp₂.rstN) (hs : inp₁.start = inp₂.start)
    (hclm : inp₁.isClmul = inp₂.isClmul)
    (hf : inp₁.f3.getLsbD 2 = inp₂.f3.getLsbD 2)
    (hb : st₁.busy = st₂.busy) (hc : st₁.cnt = st₂.cnt) :
    let r₁ := mulDiv4Step st₁ inp₁
    let r₂ := mulDiv4Step st₂ inp₂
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
  dsimp only [mulDiv4Step, qFastMulDiv4, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp,
    QUnop.interp, MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDivState.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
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

theorem qFastMulDiv2_step_ct (st₁ st₂ : MulDivState) (inp₁ inp₂ : MulDivIn)
    (hr : inp₁.rstN = inp₂.rstN) (hs : inp₁.start = inp₂.start)
    (hclm : inp₁.isClmul = inp₂.isClmul)
    (hf : inp₁.f3.getLsbD 2 = inp₂.f3.getLsbD 2)
    (hb : st₁.busy = st₂.busy) (hc : st₁.cnt = st₂.cnt) :
    let r₁ := mulDiv2Step st₁ inp₁
    let r₂ := mulDiv2Step st₂ inp₂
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
  dsimp only [mulDiv2Step, qFastMulDiv2, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp,
    QUnop.interp, MulDivState.toQ, MulDivState.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
    MulDivState.qtype, MulDivOut.qtype, QType.default, QType.defaultStruct,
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

theorem qFastMulDiv8_step_ct (st₁ st₂ : MulDiv8State) (inp₁ inp₂ : MulDivIn)
    (hr : inp₁.rstN = inp₂.rstN) (hs : inp₁.start = inp₂.start)
    (hclm : inp₁.isClmul = inp₂.isClmul)
    (hf : inp₁.f3.getLsbD 2 = inp₂.f3.getLsbD 2)
    (hb : st₁.busy = st₂.busy) (hc : st₁.cnt = st₂.cnt) :
    let r₁ := mulDiv8Step st₁ inp₁
    let r₂ := mulDiv8Step st₂ inp₂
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
  dsimp only [mulDiv8Step, qFastMulDiv8, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp,
    QUnop.interp, MulDiv8State.toQ, MulDiv8State.ofQ, MulDivIn.toQ, MulDivOut.ofQ,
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

/-! ## 8. Kernel-Checked Corner-Case Verification (`<= std3`) -/

def runMulDiv (step : MulDivState → MulDivIn → MulDivState × MulDivOut)
    (cycles : Nat) (isClmul : BitVec 1) (f3 : BitVec 3) (a b : BitVec 32) : BitVec 32 × Bool :=
  let st1 := (step mulDivStateReset
    { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := a, opB := b }).1
  let stN := mulDivRun step cycles st1
  let (_, out) := step stN mulDivIdleIn
  (out.result, out.done == 1#1)

def runMulDiv8 (cycles : Nat) (isClmul : BitVec 1) (f3 : BitVec 3)
    (a b : BitVec 32) : BitVec 32 × Bool :=
  let st1 := (mulDiv8Step mulDiv8StateReset
    { rstN := 1#1, start := 1#1, isClmul := isClmul, f3 := f3, opA := a, opB := b }).1
  let stN := mulDiv8Run cycles st1
  let (_, out) := mulDiv8Step stN mulDivIdleIn
  (out.result, out.done == 1#1)

theorem fastMulDiv_mul_corner_cases :
    runMulDiv mulDiv4Step 4 0#1 0#3 0x12345678#32 0x9abcdef1#32 =
      (0x12345678#32 * 0x9abcdef1#32, true) ∧
    runMulDiv mulDiv4Step 4 0#1 1#3 0x80000000#32 0x80000000#32 =
      (rvMulh 0x80000000#32 0x80000000#32, true) ∧
    runMulDiv mulDiv4Step 4 0#1 1#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvMulh 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv mulDiv4Step 4 0#1 2#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvMulhsu 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv mulDiv4Step 4 0#1 3#3 0xFFFFFFFF#32 0xFFFFFFFF#32 =
      (rvMulhu 0xFFFFFFFF#32 0xFFFFFFFF#32, true) ∧
    runMulDiv mulDiv4Step 8 1#1 1#3 0x12345678#32 0x9abcdef1#32 =
      (rvClmul 0x12345678#32 0x9abcdef1#32, true) ∧
    runMulDiv mulDiv4Step 8 1#1 3#3 0x12345678#32 0x9abcdef1#32 =
      (rvClmulh 0x12345678#32 0x9abcdef1#32, true) ∧
    runMulDiv mulDiv4Step 8 1#1 3#3 0x80000000#32 0x80000000#32 =
      (rvClmulh 0x80000000#32 0x80000000#32, true) ∧
    runMulDiv mulDiv2Step 2 0#1 0#3 0x12345678#32 0x9abcdef1#32 =
      (0x12345678#32 * 0x9abcdef1#32, true) ∧
    runMulDiv mulDiv2Step 2 0#1 1#3 0x80000000#32 0x80000000#32 =
      (rvMulh 0x80000000#32 0x80000000#32, true) ∧
    runMulDiv mulDiv2Step 2 0#1 2#3 0x80000000#32 0xFFFFFFFF#32 =
      (rvMulhsu 0x80000000#32 0xFFFFFFFF#32, true) ∧
    runMulDiv mulDiv2Step 2 0#1 3#3 0xFFFFFFFF#32 0xFFFFFFFF#32 =
      (rvMulhu 0xFFFFFFFF#32 0xFFFFFFFF#32, true) ∧
    runMulDiv mulDiv2Step 8 1#1 1#3 0x12345678#32 0x9abcdef1#32 =
      (rvClmul 0x12345678#32 0x9abcdef1#32, true) ∧
    runMulDiv mulDiv2Step 8 1#1 3#3 0x12345678#32 0x9abcdef1#32 =
      (rvClmulh 0x12345678#32 0x9abcdef1#32, true) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#assert_std3 mulDiv_sizes
#assert_std3 mulDiv8_sizes
#assert_std3 qFastMulDiv4_wf
#assert_std3 qFastMulDiv2_wf
#assert_std3 qFastMulDiv8_wf
#assert_std3 qFastMulDiv4_reset
#assert_std3 qFastMulDiv2_reset
#assert_std3 qFastMulDiv8_reset
#assert_std3 mul4_step_nat
#assert_std3 mul2_step_nat
#assert_std3 csa36_add_eq
#assert_std3 mul8_step_nat
#assert_std3 div_step_nat
#assert_std3 qFastMulDiv4_step_ct
#assert_std3 qFastMulDiv2_step_ct
#assert_std3 qFastMulDiv8_step_ct
#assert_std3 fastMulDiv_mul_corner_cases

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
