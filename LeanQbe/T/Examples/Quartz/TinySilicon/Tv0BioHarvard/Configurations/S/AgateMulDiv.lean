/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateTypes
meta import LeanQbe.T.Examples.Quartz.Agate.DslElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Constant-Time `8`-Cycle `MUL`/`CLMUL` + `32`-Cycle `DIV`/`REM` (`AgateMulDiv`)

`110`-FF iterative multiplier/divider written directly in mathematical `Nat`/`Int` semantics:
- **Operand magnitudes:** `natAbs(inp.opA.toInt)` / `natAbs(inp.opB.toInt)`.
- **`MUL*` (`8` cycles):** exact radix-16 `Nat` multiply-add `accHi + n4 * aMag` (`fitU(36)`).
- **`DIV*`/`REM*` (`32` cycles):** exact 1-bit restoring division `trialN >= aMagN`.
- **Sign restoration:** direct 64-bit `-(accHi ++ accLo)` / 32-bit `-rawWord` negation.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

public section
quartz_struct! AgateMulDivIn where
  (rstN start isClmul : BitVec 1) (f3 : BitVec 3) (opA opB : BitVec 32)
quartz_struct! AgateMulDivState where
  (busy : BitVec 1) (cnt : BitVec 6) (f3Lo : BitVec 2)
  (negOut remNeg divByZero isDiv isClmul : BitVec 1) (aMag accHi accLo : BitVec 32)
end

@[expose] public section
/-- Pure declarative multiplier/divider (`110` FFs, zero CSA/carry-in/borrow-bit RTL leaks). -/
def aMulDiv : ASeqFns AgateMulDivState.qtype AgateMulDivIn.qtype (.bits 33) :=
  (agate|
    fn simple_muldiv_step (arg) :=
      let (st, inp) := arg
      -- 1. Start-cycle decode & exact `natAbs` operand magnitudes
      let stIsClm := inp.isClmul
      let stIsDiv := (!stIsClm) && inp.f3[2]
      let f3LoIn  := inp.f3[1:0]
      let sgnA := (!stIsClm) && (if stIsDiv then !inp.f3[0] else (f3LoIn == 1) || (f3LoIn == 2))
      let sgnB := (!stIsClm) && (if stIsDiv then !inp.f3[0] else f3LoIn == 1)
      let aNeg := sgnA && (inp.opA.toInt < 0)
      let bNeg := sgnB && (inp.opB.toInt < 0)
      let aAbs := if sgnA then natAbs(inp.opA.toInt).toBv(32) else inp.opA
      let bAbs := if sgnB then natAbs(inp.opB.toInt).toBv(32) else inp.opB
      let divZ := stIsDiv && (inp.opB == 0)
      -- 2. Active radix-16 MUL (`accHi + n4 * aMag`) / CLMUL & 1-bit restoring DIV datapath
      let n4 := st.accLo[3:0]
      let aMagN := st.aMag.toNat
      let aMag36 := zext(36, st.aMag)
      let clmSum36 := zext(36, st.accHi)
        ^^^ (if n4[0] then aMag36 else 0)       ^^^ (if n4[1] then aMag36 <<< 1 else 0)
        ^^^ (if n4[2] then aMag36 <<< 2 else 0) ^^^ (if n4[3] then aMag36 <<< 3 else 0)
      let mulSum36 := if st.isClmul then clmSum36
                      else fitU(36, st.accHi.toNat + n4.toNat * aMagN)
      let mulHi' := mulSum36[35:4]
      let mulLo' := mulSum36[3:0] ++ st.accLo[31:4]
      let trialN := 2 * st.accHi.toNat + st.accLo[31].toNat
      let geDiv  := (aMagN <= trialN) && (trialN < aMagN + 0x100000000)
      let divHi' := (if geDiv then trialN - aMagN else trialN).toBv(32)
      let divLo' := st.accLo[30:0] ++ geDiv
      -- 3. Done-cycle 64-bit / 32-bit sign restoration & branch-refined counter decrement
      let cntN    := st.cnt.toNat; let cntZero := cntN == 0
      let wantHi  := if st.isClmul || st.isDiv then st.f3Lo[1] else st.f3Lo != 0
      let rawWord := if wantHi then st.accHi else st.accLo
      let doNeg   := (!st.isClmul) && (if st.isDiv && st.f3Lo[1] then st.remNeg else st.negOut)
      let isDivZ  := st.isDiv && st.divByZero
      let prod64  := if doNeg then -(st.accHi ++ st.accLo) else st.accHi ++ st.accLo
      let mulWord := if wantHi then prod64[63:32] else prod64[31:0]
      let divWord := if st.divByZero then (if st.f3Lo[1] then st.accHi else 0xFFFFFFFF)
                     else if doNeg then -rawWord else rawWord
      let res32   := if st.isDiv then divWord else mulWord
      let doneCarry := (!isDivZ) && doNeg &&
        (if (!st.isDiv) && wantHi then (st.accHi == 0) && (st.accLo == 0) else rawWord == 0)
      let done33  := doneCarry ++ res32
      let stNext :=
        if !inp.rstN then default
        else if st.busy then
          { st with
            busy  := !cntZero
          , cnt   := if cntN == 0 then st.cnt else fitU(cntN - 1)
          , accHi := if cntZero || isDivZ then st.accHi else if st.isDiv then divHi' else mulHi'
          , accLo := if cntZero then st.accLo else if st.isDiv then divLo' else mulLo' }
        else if inp.start then
          { busy := true, cnt := if stIsDiv then 32 else 8, f3Lo := f3LoIn
          , negOut := aNeg ^^^ bNeg, remNeg := aNeg, divByZero := divZ, isDiv := stIsDiv
          , isClmul := stIsClm, aMag := bAbs, accHi := if divZ then inp.opA else 0
          , accLo := aAbs }
        else st
      let shared33 := if cntZero then done33
                      else if st.isDiv then (trialN.toInt - aMagN.toInt).toBv(33)
                      else mulSum36[32:0]
      (stNext, shared33))
end

agate_lower qAgateMulDiv := aMulDiv

public section
theorem agateMulDiv_sizes :
    AgateMulDivState.qtype.size = 110 ∧ AgateMulDivState.qtype.hasNoPadding = true := ⟨rfl, rfl⟩
#assert_std3 agateMulDiv_sizes
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
