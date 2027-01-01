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
# Level 2 Pure Architectural Multi-Cycle `MUL`/`DIV`/`REM`/`CLMUL` Spec (`AgateMulDivSpec`)

Contrast with v1 `AgateMulDiv.lean` (`117` lines, `110` FFs — radix-16 partial-product
accumulator, 1-bit restoring divider, `negCin` carry trick, `aMag`/`accHi`/`accLo`):

Here we specify **strictly WHAT each `RV32M + Zbc` instruction computes** and **HOW MANY cycles
it takes (`8` for `MUL*`/`CLMUL*`, `32` for `DIV*`/`REM*`)** — with **ZERO** micro-architectural
implementation details!

- **Architectural State (`39` bits):** `busy : Bool`, `cnt : BitVec 6`, `res : BitVec 32`.
- **Behavioral Semantics (`rvMulDivSpec`):** exact mathematical `Nat`/`Int` multiplication,
  RISC-V truncated signed/unsigned division & remainder (including `÷ 0` and `INT_MIN ÷ -1`),
  and GF(2) carry-less product `clmul64`.
- **Synthesizable Agate `MUL*` Sub-Model (`aMulOnlySpec`):** compiles 64-bit exact signed/unsigned
  `opA.toInt * opB.toInt` / `opA.toNat * opB.toNat` directly through `Agate.compileAgate` to
  Quartz `QFns` with `#assert_std3`!
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

@[expose] public section
/-- Minimal `39`-bit architectural state of the multi-cycle MulDiv specification. -/
structure MulDivSpecState where
  busy : Bool := false
  cnt  : BitVec 6 := 0#6
  res  : BitVec 32 := 0#32
  deriving DecidableEq, Repr

/-- Exact GF(2) carry-less product `a ⊗ b` (`64` bits) over bits `0 .. k - 1`. -/
def clmulAux (a b : BitVec 32) : Nat → BitVec 64
  | 0     => 0#64
  | k + 1 => clmulAux a b k ^^^ (if a.getLsbD k then (b.setWidth 64) <<< k else 0#64)

def clmul64 (a b : BitVec 32) : BitVec 64 := clmulAux a b 32

/-- Pure mathematical `RV32M + Zbc` result function (WHAT the instruction computes). -/
def rvMulDivSpec (isClmul : Bool) (f3 : BitVec 3) (opA opB : BitVec 32) : BitVec 32 :=
  if isClmul then
    let prod := clmul64 opA opB
    if f3.getLsbD 1 then prod.extractLsb' 32 32 else prod.extractLsb' 0 32
  else
    match f3.toNat with
    | 0 => BitVec.ofInt 32 (opA.toInt * opB.toInt)                            -- MUL
    | 1 => (BitVec.ofInt 64 (opA.toInt * opB.toInt)).extractLsb' 32 32        -- MULH
    | 2 => (BitVec.ofInt 64 (opA.toInt * (opB.toNat : Int))).extractLsb' 32 32 -- MULHSU
    | 3 => (BitVec.ofNat 64 (opA.toNat * opB.toNat)).extractLsb' 32 32        -- MULHU
    | 4 => if opB == 0#32 then 0xFFFFFFFF#32                                  -- DIV
           else if opA == 0x80000000#32 && opB == 0xFFFFFFFF#32 then 0x80000000#32
           else BitVec.ofInt 32 (opA.toInt.tdiv opB.toInt)
    | 5 => if opB == 0#32 then 0xFFFFFFFF#32                                  -- DIVU
           else BitVec.ofNat 32 (opA.toNat / opB.toNat)
    | 6 => if opB == 0#32 then opA                                            -- REM
           else if opA == 0x80000000#32 && opB == 0xFFFFFFFF#32 then 0#32
           else BitVec.ofInt 32 (opA.toInt.tmod opB.toInt)
    | _ => if opB == 0#32 then opA                                            -- REMU
           else BitVec.ofNat 32 (opA.toNat % opB.toNat)

/-- Exact cycle-accurate latency: `32` active cycles for `DIV*`/`REM*`, `8` for `MUL*`/`CLMUL*`. -/
def rvMulDivLatency (isClmul : Bool) (f3 : BitVec 3) : BitVec 6 :=
  if !isClmul && f3.getLsbD 2 then 32#6 else 8#6

/-- Complete pure behavioral multi-cycle step (`12` lines,
  zero radix-16/restoring-div internals). -/
def stepMulDivSpec (st : MulDivSpecState) (rstN start isClmul : Bool)
    (f3 : BitVec 3) (opA opB : BitVec 32) : MulDivSpecState × BitVec 32 :=
  let stNext : MulDivSpecState :=
    if !rstN then {}
    else if st.busy then
      { st with busy := st.cnt != 0#6
              , cnt  := if st.cnt == 0#6 then st.cnt else st.cnt - 1#6 }
    else if start then
      { busy := true
      , cnt  := rvMulDivLatency isClmul f3
      , res  := rvMulDivSpec isClmul f3 opA opB }
    else st
  (stNext, if st.cnt == 0#6 then st.res else 0#32)

-- Synthesizable Agate `MUL*` spec demonstrating exact 64-bit `Int`/`Nat` lowering (`<= std3`).
quartz_struct! AgateMulSpecIn where
  (rstN start : BitVec 1) (f3Lo : BitVec 2) (opA opB : BitVec 32)
quartz_struct! AgateMulSpecState where
  (busy : BitVec 1) (cnt : BitVec 4) (res : BitVec 32)
end

@[expose] public section
/-- Pure declarative Agate 8-cycle `MUL`/`MULH`/`MULHSU`/`MULHU` lowered directly to Quartz! -/
def aMulOnlySpec : ASeqFns AgateMulSpecState.qtype AgateMulSpecIn.qtype (.bits 32) :=
  (agate|
    fn agate_mul_spec (arg) :=
      let (st, inp) := arg
      let cntN := st.cnt.toNat; let done := cntN == 0
      let resIn := match inp.f3Lo with
        | 0 => (inp.opA.toNat * inp.opB.toNat).toBv(32)
        | 1 => fitS(64, inp.opA.toInt * inp.opB.toInt)[63:32]
        | 2 => fitS(64, inp.opA.toInt * inp.opB.toNat.toInt)[63:32]
        | _ => fitU(64, inp.opA.toNat * inp.opB.toNat)[63:32]
      let stNext : AgateMulSpecState.qtype :=
        if !inp.rstN then default
        else if st.busy then
          { st with busy := !done, cnt := if cntN == 0 then st.cnt else fitU(4, cntN - 1) }
        else if inp.start then
          { busy := true, cnt := 8#4, res := resIn : AgateMulSpecState.qtype }
        else st
      (stNext, if done then st.res else 0))

def qAgateMulOnlySpec {var fn} :
    QSeqFns var fn AgateMulSpecState.qtype AgateMulSpecIn.qtype (.bits 32) :=
  toQuartzQFns aMulOnlySpec
end

public section
theorem qAgateMulOnlySpec_sound (x) :
    (qAgateMulOnlySpec (var := QType.interp) (fn := QType.interpFn)).interp x =
    aMulOnlySpec.interp [] x := toQuartzQFns_sound aMulOnlySpec rfl x

theorem qAgateMulOnlySpec_wf :
    QFns.Wf (fun var fn => qAgateMulOnlySpec (var := var) (fn := fn)) :=
  toQuartzQFns_wf aMulOnlySpec rfl

#assert_std3 qAgateMulOnlySpec_sound
#assert_std3 qAgateMulOnlySpec_wf
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
