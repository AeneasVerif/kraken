/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
public import LeanQbe.T.Examples.Quartz.Sim.FrontendQuartz
public import LeanQbe.T.Examples.Quartz.Sim.EmitCppSim
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` & SerDes Canary `QuartzSim` Instantiation (`Quartz.Sim.Tv0HarvardSim`)

Instantiates `QuartzSim` (`SimModule` + `EmitCppSim`) on:
1. **`TV0Bio-Harvard` (`tt_um_tv0bio_harvard`):**
   - Unconditional `<= std3` `simOfQSeq qTv0BioHarvardSoc` well-formedness & multi-cycle trace
     equivalence theorems (`tv0Harvard_sim_checkWf`, `tv0Harvard_sim_stateAt`,
     `tv0Harvard_sim_outAt`, `#assert_std3`).
   - High-performance leaf-split modular `ModWordPkg` lowering (`mkTv0HarvardSimModule`)
     with split-bank ICG (`155` AON FFs on `clk` + `1,017` gated FFs on `gclk`), sliced
     non-zero `tv0BioHarvardResetMask` async reset on `negedge rst_n`, and full hierarchical
     `QType` signal reflection (`ui_in`, `uo_out`, `uio_oe`, `sram_*`, `core_*`, `wfe_*`).
2. **Sample SerDes PRBS-15 + `safe_kill` Canary `QSeqModule` (`qSerdesCanary16`):**
   - Formal `simOfQSeq` well-formedness & trace equivalence (`serdesCanary16_sim_checkWf`,
     `serdesCanary16_sim_outAt`, `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Sim

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard

@[expose] public section

/-! ## 1. Sample SerDes PRBS-15 + `safe_kill` Canary `QSeqModule` -/

/-- Simple 16-bit SerDes PRBS-15 + clockless `safe_kill` canary module:
- `inp` (`2` bits): `bit 0 = en`, `bit 1 = safe_kill`
- `state` (`16` bits): `[14:0] = lfsr` (non-zero seed `0x7FFF`), `[15] = err_sticky`
- `out` (`16` bits): `0` immediately when `safe_kill = 1` (clockless), else `state`. -/
def qSerdesCanary16 : QSeqModule (.bits 2) (.bits 16) (.bits 16) where
  name := "serdes_canary16"
  initState := .det 0x7FFF#16
  step := fun _ _ => .retFn "serdes_step" "si" fun si => (quartz|
    let st := si.1
    let inp := si.2
    let en := inp[0:0]
    let safeKill := inp[1:1]
    let lfsr := st[14:0]
    let tap14 := lfsr[14:14]
    let tap13 := lfsr[13:13]
    let fb := tap14 ^^^ tap13
    let lfsrSh := lfsr[13:0] ++ fb
    let nextLfsr := if en then lfsrSh else lfsr
    let nextSt := st[15:15] ++ nextLfsr
    let safeOut := if safeKill then 0#16 else st
    (nextSt, safeOut))

/-! ## 2. Leaf-Split Modular `TV0Bio-Harvard` `SimModule` & C++23 Bundle Writer -/

/-- `ModSimCfg` for `TV0Bio-Harvard` (`50`b `In`, `1,172`b leaf-split `State` across
`gclk` `[0, 1017)` and `clk` `[1017, 1172)`, `105`b `Out`, `negedge rst_n` async reset). -/
def tv0HarvardModSimCfg : ModSimCfg where
  name        := "tt_um_tv0bio_harvard"
  inW         := Tv0HarvardSocIn.qtype.size
  stateW      := tv0HarvardSocStateTy.size
  outW        := Tv0HarvardSocOut.qtype.size
  inSlices    := collectQTypeLeaves Tv0HarvardSocIn.qtype
  stateSlices := chunkFieldSlices (collectQTypeLeaves tv0HarvardSocStateTy) 64
  outSlices   := collectQTypeLeaves Tv0HarvardSocOut.qtype
  icg?        := some (0, 1017, 104)
  asyncReset? := some (32, true, tv0BioHarvardResetMask)

/-- Build the leaf-split `SimModule` for `TV0Bio-Harvard` (`useMul32 := true` by default). -/
def mkTv0HarvardSimModule (useMul32 : Bool := true) :=
  simOfModWordPkg (tv0BioHarvardEmitPkg useMul32) tv0HarvardModSimCfg

/-- Write all header and `.cpp` files of a `CppSimBundle` to directory `outDir`. -/
def writeCppSimBundle (outDir : String) (b : CppSimBundle) : IO Unit := do
  IO.FS.createDirAll outDir
  IO.FS.writeFile s!"{outDir}/{b.headerName}" b.headerCode
  IO.FS.writeFile s!"{outDir}/{b.mainName}" b.mainCode
  for (fnm, code) in b.extraTUs do
    IO.FS.writeFile s!"{outDir}/{fnm}" code

/-- Emit `TV0Bio-Harvard` C++23 simulation bundles (`bitInt23` and `bits4X`) plus behavioral
Verilog-2001 reference (`tt_um_tv0bio_harvard_beh.v`) into `baseDir`. -/
def emitTv0HarvardSimArtifacts (baseDir : String) (useMul32 : Bool := true) : IO Unit := do
  let simMod := mkTv0HarvardSimModule useMul32
  if !simMod.checkWf then
    throw (IO.userError "FATAL: tv0HarvardSimModule failed checkWf!")
  let fastBundle := emitCppSim simMod { policy := .bitInt23, splitTuThreshold := 4000 }
  let x4Bundle   := emitCppSim simMod { policy := .bits4X,   splitTuThreshold := 4000 }
  writeCppSimBundle s!"{baseDir}/fast" fastBundle
  writeCppSimBundle s!"{baseDir}/bits4x" x4Bundle
  IO.FS.writeFile s!"{baseDir}/tt_um_tv0bio_harvard_beh.v"
    (emitTv0BioHarvardVerilog .behavioral true useMul32)

end

/-! ## 3. Formal Round-Trip Equivalence Proofs (`<= std3`, `0 sorry`) -/

public section

/-- `qSerdesCanary16` is structurally well-formed. -/
theorem qSerdesCanary16_wf : qSerdesCanary16.Wf := by quartz_wf

/-- `simOfQSeq qSerdesCanary16` passes `SimModule.checkWf`. -/
theorem serdesCanary16_sim_checkWf : (simOfQSeq qSerdesCanary16).checkWf = true :=
  simOfQSeq_checkWf qSerdesCanary16 qSerdesCanary16_wf

/-- Multi-cycle output equivalence for `simOfQSeq qSerdesCanary16`. -/
theorem serdesCanary16_sim_outAt (s0 : BitVec 16) (inputs : Nat → BitVec 2) (t : Nat) :
    ((simOfQSeq qSerdesCanary16).runTrace (s0, ()) (fun _ => 1)
        (fun k => (inputs k, ())) t).2 =
      (qSerdesCanary16.outAt s0 inputs t, ()) :=
  simOfQSeq_outAt qSerdesCanary16 qSerdesCanary16_wf s0 inputs t

/-- Unconditional well-formedness of `simOfQSeq qTv0BioHarvardSoc`. -/
theorem tv0Harvard_sim_checkWf : (simOfQSeq qTv0BioHarvardSoc).checkWf = true :=
  simOfQSeq_checkWf qTv0BioHarvardSoc qTv0BioHarvardSoc_wf

/-- Unconditional multi-cycle `stateAt` equivalence for `simOfQSeq qTv0BioHarvardSoc`. -/
theorem tv0Harvard_sim_stateAt (s0 : tv0HarvardSocStateTy.interp)
    (inputs : Nat → Tv0HarvardSocIn.qtype.interp) (t : Nat) :
    (simOfQSeq qTv0BioHarvardSoc).stateAt (tv0HarvardSocStateTy.pack s0, ()) (fun _ => 1)
        (fun k => (Tv0HarvardSocIn.qtype.pack (inputs k), ())) t =
      (tv0HarvardSocStateTy.pack (qTv0BioHarvardSoc.stateAt s0 inputs t), ()) :=
  simOfQSeq_stateAt qTv0BioHarvardSoc qTv0BioHarvardSoc_wf s0 inputs t

/-- Unconditional multi-cycle `outAt` equivalence for `simOfQSeq qTv0BioHarvardSoc`. -/
theorem tv0Harvard_sim_outAt (s0 : tv0HarvardSocStateTy.interp)
    (inputs : Nat → Tv0HarvardSocIn.qtype.interp) (t : Nat) :
    ((simOfQSeq qTv0BioHarvardSoc).runTrace (tv0HarvardSocStateTy.pack s0, ()) (fun _ => 1)
        (fun k => (Tv0HarvardSocIn.qtype.pack (inputs k), ())) t).2 =
      (Tv0HarvardSocOut.qtype.pack (qTv0BioHarvardSoc.outAt s0 inputs t), ()) :=
  simOfQSeq_outAt qTv0BioHarvardSoc qTv0BioHarvardSoc_wf s0 inputs t

#assert_std3 qSerdesCanary16_wf
#assert_std3 serdesCanary16_sim_checkWf
#assert_std3 serdesCanary16_sim_outAt
#assert_std3 tv0Harvard_sim_checkWf
#assert_std3 tv0Harvard_sim_stateAt
#assert_std3 tv0Harvard_sim_outAt

end

end LeanQbe.T.Examples.Quartz.Sim
