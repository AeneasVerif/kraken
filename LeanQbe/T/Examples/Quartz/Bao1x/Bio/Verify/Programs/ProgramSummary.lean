/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.GpioPulseProg
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.FifoPipelineProg
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.EventSyncProg
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.BdmaFilterProg

/-!
# Baochip-1x BIO Layer L5: Verified Firmware Program Suite Umbrella
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgramSummary`)

Thin umbrella re-exporting all four Layer L5 symbolic end-to-end BIO firmware verification
suites on `BioMachine` and `KrakenBridge`:
1. `GpioPulseProg`: parameterized quantum-timed GPIO square-wave generator (`x26`/`x24`/`x22`/
   `x23`/`x20`), proving exact pin-output traces across arbitrary `n : Nat` quanta, quantum
   barrier blocking, and full unmasked-pin and device framing.
2. `FifoPipelineProg`: parameterized 2-core FIFO producer-consumer transform pipeline (`x16..x18`)
   with Core 0's `MUL`+`ADD` Zmmul affine kernel lifted directly from
   `Kraken.RISCV.byteStep1 .rv32imc` via `KrakenBridge.bioCore_runs_of_kraken_eventually` and
   `stepCore_simulates_byteStep1`, proving single-word, bounded-batch, and unbounded
   arbitrary-length stream correctness (`xs.map (fun x => a * x + b)`).
3. `EventSyncProg`: parameterized cross-core barrier & producer-consumer event synchronization
   (`x27`/`x28`/`x29`/`x30`/`x16`), proving pre-signal blocking across arbitrary polling steps
   and exact payload delivery for arbitrary `v : BitVec 32` and `e : Fin 24`.
4. `BdmaFilterProg`: parameterized BDMA filtered store/load isolation (`0x6000_0000/29` AXI mem
   and `0x4000_0000/29` AHB peri windows), proving allowed target updates, disallowed protected
   region exclusion with gutter redirection (including silicon erratum E11), and unmapped `DECERR`
   isolation.

Every program passes Tier-1 `checkBioRefinableWords = true` and Tier-2 `checkBioWords = true`
(zero E1–E9 errata), so all four suites compose directly with Wave-2 L3 (`qPicoRv32 ⊑ BioMachine`)
and Wave-3 L2 silicon CEC. All headlines depend solely on `propext`, `Classical.choice`, and
`Quot.sound` (`<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-- **Unified Static Errata-Freedom & Refinement Readiness (`bio_l5_programs_all_wellFormed`):**
Every firmware image in the Layer L5 BIO program suite (all 6 core programs across 4 suites)
assembles cleanly via `BioIsa.Asm`, satisfies Tier-2 `checkBioWords = true` (zero E1–E9 silicon
errata), and satisfies Tier-1 `checkBioRefinableWords = true` (Wave-2 L3 refinement precondition);
the pure compute kernels additionally satisfy Tier-3 `checkBioPureRv32eWords = true`. -/
theorem bio_l5_programs_all_wellFormed :
    -- 1. GpioPulseProg
    (bioAssembleWords gpioPulseProg).isSome = true ∧
    checkBioWords gpioPulseWords = true ∧
    checkBioRefinableWords gpioPulseWords = true ∧
    -- 2. FifoPipelineProg (Core 0 + Core 1 + Core 0 Zmmul KrakenBridge slice)
    (bioAssembleWords fifoPipeCore0Prog).isSome = true ∧
    (bioAssembleWords fifoPipeCore1Prog).isSome = true ∧
    checkBioWords fifoPipeCore0Words = true ∧
    checkBioWords fifoPipeCore1Words = true ∧
    checkBioRefinableWords fifoPipeCore0Words = true ∧
    checkBioRefinableWords fifoPipeCore1Words = true ∧
    checkBioPureRv32eWords fifoPipeCore0ComputeWords = true ∧
    -- 3. EventSyncProg (Core 0 + Core 1)
    (bioAssembleWords eventSyncCore0Prog).isSome = true ∧
    (bioAssembleWords eventSyncCore1Prog).isSome = true ∧
    checkBioWords eventSyncCore0Words = true ∧
    checkBioWords eventSyncCore1Words = true ∧
    checkBioRefinableWords eventSyncCore0Words = true ∧
    checkBioRefinableWords eventSyncCore1Words = true ∧
    -- 4. BdmaFilterProg
    (bioAssembleWords bdmaFilterProg).isSome = true ∧
    checkBioWords bdmaFilterWords = true ∧
    checkBioRefinableWords bdmaFilterWords = true ∧
    checkBioPureRv32eWords bdmaFilterWords = true :=
  ⟨gpioPulseProg_wellFormed.1, gpioPulseProg_wellFormed.2.2.1, gpioPulseProg_wellFormed.2.2.2,
   fifoPipeline_wellFormed.1, fifoPipeline_wellFormed.2.1,
   fifoPipeline_wellFormed.2.2.2.2.1, fifoPipeline_wellFormed.2.2.2.2.2.1,
   fifoPipeline_wellFormed.2.2.2.2.2.2.1, fifoPipeline_wellFormed.2.2.2.2.2.2.2.1,
   fifoPipeline_wellFormed.2.2.2.2.2.2.2.2,
   eventSyncProg_wellFormed.1, eventSyncProg_wellFormed.2.1,
   eventSyncProg_wellFormed.2.2.2.2.1, eventSyncProg_wellFormed.2.2.2.2.2.1,
   eventSyncProg_wellFormed.2.2.2.2.2.2.1, eventSyncProg_wellFormed.2.2.2.2.2.2.2,
   bdmaFilterProg_wellFormed.1, bdmaFilterProg_wellFormed.2.2.1,
   bdmaFilterProg_wellFormed.2.2.2.1, bdmaFilterProg_wellFormed.2.2.2.2⟩

/-- **Unified Layer L5 Non-Vacuity Check (`bio_l5_programs_nonvacuous`):**
Jointly witnesses concrete, non-vacuous executions across all four verified BIO firmware
programs (`GpioPulseProg`, `FifoPipelineProg`, `EventSyncProg`, `BdmaFilterProg`). -/
theorem bio_l5_programs_nonvacuous :
    -- 1. GPIO 4-quantum square-wave witness (`0xF5 -> 0xF0 -> 0xF5 -> 0xF0`)
    (let sInit := runTrace BioSystem.init
       [ .host (.loadImem 0 0#10 gpioPulseWords)
       , .host (.setCoreCtrl 0b0001#4 0b0001#4)
       , .host (.configGpio 0#32 0#32 0#32 true 0 false 0) ]
     let c0 := { sInit.cores.get 0 with regs := (sInit.cores.get 0).regs.set .a0 0x0000_0005#32 }
     let s0 : BioSystem :=
       { sInit with
         cores := sInit.cores.set 0 c0
         shared := { sInit.shared with
           gpio := { sInit.shared.gpio with
             out := 0x0000_00F0#32, outSnapped := 0x0000_00F0#32 } } }
     let sQ (k : Nat) := runTrace s0 (gpioPulseEvents 0 (k + 1))
     (sQ 0).shared.gpio.padOut = 0x0000_00F5#32 ∧
     (sQ 1).shared.gpio.padOut = 0x0000_00F0#32 ∧
     (sQ 2).shared.gpio.padOut = 0x0000_00F5#32 ∧
     (sQ 3).shared.gpio.padOut = 0x0000_00F0#32 ∧
     (sQ 3).quantumEpoch.get 0 = 4 ∧
     (sQ 3).shared.gpio.dir = 0x0000_0005#32) ∧
    -- 2. 2-core FIFO affine stream witness (`[2, 5, 10] |-> [13, 22, 37]`)
    (let sInit := runTrace BioSystem.init
       [ .host (.loadImem 0 0#10 fifoPipeCore0Words)
       , .host (.loadImem 1 0#10 fifoPipeCore1Words)
       , .host (.setCoreCtrl 0b0011#4 0b0011#4) ]
     let c0 := { sInit.cores.get 0 with
       regs := ((sInit.cores.get 0).regs.set .a1 3#32).set .a2 7#32 }
     let c1 := { sInit.cores.get 1 with
       regs := (sInit.cores.get 1).regs.set .a1 0#32 }
     let s0 : BioSystem := { sInit with cores := (sInit.cores.set 0 c0).set 1 c1 }
     ∃ s',
       FifoPipelineStream [2#32, 5#32, 10#32] [13#32, 22#32, 37#32] s0 s' ∧
       (s'.shared.fifos.get 0).entries = [] ∧
       (s'.shared.fifos.get 1).entries = [] ∧
       (s'.shared.fifos.get 2).entries = []) ∧
    -- 3. Cross-core event handshake witness (`0xCAFE_BABE`, event bit 7, 5 blocked polls)
    (let sF := runTrace eventSyncWitnessS0 (eventSyncHandshakeEvs 2 3)
     (sF.cores.get 1).regs.get .a0 = 0xCAFE_BABE#32 ∧
     ((sF.cores.get 1).regs.get .a2).getLsbD 7 = true ∧
     sF.shared.eventBits = 0x00_0001#24 ∧
     (sF.shared.fifos.get 0).entries = []) ∧
    -- 4. BDMA filter allowed + disallowed mem/peri (E11) + unmapped DECERR witness
    (let sAllow := runTrace (bdmaWitnessS0 0x6001_0004#32 0x1122_3344#32)
       [.coreStep 0, .coreStep 0]
     let sDenyM := runTrace (bdmaWitnessS0 0x6002_0000#32 0xDEAD_BEEF#32)
       [.coreStep 0, .coreStep 0]
     let sDenyP := runTrace (bdmaWitnessS0 0x4002_0000#32 0xFEED_FACE#32)
       [.coreStep 0, .coreStep 0]
     let sUnmap := runTrace (bdmaWitnessS0 0x2000_0000#32 0xBAD0_C0DE#32)
       [.coreStep 0, .coreStep 0]
     sAllow.shared.extMem.readWord ((0x6001_0004#32).extractLsb' 2 30) = 0x1122_3344#32 ∧
     (sAllow.cores.get 0).regs.get .a2 = 0x1122_3344#32 ∧
     sDenyM.shared.extMem.readWord ((0x6002_0000#32).extractLsb' 2 30) = 0x5555_AAAA#32 ∧
     sDenyM.shared.extMem.readWord ((0x6000_0F00#32).extractLsb' 2 30) = 0xDEAD_BEEF#32 ∧
     sDenyP.shared.extMem.readWord ((0x4002_0000#32).extractLsb' 2 30) = 0xAAAA_5555#32 ∧
     sDenyP.shared.extMem.readWord ((0x4000_0F00#32).extractLsb' 2 30) = 0xFEED_FACE#32 ∧
     sUnmap.shared.extMem.readWord ((0x6002_0000#32).extractLsb' 2 30) = 0x5555_AAAA#32 ∧
     (sUnmap.cores.get 0).regs.get .a2 = 0#32) :=
  ⟨gpioPulseProg_nonvacuous_witness,
   fifoPipeline_nonvacuous_witness,
   eventSyncProg_nonvacuous_witness,
   bdmaFilterProg_nonvacuous_witness⟩

/-! ## Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.bio_l5_programs_all_wellFormed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bio_l5_programs_all_wellFormed

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.bio_l5_programs_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bio_l5_programs_nonvacuous

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs
