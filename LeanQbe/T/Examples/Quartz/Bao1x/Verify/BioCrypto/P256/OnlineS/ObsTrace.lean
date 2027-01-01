/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System

/-!
# Zero-Kraken-TCB BIO Side-Channel Observation Trace & Per-Core Fairness (`OnlineS.ObsTrace`)

Pure `BioIsa`-level definitions (ZERO `Kraken.RISCV.*` / `Kraken.Effects` imports):
1. `BioObsStep`: per-step observation recording `(pc, memAccess, status)` — instruction PC,
   exact RV32IMC load/store effective address `(isStore, effAddr, byteWidth)`, and step status
   (`.stepped` / `.blocked reason` / `.trapped`).
2. `bioCoreObsTrace` & `bioSysObsTrace`: chronological observation traces over `BioIsa.stepCore`
   and `BioIsa.stepSystem`.
3. `CoreFair` & `core0StepsTaken`: per-core scheduler fairness (`∀ n, ∃ j ≥ n, ∃ clk,
   evs j = .coreStep cid clk`) and exact Core-0 step counter for real countdown-rank liveness.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-- Zero-Kraken-TCB single-step side-channel observation on `BioIsa`:
records the fetched PC, any data-memory load/store effective address `(isStore, effAddr, bytes)`,
and the exact `Option StepStatus` (`some .stepped` / `some (.blocked reason)` / `some .trapped`
when this core is scheduled, `none` on other cores/non-step events). -/
structure BioObsStep where
  pc : BitVec 32
  memAccess : Option (Bool × BitVec 32 × Nat)
  status : Option StepStatus
  deriving DecidableEq, Repr

/-- Read a 5-bit RV32E+scratch GPR (`x0..x15`, `x26`, `x27`) from `BioCoreState`. -/
def bioGprVal (c : BioCoreState) (r : BitVec 5) : BitVec 32 :=
  match r.toNat with
  | 1 => c.regs.X1   | 2 => c.regs.X2   | 3 => c.regs.X3   | 4 => c.regs.X4
  | 5 => c.regs.X5   | 6 => c.regs.X6   | 7 => c.regs.X7   | 8 => c.regs.X8
  | 9 => c.regs.X9   | 10 => c.regs.X10 | 11 => c.regs.X11 | 12 => c.regs.X12
  | 13 => c.regs.X13 | 14 => c.regs.X14 | 15 => c.regs.X15
  | 26 => c.gpioMask | 27 => c.eventMask
  | _ => 0#32

/-- Pure `BitVec` RV32IMC load/store address-spec decoder: returns
`some (isStore, baseReg, offset32, byteWidth)` for `LB/LH/LW/LBU/LHU/SB/SH/SW` and
`C.LW/C.SW/C.LWSP/C.SWSP`, and `none` for all non-memory instructions. Zero `Kraken` deps. -/
def decodeMemAccessSpec (lo16 : BitVec 16) (full32 : BitVec 32) :
    Option (Bool × BitVec 5 × BitVec 32 × Nat) :=
  let q := lo16.extractLsb' 0 2
  if q == 3#2 then
    let opc := full32.extractLsb' 0 7
    let f3 := full32.extractLsb' 12 3
    let rs1 := full32.extractLsb' 15 5
    if opc == 0b0000011#7 then
      let imm := (full32.extractLsb' 20 12).signExtend 32
      if f3 == 0#3 || f3 == 4#3 then some (false, rs1, imm, 1)
      else if f3 == 1#3 || f3 == 5#3 then some (false, rs1, imm, 2)
      else if f3 == 2#3 then some (false, rs1, imm, 4)
      else none
    else if opc == 0b0100011#7 then
      let imm12 : BitVec 12 := full32.extractLsb' 25 7 ++ full32.extractLsb' 7 5
      let imm := imm12.signExtend 32
      if f3 == 0#3 then some (true, rs1, imm, 1)
      else if f3 == 1#3 then some (true, rs1, imm, 2)
      else if f3 == 2#3 then some (true, rs1, imm, 4)
      else none
    else none
  else
    let f3 := lo16.extractLsb' 13 3
    if q == 0#2 && (f3 == 2#3 || f3 == 6#3) then
      let rs1 : BitVec 5 := 8#5 + (lo16.extractLsb' 7 3).zeroExtend 5
      let uimm : BitVec 32 :=
        ((lo16.extractLsb' 5 1).zeroExtend 32 <<< 6) |||
        ((lo16.extractLsb' 10 3).zeroExtend 32 <<< 3) |||
        ((lo16.extractLsb' 6 1).zeroExtend 32 <<< 2)
      some (f3 == 6#3, rs1, uimm, 4)
    else if q == 2#2 && f3 == 2#3 && lo16.extractLsb' 7 5 != 0#5 then
      let uimm : BitVec 32 :=
        ((lo16.extractLsb' 2 2).zeroExtend 32 <<< 6) |||
        ((lo16.extractLsb' 12 1).zeroExtend 32 <<< 5) |||
        ((lo16.extractLsb' 4 3).zeroExtend 32 <<< 2)
      some (false, 2#5, uimm, 4)
    else if q == 2#2 && f3 == 6#3 then
      let uimm : BitVec 32 :=
        ((lo16.extractLsb' 7 2).zeroExtend 32 <<< 6) |||
        ((lo16.extractLsb' 9 4).zeroExtend 32 <<< 2)
      some (true, 2#5, uimm, 4)
    else none

/-- Effective data-memory access `(isStore, effAddr, byteWidth)` issued by core `cid` at `(c, sh)`
(or `none` when trapped or executing a non-memory instruction). -/
def bioCoreMemAccess (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) :
    Option (Bool × BitVec 32 × Nat) :=
  if c.trapped then none
  else
    let pc32 := c.pc &&& ~~~1#32
    match decodeMemAccessSpec (bioFetchHalf cid sh pc32) (bioFetchWord32 cid sh pc32) with
    | none => none
    | some (isStore, rs1, imm, width) => some (isStore, bioGprVal c rs1 + imm, width)

/-- Single-step observation `(pc, memAccess, status)` on `BioIsa.stepCore`. -/
def bioCoreStepObs (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) : BioObsStep :=
  { pc := c.pc
  , memAccess := bioCoreMemAccess cid c sh
  , status := some (stepCore cid c sh env).2.2 }

/-- Full observation trace `(pc, memAccess, status)` along `bioCoreSteps`. -/
def bioCoreObsTrace (cid : CoreId) :
    BioCoreState → BioSharedState → List BioCoreEnv → List BioObsStep
  | _, _, [] => []
  | c, sh, e :: rest =>
    let (c', sh', st) := stepCore cid c sh e
    { pc := c.pc, memAccess := bioCoreMemAccess cid c sh, status := some st } ::
      bioCoreObsTrace cid c' sh' rest

/-- System-level per-core observation trace `(pc, memAccess, status)` along arbitrary `BioEvent`
interleavings on `BioSystem`. -/
def bioSysObsTrace (cid : CoreId) : BioSystem → List BioEvent → List BioObsStep
  | _, [] => []
  | sys, ev :: rest =>
    let (sys', st) := stepSystem sys ev
    let c := sys.cores.get cid
    let obs : BioObsStep :=
      { pc := c.pc
      , memAccess := bioCoreMemAccess cid c sys.shared
      , status := match ev with
          | .coreStep c' _ => if c' = cid then st else none
          | _ => none }
    obs :: bioSysObsTrace cid sys' rest

/-- Per-core scheduler fairness: core `cid` is scheduled infinitely often along `evs`. -/
def CoreFair (evs : Nat → BioEvent) (cid : CoreId) : Prop :=
  ∀ n, ∃ j ≥ n, ∃ clk, evs j = .coreStep cid clk

/-- Exact count of `.coreStep 0 _` events scheduled strictly before time `i`. -/
def core0StepsTaken (evs : Nat → BioEvent) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    core0StepsTaken evs i +
      match evs i with
      | .coreStep ⟨0, _⟩ _ => 1
      | _ => 0

theorem core0StepsTaken_mono (evs : Nat → BioEvent) {i j : Nat} (hij : i ≤ j) :
    core0StepsTaken evs i ≤ core0StepsTaken evs j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    dsimp only [core0StepsTaken]
    omega

theorem bioCoreMemAccess_eq_of_mem {cid : CoreId} {c : BioCoreState}
    {sh₁ sh₂ : BioSharedState}
    (hIm : sh₁.imems = sh₂.imems)
    (hFlt : sh₁.filter = sh₂.filter)
    (hExt : sh₁.extMem = sh₂.extMem) :
    bioCoreMemAccess cid c sh₁ = bioCoreMemAccess cid c sh₂ := by
  have hRw : ∀ a, bioReadWord32 cid sh₁ a = bioReadWord32 cid sh₂ a := fun a => by
    unfold bioReadWord32
    rw [hIm, hFlt, hExt]
  simp only [bioCoreMemAccess, bioFetchHalf, bioFetchWord32, bioReadHalf, hRw]

theorem bioCoreObsTrace_length (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es : List BioCoreEnv) :
    (bioCoreObsTrace cid c sh es).length = es.length := by
  induction es generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [bioCoreObsTrace, List.length_cons]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact congrArg Nat.succ (ih c' sh')

theorem bioSysObsTrace_append (cid : CoreId) (sys : BioSystem) (es₁ es₂ : List BioEvent) :
    bioSysObsTrace cid sys (es₁ ++ es₂) =
      bioSysObsTrace cid sys es₁ ++ bioSysObsTrace cid (runTrace sys es₁) es₂ := by
  induction es₁ generalizing sys with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, bioSysObsTrace, runTrace, List.foldl_cons]
    exact congrArg _ (ih (stepSystem sys ev).1)

/-- Convenience constructor for a `.stepped` `BioObsStep` at `pc` with optional memory access. -/
def mkStepObs (pc : BitVec 32) (ma : Option (Bool × BitVec 32 × Nat) := none) : BioObsStep :=
  { pc := pc, memAccess := ma, status := some .stepped }

/-- Fixed 5-step observation trace for the `_start` + `main` prologue (`0x0000..0x0cf0`). -/
def prologueObs : List BioObsStep :=
  [mkStepObs 0x0000#32, mkStepObs 0x0004#32, mkStepObs 0x0ce4#32,
   mkStepObs 0x0ce8#32, mkStepObs 0x0cec#32]

/-- Fixed 11-step observation trace for iteration `k` of `.Lpop_in`. -/
def popIterObs (k : Nat) : List BioObsStep :=
  [ mkStepObs 0x0cf0#32
  , mkStepObs 0x0cf4#32 (some (true, 0x0ed0#32 + BitVec.ofNat 32 (4 * (44 + k)), 4))
  , mkStepObs 0x0cf8#32
  , mkStepObs 0x0cfc#32 (some (true, 0x0ed0#32 + BitVec.ofNat 32 (4 * (36 + k)), 4))
  , mkStepObs 0x0d00#32
  , mkStepObs 0x0d04#32 (some (true, 0x0ed0#32 + BitVec.ofNat 32 (4 * k), 4))
  , mkStepObs 0x0d08#32
  , mkStepObs 0x0d0c#32 (some (true, 0x0ed0#32 + BitVec.ofNat 32 (4 * (52 + k)), 4))
  , mkStepObs 0x0d10#32, mkStepObs 0x0d14#32, mkStepObs 0x0d18#32 ]

/-- Fixed observation trace for `m` remaining `.Lpop_in` iterations starting at index `k`. -/
def popLoopObs : Nat → Nat → List BioObsStep
  | 0, _ => []
  | m + 1, k => popIterObs k ++ popLoopObs m (k + 1)

/-- Fixed 6-step observation trace for the epilogue pre-push span (`0x0d58..0x0d70`). -/
def epiloguePrePushObs : List BioObsStep :=
  [ mkStepObs 0x0d58#32 (some (false, 0x0ed0#32 + BitVec.ofNat 32 (4 * 72), 4))
  , mkStepObs 0x0d5c#32, mkStepObs 0x0d60#32, mkStepObs 0x0d64#32
  , mkStepObs 0x0d68#32, mkStepObs 0x0d6c#32 ]

/-- Fixed 5-step observation trace for iteration `k` of `.Lpush_s`. -/
def pushIterObs (k : Nat) : List BioObsStep :=
  [ mkStepObs 0x0d70#32 (some (false, 0x0ed0#32 + BitVec.ofNat 32 (4 * (36 + k)), 4))
  , mkStepObs 0x0d74#32, mkStepObs 0x0d78#32, mkStepObs 0x0d7c#32, mkStepObs 0x0d80#32 ]

/-- Fixed observation trace for `m` remaining `.Lpush_s` iterations starting at index `k`. -/
def pushLoopObs : Nat → Nat → List BioObsStep
  | 0, _ => []
  | m + 1, k => pushIterObs k ++ pushLoopObs m (k + 1)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
