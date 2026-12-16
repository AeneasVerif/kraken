/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xConcreteWitness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObsBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessAddMulB
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceEq
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceNeq
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPre0
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPre1
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemEq0
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemEq1
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemNeq0
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemNeq1
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon
meta import Lean

/-!
# Concrete Live-Bao1x Two-Secret Equal-Cycle Constant-Time Execution Witnesses
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtConcreteWitness`)

100% Kraken-free & compiler-free (`0` `Kraken.*` imports, `0` `LeanQbe.T.IL` imports, `0`
`import all`, strictly `<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
kernel-checked live hardware non-vacuity and constant-time witnesses directly on Baochip-1x
`Core.qVexRiscvCore` (`4,625` FF) coupled with `CacheRams16` and `Bao1xBusEnvState`
(`VexCoreBusStep`):

1. **`bao1x_core_ct_addMul32_two_secret_witness` (`addMul32Bytes`, 68 B / 17 instrs, 41 cycles):**
   - Run A `(6, 7, 0) → a0 = 42#32` vs Run B `(13, 19, 5) → a0 = 252#32`,
   - Both execute validly on live `VexCoreBusStep` in **exact 41 cycles**, with `42#32 ≠ 252#32`
     and **bit-for-bit identical `coreTimingTrace` across all 41 cycles `0..40`**.
2. **`bao1x_core_ct_memequal32_two_secret_witness` (`ctMemEqual32Bytes`, 408 B / 102 instrs,
   242 cycles):**
   - Run Eq `[0x12345678] == [0x12345678] → a0 = 1#32` vs Run Neq
     `[0x12345678] != [0xdeadbeef] → a0 = 0#32`,
   - Both execute validly on live `VexCoreBusStep` in **exact 242 cycles**, with `1#32 ≠ 0#32`
     and **bit-for-bit identical `coreTimingTrace` across all 242 cycles `0..241`**.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

public theorem addMulA_cycle_all (t : Nat) (ht : t < addMulCycles) :
    CtCycleStep addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace addMulRa t :=
  addMulA_cycle_all_shared t ht

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

public section

/-! ## 1. Benchmark 1: `addMul32` Two-Secret Equal-Cycle Witness (41 Cycles) -/

private def obsIdleLit (wbF : BitVec 1) (wbP : BitVec 32) : CoreTimingObs :=
  CoreTimingObs.mk 0#1 0#32 5#3 0#1 0#32 0#8 0#3 0#1 0#4 0#1 0#1 0#32 0#8 0#3 1#1 1#1 wbF wbP

private def obsWrLit (awA : BitVec 32) (wbF : BitVec 1) (wbP : BitVec 32) : CoreTimingObs :=
  CoreTimingObs.mk 0#1 0#32 5#3 1#1 awA 0#8 2#3 1#1 0xf#4 1#1 0#1 0#32 0#8 0#3 1#1 1#1 wbF wbP

private theorem obsEq_of_lit {s1 s2 : CpuAclkState.interp} {o1 o2 : VexCoreOut.interp}
    (lit : CoreTimingObs)
    (h1 : coreTimingObsOfCoreOut s1 o1 = lit)
    (h2 : coreTimingObsOfCoreOut s2 o2 = lit) :
    coreTimingObsOfCoreOut s1 o1 = coreTimingObsOfCoreOut s2 o2 :=
  h1.trans h2.symm

end

meta section
open Lean Meta Elab Tactic

private def addMulObsMeta : Array (Nat × Nat × Nat) := #[
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0x60000000), (0, 0, 0x60000000), (0, 1, 0x60000000),
  (0, 1, 0x60000004), (0x60001ff4, 1, 0x60000008), (0x60001fe0, 1, 0x6000000c),
  (0x60001fe4, 1, 0x60000010), (0x60001fe8, 1, 0x60000014), (0, 1, 0x60000018),
  (0, 0, 0x6000001c), (0, 0, 0x6000001c), (0, 1, 0x6000001c), (0, 0, 0x60000020),
  (0, 0, 0x60000020), (0, 1, 0x60000020), (0x60001fec, 0, 0x60000024), (0, 0, 0x60000028),
  (0, 0, 0x6000002c), (0, 0, 0x6000002c), (0, 0, 0x60000024), (0, 0, 0x60000024),
  (0, 1, 0x60000024), (0, 1, 0x60000028), (0, 0, 0x6000002c), (0, 0, 0x6000002c),
  (0, 1, 0x6000002c), (0, 1, 0x60000030), (0x60001ff0, 0, 0x60000034), (0, 0, 0x60000038),
  (0, 0, 0x6000003c), (0, 0, 0x60000040), (0, 0, 0x60000034), (0, 0, 0x60000034),
  (0, 1, 0x60000034), (0, 1, 0x60000038), (0, 1, 0x6000003c), (0, 0, 0x60000040),
  (0, 1, 0x60000040)]

private def ctMemSuffixObsMeta : Array (Nat × Nat × Nat) := #[
  (0, 0, 0x60000118), (0, 1, 0x60000118), (0, 1, 0x6000011c), (0, 0, 0x60000120),
  (0, 0, 0x60000120), (0, 1, 0x60000120), (0, 0, 0x60000124), (0, 1, 0x60000124),
  (0, 1, 0x60000128), (0, 0, 0x6000012c), (0, 0, 0x6000012c), (0, 1, 0x6000012c),
  (0, 0, 0x60000130), (0, 1, 0x60000130), (0, 1, 0x60000134), (0, 0, 0x60000138),
  (0, 0, 0x60000138), (0, 1, 0x60000138), (0, 0, 0x6000013c), (0, 1, 0x6000013c),
  (0, 1, 0x60000140), (0x60001fd8, 1, 0x60000144), (0, 0, 0x60000148), (0, 0, 0x6000014c),
  (0, 0, 0x6000014c), (0, 0, 0x6000014c), (0, 0, 0x60000148), (0, 1, 0x60000148),
  (0, 0, 0x6000014c), (0, 0, 0x6000014c), (0, 1, 0x6000014c), (0, 1, 0x60000150),
  (0x60001fdc, 1, 0x60000154), (0, 0, 0x60000158), (0, 0, 0x6000015c), (0, 0, 0x6000015c),
  (0, 0, 0x6000015c), (0, 0, 0x60000158), (0, 1, 0x60000158), (0, 0, 0x6000015c),
  (0, 0, 0x6000015c), (0, 1, 0x6000015c), (0, 1, 0x60000160), (0x60001fe0, 1, 0x60000164),
  (0, 1, 0x60000168), (0, 0, 0x6000016c), (0, 1, 0x6000016c), (0, 1, 0x60000170),
  (0x60001fe4, 0, 0x60000174), (0, 0, 0x60000178), (0, 0, 0x60000178), (0, 0, 0x60000178),
  (0, 0, 0x60000174), (0, 1, 0x60000174), (0, 0, 0x60000178), (0, 0, 0x60000178),
  (0, 1, 0x60000178), (0x60001fe8, 1, 0x6000017c), (0, 0, 0x60000180), (0, 0, 0x60000180),
  (0, 1, 0x60000180), (0x60001fec, 1, 0x60000184), (0, 0, 0x60000188), (0, 0, 0x60000188),
  (0, 1, 0x60000188), (0x60001fb4, 1, 0x6000018c), (0, 0, 0x60000190), (0, 0, 0x60000190),
  (0, 1, 0x60000190), (0x60001fb8, 1, 0x60000194), (0, 0, 0x60000048), (0, 1, 0x60000048),
  (0, 1, 0x6000004c), (0, 0, 0x60000050), (0, 0, 0x60000050), (0, 1, 0x60000050),
  (0, 1, 0x60000054), (0x60001fbc, 0, 0x60000058), (0, 0, 0x6000005c), (0, 0, 0x6000005c),
  (0, 0, 0x6000005c), (0, 0, 0x60000058), (0, 1, 0x60000058), (0, 0, 0x6000005c),
  (0, 0, 0x6000005c), (0, 1, 0x6000005c), (0, 1, 0x60000060), (0, 1, 0x60000064),
  (0, 0, 0x60000068), (0, 1, 0x60000068), (0, 1, 0x6000006c), (0, 1, 0x60000070),
  (0x60001fc0, 0, 0x60000074), (0, 0, 0x60000078), (0, 0, 0x6000007c), (0, 0, 0x60000080),
  (0, 0, 0x60000074), (0, 1, 0x60000074), (0, 1, 0x60000078), (0, 1, 0x6000007c),
  (0, 1, 0x60000080), (0, 1, 0x60000084), (0, 1, 0x60000088), (0, 1, 0x6000008c),
  (0, 1, 0x60000090), (0x60001fc4, 0, 0x60000094), (0, 0, 0x60000098), (0, 0, 0x6000009c),
  (0, 0, 0x600000a0), (0, 0, 0x60000094), (0, 0, 0x60000094), (0, 1, 0x60000094),
  (0, 1, 0x60000098), (0, 1, 0x6000009c), (0, 0, 0x600000a0), (0, 1, 0x600000a0)]

private def mkBvExpr (w n : Nat) : Lean.Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)

private def mkObsLitExpr (entry : Nat × Nat × Nat) : Lean.Expr :=
  let (awA, wbF, wbP) := entry
  if awA == 0 then
    mkApp2 (mkConst ``obsIdleLit) (mkBvExpr 1 wbF) (mkBvExpr 32 wbP)
  else
    mkApp3 (mkConst ``obsWrLit) (mkBvExpr 32 awA) (mkBvExpr 1 wbF) (mkBvExpr 32 wbP)

elab "ct_obs_fast_trace" : tactic => withMainContext do
  let mvar ← getMainGoal
  let gTy := (← instantiateMVars (← mvar.getType)).consumeMData
  let some (α, lhs0, rhs0) := gTy.eq?
    | throwError "ct_obs_fast_trace: expected Eq goal, got {gTy}"
  let lhs := lhs0.consumeMData
  let rhs := rhs0.consumeMData
  let la := lhs.getAppArgs
  let ra := rhs.getAppArgs
  let .app cpu1 tExpr := la[0]!.consumeMData | throwError "expected cpu1 t"
  let .app out1 _ := la[1]!.consumeMData | throwError "expected out1 t"
  let .app cpu2 _ := ra[0]!.consumeMData | throwError "expected cpu2 t"
  let .app out2 _ := ra[1]!.consumeMData | throwError "expected out2 t"
  let mut loFound : Option (FVarId × Nat) := none
  let mut hiFound : Option (FVarId × Nat) := none
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let lty := (← instantiateMVars ldecl.type).consumeMData
    if lty.isAppOfArity ``LE.le 4 then
      let args := lty.getAppArgs
      if (← isDefEq args[3]! tExpr) then
        if let some lo ← getNatValue? (← whnf args[2]!) then
          loFound := some (ldecl.fvarId, lo)
    else if lty.isAppOfArity ``LT.lt 4 then
      let args := lty.getAppArgs
      if (← isDefEq args[2]! tExpr) then
        if let some hi ← getNatValue? (← whnf args[3]!) then
          hiFound := some (ldecl.fvarId, hi)
  let some (hloFVar, lo) := loFound | throwError "missing lo ≤ t"
  let some (hhiFVar, hi) := hiFound | throwError "missing t < hi"
  let table := if lo == 0 then addMulObsMeta else ctMemSuffixObsMeta
  let u ← getLevel α
  let baseName := (← Term.getDeclName?).getD `ctObsFast
  let obsL := mkConst ``coreTimingObsOfCoreOut
  let predLam ← withLocalDeclD `t (mkConst ``Nat) fun tv => do
    let l := mkApp2 obsL (mkApp cpu1 tv) (mkApp out1 tv)
    let r := mkApp2 obsL (mkApp cpu2 tv) (mkApp out2 tv)
    mkLambdaFVars #[tv] (mkApp3 (mkConst ``Eq [u]) α l r)
  let mut stepNames : Array Name := #[]
  for t in [lo:hi] do
    let tLit := mkNatLit t
    let s1 := mkApp cpu1 tLit
    let o1 := mkApp out1 tLit
    let s2 := mkApp cpu2 tLit
    let o2 := mkApp out2 tLit
    let l := mkApp2 obsL s1 o1
    let r := mkApp2 obsL s2 o2
    let litExpr := mkObsLitExpr table[t - lo]!
    let stepTy := mkApp3 (mkConst ``Eq [u]) α l r
    let rfl1 := mkApp2 (mkConst ``Eq.refl [u]) α l
    let rfl2 := mkApp2 (mkConst ``Eq.refl [u]) α r
    let stepVal := mkAppN (mkConst ``obsEq_of_lit) #[s1, s2, o1, o2, litExpr, rfl1, rfl2]
    let auxName := mkPrivateName (← getEnv) (baseName ++ Name.mkSimple s!"obs_{t}")
    withCurrHeartbeats do
      withoutExporting <| addDecl <| .thmDecl {
        name := auxName, levelParams := [], type := stepTy, value := stepVal
      }
    stepNames := stepNames.push auxName
  let mut acc := mkApp2 (mkConst ``ctRange_nil) predLam (mkNatLit hi)
  for off in [:stepNames.size] do
    let idx := stepNames.size - 1 - off
    acc := mkAppN (mkConst ``ctRange_cons)
      #[predLam, mkNatLit (lo + idx), mkNatLit hi, mkConst stepNames[idx]!, acc]
  mvar.assign (mkAppN acc #[tExpr, mkFVar hloFVar, mkFVar hhiFVar])

end

public section

private theorem addMul_obs_eq_range (t : Nat) (hlo : 0 ≤ t) (hhi : t < addMulCycles) :
    coreTimingObsOfCoreOut (addMulCpuTrace t) (addMulAOutTrace t) =
    coreTimingObsOfCoreOut (addMulBCpuTrace t) (addMulBOutTrace t) := by
  ct_obs_fast_trace

private theorem addMul_obs_eq_pointwise (t : Nat) (ht : t < addMulCycles) :
    coreTimingObsOfCoreOut (addMulCpuTrace t) (addMulAOutTrace t) =
    coreTimingObsOfCoreOut (addMulBCpuTrace t) (addMulBOutTrace t) :=
  addMul_obs_eq_range t (Nat.zero_le t) ht

/-- **Live Bao1x Two-Secret Equal-Cycle Constant-Time Witness (`addMul32`, 41 Cycles):**
Proves that Run A `(a, b, c) = (6, 7, 0) → a0 = 42#32` and Run B `(13, 19, 5) → a0 = 252#32`
both execute validly on live 3-clock-domain `VexCoreBusStep`
(`Core.qVexRiscvCore ⊗ CacheRams16 ⊗ Bao1xBusEnvState`) in **exact 41 cycles**, producing
distinct secret outputs (`42#32 ≠ 252#32`) with **bit-for-bit identical `coreTimingTrace` across
all 41 clock cycles `0..40`**. -/
theorem bao1x_core_ct_addMul32_two_secret_witness :
    let vsA := ctVexStateTrace addMulCore0 addMulRamTrace addMulEnvTrace
    let vsB := ctVexStateTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace
    let outsA := ctVexOutTrace addMulCore0 addMulRamTrace addMulEnvTrace
    let outsB := ctVexOutTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace
    let obsTraceA := coreTimingTrace (fun t => qget((vsA t).1 .cpuAclk)) outsA addMulCycles
    let obsTraceB := coreTimingTrace (fun t => qget((vsB t).1 .cpuAclk)) outsB addMulCycles
    -- Clean initial states
    coreInvConcrete.holds (qget((vsA 0).1 .cpuAclk), (vsA 0).2) ∧
    coreInvConcrete.holds (qget((vsB 0).1 .cpuAclk), (vsB 0).2) ∧
    PhysMemHasBytes (addMulEnvTrace 0).extMem addMulBaseAddr addMul32Bytes ∧
    PhysMemHasBytes (addMulBEnvTrace 0).extMem addMulBaseAddr addMul32Bytes ∧
    absPc qget((vsA 0).1 .cpuAclk) = addMulBaseAddr ∧
    absPc qget((vsB 0).1 .cpuAclk) = addMulBaseAddr ∧
    absReg qget((vsA 0).1 .cpuAclk) regA0 = 6#32 ∧
    absReg qget((vsA 0).1 .cpuAclk) regA1 = 7#32 ∧
    absReg qget((vsA 0).1 .cpuAclk) regA2 = 0#32 ∧
    absReg qget((vsB 0).1 .cpuAclk) regA0 = 13#32 ∧
    absReg qget((vsB 0).1 .cpuAclk) regA1 = 19#32 ∧
    absReg qget((vsB 0).1 .cpuAclk) regA2 = 5#32 ∧
    -- Live 41-cycle VexCoreBusStep traces + DebugAclkIdle + non-early return
    (∀ t ≤ addMulCycles, DebugAclkIdle qget((vsA t).1 .debugAclk)) ∧
    (∀ t ≤ addMulCycles, DebugAclkIdle qget((vsB t).1 .debugAclk)) ∧
    (∀ t < addMulCycles,
      VexCoreBusStep (vsA t) (addMulEnvTrace t) addMulBaseVexIn
        (vsA (t + 1)) (addMulEnvTrace (t + 1)) ∧
      VexCoreBusStep (vsB t) (addMulBEnvTrace t) addMulBaseVexIn
        (vsB (t + 1)) (addMulBEnvTrace (t + 1)) ∧
      absPc qget((vsA t).1 .cpuAclk) ≠ addMulRa ∧
      absPc qget((vsB t).1 .cpuAclk) ≠ addMulRa) ∧
    -- Exact equal-cycle return at cycle 41 with distinct outputs
    absPc qget((vsA addMulCycles).1 .cpuAclk) = addMulRa ∧
    absPc qget((vsB addMulCycles).1 .cpuAclk) = addMulRa ∧
    absReg qget((vsA addMulCycles).1 .cpuAclk) regA0 = 42#32 ∧
    absReg qget((vsB addMulCycles).1 .cpuAclk) regA0 = 252#32 ∧
    absReg qget((vsA addMulCycles).1 .cpuAclk) regA0 ≠
      absReg qget((vsB addMulCycles).1 .cpuAclk) regA0 ∧
    absReg qget((vsA addMulCycles).1 .cpuAclk) regSp = addMulSp0 ∧
    absReg qget((vsB addMulCycles).1 .cpuAclk) regSp = addMulSp0 ∧
    absReg qget((vsA addMulCycles).1 .cpuAclk) regZero = 0#32 ∧
    absReg qget((vsB addMulCycles).1 .cpuAclk) regZero = 0#32 ∧
    (∀ r ∈ calleeSavedRegs,
      absReg qget((vsA addMulCycles).1 .cpuAclk) r = absReg qget((vsA 0).1 .cpuAclk) r ∧
      absReg qget((vsB addMulCycles).1 .cpuAclk) r = absReg qget((vsB 0).1 .cpuAclk) r) ∧
    (addMulEnvTrace addMulCycles).extMem.readWord32 0x6000_1ff0#32 = 42#32 ∧
    (addMulBEnvTrace addMulCycles).extMem.readWord32 0x6000_1ff0#32 = 252#32 ∧
    PhysMemHasBytes (addMulEnvTrace addMulCycles).extMem addMulBaseAddr addMul32Bytes ∧
    PhysMemHasBytes (addMulBEnvTrace addMulCycles).extMem addMulBaseAddr addMul32Bytes ∧
    -- Bit-for-bit identical physical CoreTimingObs trace across all 41 cycles
    obsTraceA = obsTraceB ∧
    obsTraceA.length = addMulCycles := by
  have hW := bao1x_core_exec_addMul32_witness
  have hCpuA0 : addMulCpuTrace 0 = qget(addMulCore0.cpuAclk) := hW.1
  have hRamA0 : addMulRamTrace 0 = addMulRams0 := hW.2.1
  have hRunA := vexCoreBusRun_of_cpuTrace addMulCore0 addMulCpuTrace addMulRamTrace
    addMulEnvTrace addMulAOutTrace addMulRa addMulCycles hCpuA0
    debugAclkQuiescentZero_default jtagTckQuiescent_default addMulA_cycle_all
  have hRunB := vexCoreBusRun_of_cpuTrace addMulBCore0 addMulBCpuTrace addMulBRamTrace
    addMulBEnvTrace addMulBOutTrace addMulRa addMulCycles addMulBCpuTrace_0_eq
    debugAclkQuiescentZero_default jtagTckQuiescent_default addMulB_cycle_all
  have hFinB := addMulB_final_regs
  have hRegsB0 := mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 13#32 19#32 5#32
  have hCpuA41 : qget((ctVexStateTrace addMulCore0 addMulRamTrace addMulEnvTrace
      addMulCycles).1 .cpuAclk) = addMulCpuTrace addMulCycles :=
    (hRunA.1 addMulCycles (Nat.le_refl _)).1
  have hCpuB41 : qget((ctVexStateTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace
      addMulCycles).1 .cpuAclk) = addMulBCpuTrace addMulCycles :=
    (hRunB.1 addMulCycles (Nat.le_refl _)).1
  have hCpuA0v : qget((ctVexStateTrace addMulCore0 addMulRamTrace addMulEnvTrace 0).1 .cpuAclk) =
      addMulCpuTrace 0 := (hRunA.1 0 (Nat.zero_le _)).1
  have hCpuB0v :
      qget((ctVexStateTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace 0).1 .cpuAclk) =
      addMulBCpuTrace 0 := (hRunB.1 0 (Nat.zero_le _)).1
  have hA0A : absReg (addMulCpuTrace addMulCycles) regA0 = 42#32 :=
    hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hObsEq :
      coreTimingTrace
        (fun t => qget((ctVexStateTrace addMulCore0 addMulRamTrace addMulEnvTrace t).1 .cpuAclk))
        (ctVexOutTrace addMulCore0 addMulRamTrace addMulEnvTrace) addMulCycles =
      coreTimingTrace
        (fun t =>
          qget((ctVexStateTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace t).1 .cpuAclk))
        (ctVexOutTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace) addMulCycles := by
    rw [hRunA.2.2.2.2.2, hRunB.2.2.2.2.2]
    exact coreTimingTrace_eq_of_pointwise addMulCpuTrace addMulBCpuTrace
      addMulAOutTrace addMulBOutTrace addMulCycles addMul_obs_eq_pointwise
  refine ⟨?_, ?_, mkCodeMem_hasBytes addMulBaseAddr addMul32Bytes (by decide),
    mkCodeMem_hasBytes addMulBaseAddr addMul32Bytes (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun t ht => (hRunA.1 t ht).2, fun t ht => (hRunB.1 t ht).2, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, addMulB_final_extMem_result,
    hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, addMulB_final_extMem_hasBytes,
    hObsEq, ?_⟩
  · change coreInvConcrete.holds (qget(addMulCore0.cpuAclk), addMulRamTrace 0)
    rw [hRamA0]
    exact mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32
      (by decide) addMulBaseAddr addMul32Bytes addMulCodeMem addMulStackLines
  · change coreInvConcrete.holds (qget(addMulBCore0.cpuAclk), addMulBRamTrace 0)
    rw [addMulBRamTrace_0_eq]
    exact mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0 13#32 19#32 5#32
      (by decide) addMulBaseAddr addMul32Bytes addMulCodeMem addMulStackLines
  · exact mkCleanCoreState_absPc addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32
  · exact mkCleanCoreState_absPc addMulBaseAddr addMulRa addMulSp0 13#32 19#32 5#32
  · exact (mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32).2.2.2.1
  · exact (mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32).2.2.2.2.1
  · exact (mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32).2.2.2.2.2.1
  · exact hRegsB0.2.2.2.1
  · exact hRegsB0.2.2.2.2.1
  · exact hRegsB0.2.2.2.2.2.1
  · intro t ht
    exact ⟨hRunA.2.2.1 t ht, hRunB.2.2.1 t ht, hRunA.2.2.2.2.1 t ht, hRunB.2.2.2.2.1 t ht⟩
  · rw [hCpuA41]; exact hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hCpuB41]; exact hFinB.1
  · rw [hCpuA41]; exact hA0A
  · rw [hCpuB41]; exact hFinB.2.1
  · rw [hCpuA41, hCpuB41, hA0A, hFinB.2.1]; decide
  · rw [hCpuA41]; exact hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hCpuB41]; exact hFinB.2.2.1
  · rw [hCpuA41]; exact hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hCpuB41]; exact hFinB.2.2.2.1
  · intro r hr
    rw [hCpuA41, hCpuA0v, hCpuB41, hCpuB0v]
    refine ⟨hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr, ?_⟩
    have hB0 : absReg qget(addMulBCore0.cpuAclk) r = 0#32 := hRegsB0.2.2.2.2.2.2 r hr
    rw [addMulBCpuTrace_0_eq, hB0]; exact hFinB.2.2.2.2 r hr
  · simp [coreTimingTrace]

/-! ## 2. Benchmark 2: `ctMemEqual32(1)` Two-Secret Equal-Cycle Witness (242 Cycles) -/

private theorem ctMemEq_cycle_all (t : Nat) (ht : t < ctMemCycles) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq addMulRa t := by
  by_cases h1 : t < 63
  · exact (ctMemPre0_all t (Nat.zero_le t) h1).1
  · by_cases h2 : t < 126
    · exact (ctMemPre1_all t (by omega) h2).1
    · by_cases h3 : t < 184
      · exact ctMemEq0_all t (by omega) h3
      · exact ctMemEq1_all t (by omega) ht

private theorem ctMemNeq_cycle_all (t : Nat) (ht : t < ctMemCycles) :
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq addMulRa t := by
  by_cases h1 : t < 63
  · exact (ctMemPre0_all t (Nat.zero_le t) h1).2
  · by_cases h2 : t < 126
    · exact (ctMemPre1_all t (by omega) h2).2
    · by_cases h3 : t < 184
      · exact ctMemNeq0_all t (by omega) h3
      · exact ctMemNeq1_all t (by omega) ht

private theorem ctMem_obs_eq_prefix (t : Nat) (ht : t < ctMemDivCycle) :
    coreTimingObsOfCoreOut (ctMemCpuTraceEq t) (ctMemOutTraceEq t) =
    coreTimingObsOfCoreOut (ctMemCpuTraceNeq t) (ctMemOutTraceNeq t) := by
  have ht1 : t < 127 := Nat.lt_trans ht (by decide)
  simp only [ctMemCpuTraceEq, ctMemCpuTraceNeq, ctMemCpuPackedEq, ctMemCpuPackedNeq,
    ctMemOutTraceEq, ctMemOutTraceNeq, ctMemOutPackedEq, ctMemOutPackedNeq,
    show t < 126 from ht, ht1, ↓reduceIte]

private theorem ctMem_obs_eq_suffix (t : Nat) (hlo : 126 ≤ t) (hhi : t < ctMemCycles) :
    coreTimingObsOfCoreOut (ctMemCpuTraceEq t) (ctMemOutTraceEq t) =
    coreTimingObsOfCoreOut (ctMemCpuTraceNeq t) (ctMemOutTraceNeq t) := by
  ct_obs_fast_trace

private theorem ctMem_obs_eq_pointwise (t : Nat) (ht : t < ctMemCycles) :
    coreTimingObsOfCoreOut (ctMemCpuTraceEq t) (ctMemOutTraceEq t) =
    coreTimingObsOfCoreOut (ctMemCpuTraceNeq t) (ctMemOutTraceNeq t) := by
  by_cases hpre : t < ctMemDivCycle
  · exact ctMem_obs_eq_prefix t hpre
  · exact ctMem_obs_eq_suffix t (Nat.le_of_not_lt hpre) ht

/-- **Live Bao1x Two-Secret Equal-Cycle Constant-Time Witness (`ctMemEqual32(1)`, 242 Cycles):**
Proves that Run Eq (`xs = [0x12345678#32], ys = [0x12345678#32] → a0 = 1#32`) and Run Neq
(`xs = [0x12345678#32], ys = [0xdeadbeef#32] → a0 = 0#32`) both execute the compiled 408-byte
RV32IM binary `ctMemEqual32Bytes` validly on live 3-clock-domain `VexCoreBusStep`
(`Core.qVexRiscvCore ⊗ CacheRams16 ⊗ Bao1xBusEnvState`) in the **exact same 242 clock cycles**,
producing distinct outputs (`1#32 ≠ 0#32`) with **bit-for-bit identical `coreTimingTrace` across
all 242 clock cycles `0..241`**. -/
theorem bao1x_core_ct_memequal32_two_secret_witness :
    let vsEq := ctVexStateTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq
    let vsNeq := ctVexStateTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq
    let outsEq := ctVexOutTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq
    let outsNeq := ctVexOutTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq
    let obsTraceEq := coreTimingTrace (fun t => qget((vsEq t).1 .cpuAclk)) outsEq ctMemCycles
    let obsTraceNeq := coreTimingTrace (fun t => qget((vsNeq t).1 .cpuAclk)) outsNeq ctMemCycles
    -- Clean initial states & secret input arrays
    coreInvConcrete.holds (qget((vsEq 0).1 .cpuAclk), (vsEq 0).2) ∧
    coreInvConcrete.holds (qget((vsNeq 0).1 .cpuAclk), (vsNeq 0).2) ∧
    PhysMemHasBytes (ctMemEnvTraceEq 0).extMem addMulBaseAddr ctMemEqual32Bytes ∧
    PhysMemHasBytes (ctMemEnvTraceNeq 0).extMem addMulBaseAddr ctMemEqual32Bytes ∧
    PhysMemHasWords32 (ctMemEnvTraceEq 0).extMem ctMemXPtr [ctMemWordX] ∧
    PhysMemHasWords32 (ctMemEnvTraceEq 0).extMem ctMemYPtr [ctMemWordYEq] ∧
    PhysMemHasWords32 (ctMemEnvTraceNeq 0).extMem ctMemXPtr [ctMemWordX] ∧
    PhysMemHasWords32 (ctMemEnvTraceNeq 0).extMem ctMemYPtr [ctMemWordYNeq] ∧
    absPc qget((vsEq 0).1 .cpuAclk) = addMulBaseAddr ∧
    absReg qget((vsEq 0).1 .cpuAclk) regA0 = ctMemXPtr ∧
    absReg qget((vsEq 0).1 .cpuAclk) regA1 = ctMemYPtr ∧
    absReg qget((vsEq 0).1 .cpuAclk) regA2 = ctMemN ∧
    -- Live 242-cycle VexCoreBusStep traces + DebugAclkIdle + non-early return
    (∀ t ≤ ctMemCycles, DebugAclkIdle qget((vsEq t).1 .debugAclk)) ∧
    (∀ t ≤ ctMemCycles, DebugAclkIdle qget((vsNeq t).1 .debugAclk)) ∧
    (∀ t < ctMemCycles,
      VexCoreBusStep (vsEq t) (ctMemEnvTraceEq t) addMulBaseVexIn
        (vsEq (t + 1)) (ctMemEnvTraceEq (t + 1)) ∧
      VexCoreBusStep (vsNeq t) (ctMemEnvTraceNeq t) addMulBaseVexIn
        (vsNeq (t + 1)) (ctMemEnvTraceNeq (t + 1)) ∧
      absPc qget((vsEq t).1 .cpuAclk) ≠ addMulRa ∧
      absPc qget((vsNeq t).1 .cpuAclk) ≠ addMulRa) ∧
    -- Exact equal-cycle return at cycle 242 with distinct outputs
    absPc qget((vsEq ctMemCycles).1 .cpuAclk) = addMulRa ∧
    absPc qget((vsNeq ctMemCycles).1 .cpuAclk) = addMulRa ∧
    absReg qget((vsEq ctMemCycles).1 .cpuAclk) regA0 = 1#32 ∧
    absReg qget((vsNeq ctMemCycles).1 .cpuAclk) regA0 = 0#32 ∧
    absReg qget((vsEq ctMemCycles).1 .cpuAclk) regA0 ≠
      absReg qget((vsNeq ctMemCycles).1 .cpuAclk) regA0 ∧
    absReg qget((vsEq ctMemCycles).1 .cpuAclk) regSp = addMulSp0 ∧
    absReg qget((vsNeq ctMemCycles).1 .cpuAclk) regSp = addMulSp0 ∧
    absReg qget((vsEq ctMemCycles).1 .cpuAclk) regZero = 0#32 ∧
    absReg qget((vsNeq ctMemCycles).1 .cpuAclk) regZero = 0#32 ∧
    (∀ r ∈ calleeSavedRegs,
      absReg qget((vsEq ctMemCycles).1 .cpuAclk) r = absReg qget((vsEq 0).1 .cpuAclk) r ∧
      absReg qget((vsNeq ctMemCycles).1 .cpuAclk) r = absReg qget((vsNeq 0).1 .cpuAclk) r) ∧
    PhysMemHasBytes (ctMemEnvTraceEq ctMemCycles).extMem addMulBaseAddr ctMemEqual32Bytes ∧
    PhysMemHasBytes (ctMemEnvTraceNeq ctMemCycles).extMem addMulBaseAddr ctMemEqual32Bytes ∧
    PhysMemHasWords32 (ctMemEnvTraceEq ctMemCycles).extMem ctMemXPtr [ctMemWordX] ∧
    PhysMemHasWords32 (ctMemEnvTraceEq ctMemCycles).extMem ctMemYPtr [ctMemWordYEq] ∧
    PhysMemHasWords32 (ctMemEnvTraceNeq ctMemCycles).extMem ctMemXPtr [ctMemWordX] ∧
    PhysMemHasWords32 (ctMemEnvTraceNeq ctMemCycles).extMem ctMemYPtr [ctMemWordYNeq] ∧
    -- Bit-for-bit identical physical CoreTimingObs trace across all 242 cycles
    obsTraceEq = obsTraceNeq ∧
    obsTraceEq.length = ctMemCycles := by
  have hRunEq := vexCoreBusRun_of_cpuTrace ctMemCore0 ctMemCpuTraceEq ctMemRamTraceEq
    ctMemEnvTraceEq ctMemOutTraceEq addMulRa ctMemCycles ctMemCpuTraceEq_0_eq
    debugAclkQuiescentZero_default jtagTckQuiescent_default ctMemEq_cycle_all
  have hRunNeq := vexCoreBusRun_of_cpuTrace ctMemCore0 ctMemCpuTraceNeq ctMemRamTraceNeq
    ctMemEnvTraceNeq ctMemOutTraceNeq addMulRa ctMemCycles ctMemCpuTraceNeq_0_eq
    debugAclkQuiescentZero_default jtagTckQuiescent_default ctMemNeq_cycle_all
  have hFinEq := ctMemEq_final_regs
  have hFinNeq := ctMemNeq_final_regs
  have hRegs0 := mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 ctMemXPtr ctMemYPtr ctMemN
  have hCpuEqF : qget((ctVexStateTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq
      ctMemCycles).1 .cpuAclk) = ctMemCpuTraceEq ctMemCycles :=
    (hRunEq.1 ctMemCycles (Nat.le_refl _)).1
  have hCpuNeqF : qget((ctVexStateTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq
      ctMemCycles).1 .cpuAclk) = ctMemCpuTraceNeq ctMemCycles :=
    (hRunNeq.1 ctMemCycles (Nat.le_refl _)).1
  have hObsEq :
      coreTimingTrace
        (fun t => qget((ctVexStateTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq t).1 .cpuAclk))
        (ctVexOutTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq) ctMemCycles =
      coreTimingTrace
        (fun t =>
          qget((ctVexStateTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq t).1 .cpuAclk))
        (ctVexOutTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq) ctMemCycles := by
    rw [hRunEq.2.2.2.2.2, hRunNeq.2.2.2.2.2]
    exact coreTimingTrace_eq_of_pointwise ctMemCpuTraceEq ctMemCpuTraceNeq
      ctMemOutTraceEq ctMemOutTraceNeq ctMemCycles ctMem_obs_eq_pointwise
  refine ⟨?_, ?_, ctMemExtMemEq0_hasBytes, ctMemExtMemNeq0_hasBytes,
    ctMemExtMemEq0_hasWordsX, ctMemExtMemEq0_hasWordsY,
    ctMemExtMemNeq0_hasWordsX, ctMemExtMemNeq0_hasWordsY,
    mkCleanCoreState_absPc addMulBaseAddr addMulRa addMulSp0 ctMemXPtr ctMemYPtr ctMemN,
    hRegs0.2.2.2.1, hRegs0.2.2.2.2.1, hRegs0.2.2.2.2.2.1,
    fun t ht => (hRunEq.1 t ht).2, fun t ht => (hRunNeq.1 t ht).2, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ctMemEq_final_extMem_hasBytes, ctMemNeq_final_extMem_hasBytes,
    ctMemEq_final_extMem_hasWordsX, ctMemEq_final_extMem_hasWordsY,
    ctMemNeq_final_extMem_hasWordsX, ctMemNeq_final_extMem_hasWordsY,
    hObsEq, ?_⟩
  · change coreInvConcrete.holds (qget(ctMemCore0.cpuAclk), ctMemRamTraceEq 0)
    rw [ctMemRamTraceEq_0_eq]
    exact mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0
      ctMemXPtr ctMemYPtr ctMemN (by decide)
      addMulBaseAddr ctMemEqual32Bytes ctMemExtMemEq0 ctMemDataLines
  · change coreInvConcrete.holds (qget(ctMemCore0.cpuAclk), ctMemRamTraceNeq 0)
    rw [ctMemRamTraceNeq_0_eq]
    exact mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0
      ctMemXPtr ctMemYPtr ctMemN (by decide)
      addMulBaseAddr ctMemEqual32Bytes ctMemExtMemNeq0 ctMemDataLines
  · intro t ht
    exact ⟨hRunEq.2.2.1 t ht, hRunNeq.2.2.1 t ht, hRunEq.2.2.2.2.1 t ht, hRunNeq.2.2.2.2.1 t ht⟩
  · rw [hCpuEqF]; exact hFinEq.1
  · rw [hCpuNeqF]; exact hFinNeq.1
  · rw [hCpuEqF]; exact hFinEq.2.1
  · rw [hCpuNeqF]; exact hFinNeq.2.1
  · rw [hCpuEqF, hCpuNeqF, hFinEq.2.1, hFinNeq.2.1]; decide
  · rw [hCpuEqF]; exact hFinEq.2.2.1
  · rw [hCpuNeqF]; exact hFinNeq.2.2.1
  · rw [hCpuEqF]; exact hFinEq.2.2.2.1
  · rw [hCpuNeqF]; exact hFinNeq.2.2.2.1
  · intro r hr
    rw [hCpuEqF, hCpuNeqF]
    have h0 : absReg qget(ctMemCore0.cpuAclk) r = 0#32 := hRegs0.2.2.2.2.2.2 r hr
    exact ⟨(hFinEq.2.2.2.2 r hr).trans h0.symm, (hFinNeq.2.2.2.2 r hr).trans h0.symm⟩
  · simp [coreTimingTrace]

end

/-! ## 3. Compile-Time TCB-Firewall & Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info: TCB_FIREWALL_OK: 2 exported theorems audited, 0 forbidden transitive type dependencies -/
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  let roots : List Lean.Name :=
    [ ``bao1x_core_ct_addMul32_two_secret_witness
    , ``bao1x_core_ct_memequal32_two_secret_witness ]
  let forbidden : List String :=
    [ "Kraken."
    , "LeanQbe.T.IL"
    , "LeanQbe.T.Flat"
    , "LeanQbe.T.WP"
    , "LeanQbe.T.Ops"
    , "LeanQbe.T.CT"
    , "LeanQbe.T.Rv32.Compile"
    , "LeanQbe.T.Rv32.Assemble"
    , "LeanQbe.T.Rv32.OracleRv32im"
    , "LeanQbe.T.Rv32.Examples.CompiledBytes"
    , "LeanQbe.T.Rv32.Examples.CtMemEqual32Bytes" ]
  let mut visited : Lean.NameSet := {}
  let mut queue : List Lean.Name := []
  for r in roots do
    let some ci := env.find? r | throwError "missing exported theorem {r}"
    for c in ci.type.getUsedConstants do
      if !visited.contains c then
        visited := visited.insert c
        queue := c :: queue
  let mut violations : List String := []
  while !queue.isEmpty do
    let c :: rest := queue | break
    queue := rest
    let s := c.toString
    let modStr : String :=
      match env.getModuleIdxFor? c with
      | some idx => (env.header.moduleNames[idx.toNat]!).toString
      | none => ""
    let isForbidden (name : String) : Bool :=
      forbidden.any fun p =>
        if p == "LeanQbe.T.Rv32.Examples.CompiledBytes" ||
           p == "LeanQbe.T.Rv32.Examples.CtMemEqual32Bytes" then
          name == p || name.startsWith (p ++ ".")
        else
          name.startsWith p
    if isForbidden s then
      violations := s :: violations
    if !modStr.isEmpty && isForbidden modStr then
      violations := s!"{s} (from {modStr})" :: violations
    if let some ci := env.find? c then
      for d in ci.type.getUsedConstants do
        if !visited.contains d then
          visited := visited.insert d
          queue := d :: queue
      if let some v := ci.value? then
        for d in v.getUsedConstants do
          if !visited.contains d then
            visited := visited.insert d
            queue := d :: queue
  if !violations.isEmpty then
    throwError "TCB_FIREWALL_VIOLATION: {violations}"
  Lean.logInfo (s!"TCB_FIREWALL_OK: {roots.length} exported theorems audited, " ++
    "0 forbidden transitive type dependencies")

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1x_core_ct_addMul32_two_secret_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1x_core_ct_addMul32_two_secret_witness

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1x_core_ct_memequal32_two_secret_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1x_core_ct_memequal32_two_secret_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
