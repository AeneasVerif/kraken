/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Baochip-1x Specialization of `SiliconMiterBridge`
  (`LeanQbe.T.Examples.Quartz.Bao1x.Netlist.SiliconMiterBao1x`)

Thin Baochip-1x specialization corollaries of the chip-agnostic Tier-0 master bridge
`LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge`:

- `baochip1x_siliconStepEquiv_of_zero_gap_posts` (`SiliconStepEquiv` + `ByteSpanNetlistSat`),
- `baochip1xSiliconCorrectness_of_zero_gap_posts` (`Baochip1xSiliconCorrectness` +
  `ByteSpanNetlistSat`, composing directly with `baochip1xSiliconCorrectness_of_siliconStepEquiv`).

Kept in `namespace LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge` so all downstream callers
and headline names remain unchanged while `Cec/Netlist/` stays 100% chip-agnostic.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec

public section

/-- **Baochip-1x Zero-Gap `SiliconStepEquiv` (`baochip1x_siliconStepEquiv_of_zero_gap_posts`,
`<= std3`):**
Directly discharges `Baochip1x.Verify.CorrectnessSpec.SiliconStepEquiv` for the concrete
`siliconStepOfElabWire w emap.poMap hFlopSz encodePhysPi` — with **ZERO unproved
`FrontEndLowering` hypothesis** — together with `ByteSpanNetlistSat nlBs w v`. -/
theorem baochip1x_siliconStepEquiv_of_zero_gap_posts
    {origBs elabBs emapBs vspWitBs nlBs wordWitBs : List UInt8}
    {origProb : CecProb} {w : ElabAigWire} {emap : ElabToMiterMap}
    (encodePhysPi : Baochip1xSiliconWrapIn.interp → Bits w.nPi)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool)
    (hOrig : parseCecProb origBs = some origProb)
    (hFlopSz : w.nFlop = Baochip1xState.size)
    (hConnPoEq : emap.nConnPo = 2319)
    (hLeft : ModWordLeftBundle qBaochip1xSiliconWrap origBs origProb 2319 wordWitBs)
    (hRight : ElabRightBundle nlBs elabBs origBs emapBs vspWitBs w emap)
    (hMiter : FullMiterNativeBundle origBs origProb)
    (hBound : BoundaryAlign SiliconFunctionalPins projSiliconOut origProb wordWitBs
      w emap encodePhysPi rmap invBit) :
    SiliconStepEquiv (siliconStepOfElabWire w emap.poMap hFlopSz encodePhysPi) rmap invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspWitBs = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlBs w v (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))) :=
  qSeqSiliconStepEquiv_of_zero_gap_posts qBaochip1xSiliconWrap SiliconFunctionalPins projSiliconOut
    encodePhysPi rmap invBit hOrig hFlopSz hConnPoEq hLeft hRight hMiter hBound

/-- **Master Zero-Gap Baochip-1x Auditor Theorem (`baochip1xSiliconCorrectness_of_zero_gap_posts`,
`<= std3`):**
Composes `baochip1x_siliconStepEquiv_of_zero_gap_posts` with
`baochip1xSiliconCorrectness_of_siliconStepEquiv` to deliver the complete
`Baochip1xSiliconCorrectness` certificate (Use Cases 1A/1B/1C, Use Case 2 `Rv32Trace` refinement,
Use Case 3 SHA-256 `SiliconArtifactRoot`, universal hyperproperty transfer) AND raw Verilog
`ByteSpanNetlistSat` on the concrete `siliconStepOfElabWire` — with **ZERO unproved
`FrontEndLowering` or `MulStage1` linkage hypotheses**! -/
theorem baochip1xSiliconCorrectness_of_zero_gap_posts
    {tcbProp : Prop}
    {origBs elabBs emapBs vspWitBs nlBs wordWitBs : List UInt8}
    {origProb : CecProb} {w : ElabAigWire} {emap : ElabToMiterMap}
    (encodePhysPi : Baochip1xSiliconWrapIn.interp → Bits w.nPi)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool)
    (hArtifacts : SiliconArtifactRoot tcbProp)
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (hOrig : parseCecProb origBs = some origProb)
    (hFlopSz : w.nFlop = Baochip1xState.size)
    (hConnPoEq : emap.nConnPo = 2319)
    (hLeft : ModWordLeftBundle qBaochip1xSiliconWrap origBs origProb 2319 wordWitBs)
    (hRight : ElabRightBundle nlBs elabBs origBs emapBs vspWitBs w emap)
    (hMiter : FullMiterNativeBundle origBs origProb)
    (hBound : BoundaryAlign SiliconFunctionalPins projSiliconOut origProb wordWitBs
      w emap encodePhysPi rmap invBit) :
    Baochip1xSiliconCorrectness tcbProp
      (siliconStepOfElabWire w emap.poMap hFlopSz encodePhysPi) rmap invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspWitBs = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlBs w v (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))) := by
  obtain ⟨hStep, hVsp⟩ := baochip1x_siliconStepEquiv_of_zero_gap_posts encodePhysPi rmap invBit
    hOrig hFlopSz hConnPoEq hLeft hRight hMiter hBound
  exact ⟨baochip1xSiliconCorrectness_of_siliconStepEquiv hArtifacts hBij hStep, hVsp⟩

#assert_std3 baochip1x_siliconStepEquiv_of_zero_gap_posts
#assert_std3 baochip1xSiliconCorrectness_of_zero_gap_posts

end

end LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
