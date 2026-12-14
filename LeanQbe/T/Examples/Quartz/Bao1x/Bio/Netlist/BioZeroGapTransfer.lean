/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Baochip-1x BIO Tier-0 L2↔L6 Silicon-Certificate Transfer Seam (`BioZeroGapTransfer`)

Pure Tier-0 (`<= std3`, `0` `LeanQbeAttest`/`MetaM`/custom axioms, built in CI on every PR)
seam module formally connecting Layer-2 `BioZeroGapCore.BioZeroGapCert` (`projBioOut : BitVec 1297`
under `BioFunctionalPins`) to Layer-6 `TopSiliconTransfer.siliconStep_inherits_top_props`
(`BioSiliconStepEquiv` with `BioBdmaOut.qtype.pack`):

1. **`bioZeroGapCert_to_stepEquiv`**: type-checks and proves that `BioZeroGapCert`'s third
   conjunct (`QSeqSiliconStepEquiv qBioBdmaSiliconWrap BioFunctionalPins projBioOut ...`) matches
   `TopSiliconTransfer.BioSiliconStepEquiv BioFunctionalPins BioBdmaOut.qtype.pack` directly in
   Tier-0 CI (closing R2 M3 / R3 M2).
2. **`BioSiliconTopProps`**: explicit, source-readable `abbrev` for the six-property transfer
   conclusion of `TopSiliconTransfer.siliconStep_inherits_top_props` under `BioFunctionalPins`,
   eliminating machine-inferred `Classical.choose` types in `BioLiveWholeBlock` (closing R1 M5,
   R2 M3, R5 Minor-1).
3. **`bioZeroGapCert_inherits_all_top_props`** & **`bioZeroGapCert_inherits_top_props`**: direct
   Tier-0 bridges from `(hBij, BioZeroGapCert)` into Track R-B's complete named 11-property bundle
   `TopSiliconTransfer.BioSiliconAllTopProps` (every lifted `TopDatasheetLift` and `TopImemLoadLift`
   theorem with zero `Classical.choose`) and the 6-clause compatibility alias `BioSiliconTopProps`.
4. **`bioZeroGapCert_self_seam_check`**: constructive active-clock non-vacuity witness
   instantiating `BioFunctionalPins` (`BioClockTicks.allActive`, `reset_n = 1#1`),
   `projBioOut = BioBdmaOut.qtype.pack`, `BioSiliconStepEquiv`, `BioSiliconTopProps`, and
   `BioSiliconAllTopProps` on bit-packed `qBioBdmaSiliconWrap` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapTransfer

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

public section

/-- Explicit Tier-0 seam proof that `BioZeroGapCore.projBioOut` and `BioBdmaOut.qtype.pack`
unify on the exact `1,297`-bit output width (`<= std3`). -/
theorem bioOut_size_eq_1297 : BioBdmaOut.qtype.size = 1297 := by decide

/-- Extract `TopSiliconTransfer.BioSiliconStepEquiv` directly from `BioZeroGapCert` in Tier-0
CI (`<= std3`, verifying definitional unification of `projBioOut` with `BioBdmaOut.qtype.pack`
and `1297` with `BioBdmaOut.qtype.size`). -/
theorem bioZeroGapCert_to_stepEquiv
    {nlBs vspWitBs : List UInt8}
    {w : ElabAigWire} {poMap : Array Nat} {hFlopSz : w.nFlop = BioBdmaState.qtype.size}
    {encodePhysPi : BioBdmaSiliconWrapIn.qtype.interp → Bits w.nPi}
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {invBit : Fin BioBdmaState.qtype.size → Bool}
    (hCert : BioZeroGapCert nlBs vspWitBs w poMap hFlopSz encodePhysPi rmap invBit) :
    BioSiliconStepEquiv BioFunctionalPins BioBdmaOut.qtype.pack
      (siliconStepOfElabWire w poMap hFlopSz encodePhysPi) rmap invBit :=
  hCert.2.2.1

/-- Explicit, source-readable six-property silicon transfer conclusion under `BioFunctionalPins`
(matching `TopSiliconTransfer.siliconStep_inherits_top_props` verbatim, with zero `Classical.choose`
in downstream theorem signatures):
1. Multi-cycle BDMA protected-region exclusion (`axim` + `bridge_cut`),
2. Multi-cycle closed-loop enabled-core IMEM host-APB integrity across `4 × bioram1kx32`,
3. `sfr_cfginfo` (`0x10000408`) APB readback,
4. Alias-page APB readback equivalence,
5. Silicon IRQ semantics (including `irq_agg_q[0]` truncation),
6. All-disabled-core FIFO state hold. -/
abbrev BioSiliconTopProps
    (siliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                   BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size)
    (rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size)
    (invBit : Fin BioBdmaState.qtype.size → Bool)
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap) : Prop :=
  let unpackSt := unpackBioSiliconState hBij invBit
  let unpackOut := BioBdmaOut.qtype.unpack
  let imemCmdOfPo : BitVec BioBdmaOut.qtype.size →
      (QType.array Bioram1kx32Cmd.qtype 4).interp :=
    fun po => bioOutImemCmd (unpackOut po)
  (∀ (a0 : BitVec BioBdmaState.qtype.size) (tr : Nat → BioBdmaIn.qtype.interp)
      (Protected : BitVec 32 → Prop) (t : Nat),
    (∀ i ≤ t, BioFunctionalPins (0#1, tr i, ())) →
    let st := unpackSt (bioSiliconStateAt siliconStep a0 (fun i => (0#1, tr i, ())) t)
    let ms := bioStateMainSfr st
    let out := unpackOut (bioSiliconOutAt siliconStep a0 (fun i => (0#1, tr i, ())) t)
    let axim := bioOutAximAxil out
    let br := bioOutBridgeCutRec out
    ms.coreFifo.config.extractLsb' 7 1 = 0#1 →
    (∀ a, InAnyRange a (memFilterCfgOfState ms) → ¬ Protected a) →
    ¬ Protected ms.dmaFilter.memGutter →
    (∀ a, (a &&& 0xfffffffc#32) = (ms.dmaFilter.periGutter &&& 0xfffffffc#32) →
      ¬ Protected a) →
    ¬ Protected axim.aw.addr ∧ ¬ Protected axim.ar.addr ∧
    ¬ Protected br.awaddr ∧ ¬ Protected br.araddr) ∧
  (∀ (j : Fin 4) (a1 a2 : BitVec BioBdmaState.qtype.size) (rams : BioRams4)
      (tr1 tr2 : Nat → BioBdmaClosedLoopIn) (k : Nat),
    (∀ t r, t < k → BioFunctionalPins (feedBioRams4Wrap r (tr1 t))) →
    (∀ t r, t < k → BioFunctionalPins (feedBioRams4Wrap r (tr2 t))) →
    BioBdmaChipEqExceptHostImemApb j (unpackSt a1) (unpackSt a2) →
    (∀ t < k, BioBdmaClosedLoopInEqExceptImemApb j (tr1 t) (tr2 t)) →
    (∀ t < k,
      (bioStatePerCoreGlue
        (unpackSt (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a1, rams) tr1 t).1) j).en_sync
        = 1#1) →
    (∀ t ≤ k,
      (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a1, rams) tr1 t).2 =
        (runBioSiliconClosedLoop siliconStep imemCmdOfPo (a2, rams) tr2 t).2) ∧
    (∀ t < k,
      BioBdmaOutEqExceptImemPrdata
        (unpackOut (outBioSiliconClosedLoop siliconStep imemCmdOfPo (a1, rams) tr1 t))
        (unpackOut (outBioSiliconClosedLoop siliconStep imemCmdOfPo (a2, rams) tr2 t)))) ∧
  (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
    BioFunctionalPins (0#1, inp, ()) →
    qget(inp.func.apbs.psel) = 1#1 → qget(inp.func.apbs.paddr) = 0x004#12 →
    qget(inp.func.apbs.penable) = 1#1 → qget(inp.func.apbs.pwrite) = 0#1 →
    bioOutApbx (unpackOut (siliconStep a (0#1, inp, ())).2) = (0x10000408#32, 1#1, 0#1, ())) ∧
  (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp)
      (p : Fin 4) (addr : BitVec 12),
    BioFunctionalPins (0#1, inp, ()) →
    (addr = BitVec.ofNat 12 addrFlevel ∨
     addr = BitVec.ofNat 12 (addrAliasRxf p.1) ∨
     addr = BitVec.ofNat 12 addrEventStatus) →
    ApbSlaveIn.ofQ qget(inp.func.apbs) = apbReadAccessRec addr →
    ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) p.val) =
      apbReadAccessRec addr →
    let out := unpackOut (siliconStep a (0#1, inp, ())).2
    bioOutApbxFifo out p = ApbSlaveOut.ofQ (bioOutApbx out)) ∧
  (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp),
    BioFunctionalPins (0#1, inp, ()) →
    let res := siliconStep a (0#1, inp, ())
    let st := unpackSt a
    let ms := bioStateMainSfr st
    let ev := bioStateAggEvents st
    let irq0 := bioStateIrqGlue st
    let next := bioStateIrqGlue (unpackSt res.1)
    let a0 := (ms.qdivIoIrq.irqmask.getD 0#32 0 &&& ev) != 0#32
    let a1 := (ms.qdivIoIrq.irqmask.getD 0#32 1 &&& ev) != 0#32
    let a2 := (ms.qdivIoIrq.irqmask.getD 0#32 2 &&& ev) != 0#32
    let a3 := (ms.qdivIoIrq.irqmask.getD 0#32 3 &&& ev) != 0#32
    let prev0 := irq0.irq_agg_q.getLsbD 0
    let ed := ms.qdivIoIrq.irqEdge
    bioOutIrq (unpackOut res.2) = irq0.irq ∧
    (qget(inp.ticks.tick_pclk) = 1#1 → qget(inp.func.reset_n) = 1#1 →
      next.irq_agg_q = BitVec.ofBool a0 ∧
      next.irq.getLsbD 0 = (if ed.getLsbD 0 then a0 && !prev0 else a0) ∧
      next.irq.getLsbD 1 = (if ed.getLsbD 1 then a1 && !prev0 else a1) ∧
      next.irq.getLsbD 2 = (if ed.getLsbD 2 then a2 && !prev0 else a2) ∧
      next.irq.getLsbD 3 = (if ed.getLsbD 3 then a3 && !prev0 else a3)) ∧
    (qget(inp.func.reset_n) = 0#1 → next.irq = 0#4)) ∧
  (∀ (a : BitVec BioBdmaState.qtype.size) (inp : BioBdmaIn.qtype.interp) (k : Fin 4),
    BioFunctionalPins (0#1, inp, ()) →
    (∀ j : Fin 4, (bioStatePerCoreGlue (unpackSt a) j).en_sync = 0#1) →
    BioHostFifoCdcQuiescent (bioStateCdcL2pBank (unpackSt a)) →
    qget(inp.func.reset_n) = 1#1 →
    bioStateARestart (unpackSt a) = 0#4 →
    RegFifoInv (bioStateFifo (unpackSt a) k) →
    let next := unpackSt (siliconStep a (0#1, inp, ())).1
    RegFifoInv (bioStateFifo next k) ∧
    absQueue (bioStateFifo next k) = absQueue (bioStateFifo (unpackSt a) k))

/-- **Tier-0 Complete 11-Property L2↔L6 Certificate Transfer Theorem
(`bioZeroGapCert_inherits_all_top_props`, `<= std3`):**
Transfers EVERY lifted `TopDatasheetLift` and `TopImemLoadLift` theorem (`BioSiliconAllTopProps`,
named 11-field bundle with zero `Classical.choose`) directly onto any `siliconStepOfElabWire`
certified by `BioZeroGapCert` with bijective `rmap` (`hBij`), verified in Tier-0 CI on every PR. -/
theorem bioZeroGapCert_inherits_all_top_props
    {nlBs vspWitBs : List UInt8}
    {w : ElabAigWire} {poMap : Array Nat} {hFlopSz : w.nFlop = BioBdmaState.qtype.size}
    {encodePhysPi : BioBdmaSiliconWrapIn.qtype.interp → Bits w.nPi}
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {invBit : Fin BioBdmaState.qtype.size → Bool}
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (hCert : BioZeroGapCert nlBs vspWitBs w poMap hFlopSz encodePhysPi rmap invBit) :
    BioSiliconAllTopProps BioFunctionalPins
      (siliconStepOfElabWire w poMap hFlopSz encodePhysPi) hBij invBit :=
  siliconStep_inherits_all_top_props hBij (bioZeroGapCert_to_stepEquiv hCert)

/-- **Tier-0 L2↔L6 Certificate Transfer Theorem (`bioZeroGapCert_inherits_top_props`, `<= std3`):**
Compatibility 6-clause transfer corollary (`BioSiliconTopProps`) onto any `siliconStepOfElabWire`
certified by `BioZeroGapCert` with bijective `rmap` (`hBij`), verified in Tier-0 CI on every PR. -/
theorem bioZeroGapCert_inherits_top_props
    {nlBs vspWitBs : List UInt8}
    {w : ElabAigWire} {poMap : Array Nat} {hFlopSz : w.nFlop = BioBdmaState.qtype.size}
    {encodePhysPi : BioBdmaSiliconWrapIn.qtype.interp → Bits w.nPi}
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {invBit : Fin BioBdmaState.qtype.size → Bool}
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (hCert : BioZeroGapCert nlBs vspWitBs w poMap hFlopSz encodePhysPi rmap invBit) :
    BioSiliconTopProps (siliconStepOfElabWire w poMap hFlopSz encodePhysPi) rmap invBit hBij :=
  siliconStep_inherits_top_props hBij (bioZeroGapCert_to_stepEquiv hCert)

/-- Constructive active-clock Tier-0 non-vacuity check instantiating `BioFunctionalPins`
(`BioClockTicks.allActive`, `reset_n = 1#1`), `projBioOut`, `BioSiliconStepEquiv`,
`BioSiliconTopProps`, and `BioSiliconAllTopProps` on bit-packed `qBioBdmaSiliconWrap`
(`<= std3`). -/
theorem bioZeroGapCert_self_seam_check :
    let stepSelf : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
        BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size :=
      fun a wInp =>
        let r := qBioBdmaSiliconWrap.stepFn (BioBdmaState.qtype.unpack a) wInp
        (BioBdmaState.qtype.pack r.1, projBioOut r.2)
    let hBijId : BijectiveRMap BioBdmaState.qtype.size id :=
      ⟨id, fun _ => rfl, fun _ => rfl⟩
    (∃ inp : BioBdmaSiliconWrapIn.qtype.interp, BioFunctionalPins inp ∧
      qget(inp.inner.ticks) = BioClockTicks.allActive ∧
      qget(inp.inner.func.reset_n) = 1#1) ∧
    BioSiliconStepEquiv BioFunctionalPins BioBdmaOut.qtype.pack stepSelf id (fun _ => false) ∧
    BioSiliconTopProps stepSelf id (fun _ => false) hBijId ∧
    BioSiliconAllTopProps BioFunctionalPins stepSelf hBijId (fun _ => false) := by
  let stepSelf : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
      BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size :=
    fun a wInp =>
      let r := qBioBdmaSiliconWrap.stepFn (BioBdmaState.qtype.unpack a) wInp
      (BioBdmaState.qtype.pack r.1, projBioOut r.2)
  let hBijId : BijectiveRMap BioBdmaState.qtype.size id :=
    ⟨id, fun _ => rfl, fun _ => rfl⟩
  let activeInp : BioBdmaSiliconWrapIn.qtype.interp :=
    feedBioRams4Wrap BioRams4.zero
      (mkTopWitnessClosedIn BioClockTicks.allActive apbIdleRec apbIdleRec apbIdleRec)
  have hActive : BioFunctionalPins activeInp ∧
      qget(activeInp.inner.ticks) = BioClockTicks.allActive ∧
      qget(activeInp.inner.func.reset_n) = 1#1 :=
    ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  have hId : ∀ v : BitVec BioBdmaState.qtype.size, applyRMap id (fun _ => false) v = v :=
    fun v => BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [applyRMap, id, getLsbD_bvOfFn _ i hi, Bool.xor_false]
  have hStep : BioSiliconStepEquiv BioFunctionalPins BioBdmaOut.qtype.pack
      stepSelf id (fun _ => false) := by
    intro q a wInp _ hRel
    have hEqA : a = BioBdmaState.qtype.pack q := by
      dsimp only [StatesRelated] at hRel
      rw [hId] at hRel
      exact hRel
    subst hEqA
    dsimp only [stepSelf, projBioOut, StatesRelated]
    rw [QType.unpack_pack, hId]
    exact ⟨rfl, rfl⟩
  exact ⟨⟨activeInp, hActive⟩, hStep, siliconStep_inherits_top_props hBijId hStep,
    siliconStep_inherits_all_top_props hBijId hStep⟩

#assert_std3 bioOut_size_eq_1297
#assert_std3 bioZeroGapCert_to_stepEquiv
#assert_std3 bioZeroGapCert_inherits_all_top_props
#assert_std3 bioZeroGapCert_inherits_top_props
#assert_std3 bioZeroGapCert_self_seam_check

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapTransfer
