/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.PureLeakCerts
import Kraken.RISCV.Regs

/-!
# Compositional `EcdhRun` Sequencing Kit (`Ecdh1Bio.RunKit`)

Unified compositional judgment `EcdhRun c₀ sh₀ ks₀ pcs obs P` threading `EcdhExec`,
`BioKrakenRelScratch`, `EcdhDmemDom`, `EcdhImemLoaded`, and non-FIFO shared state across
interleaved pure-Kraken blocks (`EcdhRun.of_pure`) and BIO FIFO steps (`EcdhRun.step_addFifo`,
`EcdhRun.step_pushFifo`), eliminating all `clks`-splitting boilerplate in `fe_mul`, `run_bc`,
and `_start`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-- Compositional execution judgment for any pure or BIO-FIFO-interleaved code segment on Core 0
of `p256_ecdh_1core` (clock-independent `pcs`, `obs`, and postcondition `P ks₁ sh₁`). -/
def EcdhRun (c₀ : BioCoreState) (sh₀ : BioSharedState) (_ks₀ : MachineState 32)
    (pcs : List (BitVec 32)) (obs : List BioObsStep)
    (P : MachineState 32 → BioSharedState → Prop) : Prop :=
  ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (ks₁ : MachineState 32) (ops : List BioIoOp),
    (∀ clks : List (BitVec 30), clks.length = pcs.length →
      EcdhExec c₀ sh₀ clks c₁ sh₁ ops pcs obs) ∧
    BioKrakenRelScratch 0 ecdhImg 0#32 c₁ sh₁ ks₁ ∧
    EcdhDmemDom ks₁.data.dmem ∧
    EcdhImemLoaded sh₁.imems ∧
    sh₁.gpio = sh₀.gpio ∧ sh₁.eventBits = sh₀.eventBits ∧
    sh₁.fifoEvents = sh₀.fifoEvents ∧ sh₁.filter = sh₀.filter ∧ sh₁.irqCfg = sh₀.irqCfg ∧
    P ks₁ sh₁

theorem EcdhRun.refl {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {P : MachineState 32 → BioSharedState → Prop}
    (hrel : BioKrakenRelScratch 0 ecdhImg 0#32 c sh ks)
    (hdom : EcdhDmemDom ks.data.dmem) (him : EcdhImemLoaded sh.imems)
    (hP : P ks sh) :
    EcdhRun c sh ks [] [] P :=
  ⟨c, sh, ks, [], fun clks hcl => by
      cases clks with
      | nil => exact EcdhExec.refl him
      | cons _ _ => simp at hcl,
    hrel, hdom, him, rfl, rfl, rfl, rfl, rfl, hP⟩

theorem EcdhRun.conseq {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {pcs : List (BitVec 32)} {obs : List BioObsStep}
    {P Q : MachineState 32 → BioSharedState → Prop}
    (h : EcdhRun c₀ sh₀ ks₀ pcs obs P) (himp : ∀ ks sh, P ks sh → Q ks sh) :
    EcdhRun c₀ sh₀ ks₀ pcs obs Q := by
  obtain ⟨c₁, sh₁, ks₁, ops, hex, hrel, hdom, him, hg, hev, hfe, hfl, hir, hP⟩ := h
  exact ⟨c₁, sh₁, ks₁, ops, hex, hrel, hdom, him, hg, hev, hfe, hfl, hir, himp ks₁ sh₁ hP⟩

theorem EcdhRun.trans {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {pcs₁ pcs₂ : List (BitVec 32)} {obs₁ obs₂ : List BioObsStep}
    {P Q : MachineState 32 → BioSharedState → Prop}
    (h₁ : EcdhRun c₀ sh₀ ks₀ pcs₁ obs₁ P)
    (h₂ : ∀ c₁ sh₁ ks₁,
      BioKrakenRelScratch 0 ecdhImg 0#32 c₁ sh₁ ks₁ →
      EcdhDmemDom ks₁.data.dmem → EcdhImemLoaded sh₁.imems →
      P ks₁ sh₁ → EcdhRun c₁ sh₁ ks₁ pcs₂ obs₂ Q) :
    EcdhRun c₀ sh₀ ks₀ (pcs₁ ++ pcs₂) (obs₁ ++ obs₂) Q := by
  obtain ⟨c₁, sh₁, ks₁, ops₁, hex₁, hrel₁, hdom₁, him₁, hg₁, hev₁, hfe₁, hfl₁, hir₁, hP⟩ := h₁
  obtain ⟨c₂, sh₂, ks₂, ops₂, hex₂, hrel₂, hdom₂, him₂, hg₂, hev₂, hfe₂, hfl₂, hir₂, hQ⟩ :=
    h₂ c₁ sh₁ ks₁ hrel₁ hdom₁ him₁ hP
  refine ⟨c₂, sh₂, ks₂, ops₁ ++ ops₂, fun clks hcl => ?_, hrel₂, hdom₂, him₂,
    hg₂.trans hg₁, hev₂.trans hev₁, hfe₂.trans hfe₁, hfl₂.trans hfl₁, hir₂.trans hir₁, hQ⟩
  have hsplit : clks = clks.take pcs₁.length ++ clks.drop pcs₁.length :=
    (List.take_append_drop pcs₁.length clks).symm
  rw [hsplit]
  have hl1 : (clks.take pcs₁.length).length = pcs₁.length := by
    rw [List.length_take, hcl, List.length_append]; omega
  have hl2 : (clks.drop pcs₁.length).length = pcs₂.length := by
    rw [List.length_drop, hcl, List.length_append]; omega
  exact (hex₁ _ hl1).trans (hex₂ _ hl2)

/-- Lift ANY pure-Kraken `Eventually (byteStepCT ...)` proof into `EcdhRun` (preserving all
4 BIO FIFOs identically). -/
theorem EcdhRun.of_pure {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {P : MachineState 32 → Prop} {L : LeakTrace 32}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hstartPc : isValidEcdhPc c₀.pc = true)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => P st.ms ∧ st.leak = [] ++ L) ⟨ks₀, []⟩)
    (hlok : EcdhPureLeakOk L)
    (hend : ∀ ks, P ks → isValidEcdhPc (ks.pc.toBitVec.setWidth 32) = true) :
    EcdhRun c₀ sh₀ ks₀ (fetchPcsOfLeak L) (obsTraceOfLeak L)
      (fun ks₁ sh₁ => P ks₁ ∧ sh₁.fifos = sh₀.fifos) := by
  obtain ⟨c₁, sh₁, ks₁, hex, hrel₁, hP, hdom₁, him₁, hfif, hg, hev', hfe, hfl, hir⟩ :=
    ecdhExec_of_eventually_pred hrel₀ him₀ hdom₀ hstartPc hev hlok hend
  exact ⟨c₁, sh₁, ks₁, [], hex, hrel₁, hdom₁, him₁, hg, hev', hfe, hfl, hir, ⟨hP, hfif⟩⟩

/-- Execute a single BIO FIFO pop/add instruction (`ADD rd, rs1, x(16+fid)`) inside `EcdhRun`. -/
theorem EcdhRun.step_addFifo {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {rd rs1 : Reg} {fid : FifoId} {sz : Nat} {d : DecodedBioInstr}
    {v : BitVec 32} {rest : List (BitVec 32)}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hv : isValidEcdhPc c₀.pc = true) (hne264 : c₀.pc.toNat ≠ 0x0264)
    (hdec : bioDecode (ecdhHalfAt c₀.pc) (ecdhWord32At c₀.pc) = some d)
    (hop : d.instr.op = .ADD rd rs1 (fifoReg fid)) (hsz : d.size = sz) (hsz24 : sz = 2 ∨ sz = 4)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true) (hrs1Sc : isRv32eScratchReg rs1 = true)
    (hFifo : (sh₀.fifos.get fid).entries = v :: rest)
    (hrdEq : d.rd = some rd) (hmask : bioFifoRdMask d = (1#4 : BitVec 4) <<< fid.val)
    (hnqD : bioQuantaRd d = false) (hneD : bioEventRd d = false)
    (hnextLt : c₀.pc.toNat + 4 < 3054) :
    let val : BitVec 32 := ks₀.data.regs.get rs1 + v
    let nextPc : BitVec 32 := c₀.pc + BitVec.ofNat 32 sz
    let sh' : BioSharedState :=
      { sh₀ with fifos := sh₀.fifos.set fid { entries := rest, lastRead := v } }
    let ks' : MachineState 32 :=
      ⟨{ ks₀.data with regs := ks₀.data.regs.set rd val }, Int64.ofBitVec (nextPc.zeroExtend 64)⟩
    EcdhRun c₀ sh₀ ks₀ [c₀.pc] [mkStepObs c₀.pc] (fun ks₁ sh₁ => ks₁ = ks' ∧ sh₁ = sh') := by
  dsimp only
  let val : BitVec 32 := ks₀.data.regs.get rs1 + v
  let nextPc : BitVec 32 := c₀.pc + BitVec.ofNat 32 sz
  let sh' : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set fid { entries := rest, lastRead := v } }
  let c' : BioCoreState := { (applyDeviceWrite c₀ sh' rd val).1 with pc := nextPc }
  let ks' : MachineState 32 :=
    ⟨{ ks₀.data with regs := ks₀.data.regs.set rd val }, Int64.ofBitVec (nextPc.zeroExtend 64)⟩
  have h0 := ecdhExec_step_addFifo (0#30) hrel₀ him₀ hv hne264 hdec hop hsz hsz24
    hrd0 hrdSc hrs1Sc hFifo hrdEq hmask hnqD hneD hnextLt
  refine ⟨c', sh', ks', [.fifoPop fid v], fun clks hcl => ?_, h0.2, hdom₀, him₀,
    rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  cases clks with
  | nil => simp at hcl
  | cons clk restC =>
    cases restC with
    | cons _ _ => simp at hcl
    | nil =>
      exact (ecdhExec_step_addFifo clk hrel₀ him₀ hv hne264 hdec hop hsz hsz24
        hrd0 hrdSc hrs1Sc hFifo hrdEq hmask hnqD hneD hnextLt).1

/-- Execute a single BIO FIFO push instruction (`mv x(16+fid), rs2`) inside `EcdhRun`. -/
theorem EcdhRun.step_pushFifo {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {fid : FifoId} {rs2 : Reg} {d : DecodedBioInstr}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hv : isValidEcdhPc c₀.pc = true) (hne264 : c₀.pc.toNat ≠ 0x0264)
    (hdec : bioDecode (ecdhHalfAt c₀.pc) (ecdhWord32At c₀.pc) = some d)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs2) (hsz : d.size = 2)
    (hrs2Sc : isRv32eScratchReg rs2 = true)
    (hw : (sh₀.fifos.get fid).entries.length < bioFifoDepth)
    (hrdEq : d.rd = some (fifoReg fid)) (hmask0 : bioFifoRdMask d = 0#4)
    (hcb : ∀ clk : BitVec 30, checkReadBlock c₀ sh₀ { quantum := false, clkCount := clk } d = none)
    (hnextLt : c₀.pc.toNat + 4 < 3054) :
    let v : BitVec 32 := ks₀.data.regs.get rs2
    let nextPc : BitVec 32 := c₀.pc + 2#32
    let f' : BioFifo := { (sh₀.fifos.get fid) with entries := (sh₀.fifos.get fid).entries ++ [v] }
    let sh' : BioSharedState := { sh₀ with fifos := sh₀.fifos.set fid f' }
    let ks' : MachineState 32 := ⟨ks₀.data, Int64.ofBitVec (nextPc.zeroExtend 64)⟩
    EcdhRun c₀ sh₀ ks₀ [c₀.pc] [mkStepObs c₀.pc] (fun ks₁ sh₁ => ks₁ = ks' ∧ sh₁ = sh') := by
  dsimp only
  let v : BitVec 32 := ks₀.data.regs.get rs2
  let nextPc : BitVec 32 := c₀.pc + 2#32
  let f' : BioFifo := { (sh₀.fifos.get fid) with entries := (sh₀.fifos.get fid).entries ++ [v] }
  let sh' : BioSharedState := { sh₀ with fifos := sh₀.fifos.set fid f' }
  let c' : BioCoreState := { c₀ with pc := nextPc }
  let ks' : MachineState 32 := ⟨ks₀.data, Int64.ofBitVec (nextPc.zeroExtend 64)⟩
  have h0 := ecdhExec_step_pushFifo (0#30) hrel₀ him₀ hv hne264 hdec hop hsz hrs2Sc hw
    hrdEq hmask0 (hcb 0#30) hnextLt
  refine ⟨c', sh', ks', [.fifoPush fid v], fun clks hcl => ?_, h0.2, hdom₀, him₀,
    rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  cases clks with
  | nil => simp at hcl
  | cons clk restC =>
    cases restC with
    | cons _ _ => simp at hcl
    | nil =>
      exact (ecdhExec_step_pushFifo clk hrel₀ him₀ hv hne264 hdec hop hsz hrs2Sc hw
        hrdEq hmask0 (hcb clk) hnextLt).1

theorem EcdhRun.pc_eq_of_rel {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {pc : BitVec 32}
    (hrel : BioKrakenRelScratch 0 ecdhImg 0#32 c sh ks)
    (hks : ks.pc = pcAt 0#32 pc.toNat) : c.pc = pc := by
  have hpc := hrel.pcEq
  rw [hks] at hpc
  have h1 : (pcAt 0#32 pc.toNat).toBitVec.setWidth 32 = pc := by
    unfold pcAt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zero_add, Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := pc.isLt
    omega
  have h2 : (Int64.ofBitVec (c.pc.zeroExtend 64)).toBitVec.setWidth 32 = c.pc := by
    apply BitVec.eq_of_toNat_eq
    simp only [Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth]
    have := c.pc.isLt
    omega
  rw [← h2, ← hpc, h1]

theorem evalAluOps_append (rf : RegFile 32) (a b : List (Nat × Operation)) :
    evalAluOps rf (a ++ b) = evalAluOps (evalAluOps rf a) b := by
  induction a generalizing rf with
  | nil => rfl
  | cons hd tl ih => exact ih _

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
