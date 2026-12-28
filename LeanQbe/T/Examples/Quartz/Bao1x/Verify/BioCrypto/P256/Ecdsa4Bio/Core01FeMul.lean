/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01StepKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01FeMulMath
import Kraken.RISCV.Regs
import Kraken.SeparationTactics
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 `fe_mul` (`0x01c0`) Assembly Proof (`Ecdsa4Bio.Core01FeMul`)

Verifies `fe_mul(a0=out, a1=x, a2=y)` (`FE_MUL_E10_COMPACT`, `0x01c0..0x0518`, 856 B) **ONCE**
for both `p256_4core_c0` (`cid = 0`, private FIFO `x16`) and `p256_4core_c1` (`cid = 1`, private
FIFO `x17`) directly over `CoreIoExec` + `BioKrakenRelScratch` +
`Core01FeMulMath.evalWords32_feMulWords`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rg" : tactic =>
  `(tactic| simp only [↓RegFile.get_set_same, ↓RegFile.get_set_of_ne, ↓RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

/-! ## 1. Core 0 / Core 1 Private FIFO, `CoreIoExec` Chaining, & Straight-Line Lifter -/

/-- Private FIFO owned by Core 0 (`x16` = FIFO 0) or Core 1 (`x17` = FIFO 1) during `fe_mul`. -/
def c01PrivFifo (cid : CoreId) : FifoId :=
  if cid.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩

/-- Exact 1-step `XORI` rule for `execStraightLineCT`. -/
theorem sl_xori {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 ^^^ imm.toBitVec.setWidth 32 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.XORI rd rs1 (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

/-- Clock-polymorphic `CoreIoExec` sequential composition. -/
theorem coreIoExec_forall_trans {cid : CoreId}
    {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : ∀ clks : List (BitVec 30), clks.length = pcs₁.length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops₁ pcs₁)
    (h₂ : ∀ clks : List (BitVec 30), clks.length = pcs₂.length →
      CoreIoExec cid c₁ sh₁ clks c₂ sh₂ ops₂ pcs₂) :
    ∀ clks : List (BitVec 30), clks.length = (pcs₁ ++ pcs₂).length →
      CoreIoExec cid c₀ sh₀ clks c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := by
  intro clks hlen
  rw [List.length_append] at hlen
  have hsplit : clks = clks.take pcs₁.length ++ clks.drop pcs₁.length :=
    (List.take_append_drop pcs₁.length clks).symm
  rw [hsplit]
  exact (h₁ _ (by rw [List.length_take]; omega)).trans
    (h₂ _ (by rw [List.length_drop]; omega))

/-- Promote a 1-step clock-polymorphic `CoreIoExec` to the list-length form. -/
theorem coreIoExec_one {cid : CoreId}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {ops : List BioIoOp} {pc : BitVec 32}
    (h : ∀ clk : BitVec 30, CoreIoExec cid c₀ sh₀ [clk] c₁ sh₁ ops [pc]) :
    ∀ clks : List (BitVec 30), clks.length = [pc].length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops [pc] := by
  intro clks hlen
  match clks, hlen with
  | [clk], _ => exact h clk

/-- Helper: `BioLocalSramDom` preserved across domain-preserving steps. -/
theorem bioLocalSramDom_of_iff {dm₀ dm₁ : Mem 32}
    (h₀ : BioLocalSramDom dm₀) (hiff : ∀ a : BitVec 32, a ∈ dm₁ ↔ a ∈ dm₀) :
    BioLocalSramDom dm₁ :=
  fun a ha => h₀ a ((hiff a).mp ha)

/-- Exact equality between `Kraken.RISCV.rvMulhu` and `rvMulhu32`. -/
theorem rvMulhu_eq_rvMulhu32 (a b : BitVec 32) : rvMulhu a b = rvMulhu32 a b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  simp only [rvMulhu, rvMulhu32, BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_ofNat,
    BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt hprod]

/-- Helper: `bioOffDmemPreserved` transitivity. -/
theorem bioOffDmemPreserved_trans {cid : CoreId} {dm₀ dm₁ : Mem 32}
    {sh₀ sh₁ sh₂ : BioSharedState}
    (hdom : ∀ a : BitVec 32, a ∈ dm₁ ↔ a ∈ dm₀)
    (hflt : sh₁.filter = sh₀.filter)
    (h₁ : bioOffDmemPreserved cid dm₀ sh₀ sh₁)
    (h₂ : bioOffDmemPreserved cid dm₁ sh₁ sh₂) :
    bioOffDmemPreserved cid dm₀ sh₀ sh₂ :=
  ⟨fun a hnot hfl => by
      rw [h₂.1 a (fun hm => hnot ((hdom a).mp hm)) (hflt.symm ▸ hfl), h₁.1 a hnot hfl],
   fun w hnot =>
      (h₂.2.1 w fun k hk hm => hnot k hk ((hdom _).mp hm)).trans (h₁.2.1 w hnot),
   fun w hnot =>
      (h₂.2.2 w fun k hk hm => hnot k hk ((hdom _).mp hm)).trans (h₁.2.2 w hnot)⟩

/-- Helper: FIFO-only `BioSharedState` update preserves `bioOffDmemPreserved`. -/
theorem bioOffDmemPreserved_fifo {cid : CoreId} {dm : Mem 32}
    {sh : BioSharedState} {fid : FifoId} {f' : BioFifo} :
    bioOffDmemPreserved cid dm sh { sh with fifos := sh.fifos.set fid f' } :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `c.pc` equality from `BioKrakenRelScratch` and `ks.pc = pcAt 0#32 off`. -/
theorem core_pc_of_pcAt {cid : CoreId} {img : ByteArray}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32} {off : Nat}
    (hrel : BioKrakenRelScratch cid img 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 off) :
    c.pc = BitVec.ofNat 32 off := by
  have h1 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) (hrel.pcEq.symm.trans hpc)
  have h32 : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
    fun a => by
      apply BitVec.eq_of_toNat_eq
      have := a.isLt
      simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend]
  unfold pcAt at h1
  rw [h32, h32, BitVec.zero_add] at h1
  exact h1

/-- Normalize `BitVec.ofNat 32 (2 * h0) + BitVec.ofNat 32 sz` to `BitVec.ofNat 32 (2 * h0 + sz)`. -/
theorem bv32_ofNat_add (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

/-- Pure `Eventually` lifter (handles branches/jumps inside pure segments) onto `c01TextBytes cid`.
-/
theorem step_pure_ev {cid : CoreId}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {L : LeakTrace 32} {pcs : List (BitVec 32)} {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpcs : fetchPcsOfLeak L = pcs)
    (hpure : pcs.all (checkPurePcAt (c01TextWords cid) 0#32) = true)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
      (fun st => P st.ms ∧ st.leak = [] ++ L) ⟨ks₀, []⟩) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid c₀ sh₀ clks c' sh' [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' ∧
      sh'.fifos = sh₀.fifos := by
  have hpureSet : PurePcSet (c01TextBytes cid) 0#32 (fun pc => pc ∈ fetchPcsOfLeak L) := by
    rw [hpcs]
    exact purePcSet_of_checkPurePcs (by have := c01TextWords_fit cid; simpa using this)
      hpure
  obtain ⟨c', sh', ks', hExec, hrel', hP, hdom, hoff⟩ :=
    coreIoExec_of_kraken_ct_fetchPure (P := P) hrel₀ hlocal₀ hpureSet hev
  rw [hpcs] at hExec
  exact ⟨c', sh', ks', hExec, hrel', hP, hdom, hoff,
    (hExec (List.replicate pcs.length 0#30) (List.length_replicate ..)).comm_eq.1⟩

/-- Pure straight-line block lifter directly onto `c01TextBytes cid` (`CoreIoExec` +
`BioKrakenRelScratch`). -/
theorem step_pure_block {cid : CoreId}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {block : List (Nat × Instr)} {L : LeakTrace 32} {pcs : List (BitVec 32)}
    {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpcs : fetchPcsOfLeak L = pcs)
    (hpure : pcs.all (checkPurePcAt (c01TextWords cid) 0#32) = true)
    (hchk : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 ks₀.pc block = true)
    (hexec : execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨ks₀, []⟩ block
      (fun st => P st.ms ∧ st.leak = [] ++ L)) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid c₀ sh₀ clks c' sh' [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' ∧
      sh'.fifos = sh₀.fifos :=
  step_pure_ev hrel₀ hlocal₀ hpcs hpure (straightLineBlock_sound (cfg := Config.rv32imc) hchk hexec)

/-- Helper: `BioFifo.push` appends `v` to `entries` when `f.writable = true`. -/
theorem bioFifo_push_entries (f : BioFifo) (v : BitVec 32) (hw : f.writable = true) :
    (f.push v).entries = f.entries ++ [v] := by
  unfold BioFifo.push
  rw [hw]
  rfl

/-- Helper: `BioFifo.pop` drops head of `v :: rest`. -/
theorem bioFifo_pop_entries (f : BioFifo) (v : BitVec 32) (rest : List (BitVec 32))
    (h : f.entries = v :: rest) :
    f.pop.2.entries = rest := by
  cases f with
  | mk ents lr =>
    dsimp only at h
    subst h
    rfl

/-! ## 2. Reusable `C1M2_WMAC` & `C1M2_STEP` Lemmas -/

/-- Exact 8-instruction `C1M2_WMAC` instruction list. -/
def c1m2WmacInsns (ai wDst cIn cOut : Reg) : List (Nat × Instr) :=
  [ (4, ⟨.MUL .a3 ai .x27⟩),
    (4, ⟨.MULHU cOut ai .x27⟩),
    (2, ⟨.ADD .a3 .a3 cIn⟩),
    (2, ⟨.ADD wDst wDst .a3⟩),
    (4, ⟨.SLTU .a5 .a3 cIn⟩),
    (4, ⟨.SLTU .a3 wDst .a3⟩),
    (2, ⟨.ADD cOut cOut .a5⟩),
    (2, ⟨.ADD cOut cOut .a3⟩) ]

/-- Exact 8-instruction `C1M2_WMAC` straight-line execution rule. -/
theorem sl_c1m2Wmac {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off : Nat} {tr : LeakTrace 32} {ai wDst cIn cOut : Reg}
    {aiV bjV wV cV : BitVec 32}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (hd : ai ≠ .a3 ∧ ai ≠ .a5 ∧ ai ≠ wDst ∧ ai ≠ cOut ∧
          wDst ≠ .a3 ∧ wDst ≠ .a5 ∧ wDst ≠ cIn ∧ wDst ≠ cOut ∧ wDst ≠ .x27 ∧
          cIn ≠ .a3 ∧ cIn ≠ .a5 ∧ cIn ≠ cOut ∧
          cOut ≠ .a3 ∧ cOut ≠ .a5 ∧ cOut ≠ .x27 ∧
          wDst ≠ .x0 ∧ cOut ≠ .x0)
    (hai : rf.get ai = aiV) (hbj : rf.get .x27 = bjV)
    (hw : rf.get wDst = wV) (hc : rf.get cIn = cV)
    (hk : ∀ rf' : RegFile 32,
      rf'.get wDst = (c1m2Wmac aiV bjV wV cV).1 →
      rf'.get cOut = (c1m2Wmac aiV bjV wV cV).2 →
      (∀ r : Reg, r ≠ .a3 → r ≠ .a5 → r ≠ wDst → r ≠ cOut → rf'.get r = rf.get r) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + 24)⟩,
          tr ++ [ .fetch (base + BitVec.ofNat 32 off) 4,
                  .fetch (base + BitVec.ofNat 32 (off + 4)) 4,
                  .fetch (base + BitVec.ofNat 32 (off + 8)) 2,
                  .fetch (base + BitVec.ofNat 32 (off + 10)) 2,
                  .fetch (base + BitVec.ofNat 32 (off + 12)) 4,
                  .fetch (base + BitVec.ofNat 32 (off + 16)) 4,
                  .fetch (base + BitVec.ofNat 32 (off + 20)) 2,
                  .fetch (base + BitVec.ofNat 32 (off + 22)) 2 ]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ (c1m2WmacInsns ai wDst cIn cOut ++ rest) Q := by
  rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  unfold c1m2WmacInsns
  dsimp only [List.cons_append, List.nil_append]
  refine sl_mul (v := aiV * bjV) (by rw [hai, hbj]) ?_
  rintro _ rfl
  refine sl_mulhu (v := rvMulhu32 aiV bjV) (by
    simp only [RegFile.get_set_of_ne, h1.symm, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hai, hbj, rvMulhu_eq_rvMulhu32]) ?_; rintro _ rfl
  refine sl_add (v := aiV * bjV + cV) (by
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, h13, h12.symm, h10.symm,
      ne_eq, reduceCtorEq, not_false_eq_true]; rw [hc]) ?_; rintro _ rfl
  refine sl_add (v := wV + (aiV * bjV + cV)) (by
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, h5.symm, h8.symm,
      ne_eq, reduceCtorEq, not_false_eq_true]; rw [hw]) ?_; rintro _ rfl
  refine sl_sltu (v := if (aiV * bjV + cV).ult cV then 1#32 else 0#32) (by
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, h5, h7, h10.symm, h12.symm,
      ne_eq, reduceCtorEq, not_false_eq_true]; rw [hc]) ?_; rintro _ rfl
  refine sl_sltu (v := if (wV + (aiV * bjV + cV)).ult (aiV * bjV + cV) then 1#32 else 0#32) (by
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, h6.symm, h5, h16,
      ne_eq, reduceCtorEq, not_false_eq_true]) ?_; rintro _ rfl
  refine sl_add (v := rvMulhu32 aiV bjV + if (aiV * bjV + cV).ult cV then 1#32 else 0#32) (by
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, h13.symm, h14.symm, h8, h17,
      ne_eq, reduceCtorEq, not_false_eq_true]) ?_; rintro _ rfl
  refine sl_add
    (v := (rvMulhu32 aiV bjV + if (aiV * bjV + cV).ult cV then 1#32 else 0#32) +
      if (wV + (aiV * bjV + cV)).ult (aiV * bjV + cV) then 1#32 else 0#32) (by
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, h17, h13,
      ne_eq, reduceCtorEq, not_false_eq_true]) ?_; rintro _ rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc] using
    hk _
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, h8.symm, h5.symm, h6.symm, h16,
            ne_eq, not_false_eq_true]; rfl)
      (by simp only [RegFile.get_set_same, h17, ne_eq, not_false_eq_true]; rfl)
      (fun r ha3 ha5 hwd hco => by
        simp only [RegFile.get_set_of_ne, hco.symm, ha3.symm, ha5.symm, hwd.symm,
          ne_eq, not_false_eq_true])

/-- Exact `C1M2_STEP` pure prefix (`off0 .. off0 + 12`, 3 insns). -/
def c1m2StepPreInsns (bOff : Int64) : List (Nat × Instr) :=
  [ (4, ⟨.LW .x27 ⟨.a2, .int64 bOff⟩⟩),
    (4, ⟨.MUL .a3 .s0 .x27⟩),
    (4, ⟨.MULHU .ra .s0 .x27⟩) ]

/-- Exact `C1M2_STEP` pure middle (`off0 + 16 .. off0 + 22`, 2 insns). -/
def c1m2StepMidInsns (w0 : Reg) : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a5 .a4 .a3⟩),
    (2, ⟨.ADD .a4 .a4 w0⟩) ]

/-- Exact `C1M2_STEP` pure suffix (`off0 + 24 .. off0 + 104`, 27 insns). -/
def c1m2StepPostInsns (w0 w1 w2 w3 : Reg) : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a3 .a4 w0⟩),
    (2, ⟨.ADD .ra .ra .a5⟩),
    (2, ⟨.ADD .ra .ra .a3⟩) ] ++
  c1m2WmacInsns .s1 w1 .ra .a4 ++
  c1m2WmacInsns .gp w2 .a4 .ra ++
  c1m2WmacInsns .tp w3 .ra w0

/-- Exact 34-element PC trace of one `C1M2_STEP` starting at `off0`. -/
def c1m2StepPcs (off0 : Nat) : List (BitVec 32) :=
  ([0, 4, 8, 12, 16, 20, 22, 24, 28, 30,
    32, 36, 40, 42, 44, 48, 52, 54,
    56, 60, 64, 66, 68, 72, 76, 78,
    80, 84, 88, 90, 92, 96, 100, 102]).map fun d => BitVec.ofNat 32 (off0 + d)

/-- Generic `CoreIoExec` + `BioKrakenRelScratch` theorem for any of the 4 `C1M2_STEP` blocks
(`j = 1, 2, 3, 4`) on Core 0 (`cid = 0`) or Core 1 (`cid = 1`). -/
theorem c01_fe_mul_c1m2Step {cid : CoreId}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {off0 : Nat} {bOff : Int64} {w0 w1 w2 w3 : Reg}
    {a0V a1V a2V a3V bjV fIn w0V w1V w2V w3V bPtr : BitVec 32}
    {fRest : List (BitVec 32)} {Rb : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 off0) (hoffEv : off0 % 2 = 0)
    (hpreChk : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 off0) (c1m2StepPreInsns bOff) = true)
    (hpopChk : checkBioInsnAt (c01TextWords cid) ((off0 + 12) / 2) 4
      (.ADD .a4 .a3 (fifoReg (c01PrivFifo cid))) = true)
    (hmidChk : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (off0 + 16)) (c1m2StepMidInsns w0) = true)
    (hpushChk : checkBioInsnAt (c01TextWords cid) ((off0 + 22) / 2) 2
      (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a4) = true)
    (hpostChk : checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 (off0 + 24)) (c1m2StepPostInsns w0 w1 w2 w3) = true)
    (hpurePre : ((c1m2StepPcs off0).take 3).all (checkPurePcAt (c01TextWords cid) 0#32) = true)
    (hpureMid : (((c1m2StepPcs off0).drop 4).take 2).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true)
    (hpurePost : ((c1m2StepPcs off0).drop 7).all (checkPurePcAt (c01TextWords cid) 0#32) = true)
    (hwReg : (w0 = .t1 ∧ w1 = .t2 ∧ w2 = .x26 ∧ w3 = .t0) ∨
             (w0 = .t2 ∧ w1 = .x26 ∧ w2 = .t0 ∧ w3 = .t1) ∨
             (w0 = .x26 ∧ w1 = .t0 ∧ w2 = .t1 ∧ w3 = .t2) ∨
             (w0 = .t0 ∧ w1 = .t1 ∧ w2 = .t2 ∧ w3 = .x26))
    (hs0 : ks₀.data.regs.get .s0 = a0V) (hs1 : ks₀.data.regs.get .s1 = a1V)
    (hgp : ks₀.data.regs.get .gp = a2V) (htp : ks₀.data.regs.get .tp = a3V)
    (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hw0 : ks₀.data.regs.get w0 = w0V) (hw1 : ks₀.data.regs.get w1 = w1V)
    (hw2 : ks₀.data.regs.get w2 = w2V) (hw3 : ks₀.data.regs.get w3 = w3V)
    (halB : isAligned .W32 (bPtr + bOff.toBitVec.setWidth 32) = true)
    (hmemB : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec bjV).At (bPtr + bOff.toBitVec.setWidth 32)) ⋆ Rb)
    (hfif : (sh₀.fifos.get (c01PrivFifo cid)).entries = fIn :: fRest)
    (hflen : fRest.length < 9) :
    let (sOut, w1', w2', w3', w0') := c1m2Step a0V a1V a2V a3V bjV fIn w0V w1V w2V w3V
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (c1m2StepPcs off0).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          [.fifoPop (c01PrivFifo cid) fIn, .fifoPush (c01PrivFifo cid) sOut]
          (c1m2StepPcs off0)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (off0 + 104) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get w1 = w1' ∧ ks'.data.regs.get w2 = w2' ∧
      ks'.data.regs.get w3 = w3' ∧ ks'.data.regs.get w0 = w0' ∧
      (∀ r : Reg, r = .s0 ∨ r = .s1 ∨ r = .gp ∨ r = .tp ∨ r = .a0 ∨ r = .a1 ∨ r = .a2 ∨ r = .sp →
        ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = fRest ++ [sOut] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let fid := c01PrivFifo cid
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ hs0 hs1 hgp htp ha2 hw0 hw1 hw2 hw3 hmemB hlocal₀
  subst hpc₀
  let isW (r : Reg) : Bool := r == .t0 || r == .t1 || r == .t2 || r == .x26
  have hwin : (isW w0 = true ∧ isW w1 = true ∧ isW w2 = true ∧ isW w3 = true) ∧
      (w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3) := by
    rcases hwReg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  rcases hwin with ⟨⟨hw0m, hw1m, hw2m, hw3m⟩, ⟨h01, h02, h03, h12, h13, h23⟩⟩
  have hneW : ∀ {w r : Reg}, isW w = true → isW r = false → w ≠ r :=
    fun hw hr h => by rw [h, hr] at hw; cases hw
  -- 1. Pure prefix: `off0 .. off0 + 12`
  let L1 : LeakTrace 32 :=
    [ .fetch (0#32 + BitVec.ofNat 32 off0) 4, .load (bPtr + bOff.toBitVec.setWidth 32) .W32,
      .fetch (0#32 + BitVec.ofNat 32 (off0 + 4)) 4,
      .fetch (0#32 + BitVec.ofNat 32 (off0 + 8)) 4 ]
  have hpcs1 : fetchPcsOfLeak L1 = (c1m2StepPcs off0).take 3 := by
    simp [L1, fetchPcsOfLeak, c1m2StepPcs]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hP1, hdom1, hoff1, hfif1⟩ :=
    step_pure_block (L := L1) (pcs := (c1m2StepPcs off0).take 3)
      (P := fun ks =>
        ks.pc = pcAt 0#32 (off0 + 12) ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get .x27 = bjV ∧ ks.data.regs.get .a3 = a0V * bjV ∧
        ks.data.regs.get .ra = rvMulhu32 a0V bjV ∧
        ∀ r : Reg, r ≠ .x27 → r ≠ .a3 → r ≠ .ra → ks.data.regs.get r = rf0.get r)
      hrel₀ hlocal₀ hpcs1 hpurePre hpreChk (by
        unfold c1m2StepPreInsns
        refine sl_lw (a := bPtr + bOff.toBitVec.setWidth 32) (v := bjV) (R := Rb)
          (by rw [ha2]) hmemB halB ?_
        rintro _ rfl
        refine sl_mul (v := a0V * bjV) (by rg; rw [hs0]) ?_
        rintro _ rfl
        refine sl_mulhu (v := rvMulhu32 a0V bjV) (by rg; rw [hs0, rvMulhu_eq_rvMulhu32]) ?_
        rintro _ rfl
        exact ⟨⟨rfl, rfl, by rg, by rg, by rg,
          fun r h27 ha3 hra => by
            simp only [RegFile.get_set_of_ne, hra.symm, ha3.symm, h27.symm,
              ne_eq, not_false_eq_true]⟩, by simp [L1, Nat.add_assoc]⟩)
  rcases hP1 with ⟨hpc1, hdm1, hx27_1, ha3_1, hra_1, hoth1⟩
  -- 2. IO pop: `off0 + 12`: `ADD a4 a3 FIFO`
  have hc1pc : c1.pc = BitVec.ofNat 32 (2 * ((off0 + 12) / 2)) := by
    rw [core_pc_of_pcAt hrel1 hpc1]
    congr 1
    omega
  have hfif1_eq : (sh1.fifos.get fid).entries = fIn :: fRest := by
    rw [hfif1]
    exact hfif
  have ⟨hE2_1, hrel2⟩ := step_popFifo_add hrel1 hc1pc (by decide) hpopChk
    (by decide) (by decide) (by decide) hfif1_eq
  let sh2 := { sh1 with fifos := sh1.fifos.set fid (sh1.fifos.get fid).pop.2 }
  let ks2 : MachineState 32 :=
    { data := { ks1.data with regs := ks1.data.regs.set .a4 (ks1.data.regs.get .a3 + fIn) }
      pc := Int64.ofBitVec ((c1.pc + BitVec.ofNat 32 4).zeroExtend 64) }
  have hpc2 : ks2.pc = pcAt 0#32 (off0 + 16) := by
    dsimp only [ks2, pcAt]
    rw [core_pc_of_pcAt hrel1 hpc1, bv32_ofNat_add, BitVec.zero_add]
  -- 3. Pure mid: `off0 + 16 .. off0 + 22`
  let a4a := a0V * bjV + fIn
  let a5V : BitVec 32 := if a4a.ult (a0V * bjV) then 1#32 else 0#32
  let sOut := a4a + w0V
  let L3 : LeakTrace 32 :=
    [ .fetch (0#32 + BitVec.ofNat 32 (off0 + 16)) 4,
      .fetch (0#32 + BitVec.ofNat 32 (off0 + 20)) 2 ]
  have hpcs3 : fetchPcsOfLeak L3 = ((c1m2StepPcs off0).drop 4).take 2 := by
    simp [L3, fetchPcsOfLeak, c1m2StepPcs]
  have hks2_dm : ks2.data.dmem = dm0 := hdm1
  have hks2_eq : ks2 = ⟨⟨ks1.data.regs.set .a4 a4a, dm0, ks1.data.csrs⟩,
    pcAt 0#32 (off0 + 16)⟩ := by
    have hd : ks2.data = ⟨ks1.data.regs.set .a4 a4a, dm0, ks1.data.csrs⟩ := by
      change { ks1.data with regs := ks1.data.regs.set .a4 (ks1.data.regs.get .a3 + fIn) } = _
      rw [ha3_1, ← hdm1]
    show Kraken.MachineState.mk ks2.data ks2.pc = _
    rw [hd, hpc2]
  obtain ⟨c3, sh3, ks3, hE3, hrel3, hP3, hdom3, hoff3, hfif3⟩ :=
    step_pure_block (ks₀ := ks2) (L := L3) (pcs := ((c1m2StepPcs off0).drop 4).take 2)
      (P := fun ks =>
        ks.pc = pcAt 0#32 (off0 + 22) ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get .a5 = a5V ∧ ks.data.regs.get .a4 = sOut ∧
        ∀ r : Reg, r ≠ .a4 → r ≠ .a5 → ks.data.regs.get r = ks1.data.regs.get r)
      hrel2 (by rw [hks2_dm]; exact hlocal₀) hpcs3 hpureMid (by rw [hpc2]; exact hmidChk) (by
        rw [hks2_eq]
        unfold c1m2StepMidInsns
        refine sl_sltu (v := a5V) (by rg; rw [ha3_1]) ?_
        rintro _ rfl
        refine sl_add (v := sOut) (by
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne,
            (hneW hw0m (r := .a5) (by decide)).symm, (hneW hw0m (r := .a4) (by decide)).symm,
            ne_eq, reduceCtorEq, not_false_eq_true]
          rw [hoth1 w0 (hneW hw0m (by decide)) (hneW hw0m (by decide)) (hneW hw0m
            (by decide)), hw0])
          ?_
        rintro _ rfl
        exact ⟨⟨rfl, rfl, by rg, by rg,
          fun r ha4 ha5 => by
            simp only [RegFile.get_set_of_ne, ha4.symm, ha5.symm, ne_eq, not_false_eq_true]⟩,
          by simp [L3, Nat.add_assoc]⟩)
  rcases hP3 with ⟨hpc3, hdm3, ha5_3, ha4_3, hoth3⟩
  -- 4. IO push: `off0 + 22`: `ADD FIFO x0 a4`
  have hc3pc : c3.pc = BitVec.ofNat 32 (2 * ((off0 + 22) / 2)) := by
    rw [core_pc_of_pcAt hrel3 hpc3]
    congr 1
    omega
  have hsh3_ent : (sh3.fifos.get fid).entries = fRest := by
    rw [hfif3]
    dsimp only [sh2]
    rw [Vec4.get_set_same]
    exact bioFifo_pop_entries _ fIn fRest hfif1_eq
  have hsh3_w : (sh3.fifos.get fid).writable = true := by
    unfold BioFifo.writable bioFifoDepth
    rw [hsh3_ent]
    exact decide_eq_true hflen
  have ⟨hE4_1, hrel4⟩ := step_pushFifo hrel3 hc3pc (by decide) hpushChk (by decide) hsh3_w
  let sh4 :=
    { sh3 with fifos := sh3.fifos.set fid ((sh3.fifos.get fid).push (ks3.data.regs.get .a4)) }
  let ks4 : MachineState 32 :=
    { ks3 with pc := Int64.ofBitVec ((c3.pc + BitVec.ofNat 32 2).zeroExtend 64) }
  have hpc4 : ks4.pc = pcAt 0#32 (off0 + 24) := by
    dsimp only [ks4, pcAt]
    rw [core_pc_of_pcAt hrel3 hpc3, bv32_ofNat_add, BitVec.zero_add]
  -- 5. Pure suffix: `off0 + 24 .. off0 + 104`
  let a3c : BitVec 32 := if sOut.ult w0V then 1#32 else 0#32
  let c0V := (rvMulhu32 a0V bjV + a5V) + a3c
  let p1 := c1m2Wmac a1V bjV w1V c0V
  let p2 := c1m2Wmac a2V bjV w2V p1.2
  let p3 := c1m2Wmac a3V bjV w3V p2.2
  let L5 : LeakTrace 32 := ((c1m2StepPcs off0).drop 7).zip
    [4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2]
    |>.map fun (p, s) => .fetch p s
  have hpcs5 : fetchPcsOfLeak L5 = (c1m2StepPcs off0).drop 7 := by
    simp [L5, fetchPcsOfLeak, c1m2StepPcs]
  have hks4_dm : ks4.data.dmem = dm0 := hdm3
  have hks4_eq : ks4 = ⟨⟨ks3.data.regs, dm0, ks3.data.csrs⟩, pcAt 0#32 (off0 + 24)⟩ := by
    have hd : ks4.data = ⟨ks3.data.regs, dm0, ks3.data.csrs⟩ := by
      change ks3.data = _
      rw [← hdm3]
    show Kraken.MachineState.mk ks4.data ks4.pc = _
    rw [hd, hpc4]
  have hrf4_oth : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra → r ≠ .x27 →
      ks3.data.regs.get r = rf0.get r := fun r ha3 ha4 ha5 hra h27 => by
    rw [hoth3 r ha4 ha5, hoth1 r h27 ha3 hra]
  obtain ⟨c5, sh5, ks5, hE5, hrel5, hP5, hdom5, hoff5, hfif5⟩ :=
    step_pure_block (ks₀ := ks4) (L := L5) (pcs := (c1m2StepPcs off0).drop 7)
      (P := fun ks =>
        ks.pc = pcAt 0#32 (off0 + 104) ∧ ks.data.dmem = dm0 ∧
        ks.data.regs.get w1 = p1.1 ∧ ks.data.regs.get w2 = p2.1 ∧
        ks.data.regs.get w3 = p3.1 ∧ ks.data.regs.get w0 = p3.2 ∧
        ∀ r : Reg, r = .s0 ∨ r = .s1 ∨ r = .gp ∨ r = .tp ∨ r = .a0 ∨ r = .a1 ∨ r = .a2 ∨ r = .sp →
          ks.data.regs.get r = rf0.get r)
      hrel4 (by rw [hks4_dm]; exact hlocal₀) hpcs5 hpurePost (by rw [hpc4]; exact hpostChk) (by
        rw [hks4_eq]
        have hra_4 : ks3.data.regs.get .ra = rvMulhu32 a0V bjV := by
          rw [hoth3 .ra (by decide) (by decide), hra_1]
        have hx27_4 : ks3.data.regs.get .x27 = bjV := by
          rw [hoth3 .x27 (by decide) (by decide), hx27_1]
        unfold c1m2StepPostInsns
        dsimp only [List.cons_append, List.nil_append]
        refine sl_sltu (v := a3c) (by
          rw [ha4_3, hrf4_oth w0 (hneW hw0m (by decide)) (hneW hw0m (by decide))
            (hneW hw0m (by decide)) (hneW hw0m (by decide)) (hneW hw0m (by decide)), hw0]) ?_
        rintro _ rfl
        refine sl_add (v := rvMulhu32 a0V bjV + a5V) (by rg; rw [hra_4, ha5_3]) ?_
        rintro _ rfl
        refine sl_add (v := c0V) (by rg; rfl) ?_
        rintro _ rfl
        have hr3o : ∀ r : Reg, r ≠ .a3 → r ≠ .ra →
            (((ks3.data.regs.set .a3 a3c).set .ra (rvMulhu32 a0V bjV + a5V)).set .ra c0V).get r =
              ks3.data.regs.get r := fun r ha3 hra => by
          simp only [RegFile.get_set_of_ne, hra.symm, ha3.symm, ne_eq, not_false_eq_true]
        refine sl_c1m2Wmac (ai := .s1) (wDst := w1) (cIn := .ra) (cOut := .a4)
          (aiV := a1V) (bjV := bjV) (wV := w1V) (cV := c0V)
          ⟨by decide, by decide, (hneW hw1m (by decide)).symm, by decide,
           hneW hw1m (by decide), hneW hw1m (by decide), hneW hw1m (by decide),
           hneW hw1m (by decide), hneW hw1m (by decide),
           by decide, by decide, by decide, by decide, by decide, by decide,
           hneW hw1m (by decide), by decide⟩
          (by rw [hr3o .s1 (by decide) (by decide),
            hrf4_oth .s1 (by decide) (by decide) (by decide) (by decide) (by decide), hs1])
          (by rw [hr3o .x27 (by decide) (by decide), hx27_4])
          (by rw [hr3o w1 (hneW hw1m (by decide)) (hneW hw1m (by decide)),
            hrf4_oth w1 (hneW hw1m (by decide)) (hneW hw1m (by decide)) (hneW hw1m (by decide))
              (hneW hw1m (by decide)) (hneW hw1m (by decide)), hw1])
          (by rg) fun r4 hr4w1 hr4a4 hr4o => ?_
        refine sl_c1m2Wmac (ai := .gp) (wDst := w2) (cIn := .a4) (cOut := .ra)
          (aiV := a2V) (bjV := bjV) (wV := w2V) (cV := p1.2)
          ⟨by decide, by decide, (hneW hw2m (by decide)).symm, by decide,
           hneW hw2m (by decide), hneW hw2m (by decide), hneW hw2m (by decide),
           hneW hw2m (by decide), hneW hw2m (by decide),
           by decide, by decide, by decide, by decide, by decide, by decide,
           hneW hw2m (by decide), by decide⟩
          (by rw [hr4o .gp (by decide) (by decide) (hneW hw1m (by decide)).symm (by decide),
            hr3o .gp (by decide) (by decide),
            hrf4_oth .gp (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
          (by rw [hr4o .x27 (by decide) (by decide) (hneW hw1m (by decide)).symm (by decide),
            hr3o .x27 (by decide) (by decide), hx27_4])
          (by rw [hr4o w2 (hneW hw2m (by decide)) (hneW hw2m (by decide)) h12.symm
              (hneW hw2m (by decide)), hr3o w2 (hneW hw2m (by decide)) (hneW hw2m (by decide)),
            hrf4_oth w2 (hneW hw2m (by decide)) (hneW hw2m (by decide)) (hneW hw2m (by decide))
              (hneW hw2m (by decide)) (hneW hw2m (by decide)), hw2])
          hr4a4 fun r5 hr5w2 hr5ra hr5o => ?_
        refine sl_c1m2Wmac (ai := .tp) (wDst := w3) (cIn := .ra) (cOut := w0)
          (aiV := a3V) (bjV := bjV) (wV := w3V) (cV := p2.2)
          ⟨by decide, by decide, (hneW hw3m (by decide)).symm, (hneW hw0m (by decide)).symm,
           hneW hw3m (by decide), hneW hw3m (by decide), hneW hw3m (by decide), h03.symm,
           hneW hw3m (by decide), by decide, by decide, (hneW hw0m (by decide)).symm,
           hneW hw0m (by decide), hneW hw0m (by decide), hneW hw0m (by decide),
           hneW hw3m (by decide), hneW hw0m (by decide)⟩
          (by rw [hr5o .tp (by decide) (by decide) (hneW hw2m (by decide)).symm (by decide),
            hr4o .tp (by decide) (by decide) (hneW hw1m (by decide)).symm (by decide),
            hr3o .tp (by decide) (by decide),
            hrf4_oth .tp (by decide) (by decide) (by decide) (by decide) (by decide), htp])
          (by rw [hr5o .x27 (by decide) (by decide) (hneW hw2m (by decide)).symm (by decide),
            hr4o .x27 (by decide) (by decide) (hneW hw1m (by decide)).symm (by decide),
            hr3o .x27 (by decide) (by decide), hx27_4])
          (by rw [hr5o w3 (hneW hw3m (by decide)) (hneW hw3m (by decide)) h23.symm
              (hneW hw3m (by decide)),
            hr4o w3 (hneW hw3m (by decide)) (hneW hw3m (by decide)) h13.symm (hneW hw3m
              (by decide)),
            hr3o w3 (hneW hw3m (by decide)) (hneW hw3m (by decide)),
            hrf4_oth w3 (hneW hw3m (by decide)) (hneW hw3m (by decide)) (hneW hw3m (by decide))
              (hneW hw3m (by decide)) (hneW hw3m (by decide)), hw3])
          hr5ra fun r6 hr6w3 hr6w0 hr6o => ?_
        refine ⟨⟨rfl, rfl, ?_, ?_, hr6w3, hr6w0, ?_⟩, ?_⟩
        · rw [hr6o w1 (hneW hw1m (by decide)) (hneW hw1m (by decide)) h13 h01.symm,
            hr5o w1 (hneW hw1m (by decide)) (hneW hw1m (by decide)) h12 (hneW hw1m (by decide)),
            hr4w1]
        · rw [hr6o w2 (hneW hw2m (by decide)) (hneW hw2m (by decide)) h23 h02.symm, hr5w2]
        · intro r hr
          have hrN : isW r = false := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hrS : r ≠ .a3 ∧ r ≠ .a4 ∧ r ≠ .a5 ∧ r ≠ .ra ∧ r ≠ .x27 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hr6o r hrS.1 hrS.2.2.1 (hneW hw3m hrN).symm (hneW hw0m hrN).symm).trans
            ((hr5o r hrS.1 hrS.2.2.1 (hneW hw2m hrN).symm hrS.2.2.2.1).trans
              ((hr4o r hrS.1 hrS.2.2.1 (hneW hw1m hrN).symm hrS.2.1).trans
                ((hr3o r hrS.1 hrS.2.2.2.1).trans
                  (hrf4_oth r hrS.1 hrS.2.1 hrS.2.2.1 hrS.2.2.2.1 hrS.2.2.2.2))))
        · simp [L5, c1m2StepPcs, Nat.add_assoc, BitVec.zero_add])
  rcases hP5 with ⟨hpc5, hdm5, hw1_5, hw2_5, hw3_5, hw0_5, hoth5⟩
  -- Chain all 5 pieces
  have hE12 := coreIoExec_forall_trans hE1 (coreIoExec_one hE2_1)
  have hE123 := coreIoExec_forall_trans hE12 hE3
  have hE1234 := coreIoExec_forall_trans hE123 (coreIoExec_one hE4_1)
  have hEall := coreIoExec_forall_trans hE1234 hE5
  have hpcAll : (c1m2StepPcs off0).take 3 ++ [c1.pc] ++
      ((c1m2StepPcs off0).drop 4).take 2 ++ [c3.pc] ++ (c1m2StepPcs off0).drop 7 =
      c1m2StepPcs off0 := by
    rw [core_pc_of_pcAt hrel1 hpc1, core_pc_of_pcAt hrel3 hpc3]
    simp [c1m2StepPcs]
  have hopsAll : ([] : List BioIoOp) ++ [.fifoPop fid fIn] ++ [] ++
      [.fifoPush fid (ks3.data.regs.get .a4)] ++ [] =
      [.fifoPop fid fIn, .fifoPush fid sOut] := by
    rw [ha4_3]
    rfl
  rw [hpcAll, hopsAll] at hEall
  have hfif5_self : (sh5.fifos.get fid).entries = fRest ++ [sOut] := by
    rw [hfif5]
    dsimp only [sh4]
    rw [Vec4.get_set_same, ha4_3, bioFifo_push_entries _ sOut hsh3_w, hsh3_ent]
  have hfif5_oth : ∀ f : FifoId, f ≠ fid → sh5.fifos.get f = sh₀.fifos.get f := by
    intro f hne
    rw [hfif5]
    dsimp only [sh4]
    rw [Vec4.get_set_of_ne _ hne.symm, hfif3]
    dsimp only [sh2]
    rw [Vec4.get_set_of_ne _ hne.symm, hfif1]
  have hflt1 : sh1.filter = sh₀.filter :=
    (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
  have hflt3 : sh3.filter = sh2.filter :=
    (hE3 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
  have hoffAll : bioOffDmemPreserved cid dm0 sh₀ sh5 := by
    have h12 : bioOffDmemPreserved cid dm0 sh₀ sh2 :=
      bioOffDmemPreserved_trans hdom1 hflt1 hoff1 bioOffDmemPreserved_fifo
    have h123 : bioOffDmemPreserved cid dm0 sh₀ sh3 :=
      bioOffDmemPreserved_trans (by rw [hks2_dm]; intro a; exact Iff.rfl) hflt1 h12 hoff3
    have h1234 : bioOffDmemPreserved cid dm0 sh₀ sh4 :=
      bioOffDmemPreserved_trans (dm₁ := ks3.data.dmem) (by rw [hdm3]; intro a; exact Iff.rfl)
        (hflt3.trans hflt1) h123 bioOffDmemPreserved_fifo
    exact bioOffDmemPreserved_trans (by rw [hks4_dm]; intro a; exact Iff.rfl)
      (hflt3.trans hflt1) h1234 hoff5
  exact ⟨c5, sh5, ks5, hEall, hrel5, hpc5, hdm5, hw1_5, hw2_5, hw3_5, hw0_5, hoth5,
    hfif5_self, hfif5_oth, hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
