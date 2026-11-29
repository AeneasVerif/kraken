module

import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Logic.FrameCalc.KStep
import Kraken.Eval
import Kraken.Tactics
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics
import Kraken.AArch64.Sep

/-!
# `framecalc` v2: port of v1 Kraken AArch64 program proof (`FrameCalcArm64ProgTest`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCV1Arm64ProgTest

open Std Std.ExtHashMap Kraken.AArch64.Parser LeanQbe.T LeanQbe.T.FC

def stp_stur_ldp_prog : Program := ⸨prog|
  stp  x0, x1, [sp, #-16]!
  stur w2, [sp, #6]
  ldp  x5, x6, [sp], #16
⸩

fc_budget 150000 in
theorem stp_stur_ldp_prog_correct [layout : Layout] (s₀ : MachineData)
    (stk : List UInt8) (R : DataMem → Prop)
    (hstk : stk.length = 16)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (h_mem : s₀.dmem =⋆ Eq (stk.At (s₀.regs.SP.toBitVec - 16#64)) ⋆ R) :
    Eventually (straightlineStep (layout stp_stur_ldp_prog))
      (fun s' => s'.1.regs.SP = s₀.regs.SP)
      ⟨s₀, layout.start⟩ := by
  apply step_cps
  kprologue stp_stur_ldp_prog with s₀
  simp only at h_mem hsp_align
  have h_ext64 (x : BitVec 64) : BitVec.extractLsb' 0 64 x = x := by
    ext i hi
    simp
  have hsp'_align : BitVec.ofInt 64 (SP.toBitVec.toInt + -16) % 16#64 = 0#64 := by
    have hsp'_eq : BitVec.ofInt 64 (SP.toBitVec.toInt + (-16)) = SP.toBitVec - 16#64 := by
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.sub_eq_add_neg]; rfl
    rw [hsp'_eq]
    have hsp0 : SP.toBitVec.toNat % 16 = 0 := by
      have h := congrArg BitVec.toNat hsp_align
      rw [BitVec.toNat_umod] at h; exact h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_sub]
    have := SP.toBitVec.isLt
    change (2 ^ 64 - 16 + SP.toBitVec.toNat) % 2 ^ 64 % 16 = 0
    omega
  have h_neg16 : (-16 : Int64).toInt = -16 := rfl
  have h_pos6 : (6 : Int64).toInt = 6 := rfl
  have h_pos16 : (16 : Int64).toInt = 16 := rfl
  sym =>
  kstep
  tactic =>
  simp only [h_ext64, hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_neg16]
  sym =>
  kstep
  kframe
  kstep
  kframe
  kstep
  tactic =>
  simp only [h_ext64, hsp'_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos6]
  sym =>
  kstep
  kframe
  tactic =>
  dsimp only [Effects.All]
  sym =>
  kstep
  tactic =>
  simp only [h_ext64, hsp'_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos16]
  sym =>
  kstep
  kframe
  tactic =>
  dsimp only [Effects.All]
  sym =>
  kstep
  kframe
  tactic =>
  dsimp only [Effects.All]
  sym =>
  kstep
  tactic =>
  apply Eventually.done
  show UInt64.ofBitVec
    (BitVec.ofInt 64 ((BitVec.ofInt 64 (SP.toBitVec.toInt + -16)).toInt + 16)) = SP
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
  have hsp_eq : BitVec.ofInt 64 (SP.toBitVec.toInt + -16) = SP.toBitVec - 16#64 := by
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.sub_eq_add_neg]; rfl
  rw [hsp_eq]
  simp [BitVec.sub_add_cancel]

def stp_region_prog : Program := ⸨prog|
  stp  x0, x1, [sp, #-16]!
  ldp  x5, x6, [sp], #16
⸩

-- Regression: `kstep; kframe` stores directly into an unopened `region` without hitting rule 4,
-- and steps through two consecutive `stp` stores + `ldp` loads cleanly.
fc_budget 50000 in
theorem stp_region_prog_correct [layout : Layout] (s₀ : MachineData)
    (R : DataMem → Prop)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (h_mem : (region (s₀.regs.SP.toBitVec - 16#64) 8 ⋆
      region (s₀.regs.SP.toBitVec - 16#64 + 8#64) 8 ⋆ R) s₀.dmem) :
    Eventually (straightlineStep (layout stp_region_prog))
      (fun s' => s'.1.regs.X5 = s₀.regs.X0 ∧ s'.1.regs.X6 = s₀.regs.X1)
      ⟨s₀, layout.start⟩ := by
  apply step_cps
  kprologue stp_region_prog with s₀
  simp only at h_mem hsp_align
  have h_ext64 (x : BitVec 64) : BitVec.extractLsb' 0 64 x = x := by
    ext i hi; simp
  have hsp'_align : BitVec.ofInt 64 (SP.toBitVec.toInt + -16) % 16#64 = 0#64 := by
    have hsp'_eq : BitVec.ofInt 64 (SP.toBitVec.toInt + (-16)) = SP.toBitVec - 16#64 := by
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.sub_eq_add_neg]; rfl
    rw [hsp'_eq]
    have hsp0 : SP.toBitVec.toNat % 16 = 0 := by
      have h := congrArg BitVec.toNat hsp_align
      rw [BitVec.toNat_umod] at h; exact h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_sub]
    have := SP.toBitVec.isLt
    change (2 ^ 64 - 16 + SP.toBitVec.toNat) % 2 ^ 64 % 16 = 0
    omega
  have h_neg16 : (-16 : Int64).toInt = -16 := rfl
  have h_pos16 : (16 : Int64).toInt = 16 := rfl
  sym =>
  kstep
  tactic =>
  simp only [h_ext64, hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_neg16]
  sym =>
  kstep
  kframe
  kstep
  kframe
  kstep
  tactic =>
  simp only [h_ext64, hsp'_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos16]
  sym =>
  kstep
  kframe
  kstep
  kframe
  kstep
  tactic =>
  apply Eventually.done
  constructor
  · show UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 X0.toBitVec.toInt))) = X0
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  · show UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 X1.toBitVec.toInt))) = X1
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

-- Regression: symbolic `XReg` load via `kstep; kframe` does not unfold `Reg64s.setXReg` into
-- a 31-way match.
fc_budget 2000 in
theorem symreg_ldr_correct (rd : XReg) (a v : BitVec 64) {R : DataMem → Prop}
    (s : MachineData) (post : MachineState → Prop) (p : Std.Rco Int64)
    (h_mem : (cell64 a v ⋆ R) s.dmem)
    (hk : post ⟨{ s with regs := s.regs.setXReg rd v }, p.upper⟩) :
    (MachineData.load s a .W64 fun w s' =>
      Effects.done ⟨{ s' with regs := s'.regs.setXReg rd w }, p.upper⟩).All post := by
  sym => kstep; kframe; kstep; tactic =>
  simpa only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl v] using hk

#eval Lean.collectAxioms ``stp_stur_ldp_prog_correct
#eval Lean.collectAxioms ``stp_region_prog_correct
#eval Lean.collectAxioms ``symreg_ldr_correct

end FCV1Arm64ProgTest
