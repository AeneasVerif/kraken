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

#eval Lean.collectAxioms ``stp_stur_ldp_prog_correct

end FCV1Arm64ProgTest
