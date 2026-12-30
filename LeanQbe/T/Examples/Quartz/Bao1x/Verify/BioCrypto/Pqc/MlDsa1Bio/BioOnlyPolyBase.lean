/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.BioOnlyKeccakLift
import Kraken.SeparationMem
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA BIO-Only Mode B Poly Engines (`w6_p0`/`w6_p1`) Shared Prologue & Steppers
(`BioCrypto.Pqc.MlDsa1Bio.BioOnlyPolyBase`)

Shared verified building blocks for BOTH `w6_p0` (Core 2) and `w6_p1` (Core 3):
1. `fullImemLoaded_preserved_above`: preserves `BioFullImemLoaded` (`.text` + `.rodata`) across
   any local-SRAM stack write strictly above `.text` and `.rodata`.
2. `words32ToBytes_two_sep`: separation decomposition of a 2-word local-SRAM slice.
3. `w6PolyStartSubr` & `w6PolyStart_ev`: exact 28-byte `_start` prologue (`0x0000..0x001c`,
   8 steps) shared identically by `w6_p0` and `w6_p1` (`sp := 0x0bd0`, `x26 := mldsaQ32`,
   `x27 := mldsaQInv32`, zeroes `[0x0bdc]` & `[0x0be0]`).
4. `step_caddi_a0_m1_cbeqz_nt`: reusable 2-instruction stepper for `c.addi a0, -1; c.beqz a0, d`
   in the 9-way `BioOnlyPolyCmd` dispatch cascade.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-- Exact 28-byte `_start` prologue (`0x0000..0x001c`) shared identically by `w6_p0` and `w6_p1`. -/
def w6PolyStartSubr : ByteArray :=
  ByteArray.mk #[0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0xbd, 0x37, 0xed, 0x7f, 0x00,
                 0x13, 0x0d, 0x1d, 0x00, 0xb7, 0x2d, 0x80, 0x03, 0x93, 0x8d, 0x1d, 0x00,
                 0x02, 0xc6, 0x02, 0xc8]

theorem w6PolyStartSubr_pure : BioImagePureRv32eScratch w6PolyStartSubr 0x0000#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

/-- Separation decomposition of a 2-word `words32ToBytes [w0, w1]` region at address `a`. -/
theorem words32ToBytes_two_sep (w0 w1 a : BitVec 32) :
    (words32ToBytes [w0, w1]).At a =⋆
      Eq ((UInt32.ofBitVec w0).At a) ⋆ Eq ((UInt32.ofBitVec w1).At (a + 4#32)) ⋆
        Std.ExtHashMap.emp := by
  have hlen : (words32ToBytes [w0]).length = 4 := by simp [words32ToBytes, u32ToLEBytes]
  have hlen1 : (words32ToBytes [w1]).length = 4 := by simp [words32ToBytes, u32ToLEBytes]
  have hcat : words32ToBytes [w0, w1] = words32ToBytes [w0] ++ words32ToBytes [w1] := by
    simp [words32ToBytes]
  have hsep := congrFun (Mem.At_append_sep (words32ToBytes [w0]) (words32ToBytes [w1]) a
    (by rw [hlen, hlen1]; decide)) ((words32ToBytes [w0, w1]).At a)
  rw [← hcat, hlen] at hsep
  rw [Std.ExtHashMap.sep_emp, ← words32ToBytes_singleton_at, ← words32ToBytes_singleton_at]
  exact hsep.mp rfl

/-- Shared 8-step `_start` proof for both `w6_p0` and `w6_p1` (`0x0000..0x001c`). -/
theorem w6PolyStart_ev (rf : RegFile 32) (old12 old16 : BitVec 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6PolyStartSubr 0x0000#32)
      (fun st => st.ms.pc = 0x1c ∧
        (st.ms.data.regs = ((rf.set .sp 0x0bd0#32).set .x26 mldsaQ32).set .x27 mldsaQInv32 ∧
         (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec 0#32).At 0x0bdc#32) ⋆
           Eq ((UInt32.ofBitVec 0#32).At 0x0be0#32) ⋆ Std.ExtHashMap.emp)) ∧
        st.leak = [] ++ [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4,
          .fetch 0x000c#32 4, .fetch 0x0010#32 4, .fetch 0x0014#32 4,
          .fetch 0x0018#32 2, .store 0x0bdc#32 .W32,
          .fetch 0x001a#32 2, .store 0x0be0#32 .W32])
      ⟨⟨⟨rf, (words32ToBytes [old12, old16]).At 0x0bdc#32, {}⟩, 0⟩, []⟩ := by
  have hmem0 := words32ToBytes_two_sep old12 old16 0x0bdc#32
  rw [show (0x0bdc#32 : BitVec 32) + 4#32 = 0x0be0#32 by decide] at hmem0
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  kstep_bct ⟨.LUI .sp (.int64 1)⟩
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) = 0x1000#32 by
    decide]
  change Eventually _ _ (⟨⟨_, 0x04⟩, [.fetch 0x0000#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .sp .sp (.int64 (-1072))⟩
  rw [show (0x1000#32 : BitVec 32) + BitVec.setWidth 32 (-1072 : Int64).toBitVec = 0x0bd0#32 by
    decide]
  change Eventually _ _ (⟨⟨_, 0x08⟩, [.fetch 0x0000#32 4, .fetch 0x0004#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.LUI .x26 (.int64 2046)⟩
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 2046) <<< 12) = 0x007fe000#32
    by decide]
  change Eventually _ _ (⟨⟨_, 0x0c⟩, [.fetch 0x0000#32 4, .fetch 0x0004#32 4,
    .fetch 0x0008#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x26 .x26 (.int64 1)⟩
  rw [show (0x007fe000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = mldsaQ32 by decide]
  change Eventually _ _ (⟨⟨_, 0x10⟩, [.fetch 0x0000#32 4, .fetch 0x0004#32 4,
    .fetch 0x0008#32 4, .fetch 0x000c#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.LUI .x27 (.int64 14338)⟩
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 14338) <<< 12) = 0x03802000#32
    by decide]
  change Eventually _ _ (⟨⟨_, 0x14⟩, [.fetch 0x0000#32 4, .fetch 0x0004#32 4,
    .fetch 0x0008#32 4, .fetch 0x000c#32 4, .fetch 0x0010#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x27 .x27 (.int64 1)⟩
  rw [show (0x03802000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = mldsaQInv32 by
    decide]
  change Eventually _ _ (⟨⟨_, 0x18⟩, [.fetch 0x0000#32 4, .fetch 0x0004#32 4,
    .fetch 0x0008#32 4, .fetch 0x000c#32 4, .fetch 0x0010#32 4, .fetch 0x0014#32 4]⟩ :
    MachineStateCT 32)
  kstep_bct ⟨.SW .x0 ⟨.sp, .int64 12⟩⟩
  change (MachineData.store _ 0x0bdc#32 (mw := .W32) _ _).All _
  have hmem0' : (words32ToBytes [old12, old16]).At 0x0bdc#32 =⋆
      Eq ((UInt32.ofBitVec old12).At 0x0bdc#32) ⋆
        (Eq ((UInt32.ofBitVec old16).At 0x0be0#32) ⋆ Std.ExtHashMap.emp) := by
    rwa [← Std.ExtHashMap.sep_assoc]
  refine store_all_u32_sep_cont (old := UInt32.ofBitVec old12) hmem0' (by decide) fun dm1 hdm1 => ?_
  kstep_bct_norm
  change Eventually _ _ (⟨⟨{ regs := _, dmem := dm1, csrs := {} }, 0x1a⟩,
    [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4, .fetch 0x000c#32 4,
     .fetch 0x0010#32 4, .fetch 0x0014#32 4, .fetch 0x0018#32 2, .store 0x0bdc#32 .W32]⟩ :
    MachineStateCT 32)
  kstep_bct ⟨.SW .x0 ⟨.sp, .int64 16⟩⟩
  change (MachineData.store _ 0x0be0#32 (mw := .W32) _ _).All _
  have hdm1' : dm1 =⋆ Eq ((UInt32.ofBitVec old16).At 0x0be0#32) ⋆
      (Eq ((UInt32.ofBitVec ((0#32 : BitVec 32).setWidth 32)).At 0x0bdc#32) ⋆
        Std.ExtHashMap.emp) := by
    rwa [Std.ExtHashMap.sep_comm_l] at hdm1
  refine store_all_u32_sep_cont (old := UInt32.ofBitVec old16) hdm1' (by decide) fun dm2 hdm2 => ?_
  kstep_bct_norm
  have hdm2' : dm2 =⋆ Eq ((UInt32.ofBitVec 0#32).At 0x0bdc#32) ⋆
      Eq ((UInt32.ofBitVec 0#32).At 0x0be0#32) ⋆ Std.ExtHashMap.emp := by
    rw [show UInt32.ofBitVec ((0#32 : BitVec 32).setWidth 32) = UInt32.ofBitVec 0#32 by decide]
      at hdm2
    rw [Std.ExtHashMap.sep_assoc]
    rwa [Std.ExtHashMap.sep_comm_l] at hdm2
  exact .done _ ⟨by dsimp only; decide, ⟨rfl, hdm2'⟩, rfl⟩

private theorem int64_setWidth32_zext (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

private theorem step_caddi_a0_m1 {subr : ByteArray} {base pc0 pc1 : BitVec 32}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd1 : fetchDecode Config.rv32imc subr base (Int64.ofBitVec (pc0.zeroExtend 64)) =
      some (2, ⟨.ADDI .a0 .a0 (.int64 (-1))⟩))
    (hpc1 : pc0 + 2#32 = pc1)
    (hnext : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base) Q
      ⟨⟨{ d with regs := d.regs.set .a0 (d.regs.X10 + 0xffffffff#32) },
        Int64.ofBitVec (pc1.zeroExtend 64)⟩, tr ++ [.fetch pc0 2]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base) Q
      ⟨⟨d, Int64.ofBitVec (pc0.zeroExtend 64)⟩, tr⟩ := by
  have hm1 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by decide
  refine byteStepCT_fetch_step hfd1 ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
    ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc, Config.bits,
    Xlen.bits, Kraken.Effects.All]
  rw [int64_setWidth32_zext pc0, hpc1, hm1]
  exact hnext

private theorem step_cbeqz_a0_nt {subr : ByteArray} {base pc1 pc2 : BitVec 32}
    {disp : Int64} {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd2 : fetchDecode Config.rv32imc subr base (Int64.ofBitVec (pc1.zeroExtend 64)) =
      some (2, ⟨.BEQ .a0 .x0 (.int64 disp)⟩))
    (hpc2 : pc1 + 2#32 = pc2)
    (hne : d.regs.X10 ≠ 0#32)
    (hnext : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base) Q
      ⟨⟨d, Int64.ofBitVec (pc2.zeroExtend 64)⟩, tr ++ [.fetch pc1 2, .branch false]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base) Q
      ⟨⟨d, Int64.ofBitVec (pc1.zeroExtend 64)⟩, tr⟩ := by
  refine byteStepCT_fetch_step hfd2 ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp]
  simp only [RegFile.get, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
    Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
    int64_setWidth32_zext pc1, hpc2, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  exact hnext

/-- Reusable 2-instruction stepper for `c.addi a0, -1` followed by untaken `c.beqz a0, disp`
(`sz1 = 2`, `sz2 = 2`) in the `w6_p0` / `w6_p1` 9-way dispatch cascade. -/
theorem step_caddi_a0_m1_cbeqz_nt {subr : ByteArray} {base pc0 pc1 pc2 : BitVec 32}
    {disp : Int64} {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd1 : fetchDecode Config.rv32imc subr base (Int64.ofBitVec (pc0.zeroExtend 64)) =
      some (2, ⟨.ADDI .a0 .a0 (.int64 (-1))⟩))
    (hfd2 : fetchDecode Config.rv32imc subr base (Int64.ofBitVec (pc1.zeroExtend 64)) =
      some (2, ⟨.BEQ .a0 .x0 (.int64 disp)⟩))
    (hpc1 : pc0 + 2#32 = pc1) (hpc2 : pc1 + 2#32 = pc2)
    (hne : d.regs.X10 + 0xffffffff#32 ≠ 0#32)
    (hnext : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base) Q
      ⟨⟨{ d with regs := d.regs.set .a0 (d.regs.X10 + 0xffffffff#32) },
        Int64.ofBitVec (pc2.zeroExtend 64)⟩,
        tr ++ [.fetch pc0 2, .fetch pc1 2, .branch false]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base) Q
      ⟨⟨d, Int64.ofBitVec (pc0.zeroExtend 64)⟩, tr⟩ :=
  step_caddi_a0_m1 hfd1 hpc1 (step_cbeqz_a0_nt hfd2 hpc2 hne (by simpa [List.append_assoc] using
    hnext))

theorem w6Poly_sub_ne {op : BitVec 4} (hOp : 9 ≤ op.toNat) {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    op.zeroExtend 32 - BitVec.ofNat 32 k ≠ 0#32 := by
  intro heq
  have htn := congrArg BitVec.toNat heq
  have hlt : op.toNat < 16 := op.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at htn
  omega

theorem w6Poly_step_add (op : BitVec 4) (k : Nat) :
    (op.zeroExtend 32 - BitVec.ofNat 32 k) + 0xffffffff#32 =
      op.zeroExtend 32 - BitVec.ofNat 32 (k + 1) := by
  have : BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [this]
  wnf_omega

/-- Shared 12-byte command-decode sub-image (`andi a0, s0, 15; srli a1, s0, 4; sw a1, 4(sp)`)
identical in both `w6_p0` (`@ 0x0028`) and `w6_p1` (`@ 0x0030`). -/
def w6PolyDecSubr : ByteArray :=
  ByteArray.mk #[0x13, 0x75, 0xf4, 0x00, 0x93, 0x55, 0x44, 0x00, 0x23, 0x22, 0xb1, 0x00]

/-- Shared `w6_p0` / `w6_p1` 3-step command-decode + stack-store proof at `base` (`0x28`/`0x30`). -/
theorem w6Poly_dec_ev (base : BitVec 32) (hBase : base = 0x0028#32 ∨ base = 0x0030#32)
    (rf : RegFile 32) (oldW : BitVec 32) (op : BitVec 4) (arg : BitVec 28)
    (hs0 : rf.get .s0 = encodeBioOnlyPolyCmd (.halt op arg)) (hsp : rf.get .sp = 0x0bd0#32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6PolyDecSubr base)
      (fun st => st.ms.pc = Int64.ofBitVec ((base + 12#32).zeroExtend 64) ∧
        (st.ms.data.regs = (rf.set .a0 (op.zeroExtend 32)).set .a1 (arg.zeroExtend 32) ∧
         (st.ms.data.dmem =⋆ Eq ((words32ToBytes [arg.zeroExtend 32]).At 0x0bd4#32) ⋆
           Std.ExtHashMap.emp)) ∧
        st.leak = [] ++ [.fetch base 4, .fetch (base + 4#32) 4, .fetch (base + 8#32) 4,
          .store 0x0bd4#32 .W32])
      ⟨⟨⟨rf, (words32ToBytes [oldW]).At 0x0bd4#32, {}⟩,
        Int64.ofBitVec (base.zeroExtend 64)⟩, []⟩ := by
  have hLo : encodeBioOnlyPolyCmd (.halt op arg) &&& 15#32 = op.zeroExtend 32 := by
    unfold encodeBioOnlyPolyCmd BioOnlyPolyCmd.opcode BioOnlyPolyCmd.arg
    wnf_omega
  have hHi : encodeBioOnlyPolyCmd (.halt op arg) >>> 4 = arg.zeroExtend 32 := by
    unfold encodeBioOnlyPolyCmd BioOnlyPolyCmd.opcode BioOnlyPolyCmd.arg
    wnf_omega
  have hmem0 : (words32ToBytes [oldW]).At 0x0bd4#32 =⋆
      Eq ((UInt32.ofBitVec oldW).At 0x0bd4#32) ⋆ Std.ExtHashMap.emp := by
    rw [words32ToBytes_singleton_at]
    exact mem_sep_emp _
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  dsimp only [RegFile.get] at hs0 hsp
  subst hs0
  subst hsp
  rcases hBase with rfl | rfl <;> (
    kstep_bct ⟨.ANDI .a0 .s0 (.int64 15)⟩
    rw [show BitVec.setWidth 32 (Int64.toBitVec 15) = 15#32 by decide, hLo]
    kstep_bct ⟨.SRLI .a1 .s0 4⟩
    rw [show (encodeBioOnlyPolyCmd (.halt op arg)).ushiftRight (4 % 32) = arg.zeroExtend 32 by
      simpa [BitVec.ushiftRight_eq'] using hHi]
    kstep_bct ⟨.SW .a1 ⟨.sp, .int64 4⟩⟩
    change (MachineData.store _ 0x0bd4#32 (mw := .W32) _ _).All _
    refine store_all_u32_sep_cont (old := UInt32.ofBitVec oldW) hmem0 (by decide) fun dm1 hdm1 => ?_
    kstep_bct_norm
    rw [show UInt32.ofBitVec ((arg.zeroExtend 32).setWidth 32) =
        UInt32.ofBitVec (arg.zeroExtend 32) by simp [BitVec.setWidth_eq],
      ← words32ToBytes_singleton_at] at hdm1
    exact .done _ ⟨by dsimp only; decide, ⟨rfl, hdm1⟩, by
      dsimp only
      simp only [int64_setWidth32_zext]
      rfl⟩)

/-- Shared 1-instruction `c.li a4, 4` / `addi a4, x0, 4` step helper. -/
theorem w6Poly_ev_a4_4 {subr : ByteArray} {base : BitVec 32} {sz : Nat}
    (hfd : fetchDecode Config.rv32imc subr base (Int64.ofBitVec (base.zeroExtend 64)) =
      some (sz, ⟨.ADDI .a4 .x0 (.int64 4)⟩))
    (rf : RegFile 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base)
      (fun st => st.ms.pc = Int64.ofBitVec ((base + BitVec.ofNat 32 sz).zeroExtend 64) ∧
        st.ms.data.regs = rf.set .a4 4#32 ∧ st.leak = [] ++ [.fetch base sz])
      ⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec (base.zeroExtend 64)⟩, []⟩ := by
  refine byteStepCT_fetch_step hfd ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
    ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Config.rv32imc, Config.bits,
    Xlen.bits, Kraken.Effects.All]
  rw [int64_setWidth32_zext base,
    show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 4) = 4#32 by decide]
  exact .done _ ⟨rfl, rfl, rfl⟩

/-- Leak trace emitted by `n` untaken `(c.addi a0, -1; c.beqz a0, d)` pairs starting at `pc`. -/
def w6PolyDispLeak (pc : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | n + 1 => [.fetch pc 2, .fetch (pc + 2#32) 2, .branch false] ++ w6PolyDispLeak (pc + 4#32) n

/-- Recursive stepper chaining `disps.length` untaken `(c.addi a0, -1; c.beqz a0, disp)` pairs! -/
theorem step_caddi_a0_m1_cbeqz_chain {subr : ByteArray} {base : BitVec 32}
    {rf : RegFile 32} {op : BitVec 4} (hOp : 9 ≤ op.toNat)
    (disps : List Int64) (pc : BitVec 32) (k : Nat) (tr : LeakTrace 32)
    (Q : MachineStateCT 32 → Prop)
    (hk8 : k + disps.length ≤ 8)
    (hfd : ∀ (i : Nat) (hi : i < disps.length),
      fetchDecode Config.rv32imc subr base
        (Int64.ofBitVec ((pc + BitVec.ofNat 32 (4 * i)).zeroExtend 64)) =
        some (2, ⟨.ADDI .a0 .a0 (.int64 (-1))⟩) ∧
      fetchDecode Config.rv32imc subr base
        (Int64.ofBitVec ((pc + BitVec.ofNat 32 (4 * i + 2)).zeroExtend 64)) =
        some (2, ⟨.BEQ .a0 .x0 (.int64 disps[i])⟩))
    (ha0 : rf.X10 = op.zeroExtend 32 - BitVec.ofNat 32 k)
    (hnext : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base) Q
      ⟨⟨{ regs := rf.set .a0 (op.zeroExtend 32 - BitVec.ofNat 32 (k + disps.length)),
          dmem := ∅, csrs := {} },
        Int64.ofBitVec ((pc + BitVec.ofNat 32 (4 * disps.length)).zeroExtend 64)⟩,
        tr ++ w6PolyDispLeak pc disps.length⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base) Q
      ⟨⟨⟨rf, ∅, {}⟩, Int64.ofBitVec (pc.zeroExtend 64)⟩, tr⟩ := by
  induction disps generalizing rf pc k tr with
  | nil =>
    have hEq : rf.set .a0 (op.zeroExtend 32 - BitVec.ofNat 32 k) = rf := by
      cases rf
      simp only [RegFile.set]
      congr 1
      exact ha0.symm
    simpa [w6PolyDispLeak, hEq] using hnext
  | cons disp rest ih =>
    have ⟨hf1, hf2⟩ := hfd 0 (Nat.zero_lt_succ _)
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add, List.getElem_cons_zero] at hf1 hf2
    have hk8' : k + 1 + rest.length ≤ 8 := by
      simp only [List.length_cons] at hk8
      omega
    refine step_caddi_a0_m1_cbeqz_nt (pc1 := pc + 2#32) (pc2 := pc + 4#32) (disp := disp)
      hf1 hf2 rfl (by wnf_omega)
      (by rw [ha0, w6Poly_step_add]; exact w6Poly_sub_ne hOp (by omega) (by omega)) ?_
    rw [ha0, w6Poly_step_add]
    refine ih (rf := rf.set .a0 (op.zeroExtend 32 - BitVec.ofNat 32 (k + 1))) (pc := pc + 4#32)
      (k := k + 1) (tr := tr ++ [.fetch pc 2, .fetch (pc + 2#32) 2, .branch false])
      hk8' (fun i hi => ?_) rfl ?_
    · have ⟨g1, g2⟩ := hfd (i + 1) (Nat.succ_lt_succ hi)
      have h1 : pc + 4#32 + BitVec.ofNat 32 (4 * i) = pc + BitVec.ofNat 32 (4 * (i + 1)) := by
        wnf_omega
      have h2 : pc + 4#32 + BitVec.ofNat 32 (4 * i + 2) =
          pc + BitVec.ofNat 32 (4 * (i + 1) + 2) := by wnf_omega
      rw [h1, h2]
      exact ⟨g1, g2⟩
    · have hss : (rf.set .a0 (op.zeroExtend 32 - BitVec.ofNat 32 (k + 1))).set .a0
          (op.zeroExtend 32 - BitVec.ofNat 32 (k + 1 + rest.length)) =
          rf.set .a0 (op.zeroExtend 32 - BitVec.ofNat 32 (k + (rest.length + 1))) := by
        have hnat : k + 1 + rest.length = k + (rest.length + 1) := by omega
        rw [hnat]
        cases rf
        rfl
      have hpc4 : pc + 4#32 + BitVec.ofNat 32 (4 * rest.length) =
          pc + BitVec.ofNat 32 (4 * (rest.length + 1)) := by wnf_omega
      simpa only [hss, hpc4, w6PolyDispLeak, List.append_assoc, List.length_cons] using hnext

theorem w6Poly_op_ne_zero {op : BitVec 4} (hOp : 9 ≤ op.toNat) :
    op.zeroExtend 32 ≠ 0#32 := by
  intro heq
  have htn := congrArg BitVec.toNat heq
  have hlt : op.toNat < 16 := op.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at htn
  omega

theorem rel_reg_pres {cid : CoreId} {img : ByteArray} {c₀ c₁ : BioCoreState}
    {sh₁ : BioSharedState} {ks₁ : MachineState 32} {r r' : Reg} {w : BitVec 32}
    (hrel : BioKrakenRelScratch cid img 0#32 c₁ sh₁ ks₁)
    (hreg : ks₁.data.regs = c₀.toScratchRegFile.set r' w)
    (hr : r.toNat < 16) (hne : r' ≠ r) : c₁.regs.get r = c₀.regs.get r := by
  rw [← hrel.regsEq r hr, hreg, RegFile.get_set_of_ne _ hne, c₀.toScratchRegFile_get_lt16 hr]

theorem rel_x26_pres {cid : CoreId} {img : ByteArray} {c₀ c₁ : BioCoreState}
    {sh₁ : BioSharedState} {ks₁ : MachineState 32} {r' : Reg} {w : BitVec 32}
    (hrel : BioKrakenRelScratch cid img 0#32 c₁ sh₁ ks₁)
    (hreg : ks₁.data.regs = c₀.toScratchRegFile.set r' w)
    (hne : r' ≠ .x26) : c₁.gpioMask = c₀.gpioMask := by
  rw [← hrel.x26Eq, hreg, RegFile.get_set_of_ne _ hne, c₀.toScratchRegFile_get_x26]

theorem rel_x27_pres {cid : CoreId} {img : ByteArray} {c₀ c₁ : BioCoreState}
    {sh₁ : BioSharedState} {ks₁ : MachineState 32} {r' : Reg} {w : BitVec 32}
    (hrel : BioKrakenRelScratch cid img 0#32 c₁ sh₁ ks₁)
    (hreg : ks₁.data.regs = c₀.toScratchRegFile.set r' w)
    (hne : r' ≠ .x27) : c₁.eventMask = c₀.eventMask := by
  rw [← hrel.x27Eq, hreg, RegFile.get_set_of_ne _ hne, c₀.toScratchRegFile_get_x27]

/-- Shared 3-step `w6Poly_dec_ev` lifted to `CoreIoExec` for BOTH `w6_p0` (`@ 0x0028`) and
`w6_p1` (`@ 0x0030`). -/
theorem w6Poly_dec_coreIoExec {cid : CoreId} {role : BioOnlyRole} {base : BitVec 32}
    (hRole : (cid = 2 ∧ role = .p0 ∧ base = 0x0028#32) ∨
      (cid = 3 ∧ role = .p1 ∧ base = 0x0030#32))
    {op : BitVec 4} {arg : BitVec 28}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} (k0 k1 k2 : BitVec 30)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = base)
    (hcode : bioCodeMatchesImage cid sh₀ (bioImageTextBytes (bioOnlyImg role)) 0#32)
    (hIm : BioFullImemLoaded (bioOnlyImg role) (sh₀.imems.get cid))
    (hs0 : c₀.regs.get .s0 = encodeBioOnlyPolyCmd (.halt op arg))
    (hsp : c₀.regs.get .sp = 0x0bd0#32) :
    ∃ c₁ sh₁ ks₁,
      CoreIoExec cid c₀ sh₀ [k0, k1, k2] c₁ sh₁ [] [base, base + 4#32, base + 8#32] ∧
      BioKrakenRelScratch cid (bioImageTextBytes (bioOnlyImg role)) 0#32 c₁ sh₁ ks₁ ∧
      c₁.pc = base + 12#32 ∧
      ks₁.data.regs = (c₀.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1
        (arg.zeroExtend 32) ∧
      (sh₁.imems.get cid).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
      BioFullImemLoaded (bioOnlyImg role) (sh₁.imems.get cid) := by
  have hSub : SubImageAt (bioImageTextBytes (bioOnlyImg role)) w6PolyDecSubr 0#32 base := by
    rcases hRole with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact subImageAt_of_checkBio (by decide +kernel)
  have hPure : BioImagePureRv32eScratch w6PolyDecSubr base := by
    rcases hRole with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact bioImagePureRv32eScratch_of_check (by decide) (by decide)
  have hTxt : (bioImageTextBytes (bioOnlyImg role)).size ≤ (0x0bd4#32 : BitVec 32).toNat := by
    rw [bioImageTextBytes_size_eq]
    rcases hRole with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have hevBase : base.getLsbD 0 = false := by
    rcases hRole with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  obtain ⟨hrel, hloc⟩ := mkRelWords (cid := cid) (c := c₀) (sh := sh₀) (addr := 0x0bd4#32)
    (n := 1) hnt hnp (hpc ▸ hevBase) hcode (by decide) (by decide) hTxt
  rw [hpc] at hrel
  let old4 := bioReadWord32 cid sh₀ 0x0bd4#32
  have hRbw : readBioWords cid sh₀ 0x0bd4#32 1 = [old4] := rfl
  rw [hRbw] at hrel hloc
  obtain ⟨c₁, sh₁, ks₁, hIo, hrel₁, hpc₁, hPost, _, hoff⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms =>
        ms.data.regs = (c₀.toScratchRegFile.set .a0 (op.zeroExtend 32)).set .a1
          (arg.zeroExtend 32) ∧
        (ms.data.dmem =⋆ Eq ((words32ToBytes [arg.zeroExtend 32]).At 0x0bd4#32) ⋆
          Std.ExtHashMap.emp))
      hSub hPure hrel hloc
      (w6Poly_dec_ev base (by rcases hRole with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)
        c₀.toScratchRegFile old4 op arg
        (by rw [c₀.toScratchRegFile_get_lt16 (by decide)]; exact hs0)
        (by rw [c₀.toScratchRegFile_get_lt16 (by decide)]; exact hsp))
  have hIm₁ : BioFullImemLoaded (bioOnlyImg role) (sh₁.imems.get cid) :=
    fullImemLoaded_preserved_above (wLo := 0x2f5) hIm hoff
      (by have := bioImageTextWords_length_le (bioOnlyImg role)
          have : regionsHwCount (bioOnlyImg role).textRegions ≤ 1220 := by
            rcases hRole with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
          omega)
      (by rcases hRole with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide +kernel) (by simp)
  exact ⟨c₁, sh₁, ks₁, by simpa [fetchPcsOfLeak] using hIo [k0, k1, k2] rfl, hrel₁,
    pc_of_rel_eq hrel₁ hpc₁, hPost.1,
    imem_readWord_of_rel_oneWord (widx := 0x2f5) (by decide) hrel₁ hPost.2, hIm₁⟩

/-- Shared 8-step `_start` `CoreIoExec` prologue for BOTH `w6_p0` (Core 2) and `w6_p1` (Core 3). -/
theorem w6Poly_start_coreIoExec {cid : CoreId} {role : BioOnlyRole}
    (hRole : (cid = 2 ∧ role = .p0) ∨ (cid = 3 ∧ role = .p1))
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (k0 k1 k2 k3 k4 k5 k6 k7 : BitVec 30)
    (hReady : CoreResetReady c₀)
    (hIm : BioFullImemLoaded (bioOnlyImg role) (sh₀.imems.get cid)) :
    ∃ cA shA ksA,
      CoreIoExec cid c₀ sh₀ [k0, k1, k2, k3, k4, k5, k6, k7] cA shA []
        (fetchPcsOfLeak [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4,
          .fetch 0x000c#32 4, .fetch 0x0010#32 4, .fetch 0x0014#32 4, .fetch 0x0018#32 2,
          .store 0x0bdc#32 .W32, .fetch 0x001a#32 2, .store 0x0be0#32 .W32]) ∧
      BioKrakenRelScratch cid (bioImageTextBytes (bioOnlyImg role)) 0#32 cA shA ksA ∧
      cA.pc = 0x001c#32 ∧
      ksA.data.regs =
        ((c₀.toScratchRegFile.set .sp 0x0bd0#32).set .x26 mldsaQ32).set .x27 mldsaQInv32 ∧
      BioFullImemLoaded (bioOnlyImg role) (shA.imems.get cid) := by
  have hcode0 : bioCodeMatchesImage cid sh₀ (bioImageTextBytes (bioOnlyImg role)) 0#32 := by
    rcases hRole with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact mldsa1Bio_codeMatches_of_imemLoaded _ sh₀ (.bioOnly _) hIm.1
  have hTxtSz : (bioImageTextBytes (bioOnlyImg role)).size ≤ (0x0bdc#32 : BitVec 32).toNat := by
    rw [bioImageTextBytes_size_eq]
    rcases hRole with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨hrel0, hloc0⟩ := mkRelWords (cid := cid) (c := c₀) (sh := sh₀) (addr := 0x0bdc#32)
    (n := 2) hReady.2.1 hReady.2.2.1 (by rw [hReady.1]; decide) hcode0 (by decide) (by decide)
    hTxtSz
  rw [hReady.1, show Int64.ofBitVec ((0#32 : BitVec 32).zeroExtend 64) = 0 by decide] at hrel0
  let w12 := bioReadWord32 cid sh₀ 0x0bdc#32
  let w16 := bioReadWord32 cid sh₀ (0x0bdc#32 + 4#32)
  have hRbw : readBioWords cid sh₀ 0x0bdc#32 2 = [w12, w16] := rfl
  rw [hRbw] at hrel0 hloc0
  have hSub : SubImageAt (bioImageTextBytes (bioOnlyImg role)) w6PolyStartSubr 0#32 0#32 := by
    rcases hRole with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact subImageAt_of_checkBio (by decide +kernel)
  obtain ⟨cA, shA, ksA, hIoA, hrelA, hpcA, hPostA, _, hoffA⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms =>
        ms.data.regs = ((c₀.toScratchRegFile.set .sp 0x0bd0#32).set .x26 mldsaQ32).set .x27
          mldsaQInv32 ∧
        (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec 0#32).At 0x0bdc#32) ⋆
          Eq ((UInt32.ofBitVec 0#32).At 0x0be0#32) ⋆ Std.ExtHashMap.emp))
      hSub w6PolyStartSubr_pure hrel0 hloc0 (w6PolyStart_ev c₀.toScratchRegFile w12 w16)
  have hImA : BioFullImemLoaded (bioOnlyImg role) (shA.imems.get cid) :=
    fullImemLoaded_preserved_above (wLo := 0x2f7) hIm hoffA
      (by have h1 := bioImageTextWords_length_le (bioOnlyImg role)
          have h2 : regionsHwCount (bioOnlyImg role).textRegions ≤ 1220 := by
            rcases hRole with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          omega)
      (by rcases hRole with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel) (by simp)
  exact ⟨cA, shA, ksA, hIoA [k0, k1, k2, k3, k4, k5, k6, k7] rfl, hrelA,
    pc_of_rel_eq hrelA hpcA, hPostA.1, hImA⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
