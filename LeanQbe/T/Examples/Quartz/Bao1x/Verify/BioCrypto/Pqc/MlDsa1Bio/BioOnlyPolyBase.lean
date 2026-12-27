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

/-- Preserve `BioFullImemLoaded img` across any `bioOffDmemPreserved` step whose `dmem` is a
local-SRAM word slice starting at `4 * wLo` strictly above `.text` and `.rodata`. -/
theorem fullImemLoaded_preserved_above {cid : CoreId} {img : BioCryptoImage}
    {sh₀ sh₁ : BioSharedState} {ws : List (BitVec 32)} {wLo : Nat}
    (hIm : BioFullImemLoaded img (sh₀.imems.get cid))
    (hoff : bioOffDmemPreserved cid ((words32ToBytes ws).At (BitVec.ofNat 32 (4 * wLo))) sh₀ sh₁)
    (hTxt : (bioImageTextWords img).length ≤ wLo)
    (hRo : img.rodataBase / 4 + img.rodataWords.length ≤ wLo)
    (hFit : 4 * wLo + 4 * ws.length ≤ 0x1000) :
    BioFullImemLoaded img (sh₁.imems.get cid) := by
  have hWAddr : ∀ (k : Nat), k < 1024 → ∀ b < 4,
      0#20 ++ BitVec.ofNat 10 k ++ 0#2 + BitVec.ofNat 32 b = BitVec.ofNat 32 (4 * k + b) := by
    intro k hk b hb
    have hbase : (0#20 ++ BitVec.ofNat 10 k ++ 0#2).toNat = 4 * k := by
      simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hk,
        Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, hbase, BitVec.toNat_ofNat]
    omega
  have hNot : ∀ i : Nat, i < wLo →
      ∀ b < 4, BitVec.ofNat 32 (4 * i + b) ∉ (words32ToBytes ws).At (BitVec.ofNat 32 (4 * wLo)) :=
        by
    intro i hi b hb hmem
    rw [_root_.mem_At_iff, words32ToBytes_length] at hmem
    rcases hmem with ⟨k, hk, hEq⟩
    have htn := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    omega
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · exact (hoff.2.1 (BitVec.ofNat 10 i) fun b hb => by
      rw [hWAddr i (by omega) b hb]; exact hNot i (by omega) b hb).trans (hIm.1 i hi)
  · exact (hoff.2.1 (BitVec.ofNat 10 (img.rodataBase / 4 + i)) fun b hb => by
      rw [hWAddr (img.rodataBase / 4 + i) (by omega) b hb]
      exact hNot (img.rodataBase / 4 + i) (by omega) b hb).trans (hIm.2 i hi)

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

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
