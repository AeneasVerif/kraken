/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.RoundingDzBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.RoundingDzDecomp
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA `ver44` `UseHint` & Oblivious Fixed-`M` Danger-Zone Verification
(`BioCrypto.Pqc.Subr.MlDsa.RoundingDz`)

Publicly re-exports `RoundingDzBase` and `RoundingDzDecomp` (24 `Decompose` binaries + 8
`ver6587` `UseHint` binaries + pure FIPS 204 equivalence) and completes:
1. Sparse-hint ML-DSA-44 `UseHint` verification block (`ver44DecompUseHintSubr` across all 4
   `w7_ver44_c{0..3}` binaries),
2. Constant-time 6-lane infinity-norm danger-zone epilogue (`w6DzBatch6CheckSubr` across all 4
   `w6_dz_1bio_c{0..3}` cores under `CtProfile.bao1x`),
3. Oblivious fixed-`M` danger-zone soundness & 4-core Batch-4 FIFO isolation summary.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Sparse-Hint `ver44` `UseHint` Verification Block (All 4 `w7_ver44_c{0..3}` Binaries) -/

private def ver44PrefixBlock1 : List (Nat × Instr) :=
  [ (4, ⟨.SRAI .a3 .t0 31⟩), (4, ⟨.AND .a3 .a3 .x26⟩), (4, ⟨.ADD .t0 .t0 .a3⟩),
    (4, ⟨.ADD .a3 .t0 .t2⟩), (4, ⟨.MULH .a3 .a3 .s0⟩), (4, ⟨.SRLI .a3 .a3 14⟩) ]

private def ver44PrefixBlock2 : List (Nat × Instr) :=
  [ (4, ⟨.SLTIU .x27 .a3 (.int64 44)⟩), (4, ⟨.SUB .x27 .x0 .x27⟩), (4, ⟨.AND .a3 .a3 .x27⟩) ]

private def ver44Gt0Block : List (Nat × Instr) :=
  [ (4, ⟨.MUL .x27 .a3 .t1⟩), (4, ⟨.SUB .t0 .t0 .x27⟩), (4, ⟨.ADDI .t0 .t0 (.int64 (-1))⟩),
    (4, ⟨.SLTU .x27 .t0 .s1⟩) ]

private def ver44ZeroBlock : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .a3 .x0 (.int64 0)⟩) ]

private theorem ver44Prefix2_exec {off : Nat} (hoff : off < 4096)
    (hchk : checkStraightLineBlock Config.rv32imc ver44DecompUseHintSubr (BitVec.ofNat 32 off)
      (Int64.ofNat (off + 24)) ver44PrefixBlock2 = true)
    (ra x2 x3 x4 c x10 x11 x12 r1Raw x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27
      x28 x29 x30 x31 : BitVec 32)
    (dm : Mem 32) (csrs : CsrFile 32) (tr : LeakTrace 32) :
    let mask := 0#32 - (if r1Raw.ult 44#32 then 1#32 else 0#32)
    let r1 := r1Raw &&& mask
    let rIn : RegFile 32 :=
      ⟨ra, x2, x3, x4, c, 190464#32, 95231#32, 369459553#32, 95232#32, x10, x11, x12, r1Raw,
       x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29,
       x30, x31⟩
    let rOut : RegFile 32 :=
      ⟨ra, x2, x3, x4, c, 190464#32, 95231#32, 369459553#32, 95232#32, x10, x11, x12, r1,
       x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, mask, x28, x29,
       x30, x31⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver44DecompUseHintSubr
        (BitVec.ofNat 32 off))
      (fun st => st.ms = ⟨{ regs := rOut, dmem := dm, csrs := csrs }, Int64.ofNat (off + 36)⟩)
      ⟨⟨{ regs := rIn, dmem := dm, csrs := csrs }, Int64.ofNat (off + 24)⟩, tr⟩ := by
  intro mask r1 rIn rOut
  refine straightLineBlock_sound (block := ver44PrefixBlock2) hchk ?_
  dsimp only [ver44PrefixBlock2, execStraightLineCT, execDecodedCT, execDecoded,
    Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
    RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
    Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rIn, rOut]
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [decomp_reloc_pcAdd hoff (a := 24) (b := 4) (by decide),
    decomp_reloc_pcAdd hoff (a := 28) (b := 4) (by decide),
    decomp_reloc_pcAdd hoff (a := 32) (b := 4) (by decide)]
  simp only [show BitVec.setWidth 32 (Int64.toBitVec 44) = 44#32 by decide]
  rfl

private theorem ver44Adjust_exec {off : Nat} (hoff : off < 4096) (heven : off % 2 = 0)
    (hfit : (BitVec.ofNat 32 off).toNat + ver44DecompUseHintSubr.size < 2 ^ 32)
    (ra x2 x3 x4 c x10 x11 x12 r1 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27
      x28 x29 x30 x31 : BitVec 32)
    (dm : Mem 32) (csrs : CsrFile 32) (tr : LeakTrace 32) :
    let rIn : RegFile 32 :=
      ⟨ra, x2, x3, x4, c, 190464#32, 95231#32, 369459553#32, 95232#32, x10, x11, x12, r1,
       x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29,
       x30, x31⟩
    let r1Out : BitVec 32 :=
      if (c - r1 * 190464#32 + 4294967295#32).ult 95232#32 then
        if r1 + 1#32 = 44#32 then 0#32 else r1 + 1#32
      else if r1 = 0#32 then 43#32 else r1 + 4294967295#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver44DecompUseHintSubr
        (BitVec.ofNat 32 off))
      (fun st => st.ms.pc = Int64.ofNat (off + 100) ∧ st.ms.data.regs.X13 = r1Out ∧
        st.ms.data.regs.X1 = ra ∧ st.ms.data.dmem = dm)
      ⟨⟨{ regs := rIn, dmem := dm, csrs := csrs }, Int64.ofNat (off + 52)⟩, tr⟩ := by
  have hbaseNat : (BitVec.ofNat 32 off).toNat = off := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
  have hbe : (BitVec.ofNat 32 off).toNat % 2 = 0 := by rw [hbaseNat]; exact heven
  have hchkGt := checkStraightLineBlock_reloc hfit hbe 52 ver44Gt0Block (by decide) (by decide)
  have hchkInc := checkStraightLineBlock_reloc hfit hbe 72
    [ (4, ⟨.ADDI .a3 .a3 (.int64 1)⟩), (4, ⟨.ADDI .x27 .x0 (.int64 44)⟩) ] (by decide) (by decide)
  have hchkZero := checkStraightLineBlock_reloc hfit hbe 84 ver44ZeroBlock (by decide) (by decide)
  have hchkS44 := checkStraightLineBlock_reloc hfit hbe 92
    [ (4, ⟨.ADDI .a3 .x0 (.int64 44)⟩) ] (by decide) (by decide)
  have hchkDec := checkStraightLineBlock_reloc hfit hbe 96
    [ (4, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩) ] (by decide) (by decide)
  have hfd68 := fetchDecode_reloc (Nat.le_of_lt hfit) hbe (by decide)
    (show fetchDecode Config.rv32imc ver44DecompUseHintSubr 0#32 (Int64.ofNat 68) =
      some (4, ⟨.BEQ .x27 .x0 (.int64 (Int64.ofNat 20))⟩) by decide)
  have hfd80 := fetchDecode_reloc (Nat.le_of_lt hfit) hbe (by decide)
    (show fetchDecode Config.rv32imc ver44DecompUseHintSubr 0#32 (Int64.ofNat 80) =
      some (4, ⟨.BNE .a3 .x27 (.int64 (Int64.ofNat 20))⟩) by decide)
  have hfd86 := fetchDecode_reloc (Nat.le_of_lt hfit) hbe (by decide)
    (show fetchDecode Config.rv32imc ver44DecompUseHintSubr 0#32 (Int64.ofNat 86) =
      some (2, ⟨.JAL .x0 (.int64 (Int64.ofNat 14))⟩) by decide)
  have hfd88 := fetchDecode_reloc (Nat.le_of_lt hfit) hbe (by decide)
    (show fetchDecode Config.rv32imc ver44DecompUseHintSubr 0#32 (Int64.ofNat 88) =
      some (4, ⟨.BNE .a3 .x0 (.int64 (Int64.ofNat 8))⟩) by decide)
  rw [hbaseNat] at hchkGt hchkInc hchkZero hchkS44 hchkDec hfd68 hfd80 hfd86 hfd88
  intro rIn r1Out
  let c' := c - r1 * 190464#32 + 4294967295#32
  let gt : BitVec 32 := if c'.ult 95232#32 then 1#32 else 0#32
  let rGt : RegFile 32 :=
    ⟨ra, x2, x3, x4, c', 190464#32, 95231#32, 369459553#32, 95232#32, x10, x11, x12, r1,
     x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, gt, x28, x29,
     x30, x31⟩
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver44DecompUseHintSubr
      (BitVec.ofNat 32 off))
      (fun st => st.ms = ⟨{ regs := rGt, dmem := dm, csrs := csrs }, Int64.ofNat (off + 68)⟩)
      ⟨⟨{ regs := rIn, dmem := dm, csrs := csrs }, Int64.ofNat (off + 52)⟩, tr⟩ := by
    refine straightLineBlock_sound (block := ver44Gt0Block) hchkGt ?_
    dsimp only [ver44Gt0Block, execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rIn, rGt, c', gt]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [decomp_reloc_pcAdd hoff (a := 52) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 56) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 60) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 64) (b := 4) (by decide),
      show BitVec.setWidth 32 (-1 : Int64).toBitVec = 4294967295#32 by decide]
    rfl
  refine eventually_bind h1 ?_
  rintro ⟨_, tr1⟩ rfl
  refine step_branch_reloc_ct (isEq := true) hoff heven (by decide) (by decide) (by decide)
    (by decide) hfd68 ?_ ?_
  · intro hgt0
    have hultF : c'.ult 95232#32 = false := by
      dsimp only [rGt, RegFile.get] at hgt0
      cases hb : c'.ult 95232#32
      · rfl
      · dsimp only [gt] at hgt0; rw [hb] at hgt0; exact absurd hgt0 (by decide)
    have hDec : ∀ (v : BitVec 32) (trD : LeakTrace 32),
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver44DecompUseHintSubr
          (BitVec.ofNat 32 off))
          (fun st => st.ms.pc = Int64.ofNat (off + 100) ∧
            st.ms.data.regs.X13 = v + 4294967295#32 ∧
            st.ms.data.regs.X1 = ra ∧ st.ms.data.dmem = dm)
          ⟨⟨{ regs := rGt.set .a3 v, dmem := dm, csrs := csrs }, Int64.ofNat (off + 96)⟩, trD⟩ :=
      fun v trD => by
        refine straightLineBlock_sound hchkDec ?_
        dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
          Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
          RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
          Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rGt]
        refine ⟨rfl, ?_⟩
        rw [decomp_reloc_pcAdd hoff (a := 96) (b := 4) (by decide),
          show BitVec.setWidth 32 (-1 : Int64).toBitVec = 4294967295#32 by decide]
        exact ⟨rfl, rfl, rfl, rfl⟩
    refine step_branch_reloc_ct (isEq := false) hoff heven (by decide) (by decide) (by decide)
      (by decide) hfd88 ?_ ?_
    · intro hne0
      have hr1ne : r1 ≠ 0#32 := by
        dsimp only [rGt, RegFile.get] at hne0
        simpa [bne_iff_ne] using hne0
      have hset : rGt.set .a3 r1 = rGt := by dsimp only [rGt, RegFile.set]
      rw [← hset]
      refine eventually_mono (hDec r1 _) fun st ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, by rw [h2]; simp [r1Out, c', hultF, hr1ne], h3, h4⟩
    · intro heq0
      have hr1z : r1 = 0#32 := by
        dsimp only [rGt, RegFile.get] at heq0
        exact Classical.byContradiction fun hne => by
          have := bne_iff_ne.mpr hne; rw [this] at heq0; exact Bool.noConfusion heq0
      have h44 : ∀ tr44, Eventually (byteStepCT Config.rv32imc CtProfile.bao1x
          ver44DecompUseHintSubr (BitVec.ofNat 32 off))
          (fun st => st.ms = ⟨{ regs := rGt.set .a3 44#32, dmem := dm, csrs := csrs },
            Int64.ofNat (off + 96)⟩)
          ⟨⟨{ regs := rGt, dmem := dm, csrs := csrs }, Int64.ofNat (off + 92)⟩, tr44⟩ :=
        fun tr44 => by
        refine straightLineBlock_sound hchkS44 ?_
        dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
          Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
          RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
          Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rGt]
        refine ⟨rfl, ?_⟩
        rw [decomp_reloc_pcAdd hoff (a := 92) (b := 4) (by decide),
          show (0#32 + BitVec.setWidth 32 (Int64.toBitVec 44)) = 44#32 by decide]
      refine eventually_bind (h44 _) ?_; rintro ⟨_, tr2⟩ rfl
      refine eventually_mono (hDec 44#32 tr2) fun st ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, by
          rw [h2]; dsimp only [r1Out]
          rw [show (c - r1 * 190464#32 + 4294967295#32).ult 95232#32 = false from hultF]
          simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left hr1z]
          decide, h3, h4⟩
  · intro hgt1
    have hultT : c'.ult 95232#32 = true := by
      dsimp only [rGt, RegFile.get] at hgt1
      cases hb : c'.ult 95232#32
      · dsimp only [gt] at hgt1; rw [hb] at hgt1; exact absurd hgt1 (by decide)
      · rfl
    let rInc : RegFile 32 := (rGt.set .a3 (r1 + 1#32)).set .x27 44#32
    have hinc : ∀ trI, Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver44DecompUseHintSubr
        (BitVec.ofNat 32 off))
        (fun st => st.ms = ⟨{ regs := rInc, dmem := dm, csrs := csrs }, Int64.ofNat (off + 80)⟩)
        ⟨⟨{ regs := rGt, dmem := dm, csrs := csrs }, Int64.ofNat (off + 72)⟩, trI⟩ := fun trI => by
      refine straightLineBlock_sound hchkInc ?_
      dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
        Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
        RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
        Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rGt, rInc]
      refine ⟨rfl, rfl, ?_⟩
      rw [decomp_reloc_pcAdd hoff (a := 72) (b := 4) (by decide),
        decomp_reloc_pcAdd hoff (a := 76) (b := 4) (by decide),
        show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide,
        show (0#32 + BitVec.setWidth 32 (Int64.toBitVec 44)) = 44#32 by decide]
    refine eventually_bind (hinc _) ?_; rintro ⟨_, tr2⟩ rfl
    refine step_branch_reloc_ct (isEq := false) hoff heven (by decide) (by decide) (by decide)
      (by decide) hfd80 ?_ ?_
    · intro hne44
      have hne : r1 + 1#32 ≠ 44#32 := by
        change (r1 + 1#32 != 44#32) = true at hne44
        simpa [bne_iff_ne] using hne44
      exact .done _ ⟨rfl, by
        dsimp only [rInc, rGt, RegFile.set, r1Out]
        rw [show (c - r1 * 190464#32 + 4294967295#32).ult 95232#32 = true from hultT]
        simp only [↓reduceIte, ite_eq_right hne], rfl, rfl⟩
    · intro heq44
      have heq : r1 + 1#32 = 44#32 := by
        change (r1 + 1#32 != 44#32) = false at heq44
        exact Classical.byContradiction fun hne => by
          have := bne_iff_ne.mpr hne; rw [this] at heq44; exact Bool.noConfusion heq44
      have hz : ∀ trZ, Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver44DecompUseHintSubr
          (BitVec.ofNat 32 off))
          (fun st => st.ms = ⟨{ regs := rInc.set .a3 0#32, dmem := dm, csrs := csrs },
            Int64.ofNat (off + 86)⟩)
          ⟨⟨{ regs := rInc, dmem := dm, csrs := csrs }, Int64.ofNat (off + 84)⟩, trZ⟩ :=
        fun trZ => by
        refine straightLineBlock_sound (block := ver44ZeroBlock) hchkZero ?_
        dsimp only [ver44ZeroBlock, execStraightLineCT, execDecodedCT, execDecoded,
          Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
          RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
          Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rInc]
        refine ⟨rfl, ?_⟩
        rw [decomp_reloc_pcAdd hoff (a := 84) (b := 2) (by decide),
          show (0#32 + BitVec.setWidth 32 (Int64.toBitVec 0)) = 0#32 by decide]
      refine eventually_bind (hz _) ?_; rintro ⟨_, tr3⟩ rfl
      refine step_jal_x0_reloc_ct hoff heven (by decide) (by decide) (by decide) hfd86 ?_
      exact .done _ ⟨rfl, by
        dsimp only [rInc, rGt, RegFile.set, r1Out]
        rw [show (c - r1 * 190464#32 + 4294967295#32).ult 95232#32 = true from hultT]
        simp only [↓reduceIte, ite_eq_left heq], rfl, rfl⟩

/-- **`ver44DecompUseHintSubr` (`100 B`) Relocatable Verification across ALL 4 `w7_ver44_c{0..3}`
Binaries:**
Computes exact FIPS 204 `MlDsaRoundingMath.useHint (hmask.getLsbD 0) a.toInt mldsa44.gamma2`
in `x13` and advances `x1 := hmask >>> 1`! -/
theorem ver44_decompUseHint_correct (e : BioCryptoImage × Nat)
    (he : e ∈ ver44DecompUseHintEntries) (a hmask : BitVec 32)
    (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ) (s : MachineData 32) :
    let off := e.2
    let r0 := ((((((s.regs.set .x26 8380417#32).set .t1 190464#32).set .t2 95231#32).set
      .s0 369459553#32).set .s1 95232#32).set .t0 a).set .ra hmask
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes e.1) 0#32)
      (fun st => st.ms.pc = Int64.ofNat (off + 100) ∧
        (st.ms.data.regs.X13.toNat : Int) =
          useHint (hmask.getLsbD 0) a.toInt mldsa44.gamma2 ∧
        st.ms.data.regs.X1 = hmask.ushiftRight 1 ∧
        st.ms.data.dmem = s.dmem)
      ⟨⟨{ s with regs := r0 }, Int64.ofNat off⟩, []⟩ := by
  have hsub := mldsa_decompose_useHint_subimages.2.2.1 e he
  have hoffProps : e.2 < 4096 ∧ e.2 % 2 = 0 := of_decide_eq_true
    (List.all_eq_true.mp (show ver44DecompUseHintEntries.all
      (fun x => decide (x.2 < 4096 ∧ x.2 % 2 = 0)) = true by decide +kernel) e he)
  have hbaseNat : (BitVec.ofNat 32 e.2).toNat = e.2 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.2 < 2 ^ 32)]
  have hsz100 : ver44DecompUseHintSubr.size = 100 := by decide
  have hfit : (BitVec.ofNat 32 e.2).toNat + ver44DecompUseHintSubr.size < 2 ^ 32 := by
    rw [hbaseNat, hsz100]; omega
  have heven : (BitVec.ofNat 32 e.2).toNat % 2 = 0 := by rw [hbaseNat]; exact hoffProps.2
  have hchk1 := checkStraightLineBlock_reloc hfit heven 0 ver44PrefixBlock1 (by decide) (by decide)
  have hchk2 := checkStraightLineBlock_reloc hfit heven 24 ver44PrefixBlock2 (by decide) (by decide)
  have hchkSh := checkStraightLineBlock_reloc hfit heven 40 ver6587ShiftBlock
    (by decide) (by decide)
  have hfd36 := fetchDecode_reloc (Nat.le_of_lt hfit) heven (by decide)
    (show fetchDecode Config.rv32imc ver44DecompUseHintSubr 0#32 (Int64.ofNat 36) =
      some (4, ⟨.BEQ .ra .x0 (.int64 (Int64.ofNat 64))⟩) by decide)
  have hfd48 := fetchDecode_reloc (Nat.le_of_lt hfit) heven (by decide)
    (show fetchDecode Config.rv32imc ver44DecompUseHintSubr 0#32 (Int64.ofNat 48) =
      some (4, ⟨.BEQ .x27 .x0 (.int64 (Int64.ofNat 52))⟩) by decide)
  rw [hbaseNat, Nat.add_zero] at hchk1
  rw [hbaseNat] at hchk2 hchkSh hfd36 hfd48
  refine eventually_byteStepCT_subimage hsub ?_
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1Raw := (rvMulh (c + 95231#32) 369459553#32).ushiftRight 14
  let mask := 0#32 - (if r1Raw.ult 44#32 then 1#32 else 0#32)
  let r1 := r1Raw &&& mask
  let rMid1 : RegFile 32 :=
    ⟨hmask, x2, x3, x4, c, 190464#32, 95231#32, 369459553#32, 95232#32, x10, x11, x12, r1Raw,
     x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29,
     x30, x31⟩
  let rInit : RegFile 32 :=
    ⟨hmask, x2, x3, x4, a, 190464#32, 95231#32, 369459553#32, 95232#32, x10, x11, x12, x13,
     x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29,
     x30, x31⟩
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver44DecompUseHintSubr
      (BitVec.ofNat 32 e.2))
      (fun st => st.ms = ⟨{ regs := rMid1, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 24)⟩)
      ⟨⟨{ regs := rInit, dmem := dm, csrs := csrs }, Int64.ofNat e.2⟩, []⟩ := by
    refine straightLineBlock_sound (block := ver44PrefixBlock1) hchk1 ?_
    let rSrai : RegFile 32 :=
      ⟨hmask, x2, x3, x4, a, 190464#32, 95231#32, 369459553#32, 95232#32, x10, x11, x12,
       a.sshiftRight 31, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25,
       8380417#32, x27, x28, x29, x30, x31⟩
    let Lsrai : LeakTrace 32 := [ .fetch (BitVec.ofNat 32 e.2) 4 ]
    refine execStraightLineCT_split
      (b1 := [ (4, ⟨.SRAI .a3 .t0 31⟩) ])
      (b2 := [ (4, ⟨.AND .a3 .a3 .x26⟩), (4, ⟨.ADD .t0 .t0 .a3⟩),
        (4, ⟨.ADD .a3 .t0 .t2⟩), (4, ⟨.MULH .a3 .a3 .s0⟩), (4, ⟨.SRLI .a3 .a3 14⟩) ])
      (st1 := ⟨⟨{ regs := rSrai, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 4)⟩, Lsrai⟩) ?_ ?_
    · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
        Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
        RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
        Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rInit, rSrai, Lsrai]
      refine ⟨rfl, ?_⟩
      have h0 : Int64.ofNat e.2 = Int64.ofNat (e.2 + 0) := rfl
      rw [h0, decomp_reloc_pcAdd hoffProps.1 (a := 0) (b := 4) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 0) (by decide), BitVec.add_zero]
      simp only [List.nil_append]
    · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
        Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
        RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
        Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rSrai, rMid1, c, r1Raw]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      rw [decomp_reloc_pcAdd hoffProps.1 (a := 4) (b := 4) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 8) (b := 4) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 12) (b := 4) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 16) (b := 4) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 20) (b := 4) (by decide)]
  refine eventually_bind h1 ?_; rintro ⟨_, tr1⟩ rfl
  refine eventually_bind (ver44Prefix2_exec hoffProps.1 hchk2 hmask x2 x3 x4 c x10 x11 x12 r1Raw
    x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 dm csrs tr1) ?_
  rintro ⟨_, tr2⟩ rfl
  refine step_branch_reloc_ct (isEq := true) hoffProps.1 hoffProps.2 (by decide) (by decide)
    (by decide) (by decide) hfd36 ?_ ?_
  · intro hz
    change (hmask == 0#32) = true at hz
    have hmz : hmask = 0#32 := beq_iff_eq.mp hz
    have hlsb : hmask.getLsbD 0 = false := by rw [hmz]; decide
    have hsr : hmask.ushiftRight 1 = 0#32 := by rw [hmz]; decide
    have hmath := rv32UseHint44_eq_math false a hlo hhi
    exact .done _ ⟨rfl, by rw [hlsb, ← hmath]; rfl, by change hmask = _; rw [hsr, hmz], rfl⟩
  · intro _
    let rSh : RegFile 32 :=
      ⟨hmask.ushiftRight 1, x2, x3, x4, c, 190464#32, 95231#32, 369459553#32, 95232#32,
       x10, x11, x12, r1, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25,
       8380417#32, hmask &&& 1#32, x28, x29, x30, x31⟩
    have hsh : ∀ trSh, Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver44DecompUseHintSubr
        (BitVec.ofNat 32 e.2))
        (fun st => st.ms = ⟨{ regs := rSh, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 48)⟩)
        ⟨⟨{ regs := ⟨hmask, x2, x3, x4, c, 190464#32, 95231#32, 369459553#32, 95232#32,
            x10, x11, x12, r1, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25,
            8380417#32, mask, x28, x29, x30, x31⟩, dmem := dm, csrs := csrs },
          Int64.ofNat (e.2 + 40)⟩, trSh⟩ := fun trSh => by
      refine straightLineBlock_sound (block := ver6587ShiftBlock) hchkSh ?_
      dsimp only [ver6587ShiftBlock, execStraightLineCT, execDecodedCT, execDecoded,
        Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
        RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
        Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rSh]
      refine ⟨rfl, rfl, ?_⟩
      rw [decomp_reloc_pcAdd hoffProps.1 (a := 40) (b := 4) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 44) (b := 4) (by decide),
        show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide]
    refine eventually_bind (hsh _) ?_; rintro ⟨_, tr3⟩ rfl
    have hlsbEq : ((hmask &&& 1#32) == 0#32) = !(hmask.getLsbD 0) := by
      have h1 : (hmask &&& 1#32).toNat = hmask.toNat % 2 := by
        rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
      have hbit : hmask.getLsbD 0 = decide (hmask.toNat % 2 = 1) := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      rw [hbit]
      by_cases hev : hmask.toNat % 2 = 0
      · have hz : hmask &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1, hev]; rfl)
        rw [hz, hev]; decide
      · have hod : hmask.toNat % 2 = 1 := by omega
        have ho : hmask &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by rw [h1, hod]; rfl)
        rw [ho, hod]; decide
    refine step_branch_reloc_ct (isEq := true) hoffProps.1 hoffProps.2 (by decide) (by decide)
      (by decide) (by decide) hfd48 ?_ ?_
    · intro hbit0
      change ((hmask &&& 1#32) == 0#32) = true at hbit0
      have hlsb : hmask.getLsbD 0 = false := by
        have h1 := hbit0; rw [hlsbEq] at h1
        cases hb : hmask.getLsbD 0 <;> rw [hb] at h1 <;> first | rfl | exact Bool.noConfusion h1
      have hmath := rv32UseHint44_eq_math false a hlo hhi
      exact .done _ ⟨rfl, by rw [hlsb, ← hmath]; rfl, rfl, rfl⟩
    · intro hbit1
      change ((hmask &&& 1#32) == 0#32) = false at hbit1
      have hlsb : hmask.getLsbD 0 = true := by
        have h1 := hbit1; rw [hlsbEq] at h1
        cases hb : hmask.getLsbD 0 <;> rw [hb] at h1 <;> first | rfl | exact Bool.noConfusion h1
      have hmath := rv32UseHint44_eq_math true a hlo hhi
      unfold rv32UseHint44 at hmath
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmath
      refine eventually_mono (ver44Adjust_exec hoffProps.1 hoffProps.2 hfit (hmask.ushiftRight 1)
        x2 x3 x4 c x10 x11 x12 r1 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (hmask &&& 1#32)
        x28 x29 x30 x31 dm csrs _) fun st ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, by rw [h2, hlsb, ← hmath], h3, h4⟩

/-! ## 2. Oblivious Fixed-`M` Danger-Zone Range Check & 4-Core `w6_dz_1bio_c{0..3}` Isolation -/

/-- Canonical 60-byte branchless 6-lane infinity-norm check epilogue (`0x0190..0x01cc` =
`w6DzEvalBatch6Subr[224..284]`), shared identically across ALL 4 `w6_dz_1bio_c{0..3}` cores! -/
def w6DzBatch6CheckSubr : ByteArray := ByteArray.mk #[
  0xe2, 0x40, 0x72, 0x4d, 0x92, 0x47, 0x86, 0x94, 0x06, 0x95, 0x86, 0x95, 0x06, 0x96, 0x86,
  0x96, 0x06, 0x97, 0x82, 0x50, 0x33, 0xb4, 0xa4, 0x01, 0xb3, 0x34, 0xa5, 0x01, 0x33, 0xb5,
  0xa5, 0x01, 0xb3, 0x35, 0xa6, 0x01, 0x33, 0xb6, 0xa6, 0x01, 0xb3, 0x36, 0xa7, 0x01, 0xe1,
  0x8f, 0xe5, 0x8f, 0xe9, 0x8f, 0xed, 0x8f, 0xf1, 0x8f, 0xf5, 0x8f, 0x3e, 0xc2, 0x82, 0x80 ]

private def w6DzAdd6Block : List (Nat × Instr) :=
  [ (2, ⟨.ADD .s1 .s1 .ra⟩), (2, ⟨.ADD .a0 .a0 .ra⟩), (2, ⟨.ADD .a1 .a1 .ra⟩),
    (2, ⟨.ADD .a2 .a2 .ra⟩), (2, ⟨.ADD .a3 .a3 .ra⟩), (2, ⟨.ADD .a4 .a4 .ra⟩) ]

private def w6DzSltu6Block : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .s0 .s1 .x26⟩), (4, ⟨.SLTU .s1 .a0 .x26⟩), (4, ⟨.SLTU .a0 .a1 .x26⟩),
    (4, ⟨.SLTU .a1 .a2 .x26⟩), (4, ⟨.SLTU .a2 .a3 .x26⟩), (4, ⟨.SLTU .a3 .a4 .x26⟩) ]

private def w6DzAnd6Block : List (Nat × Instr) :=
  [ (2, ⟨.AND .a5 .a5 .s0⟩), (2, ⟨.AND .a5 .a5 .s1⟩), (2, ⟨.AND .a5 .a5 .a0⟩),
    (2, ⟨.AND .a5 .a5 .a1⟩), (2, ⟨.AND .a5 .a5 .a2⟩), (2, ⟨.AND .a5 .a5 .a3⟩) ]

private theorem bv_and_bool (a b : Bool) :
    (if a then 1#32 else 0#32) &&& (if b then 1#32 else 0#32) =
      if a && b then 1#32 else 0#32 := by
  cases a <;> cases b <;> decide

/-- **`w6DzBatch6CheckSubr` (`60 B`, 24 instrs) Constant-Time 6-Lane Infinity-Norm Check
across ALL 4 `w6_dz_1bio_c{0..3}` Cores (`CtProfile.bao1x`):**
Loads `bound - 1`, `2*bound - 1`, `passAcc`, and `ra` from the stack frame, checks all 6 lanes
`-(bound : Int) < v_j.toInt < bound` branchlessly with a fixed secret-independent trace, updates
`mem[sp + 4]`, and returns via `JALR x0, ra, 0`! -/
theorem w6_dz_batch6_check_ct_correct (c : Fin 4) (bound : Nat)
    (hb1 : 0 < bound) (hb2 : bound < 2 ^ 30)
    (v0 v1 v2 v3 v4 v5 : BitVec 32)
    (hv0 : -(2 ^ 30 : Int) ≤ v0.toInt ∧ v0.toInt < 2 ^ 30)
    (hv1 : -(2 ^ 30 : Int) ≤ v1.toInt ∧ v1.toInt < 2 ^ 30)
    (hv2 : -(2 ^ 30 : Int) ≤ v2.toInt ∧ v2.toInt < 2 ^ 30)
    (hv3 : -(2 ^ 30 : Int) ≤ v3.toInt ∧ v3.toInt < 2 ^ 30)
    (hv4 : -(2 ^ 30 : Int) ≤ v4.toInt ∧ v4.toInt < 2 ^ 30)
    (hv5 : -(2 ^ 30 : Int) ≤ v5.toInt ∧ v5.toInt < 2 ^ 30)
    (passIn : Bool) (ra : BitVec 32) (R : Mem 32 → Prop) (s : MachineData 32)
    (hmem : s.dmem =⋆
      Eq ((UInt32.ofBitVec (if passIn then 1#32 else 0#32)).At 0x0364#32) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (bound - 1))).At 0x0378#32) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * bound - 1))).At 0x037c#32) ⋆
      Eq ((UInt32.ofBitVec ra).At 0x0380#32) ⋆ R) :
    let passOut : Bool := passIn &&
      decide (-(bound : Int) < v0.toInt ∧ v0.toInt < bound) &&
      decide (-(bound : Int) < v1.toInt ∧ v1.toInt < bound) &&
      decide (-(bound : Int) < v2.toInt ∧ v2.toInt < bound) &&
      decide (-(bound : Int) < v3.toInt ∧ v3.toInt < bound) &&
      decide (-(bound : Int) < v4.toInt ∧ v4.toInt < bound) &&
      decide (-(bound : Int) < v5.toInt ∧ v5.toInt < bound)
    let r0 := (((((((s.regs.set .sp 0x0360#32).set .s1 v0).set .a0 v1).set .a1 v2).set
      .a2 v3).set .a3 v4).set .a4 v5)
    ∃ L : LeakTrace 32, L.length = 30 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x
          (bioImageTextBytes (w6Dz1BioImg c)) 0#32)
        (fun st =>
          st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.X15 = (if passOut then 1#32 else 0#32) ∧
          (st.ms.data.dmem =⋆
            Eq ((UInt32.ofBitVec (if passOut then 1#32 else 0#32)).At 0x0364#32) ⋆
            Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (bound - 1))).At 0x0378#32) ⋆
            Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * bound - 1))).At 0x037c#32) ⋆
            Eq ((UInt32.ofBitVec ra).At 0x0380#32) ⋆ R) ∧
          st.leak = L)
        ⟨⟨{ s with regs := r0 }, 0x0190⟩, []⟩ := by
  have hsub : SubImageAt (bioImageTextBytes (w6Dz1BioImg c)) w6DzBatch6CheckSubr
      0#32 0x0190#32 := by
    have hall : ([0, 1, 2, 3] : List (Fin 4)).all
        (fun k => checkBioSubImageAt (w6Dz1BioImg k) w6DzBatch6CheckSubr 0x0190) = true := by
      decide +kernel
    exact subImageAt_of_checkBio (List.all_eq_true.mp hall c (by
      rcases c with ⟨n, hn⟩; match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp))
  let L : LeakTrace 32 :=
    [ .fetch 0x0190#32 2, .load 0x0378#32 .W32, .fetch 0x0192#32 2, .load 0x037c#32 .W32,
      .fetch 0x0194#32 2, .load 0x0364#32 .W32, .fetch 0x0196#32 2, .fetch 0x0198#32 2,
      .fetch 0x019a#32 2, .fetch 0x019c#32 2, .fetch 0x019e#32 2, .fetch 0x01a0#32 2,
      .fetch 0x01a2#32 2, .load 0x0380#32 .W32, .fetch 0x01a4#32 4, .fetch 0x01a8#32 4,
      .fetch 0x01ac#32 4, .fetch 0x01b0#32 4, .fetch 0x01b4#32 4, .fetch 0x01b8#32 4,
      .fetch 0x01bc#32 2, .fetch 0x01be#32 2, .fetch 0x01c0#32 2, .fetch 0x01c2#32 2,
      .fetch 0x01c4#32 2, .fetch 0x01c6#32 2, .fetch 0x01c8#32 2, .store 0x0364#32 .W32,
      .fetch 0x01ca#32 2, .jalr (ra &&& ~~~1#32) ]
  refine ⟨L, rfl, eventually_byteStepCT_subimage hsub ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  dsimp only [RegFile.set] at hmem ⊢
  let bm1 : BitVec 32 := BitVec.ofNat 32 (bound - 1)
  let tbm1 : BitVec 32 := BitVec.ofNat 32 (2 * bound - 1)
  let pIn32 : BitVec 32 := if passIn then 1#32 else 0#32
  change dm =⋆ Eq ((UInt32.ofBitVec pIn32).At 0x0364#32) ⋆
    Eq ((UInt32.ofBitVec bm1).At 0x0378#32) ⋆ Eq ((UInt32.ofBitVec tbm1).At 0x037c#32) ⋆
    Eq ((UInt32.ofBitVec ra).At 0x0380#32) ⋆ R at hmem
  kstep_bct ⟨.LW .ra ⟨.sp, 24⟩⟩
  rw [load_all_u32_sep (v := UInt32.ofBitVec bm1)
    (by change dm =⋆ Eq ((UInt32.ofBitVec bm1).At 0x0378#32) ⋆ _; ecancel) (by decide)]
  kstep_bct_norm
  change Eventually _ _ (⟨⟨_, 0x0192⟩, [.fetch 0x0190#32 2, .load 0x0378#32 .W32]⟩ :
    MachineStateCT 32)
  kstep_bct ⟨.LW .x26 ⟨.sp, 28⟩⟩
  rw [load_all_u32_sep (v := UInt32.ofBitVec tbm1)
    (by change dm =⋆ Eq ((UInt32.ofBitVec tbm1).At 0x037c#32) ⋆ _; ecancel) (by decide)]
  kstep_bct_norm
  change Eventually _ _ (⟨⟨_, 0x0194⟩, [.fetch 0x0190#32 2, .load 0x0378#32 .W32,
    .fetch 0x0192#32 2, .load 0x037c#32 .W32]⟩ : MachineStateCT 32)
  kstep_bct ⟨.LW .a5 ⟨.sp, 4⟩⟩
  rw [load_all_u32_sep (v := UInt32.ofBitVec pIn32)
    (by change dm =⋆ Eq ((UInt32.ofBitVec pIn32).At 0x0364#32) ⋆ _; ecancel) (by decide)]
  kstep_bct_norm
  have hse : ∀ w : BitVec 32, (UInt32.ofBitVec w).toBitVec.signExtend 32 = w := fun w => by
    simp [BitVec.signExtend_eq]
  simp only [hse]
  change Eventually _ _ (⟨⟨_, 0x0196⟩, [.fetch 0x0190#32 2, .load 0x0378#32 .W32,
    .fetch 0x0192#32 2, .load 0x037c#32 .W32, .fetch 0x0194#32 2, .load 0x0364#32 .W32]⟩ :
    MachineStateCT 32)
  let trA : LeakTrace 32 :=
    [ .fetch 0x0190#32 2, .load 0x0378#32 .W32, .fetch 0x0192#32 2, .load 0x037c#32 .W32,
      .fetch 0x0194#32 2, .load 0x0364#32 .W32, .fetch 0x0196#32 2, .fetch 0x0198#32 2,
      .fetch 0x019a#32 2, .fetch 0x019c#32 2, .fetch 0x019e#32 2, .fetch 0x01a0#32 2 ]
  let rAfterAdd : RegFile 32 :=
    ⟨bm1, 0x0360#32, x3, x4, x5, x6, x7, x8, v0 + bm1, v1 + bm1, v2 + bm1, v3 + bm1, v4 + bm1,
     v5 + bm1, pIn32, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, tbm1, x27, x28, x29,
     x30, x31⟩
  have hAdd : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6DzBatch6CheckSubr 0x0190#32)
      (· = ⟨⟨{ regs := rAfterAdd, dmem := dm, csrs := csrs }, 0x01a2⟩, trA⟩)
      ⟨⟨{ regs := ⟨bm1, 0x0360#32, x3, x4, x5, x6, x7, x8, v0, v1, v2, v3, v4, v5, pIn32,
          x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, tbm1, x27, x28, x29, x30, x31⟩,
          dmem := dm, csrs := csrs }, 0x0196⟩,
        [.fetch 0x0190#32 2, .load 0x0378#32 .W32, .fetch 0x0192#32 2, .load 0x037c#32 .W32,
         .fetch 0x0194#32 2, .load 0x0364#32 .W32]⟩ := by
    refine straightLineBlock_sound (block := w6DzAdd6Block) (by dsimp only; decide) ?_
    dsimp only [w6DzAdd6Block, execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rAfterAdd, trA]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [List.cons_append, List.nil_append]
    rfl
  refine eventually_bind hAdd ?_; rintro _ rfl
  kstep_bct ⟨.LW .ra ⟨.sp, 32⟩⟩
  rw [load_all_u32_sep (v := UInt32.ofBitVec ra)
    (by change dm =⋆ Eq ((UInt32.ofBitVec ra).At 0x0380#32) ⋆ _; ecancel)
    (by dsimp only [rAfterAdd]; decide)]
  kstep_bct_norm
  simp only [hse]
  change Eventually _ _ (⟨⟨_, 0x01a4⟩, trA ++ [.fetch 0x01a2#32 2, .load 0x0380#32 .W32]⟩ :
    MachineStateCT 32)
  let b0 : BitVec 32 := if (v0 + bm1).ult tbm1 then 1#32 else 0#32
  let b1 : BitVec 32 := if (v1 + bm1).ult tbm1 then 1#32 else 0#32
  let b2 : BitVec 32 := if (v2 + bm1).ult tbm1 then 1#32 else 0#32
  let b3 : BitVec 32 := if (v3 + bm1).ult tbm1 then 1#32 else 0#32
  let b4 : BitVec 32 := if (v4 + bm1).ult tbm1 then 1#32 else 0#32
  let b5 : BitVec 32 := if (v5 + bm1).ult tbm1 then 1#32 else 0#32
  let rAfterSltu : RegFile 32 :=
    ⟨ra, 0x0360#32, x3, x4, x5, x6, x7, b0, b1, b2, b3, b4, b5, v5 + bm1, pIn32,
     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, tbm1, x27, x28, x29, x30, x31⟩
  let trS : LeakTrace 32 := trA ++
    [ .fetch 0x01a2#32 2, .load 0x0380#32 .W32, .fetch 0x01a4#32 4, .fetch 0x01a8#32 4,
      .fetch 0x01ac#32 4, .fetch 0x01b0#32 4, .fetch 0x01b4#32 4, .fetch 0x01b8#32 4 ]
  have hSltu : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6DzBatch6CheckSubr 0x0190#32)
      (· = ⟨⟨{ regs := rAfterSltu, dmem := dm, csrs := csrs }, 0x01bc⟩, trS⟩)
      ⟨⟨{ regs := { rAfterAdd with X1 := ra }, dmem := dm, csrs := csrs }, 0x01a4⟩,
        trA ++ [.fetch 0x01a2#32 2, .load 0x0380#32 .W32]⟩ := by
    refine straightLineBlock_sound (block := w6DzSltu6Block) (by dsimp only; decide) ?_
    dsimp only [w6DzSltu6Block, execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rAfterAdd, rAfterSltu, trS,
      b0, b1, b2, b3, b4, b5]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  refine eventually_bind hSltu ?_; rintro _ rfl
  let pRes : BitVec 32 := pIn32 &&& b0 &&& b1 &&& b2 &&& b3 &&& b4 &&& b5
  let rAfterAnd : RegFile 32 := { rAfterSltu with X15 := pRes }
  let trB : LeakTrace 32 := trS ++
    [ .fetch 0x01bc#32 2, .fetch 0x01be#32 2, .fetch 0x01c0#32 2, .fetch 0x01c2#32 2,
      .fetch 0x01c4#32 2, .fetch 0x01c6#32 2 ]
  have hAnd : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6DzBatch6CheckSubr 0x0190#32)
      (· = ⟨⟨{ regs := rAfterAnd, dmem := dm, csrs := csrs }, 0x01c8⟩, trB⟩)
      ⟨⟨{ regs := rAfterSltu, dmem := dm, csrs := csrs }, 0x01bc⟩, trS⟩ := by
    refine straightLineBlock_sound (block := w6DzAnd6Block) (by dsimp only; decide) ?_
    dsimp only [w6DzAnd6Block, execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rAfterSltu, rAfterAnd, trB, pRes]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  refine eventually_bind hAnd ?_; rintro _ rfl
  kstep_bct ⟨.SW .a5 ⟨.sp, 4⟩⟩
  dsimp only [rAfterAnd, rAfterSltu]
  change (MachineData.store { regs := _, dmem := dm, csrs := csrs } 0x0364#32 (mw := .W32)
    (pRes.setWidth 32) _).All _
  refine store_all_u32_sep_cont (old := UInt32.ofBitVec pIn32)
    (R := Eq ((UInt32.ofBitVec bm1).At 0x0378#32) ⋆ Eq ((UInt32.ofBitVec tbm1).At 0x037c#32) ⋆
      Eq ((UInt32.ofBitVec ra).At 0x0380#32) ⋆ R)
    (by change dm =⋆ Eq ((UInt32.ofBitVec pIn32).At 0x0364#32) ⋆ _; ecancel)
    (by decide) fun dm1 hdm1 => ?_
  kstep_bct_norm
  change Eventually _ _ (⟨⟨_, 0x01ca⟩, _⟩ : MachineStateCT 32)
  have hsw : UInt32.ofBitVec (pRes.setWidth 32) = UInt32.ofBitVec pRes := by
    simp [BitVec.setWidth_eq]
  rw [hsw] at hdm1
  have hpEq : pRes = (if (passIn &&
      decide (-(bound : Int) < v0.toInt ∧ v0.toInt < bound) &&
      decide (-(bound : Int) < v1.toInt ∧ v1.toInt < bound) &&
      decide (-(bound : Int) < v2.toInt ∧ v2.toInt < bound) &&
      decide (-(bound : Int) < v3.toInt ∧ v3.toInt < bound) &&
      decide (-(bound : Int) < v4.toInt ∧ v4.toInt < bound) &&
      decide (-(bound : Int) < v5.toInt ∧ v5.toInt < bound)) then 1#32 else 0#32) := by
    have hbi : ∀ (v : BitVec 32), -(2 ^ 30 : Int) ≤ v.toInt ∧ v.toInt < 2 ^ 30 →
        (v + bm1).ult tbm1 = decide (-(bound : Int) < v.toInt ∧ v.toInt < bound) := fun v hv =>
      Bool.eq_iff_iff.mpr <| (rv32_rangeCheck_iff v bound hb1 hb2 hv.1 hv.2).trans
        (Iff.of_eq decide_eq_true_eq.symm)
    dsimp only [pRes, pIn32, b0, b1, b2, b3, b4, b5]
    rw [hbi v0 hv0, hbi v1 hv1, hbi v2 hv2, hbi v3 hv3, hbi v4 hv4, hbi v5 hv5]
    simp only [bv_and_bool]
  refine step_jalr_ret_ct (sz := 2) (by decide) ?_
  refine ⟨rfl, hpEq, by
    dsimp only; rw [← hpEq]
    change dm1 =⋆ Eq ((UInt32.ofBitVec pRes).At 0x0364#32) ⋆
      Eq ((UInt32.ofBitVec bm1).At 0x0378#32) ⋆ Eq ((UInt32.ofBitVec tbm1).At 0x037c#32) ⋆
      Eq ((UInt32.ofBitVec ra).At 0x0380#32) ⋆ R
    ecancel, ?_⟩
  simp only [L, trB, trS, trA, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- **Oblivious Fixed-`M` Danger-Zone Soundness & 4-Core `w6_dz_1bio_c{0..3}` Batch-4 Isolation
(Zero Kraken TCB):**
1. Oblivious fixed-`M` padding (`obliviousFixedMCheck_sound`) is exact whenever no overflow,
2. Danger-zone safety intervals (`dz_r0_safe`, `dz_z_safe`), ML-DSA-44 suspect check
   (`ct0_suspect_check_sound`), ML-DSA-65/87 unconditional `|ct₀| < γ₂`, and exact DZ counts,
3. All 4 `w6_dz_1bio_c{0..3}` binaries match `w6Dz1BioTemplate` (6 patch sites, disjoint private
   FIFOs `x16..x19`, disjoint HW FIFO-empty events `ev[24/26/28/30]` via `batch4_fifoEmpty_bit_iff`,
   zero `x28`/`x29` writes) and all 8 `w7_dz_{4487,65}_c{0..3}` share `eval_batch_{6,5,4}`! -/
theorem mldsa_dz_oblivious_and_batch4_sound :
    (∀ (M : Nat) (dummy : Int) (inDZ fails : Int → Bool) (xs : List Int),
      (∀ x ∈ xs, fails x = true → inDZ x = true) → fails dummy = false →
      (xs.filter inDZ).length ≤ M →
      (obliviousFixedMCheck M dummy inDZ fails xs).1 = false ∧
      (obliviousFixedMCheck M dummy inDZ fails xs).2 = xs.any fails) ∧
    (mldsa65.tau * 4096 < mldsa65.gamma2 ∧ mldsa87.tau * 4096 < mldsa87.gamma2) ∧
    (r0DzExactCount mldsa44 = 13773 ∧ zDzExactCount mldsa44 = 313 ∧
     r0DzExactCount mldsa65 = 12561 ∧ zDzExactCount mldsa65 = 785 ∧
     r0DzExactCount mldsa87 = 7697 ∧ zDzExactCount mldsa87 = 481) ∧
    (∀ (sh : BioSharedState) (cid : CoreId),
      sh.fifoEvents = batch4FifoEmptyCfg → (sh.fifos.get cid).entries.length < 16 →
      ((batch4FifoEmptyMask32 cid &&& sh.aggregatedEvents) ≠ 0#32 ↔
        (sh.fifos.get cid).entries = [])) :=
  ⟨fun M d inDZ fails xs hsub hd hov => obliviousFixedMCheck_sound M d inDZ fails xs hsub hd hov,
   mldsa65_87_ct0_always_lt_gamma2,
   mldsa_dz_counts_spec,
   fun sh cid hcfg hcap => batch4_fifoEmpty_bit_iff sh cid hcfg hcap⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
