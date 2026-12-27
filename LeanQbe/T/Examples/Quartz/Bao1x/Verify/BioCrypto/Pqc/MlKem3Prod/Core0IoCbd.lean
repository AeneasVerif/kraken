/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0IoMath
import Kraken.RISCV.Regs

/-!
# Core 0 Mixed-IO Subroutine `.L_cbd2_poly_a` (`MlKem3Prod.Core0IoCbd`)

Full `CoreIoExec` + `CtProfile.bao1x` + FIPS 203 functional specification for `.L_cbd2_poly_a`
(`0x180..0x1f0`):
- `mode = false`: pops 32 words from `FIFO0`, writes 256 `+Q`-biased `CBD_2` coefficients in
  `[Q - 2, Q + 2]` into `POLY_A` (ready for `.L_ntt_poly_a`, congruent mod `Q` to `CBD_2`).
- `mode = true`: pops 32 words from `FIFO0`, adds `CBD_2` mod `Q` branchlessly into canonical
  `POLY_A` (`< Q`), producing canonical `< Q` output.
- Fixed secret-independent PC trace (`cbd2FullPcs mode ra`) and `NoFifo3Ops`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Pure-Slice Certificates & CT Stepping Helpers for `.L_cbd2_poly_a` -/

theorem c0CbdPro_pure : BioImagePureRv32eScratch (c0Subr 0x180 0x188) 0x180#32 :=
  c0Subr_pure_of_hwCheck 0x180 0x188 (by decide) (by decide) (by decide) (by decide)
theorem c0CbdB1_pure : BioImagePureRv32eScratch (c0Subr 0x18c 0x198) 0x18c#32 :=
  c0Subr_pure_of_hwCheck 0x18c 0x198 (by decide) (by decide) (by decide) (by decide)
theorem c0CbdB2_pure : BioImagePureRv32eScratch (c0Subr 0x198 0x1f0) 0x198#32 :=
  c0Subr_pure_of_hwCheck 0x198 0x1f0 (by decide) (by decide) (by decide) (by decide)

noncomputable def cbd2LaneLeak (mode : Bool) (idx : Nat) (cont : Bool) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (2 * idx)
  [ .fetch 0x1a0#32 4, .fetch 0x1a4#32 4, .fetch 0x1a8#32 4, .fetch 0x1ac#32 4
  , .fetch 0x1b0#32 2, .fetch 0x1b2#32 2, .branch mode ] ++
  (if !mode then [ .fetch 0x1b4#32 2, .fetch 0x1b6#32 2, .jump ]
   else [ .fetch 0x1b8#32 4, .load a .W16, .fetch 0x1bc#32 4, .fetch 0x1c0#32 4
        , .fetch 0x1c4#32 4, .fetch 0x1c8#32 4, .fetch 0x1cc#32 4, .fetch 0x1d0#32 4
        , .fetch 0x1d4#32 4, .fetch 0x1d8#32 4 ]) ++
  [ .fetch 0x1dc#32 4, .store a .W16, .fetch 0x1e0#32 4, .fetch 0x1e4#32 2
  , .fetch 0x1e6#32 2, .branch cont ]

noncomputable def cbd2WordTailLeak (mode : Bool) (wIdx : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x198#32 4, .fetch 0x19c#32 4 ] ++
  ((List.range 8).map fun j => cbd2LaneLeak mode (8 * wIdx + j) (j + 1 != 8)).flatten ++
  [ .fetch 0x1e8#32 4, .branch (wIdx + 1 != 32) ] ++
  (if wIdx + 1 != 32 then [] else [ .fetch 0x1ec#32 4, .jalr ra ])

noncomputable def cbd2WordPcs (mode : Bool) (wIdx : Nat) (ra : BitVec 32) : List (BitVec 32) :=
  [0x188#32, 0x18c#32, 0x190#32, 0x194#32] ++ fetchPcsOfLeak (cbd2WordTailLeak mode wIdx ra)

noncomputable def cbd2FullPcs (mode : Bool) (ra : BitVec 32) : List (BitVec 32) :=
  [0x180#32, 0x182#32, 0x184#32] ++
    ((List.range 32).map fun wIdx => cbd2WordPcs mode wIdx ra).flatten

private theorem c0_cbd_pro_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (hst : st.length = 16) (hp : polyA.length = 128)
    (hv : vecBuf.length = 128)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx8 : d.regs.get .x8 = c0RodataBase)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x180 0x188) 0x180#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x188#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs.get .x12 = c0PolyABase ∧
          st'.ms.data.regs.get .x14 = c0CbdMask ∧
          st'.ms.data.regs.get .x7 = c0PolyABase + 512#32 ∧
          (∀ r : Reg, r.toNat ∉ [7, 12, 14] → st'.ms.data.regs.get r = d.regs.get r)) ∧
        st'.leak = [] ++ [.fetch 0x180#32 2, .fetch 0x182#32 2,
          .load (c0RodataBase + 40#32) .W32, .fetch 0x184#32 4])
      ⟨⟨d, Int64.ofNat 0x180⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx2 hx8 hmem
  bct_step ⟨.ADDI .x12 .x2 (.int64 64)⟩
  rw [hx2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.LW .x14 ⟨.x8, .int64 40⟩⟩
  rw [hx8, show BitVec.setWidth 32 (Int64.toBitVec 40) = 40#32 by decide]
  rw [words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 10)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.2.2.2.2.2.2.2.2]
  bct_step ⟨.ADDI .x7 .x12 (.int64 512)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x188 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by
        dsimp only
        rw [RegFile.get_set_same _ (by decide)],
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1))]⟩, rfl⟩

private theorem c0_cbd_b1_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (w : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hx10 : d.regs.get .x10 = w) (hx14 : d.regs.get .x14 = c0CbdMask)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x18c 0x198) 0x18c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x198#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs.get .x11 = w &&& c0CbdMask ∧
          st'.ms.data.regs.get .x6 = (w >>> 1) &&& c0CbdMask ∧
          (∀ r : Reg, r.toNat ∉ [6, 11] → st'.ms.data.regs.get r = d.regs.get r)) ∧
        st'.leak = [] ++ [.fetch 0x18c#32 4, .fetch 0x190#32 4, .fetch 0x194#32 4])
      ⟨⟨d, Int64.ofNat 0x18c⟩, []⟩ := by
  bct_step ⟨.AND .x11 .x10 .x14⟩
  rw [hx10, hx14]
  bct_step ⟨.SRLI .x6 .x10 1⟩
  rw [hx10]
  bct_step ⟨.AND .x6 .x6 .x14⟩
  rw [hx14]
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x198 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by
        dsimp only
        rw [RegFile.get_set_same _ (by decide)],
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2))]⟩, rfl⟩

/-- Shared store + loop-tail (`0x1dc..0x1e8`) of `.L_cbd2_poly_a`. -/
private theorem c0_cbd_lane_st_ct (d : MachineData 32) (polyA : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (idx rem : Nat) (val : BitVec 32)
    (hp : polyA.length = 128) (hidx : idx < 256) (hrem : 1 ≤ rem ∧ rem ≤ 8)
    (hx11 : d.regs.get .x11 = val)
    (hx12 : d.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx13 : d.regs.get .x13 = BitVec.ofNat 32 rem)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R) :
    let polyA' := words32SetHalf polyA idx (val.setWidth 16)
    let nextPc := if rem - 1 != 0 then 0x1a0 else 0x1e8
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x198 0x1f0) 0x198#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat nextPc ∧
        (st'.ms.data.dmem =⋆ Eq ((words32ToBytes polyA').At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
        st'.ms.data.regs.get .x13 = BitVec.ofNat 32 (rem - 1) ∧
        (∀ r : Reg, r.toNat ∉ [12, 13] → st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.leak = k₀ ++ [.fetch 0x1dc#32 4, .store (c0PolyABase + BitVec.ofNat 32 (2 * idx)) .W16,
          .fetch 0x1e0#32 4, .fetch 0x1e4#32 2, .fetch 0x1e6#32 2, .branch (rem - 1 != 0)])
      ⟨⟨d, Int64.ofNat 0x1dc⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx11 hx12 hx13 hmem ⊢
  have hremSub : BitVec.ofNat 32 rem + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
      BitVec.ofNat 32 (rem - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.setWidth 32 (Int64.toBitVec (-1))).toNat = 2 ^ 32 - 1 by decide]
    omega
  have hremBne : (BitVec.ofNat 32 (rem - 1) != 0#32) = (rem - 1 != 0) := by
    by_cases h : rem - 1 = 0
    · rw [h]
      decide
    · have h1 : (BitVec.ofNat 32 (rem - 1) != 0#32) = true := by
        rw [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      rw [h1, bne_iff_ne.mpr h]
  bct_step ⟨.SH .x11 ⟨.x12, .int64 0⟩⟩
  rw [hx11, hx12]
  refine words32_store16_sep_cont (ws := polyA) (base := c0PolyABase) (j := idx)
    (by omega) (by omega) rfl (c0PolyA_half_al idx hidx) hmem fun dm1 hdm1 => ?_
  bct_step ⟨.ADDI .x12 .x12 (.int64 2)⟩
  rw [hx12, c0PolyA_half_add2 idx]
  bct_step ⟨.ADDI .x13 .x13 (.int64 (-1))⟩
  rw [hx13, hremSub]
  bct_step ⟨.BNE .x13 .x0 (.int64 (-70))⟩
  rw [hremBne]
  by_cases hc : (rem - 1 != 0) = true
  · simp only [hc, ↓reduceIte]
    bct_jmp 0x1e6 0x1e8 (-70) 0x1a0
    refine .done _ ⟨by simp, hdm1,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by
        dsimp only
        rw [RegFile.get_set_same _ (by decide)],
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1))],
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · have hcf : (rem - 1 != 0) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    refine .done _ ⟨by simp, hdm1,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by
        dsimp only
        rw [RegFile.get_set_same _ (by decide)],
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1))],
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

/-- Single inner lane step (`0x1a0..0x1e8`) of `.L_cbd2_poly_a`. -/
private theorem c0_cbd_lane_ct (d : MachineData 32) (polyA : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (mode : Bool) (idx rem : Nat) (t : BitVec 32)
    (hp : polyA.length = 128) (hidx : idx < 256) (hrem : 1 ≤ rem ∧ rem ≤ 8)
    (hx3 : d.regs.get .x3 = c0Q) (hx10 : d.regs.get .x10 = t)
    (hx12 : d.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx13 : d.regs.get .x13 = BitVec.ofNat 32 rem)
    (hx15 : d.regs.get .x15 = if mode then 1#32 else 0#32)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R) :
    let old := words32GetHalf polyA idx (by omega)
    let polyA' := words32SetHalf polyA idx (cbd2LaneStep mode old t)
    let nextPc := if rem - 1 != 0 then 0x1a0 else 0x1e8
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x198 0x1f0) 0x198#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat nextPc ∧
        (st'.ms.data.dmem =⋆ Eq ((words32ToBytes polyA').At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x10 = t >>> 4 ∧
        st'.ms.data.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
        st'.ms.data.regs.get .x13 = BitVec.ofNat 32 (rem - 1) ∧
        (∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 12, 13, 26] →
          st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.leak = k₀ ++ cbd2LaneLeak mode idx (rem - 1 != 0))
      ⟨⟨d, Int64.ofNat 0x1a0⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx3 hx10 hx12 hx13 hx15 hmem ⊢
  have hsh4 : (t >>> 2) >>> 2 = t >>> 4 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have h3bv : BitVec.setWidth 32 (Int64.toBitVec 3) = 3#32 := by decide
  bct_step ⟨.ANDI .x11 .x10 (.int64 3)⟩
  rw [hx10, h3bv]
  bct_step ⟨.SRLI .x10 .x10 2⟩
  rw [hx10]
  bct_step ⟨.ANDI .x6 .x10 (.int64 3)⟩
  rw [h3bv]
  bct_step ⟨.SUB .x11 .x11 .x6⟩
  bct_step ⟨.SRLI .x10 .x10 2⟩
  rw [hsh4]
  bct_step ⟨.BNE .x15 .x0 (.int64 6)⟩
  rw [hx15]
  cases mode
  · simp only [Bool.false_eq_true, ↓reduceIte, show (0#32 != 0#32) = false from rfl,
      Kraken.Effects.All]
    bct_step ⟨.ADD .x11 .x11 .x3⟩
    rw [hx3]
    bct_step ⟨.JAL .x0 (.int64 38)⟩
    bct_jmp 0x1b6 0x1b8 38 0x1dc
    refine eventually_trans _ _ _ _
      (c0_cbd_lane_st_ct _ polyA R _ idx rem ((t &&& 3#32) - ((t >>> 2) &&& 3#32) + c0Q)
        hp hidx hrem
        (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx12])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx13])
        hmem) fun st' h => .done st' ?_
    rcases h with ⟨hpc', hdm', hx12', hx13', hpr', hlk'⟩
    refine ⟨hpc', hdm',
      by
        rw [hpr' .x10 (by decide)]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
      hx12', hx13',
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hpr' r (by simp [hr.2.2.2.2.1, hr.2.2.2.2.2.1]),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1))],
      by
        rw [hlk']
        unfold cbd2LaneLeak
        simp only [Bool.not_false, ↓reduceIte, List.append_assoc, List.cons_append,
          List.nil_append]⟩
  · simp only [↓reduceIte, show (1#32 != 0#32) = true from rfl]
    bct_jmp 0x1b2 0x1b4 6 0x1b8
    bct_step ⟨.LHU .x6 ⟨.x12, .int64 0⟩⟩
    rw [hx12]
    rw [words32_load16_sep (ws := polyA) (base := c0PolyABase) (j := idx)
      (by omega) (by omega) rfl (c0PolyA_half_al idx hidx) hmem]
    bct_step ⟨.ADD .x11 .x11 .x6⟩
    bct_step ⟨.SRAI .x5 .x11 31⟩
    bct_step ⟨.AND .x5 .x5 .x3⟩
    rw [hx3]
    bct_step ⟨.ADD .x11 .x11 .x5⟩
    bct_step ⟨.SUB .x6 .x11 .x3⟩
    rw [hx3]
    bct_step ⟨.SRAI .x26 .x6 31⟩
    bct_step ⟨.AND .x26 .x26 .x3⟩
    rw [hx3]
    bct_step ⟨.ADD .x11 .x6 .x26⟩
    refine eventually_trans _ _ _ _
      (c0_cbd_lane_st_ct _ polyA R _ idx rem _ hp hidx hrem
        (by
          simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
          rfl)
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx12])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx13])
        hmem) fun st' h => .done st' ?_
    rcases h with ⟨hpc', hdm', hx12', hx13', hpr', hlk'⟩
    refine ⟨hpc', hdm',
      by
        rw [hpr' .x10 (by decide)]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
      hx12', hx13',
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hpr' r (by simp [hr.2.2.2.2.1, hr.2.2.2.2.2.1]),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1))],
      by
        rw [hlk']
        unfold cbd2LaneLeak
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
          List.cons_append, List.nil_append]⟩

/-- Full 8-lane word body + outer loop check (`0x198..0x1f0`) of `.L_cbd2_poly_a`. -/
private theorem c0_cbd_b2_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (mode : Bool) (wIdx : Nat) (w ra : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hwIdx : wIdx < 32) (heven : ra.getLsbD 0 = false)
    (hx1 : d.regs.get .x1 = ra) (hx3 : d.regs.get .x3 = c0Q)
    (hx6 : d.regs.get .x6 = (w >>> 1) &&& c0CbdMask)
    (hx7 : d.regs.get .x7 = c0PolyABase + 512#32)
    (hx11 : d.regs.get .x11 = w &&& c0CbdMask)
    (hx12 : d.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (2 * (8 * wIdx)))
    (hx15 : d.regs.get .x15 = if mode then 1#32 else 0#32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let outPc : BitVec 32 := if wIdx + 1 != 32 then 0x188#32 else ra
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x198 0x1f0) 0x198#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = cbd2ApplyWord mode polyA (8 * wIdx) w ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (2 * (8 * (wIdx + 1))) ∧
          (∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 12, 13, 26] →
            st'.ms.data.regs.get r = d.regs.get r)) ∧
        st'.leak = [] ++ cbd2WordTailLeak mode wIdx ra)
      ⟨⟨d, Int64.ofNat 0x198⟩, []⟩ := by
  dsimp only
  bct_step ⟨.ADD .x10 .x11 .x6⟩
  rw [hx11, hx6]
  bct_step ⟨.ADDI .x13 .x0 (.int64 8)⟩
  let base := 8 * wIdx
  let Rbig : Mem 32 → Prop :=
    Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st).At c0StackBase) ⋆
    Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R
  have hloop : ∀ (n j : Nat) (d₀ : MachineData 32) (p₀ : List (BitVec 32)) (k₀ : LeakTrace 32),
      j + n = 8 → 1 ≤ n → p₀.length = 128 →
      d₀.regs.get .x3 = c0Q →
      d₀.regs.get .x10 = cbd2WordPop w >>> (4 * j) →
      d₀.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (2 * (base + j)) →
      d₀.regs.get .x13 = BitVec.ofNat 32 n →
      d₀.regs.get .x15 = (if mode then 1#32 else 0#32) →
      (d₀.dmem =⋆ Eq ((words32ToBytes p₀).At c0PolyABase) ⋆ Rbig) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x198 0x1f0) 0x198#32)
        (fun st' =>
          st'.ms.pc = Int64.ofNat 0x1e8 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes (((List.range n).map (· + j)).foldl
              (fun acc q =>
                let old :=
                  if h : base + q < 2 * acc.length then words32GetHalf acc (base + q) h else 0#16
                words32SetHalf acc (base + q) (cbd2LaneStep mode old (cbd2WordPop w >>> (4 * q))))
              p₀)).At c0PolyABase) ⋆ Rbig) ∧
          st'.ms.data.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (2 * (base + 8)) ∧
          (∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 12, 13, 26] →
            st'.ms.data.regs.get r = d₀.regs.get r) ∧
          st'.leak = k₀ ++ ((List.range n).map fun off =>
            cbd2LaneLeak mode (base + (off + j)) (off + j + 1 != 8)).flatten)
        ⟨⟨d₀, Int64.ofNat 0x1a0⟩, k₀⟩ := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _ _ h1
      omega
    | succ m ih =>
      intro j d₀ p₀ k₀ hsum _ hp₀ hx3' hx10' hx12' hx13' hx15' hdm₀
      refine eventually_trans _ _ _ _
        (c0_cbd_lane_ct d₀ p₀ Rbig k₀ mode (base + j) (m + 1) (cbd2WordPop w >>> (4 * j))
          hp₀ (by omega) (by omega) hx3' hx10' hx12' hx13' hx15' hdm₀) ?_
      rintro ⟨⟨d₁, pc₁⟩, tr₁⟩ ⟨hpc₁, hdm₁, h1x10, h1x12, h1x13, h1pres, htr₁⟩
      dsimp only at hpc₁ hdm₁ h1x10 h1x12 h1x13 h1pres htr₁
      have hhd :
          (if h : base + j < 2 * p₀.length then words32GetHalf p₀ (base + j) h else 0#16) =
          words32GetHalf p₀ (base + j) (by omega) := dite_eq_left (by omega)
      cases m with
      | zero =>
        have hj7 : j = 7 := by omega
        subst hj7
        simp only [Nat.add_sub_cancel, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          at hpc₁ htr₁
        rw [hpc₁]
        refine .done _ ⟨rfl, ?_, h1x12, h1pres, ?_⟩
        · simpa [hhd] using hdm₁
        · simpa [List.range_one] using htr₁
      | succ m' =>
        have hne : (m' + 1 != 0) = true := by simp
        simp only [Nat.add_sub_cancel, hne] at hpc₁ htr₁
        simp only [↓reduceIte] at hpc₁
        rw [hpc₁]
        have hshN : (cbd2WordPop w >>> (4 * j)) >>> 4 = cbd2WordPop w >>> (4 * (j + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
            ← Nat.pow_add, show 4 * j + 4 = 4 * (j + 1) by omega]
        rw [hshN] at h1x10
        have hstep := ih (j + 1) d₁ _ tr₁ (by omega) (by omega)
          (by rw [words32SetHalf_length]; exact hp₀)
          (by rw [h1pres .x3 (by decide), hx3']) h1x10
          (by rw [show base + (j + 1) = base + j + 1 by omega]; exact h1x12) h1x13
          (by rw [h1pres .x15 (by decide), hx15']) hdm₁
        refine eventually_trans _ _ _ _ hstep fun stF hstF => .done stF ?_
        rcases stF with ⟨⟨dF, pcF⟩, trF⟩
        rcases hstF with ⟨hpcF, hdmF, hFx12, hFpres, htrF⟩
        refine ⟨hpcF, ?_, hFx12, fun r hr => (hFpres r hr).trans (h1pres r hr), ?_⟩
        · have hrg : (List.range (m' + 2)).map (· + j) =
              j :: (List.range (m' + 1)).map (· + (j + 1)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
            refine congrArg (j :: ·) ?_
            apply List.map_congr_left
            intro x _
            simp only [Function.comp_apply]
            omega
          rw [hrg, List.foldl_cons, hhd]
          exact hdmF
        · rw [htrF, htr₁, List.append_assoc]
          congr 1
          have hrg : (List.range (m' + 2)).map (fun off =>
              cbd2LaneLeak mode (base + (off + j)) (off + j + 1 != 8)) =
              cbd2LaneLeak mode (base + j) true ::
              (List.range (m' + 1)).map (fun off =>
                cbd2LaneLeak mode (base + (off + (j + 1))) (off + (j + 1) + 1 != 8)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            have hneJ : (j + 1 != 8) = true := by
              simp only [bne_iff_ne, ne_eq]
              omega
            rw [Nat.zero_add, hneJ]
            refine congrArg (cbd2LaneLeak mode (base + j) true :: ·) ?_
            apply List.map_congr_left
            intro x _
            simp only [Function.comp_apply]
            rw [show x + 1 + j = x + (j + 1) by omega]
          rw [hrg, List.flatten_cons]
  have hmemRbig : d.dmem =⋆ Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ Rbig := by
    change (Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
       Eq ((words32ToBytes st).At c0StackBase) ⋆
       Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R)) d.dmem
    ecancel
  have hrun := hloop 8 0
    ⟨(d.regs.set .x10 ((w &&& c0CbdMask) + ((w >>> 1) &&& c0CbdMask))).set .x13
      ((0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 8)), d.dmem, d.csrs⟩
    polyA [.fetch 0x198#32 4, .fetch 0x19c#32 4] rfl (by decide) hp
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx3])
    (by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      rfl)
    (by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        Nat.add_zero, hx12])
    (by
      rw [RegFile.get_set_same _ (by decide)]
      decide)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx15])
    hmemRbig
  refine eventually_trans _ _ _ _ hrun ?_
  rintro ⟨⟨⟨rF, mF, cF⟩, _⟩, trF⟩ ⟨rfl, hdmF, hFx12, hFpres, htrF⟩
  dsimp only at hdmF hFx12 hFpres htrF
  have hFx7 : rF.get .x7 = c0PolyABase + 512#32 := by
    rw [hFpres .x7 (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx7]
  have hFx1 : rF.get .x1 = ra := by
    rw [hFpres .x1 (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx1]
  have hBneOut : (c0PolyABase + BitVec.ofNat 32 (2 * (base + 8)) != c0PolyABase + 512#32) =
      (wIdx + 1 != 32) := by
    by_cases h : wIdx + 1 = 32
    · have h512 : BitVec.ofNat 32 (2 * (base + 8)) = 512#32 := by
        dsimp only [base]
        rw [show 2 * (8 * wIdx + 8) = 512 by omega]
      rw [h512, h]
      decide
    · have h1 : (c0PolyABase + BitVec.ofNat 32 (2 * (base + 8)) != c0PolyABase + 512#32) = true :=
        by
        rw [bne_iff_ne]
        intro heq
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show c0PolyABase.toNat = 0xc00 by decide,
          show (512#32 : BitVec 32).toNat = 512 by decide] at hnat
        dsimp only [base] at hnat
        omega
      rw [h1, bne_iff_ne.mpr h]
  have hFoldEq : ((List.range 8).map (· + 0)).foldl
      (fun acc q =>
        let old :=
          if h : base + q < 2 * acc.length then words32GetHalf acc (base + q) h else 0#16
        words32SetHalf acc (base + q) (cbd2LaneStep mode old (cbd2WordPop w >>> (4 * q)))) polyA =
      cbd2ApplyWord mode polyA base w := by
    unfold cbd2ApplyWord
    simp
  rw [hFoldEq] at hdmF
  dsimp only [Rbig] at hdmF
  bct_step ⟨.BNE .x12 .x7 (.int64 (-96))⟩
  rw [hFx12, hFx7, hBneOut]
  by_cases hc : (wIdx + 1 != 32) = true
  · simp only [hc, ↓reduceIte]
    bct_jmp 0x1e8 0x1ec (-96) 0x188
    refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x188 (by decide)).symm,
      ⟨st, cbd2ApplyWord mode polyA base w, vecBuf, hst,
        by
          rw [cbd2ApplyWord_length]
          exact hp,
        hv, by ecancel, rfl, rfl, rfl,
        by
          rw [show base + 8 = 8 * (wIdx + 1) by omega] at hFx12
          exact hFx12,
        fun r hr => by
          have hr' := hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          rw [hFpres r hr, RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr'.2.2.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr'.2.2.1))]⟩,
      by
        rw [htrF]
        unfold cbd2WordTailLeak
        simp only [hc, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
          base, Nat.add_zero]⟩
  · have hcf : (wIdx + 1 != 32) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    bct_step ⟨.JALR .x0 .x1 (.int64 0)⟩
    rw [hFx1]
    simp only [even_and_not1 ra heven, even_jalr_done ra heven, Kraken.Effects.All]
    refine .done _ ⟨by simp,
      ⟨st, cbd2ApplyWord mode polyA base w, vecBuf, hst,
        by
          rw [cbd2ApplyWord_length]
          exact hp,
        hv, by ecancel, rfl, rfl, rfl,
        by
          rw [show base + 8 = 8 * (wIdx + 1) by omega] at hFx12
          exact hFx12,
        fun r hr => by
          have hr' := hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          rw [hFpres r hr, RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr'.2.2.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr'.2.2.1))]⟩,
      by
        rw [htrF]
        unfold cbd2WordTailLeak
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append,
          List.nil_append, base, Nat.add_zero]⟩

/-! ## 2. `CoreIoExec` Word-Step & Full `.L_cbd2_poly_a` Theorem -/

/-- Single word iteration (`0x188..0x1f0`) of `.L_cbd2_poly_a`: pops 1 word `w` from `FIFO0`
and updates 8 `CBD_2` lanes in `polyA`. -/
private theorem c0_cbd_word_exec {c : BioCoreState} {sh : BioSharedState}
    {st p vecBuf rest : List (BitVec 32)} {mode : Bool} {wIdx : Nat} {w ra : BitVec 32}
    (hwIdx : wIdx < 32) (heven : ra.getLsbD 0 = false)
    (hs : Core0SramState c sh st p vecBuf) (hreg : Core0RegInv c.regs)
    (hpc : c.pc = 0x188#32) (hx1 : c.regs.X1 = ra)
    (hx7 : c.regs.X7 = c0PolyABase + 512#32)
    (hx12 : c.regs.X12 = c0PolyABase + BitVec.ofNat 32 (2 * (8 * wIdx)))
    (hx14 : c.regs.X14 = c0CbdMask)
    (hx15 : c.regs.X15 = if mode then 1#32 else 0#32)
    (hf0 : (sh.fifos.get ⟨0, by decide⟩).entries = w :: rest) :
    let outPc : BitVec 32 := if wIdx + 1 != 32 then 0x188#32 else ra
    ∃ (c₂ : BioCoreState) (sh₂ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (cbd2WordPcs mode wIdx ra).length →
        CoreIoExec 0 c sh clks c₂ sh₂ [.fifoPop ⟨0, by decide⟩ w] (cbd2WordPcs mode wIdx ra)) ∧
      Core0SramState c₂ sh₂ st (cbd2ApplyWord mode p (8 * wIdx) w) vecBuf ∧
      Core0RegInv c₂.regs ∧ c₂.pc = outPc ∧
      c₂.regs.X1 = ra ∧ c₂.regs.X7 = c0PolyABase + 512#32 ∧
      c₂.regs.X12 = c0PolyABase + BitVec.ofNat 32 (2 * (8 * (wIdx + 1))) ∧
      c₂.regs.X14 = c0CbdMask ∧ c₂.regs.X15 = (if mode then 1#32 else 0#32) ∧
      (sh₂.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₂.fifos.get fid = sh.fifos.get fid) ∧
      sh₂.eventBits = sh.eventBits ∧ sh₂.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs.2.2.1 0x188 4
    (.ADDI .x10 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cPop : BioCoreState := { setBioScratch c .x10 w with pc := 0x18c#32 }
  let shPop : BioSharedState :=
    { sh with fifos := sh.fifos.set ⟨0, by decide⟩ (sh.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop : ∀ clk,
      CoreIoExec 0 c sh [clk] cPop shPop [.fifoPop ⟨0, by decide⟩ w] [0x188#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x10) (isAdd := false) clk
      hs.1 hs.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
    rw [hpc, hsz0,
      show ((0x188#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x18c#32 by decide] at h
    exact h
  have hsPop : Core0SramState cPop shPop st p vecBuf :=
    ⟨hs.1, hs.2.1, hs.2.2.1, hstL, hpL, hvL,
      hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
  have hfPop0 : (shPop.fifos.get ⟨0, by decide⟩).entries = rest := by
    dsimp only [shPop]
    rw [Vec4.get_set_same]
    cases hf : sh.fifos.get ⟨0, by decide⟩ with
    | mk es lr =>
      simp only [hf] at hf0
      simp [BioFifo.pop, hf0]
  have hfPopOth : ∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ →
      shPop.fifos.get fid = sh.fifos.get fid :=
    fun fid hne => Vec4.get_set_of_ne sh.fifos (Ne.symm hne) _
  obtain ⟨c1, sh1, st1, p1, vb1, rf1, hB1, hs1, hpc1, hreg1, _, _,
      ⟨hst1, hp1, hv1, h1x11, h1x6, h1pres⟩, hf1, he1, hfe1⟩ :=
    c0_lift_subr (lo := 0x18c) (hi := 0x198) (pc₀ := 0x18c) (ra := 0x198#32)
      (fun rf st₁ p₁ vb₁ =>
        st₁ = st ∧ p₁ = p ∧ vb₁ = vecBuf ∧
        rf.get .x11 = w &&& c0CbdMask ∧ rf.get .x6 = (w >>> 1) &&& c0CbdMask ∧
        ∀ r : Reg, r.toNat ∉ [6, 11] → rf.get r = cPop.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0CbdB1_pure hsPop rfl
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_cbd_b1_ct d st p vecBuf R w hstL hpL hvL
          (by
            rw [hregs, cPop.toScratchRegFile_get_lt16 (by decide)]
            rfl)
          (by
            rw [hregs, cPop.toScratchRegFile_get_lt16 (by decide)]
            exact hx14)
          hmem)
  rw [hst1, hp1, hv1] at hs1
  have h1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [6, 10, 11] →
      c1.regs.get r = c.regs.get r := fun r hr hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
    rw [hreg1 r hr, h1pres r (by simp [hmem.1, hmem.2.2]), cPop.toScratchRegFile_get_lt16 hr]
    cases r <;> first | rfl | exact absurd rfl hmem.2.1 | exact absurd hr (by decide)
  let outPc : BitVec 32 := if wIdx + 1 != 32 then 0x188#32 else ra
  obtain ⟨c2, sh2, st2, p2, vb2, rf2, hB2, hs2, hpc2, hreg2, _, _,
      ⟨hst2, hp2, hv2, h2x12, h2pres⟩, hf2, he2, hfe2⟩ :=
    c0_lift_subr (lo := 0x198) (hi := 0x1f0) (pc₀ := 0x198) (ra := outPc)
      (fun rf st₁ p₁ vb₁ =>
        st₁ = st ∧ p₁ = cbd2ApplyWord mode p (8 * wIdx) w ∧ vb₁ = vecBuf ∧
        rf.get .x12 = c0PolyABase + BitVec.ofNat 32 (2 * (8 * (wIdx + 1))) ∧
        ∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 12, 13, 26] →
          rf.get r = c1.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0CbdB2_pure hs1 hpc1
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_cbd_b2_ct d st p vecBuf R mode wIdx w ra hstL hpL hvL hwIdx heven
          (by
            rw [hregs, c1.toScratchRegFile_get_lt16 (by decide), h1rc .x1 (by decide) (by decide)]
            exact hx1)
          (by
            rw [hregs, c1.toScratchRegFile_get_lt16 (by decide), h1rc .x3 (by decide) (by decide)]
            exact hreg.2.1)
          (by rw [hregs, c1.toScratchRegFile_get_lt16 (by decide), hreg1 .x6 (by decide), h1x6])
          (by
            rw [hregs, c1.toScratchRegFile_get_lt16 (by decide), h1rc .x7 (by decide) (by decide)]
            exact hx7)
          (by rw [hregs, c1.toScratchRegFile_get_lt16 (by decide), hreg1 .x11 (by decide), h1x11])
          (by
            rw [hregs, c1.toScratchRegFile_get_lt16 (by decide), h1rc .x12 (by decide) (by decide)]
            exact hx12)
          (by
            rw [hregs, c1.toScratchRegFile_get_lt16 (by decide), h1rc .x15 (by decide) (by decide)]
            exact hx15)
          hmem)
  rw [hst2, hp2, hv2] at hs2
  have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 10, 11, 12, 13, 26] →
      c2.regs.get r = c.regs.get r := fun r hr hnm => by
    have h1nm : r.toNat ∉ [6, 10, 11] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm ⊢
      exact ⟨hnm.2.1, hnm.2.2.1, hnm.2.2.2.1⟩
    rw [hreg2 r hr, h2pres r hnm, c1.toScratchRegFile_get_lt16 hr, h1rc r hr h1nm]
  refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
    core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpc2,
    (h2rc .x1 (by decide) (by decide)).trans hx1,
    (h2rc .x7 (by decide) (by decide)).trans hx7,
    (hreg2 .x12 (by decide)).trans h2x12,
    (h2rc .x14 (by decide) (by decide)).trans hx14,
    (h2rc .x15 (by decide) (by decide)).trans hx15,
    by
      rw [hf2, hf1]
      exact hfPop0,
    fun fid hne => by
      rw [hf2, hf1]
      exact hfPopOth fid hne,
    he2.trans he1, hfe2.trans hfe1⟩
  unfold cbd2WordPcs at hcl ⊢
  match clks with
  | k0 :: k1 :: k2 :: k3 :: kRest =>
    have h1 := ((hPop k0).trans (hB1 [k1, k2, k3] rfl)).trans
      (hB2 kRest (by
        simp at hcl
        omega))
    simpa [fetchPcsOfLeak] using h1
  | [] | [_] | [_, _] | [_, _, _] => simp at hcl

/-- **`.L_cbd2_poly_a` (`0x180..0x1f0`) Full `CoreIoExec` Theorem:**
pops 32 words `ws` from `FIFO0`, updates `polyA ↦ cbd2ApplyWords mode polyA ws`, preserves
`Core0RegInv`, `st`, `vecBuf`, and returns to `ra` with fixed secret-independent PC trace
`cbd2FullPcs mode ra` and `NoFifo3Ops`. -/
theorem c0_cbd2_poly_a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf ws rest : List (BitVec 32)} {mode : Bool} {ra : BitVec 32}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x180#32) (hx1 : c₀.regs.X1 = ra) (heven : ra.getLsbD 0 = false)
    (hx15 : c₀.regs.X15 = if mode then 1#32 else 0#32)
    (hws : ws.length = 32)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = ws ++ rest) :
    let ops := ws.map (BioIoOp.fifoPop ⟨0, by decide⟩)
    let pcs := cbd2FullPcs mode ra
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs) ∧
      Core0SramState c₁ sh₁ st (cbd2ApplyWords mode polyA ws) vecBuf ∧
      Core0RegInv c₁.regs ∧ c₁.pc = ra ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨cP, shP, stP, polyAP, vecBufP, rfP, hPro, hsP, hpcP, hregP, _, _,
      ⟨hstP, hpP, hvP, hPx12, hPx14, hPx7, hPpres⟩, hfP, heP, hfeP⟩ :=
    c0_lift_subr (lo := 0x180) (hi := 0x188) (pc₀ := 0x180) (ra := 0x188#32)
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
        rf.get .x12 = c0PolyABase ∧ rf.get .x14 = c0CbdMask ∧
        rf.get .x7 = c0PolyABase + 512#32 ∧
        ∀ r : Reg, r.toNat ∉ [7, 12, 14] → rf.get r = c₀.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0CbdPro_pure hs₀ hpc
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_cbd_pro_ct d st polyA vecBuf R hstL hpL hvL
          (by
            rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]
            exact hreg₀.1)
          (by
            rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]
            exact hreg₀.2.2.2.1)
          hmem)
  rw [hstP, hpP, hvP] at hsP
  have hPrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [7, 12, 14] →
      cP.regs.get r = c₀.regs.get r := fun r hr hnm => by
    rw [hregP r hr, hPpres r hnm, c₀.toScratchRegFile_get_lt16 hr]
  have hLoop : ∀ (m wIdx : Nat) (c : BioCoreState) (sh : BioSharedState)
      (p ws' : List (BitVec 32)),
      wIdx + m = 32 → 1 ≤ m → ws'.length = m →
      Core0SramState c sh st p vecBuf → Core0RegInv c.regs →
      c.pc = 0x188#32 → c.regs.X1 = ra →
      c.regs.X7 = c0PolyABase + 512#32 →
      c.regs.X12 = c0PolyABase + BitVec.ofNat 32 (2 * (8 * wIdx)) →
      c.regs.X14 = c0CbdMask →
      c.regs.X15 = (if mode then 1#32 else 0#32) →
      (sh.fifos.get ⟨0, by decide⟩).entries = ws' ++ rest →
      let ops' := ws'.map (BioIoOp.fifoPop ⟨0, by decide⟩)
      let pcs' := ((List.range m).map fun off => cbd2WordPcs mode (wIdx + off) ra).flatten
      let pOut := (List.range m).foldl
        (fun acc off => cbd2ApplyWord mode acc (8 * (wIdx + off)) (ws'.getD off 0#32)) p
      ∃ (cF : BioCoreState) (shF : BioSharedState),
        (∀ clks : List (BitVec 30), clks.length = pcs'.length →
          CoreIoExec 0 c sh clks cF shF ops' pcs') ∧
        Core0SramState cF shF st pOut vecBuf ∧
        Core0RegInv cF.regs ∧ cF.pc = ra ∧
        (shF.fifos.get ⟨0, by decide⟩).entries = rest ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shF.fifos.get fid = sh.fifos.get fid) ∧
        shF.eventBits = sh.eventBits ∧ shF.fifoEvents = sh.fifoEvents := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ _ _ h1
      omega
    | succ m' ih =>
      intro wIdx c sh p ws' hsum _ hws' hs hreg hpcC hx1C hx7C hx12C hx14C hx15C hf0C
      dsimp only
      match ws', hws' with
      | w :: wsRest, hws' =>
        have hwsRestL : wsRest.length = m' := by
          simp at hws'
          exact hws'
        obtain ⟨c2, sh2, hOne, hs2, hreg2, hpc2, h2x1, h2x7, h2x12, h2x14, h2x15,
            hf20, hf2Oth, he2, hfe2⟩ :=
          c0_cbd_word_exec (by omega) heven hs hreg hpcC hx1C hx7C hx12C hx14C hx15C
            (by simpa [List.cons_append] using hf0C)
        cases m' with
        | zero =>
          have hNil : wsRest = [] := List.eq_nil_of_length_eq_zero hwsRestL
          subst hNil
          have hEnd : (wIdx + 1 != 32) = false := by
            rw [show wIdx + 1 = 32 by omega]
            rfl
          rw [show (if wIdx + 1 != 32 then 0x188#32 else ra) = ra by simp [hEnd]] at hpc2
          refine ⟨c2, sh2, fun clks hcl => ?_, ?_, hreg2, hpc2, hf20, hf2Oth, he2, hfe2⟩
          · simpa [List.range_one] using hOne clks (by simpa [List.range_one] using hcl)
          · simpa [List.range_one] using hs2
        | succ m'' =>
          have hCont : (wIdx + 1 != 32) = true := by
            simp only [bne_iff_ne, ne_eq]
            omega
          rw [show (if wIdx + 1 != 32 then 0x188#32 else ra) = 0x188#32 by simp [hCont]] at hpc2
          obtain ⟨cF, shF, hRest, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
            ih (wIdx + 1) c2 sh2 (cbd2ApplyWord mode p (8 * wIdx) w) wsRest
              (by omega) (by omega) hwsRestL hs2 hreg2 hpc2 h2x1 h2x7 h2x12 h2x14 h2x15 hf20
          have hRg : List.range (m'' + 2) = 0 :: (List.range (m'' + 1)).map (· + 1) :=
            List.range_succ_eq_map
          refine ⟨cF, shF, fun clks hcl => ?_, ?_, hregF, hpcF, hfF0,
            fun fid hne => (hfFOth fid hne).trans (hf2Oth fid hne),
            heF.trans he2, hfeF.trans hfe2⟩
          · have hPcsSplit :
                ((List.range (m'' + 2)).map fun off => cbd2WordPcs mode (wIdx + off) ra).flatten =
                cbd2WordPcs mode wIdx ra ++
                  ((List.range (m'' + 1)).map fun off =>
                    cbd2WordPcs mode (wIdx + 1 + off) ra).flatten := by
              rw [hRg, List.map_cons, List.flatten_cons, List.map_map, Nat.add_zero]
              congr 2
              apply List.map_congr_left
              intro x _
              simp only [Function.comp]
              rw [Nat.add_assoc, Nat.add_comm 1 x]
            rw [hPcsSplit] at hcl ⊢
            let L1 := (cbd2WordPcs mode wIdx ra).length
            have hsp : clks = clks.take L1 ++ clks.drop L1 := (List.take_append_drop L1 clks).symm
            rw [hsp]
            have h1 := hOne (clks.take L1) (by
              rw [List.length_take]
              simp only [List.length_append] at hcl
              omega)
            have h2 := hRest (clks.drop L1) (by
              rw [List.length_drop]
              simp only [List.length_append] at hcl
              omega)
            simpa [List.map_cons] using h1.trans h2
          · have hfold : (List.range (m'' + 2)).foldl
                (fun acc off =>
                  cbd2ApplyWord mode acc (8 * (wIdx + off)) ((w :: wsRest).getD off 0#32)) p =
                (List.range (m'' + 1)).foldl
                  (fun acc off =>
                    cbd2ApplyWord mode acc (8 * (wIdx + 1 + off)) (wsRest.getD off 0#32))
                  (cbd2ApplyWord mode p (8 * wIdx) w) := by
              rw [hRg, List.foldl_cons, List.foldl_map]
              simp only [Nat.add_zero, List.getD_cons_zero]
              congr 1
              funext acc off
              rw [Nat.add_assoc, Nat.add_comm 1 off]
              rfl
            rw [hfold]
            exact hsF
  obtain ⟨cF, shF, hRun, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
    hLoop 32 0 cP shP polyA ws rfl (by decide) hws hsP
      (core0RegInv_of_pres hreg₀ hPrc (by decide) (by decide) (by decide) (by decide) (by decide))
      hpcP
      ((hPrc .x1 (by decide) (by decide)).trans hx1)
      ((hregP .x7 (by decide)).trans hPx7)
      (by
        change cP.regs.get .x12 = _
        rw [hregP .x12 (by decide), hPx12]
        simp)
      ((hregP .x14 (by decide)).trans hPx14)
      ((hPrc .x15 (by decide) (by decide)).trans hx15)
      (by
        rw [hfP]
        exact hf0)
  refine ⟨cF, shF, fun clks hcl => ?_, ?_, hregF, hpcF, hfF0,
    fun fid hne => (hfFOth fid hne).trans (by rw [hfP]), heF.trans heP, hfeF.trans hfeP⟩
  · match clks with
    | k0 :: k1 :: k2 :: kRest =>
      have h1 := hPro [k0, k1, k2] rfl
      have h2 := hRun kRest (by
        unfold cbd2FullPcs at hcl
        simpa [Nat.zero_add] using hcl)
      simpa [cbd2FullPcs, fetchPcsOfLeak, Nat.zero_add] using h1.trans h2
    | [] | [_] | [_, _] =>
      unfold cbd2FullPcs at hcl
      simp at hcl
  · unfold cbd2ApplyWords
    simpa [hws, Nat.zero_add] using hsF

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
