/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0IoMath
import Kraken.RISCV.Regs

/-!
# Core 0 Mixed-IO Subroutine `.L_decomp_d` (`MlKem3Prod.Core0IoDecomp`)

Full `CoreIoExec` + `CtProfile.bao1x` + FIPS 203 functional specification for `.L_decomp_d`
(`0x0f8..0x180`):
- `d ∈ {4, 10}`, `mode ∈ {false, true}`: pops `8 * d` words (`32` for `d = 4`, `80` for `d = 10`)
  from `FIFO0`, computes `Decompress_d` via `MlKemParamMath.decompress_shift_exact`, and either
  stores (`mode = false`) or subtracts `POLY_A` mod `Q` (`mode = true`, `v - POLY_A mod Q`).
- Fixed secret-independent PC trace (`decompDFullPcs d mode ra`) and `NoFifo3Ops`.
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

/-! ## 1. Pure-Slice Certificates & CT Stepping Helpers for `.L_decomp_d` -/

theorem c0DecompPro_pure : BioImagePureRv32eScratch (c0Subr 0x0f8 0x118) 0x0f8#32 :=
  c0Subr_pure_of_hwCheck 0x0f8 0x118 (by decide) (by decide) (by decide) (by decide)
theorem c0DecompHdr_pure : BioImagePureRv32eScratch (c0Subr 0x118 0x11c) 0x118#32 :=
  c0Subr_pure_of_hwCheck 0x118 0x11c (by decide) (by decide) (by decide) (by decide)
theorem c0DecompRef1_pure : BioImagePureRv32eScratch (c0Subr 0x120 0x124) 0x120#32 :=
  c0Subr_pure_of_hwCheck 0x120 0x124 (by decide) (by decide) (by decide) (by decide)
theorem c0DecompRef2_pure : BioImagePureRv32eScratch (c0Subr 0x124 0x180) 0x124#32 :=
  c0Subr_pure_of_hwCheck 0x124 0x180 (by decide) (by decide) (by decide) (by decide)
theorem c0DecompHave_pure : BioImagePureRv32eScratch (c0Subr 0x138 0x180) 0x138#32 :=
  c0Subr_pure_of_hwCheck 0x138 0x180 (by decide) (by decide) (by decide) (by decide)

noncomputable def decompDTailLeak (mode : Bool) (idx : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (2 * idx)
  [ .fetch 0x144#32 4, .fetch 0x148#32 4, .load (c0StackBase + 16#32) .W32
  , .fetch 0x14c#32 4, .fetch 0x150#32 2, .load (c0StackBase + 12#32) .W32
  , .fetch 0x152#32 2, .fetch 0x154#32 4, .fetch 0x158#32 4, .branch (!mode) ] ++
  (if !mode then [] else
    [ .fetch 0x15c#32 4, .load a .W16, .fetch 0x160#32 4, .fetch 0x164#32 4
    , .fetch 0x168#32 4, .fetch 0x16c#32 4 ]) ++
  [ .fetch 0x170#32 4, .store a .W16, .fetch 0x174#32 4
  , .fetch 0x178#32 4, .branch (idx + 1 != 256) ] ++
  (if idx + 1 != 256 then [] else [ .fetch 0x17c#32 4, .jalr ra ])

noncomputable def decompDRefillIterPcs (mode : Bool) (idx : Nat) (ra : BitVec 32) :
    List (BitVec 32) :=
  [ 0x118#32, 0x11c#32, 0x120#32, 0x124#32, 0x128#32, 0x12c#32, 0x130#32, 0x134#32, 0x136#32 ] ++
    fetchPcsOfLeak (decompDTailLeak mode idx ra)

noncomputable def decompDHaveIterPcs (mode : Bool) (idx : Nat) (ra : BitVec 32) :
    List (BitVec 32) :=
  [ 0x118#32, 0x138#32, 0x13c#32, 0x140#32 ] ++
    fetchPcsOfLeak (decompDTailLeak mode idx ra)

noncomputable def decompDLoopPcs (d : Nat) (mode : Bool) (ra : BitVec 32) :
    Nat → Nat → Nat → List (BitVec 32)
  | 0, _, _ => []
  | n + 1, idx, nb =>
    if nb < d then
      decompDRefillIterPcs mode idx ra ++ decompDLoopPcs d mode ra n (idx + 1) (32 - (d - nb))
    else
      decompDHaveIterPcs mode idx ra ++ decompDLoopPcs d mode ra n (idx + 1) (nb - d)

noncomputable def decompDFullPcs (d : Nat) (mode : Bool) (ra : BitVec 32) : List (BitVec 32) :=
  [ 0x0f8#32, 0x0fc#32, 0x0fe#32, 0x100#32, 0x104#32, 0x108#32, 0x10c#32, 0x10e#32
  , 0x110#32, 0x112#32, 0x114#32 ] ++ decompDLoopPcs d mode ra 256 0 0

private theorem c0_decomp_pro_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (bits : Nat) (mode : Bool)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hbits : bits = 4 ∨ bits = 10)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx10 : d.regs.get .x10 = BitVec.ofNat 32 bits)
    (hx15 : d.regs.get .x15 = if mode then 1#32 else 0#32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let st' := (st.set 4 (if mode then 1#32 else 0#32)).set 3 ((1#32 <<< bits) >>> 1)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x0f8 0x118) 0x0f8#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec ((0x118#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st' ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          s.ms.data.regs.get .x7 = BitVec.ofNat 32 bits ∧
          s.ms.data.regs.get .x11 = c0PolyABase ∧
          s.ms.data.regs.get .x12 = c0PolyABase + 512#32 ∧
          s.ms.data.regs.get .x13 = 0#32 ∧ s.ms.data.regs.get .x14 = 0#32 ∧
          s.ms.data.regs.get .x27 = (1#32 <<< bits) - 1#32 ∧
          (∀ r : Reg, r.toNat ∉ [5, 7, 11, 12, 13, 14, 27] →
            s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ [.fetch 0x0f8#32 4, .fetch 0x0fc#32 2, .store (c0StackBase + 16#32) .W32,
          .fetch 0x0fe#32 2, .fetch 0x100#32 4, .fetch 0x104#32 4,
          .fetch 0x108#32 4, .store (c0StackBase + 12#32) .W32,
          .fetch 0x10c#32 2, .fetch 0x10e#32 2, .fetch 0x110#32 2, .fetch 0x112#32 2,
          .fetch 0x114#32 4])
      ⟨⟨d, Int64.ofNat 0x0f8⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx2 hx10 hx15 hmem ⊢
  have hsh : ((0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1)) <<<
      ((BitVec.ofNat 32 bits).toNat % 32) = 1#32 <<< bits := by
    rcases hbits with rfl | rfl <;> decide
  have hm1 : (1#32 <<< bits) + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
      (1#32 <<< bits) - 1#32 := by
    rcases hbits with rfl | rfl <;> decide
  bct_step ⟨.ADDI .x7 .x10 (.int64 0)⟩
  rw [hx10]
  bct_step ⟨.SW .x15 ⟨.x2, .int64 16⟩⟩
  rw [hx2, hx15, show BitVec.setWidth 32 (Int64.toBitVec 16) = 16#32 by decide]
  refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 4)
    (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
  bct_step ⟨.ADDI .x27 .x0 (.int64 1)⟩
  bct_step ⟨.SLL .x27 .x27 .x7⟩
  rw [hsh]
  bct_step ⟨.SRLI .x5 .x27 1⟩
  bct_step ⟨.SW .x5 ⟨.x2, .int64 12⟩⟩
  rw [hx2, show BitVec.setWidth 32 (Int64.toBitVec 12) = 12#32 by decide]
  refine words32_store32_sep_cont (ws := st.set 4 (if mode then 1#32 else 0#32))
    (base := c0StackBase) (i := 3) (by simp [hst]) (by simp [hst]) (by decide) (by decide)
    (by ecancel) fun dm2 hdm2 => ?_
  bct_step ⟨.ADDI .x27 .x27 (.int64 (-1))⟩
  rw [hm1]
  bct_step ⟨.ADDI .x11 .x2 (.int64 64)⟩
  rw [hx2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.ADDI .x13 .x0 (.int64 0)⟩
  bct_step ⟨.ADDI .x14 .x0 (.int64 0)⟩
  bct_step ⟨.ADDI .x12 .x11 (.int64 512)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x118 (by decide)).symm,
    ⟨_, polyA, vecBuf, by simp [hst], hp, hv, by ecancel, rfl, rfl, rfl,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by
        dsimp only
        rw [RegFile.get_set_same _ (by decide)],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1))]⟩, rfl⟩

/-- Shared store + loop check (`0x170..0x180`) of `.L_decomp_d`. -/
private theorem c0_decomp_st_ct {lo : Nat} (hlo : lo ≤ 0x170) (hlo2 : lo % 2 = 0)
    (d : MachineData 32) (st polyA vecBuf : List (BitVec 32)) (R : Mem 32 → Prop)
    (k₀ : LeakTrace 32) (idx : Nat) (val ra : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hidx : idx < 256) (heven : ra.getLsbD 0 = false)
    (hx1 : d.regs.get .x1 = ra) (hx10 : d.regs.get .x10 = val)
    (hx11 : d.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx12 : d.regs.get .x12 = c0PolyABase + 512#32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x118#32 else ra
    let polyA' := words32SetHalf polyA idx (val.setWidth 16)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr lo 0x180) (BitVec.ofNat 32 lo))
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA' ∧ vecBuf₁ = vecBuf ∧
          s.ms.data.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
          (∀ r : Reg, r.toNat ≠ 11 → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = k₀ ++ ([.fetch 0x170#32 4, .store (c0PolyABase + BitVec.ofNat 32 (2 * idx)) .W16,
          .fetch 0x174#32 4, .fetch 0x178#32 4, .branch (idx + 1 != 256)] ++
          if idx + 1 != 256 then [] else [.fetch 0x17c#32 4, .jalr ra]))
      ⟨⟨d, Int64.ofNat 0x170⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx1 hx10 hx11 hx12 hmem ⊢
  have hBne : (c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) != c0PolyABase + 512#32) =
      (idx + 1 != 256) := by
    by_cases h : idx + 1 = 256
    · rw [h]
      decide
    · have h1 : (c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) != c0PolyABase + 512#32) = true := by
        rw [bne_iff_ne]
        intro heq
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show c0PolyABase.toNat = 0xc00 by decide,
          show (512#32 : BitVec 32).toNat = 512 by decide] at hnat
        omega
      rw [h1, bne_iff_ne.mpr h]
  have hstep32 := fun (pc : Nat) (ins : Instr) (hpc : 0x170 ≤ pc) (hhi : pc + 4 ≤ 0x180)
      (hev : pc % 2 = 0) (h32 : ((c0HwAt (pc / 2)).extractLsb' 0 2 == 3#2) = true)
      (hdec : decode32 .RV32 (c0HwAt (pc / 2 + 1) ++ c0HwAt (pc / 2)) = some ins) =>
    fetchDecode_c0Subr_32 lo 0x180 pc ins (by omega) hhi (by decide) hev h32 hdec
  refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.SH .x10 ⟨.x11, .int64 0⟩⟩) rfl (by decide)
    (hstep32 0x170 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  rw [hx10, hx11]
  refine words32_store16_sep_cont (ws := polyA) (base := c0PolyABase) (j := idx)
    (by omega) (by omega) rfl (c0PolyA_half_al idx hidx) (by ecancel) fun dm1 hdm1 => ?_
  refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.ADDI .x11 .x11 (.int64 2)⟩) rfl (by decide)
    (hstep32 0x174 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  rw [hx11, c0PolyA_half_add2 idx]
  refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.BNE .x11 .x12 (.int64 (-96))⟩) rfl
    (by decide) (hstep32 0x178 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  rw [hx12, hBne]
  by_cases hc : (idx + 1 != 256) = true
  · simp only [hc, ↓reduceIte]
    bct_jmp 0x178 0x17c (-96) 0x118
    refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x118 (by decide)).symm,
      ⟨st, _, vecBuf, hst,
        by
          rw [words32SetHalf_length]
          exact hp,
        hv, by ecancel, rfl, rfl, rfl,
        by
          dsimp only
          rw [RegFile.get_set_same _ (by decide)],
        fun r hr => by
          dsimp only
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩,
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · have hcf : (idx + 1 != 256) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.JALR .x0 .x1 (.int64 0)⟩) rfl (by decide)
      (hstep32 0x17c _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
    bct_norm
    rw [hx1]
    simp only [even_and_not1 ra heven, even_jalr_done ra heven, Kraken.Effects.All]
    refine .done _ ⟨by simp,
      ⟨st, _, vecBuf, hst,
        by
          rw [words32SetHalf_length]
          exact hp,
        hv, by ecancel, rfl, rfl, rfl,
        by
          dsimp only
          rw [RegFile.get_set_same _ (by decide)],
        fun r hr => by
          dsimp only
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩,
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

/-- Shared tail (`0x144..0x180`) of `.L_decomp_d` usable inside both `c0Subr 0x124 0x180` and
`c0Subr 0x138 0x180`. -/
private theorem c0_decomp_tail_ct {lo : Nat} (hlo : lo ≤ 0x144) (hlo2 : lo % 2 = 0)
    (d : MachineData 32) (st polyA vecBuf : List (BitVec 32)) (R : Mem 32 → Prop)
    (k₀ : LeakTrace 32) (bits idx : Nat) (mode : Bool) (raw ra : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256) (heven : ra.getLsbD 0 = false)
    (hst3 : st[3]'(by omega) = (1#32 <<< bits) >>> 1)
    (hst4 : st[4]'(by omega) = if mode then 1#32 else 0#32)
    (hx1 : d.regs.get .x1 = ra) (hx2 : d.regs.get .x2 = c0StackBase)
    (hx3 : d.regs.get .x3 = c0Q) (hx7 : d.regs.get .x7 = BitVec.ofNat 32 bits)
    (hx10 : d.regs.get .x10 = raw)
    (hx11 : d.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx12 : d.regs.get .x12 = c0PolyABase + 512#32)
    (hx27 : d.regs.get .x27 = (1#32 <<< bits) - 1#32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x118#32 else ra
    let old := words32GetHalf polyA idx (by omega)
    let polyA' := words32SetHalf polyA idx (decompDLaneStep bits mode old raw)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr lo 0x180) (BitVec.ofNat 32 lo))
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA' ∧ vecBuf₁ = vecBuf ∧
          s.ms.data.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
          (∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 15] → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = k₀ ++ decompDTailLeak mode idx ra)
      ⟨⟨d, Int64.ofNat 0x144⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx1 hx2 hx3 hx7 hx10 hx11 hx12 hx27 hmem ⊢
  have hsrl : ∀ x : BitVec 32, x >>> ((BitVec.ofNat 32 bits).toNat % 32) = x >>> bits :=
    fun x => by rcases hbits with rfl | rfl <;> rfl
  have hstep32 := fun (pc : Nat) (ins : Instr) (hpc : 0x144 ≤ pc) (hhi : pc + 4 ≤ 0x180)
      (hev : pc % 2 = 0) (h32 : ((c0HwAt (pc / 2)).extractLsb' 0 2 == 3#2) = true)
      (hdec : decode32 .RV32 (c0HwAt (pc / 2 + 1) ++ c0HwAt (pc / 2)) = some ins) =>
    fetchDecode_c0Subr_32 lo 0x180 pc ins (by omega) hhi (by decide) hev h32 hdec
  have hstep16 := fun (pc : Nat) (ins : Instr) (hpc : 0x144 ≤ pc) (hhi : pc + 2 ≤ 0x180)
      (hev : pc % 2 = 0) (h16 : ((c0HwAt (pc / 2)).extractLsb' 0 2 == 3#2) = false)
      (hdec : decode16 .RV32 (c0HwAt (pc / 2)) = some ins) =>
    fetchDecode_c0Subr_16 lo 0x180 pc ins (by omega) hhi (by decide) hev h16 hdec
  refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.AND .x10 .x10 .x27⟩) rfl (by decide)
    (hstep32 0x144 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  rw [hx10, hx27]
  refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.LW .x15 ⟨.x2, .int64 16⟩⟩) rfl (by decide)
    (hstep32 0x148 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  rw [hx2, show BitVec.setWidth 32 (Int64.toBitVec 16) = 16#32 by decide]
  rw [words32_load32_sep (ws := st) (base := c0StackBase) (i := 4)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst4]
  refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.MUL .x10 .x10 .x3⟩) rfl (by decide)
    (hstep32 0x14c _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  rw [hx3]
  refine byteStepCT_fetch_nat_step (sz := 2) (ins := ⟨.LW .x5 ⟨.x2, .int64 12⟩⟩) rfl (by decide)
    (hstep16 0x150 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  rw [hx2, show BitVec.setWidth 32 (Int64.toBitVec 12) = 12#32 by decide]
  rw [words32_load32_sep (ws := st) (base := c0StackBase) (i := 3)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst3]
  refine byteStepCT_fetch_nat_step (sz := 2) (ins := ⟨.ADD .x10 .x10 .x5⟩) rfl (by decide)
    (hstep16 0x152 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.SRL .x10 .x10 .x7⟩) rfl (by decide)
    (hstep32 0x154 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  rw [hx7, hsrl]
  refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.BEQ .x15 .x0 (.int64 24)⟩) rfl (by decide)
    (hstep32 0x158 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  bct_norm
  cases mode
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (0#32 == 0#32) = true from rfl, ite_eq_left rfl]
    bct_jmp 0x158 0x15c 24 0x170
    refine eventually_trans _ _ _ _
      (c0_decomp_st_ct (lo := lo) (by omega) hlo2 _ st polyA vecBuf R _ idx _ ra hst hp hv hidx
        heven
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx1])
        (by
          simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
          rfl)
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx12])
        hmem) fun st' h => .done st' ?_
    rcases h with ⟨hpc', ⟨st₁, p₁, vb₁, h1L, h2L, h3L, hdm', h1e, h2e, h3e, hx11', hpr'⟩, hlk'⟩
    refine ⟨hpc', ⟨st₁, p₁, vb₁, h1L, h2L, h3L, hdm', h1e, h2e, h3e, hx11',
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hpr' r hr.2.2.2.1,
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1))]⟩,
      by
        rw [hlk']
        unfold decompDTailLeak
        simp only [Bool.not_false, ↓reduceIte, List.append_assoc, List.cons_append,
          List.nil_append]⟩
  · simp only [↓reduceIte]
    rw [show (1#32 == 0#32) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.LHU .x6 ⟨.x11, .int64 0⟩⟩) rfl (by decide)
      (hstep32 0x15c _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
    bct_norm
    rw [hx11]
    rw [words32_load16_sep (ws := polyA) (base := c0PolyABase) (j := idx)
      (by omega) (by omega) rfl (c0PolyA_half_al idx hidx) (by ecancel)]
    refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.SUB .x10 .x10 .x6⟩) rfl (by decide)
      (hstep32 0x160 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
    bct_norm
    refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.SRAI .x6 .x10 31⟩) rfl (by decide)
      (hstep32 0x164 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
    bct_norm
    refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.AND .x6 .x6 .x3⟩) rfl (by decide)
      (hstep32 0x168 _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
    bct_norm
    rw [hx3]
    refine byteStepCT_fetch_nat_step (sz := 4) (ins := ⟨.ADD .x10 .x10 .x6⟩) rfl (by decide)
      (hstep32 0x16c _ (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
    bct_norm
    refine eventually_trans _ _ _ _
      (c0_decomp_st_ct (lo := lo) (by omega) hlo2 _ st polyA vecBuf R _ idx _ ra hst hp hv hidx
        heven
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx1])
        (by
          simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
          rfl)
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx12])
        hmem) fun st' h => .done st' ?_
    rcases h with ⟨hpc', ⟨st₁, p₁, vb₁, h1L, h2L, h3L, hdm', h1e, h2e, h3e, hx11', hpr'⟩, hlk'⟩
    refine ⟨hpc', ⟨st₁, p₁, vb₁, h1L, h2L, h3L, hdm', h1e, h2e, h3e, hx11',
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hpr' r hr.2.2.2.1,
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1))]⟩,
      by
        rw [hlk']
        unfold decompDTailLeak
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
          List.cons_append, List.nil_append]⟩

private theorem c0_decomp_ref2_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (bits idx nb : Nat) (mode : Bool) (bb w ra : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256) (hlt : nb < bits)
    (heven : ra.getLsbD 0 = false)
    (hst3 : st[3]'(by omega) = (1#32 <<< bits) >>> 1)
    (hst4 : st[4]'(by omega) = if mode then 1#32 else 0#32)
    (hx1 : d.regs.get .x1 = ra) (hx2 : d.regs.get .x2 = c0StackBase)
    (hx3 : d.regs.get .x3 = c0Q) (hx6 : d.regs.get .x6 = w)
    (hx7 : d.regs.get .x7 = BitVec.ofNat 32 bits)
    (hx11 : d.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx12 : d.regs.get .x12 = c0PolyABase + 512#32)
    (hx13 : d.regs.get .x13 = bb) (hx14 : d.regs.get .x14 = BitVec.ofNat 32 nb)
    (hx15 : d.regs.get .x15 = w <<< nb)
    (hx27 : d.regs.get .x27 = (1#32 <<< bits) - 1#32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x118#32 else ra
    let raw := bb ||| (w <<< nb)
    let polyA' := words32SetHalf polyA idx (decompDLaneStep bits mode
      (words32GetHalf polyA idx (by omega)) raw)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x124 0x180) 0x124#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA' ∧ vecBuf₁ = vecBuf ∧
          s.ms.data.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
          s.ms.data.regs.get .x13 = w >>> (bits - nb) ∧
          s.ms.data.regs.get .x14 = BitVec.ofNat 32 (32 - (bits - nb)) ∧
          (∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 13, 14, 15] →
            s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ ([.fetch 0x124#32 4, .fetch 0x128#32 4, .fetch 0x12c#32 4,
          .fetch 0x130#32 4, .fetch 0x134#32 2, .fetch 0x136#32 2, .jump] ++
          decompDTailLeak mode idx ra))
      ⟨⟨d, Int64.ofNat 0x124⟩, []⟩ := by
  dsimp only
  have hSub : BitVec.ofNat 32 bits - BitVec.ofNat 32 nb = BitVec.ofNat 32 (bits - nb) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hbits with rfl | rfl <;> omega
  have hSub32 : (0#32 + BitVec.setWidth 32 (Int64.toBitVec 32)) - BitVec.ofNat 32 (bits - nb) =
      BitVec.ofNat 32 (32 - (bits - nb)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show ((0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 32)).toNat = 32 by decide]
    rcases hbits with rfl | rfl <;> omega
  bct_step ⟨.OR .x10 .x13 .x15⟩
  rw [hx13, hx15]
  bct_step ⟨.SUB .x15 .x7 .x14⟩
  rw [hx7, hx14, hSub]
  bct_step ⟨.SRL .x13 .x6 .x15⟩
  rw [hx6, show (BitVec.ofNat 32 (bits - nb)).toNat % 32 = bits - nb by
    rw [BitVec.toNat_ofNat]
    rcases hbits with rfl | rfl <;> omega]
  bct_step ⟨.ADDI .x14 .x0 (.int64 32)⟩
  bct_step ⟨.SUB .x14 .x14 .x15⟩
  rw [hSub32]
  bct_step ⟨.JAL .x0 (.int64 14)⟩
  bct_jmp 0x136 0x138 14 0x144
  refine eventually_trans _ _ _ _
    (c0_decomp_tail_ct (lo := 0x124) (by decide) (by decide) _ st polyA vecBuf R
      [.fetch 0x124#32 4, .fetch 0x128#32 4, .fetch 0x12c#32 4, .fetch 0x130#32 4,
       .fetch 0x134#32 2, .fetch 0x136#32 2, .jump]
      bits idx mode (bb ||| (w <<< nb)) ra hst hp hv hbits hidx heven hst3 hst4
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx1])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx7])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx12])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx27])
      hmem) fun stF' hstF' => .done stF' ?_
  rcases hstF' with ⟨hpcF', ⟨st₁, p₁, vb₁, h1L, h2L, h3L, hdm', h1e, h2e, h3e, hx11', hpres'⟩, hlk'⟩
  refine ⟨hpcF', ⟨st₁, p₁, vb₁, h1L, h2L, h3L, hdm', h1e, h2e, h3e, hx11',
    by
      rw [hpres' .x13 (by decide)]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
    by
      rw [hpres' .x14 (by decide)]
      simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true],
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hpres' r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.2]),
        RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.1)),
        RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1)),
        RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2)),
        RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1))]⟩, hlk'⟩

private theorem c0_decomp_have_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (bits idx nb : Nat) (mode : Bool) (bb ra : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256) (hnb : bits ≤ nb ∧ nb < 32)
    (heven : ra.getLsbD 0 = false)
    (hst3 : st[3]'(by omega) = (1#32 <<< bits) >>> 1)
    (hst4 : st[4]'(by omega) = if mode then 1#32 else 0#32)
    (hx1 : d.regs.get .x1 = ra) (hx2 : d.regs.get .x2 = c0StackBase)
    (hx3 : d.regs.get .x3 = c0Q) (hx7 : d.regs.get .x7 = BitVec.ofNat 32 bits)
    (hx11 : d.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx12 : d.regs.get .x12 = c0PolyABase + 512#32)
    (hx13 : d.regs.get .x13 = bb) (hx14 : d.regs.get .x14 = BitVec.ofNat 32 nb)
    (hx27 : d.regs.get .x27 = (1#32 <<< bits) - 1#32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x118#32 else ra
    let polyA' := words32SetHalf polyA idx (decompDLaneStep bits mode
      (words32GetHalf polyA idx (by omega)) bb)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x138 0x180) 0x138#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA' ∧ vecBuf₁ = vecBuf ∧
          s.ms.data.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
          s.ms.data.regs.get .x13 = bb >>> bits ∧
          s.ms.data.regs.get .x14 = BitVec.ofNat 32 (nb - bits) ∧
          (∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 13, 14, 15] →
            s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ ([.fetch 0x138#32 4, .fetch 0x13c#32 4, .fetch 0x140#32 4] ++
          decompDTailLeak mode idx ra))
      ⟨⟨d, Int64.ofNat 0x138⟩, []⟩ := by
  dsimp only
  have hSubNb : BitVec.ofNat 32 nb - BitVec.ofNat 32 bits = BitVec.ofNat 32 (nb - bits) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hbits with rfl | rfl <;> omega
  bct_step ⟨.ADDI .x10 .x13 (.int64 0)⟩
  rw [hx13]
  bct_step ⟨.SRL .x13 .x13 .x7⟩
  rw [hx13, hx7, show (BitVec.ofNat 32 bits).toNat % 32 = bits by
    rcases hbits with rfl | rfl <;> decide]
  bct_step ⟨.SUB .x14 .x14 .x7⟩
  rw [hx14, hx7, hSubNb]
  refine eventually_trans _ _ _ _
    (c0_decomp_tail_ct (lo := 0x138) (by decide) (by decide) _ st polyA vecBuf R
      [.fetch 0x138#32 4, .fetch 0x13c#32 4, .fetch 0x140#32 4]
      bits idx mode bb ra hst hp hv hbits hidx heven hst3 hst4
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx1])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx7])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx12])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx27])
      hmem) fun stF' hstF' => .done stF' ?_
  rcases hstF' with ⟨hpcF', ⟨st₁, p₁, vb₁, h1L, h2L, h3L, hdm', h1e, h2e, h3e, hx11', hpres'⟩, hlk'⟩
  refine ⟨hpcF', ⟨st₁, p₁, vb₁, h1L, h2L, h3L, hdm', h1e, h2e, h3e, hx11',
    by
      rw [hpres' .x13 (by decide)]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
    by
      rw [hpres' .x14 (by decide)]
      simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true],
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hpres' r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.2]),
        RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.1)),
        RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1)),
        RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1))]⟩, hlk'⟩

/-! ## 2. Single-Iteration `CoreIoExec` Helpers & Full `.L_decomp_d` Theorem -/

private theorem bv32_slt_small {nb bits : Nat} (hnb : nb < 32) (hbits : bits = 4 ∨ bits = 10) :
    (BitVec.ofNat 32 nb).slt (BitVec.ofNat 32 bits) = decide (nb < bits) := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : nb < 2 ^ 32),
    Nat.mod_eq_of_lt (by rcases hbits with rfl | rfl <;> decide : bits < 2 ^ 32)]
  have h1 : Int.bmod nb (2 ^ 32) = (nb : Int) := by
    rw [Int.bmod_def]
    split <;> omega
  have h2 : Int.bmod bits (2 ^ 32) = (bits : Int) := by
    rw [Int.bmod_def]
    rcases hbits with rfl | rfl <;> (split <;> omega)
  rw [h1, h2]
  by_cases h : nb < bits <;> simp [h]

private theorem c0_decomp_iter_refill_exec {c : BioCoreState} {sh : BioSharedState}
    {stF p vecBuf rest : List (BitVec 32)} {bits idx nb : Nat} {mode : Bool} {bb w ra : BitVec 32}
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256) (hnb : nb < 32) (hlt : nb < bits)
    (heven : ra.getLsbD 0 = false)
    (hs : Core0SramState c sh stF p vecBuf) (hreg : Core0RegInv c.regs)
    (hst3 : stF[3]'(by have := hs.2.2.2.1; omega) = (1#32 <<< bits) >>> 1)
    (hst4 : stF[4]'(by have := hs.2.2.2.1; omega) = if mode then 1#32 else 0#32)
    (hpc : c.pc = 0x118#32) (hx1 : c.regs.X1 = ra)
    (hx7 : c.regs.X7 = BitVec.ofNat 32 bits)
    (hx11 : c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx12 : c.regs.X12 = c0PolyABase + 512#32)
    (hx13 : c.regs.X13 = bb) (hx14 : c.regs.X14 = BitVec.ofNat 32 nb)
    (hx27 : c.eventMask = (1#32 <<< bits) - 1#32)
    (hf0 : (sh.fifos.get ⟨0, by decide⟩).entries = w :: rest) :
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x118#32 else ra
    let p' := words32SetHalf p idx (decompDLaneStep bits mode
      (words32GetHalf p idx (by have := hs.2.2.2.2.1; omega)) (bb ||| (w <<< nb)))
    ∃ (c₂ : BioCoreState) (sh₂ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (decompDRefillIterPcs mode idx ra).length →
        CoreIoExec 0 c sh clks c₂ sh₂ [.fifoPop ⟨0, by decide⟩ w]
          (decompDRefillIterPcs mode idx ra)) ∧
      Core0SramState c₂ sh₂ stF p' vecBuf ∧ Core0RegInv c₂.regs ∧ c₂.pc = outPc ∧
      c₂.regs.X1 = ra ∧ c₂.regs.X7 = BitVec.ofNat 32 bits ∧
      c₂.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
      c₂.regs.X12 = c0PolyABase + 512#32 ∧
      c₂.regs.X13 = w >>> (bits - nb) ∧ c₂.regs.X14 = BitVec.ofNat 32 (32 - (bits - nb)) ∧
      c₂.eventMask = (1#32 <<< bits) - 1#32 ∧
      (sh₂.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₂.fifos.get fid = sh.fifos.get fid) ∧
      sh₂.eventBits = sh.eventBits ∧ sh₂.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  obtain ⟨cH, shH, stH, pH, vbH, rfH, hHdr, hsH, hpcH, hregH, _, hHev,
      ⟨hstH, hpH, hvH, hHrf⟩, hfH, heH, hfeH⟩ :=
    c0_lift_subr (lo := 0x118) (hi := 0x11c) (pc₀ := 0x118) (ra := 0x11c#32)
      (L := [.fetch 0x118#32 4, .branch false])
      (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = p ∧ vb₁ = vecBuf ∧ rf = c.toScratchRegFile)
      (by decide) (by decide) (by decide) (by decide) c0DecompHdr_pure hs hpc
      (fun d R hregs hmem => by
        bct_step ⟨.BGE .x14 .x7 (.int64 32)⟩
        rw [hregs, c.toScratchRegFile_get_lt16 (by decide),
          c.toScratchRegFile_get_lt16 (by decide),
          show c.regs.get .x14 = BitVec.ofNat 32 nb from hx14,
          show c.regs.get .x7 = BitVec.ofNat 32 bits from hx7,
          bv32_slt_small hnb hbits, decide_eq_true hlt]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x11c (by decide)).symm,
          ⟨stF, p, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, hregs⟩, rfl⟩)
  rw [hstH, hpH, hvH] at hsH
  have hHrc : ∀ r : Reg, r.toNat < 16 → cH.regs.get r = c.regs.get r := fun r hr => by
    rw [hregH r hr, hHrf, c.toScratchRegFile_get_lt16 hr]
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hsH.2.2.1 0x11c 4
    (.ADDI .x6 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpcH] at hdec0
  let cPop : BioCoreState := { setBioScratch cH .x6 w with pc := 0x120#32 }
  let shPop : BioSharedState :=
    { shH with fifos := shH.fifos.set ⟨0, by decide⟩ (shH.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop : ∀ clk,
      CoreIoExec 0 cH shH [clk] cPop shPop [.fifoPop ⟨0, by decide⟩ w] [0x11c#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x6) (isAdd := false) clk
      hsH.1 hsH.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide)
      (by
        rw [hfH]
        exact hf0)
    rw [hpcH, hsz0,
      show ((0x11c#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x120#32 by decide] at h
    exact h
  have hsPop : Core0SramState cPop shPop stF p vecBuf :=
    ⟨hsH.1, hsH.2.1, hsH.2.2.1, hstL, hpL, hvL,
      hsH.2.2.2.2.2.2.1, hsH.2.2.2.2.2.2.2.1, hsH.2.2.2.2.2.2.2.2⟩
  have hfPop0 : (shPop.fifos.get ⟨0, by decide⟩).entries = rest := by
    dsimp only [shPop]
    rw [Vec4.get_set_same, hfH]
    cases hf : sh.fifos.get ⟨0, by decide⟩ with
    | mk es lr =>
      simp only [hf] at hf0
      simp [BioFifo.pop, hf0]
  have hfPopOth : ∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ →
      shPop.fifos.get fid = sh.fifos.get fid := fun fid hne => by
    dsimp only [shPop]
    rw [Vec4.get_set_of_ne _ (Ne.symm hne), hfH]
  obtain ⟨cR1, shR1, stR1, pR1, vbR1, rfR1, hR1, hsR1, hpcR1, hregR1, _, hR1ev,
      ⟨hstR1, hpR1, hvR1, hR1x15, hR1pres⟩, hfR1, heR1, hfeR1⟩ :=
    c0_lift_subr (lo := 0x120) (hi := 0x124) (pc₀ := 0x120) (ra := 0x124#32)
      (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = p ∧ vb₁ = vecBuf ∧
        rf.get .x15 = w <<< nb ∧ ∀ r : Reg, r ≠ .x15 → rf.get r = cPop.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0DecompRef1_pure hsPop rfl
      (fun d R hregs hmem => by
        bct_step ⟨.SLL .x15 .x6 .x14⟩
        have hx6p : d.regs.get .x6 = w := by
          rw [hregs, cPop.toScratchRegFile_get_lt16 (by decide)]
          rfl
        have hx14p : d.regs.get .x14 = BitVec.ofNat 32 nb := by
          rw [hregs, cPop.toScratchRegFile_get_lt16 (by decide)]
          change cH.regs.get .x14 = _
          rw [hHrc .x14 (by decide)]
          exact hx14
        rw [hx6p, hx14p, show (BitVec.ofNat 32 nb).toNat % 32 = nb by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 32),
            Nat.mod_eq_of_lt hnb]]
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x124 (by decide)).symm,
          ⟨stF, p, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
            by
              dsimp only
              rw [RegFile.get_set_same _ (by decide)],
            fun r hr => by
              rw [← hregs]
              exact RegFile.get_set_of_ne _ (Ne.symm hr) _⟩, rfl⟩)
  rw [hstR1, hpR1, hvR1] at hsR1
  have hR1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [6, 15] → cR1.regs.get r = c.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hregR1 r hr, hR1pres r (reg_ne_of_toNat_ne hnm.2), cPop.toScratchRegFile_get_lt16 hr]
      have hcP : cPop.regs.get r = cH.regs.get r := by
        cases r <;> first | rfl | exact absurd rfl hnm.1 | exact absurd hr (by decide)
      rw [hcP, hHrc r hr]
  have hR1x6 : cR1.regs.get .x6 = w := by
    rw [hregR1 .x6 (by decide), hR1pres .x6 (by decide), cPop.toScratchRegFile_get_lt16 (by decide)]
    rfl
  have hR1evEq : cR1.eventMask = (1#32 <<< bits) - 1#32 := by
    rw [hR1ev, hR1pres .x27 (by decide), cPop.toScratchRegFile_get_x27]
    change cH.eventMask = _
    rw [hHev, hHrf, c.toScratchRegFile_get_x27]
    exact hx27
  let outPc : BitVec 32 := if idx + 1 != 256 then 0x118#32 else ra
  let p' := words32SetHalf p idx (decompDLaneStep bits mode
    (words32GetHalf p idx (by omega)) (bb ||| (w <<< nb)))
  let L2 : LeakTrace 32 :=
    [.fetch 0x124#32 4, .fetch 0x128#32 4, .fetch 0x12c#32 4, .fetch 0x130#32 4,
     .fetch 0x134#32 2, .fetch 0x136#32 2, .jump] ++ decompDTailLeak mode idx ra
  obtain ⟨c2, sh2, st2, p2, vb2, rf2, hR2, hs2, hpc2, hreg2, _, h2ev,
      ⟨hst2, hp2, hv2, h2x11, h2x13, h2x14, h2pres⟩, hf2, he2, hfe2⟩ :=
    c0_lift_subr (lo := 0x124) (hi := 0x180) (pc₀ := 0x124) (ra := outPc) (L := L2)
      (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = p' ∧ vb₁ = vecBuf ∧
        rf.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
        rf.get .x13 = w >>> (bits - nb) ∧
        rf.get .x14 = BitVec.ofNat 32 (32 - (bits - nb)) ∧
        ∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 13, 14, 15] →
          rf.get r = cR1.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0DecompRef2_pure hsR1 hpcR1
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_decomp_ref2_ct d stF p vecBuf R bits idx nb mode bb w ra hstL hpL hvL hbits hidx
          hlt heven hst3 hst4
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide),
            hR1rc .x1 (by decide) (by decide)]; exact hx1)
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide),
            hR1rc .x2 (by decide) (by decide)]; exact hreg.1)
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide),
            hR1rc .x3 (by decide) (by decide)]; exact hreg.2.1)
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide), hR1x6])
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide),
            hR1rc .x7 (by decide) (by decide)]; exact hx7)
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide),
            hR1rc .x11 (by decide) (by decide)]; exact hx11)
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide),
            hR1rc .x12 (by decide) (by decide)]; exact hx12)
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide),
            hR1rc .x13 (by decide) (by decide)]; exact hx13)
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide),
            hR1rc .x14 (by decide) (by decide)]; exact hx14)
          (by rw [hregs, cR1.toScratchRegFile_get_lt16 (by decide), hregR1 .x15 (by decide),
            hR1x15])
          (by rw [hregs, cR1.toScratchRegFile_get_x27, hR1evEq])
          hmem)
  rw [hst2, hp2, hv2] at hs2
  have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 10, 11, 13, 14, 15] →
      c2.regs.get r = c.regs.get r := fun r hr hnm => by
    have h1nm : r.toNat ∉ [6, 15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm ⊢
      exact ⟨hnm.2.1, hnm.2.2.2.2.2.2⟩
    rw [hreg2 r hr, h2pres r hnm, cR1.toScratchRegFile_get_lt16 hr, hR1rc r hr h1nm]
  refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
    core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpc2,
    (h2rc .x1 (by decide) (by decide)).trans hx1,
    (h2rc .x7 (by decide) (by decide)).trans hx7,
    (hreg2 .x11 (by decide)).trans h2x11,
    (h2rc .x12 (by decide) (by decide)).trans hx12,
    (hreg2 .x13 (by decide)).trans h2x13,
    (hreg2 .x14 (by decide)).trans h2x14,
    by rw [h2ev, h2pres .x27 (by decide), cR1.toScratchRegFile_get_x27, hR1evEq],
    by rw [hf2, hfR1]; exact hfPop0,
    fun fid hne => by rw [hf2, hfR1]; exact hfPopOth fid hne,
    he2.trans (heR1.trans heH), hfe2.trans (hfeR1.trans hfeH)⟩
  match clks with
  | k0 :: k1 :: k2 :: kRest =>
    have h1 := ((hHdr [k0] rfl).trans (hPop k1)).trans (hR1 [k2] rfl)
    have h2 := hR2 kRest (by
      unfold decompDRefillIterPcs at hcl
      dsimp only [L2]
      rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, List.length_append, List.length_cons] at hcl ⊢
      omega)
    simpa [decompDRefillIterPcs, L2, fetchPcsOfLeak_append, fetchPcsOfLeak] using h1.trans h2
  | [] | [_] | [_, _] =>
    unfold decompDRefillIterPcs at hcl
    simp at hcl

private theorem c0_decomp_iter_have_exec {c : BioCoreState} {sh : BioSharedState}
    {stF p vecBuf : List (BitVec 32)} {bits idx nb : Nat} {mode : Bool} {bb ra : BitVec 32}
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256) (hnb : bits ≤ nb ∧ nb < 32)
    (heven : ra.getLsbD 0 = false)
    (hs : Core0SramState c sh stF p vecBuf) (hreg : Core0RegInv c.regs)
    (hst3 : stF[3]'(by have := hs.2.2.2.1; omega) = (1#32 <<< bits) >>> 1)
    (hst4 : stF[4]'(by have := hs.2.2.2.1; omega) = if mode then 1#32 else 0#32)
    (hpc : c.pc = 0x118#32) (hx1 : c.regs.X1 = ra)
    (hx7 : c.regs.X7 = BitVec.ofNat 32 bits)
    (hx11 : c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx12 : c.regs.X12 = c0PolyABase + 512#32)
    (hx13 : c.regs.X13 = bb) (hx14 : c.regs.X14 = BitVec.ofNat 32 nb)
    (hx27 : c.eventMask = (1#32 <<< bits) - 1#32) :
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x118#32 else ra
    let p' := words32SetHalf p idx (decompDLaneStep bits mode
      (words32GetHalf p idx (by have := hs.2.2.2.2.1; omega)) bb)
    ∃ (c₂ : BioCoreState) (sh₂ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (decompDHaveIterPcs mode idx ra).length →
        CoreIoExec 0 c sh clks c₂ sh₂ [] (decompDHaveIterPcs mode idx ra)) ∧
      Core0SramState c₂ sh₂ stF p' vecBuf ∧ Core0RegInv c₂.regs ∧ c₂.pc = outPc ∧
      c₂.regs.X1 = ra ∧ c₂.regs.X7 = BitVec.ofNat 32 bits ∧
      c₂.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
      c₂.regs.X12 = c0PolyABase + 512#32 ∧
      c₂.regs.X13 = bb >>> bits ∧ c₂.regs.X14 = BitVec.ofNat 32 (nb - bits) ∧
      c₂.eventMask = (1#32 <<< bits) - 1#32 ∧
      sh₂.fifos = sh.fifos ∧ sh₂.eventBits = sh.eventBits ∧
      sh₂.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  have hnlt : ¬ nb < bits := by omega
  obtain ⟨cH, shH, stH, pH, vbH, rfH, hHdr, hsH, hpcH, hregH, _, hHev,
      ⟨hstH, hpH, hvH, hHrf⟩, hfH, heH, hfeH⟩ :=
    c0_lift_subr (lo := 0x118) (hi := 0x11c) (pc₀ := 0x118) (ra := 0x138#32)
      (L := [.fetch 0x118#32 4, .branch true])
      (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = p ∧ vb₁ = vecBuf ∧ rf = c.toScratchRegFile)
      (by decide) (by decide) (by decide) (by decide) c0DecompHdr_pure hs hpc
      (fun d R hregs hmem => by
        bct_step ⟨.BGE .x14 .x7 (.int64 32)⟩
        rw [hregs, c.toScratchRegFile_get_lt16 (by decide),
          c.toScratchRegFile_get_lt16 (by decide),
          show c.regs.get .x14 = BitVec.ofNat 32 nb from hx14,
          show c.regs.get .x7 = BitVec.ofNat 32 bits from hx7,
          bv32_slt_small hnb.2 hbits, decide_eq_false hnlt]
        bct_jmp 0x118 0x11c 32 0x138
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x138 (by decide)).symm,
          ⟨stF, p, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, hregs⟩, rfl⟩)
  rw [hstH, hpH, hvH] at hsH
  have hHrc : ∀ r : Reg, r.toNat < 16 → cH.regs.get r = c.regs.get r := fun r hr => by
    rw [hregH r hr, hHrf, c.toScratchRegFile_get_lt16 hr]
  have hHevEq : cH.eventMask = (1#32 <<< bits) - 1#32 := by
    rw [hHev, hHrf, c.toScratchRegFile_get_x27]
    exact hx27
  let outPc : BitVec 32 := if idx + 1 != 256 then 0x118#32 else ra
  let p' := words32SetHalf p idx (decompDLaneStep bits mode (words32GetHalf p idx (by omega)) bb)
  let L2 : LeakTrace 32 :=
    [.fetch 0x138#32 4, .fetch 0x13c#32 4, .fetch 0x140#32 4] ++ decompDTailLeak mode idx ra
  obtain ⟨c2, sh2, st2, p2, vb2, rf2, hR2, hs2, hpc2, hreg2, _, h2ev,
      ⟨hst2, hp2, hv2, h2x11, h2x13, h2x14, h2pres⟩, hf2, he2, hfe2⟩ :=
    c0_lift_subr (lo := 0x138) (hi := 0x180) (pc₀ := 0x138) (ra := outPc) (L := L2)
      (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = p' ∧ vb₁ = vecBuf ∧
        rf.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
        rf.get .x13 = bb >>> bits ∧ rf.get .x14 = BitVec.ofNat 32 (nb - bits) ∧
        ∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 13, 14, 15] →
          rf.get r = cH.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0DecompHave_pure hsH hpcH
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_decomp_have_ct d stF p vecBuf R bits idx nb mode bb ra hstL hpL hvL hbits hidx
          hnb heven hst3 hst4
          (by rw [hregs, cH.toScratchRegFile_get_lt16 (by decide), hHrc .x1 (by decide)]; exact hx1)
          (by rw [hregs, cH.toScratchRegFile_get_lt16 (by decide),
            hHrc .x2 (by decide)]; exact hreg.1)
          (by rw [hregs, cH.toScratchRegFile_get_lt16 (by decide),
            hHrc .x3 (by decide)]; exact hreg.2.1)
          (by rw [hregs, cH.toScratchRegFile_get_lt16 (by decide), hHrc .x7 (by decide)]; exact hx7)
          (by rw [hregs, cH.toScratchRegFile_get_lt16 (by decide),
            hHrc .x11 (by decide)]; exact hx11)
          (by rw [hregs, cH.toScratchRegFile_get_lt16 (by decide),
            hHrc .x12 (by decide)]; exact hx12)
          (by rw [hregs, cH.toScratchRegFile_get_lt16 (by decide),
            hHrc .x13 (by decide)]; exact hx13)
          (by rw [hregs, cH.toScratchRegFile_get_lt16 (by decide),
            hHrc .x14 (by decide)]; exact hx14)
          (by rw [hregs, cH.toScratchRegFile_get_x27, hHevEq])
          hmem)
  rw [hst2, hp2, hv2] at hs2
  have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 10, 11, 13, 14, 15] →
      c2.regs.get r = c.regs.get r := fun r hr hnm => by
    rw [hreg2 r hr, h2pres r hnm, cH.toScratchRegFile_get_lt16 hr, hHrc r hr]
  refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
    core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpc2,
    (h2rc .x1 (by decide) (by decide)).trans hx1,
    (h2rc .x7 (by decide) (by decide)).trans hx7,
    (hreg2 .x11 (by decide)).trans h2x11,
    (h2rc .x12 (by decide) (by decide)).trans hx12,
    (hreg2 .x13 (by decide)).trans h2x13,
    (hreg2 .x14 (by decide)).trans h2x14,
    by rw [h2ev, h2pres .x27 (by decide), cH.toScratchRegFile_get_x27, hHevEq],
    hf2.trans hfH, he2.trans heH, hfe2.trans hfeH⟩
  match clks with
  | k0 :: kRest =>
    have h1 := hHdr [k0] rfl
    have h2 := hR2 kRest (by
      unfold decompDHaveIterPcs at hcl
      dsimp only [L2]
      rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, List.length_append, List.length_cons] at hcl ⊢
      omega)
    simpa [decompDHaveIterPcs, L2, fetchPcsOfLeak_append, fetchPcsOfLeak] using h1.trans h2
  | [] =>
    unfold decompDHaveIterPcs at hcl
    simp at hcl

/-- **`.L_decomp_d` (`0x0f8..0x180`) Full `CoreIoExec` Theorem:**
for `d ∈ {4, 10}` and `mode ∈ {false, true}`, pops `8 * d` words (`32` for `d = 4`, `80` for
`d = 10`) from `FIFO0`, computes `decompDLoop d mode 256 0 polyA 0 0 ws`, preserves
`Core0RegInv`, `st[0..2]`, `vecBuf`, and returns to `ra` with fixed secret-independent PC trace
`decompDFullPcs d mode ra` and `NoFifo3Ops`. -/
theorem c0_decomp_d_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf ws rest : List (BitVec 32)} {bits : Nat} {mode : Bool} {ra : BitVec 32}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x0f8#32) (hx1 : c₀.regs.X1 = ra) (heven : ra.getLsbD 0 = false)
    (hbits : bits = 4 ∨ bits = 10)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 bits)
    (hx15 : c₀.regs.X15 = if mode then 1#32 else 0#32)
    (hws : ws.length = 8 * bits)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = ws ++ rest) :
    let res := decompDLoop bits mode 256 0 polyA 0#32 0 ws
    let ops := ws.map (BioIoOp.fifoPop ⟨0, by decide⟩)
    let pcs := decompDFullPcs bits mode ra
    let stF := (st.set 4 (if mode then 1#32 else 0#32)).set 3 ((1#32 <<< bits) >>> 1)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs) ∧
      Core0SramState c₁ sh₁ stF res.1 vecBuf ∧
      Core0RegInv c₁.regs ∧ c₁.pc = ra ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  let stF := (st.set 4 (if mode then 1#32 else 0#32)).set 3 ((1#32 <<< bits) >>> 1)
  have hstFL : stF.length = 16 := by simp [stF, hstL]
  have hstF3 : stF[3]'(by omega) = (1#32 <<< bits) >>> 1 := by simp [stF]
  have hstF4 : stF[4]'(by omega) = if mode then 1#32 else 0#32 := by simp [stF]
  obtain ⟨cP, shP, stP, pP, vbP, rfP, hPro, hsP, hpcP, hregP, _, hPev,
      ⟨hstP, hpP, hvP, hPx7, hPx11, hPx12, hPx13, hPx14, hPx27, hPpres⟩, hfP, heP, hfeP⟩ :=
    c0_lift_subr (lo := 0x0f8) (hi := 0x118) (pc₀ := 0x0f8) (ra := 0x118#32)
      (fun rf st₁ p₁ vb₁ =>
        st₁ = stF ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
        rf.get .x7 = BitVec.ofNat 32 bits ∧ rf.get .x11 = c0PolyABase ∧
        rf.get .x12 = c0PolyABase + 512#32 ∧ rf.get .x13 = 0#32 ∧ rf.get .x14 = 0#32 ∧
        rf.get .x27 = (1#32 <<< bits) - 1#32 ∧
        ∀ r : Reg, r.toNat ∉ [5, 7, 11, 12, 13, 14, 27] →
          rf.get r = c₀.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0DecompPro_pure hs₀ hpc
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_decomp_pro_ct d st polyA vecBuf R bits mode hstL hpL hvL hbits
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hreg₀.1)
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx10)
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx15) hmem)
  rw [hstP, hpP, hvP] at hsP
  have hPrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 7, 11, 12, 13, 14, 27] →
      cP.regs.get r = c₀.regs.get r := fun r hr hnm => by
    rw [hregP r hr, hPpres r hnm, c₀.toScratchRegFile_get_lt16 hr]
  have hLoop : ∀ (n idx nb : Nat) (bb : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
      (p ws' : List (BitVec 32)),
      idx + n = 256 → 1 ≤ n → nb < 32 → ws'.length = decompDWordCount bits n nb →
      Core0SramState c sh stF p vecBuf → Core0RegInv c.regs →
      c.pc = 0x118#32 → c.regs.X1 = ra →
      c.regs.X7 = BitVec.ofNat 32 bits →
      c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * idx) →
      c.regs.X12 = c0PolyABase + 512#32 →
      c.regs.X13 = bb → c.regs.X14 = BitVec.ofNat 32 nb →
      c.eventMask = (1#32 <<< bits) - 1#32 →
      (sh.fifos.get ⟨0, by decide⟩).entries = ws' ++ rest →
      let res := decompDLoop bits mode n idx p bb nb ws'
      let ops' := ws'.map (BioIoOp.fifoPop ⟨0, by decide⟩)
      let pcs' := decompDLoopPcs bits mode ra n idx nb
      ∃ (cF : BioCoreState) (shF : BioSharedState),
        (∀ clks : List (BitVec 30), clks.length = pcs'.length →
          CoreIoExec 0 c sh clks cF shF ops' pcs') ∧
        Core0SramState cF shF stF res.1 vecBuf ∧
        Core0RegInv cF.regs ∧ cF.pc = ra ∧
        (shF.fifos.get ⟨0, by decide⟩).entries = rest ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shF.fifos.get fid = sh.fifos.get fid) ∧
        shF.eventBits = sh.eventBits ∧ shF.fifoEvents = sh.fifoEvents := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _ _ _ _ _ h1
      omega
    | succ m ih =>
      intro idx nb bb c sh p ws' hsum _ hnb hws' hs hreg hpcC hx1C hx7C hx11C hx12C hx13C hx14C
        hx27C hf0C
      dsimp only
      have hpC := hs.2.2.2.2.1
      by_cases hlt : nb < bits
      · unfold decompDWordCount at hws'
        simp only [hlt, ↓reduceIte] at hws'
        match ws', hws' with
        | [], hws' =>
          simp only [List.length_nil] at hws'
          omega
        | w :: wsRest, hws' =>
          have hwsRestL : wsRest.length = decompDWordCount bits m (32 - (bits - nb)) := by
            simp at hws'
            omega
          obtain ⟨c2, sh2, hOne, hs2, hreg2, hpc2, h2x1, h2x7, h2x11, h2x12, h2x13, h2x14, h2x27,
              hf20, hf2Oth, he2, hfe2⟩ :=
            c0_decomp_iter_refill_exec hbits (by omega) hnb hlt heven hs hreg hstF3 hstF4 hpcC
              hx1C hx7C hx11C hx12C hx13C hx14C hx27C (by simpa [List.cons_append] using hf0C)
          cases m with
          | zero =>
            have hNil : wsRest = [] :=
              List.eq_nil_of_length_eq_zero (by simpa [decompDWordCount] using hwsRestL)
            subst hNil
            have hEnd : (idx + 1 != 256) = false := by
              rw [show idx + 1 = 256 by omega]
              rfl
            rw [show (if idx + 1 != 256 then 0x118#32 else ra) = ra by simp [hEnd]] at hpc2
            refine ⟨c2, sh2, fun clks hcl => ?_, ?_, hreg2, hpc2, hf20, hf2Oth, he2, hfe2⟩
            · simpa [decompDLoopPcs, hlt] using hOne clks (by simpa [decompDLoopPcs, hlt] using hcl)
            · simpa [decompDLoop, hlt, dite_eq_left (show idx < 2 * p.length by omega)] using hs2
          | succ m' =>
            have hCont : (idx + 1 != 256) = true := by
              simp only [bne_iff_ne, ne_eq]
              omega
            rw [show (if idx + 1 != 256 then 0x118#32 else ra) = 0x118#32 by simp [hCont]] at hpc2
            obtain ⟨cF, shF, hRest, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
              ih (idx + 1) (32 - (bits - nb)) (w >>> (bits - nb)) c2 sh2 _ wsRest
                (by omega) (by omega) (by omega) hwsRestL hs2 hreg2 hpc2
                h2x1 h2x7 h2x11 h2x12 h2x13 h2x14 h2x27 hf20
            refine ⟨cF, shF, fun clks hcl => ?_, ?_, hregF, hpcF, hfF0,
              fun fid hne => (hfFOth fid hne).trans (hf2Oth fid hne),
              heF.trans he2, hfeF.trans hfe2⟩
            · have hdp : decompDLoopPcs bits mode ra (m' + 2) idx nb =
                  decompDRefillIterPcs mode idx ra ++
                    decompDLoopPcs bits mode ra (m' + 1) (idx + 1) (32 - (bits - nb)) := by
                conv => lhs; unfold decompDLoopPcs
                rw [ite_eq_left hlt]
              let L1 := (decompDRefillIterPcs mode idx ra).length
              have hsp : clks = clks.take L1 ++ clks.drop L1 := (List.take_append_drop L1 clks).symm
              rw [hsp, hdp]
              rw [hdp, List.length_append] at hcl
              have h1 := hOne (clks.take L1) (by rw [List.length_take]; omega)
              have h2 := hRest (clks.drop L1) (by rw [List.length_drop]; omega)
              simpa [List.map_cons] using h1.trans h2
            · simpa [decompDLoop, hlt, dite_eq_left (show idx < 2 * p.length by omega)] using hsF
      · unfold decompDWordCount at hws'
        simp only [hlt, ↓reduceIte] at hws'
        obtain ⟨c2, sh2, hOne, hs2, hreg2, hpc2, h2x1, h2x7, h2x11, h2x12, h2x13, h2x14, h2x27,
            hf2, he2, hfe2⟩ :=
          c0_decomp_iter_have_exec hbits (by omega) ⟨by omega, hnb⟩ heven hs hreg hstF3 hstF4 hpcC
            hx1C hx7C hx11C hx12C hx13C hx14C hx27C
        cases m with
        | zero =>
          have hNil : ws' = [] :=
            List.eq_nil_of_length_eq_zero (by simpa [decompDWordCount] using hws')
          subst hNil
          have hEnd : (idx + 1 != 256) = false := by
            rw [show idx + 1 = 256 by omega]
            rfl
          rw [show (if idx + 1 != 256 then 0x118#32 else ra) = ra by simp [hEnd]] at hpc2
          refine ⟨c2, sh2, fun clks hcl => ?_, ?_, hreg2, hpc2,
            by
              rw [hf2]
              simpa using hf0C,
            fun fid _ => by rw [hf2], he2, hfe2⟩
          · simpa [decompDLoopPcs, hlt] using hOne clks (by simpa [decompDLoopPcs, hlt] using hcl)
          · simpa [decompDLoop, hlt, dite_eq_left (show idx < 2 * p.length by omega)] using hs2
        | succ m' =>
          have hCont : (idx + 1 != 256) = true := by
            simp only [bne_iff_ne, ne_eq]
            omega
          rw [show (if idx + 1 != 256 then 0x118#32 else ra) = 0x118#32 by simp [hCont]] at hpc2
          obtain ⟨cF, shF, hRest, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
            ih (idx + 1) (nb - bits) (bb >>> bits) c2 sh2 _ ws'
              (by omega) (by omega) (by omega) hws' hs2 hreg2 hpc2
              h2x1 h2x7 h2x11 h2x12 h2x13 h2x14 h2x27 (by rw [hf2]; exact hf0C)
          refine ⟨cF, shF, fun clks hcl => ?_, ?_, hregF, hpcF, hfF0,
            fun fid hne => (hfFOth fid hne).trans (by rw [hf2]),
            heF.trans he2, hfeF.trans hfe2⟩
          · have hdp : decompDLoopPcs bits mode ra (m' + 2) idx nb =
                decompDHaveIterPcs mode idx ra ++
                  decompDLoopPcs bits mode ra (m' + 1) (idx + 1) (nb - bits) := by
              conv => lhs; unfold decompDLoopPcs
              rw [ite_eq_right hlt]
            let L1 := (decompDHaveIterPcs mode idx ra).length
            have hsp : clks = clks.take L1 ++ clks.drop L1 := (List.take_append_drop L1 clks).symm
            rw [hsp, hdp]
            rw [hdp, List.length_append] at hcl
            have h1 := hOne (clks.take L1) (by rw [List.length_take]; omega)
            have h2 := hRest (clks.drop L1) (by rw [List.length_drop]; omega)
            simpa using h1.trans h2
          · simpa [decompDLoop, hlt, dite_eq_left (show idx < 2 * p.length by omega)] using hsF
  have hwc : decompDWordCount bits 256 0 = 8 * bits := by
    rcases hbits with rfl | rfl
    · exact decompDWordCount_4
    · exact decompDWordCount_10
  obtain ⟨cF, shF, hRun, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
    hLoop 256 0 0 0#32 cP shP polyA ws rfl (by decide) (by decide) (by omega) hsP
      (core0RegInv_of_pres hreg₀ hPrc (by decide) (by decide) (by decide) (by decide) (by decide))
      hpcP
      ((hPrc .x1 (by decide) (by decide)).trans hx1)
      ((hregP .x7 (by decide)).trans hPx7)
      (by
        change cP.regs.get .x11 = _
        rw [hregP .x11 (by decide), hPx11]
        simp)
      ((hregP .x12 (by decide)).trans hPx12)
      ((hregP .x13 (by decide)).trans hPx13)
      ((hregP .x14 (by decide)).trans hPx14)
      (by rw [hPev, hPx27])
      (by
        rw [hfP]
        exact hf0)
  refine ⟨cF, shF, fun clks hcl => ?_, hsF, hregF, hpcF, hfF0,
    fun fid hne => (hfFOth fid hne).trans (by rw [hfP]), heF.trans heP, hfeF.trans hfeP⟩
  have hsp : clks = clks.take 11 ++ clks.drop 11 := (List.take_append_drop 11 clks).symm
  rw [hsp]
  have h1 := hPro (clks.take 11) (by
    rw [List.length_take]
    unfold decompDFullPcs at hcl
    simp [fetchPcsOfLeak] at hcl ⊢
    omega)
  have h2 := hRun (clks.drop 11) (by
    rw [List.length_drop]
    unfold decompDFullPcs at hcl
    simp at hcl
    omega)
  simpa [decompDFullPcs, fetchPcsOfLeak] using h1.trans h2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
