/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0IoEnc12
import Kraken.RISCV.Regs

/-!
# Core 0 `.L_comp_pack` Pure Math & CT Slice Proofs (`MlKem3Prod.Core0IoCompCt`)

Pure FIPS 203 `Compress_d` arithmetic, bit-stream specification, pure-slice certificates, and
`CtProfile.bao1x` `byteStepCT` proofs for `.L_comp_pack` (`0x614..0x6b0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Pure Arithmetic & Bit-Stream Specs for `.L_comp_pack` -/

/-- Pure 1-coefficient compression matching `0x630..0x65c` of `.L_comp_pack`. -/
def compLaneStep (d : Nat) (c : BitVec 16) : BitVec 32 :=
  let v := rvMulhu ((c.zeroExtend 32 <<< d) + 1664#32) c0ZOne
  if d = 10 then v &&& 1023#32 else v &&& 15#32

/-- Exact FIPS 203 `Compress_d` soundness of `compLaneStep` for `d ∈ {4, 10}` and canonical
`c < Q`. -/
theorem compLaneStep_sound (d : Nat) (c : BitVec 16) (hd : d = 4 ∨ d = 10) (hc : c.toNat < mlkemQ) :
    (compLaneStep d c).toNat = compress d c.toNat := by
  have hdMem : d ∈ [1, 4, 5, 10, 11] := by rcases hd with rfl | rfl <;> simp
  rw [← compressShiftMul_eq d c.toNat hdMem hc]
  unfold compLaneStep compressShiftMul mlkemMComp mlkemHalfQ
  have hze : (c.zeroExtend 32).toNat = c.toNat := by
    have h16 := c.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)]
  have hmul : (rvMulhu ((c.zeroExtend 32 <<< d) + 1664#32) c0ZOne).toNat =
      ((c.toNat * 2 ^ d + 1664) * 1290168) / 2 ^ 32 := by
    unfold rvMulhu
    have hc' : c.toNat < 3329 := hc
    have hsh : ((c.zeroExtend 32 <<< d) + 1664#32).toNat = c.toNat * 2 ^ d + 1664 := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hze, Nat.shiftLeft_eq,
        show (1664#32 : BitVec 32).toNat = 1664 from rfl]
      rcases hd with rfl | rfl
      · rw [Nat.mod_eq_of_lt (by omega : c.toNat * 2 ^ 4 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : c.toNat * 2 ^ 4 + 1664 < 2 ^ 32)]
      · rw [Nat.mod_eq_of_lt (by omega : c.toNat * 2 ^ 10 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : c.toNat * 2 ^ 10 + 1664 < 2 ^ 32)]
    have hz : c0ZOne.toNat = 1290168 := by decide
    have ha32 : c.toNat * 2 ^ d + 1664 < 2 ^ 32 := by rcases hd with rfl | rfl <;> omega
    have hb32 : 1290168 < 2 ^ 32 := by decide
    have h264 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by rw [← Nat.pow_add]
    have hfit : (c.toNat * 2 ^ d + 1664) * 1290168 < 2 ^ 64 := by
      rw [← h264]
      exact Nat.mul_lt_mul_of_lt_of_lt ha32 hb32
    have hlt64a : c.toNat * 2 ^ d + 1664 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le ha32 (Nat.pow_le_pow_right (by decide) (by decide))
    have hlt64b : 1290168 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hb32 (Nat.pow_le_pow_right (by decide) (by decide))
    have hlt32 : ((c.toNat * 2 ^ d + 1664) * 1290168) / 2 ^ 32 < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32), h264]
      exact hfit
    rw [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, hsh, hz,
      show (32 + 32 : Nat) = 64 from rfl, Nat.mod_eq_of_lt hlt64a, Nat.mod_eq_of_lt hlt64b,
      Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt hlt32]
  rcases hd with rfl | rfl
  · simp only [show (4 : Nat) ≠ 10 by decide, ↓reduceIte, BitVec.toNat_and, hmul,
      show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  · simp only [↓reduceIte, BitVec.toNat_and, hmul,
      show (1023#32 : BitVec 32).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- Exact state-transition recurrence of `.L_comp_pack` over `n` remaining coefficients, returning
`(ops, finalDiff)`. -/
def compPackLoop (d : Nat) (fo : Bool) (polyA : List (BitVec 32)) :
    Nat → Nat → BitVec 32 → Nat → BitVec 32 → List (BitVec 32) → List BioIoOp × BitVec 32
  | 0, _, _, _, diff, _ => ([], diff)
  | n + 1, idx, bb, nb, diff, expWs =>
    let c := if h : idx < 2 * polyA.length then words32GetHalf polyA idx h else 0#16
    let q := compLaneStep d c
    let bb1 := bb ||| (q <<< nb)
    let nb1 := nb + d
    if nb1 < 32 then
      compPackLoop d fo polyA n (idx + 1) bb1 nb1 diff expWs
    else
      let nb2 := nb1 - 32
      let bb2 := if nb2 = 0 then 0#32 else q >>> (d - nb2)
      if !fo then
        let (ops', diff') := compPackLoop d fo polyA n (idx + 1) bb2 nb2 diff expWs
        (.fifoPush ⟨0, by decide⟩ bb1 :: ops', diff')
      else
        match expWs with
        | [] => ([], diff)
        | w :: ws' =>
          let diff1 := diff ||| (w ^^^ bb1)
          let (ops', diff') := compPackLoop d fo polyA n (idx + 1) bb2 nb2 diff1 ws'
          (.fifoPop ⟨0, by decide⟩ w :: ops', diff')

/-- Number of 32-bit packed words emitted/compared by `n` iterations of `.L_comp_pack` from `nb`. -/
def compPackWordCount (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, nb =>
    if nb + d < 32 then compPackWordCount d n (nb + d) else 1 + compPackWordCount d n (nb + d - 32)

theorem compPackWordCount_4 : compPackWordCount 4 256 0 = 32 := by
  have hstep : ∀ k, compPackWordCount 4 (8 * (k + 1)) 0 = 1 + compPackWordCount 4 (8 * k) 0 :=
    fun k => by simp [show 8 * (k + 1) = 8 * k + 8 by omega, compPackWordCount]
  have hgen : ∀ k, compPackWordCount 4 (8 * k) 0 = k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep k, ih]
      omega
  exact hgen 32

theorem compPackWordCount_10 : compPackWordCount 10 256 0 = 80 := by
  have hstep : ∀ k, compPackWordCount 10 (16 * (k + 1)) 0 = 5 + compPackWordCount 10 (16 * k) 0 :=
    fun k => by
      simp [show 16 * (k + 1) = 16 * k + 16 by omega, compPackWordCount]
      omega
  have hgen : ∀ k, compPackWordCount 10 (16 * k) 0 = 5 * k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep k, ih]
      omega
  exact hgen 16

/-! ## 2. Pure-Slice Certificates & PC Traces for `.L_comp_pack` -/

theorem c0CompProA_pure : BioImagePureRv32eScratch (c0Subr 0x614 0x62c) 0x614#32 :=
  c0Subr_pure_of_hwCheck 0x614 0x62c (by decide) (by decide) (by decide) (by decide)
theorem c0CompProB_pure : BioImagePureRv32eScratch (c0Subr 0x62c 0x630) 0x62c#32 :=
  c0Subr_pure_of_hwCheck 0x62c 0x630 (by decide) (by decide) (by decide) (by decide)
theorem c0CompLd_pure : BioImagePureRv32eScratch (c0Subr 0x630 0x63c) 0x630#32 :=
  c0Subr_pure_of_hwCheck 0x630 0x63c (by decide) (by decide) (by decide) (by decide)
theorem c0CompM4_pure : BioImagePureRv32eScratch (c0Subr 0x644 0x64c) 0x644#32 :=
  c0Subr_pure_of_hwCheck 0x644 0x64c (by decide) (by decide) (by decide) (by decide)
theorem c0CompS10_pure : BioImagePureRv32eScratch (c0Subr 0x64c 0x650) 0x64c#32 :=
  c0Subr_pure_of_hwCheck 0x64c 0x650 (by decide) (by decide) (by decide) (by decide)
theorem c0CompM10_pure : BioImagePureRv32eScratch (c0Subr 0x654 0x65c) 0x654#32 :=
  c0Subr_pure_of_hwCheck 0x654 0x65c (by decide) (by decide) (by decide) (by decide)
theorem c0CompIns_pure : BioImagePureRv32eScratch (c0Subr 0x65c 0x678) 0x65c#32 :=
  c0Subr_pure_of_hwCheck 0x65c 0x678 (by decide) (by decide) (by decide) (by decide)
theorem c0CompJsh_pure : BioImagePureRv32eScratch (c0Subr 0x67a 0x67c) 0x67a#32 :=
  c0Subr_pure_of_hwCheck 0x67a 0x67c (by decide) (by decide) (by decide) (by decide)
theorem c0CompSh_pure : BioImagePureRv32eScratch (c0Subr 0x680 0x6a8) 0x680#32 :=
  c0Subr_pure_of_hwCheck 0x680 0x6a8 (by decide) (by decide) (by decide) (by decide)
theorem c0CompEnd_pure : BioImagePureRv32eScratch (c0Subr 0x6ac 0x6b0) 0x6ac#32 :=
  c0Subr_pure_of_hwCheck 0x6ac 0x6b0 (by decide) (by decide) (by decide) (by decide)

noncomputable def compIterPcs (d : Nat) (fo : Bool) (idx nb : Nat) : List (BitVec 32) :=
  let pre :=
    if d = 10 then [0x630#32, 0x634#32, 0x638#32, 0x64c#32, 0x650#32, 0x654#32, 0x658#32]
    else [0x630#32, 0x634#32, 0x638#32, 0x63c#32, 0x640#32, 0x644#32, 0x648#32, 0x64a#32]
  let ins := [0x65c#32, 0x660#32, 0x664#32, 0x668#32, 0x66c#32]
  let io :=
    if nb + d < 32 then []
    else
      let io1 := if !fo then [0x670#32, 0x674#32, 0x678#32, 0x67a#32]
        else [0x670#32, 0x674#32, 0x67c#32, 0x680#32, 0x684#32]
      let sh := if nb + d - 32 = 0 then [0x688#32, 0x68c#32, 0x68e#32]
        else [0x688#32, 0x68c#32, 0x68e#32, 0x690#32, 0x694#32]
      io1 ++ sh
  let nx :=
    if idx + 1 != 256 then [0x698#32, 0x69c#32]
    else [0x698#32, 0x69c#32, 0x6a0#32, 0x6a4#32]
  pre ++ ins ++ io ++ nx

noncomputable def compLoopPcs (d : Nat) (fo : Bool) : Nat → Nat → Nat → List (BitVec 32)
  | 0, _, _ => []
  | n + 1, idx, nb =>
    let nb' := if nb + d < 32 then nb + d else nb + d - 32
    compIterPcs d fo idx nb ++ compLoopPcs d fo n (idx + 1) nb'

noncomputable def compFullPcs (d : Nat) (fo : Bool) : List (BitVec 32) :=
  let pro := [0x614#32, 0x616#32, 0x618#32, 0x61a#32, 0x61c#32, 0x620#32, 0x622#32, 0x624#32,
    0x626#32, 0x628#32] ++ (if d = 10 then [0x62c#32] else [])
  let epi := if !fo then [] else [0x6a8#32, 0x6ac#32]
  pro ++ compLoopPcs d fo 256 0 0 ++ epi ++ [0x04c#32, 0x050#32, 0x054#32, 0x056#32]

/-! ## 3. Standalone `CtProfile.bao1x` Slice Lemmas -/

theorem c0_comp_proA_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (bits : Nat) (fo : Bool)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hbits : bits = 4 ∨ bits = 10)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx8 : d.regs.get .x8 = c0RodataBase)
    (hx10 : d.regs.get .x10 = BitVec.ofNat 32 bits)
    (hx11 : d.regs.get .x11 = if fo then 1#32 else 0#32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let st' := st.set 3 (if fo then 1#32 else 0#32)
    let outPc : BitVec 32 := if bits = 10 then 0x62c#32 else 0x630#32
    let lk : LeakTrace 32 :=
      [.fetch 0x614#32 2, .fetch 0x616#32 2, .store (c0StackBase + 12#32) .W32,
       .fetch 0x618#32 2, .fetch 0x61a#32 2, .fetch 0x61c#32 4, .fetch 0x620#32 2,
       .fetch 0x622#32 2, .fetch 0x624#32 2, .load (c0RodataBase + 36#32) .W32,
       .fetch 0x626#32 2, .fetch 0x628#32 4, .branch (decide (bits ≠ 10))]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x614 0x62c) 0x614#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st' ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x5 = c0PolyABase + 512#32 ∧
          s.ms.data.regs.get .x6 = BitVec.ofNat 32 bits ∧
          s.ms.data.regs.get .x12 = 0#32 ∧ s.ms.data.regs.get .x13 = 0#32 ∧
          s.ms.data.regs.get .x14 = c0ZOne ∧ s.ms.data.regs.get .x15 = c0PolyABase ∧
          s.ms.data.regs.get .x27 = 0#32 ∧
          (∀ r : Reg, r.toNat ∉ [5, 6, 10, 12, 13, 14, 15, 27] →
            s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ lk)
      ⟨⟨d, Int64.ofNat 0x614⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx2 hx8 hx10 hx11 hmem ⊢
  bct_step ⟨.ADD .x6 .x0 .x10⟩
  rw [hx10, BitVec.zero_add]
  bct_step ⟨.SW .x11 ⟨.x2, .int64 12⟩⟩
  rw [hx2, hx11, show BitVec.setWidth 32 (Int64.toBitVec 12) = 12#32 by decide]
  refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 3)
    (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
  bct_step ⟨.ADDI .x15 .x2 (.int64 64)⟩
  rw [hx2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.ADDI .x12 .x0 (.int64 0)⟩
  bct_step ⟨.ADDI .x5 .x15 (.int64 512)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
  bct_step ⟨.ADDI .x13 .x0 (.int64 0)⟩
  bct_step ⟨.ADDI .x27 .x0 (.int64 0)⟩
  bct_step ⟨.LW .x14 ⟨.x8, .int64 36⟩⟩
  rw [hx8, show BitVec.setWidth 32 (Int64.toBitVec 36) = 36#32 by decide]
  rw [words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 9)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.2.2.2.2.2.2.2.1]
  bct_step ⟨.ADDI .x10 .x0 (.int64 10)⟩
  bct_step ⟨.BNE .x6 .x10 (.int64 8)⟩
  rcases hbits with rfl | rfl
  · simp only [show (BitVec.ofNat 32 4 != (0#32 : BitVec 32) +
      BitVec.setWidth 32 (Int64.toBitVec 10))
      = true by decide, ↓reduceIte]
    bct_jmp 0x628 0x62c 8 0x630
    refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x630 (by decide)).symm,
      ⟨_, polyA, vecBuf, by simp [hst], hp, hv, by ecancel, rfl, rfl, rfl,
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          dsimp only
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2.2)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1))]⟩,
      by simp⟩
  · simp only [show (BitVec.ofNat 32 10 != (0#32 : BitVec 32) +
      BitVec.setWidth 32 (Int64.toBitVec 10))
      = false by decide, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x62c (by decide)).symm,
      ⟨_, polyA, vecBuf, by simp [hst], hp, hv, by ecancel, rfl, rfl, rfl,
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          dsimp only
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2.2)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1))]⟩,
      by simp⟩

theorem c0_comp_proB_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hx8 : d.regs.get .x8 = c0RodataBase)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x62c 0x630) 0x62c#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec ((0x630#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x14 = c0ZOne ∧
          (∀ r : Reg, r.toNat ≠ 14 → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ [.fetch 0x62c#32 4, .load (c0RodataBase + 32#32) .W32])
      ⟨⟨d, Int64.ofNat 0x62c⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx8 hmem
  bct_step ⟨.LW .x14 ⟨.x8, .int64 32⟩⟩
  rw [hx8, show BitVec.setWidth 32 (Int64.toBitVec 32) = 32#32 by decide]
  rw [words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 8)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.2.2.2.2.2.2.1]
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x630 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by dsimp only; rw [RegFile.get_set_same _ (by decide)],
      fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩,
        rfl⟩

theorem c0_comp_ld_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (bits idx : Nat)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256)
    (hx6 : d.regs.get .x6 = BitVec.ofNat 32 bits)
    (hx15 : d.regs.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let hval := words32GetHalf polyA idx (by omega)
    let outPc : BitVec 32 := if bits = 10 then 0x64c#32 else 0x63c#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x630 0x63c) 0x630#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x10 = hval.zeroExtend 32 ∧
          (∀ r : Reg, r.toNat ∉ [7, 10] → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ [.fetch 0x630#32 4, .load (c0PolyABase + BitVec.ofNat 32 (2 * idx)) .W16,
          .fetch 0x634#32 4, .fetch 0x638#32 4, .branch (decide (bits = 10))])
      ⟨⟨d, Int64.ofNat 0x630⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx6 hx15 hmem ⊢
  bct_step ⟨.LHU .x10 ⟨.x15, .int64 0⟩⟩
  rw [hx15]
  rw [words32_load16_sep (ws := polyA) (base := c0PolyABase) (j := idx)
    (by omega) (by omega) rfl (c0PolyA_half_al idx hidx) (by ecancel)]
  bct_step ⟨.ADDI .x7 .x0 (.int64 10)⟩
  bct_step ⟨.BEQ .x6 .x7 (.int64 20)⟩
  rw [hx6]
  rcases hbits with rfl | rfl
  · simp only [show (BitVec.ofNat 32 4 == (0#32 : BitVec 32) +
      BitVec.setWidth 32 (Int64.toBitVec 10))
      = false by decide, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x63c (by decide)).symm,
      ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          dsimp only
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2))]⟩, rfl⟩
  · simp only [show (BitVec.ofNat 32 10 == (0#32 : BitVec 32) +
      BitVec.setWidth 32 (Int64.toBitVec 10))
      = true by decide, ↓reduceIte]
    bct_jmp 0x638 0x63c 20 0x64c
    refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x64c (by decide)).symm,
      ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          dsimp only
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2))]⟩, rfl⟩

theorem c0_comp_ins_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (bits nb : Nat) (fo : Bool) (q bb : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hbits : bits = 4 ∨ bits = 10) (hnb : nb < 32)
    (hst3 : st[3]'(by omega) = if fo then 1#32 else 0#32)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx6 : d.regs.get .x6 = BitVec.ofNat 32 bits)
    (hx10 : d.regs.get .x10 = q) (hx12 : d.regs.get .x12 = bb)
    (hx13 : d.regs.get .x13 = BitVec.ofNat 32 nb)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let bb1 := bb ||| (q <<< nb)
    let outPc : BitVec 32 := if nb + bits < 32 then 0x698#32 else if !fo then 0x678#32 else 0x67c#32
    let lk : LeakTrace 32 :=
      [.fetch 0x65c#32 4, .fetch 0x660#32 4, .fetch 0x664#32 4, .fetch 0x668#32 4,
       .fetch 0x66c#32 4, .branch (decide (nb + bits < 32))] ++
      (if nb + bits < 32 then []
       else [.fetch 0x670#32 4, .load (c0StackBase + 12#32) .W32, .fetch 0x674#32 4, .branch fo])
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x65c 0x678) 0x65c#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x12 = bb1 ∧
          s.ms.data.regs.get .x13 = BitVec.ofNat 32 (nb + bits) ∧
          (∀ r : Reg, r.toNat ∉ [7, 12, 13, 26] → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ lk)
      ⟨⟨d, Int64.ofNat 0x65c⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx2 hx6 hx10 hx12 hx13 hmem ⊢
  have hshNb : (BitVec.ofNat 32 nb).toNat % 32 = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 32), Nat.mod_eq_of_lt hnb]
  have hadd : BitVec.ofNat 32 nb + BitVec.ofNat 32 bits = BitVec.ofNat 32 (nb + bits) :=
    (BitVec.ofNat_add nb bits).symm
  have hslt : (BitVec.ofNat 32 (nb + bits)).slt
      ((0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 32)) = decide (nb + bits < 32) := by
    rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 32) = 32#32 by decide]
    simp only [BitVec.slt, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by rcases hbits with rfl | rfl <;> omega : nb + bits < 2 ^ 32),
      show (32#32 : BitVec 32).toNat = 32 from rfl]
    have h1 : Int.bmod ((nb + bits : Nat) : Int) (2 ^ 32) = ((nb + bits : Nat) : Int) := by
      rw [Int.bmod_def]
      rcases hbits with rfl | rfl <;> (split <;> omega)
    have h2 : Int.bmod ((32 : Nat) : Int) (2 ^ 32) = 32 := by decide
    rw [h1, h2]
    by_cases h : nb + bits < 32 <;> (simp [h]; omega)
  bct_step ⟨.SLL .x7 .x10 .x13⟩
  rw [hx10, hx13, hshNb]
  bct_step ⟨.OR .x12 .x12 .x7⟩
  rw [hx12]
  bct_step ⟨.ADD .x13 .x13 .x6⟩
  rw [hx13, hx6, hadd]
  bct_step ⟨.ADDI .x7 .x0 (.int64 32)⟩
  bct_step ⟨.BLT .x13 .x7 (.int64 44)⟩
  rw [hslt]
  by_cases hlt : nb + bits < 32
  · simp only [decide_eq_true hlt, ↓reduceIte]
    bct_jmp 0x66c 0x670 44 0x698
    refine .done _ ⟨by
      rw [ite_eq_left hlt]; exact (int64_ofNat_eq_zeroExtend 0x698
        (by decide)).symm,
      ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          dsimp only
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1))]⟩,
      by simp [hlt]⟩
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    bct_step ⟨.LW .x26 ⟨.x2, .int64 12⟩⟩
    rw [hx2, show BitVec.setWidth 32 (Int64.toBitVec 12) = 12#32 by decide]
    rw [words32_load32_sep (ws := st) (base := c0StackBase) (i := 3)
      (by omega) (by omega) (by decide) (by decide) (by ecancel), hst3]
    bct_step ⟨.BNE .x26 .x0 (.int64 8)⟩
    cases fo
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0#32 != 0#32) = false from rfl,
        Kraken.Effects.All]
      refine .done _ ⟨by
        rw [ite_eq_right hlt]; exact (int64_ofNat_eq_zeroExtend 0x678
          (by decide)).symm,
        ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
          by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true],
          by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true],
          fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            dsimp only
            rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1))]⟩,
        by simp [hlt]⟩
    · simp only [↓reduceIte, show (1#32 != 0#32) = true from rfl]
      bct_jmp 0x674 0x678 8 0x67c
      refine .done _ ⟨by
        rw [ite_eq_right hlt]; exact (int64_ofNat_eq_zeroExtend 0x67c
          (by decide)).symm,
        ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
          by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true],
          by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true],
          fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            dsimp only
            rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1))]⟩,
        by simp [hlt]⟩

theorem c0_comp_nx_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (idx : Nat) (fo : Bool)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128) (hidx : idx < 256)
    (hst3 : st[3]'(by omega) = if fo then 1#32 else 0#32)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx5 : d.regs.get .x5 = c0PolyABase + 512#32)
    (hx15 : d.regs.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x630#32 else if !fo then 0x04c#32 else 0x6a8#32
    let nxLk : LeakTrace 32 :=
      if idx + 1 != 256 then [.fetch 0x698#32 4, .fetch 0x69c#32 4, .branch true]
      else [.fetch 0x698#32 4, .fetch 0x69c#32 4, .branch false,
            .fetch 0x6a0#32 4, .load (c0StackBase + 12#32) .W32, .fetch 0x6a4#32 4, .branch (!fo)]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x680 0x6a8) 0x680#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
          (∀ r : Reg, r.toNat ∉ [15, 26] → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = k₀ ++ nxLk)
      ⟨⟨d, Int64.ofNat 0x698⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx2 hx5 hx15 hmem ⊢
  have hbne : (c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) != c0PolyABase + 512#32) =
      (idx + 1 != 256) := by
    by_cases h : idx + 1 = 256
    · rw [h]; decide
    · have h1 : (c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) != c0PolyABase + 512#32) = true := by
        rw [bne_iff_ne]
        intro heq
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show c0PolyABase.toNat = 0xc00 by decide,
          show (512#32 : BitVec 32).toNat = 512 by decide] at hnat
        omega
      rw [h1, bne_iff_ne.mpr h]
  bct_step ⟨.ADDI .x15 .x15 (.int64 2)⟩
  rw [hx15, c0PolyA_half_add2 idx]
  bct_step ⟨.BNE .x15 .x5 (.int64 (-108))⟩
  rw [hx5, hbne]
  by_cases hc : (idx + 1 != 256) = true
  · simp only [hc, ↓reduceIte]
    bct_jmp 0x69c 0x6a0 (-108) 0x630
    refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x630 (by decide)).symm,
      ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
        by dsimp only; rw [RegFile.get_set_same _ (by decide)],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          dsimp only
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1))]⟩,
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · have hcf : (idx + 1 != 256) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    bct_step ⟨.LW .x26 ⟨.x2, .int64 12⟩⟩
    rw [hx2, show BitVec.setWidth 32 (Int64.toBitVec 12) = 12#32 by decide]
    rw [words32_load32_sep (ws := st) (base := c0StackBase) (i := 3)
      (by omega) (by omega) (by decide) (by decide) (by ecancel), hst3]
    bct_step ⟨.BEQ .x26 .x0 (.int64 (-1624))⟩
    cases fo
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0#32 == 0#32) = true from rfl]
      bct_jmp 0x6a4 0x6a8 (-1624) 0x04c
      refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x04c (by decide)).symm,
        ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
          by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true],
          fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            dsimp only
            rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1))]⟩,
        by simp only [Bool.not_false, List.append_assoc, List.cons_append, List.nil_append]⟩
    · simp only [↓reduceIte, show (1#32 == 0#32) = false from rfl, Bool.false_eq_true,
        Kraken.Effects.All]
      refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x6a8 (by decide)).symm,
        ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
          by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true],
          fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            dsimp only
            rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
              RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1))]⟩,
        by simp only [Bool.not_true, List.append_assoc, List.cons_append, List.nil_append]⟩

theorem c0_comp_sh_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (bits idx nb : Nat) (fo : Bool) (q : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hbits : bits = 4 ∨ bits = 10) (hidx : idx < 256) (hnb : nb < 32 ∧ 32 ≤ nb + bits)
    (hst3 : st[3]'(by omega) = if fo then 1#32 else 0#32)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx5 : d.regs.get .x5 = c0PolyABase + 512#32)
    (hx6 : d.regs.get .x6 = BitVec.ofNat 32 bits) (hx10 : d.regs.get .x10 = q)
    (hx13 : d.regs.get .x13 = BitVec.ofNat 32 (nb + bits))
    (hx15 : d.regs.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let nb2 := nb + bits - 32
    let bb2 := if nb2 = 0 then 0#32 else q >>> (bits - nb2)
    let outPc : BitVec 32 := if idx + 1 != 256 then 0x630#32 else if !fo then 0x04c#32 else 0x6a8#32
    let shLk : LeakTrace 32 :=
      [.fetch 0x688#32 4, .fetch 0x68c#32 2, .fetch 0x68e#32 2, .branch (decide (nb2 = 0))] ++
      (if nb2 = 0 then [] else [.fetch 0x690#32 4, .fetch 0x694#32 4])
    let nxLk : LeakTrace 32 :=
      if idx + 1 != 256 then [.fetch 0x698#32 4, .fetch 0x69c#32 4, .branch true]
      else [.fetch 0x698#32 4, .fetch 0x69c#32 4, .branch false,
            .fetch 0x6a0#32 4, .load (c0StackBase + 12#32) .W32, .fetch 0x6a4#32 4, .branch (!fo)]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x680 0x6a8) 0x680#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x12 = bb2 ∧ s.ms.data.regs.get .x13 = BitVec.ofNat 32 nb2 ∧
          s.ms.data.regs.get .x15 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
          (∀ r : Reg, r.toNat ∉ [7, 12, 13, 15, 26] → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = k₀ ++ shLk ++ nxLk)
      ⟨⟨d, Int64.ofNat 0x688⟩, k₀⟩ := by
  dsimp only
  have hsub32 : BitVec.ofNat 32 (nb + bits) + BitVec.setWidth 32 (Int64.toBitVec (-32)) =
      BitVec.ofNat 32 (nb + bits - 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.setWidth 32 (Int64.toBitVec (-32))).toNat = 2 ^ 32 - 32 by decide]
    rcases hbits with rfl | rfl <;> omega
  have hbeq0 : (BitVec.ofNat 32 (nb + bits - 32) == 0#32) = decide (nb + bits - 32 = 0) := by
    by_cases h : nb + bits - 32 = 0
    · rw [h]; decide
    · rw [decide_eq_false h]
      apply Bool.eq_false_iff.mpr
      intro heq
      have := congrArg BitVec.toNat (beq_iff_eq.mp heq)
      simp only [BitVec.toNat_ofNat] at this
      rcases hbits with rfl | rfl <;> omega
  bct_step ⟨.ADDI .x13 .x13 (.int64 (-32))⟩
  rw [hx13, hsub32]
  bct_step ⟨.ADDI .x12 .x0 (.int64 0)⟩
  bct_step ⟨.BEQ .x13 .x0 (.int64 10)⟩
  rw [hbeq0]
  by_cases hz : nb + bits - 32 = 0
  · simp only [decide_eq_true hz, ↓reduceIte]
    bct_jmp 0x68e 0x690 10 0x698
    refine eventually_trans _ _ _ _
      (c0_comp_nx_ct _ st polyA vecBuf R _ idx fo hst hp hv hidx hst3
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx5])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx15])
        hmem) fun s h => .done s ?_
    rcases h with ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6, hx15', hpr'⟩, hlk'⟩
    refine ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6,
      by simp only [hz,
        ↓reduceIte]; rw [hpr' .x12 (by decide)]; dsimp only; rw [RegFile.get_set_same _
          (by decide)],
      by rw [hpr' .x13 (by decide)]; simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true],
      hx15',
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hpr' r (by simp [hr.2.2.2.1, hr.2.2.2.2]),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1))]⟩,
      by rw [hlk']; simp only [hz, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append]⟩
  · simp only [decide_eq_false hz, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    have hsubB : BitVec.ofNat 32 bits - BitVec.ofNat 32 (nb + bits - 32) =
        BitVec.ofNat 32 (bits - (nb + bits - 32)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rcases hbits with rfl | rfl <;> omega
    have hshB : (BitVec.ofNat 32 (bits - (nb + bits - 32))).toNat % 32 =
        bits - (nb + bits - 32) := by
      rw [BitVec.toNat_ofNat]
      rcases hbits with rfl | rfl <;> omega
    bct_step ⟨.SUB .x7 .x6 .x13⟩
    rw [hx6, hsubB]
    bct_step ⟨.SRL .x12 .x10 .x7⟩
    rw [hx10, hshB]
    refine eventually_trans _ _ _ _
      (c0_comp_nx_ct _ st polyA vecBuf R _ idx fo hst hp hv hidx hst3
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx5])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx15])
        hmem) fun s h => .done s ?_
    rcases h with ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6, hx15', hpr'⟩, hlk'⟩
    refine ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6,
      by simp only [hz,
        ↓reduceIte]; rw [hpr' .x12 (by decide)]; dsimp only; rw [RegFile.get_set_same _
          (by decide)],
      by rw [hpr' .x13 (by decide)]; simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true],
      hx15',
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hpr' r (by simp [hr.2.2.2.1, hr.2.2.2.2]),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1))]⟩,
      by rw [hlk']; simp only [hz, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
