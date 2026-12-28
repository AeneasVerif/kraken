/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Step
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 Pure-Compute Subroutines (`MlKem3Prod.Core0Subrs`)

Verified directly on `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`), `KrakenKit.ByteCtStep`
(`SubImageAt`, `kstep_bct`, `straightLineBlock_sound`), `Kraken.SeparationMem`, and
`Kraken.tailrec_loop`:
1. **`.L_swar_pl` (`0x1f0..0x210`)**: 2-lane 16-bit SWAR Unsigned Plantard (`swar_pl_ct_spec`).
2. **`.L_d12_e2` (`0x978..0x99c`)**: 2-coeff 12-bit unpack + branchless `dec12_chk` sign-bit
   accumulator (`d12_e2_ct_spec`).
3. **`.L_bm_pair` (`0x088..0x0f8`)**: Unsigned Plantard BaseMul-MAC pair (`bm_pair_ct_spec`),
   exact `baseCaseMulQ mlkemQ` scaled by `mlkemNegInvPow32 = 1400`.
4. **`.L_cmd_unscale_to_vec` (`0x858..0x894`)**: 128-word `Z_UNSCALE` loop via
   `Kraken.tailrec_loop` (`unscale_to_vec_ct_spec`).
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
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Shared SWAR Plantard Spec & `.L_swar_pl` (`0x1f0..0x210`) -/

/-- Exact 2-lane 16-bit SWAR Unsigned Plantard word function matching `.L_swar_pl`. -/
def swarPlantard32 (w zu : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (packSwar16
    (plantardU mlkemQ (swarLo16 w.toNat) zu.toNat)
    (plantardU mlkemQ (swarHi16 w.toNat) zu.toNat))

abbrev c0SwarPlBytes : ByteArray := c0Subr 0x1f0 0x210

theorem c0SwarPlBytes_sub : SubImageAt c0TextBytes c0SwarPlBytes 0#32 0x1f0#32 :=
  c0Subr_subImageAt 0x1f0 0x210 (by decide) (by decide)

theorem c0SwarPlBytes_pure : BioImagePureRv32eScratch c0SwarPlBytes 0x1f0#32 :=
  c0Subr_pure_of_hwCheck 0x1f0 0x210 (by decide) (by decide) (by decide) (by decide)

/-- Fixed 9-instruction `CtProfile.bao1x` leakage trace of `.L_swar_pl` (0 secret dependence). -/
def swarPlLeak (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x1f0#32 4, .fetch 0x1f4#32 4, .fetch 0x1f8#32 4, .fetch 0x1fc#32 4
  , .fetch 0x200#32 4, .fetch 0x204#32 4, .fetch 0x208#32 4, .fetch 0x20c#32 2
  , .fetch 0x20e#32 2, .jalr ra ]

theorem bitvec32_srli16_toNat (w : BitVec 32) : (w >>> 16).toNat = swarHi16 w.toNat := by
  simp [swarHi16, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bitvec32_and_mask16_toNat (w : BitVec 32) : (w &&& c0Mask16).toNat = swarLo16 w.toNat := by
  unfold c0Mask16 swarLo16
  rw [BitVec.toNat_and]
  have h : (0x0000ffff#32).toNat = 2 ^ 16 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

theorem bitvec32_packSwar16_or (lo hi : Nat) (hlo : lo < 65536) (hhi : hi < 65536) :
    (BitVec.ofNat 32 hi <<< 16) ||| BitVec.ofNat 32 lo = BitVec.ofNat 32 (packSwar16 lo hi) := by
  unfold packSwar16
  have h1 : BitVec.ofNat 32 (lo + hi * 2 ^ 16) =
      BitVec.ofNat 32 lo + (BitVec.ofNat 32 hi <<< 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : lo + hi * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : lo < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : hi < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : hi * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : lo + hi * 2 ^ 16 < 2 ^ 32)]
  rw [h1]
  have hloBv : (BitVec.ofNat 32 lo).toNat < 65536 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lo < 2 ^ 32)]; exact hlo
  have hhiBv : (BitVec.ofNat 32 hi).toNat < 65536 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hi < 2 ^ 32)]; exact hhi
  generalize BitVec.ofNat 32 lo = a at hloBv ⊢
  generalize BitVec.ofNat 32 hi = b at hhiBv ⊢
  wnf_omega

theorem swarPlantard32_eq_bv (w zu : BitVec 32) :
    (rvMulhu ((w >>> 16) * zu) c0Q <<< 16) ||| rvMulhu ((w &&& c0Mask16) * zu) c0Q =
      swarPlantard32 w zu := by
  rw [rvMulhu_plantardU, rvMulhu_plantardU, bitvec32_srli16_toNat, bitvec32_and_mask16_toNat]
  exact bitvec32_packSwar16_or _ _
    (Nat.lt_trans (plantardU_lt mlkemQ _ _ (by decide)) (by decide))
    (Nat.lt_trans (plantardU_lt mlkemQ _ _ (by decide)) (by decide))

theorem even_jalr_target (ra : BitVec 32) (heven : ra.getLsbD 0 = false) :
    (ra + (Int64.toBitVec (0 : Int64)).setWidth 32) &&& ~~~1#32 = ra := by
  wnf_bv

/-- **`.L_swar_pl` (`0x1f0..0x210`) CT Spec (`CtProfile.bao1x`):**
computes 2-lane SWAR Unsigned Plantard `swarPlantard32 w zu` in `x8`, leaving `dmem` and all
registers other than `{x8, x9}` untouched, with fixed 9-step leakage trace `swarPlLeak ra`. -/
theorem swar_pl_ct_spec (d : MachineData 32) (ra w zu : BitVec 32) (k₀ : LeakTrace 32)
    (heven : ra.getLsbD 0 = false)
    (hx1 : d.regs.get .x1 = ra) (hx3 : d.regs.get .x3 = c0Q)
    (hx9 : d.regs.get .x9 = w) (hx11 : d.regs.get .x11 = c0Mask16)
    (hx27 : d.regs.get .x27 = zu) :
    let loOut := BitVec.ofNat 32 (plantardU mlkemQ (swarLo16 w.toNat) zu.toNat)
    let res := swarPlantard32 w zu
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0SwarPlBytes 0x1f0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs = (d.regs.set .x9 loOut).set .x8 res ∧
        st.leak = k₀ ++ swarPlLeak ra)
      ⟨⟨d, Int64.ofNat 0x1f0⟩, k₀⟩ := by
  intro loOut res
  bct_step ⟨.SRLI .x8 .x9 16⟩
  bct_step ⟨.AND .x9 .x9 .x11⟩
  bct_step ⟨.MUL .x8 .x8 .x27⟩
  bct_step ⟨.MUL .x9 .x9 .x27⟩
  bct_step ⟨.MULHU .x8 .x8 .x3⟩
  bct_step ⟨.MULHU .x9 .x9 .x3⟩
  bct_step ⟨.SLLI .x8 .x8 16⟩
  bct_step ⟨.OR .x8 .x8 .x9⟩
  bct_step ⟨.JALR .x0 .x1 (.int64 0)⟩
  simp only [hx1, hx3, hx9, hx11, hx27, even_and_not1 ra heven, even_jalr_done ra heven,
    Kraken.Effects.All]
  have hhi : rvMulhu ((w >>> 16) * zu) c0Q <<< 16 ||| rvMulhu ((w &&& c0Mask16) * zu) c0Q = res :=
    swarPlantard32_eq_bv w zu
  have hlo : rvMulhu ((w &&& c0Mask16) * zu) c0Q = loOut := by
    rw [rvMulhu_plantardU, bitvec32_and_mask16_toNat]
  refine .done _ ⟨rfl, rfl, ?_, by simp [swarPlLeak, List.append_assoc]⟩
  apply RegFile.ext; intro r
  cases r <;> simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
    not_false_eq_true]
  · exact hhi
  · exact hlo

/-! ## 2. Branchless `dec12_chk` 2-Coeff Unpacker `.L_d12_e2` (`0x978..0x99c`) -/

abbrev c0D12E2Bytes : ByteArray := c0Subr 0x978 0x99c

theorem c0D12E2Bytes_sub : SubImageAt c0TextBytes c0D12E2Bytes 0#32 0x978#32 :=
  c0Subr_subImageAt 0x978 0x99c (by decide) (by decide)

theorem c0D12E2Bytes_pure : BioImagePureRv32eScratch c0D12E2Bytes 0x978#32 :=
  c0Subr_pure_of_hwCheck 0x978 0x99c (by decide) (by decide) (by decide) (by decide)

/-- Fixed 12-instruction `CtProfile.bao1x` leakage trace of `.L_d12_e2` (store at public word
pointer `addr`, return to public `ra`). -/
def d12E2Leak (ra addr : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x978#32 4, .fetch 0x97c#32 2, .fetch 0x97e#32 2, .fetch 0x980#32 4
  , .fetch 0x984#32 4, .fetch 0x988#32 4, .fetch 0x98c#32 4, .fetch 0x990#32 4
  , .fetch 0x994#32 2, .fetch 0x996#32 2, .store addr .W32, .fetch 0x998#32 2
  , .fetch 0x99a#32 2, .jalr ra ]

/-- **`.L_d12_e2` (`0x978..0x99c`) CT Spec (`CtProfile.bao1x`):**
unpacks 2 12-bit coefficients `(c0, c1)` from `x12`, updates branchless `< 3329` sign-bit
accumulator `x26 := x26 &&& (c0 - 3329) &&& (c1 - 3329)`, writes SWAR word `c0 ||| (c1 <<< 16)`
to `POLY_A[i]`, advances `x10 += 4`, and returns to `ra`. -/
theorem d12_e2_ct_spec (d : MachineData 32) (ra raw acc : BitVec 32)
    (polyA : List (BitVec 32)) (i : Nat) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (heven : ra.getLsbD 0 = false)
    (hlen : polyA.length = 128) (hi : i < 128)
    (hx1 : d.regs.get .x1 = ra) (hx3 : d.regs.get .x3 = c0Q)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * i))
    (hx12 : d.regs.get .x12 = raw) (hx15 : d.regs.get .x15 = 0xfff#32)
    (hx26 : d.regs.get .x26 = acc)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R) :
    let c0 := raw &&& 0xfff#32
    let c1 := (raw >>> 12) &&& 0xfff#32
    let acc' := (acc &&& (c0 - c0Q)) &&& (c1 - c0Q)
    let packed := c0 ||| (c1 <<< 16)
    let addr := c0PolyABase + BitVec.ofNat 32 (4 * i)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0D12E2Bytes 0x978#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ Eq ((words32ToBytes (polyA.set i packed)).At c0PolyABase) ⋆ R) ∧
        st.ms.data.regs =
          ((((d.regs.set .x5 (c1 - c0Q)).set .x10 (addr + 4#32)).set .x12 (c1 <<< 16)).set
            .x13 packed).set .x26 acc' ∧
        st.leak = k₀ ++ d12E2Leak ra addr)
      ⟨⟨d, Int64.ofNat 0x978⟩, k₀⟩ := by
  intro c0 c1 acc' packed addr
  bct_step ⟨.AND .x13 .x12 .x15⟩
  bct_step ⟨.SRLI .x12 .x12 12⟩
  bct_step ⟨.AND .x12 .x12 .x15⟩
  bct_step ⟨.SUB .x5 .x13 .x3⟩
  bct_step ⟨.AND .x26 .x26 .x5⟩
  bct_step ⟨.SUB .x5 .x12 .x3⟩
  bct_step ⟨.AND .x26 .x26 .x5⟩
  bct_step ⟨.SLLI .x12 .x12 16⟩
  bct_step ⟨.OR .x13 .x13 .x12⟩
  have hal : isAligned .W32 addr = true := isAligned_W32_of_mod4 (by
    simp only [addr, c0PolyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  bct_step ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩
  simp only [hx3, hx10, hx12, hx15, hx26]
  refine words32_store32_sep_cont (ws := polyA) (i := i) (by omega) (by omega) rfl hal
    (by ecancel) fun dm' hdm' => ?_
  bct_step ⟨.ADDI .x10 .x10 (.int64 4)⟩
  bct_step ⟨.JALR .x0 .x1 (.int64 0)⟩
  simp only [hx1, hx10, even_and_not1 ra heven, even_jalr_done ra heven, Kraken.Effects.All]
  refine .done _ ⟨rfl, ?_, ?_, by simp [d12E2Leak, addr, List.append_assoc]⟩
  · change (Eq ((words32ToBytes (polyA.set i packed)).At c0PolyABase) ⋆ (R ⋆ Std.ExtHashMap.emp))
      dm' at hdm'
    dsimp only; ecancel
  · apply RegFile.ext; intro r
    cases r <;> simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, addr, c0, c1, acc', packed]

/-! ## 3. Unsigned Plantard BaseMul-MAC Pair `.L_bm_pair` (`0x088..0x0f8`) -/

abbrev c0BmPairBytes : ByteArray := c0Subr 0x088 0x0f8

theorem c0BmPairBytes_sub : SubImageAt c0TextBytes c0BmPairBytes 0#32 0x088#32 :=
  c0Subr_subImageAt 0x088 0x0f8 (by decide) (by decide)

/-- Exact Plantard-scaled (`× mlkemNegInvPow32 = 1400 mod 3329`) BaseMul word for pair `idx`. -/
def bmPairWord (a0 a1 b0 b1 idx : Nat) : BitVec 32 :=
  let (c0, c1) := baseCaseMulQ mlkemQ a0 a1 b0 b1 (modRootQ mlkemQ mlkemZeta idx)
  BitVec.ofNat 32 (packSwar16 ((c0 * mlkemNegInvPow32) % mlkemQ) ((c1 * mlkemNegInvPow32) % mlkemQ))

/-- Fixed `CtProfile.bao1x` leakage trace of `.L_bm_pair`, depending ONLY on public
`(ra, idx, mac == 0)` (zero secret dependence!). -/
def bmPairLeak (ra : BitVec 32) (idx : Nat) (macZero : Bool) : LeakTrace 32 :=
  let zAddr := c0RodataBase + BitVec.ofNat 32 (176 + 2 * (idx / 2))
  let vAddr := c0VecBufBase + BitVec.ofNat 32 (4 * idx)
  let pAddr := c0PolyABase + BitVec.ofNat 32 (4 * idx)
  [ .fetch 0x088#32 4, .fetch 0x08c#32 2, .fetch 0x08e#32 2
  , .fetch 0x090#32 4, .load zAddr .W16
  , .fetch 0x094#32 4, .fetch 0x098#32 4, .fetch 0x09c#32 4, .branch (idx % 2 == 0) ] ++
  (if idx % 2 == 0 then [] else [ .fetch 0x0a0#32 4, .fetch 0x0a4#32 4 ]) ++
  [ .fetch 0x0a8#32 4, .load (vAddr + 2#32) .W16
  , .fetch 0x0ac#32 4, .fetch 0x0b0#32 4, .fetch 0x0b4#32 4, .fetch 0x0b8#32 4
  , .fetch 0x0bc#32 4, .load vAddr .W16
  , .fetch 0x0c0#32 4, .fetch 0x0c4#32 4, .fetch 0x0c8#32 2, .fetch 0x0ca#32 2
  , .fetch 0x0cc#32 4, .fetch 0x0d0#32 4, .fetch 0x0d4#32 4, .fetch 0x0d8#32 4
  , .fetch 0x0dc#32 4, .fetch 0x0e0#32 4, .fetch 0x0e4#32 4, .branch macZero ] ++
  (if macZero then [] else [ .fetch 0x0e8#32 4, .load pAddr .W32, .fetch 0x0ec#32 4 ]) ++
  [ .fetch 0x0f0#32 4, .store pAddr .W32, .fetch 0x0f4#32 4, .jalr ra ]

private theorem bmPair_math_exact (a0 a1 b0 b1 idx : Nat)
    (ha0 : a0 < 4096) (ha1 : a1 < 4096) (hb0 : b0 < 65536) (hb1 : b1 < 65536) :
    let zu := BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta idx))
    let t1 := rvMulhu (BitVec.ofNat 32 b1 * zu) c0Q
    let s0 := BitVec.ofNat 32 a1 * t1 + BitVec.ofNat 32 a0 * BitVec.ofNat 32 b0
    let s1 := BitVec.ofNat 32 a0 * BitVec.ofNat 32 b1 + BitVec.ofNat 32 a1 * BitVec.ofNat 32 b0
    let p0 := rvMulhu (s0 * c0QInv) c0Q
    let p1 := rvMulhu (s1 * c0QInv) c0Q
    p0 ||| (p1 <<< 16) = bmPairWord a0 a1 b0 b1 idx := by
  dsimp only
  have hzuNat : (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32
      (modRootQ mlkemQ mlkemZeta idx))).toNat =
      makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta idx) := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have ht1 : rvMulhu (BitVec.ofNat 32 b1 *
      BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta idx))) c0Q =
      BitVec.ofNat 32 ((b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ) := by
    rw [rvMulhu_plantardU, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b1 < 2 ^ 32), hzuNat,
      (mlkem_plantardU_exact b1 _ (by omega)).1]
  have ht1Lt : (b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ < 3329 := Nat.mod_lt _ (by decide)
  have hm1 : a1 * ((b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ) ≤ 4095 * 3328 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : a0 * b0 ≤ 4095 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have hm3 : a0 * b1 ≤ 4095 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have hm4 : a1 * b0 ≤ 4095 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have hs0Nat : (BitVec.ofNat 32 a1 * BitVec.ofNat 32
    ((b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ) +
      BitVec.ofNat 32 a0 * BitVec.ofNat 32 b0).toNat =
      a1 * ((b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ) + a0 * b0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : a0 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b0 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : a1 * ((b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ) < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : a0 * b0 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega :
        a1 * ((b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ) + a0 * b0 < 2 ^ 32)]
  have hs1Nat : (BitVec.ofNat 32 a0 * BitVec.ofNat 32 b1 +
      BitVec.ofNat 32 a1 * BitVec.ofNat 32 b0).toNat = a0 * b1 + a1 * b0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a0 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : a1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b0 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : a0 * b1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : a1 * b0 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : a0 * b1 + a1 * b0 < 2 ^ 32)]
  have hqinv : c0QInv.toNat = makeRawZu mlkemQInv32 1 := by decide
  rw [ht1, rvMulhu_plantardU, rvMulhu_plantardU, hs0Nat, hs1Nat, hqinv,
    mlkem_plantardU_raw _ 1 (by omega), mlkem_plantardU_raw _ 1 (by omega),
    Nat.mul_one, Nat.mul_one]
  have hc0 : ((a1 * ((b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ) + a0 * b0) *
      mlkemNegInvPow32) % mlkemQ =
      ((a0 * b0 + a1 * b1 * modRootQ mlkemQ mlkemZeta idx) % mlkemQ *
        mlkemNegInvPow32) % mlkemQ := by
    rw [Nat.mul_mod _ mlkemNegInvPow32, Nat.mul_mod (_ % mlkemQ) mlkemNegInvPow32, Nat.mod_mod]
    congr 2
    rw [Nat.add_comm, Nat.add_mod, Nat.mul_mod a1, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
      ← Nat.add_mod]
  have hc1 : ((a0 * b1 + a1 * b0) * mlkemNegInvPow32) % mlkemQ =
      ((a0 * b1 + a1 * b0) % mlkemQ * mlkemNegInvPow32) % mlkemQ := by
    rw [Nat.mul_mod _ mlkemNegInvPow32, Nat.mul_mod (_ % mlkemQ) mlkemNegInvPow32, Nat.mod_mod]
  rw [hc0, hc1, BitVec.or_comm]
  exact bitvec32_packSwar16_or _ _
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

/-- Helper: tail half of `.L_bm_pair` from `0x0c0` through return to `ra` (split out to keep
kernel depth O(1) and elaboration < 2s!). -/
private theorem bm_pair_tail_ct (d : MachineData 32) (ra mac prod : BitVec 32)
    (a0 a1 b0 b1 idx : Nat) (t1 : BitVec 32)
    (polyA vecBuf : List (BitVec 32)) (R : Mem 32 → Prop) (tr0 : LeakTrace 32)
    (heven : ra.getLsbD 0 = false) (hidx : idx < 128)
    (hpa : polyA.length = 128)
    (hx1 : d.regs.get .x1 = ra) (hx3 : d.regs.get .x3 = c0Q) (hx4 : d.regs.get .x4 = c0QInv)
    (hx5 : d.regs.get .x5 = BitVec.ofNat 32 a1 * t1)
    (hx6 : d.regs.get .x6 = BitVec.ofNat 32 a0 * BitVec.ofNat 32 b1)
    (hx7 : d.regs.get .x7 = BitVec.ofNat 32 b0)
    (hx10 : d.regs.get .x10 = BitVec.ofNat 32 a1)
    (hx12 : d.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx14 : d.regs.get .x14 = BitVec.ofNat 32 a0)
    (hx15 : d.regs.get .x15 = mac)
    (hprod :
      rvMulhu ((BitVec.ofNat 32 a1 * t1 + BitVec.ofNat 32 a0 * BitVec.ofNat 32 b0) * c0QInv) c0Q |||
      rvMulhu ((BitVec.ofNat 32 a0 * BitVec.ofNat 32 b1 + BitVec.ofNat 32 a1 * BitVec.ofNat 32 b0) *
        c0QInv) c0Q <<< 16 = prod)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R) :
    let outWord := if mac == 0#32 then prod else prod + polyA[idx]'(by omega)
    let pAddr := c0PolyABase + BitVec.ofNat 32 (4 * idx)
    let tailLeak : LeakTrace 32 :=
      [ .fetch 0x0c0#32 4, .fetch 0x0c4#32 4, .fetch 0x0c8#32 2, .fetch 0x0ca#32 2
      , .fetch 0x0cc#32 4, .fetch 0x0d0#32 4, .fetch 0x0d4#32 4, .fetch 0x0d8#32 4
      , .fetch 0x0dc#32 4, .fetch 0x0e0#32 4, .fetch 0x0e4#32 4, .branch (mac == 0#32) ] ++
      (if mac == 0#32 then [] else [ .fetch 0x0e8#32 4, .load pAddr .W32, .fetch 0x0ec#32 4 ]) ++
      [ .fetch 0x0f0#32 4, .store pAddr .W32, .fetch 0x0f4#32 4, .jalr ra ]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0BmPairBytes 0x088#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆
          Eq ((words32ToBytes (polyA.set idx outWord)).At c0PolyABase) ⋆ R) ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 →
          st.ms.data.regs.get r = d.regs.get r) ∧
        st.leak = tr0 ++ tailLeak)
      ⟨⟨d, Int64.ofNat 0x0c0⟩, tr0⟩ := by
  intro outWord pAddr tailLeak
  have hpAl : isAligned .W32 pAddr = true := isAligned_W32_of_mod4 (by simp [pAddr, c0PolyABase])
  bct_step ⟨.MUL .x14 .x14 .x7⟩
  bct_step ⟨.MUL .x10 .x10 .x7⟩
  bct_step ⟨.ADD .x5 .x5 .x14⟩
  bct_step ⟨.ADD .x6 .x6 .x10⟩
  bct_step ⟨.MUL .x5 .x5 .x4⟩
  bct_step ⟨.MULHU .x5 .x5 .x3⟩
  bct_step ⟨.MUL .x6 .x6 .x4⟩
  bct_step ⟨.MULHU .x6 .x6 .x3⟩
  bct_step ⟨.SLLI .x6 .x6 16⟩
  bct_step ⟨.OR .x5 .x5 .x6⟩
  bct_step ⟨.BEQ .x15 .x0 (.int64 12)⟩
  simp only [hx3, hx4, hx5, hx6, hx7, hx10, hx14, hx15, hprod]
  by_cases hmac : mac == 0#32
  · rw [ite_eq_left hmac]
    bct_jmp 0x0e4 0x0e8 12 0x0f0
    bct_step ⟨.SW .x5 { base := .x12, offset := .int64 0 }⟩
    simp only [hx12]
    refine words32_store32_sep_cont (d := _) (ws := polyA) (i := idx) (by omega) (by omega) rfl
      hpAl (by dsimp only; ecancel) fun dm' hdm' => ?_
    bct_step ⟨.JALR .x0 .x1 (.int64 0)⟩
    simp only [hx1, even_and_not1 ra heven, even_jalr_done ra heven, Kraken.Effects.All]
    refine .done _ ⟨rfl, ?_, fun r h5 h6 h7 h10 h14 => ?_, ?_⟩
    · rw [show outWord = prod by simp [outWord, hmac]]
      dsimp only; ecancel
    · simp only [RegFile.get_set_of_ne, Ne.symm h5, Ne.symm h6, Ne.symm h10, Ne.symm h14,
        ne_eq, not_false_eq_true]
    · simp [tailLeak, pAddr, hmac, List.append_assoc]
  · rw [ite_eq_right hmac]
    dsimp only [Kraken.Effects.All]
    bct_step ⟨.LW .x6 { base := .x12, offset := .int64 0 }⟩
    simp only [hx12]
    rw [words32_load32_sep (d := _) (ws := polyA) (i := idx) (by omega) (by omega) rfl hpAl
      (by dsimp only; ecancel)]
    bct_norm
    bct_step ⟨.ADD .x5 .x5 .x6⟩
    bct_step ⟨.SW .x5 { base := .x12, offset := .int64 0 }⟩
    simp only [hx12]
    refine words32_store32_sep_cont (d := _) (ws := polyA) (i := idx) (by omega) (by omega) rfl
      hpAl (by dsimp only; ecancel) fun dm' hdm' => ?_
    bct_step ⟨.JALR .x0 .x1 (.int64 0)⟩
    simp only [hx1, even_and_not1 ra heven, even_jalr_done ra heven, Kraken.Effects.All]
    refine .done _ ⟨rfl, ?_, fun r h5 h6 h7 h10 h14 => ?_, ?_⟩
    · rw [show outWord = prod + polyA[idx]'(by omega) by simp [outWord, hmac]]
      change (Eq ((words32ToBytes (polyA.set idx (prod + polyA[idx]'(by omega)))).At c0PolyABase) ⋆
        _) dm' at hdm'
      dsimp only; ecancel
    · simp only [RegFile.get_set_of_ne, Ne.symm h5, Ne.symm h6, Ne.symm h10, Ne.symm h14,
        ne_eq, not_false_eq_true]
    · simp [tailLeak, pAddr, hmac, List.append_assoc]

/-- Helper: middle half of `.L_bm_pair` from `0x0a8` (`LHU b1` + `LHU b0`) calling
`bm_pair_tail_ct`. -/
private theorem bm_pair_mid_ct (d : MachineData 32) (ra mac : BitVec 32)
    (a0 a1 idx : Nat) (polyA vecBuf : List (BitVec 32)) (R : Mem 32 → Prop) (tr0 : LeakTrace 32)
    (heven : ra.getLsbD 0 = false)
    (ha0 : a0 < 4096) (ha1 : a1 < 4096) (hidx : idx < 128)
    (hpa : polyA.length = 128) (hvb : vecBuf.length = 128)
    (hx1 : d.regs.get .x1 = ra) (hx3 : d.regs.get .x3 = c0Q) (hx4 : d.regs.get .x4 = c0QInv)
    (hx5 : d.regs.get .x5 = BitVec.ofNat 32
      (makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta idx)))
    (hx10 : d.regs.get .x10 = BitVec.ofNat 32 a1)
    (hx11 : d.regs.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx))
    (hx12 : d.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx14 : d.regs.get .x14 = BitVec.ofNat 32 a0)
    (hx15 : d.regs.get .x15 = mac)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R) :
    let vWord := vecBuf[idx]'(by omega)
    let prod := bmPairWord a0 a1 (swarLo16 vWord.toNat) (swarHi16 vWord.toNat) idx
    let outWord := if mac == 0#32 then prod else prod + polyA[idx]'(by omega)
    let vAddr := c0VecBufBase + BitVec.ofNat 32 (4 * idx)
    let pAddr := c0PolyABase + BitVec.ofNat 32 (4 * idx)
    let midLeak : LeakTrace 32 :=
      [ .fetch 0x0a8#32 4, .load (vAddr + 2#32) .W16
      , .fetch 0x0ac#32 4, .fetch 0x0b0#32 4, .fetch 0x0b4#32 4, .fetch 0x0b8#32 4
      , .fetch 0x0bc#32 4, .load vAddr .W16
      , .fetch 0x0c0#32 4, .fetch 0x0c4#32 4, .fetch 0x0c8#32 2, .fetch 0x0ca#32 2
      , .fetch 0x0cc#32 4, .fetch 0x0d0#32 4, .fetch 0x0d4#32 4, .fetch 0x0d8#32 4
      , .fetch 0x0dc#32 4, .fetch 0x0e0#32 4, .fetch 0x0e4#32 4, .branch (mac == 0#32) ] ++
      (if mac == 0#32 then [] else [ .fetch 0x0e8#32 4, .load pAddr .W32, .fetch 0x0ec#32 4 ]) ++
      [ .fetch 0x0f0#32 4, .store pAddr .W32, .fetch 0x0f4#32 4, .jalr ra ]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0BmPairBytes 0x088#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆
          Eq ((words32ToBytes (polyA.set idx outWord)).At c0PolyABase) ⋆ R) ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 →
          st.ms.data.regs.get r = d.regs.get r) ∧
        st.leak = tr0 ++ midLeak)
      ⟨⟨d, Int64.ofNat 0x0a8⟩, tr0⟩ := by
  intro vWord prod outWord vAddr pAddr midLeak
  have hvHiAl : isAligned .W16 (vAddr + 2#32) = true :=
    isAligned_W16_of_mod2 (by simp [vAddr, c0VecBufBase]; omega)
  have hvLoAl : isAligned .W16 vAddr = true :=
    isAligned_W16_of_mod2 (by simp [vAddr, c0VecBufBase]; omega)
  have hVHi : (words32GetHalf vecBuf (2 * idx + 1) (by omega)).zeroExtend 32 =
      BitVec.ofNat 32 (swarHi16 vWord.toNat) := by
    apply BitVec.eq_of_toNat_eq
    unfold words32GetHalf swarHi16
    have hdiv : (2 * idx + 1) / 2 = idx := by omega
    have hmod : (2 * idx + 1) % 2 ≠ 0 := by omega
    simp only [hdiv, hmod, ↓reduceIte, BitVec.toNat_setWidth, BitVec.extractLsb',
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have hlt := vWord.isLt
    have hhi : vWord.toNat / 2 ^ 16 < 65536 := by omega
    rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt (by omega : vWord.toNat / 2 ^ 16 < 2 ^ 32)]
  have hVLo : (words32GetHalf vecBuf (2 * idx) (by omega)).zeroExtend 32 =
      BitVec.ofNat 32 (swarLo16 vWord.toNat) := by
    apply BitVec.eq_of_toNat_eq
    unfold words32GetHalf swarLo16
    have hdiv : (2 * idx) / 2 = idx := by omega
    have hmod : (2 * idx) % 2 = 0 := by omega
    simp only [hdiv, hmod, ↓reduceIte, BitVec.toNat_setWidth, BitVec.extractLsb',
      BitVec.toNat_ofNat, Nat.shiftRight_zero]
    have hlo : vWord.toNat % 2 ^ 16 < 65536 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega : vWord.toNat % 2 ^ 16 < 2 ^ 32)]
  bct_step ⟨.LHU .x7 { base := .x11, offset := .int64 2 }⟩
  rw [hx11]
  rw [words32_load16_sep (d := _) (ws := vecBuf) (j := 2 * idx + 1) (by omega) (by omega)
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * idx + 2 = 2 * (2 * idx + 1) by omega])
    hvHiAl (by ecancel)]
  bct_norm
  bct_step ⟨.MUL .x6 .x7 .x5⟩
  bct_step ⟨.MULHU .x6 .x6 .x3⟩
  bct_step ⟨.MUL .x5 .x10 .x6⟩
  bct_step ⟨.MUL .x6 .x14 .x7⟩
  bct_step ⟨.LHU .x7 { base := .x11, offset := .int64 0 }⟩
  rw [hx11]
  rw [words32_load16_sep (d := _) (ws := vecBuf) (j := 2 * idx) (by omega) (by omega)
    (by dsimp only [vAddr]; rw [show 4 * idx = 2 * (2 * idx) by omega]) hvLoAl (by ecancel)]
  bct_norm
  let zu := BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta idx))
  let t1 := rvMulhu (BitVec.ofNat 32 (swarHi16 vWord.toNat) * zu) c0Q
  have hprodEq := bmPair_math_exact a0 a1 (swarLo16 vWord.toNat) (swarHi16 vWord.toNat) idx ha0 ha1
    (Nat.mod_lt _ (by decide)) (by have := vWord.isLt; unfold swarHi16; omega)
  refine eventually_weaken _ _ _ _ ?_
    (bm_pair_tail_ct _ ra mac prod a0 a1 (swarLo16 vWord.toNat) (swarHi16 vWord.toNat) idx t1
      polyA vecBuf R _ heven hidx hpa
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx1])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx4])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, hx3, hx5, hx10, hVHi]; rfl)
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, hx14, hVHi])
      (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true, hVLo])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx10])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx12])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx14])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx15])
      hprodEq hmem)
  rintro st ⟨hpc, hdm', hreg', htr'⟩
  refine ⟨hpc, hdm', fun r h5 h6 h7 h10 h14 => ?_, ?_⟩
  · rw [hreg' r h5 h6 h7 h10 h14]
    simp only [RegFile.get_set_of_ne, Ne.symm h5, Ne.symm h6, Ne.symm h7, ne_eq, not_false_eq_true]
  · rw [htr']; simp [midLeak, vAddr, pAddr, List.append_assoc]

/-- **`.L_bm_pair` (`0x088..0x0f8`) CT Spec (`CtProfile.bao1x`):**
for any pair index `idx < 128`, `a0, a1 < 4096`, `vecBuf` (128 SWAR words), `polyA` (128 SWAR
words), and public `mac : BitVec 32`, computes `bmPairWord a0 a1 b0 b1 idx`, stores (if `mac = 0`)
or SWAR-adds into `POLY_A[idx]` (if `mac ≠ 0`), preserves all callee-saved / loop registers, and
emits ONLY `bmPairLeak ra idx (mac == 0#32)`. -/
theorem bm_pair_ct_spec (d : MachineData 32) (ra mac : BitVec 32)
    (a0 a1 idx : Nat) (polyA vecBuf : List (BitVec 32)) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (heven : ra.getLsbD 0 = false)
    (ha0 : a0 < 4096) (ha1 : a1 < 4096) (hidx : idx < 128)
    (hpa : polyA.length = 128) (hvb : vecBuf.length = 128)
    (hx1 : d.regs.get .x1 = ra) (hx3 : d.regs.get .x3 = c0Q) (hx4 : d.regs.get .x4 = c0QInv)
    (hx8 : d.regs.get .x8 = c0RodataBase)
    (hx10 : d.regs.get .x10 = BitVec.ofNat 32 a1)
    (hx11 : d.regs.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx))
    (hx12 : d.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx14 : d.regs.get .x14 = BitVec.ofNat 32 a0)
    (hx15 : d.regs.get .x15 = mac) (hx27 : d.regs.get .x27 = BitVec.ofNat 32 idx)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R) :
    let vWord := vecBuf[idx]'(by omega)
    let prod := bmPairWord a0 a1 (swarLo16 vWord.toNat) (swarHi16 vWord.toNat) idx
    let outWord := if mac == 0#32 then prod else prod + polyA[idx]'(by omega)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0BmPairBytes 0x088#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆
          Eq ((words32ToBytes (polyA.set idx outWord)).At c0PolyABase) ⋆ R) ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 →
          st.ms.data.regs.get r = d.regs.get r) ∧
        st.leak = k₀ ++ bmPairLeak ra idx (mac == 0#32))
      ⟨⟨d, Int64.ofNat 0x088⟩, k₀⟩ := by
  intro vWord prod outWord
  have hzAddr : ((BitVec.ofNat 32 idx >>> 1) <<< 1) + c0RodataBase +
      (Int64.toBitVec (176 : Int64)).setWidth 32 =
      c0RodataBase + BitVec.ofNat 32 (2 * (88 + idx / 2)) := by
    have h176 : (Int64.toBitVec (176 : Int64)).setWidth 32 = BitVec.ofNat 32 176 := rfl
    rw [h176]
    apply BitVec.eq_of_toNat_eq
    simp only [c0RodataBase, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  have hzAl : isAligned .W16 (c0RodataBase + BitVec.ofNat 32 (2 * (88 + idx / 2))) = true :=
    isAligned_W16_of_mod2 (by simp [c0RodataBase])
  bct_step ⟨.SRLI .x5 .x27 1⟩
  bct_step ⟨.SLLI .x5 .x5 1⟩
  bct_step ⟨.ADD .x5 .x5 .x8⟩
  bct_step ⟨.LHU .x5 { base := .x5, offset := .int64 176 }⟩
  simp only [hx8, hx27, hzAddr]
  have hroFit : 4 * c0RodataWords.length ≤ 2 ^ 32 := by rw [c0RodataWords_length]; decide
  rw [words32_load16_sep (d := _) (ws := c0RodataWords) (j := 88 + idx / 2)
    (by rw [c0RodataWords_length]; omega) hroFit rfl hzAl (by dsimp only; ecancel)]
  bct_norm
  bct_step ⟨.MUL .x5 .x5 .x4⟩
  bct_step ⟨.ANDI .x6 .x27 (.int64 1)⟩
  bct_step ⟨.BEQ .x6 .x0 (.int64 12)⟩
  simp only [hx4, hx27]
  let rawZu := (words32GetHalf c0RodataWords (88 + idx / 2)
    (by rw [c0RodataWords_length]; omega)).zeroExtend 32 * c0QInv
  let zu := BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta idx))
  have hzuEq : (if idx % 2 = 0 then rawZu else 0#32 - rawZu + 1#32) = zu :=
    c0Basemul_zu_exact ⟨idx, hidx⟩
  have hbit1 : ((BitVec.ofNat 32 idx &&& (Int64.toBitVec (1 : Int64)).setWidth 32) == 0#32) =
      (idx % 2 == 0) := by
    have h1 : (BitVec.ofNat 32 idx &&& 1#32).toNat = idx % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
        show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    change ((BitVec.ofNat 32 idx &&& 1#32) == 0#32) = (idx % 2 == 0)
    by_cases h0 : idx % 2 = 0
    · have : BitVec.ofNat 32 idx &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by simp [h1, h0])
      simp [this, h0]
    · have hne : BitVec.ofNat 32 idx &&& 1#32 ≠ 0#32 := fun he => h0 (by
        have := congrArg BitVec.toNat he; simp [h1] at this; exact this)
      rw [beq_false_of_ne hne, beq_false_of_ne h0]
  rw [hbit1]
  have hzAddrEq : c0RodataBase + BitVec.ofNat 32 (2 * (88 + idx / 2)) =
      c0RodataBase + BitVec.ofNat 32 (176 + 2 * (idx / 2)) := by
    rw [show 2 * (88 + idx / 2) = 176 + 2 * (idx / 2) by omega]
  by_cases hev : (idx % 2 == 0) = true
  · rw [ite_eq_left hev]
    bct_jmp 0x09c 0x0a0 12 0x0a8
    have h0 : idx % 2 = 0 := beq_iff_eq.mp hev
    refine eventually_weaken _ _ _ _ ?_
      (bm_pair_mid_ct _ ra mac a0 a1 idx polyA vecBuf R _ heven ha0 ha1 hidx hpa hvb
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx1])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx4])
        (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
          not_false_eq_true]; change rawZu = zu; rw [← hzuEq, ite_eq_left h0])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx10])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx12])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx14])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx15])
        hmem)
    rintro st ⟨hpc, hdm', hreg', htr'⟩
    refine ⟨hpc, hdm', fun r h5 h6 h7 h10 h14 => ?_, ?_⟩
    · rw [hreg' r h5 h6 h7 h10 h14]
      simp only [RegFile.get_set_of_ne, Ne.symm h5, Ne.symm h6, ne_eq, not_false_eq_true]
    · rw [htr']; unfold bmPairLeak
      simp only [hev, hzAddrEq, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
        List.append_assoc]
  · rw [ite_eq_right hev]
    dsimp only [Kraken.Effects.All]
    have h1 : idx % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
    bct_step ⟨.SUB .x5 .x0 .x5⟩
    bct_step ⟨.ADDI .x5 .x5 (.int64 1)⟩
    refine eventually_weaken _ _ _ _ ?_
      (bm_pair_mid_ct _ ra mac a0 a1 idx polyA vecBuf R _ heven ha0 ha1 hidx hpa hvb
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx1])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx4])
        (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
            rw [show (Int64.toBitVec (1 : Int64)).setWidth 32 = 1#32 from rfl]
            change 0#32 - rawZu + 1#32 = zu
            rw [← hzuEq, ite_eq_right h1])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx10])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx12])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx14])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx15])
        hmem)
    rintro st ⟨hpc, hdm', hreg', htr'⟩
    refine ⟨hpc, hdm', fun r h5 h6 h7 h10 h14 => ?_, ?_⟩
    · rw [hreg' r h5 h6 h7 h10 h14]
      simp only [RegFile.get_set_of_ne, Ne.symm h5, Ne.symm h6, ne_eq, not_false_eq_true]
    · rw [htr']; unfold bmPairLeak
      rw [ite_eq_right hev]
      simp only [hzAddrEq, List.cons_append, List.nil_append, List.append_assoc]

/-! ## 4. `.L_cmd_unscale_to_vec` (`0x858..0x894`) via `Kraken.tailrec_loop` -/

abbrev c0UnscaleBytes : ByteArray := c0Subr 0x858 0x894

theorem c0UnscaleBytes_sub : SubImageAt c0TextBytes c0UnscaleBytes 0#32 0x858#32 :=
  c0Subr_subImageAt 0x858 0x894 (by decide) (by decide)

theorem c0UnscaleBytes_pure : BioImagePureRv32eScratch c0UnscaleBytes 0x858#32 :=
  c0Subr_pure_of_hwCheck 0x858 0x894 (by decide) (by decide) (by decide) (by decide)

/-- Pure word-wise `Z_UNSCALE` specification on 128 SWAR words. -/
def unscalePolyWords (polyA : List (BitVec 32)) : List (BitVec 32) :=
  polyA.map (fun w => swarPlantard32 w c0ZUnscale)

private theorem unscalePolyWords_coeff_exact_aux :
    ∀ (p : List Nat), p.length % 2 = 0 → (∀ x ∈ p, x < 65536) →
      wordsToU16Poly (unscalePolyWords (u16PolyToWords p)) =
        p.map (fun c => (c * 1976) % mlkemQ)
  | [], _, _ => rfl
  | [_], h, _ => by simp at h
  | a :: b :: rest, hl, hb => by
      have ha : a < 65536 := hb a (.head _)
      have hb' : b < 65536 := hb b (.tail _ (.head _))
      have hpack : packSwar16 a b < 2 ^ 32 := by unfold packSwar16; omega
      have hunp := swar16_unpack_pack a b ha
      have hpa := (mlkem_plantardU_exact a 1976 (by omega)).1
      have hpb := (mlkem_plantardU_exact b 1976 (by omega)).1
      have hpaLt : (a * 1976) % mlkemQ < 65536 :=
        Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      have hpbLt : (b * 1976) % mlkemQ < 65536 :=
        Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      have hpackOut : packSwar16 ((a * 1976) % mlkemQ) ((b * 1976) % mlkemQ) < 2 ^ 32 := by
        unfold packSwar16; omega
      have hunpOut := swar16_unpack_pack ((a * 1976) % mlkemQ) ((b * 1976) % mlkemQ) hpaLt
      simp only [u16PolyToWords, unscalePolyWords, List.map_cons, wordsToU16Poly, swarPlantard32,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpack,
        hunp.1, hunp.2, c0ZUnscale_eq, hpa, hpb, Nat.mod_eq_of_lt hpackOut, hunpOut.1, hunpOut.2]
      exact congrArg (_ :: _ :: ·) (unscalePolyWords_coeff_exact_aux rest (by simp at hl; omega)
        (fun x hx => hb x (.tail _ (.tail _ hx))))

/-- Exact coefficient-level spec: `(x * 1976) % 3329 < 3329` (cancels `1400 = -2^-32 mod q`). -/
theorem unscalePolyWords_coeff_exact (polyA : List Nat)
    (hlen : polyA.length = 256) (hlt : ∀ x ∈ polyA, x < 65536) :
    wordsToU16Poly (unscalePolyWords (u16PolyToWords polyA)) =
      polyA.map (fun c => (c * 1976) % mlkemQ) :=
  unscalePolyWords_coeff_exact_aux polyA (by omega) hlt

/-- Fixed `CtProfile.bao1x` leakage trace of one iteration `i` of `.L_uv_lp`. -/
def unscaleIterLeak (i : Nat) : LeakTrace 32 :=
  [ .fetch 0x864#32 4, .load (c0PolyABase + BitVec.ofNat 32 (4 * i)) .W32
  , .fetch 0x868#32 4, .fetch 0x86c#32 4, .fetch 0x870#32 4, .fetch 0x874#32 4
  , .fetch 0x878#32 4, .fetch 0x87c#32 4, .fetch 0x880#32 4, .fetch 0x884#32 2
  , .fetch 0x886#32 2, .store (c0VecBufBase + BitVec.ofNat 32 (4 * i)) .W32
  , .fetch 0x888#32 2, .fetch 0x88a#32 2, .fetch 0x88c#32 4, .branch (i + 1 != 128) ]

/-- Fixed full `CtProfile.bao1x` leakage trace of `.L_cmd_unscale_to_vec` (0 secret dependence). -/
def unscaleFullLeak : LeakTrace 32 :=
  [ .fetch 0x858#32 2, .fetch 0x85a#32 2, .fetch 0x85c#32 4
  , .fetch 0x860#32 4, .load (c0RodataBase + 12#32) .W32 ] ++
  ((List.range 128).map unscaleIterLeak).flatten ++
  [ .fetch 0x890#32 4, .jump ]

/-- Single iteration `i < 128` of `.L_uv_lp` (`0x864..0x890`, split out for O(1) kernel depth). -/
private theorem unscale_iter_ct (ds : MachineData 32) (polyA vbCur : List (BitVec 32))
    (i : Nat) (R : Mem 32 → Prop) (tr : LeakTrace 32)
    (hpa : polyA.length = 128) (hvb : vbCur.length = 128) (hi : i < 128)
    (hs3 : ds.regs.get .x3 = c0Q) (hs9 : ds.regs.get .x9 = c0Mask16)
    (hs10 : ds.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * i))
    (hs11 : ds.regs.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * i))
    (hs12 : ds.regs.get .x12 = c0PolyABase + 512#32)
    (hs13 : ds.regs.get .x13 = c0ZUnscale)
    (hdm : ds.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vbCur).At c0VecBufBase) ⋆ R) :
    let wOut := swarPlantard32 (polyA[i]'(by omega)) c0ZUnscale
    let nextPc := if i + 1 != 128 then Int64.ofNat 0x864 else Int64.ofNat 0x890
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0UnscaleBytes 0x858#32)
      (fun st =>
        st.ms.pc = nextPc ∧
        (st.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
          Eq ((words32ToBytes (vbCur.set i wOut)).At c0VecBufBase) ⋆ R) ∧
        st.ms.data.regs.get .x2 = ds.regs.get .x2 ∧
        st.ms.data.regs.get .x3 = c0Q ∧
        st.ms.data.regs.get .x4 = ds.regs.get .x4 ∧
        st.ms.data.regs.get .x8 = ds.regs.get .x8 ∧
        st.ms.data.regs.get .x9 = c0Mask16 ∧
        st.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (i + 1)) ∧
        st.ms.data.regs.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * (i + 1)) ∧
        st.ms.data.regs.get .x12 = c0PolyABase + 512#32 ∧
        st.ms.data.regs.get .x13 = c0ZUnscale ∧
        st.leak = tr ++ unscaleIterLeak i)
      ⟨⟨ds, Int64.ofNat 0x864⟩, tr⟩ := by
  intro wOut nextPc
  have hpAl : isAligned .W32 (c0PolyABase + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_W32_of_mod4 (by simp [c0PolyABase])
  have hvAl : isAligned .W32 (c0VecBufBase + BitVec.ofNat 32 (4 * i)) = true :=
    isAligned_W32_of_mod4 (by simp [c0VecBufBase])
  bct_step ⟨.LW .x14 { base := .x10, offset := .int64 0 }⟩
  rw [hs10, words32_load32_sep (d := _) (ws := polyA) (i := i) (by omega) (by omega) rfl hpAl
    (by ecancel)]
  bct_norm
  bct_step ⟨.AND .x15 .x14 .x9⟩
  bct_step ⟨.SRLI .x14 .x14 16⟩
  bct_step ⟨.MUL .x15 .x15 .x13⟩
  bct_step ⟨.MUL .x14 .x14 .x13⟩
  bct_step ⟨.MULHU .x15 .x15 .x3⟩
  bct_step ⟨.MULHU .x14 .x14 .x3⟩
  bct_step ⟨.SLLI .x14 .x14 16⟩
  bct_step ⟨.OR .x14 .x14 .x15⟩
  bct_step ⟨.SW .x14 { base := .x11, offset := .int64 0 }⟩
  simp only [hs3, hs9, hs11, hs13]
  rw [show (rvMulhu (((polyA[i]'(by omega)) >>> 16) * c0ZUnscale) c0Q <<< 16) |||
      rvMulhu (((polyA[i]'(by omega)) &&& c0Mask16) * c0ZUnscale) c0Q = wOut from
    swarPlantard32_eq_bv (polyA[i]'(by omega)) c0ZUnscale]
  refine words32_store32_sep_cont (d := _) (ws := vbCur) (i := i) (by omega) (by omega) rfl hvAl
    (by ecancel) fun dm' hdm' => ?_
  bct_step ⟨.ADDI .x10 .x10 (.int64 4)⟩
  bct_step ⟨.ADDI .x11 .x11 (.int64 4)⟩
  bct_step ⟨.BNE .x10 .x12 (.int64 (-40))⟩
  simp only [hs10, hs11, hs12]
  have hnext10 : c0PolyABase + BitVec.ofNat 32 (4 * i) + 4#32 =
      c0PolyABase + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * i + 4 = 4 * (i + 1) by omega]
  have hnext11 : c0VecBufBase + BitVec.ofNat 32 (4 * i) + 4#32 =
      c0VecBufBase + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * i + 4 = 4 * (i + 1) by omega]
  have hneCond :
      ((c0PolyABase + BitVec.ofNat 32 (4 * i) + 4#32) != c0PolyABase + 512#32) =
      (i + 1 != 128) := by
    rw [hnext10]
    by_cases h128 : i + 1 = 128
    · simp [h128]
    · have hne : c0PolyABase + BitVec.ofNat 32 (4 * (i + 1)) ≠ c0PolyABase + 512#32 := by
        intro he
        have := congrArg BitVec.toNat he
        simp only [c0PolyABase, BitVec.toNat_add, BitVec.toNat_ofNat] at this
        omega
      rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr h128]
  rw [hneCond]
  by_cases hmore : (i + 1 != 128) = true
  · rw [ite_eq_left hmore]
    bct_jmp 0x88c 0x890 (-40) 0x864
    refine .done _ ⟨by simp [nextPc, hmore], by dsimp only; ecancel,
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs3],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs9],
      by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true, hnext10],
      by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true, hnext11],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs12],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs13], ?_⟩
    simp [unscaleIterLeak, List.append_assoc]
  · rw [ite_eq_right hmore]
    dsimp only [Kraken.Effects.All]
    refine .done _ ⟨by simp [nextPc, hmore], by dsimp only; ecancel,
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs3],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs9],
      by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true, hnext10],
      by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true, hnext11],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs12],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs13], ?_⟩
    simp [unscaleIterLeak, List.append_assoc]

/-- **`.L_cmd_unscale_to_vec` (`0x858..0x894`) CT Spec (`CtProfile.bao1x`, `Kraken.tailrec_loop`):**
unscales all 128 SWAR words of `POLY_A` by `Z_UNSCALE = 1976` into `VEC_BUF` and jumps cleanly
back to `.L_cmd_loop` (`0x020#32`) with fixed trace `unscaleFullLeak`. -/
theorem unscale_to_vec_ct_spec (d : MachineData 32)
    (polyA vecBuf : List (BitVec 32)) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hpa : polyA.length = 128) (hvb : vecBuf.length = 128)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx8 : d.regs.get .x8 = c0RodataBase) (hx9 : d.regs.get .x9 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0UnscaleBytes 0x858#32)
      (fun st =>
        st.ms.pc = Int64.ofNat 0x020 ∧
        (st.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
          Eq ((words32ToBytes (unscalePolyWords polyA)).At c0VecBufBase) ⋆ R) ∧
        st.ms.data.regs.get .x2 = c0StackBase ∧ st.ms.data.regs.get .x3 = c0Q ∧
        st.ms.data.regs.get .x4 = d.regs.get .x4 ∧
        st.ms.data.regs.get .x8 = c0RodataBase ∧ st.ms.data.regs.get .x9 = c0Mask16 ∧
        st.leak = k₀ ++ unscaleFullLeak)
      ⟨⟨d, Int64.ofNat 0x858⟩, k₀⟩ := by
  have hroAl : isAligned .W32 (c0RodataBase + 12#32) = true :=
    isAligned_W32_of_mod4 (by decide)
  have hroFit : 4 * c0RodataWords.length ≤ 2 ^ 32 := by rw [c0RodataWords_length]; decide
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  bct_step ⟨.ADDI .x11 .x2 (.int64 576)⟩
  bct_step ⟨.ADDI .x12 .x10 (.int64 512)⟩
  bct_step ⟨.LW .x13 { base := .x8, offset := .int64 12 }⟩
  simp only [hx2, hx8]
  rw [show c0RodataBase + (Int64.toBitVec (12 : Int64)).setWidth 32 =
      c0RodataBase + BitVec.ofNat 32 (4 * 3) by decide]
  rw [words32_load32_sep (d := _) (ws := c0RodataWords) (i := 3)
    (by rw [c0RodataWords_length]; decide) hroFit rfl hroAl (by dsimp only; ecancel)]
  bct_norm
  have hro3 : c0RodataWords[3]'(by rw [c0RodataWords_length]; decide) = c0ZUnscale :=
    c0Rodata_consts.2.2.2.1
  rw [hro3]
  let preLeak : LeakTrace 32 :=
    [ .fetch 0x858#32 2, .fetch 0x85a#32 2, .fetch 0x85c#32 4
    , .fetch 0x860#32 4, .load (c0RodataBase + 12#32) .W32 ]
  let onLoop (rem : Nat) (st : MachineStateCT 32) : Prop :=
    let i := 128 - rem
    rem ≤ 128 ∧ 0 < rem ∧
    st.ms.pc = Int64.ofNat 0x864 ∧
    st.ms.data.regs.get .x2 = c0StackBase ∧ st.ms.data.regs.get .x3 = c0Q ∧
    st.ms.data.regs.get .x4 = d.regs.get .x4 ∧
    st.ms.data.regs.get .x8 = c0RodataBase ∧ st.ms.data.regs.get .x9 = c0Mask16 ∧
    st.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * i) ∧
    st.ms.data.regs.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * i) ∧
    st.ms.data.regs.get .x12 = c0PolyABase + 512#32 ∧
    st.ms.data.regs.get .x13 = c0ZUnscale ∧
    (st.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes ((unscalePolyWords polyA).take i ++ vecBuf.drop i)).At c0VecBufBase) ⋆
      R) ∧
    st.leak = k₀ ++ preLeak ++ ((List.range i).map unscaleIterLeak).flatten
  let onExit (_ : Nat) (st : MachineStateCT 32) : Prop :=
    st.ms.pc = Int64.ofNat 0x890 ∧
    st.ms.data.regs.get .x2 = c0StackBase ∧ st.ms.data.regs.get .x3 = c0Q ∧
    st.ms.data.regs.get .x4 = d.regs.get .x4 ∧
    st.ms.data.regs.get .x8 = c0RodataBase ∧ st.ms.data.regs.get .x9 = c0Mask16 ∧
    (st.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes (unscalePolyWords polyA)).At c0VecBufBase) ⋆ R) ∧
    st.leak = k₀ ++ preLeak ++ ((List.range 128).map unscaleIterLeak).flatten
  refine eventually_trans _ (onExit 128) _ _
    (tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf 128 ?_ ?_ fun _ h => h) ?_
  · refine ⟨Nat.le_refl _, by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2]
    · simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3]
    · simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx8]
    · simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx9]
    · simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true]; decide
    · simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true]; decide
    · simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true]; decide
    · simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
    · simpa [List.take_zero, List.drop_zero] using hmem
    · simp only [preLeak, List.append_assoc, List.cons_append, List.nil_append]
      rfl
  · intro rem st hinv
    rcases st with ⟨⟨ds, pc⟩, tr⟩
    rcases hinv with ⟨hremLe, hremPos, hpc, hs2, hs3, hs4, hs8, hs9, hs10, hs11, hs12, hs13,
      hdm, htr⟩
    subst hpc
    dsimp only at hs2 hs3 hs4 hs8 hs9 hs10 hs11 hs12 hs13 hdm htr
    let i := 128 - rem
    have hiLt : i < 128 := by omega
    let vbCur := (unscalePolyWords polyA).take i ++ vecBuf.drop i
    have hvbLen : vbCur.length = 128 := by
      simp only [vbCur, List.length_append, List.length_take, List.length_drop, unscalePolyWords,
        List.length_map, hpa, hvb]
      omega
    have hsetVb : vbCur.set i (swarPlantard32 (polyA[i]'(by omega)) c0ZUnscale) =
        (unscalePolyWords polyA).take (i + 1) ++ vecBuf.drop (i + 1) := by
      apply List.ext_getElem (by simp [vbCur, unscalePolyWords, hpa, hvb]; omega)
      intro k hk _
      simp only [List.length_set, hvbLen] at hk
      by_cases hki : k = i
      · subst hki
        rw [List.getElem_set_self (by omega), List.getElem_append_left
          (by simp [unscalePolyWords, hpa]; omega), List.getElem_take]
        simp [unscalePolyWords]
      · rw [List.getElem_set_ne (Ne.symm hki)]
        by_cases hlt : k < i
        · rw [List.getElem_append_left (by simp [unscalePolyWords, hpa]; omega),
            List.getElem_append_left (by simp [unscalePolyWords, hpa]; omega),
            List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by simp [unscalePolyWords, hpa]; omega),
            List.getElem_append_right (by simp [unscalePolyWords, hpa]; omega),
            List.getElem_drop, List.getElem_drop]
          have hlen1 : ((unscalePolyWords polyA).take i).length = i := by
            simp [unscalePolyWords, hpa]; omega
          have hlen2 : ((unscalePolyWords polyA).take (i + 1)).length = i + 1 := by
            simp [unscalePolyWords, hpa]; omega
          simp only [hlen1, hlen2]; congr 1; omega
    refine eventually_weaken _ _ _ _ ?_
      (unscale_iter_ct ds polyA vbCur i R tr hpa hvbLen hiLt hs3 hs9 hs10 hs11 hs12 hs13 hdm)
    rintro st' ⟨hpc', hdm', hs2', hs3', hs4', hs8', hs9', hs10', hs11', hs12', hs13', htr'⟩
    have htrApp : st'.leak = k₀ ++ preLeak ++ ((List.range (i + 1)).map unscaleIterLeak).flatten :=
      by
      rw [htr', htr, List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
      rfl
    by_cases hmore : (i + 1 != 128) = true
    · have hne128 : i + 1 ≠ 128 := bne_iff_ne.mp hmore
      have hi1 : 128 - (rem - 1) = i + 1 := by omega
      rw [ite_eq_left hmore] at hpc'
      refine .loop (rem - 1) ?_ (by omega) fun _ h => h
      refine ⟨by omega, by omega, hpc', hs2'.trans hs2, hs3', hs4'.trans hs4, hs8'.trans hs8, hs9',
        ?_, ?_, hs12', hs13', ?_, ?_⟩
      · rwa [hi1]
      · rwa [hi1]
      · rw [hsetVb] at hdm'; rwa [hi1]
      · rwa [hi1]
    · have hi128 : i + 1 = 128 := by
        have : ¬(i + 1 ≠ 128) := fun h => hmore (bne_iff_ne.mpr h)
        omega
      rw [ite_eq_right hmore] at hpc'
      refine .break ⟨hpc', hs2'.trans hs2, hs3', hs4'.trans hs4, hs8'.trans hs8, hs9', ?_, ?_⟩
      · rw [hsetVb, hi128, show (unscalePolyWords polyA).take 128 = unscalePolyWords polyA by
          rw [List.take_of_length_le (by simp [unscalePolyWords, hpa])],
          show vecBuf.drop 128 = [] by rw [List.drop_of_length_le (by omega)],
          List.append_nil] at hdm'
        exact hdm'
      · rwa [hi128] at htrApp
  · rintro ⟨⟨ds, pc⟩, tr⟩ ⟨hpc, hs2, hs3, hs4, hs8, hs9, hdm, htr⟩
    subst hpc
    dsimp only at hs2 hs3 hs4 hs8 hs9 hdm htr
    bct_step ⟨.JAL .x0 (.int64 (-2160))⟩
    bct_jmp 0x890 0x894 (-2160) 0x020
    refine .done _ ⟨rfl, hdm, hs2, hs3, hs4, hs8, hs9, ?_⟩
    dsimp only
    rw [htr]
    unfold unscaleFullLeak
    dsimp only [preLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
