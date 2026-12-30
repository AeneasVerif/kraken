/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreRing
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core BaseMul, Unscale, Dec12-Check & SampleNTT Subroutines (`MlKem3Prod.CoreSubrBase`)

Unified proofs over `BioIsa.stepCore` (`CoreIoExec` + `CoreStreamExec`) parameterized by
`cfg : MlKemCoreCfg` for BOTH `k4_mlkem3_768_prod_c1` (Core 1) and `k4_mlkem3_768_prod_c2` (Core 2):

1. **`.L_bm_pair` (`0x74 + subrOff → ra`):** inline uPlantard BaseMul-MAC pair, proven bit-exact
   equal to `bvBmPairProd k a0 a1 b0 b1` (+ optional `POLY_A[k]` accumulation) and hence congruent
   mod `q = 3329` to `(-2^-32) · baseCaseMultiply` via `bvBmPairProd_spec`.
2. **CMD 9 (`.L_cmd_unscale_to_vec`, `0x844 + subrOff → 0x20`):** complete 128-word pure
   `CoreIoExec` mapping `POLY_A[k] ↦ bvSwarPl POLY_A[k] Z_UNSCALE` into `VEC_BUF[k]`, restoring
   `MlKemCoreInv` and matching exact FIPS 203 Plantard unscaling via `bvSwarPl_lanes`.
3. **CMD 8 (`.L_cmd_basemul_mac`, `0x7ac + subrOff → 0x20`):** raw SWAR pair-stream iteration
   `CoreIoExec` + full 128-pair `CoreStreamExec` preserving `MlKemCoreInv`.
4. **CMD 13 (`.L_cmd_dec12_check`, `0x8c0 + tailOff → 0x4c → 0x20`):** `.L_d12_e2` 2-coeff helper,
   3-word→8-coeff group iteration `CoreIoExec`, and exact FIPS 203 canonical `< q` range-check
   equivalence (`errFlag = 0 ↔ ∀ c, c < 3329`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 0. Shared Address & Halfword Read Helpers -/

theorem bioReadHalf_word_lo (cid : CoreId) (sh : BioSharedState)
    (base : BitVec 32) (n k : Nat) (hal : base.toNat % 4 = 0)
    (hhi : base.toNat + 4 * n ≤ 0x1000) (hk : k < n) :
    (bioReadHalf cid sh (base + BitVec.ofNat 32 (4 * k))).zeroExtend 32 =
      ((readBioWords cid sh base n)[k]'(by rw [readBioWords_length]; exact hk)) &&&
        0x0000ffff#32 := by
  have haddr : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hbit1 : (base + BitVec.ofNat 32 (4 * k)).getLsbD 1 = false := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, haddr]
    have : (base.toNat + 4 * k) / 2 % 2 = 0 := by omega
    rw [this]
    rfl
  rw [readBioWords_getElem cid sh base hk]
  unfold bioReadHalf
  rw [hbit1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize bioReadWord32 cid sh (base + BitVec.ofNat 32 (4 * k)) = w
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb', BitVec.toNat_ofNat,
    BitVec.toNat_and, Nat.shiftRight_zero,
    show (0x0000ffff#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem bioReadHalf_word_hi (cid : CoreId) (sh : BioSharedState)
    (base : BitVec 32) (n k : Nat) (hal : base.toNat % 4 = 0)
    (hhi : base.toNat + 4 * n ≤ 0x1000) (hk : k < n) :
    (bioReadHalf cid sh (base + BitVec.ofNat 32 (4 * k) + 2#32)).zeroExtend 32 =
      ((readBioWords cid sh base n)[k]'(by rw [readBioWords_length]; exact hk)) >>> 16 := by
  have haddr : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have haddr2 : (base + BitVec.ofNat 32 (4 * k) + 2#32).toNat = base.toNat + 4 * k + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, haddr]
    omega
  have hSame : bioReadWord32 cid sh (base + BitVec.ofNat 32 (4 * k) + 2#32) =
      bioReadWord32 cid sh (base + BitVec.ofNat 32 (4 * k)) := by
    rw [bioReadWord32_local_lt cid sh _ (by omega), bioReadWord32_local_lt cid sh _ (by omega)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, haddr, haddr2]
    omega
  have hbit1 : (base + BitVec.ofNat 32 (4 * k) + 2#32).getLsbD 1 = true := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, haddr2]
    have : (base.toNat + 4 * k + 2) / 2 % 2 = 1 := by omega
    rw [this]
    rfl
  rw [readBioWords_getElem cid sh base hk]
  unfold bioReadHalf
  rw [hSame, hbit1]
  simp only [↓reduceIte]
  generalize bioReadWord32 cid sh (base + BitVec.ofNat 32 (4 * k)) = w
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb', BitVec.toNat_ofNat,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  omega

/-- Convenience helper: positive `Int64` literal `setWidth 32` equals `BitVec.ofNat 32 n`. -/
theorem int64_ofNat_sw32 (n : Nat) (hn : n < 2 ^ 32) :
    (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Int64.toBitVec, Int64.ofNat, BitVec.toNat_ofNat]
  have hlt64 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hn]

/-- Convenience helper: shifted PC addition `(BitVec.ofNat 32 (a + off) + sz) &&& ~~~1#32`. -/
theorem bv32_shift_pc_add (a off sz : Nat) (ha : a % 2 = 0) (hoff : off % 2 = 0)
    (hsz : sz % 2 = 0) (hlt : a + off + sz < 2 ^ 32) :
    (BitVec.ofNat 32 (a + off) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 ((a + sz) + off) := by
  have h := bv32_nextPc_even (a + off) sz (by omega) hsz hlt
  rwa [show a + off + sz = (a + sz) + off by omega] at h

/-- Convenience helper: shifted PC subtraction `(BitVec.ofNat 32 (a + off) + (-k)) &&& ~~~1#32`. -/
theorem bv32_shift_pc_sub (a off k : Nat) (hge : k ≤ a) (ha : a % 2 = 0) (hoff : off % 2 = 0)
    (hk : k % 2 = 0) (hlt : a + off < 2 ^ 32) :
    (BitVec.ofNat 32 (a + off) + (-(Int64.ofNat k)).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 ((a - k) + off) := by
  have h := bv32_pc_sub_imm (a + off) k (by omega) (by omega) hk hlt
  rwa [show a + off - k = (a - k) + off by omega] at h

/-! ## 1. `.L_bm_pair` (`0x74 + subrOff → ra`, Exact `bvBmPairProd` + Optional MAC) -/

/-- Exact pure instruction list of `.L_bm_pair` head (`0x74..0x88`). -/
def bmHeadOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x74 + off, .SRLI .x5 .x27 1, 4),
   (0x78 + off, .SLLI .x5 .x5 1, 2),
   (0x7a + off, .ADD .x5 .x5 .x8, 2),
   (0x7c + off, .LHU .x5 ⟨.x5, .int64 176⟩, 4),
   (0x80 + off, .MUL .x5 .x5 .x4, 4),
   (0x84 + off, .ANDI .x6 .x27 (.int64 1), 4),
   (0x88 + off, .BEQ .x6 .x0 (.int64 12), 4)]

/-- Odd-pair negation (`0x8c..0x90`, executed iff `k % 2 = 1`). -/
noncomputable def bmOddOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x8c + off, .SUB .x5 .x0 .x5, 4),
   (0x90 + off, .ADDI .x5 .x5 (.int64 1), 4)]

/-- Main uPlantard BaseMul body split cleanly into 9 + 8 pure instructions (`0x94..0xd0`). -/
def bmBodyOps1 (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x94 + off, .LHU .x7 ⟨.x11, .int64 2⟩, 4),
   (0x98 + off, .MUL .x6 .x7 .x5, 4),
   (0x9c + off, .MULHU .x6 .x6 .x3, 4),
   (0xa0 + off, .MUL .x5 .x10 .x6, 4),
   (0xa4 + off, .MUL .x6 .x14 .x7, 4),
   (0xa8 + off, .LHU .x7 ⟨.x11, .int64 0⟩, 4),
   (0xac + off, .MUL .x14 .x14 .x7, 4),
   (0xb0 + off, .MUL .x10 .x10 .x7, 4),
   (0xb4 + off, .ADD .x5 .x5 .x14, 2)]

def bmBodyOps2 (off : Nat) : List (Nat × Operation × Nat) :=
  [(0xb6 + off, .ADD .x6 .x6 .x10, 2),
   (0xb8 + off, .MUL .x5 .x5 .x4, 4),
   (0xbc + off, .MULHU .x5 .x5 .x3, 4),
   (0xc0 + off, .MUL .x6 .x6 .x4, 4),
   (0xc4 + off, .MULHU .x6 .x6 .x3, 4),
   (0xc8 + off, .SLLI .x6 .x6 16, 4),
   (0xcc + off, .OR .x5 .x5 .x6, 4),
   (0xd0 + off, .BEQ .x15 .x0 (.int64 12), 4)]

/-- Accumulate (`0xd4..0xd8`, executed iff `x15 ≠ 0`) and store/return (`0xdc..0xe0`). -/
noncomputable def bmAccOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0xd4 + off, .LW .x6 ⟨.x12, .int64 0⟩, 4),
   (0xd8 + off, .ADD .x5 .x5 .x6, 4)]

noncomputable def bmTailOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0xdc + off, .SW .x5 ⟨.x12, .int64 0⟩, 4),
   (0xe0 + off, .JALR .x0 .x1 (.int64 0), 4)]

theorem bmGammaZu_eq_ite (k : Nat) :
    (if k % 2 = 0 then (roZetaUp (64 + k / 2)).zeroExtend 32 * mlkemQInv32Bv
     else (0#32 - (roZetaUp (64 + k / 2)).zeroExtend 32 * mlkemQInv32Bv) + 1#32) =
    bmGammaZu k := by
  unfold bmGammaZu
  by_cases h0 : k % 2 = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]

theorem bvBmPairProd_eq_of_zu (k : Nat) (a0 a1 b0 b1 zu : BitVec 32) (hzu : zu = bmGammaZu k) :
    let t1 := bvPlantardU b1 zu
    let c0 := bvPlantardU (a1 * t1 + a0 * b0) mlkemQInv32Bv
    let c1 := bvPlantardU (a0 * b1 + a1 * b0) mlkemQInv32Bv
    c0 ||| (c1 <<< 16) = bvBmPairProd k a0 a1 b0 b1 := by
  subst hzu
  rfl

private theorem evalBioBlockSafe_cons_rw {cid : CoreId} {minStore pc sz : Nat} {op : Operation}
    {rest : List (Nat × Operation × Nat)} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState}
    (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (h1 : evalBioOpSafe cid minStore op sz { c₀ with pc := BitVec.ofNat 32 pc } sh₀ =
      some (c₁, sh₁))
    (h2 : evalBioBlockSafe cid minStore rest c₁ sh₁ = some (c₂, sh₂)) :
    evalBioBlockSafe cid minStore ((pc, op, sz) :: rest) c₀ sh₀ = some (c₂, sh₂) := by
  have heq : { c₀ with pc := BitVec.ofNat 32 pc } = c₀ := by cases c₀; simp_all
  rw [heq] at h1
  exact evalBioBlockSafe_cons hpc h1 h2

private theorem bv32_shift_add {off : Nat} (hoff : off % 2 = 0) (hlt : off < 0x100)
    (a sz : Nat) (ha : a < 0x900 ∧ a % 2 = 0 ∧ sz < 32 ∧ sz % 2 = 0) :
    (BitVec.ofNat 32 (a + off) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 ((a + sz) + off) :=
  bv32_shift_pc_add a off sz ha.2.1 hoff ha.2.2.2 (by omega)

private theorem mulhu_q_eq_plantard (a b : BitVec 32) :
    (((a * b).zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      bvPlantardU a b := rfl

local macro "bio_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    apply evalBioBlockSafe_cons_rw
    · first | rfl | assumption
    · conv =>
        lhs
        dsimp only [evalBioOpSafe, evalBioOp]
        try simp (disch := decide) only [
          bioGetReg, bioSetReg, Reg.toNat, BioRegs.get, BioRegs.set, reduceCtorEq,
          ↓reduceIte, BitVec.add_zero, BitVec.zero_add,
          Int64.toBitVec_ofNat, BitVec.reduceSetWidth,
          mulhu_q_eq_plantard, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod, $ts,*]
      try rfl))

local macro "bio_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat bio_step [$ts,*]
    try exact evalBioBlockSafe_nil _ _ _ _))

/-- Exact `CoreIoExec` for `.L_bm_pair` (`0x74 + cfg.subrOff → ra`) on BOTH Core 1 and Core 2:
computes `prod = bvBmPairProd k a0 a1 b0 b1` (exact mod `q` equivalence with `baseCaseMultiply` via
`bvBmPairProd_spec`), optionally adds `POLY_A[k]` when `x15 ≠ 0`, stores to `POLY_A[k]`, and
returns to `ra` with `sp`, `q`, `qinv`, `roBase`, `mask16`, `x11`, `x12`, `x15`, `x27`, `VEC_BUF`,
and `ImemMatchesImage` preserved! -/
theorem bm_pair_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hk : k < 128) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x74 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx11 : c₀.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx27 : c₀.eventMask = BitVec.ofNat 32 k)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmHeadOps cfg.subrOff) = true)
    (hChkO : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmOddOps cfg.subrOff) = true)
    (hChkB1 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmBodyOps1 cfg.subrOff) = true)
    (hChkB2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmBodyOps2 cfg.subrOff) = true)
    (hChkA : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmAccOps cfg.subrOff) = true)
    (hChkT : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmTailOps cfg.subrOff) = true) :
    let vbW := vecBuf[k]'(by omega)
    let prod := bvBmPairProd k c₀.regs.X14 c₀.regs.X10 (vbW &&& 0x0000ffff#32) (vbW >>> 16)
    let outW := if c₀.regs.X15 == 0#32 then prod else prod + polyA[k]'(by omega)
    let sh₁ := bioWriteWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) outW
    let nSteps := 26 + (if k % 2 = 1 then 2 else 0) + (if c₀.regs.X15 == 0#32 then 0 else 2)
    ∃ (c₁ : BioCoreState) (pcs : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      c₁.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k) ∧
      c₁.regs.X12 = polyABase + BitVec.ofNat 32 (4 * k) ∧
      c₁.regs.X15 = c₀.regs.X15 ∧ c₁.eventMask = BitVec.ofNat 32 k ∧
      c₁.gpioMask = c₀.gpioMask ∧ c₁.regs.X13 = c₀.regs.X13 ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA.set k outW ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hse := hok.subrOffEven
  have hZetaAddr : (((BitVec.ofNat 32 k >>> 1) <<< 1) + cfg.roBase) + 176#32 =
      cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + k / 2)) := by
    have htf := hok.textFit; rw [packHalfwordsToWords32_length] at htf
    have := hok.roBaseEq; have := hok.maxBytesEq
    apply BitVec.eq_of_toNat_eq
    have hshr : (BitVec.ofNat 32 k >>> 1).toNat = k / 2 := by
      simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hshr,
      Nat.shiftLeft_eq]
    omega
  have hZetaRead : bioReadHalf cfg.cid sh₀
      ((((BitVec.ofNat 32 k >>> 1) <<< 1) + cfg.roBase) + 176#32) = roZetaUp (64 + k / 2) :=
    hZetaAddr ▸ rodata_zeta_eq hok him (64 + k / 2) (by omega)
  have hMod2 : (BitVec.ofNat 32 k &&& 1#32 == 0#32) = decide (k % 2 = 0) := by
    have h1 : (BitVec.ofNat 32 k &&& 1#32).toNat = k % 2 := by
      have : (BitVec.ofNat 32 k).toNat = k := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
      wnf_omega
    by_cases h0 : k % 2 = 0
    · simp only [h0, decide_true, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [h1, h0]; rfl)
    · simp only [h0, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro h; exact h0 (by have := congrArg BitVec.toNat h; rw [h1] at this; exact this)
  have hShift := bv32_shift_add hse hoffLt
  obtain ⟨baseZu, hbaseZu⟩ : ∃ v, (roZetaUp (64 + k / 2)).zeroExtend 32 * mlkemQInv32Bv = v :=
    ⟨_, rfl⟩
  obtain ⟨zu, hzu⟩ : ∃ v, bmGammaZu k = v := ⟨_, rfl⟩
  let cH : BioCoreState :=
    { c₀ with
      pc := BitVec.ofNat 32 (if k % 2 = 0 then 0x94 + cfg.subrOff else 0x8c + cfg.subrOff)
      regs := { c₀.regs with X5 := baseZu, X6 := BitVec.ofNat 32 k &&& 1#32 } }
  have hHeadEv : evalBioBlockSafe cfg.cid spInit.toNat (bmHeadOps cfg.subrOff) c₀ sh₀ =
      some (cH, sh₀) := by
    dsimp only [bmHeadOps]
    bio_run [hShift, hx4, hx8, hx27, hZetaRead, hbaseZu, hMod2]
    dsimp only [evalBioBlockSafe, cH]
    by_cases h0 : k % 2 = 0 <;> simp [h0, hx4, hx8, hx27]
  have ⟨hHead, _, _, _⟩ := coreIoExec_bioBlock hok (bmHeadOps cfg.subrOff) hnt hnp him hChkH hHeadEv
  let cEv : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x94 + cfg.subrOff),
              regs := { c₀.regs with X5 := zu, X6 := BitVec.ofNat 32 k &&& 1#32 } }
  have hZuEq : (if k % 2 = 0 then baseZu else (0#32 - baseZu) + 1#32) = zu := by
    rw [← hbaseZu, ← hzu]
    exact bmGammaZu_eq_ite k
  have hToEv : ∃ pcsO : List (BitVec 32), ∀ clks : List (BitVec 30),
      clks.length = 7 + (if k % 2 = 1 then 2 else 0) →
        CoreIoExec cfg.cid c₀ sh₀ clks cEv sh₀ [] pcsO := by
    by_cases h0 : k % 2 = 0
    · have hne1 : ¬ (k % 2 = 1) := by omega
      have hBase : baseZu = zu := by simpa [h0] using hZuEq
      have hcEq : cH = cEv := by simp [cH, cEv, h0, hBase]
      exact ⟨_, fun clks hcl => hcEq ▸ hHead clks (by simp [bmHeadOps, hne1] at hcl ⊢; exact hcl)⟩
    · have h1 : k % 2 = 1 := by omega
      have hpcO : cH.pc = BitVec.ofNat 32 (0x8c + cfg.subrOff) := by simp [cH, h0]
      have hOddZu : (0#32 - baseZu) + 1#32 = zu := by simpa [h0] using hZuEq
      have hOddEv : evalBioBlockSafe cfg.cid spInit.toNat (bmOddOps cfg.subrOff) cH sh₀ =
          some (cEv, sh₀) := by
        dsimp only [bmOddOps]
        bio_run [hShift, hOddZu]
        simp only [evalBioBlockSafe, cH, cEv, hOddZu]
      have ⟨hOdd, _, _, _⟩ :=
        coreIoExec_bioBlock hok (bmOddOps cfg.subrOff) (c₀ := cH) hnt hnp him hChkO hOddEv
      exact ⟨_, fun clks hcl =>
        coreIoExec_seq hHead hOdd clks (by simp [bmHeadOps, bmOddOps, h1] at hcl ⊢; exact hcl)⟩
  obtain ⟨pcsO, hToEvExec⟩ := hToEv
  let vbW := vecBuf[k]'(by omega)
  obtain ⟨b0, hb0⟩ : ∃ v, vbW &&& 0x0000ffff#32 = v := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ v, vbW >>> 16 = v := ⟨_, rfl⟩
  let a0 := c₀.regs.X14
  let a1 := c₀.regs.X10
  have hReadB1 : (bioReadHalf cfg.cid sh₀ (vecBufBase + BitVec.ofNat 32 (4 * k) +
    2#32)).zeroExtend 32 =
      b1 := by
    rw [← hb1]; simpa [hvb,
      vbW] using bioReadHalf_word_hi cfg.cid sh₀ vecBufBase 128 k (by decide) (by decide) hk
  have hReadB0 : (bioReadHalf cfg.cid sh₀ (vecBufBase + BitVec.ofNat 32 (4 * k))).zeroExtend 32 =
    b0 := by
    rw [← hb0]; simpa [hvb,
      vbW] using bioReadHalf_word_lo cfg.cid sh₀ vecBufBase 128 k (by decide) (by decide) hk
  obtain ⟨t1, ht1⟩ : ∃ v, bvPlantardU b1 zu = v := ⟨_, rfl⟩
  obtain ⟨c0S, hc0S⟩ : ∃ v, c₀.regs.X10 * t1 + c₀.regs.X14 * b0 = v := ⟨_, rfl⟩
  obtain ⟨c1S, hc1S⟩ : ∃ v, c₀.regs.X14 * b1 + c₀.regs.X10 * b0 = v := ⟨_, rfl⟩
  obtain ⟨c0P, hc0P⟩ : ∃ v, bvPlantardU c0S mlkemQInv32Bv = v := ⟨_, rfl⟩
  obtain ⟨c1P, hc1P⟩ : ∃ v, bvPlantardU c1S mlkemQInv32Bv = v := ⟨_, rfl⟩
  obtain ⟨prod, hprod⟩ : ∃ v, c0P ||| (c1P <<< 16) = v := ⟨_, rfl⟩
  have hProdEq : bvBmPairProd k a0 a1 b0 b1 = prod := by
    rw [← hprod, ← hc0P, ← hc1P, ← hc0S, ← hc1S, ← ht1, ← hzu]
    rfl
  let cB9 : BioCoreState :=
    { cEv with
      pc := BitVec.ofNat 32 (0xb6 + cfg.subrOff)
      regs := { cEv.regs with
        X5 := c0S, X6 := a0 * b1, X7 := b0, X10 := a1 * b0, X14 := a0 * b0 } }
  have hBodyEv1 : evalBioBlockSafe cfg.cid spInit.toNat (bmBodyOps1 cfg.subrOff) cEv sh₀ =
      some (cB9, sh₀) := by
    dsimp only [bmBodyOps1]
    bio_run [hShift, cEv, hx3, hx11, hReadB1, hReadB0, ht1, hc0S]
    simp only [evalBioBlockSafe, cB9, cEv, a0, a1, hx3, hx11]
  have ⟨hBody1, _, _, _⟩ :=
    coreIoExec_bioBlock hok (bmBodyOps1 cfg.subrOff) (c₀ := cEv) hnt hnp him hChkB1 hBodyEv1
  let cB : BioCoreState :=
    { cB9 with
      pc := BitVec.ofNat 32 (if c₀.regs.X15 == 0#32 then 0xdc + cfg.subrOff else 0xd4 + cfg.subrOff)
      regs := { cB9.regs with X5 := prod, X6 := c1P <<< 16 } }
  have hBodyEv2 : evalBioBlockSafe cfg.cid spInit.toNat (bmBodyOps2 cfg.subrOff) cB9 sh₀ =
      some (cB, sh₀) := by
    dsimp only [bmBodyOps2]
    bio_run [hShift, cB9, cEv, a0, a1, hx3, hx4, hc1S, hc0P, hc1P, hprod]
    dsimp only [evalBioBlockSafe, cB, cB9, cEv, a0, a1]
    cases h15 : (c₀.regs.X15 == 0#32) <;> simp [hx3, hx4]
  have ⟨hBody2, _, _, _⟩ :=
    coreIoExec_bioBlock hok (bmBodyOps2 cfg.subrOff) (c₀ := cB9) hnt hnp him hChkB2 hBodyEv2
  obtain ⟨paV, hpaV⟩ : ∃ v, polyA[k]'(by omega) = v := ⟨_, rfl⟩
  let outW := if c₀.regs.X15 == 0#32 then prod else prod + paV
  let cPreT : BioCoreState :=
    { cB with
      pc := BitVec.ofNat 32 (0xdc + cfg.subrOff)
      regs := { cB.regs with X5 := outW, X6 := if c₀.regs.X15 == 0#32 then cB.regs.X6 else paV } }
  have hAcc : ∃ pcsA : List (BitVec 32), ∀ clks : List (BitVec 30),
      clks.length = (if c₀.regs.X15 == 0#32 then 0 else 2) →
        CoreIoExec cfg.cid cB sh₀ clks cPreT sh₀ [] pcsA := by
    cases h15 : (c₀.regs.X15 == 0#32)
    · have hpcA : cB.pc = BitVec.ofNat 32 (0xd4 + cfg.subrOff) := by simp [cB, h15]
      have hReadPA : bioReadWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) = paV := by
        rw [← hpaV, ← readBioWords_getElem cfg.cid sh₀ polyABase hk]
        simp [hpa]
      have hAccEv : evalBioBlockSafe cfg.cid spInit.toNat (bmAccOps cfg.subrOff) cB sh₀ =
          some (cPreT, sh₀) := by
        dsimp only [bmAccOps]
        bio_run [hShift, cB, cB9, cEv, hx12, hReadPA]
        simp only [evalBioBlockSafe, cPreT, cB, cB9, cEv, outW, h15, hx12,
          Bool.false_eq_true, ↓reduceIte]
      have ⟨hA, _, _, _⟩ :=
        coreIoExec_bioBlock hok (bmAccOps cfg.subrOff) (c₀ := cB) hnt hnp him hChkA hAccEv
      exact ⟨_, fun clks hcl => hA clks (by simpa [bmAccOps] using hcl)⟩
    · have hcEq : cB = cPreT := by simp [cPreT, cB, outW, h15]
      exact ⟨[], fun clks hcl => by
        cases clks with
        | nil => exact hcEq ▸ CoreIoExec.refl _ _ _
        | cons _ _ => cases hcl⟩
  obtain ⟨pcsA, hAccExec⟩ := hAcc
  let sh₁ := bioWriteWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) outW
  let c₁ : BioCoreState := { cPreT with pc := c₀.regs.X1 &&& ~~~1#32 }
  have hPAAddr : (polyABase + BitVec.ofNat 32 (4 * k)).toNat = 0xc00 + 4 * k := by
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hspGe : spInit.toNat ≤ (polyABase + BitVec.ofNat 32 (4 * k)).toNat := by
    rw [hPAAddr]
    simp [spInit]
    omega
  have hlt1000 : (polyABase + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 := by
    rw [hPAAddr]
    omega
  have hTailEv : evalBioBlockSafe cfg.cid spInit.toNat (bmTailOps cfg.subrOff) cPreT sh₀ =
      some (c₁, sh₁) := by
    dsimp only [bmTailOps]
    bio_run [hShift, cPreT, cB, cB9, cEv, hx12, hspGe, hlt1000]
    simp only [evalBioBlockSafe, c₁, cPreT, cB, cB9, cEv, sh₁, hx12]
  have ⟨hTail, _, _, him₁⟩ :=
    coreIoExec_bioBlock hok (bmTailOps cfg.subrOff) (c₀ := cPreT) hnt hnp him hChkT hTailEv
  have hsp₁ : bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit :=
    bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k))
      spInit outW (by rw [hPAAddr]; omega) (by decide) (by rw [hPAAddr]; simp [spInit]; omega)
  have hpa₁ : readBioWords cfg.cid sh₁ polyABase 128 = polyA.set k outW := by
    rw [readBioWords_bioWriteWord32_set cfg.cid sh₀ polyABase 128 k outW (by decide) (by decide) hk,
      hpa]
  have hvb₁ : readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf :=
    (readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k))
      outW vecBufBase 128 (by rw [hPAAddr]; omega) (by decide)
      (by rw [hPAAddr]; simp [vecBufBase]; omega)).trans hvb
  have hComb := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hToEvExec
    (coreIoExec_seq hBody1 hBody2)) hAccExec) hTail
  rw [hb0, hb1, hProdEq, hpaV]
  refine ⟨c₁, _, (fun clks hcl =>
    hComb clks (by simp [bmBodyOps1, bmBodyOps2, bmTailOps] at hcl ⊢; omega)),
    rfl, hnt, hnp, hx2, hx3, hx4, hx8, hx9, hx11, hx12, rfl, hx27, rfl, rfl, him₁, hsp₁, hpa₁, hvb₁⟩

/-! ## 2. CMD 9 (`.L_cmd_unscale_to_vec`, Full 128-Word Pure `CoreIoExec`) -/

/-- Exact 12-instruction loop body of `.L_cmd_unscale_to_vec` (`0x850..0x878 + subrOff`). -/
noncomputable def unscaleIterOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x850 + off, .LW .x14 ⟨.x10, .int64 0⟩, 4),
   (0x854 + off, .AND .x15 .x14 .x9, 4),
   (0x858 + off, .SRLI .x14 .x14 16, 4),
   (0x85c + off, .MUL .x15 .x15 .x13, 4),
   (0x860 + off, .MUL .x14 .x14 .x13, 4),
   (0x864 + off, .MULHU .x15 .x15 .x3, 4),
   (0x868 + off, .MULHU .x14 .x14 .x3, 4),
   (0x86c + off, .SLLI .x14 .x14 16, 4),
   (0x870 + off, .OR .x14 .x14 .x15, 2),
   (0x872 + off, .SW .x14 ⟨.x11, .int64 0⟩, 2),
   (0x874 + off, .ADDI .x10 .x10 (.int64 4), 2),
   (0x876 + off, .ADDI .x11 .x11 (.int64 4), 2),
   (0x878 + off, .BNE .x10 .x12 (.int64 (-40)), 4)]

/-- Single iteration `k → k + 1` of `.L_cmd_unscale_to_vec` (`13` pure ops, ZERO IO):
maps `POLY_A[k] ↦ bvSwarPl POLY_A[k] zu` into `VEC_BUF[k]`. -/
theorem unscale_iter_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {polyA vecBuf : List (BitVec 32)} {zu : BitVec 32}
    (hk : k < 128) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x850 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx11 : c₀.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = vecBufBase) (hx13 : c₀.regs.X13 = zu)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128) (_hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (unscaleIterOps cfg.subrOff) = true) :
    let outW := bvSwarPl (polyA[k]'(by omega)) zu
    let sh₁ := bioWriteWord32 cfg.cid sh₀ (vecBufBase + BitVec.ofNat 32 (4 * k)) outW
    let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x850 + cfg.subrOff else 0x87c + cfg.subrOff)
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 13 →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ []
          ((unscaleIterOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1))) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      c₁.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧
      c₁.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) ∧
      c₁.regs.X12 = vecBufBase ∧ c₁.regs.X13 = zu ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf.set k outW := by
  dsimp only
  have hse := hok.subrOffEven
  let w := polyA[k]'(by omega)
  let outW := bvSwarPl w zu
  have hReadW : bioReadWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) = w := by
    rw [← readBioWords_getElem cfg.cid sh₀ polyABase hk]
    simp [hpa, w]
  have hVBAddr : (vecBufBase + BitVec.ofNat 32 (4 * k)).toNat = 0xe00 + 4 * k := by
    simp [vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hspGe : spInit.toNat ≤ (vecBufBase + BitVec.ofNat 32 (4 * k)).toNat := by
    rw [hVBAddr]
    simp [spInit]
    omega
  have hlt1000 : (vecBufBase + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 := by
    rw [hVBAddr]
    omega
  have hAddPA : polyABase + BitVec.ofNat 32 (4 * k) + 4#32 =
      polyABase + BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hAddVB : vecBufBase + BitVec.ofNat 32 (4 * k) + 4#32 =
      vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBne : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != vecBufBase) = decide (k + 1 < 128) := by
    by_cases hlt : k + 1 < 128
    · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      omega
    · have heq : k = 127 := by omega
      subst heq
      decide
  have hBack : (BitVec.ofNat 32 (0x878 + cfg.subrOff) + (-40 : Int64).toBitVec.setWidth 32) &&&
      ~~~1#32 = BitVec.ofNat 32 (0x850 + cfg.subrOff) :=
    bv32_shift_pc_sub 0x878 cfg.subrOff 40 (by omega) (by omega) hse (by omega) (by omega)
  let sh₁ := bioWriteWord32 cfg.cid sh₀ (vecBufBase + BitVec.ofNat 32 (4 * k)) outW
  let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x850 + cfg.subrOff else 0x87c + cfg.subrOff)
  let c₁ : BioCoreState :=
    { c₀ with
      pc := nextPc
      regs := { c₀.regs with
        X10 := polyABase + BitVec.ofNat 32 (4 * (k + 1))
        X11 := vecBufBase + BitVec.ofNat 32 (4 * (k + 1))
        X14 := outW
        X15 := bvPlantardU (w &&& mlkemMask16Bv) zu } }
  have hShift := bv32_shift_add hse hoffLt
  have hEv : evalBioBlockSafe cfg.cid spInit.toNat (unscaleIterOps cfg.subrOff) c₀ sh₀ =
      some (c₁, sh₁) := by
    dsimp only [unscaleIterOps]
    bio_run [hShift, hx3, hx9, hx10, hx11, hx12, hx13, hReadW, hspGe, hlt1000, hAddPA, hAddVB,
      hBne, hBack]
    dsimp only [evalBioBlockSafe, c₁, nextPc, sh₁, outW, bvSwarPl, mlkemMask16Bv]
    by_cases hlt : k + 1 < 128 <;> simp [hlt, hx3, hx9, hx12, hx13, mlkemMask16Bv]
  have ⟨hExec, _, _, him₁⟩ :=
    coreIoExec_bioBlock hok (unscaleIterOps cfg.subrOff) hnt hnp him hChk hEv
  have hsp₁ : bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit :=
    bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ (vecBufBase + BitVec.ofNat 32 (4 * k))
      spInit outW (by rw [hVBAddr]; omega) (by decide) (by rw [hVBAddr]; simp [spInit]; omega)
  have hpa₁ : readBioWords cfg.cid sh₁ polyABase 128 = polyA :=
    (readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ (vecBufBase + BitVec.ofNat 32 (4 * k))
      outW polyABase 128 (by rw [hVBAddr]; omega) (by decide)
      (by rw [hVBAddr]; simp [polyABase]; omega)).trans hpa
  have hvb₁ : readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf.set k outW := by
    rw [readBioWords_bioWriteWord32_set cfg.cid sh₀ vecBufBase 128 k outW (by decide) (by decide)
      hk, hvb]
  exact ⟨c₁, hExec, rfl, hnt, hnp, hx2, hx3, hx4, hx8, hx9, rfl, rfl, hx12, hx13,
    him₁, hsp₁, hpa₁, hvb₁⟩

/-- Full 128-word pure `CoreIoExec` loop of `.L_cmd_unscale_to_vec` (`k .. 128`). -/
theorem unscale_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (k : Nat) (hk : k ≤ 128)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {polyA curVec : List (BitVec 32)} {zu : BitVec 32}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x850 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx11 : c₀.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = vecBufBase) (hx13 : c₀.regs.X13 = zu)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128) (hcurL : curVec.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = curVec)
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (unscaleIterOps cfg.subrOff) = true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = 13 * (128 - k) →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      (k < 128 → c₁.pc = BitVec.ofNat 32 (0x87c + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 =
        curVec.take k ++ (polyA.map (fun w => bvSwarPl w zu)).drop k := by
  induction hrem : 128 - k generalizing k c₀ sh₀ curVec with
  | zero =>
    have hkEq : k = 128 := by omega
    subst hkEq
    refine ⟨c₀, sh₀, [], (fun clks hcl => by
        cases clks with
        | nil => exact CoreIoExec.refl _ _ _
        | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hnt, hnp, hx2, hx3, hx4, hx8, hx9, him, rfl, hpa, ?_⟩
    rw [hvb, List.take_of_length_le (by omega), List.drop_of_length_le (by simp [hpaL]),
      List.append_nil]
  | succ r ih =>
    have hkLt : k < 128 := by omega
    obtain ⟨cM, hIter, hpcM, hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M, hx10M, hx11M, hx12M, hx13M,
      himM, hspM, hpaM, hvbM⟩ :=
      unscale_iter_exec hok hkLt hoffLt hpc hnt hnp hx2 hx3 hx4 hx8 hx9 hx10 hx11 hx12 hx13
        him hpaL hcurL hpa hvb hChk
    cases r with
    | zero =>
      have hk127 : k = 127 := by omega
      subst hk127
      have hpcExit : cM.pc = BitVec.ofNat 32 (0x87c + cfg.subrOff) := by simpa using hpcM
      refine ⟨cM, _, _, fun clks hcl => hIter clks (by simpa using hcl),
        fun _ => hpcExit, hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M, himM, hspM, hpaM, ?_⟩
      rw [hvbM]
      apply List.ext_getElem (by simp [hcurL, hpaL])
      intro i hi _
      simp only [List.length_set, hcurL] at hi
      by_cases hi127 : i = 127
      · subst hi127
        simp [List.getElem_append_right, hcurL]
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [hcurL]; omega),
          List.getElem_take]
    | succ r' =>
      have hk1Lt : k + 1 < 128 := by omega
      have hpcLoop : cM.pc = BitVec.ofNat 32 (0x850 + cfg.subrOff) := by simpa [hk1Lt] using hpcM
      obtain ⟨c₁, sh₁, pcsR, hRest, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx81, hx91,
        him1, hsp1, hpa1, hvb1⟩ :=
        ih (k + 1) (by omega) hpcLoop hntM hnpM hx2M hx3M hx4M hx8M hx9M hx10M hx11M hx12M hx13M
          himM (by simp [hcurL]) hpaM hvbM (by omega)
      refine ⟨c₁, sh₁, _, fun clks hcl => by
          have h := coreIoExec_seq hIter hRest clks (by omega)
          simpa using h,
        fun _ => hpc1 hk1Lt, hnt1, hnp1, hx21, hx31, hx41, hx81, hx91, him1, hsp1.trans hspM, hpa1,
          ?_⟩
      rw [hvb1]
      apply List.ext_getElem (by simp [hcurL, hpaL]; omega)
      intro i hi _
      simp only [List.length_append, List.length_take, List.length_drop, List.length_set,
        List.length_map, hcurL, hpaL] at hi
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hcurL]; omega), List.getElem_take,
          List.getElem_set_ne (by omega), List.getElem_append_left (by simp [hcurL]; omega),
          List.getElem_take]
      · by_cases hikEq : i = k
        · subst hikEq
          rw [List.getElem_append_left (by simp [hcurL]; omega), List.getElem_take,
            List.getElem_set_self, List.getElem_append_right (by simp [hcurL]; omega),
            List.getElem_drop]
          simp [hcurL, show min i 128 = i by omega]
        · rw [List.getElem_append_right (by simp [hcurL]; omega), List.getElem_drop,
            List.getElem_append_right (by simp [hcurL]; omega), List.getElem_drop]
          congr 1
          simp [hcurL]
          omega

/-- **Complete End-to-End Pure `CoreIoExec` for CMD 9 (`unscale_to_vec`, `1541` steps)** on
BOTH Core 1 and Core 2: reads `Z_UNSCALE = 0x97f44fac#32` from `.rodata[3]`, maps every SWAR word
`w ↦ bvSwarPl w 0x97f44fac#32` from `POLY_A` into `VEC_BUF`, and returns to `.L_cmd_loop` (`0x20`)
with `MlKemCoreInv` preserved! -/
theorem cmd_unscale_to_vec_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x844 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkP : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x844 + cfg.subrOff, .ADDI .x10 .x2 (.int64 64), 2),
       (0x846 + cfg.subrOff, .ADDI .x11 .x2 (.int64 576), 2),
       (0x848 + cfg.subrOff, .ADDI .x12 .x10 (.int64 512), 4),
       (0x84c + cfg.subrOff, .LW .x13 ⟨.x8, .int64 12⟩, 4)] = true)
    (hChkL : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (unscaleIterOps cfg.subrOff) = true)
    (hChkJ : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x87c + cfg.subrOff)
      (.JAL .x0 (.int64 (-(Int64.ofNat (2140 + cfg.subrOff))))) 4 = true) :
    let vecOut := polyA.map (fun w => bvSwarPl w 0x97f44fac#32)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = 1669 →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase polyA vecOut := by
  dsimp only
  have hse := hok.subrOffEven
  have hZUnscale : bioReadWord32 cfg.cid sh₀ (cfg.roBase + 12#32) = 0x97f44fac#32 :=
    (rodata_word_eq hok him 3 (by omega)).trans mlkemConstsWords_scalars.2.2.2.1
  let proOps : List (Nat × Operation × Nat) :=
    [(0x844 + cfg.subrOff, .ADDI .x10 .x2 (.int64 64), 2),
     (0x846 + cfg.subrOff, .ADDI .x11 .x2 (.int64 576), 2),
     (0x848 + cfg.subrOff, .ADDI .x12 .x10 (.int64 512), 4),
     (0x84c + cfg.subrOff, .LW .x13 ⟨.x8, .int64 12⟩, 4)]
  let cP : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x850 + cfg.subrOff),
              regs := { c₀.regs with X10 := polyABase, X11 := vecBufBase, X12 := vecBufBase,
                                     X13 := 0x97f44fac#32 } }
  have hShift := bv32_shift_add hse hoffLt
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat proOps c₀ sh₀ = some (cP, sh₀) := by
    dsimp only [proOps]
    bio_run [hShift, hx2, hx8, hZUnscale,
      show spInit + 64#32 = polyABase by decide,
      show spInit + 576#32 = vecBufBase by decide,
      show polyABase + 512#32 = vecBufBase by decide]
    simp only [evalBioBlockSafe, cP, hx2, hx8]
  have ⟨hPro, _, _, _⟩ := coreIoExec_bioBlock hok proOps hnt hnp him hChkP hProEv
  obtain ⟨cL, sh₁, pcsL, hLoop, hpcL, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L,
    him₁, hsp₁, hpa₁, hvb₁⟩ :=
    unscale_loop_exec hok 0 (by omega) (c₀ := cP) (sh₀ := sh₀) hoffLt rfl hnt hnp hx2 hx3 hx4 hx8
      hx9 (by simp [cP]) (by simp [cP]) rfl rfl him hpaL hvbL hpa hvb hChkL
  have hpc87c : cL.pc = BitVec.ofNat 32 (0x87c + cfg.subrOff) := hpcL (by omega)
  let c₁ : BioCoreState := { cL with pc := 0x20#32 }
  have hJmp : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid cL sh₁ clks c₁ sh₁ [] [BitVec.ofNat 32 (0x87c + cfg.subrOff)] :=
    coreIoExec_pureStep_at hok (0x87c + cfg.subrOff) _ 4 hpc87c hntL hnpL him₁ hChkJ (by
      dsimp only [evalBioOp]
      have hSub := bv32_pc_sub_imm (0x87c + cfg.subrOff) (2140 + cfg.subrOff)
        (by omega) (by omega) (by omega) (by omega)
      have hEq20 : 0x87c + cfg.subrOff - (2140 + cfg.subrOff) = 0x20 := by omega
      rw [hEq20] at hSub
      rw [hpc87c, hSub, bioSetReg_x0])
  have hvbOut : readBioWords cfg.cid sh₁ vecBufBase 128 =
    polyA.map (fun w => bvSwarPl w 0x97f44fac#32) := by
    simpa using hvb₁
  have hComb1 := coreIoExec_seq hPro hLoop
  have hComb2 := coreIoExec_seq hComb1 hJmp
  refine ⟨c₁, sh₁,
    (proOps.map (fun t => BitVec.ofNat 32 t.1) ++ pcsL ++ [BitVec.ofNat 32 (0x87c + cfg.subrOff)]),
    (fun clks hcl => by simpa using hComb2 clks (by simp [proOps] at hcl ⊢; omega)),
    rfl, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L,
    him₁, hph, hsp₁.trans hsp, hpaL, by simp [hpaL], hpa₁, hvbOut⟩

/-! ## 3. CMD 13 (`.L_cmd_dec12_check`, 2-Coeff Helper & Canonical Range Check) -/

/-- Exact 11-instruction pure body of `.L_d12_e2` (`0x8c4..0x8e6 + tailOff`). -/
noncomputable def d12E2Ops (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x8c4 + off, .AND .x13 .x12 .x15, 4),
   (0x8c8 + off, .SRLI .x12 .x12 12, 2),
   (0x8ca + off, .AND .x12 .x12 .x15, 2),
   (0x8cc + off, .SUB .x5 .x13 .x3, 4),
   (0x8d0 + off, .AND .x26 .x26 .x5, 4),
   (0x8d4 + off, .SUB .x5 .x12 .x3, 4),
   (0x8d8 + off, .AND .x26 .x26 .x5, 4),
   (0x8dc + off, .SLLI .x12 .x12 16, 4),
   (0x8e0 + off, .OR .x13 .x13 .x12, 2),
   (0x8e2 + off, .SW .x13 ⟨.x10, .int64 0⟩, 2),
   (0x8e4 + off, .ADDI .x10 .x10 (.int64 4), 2),
   (0x8e6 + off, .JALR .x0 .x1 (.int64 0), 2)]

/-- Key FIPS 203 canonical range-check bit identity: for any 12-bit unsigned value `c < 4096`,
bit 31 of `c - 3329#32` is `true` iff `c.toNat < 3329`! -/
theorem dec12_sub_q_signBit (c : BitVec 32) (hc : c.toNat < 4096) :
    (c - BitVec.ofNat 32 mlkemQ).getLsbD 31 = decide (c.toNat < mlkemQ) := by
  have hq : (BitVec.ofNat 32 mlkemQ).toNat = 3329 := by decide
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hsub : (c - BitVec.ofNat 32 mlkemQ).toNat =
      if c.toNat < 3329 then 2 ^ 32 + c.toNat - 3329 else c.toNat - 3329 := by
    rw [BitVec.toNat_sub, hq]
    by_cases hlt : c.toNat < 3329
    · simp only [hlt, ↓reduceIte]; omega
    · simp only [hlt, ↓reduceIte]; omega
  rw [hsub]
  by_cases hlt : c.toNat < 3329
  · simp only [hlt, ↓reduceIte, mlkemQ, decide_true]
    have : (2 ^ 32 + c.toNat - 3329) / 2 ^ 31 % 2 = 1 := by omega
    rw [this]
    rfl
  · simp only [hlt, ↓reduceIte, mlkemQ, decide_false]
    have : (c.toNat - 3329) / 2 ^ 31 % 2 = 0 := by omega
    rw [this]
    rfl

/-- Exact 12-step pure `CoreIoExec` for `.L_d12_e2` (`0x8c4 + cfg.tailOff → ra`) on BOTH Core 1
and Core 2: unpacks two 12-bit coefficients `(c0, c1)` from `x12`, accumulates their `< q` sign
bits into `x26`, stores `(c1 <<< 16) ||| c0` to `POLY_A[k]`, advances `x10 += 4`, and returns. -/
theorem d12_e2_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hk : k < 128) (hoffLt : cfg.tailOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x8c4 + cfg.tailOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx15 : c₀.regs.X15 = 0xfff#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (_hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (d12E2Ops cfg.tailOff) = true) :
    let c0 := c₀.regs.X12 &&& 0xfff#32
    let c1 := (c₀.regs.X12 >>> 12) &&& 0xfff#32
    let outW := c0 ||| (c1 <<< 16)
    let x26' := (c₀.gpioMask &&& (c0 - BitVec.ofNat 32 mlkemQ)) &&& (c1 - BitVec.ofNat 32 mlkemQ)
    let sh₁ := bioWriteWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) outW
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 12 →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ []
          ((d12E2Ops cfg.tailOff).map (fun t => BitVec.ofNat 32 t.1))) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = c₀.regs.X4 ∧ c₁.regs.X6 = c₀.regs.X6 ∧ c₁.regs.X8 = c₀.regs.X8 ∧
      c₁.regs.X9 = c₀.regs.X9 ∧ c₁.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧
      c₁.regs.X11 = c₀.regs.X11 ∧ c₁.regs.X15 = 0xfff#32 ∧ c₁.gpioMask = x26' ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA.set k outW ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hte := hok.tailOffEven
  let c0 := c₀.regs.X12 &&& 0xfff#32
  let c1 := (c₀.regs.X12 >>> 12) &&& 0xfff#32
  let outW := c0 ||| (c1 <<< 16)
  let qBv := BitVec.ofNat 32 mlkemQ
  let x26' := (c₀.gpioMask &&& (c0 - qBv)) &&& (c1 - qBv)
  let paK := polyABase + BitVec.ofNat 32 (4 * k)
  let paNext := polyABase + BitVec.ofNat 32 (4 * (k + 1))
  have hPAAddr : (polyABase + BitVec.ofNat 32 (4 * k)).toNat = 0xc00 + 4 * k := by
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hspGe : spInit.toNat ≤ (polyABase + BitVec.ofNat 32 (4 * k)).toNat := by
    rw [hPAAddr]
    simp [spInit]
    omega
  have hlt1000 : (polyABase + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 := by
    rw [hPAAddr]
    omega
  have hAddPA : (polyABase + BitVec.ofNat 32 (4 * k)) + 4#32 = paNext := by
    apply BitVec.eq_of_toNat_eq
    simp [paNext, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  let sh₁ := bioWriteWord32 cfg.cid sh₀ paK outW
  let c₁ : BioCoreState :=
    { c₀ with
      pc := c₀.regs.X1 &&& ~~~1#32
      regs := { c₀.regs with X5 := c1 - qBv, X10 := paNext, X12 := c1 <<< 16, X13 := outW }
      gpioMask := x26' }
  have hShift := bv32_shift_add hte hoffLt
  have hEv : evalBioBlockSafe cfg.cid spInit.toNat (d12E2Ops cfg.tailOff) c₀ sh₀ = some (c₁, sh₁) :=
    by
    dsimp only [d12E2Ops]
    bio_run [hShift, hx3, hx10, hx15, hspGe, hlt1000, hAddPA]
    simp only [evalBioBlockSafe, c₁, sh₁, c0, c1, outW, qBv, x26', paK, paNext, hx3, hx15]
  have ⟨hExec, _, _, him₁⟩ := coreIoExec_bioBlock hok (d12E2Ops cfg.tailOff) hnt hnp him hChk hEv
  have hsp₁ : bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit :=
    bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ paK spInit outW (by rw [hPAAddr]; omega) (by decide)
      (by rw [hPAAddr]; simp [spInit]; omega)
  have hpa₁ : readBioWords cfg.cid sh₁ polyABase 128 = polyA.set k outW := by
    rw [readBioWords_bioWriteWord32_set cfg.cid sh₀ polyABase 128 k outW (by decide) (by decide) hk,
      hpa]
  have hvb₁ : readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf :=
    (readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ paK outW vecBufBase 128
      (by rw [hPAAddr]; omega) (by decide) (by rw [hPAAddr]; simp [vecBufBase]; omega)).trans hvb
  exact ⟨c₁, hExec, rfl, hnt, hnp, hx2, hx3, rfl, rfl, rfl, rfl, rfl, rfl, hx15, rfl,
    him₁, hsp₁, hpa₁, hvb₁⟩

/-! ## 4. Concrete Core 1 & Core 2 Static Block Certificates for `CoreSubrBase` -/

theorem c1_bm_checks :
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes (bmHeadOps 0) = true ∧
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes (bmOddOps 0) = true ∧
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes (bmBodyOps1 0) = true ∧
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes (bmBodyOps2 0) = true ∧
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes (bmAccOps 0) = true ∧
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes (bmTailOps 0) = true := by
  decide

theorem c2_bm_checks :
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (bmHeadOps 0x18) = true ∧
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (bmOddOps 0x18) = true ∧
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (bmBodyOps1 0x18) = true ∧
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (bmBodyOps2 0x18) = true ∧
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (bmAccOps 0x18) = true ∧
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (bmTailOps 0x18) = true := by
  decide

theorem c1_cmd_unscale_to_vec_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = c1CmdTarget ⟨9, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let vecOut := polyA.map (fun w => bvSwarPl w 0x97f44fac#32)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = 1669 →
        CoreIoExec c1Cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase polyA vecOut :=
  cmd_unscale_to_vec_exec c1Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp
    hpaL hvbL hpa hvb (by decide) (by decide) (by decide)

theorem c2_cmd_unscale_to_vec_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = c2CmdTarget ⟨9, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let vecOut := polyA.map (fun w => bvSwarPl w 0x97f44fac#32)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = 1669 →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA vecOut :=
  cmd_unscale_to_vec_exec c2Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp
    hpaL hvbL hpa hvb (by decide) (by decide) (by decide)

theorem c1_d12_e2_check :
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes (d12E2Ops 0) = true := by decide

theorem c2_d12_e2_check :
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (d12E2Ops 0x38) = true := by decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
