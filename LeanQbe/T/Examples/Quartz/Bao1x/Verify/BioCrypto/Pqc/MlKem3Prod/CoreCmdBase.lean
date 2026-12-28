/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreSubrBase
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core BaseMul, Dec12-Check & SampleNTT Command Drivers (`MlKem3Prod.CoreCmdBase`)

Complete unified `CoreStreamExec` proofs over `BioIsa.stepCore` for BOTH Core 1 (`c1Cfg`) and
Core 2 (`c2Cfg`):

1. **CMD 8 (`.L_cmd_basemul_mac`, raw SWAR mode):** pops `flag` (`flag &&& 2 = 0`), streams 128
   packed SWAR words, invokes `.L_bm_pair` (`bvBmPairProd` + optional MAC) on every pair `0..127`,
   and returns to `.L_cmd_loop` (`0x20`) with `MlKemCoreInv` preserved.
2. **CMD 13 (`.L_cmd_dec12_check`):** streams 96 packed 32-bit words (32 groups of 3 words →
   8 × 12-bit coeffs = 256 coeffs), stores unpacked SWAR pairs in `POLY_A`, pushes
   `errFlag = 0#32` iff every decoded coefficient is `< 3329` (FIPS 203 canonical check), drains
   via `.L_wait_fifo_empty`, and returns to `.L_cmd_loop` (`0x20`) with `MlKemCoreInv`.
3. **CMD 7 (`.L_cmd_samplentt_mac`):** prologue, rejection-sampling step (bit-buffer refill or
   cached consume, `< 3329` acceptance, even-coeff save, odd-coeff `.L_bm_pair` MAC), and
   `.L_sn_drain` remaining-word drain returning to `.L_cmd_loop` (`0x20`) with `MlKemCoreInv`.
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

theorem bioReadWord32_of_imem_eq (cid : CoreId) {sh₁ sh₀ : BioSharedState}
    (him : sh₁.imems.get cid = sh₀.imems.get cid) (a : BitVec 32) (ha : a.toNat < 0x1000) :
    bioReadWord32 cid sh₁ a = bioReadWord32 cid sh₀ a := by
  rw [bioReadWord32_local_lt cid sh₁ a ha, bioReadWord32_local_lt cid sh₀ a ha, him]

theorem readBioWords_of_imem_eq (cid : CoreId) {sh₁ sh₀ : BioSharedState}
    (him : sh₁.imems.get cid = sh₀.imems.get cid) (base : BitVec 32) (n : Nat)
    (hhi : base.toNat + 4 * n ≤ 0x1000) :
    readBioWords cid sh₁ base n = readBioWords cid sh₀ base n := by
  apply List.ext_getElem (by simp [readBioWords_length])
  intro i hi _
  rw [readBioWords_length] at hi
  rw [readBioWords_getElem cid sh₁ base hi, readBioWords_getElem cid sh₀ base hi]
  exact bioReadWord32_of_imem_eq cid him _ (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem int64_neg1_sw32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by
  have h1 : (-1 : Int64).toBitVec = -(1#64) := by rw [Int64.toBitVec_neg]; rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_ofNat]

/-! ## 1. CMD 8 (`.L_cmd_basemul_mac`, Raw SWAR Mode) -/

/-- Exact pure prologue of `.L_cmd_basemul_mac` after popping `flag` (`0x7ae..0x7b8 + subrOff`). -/
def bmRawProOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x7ae + off, .ADDI .x11 .x2 (.int64 576), 2),
   (0x7b0 + off, .ADDI .x12 .x2 (.int64 64), 2),
   (0x7b2 + off, .ADDI .x27 .x0 (.int64 0), 2),
   (0x7b4 + off, .ANDI .x10 .x15 (.int64 2), 4),
   (0x7b8 + off, .BNE .x10 .x0 (.int64 40), 4)]

/-- Pure pre-call split inside `.L_bm_lp` (`0x7c0..0x7c8 + subrOff`). -/
def bmRawPreOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x7c0 + off, .AND .x14 .x5 .x9, 4),
   (0x7c4 + off, .SRLI .x10 .x5 16, 4),
   (0x7c8 + off, .JAL .x1 (.int64 (-1876)), 4)]

/-- Pure post-call pointer advance & loop branch (`0x7cc..0x7d8 + subrOff`). -/
def bmRawPostOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x7cc + off, .ADDI .x11 .x11 (.int64 4), 4),
   (0x7d0 + off, .ADDI .x12 .x12 (.int64 4), 2),
   (0x7d2 + off, .ADDI .x27 .x27 (.int64 1), 2),
   (0x7d4 + off, .ADDI .x5 .x0 (.int64 128), 4),
   (0x7d8 + off, .BNE .x27 .x5 (.int64 (-28)), 4)]

/-- Exact SWAR word produced by pair `k` of raw `.L_cmd_basemul_mac`. -/
def bmRawOutWord (flag : BitVec 32) (k : Nat) (w vbW paW : BitVec 32) : BitVec 32 :=
  let prod := bvBmPairProd k (w &&& mlkemMask16Bv) (w >>> 16) (vbW &&& 0x0000ffff#32) (vbW >>> 16)
  if flag == 0#32 then prod else prod + paW

/-- Single raw SWAR pair iteration `k → k + 1` of `.L_cmd_basemul_mac` (`CoreIoExec`, 1 FIFO pop).
-/
theorem bm_raw_iter_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {w flag : BitVec 32} {rest : List (BitVec 32)}
    {polyA vecBuf : List (BitVec 32)}
    (hk : k < 128) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x7bc + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx11 : c₀.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx15 : c₀.regs.X15 = flag) (hx27 : c₀.eventMask = BitVec.ofNat 32 k)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hent : (sh₀.fifos.get cfg.fifoId).entries = w :: rest)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkPop : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x7bc + cfg.subrOff)
      (.ADDI .x5 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkPre : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmRawPreOps cfg.subrOff) = true)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmHeadOps cfg.subrOff) = true)
    (hChkO : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmOddOps cfg.subrOff) = true)
    (hChkB1 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmBodyOps1 cfg.subrOff) = true)
    (hChkB2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmBodyOps2 cfg.subrOff) = true)
    (hChkA : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmAccOps cfg.subrOff) = true)
    (hChkT : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmTailOps cfg.subrOff) = true)
    (hChkPost : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmRawPostOps cfg.subrOff) =
      true) :
    let outW := bmRawOutWord flag k w (vecBuf[k]'(by omega)) (polyA[k]'(by omega))
    let shPop := { sh₀ with fifos := sh₀.fifos.set cfg.fifoId (sh₀.fifos.get cfg.fifoId).pop.2 }
    let sh₁ := bioWriteWord32 cfg.cid shPop (polyABase + BitVec.ofNat 32 (4 * k)) outW
    let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x7bc + cfg.subrOff else 0x7dc + cfg.subrOff)
    ∃ (c₁ : BioCoreState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [.fifoPop cfg.fifoId w] pcs) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      c₁.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) ∧
      c₁.regs.X12 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧
      c₁.regs.X15 = flag ∧ c₁.eventMask = BitVec.ofNat 32 (k + 1) ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA.set k outW ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x900 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hPop := coreIoExec_fifoPop_addi_at hok (0x7bc + cfg.subrOff) 4 hpc hnt hnp him
    (by decide) (by decide) hent hChkPop
  have hPcPop : ((BitVec.ofNat 32 (0x7bc + cfg.subrOff) &&& ~~~1#32) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (0x7c0 + cfg.subrOff) := by
    have hEven : (BitVec.ofNat 32 (0x7bc + cfg.subrOff) &&& ~~~1#32) =
        BitVec.ofNat 32 (0x7bc + cfg.subrOff) := by
      have h1 := bv32_nextPc_even (0x7bc + cfg.subrOff) 0 (by omega) (by decide) (by omega)
      simpa using h1
    rw [hEven]
    exact hShift 0x7bc 4 (by omega) (by omega) (by omega) (by omega)
  let cP : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x7c0 + cfg.subrOff), regs := c₀.regs.set .x5 w }
  let shPop := { sh₀ with fifos := sh₀.fifos.set cfg.fifoId (sh₀.fifos.get cfg.fifoId).pop.2 }
  have hPop' : ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c₀ sh₀ clks cP shPop [.fifoPop cfg.fifoId w]
        [BitVec.ofNat 32 (0x7bc + cfg.subrOff)] := by
    intro clks hcl
    have h := hPop clks hcl
    rw [hPcPop] at h
    exact h
  obtain ⟨a0, ha0⟩ : ∃ v : BitVec 32, w &&& mlkemMask16Bv = v := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ v : BitVec 32, w >>> 16 = v := ⟨_, rfl⟩
  have hJalBm : (BitVec.ofNat 32 (0x7c8 + cfg.subrOff) + (-1876 : Int64).toBitVec.setWidth 32) &&&
      ~~~1#32 = BitVec.ofNat 32 (0x74 + cfg.subrOff) :=
    bv32_shift_pc_sub 0x7c8 cfg.subrOff 1876 (by omega) (by omega) hse (by omega) (by omega)
  let cR1 : BioCoreState :=
    { cP with pc := BitVec.ofNat 32 (0x7c4 + cfg.subrOff),
              regs := { cP.regs with X14 := a0 } }
  let cR2 : BioCoreState :=
    { cP with pc := BitVec.ofNat 32 (0x7c8 + cfg.subrOff),
              regs := { cP.regs with X14 := a0, X10 := a1 } }
  let cR3 : BioCoreState :=
    { cP with pc := BitVec.ofNat 32 (0x74 + cfg.subrOff),
              regs := { cP.regs with X1 := BitVec.ofNat 32 (0x7cc + cfg.subrOff),
                                     X14 := a0, X10 := a1 } }
  have hPreEv : evalBioBlockSafe cfg.cid spInit.toNat (bmRawPreOps cfg.subrOff) cP shPop =
      some (cR3, shPop) :=
    evalBioBlockSafe_cons (c₁ := cR1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x5, bioGetReg_x9, show cP.regs.X5 = w from rfl,
        show cP.regs.X9 = mlkemMask16Bv from hx9, ha0, bioSetReg_x14,
        show cP.pc = BitVec.ofNat 32 (0x7c0 + cfg.subrOff) from rfl,
        hShift 0x7c0 4 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [cR1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cR2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x5, show cR1.regs.X5 = w from rfl, ite_eq_left (by omega : 16 < 32),
        ha1, bioSetReg_x10, show cR1.pc = BitVec.ofNat 32 (0x7c4 + cfg.subrOff) from rfl,
        hShift 0x7c4 4 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [cR1, cR2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cR3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [show cR2.pc = BitVec.ofNat 32 (0x7c8 + cfg.subrOff) from rfl,
        hShift 0x7c8 4 (by omega) (by omega) (by omega) (by omega), hJalBm, bioSetReg_x1]
      dsimp only [cR2, cR3, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have himPop : ImemMatchesImage (shPop.imems.get cfg.cid) cfg.img := him
  have hpaPop : readBioWords cfg.cid shPop polyABase 128 = polyA :=
    (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpa
  have hvbPop : readBioWords cfg.cid shPop vecBufBase 128 = vecBuf :=
    (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvb
  have ⟨hPre, _, _, _⟩ :=
    coreIoExec_bioBlock hok (bmRawPreOps cfg.subrOff) (c₀ := cP) (sh₀ := shPop)
      hnt hnp himPop hChkPre hPreEv
  obtain ⟨cBm, pcsBm, hBm, hpcBm, hntBm, hnpBm, hx2Bm, hx3Bm, hx4Bm, hx8Bm, hx9Bm,
    hx11Bm, hx12Bm, hx15Bm, hx27Bm, _, _, him₁, hspBm, hpaBm, hvbBm⟩ :=
    bm_pair_exec hok hk hoffLt (c₀ := cR3) (sh₀ := shPop) rfl hnt hnp hx2 hx3 hx4 hx8 hx9
      hx11 hx12 hx27 himPop hpaL hvbL hpaPop hvbPop hChkH hChkO hChkB1 hChkB2 hChkA hChkT
  have hPcRet : BitVec.ofNat 32 (0x7cc + cfg.subrOff) &&& ~~~1#32 =
      BitVec.ofNat 32 (0x7cc + cfg.subrOff) := by
    have h1 := bv32_nextPc_even (0x7cc + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  have hpcBm' : cBm.pc = BitVec.ofNat 32 (0x7cc + cfg.subrOff) := by
    dsimp only [cR3] at hpcBm
    rw [hPcRet] at hpcBm
    exact hpcBm
  have hAddVB : vecBufBase + BitVec.ofNat 32 (4 * k) + 4#32 =
      vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hAddPA : polyABase + BitVec.ofNat 32 (4 * k) + 4#32 =
      polyABase + BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hAddK : BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hBneK : (BitVec.ofNat 32 (k + 1) != 128#32) = decide (k + 1 < 128) := by
    by_cases hlt : k + 1 < 128
    · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat] at h1; omega
    · have hk127 : k = 127 := by omega
      subst hk127; decide
  let vbNext := vecBufBase + BitVec.ofNat 32 (4 * (k + 1))
  let paNext := polyABase + BitVec.ofNat 32 (4 * (k + 1))
  let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x7bc + cfg.subrOff else 0x7dc + cfg.subrOff)
  let cQ1 : BioCoreState :=
    { cBm with pc := BitVec.ofNat 32 (0x7d0 + cfg.subrOff),
               regs := { cBm.regs with X11 := vbNext } }
  let cQ2 : BioCoreState :=
    { cBm with pc := BitVec.ofNat 32 (0x7d2 + cfg.subrOff),
               regs := { cBm.regs with X11 := vbNext, X12 := paNext } }
  let cQ3 : BioCoreState :=
    { cBm with pc := BitVec.ofNat 32 (0x7d4 + cfg.subrOff),
               regs := { cBm.regs with X11 := vbNext, X12 := paNext },
               eventMask := BitVec.ofNat 32 (k + 1) }
  let cQ4 : BioCoreState :=
    { cBm with pc := BitVec.ofNat 32 (0x7d8 + cfg.subrOff),
               regs := { cBm.regs with X5 := 128#32, X11 := vbNext, X12 := paNext },
               eventMask := BitVec.ofNat 32 (k + 1) }
  let c₁ : BioCoreState := { cQ4 with pc := nextPc }
  let shBm := bioWriteWord32 cfg.cid shPop (polyABase + BitVec.ofNat 32 (4 * k))
    (if cR3.regs.X15 == 0#32 then
      bvBmPairProd k cR3.regs.X14 cR3.regs.X10
        (vecBuf[k]'(by omega) &&& 0x0000ffff#32) (vecBuf[k]'(by omega) >>> 16)
    else
      bvBmPairProd k cR3.regs.X14 cR3.regs.X10
        (vecBuf[k]'(by omega) &&& 0x0000ffff#32) (vecBuf[k]'(by omega) >>> 16) +
      polyA[k]'(by omega))
  have hPostEv : evalBioBlockSafe cfg.cid spInit.toNat (bmRawPostOps cfg.subrOff) cBm shBm =
      some (c₁, shBm) :=
    evalBioBlockSafe_cons (c₁ := cQ1) hpcBm' (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcBm', bioGetReg_x11, hx11Bm, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        hAddVB, bioSetReg_x11, hShift 0x7cc 4 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [cQ1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cQ2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, show cQ1.regs.X12 = polyABase + BitVec.ofNat 32 (4 * k) from hx12Bm,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hAddPA, bioSetReg_x12,
        show cQ1.pc = BitVec.ofNat 32 (0x7d0 + cfg.subrOff) from rfl,
        hShift 0x7d0 2 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [cQ1, cQ2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cQ3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x27, show cQ2.eventMask = BitVec.ofNat 32 k from hx27Bm,
        show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl, hAddK, bioSetReg_x27,
        show cQ2.pc = BitVec.ofNat 32 (0x7d2 + cfg.subrOff) from rfl,
        hShift 0x7d2 2 (by omega) (by omega) (by omega) (by omega)]) <|
    evalBioBlockSafe_cons (c₁ := cQ4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl, BitVec.zero_add,
        bioSetReg_x5, show cQ3.pc = BitVec.ofNat 32 (0x7d4 + cfg.subrOff) from rfl,
        hShift 0x7d4 4 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [cQ3, cQ4, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x27, bioGetReg_x5, show cQ4.eventMask = BitVec.ofNat 32 (k + 1) from rfl,
        show cQ4.regs.X5 = 128#32 from rfl, hBneK,
        show cQ4.pc = BitVec.ofNat 32 (0x7d8 + cfg.subrOff) from rfl]
      by_cases hlt : k + 1 < 128
      · have hBack : (BitVec.ofNat 32 (0x7d8 + cfg.subrOff) +
          (-28 : Int64).toBitVec.setWidth 32) &&&
            ~~~1#32 = BitVec.ofNat 32 (0x7bc + cfg.subrOff) :=
          bv32_shift_pc_sub 0x7d8 cfg.subrOff 28 (by omega) (by omega) hse (by omega) (by omega)
        simp only [c₁, nextPc, hlt, decide_true, ↓reduceIte, hBack]; rfl
      · simp only [c₁, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
          hShift 0x7d8 4 (by omega) (by omega) (by omega) (by omega)]; rfl)
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPost, _, _, _⟩ :=
    coreIoExec_bioBlock hok (bmRawPostOps cfg.subrOff) (c₀ := cBm) hntBm hnpBm him₁ hChkPost hPostEv
  have hOutEq : (if cR3.regs.X15 == 0#32 then
        bvBmPairProd k cR3.regs.X14 cR3.regs.X10
          (vecBuf[k]'(by omega) &&& 0x0000ffff#32) (vecBuf[k]'(by omega) >>> 16)
      else
        bvBmPairProd k cR3.regs.X14 cR3.regs.X10
          (vecBuf[k]'(by omega) &&& 0x0000ffff#32) (vecBuf[k]'(by omega) >>> 16) +
        polyA[k]'(by omega)) =
      bmRawOutWord flag k w (vecBuf[k]'(by omega)) (polyA[k]'(by omega)) := by
    simp only [cR3, cP, BioRegs.set, hx15, ← ha0, ← ha1, bmRawOutWord]
  have hspPop : bioReadWord32 cfg.cid shPop spInit = bioReadWord32 cfg.cid sh₀ spInit := by
    rw [bioReadWord32_local_lt cfg.cid shPop spInit (by decide),
      bioReadWord32_local_lt cfg.cid sh₀ spInit (by decide)]
  have hComb1 := coreIoExec_seq hPop' hPre
  have hComb2 := coreIoExec_seq hComb1 hBm
  have hComb3 := coreIoExec_seq hComb2 hPost
  dsimp only [shBm] at hComb3
  rw [hOutEq] at hComb3 him₁ hspBm hpaBm hvbBm
  exact ⟨c₁, _, _, (fun clks hcl => by
      have h := hComb3 clks hcl
      rw [List.append_nil, List.append_nil, List.append_nil] at h
      exact h),
    rfl, hntBm, hnpBm, hx2Bm, hx3Bm, hx4Bm, hx8Bm, hx9Bm, rfl, rfl,
    by simpa [cR3, cP, BioRegs.set, hx15] using hx15Bm, rfl,
    him₁, hspBm.trans hspPop, hpaBm, hvbBm⟩

/-- Full 128-pair streaming `CoreStreamExec` for raw SWAR `.L_bm_lp` (`k .. 128`). -/
theorem bm_raw_loop_stream {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (k : Nat) (hk : k ≤ 128)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {flag : BitVec 32} {words curPA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x7bc + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx11 : c₀.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx15 : c₀.regs.X15 = flag) (hx27 : c₀.eventMask = BitVec.ofNat 32 k)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hwL : words.length = 128) (hpaL : curPA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkPop : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x7bc + cfg.subrOff)
      (.ADDI .x5 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkPre : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmRawPreOps cfg.subrOff) = true)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmHeadOps cfg.subrOff) = true)
    (hChkO : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmOddOps cfg.subrOff) = true)
    (hChkB1 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmBodyOps1 cfg.subrOff) = true)
    (hChkB2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmBodyOps2 cfg.subrOff) = true)
    (hChkA : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmAccOps cfg.subrOff) = true)
    (hChkT : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmTailOps cfg.subrOff) = true)
    (hChkPost : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmRawPostOps cfg.subrOff) =
      true) :
    let outPA := List.ofFn fun i : Fin 128 =>
      if i.val < k then curPA[i.val]'(by omega)
      else bmRawOutWord flag i.val (words[i.val]'(by omega))
             (vecBuf[i.val]'(by omega)) (curPA[i.val]'(by omega))
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ ((words.drop k).map (.fifoPop cfg.fifoId)) c₁ sh₁ ∧
      (k < 128 → c₁.pc = BitVec.ofNat 32 (0x7dc + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = outPA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  induction hrem : 128 - k generalizing k c₀ sh₀ curPA with
  | zero =>
    have hkEq : k = 128 := by omega
    subst hkEq
    refine ⟨c₀, sh₀, by
        rw [List.drop_of_length_le (by omega : words.length ≤ 128), List.map_nil]
        exact .refl _ _,
      fun h => absurd h (by omega), hnt, hnp, hx2, hx3, hx4, hx8, hx9, him, rfl, ?_, hvb⟩
    rw [hpa]
    apply List.ext_getElem (by simp only [List.length_ofFn, hpaL])
    intro i hi _
    simp only [List.getElem_ofFn, show i < 128 by omega, ↓reduceIte]
  | succ r ih =>
    have hkLt : k < 128 := by omega
    let w := words[k]'(by omega)
    let shIn := withFifoAndEvents sh₀ (fifoWithWord cfg.fifoId w) sh₀.eventBits
    have hspIn : bioReadWord32 cfg.cid shIn spInit = bioReadWord32 cfg.cid sh₀ spInit :=
      bioReadWord32_withFifoAndEvents cfg.cid sh₀ _ _ spInit (by decide)
    have hpaIn : readBioWords cfg.cid shIn polyABase 128 = curPA :=
      (readBioWords_withFifoAndEvents cfg.cid sh₀ _ _ polyABase 128 (by decide)).trans hpa
    have hvbIn : readBioWords cfg.cid shIn vecBufBase 128 = vecBuf :=
      (readBioWords_withFifoAndEvents cfg.cid sh₀ _ _ vecBufBase 128 (by decide)).trans hvb
    obtain ⟨cM, pcsM, nM, hIter, hpcM, hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M, hx11M, hx12M,
      hx15M, hx27M, himM, hspM, hpaM, hvbM⟩ :=
      bm_raw_iter_exec hok hkLt hoffLt (sh₀ := shIn) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 hx11 hx12
        hx15 hx27 him (fifoWithWord_entries cfg.fifoId w) hpaL hvbL hpaIn hvbIn
        hChkPop hChkPre hChkH hChkO hChkB1 hChkB2 hChkA hChkT hChkPost
    have hDrop : (words.drop k).map (BioIoOp.fifoPop cfg.fifoId) =
        [BioIoOp.fifoPop cfg.fifoId w] ++
          (words.drop (k + 1)).map (BioIoOp.fifoPop cfg.fifoId) := by
      rw [List.drop_eq_getElem_cons (by omega : k < words.length)]; rfl
    cases r with
    | zero =>
      have hk127 : k = 127 := by omega
      subst hk127
      have hpcExit : cM.pc = BitVec.ofNat 32 (0x7dc + cfg.subrOff) := by simpa using hpcM
      refine ⟨cM, _, ?_, fun _ => hpcExit, hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M,
        himM, hspM.trans hspIn, ?_, hvbM⟩
      · rw [hDrop, List.drop_of_length_le (by omega : words.length ≤ 128), List.map_nil,
          List.append_nil]
        exact CoreStreamExec.env (sh₀' := shIn) rfl rfl (CoreStreamExec.of_coreIoExec hIter)
      · rw [hpaM]
        apply List.ext_getElem (by simp only [List.length_set, List.length_ofFn, hpaL])
        intro i hi _
        simp only [List.length_set, hpaL] at hi
        by_cases hi127 : i = 127
        · subst hi127
          simp only [List.getElem_set_self, List.getElem_ofFn, Nat.lt_irrefl, ↓reduceIte, w]
        · rw [List.getElem_set_ne (by omega)]
          simp only [List.getElem_ofFn, show i < 127 by omega, ↓reduceIte]
    | succ r' =>
      have hk1Lt : k + 1 < 128 := by omega
      have hpcLoop : cM.pc = BitVec.ofNat 32 (0x7bc + cfg.subrOff) := by simpa [hk1Lt] using hpcM
      obtain ⟨c₁, sh₁, hRest, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx81, hx91,
        him1, hsp1, hpa1, hvb1⟩ :=
        ih (k + 1) (by omega) hpcLoop hntM hnpM hx2M hx3M hx4M hx8M hx9M hx11M hx12M hx15M hx27M
          himM (by simp only [List.length_set, hpaL]) hpaM hvbM (by omega)
      refine ⟨c₁, sh₁, ?_, fun _ => hpc1 hk1Lt, hnt1, hnp1, hx21, hx31, hx41, hx81, hx91,
        him1, hsp1.trans (hspM.trans hspIn), ?_, hvb1⟩
      · rw [hDrop]
        exact CoreStreamExec.env (sh₀' := shIn) rfl rfl (CoreStreamExec.core hIter hRest)
      · rw [hpa1]
        apply List.ext_getElem (by simp only [List.length_ofFn])
        intro i hi _
        simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn]
        by_cases hik : i < k
        · simp only [hik, show i < k + 1 by omega, ↓reduceIte,
            List.getElem_set_ne (by omega : k ≠ i)]
        · by_cases hikEq : i = k
          · subst hikEq
            simp only [Nat.lt_irrefl, show i < i + 1 by omega, ↓reduceIte, List.getElem_set_self, w]
          · have hgt : ¬ i < k + 1 := by omega
            simp only [hik, hgt, ↓reduceIte, List.getElem_set_ne (by omega : k ≠ i)]

/-- **Complete End-to-End `CoreStreamExec` for CMD 8 (`.L_cmd_basemul_mac`, raw SWAR mode)** on
BOTH Core 1 and Core 2: pops `flag` (`flag &&& 2 = 0`), streams 128 SWAR pairs through `.L_bm_pair`,
and returns to `.L_cmd_loop` (`0x20`) with `MlKemCoreInv` preserved! -/
theorem cmd_basemul_raw_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag : BitVec 32} {words polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100) (hRaw : flag &&& 2#32 = 0#32)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x7ac + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hwL : words.length = 128) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkFlag : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x7ac + cfg.subrOff)
      (.ADD .x15 .x0 (fifoReg cfg.fifoId)) 2 = true)
    (hChkPro : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmRawProOps cfg.subrOff) = true)
    (hChkPop : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x7bc + cfg.subrOff)
      (.ADDI .x5 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkPre : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmRawPreOps cfg.subrOff) = true)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmHeadOps cfg.subrOff) = true)
    (hChkO : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmOddOps cfg.subrOff) = true)
    (hChkB1 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmBodyOps1 cfg.subrOff) = true)
    (hChkB2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmBodyOps2 cfg.subrOff) = true)
    (hChkA : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmAccOps cfg.subrOff) = true)
    (hChkT : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmTailOps cfg.subrOff) = true)
    (hChkPost : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (bmRawPostOps cfg.subrOff) = true)
    (hChkJ : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x7dc + cfg.subrOff)
      (.JAL .x0 (.int64 (-(Int64.ofNat (1980 + cfg.subrOff))))) 4 = true) :
    let polyOut := List.ofFn fun i : Fin 128 =>
      bmRawOutWord flag i.val (words[i.val]'(by omega))
        (vecBuf[i.val]'(by omega)) (polyA[i.val]'(by omega))
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀
        ([.fifoPop cfg.fifoId flag] ++ words.map (.fifoPop cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase polyOut vecBuf := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x900 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  let shIn := withFifoAndEvents sh₀ (fifoWithWord cfg.fifoId flag) sh₀.eventBits
  have hFlagPop := coreIoExec_fifoPop_cmv_at hok (0x7ac + cfg.subrOff) 2 (sh := shIn)
    hpc hnt hnp him (by decide) (by decide) (fifoWithWord_entries cfg.fifoId flag) hChkFlag
  have hPcPop : ((BitVec.ofNat 32 (0x7ac + cfg.subrOff) &&& ~~~1#32) + 2#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (0x7ae + cfg.subrOff) := by
    have h1 := bv32_nextPc_even (0x7ac + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    rw [show (BitVec.ofNat 32 (0x7ac + cfg.subrOff) &&& ~~~1#32) =
        BitVec.ofNat 32 (0x7ac + cfg.subrOff) by simpa using h1]
    exact hShift 0x7ac 2 (by omega) (by omega) (by omega) (by omega)
  let cF : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x7ae + cfg.subrOff), regs := c₀.regs.set .x15 flag }
  let shF := { shIn with fifos := shIn.fifos.set cfg.fifoId (shIn.fifos.get cfg.fifoId).pop.2 }
  have hFlagPop' : ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c₀ shIn clks cF shF [.fifoPop cfg.fifoId flag]
        [BitVec.ofNat 32 (0x7ac + cfg.subrOff)] := by
    intro clks hcl
    have h := hFlagPop clks hcl
    rw [hPcPop] at h
    exact h
  let cP1 : BioCoreState := { cF with pc := BitVec.ofNat 32 (0x7b0 + cfg.subrOff),
                                      regs := { cF.regs with X11 := vecBufBase } }
  let cP2 : BioCoreState := { cF with pc := BitVec.ofNat 32 (0x7b2 + cfg.subrOff),
                                      regs := { cF.regs with X11 := vecBufBase, X12 := polyABase } }
  let cP3 : BioCoreState := { cF with pc := BitVec.ofNat 32 (0x7b4 + cfg.subrOff),
                                      regs := { cF.regs with X11 := vecBufBase, X12 := polyABase },
                                      eventMask := 0#32 }
  let cP4 : BioCoreState := { cF with pc := BitVec.ofNat 32 (0x7b8 + cfg.subrOff),
                                      regs := { cF.regs with X10 := 0#32, X11 := vecBufBase,
                                                             X12 := polyABase },
                                      eventMask := 0#32 }
  let cP : BioCoreState := { cP4 with pc := BitVec.ofNat 32 (0x7bc + cfg.subrOff) }
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat (bmRawProOps cfg.subrOff) cF shF =
      some (cP, shF) :=
    evalBioBlockSafe_cons (c₁ := cP1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cF.regs.X2 = spInit from hx2,
        show spInit + (576 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x11,
        show cF.pc = BitVec.ofNat 32 (0x7ae + cfg.subrOff) from rfl,
        hShift 0x7ae 2 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [cP1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cP1.regs.X2 = spInit from hx2,
        show spInit + (64 : Int64).toBitVec.setWidth 32 = polyABase by decide, bioSetReg_x12,
        show cP1.pc = BitVec.ofNat 32 (0x7b0 + cfg.subrOff) from rfl,
        hShift 0x7b0 2 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [cP1, cP2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
        bioSetReg_x27, show cP2.pc = BitVec.ofNat 32 (0x7b2 + cfg.subrOff) from rfl,
        hShift 0x7b2 2 (by omega) (by omega) (by omega) (by omega)]) <|
    evalBioBlockSafe_cons (c₁ := cP4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x15, show cP3.regs.X15 = flag from rfl,
        show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl, hRaw, bioSetReg_x10,
        show cP3.pc = BitVec.ofNat 32 (0x7b4 + cfg.subrOff) from rfl,
        hShift 0x7b4 4 (by omega) (by omega) (by omega) (by omega)]
      dsimp only [cP3, cP4, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x0, show cP4.regs.X10 = 0#32 from rfl,
        show cP4.pc = BitVec.ofNat 32 (0x7b8 + cfg.subrOff) from rfl]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        hShift 0x7b8 4 (by omega) (by omega) (by omega) (by omega), cP])
    (evalBioBlockSafe_nil _ _ _ _)
  have himF : ImemMatchesImage (shF.imems.get cfg.cid) cfg.img := him
  have hspF : bioReadWord32 cfg.cid shF spInit = BitVec.ofNat 32 phase := by
    rw [bioReadWord32_local_lt cfg.cid shF spInit (by decide)]
    rw [show shF.imems.get cfg.cid = sh₀.imems.get cfg.cid from rfl]
    rw [← bioReadWord32_local_lt cfg.cid sh₀ spInit (by decide)]; exact hsp
  have hpaF : readBioWords cfg.cid shF polyABase 128 = polyA :=
    (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpa
  have hvbF : readBioWords cfg.cid shF vecBufBase 128 = vecBuf :=
    (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvb
  have ⟨hPro, _, _, _⟩ :=
    coreIoExec_bioBlock hok (bmRawProOps cfg.subrOff) (c₀ := cF) (sh₀ := shF) hnt hnp himF hChkPro
      hProEv
  obtain ⟨cL, sh₁, hLoop, hpcL, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L, him₁, hsp₁, hpa₁, hvb₁⟩ :=
    bm_raw_loop_stream hok 0 (by omega) (c₀ := cP) (sh₀ := shF) hoffLt rfl hnt hnp hx2 hx3 hx4 hx8
      hx9 (by simp [cP, cP4]) (by simp [cP, cP4]) rfl rfl himF hwL hpaL hvbL hpaF hvbF
      hChkPop hChkPre hChkH hChkO hChkB1 hChkB2 hChkA hChkT hChkPost
  have hpc7dc : cL.pc = BitVec.ofNat 32 (0x7dc + cfg.subrOff) := hpcL (by omega)
  let c₁ : BioCoreState := { cL with pc := 0x20#32 }
  have hJmp : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid cL sh₁ clks c₁ sh₁ [] [BitVec.ofNat 32 (0x7dc + cfg.subrOff)] :=
    coreIoExec_pureStep_at hok (0x7dc + cfg.subrOff) _ 4 hpc7dc hntL hnpL him₁ hChkJ (by
      dsimp only [evalBioOp]
      have hSub := bv32_pc_sub_imm (0x7dc + cfg.subrOff) (1980 + cfg.subrOff)
        (by omega) (by omega) (by omega) (by omega)
      rw [show 0x7dc + cfg.subrOff - (1980 + cfg.subrOff) = 0x20 by omega] at hSub
      rw [hpc7dc, hSub, bioSetReg_x0])
  have hHead := coreIoExec_seq hFlagPop' hPro
  have hFull : CoreStreamExec cfg.cid c₀ sh₀
      ([.fifoPop cfg.fifoId flag] ++ words.map (.fifoPop cfg.fifoId)) c₁ sh₁ := by
    rw [List.drop_zero] at hLoop
    have h1 := CoreStreamExec.env (sh₀ := sh₀) (sh₀' := shIn) rfl rfl
      (CoreStreamExec.core (fun clks hcl => by
          have h := hHead clks hcl; rw [List.append_nil] at h; exact h)
        (hLoop.trans (CoreStreamExec.of_coreIoExec hJmp)))
    rw [List.append_nil] at h1
    exact h1
  have hpaOut : readBioWords cfg.cid sh₁ polyABase 128 =
      List.ofFn fun i : Fin 128 =>
        bmRawOutWord flag i.val (words[i.val]'(by omega))
          (vecBuf[i.val]'(by omega)) (polyA[i.val]'(by omega)) := by
    rw [hpa₁]
    apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn])
    intro i hi _
    simp only [List.getElem_ofFn, Nat.not_lt_zero, ↓reduceIte]; rfl
  exact ⟨c₁, sh₁, hFull, rfl, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L, him₁, hph,
    hsp₁.trans hspF, List.length_ofFn, hvbL, hpaOut, hvb₁⟩

/-! ## 2. CMD 13 (`.L_cmd_dec12_check`, 3-Word→8-Coeff Canonical Range Check) -/

/-- Decode 3 packed 32-bit words `(w0, w1, w2)` into the 4 packed SWAR pairs (8 × 12-bit coeffs)
and updated sign-bit accumulator `x26`. -/
def dec12GroupVals (w0 w1 w2 : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  (w0, (w0 >>> 24) ||| (w1 <<< 8), (w1 >>> 16) ||| (w2 <<< 16), w2 >>> 8)

/-- Unpack one 24-bit pair `v` into `(c0, c1, swarWord)`. -/
def dec12PairWord (v : BitVec 32) : BitVec 32 :=
  (v &&& 0xfff#32) ||| (((v >>> 12) &&& 0xfff#32) <<< 16)

/-- Sign-bit accumulator update for one 24-bit pair `v`. -/
def dec12PairMask (acc v : BitVec 32) : BitVec 32 :=
  let qBv := BitVec.ofNat 32 mlkemQ
  (acc &&& ((v &&& 0xfff#32) - qBv)) &&& (((v >>> 12) &&& 0xfff#32) - qBv)

/-- Extract the 8 × 12-bit coefficients from 3 packed 32-bit words `(w0, w1, w2)`. -/
def dec12Group8 (w0 w1 w2 : BitVec 32) : List (BitVec 32) :=
  let (v0, v1, v2, v3) := dec12GroupVals w0 w1 w2
  [v0 &&& 0xfff#32, (v0 >>> 12) &&& 0xfff#32,
   v1 &&& 0xfff#32, (v1 >>> 12) &&& 0xfff#32,
   v2 &&& 0xfff#32, (v2 >>> 12) &&& 0xfff#32,
   v3 &&& 0xfff#32, (v3 >>> 12) &&& 0xfff#32]

/-- Extract the 4 packed SWAR words for `POLY_A[4*g .. 4*g+3]` from `(w0, w1, w2)`. -/
def dec12GroupSwar (w0 w1 w2 : BitVec 32) : List (BitVec 32) :=
  let (v0, v1, v2, v3) := dec12GroupVals w0 w1 w2
  [dec12PairWord v0, dec12PairWord v1, dec12PairWord v2, dec12PairWord v3]

/-- Update sign-bit accumulator across all 8 coeffs of a 3-word group. -/
def dec12GroupMask (acc w0 w1 w2 : BitVec 32) : BitVec 32 :=
  let (v0, v1, v2, v3) := dec12GroupVals w0 w1 w2
  dec12PairMask (dec12PairMask (dec12PairMask (dec12PairMask acc v0) v1) v2) v3

/-- Exact bit-31 invariant of `dec12PairMask`: bit 31 stays `true` iff `acc` had bit 31 `true` AND
both 12-bit coefficients in `v` are `< 3329`! -/
theorem dec12PairMask_msb (acc v : BitVec 32) :
    (dec12PairMask acc v).getLsbD 31 =
      (acc.getLsbD 31 && decide ((v &&& 0xfff#32).toNat < mlkemQ) &&
        decide (((v >>> 12) &&& 0xfff#32).toNat < mlkemQ)) := by
  have hlt1 : (v &&& 0xfff#32).toNat < 4096 := by
    rw [BitVec.toNat_and, show (0xfff#32 : BitVec 32).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hlt2 : ((v >>> 12) &&& 0xfff#32).toNat < 4096 := by
    rw [BitVec.toNat_and, show (0xfff#32 : BitVec 32).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  unfold dec12PairMask
  simp only [BitVec.getLsbD_and, dec12_sub_q_signBit _ hlt1, dec12_sub_q_signBit _ hlt2]

/-- Exact bit-31 invariant of `dec12GroupMask`: bit 31 stays `true` iff `acc` had bit 31 `true`
AND every one of the 8 unpacked 12-bit coefficients is `< 3329`! -/
theorem dec12GroupMask_msb (acc w0 w1 w2 : BitVec 32) :
    (dec12GroupMask acc w0 w1 w2).getLsbD 31 =
      (acc.getLsbD 31 && (dec12Group8 w0 w1 w2).all (fun c => decide (c.toNat < mlkemQ))) := by
  unfold dec12GroupMask dec12Group8 dec12GroupVals
  simp only [dec12PairMask_msb, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-- Exact `(x26 >>> 31) ^^^ 1#32` return polarity theorem for `.L_cmd_dec12_check`! -/
theorem dec12_errFlag_eq (x26 : BitVec 32) :
    (x26 >>> 31) ^^^ 1#32 = if x26.getLsbD 31 then 0#32 else 1#32 := by
  have hbit : (x26 >>> 31).toNat = if x26.getLsbD 31 then 1 else 0 := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have hlt := x26.isLt
    have hq : x26.toNat / 2 ^ 31 < 2 := by omega
    by_cases h1 : x26.toNat / 2 ^ 31 = 1
    · simp [h1]
    · have h0 : x26.toNat / 2 ^ 31 = 0 := by omega
      simp [h0]
  cases hb : x26.getLsbD 31 <;>
  · rw [hb] at hbit
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, hbit]
    decide

/-- Pure prologue ops of `.L_cmd_dec12_check` (`0x8c0` + `0x8e8..0x8f0` + `tailOff`). -/
noncomputable def d12ProOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x8c0 + off, .JAL .x0 (.int64 40), 4),
   (0x8e8 + off, .SRLI .x15 .x9 4, 4),
   (0x8ec + off, .ADDI .x26 .x0 (.int64 (-1)), 2),
   (0x8ee + off, .ADDI .x10 .x2 (.int64 64), 2),
   (0x8f0 + off, .ADDI .x11 .x10 (.int64 512), 4)]

/-- Pure epilogue ops of `.L_cmd_dec12_check` before FIFO push (`0x930..0x934 + tailOff`). -/
noncomputable def d12EpiOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x930 + off, .SRLI .x26 .x26 31, 4),
   (0x934 + off, .XORI .x26 .x26 (.int64 1), 4)]

/-- Single 3-word→8-coeff group iteration `g → g + 1` of `.L_d12_lp` (`CoreStreamExec`, 3 FIFO pops,
4 calls to `d12_e2_exec`). -/
theorem d12_group_stream {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {g : Nat}
    {w0 w1 w2 acc : BitVec 32} {polyA vecBuf : List (BitVec 32)}
    (hg : g < 32) (hoffLt : cfg.tailOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x8f4 + cfg.tailOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (16 * g))
    (hx11 : c₀.regs.X11 = vecBufBase) (hx15 : c₀.regs.X15 = 0xfff#32)
    (hx26 : c₀.gpioMask = acc)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkE2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (d12E2Ops cfg.tailOff) = true)
    (hChkP0 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x8f4 + cfg.tailOff)
      (.ADDI .x6 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkB0 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x8f8 + cfg.tailOff, .ADD .x12 .x0 .x6, 2),
       (0x8fa + cfg.tailOff, .JAL .x1 (.int64 (-54)), 2)] = true)
    (hChkS0 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x8fc + cfg.tailOff)
      (.SRLI .x12 .x6 24) 4 = true)
    (hChkP1 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x900 + cfg.tailOff)
      (.ADDI .x6 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkB1 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x904 + cfg.tailOff, .SLLI .x5 .x6 8, 4),
       (0x908 + cfg.tailOff, .OR .x12 .x12 .x5, 4),
       (0x90c + cfg.tailOff, .JAL .x1 (.int64 (-72)), 4)] = true)
    (hChkS1 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x910 + cfg.tailOff)
      (.SRLI .x12 .x6 16) 4 = true)
    (hChkP2 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x914 + cfg.tailOff)
      (.ADDI .x6 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkB2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x918 + cfg.tailOff, .SLLI .x5 .x6 16, 4),
       (0x91c + cfg.tailOff, .OR .x12 .x12 .x5, 4),
       (0x920 + cfg.tailOff, .JAL .x1 (.int64 (-92)), 4)] = true)
    (hChkB3 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x924 + cfg.tailOff, .SRLI .x12 .x6 8, 4),
       (0x928 + cfg.tailOff, .JAL .x1 (.int64 (-100)), 4)] = true)
    (hChkBr : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x92c + cfg.tailOff)
      (.BNE .x10 .x11 (.int64 (-56))) 4 = true) :
    let (v0, v1, v2, v3) := dec12GroupVals w0 w1 w2
    let paOut := (((polyA.set (4 * g) (dec12PairWord v0)).set (4 * g + 1) (dec12PairWord v1)).set
      (4 * g + 2) (dec12PairWord v2)).set (4 * g + 3) (dec12PairWord v3)
    let nextPc := BitVec.ofNat 32 (if g + 1 < 32 then 0x8f4 + cfg.tailOff else 0x930 + cfg.tailOff)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀
        [.fifoPop cfg.fifoId w0, .fifoPop cfg.fifoId w1, .fifoPop cfg.fifoId w2] c₁ sh₁ ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      c₁.regs.X10 = polyABase + BitVec.ofNat 32 (16 * (g + 1)) ∧
      c₁.regs.X11 = vecBufBase ∧ c₁.regs.X15 = 0xfff#32 ∧
      c₁.gpioMask = dec12GroupMask acc w0 w1 w2 ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = paOut ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hte := hok.tailOffEven
  have hShift : ∀ a sz, a < 0x950 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.tailOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.tailOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.tailOff sz h2 hte hs2 (by omega)
  have hEvenPc : ∀ a, a < 0x950 → a % 2 = 0 →
      BitVec.ofNat 32 (a + cfg.tailOff) &&& ~~~1#32 = BitVec.ofNat 32 (a + cfg.tailOff) := by
    intro a ha h2
    have h1 := bv32_nextPc_even (a + cfg.tailOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  -- Word 0: pop w0, call d12_e2 (k = 4*g), srli x12, x6, 24
  let shIn0 := withFifoAndEvents sh₀ (fifoWithWord cfg.fifoId w0) sh₀.eventBits
  have hPop0 := coreIoExec_fifoPop_addi_at hok (0x8f4 + cfg.tailOff) 4 (sh := shIn0)
    hpc hnt hnp him (by decide) (by decide) (fifoWithWord_entries cfg.fifoId w0) hChkP0
  let c0a : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x8f8 + cfg.tailOff), regs := c₀.regs.set .x6 w0 }
  let sh0a := { shIn0 with fifos := shIn0.fifos.set cfg.fifoId (shIn0.fifos.get cfg.fifoId).pop.2 }
  have hPop0' : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid c₀ shIn0 clks c0a sh0a [.fifoPop cfg.fifoId w0]
        [BitVec.ofNat 32 (0x8f4 + cfg.tailOff)] := by
    intro clks hcl
    have h := hPop0 clks hcl
    rw [hEvenPc 0x8f4 (by omega) (by decide),
      hShift 0x8f4 4 (by omega) (by omega) (by decide) (by decide)] at h
    exact h
  let c0b : BioCoreState :=
    { c0a with pc := BitVec.ofNat 32 (0x8fa + cfg.tailOff), regs := { c0a.regs with X12 := w0 } }
  let c0c : BioCoreState :=
    { c0a with pc := BitVec.ofNat 32 (0x8c4 + cfg.tailOff),
               regs := { c0a.regs with X1 := BitVec.ofNat 32 (0x8fc + cfg.tailOff), X12 := w0 } }
  have hB0Ev : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x8f8 + cfg.tailOff, .ADD .x12 .x0 .x6, 2),
       (0x8fa + cfg.tailOff, .JAL .x1 (.int64 (-54)), 2)] c0a sh0a = some (c0c, sh0a) :=
    evalBioBlockSafe_cons (c₁ := c0b) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x6, show c0a.regs.X6 = w0 from rfl, BitVec.zero_add,
        bioSetReg_x12, show c0a.pc = BitVec.ofNat 32 (0x8f8 + cfg.tailOff) from rfl,
        hShift 0x8f8 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0b, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c0c) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub : (BitVec.ofNat 32 (0x8fa + cfg.tailOff) + (-54 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x8c4 + cfg.tailOff) :=
        bv32_shift_pc_sub 0x8fa cfg.tailOff 54 (by omega) (by decide) hte (by decide) (by omega)
      rw [show c0b.pc = BitVec.ofNat 32 (0x8fa + cfg.tailOff) from rfl,
        hShift 0x8fa 2 (by omega) (by omega) (by decide) (by decide), hSub, bioSetReg_x1]
      dsimp only [c0b, c0c, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have him0a : ImemMatchesImage (sh0a.imems.get cfg.cid) cfg.img := him
  have hpa0a : readBioWords cfg.cid sh0a polyABase 128 = polyA :=
    (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpa
  have hvb0a : readBioWords cfg.cid sh0a vecBufBase 128 = vecBuf :=
    (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvb
  have hsp0a : bioReadWord32 cfg.cid sh0a spInit = bioReadWord32 cfg.cid sh₀ spInit := by
    rw [bioReadWord32_local_lt cfg.cid sh0a spInit (by decide),
      bioReadWord32_local_lt cfg.cid sh₀ spInit (by decide)]; rfl
  have ⟨hB0, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c0a) (sh₀ := sh0a) hnt hnp him0a hChkB0 hB0Ev
  obtain ⟨cE0, hE0, hpcE0, hntE0, hnpE0, hx2E0, hx3E0, hx4E0, hx6E0, hx8E0, hx9E0,
    hx10E0, hx11E0, hx15E0, hx26E0, himE0, hspE0, hpaE0, hvbE0⟩ :=
    d12_e2_exec hok (k := 4 * g) (by omega) hoffLt (c₀ := c0c) (sh₀ := sh0a) rfl hnt hnp hx2 hx3
      (by simpa [c0c, c0a, BioRegs.set, show 4 * (4 * g) = 16 * g by omega] using hx10)
      hx15 him0a hpaL hpa0a hvb0a hChkE2
  have hpcE0' : cE0.pc = BitVec.ofNat 32 (0x8fc + cfg.tailOff) := by
    dsimp only [c0c] at hpcE0
    rw [hEvenPc 0x8fc (by omega) (by decide)] at hpcE0
    exact hpcE0
  let c0d : BioCoreState :=
    { cE0 with pc := BitVec.ofNat 32 (0x900 + cfg.tailOff), regs := cE0.regs.set .x12 (w0 >>> 24) }
  have hS0 := coreIoExec_pureStep_at hok (0x8fc + cfg.tailOff) _ 4 (c := cE0) (c' := c0d)
    hpcE0' hntE0 hnpE0 himE0 hChkS0 (by
      dsimp only [evalBioOp]
      rw [hpcE0', bioGetReg_x6, hx6E0, show c0c.regs.X6 = w0 from rfl,
        ite_eq_left (by omega : 24 < 32), bioSetReg_x12,
        hShift 0x8fc 4 (by omega) (by omega) (by decide) (by decide)])
  -- Word 1: pop w1, assemble v1, call d12_e2 (k = 4*g + 1), srli x12, x6, 16
  let shE0 :=
    bioWriteWord32 cfg.cid sh0a (polyABase + BitVec.ofNat 32 (4 * (4 * g))) (dec12PairWord w0)
  let shIn1 := withFifoAndEvents shE0 (fifoWithWord cfg.fifoId w1) shE0.eventBits
  have hPop1 := coreIoExec_fifoPop_addi_at hok (0x900 + cfg.tailOff) 4 (c := c0d) (sh := shIn1)
    rfl hntE0 hnpE0 himE0 (by decide) (by decide) (fifoWithWord_entries cfg.fifoId w1) hChkP1
  let c1a : BioCoreState :=
    { c0d with pc := BitVec.ofNat 32 (0x904 + cfg.tailOff), regs := c0d.regs.set .x6 w1 }
  let sh1a := { shIn1 with fifos := shIn1.fifos.set cfg.fifoId (shIn1.fifos.get cfg.fifoId).pop.2 }
  have hPop1' : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid c0d shIn1 clks c1a sh1a [.fifoPop cfg.fifoId w1]
        [BitVec.ofNat 32 (0x900 + cfg.tailOff)] := by
    intro clks hcl
    have h := hPop1 clks hcl
    rw [hEvenPc 0x900 (by omega) (by decide),
      hShift 0x900 4 (by omega) (by omega) (by decide) (by decide)] at h
    exact h
  obtain ⟨v1, hv1⟩ : ∃ v : BitVec 32, (w0 >>> 24) ||| (w1 <<< 8) = v := ⟨_, rfl⟩
  let c1b : BioCoreState :=
    { c1a with
      pc := BitVec.ofNat 32 (0x908 + cfg.tailOff),
      regs := { c1a.regs with X5 := w1 <<< 8 } }
  let c1c : BioCoreState :=
    { c1a with pc := BitVec.ofNat 32 (0x90c + cfg.tailOff),
               regs := { c1a.regs with X5 := w1 <<< 8, X12 := v1 } }
  let c1d : BioCoreState :=
    { c1a with pc := BitVec.ofNat 32 (0x8c4 + cfg.tailOff),
               regs := { c1a.regs with X1 := BitVec.ofNat 32 (0x910 + cfg.tailOff),
                                       X5 := w1 <<< 8, X12 := v1 } }
  have hB1Ev : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x904 + cfg.tailOff, .SLLI .x5 .x6 8, 4),
       (0x908 + cfg.tailOff, .OR .x12 .x12 .x5, 4),
       (0x90c + cfg.tailOff, .JAL .x1 (.int64 (-72)), 4)] c1a sh1a = some (c1d, sh1a) :=
    evalBioBlockSafe_cons (c₁ := c1b) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x6, show c1a.regs.X6 = w1 from rfl, ite_eq_left (by omega : 8 < 32),
        bioSetReg_x5, show c1a.pc = BitVec.ofNat 32 (0x904 + cfg.tailOff) from rfl,
        hShift 0x904 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c1b, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c1c) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x5, show c1b.regs.X12 = w0 >>> 24 from rfl,
        show c1b.regs.X5 = w1 <<< 8 from rfl, hv1, bioSetReg_x12,
        show c1b.pc = BitVec.ofNat 32 (0x908 + cfg.tailOff) from rfl,
        hShift 0x908 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c1b, c1c, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c1d) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub : (BitVec.ofNat 32 (0x90c + cfg.tailOff) + (-72 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x8c4 + cfg.tailOff) :=
        bv32_shift_pc_sub 0x90c cfg.tailOff 72 (by omega) (by decide) hte (by decide) (by omega)
      rw [show c1c.pc = BitVec.ofNat 32 (0x90c + cfg.tailOff) from rfl,
        hShift 0x90c 4 (by omega) (by omega) (by decide) (by decide), hSub, bioSetReg_x1]
      dsimp only [c1c, c1d, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have him1a : ImemMatchesImage (sh1a.imems.get cfg.cid) cfg.img := himE0
  have hpa1a : readBioWords cfg.cid sh1a polyABase 128 = polyA.set (4 * g) (dec12PairWord w0) :=
    (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpaE0
  have hvb1a : readBioWords cfg.cid sh1a vecBufBase 128 = vecBuf :=
    (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvbE0
  have hsp1a : bioReadWord32 cfg.cid sh1a spInit = bioReadWord32 cfg.cid sh₀ spInit := by
    rw [bioReadWord32_local_lt cfg.cid sh1a spInit (by decide)]
    rw [show sh1a.imems.get cfg.cid = shE0.imems.get cfg.cid from rfl]
    rw [← bioReadWord32_local_lt cfg.cid shE0 spInit (by decide)]
    exact hspE0.trans hsp0a
  have ⟨hB1, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c1a) (sh₀ := sh1a) hntE0 hnpE0 him1a hChkB1 hB1Ev
  obtain ⟨cE1, hE1, hpcE1, hntE1, hnpE1, hx2E1, hx3E1, hx4E1, hx6E1, hx8E1, hx9E1,
    hx10E1, hx11E1, hx15E1, hx26E1, himE1, hspE1, hpaE1, hvbE1⟩ :=
    d12_e2_exec hok (k := 4 * g + 1) (by omega) hoffLt (c₀ := c1d) (sh₀ := sh1a) rfl hntE0 hnpE0
      hx2E0 hx3E0 hx10E0 hx15E0 him1a (by simp [hpaL]) hpa1a hvb1a hChkE2
  have hpcE1' : cE1.pc = BitVec.ofNat 32 (0x910 + cfg.tailOff) := by
    dsimp only [c1d] at hpcE1
    rw [hEvenPc 0x910 (by omega) (by decide)] at hpcE1
    exact hpcE1
  let c1e : BioCoreState :=
    { cE1 with pc := BitVec.ofNat 32 (0x914 + cfg.tailOff), regs := cE1.regs.set .x12 (w1 >>> 16) }
  have hS1 := coreIoExec_pureStep_at hok (0x910 + cfg.tailOff) _ 4 (c := cE1) (c' := c1e)
    hpcE1' hntE1 hnpE1 himE1 hChkS1 (by
      dsimp only [evalBioOp]
      rw [hpcE1', bioGetReg_x6, hx6E1, show c1d.regs.X6 = w1 from rfl,
        ite_eq_left (by omega : 16 < 32), bioSetReg_x12,
        hShift 0x910 4 (by omega) (by omega) (by decide) (by decide)])
  -- Word 2: pop w2, assemble v2, call d12_e2 (k = 4*g + 2), srli x12, x6, 8, call d12_e2 (k = 4*g +
  -- 3), bne
  let shE1 :=
    bioWriteWord32 cfg.cid sh1a (polyABase + BitVec.ofNat 32 (4 * (4 * g + 1))) (dec12PairWord v1)
  let shIn2 := withFifoAndEvents shE1 (fifoWithWord cfg.fifoId w2) shE1.eventBits
  have hPop2 := coreIoExec_fifoPop_addi_at hok (0x914 + cfg.tailOff) 4 (c := c1e) (sh := shIn2)
    rfl hntE1 hnpE1 himE1 (by decide) (by decide) (fifoWithWord_entries cfg.fifoId w2) hChkP2
  let c2a : BioCoreState :=
    { c1e with pc := BitVec.ofNat 32 (0x918 + cfg.tailOff), regs := c1e.regs.set .x6 w2 }
  let sh2a := { shIn2 with fifos := shIn2.fifos.set cfg.fifoId (shIn2.fifos.get cfg.fifoId).pop.2 }
  have hPop2' : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid c1e shIn2 clks c2a sh2a [.fifoPop cfg.fifoId w2]
        [BitVec.ofNat 32 (0x914 + cfg.tailOff)] := by
    intro clks hcl
    have h := hPop2 clks hcl
    rw [hEvenPc 0x914 (by omega) (by decide),
      hShift 0x914 4 (by omega) (by omega) (by decide) (by decide)] at h
    exact h
  obtain ⟨v2, hv2⟩ : ∃ v : BitVec 32, (w1 >>> 16) ||| (w2 <<< 16) = v := ⟨_, rfl⟩
  let c2b : BioCoreState :=
    { c2a with
      pc := BitVec.ofNat 32 (0x91c + cfg.tailOff),
      regs := { c2a.regs with X5 := w2 <<< 16 } }
  let c2c : BioCoreState :=
    { c2a with pc := BitVec.ofNat 32 (0x920 + cfg.tailOff),
               regs := { c2a.regs with X5 := w2 <<< 16, X12 := v2 } }
  let c2d : BioCoreState :=
    { c2a with pc := BitVec.ofNat 32 (0x8c4 + cfg.tailOff),
               regs := { c2a.regs with X1 := BitVec.ofNat 32 (0x924 + cfg.tailOff),
                                       X5 := w2 <<< 16, X12 := v2 } }
  have hB2Ev : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x918 + cfg.tailOff, .SLLI .x5 .x6 16, 4),
       (0x91c + cfg.tailOff, .OR .x12 .x12 .x5, 4),
       (0x920 + cfg.tailOff, .JAL .x1 (.int64 (-92)), 4)] c2a sh2a = some (c2d, sh2a) :=
    evalBioBlockSafe_cons (c₁ := c2b) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x6, show c2a.regs.X6 = w2 from rfl, ite_eq_left (by omega : 16 < 32),
        bioSetReg_x5, show c2a.pc = BitVec.ofNat 32 (0x918 + cfg.tailOff) from rfl,
        hShift 0x918 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c2b, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c2c) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x5, show c2b.regs.X12 = w1 >>> 16 from rfl,
        show c2b.regs.X5 = w2 <<< 16 from rfl, hv2, bioSetReg_x12,
        show c2b.pc = BitVec.ofNat 32 (0x91c + cfg.tailOff) from rfl,
        hShift 0x91c 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c2b, c2c, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c2d) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub : (BitVec.ofNat 32 (0x920 + cfg.tailOff) + (-92 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x8c4 + cfg.tailOff) :=
        bv32_shift_pc_sub 0x920 cfg.tailOff 92 (by omega) (by decide) hte (by decide) (by omega)
      rw [show c2c.pc = BitVec.ofNat 32 (0x920 + cfg.tailOff) from rfl,
        hShift 0x920 4 (by omega) (by omega) (by decide) (by decide), hSub, bioSetReg_x1]
      dsimp only [c2c, c2d, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have him2a : ImemMatchesImage (sh2a.imems.get cfg.cid) cfg.img := himE1
  have hpa2a : readBioWords cfg.cid sh2a polyABase 128 =
      (polyA.set (4 * g) (dec12PairWord w0)).set (4 * g + 1) (dec12PairWord v1) :=
    (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpaE1
  have hvb2a : readBioWords cfg.cid sh2a vecBufBase 128 = vecBuf :=
    (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvbE1
  have hsp2a : bioReadWord32 cfg.cid sh2a spInit = bioReadWord32 cfg.cid sh₀ spInit := by
    rw [bioReadWord32_local_lt cfg.cid sh2a spInit (by decide)]
    rw [show sh2a.imems.get cfg.cid = shE1.imems.get cfg.cid from rfl]
    rw [← bioReadWord32_local_lt cfg.cid shE1 spInit (by decide)]
    exact hspE1.trans hsp1a
  have ⟨hB2, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c2a) (sh₀ := sh2a) hntE1 hnpE1 him2a hChkB2 hB2Ev
  obtain ⟨cE2, hE2, hpcE2, hntE2, hnpE2, hx2E2, hx3E2, hx4E2, hx6E2, hx8E2, hx9E2,
    hx10E2, hx11E2, hx15E2, hx26E2, himE2, hspE2, hpaE2, hvbE2⟩ :=
    d12_e2_exec hok (k := 4 * g + 2) (by omega) hoffLt (c₀ := c2d) (sh₀ := sh2a) rfl hntE1 hnpE1
      hx2E1 hx3E1 hx10E1 hx15E1 him2a (by simp [hpaL]) hpa2a hvb2a hChkE2
  have hpcE2' : cE2.pc = BitVec.ofNat 32 (0x924 + cfg.tailOff) := by
    dsimp only [c2d] at hpcE2
    rw [hEvenPc 0x924 (by omega) (by decide)] at hpcE2
    exact hpcE2
  let c3a : BioCoreState :=
    { cE2 with
      pc := BitVec.ofNat 32 (0x928 + cfg.tailOff),
      regs := { cE2.regs with X12 := w2 >>> 8 } }
  let c3b : BioCoreState :=
    { cE2 with pc := BitVec.ofNat 32 (0x8c4 + cfg.tailOff),
               regs :=
                { cE2.regs with
                  X1 := BitVec.ofNat 32 (0x92c + cfg.tailOff),
                  X12 := w2 >>> 8 } }
  let shE2 :=
    bioWriteWord32 cfg.cid sh2a (polyABase + BitVec.ofNat 32 (4 * (4 * g + 2))) (dec12PairWord v2)
  have hB3Ev : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x924 + cfg.tailOff, .SRLI .x12 .x6 8, 4),
       (0x928 + cfg.tailOff, .JAL .x1 (.int64 (-100)), 4)] cE2 shE2 = some (c3b, shE2) :=
    evalBioBlockSafe_cons (c₁ := c3a) hpcE2' (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcE2', bioGetReg_x6, hx6E2, show c2d.regs.X6 = w2 from rfl,
        ite_eq_left (by omega : 8 < 32), bioSetReg_x12,
        hShift 0x924 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c3a, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c3b) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub : (BitVec.ofNat 32 (0x928 + cfg.tailOff) + (-100 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x8c4 + cfg.tailOff) :=
        bv32_shift_pc_sub 0x928 cfg.tailOff 100 (by omega) (by decide) hte (by decide) (by omega)
      rw [show c3a.pc = BitVec.ofNat 32 (0x928 + cfg.tailOff) from rfl,
        hShift 0x928 4 (by omega) (by omega) (by decide) (by decide), hSub, bioSetReg_x1]
      dsimp only [c3a, c3b, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hB3, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := cE2) (sh₀ := shE2) hntE2 hnpE2 himE2 hChkB3 hB3Ev
  obtain ⟨cE3, hE3, hpcE3, hntE3, hnpE3, hx2E3, hx3E3, hx4E3, _, hx8E3, hx9E3,
    hx10E3, hx11E3, hx15E3, hx26E3, himE3, hspE3, hpaE3, hvbE3⟩ :=
    d12_e2_exec hok (k := 4 * g + 3) (by omega) hoffLt (c₀ := c3b) (sh₀ := shE2) rfl hntE2 hnpE2
      hx2E2 hx3E2 hx10E2 hx15E2 himE2 (by simp [hpaL]) hpaE2 hvbE2 hChkE2
  have hpcE3' : cE3.pc = BitVec.ofNat 32 (0x92c + cfg.tailOff) := by
    dsimp only [c3b] at hpcE3
    rw [hEvenPc 0x92c (by omega) (by decide)] at hpcE3
    exact hpcE3
  have hx10Fin : cE3.regs.X10 = polyABase + BitVec.ofNat 32 (16 * (g + 1)) := by
    simpa [show 4 * (4 * g + 3 + 1) = 16 * (g + 1) by omega] using hx10E3
  have hBneG : (polyABase + BitVec.ofNat 32 (16 * (g + 1)) != vecBufBase) =
    decide (g + 1 < 32) := by
    by_cases hlt : g + 1 < 32
    · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    · have hg31 : g = 31 := by omega
      subst hg31; decide
  let nextPc := BitVec.ofNat 32 (if g + 1 < 32 then 0x8f4 + cfg.tailOff else 0x930 + cfg.tailOff)
  let c₁ : BioCoreState := { cE3 with pc := nextPc }
  have hBr := coreIoExec_pureStep_at hok (0x92c + cfg.tailOff) _ 4 (c := cE3) (c' := c₁)
    hpcE3' hntE3 hnpE3 himE3 hChkBr (by
      dsimp only [evalBioOp]
      rw [hpcE3', bioGetReg_x10, bioGetReg_x11, hx10Fin,
        show cE3.regs.X11 = vecBufBase from by
          rw [hx11E3, show c3b.regs.X11 = cE2.regs.X11 from rfl, hx11E2,
            show c2d.regs.X11 = cE1.regs.X11 from rfl, hx11E1,
            show c1d.regs.X11 = cE0.regs.X11 from rfl, hx11E0,
            show c0c.regs.X11 = c₀.regs.X11 from rfl, hx11], hBneG]
      by_cases hlt : g + 1 < 32
      · have hBack : (BitVec.ofNat 32 (0x92c + cfg.tailOff) +
          (-56 : Int64).toBitVec.setWidth 32) &&&
            ~~~1#32 = BitVec.ofNat 32 (0x8f4 + cfg.tailOff) :=
          bv32_shift_pc_sub 0x92c cfg.tailOff 56 (by omega) (by decide) hte (by decide) (by omega)
        simp only [c₁, nextPc, hlt, decide_true, ↓reduceIte, hBack]; rfl
      · simp only [c₁, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
          hShift 0x92c 4 (by omega) (by omega) (by decide) (by decide)])
  have hSeg0 := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hPop0' hB0) hE0) hS0
  have hSeg1 := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hPop1' hB1) hE1) hS1
  have hSeg2 :=
    coreIoExec_seq
      (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hPop2' hB2) hE2) hB3) hE3) hBr
  let shE3 := bioWriteWord32 cfg.cid shE2 (polyABase + BitVec.ofNat 32 (4 * (4 * g + 3)))
    (dec12PairWord (w2 >>> 8))
  have hStream : CoreStreamExec cfg.cid c₀ sh₀
      [BioIoOp.fifoPop cfg.fifoId w0, BioIoOp.fifoPop cfg.fifoId w1, BioIoOp.fifoPop cfg.fifoId w2]
      c₁ shE3 := by
    have s0 : CoreStreamExec cfg.cid c₀ sh₀ [BioIoOp.fifoPop cfg.fifoId w0] c0d shE0 :=
      CoreStreamExec.env (sh₀' := shIn0) rfl rfl (CoreStreamExec.of_coreIoExec (fun clks hcl => by
        have h := hSeg0 clks hcl
        rw [List.append_nil, List.append_nil, List.append_nil] at h; exact h))
    have s1 : CoreStreamExec cfg.cid c0d shE0 [BioIoOp.fifoPop cfg.fifoId w1] c1e shE1 :=
      CoreStreamExec.env (sh₀' := shIn1) rfl rfl (CoreStreamExec.of_coreIoExec (fun clks hcl => by
        have h := hSeg1 clks hcl
        rw [List.append_nil, List.append_nil, List.append_nil] at h; exact h))
    have s2 : CoreStreamExec cfg.cid c1e shE1 [BioIoOp.fifoPop cfg.fifoId w2] c₁ shE3 :=
      CoreStreamExec.env (sh₀' := shIn2) rfl rfl (CoreStreamExec.of_coreIoExec (fun clks hcl => by
        have h := hSeg2 clks hcl
        rw [List.append_nil, List.append_nil, List.append_nil, List.append_nil,
          List.append_nil] at h
        exact h))
    exact (s0.trans s1).trans s2
  have hx26Fin : c₁.gpioMask = dec12GroupMask acc w0 w1 w2 := by
    show cE3.gpioMask = _
    rw [hx26E3, show c3b.gpioMask = cE2.gpioMask from rfl, hx26E2,
      show c2d.gpioMask = cE1.gpioMask from rfl, hx26E1,
      show c1d.gpioMask = cE0.gpioMask from rfl, hx26E0,
      show c0c.gpioMask = c₀.gpioMask from rfl, hx26]
    simp only [c3b, c2d, c1d, c0c, dec12GroupMask, dec12GroupVals, dec12PairMask, ← hv1, ← hv2]
  have hx4Fin : c₁.regs.X4 = mlkemQInv32Bv := by
    show cE3.regs.X4 = _; rw [hx4E3, show c3b.regs.X4 = cE2.regs.X4 from rfl, hx4E2,
      show c2d.regs.X4 = cE1.regs.X4 from rfl, hx4E1, show c1d.regs.X4 = cE0.regs.X4 from rfl,
      hx4E0]; exact hx4
  have hx8Fin : c₁.regs.X8 = cfg.roBase := by
    show cE3.regs.X8 = _; rw [hx8E3, show c3b.regs.X8 = cE2.regs.X8 from rfl, hx8E2,
      show c2d.regs.X8 = cE1.regs.X8 from rfl, hx8E1, show c1d.regs.X8 = cE0.regs.X8 from rfl,
      hx8E0]; exact hx8
  have hx9Fin : c₁.regs.X9 = mlkemMask16Bv := by
    show cE3.regs.X9 = _; rw [hx9E3, show c3b.regs.X9 = cE2.regs.X9 from rfl, hx9E2,
      show c2d.regs.X9 = cE1.regs.X9 from rfl, hx9E1, show c1d.regs.X9 = cE0.regs.X9 from rfl,
      hx9E0]; exact hx9
  have hx11Fin : c₁.regs.X11 = vecBufBase := by
    show cE3.regs.X11 = _; rw [hx11E3, show c3b.regs.X11 = cE2.regs.X11 from rfl, hx11E2,
      show c2d.regs.X11 = cE1.regs.X11 from rfl, hx11E1, show c1d.regs.X11 = cE0.regs.X11 from rfl,
      hx11E0]; exact hx11
  refine ⟨c₁, shE3, hStream, rfl, hntE3, hnpE3, hx2E3, hx3E3, hx4Fin, hx8Fin, hx9Fin,
    hx10Fin, hx11Fin, hx15E3, hx26Fin, himE3, hspE3.trans (hspE2.trans hsp2a), ?_, hvbE3⟩
  rw [show readBioWords cfg.cid shE3 polyABase 128 =
      (((polyA.set (4 * g) (dec12PairWord w0)).set (4 * g + 1) (dec12PairWord v1)).set
        (4 * g + 2) (dec12PairWord v2)).set (4 * g + 3) (dec12PairWord (w2 >>> 8)) from hpaE3]
  simp only [dec12GroupVals, ← hv1, ← hv2]

/-- Unpack 96 words (32 groups of 3 words) into 256 × 12-bit coefficients. -/
def dec12All256 (words : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 32).flatMap fun g =>
    dec12Group8 (words.getD (3 * g) 0#32) (words.getD (3 * g + 1) 0#32) (words.getD (3 * g +
      2) 0#32)

/-- Unpack 96 words (32 groups of 3 words) into 128 packed SWAR words for `POLY_A`. -/
def dec12AllSwar (words : List (BitVec 32)) : List (BitVec 32) :=
  List.ofFn fun idx : Fin 128 =>
    let g := idx.val / 4
    let gs := dec12GroupSwar (words.getD (3 * g) 0#32) (words.getD (3 * g + 1) 0#32)
      (words.getD (3 * g + 2) 0#32)
    gs[idx.val % 4]'(by simp [gs, dec12GroupSwar, dec12GroupVals]; omega)

/-- Fold `dec12GroupMask` over groups `g .. 31`. -/
def dec12FoldMask (words : List (BitVec 32)) (g : Nat) (acc : BitVec 32) : BitVec 32 :=
  (List.range' g (32 - g)).foldl (fun a i =>
    dec12GroupMask a (words.getD (3 * i) 0#32) (words.getD (3 * i + 1) 0#32) (words.getD (3 * i +
      2) 0#32))
    acc

theorem dec12FoldMask_msb (words : List (BitVec 32)) (g : Nat) (hg : g ≤ 32) (acc : BitVec 32) :
    (dec12FoldMask words g acc).getLsbD 31 =
      (acc.getLsbD 31 &&
        ((List.range' g (32 - g)).flatMap fun i =>
          dec12Group8 (words.getD (3 * i) 0#32) (words.getD (3 * i + 1) 0#32)
            (words.getD (3 * i + 2) 0#32)).all (fun c => decide (c.toNat < mlkemQ))) := by
  induction hrem : 32 - g generalizing g acc with
  | zero =>
    simp [dec12FoldMask, hrem]
  | succ r ih =>
    have hlt : g < 32 := by omega
    have hr' : 32 - (g + 1) = r := by omega
    unfold dec12FoldMask
    rw [hrem, List.range'_succ, List.foldl_cons, List.flatMap_cons, List.all_append]
    have h1 := ih (g + 1) (by omega)
      (dec12GroupMask acc (words.getD (3 * g) 0#32) (words.getD (3 * g + 1) 0#32)
        (words.getD (3 * g + 2) 0#32)) hr'
    unfold dec12FoldMask at h1
    rw [hr'] at h1
    rw [h1, dec12GroupMask_msb, Bool.and_assoc]

/-- **Complete End-to-End FIPS 203 Canonical Range-Check Theorem for CMD 13 (`.L_cmd_dec12_check`)**
on BOTH Core 1 and Core 2: streams 96 words from the self FIFO, writes all 128 unpacked SWAR pairs
to `POLY_A`, pushes `errFlag = 0#32` iff every one of the 256 decoded 12-bit coefficients is
strictly `< 3329` (otherwise `1#32`), drains via `.L_wait_fifo_empty`, and returns to `.L_cmd_loop`
(`0x20`) with `MlKemCoreInv` preserved! -/
theorem cmd_dec12_check_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.tailOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x8c0 + cfg.tailOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hwL : words.length = 96) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkPro : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (d12ProOps cfg.tailOff) = true)
    (hChkE2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (d12E2Ops cfg.tailOff) = true)
    (hChkP0 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x8f4 + cfg.tailOff)
      (.ADDI .x6 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkB0 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x8f8 + cfg.tailOff, .ADD .x12 .x0 .x6, 2),
       (0x8fa + cfg.tailOff, .JAL .x1 (.int64 (-54)), 2)] = true)
    (hChkS0 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x8fc + cfg.tailOff)
      (.SRLI .x12 .x6 24) 4 = true)
    (hChkP1 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x900 + cfg.tailOff)
      (.ADDI .x6 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkB1 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x904 + cfg.tailOff, .SLLI .x5 .x6 8, 4),
       (0x908 + cfg.tailOff, .OR .x12 .x12 .x5, 4),
       (0x90c + cfg.tailOff, .JAL .x1 (.int64 (-72)), 4)] = true)
    (hChkS1 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x910 + cfg.tailOff)
      (.SRLI .x12 .x6 16) 4 = true)
    (hChkP2 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x914 + cfg.tailOff)
      (.ADDI .x6 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkB2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x918 + cfg.tailOff, .SLLI .x5 .x6 16, 4),
       (0x91c + cfg.tailOff, .OR .x12 .x12 .x5, 4),
       (0x920 + cfg.tailOff, .JAL .x1 (.int64 (-92)), 4)] = true)
    (hChkB3 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x924 + cfg.tailOff, .SRLI .x12 .x6 8, 4),
       (0x928 + cfg.tailOff, .JAL .x1 (.int64 (-100)), 4)] = true)
    (hChkBr : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x92c + cfg.tailOff)
      (.BNE .x10 .x11 (.int64 (-56))) 4 = true)
    (hChkEpi : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (d12EpiOps cfg.tailOff) = true)
    (hChkPush : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x938 + cfg.tailOff)
      (.ADDI (fifoReg cfg.fifoId) .x26 (.int64 0)) 4 = true)
    (hChkJWait : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x93c + cfg.tailOff)
      (.JAL .x0 (.int64 (-(Int64.ofNat (2288 + cfg.tailOff))))) 4 = true)
    (hChkW1 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes 0x4c (.LUI .x10 (.int64 cfg.waitImm))
      4 = true)
    (hChkW2 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes 0x50 (.ADDI .x27 .x10 (.int64 0)) 4 =
      true)
    (hChkW3 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes 0x54 (.ADD .x10 .x0 .x30) 2 = true)
    (hChkW4 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes 0x56 (.JAL .x0 (.int64 (-54))) 2 =
      true)
    (hWaitOk : (cfg.waitMask &&& 0xff000000#32) ≠ 0#32) :
    let valid := (dec12All256 words).all (fun c => decide (c.toNat < mlkemQ))
    let errFlag : BitVec 32 := if valid then 0#32 else 1#32
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀
        (words.map (.fifoPop cfg.fifoId) ++
          [.fifoPush cfg.fifoId errFlag, .evWait cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      (errFlag = 0#32 ↔ ∀ c ∈ dec12All256 words, c.toNat < mlkemQ) ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase (dec12AllSwar words) vecBuf := by
  dsimp only
  have hte := hok.tailOffEven
  have hShift : ∀ a sz, a < 0x950 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.tailOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.tailOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.tailOff sz h2 hte hs2 (by omega)
  have hEvenPc : ∀ a, a < 0x950 → a % 2 = 0 →
      BitVec.ofNat 32 (a + cfg.tailOff) &&& ~~~1#32 = BitVec.ofNat 32 (a + cfg.tailOff) := by
    intro a ha h2
    have h1 := bv32_nextPc_even (a + cfg.tailOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  -- Prologue: 0x8c0 -> 0x8e8..0x8f4 + tailOff
  let cP1 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x8e8 + cfg.tailOff) }
  let cP2 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x8ec + cfg.tailOff),
                                      regs := { c₀.regs with X15 := 0xfff#32 } }
  let cP3 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x8ee + cfg.tailOff),
                                      regs := { c₀.regs with X15 := 0xfff#32 },
                                      gpioMask := 0xffffffff#32 }
  let cP4 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x8f0 + cfg.tailOff),
                                      regs := { c₀.regs with X10 := polyABase, X15 := 0xfff#32 },
                                      gpioMask := 0xffffffff#32 }
  let cP : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x8f4 + cfg.tailOff),
                                     regs := { c₀.regs with X10 := polyABase, X11 := vecBufBase,
                                                            X15 := 0xfff#32 },
                                     gpioMask := 0xffffffff#32 }
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat (d12ProOps cfg.tailOff) c₀ sh₀ =
      some (cP, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cP1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
        bv32_shift_pc_add 0x8c0 cfg.tailOff 40 (by decide) hte (by decide) (by omega),
        bioSetReg_x0]) <|
    evalBioBlockSafe_cons (c₁ := cP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x9, show cP1.regs.X9 = mlkemMask16Bv from hx9,
        ite_eq_left (by omega : 4 < 32), show mlkemMask16Bv >>> 4 = 0xfff#32 by decide,
        bioSetReg_x15, show cP1.pc = BitVec.ofNat 32 (0x8e8 + cfg.tailOff) from rfl,
        hShift 0x8e8 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, cP2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, int64_neg1_sw32,
        BitVec.zero_add, bioSetReg_x26,
        show cP2.pc = BitVec.ofNat 32 (0x8ec + cfg.tailOff) from rfl,
        hShift 0x8ec 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cP3.regs.X2 = spInit from hx2,
        show spInit + (64 : Int64).toBitVec.setWidth 32 = polyABase by decide, bioSetReg_x10,
        show cP3.pc = BitVec.ofNat 32 (0x8ee + cfg.tailOff) from rfl,
        hShift 0x8ee 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP3, cP4, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cP4.regs.X10 = polyABase from rfl,
        show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x11,
        show cP4.pc = BitVec.ofNat 32 (0x8f0 + cfg.tailOff) from rfl,
        hShift 0x8f0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP4, cP, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPro, _, _, _⟩ := coreIoExec_bioBlock hok (d12ProOps cfg.tailOff) hnt hnp him hChkPro hProEv
  -- 32-group loop induction
  have hLoopAll : ∀ (g : Nat) (hg : g ≤ 32) (cG : BioCoreState) (shG : BioSharedState)
      (acc : BitVec 32) (curPA : List (BitVec 32)),
      cG.pc = BitVec.ofNat 32 (0x8f4 + cfg.tailOff) →
      cG.trapped = false → cG.pendingWb = none →
      cG.regs.X2 = spInit → cG.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cG.regs.X4 = mlkemQInv32Bv → cG.regs.X8 = cfg.roBase → cG.regs.X9 = mlkemMask16Bv →
      cG.regs.X10 = polyABase + BitVec.ofNat 32 (16 * g) →
      cG.regs.X11 = vecBufBase → cG.regs.X15 = 0xfff#32 → cG.gpioMask = acc →
      ImemMatchesImage (shG.imems.get cfg.cid) cfg.img →
      curPA.length = 128 →
      readBioWords cfg.cid shG polyABase 128 = curPA →
      readBioWords cfg.cid shG vecBufBase 128 = vecBuf →
      ∃ (cL : BioCoreState) (shL : BioSharedState),
        CoreStreamExec cfg.cid cG shG ((words.drop (3 * g)).map (.fifoPop cfg.fifoId)) cL shL ∧
        (g < 32 → cL.pc = BitVec.ofNat 32 (0x930 + cfg.tailOff)) ∧
        cL.trapped = false ∧ cL.pendingWb = none ∧
        cL.regs.X2 = spInit ∧ cL.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        cL.regs.X4 = mlkemQInv32Bv ∧ cL.regs.X8 = cfg.roBase ∧ cL.regs.X9 = mlkemMask16Bv ∧
        cL.gpioMask = dec12FoldMask words g acc ∧
        ImemMatchesImage (shL.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid shL spInit = bioReadWord32 cfg.cid shG spInit ∧
        readBioWords cfg.cid shL polyABase 128 =
          curPA.take (4 * g) ++ (dec12AllSwar words).drop (4 * g) ∧
        readBioWords cfg.cid shL vecBufBase 128 = vecBuf := by
    intro g hg
    induction hrem : 32 - g generalizing g with
    | zero =>
      intro cG shG acc curPA hpcG hntG hnpG hx2G hx3G hx4G hx8G hx9G _ _ _ hx26G himG hcurL hpaG
        hvbG
      have hg32 : g = 32 := by omega
      subst hg32
      have hSwarL : (dec12AllSwar words).length = 128 := List.length_ofFn
      refine ⟨cG, shG, by
          rw [List.drop_of_length_le (by omega : words.length ≤ 96), List.map_nil]
          exact .refl _ _,
        fun h => absurd h (by omega), hntG, hnpG, hx2G, hx3G, hx4G, hx8G, hx9G,
        by simpa [dec12FoldMask] using hx26G, himG, rfl, ?_, hvbG⟩
      rw [hpaG, List.take_of_length_le (by omega : curPA.length ≤ 4 * 32),
        List.drop_of_length_le (by omega : (dec12AllSwar words).length ≤ 4 * 32), List.append_nil]
    | succ r ih =>
      intro cG shG acc curPA hpcG hntG hnpG hx2G hx3G hx4G hx8G hx9G hx10G hx11G hx15G hx26G
        himG hcurL hpaG hvbG
      have hgLt : g < 32 := by omega
      let w0 := words.getD (3 * g) 0#32
      let w1 := words.getD (3 * g + 1) 0#32
      let w2 := words.getD (3 * g + 2) 0#32
      have hw0 : words[3 * g]'(by omega) = w0 := by
        dsimp only [w0]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hw1 : words[3 * g + 1]'(by omega) = w1 := by
        dsimp only [w1]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hw2 : words[3 * g + 2]'(by omega) = w2 := by
        dsimp only [w2]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hDrop3 : (words.drop (3 * g)).map (BioIoOp.fifoPop cfg.fifoId) =
          [BioIoOp.fifoPop cfg.fifoId w0, BioIoOp.fifoPop cfg.fifoId w1,
            BioIoOp.fifoPop cfg.fifoId w2] ++
          (words.drop (3 * (g + 1))).map (BioIoOp.fifoPop cfg.fifoId) := by
        rw [List.drop_eq_getElem_cons (by omega : 3 * g < words.length),
          List.drop_eq_getElem_cons (by omega : 3 * g + 1 < words.length),
          List.drop_eq_getElem_cons (by omega : 3 * g + 2 < words.length)]
        simp [hw0, hw1, hw2, show 3 * g + 2 + 1 = 3 * (g + 1) by omega]
      obtain ⟨cM, shM, hGrp, hpcM, hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M,
        hx10M, hx11M, hx15M, hx26M, himM, hspM, hpaM, hvbM⟩ :=
        d12_group_stream hok hgLt hoffLt (w0 := w0) (w1 := w1) (w2 := w2) hpcG hntG hnpG
          hx2G hx3G hx4G hx8G hx9G hx10G hx11G hx15G
          hx26G himG hcurL hpaG hvbG hChkE2 hChkP0 hChkB0 hChkS0 hChkP1 hChkB1 hChkS1 hChkP2
          hChkB2 hChkB3 hChkBr
      have hSwarL : (dec12AllSwar words).length = 128 := List.length_ofFn
      have hSwarAt : ∀ j : Nat, (hj : j < 4) →
          (dec12AllSwar words)[4 * g + j]'(by rw [hSwarL]; omega) =
          (dec12GroupSwar w0 w1 w2)[j]'(by simp [dec12GroupSwar, dec12GroupVals]; omega) := by
        intro j hj
        simp only [dec12AllSwar, List.getElem_ofFn, show (4 * g + j) / 4 = g by omega,
          show (4 * g + j) % 4 = j by omega, w0, w1, w2]
      have hFoldStep : dec12FoldMask words g acc =
        dec12FoldMask words (g + 1) (dec12GroupMask acc w0 w1 w2) := by
        unfold dec12FoldMask
        rw [show 32 - g = (32 - (g + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]
      cases r with
      | zero =>
        have hg31 : g = 31 := by omega
        subst hg31
        refine ⟨cM, shM, ?_, fun _ => by simpa using hpcM, hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M,
          by rw [hFoldStep]; simpa [dec12FoldMask] using hx26M, himM, hspM, ?_, hvbM⟩
        · rw [hDrop3, List.drop_of_length_le (by omega : words.length ≤ 96), List.map_nil,
            List.append_nil]
          exact hGrp
        · rw [hpaM]
          apply List.ext_getElem (by simp [hcurL, hSwarL])
          intro i hi _
          simp only [List.length_set, hcurL] at hi
          by_cases hlt : i < 124
          · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
              List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
              List.getElem_append_left (by simp [hcurL]; omega), List.getElem_take]
          · rw [List.getElem_append_right (by simp [hcurL]; omega), List.getElem_drop]
            have hj : i - 124 < 4 := by omega
            have hIdx : 4 * 31 + (i - (curPA.take (4 * 31)).length) = 4 * 31 + (i - 124) := by
              simp only [List.length_take, hcurL]; omega
            simp only [hIdx, hSwarAt (i - 124) hj]
            obtain rfl | rfl | rfl | rfl : i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 := by omega
            · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_set_ne (by omega), List.getElem_set_self]; rfl
            · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_set_self]; rfl
            · rw [List.getElem_set_ne (by omega), List.getElem_set_self]; rfl
            · rw [List.getElem_set_self]; rfl
      | succ r' =>
        have hg1Lt : g + 1 < 32 := by omega
        obtain ⟨cL, shL, hRest, hpcL, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L, hx26L,
          himL, hspL, hpaL', hvbL'⟩ :=
          ih (g + 1) (by omega) (by omega) cM shM (dec12GroupMask acc w0 w1 w2) _
            (by simpa [hg1Lt] using hpcM) hntM hnpM hx2M hx3M hx4M hx8M hx9M hx10M hx11M hx15M
            hx26M himM (by simp [hcurL]) hpaM hvbM
        refine ⟨cL, shL, by rw [hDrop3]; exact hGrp.trans hRest, fun _ => hpcL hg1Lt,
          hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L, by rw [hFoldStep]; exact hx26L,
          himL, hspL.trans hspM, ?_, hvbL'⟩
        rw [hpaL']
        apply List.ext_getElem (by simp [hcurL, hSwarL]; omega)
        intro i hi _
        simp only [List.length_append, List.length_take, List.length_drop, List.length_set,
          hcurL, hSwarL] at hi
        by_cases hlt : i < 4 * g
        · rw [List.getElem_append_left (by simp [hcurL]; omega), List.getElem_take,
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_append_left (by simp [hcurL]; omega), List.getElem_take]
        · by_cases hlt2 : i < 4 * (g + 1)
          · rw [List.getElem_append_left (by simp [hcurL]; omega), List.getElem_take,
              List.getElem_append_right (by simp [hcurL]; omega), List.getElem_drop]
            have hj : i - 4 * g < 4 := by omega
            have hIdx : 4 * g + (i - (curPA.take (4 * g)).length) = 4 * g + (i - 4 * g) := by
              simp only [List.length_take, hcurL]; omega
            simp only [hIdx, hSwarAt (i - 4 * g) hj]
            obtain rfl | rfl | rfl | rfl : i = 4 * g ∨ i = 4 * g + 1 ∨ i = 4 * g + 2 ∨ i = 4 * g +
              3 := by
              omega
            · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_set_ne (by omega), List.getElem_set_self]
              simp only [Nat.sub_self]; rfl
            · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_set_self]
              simp only [Nat.add_sub_cancel_left]; rfl
            · rw [List.getElem_set_ne (by omega), List.getElem_set_self]
              simp only [Nat.add_sub_cancel_left]; rfl
            · rw [List.getElem_set_self]
              simp only [Nat.add_sub_cancel_left]; rfl
          · rw [List.getElem_append_right (by simp [hcurL]; omega), List.getElem_drop,
              List.getElem_append_right (by simp [hcurL]; omega), List.getElem_drop]
            congr 1; simp [hcurL]; omega
  obtain ⟨cL, shL, hLoop, hpcL, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L, hx26L,
    himL, hspL, hpaL', hvbL'⟩ :=
    hLoopAll 0 (by omega) cP sh₀ 0xffffffff#32 polyA rfl hnt hnp hx2 hx3 hx4 hx8 hx9
      (by simp [cP]) rfl rfl rfl him hpaL hpa hvb
  have hpc930 : cL.pc = BitVec.ofNat 32 (0x930 + cfg.tailOff) := hpcL (by omega)
  have hMsb : (dec12FoldMask words 0 0xffffffff#32).getLsbD 31 =
      (dec12All256 words).all (fun c => decide (c.toNat < mlkemQ)) := by
    have h := dec12FoldMask_msb words 0 (by omega) 0xffffffff#32
    rw [show (0xffffffff#32 : BitVec 32).getLsbD 31 = true by decide, Bool.true_and,
      Nat.sub_zero, ← List.range_eq_range'] at h
    exact h
  let valid := (dec12All256 words).all (fun c => decide (c.toNat < mlkemQ))
  let errFlag : BitVec 32 := if valid then 0#32 else 1#32
  have hErrEq : (dec12FoldMask words 0 0xffffffff#32 >>> 31) ^^^ 1#32 = errFlag := by
    rw [dec12_errFlag_eq, hMsb]
  -- Epilogue: srli x26, x26, 31; xori x26, x26, 1; push x26; j .L_wait_fifo_empty
  let cE1 : BioCoreState :=
    { cL with pc := BitVec.ofNat 32 (0x934 + cfg.tailOff),
              gpioMask := dec12FoldMask words 0 0xffffffff#32 >>> 31 }
  let cE2 : BioCoreState :=
    { cL with pc := BitVec.ofNat 32 (0x938 + cfg.tailOff), gpioMask := errFlag }
  have hEpiEv : evalBioBlockSafe cfg.cid spInit.toNat (d12EpiOps cfg.tailOff) cL shL =
      some (cE2, shL) :=
    evalBioBlockSafe_cons (c₁ := cE1) hpc930 (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc930, bioGetReg_x26, hx26L, ite_eq_left (by omega : 31 < 32), bioSetReg_x26,
        hShift 0x930 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cE2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x26, show cE1.gpioMask = dec12FoldMask words 0 0xffffffff#32 >>> 31 from rfl,
        show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl, hErrEq, bioSetReg_x26,
        show cE1.pc = BitVec.ofNat 32 (0x934 + cfg.tailOff) from rfl,
        hShift 0x934 4 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hEpi, _, _, _⟩ := coreIoExec_bioBlock hok (d12EpiOps cfg.tailOff) (c₀ := cL) (sh₀ := shL)
    hntL hnpL himL hChkEpi hEpiEv
  let shPushIn := withFifoAndEvents shL emptyFifos shL.eventBits
  have hPush :=
    coreIoExec_fifoPush_scratch_at hok (0x938 + cfg.tailOff) 4 (c := cE2) (sh := shPushIn)
    rfl hntL hnpL himL (.inl rfl) (emptyFifos_writable cfg.fifoId) hChkPush
  let cPsh : BioCoreState := { cE2 with pc := BitVec.ofNat 32 (0x93c + cfg.tailOff) }
  let shPsh := { shPushIn with
    fifos := shPushIn.fifos.set cfg.fifoId ((shPushIn.fifos.get cfg.fifoId).push errFlag) }
  have hPush' : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid cE2 shPushIn clks cPsh shPsh [.fifoPush cfg.fifoId errFlag]
        [BitVec.ofNat 32 (0x938 + cfg.tailOff)] := by
    intro clks hcl
    have h := hPush clks hcl
    rw [ite_eq_left (by rfl), show cE2.gpioMask = errFlag from rfl,
      hEvenPc 0x938 (by omega) (by decide),
      hShift 0x938 4 (by omega) (by omega) (by decide) (by decide)] at h
    exact h
  let cW0 : BioCoreState := { cPsh with pc := 0x4c#32 }
  have hJWait := coreIoExec_pureStep_at hok (0x93c + cfg.tailOff) _ 4 (c := cPsh) (sh := shPsh)
    (c' := cW0) rfl hntL hnpL himL hChkJWait (by
      dsimp only [evalBioOp]
      have hSub := bv32_pc_sub_imm (0x93c + cfg.tailOff) (2288 + cfg.tailOff)
        (by omega) (by omega) (by omega) (by omega)
      rw [show 0x93c + cfg.tailOff - (2288 + cfg.tailOff) = 0x4c by omega] at hSub
      rw [show cPsh.pc = BitVec.ofNat 32 (0x93c + cfg.tailOff) from rfl, hSub, bioSetReg_x0])
  -- Drain via .L_wait_fifo_empty with empty-FIFO event status 0xff000000#32
  let shWait : BioSharedState :=
    { shPsh with fifos := emptyFifos, eventBits := 0#24, fifoEvents := { eqMask := 0xff#8 } }
  have hAgg : shWait.aggregatedEvents = 0xff000000#32 := by
    change evalFifoEventBits emptyFifos { eqMask := 0xff#8 } ++ 0#24 = 0xff000000#32
    decide
  have hReady : (cfg.waitMask &&& shWait.aggregatedEvents) ≠ 0#32 := by
    rw [hAgg]; exact hWaitOk
  obtain ⟨c₁, hWait, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx81, hx91⟩ :=
    wait_fifo_empty_exec hok (c₀ := cW0) (sh₀ := shWait) rfl hntL hnpL himL hReady
      hChkW1 hChkW2 hChkW3 hChkW4
  rw [hAgg] at hWait
  have hFull : CoreStreamExec cfg.cid c₀ sh₀
      (words.map (.fifoPop cfg.fifoId) ++
        [.fifoPush cfg.fifoId errFlag, .evWait cfg.waitMask 0xff000000#32]) c₁ shWait := by
    have sPro : CoreStreamExec cfg.cid c₀ sh₀ [] cP sh₀ := CoreStreamExec.of_coreIoExec hPro
    have sEpi : CoreStreamExec cfg.cid cL shL [] cE2 shL := CoreStreamExec.of_coreIoExec hEpi
    have sPush : CoreStreamExec cfg.cid cE2 shL [.fifoPush cfg.fifoId errFlag] cW0 shPsh :=
      CoreStreamExec.env (sh₀' := shPushIn) rfl rfl
        (CoreStreamExec.of_coreIoExec (fun clks hcl => by
          have h := coreIoExec_seq hPush' hJWait clks hcl
          rw [List.append_nil] at h; exact h))
    have sWait : CoreStreamExec cfg.cid cW0 shPsh [.evWait cfg.waitMask 0xff000000#32] c₁ shWait :=
      CoreStreamExec.env (sh₀' := shWait) rfl rfl (CoreStreamExec.of_coreIoExec hWait)
    have sAll := ((sPro.trans hLoop).trans (sEpi.trans sPush)).trans sWait
    rw [List.nil_append, List.drop_zero, List.nil_append, List.append_assoc] at sAll
    exact sAll
  have hIff : errFlag = 0#32 ↔ ∀ c ∈ dec12All256 words, c.toNat < mlkemQ := by
    dsimp only [errFlag, valid]
    by_cases hv : (dec12All256 words).all (fun c => decide (c.toNat < mlkemQ)) = true
    · simp only [hv, ↓reduceIte]
      exact ⟨fun _ c hc => of_decide_eq_true (List.all_eq_true.mp hv c hc), fun _ => trivial⟩
    · simp only [hv]
      exact ⟨fun h => absurd h (by decide),
        fun hall => absurd (List.all_eq_true.mpr (fun c hc => decide_eq_true (hall c hc))) hv⟩
  have hSwarL : (dec12AllSwar words).length = 128 := List.length_ofFn
  have hsp1 : bioReadWord32 cfg.cid shWait spInit = BitVec.ofNat 32 phase := by
    rw [bioReadWord32_local_lt cfg.cid shWait spInit (by decide)]
    rw [show shWait.imems.get cfg.cid = shL.imems.get cfg.cid from rfl]
    rw [← bioReadWord32_local_lt cfg.cid shL spInit (by decide)]
    exact hspL.trans hsp
  have hpa1 : readBioWords cfg.cid shWait polyABase 128 = dec12AllSwar words := by
    have hEq : readBioWords cfg.cid shWait polyABase 128 =
      readBioWords cfg.cid shL polyABase 128 := by
      apply List.ext_getElem (by simp [readBioWords_length])
      intro i hi _
      rw [readBioWords_length] at hi
      rw [readBioWords_getElem cfg.cid shWait polyABase hi,
        readBioWords_getElem cfg.cid shL polyABase hi]
      have hbi : (polyABase + BitVec.ofNat 32 (4 * i)).toNat < 0x1000 := by
        simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [bioReadWord32_local_lt cfg.cid shWait _ hbi, bioReadWord32_local_lt cfg.cid shL _ hbi]
      rfl
    simpa [hEq] using hpaL'
  have hvb1 : readBioWords cfg.cid shWait vecBufBase 128 = vecBuf := by
    have hEq : readBioWords cfg.cid shWait vecBufBase 128 =
      readBioWords cfg.cid shL vecBufBase 128 := by
      apply List.ext_getElem (by simp [readBioWords_length])
      intro i hi _
      rw [readBioWords_length] at hi
      rw [readBioWords_getElem cfg.cid shWait vecBufBase hi,
        readBioWords_getElem cfg.cid shL vecBufBase hi]
      have hbi : (vecBufBase + BitVec.ofNat 32 (4 * i)).toNat < 0x1000 := by
        simp [vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [bioReadWord32_local_lt cfg.cid shWait _ hbi, bioReadWord32_local_lt cfg.cid shL _ hbi]
      rfl
    exact hEq.trans hvbL'
  exact ⟨c₁, shWait, hFull, hIff, hpc1, hnt1, hnp1, hx21.trans hx2L, hx31.trans hx3L,
    hx41.trans hx4L, hx81.trans hx8L, hx91.trans hx9L, himL, hph, hsp1, hSwarL, hvbL, hpa1, hvb1⟩

/-! ## 3. CMD 7 (`.L_cmd_samplentt_mac`, Prologue + `.L_sn_drain` Returning to `0x20`) -/

/-- Exact pure prologue of `.L_cmd_samplentt_mac` after popping packed header `arg`
(`0x72a..0x73e + subrOff`, setting `x11 := vecBufBase`, `x15 := arg >>> 16`, `x12 := polyABase`,
`sp[8] := arg &&& 0xffff`, `x27 := 0`, `x14 := -1`, `x13 := 0`, `x26 := 0`). -/
noncomputable def snProOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x72a + off, .ADDI .x11 .x2 (.int64 576), 2),
   (0x72c + off, .SRLI .x15 .x10 16, 4),
   (0x730 + off, .ADDI .x12 .x2 (.int64 64), 4),
   (0x734 + off, .AND .x10 .x10 .x9, 2),
   (0x736 + off, .SW .x10 ⟨.x2, .int64 8⟩, 2),
   (0x738 + off, .ADDI .x27 .x0 (.int64 0), 2),
   (0x73a + off, .ADDI .x14 .x0 (.int64 (-1)), 2),
   (0x73c + off, .ADDI .x13 .x0 (.int64 0), 2),
   (0x73e + off, .ADDI .x26 .x0 (.int64 0), 2)]

/-- Exact `.L_sn_drain` (`0x798..0x7a6 + subrOff`) drain loop: pops `rem` unused XOF words from
the self FIFO (`sp[8] = rem`) and jumps to `.L_cmd_loop` (`0x20`) with `MlKemCoreInv` preserved! -/
theorem sn_drain_stream {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (rem : Nat) (hremLt : rem < 65536)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x798 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hsp8 : bioReadWord32 cfg.cid sh₀ (spInit + 8#32) = BitVec.ofNat 32 rem)
    (hwL : words.length = rem) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkHead : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x798 + cfg.subrOff, .LW .x10 ⟨.x2, .int64 8⟩, 4),
       (0x79c + cfg.subrOff, .BEQ .x10 .x0 (.int64 (-(Int64.ofNat (1916 + cfg.subrOff)))), 4)] =
         true)
    (hChkPop : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x7a0 + cfg.subrOff)
      (.ADD .x11 .x0 (fifoReg cfg.fifoId)) 2 = true)
    (hChkTail : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x7a2 + cfg.subrOff, .ADDI .x10 .x10 (.int64 (-1)), 2),
       (0x7a4 + cfg.subrOff, .SW .x10 ⟨.x2, .int64 8⟩, 2),
       (0x7a6 + cfg.subrOff, .JAL .x0 (.int64 (-14)), 2)] = true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ (words.map (.fifoPop cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase polyA vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x900 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  induction rem generalizing c₀ sh₀ words with
  | zero =>
    cases words with
    | cons _ _ => cases hwL
    | nil =>
      let cA : BioCoreState :=
        { c₀ with
          pc := BitVec.ofNat 32 (0x79c + cfg.subrOff),
          regs := { c₀.regs with X10 := 0#32 } }
      let c₁ : BioCoreState := { cA with pc := 0x20#32 }
      have hEv : evalBioBlockSafe cfg.cid spInit.toNat
          [(0x798 + cfg.subrOff, .LW .x10 ⟨.x2, .int64 8⟩, 4),
           (0x79c + cfg.subrOff, .BEQ .x10 .x0 (.int64 (-(Int64.ofNat (1916 + cfg.subrOff)))), 4)]
          c₀ sh₀ = some (c₁, sh₀) :=
        evalBioBlockSafe_cons (c₁ := cA) hpc (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpc, bioGetReg_x2, hx2, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
            hsp8, bioSetReg_x10, hShift 0x798 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cA, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := c₁) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x10, bioGetReg_x0, show cA.regs.X10 = 0#32 from rfl,
            show cA.pc = BitVec.ofNat 32 (0x79c + cfg.subrOff) from rfl]
          have hSub := bv32_pc_sub_imm (0x79c + cfg.subrOff) (1916 + cfg.subrOff)
            (by omega) (by omega) (by omega) (by omega)
          rw [show 0x79c + cfg.subrOff - (1916 + cfg.subrOff) = 0x20 by omega] at hSub
          simp only [beq_self_eq_true, ↓reduceIte, hSub, c₁])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨hExec, _, _, _⟩ := coreIoExec_bioBlock hok _ hnt hnp him hChkHead hEv
      exact ⟨c₁, sh₀, CoreStreamExec.of_coreIoExec hExec, rfl, hnt, hnp, hx2, hx3, hx4, hx8, hx9,
        him, hph, hsp0, hpaL, hvbL, hpa, hvb⟩
  | succ r ih =>
    cases words with
    | nil => cases hwL
    | cons w ws =>
      have hwsL : ws.length = r := by simpa using hwL
      have hNe0 : (BitVec.ofNat 32 (r + 1) == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have h1 := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat] at h1; omega
      have hDec : BitVec.ofNat 32 (r + 1) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 r := by
        rw [int64_neg1_sw32]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      let cA : BioCoreState :=
        { c₀ with pc := BitVec.ofNat 32 (0x79c + cfg.subrOff),
                  regs := { c₀.regs with X10 := BitVec.ofNat 32 (r + 1) } }
      let cB : BioCoreState := { cA with pc := BitVec.ofNat 32 (0x7a0 + cfg.subrOff) }
      have hHeadEv : evalBioBlockSafe cfg.cid spInit.toNat
          [(0x798 + cfg.subrOff, .LW .x10 ⟨.x2, .int64 8⟩, 4),
           (0x79c + cfg.subrOff, .BEQ .x10 .x0 (.int64 (-(Int64.ofNat (1916 + cfg.subrOff)))), 4)]
          c₀ sh₀ = some (cB, sh₀) :=
        evalBioBlockSafe_cons (c₁ := cA) hpc (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpc, bioGetReg_x2, hx2, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
            hsp8, bioSetReg_x10, hShift 0x798 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cA, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cB) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x10, bioGetReg_x0, show cA.regs.X10 = BitVec.ofNat 32 (r + 1) from rfl,
            hNe0, show cA.pc = BitVec.ofNat 32 (0x79c + cfg.subrOff) from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte,
            hShift 0x79c 4 (by omega) (by omega) (by decide) (by decide), cB])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨hHead, _, _, _⟩ := coreIoExec_bioBlock hok _ hnt hnp him hChkHead hHeadEv
      let shIn := withFifoAndEvents sh₀ (fifoWithWord cfg.fifoId w) sh₀.eventBits
      have hPop := coreIoExec_fifoPop_cmv_at hok (0x7a0 + cfg.subrOff) 2 (c := cB) (sh := shIn)
        rfl hnt hnp him (by decide) (by decide) (fifoWithWord_entries cfg.fifoId w) hChkPop
      have hPcPop : ((BitVec.ofNat 32 (0x7a0 + cfg.subrOff) &&& ~~~1#32) + 2#32) &&& ~~~1#32 =
          BitVec.ofNat 32 (0x7a2 + cfg.subrOff) := by
        have h1 := bv32_nextPc_even (0x7a0 + cfg.subrOff) 0 (by omega) (by decide) (by omega)
        rw [show (BitVec.ofNat 32 (0x7a0 + cfg.subrOff) &&& ~~~1#32) =
            BitVec.ofNat 32 (0x7a0 + cfg.subrOff) by simpa using h1]
        exact hShift 0x7a0 2 (by omega) (by omega) (by decide) (by decide)
      let cC : BioCoreState :=
        { c₀ with pc := BitVec.ofNat 32 (0x7a2 + cfg.subrOff),
                  regs := { c₀.regs with X10 := BitVec.ofNat 32 (r + 1), X11 := w } }
      let shPop :=
        { shIn with fifos := shIn.fifos.set cfg.fifoId (shIn.fifos.get cfg.fifoId).pop.2 }
      have hPop' : ∀ clks, clks.length = 1 →
          CoreIoExec cfg.cid cB shIn clks cC shPop [BioIoOp.fifoPop cfg.fifoId w]
            [BitVec.ofNat 32 (0x7a0 + cfg.subrOff)] := by
        intro clks hcl
        have h := hPop clks hcl
        rw [hPcPop] at h
        exact h
      let shNext := bioWriteWord32 cfg.cid shPop (spInit + 8#32) (BitVec.ofNat 32 r)
      let cD : BioCoreState :=
        { c₀ with pc := BitVec.ofNat 32 (0x7a4 + cfg.subrOff),
                  regs := { c₀.regs with X10 := BitVec.ofNat 32 r, X11 := w } }
      let cE : BioCoreState := { cD with pc := BitVec.ofNat 32 (0x7a6 + cfg.subrOff) }
      let cNext : BioCoreState := { cD with pc := BitVec.ofNat 32 (0x798 + cfg.subrOff) }
      have hTailEv : evalBioBlockSafe cfg.cid spInit.toNat
          [(0x7a2 + cfg.subrOff, .ADDI .x10 .x10 (.int64 (-1)), 2),
           (0x7a4 + cfg.subrOff, .SW .x10 ⟨.x2, .int64 8⟩, 2),
           (0x7a6 + cfg.subrOff, .JAL .x0 (.int64 (-14)), 2)] cC shPop = some (cNext, shNext) :=
        evalBioBlockSafe_cons (c₁ := cD) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x10, show cC.regs.X10 = BitVec.ofNat 32 (r + 1) from rfl, hDec,
            bioSetReg_x10, show cC.pc = BitVec.ofNat 32 (0x7a2 + cfg.subrOff) from rfl,
            hShift 0x7a2 2 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cC, cD, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cE) (sh₁ := shNext) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x2, bioGetReg_x10, show cD.regs.X2 = spInit from hx2,
            show cD.regs.X10 = BitVec.ofNat 32 r from rfl,
            show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
            ite_eq_left (by decide : spInit.toNat ≤ (spInit + 8#32).toNat),
            ite_eq_left (by decide : (spInit + 8#32).toNat < 0x1000),
            show cD.pc = BitVec.ofNat 32 (0x7a4 + cfg.subrOff) from rfl,
            hShift 0x7a4 2 (by omega) (by omega) (by decide) (by decide)]) <|
        evalBioBlockSafe_cons (c₁ := cNext) (sh₁ := shNext) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          have hSub : (BitVec.ofNat 32 (0x7a6 + cfg.subrOff) +
            (-14 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x798 + cfg.subrOff) :=
            bv32_shift_pc_sub 0x7a6 cfg.subrOff 14 (by omega) (by decide) hse (by decide) (by omega)
          rw [show cE.pc = BitVec.ofNat 32 (0x7a6 + cfg.subrOff) from rfl, hSub, bioSetReg_x0])
        (evalBioBlockSafe_nil _ _ _ _)
      have himPop : ImemMatchesImage (shPop.imems.get cfg.cid) cfg.img := him
      have ⟨hTail, _, _, himNext⟩ :=
        coreIoExec_bioBlock hok _ (c₀ := cC) (sh₀ := shPop) hnt hnp himPop hChkTail hTailEv
      have hsp0Next : bioReadWord32 cfg.cid shNext spInit = BitVec.ofNat 32 phase := by
        rw [bioReadWord32_bioWriteWord32_ne cfg.cid shPop (spInit + 8#32) spInit _
          (by decide) (by decide) (by decide)]
        rw [bioReadWord32_local_lt cfg.cid shPop spInit (by decide)]
        rw [show shPop.imems.get cfg.cid = sh₀.imems.get cfg.cid from rfl]
        rw [← bioReadWord32_local_lt cfg.cid sh₀ spInit (by decide)]; exact hsp0
      have hsp8Next : bioReadWord32 cfg.cid shNext (spInit + 8#32) = BitVec.ofNat 32 r :=
        bioReadWord32_bioWriteWord32_eq cfg.cid shPop (spInit + 8#32) _ (by decide)
      have hpaNext : readBioWords cfg.cid shNext polyABase 128 = polyA := by
        rw [readBioWords_bioWriteWord32_disjoint cfg.cid shPop (spInit + 8#32) _ polyABase 128
          (by decide) (by decide) (by decide)]
        exact (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpa
      have hvbNext : readBioWords cfg.cid shNext vecBufBase 128 = vecBuf := by
        rw [readBioWords_bioWriteWord32_disjoint cfg.cid shPop (spInit + 8#32) _ vecBufBase 128
          (by decide) (by decide) (by decide)]
        exact (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvb
      obtain ⟨c₁, sh₁, hRest, hInv⟩ :=
        ih (by omega) (c₀ := cNext) (sh₀ := shNext) (words := ws) rfl hnt hnp hx2 hx3 hx4 hx8 hx9
          himNext hsp0Next hsp8Next hwsL hpaNext hvbNext
      refine ⟨c₁, sh₁, ?_, hInv⟩
      have sStep : CoreStreamExec cfg.cid c₀ sh₀ [BioIoOp.fifoPop cfg.fifoId w] cNext shNext :=
        (CoreStreamExec.of_coreIoExec hHead).trans
          (CoreStreamExec.env (sh₀' := shIn) rfl rfl
            (CoreStreamExec.of_coreIoExec (fun clks hcl => by
              have h := coreIoExec_seq hPop' hTail clks hcl
              rw [List.append_nil] at h; exact h)))
      exact sStep.trans hRest

/-! ## 4. Concrete Core 1 & Core 2 Instantiations (CMDs 7, 8, 13) -/

theorem c1_cmd_basemul_raw_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag : BitVec 32} {words polyA vecBuf : List (BitVec 32)}
    (hRaw : flag &&& 2#32 = 0#32)
    (hpc : c₀.pc = c1CmdTarget ⟨8, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hwL : words.length = 128) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let polyOut := List.ofFn fun i : Fin 128 =>
      bmRawOutWord flag i.val (words[i.val]'(by omega))
        (vecBuf[i.val]'(by omega)) (polyA[i.val]'(by omega))
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀
        ([.fifoPop c1Cfg.fifoId flag] ++ words.map (.fifoPop c1Cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase polyOut vecBuf :=
  cmd_basemul_raw_exec c1Cfg_ok (by decide) hRaw hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp
    hwL hpaL hvbL hpa hvb (by decide) (by decide) (by decide) (by decide)
    c1_bm_checks.1 c1_bm_checks.2.1 c1_bm_checks.2.2.1 c1_bm_checks.2.2.2.1
    c1_bm_checks.2.2.2.2.1 c1_bm_checks.2.2.2.2.2 (by decide) (by decide)

theorem c2_cmd_basemul_raw_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag : BitVec 32} {words polyA vecBuf : List (BitVec 32)}
    (hRaw : flag &&& 2#32 = 0#32)
    (hpc : c₀.pc = c2CmdTarget ⟨8, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hwL : words.length = 128) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let polyOut := List.ofFn fun i : Fin 128 =>
      bmRawOutWord flag i.val (words[i.val]'(by omega))
        (vecBuf[i.val]'(by omega)) (polyA[i.val]'(by omega))
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        ([.fifoPop c2Cfg.fifoId flag] ++ words.map (.fifoPop c2Cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyOut vecBuf :=
  cmd_basemul_raw_exec c2Cfg_ok (by decide) hRaw hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp
    hwL hpaL hvbL hpa hvb (by decide) (by decide) (by decide) (by decide)
    c2_bm_checks.1 c2_bm_checks.2.1 c2_bm_checks.2.2.1 c2_bm_checks.2.2.2.1
    c2_bm_checks.2.2.2.2.1 c2_bm_checks.2.2.2.2.2 (by decide) (by decide)

theorem c1_cmd_dec12_check_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = c1CmdTarget ⟨13, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hwL : words.length = 96) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let valid := (dec12All256 words).all (fun c => decide (c.toNat < mlkemQ))
    let errFlag : BitVec 32 := if valid then 0#32 else 1#32
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀
        (words.map (.fifoPop c1Cfg.fifoId) ++
          [.fifoPush c1Cfg.fifoId errFlag, .evWait c1Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      (errFlag = 0#32 ↔ ∀ c ∈ dec12All256 words, c.toNat < mlkemQ) ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase (dec12AllSwar words) vecBuf :=
  cmd_dec12_check_exec c1Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp
    hwL hpaL hvbL hpa hvb (by decide) c1_d12_e2_check (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem c2_cmd_dec12_check_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = c2CmdTarget ⟨13, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hwL : words.length = 96) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let valid := (dec12All256 words).all (fun c => decide (c.toNat < mlkemQ))
    let errFlag : BitVec 32 := if valid then 0#32 else 1#32
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        (words.map (.fifoPop c2Cfg.fifoId) ++
          [.fifoPush c2Cfg.fifoId errFlag, .evWait c2Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      (errFlag = 0#32 ↔ ∀ c ∈ dec12All256 words, c.toNat < mlkemQ) ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase (dec12AllSwar words) vecBuf :=
  cmd_dec12_check_exec c2Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp
    hwL hpaL hvbL hpa hvb (by decide) c2_d12_e2_check (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem c1_sn_drain_stream (rem : Nat) (hremLt : rem < 65536)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 0x798)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hsp8 : bioReadWord32 c1Cfg.cid sh₀ (spInit + 8#32) = BitVec.ofNat 32 rem)
    (hwL : words.length = rem) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀ (words.map (.fifoPop c1Cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase polyA vecBuf :=
  sn_drain_stream c1Cfg_ok rem hremLt (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9
    him hph hsp0 hsp8 hwL hpaL hvbL hpa hvb (by decide) (by decide) (by decide)

theorem c2_sn_drain_stream (rem : Nat) (hremLt : rem < 65536)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 (0x798 + 0x18))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hsp8 : bioReadWord32 c2Cfg.cid sh₀ (spInit + 8#32) = BitVec.ofNat 32 rem)
    (hwL : words.length = rem) (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ (words.map (.fifoPop c2Cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA vecBuf :=
  sn_drain_stream c2Cfg_ok rem hremLt (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9
    him hph hsp0 hsp8 hwL hpaL hvbL hpa hvb (by decide) (by decide) (by decide)

theorem c1_sn_pro_check :
    checkBioIoAt (imgHwChunks c1Cfg.img) c1Cfg.maxBytes 0x728 (.ADD .x10 .x0 .x17) 2 = true ∧
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes (snProOps 0) = true := by decide

theorem c2_sn_pro_check :
    checkBioIoAt (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (0x728 + 0x18) (.ADD .x10 .x0 .x18) 2 =
      true ∧
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (snProOps 0x18) = true := by decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
