/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreCmdBase
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core Encode-12 & Compress-Pack Subroutines (`MlKem3Prod.CoreSubrEncComp`)

Complete unified `CoreStreamExec` proofs over `BioIsa.stepCore` for BOTH Core 1 (`c1Cfg`) and
Core 2 (`c2Cfg`):

1. **Shared halfword SRAM algebra** (`getPolyHalf`, `setPolyHalf`, `bioReadHalf_polyA`,
   `readBioWords_bioWriteHalf_polyA`).
2. **`.L_enc12_poly_a` (`0x594..0x5fc + subrOff → 0x4c → 0x20`):** canonicalizes every SWAR pair
   in `POLY_A` via `bvPlantardU · Z_ONE` (`zOne_eq_makePlantardZu`), packs 24-bit pairs into 96
   32-bit words pushed to `cfg.fifoId`, drains via `.L_wait_fifo_empty`, and returns to `0x20`
   with `MlKemCoreInv` preserved.
3. **`.L_comp_pack` (`0x600..0x698 + subrOff → 0x4c → 0x20`):** compresses all 256 halfwords of
   `POLY_A` for `d ∈ {4, 10}` via `((c <<< d) + 1664) * M >>> 32 &&& mask` (`compressShiftMul_eq`),
   packs into 32-bit words, either pushes the compressed stream (`foFlag = 0`) or pops & XOR-OR
   FO-compares + pushes `diff` (`foFlag ≠ 0`), drains via `.L_wait_fifo_empty`, and returns to
   `0x20` with `MlKemCoreInv` preserved.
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

/-! ## 0. Shared Halfword SRAM Algebra & BitVec Helpers -/

/-- Read 16-bit lane `idx ∈ 0..255` from a 128-word packed SWAR polynomial list. -/
def getPolyHalf (polyA : List (BitVec 32)) (idx : Nat) : BitVec 16 :=
  let w := polyA.getD (idx / 2) 0#32
  if idx % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16

/-- Write 16-bit lane `idx ∈ 0..255` in a 128-word packed SWAR polynomial list. -/
def setPolyHalf (polyA : List (BitVec 32)) (idx : Nat) (v : BitVec 16) : List (BitVec 32) :=
  let old := polyA.getD (idx / 2) 0#32
  let w' := if idx % 2 = 0 then old.extractLsb' 16 16 ++ v else v ++ old.extractLsb' 0 16
  polyA.set (idx / 2) w'

theorem setPolyHalf_length (polyA : List (BitVec 32)) (idx : Nat) (v : BitVec 16) :
    (setPolyHalf polyA idx v).length = polyA.length := by
  simp [setPolyHalf]

theorem bioReadHalf_polyA (cid : CoreId) (sh : BioSharedState) (polyA : List (BitVec 32))
    (idx : Nat) (hidx : idx < 256) (hpaL : polyA.length = 128)
    (hpa : readBioWords cid sh polyABase 128 = polyA) :
    bioReadHalf cid sh (polyABase + BitVec.ofNat 32 (2 * idx)) = getPolyHalf polyA idx := by
  have haddr : (polyABase + BitVec.ofNat 32 (2 * idx)).toNat = 0xc00 + 2 * idx := by
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hSame : bioReadWord32 cid sh (polyABase + BitVec.ofNat 32 (2 * idx)) =
      polyA[idx / 2]'(by omega) := by
    have h4 : bioReadWord32 cid sh (polyABase + BitVec.ofNat 32 (4 * (idx / 2))) =
        polyA[idx / 2]'(by omega) := by
      rw [← readBioWords_getElem cid sh polyABase (by omega : idx / 2 < 128)]; simp [hpa]
    rw [← h4, bioReadWord32_local_lt cid sh _ (by omega),
      bioReadWord32_local_lt cid sh _ (by
        simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hpa0 : polyABase.toNat = 0xc00 := rfl
    simp only [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, haddr, BitVec.toNat_add,
      BitVec.toNat_ofNat, hpa0]
    omega
  have hbit1 : (polyABase + BitVec.ofNat 32 (2 * idx)).getLsbD 1 = decide (idx % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, haddr]
    have : (0xc00 + 2 * idx) / 2 % 2 = idx % 2 := by omega
    rw [this]
  have hgetD : polyA.getD (idx / 2) 0#32 = polyA[idx / 2]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  unfold bioReadHalf getPolyHalf
  rw [hSame, hbit1, hgetD]
  by_cases h0 : idx % 2 = 0
  · simp [h0]
  · simp [h0]

theorem readBioWords_bioWriteHalf_polyA (cid : CoreId) (sh : BioSharedState)
    (polyA : List (BitVec 32)) (idx : Nat) (v : BitVec 16)
    (hidx : idx < 256) (_hpaL : polyA.length = 128)
    (hpa : readBioWords cid sh polyABase 128 = polyA) :
    readBioWords cid (bioWriteHalf cid sh (polyABase + BitVec.ofNat 32 (2 * idx)) v)
      polyABase 128 = setPolyHalf polyA idx v := by
  subst hpa
  have h :=
    readBioWords_bioWriteHalf_set cid sh polyABase 128 idx v (by decide) (by decide) (by omega)
  have hgetD : (readBioWords cid sh polyABase 128).getD (idx / 2) 0#32 =
      (readBioWords cid sh polyABase 128)[idx / 2]'(by rw [readBioWords_length]; omega) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [readBioWords_length]; omega)]; rfl
  rw [h]
  dsimp only [setPolyHalf]
  rw [hgetD]

theorem int64_neg32_sw32 : (-32 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - 32) := by
  have h1 : (-32 : Int64).toBitVec = -(BitVec.ofNat 64 32) := by rw [Int64.toBitVec_neg]; rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

theorem bv32_slt_32 (n : Nat) (hn : n < 64) :
    (BitVec.ofNat 32 n).slt 32#32 = decide (n < 32) := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.toInt_eq_toNat_of_lt (by decide : 2 * (32#32 : BitVec 32).toNat < 2 ^ 32)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
    show (32#32 : BitVec 32).toNat = 32 from rfl, Int.ofNat_lt]

/-- Pure functional spec of 1 canonicalized 24-bit pair in `.L_enc12_poly_a`. -/
def c12Enc12Pair24 (w : BitVec 32) : BitVec 32 :=
  let zOne : BitVec 32 := 0x0013afb8#32
  let c0 := bvPlantardU (w &&& mlkemMask16Bv) zOne
  let c1 := bvPlantardU (w >>> 16) zOne
  (c1 <<< 12) ||| c0

/-- Pure functional spec of 1 step of `.L_enc12_poly_a`'s bit-packer (`bits < 32`). -/
def enc12StepState (buf : BitVec 32) (bits : Nat) (w : BitVec 32) :
    BitVec 32 × Nat × Option (BitVec 32) :=
  let p := c12Enc12Pair24 w
  let buf1 := buf ||| (p <<< bits)
  let bits1 := bits + 24
  if bits1 < 32 then (buf1, bits1, none)
  else
    let bits2 := bits1 - 32
    let buf2 := if bits2 = 0 then 0#32 else p >>> (24 - bits2)
    (buf2, bits2, some buf1)

/-- Exact list of pushed 32-bit words emitted by `.L_enc12_poly_a` starting from `(buf, bits)`
over `polyA.drop k`. -/
def enc12StreamFrom (buf : BitVec 32) (bits : Nat) : List (BitVec 32) → List (BitVec 32)
  | [] => []
  | w :: ws =>
    let (buf', bits', out) := enc12StepState buf bits w
    match out with
    | none => enc12StreamFrom buf' bits' ws
    | some v => v :: enc12StreamFrom buf' bits' ws

/-- Complete 96-word packed output of `.L_enc12_poly_a` on `polyA`. -/
def enc12PackWords (polyA : List (BitVec 32)) : List (BitVec 32) :=
  enc12StreamFrom 0#32 0 polyA

/-! ## 1. `.L_enc12_poly_a` (`0x594..0x5fc + subrOff → 0x4c → 0x20`) -/

/-- Exact pure prologue of `.L_enc12_poly_a` (`0x594..0x5a4 + subrOff`). -/
def enc12ProOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x594 + off, .ADDI .x10 .x2 (.int64 64), 4),
   (0x598 + off, .ADDI .x11 .x10 (.int64 512), 4),
   (0x59c + off, .LW .x27 ⟨.x8, .int64 8⟩, 4),
   (0x5a0 + off, .ADDI .x5 .x0 (.int64 0), 2),
   (0x5a2 + off, .ADDI .x6 .x0 (.int64 0), 2),
   (0x5a4 + off, .ADDI .x7 .x0 (.int64 32), 4)]

/-- Pure head of `.L_e12_lp` (`0x5a8..0x5d4 + subrOff`, up to `blt x6, x7, .L_e12_nx`). -/
noncomputable def enc12HeadOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x5a8 + off, .LW .x12 ⟨.x10, .int64 0⟩, 4),
   (0x5ac + off, .AND .x13 .x12 .x9, 4),
   (0x5b0 + off, .SRLI .x12 .x12 16, 4),
   (0x5b4 + off, .MUL .x13 .x13 .x27, 4),
   (0x5b8 + off, .MUL .x12 .x12 .x27, 4),
   (0x5bc + off, .MULHU .x13 .x13 .x3, 4),
   (0x5c0 + off, .MULHU .x12 .x12 .x3, 4),
   (0x5c4 + off, .SLLI .x12 .x12 12, 2),
   (0x5c6 + off, .OR .x12 .x12 .x13, 2),
   (0x5c8 + off, .SLL .x13 .x12 .x6, 4),
   (0x5cc + off, .OR .x5 .x5 .x13, 4),
   (0x5d0 + off, .ADDI .x6 .x6 (.int64 24), 4),
   (0x5d4 + off, .BLT .x6 .x7 (.int64 32), 4)]

/-- Pure post-push branch (`0x5da..0x5dc`), nonzero remainder (`0x5e0..0x5ec`), zero remainder
(`0x5f0`), and loop advance (`0x5f4..0x5f8`) of `.L_e12_lp`. -/
noncomputable def enc12PostPushOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x5da + off, .ADDI .x6 .x6 (.int64 (-32)), 2),
   (0x5dc + off, .BEQ .x6 .x0 (.int64 20), 4)]

noncomputable def enc12RemNzOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x5e0 + off, .ADDI .x13 .x0 (.int64 24), 4),
   (0x5e4 + off, .SUB .x13 .x13 .x6, 4),
   (0x5e8 + off, .SRL .x5 .x12 .x13, 4),
   (0x5ec + off, .JAL .x0 (.int64 8), 4)]

def enc12AdvOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x5f4 + off, .ADDI .x10 .x10 (.int64 4), 4),
   (0x5f8 + off, .BNE .x10 .x11 (.int64 (-80)), 4)]

/-- Single SWAR-word iteration `k → k + 1` of `.L_e12_lp` (`CoreStreamExec`, 0 or 1 FIFO push). -/
theorem enc12_iter_stream {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {k bits : Nat}
    {buf : BitVec 32} {polyA vecBuf : List (BitVec 32)}
    (hk : k < 128) (hbits : bits < 32) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x5a8 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx5 : c₀.regs.X5 = buf)
    (hx6 : c₀.regs.X6 = BitVec.ofNat 32 bits) (hx7 : c₀.regs.X7 = 32#32)
    (hx8 : c₀.regs.X8 = cfg.roBase) (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx11 : c₀.regs.X11 = vecBufBase) (hx27 : c₀.eventMask = 0x0013afb8#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (enc12HeadOps cfg.subrOff) = true)
    (hChkPush : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x5d8 + cfg.subrOff)
      (.ADD (fifoReg cfg.fifoId) .x0 .x5) 2 = true)
    (hChkPP : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (enc12PostPushOps cfg.subrOff) =
      true)
    (hChkNz : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (enc12RemNzOps cfg.subrOff) = true)
    (hChkZ : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x5f0 + cfg.subrOff)
      (.ADDI .x5 .x0 (.int64 0)) 4 = true)
    (hChkAdv : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (enc12AdvOps cfg.subrOff) = true) :
    let st := enc12StepState buf bits (polyA[k]'(by omega))
    let ops : List BioIoOp := match st.2.2 with | none => [] | some v => [.fifoPush cfg.fifoId v]
    let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x5a8 + cfg.subrOff else 0x5fc + cfg.subrOff)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ ops c₁ sh₁ ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X5 = st.1 ∧
      c₁.regs.X6 = BitVec.ofNat 32 st.2.1 ∧ c₁.regs.X7 = 32#32 ∧
      c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      c₁.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧
      c₁.regs.X11 = vecBufBase ∧ c₁.eventMask = 0x0013afb8#32 ∧ st.2.1 < 32 ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x700 → sz < 64 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hEvenPc : ∀ a, a < 0x700 → a % 2 = 0 →
      BitVec.ofNat 32 (a + cfg.subrOff) &&& ~~~1#32 = BitVec.ofNat 32 (a + cfg.subrOff) := by
    intro a ha h2
    have h1 := bv32_nextPc_even (a + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  -- Abstract all intermediate BitVecs as opaque FVars for <1ms kernel checking
  obtain ⟨zOne, hzOne⟩ : ∃ v : BitVec 32, (0x0013afb8#32 : BitVec 32) = v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ v : BitVec 32, polyA[k]'(by omega) = v := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ v : BitVec 32, w &&& mlkemMask16Bv = v := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ v : BitVec 32, w >>> 16 = v := ⟨_, rfl⟩
  obtain ⟨loZ, hloZ⟩ : ∃ v : BitVec 32, lo * zOne = v := ⟨_, rfl⟩
  obtain ⟨hiZ, hhiZ⟩ : ∃ v : BitVec 32, hi * zOne = v := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ v : BitVec 32, bvPlantardU lo zOne = v := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, bvPlantardU hi zOne = v := ⟨_, rfl⟩
  obtain ⟨c1s, hc1s⟩ : ∃ v : BitVec 32, c1 <<< 12 = v := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ v : BitVec 32, c1s ||| c0 = v := ⟨_, rfl⟩
  obtain ⟨ps, hps⟩ : ∃ v : BitVec 32, p <<< bits = v := ⟨_, rfl⟩
  obtain ⟨buf1, hbuf1⟩ : ∃ v : BitVec 32, buf ||| ps = v := ⟨_, rfl⟩
  have hReadW : bioReadWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) = w := by
    rw [← hw, ← readBioWords_getElem cfg.cid sh₀ polyABase hk]; simp [hpa]
  have hPl0 : ((loZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
    c0 := by
    rw [← hloZ, ← hc0]; rfl
  have hPl1 : ((hiZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
    c1 := by
    rw [← hhiZ, ← hc1]; rfl
  have hBitsMod : (BitVec.ofNat 32 bits).toNat % 32 = bits := by
    rw [BitVec.toNat_ofNat]; omega
  have hAdd24 : BitVec.ofNat 32 bits + 24#32 = BitVec.ofNat 32 (bits + 24) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hSlt32 : (BitVec.ofNat 32 (bits + 24)).slt 32#32 = decide (bits + 24 < 32) :=
    bv32_slt_32 (bits + 24) (by omega)
  let pcAfterH :=
    BitVec.ofNat 32 (if bits + 24 < 32 then 0x5f4 + cfg.subrOff else 0x5d8 + cfg.subrOff)
  let mkE (pcO : Nat) (r5 r6 r12 r13 : BitVec 32) : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
              regs := { c₀.regs with X5 := r5, X6 := r6, X12 := r12, X13 := r13 } }
  let cH1  := mkE 0x5ac buf (BitVec.ofNat 32 bits) w c₀.regs.X13
  let cH2  := mkE 0x5b0 buf (BitVec.ofNat 32 bits) w lo
  let cH3  := mkE 0x5b4 buf (BitVec.ofNat 32 bits) hi lo
  let cH4  := mkE 0x5b8 buf (BitVec.ofNat 32 bits) hi loZ
  let cH5  := mkE 0x5bc buf (BitVec.ofNat 32 bits) hiZ loZ
  let cH6  := mkE 0x5c0 buf (BitVec.ofNat 32 bits) hiZ c0
  let cH7  := mkE 0x5c4 buf (BitVec.ofNat 32 bits) c1 c0
  let cH8  := mkE 0x5c6 buf (BitVec.ofNat 32 bits) c1s c0
  let cH9  := mkE 0x5c8 buf (BitVec.ofNat 32 bits) p c0
  let cH10 := mkE 0x5cc buf (BitVec.ofNat 32 bits) p ps
  let cH11 := mkE 0x5d0 buf1 (BitVec.ofNat 32 bits) p ps
  let cH12 := mkE 0x5d4 buf1 (BitVec.ofNat 32 (bits + 24)) p ps
  let cH : BioCoreState := { cH12 with pc := pcAfterH }
  have hHeadEv : evalBioBlockSafe cfg.cid spInit.toNat (enc12HeadOps cfg.subrOff) c₀ sh₀ =
      some (cH, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cH1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x10, hx10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, hReadW, bioSetReg_x12,
        hShift 0x5a8 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH1, mkE, BioRegs.set]; rw [hx5, hx6]) <|
    evalBioBlockSafe_cons (c₁ := cH2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x9, show cH1.regs.X12 = w from rfl,
        show cH1.regs.X9 = mlkemMask16Bv from hx9, hlo, bioSetReg_x13,
        show cH1.pc = BitVec.ofNat 32 (0x5ac + cfg.subrOff) from rfl,
        hShift 0x5ac 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH1, cH2, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, show cH2.regs.X12 = w from rfl, ite_eq_left (by omega : 16 < 32), hhi,
        bioSetReg_x12, show cH2.pc = BitVec.ofNat 32 (0x5b0 + cfg.subrOff) from rfl,
        hShift 0x5b0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH2, cH3, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x13, bioGetReg_x27, show cH3.regs.X13 = lo from rfl,
        show cH3.eventMask = zOne from hx27.trans hzOne, hloZ, bioSetReg_x13,
        show cH3.pc = BitVec.ofNat 32 (0x5b4 + cfg.subrOff) from rfl,
        hShift 0x5b4 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH3, cH4, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x27, show cH4.regs.X12 = hi from rfl,
        show cH4.eventMask = zOne from hx27.trans hzOne, hhiZ, bioSetReg_x12,
        show cH4.pc = BitVec.ofNat 32 (0x5b8 + cfg.subrOff) from rfl,
        hShift 0x5b8 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH4, cH5, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH6) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x13, bioGetReg_x3, show cH5.regs.X13 = loZ from rfl,
        show cH5.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPl0, bioSetReg_x13,
        show cH5.pc = BitVec.ofNat 32 (0x5bc + cfg.subrOff) from rfl,
        hShift 0x5bc 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH5, cH6, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH7) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x3, show cH6.regs.X12 = hiZ from rfl,
        show cH6.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPl1, bioSetReg_x12,
        show cH6.pc = BitVec.ofNat 32 (0x5c0 + cfg.subrOff) from rfl,
        hShift 0x5c0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH6, cH7, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH8) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, show cH7.regs.X12 = c1 from rfl, ite_eq_left (by omega : 12 < 32), hc1s,
        bioSetReg_x12, show cH7.pc = BitVec.ofNat 32 (0x5c4 + cfg.subrOff) from rfl,
        hShift 0x5c4 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH7, cH8, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH9) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x13, show cH8.regs.X12 = c1s from rfl,
        show cH8.regs.X13 = c0 from rfl, hp, bioSetReg_x12,
        show cH8.pc = BitVec.ofNat 32 (0x5c6 + cfg.subrOff) from rfl,
        hShift 0x5c6 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH8, cH9, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH10) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x6, show cH9.regs.X12 = p from rfl,
        show cH9.regs.X6 = BitVec.ofNat 32 bits from rfl, hBitsMod, hps, bioSetReg_x13,
        show cH9.pc = BitVec.ofNat 32 (0x5c8 + cfg.subrOff) from rfl,
        hShift 0x5c8 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH9, cH10, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH11) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x5, bioGetReg_x13, show cH10.regs.X5 = buf from rfl,
        show cH10.regs.X13 = ps from rfl, hbuf1, bioSetReg_x5,
        show cH10.pc = BitVec.ofNat 32 (0x5cc + cfg.subrOff) from rfl,
        hShift 0x5cc 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH10, cH11, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH12) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x6, show cH11.regs.X6 = BitVec.ofNat 32 bits from rfl,
        show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl, hAdd24, bioSetReg_x6,
        show cH11.pc = BitVec.ofNat 32 (0x5d0 + cfg.subrOff) from rfl,
        hShift 0x5d0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH11, cH12, mkE, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x6, bioGetReg_x7, show cH12.regs.X6 = BitVec.ofNat 32 (bits + 24) from rfl,
        show cH12.regs.X7 = 32#32 from hx7, hSlt32,
        show cH12.pc = BitVec.ofNat 32 (0x5d4 + cfg.subrOff) from rfl,
        show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl]
      by_cases hlt : bits + 24 < 32
      · simp only [cH, pcAfterH, hlt, decide_true, ↓reduceIte,
          hShift 0x5d4 32 (by omega) (by omega) (by decide) (by decide)]
      · simp only [cH, pcAfterH, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
          hShift 0x5d4 4 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hHead, _, _, _⟩ :=
    coreIoExec_bioBlock hok (enc12HeadOps cfg.subrOff) hnt hnp him hChkH hHeadEv
  have hStepEq : c12Enc12Pair24 (polyA[k]'(by omega)) = p := by
    dsimp only [c12Enc12Pair24]; rw [hw, hzOne, hlo, hhi, hc0, hc1, hc1s, hp]
  have hBuf1Eq : buf ||| (p <<< bits) = buf1 := by rw [hps, hbuf1]
  -- Helper for final loop advance at 0x5f4..0x5f8
  have hAdv : ∀ (cN : BioCoreState) (shN : BioSharedState) (r5 r6 : BitVec 32),
      cN.pc = BitVec.ofNat 32 (0x5f4 + cfg.subrOff) →
      cN.trapped = false → cN.pendingWb = none →
      cN.regs.X2 = spInit → cN.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cN.regs.X4 = mlkemQInv32Bv → cN.regs.X5 = r5 → cN.regs.X6 = r6 → cN.regs.X7 = 32#32 →
      cN.regs.X8 = cfg.roBase → cN.regs.X9 = mlkemMask16Bv →
      cN.regs.X10 = polyABase + BitVec.ofNat 32 (4 * k) →
      cN.regs.X11 = vecBufBase → cN.eventMask = 0x0013afb8#32 →
      ImemMatchesImage (shN.imems.get cfg.cid) cfg.img →
      ∃ c₁ : BioCoreState,
        (∀ clks, clks.length = 2 → CoreIoExec cfg.cid cN shN clks c₁ shN []
          ((enc12AdvOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1))) ∧
        c₁.pc = BitVec.ofNat 32 (if k + 1 < 128 then 0x5a8 + cfg.subrOff else 0x5fc + cfg.subrOff) ∧
        c₁.trapped = false ∧ c₁.pendingWb = none ∧
        c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X5 = r5 ∧ c₁.regs.X6 = r6 ∧ c₁.regs.X7 = 32#32 ∧
        c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
        c₁.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧
        c₁.regs.X11 = vecBufBase ∧ c₁.eventMask = 0x0013afb8#32 := by
    intro cN shN r5 r6 hpcN hntN hnpN hx2N hx3N hx4N hx5N hx6N hx7N hx8N hx9N hx10N hx11N hx27N himN
    have hAddPA : polyABase + BitVec.ofNat 32 (4 * k) + 4#32 =
        polyABase + BitVec.ofNat 32 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBnePA : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != vecBufBase) =
      decide (k + 1 < 128) := by
      by_cases hlt : k + 1 < 128
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have hk127 : k = 127 := by omega
        subst hk127; decide
    let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x5a8 + cfg.subrOff else 0x5fc + cfg.subrOff)
    let cA1 : BioCoreState :=
      { cN with pc := BitVec.ofNat 32 (0x5f8 + cfg.subrOff),
                regs := { cN.regs with X10 := polyABase + BitVec.ofNat 32 (4 * (k + 1)) } }
    let cA2 : BioCoreState := { cA1 with pc := nextPc }
    have hEvA : evalBioBlockSafe cfg.cid spInit.toNat (enc12AdvOps cfg.subrOff) cN shN =
        some (cA2, shN) :=
      evalBioBlockSafe_cons (c₁ := cA1) hpcN (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpcN, bioGetReg_x10, hx10N, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
          hAddPA, bioSetReg_x10, hShift 0x5f4 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cA1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cA2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x11,
          show cA1.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) from rfl,
          show cA1.regs.X11 = vecBufBase from hx11N, hBnePA,
          show cA1.pc = BitVec.ofNat 32 (0x5f8 + cfg.subrOff) from rfl]
        by_cases hlt : k + 1 < 128
        · have hBack : (BitVec.ofNat 32 (0x5f8 + cfg.subrOff) +
            (-80 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x5a8 + cfg.subrOff) :=
            bv32_shift_pc_sub 0x5f8 cfg.subrOff 80 (by omega) (by decide) hse (by decide) (by omega)
          simp only [cA2, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [cA2, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x5f8 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hA, _, _, _⟩ := coreIoExec_bioBlock hok (enc12AdvOps cfg.subrOff) (c₀ := cN) (sh₀ := shN)
      hntN hnpN himN hChkAdv hEvA
    exact ⟨cA2, hA, rfl, hntN, hnpN, hx2N, hx3N, hx4N, hx5N, hx6N, hx7N, hx8N, hx9N, rfl, hx11N,
      hx27N⟩
  -- Split on bits + 24 < 32
  by_cases hlt32 : bits + 24 < 32
  · have hpcN : cH.pc = BitVec.ofNat 32 (0x5f4 + cfg.subrOff) := by
      dsimp only [cH, pcAfterH]; simp [hlt32]
    obtain ⟨c₁, hA, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx71, hx81, hx91, hx101, hx111,
      hx271⟩ :=
      hAdv cH sh₀ buf1 (BitVec.ofNat 32 (bits + 24)) hpcN hnt hnp hx2 hx3 hx4 rfl rfl hx7 hx8 hx9
        hx10 hx11 hx27 him
    have hStepSt : enc12StepState buf bits (polyA[k]'(by omega)) = (buf1, bits + 24, none) := by
      dsimp only [enc12StepState]; rw [hStepEq, hBuf1Eq]; simp only [hlt32, ↓reduceIte]
    rw [hStepSt]
    exact ⟨c₁, sh₀, (CoreStreamExec.of_coreIoExec hHead).trans (CoreStreamExec.of_coreIoExec hA),
      hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx71, hx81, hx91, hx101, hx111, hx271,
      by omega, him, rfl, hpa, hvb⟩
  · -- Push buf1 at 0x5d8, then bits2 = bits + 24 - 32
    have hpcPush : cH.pc = BitVec.ofNat 32 (0x5d8 + cfg.subrOff) := by
      dsimp only [cH, pcAfterH]; simp [hlt32]
    let shPushIn := withFifoAndEvents sh₀ emptyFifos sh₀.eventBits
    have hPush := coreIoExec_fifoPush_cmv_at hok (0x5d8 + cfg.subrOff) 2 (c := cH) (sh := shPushIn)
      hpcPush hnt hnp him (by decide) (emptyFifos_writable cfg.fifoId) hChkPush
    let cPsh : BioCoreState := { cH with pc := BitVec.ofNat 32 (0x5da + cfg.subrOff) }
    let shPsh := { shPushIn with
      fifos := shPushIn.fifos.set cfg.fifoId ((shPushIn.fifos.get cfg.fifoId).push buf1) }
    have hPush' : ∀ clks, clks.length = 1 →
        CoreIoExec cfg.cid cH shPushIn clks cPsh shPsh [BioIoOp.fifoPush cfg.fifoId buf1]
          [BitVec.ofNat 32 (0x5d8 + cfg.subrOff)] := by
      intro clks hcl
      have h := hPush clks hcl
      rw [show cH.regs.get .x5 = buf1 from rfl, hEvenPc 0x5d8 (by omega) (by decide),
        hShift 0x5d8 2 (by omega) (by omega) (by decide) (by decide)] at h
      exact h
    let bits2 := bits + 24 - 32
    have hSub32 : BitVec.ofNat 32 (bits + 24) + (-32 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 bits2 := by
      rw [int64_neg32_sw32]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hEq0 : (BitVec.ofNat 32 bits2 == 0#32) = decide (bits2 = 0) := by
      by_cases hz : bits2 = 0
      · rw [hz]; decide
      · simp only [hz, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits2 < 2 ^ 32)] at h1; omega
    let pcAfterPP :=
      BitVec.ofNat 32 (if bits2 = 0 then 0x5f0 + cfg.subrOff else 0x5e0 + cfg.subrOff)
    let cPP1 : BioCoreState :=
      { cPsh with pc := BitVec.ofNat 32 (0x5dc + cfg.subrOff),
                  regs := { cPsh.regs with X6 := BitVec.ofNat 32 bits2 } }
    let cPP : BioCoreState := { cPP1 with pc := pcAfterPP }
    have hPPEv : evalBioBlockSafe cfg.cid spInit.toNat (enc12PostPushOps cfg.subrOff) cPsh shPsh =
        some (cPP, shPsh) :=
      evalBioBlockSafe_cons (c₁ := cPP1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x6, show cPsh.regs.X6 = BitVec.ofNat 32 (bits + 24) from rfl, hSub32,
          bioSetReg_x6, show cPsh.pc = BitVec.ofNat 32 (0x5da + cfg.subrOff) from rfl,
          hShift 0x5da 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cPP1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cPP) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x6, bioGetReg_x0, show cPP1.regs.X6 = BitVec.ofNat 32 bits2 from rfl,
          hEq0, show cPP1.pc = BitVec.ofNat 32 (0x5dc + cfg.subrOff) from rfl,
          show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl]
        by_cases hz : bits2 = 0
        · simp only [cPP, pcAfterPP, hz, decide_true, ↓reduceIte,
            hShift 0x5dc 20 (by omega) (by omega) (by decide) (by decide)]
        · simp only [cPP, pcAfterPP, hz, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x5dc 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have himPsh : ImemMatchesImage (shPsh.imems.get cfg.cid) cfg.img := him
    have hspPsh : bioReadWord32 cfg.cid shPsh spInit = bioReadWord32 cfg.cid sh₀ spInit :=
      bioReadWord32_of_imem_eq cfg.cid rfl spInit (by decide)
    have hpaPsh : readBioWords cfg.cid shPsh polyABase 128 = polyA :=
      (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpa
    have hvbPsh : readBioWords cfg.cid shPsh vecBufBase 128 = vecBuf :=
      (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvb
    have ⟨hPP, _, _, _⟩ :=
      coreIoExec_bioBlock hok (enc12PostPushOps cfg.subrOff) (c₀ := cPsh) (sh₀ := shPsh)
        hnt hnp himPsh hChkPP hPPEv
    by_cases hz : bits2 = 0
    · have hpcZ : cPP.pc = BitVec.ofNat 32 (0x5f0 + cfg.subrOff) := by
        dsimp only [cPP, pcAfterPP]; simp [hz]
      let cZ : BioCoreState :=
        { cPP with pc := BitVec.ofNat 32 (0x5f4 + cfg.subrOff),
                   regs := { cPP.regs with X5 := 0#32 } }
      have hZ := coreIoExec_pureStep_at hok (0x5f0 + cfg.subrOff) _ 4 (c := cPP) (sh := shPsh)
        (c' := cZ) hpcZ hnt hnp himPsh hChkZ (by
          dsimp only [evalBioOp]
          rw [hpcZ, bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.zero_add, bioSetReg_x5,
            hShift 0x5f0 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cZ, BioRegs.set])
      obtain ⟨c₁, hA, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx71, hx81, hx91,
        hx101, hx111, hx271⟩ :=
        hAdv cZ shPsh 0#32 (BitVec.ofNat 32 bits2) rfl hnt hnp hx2 hx3 hx4 rfl rfl hx7 hx8 hx9
          hx10 hx11 hx27 himPsh
      have hStepSt : enc12StepState buf bits (polyA[k]'(by omega)) = (0#32, bits2, some buf1) := by
        dsimp only [enc12StepState]; rw [hStepEq, hBuf1Eq]
        simp only [hlt32, ↓reduceIte, show bits + 24 - 32 = bits2 from rfl, hz]
      rw [hStepSt]
      have hPushSeg := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hPush' hPP) hZ) hA
      have sAll : CoreStreamExec cfg.cid c₀ sh₀ [BioIoOp.fifoPush cfg.fifoId buf1] c₁ shPsh := by
        have s1 := (CoreStreamExec.of_coreIoExec hHead).trans
          (CoreStreamExec.env (sh₀' := shPushIn) rfl rfl
            (CoreStreamExec.of_coreIoExec (fun clks hcl => by
              have h := hPushSeg clks hcl
              rw [List.append_nil, List.append_nil, List.append_nil] at h; exact h)))
        rw [List.nil_append] at s1; exact s1
      exact ⟨c₁, shPsh, sAll, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx71, hx81, hx91,
        hx101, hx111, hx271, show bits2 < 32 by dsimp only [bits2]; omega, himPsh, hspPsh, hpaPsh,
          hvbPsh⟩
    · have hpcNz : cPP.pc = BitVec.ofNat 32 (0x5e0 + cfg.subrOff) := by
        dsimp only [cPP, pcAfterPP]; simp [hz]
      have hSub24 : 24#32 - BitVec.ofNat 32 bits2 = BitVec.ofNat 32 (24 - bits2) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hMod24 : (BitVec.ofNat 32 (24 - bits2)).toNat % 32 = 24 - bits2 := by
        rw [BitVec.toNat_ofNat]; omega
      obtain ⟨buf2, hbuf2⟩ : ∃ v : BitVec 32, p >>> (24 - bits2) = v := ⟨_, rfl⟩
      let cN1 : BioCoreState :=
        { cPP with pc := BitVec.ofNat 32 (0x5e4 + cfg.subrOff),
                   regs := { cPP.regs with X13 := 24#32 } }
      let cN2 : BioCoreState :=
        { cPP with pc := BitVec.ofNat 32 (0x5e8 + cfg.subrOff),
                   regs := { cPP.regs with X13 := BitVec.ofNat 32 (24 - bits2) } }
      let cN3 : BioCoreState :=
        { cPP with pc := BitVec.ofNat 32 (0x5ec + cfg.subrOff),
                   regs := { cPP.regs with X5 := buf2, X13 := BitVec.ofNat 32 (24 - bits2) } }
      let cN4 : BioCoreState := { cN3 with pc := BitVec.ofNat 32 (0x5f4 + cfg.subrOff) }
      have hNzEv : evalBioBlockSafe cfg.cid spInit.toNat (enc12RemNzOps cfg.subrOff) cPP shPsh =
          some (cN4, shPsh) :=
        evalBioBlockSafe_cons (c₁ := cN1) hpcNz (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpcNz, bioGetReg_x0, show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
            BitVec.zero_add, bioSetReg_x13,
            hShift 0x5e0 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cN1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cN2) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x13, bioGetReg_x6, show cN1.regs.X13 = 24#32 from rfl,
            show cN1.regs.X6 = BitVec.ofNat 32 bits2 from rfl, hSub24, bioSetReg_x13,
            show cN1.pc = BitVec.ofNat 32 (0x5e4 + cfg.subrOff) from rfl,
            hShift 0x5e4 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cN1, cN2, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cN3) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x12, bioGetReg_x13, show cN2.regs.X12 = p from rfl,
            show cN2.regs.X13 = BitVec.ofNat 32 (24 - bits2) from rfl, hMod24, hbuf2, bioSetReg_x5,
            show cN2.pc = BitVec.ofNat 32 (0x5e8 + cfg.subrOff) from rfl,
            hShift 0x5e8 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cN2, cN3, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cN4) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [show cN3.pc = BitVec.ofNat 32 (0x5ec + cfg.subrOff) from rfl,
            show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
            hShift 0x5ec 8 (by omega) (by omega) (by decide) (by decide), bioSetReg_x0])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨hNz, _, _, _⟩ :=
        coreIoExec_bioBlock hok (enc12RemNzOps cfg.subrOff) (c₀ := cPP) (sh₀ := shPsh)
          hnt hnp himPsh hChkNz hNzEv
      obtain ⟨c₁, hA, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx71, hx81, hx91,
        hx101, hx111, hx271⟩ :=
        hAdv cN4 shPsh buf2 (BitVec.ofNat 32 bits2) rfl hnt hnp hx2 hx3 hx4 rfl rfl hx7 hx8 hx9
          hx10 hx11 hx27 himPsh
      have hStepSt : enc12StepState buf bits (polyA[k]'(by omega)) = (buf2, bits2, some buf1) := by
        dsimp only [enc12StepState]; rw [hStepEq, hBuf1Eq]
        simp only [hlt32, ↓reduceIte, show bits + 24 - 32 = bits2 from rfl, hz, hbuf2]
      rw [hStepSt]
      have hPushSeg := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hPush' hPP) hNz) hA
      have sAll : CoreStreamExec cfg.cid c₀ sh₀ [BioIoOp.fifoPush cfg.fifoId buf1] c₁ shPsh := by
        have s1 := (CoreStreamExec.of_coreIoExec hHead).trans
          (CoreStreamExec.env (sh₀' := shPushIn) rfl rfl
            (CoreStreamExec.of_coreIoExec (fun clks hcl => by
              have h := hPushSeg clks hcl
              rw [List.append_nil, List.append_nil, List.append_nil] at h; exact h)))
        rw [List.nil_append] at s1; exact s1
      exact ⟨c₁, shPsh, sAll, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx71, hx81, hx91,
        hx101, hx111, hx271, show bits2 < 32 by dsimp only [bits2]; omega, himPsh, hspPsh, hpaPsh,
          hvbPsh⟩

/-- **Complete End-to-End `CoreStreamExec` for `.L_enc12_poly_a`** on BOTH Core 1 and Core 2:
reads `Z_ONE = 0x0013afb8#32` from `.rodata[2]`, canonicalizes and packs all 128 SWAR pairs of
`POLY_A` into `enc12PackWords polyA` pushed to `cfg.fifoId`, drains via `.L_wait_fifo_empty`, and
returns to `.L_cmd_loop` (`0x20`) with `MlKemCoreInv` preserved! -/
theorem enc12_poly_a_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x594 + cfg.subrOff))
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
    (hChkPro : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (enc12ProOps cfg.subrOff) = true)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (enc12HeadOps cfg.subrOff) = true)
    (hChkPush : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x5d8 + cfg.subrOff)
      (.ADD (fifoReg cfg.fifoId) .x0 .x5) 2 = true)
    (hChkPP : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (enc12PostPushOps cfg.subrOff) =
      true)
    (hChkNz : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (enc12RemNzOps cfg.subrOff) = true)
    (hChkZ : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x5f0 + cfg.subrOff)
      (.ADDI .x5 .x0 (.int64 0)) 4 = true)
    (hChkAdv : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (enc12AdvOps cfg.subrOff) = true)
    (hChkJWait : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x5fc + cfg.subrOff)
      (.JAL .x0 (.int64 (-(Int64.ofNat (1456 + cfg.subrOff))))) 4 = true)
    (hChkW1 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes 0x4c (.LUI .x10 (.int64 cfg.waitImm))
      4 = true)
    (hChkW2 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes 0x50 (.ADDI .x27 .x10 (.int64 0)) 4 =
      true)
    (hChkW3 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes 0x54 (.ADD .x10 .x0 .x30) 2 = true)
    (hChkW4 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes 0x56 (.JAL .x0 (.int64 (-54))) 2 =
      true)
    (hWaitOk : (cfg.waitMask &&& 0xff000000#32) ≠ 0#32) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀
        ((enc12PackWords polyA).map (BioIoOp.fifoPush cfg.fifoId) ++
          [.evWait cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase polyA vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x700 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hZOne : bioReadWord32 cfg.cid sh₀ (cfg.roBase + (8 : Int64).toBitVec.setWidth 32) =
      0x0013afb8#32 := by
    rw [show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl]
    exact (rodata_word_eq hok him 2 (by omega)).trans mlkemConstsWords_scalars.2.2.1
  obtain ⟨zOne, hzOne⟩ : ∃ v : BitVec 32, (0x0013afb8#32 : BitVec 32) = v := ⟨_, rfl⟩
  rw [hzOne] at hZOne
  let cP1 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x598 + cfg.subrOff),
                                      regs := { c₀.regs with X10 := polyABase } }
  let cP2 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x59c + cfg.subrOff),
                                      regs := { c₀.regs with X10 := polyABase, X11 := vecBufBase } }
  let cP3 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x5a0 + cfg.subrOff),
                                      regs := { c₀.regs with X10 := polyABase, X11 := vecBufBase },
                                      eventMask := zOne }
  let cP4 : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x5a2 + cfg.subrOff),
                                      regs :=
                { c₀.regs with X5 := 0#32, X10 := polyABase,
                                        X11 := vecBufBase },
                                      eventMask := zOne }
  let cP5 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x5a4 + cfg.subrOff),
                                      regs := { c₀.regs with X5 := 0#32, X6 := 0#32,
                                                             X10 := polyABase, X11 := vecBufBase },
                                      eventMask := zOne }
  let cP : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x5a8 + cfg.subrOff),
                                     regs := { c₀.regs with X5 := 0#32, X6 := 0#32, X7 := 32#32,
                                                            X10 := polyABase, X11 := vecBufBase },
                                     eventMask := zOne }
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat (enc12ProOps cfg.subrOff) c₀ sh₀ =
      some (cP, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cP1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x2, hx2, show spInit + (64 : Int64).toBitVec.setWidth 32 =
        polyABase by decide,
        bioSetReg_x10, hShift 0x594 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cP1.regs.X10 = polyABase from rfl,
        show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x11,
        show cP1.pc = BitVec.ofNat 32 (0x598 + cfg.subrOff) from rfl,
        hShift 0x598 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, cP2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, show cP2.regs.X8 = cfg.roBase from hx8, hZOne, bioSetReg_x27,
        show cP2.pc = BitVec.ofNat 32 (0x59c + cfg.subrOff) from rfl,
        hShift 0x59c 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
        bioSetReg_x5, show cP3.pc = BitVec.ofNat 32 (0x5a0 + cfg.subrOff) from rfl,
        hShift 0x5a0 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP3, cP4, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
        bioSetReg_x6, show cP4.pc = BitVec.ofNat 32 (0x5a2 + cfg.subrOff) from rfl,
        hShift 0x5a2 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP4, cP5, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl, BitVec.zero_add,
        bioSetReg_x7, show cP5.pc = BitVec.ofNat 32 (0x5a4 + cfg.subrOff) from rfl,
        hShift 0x5a4 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP5, cP, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPro, _, _, _⟩ :=
    coreIoExec_bioBlock hok (enc12ProOps cfg.subrOff) hnt hnp him hChkPro hProEv
  -- 128-word loop induction
  have hLoopAll : ∀ (k : Nat) (hk : k ≤ 128) (cK : BioCoreState) (shK : BioSharedState)
      (buf : BitVec 32) (bits : Nat),
      bits < 32 → cK.pc = BitVec.ofNat 32 (0x5a8 + cfg.subrOff) →
      cK.trapped = false → cK.pendingWb = none →
      cK.regs.X2 = spInit → cK.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cK.regs.X4 = mlkemQInv32Bv → cK.regs.X5 = buf →
      cK.regs.X6 = BitVec.ofNat 32 bits → cK.regs.X7 = 32#32 →
      cK.regs.X8 = cfg.roBase → cK.regs.X9 = mlkemMask16Bv →
      cK.regs.X10 = polyABase + BitVec.ofNat 32 (4 * k) →
      cK.regs.X11 = vecBufBase → cK.eventMask = 0x0013afb8#32 →
      ImemMatchesImage (shK.imems.get cfg.cid) cfg.img →
      readBioWords cfg.cid shK polyABase 128 = polyA →
      readBioWords cfg.cid shK vecBufBase 128 = vecBuf →
      ∃ (cL : BioCoreState) (shL : BioSharedState),
        CoreStreamExec cfg.cid cK shK
          ((enc12StreamFrom buf bits (polyA.drop k)).map (BioIoOp.fifoPush cfg.fifoId)) cL shL ∧
        (k < 128 → cL.pc = BitVec.ofNat 32 (0x5fc + cfg.subrOff)) ∧
        cL.trapped = false ∧ cL.pendingWb = none ∧
        cL.regs.X2 = spInit ∧ cL.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        cL.regs.X4 = mlkemQInv32Bv ∧ cL.regs.X8 = cfg.roBase ∧ cL.regs.X9 = mlkemMask16Bv ∧
        ImemMatchesImage (shL.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid shL spInit = bioReadWord32 cfg.cid shK spInit ∧
        readBioWords cfg.cid shL polyABase 128 = polyA ∧
        readBioWords cfg.cid shL vecBufBase 128 = vecBuf := by
    intro k hk
    induction hrem : 128 - k generalizing k with
    | zero =>
      intro cK shK buf bits _ _ hntK hnpK hx2K hx3K hx4K _ _ _ hx8K hx9K _ _ _ himK hpaK hvbK
      have hkEq : k = 128 := by omega
      subst hkEq
      refine ⟨cK, shK, by
          rw [List.drop_of_length_le (by omega : polyA.length ≤ 128), enc12StreamFrom, List.map_nil]
          exact .refl _ _,
        fun h => absurd h (by omega), hntK, hnpK, hx2K, hx3K, hx4K, hx8K, hx9K, himK, rfl, hpaK,
          hvbK⟩
    | succ r ih =>
      intro cK shK buf bits hbits hpcK hntK hnpK hx2K hx3K hx4K hx5K hx6K hx7K hx8K hx9K
        hx10K hx11K hx27K himK hpaK hvbK
      have hkLt : k < 128 := by omega
      obtain ⟨cM, shM, hIter, hpcM, hntM, hnpM, hx2M, hx3M, hx4M, hx5M, hx6M, hx7M, hx8M, hx9M,
        hx10M, hx11M, hx27M, hbitsM, himM, hspM, hpaM, hvbM⟩ :=
        enc12_iter_stream hok hkLt hbits hoffLt hpcK hntK hnpK hx2K hx3K hx4K hx5K hx6K hx7K hx8K
          hx9K hx10K hx11K hx27K himK hpaL hpaK hvbK hChkH hChkPush hChkPP hChkNz hChkZ hChkAdv
      have hDropStep : polyA.drop k = (polyA[k]'(by omega)) :: polyA.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      let st := enc12StepState buf bits (polyA[k]'(by omega))
      have hStreamStep : ∀ (ws : List (BitVec 32)),
          (enc12StreamFrom buf bits ((polyA[k]'(by omega)) :: ws)).map (BioIoOp.fifoPush cfg.fifoId)
            =
          (match st.2.2 with | none => [] | some v => [BioIoOp.fifoPush cfg.fifoId v]) ++
          (enc12StreamFrom st.1 st.2.1 ws).map (BioIoOp.fifoPush cfg.fifoId) := by
        intro ws
        change (match st.2.2 with
          | none => enc12StreamFrom st.1 st.2.1 ws
          | some v => v :: enc12StreamFrom st.1 st.2.1 ws).map (BioIoOp.fifoPush cfg.fifoId) = _
        cases st.2.2 <;> rfl
      cases r with
      | zero =>
        have hk127 : k = 127 := by omega
        subst hk127
        have hStreamEq : (enc12StreamFrom buf bits (polyA.drop 127)).map
          (BioIoOp.fifoPush cfg.fifoId) =
            (match st.2.2 with | none => [] | some v => [BioIoOp.fifoPush cfg.fifoId v]) := by
          rw [hDropStep, hStreamStep, List.drop_of_length_le (by omega : polyA.length ≤ 128),
            enc12StreamFrom, List.map_nil, List.append_nil]
        refine ⟨cM, shM, by rw [hStreamEq]; exact hIter, fun _ => by simpa using hpcM,
          hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M, himM, hspM, hpaM, hvbM⟩
      | succ r' =>
        have hk1Lt : k + 1 < 128 := by omega
        obtain ⟨cL, shL, hRest, hpcL, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L,
          himL, hspL, hpaL', hvbL'⟩ :=
          ih (k + 1) (by omega) (by omega) cM shM st.1 st.2.1 hbitsM (by simpa [hk1Lt] using hpcM)
            hntM hnpM hx2M hx3M hx4M hx5M hx6M hx7M hx8M hx9M hx10M hx11M hx27M himM hpaM hvbM
        refine ⟨cL, shL, by rw [hDropStep, hStreamStep]; exact hIter.trans hRest,
          fun _ => hpcL hk1Lt, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L, himL, hspL.trans hspM,
          hpaL', hvbL'⟩
  obtain ⟨cL, shL, hLoop, hpcL, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L, himL, hspL, hpaL',
    hvbL'⟩ :=
    hLoopAll 0 (by omega) cP sh₀ 0#32 0 (by omega) rfl hnt hnp hx2 hx3 hx4 rfl rfl rfl hx8 hx9
      (by simp [cP]) rfl (by simpa [cP] using hzOne.symm) him hpa hvb
  have hpc5fc : cL.pc = BitVec.ofNat 32 (0x5fc + cfg.subrOff) := hpcL (by omega)
  let cW0 : BioCoreState := { cL with pc := 0x4c#32 }
  have hJWait := coreIoExec_pureStep_at hok (0x5fc + cfg.subrOff) _ 4 (c := cL) (sh := shL)
    (c' := cW0) hpc5fc hntL hnpL himL hChkJWait (by
      dsimp only [evalBioOp]
      have hSub := bv32_pc_sub_imm (0x5fc + cfg.subrOff) (1456 + cfg.subrOff)
        (by omega) (by omega) (by omega) (by omega)
      rw [show 0x5fc + cfg.subrOff - (1456 + cfg.subrOff) = 0x4c by omega] at hSub
      rw [hpc5fc, hSub, bioSetReg_x0])
  let shWait : BioSharedState :=
    { shL with fifos := emptyFifos, eventBits := 0#24, fifoEvents := { eqMask := 0xff#8 } }
  have hAgg : shWait.aggregatedEvents = 0xff000000#32 := by
    change evalFifoEventBits emptyFifos { eqMask := 0xff#8 } ++ 0#24 = 0xff000000#32
    decide
  have hReady : (cfg.waitMask &&& shWait.aggregatedEvents) ≠ 0#32 := by rw [hAgg]; exact hWaitOk
  obtain ⟨c₁, hWait, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx81, hx91⟩ :=
    wait_fifo_empty_exec hok (c₀ := cW0) (sh₀ := shWait) rfl hntL hnpL himL hReady
      hChkW1 hChkW2 hChkW3 hChkW4
  rw [hAgg] at hWait
  have hFull : CoreStreamExec cfg.cid c₀ sh₀
      ((enc12PackWords polyA).map (BioIoOp.fifoPush cfg.fifoId) ++
        [.evWait cfg.waitMask 0xff000000#32]) c₁ shWait := by
    rw [List.drop_zero] at hLoop
    have s1 := ((CoreStreamExec.of_coreIoExec hPro).trans hLoop).trans
      ((CoreStreamExec.of_coreIoExec hJWait).trans
        (CoreStreamExec.env (sh₀' := shWait) rfl rfl (CoreStreamExec.of_coreIoExec hWait)))
    rw [List.nil_append, List.nil_append] at s1
    exact s1
  have hsp1 : bioReadWord32 cfg.cid shWait spInit = BitVec.ofNat 32 phase :=
    (bioReadWord32_of_imem_eq cfg.cid rfl spInit (by decide)).trans (hspL.trans hsp)
  have hpa1 : readBioWords cfg.cid shWait polyABase 128 = polyA :=
    (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpaL'
  have hvb1 : readBioWords cfg.cid shWait vecBufBase 128 = vecBuf :=
    (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvbL'
  exact ⟨c₁, shWait, hFull, hpc1, hnt1, hnp1, hx21.trans hx2L, hx31.trans hx3L,
    hx41.trans hx4L, hx81.trans hx8L, hx91.trans hx9L, himL, hph, hsp1, hpaL, hvbL, hpa1, hvb1⟩

/-! ## 2. `.L_comp_pack` (`0x600..0x698 + subrOff → 0x4c → 0x20`) -/

/-- Exact compressed value of 16-bit coefficient `c` for `d ∈ {4, 10}` (matches
`compressShiftMul_eq` from `MlKemPlantardMath`!). -/
def compCoeffBv (d : Nat) (c : BitVec 16) : BitVec 32 :=
  let mBv : BitVec 32 := 0x0013afb8#32
  let c32 := c.zeroExtend 32
  if d = 10 then
    ((((c32 <<< 10) + 1664#32).zeroExtend 64 * mBv.zeroExtend 64) >>> 32).setWidth 32 &&& 1023#32
  else
    ((((c32 <<< 4) + 1664#32).zeroExtend 64 * mBv.zeroExtend 64) >>> 32).setWidth 32 &&& 15#32

/-- Pure functional spec of 1 step of `.L_comp_pack` (`d ∈ {4, 10}`, `bits < 32`). -/
def compStepState (d : Nat) (buf : BitVec 32) (bits : Nat) (c : BitVec 16) :
    BitVec 32 × Nat × Option (BitVec 32) :=
  let v := compCoeffBv d c
  let buf1 := buf ||| (v <<< bits)
  let bits1 := bits + d
  if bits1 < 32 then (buf1, bits1, none)
  else
    let bits2 := bits1 - 32
    let buf2 := if bits2 = 0 then 0#32 else v >>> (d - bits2)
    (buf2, bits2, some buf1)

/-- Exact list of compressed 32-bit words emitted by `.L_comp_pack` on `polyA` (`80` words for
`d = 10`, `32` words for `d = 4`). -/
def compStreamFrom (d : Nat) (buf : BitVec 32) (bits : Nat) : List (BitVec 16) → List (BitVec 32)
  | [] => []
  | c :: cs =>
    let (buf', bits', out) := compStepState d buf bits c
    match out with
    | none => compStreamFrom d buf' bits' cs
    | some v => v :: compStreamFrom d buf' bits' cs

def polyHalves (polyA : List (BitVec 32)) : List (BitVec 16) :=
  List.ofFn fun i : Fin 256 => getPolyHalf polyA i.val

theorem polyHalves_length (polyA : List (BitVec 32)) :
    (polyHalves polyA).length = 256 := List.length_ofFn

theorem polyHalves_getElem (polyA : List (BitVec 32)) (i : Nat) (hi : i < 256) :
    (polyHalves polyA)[i]'(by rw [polyHalves_length]; exact hi) = getPolyHalf polyA i := by
  simp only [polyHalves, List.getElem_ofFn]

def compPackWords (d : Nat) (polyA : List (BitVec 32)) : List (BitVec 32) :=
  compStreamFrom d 0#32 0 (polyHalves polyA)

/-- Exact pure instruction blocks of `.L_comp_pack` (`0x600..0x698 + subrOff`). -/
noncomputable def compProOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x600 + off, .ADD .x6 .x0 .x10, 2),
   (0x602 + off, .SW .x11 ⟨.x2, .int64 12⟩, 2),
   (0x604 + off, .ADDI .x15 .x2 (.int64 64), 2),
   (0x606 + off, .ADDI .x12 .x0 (.int64 0), 2),
   (0x608 + off, .ADDI .x5 .x15 (.int64 512), 4),
   (0x60c + off, .ADDI .x13 .x0 (.int64 0), 2),
   (0x60e + off, .ADDI .x27 .x0 (.int64 0), 2),
   (0x610 + off, .LW .x14 ⟨.x8, .int64 36⟩, 2),
   (0x612 + off, .ADDI .x10 .x0 (.int64 10), 2),
   (0x614 + off, .BNE .x6 .x10 (.int64 8), 4)]

noncomputable def compHeadOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x61c + off, .LHU .x10 ⟨.x15, .int64 0⟩, 4),
   (0x620 + off, .ADDI .x7 .x0 (.int64 10), 4),
   (0x624 + off, .BEQ .x6 .x7 (.int64 20), 4)]

def compD4Ops (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x628 + off, .SLLI .x10 .x10 4, 4),
   (0x62c + off, .ADDI .x10 .x10 (.int64 1664), 4),
   (0x630 + off, .MULHU .x10 .x10 .x14, 4),
   (0x634 + off, .ANDI .x10 .x10 (.int64 15), 2),
   (0x636 + off, .JAL .x0 (.int64 18), 2)]

def compD10Ops (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x638 + off, .SLLI .x10 .x10 10, 4),
   (0x63c + off, .ADDI .x10 .x10 (.int64 1664), 4),
   (0x640 + off, .MULHU .x10 .x10 .x14, 4),
   (0x644 + off, .ANDI .x10 .x10 (.int64 1023), 4)]

def compInsOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x648 + off, .SLL .x7 .x10 .x13, 4),
   (0x64c + off, .OR .x12 .x12 .x7, 4),
   (0x650 + off, .ADD .x13 .x13 .x6, 4),
   (0x654 + off, .ADDI .x7 .x0 (.int64 32), 4),
   (0x658 + off, .BLT .x13 .x7 (.int64 44), 4)]

noncomputable def compFoCheckOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x65c + off, .LW .x26 ⟨.x2, .int64 12⟩, 4),
   (0x660 + off, .BNE .x26 .x0 (.int64 8), 4)]

noncomputable def compShiftHeadOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x674 + off, .ADDI .x13 .x13 (.int64 (-32)), 4),
   (0x678 + off, .ADDI .x12 .x0 (.int64 0), 2),
   (0x67a + off, .BEQ .x13 .x0 (.int64 10), 2)]

def compShiftNzOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x67c + off, .SUB .x7 .x6 .x13, 4),
   (0x680 + off, .SRL .x12 .x10 .x7, 4)]

def compAdvOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x684 + off, .ADDI .x15 .x15 (.int64 2), 4),
   (0x688 + off, .BNE .x15 .x5 (.int64 (-108)), 4)]

private theorem comp_pack_to_ins {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {d i bits : Nat}
    {buf c32 mBv vComp : BitVec 32} {c16 : BitVec 16}
    (hd : d = 4 ∨ d = 10) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x61c + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx5 : c₀.regs.X5 = vecBufBase)
    (hx6 : c₀.regs.X6 = BitVec.ofNat 32 d) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv) (hx12 : c₀.regs.X12 = buf)
    (hx13 : c₀.regs.X13 = BitVec.ofNat 32 bits) (hx14 : c₀.regs.X14 = 0x0013afb8#32)
    (hx15 : c₀.regs.X15 = polyABase + BitVec.ofNat 32 (2 * i))
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hc32 : c16.zeroExtend 32 = c32) (hmBv : (0x0013afb8#32 : BitVec 32) = mBv)
    (hvComp : compCoeffBv d c16 = vComp)
    (hReadC : (bioReadHalf cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (2 * i) +
      (0 : Int64).toBitVec.setWidth 32)).zeroExtend 32 = c32)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compHeadOps cfg.subrOff) = true)
    (hChkD4 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compD4Ops cfg.subrOff) = true)
    (hChkD10 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compD10Ops cfg.subrOff) = true) :
    ∃ (cI : BioCoreState),
      CoreStreamExec cfg.cid c₀ sh₀ [] cI sh₀ ∧
      cI.pc = BitVec.ofNat 32 (0x648 + cfg.subrOff) ∧ cI.trapped = false ∧
      cI.pendingWb = none ∧ cI.regs.X2 = spInit ∧ cI.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      cI.regs.X4 = mlkemQInv32Bv ∧ cI.regs.X5 = vecBufBase ∧
      cI.regs.X6 = BitVec.ofNat 32 d ∧ cI.regs.X8 = cfg.roBase ∧
      cI.regs.X9 = mlkemMask16Bv ∧ cI.regs.X10 = vComp ∧ cI.regs.X12 = buf ∧
      cI.regs.X13 = BitVec.ofNat 32 bits ∧ cI.regs.X14 = 0x0013afb8#32 ∧
      cI.regs.X15 = polyABase + BitVec.ofNat 32 (2 * i) := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x700 → sz < 64 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  rcases hd with rfl | rfl
  · obtain ⟨s1, hs1⟩ : ∃ v : BitVec 32, c32 <<< 4 = v := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ v : BitVec 32, s1 + 1664#32 = v := ⟨_, rfl⟩
    obtain ⟨s3, hs3⟩ : ∃ v : BitVec 32,
        ((s2.zeroExtend 64 * mBv.zeroExtend 64) >>> 32).setWidth 32 = v := ⟨_, rfl⟩
    have hs4 : s3 &&& 15#32 = vComp := by
      rw [← hvComp, ← hs3, ← hs2, ← hs1, ← hc32, ← hmBv]
      simp [compCoeffBv]
    let cH1 : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (0x620 + cfg.subrOff), regs := { c₀.regs with X10 := c32 } }
    let cH2 : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (0x624 + cfg.subrOff),
                regs := { c₀.regs with X7 := 10#32, X10 := c32 } }
    let cH3 : BioCoreState := { cH2 with pc := BitVec.ofNat 32 (0x628 + cfg.subrOff) }
    have hEvH : evalBioBlockSafe cfg.cid spInit.toNat (compHeadOps cfg.subrOff) c₀ sh₀ =
        some (cH3, sh₀) :=
      evalBioBlockSafe_cons (c₁ := cH1) hpc (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc, bioGetReg_x15, hx15, hReadC, bioSetReg_x10,
          hShift 0x61c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cH1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cH2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x0, show (10 : Int64).toBitVec.setWidth 32 = 10#32 from rfl, BitVec.zero_add,
          bioSetReg_x7, show cH1.pc = BitVec.ofNat 32 (0x620 + cfg.subrOff) from rfl,
          hShift 0x620 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cH1, cH2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cH3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x6, bioGetReg_x7, show cH2.regs.X6 = 4#32 from hx6,
          show cH2.regs.X7 = 10#32 from rfl, show (4#32 == 10#32) = false by decide,
          show cH2.pc = BitVec.ofNat 32 (0x624 + cfg.subrOff) from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte,
          hShift 0x624 4 (by omega) (by omega) (by decide) (by decide), cH3])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hH, _, _, _⟩ :=
      coreIoExec_bioBlock hok (compHeadOps cfg.subrOff) hnt hnp him hChkH hEvH
    let cD1 : BioCoreState :=
      { cH3 with pc := BitVec.ofNat 32 (0x62c + cfg.subrOff),
                 regs := { cH3.regs with X10 := s1 } }
    let cD2 : BioCoreState :=
      { cH3 with pc := BitVec.ofNat 32 (0x630 + cfg.subrOff),
                 regs := { cH3.regs with X10 := s2 } }
    let cD3 : BioCoreState :=
      { cH3 with pc := BitVec.ofNat 32 (0x634 + cfg.subrOff),
                 regs := { cH3.regs with X10 := s3 } }
    let cD4 : BioCoreState :=
      { cH3 with pc := BitVec.ofNat 32 (0x636 + cfg.subrOff),
                 regs := { cH3.regs with X10 := vComp } }
    let cD5 : BioCoreState := { cD4 with pc := BitVec.ofNat 32 (0x648 + cfg.subrOff) }
    have hEvD : evalBioBlockSafe cfg.cid spInit.toNat (compD4Ops cfg.subrOff) cH3 sh₀ =
        some (cD5, sh₀) :=
      evalBioBlockSafe_cons (c₁ := cD1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cH3.regs.X10 = c32 from rfl, ite_eq_left (by omega : 4 < 32),
          hs1, bioSetReg_x10, show cH3.pc = BitVec.ofNat 32 (0x628 + cfg.subrOff) from rfl,
          hShift 0x628 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cD1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cD2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cD1.regs.X10 = s1 from rfl,
          show (1664 : Int64).toBitVec.setWidth 32 = 1664#32 from rfl, hs2, bioSetReg_x10,
          show cD1.pc = BitVec.ofNat 32 (0x62c + cfg.subrOff) from rfl,
          hShift 0x62c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cD1, cD2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cD3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x14, show cD2.regs.X10 = s2 from rfl,
          show cD2.regs.X14 = mBv from hx14.trans hmBv, hs3, bioSetReg_x10,
          show cD2.pc = BitVec.ofNat 32 (0x630 + cfg.subrOff) from rfl,
          hShift 0x630 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cD2, cD3, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cD4) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cD3.regs.X10 = s3 from rfl,
          show (15 : Int64).toBitVec.setWidth 32 = 15#32 from rfl, hs4, bioSetReg_x10,
          show cD3.pc = BitVec.ofNat 32 (0x634 + cfg.subrOff) from rfl,
          hShift 0x634 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cD3, cD4, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cD5) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [show cD4.pc = BitVec.ofNat 32 (0x636 + cfg.subrOff) from rfl,
          show (18 : Int64).toBitVec.setWidth 32 = 18#32 from rfl,
          hShift 0x636 18 (by omega) (by omega) (by decide) (by decide), bioSetReg_x0])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hD, _, _, _⟩ :=
      coreIoExec_bioBlock hok (compD4Ops cfg.subrOff) (c₀ := cH3) hnt hnp him hChkD4 hEvD
    exact ⟨cD5, (CoreStreamExec.of_coreIoExec hH).trans (CoreStreamExec.of_coreIoExec hD),
      rfl, hnt, hnp, hx2, hx3, hx4, hx5, hx6, hx8, hx9, rfl, hx12, hx13, hx14, hx15⟩
  · obtain ⟨s1, hs1⟩ : ∃ v : BitVec 32, c32 <<< 10 = v := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ v : BitVec 32, s1 + 1664#32 = v := ⟨_, rfl⟩
    obtain ⟨s3, hs3⟩ : ∃ v : BitVec 32,
        ((s2.zeroExtend 64 * mBv.zeroExtend 64) >>> 32).setWidth 32 = v := ⟨_, rfl⟩
    have hs4 : s3 &&& 1023#32 = vComp := by
      rw [← hvComp, ← hs3, ← hs2, ← hs1, ← hc32, ← hmBv]
      simp [compCoeffBv]
    let cH1 : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (0x620 + cfg.subrOff), regs := { c₀.regs with X10 := c32 } }
    let cH2 : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (0x624 + cfg.subrOff),
                regs := { c₀.regs with X7 := 10#32, X10 := c32 } }
    let cH3 : BioCoreState := { cH2 with pc := BitVec.ofNat 32 (0x638 + cfg.subrOff) }
    have hEvH : evalBioBlockSafe cfg.cid spInit.toNat (compHeadOps cfg.subrOff) c₀ sh₀ =
        some (cH3, sh₀) :=
      evalBioBlockSafe_cons (c₁ := cH1) hpc (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc, bioGetReg_x15, hx15, hReadC, bioSetReg_x10,
          hShift 0x61c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cH1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cH2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x0, show (10 : Int64).toBitVec.setWidth 32 = 10#32 from rfl, BitVec.zero_add,
          bioSetReg_x7, show cH1.pc = BitVec.ofNat 32 (0x620 + cfg.subrOff) from rfl,
          hShift 0x620 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cH1, cH2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cH3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x6, bioGetReg_x7, show cH2.regs.X6 = 10#32 from hx6,
          show cH2.regs.X7 = 10#32 from rfl, beq_self_eq_true,
          show cH2.pc = BitVec.ofNat 32 (0x624 + cfg.subrOff) from rfl,
          show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl]
        simp only [↓reduceIte, hShift 0x624 20 (by omega) (by omega) (by decide) (by decide), cH3])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hH, _, _, _⟩ :=
      coreIoExec_bioBlock hok (compHeadOps cfg.subrOff) hnt hnp him hChkH hEvH
    let cD1 : BioCoreState :=
      { cH3 with pc := BitVec.ofNat 32 (0x63c + cfg.subrOff),
                 regs := { cH3.regs with X10 := s1 } }
    let cD2 : BioCoreState :=
      { cH3 with pc := BitVec.ofNat 32 (0x640 + cfg.subrOff),
                 regs := { cH3.regs with X10 := s2 } }
    let cD3 : BioCoreState :=
      { cH3 with pc := BitVec.ofNat 32 (0x644 + cfg.subrOff),
                 regs := { cH3.regs with X10 := s3 } }
    let cD4 : BioCoreState :=
      { cH3 with pc := BitVec.ofNat 32 (0x648 + cfg.subrOff),
                 regs := { cH3.regs with X10 := vComp } }
    have hEvD : evalBioBlockSafe cfg.cid spInit.toNat (compD10Ops cfg.subrOff) cH3 sh₀ =
        some (cD4, sh₀) :=
      evalBioBlockSafe_cons (c₁ := cD1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cH3.regs.X10 = c32 from rfl, ite_eq_left (by omega : 10 < 32),
          hs1, bioSetReg_x10, show cH3.pc = BitVec.ofNat 32 (0x638 + cfg.subrOff) from rfl,
          hShift 0x638 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cD1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cD2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cD1.regs.X10 = s1 from rfl,
          show (1664 : Int64).toBitVec.setWidth 32 = 1664#32 from rfl, hs2, bioSetReg_x10,
          show cD1.pc = BitVec.ofNat 32 (0x63c + cfg.subrOff) from rfl,
          hShift 0x63c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cD1, cD2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cD3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x14, show cD2.regs.X10 = s2 from rfl,
          show cD2.regs.X14 = mBv from hx14.trans hmBv, hs3, bioSetReg_x10,
          show cD2.pc = BitVec.ofNat 32 (0x640 + cfg.subrOff) from rfl,
          hShift 0x640 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cD2, cD3, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cD4) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cD3.regs.X10 = s3 from rfl,
          show (1023 : Int64).toBitVec.setWidth 32 = 1023#32 from rfl, hs4, bioSetReg_x10,
          show cD3.pc = BitVec.ofNat 32 (0x644 + cfg.subrOff) from rfl,
          hShift 0x644 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cD3, cD4, BioRegs.set])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hD, _, _, _⟩ :=
      coreIoExec_bioBlock hok (compD10Ops cfg.subrOff) (c₀ := cH3) hnt hnp him hChkD10 hEvD
    exact ⟨cD4, (CoreStreamExec.of_coreIoExec hH).trans (CoreStreamExec.of_coreIoExec hD),
      rfl, hnt, hnp, hx2, hx3, hx4, hx5, hx6, hx8, hx9, rfl, hx12, hx13, hx14, hx15⟩

/-- Exact single halfword iteration `i → i + 1` of `.L_comp_pack` (`d ∈ {4, 10}`, push mode
`foFlag = 0#32`, `CoreStreamExec`, 0 or 1 FIFO push). -/
theorem comp_pack_iter_push {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {d i bits : Nat}
    {buf : BitVec 32} {polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10) (hi : i < 256) (hbits : bits < 32) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x61c + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx5 : c₀.regs.X5 = vecBufBase)
    (hx6 : c₀.regs.X6 = BitVec.ofNat 32 d) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv) (hx12 : c₀.regs.X12 = buf)
    (hx13 : c₀.regs.X13 = BitVec.ofNat 32 bits) (hx14 : c₀.regs.X14 = 0x0013afb8#32)
    (hx15 : c₀.regs.X15 = polyABase + BitVec.ofNat 32 (2 * i))
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hsp12 : bioReadWord32 cfg.cid sh₀ (spInit + 12#32) = 0#32)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compHeadOps cfg.subrOff) = true)
    (hChkD4 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compD4Ops cfg.subrOff) = true)
    (hChkD10 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compD10Ops cfg.subrOff) = true)
    (hChkIns : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compInsOps cfg.subrOff) = true)
    (hChkFo : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compFoCheckOps cfg.subrOff) = true)
    (hChkPush : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x664 + cfg.subrOff)
      (.ADD (fifoReg cfg.fifoId) .x0 .x12) 2 = true)
    (hChkJSh : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x666 + cfg.subrOff)
      (.JAL .x0 (.int64 14)) 2 = true)
    (hChkShH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compShiftHeadOps cfg.subrOff) =
      true)
    (hChkShNz : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compShiftNzOps cfg.subrOff) =
      true)
    (hChkAdv : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compAdvOps cfg.subrOff) = true) :
    let st := compStepState d buf bits (getPolyHalf polyA i)
    let ops : List BioIoOp :=
      match st.2.2 with | none => [] | some v => [BioIoOp.fifoPush cfg.fifoId v]
    let nextPc := BitVec.ofNat 32 (if i + 1 < 256 then 0x61c + cfg.subrOff else 0x68c + cfg.subrOff)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ ops c₁ sh₁ ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X5 = vecBufBase ∧
      c₁.regs.X6 = BitVec.ofNat 32 d ∧ c₁.regs.X8 = cfg.roBase ∧
      c₁.regs.X9 = mlkemMask16Bv ∧ c₁.regs.X12 = st.1 ∧
      c₁.regs.X13 = BitVec.ofNat 32 st.2.1 ∧ c₁.regs.X14 = 0x0013afb8#32 ∧
      c₁.regs.X15 = polyABase + BitVec.ofNat 32 (2 * (i + 1)) ∧ st.2.1 < 32 ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      bioReadWord32 cfg.cid sh₁ (spInit + 12#32) = 0#32 ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x700 → sz < 64 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hEvenPc : ∀ a, a < 0x700 → a % 2 = 0 →
      BitVec.ofNat 32 (a + cfg.subrOff) &&& ~~~1#32 = BitVec.ofNat 32 (a + cfg.subrOff) := by
    intro a ha h2
    have h1 := bv32_nextPc_even (a + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  obtain ⟨c16, hc16⟩ : ∃ v : BitVec 16, getPolyHalf polyA i = v := ⟨_, rfl⟩
  obtain ⟨c32, hc32⟩ : ∃ v : BitVec 32, c16.zeroExtend 32 = v := ⟨_, rfl⟩
  obtain ⟨mBv, hmBv⟩ : ∃ v : BitVec 32, (0x0013afb8#32 : BitVec 32) = v := ⟨_, rfl⟩
  obtain ⟨vComp, hvComp⟩ : ∃ v : BitVec 32, compCoeffBv d c16 = v := ⟨_, rfl⟩
  have hReadC : (bioReadHalf cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (2 * i) +
      (0 : Int64).toBitVec.setWidth 32)).zeroExtend 32 = c32 := by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      bioReadHalf_polyA cfg.cid sh₀ polyA i hi hpaL hpa, hc16, hc32]
  -- Phase 1: load c16, branch on d = 10 vs d = 4, reach 0x648 with X10 = vComp
  obtain ⟨cI, sToIns, hpcI, hntI, hnpI, hx2I, hx3I, hx4I, hx5I, hx6I, hx8I, hx9I,
    hx10I, hx12I, hx13I, hx14I, hx15I⟩ :=
    comp_pack_to_ins hok hd hoffLt hpc hnt hnp hx2 hx3 hx4 hx5 hx6 hx8 hx9 hx12 hx13 hx14 hx15 him
      hc32 hmBv hvComp hReadC hChkH hChkD4 hChkD10
  -- Phase 2: insert vComp into (buf, bits)
  have hdLe : d ≤ 10 := by rcases hd with rfl | rfl <;> omega
  obtain ⟨vs, hvs⟩ : ∃ v : BitVec 32, vComp <<< bits = v := ⟨_, rfl⟩
  obtain ⟨buf1, hbuf1⟩ : ∃ v : BitVec 32, buf ||| vs = v := ⟨_, rfl⟩
  have hBitsMod : (BitVec.ofNat 32 bits).toNat % 32 = bits := by rw [BitVec.toNat_ofNat]; omega
  have hAddD : BitVec.ofNat 32 bits + BitVec.ofNat 32 d = BitVec.ofNat 32 (bits + d) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hSlt32 : (BitVec.ofNat 32 (bits + d)).slt 32#32 = decide (bits + d < 32) :=
    bv32_slt_32 (bits + d) (by omega)
  let pcAfterI :=
    BitVec.ofNat 32 (if bits + d < 32 then 0x684 + cfg.subrOff else 0x65c + cfg.subrOff)
  let cI1 : BioCoreState := { cI with pc := BitVec.ofNat 32 (0x64c + cfg.subrOff),
                                      regs := { cI.regs with X7 := vs } }
  let cI2 : BioCoreState := { cI with pc := BitVec.ofNat 32 (0x650 + cfg.subrOff),
                                      regs := { cI.regs with X7 := vs, X12 := buf1 } }
  let cI3 : BioCoreState := { cI with pc := BitVec.ofNat 32 (0x654 + cfg.subrOff),
                                      regs := { cI.regs with X7 := vs, X12 := buf1,
                                                             X13 := BitVec.ofNat 32 (bits + d) } }
  let cI4 : BioCoreState := { cI with pc := BitVec.ofNat 32 (0x658 + cfg.subrOff),
                                      regs := { cI.regs with X7 := 32#32, X12 := buf1,
                                                             X13 := BitVec.ofNat 32 (bits + d) } }
  let cI5 : BioCoreState := { cI4 with pc := pcAfterI }
  have hEvIns : evalBioBlockSafe cfg.cid spInit.toNat (compInsOps cfg.subrOff) cI sh₀ =
      some (cI5, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cI1) hpcI (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcI, bioGetReg_x10, bioGetReg_x13, hx10I, hx13I, hBitsMod, hvs, bioSetReg_x7,
        hShift 0x648 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cI1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cI2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x7, show cI1.regs.X12 = buf from hx12I,
        show cI1.regs.X7 = vs from rfl, hbuf1, bioSetReg_x12,
        show cI1.pc = BitVec.ofNat 32 (0x64c + cfg.subrOff) from rfl,
        hShift 0x64c 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cI1, cI2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cI3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x13, bioGetReg_x6, show cI2.regs.X13 = BitVec.ofNat 32 bits from hx13I,
        show cI2.regs.X6 = BitVec.ofNat 32 d from hx6I, hAddD, bioSetReg_x13,
        show cI2.pc = BitVec.ofNat 32 (0x650 + cfg.subrOff) from rfl,
        hShift 0x650 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cI2, cI3, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cI4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl, BitVec.zero_add,
        bioSetReg_x7, show cI3.pc = BitVec.ofNat 32 (0x654 + cfg.subrOff) from rfl,
        hShift 0x654 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cI3, cI4, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cI5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x13, bioGetReg_x7, show cI4.regs.X13 = BitVec.ofNat 32 (bits + d) from rfl,
        show cI4.regs.X7 = 32#32 from rfl, hSlt32,
        show cI4.pc = BitVec.ofNat 32 (0x658 + cfg.subrOff) from rfl,
        show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl]
      by_cases hlt : bits + d < 32
      · simp only [cI5, pcAfterI, hlt, decide_true, ↓reduceIte,
          hShift 0x658 44 (by omega) (by omega) (by decide) (by decide)]
      · simp only [cI5, pcAfterI, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
          hShift 0x658 4 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hIns, _, _, _⟩ :=
    coreIoExec_bioBlock hok (compInsOps cfg.subrOff) (c₀ := cI) hntI hnpI him hChkIns hEvIns
  have hBuf1Eq : buf ||| (vComp <<< bits) = buf1 := by rw [hvs, hbuf1]
  -- Loop advance helper at 0x684..0x688
  have hAdv : ∀ (cN : BioCoreState) (shN : BioSharedState) (r12 r13 : BitVec 32),
      cN.pc = BitVec.ofNat 32 (0x684 + cfg.subrOff) →
      cN.trapped = false → cN.pendingWb = none →
      cN.regs.X2 = spInit → cN.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cN.regs.X4 = mlkemQInv32Bv → cN.regs.X5 = vecBufBase →
      cN.regs.X6 = BitVec.ofNat 32 d → cN.regs.X8 = cfg.roBase →
      cN.regs.X9 = mlkemMask16Bv → cN.regs.X12 = r12 → cN.regs.X13 = r13 →
      cN.regs.X14 = 0x0013afb8#32 → cN.regs.X15 = polyABase + BitVec.ofNat 32 (2 * i) →
      ImemMatchesImage (shN.imems.get cfg.cid) cfg.img →
      ∃ c₁ : BioCoreState,
        CoreStreamExec cfg.cid cN shN [] c₁ shN ∧
        c₁.pc = BitVec.ofNat 32 (if i + 1 < 256 then 0x61c + cfg.subrOff else 0x68c + cfg.subrOff) ∧
        c₁.trapped = false ∧ c₁.pendingWb = none ∧
        c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X5 = vecBufBase ∧
        c₁.regs.X6 = BitVec.ofNat 32 d ∧ c₁.regs.X8 = cfg.roBase ∧
        c₁.regs.X9 = mlkemMask16Bv ∧ c₁.regs.X12 = r12 ∧ c₁.regs.X13 = r13 ∧
        c₁.regs.X14 = 0x0013afb8#32 ∧ c₁.regs.X15 = polyABase + BitVec.ofNat 32 (2 * (i + 1)) := by
    intro cN shN r12 r13 hpcN hntN hnpN hx2N hx3N hx4N hx5N hx6N hx8N hx9N hx12N hx13N hx14N hx15N
      himN
    have hAdd2 : polyABase + BitVec.ofNat 32 (2 * i) + 2#32 =
        polyABase + BitVec.ofNat 32 (2 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBne2 : (polyABase + BitVec.ofNat 32 (2 * (i + 1)) != vecBufBase) =
      decide (i + 1 < 256) := by
      by_cases hlt : i + 1 < 256
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have hi255 : i = 255 := by omega
        subst hi255; decide
    let nextPc := BitVec.ofNat 32 (if i + 1 < 256 then 0x61c + cfg.subrOff else 0x68c + cfg.subrOff)
    let cA1 : BioCoreState :=
      { cN with pc := BitVec.ofNat 32 (0x688 + cfg.subrOff),
                regs := { cN.regs with X15 := polyABase + BitVec.ofNat 32 (2 * (i + 1)) } }
    let cA2 : BioCoreState := { cA1 with pc := nextPc }
    have hEvA : evalBioBlockSafe cfg.cid spInit.toNat (compAdvOps cfg.subrOff) cN shN =
        some (cA2, shN) :=
      evalBioBlockSafe_cons (c₁ := cA1) hpcN (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpcN, bioGetReg_x15, hx15N, show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
          hAdd2, bioSetReg_x15, hShift 0x684 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cA1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cA2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x15, bioGetReg_x5,
          show cA1.regs.X15 = polyABase + BitVec.ofNat 32 (2 * (i + 1)) from rfl,
          show cA1.regs.X5 = vecBufBase from hx5N, hBne2,
          show cA1.pc = BitVec.ofNat 32 (0x688 + cfg.subrOff) from rfl]
        by_cases hlt : i + 1 < 256
        · have hBack : (BitVec.ofNat 32 (0x688 + cfg.subrOff) +
            (-108 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x61c + cfg.subrOff) :=
            bv32_shift_pc_sub 0x688 cfg.subrOff 108 (by omega) (by decide) hse (by decide)
              (by omega)
          simp only [cA2, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [cA2, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x688 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hA, _, _, _⟩ := coreIoExec_bioBlock hok (compAdvOps cfg.subrOff) (c₀ := cN) (sh₀ := shN)
      hntN hnpN himN hChkAdv hEvA
    exact ⟨cA2, CoreStreamExec.of_coreIoExec hA, rfl, hntN, hnpN, hx2N, hx3N, hx4N, hx5N, hx6N,
      hx8N, hx9N, hx12N, hx13N, hx14N, rfl⟩
  by_cases hlt32 : bits + d < 32
  · have hpcN : cI5.pc = BitVec.ofNat 32 (0x684 + cfg.subrOff) := by
      dsimp only [cI5, pcAfterI]; simp [hlt32]
    obtain ⟨c₁, sAdv, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx81, hx91, hx121, hx131,
      hx141, hx151⟩ :=
      hAdv cI5 sh₀ buf1 (BitVec.ofNat 32 (bits +
        d)) hpcN hntI hnpI hx2I hx3I hx4I hx5I hx6I hx8I hx9I
        rfl rfl hx14I hx15I him
    have hStepSt : compStepState d buf bits (getPolyHalf polyA i) = (buf1, bits + d, none) := by
      dsimp only [compStepState]; rw [hc16, hvComp, hBuf1Eq]; simp only [hlt32, ↓reduceIte]
    rw [hStepSt]
    have sAll := (sToIns.trans (CoreStreamExec.of_coreIoExec hIns)).trans sAdv
    rw [List.nil_append, List.nil_append] at sAll
    exact ⟨c₁, sh₀, sAll, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx81, hx91, hx121,
      hx131, hx141, hx151, by omega, him, rfl, hsp12, hpa, hvb⟩
  · -- foFlag = 0: check sp[12] == 0, push buf1 at 0x664, jump to 0x674, shift remainder, advance
    have hpcFo : cI5.pc = BitVec.ofNat 32 (0x65c + cfg.subrOff) := by
      dsimp only [cI5, pcAfterI]; simp [hlt32]
    let cF1 : BioCoreState :=
      { cI5 with pc := BitVec.ofNat 32 (0x660 + cfg.subrOff), gpioMask := 0#32 }
    let cF2 : BioCoreState := { cF1 with pc := BitVec.ofNat 32 (0x664 + cfg.subrOff) }
    have hEvFo : evalBioBlockSafe cfg.cid spInit.toNat (compFoCheckOps cfg.subrOff) cI5 sh₀ =
        some (cF2, sh₀) :=
      evalBioBlockSafe_cons (c₁ := cF1) hpcFo (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpcFo, bioGetReg_x2, hx2I, show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
          hsp12, bioSetReg_x26, hShift 0x65c 4 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := cF2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x26, bioGetReg_x0, show cF1.gpioMask = 0#32 from rfl,
          show cF1.pc = BitVec.ofNat 32 (0x660 + cfg.subrOff) from rfl]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          hShift 0x660 4 (by omega) (by omega) (by decide) (by decide), cF2]; rfl)
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hFo, _, _, _⟩ :=
      coreIoExec_bioBlock hok (compFoCheckOps cfg.subrOff) (c₀ := cI5) hntI hnpI him hChkFo hEvFo
    let shPushIn := withFifoAndEvents sh₀ emptyFifos sh₀.eventBits
    have hPush := coreIoExec_fifoPush_cmv_at hok (0x664 + cfg.subrOff) 2 (c := cF2) (sh := shPushIn)
      rfl hntI hnpI him (by decide) (emptyFifos_writable cfg.fifoId) hChkPush
    let cPsh : BioCoreState := { cF2 with pc := BitVec.ofNat 32 (0x666 + cfg.subrOff) }
    let shPsh := { shPushIn with
      fifos := shPushIn.fifos.set cfg.fifoId ((shPushIn.fifos.get cfg.fifoId).push buf1) }
    have hPush' : ∀ clks, clks.length = 1 →
        CoreIoExec cfg.cid cF2 shPushIn clks cPsh shPsh [BioIoOp.fifoPush cfg.fifoId buf1]
          [BitVec.ofNat 32 (0x664 + cfg.subrOff)] := by
      intro clks hcl
      have h := hPush clks hcl
      rw [show cF2.regs.get .x12 = buf1 from rfl, hEvenPc 0x664 (by omega) (by decide),
        hShift 0x664 2 (by omega) (by omega) (by decide) (by decide)] at h
      exact h
    let cSh0 : BioCoreState := { cPsh with pc := BitVec.ofNat 32 (0x674 + cfg.subrOff) }
    have hJSh := coreIoExec_pureStep_at hok (0x666 + cfg.subrOff) _ 2 (c := cPsh) (sh := shPsh)
      (c' := cSh0) rfl hntI hnpI him hChkJSh (by
        dsimp only [evalBioOp]
        rw [show cPsh.pc = BitVec.ofNat 32 (0x666 + cfg.subrOff) from rfl,
          show (14 : Int64).toBitVec.setWidth 32 = 14#32 from rfl,
          hShift 0x666 14 (by omega) (by omega) (by decide) (by decide), bioSetReg_x0])
    let bits2 := bits + d - 32
    have hSub32 : BitVec.ofNat 32 (bits + d) + (-32 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 bits2 := by
      rw [int64_neg32_sw32]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hEq0 : (BitVec.ofNat 32 bits2 == 0#32) = decide (bits2 = 0) := by
      by_cases hz : bits2 = 0
      · rw [hz]; decide
      · simp only [hz, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits2 < 2 ^ 32)] at h1; omega
    let pcAfterSh :=
      BitVec.ofNat 32 (if bits2 = 0 then 0x684 + cfg.subrOff else 0x67c + cfg.subrOff)
    let cS1 : BioCoreState := { cSh0 with pc := BitVec.ofNat 32 (0x678 + cfg.subrOff),
                                          regs := { cSh0.regs with X13 := BitVec.ofNat 32 bits2 } }
    let cS2 : BioCoreState :=
      { cSh0 with
        pc := BitVec.ofNat 32 (0x67a + cfg.subrOff),
                                          regs :=
                { cSh0.regs with X12 := 0#32,
                                            X13 := BitVec.ofNat 32 bits2 } }
    let cS3 : BioCoreState := { cS2 with pc := pcAfterSh }
    have hEvShH : evalBioBlockSafe cfg.cid spInit.toNat (compShiftHeadOps cfg.subrOff) cSh0 shPsh =
        some (cS3, shPsh) :=
      evalBioBlockSafe_cons (c₁ := cS1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, show cSh0.regs.X13 = BitVec.ofNat 32 (bits + d) from rfl, hSub32,
          bioSetReg_x13, show cSh0.pc = BitVec.ofNat 32 (0x674 + cfg.subrOff) from rfl,
          hShift 0x674 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cS1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cS2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
          bioSetReg_x12, show cS1.pc = BitVec.ofNat 32 (0x678 + cfg.subrOff) from rfl,
          hShift 0x678 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cS1, cS2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cS3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x0, show cS2.regs.X13 = BitVec.ofNat 32 bits2 from rfl,
          hEq0, show cS2.pc = BitVec.ofNat 32 (0x67a + cfg.subrOff) from rfl,
          show (10 : Int64).toBitVec.setWidth 32 = 10#32 from rfl]
        by_cases hz : bits2 = 0
        · simp only [cS3, pcAfterSh, hz, decide_true, ↓reduceIte,
            hShift 0x67a 10 (by omega) (by omega) (by decide) (by decide)]
        · simp only [cS3, pcAfterSh, hz, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x67a 2 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have himPsh : ImemMatchesImage (shPsh.imems.get cfg.cid) cfg.img := him
    have hspPsh : bioReadWord32 cfg.cid shPsh spInit = bioReadWord32 cfg.cid sh₀ spInit :=
      bioReadWord32_of_imem_eq cfg.cid rfl spInit (by decide)
    have hsp12Psh : bioReadWord32 cfg.cid shPsh (spInit + 12#32) = 0#32 :=
      (bioReadWord32_of_imem_eq cfg.cid rfl (spInit + 12#32) (by decide)).trans hsp12
    have hpaPsh : readBioWords cfg.cid shPsh polyABase 128 = polyA :=
      (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpa
    have hvbPsh : readBioWords cfg.cid shPsh vecBufBase 128 = vecBuf :=
      (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvb
    have ⟨hShH, _, _, _⟩ :=
      coreIoExec_bioBlock hok (compShiftHeadOps cfg.subrOff) (c₀ := cSh0) (sh₀ := shPsh)
        hntI hnpI himPsh hChkShH hEvShH
    by_cases hz : bits2 = 0
    · have hpcA : cS3.pc = BitVec.ofNat 32 (0x684 + cfg.subrOff) := by
        dsimp only [cS3, pcAfterSh]; simp [hz]
      obtain ⟨c₁, sAdv, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx81, hx91,
        hx121, hx131, hx141, hx151⟩ :=
        hAdv cS3 shPsh 0#32 (BitVec.ofNat 32 bits2) hpcA hntI hnpI hx2I hx3I hx4I hx5I hx6I hx8I
          hx9I
          rfl rfl hx14I hx15I himPsh
      have hStepSt : compStepState d buf bits (getPolyHalf polyA i) = (0#32, bits2, some buf1) := by
        dsimp only [compStepState]; rw [hc16, hvComp, hBuf1Eq]
        simp only [hlt32, ↓reduceIte, show bits + d - 32 = bits2 from rfl, hz]
      rw [hStepSt]
      have sPush : CoreStreamExec cfg.cid cF2 sh₀ [BioIoOp.fifoPush cfg.fifoId buf1] cS3 shPsh :=
        CoreStreamExec.env (sh₀' := shPushIn) rfl rfl
          (CoreStreamExec.of_coreIoExec (fun clks hcl => by
            have h := coreIoExec_seq (coreIoExec_seq hPush' hJSh) hShH clks hcl
            rw [List.append_nil, List.append_nil] at h; exact h))
      have sAll := (((sToIns.trans (CoreStreamExec.of_coreIoExec hIns)).trans
        (CoreStreamExec.of_coreIoExec hFo)).trans sPush).trans sAdv
      rw [List.nil_append, List.nil_append, List.nil_append, List.append_nil] at sAll
      exact ⟨c₁, shPsh, sAll, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx81, hx91,
        hx121, hx131, hx141, hx151, show bits2 < 32 by dsimp only [bits2]; omega,
        himPsh, hspPsh, hsp12Psh, hpaPsh, hvbPsh⟩
    · have hpcNz : cS3.pc = BitVec.ofNat 32 (0x67c + cfg.subrOff) := by
        dsimp only [cS3, pcAfterSh]; simp [hz]
      have hSubD : BitVec.ofNat 32 d - BitVec.ofNat 32 bits2 = BitVec.ofNat 32 (d - bits2) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hModD : (BitVec.ofNat 32 (d - bits2)).toNat % 32 = d - bits2 := by
        rw [BitVec.toNat_ofNat]; omega
      obtain ⟨buf2, hbuf2⟩ : ∃ v : BitVec 32, vComp >>> (d - bits2) = v := ⟨_, rfl⟩
      let cN1 : BioCoreState := { cS3 with pc := BitVec.ofNat 32 (0x680 + cfg.subrOff),
                                           regs :=
                                             { cS3.regs with X7 := BitVec.ofNat 32 (d - bits2) } }
      let cN2 : BioCoreState := { cS3 with pc := BitVec.ofNat 32 (0x684 + cfg.subrOff),
                                           regs :=
                                             { cS3.regs with
                                               X7 := BitVec.ofNat 32 (d - bits2),
                                               X12 := buf2 } }
      have hEvNz : evalBioBlockSafe cfg.cid spInit.toNat (compShiftNzOps cfg.subrOff) cS3 shPsh =
          some (cN2, shPsh) :=
        evalBioBlockSafe_cons (c₁ := cN1) hpcNz (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpcNz, bioGetReg_x6, bioGetReg_x13, show cS3.regs.X6 = BitVec.ofNat 32 d from hx6I,
            show cS3.regs.X13 = BitVec.ofNat 32 bits2 from rfl, hSubD, bioSetReg_x7,
            hShift 0x67c 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cN1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cN2) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x10, bioGetReg_x7, show cN1.regs.X10 = vComp from hx10I,
            show cN1.regs.X7 = BitVec.ofNat 32 (d - bits2) from rfl, hModD, hbuf2, bioSetReg_x12,
            show cN1.pc = BitVec.ofNat 32 (0x680 + cfg.subrOff) from rfl,
            hShift 0x680 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cN1, cN2, BioRegs.set])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨hNz, _, _, _⟩ :=
        coreIoExec_bioBlock hok (compShiftNzOps cfg.subrOff) (c₀ := cS3) (sh₀ := shPsh)
          hntI hnpI himPsh hChkShNz hEvNz
      obtain ⟨c₁, sAdv, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx81, hx91,
        hx121, hx131, hx141, hx151⟩ :=
        hAdv cN2 shPsh buf2 (BitVec.ofNat 32 bits2) rfl hntI hnpI hx2I hx3I hx4I hx5I hx6I hx8I hx9I
          rfl rfl hx14I hx15I himPsh
      have hStepSt : compStepState d buf bits (getPolyHalf polyA i) = (buf2, bits2, some buf1) := by
        dsimp only [compStepState]; rw [hc16, hvComp, hBuf1Eq]
        simp only [hlt32, ↓reduceIte, show bits + d - 32 = bits2 from rfl, hz, hbuf2]
      rw [hStepSt]
      have sPush : CoreStreamExec cfg.cid cF2 sh₀ [BioIoOp.fifoPush cfg.fifoId buf1] cN2 shPsh :=
        CoreStreamExec.env (sh₀' := shPushIn) rfl rfl
          (CoreStreamExec.of_coreIoExec (fun clks hcl => by
            have h := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hPush' hJSh) hShH) hNz clks hcl
            rw [List.append_nil, List.append_nil, List.append_nil] at h; exact h))
      have sAll := (((sToIns.trans (CoreStreamExec.of_coreIoExec hIns)).trans
        (CoreStreamExec.of_coreIoExec hFo)).trans sPush).trans sAdv
      rw [List.nil_append, List.nil_append, List.nil_append, List.append_nil] at sAll
      exact ⟨c₁, shPsh, sAll, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx51, hx61, hx81, hx91,
        hx121, hx131, hx141, hx151, show bits2 < 32 by dsimp only [bits2]; omega,
        himPsh, hspPsh, hsp12Psh, hpaPsh, hvbPsh⟩

/-- **Complete End-to-End `CoreStreamExec` for `.L_comp_pack` (push mode `foFlag = 0#32`,
`d ∈ {4, 10}`)** on BOTH Core 1 and Core 2: compresses all 256 halfwords of `POLY_A`, pushes
`compPackWords d polyA`, drains via `.L_wait_fifo_empty`, and returns to `.L_cmd_loop` (`0x20`)
with `MlKemCoreInv` preserved! -/
theorem comp_pack_push_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase d : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x600 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 d) (hx11 : c₀.regs.X11 = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkPro : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compProOps cfg.subrOff) = true)
    (hChkMdu : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x618 + cfg.subrOff)
      (.LW .x14 ⟨.x8, .int64 32⟩) 4 = true)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compHeadOps cfg.subrOff) = true)
    (hChkD4 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compD4Ops cfg.subrOff) = true)
    (hChkD10 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compD10Ops cfg.subrOff) = true)
    (hChkIns : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compInsOps cfg.subrOff) = true)
    (hChkFo : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compFoCheckOps cfg.subrOff) = true)
    (hChkPush : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x664 + cfg.subrOff)
      (.ADD (fifoReg cfg.fifoId) .x0 .x12) 2 = true)
    (hChkJSh : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x666 + cfg.subrOff)
      (.JAL .x0 (.int64 14)) 2 = true)
    (hChkShH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compShiftHeadOps cfg.subrOff) =
      true)
    (hChkShNz : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compShiftNzOps cfg.subrOff) =
      true)
    (hChkAdv : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (compAdvOps cfg.subrOff) = true)
    (hChkEpi : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x68c + cfg.subrOff, .LW .x26 ⟨.x2, .int64 12⟩, 4),
       (0x690 + cfg.subrOff, .BEQ .x26 .x0 (.int64 (-(Int64.ofNat (1604 + cfg.subrOff)))), 4)] =
         true)
    (hChkW1 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes 0x4c (.LUI .x10 (.int64 cfg.waitImm))
      4 = true)
    (hChkW2 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes 0x50 (.ADDI .x27 .x10 (.int64 0)) 4 =
      true)
    (hChkW3 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes 0x54 (.ADD .x10 .x0 .x30) 2 = true)
    (hChkW4 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes 0x56 (.JAL .x0 (.int64 (-54))) 2 =
      true)
    (hWaitOk : (cfg.waitMask &&& 0xff000000#32) ≠ 0#32) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀
        ((compPackWords d polyA).map (BioIoOp.fifoPush cfg.fifoId) ++
          [.evWait cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase polyA vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x700 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hMComp0 : bioReadWord32 cfg.cid sh₀ (cfg.roBase + 36#32) = 0x0013afb8#32 :=
    (rodata_word_eq hok him 9 (by omega)).trans (show mlkemConstsWords[9] = 0x0013afb8#32 by decide)
  have hMDu0 : bioReadWord32 cfg.cid sh₀ (cfg.roBase + 32#32) = 0x0013afb8#32 :=
    (rodata_word_eq hok him 8 (by omega)).trans (show mlkemConstsWords[8] = 0x0013afb8#32 by decide)
  have hRoBound : cfg.roBase.toNat + 48 ≤ spInit.toNat := by
    have h1 := hok.roBaseEq
    have h2 := hok.maxBytesEq
    have h3 := hok.imemLenLt
    have h4 := hok.roLen
    unfold imemWordsOfImage at h3
    rw [List.length_append, packHalfwordsToWords32_length] at h3
    omega
  have hRoDisj : ∀ off : Nat, off < 48 → (spInit + 12#32).toNat / 4 ≠
    (cfg.roBase + BitVec.ofNat 32 off).toNat / 4 := by
    intro off hoff
    have hsp12Nat : (spInit + 12#32).toNat = spInit.toNat + 12 := by decide
    have hroOff : (cfg.roBase + BitVec.ofNat 32 off).toNat = cfg.roBase.toNat + off := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hspLt : spInit.toNat = 0xbc0 := by decide
      omega
    omega
  have hMComp : bioReadWord32 cfg.cid (bioWriteWord32 cfg.cid sh₀ (spInit + 12#32) 0#32)
      (cfg.roBase + (36 : Int64).toBitVec.setWidth 32) = 0x0013afb8#32 := by
    rw [show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl]
    rw [bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ (spInit + 12#32) (cfg.roBase + 36#32) 0#32
      (by decide) (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, spInit] at hRoBound ⊢; omega)
      (hRoDisj 36 (by omega))]
    exact hMComp0
  have hMDu : bioReadWord32 cfg.cid (bioWriteWord32 cfg.cid sh₀ (spInit + 12#32) 0#32)
      (cfg.roBase + (32 : Int64).toBitVec.setWidth 32) = 0x0013afb8#32 := by
    rw [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl]
    rw [bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ (spInit + 12#32) (cfg.roBase + 32#32) 0#32
      (by decide) (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, spInit] at hRoBound ⊢; omega)
      (hRoDisj 32 (by omega))]
    exact hMDu0
  obtain ⟨mBv, hmBv⟩ : ∃ v : BitVec 32, (0x0013afb8#32 : BitVec 32) = v := ⟨_, rfl⟩
  rw [hmBv] at hMComp hMDu
  let shP := bioWriteWord32 cfg.cid sh₀ (spInit + 12#32) 0#32
  let pcAfterPro := BitVec.ofNat 32 (if d = 10 then 0x618 + cfg.subrOff else 0x61c + cfg.subrOff)
  let mkP (pcO : Nat) (r5 r6 r10 r12 r13 r14 r15 em : BitVec 32) : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
              regs := { c₀.regs with X5 := r5, X6 := r6, X10 := r10, X12 := r12, X13 := r13,
                                     X14 := r14, X15 := r15 },
              eventMask := em }
  let dBv := BitVec.ofNat 32 d
  let cP1 :=
    mkP 0x602 c₀.regs.X5 dBv dBv c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 c₀.regs.X15 c₀.eventMask
  let cP2 :=
    mkP 0x604 c₀.regs.X5 dBv dBv c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 c₀.regs.X15 c₀.eventMask
  let cP3 := mkP 0x606 c₀.regs.X5 dBv dBv c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 polyABase c₀.eventMask
  let cP4 := mkP 0x608 c₀.regs.X5 dBv dBv 0#32 c₀.regs.X13 c₀.regs.X14 polyABase c₀.eventMask
  let cP5 := mkP 0x60c vecBufBase dBv dBv 0#32 c₀.regs.X13 c₀.regs.X14 polyABase c₀.eventMask
  let cP6 := mkP 0x60e vecBufBase dBv dBv 0#32 0#32 c₀.regs.X14 polyABase c₀.eventMask
  let cP7 := mkP 0x610 vecBufBase dBv dBv 0#32 0#32 c₀.regs.X14 polyABase 0#32
  let cP8 := mkP 0x612 vecBufBase dBv dBv 0#32 0#32 mBv polyABase 0#32
  let cP9 := mkP 0x614 vecBufBase dBv 10#32 0#32 0#32 mBv polyABase 0#32
  let cP10 : BioCoreState := { cP9 with pc := pcAfterPro }
  have hBneD : (dBv != 10#32) = decide (d ≠ 10) := by
    rcases hd with rfl | rfl <;> decide
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat (compProOps cfg.subrOff) c₀ sh₀ =
      some (cP10, shP) :=
    evalBioBlockSafe_cons (c₁ := cP1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x0, bioGetReg_x10, hx10, BitVec.zero_add, bioSetReg_x6,
        hShift 0x600 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, mkP, dBv, BioRegs.set]; rw [hx10]) <|
    evalBioBlockSafe_cons (c₁ := cP2) (sh₁ := shP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x11, show cP1.regs.X2 = spInit from hx2,
        show cP1.regs.X11 = 0#32 from hx11, show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
        ite_eq_left (by decide : spInit.toNat ≤ (spInit + 12#32).toNat),
        ite_eq_left (by decide : (spInit + 12#32).toNat < 0x1000),
        show cP1.pc = BitVec.ofNat 32 (0x602 + cfg.subrOff) from rfl,
        hShift 0x602 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP3) (sh₁ := shP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cP2.regs.X2 = spInit from hx2,
        show spInit + (64 : Int64).toBitVec.setWidth 32 = polyABase by decide, bioSetReg_x15,
        show cP2.pc = BitVec.ofNat 32 (0x604 + cfg.subrOff) from rfl,
        hShift 0x604 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP2, cP3, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP4) (sh₁ := shP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
        bioSetReg_x12, show cP3.pc = BitVec.ofNat 32 (0x606 + cfg.subrOff) from rfl,
        hShift 0x606 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP3, cP4, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP5) (sh₁ := shP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x15, show cP4.regs.X15 = polyABase from rfl,
        show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x5,
        show cP4.pc = BitVec.ofNat 32 (0x608 + cfg.subrOff) from rfl,
        hShift 0x608 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP4, cP5, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP6) (sh₁ := shP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
        bioSetReg_x13, show cP5.pc = BitVec.ofNat 32 (0x60c + cfg.subrOff) from rfl,
        hShift 0x60c 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP5, cP6, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP7) (sh₁ := shP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
        bioSetReg_x27, show cP6.pc = BitVec.ofNat 32 (0x60e + cfg.subrOff) from rfl,
        hShift 0x60e 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP8) (sh₁ := shP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, show cP7.regs.X8 = cfg.roBase from hx8, hMComp, bioSetReg_x14,
        show cP7.pc = BitVec.ofNat 32 (0x610 + cfg.subrOff) from rfl,
        hShift 0x610 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP7, cP8, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP9) (sh₁ := shP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (10 : Int64).toBitVec.setWidth 32 = 10#32 from rfl, BitVec.zero_add,
        bioSetReg_x10, show cP8.pc = BitVec.ofNat 32 (0x612 + cfg.subrOff) from rfl,
        hShift 0x612 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP8, cP9, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP10) (sh₁ := shP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x6, bioGetReg_x10, show cP9.regs.X6 = dBv from rfl,
        show cP9.regs.X10 = 10#32 from rfl, hBneD,
        show cP9.pc = BitVec.ofNat 32 (0x614 + cfg.subrOff) from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl]
      rcases hd with rfl | rfl
      · simp only [cP10, pcAfterPro, show (4 : Nat) ≠ 10 by omega, ↓reduceIte,
          hShift 0x614 8 (by omega) (by omega) (by decide) (by decide)]
        rfl
      · simp only [cP10, pcAfterPro, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, hShift 0x614 4 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPro, _, _, himP⟩ :=
    coreIoExec_bioBlock hok (compProOps cfg.subrOff) hnt hnp him hChkPro hProEv
  let cLp0 : BioCoreState := { cP9 with pc := BitVec.ofNat 32 (0x61c + cfg.subrOff) }
  have sToLp : CoreStreamExec cfg.cid c₀ sh₀ [] cLp0 shP := by
    rcases hd with rfl | rfl
    · have hEq : cP10 = cLp0 := by dsimp only [cP10, cLp0, pcAfterPro]; rfl
      rw [← hEq]; exact CoreStreamExec.of_coreIoExec hPro
    · have hpcMdu : cP10.pc = BitVec.ofNat 32 (0x618 + cfg.subrOff) := by
        dsimp only [cP10, pcAfterPro]; rfl
      have hMduStep := coreIoExec_pureStep_at hok (0x618 + cfg.subrOff) _ 4 (c := cP10) (sh := shP)
        (c' := cLp0) hpcMdu hnt hnp himP hChkMdu (by
          dsimp only [evalBioOp]
          rw [hpcMdu, bioGetReg_x8, show cP10.regs.X8 = cfg.roBase from hx8, hMDu, bioSetReg_x14,
            hShift 0x618 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cP10, cP9, cLp0, mkP, BioRegs.set])
      have s := (CoreStreamExec.of_coreIoExec hPro).trans (CoreStreamExec.of_coreIoExec hMduStep)
      rw [List.nil_append] at s; exact s
  have hspP : bioReadWord32 cfg.cid shP spInit = BitVec.ofNat 32 phase := by
    rw [bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ (spInit + 12#32) spInit 0#32
      (by decide) (by decide) (by decide)]; exact hsp
  have hsp12P : bioReadWord32 cfg.cid shP (spInit + 12#32) = 0#32 :=
    bioReadWord32_bioWriteWord32_eq cfg.cid sh₀ (spInit + 12#32) 0#32 (by decide)
  have hpaP : readBioWords cfg.cid shP polyABase 128 = polyA := by
    rw [readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ (spInit + 12#32) 0#32 polyABase 128
      (by decide) (by decide) (by decide)]; exact hpa
  have hvbP : readBioWords cfg.cid shP vecBufBase 128 = vecBuf := by
    rw [readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ (spInit + 12#32) 0#32 vecBufBase 128
      (by decide) (by decide) (by decide)]; exact hvb
  -- 256-halfword loop induction
  have hLoopAll : ∀ (i : Nat) (hi : i ≤ 256) (cI : BioCoreState) (shI : BioSharedState)
      (buf : BitVec 32) (bits : Nat),
      bits < 32 → cI.pc = BitVec.ofNat 32 (0x61c + cfg.subrOff) →
      cI.trapped = false → cI.pendingWb = none →
      cI.regs.X2 = spInit → cI.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cI.regs.X4 = mlkemQInv32Bv → cI.regs.X5 = vecBufBase →
      cI.regs.X6 = BitVec.ofNat 32 d → cI.regs.X8 = cfg.roBase →
      cI.regs.X9 = mlkemMask16Bv → cI.regs.X12 = buf →
      cI.regs.X13 = BitVec.ofNat 32 bits → cI.regs.X14 = 0x0013afb8#32 →
      cI.regs.X15 = polyABase + BitVec.ofNat 32 (2 * i) →
      ImemMatchesImage (shI.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid shI (spInit + 12#32) = 0#32 →
      readBioWords cfg.cid shI polyABase 128 = polyA →
      readBioWords cfg.cid shI vecBufBase 128 = vecBuf →
      ∃ (cL : BioCoreState) (shL : BioSharedState),
        CoreStreamExec cfg.cid cI shI
          ((compStreamFrom d buf bits ((polyHalves polyA).drop i)).map
            (BioIoOp.fifoPush cfg.fifoId))
          cL shL ∧
        (i < 256 → cL.pc = BitVec.ofNat 32 (0x68c + cfg.subrOff)) ∧
        cL.trapped = false ∧ cL.pendingWb = none ∧
        cL.regs.X2 = spInit ∧ cL.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        cL.regs.X4 = mlkemQInv32Bv ∧ cL.regs.X8 = cfg.roBase ∧ cL.regs.X9 = mlkemMask16Bv ∧
        ImemMatchesImage (shL.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid shL spInit = bioReadWord32 cfg.cid shI spInit ∧
        bioReadWord32 cfg.cid shL (spInit + 12#32) = 0#32 ∧
        readBioWords cfg.cid shL polyABase 128 = polyA ∧
        readBioWords cfg.cid shL vecBufBase 128 = vecBuf := by
    intro i hi
    induction hrem : 256 - i generalizing i with
    | zero =>
      intro cI shI buf bits _ _ hntI hnpI hx2I hx3I hx4I _ _ hx8I hx9I _ _ _ _ himI hsp12I hpaI hvbI
      have hiEq : i = 256 := by omega
      subst hiEq
      refine ⟨cI, shI, by
          rw [List.drop_of_length_le (by rw [polyHalves_length]; omega), compStreamFrom,
            List.map_nil]
          exact .refl _ _,
        fun h => absurd h (by omega), hntI, hnpI, hx2I, hx3I, hx4I, hx8I, hx9I, himI, rfl,
        hsp12I, hpaI, hvbI⟩
    | succ r ih =>
      intro cI shI buf bits hbits hpcI hntI hnpI hx2I hx3I hx4I hx5I hx6I hx8I hx9I hx12I hx13I
        hx14I hx15I himI hsp12I hpaI hvbI
      have hiLt : i < 256 := by omega
      obtain ⟨cM, shM, hIter, hpcM, hntM, hnpM, hx2M, hx3M, hx4M, hx5M, hx6M, hx8M, hx9M,
        hx12M, hx13M, hx14M, hx15M, hbitsM, himM, hspM, hsp12M, hpaM, hvbM⟩ :=
        comp_pack_iter_push hok hd hiLt hbits hoffLt hpcI hntI hnpI hx2I hx3I hx4I hx5I hx6I hx8I
          hx9I hx12I hx13I hx14I hx15I himI hsp12I hpaL hpaI hvbI hChkH hChkD4 hChkD10 hChkIns
          hChkFo hChkPush hChkJSh hChkShH hChkShNz hChkAdv
      have hDropStep : (polyHalves polyA).drop i =
        getPolyHalf polyA i :: (polyHalves polyA).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [polyHalves_length]; omega),
          polyHalves_getElem polyA i hiLt]
      let st := compStepState d buf bits (getPolyHalf polyA i)
      have hStreamStep : ∀ (cs : List (BitVec 16)),
          (compStreamFrom d buf bits (getPolyHalf polyA i :: cs)).map (BioIoOp.fifoPush cfg.fifoId)
            =
          (match st.2.2 with | none => [] | some v => [BioIoOp.fifoPush cfg.fifoId v]) ++
          (compStreamFrom d st.1 st.2.1 cs).map (BioIoOp.fifoPush cfg.fifoId) := by
        intro cs
        change (match st.2.2 with
          | none => compStreamFrom d st.1 st.2.1 cs
          | some v => v :: compStreamFrom d st.1 st.2.1 cs).map (BioIoOp.fifoPush cfg.fifoId) = _
        cases st.2.2 <;> rfl
      cases r with
      | zero =>
        have hi255 : i = 255 := by omega
        subst hi255
        have hStreamEq : (compStreamFrom d buf bits ((polyHalves polyA).drop 255)).map
            (BioIoOp.fifoPush cfg.fifoId) =
            (match st.2.2 with | none => [] | some v => [BioIoOp.fifoPush cfg.fifoId v]) := by
          rw [hDropStep, hStreamStep, List.drop_of_length_le (by rw [polyHalves_length]; omega),
            compStreamFrom, List.map_nil, List.append_nil]
        refine ⟨cM, shM, by rw [hStreamEq]; exact hIter, fun _ => by simpa using hpcM,
          hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M, himM, hspM, hsp12M, hpaM, hvbM⟩
      | succ r' =>
        have hi1Lt : i + 1 < 256 := by omega
        obtain ⟨cL, shL, hRest, hpcL, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L,
          himL, hspL, hsp12L, hpaL', hvbL'⟩ :=
          ih (i + 1) (by omega) (by omega) cM shM st.1 st.2.1 hbitsM (by simpa [hi1Lt] using hpcM)
            hntM hnpM hx2M hx3M hx4M hx5M hx6M hx8M hx9M hx12M hx13M hx14M hx15M himM hsp12M hpaM
              hvbM
        refine ⟨cL, shL, by rw [hDropStep, hStreamStep]; exact hIter.trans hRest,
          fun _ => hpcL hi1Lt, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L, himL, hspL.trans hspM,
          hsp12L, hpaL', hvbL'⟩
  obtain ⟨cL, shL, hLoop, hpcL, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L,
    himL, hspL, hsp12L, hpaL', hvbL'⟩ :=
    hLoopAll 0 (by omega) cLp0 shP 0#32 0 (by omega) rfl hnt hnp hx2 hx3 hx4 rfl rfl hx8 hx9
      rfl rfl (by simpa [cLp0, cP9, mkP] using hmBv.symm)
      (by simp [cLp0, cP9, mkP]) himP hsp12P hpaP hvbP
  have hpc68c : cL.pc = BitVec.ofNat 32 (0x68c + cfg.subrOff) := hpcL (by omega)
  let cE1 : BioCoreState :=
    { cL with pc := BitVec.ofNat 32 (0x690 + cfg.subrOff), gpioMask := 0#32 }
  let cW0 : BioCoreState := { cE1 with pc := 0x4c#32 }
  have hEpiEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x68c + cfg.subrOff, .LW .x26 ⟨.x2, .int64 12⟩, 4),
       (0x690 + cfg.subrOff, .BEQ .x26 .x0 (.int64 (-(Int64.ofNat (1604 + cfg.subrOff)))), 4)]
      cL shL = some (cW0, shL) :=
    evalBioBlockSafe_cons (c₁ := cE1) hpc68c (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc68c, bioGetReg_x2, hx2L, show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
        hsp12L, bioSetReg_x26, hShift 0x68c 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cW0) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x26, bioGetReg_x0, show cE1.gpioMask = 0#32 from rfl,
        show cE1.pc = BitVec.ofNat 32 (0x690 + cfg.subrOff) from rfl]
      have hSub := bv32_pc_sub_imm (0x690 + cfg.subrOff) (1604 + cfg.subrOff)
        (by omega) (by omega) (by omega) (by omega)
      rw [show 0x690 + cfg.subrOff - (1604 + cfg.subrOff) = 0x4c by omega] at hSub
      simp only [beq_self_eq_true, ↓reduceIte, hSub, cW0]; rfl)
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hEpi, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := cL) (sh₀ := shL) hntL hnpL himL hChkEpi hEpiEv
  let shWait : BioSharedState :=
    { shL with fifos := emptyFifos, eventBits := 0#24, fifoEvents := { eqMask := 0xff#8 } }
  have hAgg : shWait.aggregatedEvents = 0xff000000#32 := by
    change evalFifoEventBits emptyFifos { eqMask := 0xff#8 } ++ 0#24 = 0xff000000#32
    decide
  have hReady : (cfg.waitMask &&& shWait.aggregatedEvents) ≠ 0#32 := by rw [hAgg]; exact hWaitOk
  obtain ⟨c₁, hWait, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx81, hx91⟩ :=
    wait_fifo_empty_exec hok (c₀ := cW0) (sh₀ := shWait) rfl hntL hnpL himL hReady
      hChkW1 hChkW2 hChkW3 hChkW4
  rw [hAgg] at hWait
  have hFull : CoreStreamExec cfg.cid c₀ sh₀
      ((compPackWords d polyA).map (BioIoOp.fifoPush cfg.fifoId) ++
        [.evWait cfg.waitMask 0xff000000#32]) c₁ shWait := by
    rw [List.drop_zero] at hLoop
    have s1 := (sToLp.trans hLoop).trans
      ((CoreStreamExec.of_coreIoExec hEpi).trans
        (CoreStreamExec.env (sh₀' := shWait) rfl rfl (CoreStreamExec.of_coreIoExec hWait)))
    rw [List.nil_append, List.nil_append] at s1
    exact s1
  have hsp1 : bioReadWord32 cfg.cid shWait spInit = BitVec.ofNat 32 phase :=
    (bioReadWord32_of_imem_eq cfg.cid rfl spInit (by decide)).trans (hspL.trans hspP)
  have hpa1 : readBioWords cfg.cid shWait polyABase 128 = polyA :=
    (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpaL'
  have hvb1 : readBioWords cfg.cid shWait vecBufBase 128 = vecBuf :=
    (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvbL'
  exact ⟨c₁, shWait, hFull, hpc1, hnt1, hnp1, hx21.trans hx2L, hx31.trans hx3L,
    hx41.trans hx4L, hx81.trans hx8L, hx91.trans hx9L, himL, hph, hsp1, hpaL, hvbL, hpa1, hvb1⟩

/-! ## 3. Concrete Core 1 & Core 2 Instantiations (`.L_enc12_poly_a` & `.L_comp_pack`) -/

theorem c1_enc12_poly_a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 0x594)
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
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀
        ((enc12PackWords polyA).map (BioIoOp.fifoPush c1Cfg.fifoId) ++
          [.evWait c1Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase polyA vecBuf :=
  enc12_poly_a_exec c1Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp hpaL hvbL
    hpa hvb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem c2_enc12_poly_a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 (0x594 + 0x18))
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
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        ((enc12PackWords polyA).map (BioIoOp.fifoPush c2Cfg.fifoId) ++
          [.evWait c2Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA vecBuf :=
  enc12_poly_a_exec c2Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp hpaL hvbL
    hpa hvb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem c1_comp_pack_push_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase d : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10)
    (hpc : c₀.pc = BitVec.ofNat 32 0x600)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 d) (hx11 : c₀.regs.X11 = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀
        ((compPackWords d polyA).map (BioIoOp.fifoPush c1Cfg.fifoId) ++
          [.evWait c1Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase polyA vecBuf :=
  comp_pack_push_exec c1Cfg_ok hd (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 hx10 hx11
    him hph hsp hpaL hvbL hpa hvb (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem c2_comp_pack_push_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase d : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x600 + 0x18))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 d) (hx11 : c₀.regs.X11 = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        ((compPackWords d polyA).map (BioIoOp.fifoPush c2Cfg.fifoId) ++
          [.evWait c2Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase polyA vecBuf :=
  comp_pack_push_exec c2Cfg_ok hd (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 hx10 hx11
    him hph hsp hpaL hvbL hpa hvb (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
