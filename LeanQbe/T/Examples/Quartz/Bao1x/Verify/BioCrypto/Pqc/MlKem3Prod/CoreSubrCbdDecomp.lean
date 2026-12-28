/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreSubrEncComp
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core CBD2 & Decompress_d Subroutines (`MlKem3Prod.CoreSubrCbdDecomp`)

Complete unified `CoreStreamExec` proofs over `BioIsa.stepCore` for BOTH Core 1 (`c1Cfg`) and
Core 2 (`c2Cfg`):

1. **`.L_cbd2_poly_a` (`0x16c..0x1d8 + subrOff → ra`):** streams 32 random words (256 nibbles)
   from `cfg.fifoId`, computes `fwCbd2Diff` on each nibble (`fwCbd2Diff_nibble_exact`), either
   stores `diff + q` (`mode = 0`, for NTT) or adds branchlessly mod `q` into `POLY_A`
   (`mode = 1`, `fwBranchlessModQ_add_cbd2`), preserves `sp[0]`, `sp[8]`, `VEC_BUF`, and returns
   to `ra`.
2. **`.L_decomp_d` (`0xe4..0x168 + subrOff → ra`):** for `d ∈ {4, 10}` and `mode = 0` (used by
   CMD 14 `decomp_du_ntt_pin`), streams packed `d`-bit words from `cfg.fifoId`, computes
   `((raw * q) + 2^(d-1)) >>> d` (`decompress_shift_exact`), stores all 256 halfwords into
   `POLY_A`, preserves `sp[0]`, `VEC_BUF`, and returns to `ra`.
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

/-! ## 1. `.L_cbd2_poly_a` (`0x16c..0x1d8 + subrOff → ra`) -/

/-- Exact 1-nibble coefficient update of `.L_cbd2_poly_a` (`mode = 0` store `+ q`, `mode = 1`
branchless `(old + diff) mod q`). -/
def cbd2CoeffOut (mode : BitVec 32) (t : BitVec 32) (old : BitVec 16) : BitVec 16 :=
  let qBv := BitVec.ofNat 32 mlkemQ
  let diff := (t &&& 3#32) - ((t >>> 2) &&& 3#32)
  let res :=
    if mode == 0#32 then diff + qBv
    else
      let s0 := diff + old.zeroExtend 32
      let s1 := s0 + (BitVec.sshiftRight s0 31 &&& qBv)
      let s2 := s1 - qBv
      s2 + (BitVec.sshiftRight s2 31 &&& qBv)
  res.setWidth 16

/-- Apply 8 nibbles of pre-summed word `t = (w &&& 0x55555555) + ((w >>> 1) &&& 0x55555555)`
starting at halfword index `idx` into `polyA`. -/
def cbd2ApplyNibs (mode : BitVec 32) (t : BitVec 32) (idx : Nat) :
    Nat → List (BitVec 32) → List (BitVec 32)
  | 0, polyA => polyA
  | n + 1, polyA =>
    let v := cbd2CoeffOut mode t (getPolyHalf polyA idx)
    cbd2ApplyNibs mode (t >>> 4) (idx + 1) n (setPolyHalf polyA idx v)

theorem cbd2ApplyNibs_length (mode t : BitVec 32) (idx n : Nat) (polyA : List (BitVec 32)) :
    (cbd2ApplyNibs mode t idx n polyA).length = polyA.length := by
  induction n generalizing t idx polyA with
  | zero => rfl
  | succ n ih => simp only [cbd2ApplyNibs, ih, setPolyHalf_length]

/-- Apply a list of raw 32-bit random words starting at word index `wIdx` to `polyA`. -/
def c12Cbd2ApplyWords (mode : BitVec 32) (wIdx : Nat) :
    List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | [], polyA => polyA
  | w :: ws, polyA =>
    let m : BitVec 32 := 0x55555555#32
    let t := (w &&& m) + ((w >>> 1) &&& m)
    c12Cbd2ApplyWords mode (wIdx + 1) ws (cbd2ApplyNibs mode t (8 * wIdx) 8 polyA)

theorem c12Cbd2ApplyWords_length (mode : BitVec 32) (wIdx : Nat)
    (words polyA : List (BitVec 32)) :
    (c12Cbd2ApplyWords mode wIdx words polyA).length = polyA.length := by
  induction words generalizing wIdx polyA with
  | nil => rfl
  | cons w ws ih => simp only [c12Cbd2ApplyWords, ih, cbd2ApplyNibs_length]

/-- Exact pure instruction blocks of `.L_cbd2_poly_a` (`0x16c..0x1d8 + subrOff`). -/
def cbd2ProOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x16c + off, .ADDI .x12 .x2 (.int64 64), 2),
   (0x16e + off, .LW .x14 ⟨.x8, .int64 40⟩, 2),
   (0x170 + off, .ADDI .x7 .x12 (.int64 512), 4)]

def cbd2WordPrepOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x178 + off, .AND .x11 .x10 .x14, 4),
   (0x17c + off, .SRLI .x6 .x10 1, 4),
   (0x180 + off, .AND .x6 .x6 .x14, 4),
   (0x184 + off, .ADD .x10 .x11 .x6, 4),
   (0x188 + off, .ADDI .x13 .x0 (.int64 8), 4)]

def cbd2NibHeadOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x18c + off, .ANDI .x11 .x10 (.int64 3), 4),
   (0x190 + off, .SRLI .x10 .x10 2, 4),
   (0x194 + off, .ANDI .x6 .x10 (.int64 3), 4),
   (0x198 + off, .SUB .x11 .x11 .x6, 4),
   (0x19c + off, .SRLI .x10 .x10 2, 2),
   (0x19e + off, .BNE .x15 .x0 (.int64 6), 2)]

def cbd2Mode0Ops (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x1a0 + off, .ADD .x11 .x11 .x3, 2),
   (0x1a2 + off, .JAL .x0 (.int64 38), 2)]

def cbd2Mode1Ops (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x1a4 + off, .LHU .x6 ⟨.x12, .int64 0⟩, 4),
   (0x1a8 + off, .ADD .x11 .x11 .x6, 4),
   (0x1ac + off, .SRAI .x5 .x11 31, 4),
   (0x1b0 + off, .AND .x5 .x5 .x3, 4),
   (0x1b4 + off, .ADD .x11 .x11 .x5, 4),
   (0x1b8 + off, .SUB .x6 .x11 .x3, 4),
   (0x1bc + off, .SRAI .x26 .x6 31, 4),
   (0x1c0 + off, .AND .x26 .x26 .x3, 4),
   (0x1c4 + off, .ADD .x11 .x6 .x26, 4)]

noncomputable def cbd2NibTailOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x1c8 + off, .SH .x11 ⟨.x12, .int64 0⟩, 4),
   (0x1cc + off, .ADDI .x12 .x12 (.int64 2), 4),
   (0x1d0 + off, .ADDI .x13 .x13 (.int64 (-1)), 2),
   (0x1d2 + off, .BNE .x13 .x0 (.int64 (-70)), 2)]

/-- Single pure nibble iteration of `.L_c2_ac` (`0x18c..0x1d2 + subrOff`, ZERO IO!). -/
theorem cbd2_nib_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {idx rem : Nat}
    {t mode : BitVec 32} {polyA vecBuf : List (BitVec 32)}
    (hidx : idx < 256) (hrem : 1 ≤ rem) (hremLe : rem ≤ 8) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x18c + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx7 : c₀.regs.X7 = vecBufBase)
    (hx8 : c₀.regs.X8 = cfg.roBase) (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = t)
    (hx12 : c₀.regs.X12 = polyABase + BitVec.ofNat 32 (2 * idx))
    (hx13 : c₀.regs.X13 = BitVec.ofNat 32 rem)
    (hx14 : c₀.regs.X14 = 0x55555555#32) (hx15 : c₀.regs.X15 = mode)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2NibHeadOps cfg.subrOff) = true)
    (hChk0 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2Mode0Ops cfg.subrOff) = true)
    (hChk1 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2Mode1Ops cfg.subrOff) = true)
    (hChkT : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2NibTailOps cfg.subrOff) = true) :
    let v := cbd2CoeffOut mode t (getPolyHalf polyA idx)
    let sh₁ := bioWriteHalf cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (2 * idx)) v
    let nextPc := BitVec.ofNat 32 (if rem - 1 = 0 then 0x1d4 + cfg.subrOff else 0x18c + cfg.subrOff)
    ∃ (c₁ : BioCoreState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X7 = vecBufBase ∧
      c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      c₁.regs.X10 = t >>> 4 ∧
      c₁.regs.X12 = polyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
      c₁.regs.X13 = BitVec.ofNat 32 (rem - 1) ∧
      c₁.regs.X14 = 0x55555555#32 ∧ c₁.regs.X15 = mode ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      bioReadWord32 cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords cfg.cid sh₁ polyABase 128 = setPolyHalf polyA idx v ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x300 → sz < 64 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  obtain ⟨a, ha⟩ : ∃ v : BitVec 32, t &&& 3#32 = v := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ v : BitVec 32, t >>> 2 = v := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ v : BitVec 32, t2 &&& 3#32 = v := ⟨_, rfl⟩
  obtain ⟨diff, hdiff⟩ : ∃ v : BitVec 32, a - b = v := ⟨_, rfl⟩
  obtain ⟨t4, ht4⟩ : ∃ v : BitVec 32, t >>> 4 = v := ⟨_, rfl⟩
  have hShr4 : t2 >>> 2 = t4 := by
    rw [← ht2, ← ht4]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  let pcAfterH :=
    BitVec.ofNat 32 (if mode != 0#32 then 0x1a4 + cfg.subrOff else 0x1a0 + cfg.subrOff)
  let mkH (pcO : Nat) (r6 r10 r11 : BitVec 32) : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
              regs := { c₀.regs with X6 := r6, X10 := r10, X11 := r11 } }
  let cH1 := mkH 0x190 c₀.regs.X6 t a
  let cH2 := mkH 0x194 c₀.regs.X6 t2 a
  let cH3 := mkH 0x198 b t2 a
  let cH4 := mkH 0x19c b t2 diff
  let cH5 := mkH 0x19e b t4 diff
  let cH  : BioCoreState := { cH5 with pc := pcAfterH }
  have hEvH : evalBioBlockSafe cfg.cid spInit.toNat (cbd2NibHeadOps cfg.subrOff) c₀ sh₀ =
      some (cH, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cH1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x10, hx10, show (3 : Int64).toBitVec.setWidth 32 = 3#32 from rfl, ha,
        bioSetReg_x11, hShift 0x18c 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH1, mkH, BioRegs.set]; rw [hx10]) <|
    evalBioBlockSafe_cons (c₁ := cH2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cH1.regs.X10 = t from rfl, ite_eq_left (by omega : 2 < 32), ht2,
        bioSetReg_x10, show cH1.pc = BitVec.ofNat 32 (0x190 + cfg.subrOff) from rfl,
        hShift 0x190 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH1, cH2, mkH, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cH2.regs.X10 = t2 from rfl,
        show (3 : Int64).toBitVec.setWidth 32 = 3#32 from rfl, hb, bioSetReg_x6,
        show cH2.pc = BitVec.ofNat 32 (0x194 + cfg.subrOff) from rfl,
        hShift 0x194 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH2, cH3, mkH, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x6, show cH3.regs.X11 = a from rfl,
        show cH3.regs.X6 = b from rfl, hdiff, bioSetReg_x11,
        show cH3.pc = BitVec.ofNat 32 (0x198 + cfg.subrOff) from rfl,
        hShift 0x198 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH3, cH4, mkH, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cH4.regs.X10 = t2 from rfl, ite_eq_left (by omega : 2 < 32), hShr4,
        bioSetReg_x10, show cH4.pc = BitVec.ofNat 32 (0x19c + cfg.subrOff) from rfl,
        hShift 0x19c 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH4, cH5, mkH, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x15, bioGetReg_x0, show cH5.regs.X15 = mode from hx15,
        show cH5.pc = BitVec.ofNat 32 (0x19e + cfg.subrOff) from rfl,
        show (6 : Int64).toBitVec.setWidth 32 = 6#32 from rfl]
      cases hm : (mode != 0#32)
      · simp only [cH, pcAfterH, hm, Bool.false_eq_true, ↓reduceIte,
          hShift 0x19e 2 (by omega) (by omega) (by decide) (by decide)]
      · simp only [cH, pcAfterH, hm, ↓reduceIte,
          hShift 0x19e 6 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hHead, _, _, _⟩ :=
    coreIoExec_bioBlock hok (cbd2NibHeadOps cfg.subrOff) hnt hnp him hChkH hEvH
  -- Phase 2: mode = 0 vs mode ≠ 0, reaching 0x1c8 with X11.extractLsb' 0 16 = v
  let v := cbd2CoeffOut mode t (getPolyHalf polyA idx)
  have hMid : ∃ (cM : BioCoreState) (pcsM : List (BitVec 32)) (nM : Nat),
      (∀ clks, clks.length = nM → CoreIoExec cfg.cid cH sh₀ clks cM sh₀ [] pcsM) ∧
      cM.pc = BitVec.ofNat 32 (0x1c8 + cfg.subrOff) ∧ cM.trapped = false ∧ cM.pendingWb = none ∧
      cM.regs.X1 = c₀.regs.X1 ∧ cM.regs.X2 = spInit ∧ cM.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      cM.regs.X4 = mlkemQInv32Bv ∧ cM.regs.X7 = vecBufBase ∧ cM.regs.X8 = cfg.roBase ∧
      cM.regs.X9 = mlkemMask16Bv ∧ cM.regs.X10 = t4 ∧
      cM.regs.X11.setWidth 16 = v ∧
      cM.regs.X12 = polyABase + BitVec.ofNat 32 (2 * idx) ∧
      cM.regs.X13 = BitVec.ofNat 32 rem ∧ cM.regs.X14 = 0x55555555#32 ∧ cM.regs.X15 = mode := by
    cases hm : (mode == 0#32)
    · have hne : (mode != 0#32) = true := by simp [bne, hm]
      have hpc1 : cH.pc = BitVec.ofNat 32 (0x1a4 + cfg.subrOff) := by
        dsimp only [cH, pcAfterH]; simp [hne]
      obtain ⟨old16, hold16⟩ : ∃ x : BitVec 16, getPolyHalf polyA idx = x := ⟨_, rfl⟩
      obtain ⟨old32, hold32⟩ : ∃ x : BitVec 32, old16.zeroExtend 32 = x := ⟨_, rfl⟩
      have hReadOld : (bioReadHalf cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (2 * idx) +
          (0 : Int64).toBitVec.setWidth 32)).zeroExtend 32 = old32 := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          bioReadHalf_polyA cfg.cid sh₀ polyA idx hidx hpaL hpa, hold16, hold32]
      let qBv := BitVec.ofNat 32 mlkemQ
      obtain ⟨s0, hs0⟩ : ∃ x : BitVec 32, diff + old32 = x := ⟨_, rfl⟩
      obtain ⟨m0, hm0⟩ : ∃ x : BitVec 32, BitVec.sshiftRight s0 31 = x := ⟨_, rfl⟩
      obtain ⟨m0q, hm0q⟩ : ∃ x : BitVec 32, m0 &&& qBv = x := ⟨_, rfl⟩
      obtain ⟨s1, hs1⟩ : ∃ x : BitVec 32, s0 + m0q = x := ⟨_, rfl⟩
      obtain ⟨s2, hs2⟩ : ∃ x : BitVec 32, s1 - qBv = x := ⟨_, rfl⟩
      obtain ⟨m1, hm1⟩ : ∃ x : BitVec 32, BitVec.sshiftRight s2 31 = x := ⟨_, rfl⟩
      obtain ⟨m1q, hm1q⟩ : ∃ x : BitVec 32, m1 &&& qBv = x := ⟨_, rfl⟩
      obtain ⟨res, hres⟩ : ∃ x : BitVec 32, s2 + m1q = x := ⟨_, rfl⟩
      let mk1 (pcO : Nat) (r5 r6 r11 gm : BitVec 32) : BioCoreState :=
        { cH with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                  regs := { cH.regs with X5 := r5, X6 := r6, X11 := r11 }, gpioMask := gm }
      let c1a := mk1 0x1a8 cH.regs.X5 old32 diff cH.gpioMask
      let c1b := mk1 0x1ac cH.regs.X5 old32 s0 cH.gpioMask
      let c1c := mk1 0x1b0 m0 old32 s0 cH.gpioMask
      let c1d := mk1 0x1b4 m0q old32 s0 cH.gpioMask
      let c1e := mk1 0x1b8 m0q old32 s1 cH.gpioMask
      let c1f := mk1 0x1bc m0q s2 s1 cH.gpioMask
      let c1g := mk1 0x1c0 m0q s2 s1 m1
      let c1h := mk1 0x1c4 m0q s2 s1 m1q
      let c1i := mk1 0x1c8 m0q s2 res m1q
      have hEv1 : evalBioBlockSafe cfg.cid spInit.toNat (cbd2Mode1Ops cfg.subrOff) cH sh₀ =
          some (c1i, sh₀) :=
        evalBioBlockSafe_cons (c₁ := c1a) hpc1 (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpc1, bioGetReg_x12, show cH.regs.X12 = polyABase +
            BitVec.ofNat 32 (2 * idx) from hx12,
            hReadOld, bioSetReg_x6, hShift 0x1a4 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [c1a, mk1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := c1b) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x11, bioGetReg_x6, show c1a.regs.X11 = diff from rfl,
            show c1a.regs.X6 = old32 from rfl, hs0, bioSetReg_x11,
            show c1a.pc = BitVec.ofNat 32 (0x1a8 + cfg.subrOff) from rfl,
            hShift 0x1a8 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [c1a, c1b, mk1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := c1c) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x11, show c1b.regs.X11 = s0 from rfl, ite_eq_left (by omega : 31 < 32),
            hm0, bioSetReg_x5, show c1b.pc = BitVec.ofNat 32 (0x1ac + cfg.subrOff) from rfl,
            hShift 0x1ac 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [c1b, c1c, mk1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := c1d) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x5, bioGetReg_x3, show c1c.regs.X5 = m0 from rfl,
            show c1c.regs.X3 = qBv from hx3, hm0q, bioSetReg_x5,
            show c1c.pc = BitVec.ofNat 32 (0x1b0 + cfg.subrOff) from rfl,
            hShift 0x1b0 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [c1c, c1d, mk1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := c1e) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x11, bioGetReg_x5, show c1d.regs.X11 = s0 from rfl,
            show c1d.regs.X5 = m0q from rfl, hs1, bioSetReg_x11,
            show c1d.pc = BitVec.ofNat 32 (0x1b4 + cfg.subrOff) from rfl,
            hShift 0x1b4 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [c1d, c1e, mk1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := c1f) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x11, bioGetReg_x3, show c1e.regs.X11 = s1 from rfl,
            show c1e.regs.X3 = qBv from hx3, hs2, bioSetReg_x6,
            show c1e.pc = BitVec.ofNat 32 (0x1b8 + cfg.subrOff) from rfl,
            hShift 0x1b8 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [c1e, c1f, mk1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := c1g) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x6, show c1f.regs.X6 = s2 from rfl, ite_eq_left (by omega : 31 < 32),
            hm1, bioSetReg_x26, show c1f.pc = BitVec.ofNat 32 (0x1bc + cfg.subrOff) from rfl,
            hShift 0x1bc 4 (by omega) (by omega) (by decide) (by decide)]) <|
        evalBioBlockSafe_cons (c₁ := c1h) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x26, bioGetReg_x3, show c1g.gpioMask = m1 from rfl,
            show c1g.regs.X3 = qBv from hx3, hm1q, bioSetReg_x26,
            show c1g.pc = BitVec.ofNat 32 (0x1c0 + cfg.subrOff) from rfl,
            hShift 0x1c0 4 (by omega) (by omega) (by decide) (by decide)]) <|
        evalBioBlockSafe_cons (c₁ := c1i) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x6, bioGetReg_x26, show c1h.regs.X6 = s2 from rfl,
            show c1h.gpioMask = m1q from rfl, hres, bioSetReg_x11,
            show c1h.pc = BitVec.ofNat 32 (0x1c4 + cfg.subrOff) from rfl,
            hShift 0x1c4 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [c1h, c1i, mk1, BioRegs.set])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨h1, _, _, _⟩ :=
        coreIoExec_bioBlock hok (cbd2Mode1Ops cfg.subrOff) (c₀ := cH) hnt hnp him hChk1 hEv1
      have hResEq : res.setWidth 16 = v := by
        dsimp only [v, cbd2CoeffOut, qBv] at *
        rw [hm]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ha, ht2, hb, hdiff, hold16, hold32, hs0, hm0, hm0q, hs1, hs2, hm1, hm1q, hres]
      exact ⟨c1i, _, _, h1, rfl, hnt, hnp, rfl, hx2, hx3, hx4, hx7, hx8, hx9, rfl, hResEq,
        hx12, hx13, hx14, hx15⟩
    · have hne : (mode != 0#32) = false := by simp [bne, hm]
      have hpc0 : cH.pc = BitVec.ofNat 32 (0x1a0 + cfg.subrOff) := by
        dsimp only [cH, pcAfterH]; simp [hne]
      obtain ⟨res, hres⟩ : ∃ x : BitVec 32, diff + BitVec.ofNat 32 mlkemQ = x := ⟨_, rfl⟩
      let c0a : BioCoreState := { cH with pc := BitVec.ofNat 32 (0x1a2 + cfg.subrOff),
                                          regs := { cH.regs with X11 := res } }
      let c0b : BioCoreState := { c0a with pc := BitVec.ofNat 32 (0x1c8 + cfg.subrOff) }
      have hEv0 : evalBioBlockSafe cfg.cid spInit.toNat (cbd2Mode0Ops cfg.subrOff) cH sh₀ =
          some (c0b, sh₀) :=
        evalBioBlockSafe_cons (c₁ := c0a) hpc0 (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpc0, bioGetReg_x11, bioGetReg_x3, show cH.regs.X11 = diff from rfl,
            show cH.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hres, bioSetReg_x11,
            hShift 0x1a0 2 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [c0a, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := c0b) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [show c0a.pc = BitVec.ofNat 32 (0x1a2 + cfg.subrOff) from rfl,
            show (38 : Int64).toBitVec.setWidth 32 = 38#32 from rfl,
            hShift 0x1a2 38 (by omega) (by omega) (by decide) (by decide), bioSetReg_x0])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨h0, _, _, _⟩ :=
        coreIoExec_bioBlock hok (cbd2Mode0Ops cfg.subrOff) (c₀ := cH) hnt hnp him hChk0 hEv0
      have hResEq : res.setWidth 16 = v := by
        dsimp only [v, cbd2CoeffOut]; rw [hm]
        simp only [↓reduceIte]; rw [ha, ht2, hb, hdiff, hres]
      exact ⟨c0b, _, _, h0, rfl, hnt, hnp, rfl, hx2, hx3, hx4, hx7, hx8, hx9, rfl, hResEq,
        hx12, hx13, hx14, hx15⟩
  obtain ⟨cM, pcsM, nM, hMidExec, hpcM, hntM, hnpM, hx1M, hx2M, hx3M, hx4M, hx7M, hx8M, hx9M,
    hx10M, hx11M, hx12M, hx13M, hx14M, hx15M⟩ := hMid
  -- Phase 3: store halfword, advance x12 += 2, dec x13, loop branch
  have hPAAddr : (polyABase + BitVec.ofNat 32 (2 * idx)).toNat = 0xc00 + 2 * idx := by
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hAdd2 : polyABase + BitVec.ofNat 32 (2 * idx) + 2#32 =
      polyABase + BitVec.ofNat 32 (2 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hDecRem : BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (rem - 1) := by
    rw [int64_neg1_sw32]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hBneRem : (BitVec.ofNat 32 (rem - 1) != 0#32) = decide (rem - 1 ≠ 0) := by
    by_cases hz : rem - 1 = 0
    · rw [hz]; decide
    · simp only [hz, not_false_eq_true, decide_true, bne_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 32)] at h1; omega
  let sh₁ := bioWriteHalf cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (2 * idx)) v
  let nextPc := BitVec.ofNat 32 (if rem - 1 = 0 then 0x1d4 + cfg.subrOff else 0x18c + cfg.subrOff)
  let cT1 : BioCoreState := { cM with pc := BitVec.ofNat 32 (0x1cc + cfg.subrOff) }
  let cT2 : BioCoreState :=
    { cM with pc := BitVec.ofNat 32 (0x1d0 + cfg.subrOff),
                                      regs :=
                { cM.regs with X12 := polyABase +
                                        BitVec.ofNat 32 (2 * (idx + 1)) } }
  let cT3 : BioCoreState :=
    { cM with pc := BitVec.ofNat 32 (0x1d2 + cfg.subrOff),
                                      regs :=
                { cM.regs with X12 := polyABase +
                                        BitVec.ofNat 32 (2 * (idx + 1)),
                                                             X13 := BitVec.ofNat 32 (rem - 1) } }
  let c₁ : BioCoreState := { cT3 with pc := nextPc }
  have hEvT : evalBioBlockSafe cfg.cid spInit.toNat (cbd2NibTailOps cfg.subrOff) cM sh₀ =
      some (c₁, sh₁) :=
    evalBioBlockSafe_cons (c₁ := cT1) (sh₁ := sh₁) hpcM (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcM, bioGetReg_x12, bioGetReg_x11, hx12M,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hx11M,
        ite_eq_left (by rw [hPAAddr]; simp [spInit]; omega),
        ite_eq_left (by rw [hPAAddr]; omega),
        hShift 0x1c8 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cT2) (sh₁ := sh₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, show cT1.regs.X12 = polyABase + BitVec.ofNat 32 (2 * idx) from hx12M,
        show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl, hAdd2, bioSetReg_x12,
        show cT1.pc = BitVec.ofNat 32 (0x1cc + cfg.subrOff) from rfl,
        hShift 0x1cc 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cT1, cT2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cT3) (sh₁ := sh₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x13, show cT2.regs.X13 = BitVec.ofNat 32 rem from hx13M, hDecRem,
        bioSetReg_x13, show cT2.pc = BitVec.ofNat 32 (0x1d0 + cfg.subrOff) from rfl,
        hShift 0x1d0 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cT2, cT3, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c₁) (sh₁ := sh₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x13, bioGetReg_x0, show cT3.regs.X13 = BitVec.ofNat 32 (rem - 1) from rfl,
        hBneRem, show cT3.pc = BitVec.ofNat 32 (0x1d2 + cfg.subrOff) from rfl]
      by_cases hz : rem - 1 = 0
      · simp only [c₁, nextPc, hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, hShift 0x1d2 2 (by omega) (by omega) (by decide) (by decide)]
      · have hBack : (BitVec.ofNat 32 (0x1d2 + cfg.subrOff) +
          (-70 : Int64).toBitVec.setWidth 32) &&&
            ~~~1#32 = BitVec.ofNat 32 (0x18c + cfg.subrOff) :=
          bv32_shift_pc_sub 0x1d2 cfg.subrOff 70 (by omega) (by decide) hse (by decide) (by omega)
        simp only [c₁, nextPc, hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, hBack])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hTail, _, _, him₁⟩ :=
    coreIoExec_bioBlock hok (cbd2NibTailOps cfg.subrOff) (c₀ := cM) hntM hnpM him hChkT hEvT
  have hsp0 : bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit :=
    bioReadWord32_bioWriteHalf_ne cfg.cid sh₀ _ spInit v (by rw [hPAAddr]; omega) (by decide)
      (by rw [hPAAddr]; simp [spInit]; omega)
  have hsp8 : bioReadWord32 cfg.cid sh₁ (spInit + 8#32) =
    bioReadWord32 cfg.cid sh₀ (spInit + 8#32) :=
    bioReadWord32_bioWriteHalf_ne cfg.cid sh₀ _ (spInit +
      8#32) v (by rw [hPAAddr]; omega) (by decide)
      (by rw [hPAAddr]; simp [spInit]; omega)
  have hpa₁ : readBioWords cfg.cid sh₁ polyABase 128 = setPolyHalf polyA idx v :=
    readBioWords_bioWriteHalf_polyA cfg.cid sh₀ polyA idx v hidx hpaL hpa
  have hvb₁ : readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf :=
    (readBioWords_bioWriteHalf_disjoint cfg.cid sh₀ _ v vecBufBase 128 (by rw [hPAAddr]; omega)
      (by decide) (by rw [hPAAddr]; simp [vecBufBase]; omega)).trans hvb
  have hComb := coreIoExec_seq (coreIoExec_seq hHead hMidExec) hTail
  exact ⟨c₁, _, _, (fun clks hcl => by
      have h := hComb clks hcl; rw [List.append_nil, List.append_nil] at h; exact h),
    rfl, hntM, hnpM, hx1M, hx2M, hx3M, hx4M, hx7M, hx8M, hx9M, hx10M.trans ht4.symm, rfl, rfl,
    hx14M, hx15M, him₁, hsp0, hsp8, hpa₁, hvb₁⟩

/-- **Complete End-to-End `CoreStreamExec` for `.L_cbd2_poly_a`** (`0x16c + subrOff → ra`) on
BOTH Core 1 and Core 2: pops 32 random words, updates all 256 halfwords of `POLY_A` via
`c12Cbd2ApplyWords mode 0 words polyA`, preserves `sp[0]`, `sp[8]`, `VEC_BUF`, and returns
to `ra`! -/
theorem cbd2_poly_a_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {mode : BitVec 32} {words polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x16c + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv) (hx15 : c₀.regs.X15 = mode)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hwL : words.length = 32) (hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkPro : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2ProOps cfg.subrOff) = true)
    (hChkPop : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x174 + cfg.subrOff)
      (.ADDI .x10 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkPrep : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2WordPrepOps cfg.subrOff) =
      true)
    (hChkNH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2NibHeadOps cfg.subrOff) = true)
    (hChk0 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2Mode0Ops cfg.subrOff) = true)
    (hChk1 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2Mode1Ops cfg.subrOff) = true)
    (hChkNT : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbd2NibTailOps cfg.subrOff) = true)
    (hChkBr : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x1d4 + cfg.subrOff)
      (.BNE .x12 .x7 (.int64 (-96))) 4 = true)
    (hChkRet : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x1d8 + cfg.subrOff)
      (.JALR .x0 .x1 (.int64 0)) 4 = true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ (words.map (BioIoOp.fifoPop cfg.fifoId)) c₁ sh₁ ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      bioReadWord32 cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords cfg.cid sh₁ polyABase 128 = c12Cbd2ApplyWords mode 0 words polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x300 → sz < 64 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hEvenPc : ∀ a, a < 0x300 → a % 2 = 0 →
      BitVec.ofNat 32 (a + cfg.subrOff) &&& ~~~1#32 = BitVec.ofNat 32 (a + cfg.subrOff) := by
    intro a ha h2
    have h1 := bv32_nextPc_even (a + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  have hMask55 : bioReadWord32 cfg.cid sh₀ (cfg.roBase + (40 : Int64).toBitVec.setWidth 32) =
      0x55555555#32 := by
    rw [show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl]
    exact (rodata_word_eq hok him 10 (by omega)).trans (show mlkemConstsWords[10] =
      0x55555555#32 by decide)
  obtain ⟨m55, hm55⟩ : ∃ v : BitVec 32, (0x55555555#32 : BitVec 32) = v := ⟨_, rfl⟩
  rw [hm55] at hMask55
  let cP1 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x16e + cfg.subrOff),
                                      regs := { c₀.regs with X12 := polyABase } }
  let cP2 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x170 + cfg.subrOff),
                                      regs := { c₀.regs with X12 := polyABase, X14 := m55 } }
  let cP : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x174 + cfg.subrOff),
                                     regs :=
                { c₀.regs with X7 := vecBufBase, X12 := polyABase,
                                       X14 := m55 } }
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat (cbd2ProOps cfg.subrOff) c₀ sh₀ =
      some (cP, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cP1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x2, hx2, show spInit + (64 : Int64).toBitVec.setWidth 32 =
        polyABase by decide,
        bioSetReg_x12, hShift 0x16c 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, show cP1.regs.X8 = cfg.roBase from hx8, hMask55, bioSetReg_x14,
        show cP1.pc = BitVec.ofNat 32 (0x16e + cfg.subrOff) from rfl,
        hShift 0x16e 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, cP2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, show cP2.regs.X12 = polyABase from rfl,
        show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x7,
        show cP2.pc = BitVec.ofNat 32 (0x170 + cfg.subrOff) from rfl,
        hShift 0x170 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP2, cP, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPro, _, _, _⟩ :=
    coreIoExec_bioBlock hok (cbd2ProOps cfg.subrOff) hnt hnp him hChkPro hProEv
  -- Inner 8-nibble loop induction
  have hNibs : ∀ (n : Nat) (hn : n ≤ 8) (idx : Nat) (hidx : idx + n ≤ 256)
      (cN : BioCoreState) (shN : BioSharedState) (t : BitVec 32) (curPA : List (BitVec 32)),
      1 ≤ n → cN.pc = BitVec.ofNat 32 (0x18c + cfg.subrOff) →
      cN.trapped = false → cN.pendingWb = none →
      cN.regs.X1 = c₀.regs.X1 → cN.regs.X2 = spInit → cN.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cN.regs.X4 = mlkemQInv32Bv → cN.regs.X7 = vecBufBase →
      cN.regs.X8 = cfg.roBase → cN.regs.X9 = mlkemMask16Bv →
      cN.regs.X10 = t → cN.regs.X12 = polyABase + BitVec.ofNat 32 (2 * idx) →
      cN.regs.X13 = BitVec.ofNat 32 n → cN.regs.X14 = 0x55555555#32 → cN.regs.X15 = mode →
      ImemMatchesImage (shN.imems.get cfg.cid) cfg.img →
      curPA.length = 128 →
      readBioWords cfg.cid shN polyABase 128 = curPA →
      readBioWords cfg.cid shN vecBufBase 128 = vecBuf →
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        CoreStreamExec cfg.cid cN shN [] cE shE ∧
        cE.pc = BitVec.ofNat 32 (0x1d4 + cfg.subrOff) ∧ cE.trapped = false ∧ cE.pendingWb = none ∧
        cE.regs.X1 = c₀.regs.X1 ∧ cE.regs.X2 = spInit ∧ cE.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        cE.regs.X4 = mlkemQInv32Bv ∧ cE.regs.X7 = vecBufBase ∧
        cE.regs.X8 = cfg.roBase ∧ cE.regs.X9 = mlkemMask16Bv ∧
        cE.regs.X12 = polyABase + BitVec.ofNat 32 (2 * (idx + n)) ∧
        cE.regs.X14 = 0x55555555#32 ∧ cE.regs.X15 = mode ∧
        ImemMatchesImage (shE.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid shE spInit = bioReadWord32 cfg.cid shN spInit ∧
        bioReadWord32 cfg.cid shE (spInit + 8#32) = bioReadWord32 cfg.cid shN (spInit + 8#32) ∧
        readBioWords cfg.cid shE polyABase 128 = cbd2ApplyNibs mode t idx n curPA ∧
        readBioWords cfg.cid shE vecBufBase 128 = vecBuf := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _ hge; omega
    | succ r ih =>
      intro hn idx hidx cN shN t curPA _ hpcN hntN hnpN hx1N hx2N hx3N hx4N hx7N hx8N hx9N
        hx10N hx12N hx13N hx14N hx15N himN hcurL hpaN hvbN
      obtain ⟨cM, _, _, hStep, hpcM, hntM, hnpM, hx1M, hx2M, hx3M, hx4M, hx7M, hx8M, hx9M,
        hx10M, hx12M, hx13M, hx14M, hx15M, himM, hsp0M, hsp8M, hpaM, hvbM⟩ :=
        cbd2_nib_exec hok (by omega : idx < 256) (by omega) hn hoffLt hpcN hntN hnpN hx2N hx3N
          hx4N hx7N hx8N hx9N hx10N hx12N hx13N hx14N hx15N himN hcurL hpaN hvbN
          hChkNH hChk0 hChk1 hChkNT
      cases r with
      | zero =>
        refine ⟨cM, _, CoreStreamExec.of_coreIoExec hStep, by simpa using hpcM, hntM, hnpM,
          hx1M.trans hx1N, hx2M, hx3M, hx4M, hx7M, hx8M, hx9M, hx12M, hx14M, hx15M, himM,
          hsp0M, hsp8M, hpaM, hvbM⟩
      | succ r' =>
        have hpcLoop : cM.pc = BitVec.ofNat 32 (0x18c + cfg.subrOff) := by simpa using hpcM
        obtain ⟨cE, shE, hRest, hpcE, hntE, hnpE, hx1E, hx2E, hx3E, hx4E, hx7E, hx8E, hx9E,
          hx12E, hx14E, hx15E, himE, hsp0E, hsp8E, hpaE, hvbE⟩ :=
          ih (by omega) (idx + 1) (by omega) cM _ (t >>> 4) _ (by omega) hpcLoop hntM hnpM
            (hx1M.trans hx1N) hx2M hx3M hx4M hx7M hx8M hx9M hx10M hx12M (by simpa using hx13M)
            hx14M hx15M himM (by rw [setPolyHalf_length, hcurL]) hpaM hvbM
        have sComb := (CoreStreamExec.of_coreIoExec hStep).trans hRest
        rw [List.nil_append] at sComb
        refine ⟨cE, shE, sComb, hpcE, hntE, hnpE, hx1E, hx2E, hx3E, hx4E, hx7E, hx8E, hx9E,
          by simpa [show idx + 1 + (r' + 1) = idx + (r' + 2) by omega] using hx12E,
          hx14E, hx15E, himE, hsp0E.trans hsp0M, hsp8E.trans hsp8M, hpaE, hvbE⟩
  -- Outer 32-word loop induction
  have hWords : ∀ (wIdx : Nat) (hw : wIdx ≤ 32) (ws : List (BitVec 32)),
      ws.length = 32 - wIdx →
      ∀ (cW : BioCoreState) (shW : BioSharedState) (curPA : List (BitVec 32)),
      cW.pc = BitVec.ofNat 32 (0x174 + cfg.subrOff) →
      cW.trapped = false → cW.pendingWb = none →
      cW.regs.X1 = c₀.regs.X1 → cW.regs.X2 = spInit → cW.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cW.regs.X4 = mlkemQInv32Bv → cW.regs.X7 = vecBufBase →
      cW.regs.X8 = cfg.roBase → cW.regs.X9 = mlkemMask16Bv →
      cW.regs.X12 = polyABase + BitVec.ofNat 32 (16 * wIdx) →
      cW.regs.X14 = 0x55555555#32 → cW.regs.X15 = mode →
      ImemMatchesImage (shW.imems.get cfg.cid) cfg.img →
      curPA.length = 128 →
      readBioWords cfg.cid shW polyABase 128 = curPA →
      readBioWords cfg.cid shW vecBufBase 128 = vecBuf →
      ∃ (cL : BioCoreState) (shL : BioSharedState),
        CoreStreamExec cfg.cid cW shW (ws.map (BioIoOp.fifoPop cfg.fifoId)) cL shL ∧
        (wIdx < 32 → cL.pc = BitVec.ofNat 32 (0x1d8 + cfg.subrOff)) ∧
        cL.trapped = false ∧ cL.pendingWb = none ∧
        cL.regs.X1 = c₀.regs.X1 ∧ cL.regs.X2 = spInit ∧ cL.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        cL.regs.X4 = mlkemQInv32Bv ∧ cL.regs.X8 = cfg.roBase ∧ cL.regs.X9 = mlkemMask16Bv ∧
        ImemMatchesImage (shL.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid shL spInit = bioReadWord32 cfg.cid shW spInit ∧
        bioReadWord32 cfg.cid shL (spInit + 8#32) = bioReadWord32 cfg.cid shW (spInit + 8#32) ∧
        readBioWords cfg.cid shL polyABase 128 = c12Cbd2ApplyWords mode wIdx ws curPA ∧
        readBioWords cfg.cid shL vecBufBase 128 = vecBuf := by
    intro wIdx hw ws hwsL
    induction hrem : 32 - wIdx generalizing wIdx ws with
    | zero =>
      intro cW shW curPA _ hntW hnpW hx1W hx2W hx3W hx4W _ hx8W hx9W _ _ _ himW _ hpaW hvbW
      have hNil : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hNil
      exact ⟨cW, shW, .refl _ _, fun h => absurd h (by omega), hntW, hnpW, hx1W, hx2W, hx3W, hx4W,
        hx8W, hx9W, himW, rfl, rfl, hpaW, hvbW⟩
    | succ r ih =>
      intro cW shW curPA hpcW hntW hnpW hx1W hx2W hx3W hx4W hx7W hx8W hx9W hx12W hx14W hx15W
        himW hcurL hpaW hvbW
      cases ws with
      | nil => simp at hwsL; omega
      | cons w rest =>
        have hwLt : wIdx < 32 := by omega
        let shIn := withFifoAndEvents shW (fifoWithWord cfg.fifoId w) shW.eventBits
        have hPop := coreIoExec_fifoPop_addi_at hok (0x174 + cfg.subrOff) 4 (c := cW) (sh := shIn)
          hpcW hntW hnpW himW (by decide) (by decide) (fifoWithWord_entries cfg.fifoId w) hChkPop
        let cPop : BioCoreState := { cW with pc := BitVec.ofNat 32 (0x178 + cfg.subrOff),
                                             regs := cW.regs.set .x10 w }
        let shPop :=
          { shIn with fifos := shIn.fifos.set cfg.fifoId (shIn.fifos.get cfg.fifoId).pop.2 }
        have hPop' : ∀ clks, clks.length = 1 →
            CoreIoExec cfg.cid cW shIn clks cPop shPop [BioIoOp.fifoPop cfg.fifoId w]
              [BitVec.ofNat 32 (0x174 + cfg.subrOff)] := by
          intro clks hcl
          have h := hPop clks hcl
          rw [hEvenPc 0x174 (by omega) (by decide),
            hShift 0x174 4 (by omega) (by omega) (by decide) (by decide)] at h
          exact h
        obtain ⟨w0, hw0⟩ : ∃ v : BitVec 32, w &&& m55 = v := ⟨_, rfl⟩
        obtain ⟨ws1, hws1⟩ : ∃ v : BitVec 32, w >>> 1 = v := ⟨_, rfl⟩
        obtain ⟨w1, hw1⟩ : ∃ v : BitVec 32, ws1 &&& m55 = v := ⟨_, rfl⟩
        obtain ⟨t, ht⟩ : ∃ v : BitVec 32, w0 + w1 = v := ⟨_, rfl⟩
        let cQ1 : BioCoreState := { cPop with pc := BitVec.ofNat 32 (0x17c + cfg.subrOff),
                                              regs := { cPop.regs with X11 := w0 } }
        let cQ2 : BioCoreState := { cPop with pc := BitVec.ofNat 32 (0x180 + cfg.subrOff),
                                              regs := { cPop.regs with X6 := ws1, X11 := w0 } }
        let cQ3 : BioCoreState := { cPop with pc := BitVec.ofNat 32 (0x184 + cfg.subrOff),
                                              regs := { cPop.regs with X6 := w1, X11 := w0 } }
        let cQ4 : BioCoreState :=
          { cPop with
            pc := BitVec.ofNat 32 (0x188 + cfg.subrOff),
                                              regs :=
                { cPop.regs with X6 := w1, X10 := t,
                                                X11 := w0 } }
        let cQ5 : BioCoreState :=
          { cPop with
            pc := BitVec.ofNat 32 (0x18c + cfg.subrOff),
                                              regs :=
                { cPop.regs with X6 := w1, X10 := t,
                                                X11 := w0, X13 := 8#32 } }
        have hPrepEv : evalBioBlockSafe cfg.cid spInit.toNat (cbd2WordPrepOps cfg.subrOff) cPop
          shPop =
            some (cQ5, shPop) :=
          evalBioBlockSafe_cons (c₁ := cQ1) rfl (by
            dsimp only [evalBioOpSafe, evalBioOp]
            rw [bioGetReg_x10, bioGetReg_x14, show cPop.regs.X10 = w from rfl,
              show cPop.regs.X14 = m55 from hx14W.trans hm55, hw0, bioSetReg_x11,
              show cPop.pc = BitVec.ofNat 32 (0x178 + cfg.subrOff) from rfl,
              hShift 0x178 4 (by omega) (by omega) (by decide) (by decide)]
            dsimp only [cQ1, BioRegs.set]) <|
          evalBioBlockSafe_cons (c₁ := cQ2) rfl (by
            dsimp only [evalBioOpSafe, evalBioOp]
            rw [bioGetReg_x10, show cQ1.regs.X10 = w from rfl, ite_eq_left (by omega : 1 < 32),
              hws1,
              bioSetReg_x6, show cQ1.pc = BitVec.ofNat 32 (0x17c + cfg.subrOff) from rfl,
              hShift 0x17c 4 (by omega) (by omega) (by decide) (by decide)]
            dsimp only [cQ1, cQ2, BioRegs.set]) <|
          evalBioBlockSafe_cons (c₁ := cQ3) rfl (by
            dsimp only [evalBioOpSafe, evalBioOp]
            rw [bioGetReg_x6, bioGetReg_x14, show cQ2.regs.X6 = ws1 from rfl,
              show cQ2.regs.X14 = m55 from hx14W.trans hm55, hw1, bioSetReg_x6,
              show cQ2.pc = BitVec.ofNat 32 (0x180 + cfg.subrOff) from rfl,
              hShift 0x180 4 (by omega) (by omega) (by decide) (by decide)]
            dsimp only [cQ2, cQ3, BioRegs.set]) <|
          evalBioBlockSafe_cons (c₁ := cQ4) rfl (by
            dsimp only [evalBioOpSafe, evalBioOp]
            rw [bioGetReg_x11, bioGetReg_x6, show cQ3.regs.X11 = w0 from rfl,
              show cQ3.regs.X6 = w1 from rfl, ht, bioSetReg_x10,
              show cQ3.pc = BitVec.ofNat 32 (0x184 + cfg.subrOff) from rfl,
              hShift 0x184 4 (by omega) (by omega) (by decide) (by decide)]
            dsimp only [cQ3, cQ4, BioRegs.set]) <|
          evalBioBlockSafe_cons (c₁ := cQ5) rfl (by
            dsimp only [evalBioOpSafe, evalBioOp]
            rw [bioGetReg_x0, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
              BitVec.zero_add,
              bioSetReg_x13, show cQ4.pc = BitVec.ofNat 32 (0x188 + cfg.subrOff) from rfl,
              hShift 0x188 4 (by omega) (by omega) (by decide) (by decide)]
            dsimp only [cQ4, cQ5, BioRegs.set])
          (evalBioBlockSafe_nil _ _ _ _)
        have himPop : ImemMatchesImage (shPop.imems.get cfg.cid) cfg.img := himW
        have hpaPop : readBioWords cfg.cid shPop polyABase 128 = curPA :=
          (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpaW
        have hvbPop : readBioWords cfg.cid shPop vecBufBase 128 = vecBuf :=
          (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvbW
        have hsp0Pop : bioReadWord32 cfg.cid shPop spInit = bioReadWord32 cfg.cid shW spInit :=
          bioReadWord32_of_imem_eq cfg.cid rfl spInit (by decide)
        have hsp8Pop : bioReadWord32 cfg.cid shPop (spInit + 8#32) =
          bioReadWord32 cfg.cid shW (spInit + 8#32) :=
          bioReadWord32_of_imem_eq cfg.cid rfl (spInit + 8#32) (by decide)
        have ⟨hPrep, _, _, _⟩ :=
          coreIoExec_bioBlock hok (cbd2WordPrepOps cfg.subrOff) (c₀ := cPop) (sh₀ := shPop)
            hntW hnpW himPop hChkPrep hPrepEv
        obtain ⟨cE, shE, hNibExec, hpcE, hntE, hnpE, hx1E, hx2E, hx3E, hx4E, hx7E, hx8E, hx9E,
          hx12E, hx14E, hx15E, himE, hsp0E, hsp8E, hpaE, hvbE⟩ :=
          hNibs 8 (by omega) (8 * wIdx) (by omega) cQ5 shPop t curPA (by omega) rfl hntW hnpW
            hx1W hx2W hx3W hx4W hx7W hx8W hx9W rfl
            (show cQ5.regs.X12 = polyABase + BitVec.ofNat 32 (2 * (8 * wIdx)) from by
              rw [show 2 * (8 * wIdx) = 16 * wIdx by omega]; exact hx12W)
            rfl hx14W hx15W himPop hcurL hpaPop hvbPop
        have hx12E' : cE.regs.X12 = polyABase + BitVec.ofNat 32 (16 * (wIdx + 1)) := by
          simpa [show 2 * (8 * wIdx + 8) = 16 * (wIdx + 1) by omega] using hx12E
        have hBneW : (polyABase + BitVec.ofNat 32 (16 * (wIdx + 1)) != vecBufBase) =
            decide (wIdx + 1 < 32) := by
          by_cases hlt : wIdx + 1 < 32
          · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
            intro h; have h1 := congrArg BitVec.toNat h
            simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          · have h31 : wIdx = 31 := by omega
            subst h31; decide
        let nextPc :=
          BitVec.ofNat 32 (if wIdx + 1 < 32 then 0x174 + cfg.subrOff else 0x1d8 + cfg.subrOff)
        let cBr : BioCoreState := { cE with pc := nextPc }
        have hBr := coreIoExec_pureStep_at hok (0x1d4 + cfg.subrOff) _ 4 (c := cE) (sh := shE)
          (c' := cBr) (sh' := shE) hpcE hntE hnpE himE hChkBr (by
            dsimp only [evalBioOp]
            rw [hpcE, bioGetReg_x12, bioGetReg_x7, hx12E', hx7E, hBneW]
            by_cases hlt : wIdx + 1 < 32
            · have hBack : (BitVec.ofNat 32 (0x1d4 + cfg.subrOff) +
                (-96 : Int64).toBitVec.setWidth 32) &&&
                  ~~~1#32 = BitVec.ofNat 32 (0x174 + cfg.subrOff) :=
                bv32_shift_pc_sub 0x1d4 cfg.subrOff 96 (by omega) (by decide) hse (by decide)
                  (by omega)
              simp only [cBr, nextPc, hlt, decide_true, ↓reduceIte, hBack]
            · simp only [cBr, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
                hShift 0x1d4 4 (by omega) (by omega) (by decide) (by decide)])
        have hTEq : t = (w &&& 0x55555555#32) + ((w >>> 1) &&& 0x55555555#32) := by
          rw [← ht, ← hw0, ← hw1, ← hws1, ← hm55]
        have sWord : CoreStreamExec cfg.cid cW shW [BioIoOp.fifoPop cfg.fifoId w] cBr shE := by
          have s1 := CoreStreamExec.env (sh₀ := shW) (sh₀' := shIn) rfl rfl
            (CoreStreamExec.of_coreIoExec (fun clks hcl => by
              have h := coreIoExec_seq hPop' hPrep clks hcl; rw [List.append_nil] at h; exact h))
          have s2 := (s1.trans hNibExec).trans (CoreStreamExec.of_coreIoExec hBr)
          rw [List.append_nil, List.append_nil] at s2; exact s2
        cases r with
        | zero =>
          have h31 : wIdx = 31 := by omega
          subst h31
          have hNil : rest = [] :=
            List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hwsL; omega)
          subst hNil
          refine ⟨cBr, shE, sWord, fun _ => by simp [cBr, nextPc], hntE, hnpE, hx1E, hx2E, hx3E,
            hx4E, hx8E, hx9E, himE, hsp0E.trans hsp0Pop, hsp8E.trans hsp8Pop, ?_, hvbE⟩
          rw [hpaE, hTEq]; rfl
        | succ r' =>
          have hw1Lt : wIdx + 1 < 32 := by omega
          obtain ⟨cL, shL, hRest, hpcL, hntL, hnpL, hx1L, hx2L, hx3L, hx4L, hx8L, hx9L,
            himL, hsp0L, hsp8L, hpaL', hvbL'⟩ :=
            ih (wIdx +
              1) (by omega) rest (by simp only [List.length_cons] at hwsL; omega) (by omega)
              cBr shE _ (by simp [cBr, nextPc, hw1Lt]) hntE hnpE hx1E hx2E hx3E hx4E hx7E hx8E hx9E
              hx12E' hx14E hx15E himE (by rw [cbd2ApplyNibs_length, hcurL]) hpaE hvbE
          refine ⟨cL, shL, sWord.trans hRest, fun _ => hpcL hw1Lt, hntL, hnpL, hx1L, hx2L, hx3L,
            hx4L, hx8L, hx9L, himL, hsp0L.trans (hsp0E.trans hsp0Pop),
            hsp8L.trans (hsp8E.trans hsp8Pop), ?_, hvbL'⟩
          rw [hpaL', hTEq]; rfl
  obtain ⟨cL, sh₁, hLoop, hpcL, hntL, hnpL, hx1L, hx2L, hx3L, hx4L, hx8L, hx9L,
    him₁, hsp0₁, hsp8₁, hpa₁, hvb₁⟩ :=
    hWords 0 (by omega) words (by omega) cP sh₀ polyA rfl hnt hnp rfl hx2 hx3 hx4 rfl hx8 hx9
      (by simp [cP]) (by simpa [cP] using hm55.symm) hx15 him hpaL hpa hvb
  have hpc1d8 : cL.pc = BitVec.ofNat 32 (0x1d8 + cfg.subrOff) := hpcL (by omega)
  let c₁ : BioCoreState := { cL with pc := c₀.regs.X1 &&& ~~~1#32 }
  have hRet := coreIoExec_pureStep_at hok (0x1d8 + cfg.subrOff) _ 4 (c := cL) (sh := sh₁)
    (c' := c₁) hpc1d8 hntL hnpL him₁ hChkRet (by
      dsimp only [evalBioOp]
      rw [bioGetReg_x1, hx1L, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, bioSetReg_x0])
  have sFull : CoreStreamExec cfg.cid c₀ sh₀ (words.map (BioIoOp.fifoPop cfg.fifoId)) c₁ sh₁ := by
    have s :=
      ((CoreStreamExec.of_coreIoExec hPro).trans hLoop).trans (CoreStreamExec.of_coreIoExec hRet)
    rw [List.nil_append, List.append_nil] at s; exact s
  exact ⟨c₁, sh₁, sFull, rfl, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L,
    him₁, hsp0₁, hsp8₁, hpa₁, hvb₁⟩

/-! ## 2. `.L_decomp_d` (`0xe4..0x168 + subrOff → ra`, `d ∈ {4, 10}`, `mode = 0`) -/

/-- Pure 1-coeff decompression step (matches `decompress_shift_exact` from `MlKemParamMath`!). -/
def decompVal (d : Nat) (raw : BitVec 32) : BitVec 16 :=
  let mask := (1#32 <<< d) - 1#32
  let half := (1#32 <<< d) >>> 1
  ((((raw &&& mask) * BitVec.ofNat 32 mlkemQ) + half) >>> d).setWidth 16

/-- Pure bit-buffer decompression state step over incoming word list `ws`. -/
def decompStep (d : Nat) (buf : BitVec 32) (bits : Nat) (ws : List (BitVec 32)) :
    BitVec 16 × BitVec 32 × Nat × List (BitVec 32) × Option (BitVec 32) :=
  if d ≤ bits then
    (decompVal d buf, buf >>> d, bits - d, ws, none)
  else
    match ws with
    | [] => (0#16, 0#32, 0, [], none)
    | w :: rest =>
      let raw := buf ||| (w <<< bits)
      let take := d - bits
      (decompVal d raw, w >>> take, 32 - take, rest, some w)

/-- Apply `n` decompression steps into `POLY_A` starting at halfword `idx`, returning
`(polyA_out, popped_words, remaining_words)`. -/
def decompRun (d : Nat) (idx : Nat) :
    Nat → BitVec 32 → Nat → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) × List (BitVec 32)
  | 0, _, _, _, polyA => (polyA, [])
  | n + 1, buf, bits, ws, polyA =>
    let (v, buf', bits', ws', popW) := decompStep d buf bits ws
    let (pa', pops') := decompRun d (idx + 1) n buf' bits' ws' (setPolyHalf polyA idx v)
    (pa', match popW with | none => pops' | some w => w :: pops')

/-- Exact pure instruction blocks of `.L_decomp_d` (`0xe4..0x168 + subrOff`). -/
noncomputable def decompProOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0xe4 + off, .ADDI .x7 .x10 (.int64 0), 4),
   (0xe8 + off, .SW .x15 ⟨.x2, .int64 16⟩, 2),
   (0xea + off, .ADDI .x27 .x0 (.int64 1), 2),
   (0xec + off, .SLL .x27 .x27 .x7, 4),
   (0xf0 + off, .SRLI .x5 .x27 1, 4),
   (0xf4 + off, .SW .x5 ⟨.x2, .int64 12⟩, 4),
   (0xf8 + off, .ADDI .x27 .x27 (.int64 (-1)), 2),
   (0xfa + off, .ADDI .x11 .x2 (.int64 64), 2),
   (0xfc + off, .ADDI .x13 .x0 (.int64 0), 2),
   (0xfe + off, .ADDI .x14 .x0 (.int64 0), 2),
   (0x100 + off, .ADDI .x12 .x11 (.int64 512), 4)]

def decompRefillOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x10c + off, .SLL .x15 .x6 .x14, 4),
   (0x110 + off, .OR .x10 .x13 .x15, 4),
   (0x114 + off, .SUB .x15 .x7 .x14, 4),
   (0x118 + off, .SRL .x13 .x6 .x15, 4),
   (0x11c + off, .ADDI .x14 .x0 (.int64 32), 4),
   (0x120 + off, .SUB .x14 .x14 .x15, 2),
   (0x122 + off, .JAL .x0 (.int64 14), 2)]

noncomputable def decompHaveOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x124 + off, .ADDI .x10 .x13 (.int64 0), 4),
   (0x128 + off, .SRL .x13 .x13 .x7, 4),
   (0x12c + off, .SUB .x14 .x14 .x7, 4)]

noncomputable def decompVal0Ops (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x130 + off, .AND .x10 .x10 .x27, 4),
   (0x134 + off, .LW .x15 ⟨.x2, .int64 16⟩, 4),
   (0x138 + off, .MUL .x10 .x10 .x3, 4),
   (0x13c + off, .LW .x5 ⟨.x2, .int64 12⟩, 2),
   (0x13e + off, .ADD .x10 .x10 .x5, 2),
   (0x140 + off, .SRL .x10 .x10 .x7, 4),
   (0x144 + off, .BEQ .x15 .x0 (.int64 24), 4)]

noncomputable def decompStoreOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x15c + off, .SH .x10 ⟨.x11, .int64 0⟩, 4),
   (0x160 + off, .ADDI .x11 .x11 (.int64 2), 4),
   (0x164 + off, .BNE .x11 .x12 (.int64 (-96)), 4)]

theorem bv32_bge_small (a b : Nat) (ha : a < 64) (hb : b < 64) :
    (!((BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b))) = decide (b ≤ a) := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Int.ofNat_lt]
  by_cases h : b ≤ a
  · simp [h, show ¬ (a < b) by omega]
  · simp [h, show a < b by omega]

/-- Single coeff iteration `i → i + 1` of `.L_decomp_d` (`d ∈ {4, 10}`, `mode = 0`, 0 or 1 FIFO
pop). -/
theorem decomp_iter_mode0 {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {d i bits : Nat}
    {buf : BitVec 32} {ws polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10) (hi : i < 256) (hbits : bits < 32)
    (hws : bits < d → ws ≠ []) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x104 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx7 : c₀.regs.X7 = BitVec.ofNat 32 d)
    (hx8 : c₀.regs.X8 = cfg.roBase) (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx11 : c₀.regs.X11 = polyABase + BitVec.ofNat 32 (2 * i))
    (hx12 : c₀.regs.X12 = vecBufBase) (hx13 : c₀.regs.X13 = buf)
    (hx14 : c₀.regs.X14 = BitVec.ofNat 32 bits)
    (hx27 : c₀.eventMask = (1#32 <<< d) - 1#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hsp12 : bioReadWord32 cfg.cid sh₀ (spInit + 12#32) = (1#32 <<< d) >>> 1)
    (hsp16 : bioReadWord32 cfg.cid sh₀ (spInit + 16#32) = 0#32)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkBge : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x104 + cfg.subrOff)
      (.BGE .x14 .x7 (.int64 32)) 4 = true)
    (hChkPop : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x108 + cfg.subrOff)
      (.ADDI .x6 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkRef : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (decompRefillOps cfg.subrOff) =
      true)
    (hChkHave : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (decompHaveOps cfg.subrOff) = true)
    (hChkVal : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (decompVal0Ops cfg.subrOff) = true)
    (hChkSt : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (decompStoreOps cfg.subrOff) =
      true) :
    let st := decompStep d buf bits ws
    let ops : List BioIoOp :=
      match st.2.2.2.2 with | none => [] | some w => [BioIoOp.fifoPop cfg.fifoId w]
    let nextPc := BitVec.ofNat 32 (if i + 1 < 256 then 0x104 + cfg.subrOff else 0x168 + cfg.subrOff)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ ops c₁ sh₁ ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X7 = BitVec.ofNat 32 d ∧
      c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      c₁.regs.X11 = polyABase + BitVec.ofNat 32 (2 * (i + 1)) ∧
      c₁.regs.X12 = vecBufBase ∧ c₁.regs.X13 = st.2.1 ∧
      c₁.regs.X14 = BitVec.ofNat 32 st.2.2.1 ∧
      c₁.eventMask = (1#32 <<< d) - 1#32 ∧ st.2.2.1 < 32 ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      bioReadWord32 cfg.cid sh₁ (spInit + 12#32) = (1#32 <<< d) >>> 1 ∧
      bioReadWord32 cfg.cid sh₁ (spInit + 16#32) = 0#32 ∧
      readBioWords cfg.cid sh₁ polyABase 128 = setPolyHalf polyA i st.1 ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x300 → sz < 64 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hEvenPc : ∀ a, a < 0x300 → a % 2 = 0 →
      BitVec.ofNat 32 (a + cfg.subrOff) &&& ~~~1#32 = BitVec.ofNat 32 (a + cfg.subrOff) := by
    intro a ha h2
    have h1 := bv32_nextPc_even (a + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  have hdLe : d ≤ 10 := by rcases hd with rfl | rfl <;> omega
  have hdMod : (BitVec.ofNat 32 d).toNat % 32 = d := by rw [BitVec.toNat_ofNat]; omega
  -- Helper: from 0x130 (with X10 = raw, X13 = buf', X14 = bits') through val + store + branch
  have hValStore : ∀ (cV : BioCoreState) (shV : BioSharedState) (raw buf' : BitVec 32)
    (bits' : Nat),
      cV.pc = BitVec.ofNat 32 (0x130 + cfg.subrOff) →
      cV.trapped = false → cV.pendingWb = none →
      cV.regs.X1 = c₀.regs.X1 → cV.regs.X2 = spInit → cV.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cV.regs.X4 = mlkemQInv32Bv → cV.regs.X7 = BitVec.ofNat 32 d →
      cV.regs.X8 = cfg.roBase → cV.regs.X9 = mlkemMask16Bv →
      cV.regs.X10 = raw → cV.regs.X11 = polyABase + BitVec.ofNat 32 (2 * i) →
      cV.regs.X12 = vecBufBase → cV.regs.X13 = buf' →
      cV.regs.X14 = BitVec.ofNat 32 bits' → cV.eventMask = (1#32 <<< d) - 1#32 →
      ImemMatchesImage (shV.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid shV (spInit + 12#32) = (1#32 <<< d) >>> 1 →
      bioReadWord32 cfg.cid shV (spInit + 16#32) = 0#32 →
      readBioWords cfg.cid shV polyABase 128 = polyA →
      readBioWords cfg.cid shV vecBufBase 128 = vecBuf →
      let v := decompVal d raw
      let sh₁ := bioWriteHalf cfg.cid shV (polyABase + BitVec.ofNat 32 (2 * i)) v
      ∃ c₁ : BioCoreState,
        CoreStreamExec cfg.cid cV shV [] c₁ sh₁ ∧
        c₁.pc = BitVec.ofNat 32 (if i + 1 < 256 then 0x104 + cfg.subrOff else 0x168 + cfg.subrOff) ∧
        c₁.trapped = false ∧ c₁.pendingWb = none ∧
        c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X7 = BitVec.ofNat 32 d ∧
        c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
        c₁.regs.X11 = polyABase + BitVec.ofNat 32 (2 * (i + 1)) ∧
        c₁.regs.X12 = vecBufBase ∧ c₁.regs.X13 = buf' ∧
        c₁.regs.X14 = BitVec.ofNat 32 bits' ∧ c₁.eventMask = (1#32 <<< d) - 1#32 ∧
        ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid shV spInit ∧
        bioReadWord32 cfg.cid sh₁ (spInit + 12#32) = (1#32 <<< d) >>> 1 ∧
        bioReadWord32 cfg.cid sh₁ (spInit + 16#32) = 0#32 ∧
        readBioWords cfg.cid sh₁ polyABase 128 = setPolyHalf polyA i v ∧
        readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
    intro cV shV raw buf' bits' hpcV hntV hnpV hx1V hx2V hx3V hx4V hx7V hx8V hx9V hx10V hx11V
      hx12V hx13V hx14V hx27V himV hsp12V hsp16V hpaV hvbV
    obtain ⟨mask, hmask⟩ : ∃ x : BitVec 32, (1#32 <<< d) - 1#32 = x := ⟨_, rfl⟩
    obtain ⟨half, hhalf⟩ : ∃ x : BitVec 32, (1#32 <<< d) >>> 1 = x := ⟨_, rfl⟩
    obtain ⟨r1, hr1⟩ : ∃ x : BitVec 32, raw &&& mask = x := ⟨_, rfl⟩
    obtain ⟨r2, hr2⟩ : ∃ x : BitVec 32, r1 * BitVec.ofNat 32 mlkemQ = x := ⟨_, rfl⟩
    obtain ⟨r3, hr3⟩ : ∃ x : BitVec 32, r2 + half = x := ⟨_, rfl⟩
    obtain ⟨r4, hr4⟩ : ∃ x : BitVec 32, r3 >>> d = x := ⟨_, rfl⟩
    have hV16 : r4.setWidth 16 = decompVal d raw := by
      dsimp only [decompVal]; rw [hmask, hhalf, hr1, hr2, hr3, hr4]
    let mkV (pcO : Nat) (r5 r10 r15 : BitVec 32) : BioCoreState :=
      { cV with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                regs := { cV.regs with X5 := r5, X10 := r10, X15 := r15 } }
    let cV1 := mkV 0x134 cV.regs.X5 r1 cV.regs.X15
    let cV2 := mkV 0x138 cV.regs.X5 r1 0#32
    let cV3 := mkV 0x13c cV.regs.X5 r2 0#32
    let cV4 := mkV 0x13e half r2 0#32
    let cV5 := mkV 0x140 half r3 0#32
    let cV6 := mkV 0x144 half r4 0#32
    let cV7 : BioCoreState := { cV6 with pc := BitVec.ofNat 32 (0x15c + cfg.subrOff) }
    have hEvV : evalBioBlockSafe cfg.cid spInit.toNat (decompVal0Ops cfg.subrOff) cV shV =
        some (cV7, shV) :=
      evalBioBlockSafe_cons (c₁ := cV1) hpcV (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpcV, bioGetReg_x10, bioGetReg_x27, hx10V, hx27V, hmask, hr1, bioSetReg_x10,
          hShift 0x130 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cV1, mkV, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cV2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x2, show cV1.regs.X2 = spInit from hx2V,
          show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl, hsp16V, bioSetReg_x15,
          show cV1.pc = BitVec.ofNat 32 (0x134 + cfg.subrOff) from rfl,
          hShift 0x134 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cV1, cV2, mkV, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cV3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x3, show cV2.regs.X10 = r1 from rfl,
          show cV2.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3V, hr2, bioSetReg_x10,
          show cV2.pc = BitVec.ofNat 32 (0x138 + cfg.subrOff) from rfl,
          hShift 0x138 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cV2, cV3, mkV, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cV4) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x2, show cV3.regs.X2 = spInit from hx2V,
          show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl, hsp12V, hhalf, bioSetReg_x5,
          show cV3.pc = BitVec.ofNat 32 (0x13c + cfg.subrOff) from rfl,
          hShift 0x13c 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cV3, cV4, mkV, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cV5) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x5, show cV4.regs.X10 = r2 from rfl,
          show cV4.regs.X5 = half from rfl, hr3, bioSetReg_x10,
          show cV4.pc = BitVec.ofNat 32 (0x13e + cfg.subrOff) from rfl,
          hShift 0x13e 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cV4, cV5, mkV, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cV6) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x7, show cV5.regs.X10 = r3 from rfl,
          show cV5.regs.X7 = BitVec.ofNat 32 d from hx7V, hdMod, hr4, bioSetReg_x10,
          show cV5.pc = BitVec.ofNat 32 (0x140 + cfg.subrOff) from rfl,
          hShift 0x140 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cV5, cV6, mkV, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cV7) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x15, bioGetReg_x0, show cV6.regs.X15 = 0#32 from rfl, beq_self_eq_true,
          show cV6.pc = BitVec.ofNat 32 (0x144 + cfg.subrOff) from rfl,
          show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl]
        simp only [↓reduceIte, hShift 0x144 24 (by omega) (by omega) (by decide) (by decide), cV7])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hV, _, _, _⟩ :=
      coreIoExec_bioBlock hok (decompVal0Ops cfg.subrOff) (c₀ := cV) (sh₀ := shV)
      hntV hnpV himV hChkVal hEvV
    have hPAAddr : (polyABase + BitVec.ofNat 32 (2 * i)).toNat = 0xc00 + 2 * i := by
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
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
    let sh₁ := bioWriteHalf cfg.cid shV (polyABase + BitVec.ofNat 32 (2 * i)) (decompVal d raw)
    let nextPc := BitVec.ofNat 32 (if i + 1 < 256 then 0x104 + cfg.subrOff else 0x168 + cfg.subrOff)
    let cS1 : BioCoreState := { cV7 with pc := BitVec.ofNat 32 (0x160 + cfg.subrOff) }
    let cS2 : BioCoreState :=
      { cV7 with
        pc := BitVec.ofNat 32 (0x164 + cfg.subrOff),
                                         regs :=
                { cV7.regs with X11 := polyABase +
                                           BitVec.ofNat 32 (2 * (i + 1)) } }
    let c₁ : BioCoreState := { cS2 with pc := nextPc }
    have hEvS : evalBioBlockSafe cfg.cid spInit.toNat (decompStoreOps cfg.subrOff) cV7 shV =
        some (c₁, sh₁) :=
      evalBioBlockSafe_cons (c₁ := cS1) (sh₁ := sh₁) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, bioGetReg_x10, show cV7.regs.X11 = polyABase +
          BitVec.ofNat 32 (2 * i) from hx11V,
          show cV7.regs.X10 = r4 from rfl, hV16, show (0 : Int64).toBitVec.setWidth 32 =
            0#32 from rfl,
          BitVec.add_zero, ite_eq_left (by rw [hPAAddr]; simp [spInit]; omega),
          ite_eq_left (by rw [hPAAddr]; omega),
          show cV7.pc = BitVec.ofNat 32 (0x15c + cfg.subrOff) from rfl,
          hShift 0x15c 4 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := cS2) (sh₁ := sh₁) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, show cS1.regs.X11 = polyABase + BitVec.ofNat 32 (2 * i) from hx11V,
          show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl, hAdd2, bioSetReg_x11,
          show cS1.pc = BitVec.ofNat 32 (0x160 + cfg.subrOff) from rfl,
          hShift 0x160 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cS1, cS2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c₁) (sh₁ := sh₁) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, bioGetReg_x12,
          show cS2.regs.X11 = polyABase + BitVec.ofNat 32 (2 * (i + 1)) from rfl,
          show cS2.regs.X12 = vecBufBase from hx12V, hBne2,
          show cS2.pc = BitVec.ofNat 32 (0x164 + cfg.subrOff) from rfl]
        by_cases hlt : i + 1 < 256
        · have hBack : (BitVec.ofNat 32 (0x164 + cfg.subrOff) +
            (-96 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x104 + cfg.subrOff) :=
            bv32_shift_pc_sub 0x164 cfg.subrOff 96 (by omega) (by decide) hse (by decide) (by omega)
          simp only [c₁, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [c₁, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x164 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hS, _, _, him₁⟩ :=
      coreIoExec_bioBlock hok (decompStoreOps cfg.subrOff) (c₀ := cV7) (sh₀ := shV)
      hntV hnpV himV hChkSt hEvS
    have hsp0 : bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid shV spInit :=
      bioReadWord32_bioWriteHalf_ne cfg.cid shV _ spInit _ (by rw [hPAAddr]; omega) (by decide)
        (by rw [hPAAddr]; simp [spInit]; omega)
    have hsp12' : bioReadWord32 cfg.cid sh₁ (spInit + 12#32) = (1#32 <<< d) >>> 1 :=
      (bioReadWord32_bioWriteHalf_ne cfg.cid shV _ (spInit +
        12#32) _ (by rw [hPAAddr]; omega) (by decide)
        (by rw [hPAAddr]; simp [spInit]; omega)).trans hsp12V
    have hsp16' : bioReadWord32 cfg.cid sh₁ (spInit + 16#32) = 0#32 :=
      (bioReadWord32_bioWriteHalf_ne cfg.cid shV _ (spInit +
        16#32) _ (by rw [hPAAddr]; omega) (by decide)
        (by rw [hPAAddr]; simp [spInit]; omega)).trans hsp16V
    have hpa₁ : readBioWords cfg.cid sh₁ polyABase 128 = setPolyHalf polyA i (decompVal d raw) :=
      readBioWords_bioWriteHalf_polyA cfg.cid shV polyA i _ hi hpaL hpaV
    have hvb₁ : readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf :=
      (readBioWords_bioWriteHalf_disjoint cfg.cid shV _ _ vecBufBase 128 (by rw [hPAAddr]; omega)
        (by decide) (by rw [hPAAddr]; simp [vecBufBase]; omega)).trans hvbV
    have sComb := (CoreStreamExec.of_coreIoExec hV).trans (CoreStreamExec.of_coreIoExec hS)
    rw [List.nil_append] at sComb
    exact ⟨c₁, sComb, rfl, hntV, hnpV, hx1V, hx2V, hx3V, hx4V, hx7V, hx8V, hx9V, rfl,
      hx12V, hx13V, hx14V, hx27V, him₁, hsp0, hsp12', hsp16', hpa₁, hvb₁⟩
  -- Branch at 0x104: bge x14, x7, .L_dd_have (+32 -> 0x124)
  have hBge := bv32_bge_small bits d (by omega) (by omega)
  by_cases hge : d ≤ bits
  · let cHv0 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x124 + cfg.subrOff) }
    have hBr := coreIoExec_pureStep_at hok (0x104 + cfg.subrOff) _ 4 (c' := cHv0) (sh' := sh₀)
      hpc hnt hnp him hChkBge (by
      dsimp only [evalBioOp]
      rw [hpc, bioGetReg_x14, bioGetReg_x7, hx14, hx7, hBge,
        show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl]
      simp only [hge, decide_true, ↓reduceIte,
        hShift 0x104 32 (by omega) (by omega) (by decide) (by decide), cHv0])
    have hSubD : BitVec.ofNat 32 bits - BitVec.ofNat 32 d = BitVec.ofNat 32 (bits - d) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    obtain ⟨buf', hbuf'⟩ : ∃ x : BitVec 32, buf >>> d = x := ⟨_, rfl⟩
    let cHv1 : BioCoreState := { cHv0 with pc := BitVec.ofNat 32 (0x128 + cfg.subrOff),
                                           regs := { cHv0.regs with X10 := buf } }
    let cHv2 : BioCoreState := { cHv0 with pc := BitVec.ofNat 32 (0x12c + cfg.subrOff),
                                           regs := { cHv0.regs with X10 := buf, X13 := buf' } }
    let cHv3 : BioCoreState := { cHv0 with pc := BitVec.ofNat 32 (0x130 + cfg.subrOff),
                                           regs := { cHv0.regs with X10 := buf, X13 := buf',
                                                                    X14 := BitVec.ofNat 32
                                                                      (bits - d) } }
    have hEvHv : evalBioBlockSafe cfg.cid spInit.toNat (decompHaveOps cfg.subrOff) cHv0 sh₀ =
        some (cHv3, sh₀) :=
      evalBioBlockSafe_cons (c₁ := cHv1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, show cHv0.regs.X13 = buf from hx13,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, bioSetReg_x10,
          show cHv0.pc = BitVec.ofNat 32 (0x124 + cfg.subrOff) from rfl,
          hShift 0x124 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cHv1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cHv2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x7, show cHv1.regs.X13 = buf from hx13,
          show cHv1.regs.X7 = BitVec.ofNat 32 d from hx7, hdMod, hbuf', bioSetReg_x13,
          show cHv1.pc = BitVec.ofNat 32 (0x128 + cfg.subrOff) from rfl,
          hShift 0x128 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cHv1, cHv2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cHv3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x14, bioGetReg_x7, show cHv2.regs.X14 = BitVec.ofNat 32 bits from hx14,
          show cHv2.regs.X7 = BitVec.ofNat 32 d from hx7, hSubD, bioSetReg_x14,
          show cHv2.pc = BitVec.ofNat 32 (0x12c + cfg.subrOff) from rfl,
          hShift 0x12c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cHv2, cHv3, BioRegs.set])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hHv, _, _, _⟩ :=
      coreIoExec_bioBlock hok (decompHaveOps cfg.subrOff) (c₀ := cHv0) hnt hnp him hChkHave hEvHv
    obtain ⟨c₁, sVS, hpc1, hnt1, hnp1, hx11', hx21, hx31, hx41, hx71, hx81, hx91, hx111, hx121,
      hx131, hx141, hx271, him₁, hsp0₁, hsp12₁, hsp16₁, hpa₁, hvb₁⟩ :=
      hValStore cHv3 sh₀ buf buf' (bits - d) rfl hnt hnp rfl hx2 hx3 hx4 hx7 hx8 hx9 rfl hx11 hx12
        rfl rfl hx27 him hsp12 hsp16 hpa hvb
    have hStEq : decompStep d buf bits ws = (decompVal d buf, buf', bits - d, ws, none) := by
      dsimp only [decompStep]; simp only [hge, ↓reduceIte, hbuf']
    rw [hStEq]
    have sAll :=
      ((CoreStreamExec.of_coreIoExec hBr).trans (CoreStreamExec.of_coreIoExec hHv)).trans sVS
    rw [List.nil_append, List.nil_append] at sAll
    exact ⟨c₁, _, sAll, hpc1, hnt1, hnp1, hx11', hx21, hx31, hx41, hx71, hx81, hx91, hx111,
      hx121, hx131, hx141, hx271, show bits - d < 32 by omega, him₁, hsp0₁, hsp12₁, hsp16₁, hpa₁,
        hvb₁⟩
  · -- Refill: pop w from ws = w :: rest
    cases ws with
    | nil => exact absurd rfl (hws (by omega))
    | cons w rest =>
      let cRf0 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x108 + cfg.subrOff) }
      have hBr := coreIoExec_pureStep_at hok (0x104 + cfg.subrOff) _ 4 (c' := cRf0) (sh' := sh₀)
        hpc hnt hnp him hChkBge (by
        dsimp only [evalBioOp]
        rw [hpc, bioGetReg_x14, bioGetReg_x7, hx14, hx7, hBge]
        simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte,
          hShift 0x104 4 (by omega) (by omega) (by decide) (by decide), cRf0])
      let shIn := withFifoAndEvents sh₀ (fifoWithWord cfg.fifoId w) sh₀.eventBits
      have hPop := coreIoExec_fifoPop_addi_at hok (0x108 + cfg.subrOff) 4 (c := cRf0) (sh := shIn)
        rfl hnt hnp him (by decide) (by decide) (fifoWithWord_entries cfg.fifoId w) hChkPop
      let cPop : BioCoreState := { cRf0 with pc := BitVec.ofNat 32 (0x10c + cfg.subrOff),
                                             regs := cRf0.regs.set .x6 w }
      let shPop :=
        { shIn with fifos := shIn.fifos.set cfg.fifoId (shIn.fifos.get cfg.fifoId).pop.2 }
      have hPop' : ∀ clks, clks.length = 1 →
          CoreIoExec cfg.cid cRf0 shIn clks cPop shPop [BioIoOp.fifoPop cfg.fifoId w]
            [BitVec.ofNat 32 (0x108 + cfg.subrOff)] := by
        intro clks hcl
        have h := hPop clks hcl
        rw [hEvenPc 0x108 (by omega) (by decide),
          hShift 0x108 4 (by omega) (by omega) (by decide) (by decide)] at h
        exact h
      have hBitsMod : (BitVec.ofNat 32 bits).toNat % 32 = bits := by rw [BitVec.toNat_ofNat]; omega
      let take := d - bits
      have hSubTake : BitVec.ofNat 32 d - BitVec.ofNat 32 bits = BitVec.ofNat 32 take := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat, take]; omega
      have hTakeMod : (BitVec.ofNat 32 take).toNat % 32 = take := by rw [BitVec.toNat_ofNat]; omega
      have hSub32 : 32#32 - BitVec.ofNat 32 take = BitVec.ofNat 32 (32 - take) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat, take]; omega
      obtain ⟨ws1, hws1⟩ : ∃ x : BitVec 32, w <<< bits = x := ⟨_, rfl⟩
      obtain ⟨raw, hraw⟩ : ∃ x : BitVec 32, buf ||| ws1 = x := ⟨_, rfl⟩
      obtain ⟨buf', hbuf'⟩ : ∃ x : BitVec 32, w >>> take = x := ⟨_, rfl⟩
      let mkR (pcO : Nat) (r10 r13 r14 r15 : BitVec 32) : BioCoreState :=
        { cPop with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                    regs := { cPop.regs with X10 := r10, X13 := r13, X14 := r14, X15 := r15 } }
      let cR1 := mkR 0x110 cPop.regs.X10 buf (BitVec.ofNat 32 bits) ws1
      let cR2 := mkR 0x114 raw buf (BitVec.ofNat 32 bits) ws1
      let cR3 := mkR 0x118 raw buf (BitVec.ofNat 32 bits) (BitVec.ofNat 32 take)
      let cR4 := mkR 0x11c raw buf' (BitVec.ofNat 32 bits) (BitVec.ofNat 32 take)
      let cR5 := mkR 0x120 raw buf' 32#32 (BitVec.ofNat 32 take)
      let cR6 := mkR 0x122 raw buf' (BitVec.ofNat 32 (32 - take)) (BitVec.ofNat 32 take)
      let cR7 : BioCoreState := { cR6 with pc := BitVec.ofNat 32 (0x130 + cfg.subrOff) }
      have hEvRf : evalBioBlockSafe cfg.cid spInit.toNat (decompRefillOps cfg.subrOff) cPop shPop =
          some (cR7, shPop) :=
        evalBioBlockSafe_cons (c₁ := cR1) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x6, bioGetReg_x14, show cPop.regs.X6 = w from rfl,
            show cPop.regs.X14 = BitVec.ofNat 32 bits from hx14, hBitsMod, hws1, bioSetReg_x15,
            show cPop.pc = BitVec.ofNat 32 (0x10c + cfg.subrOff) from rfl,
            hShift 0x10c 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cR1, mkR, cPop, cRf0, BioRegs.set]; rw [hx13, hx14]) <|
        evalBioBlockSafe_cons (c₁ := cR2) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x13, bioGetReg_x15, show cR1.regs.X13 = buf from rfl,
            show cR1.regs.X15 = ws1 from rfl, hraw, bioSetReg_x10,
            show cR1.pc = BitVec.ofNat 32 (0x110 + cfg.subrOff) from rfl,
            hShift 0x110 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cR1, cR2, mkR, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cR3) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x7, bioGetReg_x14, show cR2.regs.X7 = BitVec.ofNat 32 d from hx7,
            show cR2.regs.X14 = BitVec.ofNat 32 bits from rfl, hSubTake, bioSetReg_x15,
            show cR2.pc = BitVec.ofNat 32 (0x114 + cfg.subrOff) from rfl,
            hShift 0x114 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cR2, cR3, mkR, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cR4) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x6, bioGetReg_x15, show cR3.regs.X6 = w from rfl,
            show cR3.regs.X15 = BitVec.ofNat 32 take from rfl, hTakeMod, hbuf', bioSetReg_x13,
            show cR3.pc = BitVec.ofNat 32 (0x118 + cfg.subrOff) from rfl,
            hShift 0x118 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cR3, cR4, mkR, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cR5) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x0, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
            BitVec.zero_add,
            bioSetReg_x14, show cR4.pc = BitVec.ofNat 32 (0x11c + cfg.subrOff) from rfl,
            hShift 0x11c 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cR4, cR5, mkR, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cR6) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x14, bioGetReg_x15, show cR5.regs.X14 = 32#32 from rfl,
            show cR5.regs.X15 = BitVec.ofNat 32 take from rfl, hSub32, bioSetReg_x14,
            show cR5.pc = BitVec.ofNat 32 (0x120 + cfg.subrOff) from rfl,
            hShift 0x120 2 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cR5, cR6, mkR, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cR7) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [show cR6.pc = BitVec.ofNat 32 (0x122 + cfg.subrOff) from rfl,
            show (14 : Int64).toBitVec.setWidth 32 = 14#32 from rfl,
            hShift 0x122 14 (by omega) (by omega) (by decide) (by decide), bioSetReg_x0])
        (evalBioBlockSafe_nil _ _ _ _)
      have himPop : ImemMatchesImage (shPop.imems.get cfg.cid) cfg.img := him
      have hsp0Pop : bioReadWord32 cfg.cid shPop spInit = bioReadWord32 cfg.cid sh₀ spInit :=
        bioReadWord32_of_imem_eq cfg.cid rfl spInit (by decide)
      have hsp12Pop : bioReadWord32 cfg.cid shPop (spInit + 12#32) = (1#32 <<< d) >>> 1 :=
        (bioReadWord32_of_imem_eq cfg.cid rfl (spInit + 12#32) (by decide)).trans hsp12
      have hsp16Pop : bioReadWord32 cfg.cid shPop (spInit + 16#32) = 0#32 :=
        (bioReadWord32_of_imem_eq cfg.cid rfl (spInit + 16#32) (by decide)).trans hsp16
      have hpaPop : readBioWords cfg.cid shPop polyABase 128 = polyA :=
        (readBioWords_of_imem_eq cfg.cid rfl polyABase 128 (by decide)).trans hpa
      have hvbPop : readBioWords cfg.cid shPop vecBufBase 128 = vecBuf :=
        (readBioWords_of_imem_eq cfg.cid rfl vecBufBase 128 (by decide)).trans hvb
      have ⟨hRf, _, _, _⟩ :=
        coreIoExec_bioBlock hok (decompRefillOps cfg.subrOff) (c₀ := cPop) (sh₀ := shPop)
          hnt hnp himPop hChkRef hEvRf
      obtain ⟨c₁, sVS, hpc1, hnt1, hnp1, hx11', hx21, hx31, hx41, hx71, hx81, hx91, hx111, hx121,
        hx131, hx141, hx271, him₁, hsp0₁, hsp12₁, hsp16₁, hpa₁, hvb₁⟩ :=
        hValStore cR7 shPop raw buf' (32 - take) rfl hnt hnp rfl hx2 hx3 hx4 hx7 hx8 hx9 rfl hx11
          hx12 rfl rfl hx27 himPop hsp12Pop hsp16Pop hpaPop hvbPop
      have hStEq : decompStep d buf bits (w :: rest) =
          (decompVal d raw, buf', 32 - take, rest, some w) := by
        dsimp only [decompStep]; simp only [hge, ↓reduceIte, hws1, hraw, hbuf', take]
      rw [hStEq]
      let shFin :=
        bioWriteHalf cfg.cid shPop (polyABase + BitVec.ofNat 32 (2 * i)) (decompVal d raw)
      have sAll : CoreStreamExec cfg.cid c₀ sh₀ [BioIoOp.fifoPop cfg.fifoId w] c₁ shFin := by
        have s1 := (CoreStreamExec.of_coreIoExec hBr).trans
          (CoreStreamExec.env (sh₀ := sh₀) (sh₀' := shIn) rfl rfl
            (CoreStreamExec.of_coreIoExec (fun clks hcl => by
              have h := coreIoExec_seq hPop' hRf clks hcl; rw [List.append_nil] at h; exact h)))
        have s2 := s1.trans sVS
        rw [List.nil_append, List.append_nil] at s2; exact s2
      exact ⟨c₁, shFin, sAll, hpc1, hnt1, hnp1, hx11', hx21, hx31, hx41, hx71, hx81, hx91, hx111,
        hx121, hx131, hx141, hx271, show 32 - take < 32 by dsimp only [take]; omega,
        him₁, hsp0₁.trans hsp0Pop, hsp12₁, hsp16₁, hpa₁, hvb₁⟩

/-- **Complete End-to-End `CoreStreamExec` for `.L_decomp_d` (`d ∈ {4, 10}`, `mode = 0`,
`0xe4 + subrOff → ra`)** on BOTH Core 1 and Core 2: streams packed `d`-bit words from
`cfg.fifoId`, stores all 256 decompressed halfwords into `POLY_A`, preserves `sp[0]` and
`VEC_BUF`, and returns to `ra`! -/
theorem decomp_d_mode0_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {d : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10) (hwsLen : 32 * words.length ≥ 256 * d) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0xe4 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 d) (hx15 : c₀.regs.X15 = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkPro : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (decompProOps cfg.subrOff) = true)
    (hChkBge : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x104 + cfg.subrOff)
      (.BGE .x14 .x7 (.int64 32)) 4 = true)
    (hChkPop : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x108 + cfg.subrOff)
      (.ADDI .x6 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkRef : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (decompRefillOps cfg.subrOff) =
      true)
    (hChkHave : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (decompHaveOps cfg.subrOff) = true)
    (hChkVal : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (decompVal0Ops cfg.subrOff) = true)
    (hChkSt : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (decompStoreOps cfg.subrOff) = true)
    (hChkRet : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes (0x168 + cfg.subrOff)
      (.JALR .x0 .x1 (.int64 0)) 4 = true) :
    let res := decompRun d 0 256 0#32 0 words polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ (res.2.map (BioIoOp.fifoPop cfg.fifoId)) c₁ sh₁ ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = res.1 ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x300 → sz < 64 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hdLe : d ≤ 10 := by rcases hd with rfl | rfl <;> omega
  have hdMod : (BitVec.ofNat 32 d).toNat % 32 = d := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨powD, hpowD⟩ : ∃ x : BitVec 32, (1#32 <<< d) = x := ⟨_, rfl⟩
  obtain ⟨halfD, hhalfD⟩ : ∃ x : BitVec 32, powD >>> 1 = x := ⟨_, rfl⟩
  obtain ⟨maskD, hmaskD⟩ : ∃ x : BitVec 32, powD - 1#32 = x := ⟨_, rfl⟩
  have hDecPow : powD + (-1 : Int64).toBitVec.setWidth 32 = maskD := by
    rw [int64_neg1_sw32, ← hmaskD]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hlt := powD.isLt
    omega
  let shP1 := bioWriteWord32 cfg.cid sh₀ (spInit + 16#32) 0#32
  let shP2 := bioWriteWord32 cfg.cid shP1 (spInit + 12#32) halfD
  let dBv := BitVec.ofNat 32 d
  let mkP (pcO : Nat) (r5 r7 r11 r12 r13 r14 em : BitVec 32) : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
              regs := { c₀.regs with X5 := r5, X7 := r7, X11 := r11, X12 := r12,
                                     X13 := r13, X14 := r14 },
              eventMask := em }
  let cP1  := mkP 0xe8 c₀.regs.X5 dBv c₀.regs.X11 c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 c₀.eventMask
  let cP2  := mkP 0xea c₀.regs.X5 dBv c₀.regs.X11 c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 c₀.eventMask
  let cP3  := mkP 0xec c₀.regs.X5 dBv c₀.regs.X11 c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 1#32
  let cP4  := mkP 0xf0 c₀.regs.X5 dBv c₀.regs.X11 c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 powD
  let cP5  := mkP 0xf4 halfD dBv c₀.regs.X11 c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 powD
  let cP6  := mkP 0xf8 halfD dBv c₀.regs.X11 c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 powD
  let cP7  := mkP 0xfa halfD dBv c₀.regs.X11 c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 maskD
  let cP8  := mkP 0xfc halfD dBv polyABase c₀.regs.X12 c₀.regs.X13 c₀.regs.X14 maskD
  let cP9  := mkP 0xfe halfD dBv polyABase c₀.regs.X12 0#32 c₀.regs.X14 maskD
  let cP10 := mkP 0x100 halfD dBv polyABase c₀.regs.X12 0#32 0#32 maskD
  let cP   := mkP 0x104 halfD dBv polyABase vecBufBase 0#32 0#32 maskD
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat (decompProOps cfg.subrOff) c₀ sh₀ =
      some (cP, shP2) :=
    evalBioBlockSafe_cons (c₁ := cP1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x10, hx10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, bioSetReg_x7, hShift 0xe4 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, mkP, dBv, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP2) (sh₁ := shP1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x15, show cP1.regs.X2 = spInit from hx2,
        show cP1.regs.X15 = 0#32 from hx15, show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
        ite_eq_left (by decide : spInit.toNat ≤ (spInit + 16#32).toNat),
        ite_eq_left (by decide : (spInit + 16#32).toNat < 0x1000),
        show cP1.pc = BitVec.ofNat 32 (0xe8 + cfg.subrOff) from rfl,
        hShift 0xe8 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP3) (sh₁ := shP1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl, BitVec.zero_add,
        bioSetReg_x27, show cP2.pc = BitVec.ofNat 32 (0xea + cfg.subrOff) from rfl,
        hShift 0xea 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP4) (sh₁ := shP1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x27, bioGetReg_x7, show cP3.eventMask = 1#32 from rfl,
        show cP3.regs.X7 = dBv from rfl, hdMod, hpowD, bioSetReg_x27,
        show cP3.pc = BitVec.ofNat 32 (0xec + cfg.subrOff) from rfl,
        hShift 0xec 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP5) (sh₁ := shP1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x27, show cP4.eventMask = powD from rfl, ite_eq_left (by omega : 1 < 32),
        hhalfD, bioSetReg_x5, show cP4.pc = BitVec.ofNat 32 (0xf0 + cfg.subrOff) from rfl,
        hShift 0xf0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP4, cP5, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP6) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x5, show cP5.regs.X2 = spInit from hx2,
        show cP5.regs.X5 = halfD from rfl, show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
        ite_eq_left (by decide : spInit.toNat ≤ (spInit + 12#32).toNat),
        ite_eq_left (by decide : (spInit + 12#32).toNat < 0x1000),
        show cP5.pc = BitVec.ofNat 32 (0xf4 + cfg.subrOff) from rfl,
        hShift 0xf4 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP7) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x27, show cP6.eventMask = powD from rfl, hDecPow, bioSetReg_x27,
        show cP6.pc = BitVec.ofNat 32 (0xf8 + cfg.subrOff) from rfl,
        hShift 0xf8 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP8) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cP7.regs.X2 = spInit from hx2,
        show spInit + (64 : Int64).toBitVec.setWidth 32 = polyABase by decide, bioSetReg_x11,
        show cP7.pc = BitVec.ofNat 32 (0xfa + cfg.subrOff) from rfl,
        hShift 0xfa 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP7, cP8, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP9) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
        bioSetReg_x13, show cP8.pc = BitVec.ofNat 32 (0xfc + cfg.subrOff) from rfl,
        hShift 0xfc 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP8, cP9, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP10) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
        bioSetReg_x14, show cP9.pc = BitVec.ofNat 32 (0xfe + cfg.subrOff) from rfl,
        hShift 0xfe 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP9, cP10, mkP, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, show cP10.regs.X11 = polyABase from rfl,
        show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x12,
        show cP10.pc = BitVec.ofNat 32 (0x100 + cfg.subrOff) from rfl,
        hShift 0x100 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP10, cP, mkP, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPro, _, _, himP⟩ :=
    coreIoExec_bioBlock hok (decompProOps cfg.subrOff) hnt hnp him hChkPro hProEv
  have hsp0P : bioReadWord32 cfg.cid shP2 spInit = bioReadWord32 cfg.cid sh₀ spInit := by
    rw [bioReadWord32_bioWriteWord32_ne cfg.cid shP1 (spInit +
      12#32) spInit halfD (by decide) (by decide) (by decide),
      bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ (spInit +
        16#32) spInit 0#32 (by decide) (by decide) (by decide)]
  have hsp12P : bioReadWord32 cfg.cid shP2 (spInit + 12#32) = (1#32 <<< d) >>> 1 := by
    rw [bioReadWord32_bioWriteWord32_eq cfg.cid shP1 (spInit + 12#32) halfD (by decide), ← hhalfD,
      ← hpowD]
  have hsp16P : bioReadWord32 cfg.cid shP2 (spInit + 16#32) = 0#32 := by
    rw [bioReadWord32_bioWriteWord32_ne cfg.cid shP1 (spInit + 12#32) (spInit + 16#32) halfD
        (by decide) (by decide) (by decide),
      bioReadWord32_bioWriteWord32_eq cfg.cid sh₀ (spInit + 16#32) 0#32 (by decide)]
  have hpaP : readBioWords cfg.cid shP2 polyABase 128 = polyA := by
    rw [readBioWords_bioWriteWord32_disjoint cfg.cid shP1 (spInit + 12#32) halfD polyABase 128
        (by decide) (by decide) (by decide),
      readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ (spInit + 16#32) 0#32 polyABase 128
        (by decide) (by decide) (by decide), hpa]
  have hvbP : readBioWords cfg.cid shP2 vecBufBase 128 = vecBuf := by
    rw [readBioWords_bioWriteWord32_disjoint cfg.cid shP1 (spInit + 12#32) halfD vecBufBase 128
        (by decide) (by decide) (by decide),
      readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ (spInit + 16#32) 0#32 vecBufBase 128
        (by decide) (by decide) (by decide), hvb]
  -- 256-coeff loop induction with bit-supply invariant `bits + 32 * ws.length ≥ rem * d`
  have hLoopAll : ∀ (i : Nat) (hi : i ≤ 256) (cI : BioCoreState) (shI : BioSharedState)
      (buf : BitVec 32) (bits : Nat) (ws curPA : List (BitVec 32)),
      bits < 32 → bits + 32 * ws.length ≥ (256 - i) * d →
      cI.pc = BitVec.ofNat 32 (0x104 + cfg.subrOff) →
      cI.trapped = false → cI.pendingWb = none →
      cI.regs.X1 = c₀.regs.X1 → cI.regs.X2 = spInit → cI.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cI.regs.X4 = mlkemQInv32Bv → cI.regs.X7 = BitVec.ofNat 32 d →
      cI.regs.X8 = cfg.roBase → cI.regs.X9 = mlkemMask16Bv →
      cI.regs.X11 = polyABase + BitVec.ofNat 32 (2 * i) →
      cI.regs.X12 = vecBufBase → cI.regs.X13 = buf →
      cI.regs.X14 = BitVec.ofNat 32 bits → cI.eventMask = (1#32 <<< d) - 1#32 →
      ImemMatchesImage (shI.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid shI (spInit + 12#32) = (1#32 <<< d) >>> 1 →
      bioReadWord32 cfg.cid shI (spInit + 16#32) = 0#32 →
      curPA.length = 128 →
      readBioWords cfg.cid shI polyABase 128 = curPA →
      readBioWords cfg.cid shI vecBufBase 128 = vecBuf →
      let res := decompRun d i (256 - i) buf bits ws curPA
      ∃ (cL : BioCoreState) (shL : BioSharedState),
        CoreStreamExec cfg.cid cI shI (res.2.map (BioIoOp.fifoPop cfg.fifoId)) cL shL ∧
        (i < 256 → cL.pc = BitVec.ofNat 32 (0x168 + cfg.subrOff)) ∧
        cL.trapped = false ∧ cL.pendingWb = none ∧
        cL.regs.X1 = c₀.regs.X1 ∧ cL.regs.X2 = spInit ∧ cL.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        cL.regs.X4 = mlkemQInv32Bv ∧ cL.regs.X8 = cfg.roBase ∧ cL.regs.X9 = mlkemMask16Bv ∧
        ImemMatchesImage (shL.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid shL spInit = bioReadWord32 cfg.cid shI spInit ∧
        readBioWords cfg.cid shL polyABase 128 = res.1 ∧
        readBioWords cfg.cid shL vecBufBase 128 = vecBuf := by
    intro i hi
    induction hrem : 256 - i generalizing i with
    | zero =>
      intro cI shI buf bits ws curPA _ _ _ hntI hnpI hx1I hx2I hx3I hx4I _ hx8I hx9I _ _ _ _ _
        himI _ _ _ hpaI hvbI
      exact ⟨cI, shI, .refl _ _, fun h => absurd h (by omega), hntI, hnpI, hx1I, hx2I, hx3I, hx4I,
        hx8I, hx9I, himI, rfl, hpaI, hvbI⟩
    | succ r ih =>
      intro cI shI buf bits ws curPA hbits hsup hpcI hntI hnpI hx1I hx2I hx3I hx4I hx7I hx8I hx9I
        hx11I hx12I hx13I hx14I hx27I himI hsp12I hsp16I hcurL hpaI hvbI
      have hiLt : i < 256 := by omega
      have hwsNe : bits < d → ws ≠ [] := by
        intro hlt hnil; subst hnil; simp at hsup
        have : (r + 1) * d ≥ d := Nat.le_mul_of_pos_left d (by omega)
        omega
      obtain ⟨cM, shM, hIter, hpcM, hntM, hnpM, hx1M, hx2M, hx3M, hx4M, hx7M, hx8M, hx9M,
        hx11M, hx12M, hx13M, hx14M, hx27M, hbitsM, himM, hsp0M, hsp12M, hsp16M, hpaM, hvbM⟩ :=
        decomp_iter_mode0 hok hd hiLt hbits hwsNe hoffLt hpcI hntI hnpI hx2I hx3I hx4I hx7I hx8I
          hx9I hx11I hx12I hx13I hx14I hx27I himI hsp12I hsp16I hcurL hpaI hvbI
          hChkBge hChkPop hChkRef hChkHave hChkVal hChkSt
      let st := decompStep d buf bits ws
      have hSupNext : st.2.2.1 + 32 * st.2.2.2.1.length ≥ r * d := by
        dsimp only [st, decompStep]
        by_cases hge : d ≤ bits
        · simp only [hge, ↓reduceIte]
          have : (r + 1) * d = r * d + d := by rw [Nat.add_mul, Nat.one_mul]
          omega
        · cases ws with
          | nil => exact absurd rfl (hwsNe (by omega))
          | cons w rest =>
            simp only [hge, ↓reduceIte, List.length_cons] at hsup ⊢
            have : (r + 1) * d = r * d + d := by rw [Nat.add_mul, Nat.one_mul]
            omega
      have hRunStep : ∀ (n : Nat),
          decompRun d i (n + 1) buf bits ws curPA =
          let (pa', pops') :=
            decompRun d (i + 1) n st.2.1 st.2.2.1 st.2.2.2.1 (setPolyHalf curPA i st.1)
          (pa', match st.2.2.2.2 with | none => pops' | some w => w :: pops') := fun _ => rfl
      cases r with
      | zero =>
        have hi255 : i = 255 := by omega
        subst hi255
        have hPopEq : ((decompRun d 255 1 buf bits ws curPA).2).map (BioIoOp.fifoPop cfg.fifoId) =
            (match st.2.2.2.2 with | none => [] | some w => [BioIoOp.fifoPop cfg.fifoId w]) := by
          rw [hRunStep 0]; dsimp only [decompRun]; cases st.2.2.2.2 <;> rfl
        have hPaEq : (decompRun d 255 1 buf bits ws curPA).1 = setPolyHalf curPA 255 st.1 := by
          rw [hRunStep 0]; rfl
        refine ⟨cM, shM, by rw [hPopEq]; exact hIter, fun _ => by simpa using hpcM,
          hntM, hnpM, hx1M.trans hx1I, hx2M, hx3M, hx4M, hx8M, hx9M, himM, hsp0M,
          by rw [hPaEq]; exact hpaM, hvbM⟩
      | succ r' =>
        have hi1Lt : i + 1 < 256 := by omega
        obtain ⟨cL, shL, hRest, hpcL, hntL, hnpL, hx1L, hx2L, hx3L, hx4L, hx8L, hx9L,
          himL, hsp0L, hpaL', hvbL'⟩ :=
          ih (i + 1) (by omega) (by omega) cM shM st.2.1 st.2.2.1 st.2.2.2.1 _ hbitsM
            (by simpa [show 256 - (i + 1) = r' + 1 by omega] using hSupNext)
            (by simpa [hi1Lt] using hpcM) hntM hnpM (hx1M.trans hx1I) hx2M hx3M hx4M hx7M hx8M hx9M
            hx11M hx12M hx13M hx14M hx27M himM hsp12M hsp16M
            (by rw [setPolyHalf_length, hcurL]) hpaM hvbM
        have hPopEq : ((decompRun d i (r' +
          2) buf bits ws curPA).2).map (BioIoOp.fifoPop cfg.fifoId) =
            (match st.2.2.2.2 with | none => [] | some w => [BioIoOp.fifoPop cfg.fifoId w]) ++
            ((decompRun d (i + 1) (r' +
              1) st.2.1 st.2.2.1 st.2.2.2.1 (setPolyHalf curPA i st.1)).2).map
              (BioIoOp.fifoPop cfg.fifoId) := by
          rw [hRunStep (r' + 1)]; dsimp only; cases st.2.2.2.2 <;> rfl
        have hPaEq : (decompRun d i (r' + 2) buf bits ws curPA).1 =
            (decompRun d (i + 1) (r' +
              1) st.2.1 st.2.2.1 st.2.2.2.1 (setPolyHalf curPA i st.1)).1 := by
          rw [hRunStep (r' + 1)]
        refine ⟨cL, shL, by
            rw [hPopEq]
            have hR : CoreStreamExec cfg.cid cM shM
                (((decompRun d (i + 1) (r' + 1) st.2.1 st.2.2.1 st.2.2.2.1
                  (setPolyHalf curPA i st.1)).2).map (BioIoOp.fifoPop cfg.fifoId)) cL shL := by
              simpa [show 256 - (i + 1) = r' + 1 by omega] using hRest
            exact hIter.trans hR,
          fun _ => hpcL hi1Lt, hntL, hnpL, hx1L, hx2L, hx3L, hx4L, hx8L, hx9L, himL,
          hsp0L.trans hsp0M,
            by rw [hPaEq]; simpa [show 256 - (i + 1) = r' + 1 by omega] using hpaL',
          hvbL'⟩
  obtain ⟨cL, sh₁, hLoop, hpcL, hntL, hnpL, hx1L, hx2L, hx3L, hx4L, hx8L, hx9L,
    him₁, hsp0₁, hpa₁, hvb₁⟩ :=
    hLoopAll 0 (by omega) cP shP2 0#32 0 words polyA (by omega) (by omega) rfl hnt hnp rfl hx2 hx3
      hx4 rfl hx8 hx9 (by simp [cP, mkP]) rfl rfl rfl (by simp [cP, mkP, ← hmaskD, ← hpowD])
      himP hsp12P hsp16P hpaL hpaP hvbP
  have hpc168 : cL.pc = BitVec.ofNat 32 (0x168 + cfg.subrOff) := hpcL (by omega)
  let c₁ : BioCoreState := { cL with pc := c₀.regs.X1 &&& ~~~1#32 }
  have hRet := coreIoExec_pureStep_at hok (0x168 + cfg.subrOff) _ 4 (c := cL) (sh := sh₁)
    (c' := c₁) hpc168 hntL hnpL him₁ hChkRet (by
      dsimp only [evalBioOp]
      rw [bioGetReg_x1, hx1L, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, bioSetReg_x0])
  have sFull : CoreStreamExec cfg.cid c₀ sh₀
      ((decompRun d 0 256 0#32 0 words polyA).2.map (BioIoOp.fifoPop cfg.fifoId)) c₁ sh₁ := by
    have s :=
      ((CoreStreamExec.of_coreIoExec hPro).trans hLoop).trans (CoreStreamExec.of_coreIoExec hRet)
    rw [List.nil_append, List.append_nil] at s; exact s
  exact ⟨c₁, sh₁, sFull, rfl, hntL, hnpL, hx2L, hx3L, hx4L, hx8L, hx9L,
    him₁, hsp0₁.trans hsp0P, hpa₁, hvb₁⟩

/-! ## 3. Concrete Core 1 & Core 2 Instantiations (`.L_cbd2_poly_a` & `.L_decomp_d`) -/

theorem c1_cbd2_poly_a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {mode : BitVec 32} {words polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 0x16c)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv) (hx15 : c₀.regs.X15 = mode)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hwL : words.length = 32) (hpaL : polyA.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀ (words.map (BioIoOp.fifoPop c1Cfg.fifoId)) c₁ sh₁ ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c1RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c1Cfg.cid) c1Cfg.img ∧
      bioReadWord32 c1Cfg.cid sh₁ spInit = bioReadWord32 c1Cfg.cid sh₀ spInit ∧
      bioReadWord32 c1Cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 c1Cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords c1Cfg.cid sh₁ polyABase 128 = c12Cbd2ApplyWords mode 0 words polyA ∧
      readBioWords c1Cfg.cid sh₁ vecBufBase 128 = vecBuf :=
  cbd2_poly_a_exec c1Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 hx15 him hwL hpaL hpa hvb
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)

theorem c2_cbd2_poly_a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {mode : BitVec 32} {words polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 (0x16c + 0x18))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv) (hx15 : c₀.regs.X15 = mode)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hwL : words.length = 32) (hpaL : polyA.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ (words.map (BioIoOp.fifoPop c2Cfg.fifoId)) c₁ sh₁ ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c2RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = bioReadWord32 c2Cfg.cid sh₀ spInit ∧
      bioReadWord32 c2Cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 c2Cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = c12Cbd2ApplyWords mode 0 words polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf :=
  cbd2_poly_a_exec c2Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 hx15 him hwL hpaL hpa hvb
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)

theorem c1_decomp_d_mode0_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {d : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10) (hwsLen : 32 * words.length ≥ 256 * d)
    (hpc : c₀.pc = BitVec.ofNat 32 0xe4)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 d) (hx15 : c₀.regs.X15 = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let res := decompRun d 0 256 0#32 0 words polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀ (res.2.map (BioIoOp.fifoPop c1Cfg.fifoId)) c₁ sh₁ ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c1RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c1Cfg.cid) c1Cfg.img ∧
      bioReadWord32 c1Cfg.cid sh₁ spInit = bioReadWord32 c1Cfg.cid sh₀ spInit ∧
      readBioWords c1Cfg.cid sh₁ polyABase 128 = res.1 ∧
      readBioWords c1Cfg.cid sh₁ vecBufBase 128 = vecBuf :=
  decomp_d_mode0_exec c1Cfg_ok hd hwsLen (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 hx10 hx15
    him hpaL hpa hvb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem c2_decomp_d_mode0_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {d : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10) (hwsLen : 32 * words.length ≥ 256 * d)
    (hpc : c₀.pc = BitVec.ofNat 32 (0xe4 + 0x18))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 d) (hx15 : c₀.regs.X15 = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let res := decompRun d 0 256 0#32 0 words polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ (res.2.map (BioIoOp.fifoPop c2Cfg.fifoId)) c₁ sh₁ ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c2RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = bioReadWord32 c2Cfg.cid sh₀ spInit ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = res.1 ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf :=
  decomp_d_mode0_exec c2Cfg_ok hd hwsLen (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 hx10 hx15
    him hpaL hpa hvb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
