/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreSubrNttExec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core Inverse NTT (`intt_1c`) Functional Spec & Loop Lemmas (`MlKem3Prod.CoreSubrNttInv`)

Unified pure `CoreIoExec` proofs (ZERO FIFO IO!) for the loops of `.L_intt_1c`
(`0x438..0x592 + subrOff`) on BOTH Core 1 (`c1Cfg`) and Core 2 (`c2Cfg`):

1. `intt_pre_loop_exec` (`0x448..0x46c`): 128-word `Z_ONE` SWAR pre-reduction.
2. `intt_gs_layer_exec` (`0x484..0x4d8`): generic Gentleman-Sande SWAR layer for
   `wLen ∈ {1, 2, 4, 8, 16, 32}` words (`len ∈ {4, 8, 16, 32, 64, 128}` bytes).
3. `intt_mid8_loop_exec` (`0x4f4..0x524`): `1/8`-poly mid-reduction at `len = 32` (16 words).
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

/-! ## 0. Bit-Exact Functional Specification of `.L_intt_1c` -/

/-- `Z_ONE` SWAR pre-reduction of all 128 words (`0x448..0x46c`). -/
def inttPreSpec (polyA : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 128).foldl (fun pa i => pa.set i (bvSwarPl (pa.getD i 0#32) 0x0013afb8#32)) polyA

/-- Single GS butterfly on word pair `(a, b)` with SWAR bias `bias` and twiddle `zu`. -/
def swarGs (a b bias zu : BitVec 32) : BitVec 32 × BitVec 32 :=
  (a + b, bvSwarPl (b + bias - a) zu)

/-- Inner `j`-loop of `.L_i1_j` over `wLen` pairs starting at word `base`. -/
def inttGsBlockSpec (base wLen : Nat) (bias zu : BitVec 32) (polyA : List (BitVec 32)) :
    List (BitVec 32) :=
  (List.range wLen).foldl (fun pa j =>
    let a := pa.getD (base + j) 0#32
    let b := pa.getD (base + wLen + j) 0#32
    let (a', b') := swarGs a b bias zu
    (pa.set (base + j) a').set (base + wLen + j) b') polyA

/-- Full GS layer over `nBlocks` blocks of size `2 * wLen` words, reading twiddles downward from
`zStart` (`zStart, zStart - 1, ...`). -/
def inttGsLayerSpec (wLen nBlocks zStart : Nat) (bias : BitVec 32) (polyA : List (BitVec 32)) :
    List (BitVec 32) :=
  (List.range nBlocks).foldl (fun pa blk =>
    inttGsBlockSpec (2 * wLen * blk) wLen bias (nttZu (zStart - blk)) pa) polyA

/-- `1/8`-poly mid-reduce at `len = 32` (`0x4f4..0x524`, words `16*b` and `16*b + 1` for `b =
0..7`). -/
def inttMid8Spec (polyA : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 8).foldl (fun pa b =>
    let pa1 := pa.set (16 * b) (bvSwarPl (pa.getD (16 * b) 0#32) 0x0013afb8#32)
    pa1.set (16 * b + 1) (bvSwarPl (pa1.getD (16 * b + 1) 0#32) 0x0013afb8#32)) polyA

/-- Pass 2 of `.L_intt_1c` (`0x558..0x588`, 128 halfword pairs `(i, i + 128)` scaled by
`Z_SCALE1888 = 0x912fe8a0#32` and `Z_Z0_SCALE1888 = 0x94921c26#32`). -/
def inttPass2Spec (polyA : List (BitVec 32)) : List (BitVec 32) :=
  let bias16 : BitVec 32 := BitVec.ofNat 32 mlkemQ <<< 4
  (List.range 128).foldl (fun pa i =>
    let a := (getPolyHalf pa i).zeroExtend 32
    let b := (getPolyHalf pa (i + 128)).zeroExtend 32
    let lo := (bvPlantardU (a + b) 0x912fe8a0#32).setWidth 16
    let hi := (bvPlantardU (b + bias16 - a) 0x94921c26#32).setWidth 16
    setPolyHalf (setPolyHalf pa i lo) (i + 128) hi) polyA

/-- Complete bit-exact functional specification of `.L_intt_1c`. -/
def fwInttPolyA (polyA : List (BitVec 32)) : List (BitVec 32) :=
  let qq1 : BitVec 32 := (BitVec.ofNat 32 mlkemQ <<< 16) ||| BitVec.ofNat 32 mlkemQ
  let p0 := inttPreSpec polyA
  let p1 := inttGsLayerSpec 1 64 127 qq1 p0
  let p2 := inttGsLayerSpec 2 32 63 (qq1 <<< 1) p1
  let p3 := inttGsLayerSpec 4 16 31 (qq1 <<< 2) p2
  let p4 := inttGsLayerSpec 8 8 15 (qq1 <<< 3) p3
  let p4m := inttMid8Spec p4
  let p5 := inttGsLayerSpec 16 4 7 (qq1 <<< 2) p4m
  let p6 := inttGsLayerSpec 32 2 3 (qq1 <<< 3) p5
  inttPass2Spec p6

theorem inttGsBlockSpec_length (base wLen : Nat) (bias zu : BitVec 32) (polyA : List (BitVec 32)) :
    (inttGsBlockSpec base wLen bias zu polyA).length = polyA.length := by
  have hf : ∀ (l : List Nat) (init : List (BitVec 32)),
      (l.foldl (fun pa j =>
        let a := pa.getD (base + j) 0#32; let b := pa.getD (base + wLen + j) 0#32
        let (a', b') := swarGs a b bias zu
        (pa.set (base + j) a').set (base + wLen + j) b') init).length = init.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; simp only [List.foldl_cons, ih, List.length_set]
  exact hf _ _

theorem inttGsLayerSpec_length (wLen nBlocks zStart : Nat) (bias : BitVec 32)
    (polyA : List (BitVec 32)) :
    (inttGsLayerSpec wLen nBlocks zStart bias polyA).length = polyA.length := by
  have hf : ∀ (l : List Nat) (init : List (BitVec 32)),
      (l.foldl (fun pa blk => inttGsBlockSpec (2 * wLen * blk) wLen bias (nttZu (zStart - blk)) pa)
        init).length = init.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; simp only [List.foldl_cons, ih, inttGsBlockSpec_length]
  exact hf _ _

theorem inttPreSpec_length (polyA : List (BitVec 32)) : (inttPreSpec polyA).length =
  polyA.length := by
  have hf : ∀ (l : List Nat) (init : List (BitVec 32)),
      (l.foldl (fun pa i => pa.set i (bvSwarPl (pa.getD i 0#32) 0x0013afb8#32)) init).length =
        init.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; simp only [List.foldl_cons, ih, List.length_set]
  exact hf _ _

theorem inttMid8Spec_length (polyA : List (BitVec 32)) : (inttMid8Spec polyA).length =
  polyA.length := by
  have hf : ∀ (l : List Nat) (init : List (BitVec 32)),
      (l.foldl (fun pa b =>
        let pa1 := pa.set (16 * b) (bvSwarPl (pa.getD (16 * b) 0#32) 0x0013afb8#32)
        pa1.set (16 * b + 1) (bvSwarPl (pa1.getD (16 * b + 1) 0#32) 0x0013afb8#32)) init).length =
          init.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; simp only [List.foldl_cons, ih, List.length_set]
  exact hf _ _

theorem inttPass2Spec_length (polyA : List (BitVec 32)) : (inttPass2Spec polyA).length =
  polyA.length := by
  have hf : ∀ (l : List Nat) (init : List (BitVec 32)),
      (l.foldl (fun pa i =>
        let a := (getPolyHalf pa i).zeroExtend 32
        let b := (getPolyHalf pa (i + 128)).zeroExtend 32
        let lo := (bvPlantardU (a + b) 0x912fe8a0#32).setWidth 16
        let hi := (bvPlantardU (b + (BitVec.ofNat 32 mlkemQ <<< 4) - a) 0x94921c26#32).setWidth 16
        setPolyHalf (setPolyHalf pa i lo) (i + 128) hi) init).length = init.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; simp only [List.foldl_cons, ih, setPolyHalf_length]
  exact hf _ _

theorem fwInttPolyA_length (polyA : List (BitVec 32)) : (fwInttPolyA polyA).length =
  polyA.length := by
  unfold fwInttPolyA
  rw [inttPass2Spec_length, inttGsLayerSpec_length, inttGsLayerSpec_length, inttMid8Spec_length,
    inttGsLayerSpec_length, inttGsLayerSpec_length, inttGsLayerSpec_length, inttGsLayerSpec_length,
    inttPreSpec_length]

/-! ## 1. `Z_ONE` Pre-Reduction Loop (`0x448..0x46c + subrOff`, 128 Words) -/

def inttPreLoopOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x448 + o, .LW .x12 ⟨.x10, .int64 0⟩, 4),
   (0x44c + o, .AND .x13 .x12 .x9, 4),
   (0x450 + o, .SRLI .x12 .x12 16, 4),
   (0x454 + o, .MUL .x13 .x13 .x27, 4),
   (0x458 + o, .MUL .x12 .x12 .x27, 4),
   (0x45c + o, .MULHU .x13 .x13 .x3, 4),
   (0x460 + o, .MULHU .x12 .x12 .x3, 4),
   (0x464 + o, .SLLI .x12 .x12 16, 2),
   (0x466 + o, .OR .x12 .x12 .x13, 2),
   (0x468 + o, .SW .x12 ⟨.x10, .int64 0⟩, 2),
   (0x46a + o, .ADDI .x10 .x10 (.int64 4), 2),
   (0x46c + o, .BNE .x10 .x11 (.int64 (-36)), 4)]

/-- Full 128-word `Z_ONE` pre-reduction loop `k .. 128` of `.L_intt_1c`. -/
theorem intt_pre_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (k : Nat) (hk : k ≤ 128) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {curPA vecBuf : List (BitVec 32)} (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x448 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx11 : c₀.regs.X11 = vecBufBase) (hx27 : c₀.eventMask = 0x0013afb8#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : curPA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttPreLoopOps cfg.subrOff) = true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      (k < 128 → c₁.pc = BitVec.ofNat 32 (0x470 + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid sh₁ polyABase 128 =
        (List.range' k (128 - k)).foldl (fun pa i =>
          pa.set i (bvSwarPl (pa.getD i 0#32) 0x0013afb8#32)) curPA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x480 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  induction hrem : 128 - k generalizing k c₀ sh₀ curPA with
  | zero =>
    have hkEq : k = 128 := by omega
    subst hkEq
    exact ⟨c₀, sh₀, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hnt, hnp, rfl, hx2, hx3, hx4, hx8, hx9, him, fun _ _ _ => rfl,
        hpa, hvb⟩
  | succ r ih =>
    have hkLt : k < 128 := by omega
    obtain ⟨zOne, hzOne⟩ : ∃ x : BitVec 32, (0x0013afb8#32 : BitVec 32) = x := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ x, curPA.getD k 0#32 = x := ⟨_, rfl⟩
    obtain ⟨lo, hlo⟩ : ∃ x, w &&& mlkemMask16Bv = x := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ x, w >>> 16 = x := ⟨_, rfl⟩
    obtain ⟨loZ, hloZ⟩ : ∃ x, lo * zOne = x := ⟨_, rfl⟩
    obtain ⟨hiZ, hhiZ⟩ : ∃ x, hi * zOne = x := ⟨_, rfl⟩
    obtain ⟨loP, hloP⟩ : ∃ x, bvPlantardU lo zOne = x := ⟨_, rfl⟩
    obtain ⟨hiP, hhiP⟩ : ∃ x, bvPlantardU hi zOne = x := ⟨_, rfl⟩
    obtain ⟨hiS, hhiS⟩ : ∃ x, hiP <<< 16 = x := ⟨_, rfl⟩
    obtain ⟨out, hout⟩ : ∃ x, hiS ||| loP = x := ⟨_, rfl⟩
    have hPlLo : ((loZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      loP := by
      rw [← hloZ, ← hloP]; rfl
    have hPlHi : ((hiZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      hiP := by
      rw [← hhiZ, ← hhiP]; rfl
    have hOutEq : out = bvSwarPl (curPA.getD k 0#32) 0x0013afb8#32 := by
      rw [← hout, ← hhiS, ← hhiP, ← hloP, ← hhi, ← hlo, ← hw, ← hzOne]; rfl
    have hReadW : bioReadWord32 cfg.cid sh₀
        (polyABase + BitVec.ofNat 32 (4 * k) + (0 : Int64).toBitVec.setWidth 32) = w :=
      (polyA_readWord (base := k) 0 (by omega) hpa).trans hw
    have hPAAddr : (polyABase + BitVec.ofNat 32 (4 * k)).toNat = 0xc00 + 4 * k := by
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hAdd4 : polyABase + BitVec.ofNat 32 (4 * k) + 4#32 = polyABase +
      BitVec.ofNat 32 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBne : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != vecBufBase) =
      decide (k + 1 < 128) := by
      by_cases hlt : k + 1 < 128
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have hk127 : k = 127 := by omega
        subst hk127; decide
    let shM := bioWriteWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) out
    let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x448 + cfg.subrOff else 0x470 + cfg.subrOff)
    let x100 := polyABase + BitVec.ofNat 32 (4 * k)
    let x101 := polyABase + BitVec.ofNat 32 (4 * (k + 1))
    let mkP (pcO : Nat) (r10 r12 r13 : BitVec 32) : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                regs := { c₀.regs with X10 := r10, X12 := r12, X13 := r13 } }
    let cP1  := mkP 0x44c x100 w c₀.regs.X13
    let cP2  := mkP 0x450 x100 w lo
    let cP3  := mkP 0x454 x100 hi lo
    let cP4  := mkP 0x458 x100 hi loZ
    let cP5  := mkP 0x45c x100 hiZ loZ
    let cP6  := mkP 0x460 x100 hiZ loP
    let cP7  := mkP 0x464 x100 hiP loP
    let cP8  := mkP 0x466 x100 hiS loP
    let cP9  := mkP 0x468 x100 out loP
    let cP10 := mkP 0x46a x100 out loP
    let cP11 := mkP 0x46c x101 out loP
    let cM : BioCoreState := { cP11 with pc := nextPc }
    have hEv : evalBioBlockSafe cfg.cid spInit.toNat (inttPreLoopOps cfg.subrOff) c₀ sh₀ =
      some (cM, shM) :=
      evalBioBlockSafe_cons (c₁ := cP1) hpc (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc, bioGetReg_x10, hx10, hReadW, bioSetReg_x12,
          hShift 0x448 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP1, mkP, x100, BioRegs.set]; rw [hx10]) <|
      evalBioBlockSafe_cons (c₁ := cP2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x9, show cP1.regs.X12 = w from rfl,
          show cP1.regs.X9 = mlkemMask16Bv from hx9, hlo, bioSetReg_x13,
          show cP1.pc = BitVec.ofNat 32 (0x44c + cfg.subrOff) from rfl,
          hShift 0x44c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP1, cP2, mkP, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cP3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, show cP2.regs.X12 = w from rfl, ite_eq_left (by omega : 16 < 32), hhi,
          bioSetReg_x12, show cP2.pc = BitVec.ofNat 32 (0x450 + cfg.subrOff) from rfl,
          hShift 0x450 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP2, cP3, mkP, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cP4) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x27, show cP3.regs.X13 = lo from rfl,
          show cP3.eventMask = zOne from hx27.trans hzOne, hloZ, bioSetReg_x13,
          show cP3.pc = BitVec.ofNat 32 (0x454 + cfg.subrOff) from rfl,
          hShift 0x454 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP3, cP4, mkP, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cP5) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x27, show cP4.regs.X12 = hi from rfl,
          show cP4.eventMask = zOne from hx27.trans hzOne, hhiZ, bioSetReg_x12,
          show cP4.pc = BitVec.ofNat 32 (0x458 + cfg.subrOff) from rfl,
          hShift 0x458 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP4, cP5, mkP, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cP6) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x3, show cP5.regs.X13 = loZ from rfl,
          show cP5.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlLo, bioSetReg_x13,
          show cP5.pc = BitVec.ofNat 32 (0x45c + cfg.subrOff) from rfl,
          hShift 0x45c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP5, cP6, mkP, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cP7) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x3, show cP6.regs.X12 = hiZ from rfl,
          show cP6.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlHi, bioSetReg_x12,
          show cP6.pc = BitVec.ofNat 32 (0x460 + cfg.subrOff) from rfl,
          hShift 0x460 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP6, cP7, mkP, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cP8) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, show cP7.regs.X12 = hiP from rfl, ite_eq_left (by omega : 16 < 32), hhiS,
          bioSetReg_x12, show cP7.pc = BitVec.ofNat 32 (0x464 + cfg.subrOff) from rfl,
          hShift 0x464 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP7, cP8, mkP, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cP9) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x13, show cP8.regs.X12 = hiS from rfl,
          show cP8.regs.X13 = loP from rfl, hout, bioSetReg_x12,
          show cP8.pc = BitVec.ofNat 32 (0x466 + cfg.subrOff) from rfl,
          hShift 0x466 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP8, cP9, mkP, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cP10) (sh₁ := shM) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x12, show cP9.regs.X10 = x100 from rfl, show cP9.regs.X12 =
          out from rfl,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          ite_eq_left (by rw [hPAAddr]; simp [spInit]; omega),
          ite_eq_left (by rw [hPAAddr]; omega),
          show cP9.pc = BitVec.ofNat 32 (0x468 + cfg.subrOff) from rfl,
          hShift 0x468 2 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := cP11) (sh₁ := shM) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cP10.regs.X10 = x100 from rfl,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hAdd4, bioSetReg_x10,
          show cP10.pc = BitVec.ofNat 32 (0x46a + cfg.subrOff) from rfl,
          hShift 0x46a 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cP10, cP11, mkP, x101, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cM) (sh₁ := shM) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x11, show cP11.regs.X10 = x101 from rfl,
          show cP11.regs.X11 = vecBufBase from hx11, hBne,
          show cP11.pc = BitVec.ofNat 32 (0x46c + cfg.subrOff) from rfl]
        by_cases hlt : k + 1 < 128
        · have hBack : (BitVec.ofNat 32 (0x46c + cfg.subrOff) +
            (-36 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x448 + cfg.subrOff) :=
            bv32_shift_pc_sub 0x46c cfg.subrOff 36 (by omega) (by decide) hse (by decide) (by omega)
          simp only [cM, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [cM, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x46c 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hIter, _, _, himM⟩ :=
      coreIoExec_bioBlock hok (inttPreLoopOps cfg.subrOff) hnt hnp him hChk hEv
    have ⟨hpaM, hvbM, hSpM⟩ := polyA_writeWord_frame (base := k) 0 out (by omega) hpa hvb
    have hpaM' : readBioWords cfg.cid shM polyABase 128 = curPA.set k out := by
      simpa [shM] using hpaM
    have hvbM' : readBioWords cfg.cid shM vecBufBase 128 = vecBuf := by simpa [shM] using hvbM
    have hSpM' : ∀ so, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid shM (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so) :=
      fun so hso hs4 => by simpa [shM] using hSpM so hso hs4
    cases r with
    | zero =>
      have hk127 : k = 127 := by omega
      subst hk127
      refine ⟨cM, shM, _, _, hIter, fun _ => by simp [cM, nextPc], hnt, hnp, rfl, hx2, hx3, hx4,
        hx8, hx9, himM, hSpM', ?_, hvbM'⟩
      rw [hpaM', hOutEq]; rfl
    | succ r' =>
      have hk1Lt : k + 1 < 128 := by omega
      obtain ⟨c₁, sh₁, _, _, hRest, hpc1, hnt1, hnp1, hx11', hx21, hx31, hx41, hx81, hx91,
        him1, hSp1, hpa1, hvb1⟩ :=
        ih (k + 1) (by omega) (c₀ := cM) (sh₀ := shM) (curPA := curPA.set k out)
          (by simp [cM, nextPc, hk1Lt]) hnt hnp hx2 hx3 hx4 hx8 hx9 rfl hx11 hx27 himM
          (by simp [hpaL]) hpaM' hvbM' (by omega)
      have hSeq := coreIoExec_seq hIter hRest
      refine ⟨c₁, sh₁, _, _,
        (fun clks hcl => by have h := hSeq clks hcl; rw [List.append_nil] at h; exact h),
        fun _ => hpc1 hk1Lt, hnt1, hnp1, hx11', hx21, hx31, hx41, hx81, hx91, him1,
        fun so hso hs4 => (hSp1 so hso hs4).trans (hSpM' so hso hs4), ?_, hvb1⟩
      rw [hpa1, hOutEq]; conv => rhs; rw [List.range'_succ, List.foldl_cons]

/-! ## 2. Generic GS Butterfly Layer (`0x484..0x4d8 + subrOff`) & `1/8`-Poly Mid-Reduce
(`0x4f4..0x524`) -/

def inttGsHeadOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x484 + o, .ADDI .x10 .x2 (.int64 64), 4),
   (0x488 + o, .ADDI .x6 .x10 (.int64 512), 4)]

noncomputable def inttGsBlkHeadOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x48c + o, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
   (0x490 + o, .MUL .x27 .x27 .x9, 4),
   (0x494 + o, .ADD .x11 .x10 .x5, 4),
   (0x498 + o, .ADDI .x4 .x4 (.int64 (-2)), 2),
   (0x49a + o, .ADD .x7 .x0 .x11, 2)]

noncomputable def inttGsJOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x49c + o, .LW .x12 ⟨.x10, .int64 0⟩, 2),
   (0x49e + o, .LW .x13 ⟨.x11, .int64 0⟩, 2),
   (0x4a0 + o, .ADD .x14 .x13 .x8, 4),
   (0x4a4 + o, .SUB .x14 .x14 .x12, 4),
   (0x4a8 + o, .ADD .x12 .x12 .x13, 2),
   (0x4aa + o, .SW .x12 ⟨.x10, .int64 0⟩, 2),
   (0x4ac + o, .SRLI .x13 .x14 16, 4),
   (0x4b0 + o, .AND .x15 .x14 .x26, 4),
   (0x4b4 + o, .MUL .x13 .x13 .x27, 4),
   (0x4b8 + o, .MUL .x15 .x15 .x27, 4),
   (0x4bc + o, .MULHU .x13 .x13 .x3, 4),
   (0x4c0 + o, .MULHU .x15 .x15 .x3, 4),
   (0x4c4 + o, .SLLI .x13 .x13 16, 4),
   (0x4c8 + o, .OR .x13 .x13 .x15, 2),
   (0x4ca + o, .SW .x13 ⟨.x11, .int64 0⟩, 2),
   (0x4cc + o, .ADDI .x10 .x10 (.int64 4), 2),
   (0x4ce + o, .ADDI .x11 .x11 (.int64 4), 2),
   (0x4d0 + o, .BNE .x10 .x7 (.int64 (-52)), 4)]

noncomputable def inttGsBlkTailOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x4d4 + o, .ADDI .x10 .x11 (.int64 0), 4),
   (0x4d8 + o, .BNE .x10 .x6 (.int64 (-76)), 4)]

noncomputable def inttMid8BodyOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x4f4 + o, .LW .x13 ⟨.x10, .int64 0⟩, 4),
   (0x4f8 + o, .SRLI .x14 .x13 16, 4),
   (0x4fc + o, .AND .x15 .x13 .x26, 4),
   (0x500 + o, .MUL .x14 .x14 .x11, 4),
   (0x504 + o, .MUL .x15 .x15 .x11, 4),
   (0x508 + o, .MULHU .x14 .x14 .x3, 4),
   (0x50c + o, .MULHU .x15 .x15 .x3, 4),
   (0x510 + o, .SLLI .x14 .x14 16, 2),
   (0x512 + o, .OR .x14 .x14 .x15, 2),
   (0x514 + o, .SW .x14 ⟨.x10, .int64 0⟩, 2),
   (0x516 + o, .ADDI .x10 .x10 (.int64 4), 2),
   (0x518 + o, .XORI .x6 .x6 (.int64 1), 4),
   (0x51c + o, .BNE .x6 .x0 (.int64 (-40)), 4)]

def inttMid8SkipOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x520 + o, .ADDI .x10 .x10 (.int64 56), 4),
   (0x524 + o, .BNE .x10 .x12 (.int64 (-48)), 4)]

theorem int64_neg2_sw32 : (-2 : Int64).toBitVec.setWidth 32 = -(2#32) := by
  have h1 : (-2 : Int64).toBitVec = -(BitVec.ofNat 64 2) := by rw [Int64.toBitVec_neg]; rfl
  rw [h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_neg, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]

/-- Inner GS butterfly loop `.L_i1_j` (`0x49c..0x4d0`, `j .. wLen`). -/
theorem intt_gs_j_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {base wLen : Nat} (j : Nat) (hj : j ≤ wLen) (hwPos : 1 ≤ wLen) (hEnd : base + 2 * wLen ≤ 128)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {bias zu : BitVec 32} {curPA vecBuf : List (BitVec 32)} (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x49c + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx5 : c₀.regs.X5 = BitVec.ofNat 32 (4 * wLen)) (hx6 : c₀.regs.X6 = vecBufBase)
    (hx7 : c₀.regs.X7 = polyABase + BitVec.ofNat 32 (4 * (base + wLen)))
    (hx8 : c₀.regs.X8 = bias) (hx9 : c₀.regs.X9 = mlkemQInv32Bv)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (base + j)))
    (hx11 : c₀.regs.X11 = polyABase + BitVec.ofNat 32 (4 * (base + wLen + j)))
    (hx26 : c₀.gpioMask = mlkemMask16Bv) (hx27 : c₀.eventMask = zu)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : curPA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkJ : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttGsJOps cfg.subrOff) = true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks, clks.length = nSteps → CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      (j < wLen → c₁.pc = BitVec.ofNat 32 (0x4d4 + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = c₀.regs.X4 ∧ c₁.regs.X5 = BitVec.ofNat 32 (4 * wLen) ∧
      c₁.regs.X6 = vecBufBase ∧ c₁.regs.X8 = bias ∧ c₁.regs.X9 = mlkemQInv32Bv ∧
      c₁.regs.X11 = polyABase + BitVec.ofNat 32 (4 * (base + 2 * wLen)) ∧
      c₁.gpioMask = mlkemMask16Bv ∧ ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid sh₁ polyABase 128 =
        (List.range' j (wLen - j)).foldl (fun pa k =>
          let a := pa.getD (base + k) 0#32; let b := pa.getD (base + wLen + k) 0#32
          let (a', b') := swarGs a b bias zu
          (pa.set (base + k) a').set (base + wLen + k) b') curPA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x4f0 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  induction hrem : wLen - j generalizing j c₀ sh₀ curPA with
  | zero =>
    have hjEq : j = wLen := by omega
    subst hjEq
    exact ⟨c₀, sh₀, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hnt, hnp, rfl, hx2, hx3, rfl, hx5, hx6, hx8, hx9,
      by rw [show base + j + j = base + 2 * j by omega] at hx11; exact hx11,
      hx26, him, fun _ _ _ => rfl, hpa, hvb⟩
  | succ r ih =>
    have hjLt : j < wLen := by omega
    obtain ⟨a, ha⟩ : ∃ x, curPA.getD (base + j) 0#32 = x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ x, curPA.getD (base + wLen + j) 0#32 = x := ⟨_, rfl⟩
    obtain ⟨bBias, hbBias⟩ : ∃ x, b + bias = x := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ x, bBias - a = x := ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ : ∃ x, a + b = x := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ x, d >>> 16 = x := ⟨_, rfl⟩
    obtain ⟨lo, hlo⟩ : ∃ x, d &&& mlkemMask16Bv = x := ⟨_, rfl⟩
    obtain ⟨hiZ, hhiZ⟩ : ∃ x, hi * zu = x := ⟨_, rfl⟩
    obtain ⟨loZ, hloZ⟩ : ∃ x, lo * zu = x := ⟨_, rfl⟩
    obtain ⟨hiP, hhiP⟩ : ∃ x, bvPlantardU hi zu = x := ⟨_, rfl⟩
    obtain ⟨loP, hloP⟩ : ∃ x, bvPlantardU lo zu = x := ⟨_, rfl⟩
    obtain ⟨hiS, hhiS⟩ : ∃ x, hiP <<< 16 = x := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ x, hiS ||| loP = x := ⟨_, rfl⟩
    have hPlHi : ((hiZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      hiP := by
      rw [← hhiZ, ← hhiP]; rfl
    have hPlLo : ((loZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      loP := by
      rw [← hloZ, ← hloP]; rfl
    have hPairEq : (curPA.set (base + j) a').set (base + wLen + j) b' =
        (let p := swarGs (curPA.getD (base + j) 0#32) (curPA.getD (base + wLen + j) 0#32) bias zu;
         (curPA.set (base + j) p.1).set (base + wLen + j) p.2) := by
      rw [← hb', ← hhiS, ← hhiP, ← hloP, ← hhi, ← hlo, ← hd, ← hbBias, ← ha', ← ha, ← hb]; rfl
    have hRa : bioReadWord32 cfg.cid sh₀
        (polyABase + BitVec.ofNat 32 (4 * (base + j)) + (0 : Int64).toBitVec.setWidth 32) = a :=
      (polyA_readWord (base := base + j) 0 (by omega) hpa).trans ha
    have hRb : bioReadWord32 cfg.cid sh₀
        (polyABase + BitVec.ofNat 32 (4 * (base + wLen + j)) + (0 : Int64).toBitVec.setWidth 32) =
          b :=
      (polyA_readWord (base := base + wLen + j) 0 (by omega) hpa).trans hb
    let addr0 := polyABase + BitVec.ofNat 32 (4 * (base + j))
    let addr1 := polyABase + BitVec.ofNat 32 (4 * (base + wLen + j))
    have hA0Nat : addr0.toNat = 0xc00 + 4 * (base + j) := by
      simp [addr0, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hA1Nat : addr1.toNat = 0xc00 + 4 * (base + wLen + j) := by
      simp [addr1, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hAdd10 : addr0 + 4#32 = polyABase + BitVec.ofNat 32 (4 * (base + (j + 1))) := by
      apply BitVec.eq_of_toNat_eq; simp [addr0, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hAdd11 : addr1 + 4#32 = polyABase + BitVec.ofNat 32 (4 * (base + wLen + (j + 1))) := by
      apply BitVec.eq_of_toNat_eq; simp [addr1, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hBne : (polyABase + BitVec.ofNat 32 (4 * (base + (j + 1))) !=
        polyABase + BitVec.ofNat 32 (4 * (base + wLen))) = decide (j + 1 < wLen) := by
      by_cases hlt : j + 1 < wLen
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have heq : j + 1 = wLen := by omega
        rw [heq]; simp only [bne_self_eq_false, Nat.lt_irrefl, decide_false]
    let shM1 := bioWriteWord32 cfg.cid sh₀ addr0 a'
    let shM2 := bioWriteWord32 cfg.cid shM1 addr1 b'
    let nextPc :=
      BitVec.ofNat 32 (if j + 1 < wLen then 0x49c + cfg.subrOff else 0x4d4 + cfg.subrOff)
    let x10N := polyABase + BitVec.ofNat 32 (4 * (base + (j + 1)))
    let x11N := polyABase + BitVec.ofNat 32 (4 * (base + wLen + (j + 1)))
    let mkJ (pcO : Nat) (r10 r11 r12 r13 r14 r15 : BitVec 32) : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                regs :=
                { c₀.regs with
                  X10 := r10, X11 := r11, X12 := r12, X13 := r13, X14 := r14,
                  X15 := r15 } }
    let cJ1  := mkJ 0x49e addr0 addr1 a c₀.regs.X13 c₀.regs.X14 c₀.regs.X15
    let cJ2  := mkJ 0x4a0 addr0 addr1 a b c₀.regs.X14 c₀.regs.X15
    let cJ3  := mkJ 0x4a4 addr0 addr1 a b bBias c₀.regs.X15
    let cJ4  := mkJ 0x4a8 addr0 addr1 a b d c₀.regs.X15
    let cJ5  := mkJ 0x4aa addr0 addr1 a' b d c₀.regs.X15
    let cJ6  := mkJ 0x4ac addr0 addr1 a' b d c₀.regs.X15
    let cJ7  := mkJ 0x4b0 addr0 addr1 a' hi d c₀.regs.X15
    let cJ8  := mkJ 0x4b4 addr0 addr1 a' hi d lo
    let cJ9  := mkJ 0x4b8 addr0 addr1 a' hiZ d lo
    let cJ10 := mkJ 0x4bc addr0 addr1 a' hiZ d loZ
    let cJ11 := mkJ 0x4c0 addr0 addr1 a' hiP d loZ
    let cJ12 := mkJ 0x4c4 addr0 addr1 a' hiP d loP
    let cJ13 := mkJ 0x4c8 addr0 addr1 a' hiS d loP
    let cJ14 := mkJ 0x4ca addr0 addr1 a' b' d loP
    let cJ15 := mkJ 0x4cc addr0 addr1 a' b' d loP
    let cJ16 := mkJ 0x4ce x10N addr1 a' b' d loP
    let cJ17 := mkJ 0x4d0 x10N x11N a' b' d loP
    let cM : BioCoreState := { cJ17 with pc := nextPc }
    have hEv : evalBioBlockSafe cfg.cid spInit.toNat (inttGsJOps cfg.subrOff) c₀ sh₀ =
      some (cM, shM2) :=
      evalBioBlockSafe_cons (c₁ := cJ1) hpc (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc, bioGetReg_x10, hx10, hRa, bioSetReg_x12,
          hShift 0x49c 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ1, mkJ, addr0, addr1, BioRegs.set]; rw [hx10, hx11]) <|
      evalBioBlockSafe_cons (c₁ := cJ2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, show cJ1.regs.X11 = addr1 from rfl, hRb, bioSetReg_x13,
          show cJ1.pc = BitVec.ofNat 32 (0x49e + cfg.subrOff) from rfl,
          hShift 0x49e 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ1, cJ2, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x8, show cJ2.regs.X13 = b from rfl, show cJ2.regs.X8 =
          bias from hx8,
          hbBias, bioSetReg_x14, show cJ2.pc = BitVec.ofNat 32 (0x4a0 + cfg.subrOff) from rfl,
          hShift 0x4a0 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ2, cJ3, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ4) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x14, bioGetReg_x12, show cJ3.regs.X14 = bBias from rfl, show cJ3.regs.X12 =
          a from rfl,
          hd, bioSetReg_x14, show cJ3.pc = BitVec.ofNat 32 (0x4a4 + cfg.subrOff) from rfl,
          hShift 0x4a4 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ3, cJ4, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ5) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x13, show cJ4.regs.X12 = a from rfl, show cJ4.regs.X13 =
          b from rfl,
          ha', bioSetReg_x12, show cJ4.pc = BitVec.ofNat 32 (0x4a8 + cfg.subrOff) from rfl,
          hShift 0x4a8 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ4, cJ5, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ6) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x12, show cJ5.regs.X10 = addr0 from rfl, show cJ5.regs.X12 =
          a' from rfl,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          ite_eq_left (by rw [hA0Nat]; simp [spInit]; omega), ite_eq_left (by rw [hA0Nat]; omega),
          show cJ5.pc = BitVec.ofNat 32 (0x4aa + cfg.subrOff) from rfl,
          hShift 0x4aa 2 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := cJ7) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x14, show cJ6.regs.X14 = d from rfl, ite_eq_left (by omega : 16 < 32), hhi,
          bioSetReg_x13, show cJ6.pc = BitVec.ofNat 32 (0x4ac + cfg.subrOff) from rfl,
          hShift 0x4ac 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ6, cJ7, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ8) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x14, bioGetReg_x26, show cJ7.regs.X14 = d from rfl,
          show cJ7.gpioMask = mlkemMask16Bv from hx26, hlo, bioSetReg_x15,
          show cJ7.pc = BitVec.ofNat 32 (0x4b0 + cfg.subrOff) from rfl,
          hShift 0x4b0 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ7, cJ8, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ9) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x27, show cJ8.regs.X13 = hi from rfl, show cJ8.eventMask =
          zu from hx27,
          hhiZ, bioSetReg_x13, show cJ8.pc = BitVec.ofNat 32 (0x4b4 + cfg.subrOff) from rfl,
          hShift 0x4b4 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ8, cJ9, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ10) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x15, bioGetReg_x27, show cJ9.regs.X15 = lo from rfl, show cJ9.eventMask =
          zu from hx27,
          hloZ, bioSetReg_x15, show cJ9.pc = BitVec.ofNat 32 (0x4b8 + cfg.subrOff) from rfl,
          hShift 0x4b8 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ9, cJ10, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ11) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x3, show cJ10.regs.X13 = hiZ from rfl,
          show cJ10.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlHi, bioSetReg_x13,
          show cJ10.pc = BitVec.ofNat 32 (0x4bc + cfg.subrOff) from rfl,
          hShift 0x4bc 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ10, cJ11, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ12) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x15, bioGetReg_x3, show cJ11.regs.X15 = loZ from rfl,
          show cJ11.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlLo, bioSetReg_x15,
          show cJ11.pc = BitVec.ofNat 32 (0x4c0 + cfg.subrOff) from rfl,
          hShift 0x4c0 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ11, cJ12, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ13) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, show cJ12.regs.X13 = hiP from rfl, ite_eq_left (by omega : 16 < 32),
          hhiS,
          bioSetReg_x13, show cJ12.pc = BitVec.ofNat 32 (0x4c4 + cfg.subrOff) from rfl,
          hShift 0x4c4 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ12, cJ13, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ14) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x15, show cJ13.regs.X13 = hiS from rfl, show cJ13.regs.X15 =
          loP from rfl,
          hb', bioSetReg_x13, show cJ13.pc = BitVec.ofNat 32 (0x4c8 + cfg.subrOff) from rfl,
          hShift 0x4c8 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ13, cJ14, mkJ, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ15) (sh₁ := shM2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, bioGetReg_x13, show cJ14.regs.X11 = addr1 from rfl, show cJ14.regs.X13 =
          b' from rfl,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          ite_eq_left (by rw [hA1Nat]; simp [spInit]; omega), ite_eq_left (by rw [hA1Nat]; omega),
          show cJ14.pc = BitVec.ofNat 32 (0x4ca + cfg.subrOff) from rfl,
          hShift 0x4ca 2 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := cJ16) (sh₁ := shM2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cJ15.regs.X10 = addr0 from rfl,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hAdd10, bioSetReg_x10,
          show cJ15.pc = BitVec.ofNat 32 (0x4cc + cfg.subrOff) from rfl,
          hShift 0x4cc 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ15, cJ16, mkJ, x10N, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cJ17) (sh₁ := shM2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, show cJ16.regs.X11 = addr1 from rfl,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hAdd11, bioSetReg_x11,
          show cJ16.pc = BitVec.ofNat 32 (0x4ce + cfg.subrOff) from rfl,
          hShift 0x4ce 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cJ16, cJ17, mkJ, x11N, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cM) (sh₁ := shM2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x7, show cJ17.regs.X10 = x10N from rfl,
          show cJ17.regs.X7 = polyABase + BitVec.ofNat 32 (4 * (base + wLen)) from hx7, hBne,
          show cJ17.pc = BitVec.ofNat 32 (0x4d0 + cfg.subrOff) from rfl]
        by_cases hlt : j + 1 < wLen
        · have hBack : (BitVec.ofNat 32 (0x4d0 + cfg.subrOff) +
            (-52 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x49c + cfg.subrOff) :=
            bv32_shift_pc_sub 0x4d0 cfg.subrOff 52 (by omega) (by decide) hse (by decide) (by omega)
          simp only [cM, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [cM, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x4d0 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hIter, _, _, himM⟩ :=
      coreIoExec_bioBlock hok (inttGsJOps cfg.subrOff) hnt hnp him hChkJ hEv
    have hF0 := polyA_writeWord_frame (sh := sh₀) (base := base + j) 0 a' (by omega) hpa hvb
    have hF0pa : readBioWords cfg.cid shM1 polyABase 128 = curPA.set (base + j) a' := by
      simpa [shM1, addr0] using hF0.1
    have hF0vb : readBioWords cfg.cid shM1 vecBufBase 128 = vecBuf := by
      simpa [shM1, addr0] using hF0.2.1
    have hF1 :=
      polyA_writeWord_frame (sh := shM1) (base := base + wLen + j) 0 b' (by omega) hF0pa hF0vb
    have hF1pa : readBioWords cfg.cid shM2 polyABase 128 =
      (curPA.set (base + j) a').set (base + wLen + j) b' := by
      simpa [shM2, addr1] using hF1.1
    have hF1vb : readBioWords cfg.cid shM2 vecBufBase 128 = vecBuf := by
      simpa [shM2, addr1] using hF1.2.1
    have hSpM : ∀ so, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid shM2 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so) := by
      intro so hso hs4
      have h1 : bioReadWord32 cfg.cid shM2 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid shM1 (spInit + BitVec.ofNat 32 so) := by
        simpa [shM2, addr1] using hF1.2.2 so hso hs4
      have h0 : bioReadWord32 cfg.cid shM1 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so) := by
        simpa [shM1, addr0] using hF0.2.2 so hso hs4
      exact h1.trans h0
    cases r with
    | zero =>
      have hjEnd : j + 1 = wLen := by omega
      refine ⟨cM, shM2, _, _, hIter, fun _ => by simp [cM, nextPc, show ¬ (j + 1 < wLen) by omega],
        hnt, hnp, rfl, hx2, hx3, rfl, hx5, hx6, hx8, hx9,
        by simp [cM, cJ17, mkJ, x11N, show base + wLen + (j + 1) = base + 2 * wLen by omega],
        hx26, himM, hSpM, by rw [hF1pa, hPairEq]; rfl, hF1vb⟩
    | succ r' =>
      have hj1Lt : j + 1 < wLen := by omega
      obtain ⟨c₁, sh₁, _, _, hRest, hpc1, hnt1, hnp1, hx11', hx21, hx31, hx41, hx51, hx61, hx81,
        hx91,
        hx111, hx261, him1, hSp1, hpa1, hvb1⟩ :=
        ih (j +
          1) (by omega) (c₀ := cM) (sh₀ := shM2) (curPA := (curPA.set (base + j) a').set (base +
            wLen + j) b')
          (by simp [cM, nextPc, hj1Lt]) hnt hnp hx2 hx3 hx5 hx6 hx7 hx8 hx9 rfl rfl hx26 hx27 himM
          (by simp [hpaL]) hF1pa hF1vb (by omega)
      have hSeq := coreIoExec_seq hIter hRest
      refine ⟨c₁, sh₁, _, _,
        (fun clks hcl => by have h := hSeq clks hcl; rw [List.append_nil] at h; exact h),
        fun _ => hpc1 hj1Lt, hnt1, hnp1, hx11', hx21, hx31, hx41, hx51, hx61, hx81, hx91, hx111,
          hx261,
        him1, fun so hso hs4 => (hSp1 so hso hs4).trans (hSpM so hso hs4), ?_, hvb1⟩
      rw [hpa1, hPairEq]; conv => rhs; rw [List.range'_succ, List.foldl_cons]

/-- Full GS butterfly layer `.L_i1_len` (`0x484..0x4d8`, `nBlocks` blocks of `2 * wLen = 128 /
nBlocks`
words, reading twiddles downward from `zStart` to `zStart - nBlocks`). -/
theorem intt_gs_layer_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {wLen nBlocks zStart : Nat} (hwPos : 1 ≤ wLen) (hnPos : 1 ≤ nBlocks)
    (hProd : 2 * wLen * nBlocks = 128) (hzLo : nBlocks ≤ zStart + 1) (hzHi : zStart < 128)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {bias : BitVec 32} {curPA vecBuf : List (BitVec 32)} (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x484 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * zStart))
    (hx5 : c₀.regs.X5 = BitVec.ofNat 32 (4 * wLen))
    (hx8 : c₀.regs.X8 = bias) (hx9 : c₀.regs.X9 = mlkemQInv32Bv)
    (hx26 : c₀.gpioMask = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : curPA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttGsHeadOps cfg.subrOff) = true)
    (hChkBH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttGsBlkHeadOps cfg.subrOff) =
      true)
    (hChkJ : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttGsJOps cfg.subrOff) = true)
    (hChkBT : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttGsBlkTailOps cfg.subrOff) =
      true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks, clks.length = nSteps → CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = BitVec.ofNat 32 (0x4dc + cfg.subrOff) ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * (zStart + 1 - nBlocks) - 2) ∧
      c₁.regs.X5 = BitVec.ofNat 32 (4 * wLen) ∧ c₁.regs.X8 = bias ∧ c₁.regs.X9 = mlkemQInv32Bv ∧
      c₁.gpioMask = mlkemMask16Bv ∧ ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid sh₁ polyABase 128 = inttGsLayerSpec wLen nBlocks zStart bias curPA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x4f0 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  let cH1 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x488 + cfg.subrOff),
                                      regs := { c₀.regs with X10 := polyABase } }
  let cH2 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x48c + cfg.subrOff),
                                      regs := { c₀.regs with X6 := vecBufBase, X10 := polyABase } }
  have hHEv : evalBioBlockSafe cfg.cid spInit.toNat (inttGsHeadOps cfg.subrOff) c₀ sh₀ =
    some (cH2, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cH1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x2, hx2, show spInit + (64 : Int64).toBitVec.setWidth 32 =
        polyABase by decide,
        bioSetReg_x10, hShift 0x484 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cH2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cH1.regs.X10 = polyABase from rfl,
        show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x6,
        show cH1.pc = BitVec.ofNat 32 (0x488 + cfg.subrOff) from rfl,
        hShift 0x488 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cH1, cH2, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hH, _, _, _⟩ := coreIoExec_bioBlock hok (inttGsHeadOps cfg.subrOff) hnt hnp him hChkH hHEv
  -- Block loop induction `blk .. nBlocks`
  have hBlks : ∀ (blk : Nat) (hblk : blk ≤ nBlocks) (cB : BioCoreState) (shB : BioSharedState)
      (paB : List (BitVec 32)),
      blk < nBlocks → cB.pc = BitVec.ofNat 32 (0x48c + cfg.subrOff) →
      cB.trapped = false → cB.pendingWb = none →
      cB.regs.X1 = c₀.regs.X1 → cB.regs.X2 = spInit → cB.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cB.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * (zStart - blk)) →
      cB.regs.X5 = BitVec.ofNat 32 (4 * wLen) → cB.regs.X6 = vecBufBase →
      cB.regs.X8 = bias → cB.regs.X9 = mlkemQInv32Bv →
      cB.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (2 * wLen * blk)) →
      cB.gpioMask = mlkemMask16Bv → ImemMatchesImage (shB.imems.get cfg.cid) cfg.img →
      paB.length = 128 → readBioWords cfg.cid shB polyABase 128 = paB →
      readBioWords cfg.cid shB vecBufBase 128 = vecBuf →
      ∃ (cE : BioCoreState) (shE : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
        (∀ clks, clks.length = nSteps → CoreIoExec cfg.cid cB shB clks cE shE [] pcs) ∧
        cE.pc = BitVec.ofNat 32 (0x4dc + cfg.subrOff) ∧ cE.trapped = false ∧ cE.pendingWb = none ∧
        cE.regs.X1 = c₀.regs.X1 ∧ cE.regs.X2 = spInit ∧ cE.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        cE.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * (zStart + 1 - nBlocks) - 2) ∧
        cE.regs.X5 = BitVec.ofNat 32 (4 * wLen) ∧ cE.regs.X8 = bias ∧ cE.regs.X9 = mlkemQInv32Bv ∧
        cE.gpioMask = mlkemMask16Bv ∧ ImemMatchesImage (shE.imems.get cfg.cid) cfg.img ∧
        (∀ so : Nat, so < 64 → so % 4 = 0 →
          bioReadWord32 cfg.cid shE (spInit + BitVec.ofNat 32 so) =
            bioReadWord32 cfg.cid shB (spInit + BitVec.ofNat 32 so)) ∧
        readBioWords cfg.cid shE polyABase 128 =
          (List.range' blk (nBlocks - blk)).foldl
            (fun pa i => inttGsBlockSpec (2 * wLen * i) wLen bias (nttZu (zStart - i)) pa) paB ∧
        readBioWords cfg.cid shE vecBufBase 128 = vecBuf := by
    intro blk hblk
    induction hrem : nBlocks - blk generalizing blk with
    | zero => intro _ _ _ hlt; omega
    | succ r ih =>
      intro cB shB paB hlt hpcB hntB hnpB hx1B hx2B hx3B hx4B hx5B hx6B hx8B hx9B hx10B hx26B
        himB hpaBL hpaB hvbB
      have hBaseEnd : 2 * wLen * blk + 2 * wLen ≤ 128 := by
        have h1 : 2 * wLen * (blk + 1) ≤ 2 * wLen * nBlocks := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1; omega
      obtain ⟨qinv, hqinv⟩ : ∃ x, mlkemQInv32Bv = x := ⟨_, rfl⟩
      obtain ⟨z16, hz16⟩ : ∃ x, roZetaUp (zStart - blk) = x := ⟨_, rfl⟩
      obtain ⟨zu, hzu⟩ : ∃ x, nttZu (zStart - blk) = x := ⟨_, rfl⟩
      have hZMul : z16.zeroExtend 32 * qinv = zu := by rw [← hz16, ← hqinv, ← hzu]; rfl
      have hZRead : (bioReadHalf cfg.cid shB
          (cfg.roBase + BitVec.ofNat 32 (48 + 2 * (zStart - blk)) +
            (0 : Int64).toBitVec.setWidth 32)).zeroExtend 32 =
          z16.zeroExtend 32 := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          rodata_zeta_eq hok himB (zStart - blk) (by omega), hz16]
      have hAddLen : polyABase + BitVec.ofNat 32 (4 * (2 * wLen * blk)) +
        BitVec.ofNat 32 (4 * wLen) =
          polyABase + BitVec.ofNat 32 (4 * (2 * wLen * blk + wLen)) := by
        apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      let x4Next := cfg.roBase + BitVec.ofNat 32 (48 + 2 * (zStart - blk) - 2)
      have hSub2 : cfg.roBase + BitVec.ofNat 32 (48 + 2 * (zStart - blk)) +
          (-2 : Int64).toBitVec.setWidth 32 = x4Next := by
        rw [int64_neg2_sw32, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
        dsimp only [x4Next]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      let x11_0 := polyABase + BitVec.ofNat 32 (4 * (2 * wLen * blk + wLen))
      let mkBH (pcO : Nat) (r4 r7 r11 em : BitVec 32) : BioCoreState :=
        { cB with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                  regs := { cB.regs with X4 := r4, X7 := r7, X11 := r11 }, eventMask := em }
      let cBH1 := mkBH 0x490 cB.regs.X4 cB.regs.X7 cB.regs.X11 (z16.zeroExtend 32)
      let cBH2 := mkBH 0x494 cB.regs.X4 cB.regs.X7 cB.regs.X11 zu
      let cBH3 := mkBH 0x498 cB.regs.X4 cB.regs.X7 x11_0 zu
      let cBH4 := mkBH 0x49a x4Next cB.regs.X7 x11_0 zu
      let cBH5 := mkBH 0x49c x4Next x11_0 x11_0 zu
      have hBHEv : evalBioBlockSafe cfg.cid spInit.toNat (inttGsBlkHeadOps cfg.subrOff) cB shB =
          some (cBH5, shB) :=
        evalBioBlockSafe_cons (c₁ := cBH1) hpcB (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpcB, bioGetReg_x4, hx4B, hZRead, bioSetReg_x27,
            hShift 0x48c 4 (by omega) (by omega) (by decide) (by decide)]) <|
        evalBioBlockSafe_cons (c₁ := cBH2) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x27, bioGetReg_x9, show cBH1.eventMask = z16.zeroExtend 32 from rfl,
            show cBH1.regs.X9 = qinv from hx9B.trans hqinv, hZMul, bioSetReg_x27,
            show cBH1.pc = BitVec.ofNat 32 (0x490 + cfg.subrOff) from rfl,
            hShift 0x490 4 (by omega) (by omega) (by decide) (by decide)]) <|
        evalBioBlockSafe_cons (c₁ := cBH3) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x10, bioGetReg_x5, show cBH2.regs.X10 = polyABase +
            BitVec.ofNat 32 (4 * (2 * wLen * blk)) from hx10B,
            show cBH2.regs.X5 = BitVec.ofNat 32 (4 * wLen) from hx5B, hAddLen, bioSetReg_x11,
            show cBH2.pc = BitVec.ofNat 32 (0x494 + cfg.subrOff) from rfl,
            hShift 0x494 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cBH2, cBH3, mkBH, x11_0, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cBH4) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x4, show cBH3.regs.X4 = cfg.roBase +
            BitVec.ofNat 32 (48 + 2 * (zStart - blk)) from hx4B,
            hSub2, bioSetReg_x4, show cBH3.pc = BitVec.ofNat 32 (0x498 + cfg.subrOff) from rfl,
            hShift 0x498 2 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cBH3, cBH4, mkBH, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cBH5) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x0, bioGetReg_x11, show cBH4.regs.X11 = x11_0 from rfl, BitVec.zero_add,
            bioSetReg_x7, show cBH4.pc = BitVec.ofNat 32 (0x49a + cfg.subrOff) from rfl,
            hShift 0x49a 2 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cBH4, cBH5, mkBH, BioRegs.set])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨hBH, _, _, _⟩ :=
        coreIoExec_bioBlock hok (inttGsBlkHeadOps cfg.subrOff) (c₀ := cB) (sh₀ := shB) hntB hnpB
          himB hChkBH hBHEv
      obtain ⟨cJ, shJ, _, _, hJExec, hpcJ, hntJ, hnpJ, hx1J, hx2J, hx3J, hx4J, hx5J, hx6J, hx8J,
        hx9J,
        hx11J, hx26J, himJ, hSpJ, hpaJ, hvbJ⟩ :=
        intt_gs_j_loop_exec hok (base := 2 * wLen * blk) (wLen := wLen) 0 (by omega) hwPos hBaseEnd
          (c₀ := cBH5) (sh₀ := shB) (bias := bias) (zu := zu) hoffLt rfl hntB hnpB hx2B hx3B hx5B
            hx6B
          rfl hx8B hx9B (by rw [Nat.add_zero]; exact hx10B)
          (by change x11_0 = _; dsimp only [x11_0]; rw [Nat.add_zero]) hx26B rfl
          himB hpaBL hpaB hvbB hChkJ
      have hpaJ' : readBioWords cfg.cid shJ polyABase 128 =
          inttGsBlockSpec (2 * wLen * blk) wLen bias (nttZu (zStart - blk)) paB := by
        rw [hpaJ, ← hzu]; unfold inttGsBlockSpec; rw [Nat.sub_zero, ← List.range_eq_range']
      -- Block tail: x10 := x11, bne x10, vecBufBase, .L_i1_st
      have hNextBase : 2 * wLen * blk + 2 * wLen = 2 * wLen * (blk + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hx11J' : cJ.regs.X11 = polyABase + BitVec.ofNat 32 (4 * (2 * wLen * (blk + 1))) := by
        rw [← hNextBase]; exact hx11J
      have hBneBlk : (polyABase + BitVec.ofNat 32 (4 * (2 * wLen * (blk + 1))) != vecBufBase) =
          decide (blk + 1 < nBlocks) := by
        by_cases hlt' : blk + 1 < nBlocks
        · simp only [hlt', decide_true, bne_iff_ne, ne_eq]
          intro h; have h1 := congrArg BitVec.toNat h
          have hmul : 2 * wLen * (blk + 1) < 2 * wLen * nBlocks :=
            Nat.mul_lt_mul_of_pos_left hlt' (by omega)
          simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
        · have heq : blk + 1 = nBlocks := by omega
          rw [show decide (blk + 1 < nBlocks) = false from decide_eq_false hlt', heq, hProd,
            show polyABase + BitVec.ofNat 32 (4 * 128) = vecBufBase by decide, bne_self_eq_false]
      let nextPc :=
        BitVec.ofNat 32 (if blk + 1 < nBlocks then 0x48c + cfg.subrOff else 0x4dc + cfg.subrOff)
      let cT1 : BioCoreState :=
        { cJ with
          pc := BitVec.ofNat 32 (0x4d8 + cfg.subrOff),
                                          regs :=
                { cJ.regs with X10 := polyABase +
                                            BitVec.ofNat 32 (4 * (2 * wLen * (blk + 1))) } }
      let cT2 : BioCoreState := { cT1 with pc := nextPc }
      have hBTEv : evalBioBlockSafe cfg.cid spInit.toNat (inttGsBlkTailOps cfg.subrOff) cJ shJ =
        some (cT2, shJ) :=
        evalBioBlockSafe_cons (c₁ := cT1) (hpcJ (by omega)) (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpcJ (by omega), bioGetReg_x11, hx11J', show (0 : Int64).toBitVec.setWidth 32 =
            0#32 from rfl,
            BitVec.add_zero, bioSetReg_x10,
              hShift 0x4d4 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cT1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cT2) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x10, bioGetReg_x6,
            show cT1.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (2 * wLen * (blk + 1))) from rfl,
            show cT1.regs.X6 = vecBufBase from hx6J, hBneBlk,
            show cT1.pc = BitVec.ofNat 32 (0x4d8 + cfg.subrOff) from rfl]
          by_cases hlt' : blk + 1 < nBlocks
          · have hBack : (BitVec.ofNat 32 (0x4d8 + cfg.subrOff) +
              (-76 : Int64).toBitVec.setWidth 32) &&&
                ~~~1#32 = BitVec.ofNat 32 (0x48c + cfg.subrOff) :=
              bv32_shift_pc_sub 0x4d8 cfg.subrOff 76 (by omega) (by decide) hse (by decide)
                (by omega)
            simp only [cT2, nextPc, hlt', decide_true, ↓reduceIte, hBack]
          · simp only [cT2, nextPc, hlt', decide_false, Bool.false_eq_true, ↓reduceIte,
              hShift 0x4d8 4 (by omega) (by omega) (by decide) (by decide)])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨hBT, _, _, _⟩ :=
        coreIoExec_bioBlock hok (inttGsBlkTailOps cfg.subrOff) (c₀ := cJ) (sh₀ := shJ) hntJ hnpJ
          himJ hChkBT hBTEv
      have hBlkSeq := coreIoExec_seq (coreIoExec_seq hBH hJExec) hBT
      cases r with
      | zero =>
        have hEqN : blk + 1 = nBlocks := by omega
        have hx4Fin : cT2.regs.X4 = cfg.roBase +
          BitVec.ofNat 32 (48 + 2 * (zStart + 1 - nBlocks) - 2) := by
          have : zStart - blk = zStart + 1 - nBlocks := by omega
          exact hx4J.trans (by change x4Next = _; dsimp only [x4Next]; rw [this])
        refine ⟨cT2, shJ, _, _, (fun clks hcl => by
            have h := hBlkSeq clks hcl; rw [List.append_nil, List.append_nil] at h; exact h),
          by simp [cT2, nextPc, show ¬ (blk + 1 < nBlocks) by omega], hntJ, hnpJ,
          hx1J.trans hx1B, hx2J, hx3J, hx4Fin, hx5J, hx8J, hx9J, hx26J, himJ, hSpJ,
          by rw [hpaJ']; rfl, hvbJ⟩
      | succ r' =>
        have hlt1 : blk + 1 < nBlocks := by omega
        have hx4Next : cT2.regs.X4 = cfg.roBase +
          BitVec.ofNat 32 (48 + 2 * (zStart - (blk + 1))) := by
          have : 48 + 2 * (zStart - blk) - 2 = 48 + 2 * (zStart - (blk + 1)) := by omega
          exact hx4J.trans (by change x4Next = _; dsimp only [x4Next]; rw [this])
        obtain ⟨cE, shE, _, _, hRest, hpcE, hntE, hnpE, hx1E, hx2E, hx3E, hx4E, hx5E, hx8E, hx9E,
          hx26E, himE, hSpE, hpaE, hvbE⟩ :=
          ih (blk + 1) (by omega) (by omega) cT2 shJ _ hlt1 (by simp [cT2, nextPc, hlt1])
            hntJ hnpJ (hx1J.trans hx1B) hx2J hx3J hx4Next hx5J hx6J hx8J hx9J rfl hx26J himJ
            (by rw [inttGsBlockSpec_length, hpaBL]) hpaJ' hvbJ
        have hSeq := coreIoExec_seq hBlkSeq hRest
        refine ⟨cE, shE, _, _, (fun clks hcl => by
            have h := hSeq clks hcl; simp only [List.append_nil] at h; exact h),
          hpcE, hntE, hnpE, hx1E, hx2E, hx3E, hx4E, hx5E, hx8E, hx9E, hx26E, himE,
          fun so hso hs4 => (hSpE so hso hs4).trans (hSpJ so hso hs4), ?_, hvbE⟩
        rw [hpaE]; conv => rhs; rw [List.range'_succ, List.foldl_cons]
  obtain ⟨cE, shE, _, _, hBExec, hpcE, hntE, hnpE, hx1E, hx2E, hx3E, hx4E, hx5E, hx8E, hx9E,
    hx26E, himE, hSpE, hpaE, hvbE⟩ :=
    hBlks 0 (by omega) cH2 sh₀ curPA (by omega) rfl hnt hnp rfl hx2 hx3 (by simpa using hx4) hx5 rfl
      hx8 hx9 (by simp [cH2]) hx26 him hpaL hpa hvb
  have hSeq := coreIoExec_seq hH hBExec
  refine ⟨cE, shE, _, _,
    (fun clks hcl => by have h := hSeq clks hcl; rw [List.append_nil] at h; exact h),
    hpcE, hntE, hnpE, hx1E, hx2E, hx3E, hx4E, hx5E, hx8E, hx9E, hx26E, himE, hSpE, ?_, hvbE⟩
  rw [hpaE]; unfold inttGsLayerSpec; rw [Nat.sub_zero, ← List.range_eq_range']

/-- Exact `1/8`-poly mid-reduce loop `.L_i1_mid8` (`0x4f4..0x524`, 8 blocks × 2 words). -/
theorem intt_mid8_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (b : Nat) (hb : b ≤ 8) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {curPA vecBuf : List (BitVec 32)} (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x4f4 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = cfg.roBase + 62#32) (hx5 : c₀.regs.X5 = 32#32)
    (hx6 : c₀.regs.X6 = 0#32) (hx9 : c₀.regs.X9 = mlkemQInv32Bv)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (64 * b))
    (hx11 : c₀.regs.X11 = 0x0013afb8#32) (hx12 : c₀.regs.X12 = vecBufBase)
    (hx26 : c₀.gpioMask = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : curPA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkB : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttMid8BodyOps cfg.subrOff) = true)
    (hChkS : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttMid8SkipOps cfg.subrOff) =
      true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks, clks.length = nSteps → CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      (b < 8 → c₁.pc = BitVec.ofNat 32 (0x528 + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = cfg.roBase + 62#32 ∧ c₁.regs.X5 = 32#32 ∧ c₁.regs.X9 = mlkemQInv32Bv ∧
      c₁.gpioMask = mlkemMask16Bv ∧ ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid sh₁ polyABase 128 =
        (List.range' b (8 - b)).foldl (fun pa i =>
          let pa1 := pa.set (16 * i) (bvSwarPl (pa.getD (16 * i) 0#32) 0x0013afb8#32)
          pa1.set (16 * i + 1) (bvSwarPl (pa1.getD (16 * i + 1) 0#32) 0x0013afb8#32)) curPA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x540 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  -- Single word step helper at 0x4f4..0x51c (par = 0 -> loop back to 0x4f4; par = 1 -> exit to
  -- 0x520)
  have hWord1 : ∀ (idx : Nat) (hidx : idx < 128) (par : BitVec 32) (hpar : par = 0#32 ∨ par = 1#32)
      (cW : BioCoreState) (shW : BioSharedState) (paW : List (BitVec 32)),
      cW.pc = BitVec.ofNat 32 (0x4f4 + cfg.subrOff) → cW.trapped = false → cW.pendingWb = none →
      cW.regs.X2 = spInit → cW.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cW.regs.X6 = par → cW.regs.X10 = polyABase + BitVec.ofNat 32 (4 * idx) →
      cW.regs.X11 = 0x0013afb8#32 → cW.gpioMask = mlkemMask16Bv →
      ImemMatchesImage (shW.imems.get cfg.cid) cfg.img →
      readBioWords cfg.cid shW polyABase 128 = paW → readBioWords cfg.cid shW vecBufBase 128 =
        vecBuf →
      let out := bvSwarPl (paW.getD idx 0#32) 0x0013afb8#32
      let sh' := bioWriteWord32 cfg.cid shW (polyABase + BitVec.ofNat 32 (4 * idx)) out
      ∃ c' : BioCoreState,
        (∀ clks, clks.length = 13 → CoreIoExec cfg.cid cW shW clks c' sh' []
          ((inttMid8BodyOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1))) ∧
        c'.pc = BitVec.ofNat 32 (if par = 0#32 then 0x4f4 + cfg.subrOff else 0x520 + cfg.subrOff) ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.regs.X1 = cW.regs.X1 ∧ c'.regs.X2 = spInit ∧ c'.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        c'.regs.X4 = cW.regs.X4 ∧ c'.regs.X5 = cW.regs.X5 ∧
        c'.regs.X6 = (if par = 0#32 then 1#32 else 0#32) ∧ c'.regs.X9 = cW.regs.X9 ∧
        c'.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
        c'.regs.X11 = 0x0013afb8#32 ∧ c'.regs.X12 = cW.regs.X12 ∧ c'.gpioMask = mlkemMask16Bv ∧
        ImemMatchesImage (sh'.imems.get cfg.cid) cfg.img ∧
        (∀ so, so < 64 → so % 4 = 0 →
          bioReadWord32 cfg.cid sh' (spInit + BitVec.ofNat 32 so) =
            bioReadWord32 cfg.cid shW (spInit + BitVec.ofNat 32 so)) ∧
        readBioWords cfg.cid sh' polyABase 128 = paW.set idx out ∧
        readBioWords cfg.cid sh' vecBufBase 128 = vecBuf := by
    intro idx hidx par hpar cW shW paW hpcW hntW hnpW hx2W hx3W hx6W hx10W hx11W hx26W himW hpaW
      hvbW
    obtain ⟨zOne, hzOne⟩ : ∃ x : BitVec 32, (0x0013afb8#32 : BitVec 32) = x := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ x, paW.getD idx 0#32 = x := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ x, w >>> 16 = x := ⟨_, rfl⟩
    obtain ⟨lo, hlo⟩ : ∃ x, w &&& mlkemMask16Bv = x := ⟨_, rfl⟩
    obtain ⟨hiZ, hhiZ⟩ : ∃ x, hi * zOne = x := ⟨_, rfl⟩
    obtain ⟨loZ, hloZ⟩ : ∃ x, lo * zOne = x := ⟨_, rfl⟩
    obtain ⟨hiP, hhiP⟩ : ∃ x, bvPlantardU hi zOne = x := ⟨_, rfl⟩
    obtain ⟨loP, hloP⟩ : ∃ x, bvPlantardU lo zOne = x := ⟨_, rfl⟩
    obtain ⟨hiS, hhiS⟩ : ∃ x, hiP <<< 16 = x := ⟨_, rfl⟩
    obtain ⟨out, hout⟩ : ∃ x, hiS ||| loP = x := ⟨_, rfl⟩
    have hPlHi : ((hiZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      hiP := by
      rw [← hhiZ, ← hhiP]; rfl
    have hPlLo : ((loZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      loP := by
      rw [← hloZ, ← hloP]; rfl
    have hOutEq : out = bvSwarPl (paW.getD idx 0#32) 0x0013afb8#32 := by
      rw [← hout, ← hhiS, ← hhiP, ← hloP, ← hhi, ← hlo, ← hw, ← hzOne]; rfl
    have hReadW : bioReadWord32 cfg.cid shW
        (polyABase + BitVec.ofNat 32 (4 * idx) + (0 : Int64).toBitVec.setWidth 32) = w :=
      (polyA_readWord (base := idx) 0 (by omega) hpaW).trans hw
    have hPAAddr : (polyABase + BitVec.ofNat 32 (4 * idx)).toNat = 0xc00 + 4 * idx := by
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hAdd4 : polyABase + BitVec.ofNat 32 (4 * idx) + 4#32 = polyABase +
      BitVec.ofNat 32 (4 * (idx + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    let par' : BitVec 32 := if par = 0#32 then 1#32 else 0#32
    have hXor : par ^^^ 1#32 = par' := by rcases hpar with rfl | rfl <;> decide
    let shLoc := bioWriteWord32 cfg.cid shW (polyABase + BitVec.ofNat 32 (4 * idx)) out
    let nextPc := BitVec.ofNat 32 (if par = 0#32 then 0x4f4 + cfg.subrOff else 0x520 + cfg.subrOff)
    let x100 := polyABase + BitVec.ofNat 32 (4 * idx)
    let x101 := polyABase + BitVec.ofNat 32 (4 * (idx + 1))
    let mkM (pcO : Nat) (r6 r10 r13 r14 r15 : BitVec 32) : BioCoreState :=
      { cW with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                regs := { cW.regs with X6 := r6, X10 := r10, X13 := r13, X14 := r14, X15 := r15 } }
    let c1  := mkM 0x4f8 par x100 w cW.regs.X14 cW.regs.X15
    let c2  := mkM 0x4fc par x100 w hi cW.regs.X15
    let c3  := mkM 0x500 par x100 w hi lo
    let c4  := mkM 0x504 par x100 w hiZ lo
    let c5  := mkM 0x508 par x100 w hiZ loZ
    let c6  := mkM 0x50c par x100 w hiP loZ
    let c7  := mkM 0x510 par x100 w hiP loP
    let c8  := mkM 0x512 par x100 w hiS loP
    let c9  := mkM 0x514 par x100 w out loP
    let c10 := mkM 0x516 par x100 w out loP
    let c11 := mkM 0x518 par x101 w out loP
    let c12 := mkM 0x51c par' x101 w out loP
    let c' : BioCoreState := { c12 with pc := nextPc }
    have hEv : evalBioBlockSafe cfg.cid spInit.toNat (inttMid8BodyOps cfg.subrOff) cW shW =
      some (c', shLoc) :=
      evalBioBlockSafe_cons (c₁ := c1) hpcW (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpcW, bioGetReg_x10, hx10W, hReadW, bioSetReg_x13,
          hShift 0x4f4 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c1, mkM, x100, BioRegs.set]; rw [hx6W, hx10W]) <|
      evalBioBlockSafe_cons (c₁ := c2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, show c1.regs.X13 = w from rfl, ite_eq_left (by omega : 16 < 32), hhi,
          bioSetReg_x14, show c1.pc = BitVec.ofNat 32 (0x4f8 + cfg.subrOff) from rfl,
          hShift 0x4f8 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c1, c2, mkM, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x26, show c2.regs.X13 = w from rfl,
          show c2.gpioMask = mlkemMask16Bv from hx26W, hlo, bioSetReg_x15,
          show c2.pc = BitVec.ofNat 32 (0x4fc + cfg.subrOff) from rfl,
          hShift 0x4fc 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c2, c3, mkM, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c4) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x14, bioGetReg_x11, show c3.regs.X14 = hi from rfl,
          show c3.regs.X11 = zOne from hx11W.trans hzOne, hhiZ, bioSetReg_x14,
          show c3.pc = BitVec.ofNat 32 (0x500 + cfg.subrOff) from rfl,
          hShift 0x500 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c3, c4, mkM, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c5) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x15, bioGetReg_x11, show c4.regs.X15 = lo from rfl,
          show c4.regs.X11 = zOne from hx11W.trans hzOne, hloZ, bioSetReg_x15,
          show c4.pc = BitVec.ofNat 32 (0x504 + cfg.subrOff) from rfl,
          hShift 0x504 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c4, c5, mkM, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c6) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x14, bioGetReg_x3, show c5.regs.X14 = hiZ from rfl,
          show c5.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3W, hPlHi, bioSetReg_x14,
          show c5.pc = BitVec.ofNat 32 (0x508 + cfg.subrOff) from rfl,
          hShift 0x508 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c5, c6, mkM, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c7) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x15, bioGetReg_x3, show c6.regs.X15 = loZ from rfl,
          show c6.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3W, hPlLo, bioSetReg_x15,
          show c6.pc = BitVec.ofNat 32 (0x50c + cfg.subrOff) from rfl,
          hShift 0x50c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c6, c7, mkM, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c8) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x14, show c7.regs.X14 = hiP from rfl, ite_eq_left (by omega : 16 < 32), hhiS,
          bioSetReg_x14, show c7.pc = BitVec.ofNat 32 (0x510 + cfg.subrOff) from rfl,
          hShift 0x510 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c7, c8, mkM, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c9) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x14, bioGetReg_x15, show c8.regs.X14 = hiS from rfl, show c8.regs.X15 =
          loP from rfl,
          hout, bioSetReg_x14, show c8.pc = BitVec.ofNat 32 (0x512 + cfg.subrOff) from rfl,
          hShift 0x512 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c8, c9, mkM, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c10) (sh₁ := shLoc) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x14, show c9.regs.X10 = x100 from rfl, show c9.regs.X14 =
          out from rfl,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          ite_eq_left (by rw [hPAAddr]; simp [spInit]; omega), ite_eq_left (by rw [hPAAddr]; omega),
          show c9.pc = BitVec.ofNat 32 (0x514 + cfg.subrOff) from rfl,
          hShift 0x514 2 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := c11) (sh₁ := shLoc) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show c10.regs.X10 = x100 from rfl,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hAdd4, bioSetReg_x10,
          show c10.pc = BitVec.ofNat 32 (0x516 + cfg.subrOff) from rfl,
          hShift 0x516 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c10, c11, mkM, x101, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c12) (sh₁ := shLoc) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x6, show c11.regs.X6 = par from rfl,
          show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl, hXor, bioSetReg_x6,
          show c11.pc = BitVec.ofNat 32 (0x518 + cfg.subrOff) from rfl,
          hShift 0x518 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c11, c12, mkM, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c') (sh₁ := shLoc) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x6, bioGetReg_x0, show c12.regs.X6 = par' from rfl,
          show c12.pc = BitVec.ofNat 32 (0x51c + cfg.subrOff) from rfl]
        rcases hpar with rfl | rfl
        · have hBack : (BitVec.ofNat 32 (0x51c + cfg.subrOff) +
            (-40 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x4f4 + cfg.subrOff) :=
            bv32_shift_pc_sub 0x51c cfg.subrOff 40 (by omega) (by decide) hse (by decide) (by omega)
          simp only [c', nextPc, par', show (1#32 != 0#32) = true by decide, ↓reduceIte, hBack]
        · simp only [c', nextPc, par', show (1#32 = 0#32) = False by decide, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte,
              hShift 0x51c 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hW, _, _, him'⟩ :=
      coreIoExec_bioBlock hok (inttMid8BodyOps cfg.subrOff) (c₀ := cW) (sh₀ := shW) hntW hnpW himW
        hChkB hEv
    have ⟨hpa', hvb', hSp'⟩ :=
      polyA_writeWord_frame (sh := shW) (base := idx) 0 out (by omega) hpaW hvbW
    have hShEq : shLoc = bioWriteWord32 cfg.cid shW (polyABase + BitVec.ofNat 32 (4 * idx))
        (bvSwarPl (paW.getD idx 0#32) 0x0013afb8#32) := by
      dsimp only [shLoc]; rw [hOutEq]
    rw [hShEq] at hW him'
    exact ⟨c', hW, rfl, hntW, hnpW, rfl, hx2W, hx3W, rfl, rfl, rfl, rfl, rfl, hx11W, rfl, hx26W,
      him', fun so hso hs4 => by rw [← hShEq]; simpa [shLoc] using hSp' so hso hs4,
      by rw [← hShEq, ← hOutEq]; simpa [shLoc] using hpa',
      by rw [← hShEq]; simpa [shLoc] using hvb'⟩
  induction hrem : 8 - b generalizing b c₀ sh₀ curPA with
  | zero =>
    have hbEq : b = 8 := by omega
    subst hbEq
    exact ⟨c₀, sh₀, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hnt, hnp, rfl, hx2, hx3, hx4, hx5, hx9, hx26, him,
      fun _ _ _ => rfl, hpa, hvb⟩
  | succ r ih =>
    have hbLt : b < 8 := by omega
    let outA := bvSwarPl (curPA.getD (16 * b) 0#32) 0x0013afb8#32
    let shA := bioWriteWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * (16 * b))) outA
    let pa1 := curPA.set (16 * b) outA
    let outB := bvSwarPl (pa1.getD (16 * b + 1) 0#32) 0x0013afb8#32
    let shB := bioWriteWord32 cfg.cid shA (polyABase + BitVec.ofNat 32 (4 * (16 * b + 1))) outB
    obtain ⟨cA, hA, hpcA, hntA, hnpA, hx1A, hx2A, hx3A, hx4A, hx5A, hx6A, hx9A, hx10A, hx11A, hx12A,
      hx26A, himA, hSpA, hpaA, hvbA⟩ :=
      hWord1 (16 * b) (by omega) 0#32 (.inl rfl) c₀ sh₀ curPA hpc hnt hnp hx2 hx3 hx6
        (by rw [show 4 * (16 * b) = 64 * b by omega]; exact hx10) hx11 hx26 him hpa hvb
    obtain ⟨cB, hB, hpcB, hntB, hnpB, hx1B, hx2B, hx3B, hx4B, hx5B, hx6B, hx9B, hx10B, hx11B, hx12B,
      hx26B, himB, hSpB, hpaB, hvbB⟩ :=
      hWord1 (16 * b +
        1) (by omega) 1#32 (.inr rfl) cA shA pa1 (by simpa using hpcA) hntA hnpA hx2A hx3A
        (by simpa using hx6A) hx10A hx11A hx26A himA hpaA hvbA
    have hAdd56 : polyABase + BitVec.ofNat 32 (4 * (16 * b + 1 + 1)) + 56#32 =
        polyABase + BitVec.ofNat 32 (64 * (b + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBne : (polyABase + BitVec.ofNat 32 (64 * (b + 1)) != vecBufBase) =
      decide (b + 1 < 8) := by
      by_cases hlt : b + 1 < 8
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have hb7 : b = 7 := by omega
        subst hb7; decide
    let nextPc := BitVec.ofNat 32 (if b + 1 < 8 then 0x4f4 + cfg.subrOff else 0x528 + cfg.subrOff)
    let cS1 : BioCoreState :=
      { cB with pc := BitVec.ofNat 32 (0x524 + cfg.subrOff),
                                        regs :=
                { cB.regs with X10 := polyABase +
                                          BitVec.ofNat 32 (64 * (b + 1)) } }
    let cS2 : BioCoreState := { cS1 with pc := nextPc }
    have hpc520 : cB.pc = BitVec.ofNat 32 (0x520 + cfg.subrOff) := by
      simpa [show (1#32 = 0#32) = False by decide] using hpcB
    have hSkipEv : evalBioBlockSafe cfg.cid spInit.toNat (inttMid8SkipOps cfg.subrOff) cB shB =
      some (cS2, shB) :=
      evalBioBlockSafe_cons (c₁ := cS1) hpc520 (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc520, bioGetReg_x10, hx10B, show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl,
          hAdd56, bioSetReg_x10, hShift 0x520 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cS1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cS2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x12,
          show cS1.regs.X10 = polyABase + BitVec.ofNat 32 (64 * (b + 1)) from rfl,
          show cS1.regs.X12 = vecBufBase from hx12B.trans (hx12A.trans hx12), hBne,
          show cS1.pc = BitVec.ofNat 32 (0x524 + cfg.subrOff) from rfl]
        by_cases hlt : b + 1 < 8
        · have hBack : (BitVec.ofNat 32 (0x524 + cfg.subrOff) +
            (-48 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x4f4 + cfg.subrOff) :=
            bv32_shift_pc_sub 0x524 cfg.subrOff 48 (by omega) (by decide) hse (by decide) (by omega)
          simp only [cS2, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [cS2, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x524 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hSkip, _, _, _⟩ :=
      coreIoExec_bioBlock hok (inttMid8SkipOps cfg.subrOff) (c₀ := cB) (sh₀ := shB) hntB hnpB himB
        hChkS hSkipEv
    have hBlk := coreIoExec_seq (coreIoExec_seq hA hB) hSkip
    cases r with
    | zero =>
      have hb7 : b = 7 := by omega
      subst hb7
      refine ⟨cS2, shB, _, _, (fun clks hcl => by
          have h := hBlk clks hcl; rw [List.append_nil, List.append_nil] at h; exact h),
        fun _ => by simp [cS2, nextPc], hntB, hnpB, hx1B.trans hx1A, hx2B, hx3B,
        hx4B.trans (hx4A.trans hx4), hx5B.trans (hx5A.trans hx5), hx9B.trans (hx9A.trans hx9),
        hx26B, himB, fun so hso hs4 => (hSpB so hso hs4).trans (hSpA so hso hs4), hpaB, hvbB⟩
    | succ r' =>
      have hb1Lt : b + 1 < 8 := by omega
      obtain ⟨c₁, sh₁, _, _, hRest, hpc1, hnt1, hnp1, hx11', hx21, hx31, hx41, hx51, hx91, hx261,
        him1, hSp1, hpa1, hvb1⟩ :=
        ih (b +
          1) (by omega) (c₀ := cS2) (sh₀ := shB) (by simp [cS2, nextPc, hb1Lt]) hntB hnpB hx2B hx3B
          (hx4B.trans (hx4A.trans hx4)) (hx5B.trans (hx5A.trans hx5))
          (by simpa [cS2, cS1, show (1#32 = 0#32) = False by decide] using hx6B)
          (hx9B.trans (hx9A.trans hx9)) rfl hx11B (hx12B.trans (hx12A.trans hx12)) hx26B himB
          (by simp [pa1, hpaL]) hpaB hvbB (by omega)
      have hSeq := coreIoExec_seq hBlk hRest
      refine ⟨c₁, sh₁, _, _, (fun clks hcl => by
          have h := hSeq clks hcl; simp only [List.append_nil] at h; exact h),
        fun _ => hpc1 hb1Lt, hnt1, hnp1, hx11'.trans (hx1B.trans hx1A), hx21, hx31, hx41, hx51,
          hx91,
        hx261, him1, fun so hso hs4 =>
          (hSp1 so hso hs4).trans ((hSpB so hso hs4).trans (hSpA so hso hs4)),
        ?_, hvb1⟩
      rw [hpa1]; conv => rhs; rw [List.range'_succ, List.foldl_cons]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
