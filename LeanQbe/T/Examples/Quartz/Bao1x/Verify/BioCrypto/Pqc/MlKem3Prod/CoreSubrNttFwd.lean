/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreSubrCbdDecomp
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core Forward Radix-8 `3+3+1` NTT Subroutines (`MlKem3Prod.CoreSubrNttFwd`)

Complete unified pure `CoreIoExec` proofs (ZERO FIFO IO!) over `BioIsa.stepCore` for BOTH
Core 1 (`c1Cfg`) and Core 2 (`c2Cfg`):

1. **`.L_swar_pl` (`0x1dc..0x1fa + subrOff → ra`):** 9 pure ops computing `x8 := bvSwarPl x9 x27`.
2. **`.L_radix8_ct` (`0x1fc..0x2e6 + subrOff → ra`):** 3 Cooley-Tukey layers calling `.L_swar_pl`
   12 times on 8 packed SWAR words `(x12, x13, x14, x15, x5, x6, x7, x26)`.
3. **`.L_ntt_poly_a` (`0x2e8..0x436 + subrOff → ra`):** pre-bias `+ QQ7` (`0x5b075b07#32`),
   Pass 1 (`L0..L2`, 16 radix-8 calls), Pass 2 (`L3..L5`, 8 × 2 radix-8 calls), Pass 3 (`L6`,
   64 inline SWAR butterflies), restoring `(x1, x4, x8, x9)` and preserving `sp[0]`, `sp[8]`,
   `VEC_BUF`, and `ImemMatchesImage`.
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

/-! ## 0. Functional Specifications of Forward Radix-8 `3+3+1` NTT -/

/-- Plantard multiplier for twiddle index `idx`: `ZETAS_UP[idx] * QINV32_POS`. -/
def nttZu (idx : Nat) : BitVec 32 :=
  (roZetaUp idx).zeroExtend 32 * mlkemQInv32Bv

/-- Single SWAR Cooley-Tukey butterfly `(a, b) ↦ (a + bvSwarPl b zu, a - bvSwarPl b zu)`. -/
def swarCt (a b zu : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t := bvSwarPl b zu
  (a + t, a - t)

/-- 8-word SWAR tuple manipulated by `.L_radix8_ct` in registers
`(x12, x13, x14, x15, x5, x6, x7, x26)`. -/
structure Ntt8 where
  v0 : BitVec 32
  v1 : BitVec 32
  v2 : BitVec 32
  v3 : BitVec 32
  v4 : BitVec 32
  v5 : BitVec 32
  v6 : BitVec 32
  v7 : BitVec 32

/-- Exact 3-layer SWAR Radix-8 Cooley-Tukey butterfly spec matching `.L_radix8_ct`. -/
def radix8CtSpec (z0 z1a z1b z2a z2b z2c z2d : BitVec 32) (x : Ntt8) : Ntt8 :=
  -- Layer 0 (stride 4)
  let (a0, a4) := swarCt x.v0 x.v4 z0
  let (a1, a5) := swarCt x.v1 x.v5 z0
  let (a2, a6) := swarCt x.v2 x.v6 z0
  let (a3, a7) := swarCt x.v3 x.v7 z0
  -- Layer 1 (stride 2)
  let (b0, b2) := swarCt a0 a2 z1a
  let (b1, b3) := swarCt a1 a3 z1a
  let (b4, b6) := swarCt a4 a6 z1b
  let (b5, b7) := swarCt a5 a7 z1b
  -- Layer 2 (stride 1)
  let (c0, c1) := swarCt b0 b1 z2a
  let (c2, c3) := swarCt b2 b3 z2b
  let (c4, c5) := swarCt b4 b5 z2c
  let (c6, c7) := swarCt b6 b7 z2d
  ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩

/-- Update 8 words at `base + s*0, ..., base + s*7` in a 128-word list. -/
def applyRadix8At (polyA : List (BitVec 32)) (base stride : Nat)
    (z0 z1a z1b z2a z2b z2c z2d : BitVec 32) : List (BitVec 32) :=
  let g (i : Nat) := polyA.getD (base + stride * i) 0#32
  let r := radix8CtSpec z0 z1a z1b z2a z2b z2c z2d
    ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7⟩
  (((((((polyA.set base r.v0).set (base + stride) r.v1).set (base + 2 * stride) r.v2).set
    (base + 3 * stride) r.v3).set (base + 4 * stride) r.v4).set (base + 5 * stride) r.v5).set
    (base + 6 * stride) r.v6).set (base + 7 * stride) r.v7

theorem applyRadix8At_length (polyA : List (BitVec 32)) (base stride : Nat)
    (z0 z1a z1b z2a z2b z2c z2d : BitVec 32) :
    (applyRadix8At polyA base stride z0 z1a z1b z2a z2b z2c z2d).length = polyA.length := by
  simp [applyRadix8At]

/-- Pre-bias loop (`+ 0x5b075b07#32` on first 64 words of `POLY_A`). -/
def nttPrebiasSpec (polyA : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 64).foldl (fun pa j => pa.set j (pa.getD j 0#32 + 0x5b075b07#32)) polyA

/-- Pass 1 (`L0..L2`, 16 radix-8 blocks at stride 16). -/
def nttPass1Spec (polyA : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 16).foldl (fun pa j =>
    applyRadix8At pa j 16 (nttZu 1) (nttZu 2) (nttZu 3) (nttZu 4) (nttZu 5) (nttZu 6) (nttZu 7))
    polyA

/-- Pass 2 (`L3..L5`, 8 outer blocks × 2 inner iterations at stride 2). -/
def nttPass2Spec (polyA : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 8).foldl (fun pa b =>
    let z0 := nttZu (8 + b)
    let z1a := nttZu (16 + 2 * b); let z1b := nttZu (17 + 2 * b)
    let z2a := nttZu (32 + 4 * b); let z2b := nttZu (33 + 4 * b)
    let z2c := nttZu (34 + 4 * b); let z2d := nttZu (35 + 4 * b)
    let pa1 := applyRadix8At pa (16 * b) 2 z0 z1a z1b z2a z2b z2c z2d
    applyRadix8At pa1 (16 * b + 1) 2 z0 z1a z1b z2a z2b z2c z2d) polyA

/-- Pass 3 (`L6`, 64 SWAR butterflies at stride 1). -/
def nttPass3Spec (polyA : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 64).foldl (fun pa j =>
    let a := pa.getD (2 * j) 0#32
    let b := pa.getD (2 * j + 1) 0#32
    let (a', b') := swarCt a b (nttZu (64 + j))
    (pa.set (2 * j) a').set (2 * j + 1) b') polyA

/-- Complete bit-exact functional specification of `.L_ntt_poly_a`. -/
def fwNttPolyA (polyA : List (BitVec 32)) : List (BitVec 32) :=
  nttPass3Spec (nttPass2Spec (nttPass1Spec (nttPrebiasSpec polyA)))

theorem fwNttPolyA_length (polyA : List (BitVec 32)) :
    (fwNttPolyA polyA).length = polyA.length := by
  have hfold : ∀ {α : Type} (l : List α) (f : List (BitVec 32) → α → List (BitVec 32))
      (hf : ∀ pa x, (f pa x).length = pa.length) (init : List (BitVec 32)),
      (l.foldl f init).length = init.length := by
    intro α l f hf init
    induction l generalizing init with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons, ih, hf]
  unfold fwNttPolyA nttPass3Spec nttPass2Spec nttPass1Spec nttPrebiasSpec
  rw [hfold _ _ (fun pa _ => by simp),
    hfold _ _ (fun pa _ => by simp [applyRadix8At_length]),
    hfold _ _ (fun pa _ => applyRadix8At_length ..),
    hfold _ _ (fun pa _ => by simp)]

/-! ## 1. `.L_swar_pl` (`0x1dc..0x1fa + subrOff → ra`, 9 Pure Ops) -/

def swarPlOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x1dc + off, .SRLI .x8 .x9 16, 4),
   (0x1e0 + off, .AND .x9 .x9 .x11, 4),
   (0x1e4 + off, .MUL .x8 .x8 .x27, 4),
   (0x1e8 + off, .MUL .x9 .x9 .x27, 4),
   (0x1ec + off, .MULHU .x8 .x8 .x3, 4),
   (0x1f0 + off, .MULHU .x9 .x9 .x3, 4),
   (0x1f4 + off, .SLLI .x8 .x8 16, 4),
   (0x1f8 + off, .OR .x8 .x8 .x9, 2),
   (0x1fa + off, .JALR .x0 .x1 (.int64 0), 2)]

/-- Exact 9-step pure `CoreIoExec` for `.L_swar_pl`: sets `x8 := bvSwarPl x9 x27`,
`x9 := bvPlantardU (x9 &&& mask16) x27`, and returns to `ra` preserving all other registers & SRAM.
-/
theorem swar_pl_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x1dc + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx11 : c₀.regs.X11 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (swarPlOps cfg.subrOff) = true) :
    let w := c₀.regs.X9
    let zu := c₀.eventMask
    let c₁ : BioCoreState :=
      { c₀ with pc := c₀.regs.X1 &&& ~~~1#32,
                regs := { c₀.regs with X8 := bvSwarPl w zu,
                                       X9 := bvPlantardU (w &&& mlkemMask16Bv) zu } }
    ∀ clks : List (BitVec 30), clks.length = 9 →
      CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₀ []
        ((swarPlOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1)) := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x220 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  let w := c₀.regs.X9
  let zu := c₀.eventMask
  obtain ⟨hi, hhi⟩ : ∃ x : BitVec 32, w >>> 16 = x := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ x : BitVec 32, w &&& mlkemMask16Bv = x := ⟨_, rfl⟩
  obtain ⟨hiZ, hhiZ⟩ : ∃ x : BitVec 32, hi * zu = x := ⟨_, rfl⟩
  obtain ⟨loZ, hloZ⟩ : ∃ x : BitVec 32, lo * zu = x := ⟨_, rfl⟩
  obtain ⟨hiP, hhiP⟩ : ∃ x : BitVec 32, bvPlantardU hi zu = x := ⟨_, rfl⟩
  obtain ⟨loP, hloP⟩ : ∃ x : BitVec 32, bvPlantardU lo zu = x := ⟨_, rfl⟩
  obtain ⟨hiS, hhiS⟩ : ∃ x : BitVec 32, hiP <<< 16 = x := ⟨_, rfl⟩
  obtain ⟨out, hout⟩ : ∃ x : BitVec 32, hiS ||| loP = x := ⟨_, rfl⟩
  have hPlHi : ((hiZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
    hiP := by
    rw [← hhiZ, ← hhiP]; rfl
  have hPlLo : ((loZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
    loP := by
    rw [← hloZ, ← hloP]; rfl
  have hOutEq : out = bvSwarPl w zu := by
    rw [← hout, ← hhiS, ← hhiP, ← hloP, ← hhi, ← hlo]; rfl
  let mkS (pcO : Nat) (r8 r9 : BitVec 32) : BioCoreState :=
    { c₀ with
      pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
      regs := { c₀.regs with X8 := r8, X9 := r9 } }
  let cS1 := mkS 0x1e0 hi w
  let cS2 := mkS 0x1e4 hi lo
  let cS3 := mkS 0x1e8 hiZ lo
  let cS4 := mkS 0x1ec hiZ loZ
  let cS5 := mkS 0x1f0 hiP loZ
  let cS6 := mkS 0x1f4 hiP loP
  let cS7 := mkS 0x1f8 hiS loP
  let cS8 := mkS 0x1fa out loP
  let cFin : BioCoreState := { cS8 with pc := c₀.regs.X1 &&& ~~~1#32 }
  have hEv : evalBioBlockSafe cfg.cid spInit.toNat (swarPlOps cfg.subrOff) c₀ sh₀ =
    some (cFin, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cS1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x9, ite_eq_left (by omega : 16 < 32), hhi, bioSetReg_x8,
        hShift 0x1dc 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS1, mkS, BioRegs.set, w]) <|
    evalBioBlockSafe_cons (c₁ := cS2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x9, bioGetReg_x11, show cS1.regs.X9 = w from rfl,
        show cS1.regs.X11 = mlkemMask16Bv from hx11, hlo, bioSetReg_x9,
        show cS1.pc = BitVec.ofNat 32 (0x1e0 + cfg.subrOff) from rfl,
        hShift 0x1e0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS1, cS2, mkS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, bioGetReg_x27, show cS2.regs.X8 = hi from rfl,
        show cS2.eventMask = zu from rfl, hhiZ, bioSetReg_x8,
        show cS2.pc = BitVec.ofNat 32 (0x1e4 + cfg.subrOff) from rfl,
        hShift 0x1e4 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS2, cS3, mkS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x9, bioGetReg_x27, show cS3.regs.X9 = lo from rfl,
        show cS3.eventMask = zu from rfl, hloZ, bioSetReg_x9,
        show cS3.pc = BitVec.ofNat 32 (0x1e8 + cfg.subrOff) from rfl,
        hShift 0x1e8 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS3, cS4, mkS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, bioGetReg_x3, show cS4.regs.X8 = hiZ from rfl,
        show cS4.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlHi, bioSetReg_x8,
        show cS4.pc = BitVec.ofNat 32 (0x1ec + cfg.subrOff) from rfl,
        hShift 0x1ec 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS4, cS5, mkS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS6) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x9, bioGetReg_x3, show cS5.regs.X9 = loZ from rfl,
        show cS5.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlLo, bioSetReg_x9,
        show cS5.pc = BitVec.ofNat 32 (0x1f0 + cfg.subrOff) from rfl,
        hShift 0x1f0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS5, cS6, mkS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS7) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, show cS6.regs.X8 = hiP from rfl, ite_eq_left (by omega : 16 < 32), hhiS,
        bioSetReg_x8, show cS6.pc = BitVec.ofNat 32 (0x1f4 + cfg.subrOff) from rfl,
        hShift 0x1f4 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS6, cS7, mkS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS8) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, bioGetReg_x9, show cS7.regs.X8 = hiS from rfl,
        show cS7.regs.X9 = loP from rfl, hout, bioSetReg_x8,
        show cS7.pc = BitVec.ofNat 32 (0x1f8 + cfg.subrOff) from rfl,
        hShift 0x1f8 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS7, cS8, mkS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cFin) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x1, show cS8.regs.X1 = c₀.regs.X1 from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, bioSetReg_x0])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hExec, _, _, _⟩ := coreIoExec_bioBlock hok (swarPlOps cfg.subrOff) hnt hnp him hChk hEv
  have hEq : cFin = { c₀ with pc := c₀.regs.X1 &&& ~~~1#32,
                              regs := { c₀.regs with X8 := bvSwarPl w zu,
                                                     X9 := bvPlantardU (w &&&
                                                       mlkemMask16Bv) zu } } := by
    dsimp only [cFin, cS8, mkS]; rw [hOutEq, ← hloP, ← hlo]
  rw [← hEq]
  exact hExec

/-! ## 2. Reusable Pure Building Blocks & `.L_radix8_ct` (`0x1fc..0x2e6 + subrOff`) -/

/-- Exact 3-op zeta load `lhu x27, zOff(x4); lw x8, 48(x2); mul x27, x27, x8` used 7 times in
`.L_radix8_ct` and once per Pass 3 butterfly. -/
theorem load_ntt_zu_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {pcBase zOff zIdx : Nat}
    (hpcB : pcBase < 0x500) (hpcEv : pcBase % 2 = 0) (hzOff : zOff < 16) (hzIdx : zIdx < 128)
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (pcBase + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit)
    (hx4 : c₀.regs.X4 + BitVec.ofNat 32 zOff = cfg.roBase + BitVec.ofNat 32 (48 + 2 * zIdx))
    (hsp48 : bioReadWord32 cfg.cid sh₀ (spInit + 48#32) = mlkemQInv32Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(pcBase + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 (Int64.ofNat zOff)⟩, 4),
       (pcBase + 4 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (pcBase + 8 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true) :
    let c₁ : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (pcBase + 12 + cfg.subrOff),
                regs := { c₀.regs with X8 := mlkemQInv32Bv },
                eventMask := nttZu zIdx }
    ∃ pcs : List (BitVec 32), ∀ clks : List (BitVec 30), clks.length = 3 →
      CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₀ [] pcs := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x520 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  obtain ⟨z16, hz16⟩ : ∃ x : BitVec 16, roZetaUp zIdx = x := ⟨_, rfl⟩
  obtain ⟨qinv, hqinv⟩ : ∃ x : BitVec 32, mlkemQInv32Bv = x := ⟨_, rfl⟩
  obtain ⟨zu, hzu⟩ : ∃ x : BitVec 32, z16.zeroExtend 32 * qinv = x := ⟨_, rfl⟩
  have hZRead : (bioReadHalf cfg.cid sh₀
      (c₀.regs.X4 + (Int64.ofNat zOff).toBitVec.setWidth 32)).zeroExtend 32 =
        z16.zeroExtend 32 := by
    rw [int64_ofNat_sw32 zOff (by omega), hx4, rodata_zeta_eq hok him zIdx hzIdx, hz16]
  have hSpRead : bioReadWord32 cfg.cid sh₀ (spInit + (48 : Int64).toBitVec.setWidth 32) = qinv := by
    rw [show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl, hsp48, hqinv]
  let c1 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff),
                                     eventMask := z16.zeroExtend 32 }
  let c2 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (pcBase + 8 + cfg.subrOff),
                                     regs := { c₀.regs with X8 := qinv },
                                     eventMask := z16.zeroExtend 32 }
  let c3 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (pcBase + 12 + cfg.subrOff),
                                     regs := { c₀.regs with X8 := qinv },
                                     eventMask := zu }
  have hEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(pcBase + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 (Int64.ofNat zOff)⟩, 4),
       (pcBase + 4 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (pcBase + 8 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] c₀ sh₀ = some (c3, sh₀) :=
    evalBioBlockSafe_cons (c₁ := c1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x4, hZRead, bioSetReg_x27,
        hShift pcBase 4 (by omega) (by omega) hpcEv (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := c2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show c1.regs.X2 = spInit from hx2, hSpRead, bioSetReg_x8,
        show c1.pc = BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff) from rfl,
        hShift (pcBase + 4) 4 (by omega) (by omega) (by omega) (by decide)]
      dsimp only [c1, c2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x27, bioGetReg_x8, show c2.eventMask = z16.zeroExtend 32 from rfl,
        show c2.regs.X8 = qinv from rfl, hzu, bioSetReg_x27,
        show c2.pc = BitVec.ofNat 32 (pcBase + 8 + cfg.subrOff) from rfl,
        hShift (pcBase + 8) 4 (by omega) (by omega) (by omega) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hExec, _, _, _⟩ := coreIoExec_bioBlock hok _ hnt hnp him hChk hEv
  have hEq : c3 = { c₀ with pc := BitVec.ofNat 32 (pcBase + 12 + cfg.subrOff),
                            regs := { c₀.regs with X8 := mlkemQInv32Bv },
                            eventMask := nttZu zIdx } := by
    dsimp only [c3, nttZu]; rw [← hqinv, ← hzu, ← hz16, ← hqinv]
  rw [← hEq]
  exact ⟨_, hExec⟩

/-- Generic 1-butterfly helper for `.L_radix8_ct`: executes `c.mv x9, rB; c.jal .L_swar_pl;
sub rB, rA, x8; add rA, rA, x8` (13 pure steps, ZERO IO!), updating `(rA, rB) := swarCt vA vB zu`!
-/
theorem r8_std_bfly_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {pcBase : Nat} {rA rB : Reg}
    (hpcLo : 0x1fc ≤ pcBase) (hpcHi : pcBase < 0x2e0) (hpcEv : pcBase % 2 = 0)
    (hoffLt : cfg.subrOff < 0x100)
    (hrA : rA ∈ ([.x5, .x6, .x7, .x12, .x13, .x14, .x15] : List Reg))
    (hrB : rB ∈ ([.x5, .x6, .x7, .x13, .x14, .x15, .x26] : List Reg))
    (hne : rA ≠ rB)
    (hpc : c₀.pc = BitVec.ofNat 32 (pcBase + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx11 : c₀.regs.X11 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hChkSwar : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (swarPlOps cfg.subrOff) = true)
    (hChkPre : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(pcBase + cfg.subrOff, .ADD .x9 .x0 rB, 2),
       (pcBase + 2 + cfg.subrOff, .JAL .x1 (.int64 (-(Int64.ofNat (pcBase + 2 - 0x1dc)))), 2)] =
         true)
    (hChkPost : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(pcBase + 4 + cfg.subrOff, .SUB rB rA .x8, 4),
       (pcBase + 8 + cfg.subrOff, .ADD rA rA .x8, 4)] = true) :
    let vA := bioGetReg c₀ rA
    let vB := bioGetReg c₀ rB
    let t := bvSwarPl vB c₀.eventMask
    let c₁ : BioCoreState :=
      { bioSetReg (bioSetReg
          { c₀ with regs := { c₀.regs with X1 := BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff),
                                           X8 := t,
                                           X9 := bvPlantardU (vB &&& mlkemMask16Bv) c₀.eventMask } }
          rB (vA - t)) rA (vA + t)
        with pc := BitVec.ofNat 32 (pcBase + 12 + cfg.subrOff) }
    ∃ pcs : List (BitVec 32), ∀ clks : List (BitVec 30), clks.length = 13 →
      CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₀ [] pcs := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x300 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  obtain ⟨vA, hvA⟩ : ∃ x : BitVec 32, bioGetReg c₀ rA = x := ⟨_, rfl⟩
  obtain ⟨vB, hvB⟩ : ∃ x : BitVec 32, bioGetReg c₀ rB = x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : BitVec 32, bvSwarPl vB c₀.eventMask = x := ⟨_, rfl⟩
  obtain ⟨r9', hr9'⟩ : ∃ x : BitVec 32, bvPlantardU (vB &&& mlkemMask16Bv) c₀.eventMask = x :=
    ⟨_, rfl⟩
  have hGetSetNe : ∀ (c : BioCoreState) (r1 r2 : Reg) (v : BitVec 32),
      r1 ≠ r2 → (r1.toNat < 16 ∨ r1 = .x26 ∨ r1 = .x27) →
      bioGetReg (bioSetReg c r2 v) r1 = bioGetReg c r1 := by
    intro c r1 r2 v hne' hr1
    rcases r1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases r2 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
        _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | rfl | exact absurd rfl hne' | (exfalso; simp at hr1)
  have hSetPc : ∀ (c : BioCoreState) (r : Reg) (v p : BitVec 32),
      { bioSetReg c r v with pc := p } = bioSetReg { c with pc := p } r v := by
    intro c r v p
    cases r <;> rfl
  let cP1 : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcBase + 2 + cfg.subrOff), regs := { c₀.regs with X9 := vB } }
  let cP2 : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x1dc + cfg.subrOff),
              regs := { c₀.regs with X1 := BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff), X9 := vB } }
  have hPreEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(pcBase + cfg.subrOff, .ADD .x9 .x0 rB, 2),
       (pcBase + 2 + cfg.subrOff, .JAL .x1 (.int64 (-(Int64.ofNat (pcBase + 2 - 0x1dc)))), 2)]
      c₀ sh₀ = some (cP2, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cP1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x0, hvB, BitVec.zero_add, bioSetReg_x9,
        hShift pcBase 2 (by omega) (by omega) hpcEv (by decide)]
      dsimp only [cP1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub := bv32_shift_pc_sub (pcBase + 2) cfg.subrOff (pcBase + 2 - 0x1dc)
        (by omega) (by omega) hse (by omega) (by omega)
      rw [show pcBase + 2 - (pcBase + 2 - 0x1dc) = 0x1dc by omega] at hSub
      rw [show cP1.pc = BitVec.ofNat 32 (pcBase + 2 + cfg.subrOff) from rfl,
        hShift (pcBase + 2) 2 (by omega) (by omega) (by omega) (by decide), hSub, bioSetReg_x1]
      dsimp only [cP1, cP2, BioRegs.set, show pcBase + 2 + 2 = pcBase + 4 by omega])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPre, _, _, _⟩ := coreIoExec_bioBlock hok _ hnt hnp him hChkPre hPreEv
  have hSwar := swar_pl_exec hok hoffLt (c₀ := cP2) (sh₀ := sh₀) rfl hnt hnp hx3 hx11 him hChkSwar
  have hRetPc : BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff) &&& ~~~1#32 =
      BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff) := by
    have h1 := bv32_nextPc_even (pcBase + 4 + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  let cMid : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff),
              regs := { c₀.regs with X1 := BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff),
                                     X8 := t, X9 := r9' } }
  have hSwar' : ∀ clks, clks.length = 9 →
      CoreIoExec cfg.cid cP2 sh₀ clks cMid sh₀ []
        ((swarPlOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1)) := by
    intro clks hcl
    have h := hSwar clks hcl
    have hEqMid : { cP2 with pc := cP2.regs.X1 &&& ~~~1#32,
                             regs := { cP2.regs with X8 := bvSwarPl cP2.regs.X9 cP2.eventMask,
                                                     X9 := bvPlantardU (cP2.regs.X9 &&&
                                                       mlkemMask16Bv) cP2.eventMask } } = cMid := by
      dsimp only [cP2, cMid]; rw [hRetPc, ht, hr9']
    rw [hEqMid] at h; exact h
  have hGetRA : bioGetReg cMid rA = vA := by
    rw [← hvA]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrA
    rcases hrA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let cQ1 : BioCoreState :=
    { bioSetReg cMid rB (vA - t) with pc := BitVec.ofNat 32 (pcBase + 8 + cfg.subrOff) }
  let cQ2 : BioCoreState :=
    { bioSetReg (bioSetReg cMid rB (vA - t)) rA (vA + t)
      with pc := BitVec.ofNat 32 (pcBase + 12 + cfg.subrOff) }
  have hGetRA1 : bioGetReg cQ1 rA = vA := by
    have hrA16 : rA.toNat < 16 ∨ rA = .x26 ∨ rA = .x27 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrA
      rcases hrA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> left <;> decide
    have h1 : bioGetReg cQ1 rA = bioGetReg (bioSetReg cMid rB (vA - t)) rA := by
      cases rA <;> rfl
    rw [h1, hGetSetNe cMid rA rB (vA - t) hne hrA16, hGetRA]
  have hGetX8_1 : bioGetReg cQ1 .x8 = t := by
    have hne8 : .x8 ≠ rB := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrB
      rcases hrB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 : bioGetReg cQ1 .x8 = bioGetReg (bioSetReg cMid rB (vA - t)) .x8 := rfl
    rw [h1, hGetSetNe cMid .x8 rB (vA - t) hne8 (.inl (by decide))]; rfl
  have hPostEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(pcBase + 4 + cfg.subrOff, .SUB rB rA .x8, 4),
       (pcBase + 8 + cfg.subrOff, .ADD rA rA .x8, 4)] cMid sh₀ = some (cQ2, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cQ1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hGetRA, bioGetReg_x8, show cMid.regs.X8 = t from rfl,
        show cMid.pc = BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff) from rfl,
        hShift (pcBase + 4) 4 (by omega) (by omega) (by omega) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cQ2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hGetRA1, hGetX8_1, show cQ1.pc = BitVec.ofNat 32 (pcBase + 8 + cfg.subrOff) from rfl,
        hShift (pcBase + 8) 4 (by omega) (by omega) (by omega) (by decide)]
      have hPcDrop : bioSetReg cQ1 rA (vA + t) =
          { bioSetReg (bioSetReg cMid rB (vA - t)) rA (vA + t) with pc := cQ1.pc } :=
        (hSetPc (bioSetReg cMid rB (vA - t)) rA (vA + t) cQ1.pc).symm
      rw [hPcDrop])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPost, _, _, _⟩ := coreIoExec_bioBlock hok _ (c₀ := cMid) hnt hnp him hChkPost hPostEv
  have hComb := coreIoExec_seq (coreIoExec_seq hPre hSwar') hPost
  have hFinEq : cQ2 =
      { bioSetReg (bioSetReg
          { c₀ with regs := { c₀.regs with X1 := BitVec.ofNat 32 (pcBase + 4 + cfg.subrOff),
                                           X8 := bvSwarPl (bioGetReg c₀ rB) c₀.eventMask,
                                           X9 := bvPlantardU (bioGetReg c₀ rB &&&
                                             mlkemMask16Bv) c₀.eventMask } }
          rB (bioGetReg c₀ rA - bvSwarPl (bioGetReg c₀ rB) c₀.eventMask))
        rA (bioGetReg c₀ rA + bvSwarPl (bioGetReg c₀ rB) c₀.eventMask)
        with pc := BitVec.ofNat 32 (pcBase + 12 + cfg.subrOff) } := by
    dsimp only [cQ2, cMid]
    rw [hvA, hvB, ht, hr9']
    rw [hSetPc, hSetPc, hSetPc, hSetPc]
  rw [← hFinEq]
  exact ⟨_, fun clks hcl => by
    have h := hComb clks (by simp at hcl ⊢; omega)
    rw [List.append_nil, List.append_nil] at h
    exact h⟩

/-- Complete pure `CoreIoExec` for `.L_radix8_ct` (`0x1fc..0x2e6 + subrOff → ra`):
transforms `(x12, x13, x14, x15, x5, x6, x7, x26)` by `radix8CtSpec` using the 7 twiddles at
`sp[32]`, `sp[36]`, `sp[40]` (`ZETAS_UP[idx0]`, `[idx1, idx1+1]`, `[idx2..idx2+3]`), preserves
`sp`, `q`, `mask16` (`x11`), `x10`, `sp[0]`, `sp[8]`, `sp[24]`, `sp[32..56]`, `POLY_A`, `VEC_BUF`,
and returns to `ra`! -/
private theorem radix8_ct_layer0_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {cP2 : BioCoreState} {sh₁ : BioSharedState} {idx0 idx1 : Nat}
    {v0 v1 v2 v3 v4 v5 v6 v7 z0 : BitVec 32}
    (hi0 : idx0 < 128) (hoffLt : cfg.subrOff < 0x100)
    (hpc : cP2.pc = BitVec.ofNat 32 (0x200 + cfg.subrOff))
    (hnt : cP2.trapped = false) (hnp : cP2.pendingWb = none)
    (hx2 : cP2.regs.X2 = spInit) (hx3 : cP2.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : cP2.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * idx0))
    (hx11 : cP2.regs.X11 = mlkemMask16Bv)
    (hv0 : cP2.regs.X12 = v0) (hv1 : cP2.regs.X13 = v1)
    (hv2 : cP2.regs.X14 = v2) (hv3 : cP2.regs.X15 = v3)
    (hv4 : cP2.regs.X5 = v4) (hv5 : cP2.regs.X6 = v5)
    (hv6 : cP2.regs.X7 = v6) (hv7 : cP2.gpioMask = v7)
    (hz0 : nttZu idx0 = z0)
    (hsp36₁ : bioReadWord32 cfg.cid sh₁ (spInit + 36#32) =
      cfg.roBase + BitVec.ofNat 32 (48 + 2 * idx1))
    (hsp48₁ : bioReadWord32 cfg.cid sh₁ (spInit + 48#32) = mlkemQInv32Bv)
    (him₁ : ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img)
    (hChkSwar : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (swarPlOps cfg.subrOff) = true)
    (hChkZ0 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x200 + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
       (0x204 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x208 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true)
    (hChkL0 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x20c + cfg.subrOff, .ADD .x9 .x0 .x5, 2),
       (0x20e + cfg.subrOff, .JAL .x1 (.int64 (-50)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x210 + cfg.subrOff, .SUB .x5 .x12 .x8, 4),
       (0x214 + cfg.subrOff, .ADD .x12 .x12 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x218 + cfg.subrOff, .ADD .x9 .x0 .x6, 2),
       (0x21a + cfg.subrOff, .JAL .x1 (.int64 (-62)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x21c + cfg.subrOff, .SUB .x6 .x13 .x8, 4),
       (0x220 + cfg.subrOff, .ADDI .x9 .x7 (.int64 0), 4),
       (0x224 + cfg.subrOff, .ADD .x13 .x13 .x8, 2),
       (0x226 + cfg.subrOff, .JAL .x1 (.int64 (-74)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x228 + cfg.subrOff, .SUB .x7 .x14 .x8, 4),
       (0x22c + cfg.subrOff, .ADDI .x9 .x26 (.int64 0), 4),
       (0x230 + cfg.subrOff, .ADD .x14 .x14 .x8, 2),
       (0x232 + cfg.subrOff, .JAL .x1 (.int64 (-86)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x234 + cfg.subrOff, .SUB .x26 .x15 .x8, 4),
       (0x238 + cfg.subrOff, .LW .x4 ⟨.x2, .int64 36⟩, 2),
       (0x23a + cfg.subrOff, .ADD .x15 .x15 .x8, 2)] = true) :
    ∃ (cL0 : BioCoreState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid cP2 sh₁ clks cL0 sh₁ [] pcs) ∧
      cL0.pc = BitVec.ofNat 32 (0x23c + cfg.subrOff) ∧
      cL0.trapped = false ∧ cL0.pendingWb = none ∧
      cL0.regs.X2 = spInit ∧ cL0.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      cL0.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * idx1) ∧
      cL0.regs.X10 = cP2.regs.X10 ∧ cL0.regs.X11 = mlkemMask16Bv ∧
      cL0.regs.X12 = v0 + bvSwarPl v4 z0 ∧ cL0.regs.X13 = v1 + bvSwarPl v5 z0 ∧
      cL0.regs.X14 = v2 + bvSwarPl v6 z0 ∧ cL0.regs.X15 = v3 + bvSwarPl v7 z0 ∧
      cL0.regs.X5 = v0 - bvSwarPl v4 z0 ∧ cL0.regs.X6 = v1 - bvSwarPl v5 z0 ∧
      cL0.regs.X7 = v2 - bvSwarPl v6 z0 ∧ cL0.gpioMask = v3 - bvSwarPl v7 z0 := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x300 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hEvenPc : ∀ a, a < 0x300 → a % 2 = 0 →
      BitVec.ofNat 32 (a + cfg.subrOff) &&& ~~~1#32 = BitVec.ofNat 32 (a + cfg.subrOff) := by
    intro a ha h2
    have h1 := bv32_nextPc_even (a + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  obtain ⟨_, hZ0⟩ := load_ntt_zu_exec hok (pcBase := 0x200) (zOff := 0) (zIdx := idx0)
    (c₀ := cP2) (sh₀ := sh₁) (by omega) (by decide) (by omega) hi0 hoffLt hpc hnt hnp hx2
    (by simpa using hx4) hsp48₁ him₁ hChkZ0
  let cZ0 : BioCoreState :=
    { cP2 with pc := BitVec.ofNat 32 (0x20c + cfg.subrOff),
               regs := { cP2.regs with X8 := mlkemQInv32Bv }, eventMask := z0 }
  rw [hz0] at hZ0
  obtain ⟨pcs00, hB00⟩ := r8_std_bfly_exec hok (pcBase := 0x20c) (rA := .x12) (rB := .x5)
    (c₀ := cZ0) (sh₀ := sh₁) (by omega) (by omega) (by decide) hoffLt (by simp) (by simp)
      (by decide)
    rfl hnt hnp hx3 hx11 him₁ hChkSwar hChkL0.1 hChkL0.2.1
  obtain ⟨t00, ht00⟩ : ∃ x, bvSwarPl v4 z0 = x := ⟨_, rfl⟩
  obtain ⟨t01, ht01⟩ : ∃ x, bvSwarPl v5 z0 = x := ⟨_, rfl⟩
  obtain ⟨t02, ht02⟩ : ∃ x, bvSwarPl v6 z0 = x := ⟨_, rfl⟩
  obtain ⟨t03, ht03⟩ : ∃ x, bvSwarPl v7 z0 = x := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ x, v0 + t00 = x := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ x, v0 - t00 = x := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ x, v1 + t01 = x := ⟨_, rfl⟩
  obtain ⟨a5, ha5⟩ : ∃ x, v1 - t01 = x := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x, v2 + t02 = x := ⟨_, rfl⟩
  obtain ⟨a6, ha6⟩ : ∃ x, v2 - t02 = x := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ x, v3 + t03 = x := ⟨_, rfl⟩
  obtain ⟨a7, ha7⟩ : ∃ x, v3 - t03 = x := ⟨_, rfl⟩
  let c0a : BioCoreState :=
    { cZ0 with pc := BitVec.ofNat 32 (0x218 + cfg.subrOff),
               regs := { cZ0.regs with X1 := BitVec.ofNat 32 (0x210 + cfg.subrOff),
                                       X5 := a4, X8 := t00,
                                       X9 := bvPlantardU (v4 &&& mlkemMask16Bv) z0,
                                       X12 := a0 } }
  have hB00' : ∀ clks, clks.length = 13 → CoreIoExec cfg.cid cZ0 sh₁ clks c0a sh₁ [] pcs00 :=
    fun clks hcl => (congrArg (fun x => CoreIoExec cfg.cid cZ0 sh₁ clks x sh₁ [] pcs00) (by
      rw [bioGetReg_x12, bioGetReg_x5, bioSetReg_x5, bioSetReg_x12]
      dsimp only [cZ0, c0a, BioRegs.set]
      rw [hv0, hv4, ht00, ha0, ha4])).mp (hB00 clks hcl)
  let c0b1 : BioCoreState :=
    { c0a with pc := BitVec.ofNat 32 (0x21a + cfg.subrOff), regs := { c0a.regs with X9 := v5 } }
  let c0b2 : BioCoreState :=
    { c0a with pc := BitVec.ofNat 32 (0x1dc + cfg.subrOff),
               regs := { c0a.regs with X1 := BitVec.ofNat 32 (0x21c + cfg.subrOff), X9 := v5 } }
  have h0bEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x218 + cfg.subrOff, .ADD .x9 .x0 .x6, 2),
       (0x21a + cfg.subrOff, .JAL .x1 (.int64 (-62)), 2)] c0a sh₁ = some (c0b2, sh₁) :=
    evalBioBlockSafe_cons (c₁ := c0b1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x6, show c0a.regs.X6 = v5 from hv5, BitVec.zero_add,
        bioSetReg_x9, show c0a.pc = BitVec.ofNat 32 (0x218 + cfg.subrOff) from rfl,
        hShift 0x218 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0b1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c0b2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub : (BitVec.ofNat 32 (0x21a + cfg.subrOff) + (-62 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x1dc + cfg.subrOff) :=
        bv32_shift_pc_sub 0x21a cfg.subrOff 62 (by omega) (by decide) hse (by decide) (by omega)
      rw [show c0b1.pc = BitVec.ofNat 32 (0x21a + cfg.subrOff) from rfl,
        hShift 0x21a 2 (by omega) (by omega) (by decide) (by decide), hSub, bioSetReg_x1]
      dsimp only [c0b1, c0b2, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨h0b, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c0a) (sh₀ := sh₁) hnt hnp him₁ hChkL0.2.2.1 h0bEv
  have hSw01 :=
    swar_pl_exec hok hoffLt (c₀ := c0b2) (sh₀ := sh₁) rfl hnt hnp hx3 hx11 him₁ hChkSwar
  let c0c0 : BioCoreState :=
    { c0b2 with pc := BitVec.ofNat 32 (0x21c + cfg.subrOff),
                regs := { c0b2.regs with X8 := t01,
                                         X9 := bvPlantardU (v5 &&& mlkemMask16Bv) z0 } }
  have hSw01' : ∀ clks, clks.length = 9 → CoreIoExec cfg.cid c0b2 sh₁ clks c0c0 sh₁ []
      ((swarPlOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1)) := by
    intro clks hcl
    have h := hSw01 clks hcl
    dsimp only [c0b2] at h
    rw [hEvenPc 0x21c (by omega) (by decide), ht01] at h
    exact h
  let c0c1 : BioCoreState :=
    { c0c0 with pc := BitVec.ofNat 32 (0x220 + cfg.subrOff), regs := { c0c0.regs with X6 := a5 } }
  let c0c2 : BioCoreState :=
    { c0c0 with pc := BitVec.ofNat 32 (0x224 + cfg.subrOff),
                regs := { c0c0.regs with X6 := a5, X9 := v6 } }
  let c0c3 : BioCoreState :=
    { c0c0 with pc := BitVec.ofNat 32 (0x226 + cfg.subrOff),
                regs := { c0c0.regs with X6 := a5, X9 := v6, X13 := a1 } }
  let c0c4 : BioCoreState :=
    { c0c0 with pc := BitVec.ofNat 32 (0x1dc + cfg.subrOff),
                regs := { c0c0.regs with X1 := BitVec.ofNat 32 (0x228 + cfg.subrOff),
                                         X6 := a5, X9 := v6, X13 := a1 } }
  have h0cEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x21c + cfg.subrOff, .SUB .x6 .x13 .x8, 4),
       (0x220 + cfg.subrOff, .ADDI .x9 .x7 (.int64 0), 4),
       (0x224 + cfg.subrOff, .ADD .x13 .x13 .x8, 2),
       (0x226 + cfg.subrOff, .JAL .x1 (.int64 (-74)), 2)] c0c0 sh₁ = some (c0c4, sh₁) :=
    evalBioBlockSafe_cons (c₁ := c0c1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x13, bioGetReg_x8, show c0c0.regs.X13 = v1 from hv1,
        show c0c0.regs.X8 = t01 from rfl, ha5, bioSetReg_x6,
        show c0c0.pc = BitVec.ofNat 32 (0x21c + cfg.subrOff) from rfl,
        hShift 0x21c 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0c1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c0c2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x7, show c0c1.regs.X7 = v6 from hv6,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, bioSetReg_x9,
        show c0c1.pc = BitVec.ofNat 32 (0x220 + cfg.subrOff) from rfl,
        hShift 0x220 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0c1, c0c2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c0c3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x13, bioGetReg_x8, show c0c2.regs.X13 = v1 from hv1,
        show c0c2.regs.X8 = t01 from rfl, ha1, bioSetReg_x13,
        show c0c2.pc = BitVec.ofNat 32 (0x224 + cfg.subrOff) from rfl,
        hShift 0x224 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0c2, c0c3, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c0c4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub : (BitVec.ofNat 32 (0x226 + cfg.subrOff) + (-74 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x1dc + cfg.subrOff) :=
        bv32_shift_pc_sub 0x226 cfg.subrOff 74 (by omega) (by decide) hse (by decide) (by omega)
      rw [show c0c3.pc = BitVec.ofNat 32 (0x226 + cfg.subrOff) from rfl,
        hShift 0x226 2 (by omega) (by omega) (by decide) (by decide), hSub, bioSetReg_x1]
      dsimp only [c0c3, c0c4, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨h0c, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c0c0) (sh₀ := sh₁) hnt hnp him₁ hChkL0.2.2.2.1 h0cEv
  have hSw02 :=
    swar_pl_exec hok hoffLt (c₀ := c0c4) (sh₀ := sh₁) rfl hnt hnp hx3 hx11 him₁ hChkSwar
  let c0d0 : BioCoreState :=
    { c0c4 with pc := BitVec.ofNat 32 (0x228 + cfg.subrOff),
                regs := { c0c4.regs with X8 := t02,
                                         X9 := bvPlantardU (v6 &&& mlkemMask16Bv) z0 } }
  have hSw02' : ∀ clks, clks.length = 9 → CoreIoExec cfg.cid c0c4 sh₁ clks c0d0 sh₁ []
      ((swarPlOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1)) := by
    intro clks hcl
    have h := hSw02 clks hcl
    dsimp only [c0c4] at h
    rw [hEvenPc 0x228 (by omega) (by decide), ht02] at h
    exact h
  let c0d1 : BioCoreState :=
    { c0d0 with pc := BitVec.ofNat 32 (0x22c + cfg.subrOff), regs := { c0d0.regs with X7 := a6 } }
  let c0d2 : BioCoreState :=
    { c0d0 with pc := BitVec.ofNat 32 (0x230 + cfg.subrOff),
                regs := { c0d0.regs with X7 := a6, X9 := v7 } }
  let c0d3 : BioCoreState :=
    { c0d0 with pc := BitVec.ofNat 32 (0x232 + cfg.subrOff),
                regs := { c0d0.regs with X7 := a6, X9 := v7, X14 := a2 } }
  let c0d4 : BioCoreState :=
    { c0d0 with pc := BitVec.ofNat 32 (0x1dc + cfg.subrOff),
                regs := { c0d0.regs with X1 := BitVec.ofNat 32 (0x234 + cfg.subrOff),
                                         X7 := a6, X9 := v7, X14 := a2 } }
  have h0dEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x228 + cfg.subrOff, .SUB .x7 .x14 .x8, 4),
       (0x22c + cfg.subrOff, .ADDI .x9 .x26 (.int64 0), 4),
       (0x230 + cfg.subrOff, .ADD .x14 .x14 .x8, 2),
       (0x232 + cfg.subrOff, .JAL .x1 (.int64 (-86)), 2)] c0d0 sh₁ = some (c0d4, sh₁) :=
    evalBioBlockSafe_cons (c₁ := c0d1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x14, bioGetReg_x8, show c0d0.regs.X14 = v2 from hv2,
        show c0d0.regs.X8 = t02 from rfl, ha6, bioSetReg_x7,
        show c0d0.pc = BitVec.ofNat 32 (0x228 + cfg.subrOff) from rfl,
        hShift 0x228 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0d1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c0d2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x26, show c0d1.gpioMask = v7 from hv7,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, bioSetReg_x9,
        show c0d1.pc = BitVec.ofNat 32 (0x22c + cfg.subrOff) from rfl,
        hShift 0x22c 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0d1, c0d2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c0d3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x14, bioGetReg_x8, show c0d2.regs.X14 = v2 from hv2,
        show c0d2.regs.X8 = t02 from rfl, ha2, bioSetReg_x14,
        show c0d2.pc = BitVec.ofNat 32 (0x230 + cfg.subrOff) from rfl,
        hShift 0x230 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0d2, c0d3, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c0d4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub : (BitVec.ofNat 32 (0x232 + cfg.subrOff) + (-86 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x1dc + cfg.subrOff) :=
        bv32_shift_pc_sub 0x232 cfg.subrOff 86 (by omega) (by decide) hse (by decide) (by omega)
      rw [show c0d3.pc = BitVec.ofNat 32 (0x232 + cfg.subrOff) from rfl,
        hShift 0x232 2 (by omega) (by omega) (by decide) (by decide), hSub, bioSetReg_x1]
      dsimp only [c0d3, c0d4, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨h0d, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c0d0) (sh₀ := sh₁) hnt hnp him₁ hChkL0.2.2.2.2.1 h0dEv
  have hSw03 :=
    swar_pl_exec hok hoffLt (c₀ := c0d4) (sh₀ := sh₁) rfl hnt hnp hx3 hx11 him₁ hChkSwar
  let c0e0 : BioCoreState :=
    { c0d4 with pc := BitVec.ofNat 32 (0x234 + cfg.subrOff),
                regs := { c0d4.regs with X8 := t03,
                                         X9 := bvPlantardU (v7 &&& mlkemMask16Bv) z0 } }
  have hSw03' : ∀ clks, clks.length = 9 → CoreIoExec cfg.cid c0d4 sh₁ clks c0e0 sh₁ []
      ((swarPlOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1)) := by
    intro clks hcl
    have h := hSw03 clks hcl
    dsimp only [c0d4] at h
    rw [hEvenPc 0x234 (by omega) (by decide), ht03] at h
    exact h
  let p1Addr := cfg.roBase + BitVec.ofNat 32 (48 + 2 * idx1)
  let c0e1 : BioCoreState :=
    { c0e0 with pc := BitVec.ofNat 32 (0x238 + cfg.subrOff), gpioMask := a7 }
  let c0e2 : BioCoreState :=
    { c0e0 with pc := BitVec.ofNat 32 (0x23a + cfg.subrOff),
                regs := { c0e0.regs with X4 := p1Addr }, gpioMask := a7 }
  let cL0 : BioCoreState :=
    { c0e0 with pc := BitVec.ofNat 32 (0x23c + cfg.subrOff),
                regs := { c0e0.regs with X4 := p1Addr, X15 := a3 }, gpioMask := a7 }
  have h0eEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x234 + cfg.subrOff, .SUB .x26 .x15 .x8, 4),
       (0x238 + cfg.subrOff, .LW .x4 ⟨.x2, .int64 36⟩, 2),
       (0x23a + cfg.subrOff, .ADD .x15 .x15 .x8, 2)] c0e0 sh₁ = some (cL0, sh₁) :=
    evalBioBlockSafe_cons (c₁ := c0e1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x15, bioGetReg_x8, show c0e0.regs.X15 = v3 from hv3,
        show c0e0.regs.X8 = t03 from rfl, ha7, bioSetReg_x26,
        show c0e0.pc = BitVec.ofNat 32 (0x234 + cfg.subrOff) from rfl,
        hShift 0x234 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := c0e2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show c0e1.regs.X2 = spInit from hx2,
        show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl, hsp36₁, bioSetReg_x4,
        show c0e1.pc = BitVec.ofNat 32 (0x238 + cfg.subrOff) from rfl,
        hShift 0x238 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0e1, c0e2, BioRegs.set, p1Addr]) <|
    evalBioBlockSafe_cons (c₁ := cL0) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x15, bioGetReg_x8, show c0e2.regs.X15 = v3 from hv3,
        show c0e2.regs.X8 = t03 from rfl, ha3, bioSetReg_x15,
        show c0e2.pc = BitVec.ofNat 32 (0x23a + cfg.subrOff) from rfl,
        hShift 0x23a 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c0e2, cL0, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨h0e, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c0e0) (sh₀ := sh₁) hnt hnp him₁ hChkL0.2.2.2.2.2 h0eEv
  have hSeq := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq
    (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hZ0 hB00') h0b) hSw01')
    h0c) hSw02') h0d) hSw03') h0e
  exact ⟨cL0, _, _, (fun clks hcl => by
      have h := hSeq clks hcl
      simp only [List.append_nil] at h
      exact h),
    rfl, hnt, hnp, hx2, hx3, rfl, rfl, hx11,
    by change a0 = _; rw [← ha0, ← ht00], by change a1 = _; rw [← ha1, ← ht01],
    by change a2 = _; rw [← ha2, ← ht02], by change a3 = _; rw [← ha3, ← ht03],
    by change a4 = _; rw [← ha4, ← ht00], by change a5 = _; rw [← ha5, ← ht01],
    by change a6 = _; rw [← ha6, ← ht02], by change a7 = _; rw [← ha7, ← ht03]⟩

private theorem radix8_ct_layer2_epi_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {cL1 : BioCoreState} {sh₁ : BioSharedState} {idx2 : Nat}
    {ra b0 b1 b2 b3 b4 b5 b6 b7 z2a z2b z2c z2d : BitVec 32}
    (hi2 : idx2 + 3 < 128) (hoffLt : cfg.subrOff < 0x100)
    (hpc : cL1.pc = BitVec.ofNat 32 (0x284 + cfg.subrOff))
    (hnt : cL1.trapped = false) (hnp : cL1.pendingWb = none)
    (hx2 : cL1.regs.X2 = spInit) (hx3 : cL1.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : cL1.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * idx2))
    (hx11 : cL1.regs.X11 = mlkemMask16Bv)
    (hb0v : cL1.regs.X12 = b0) (hb1v : cL1.regs.X13 = b1)
    (hb2v : cL1.regs.X14 = b2) (hb3v : cL1.regs.X15 = b3)
    (hb4v : cL1.regs.X5 = b4) (hb5v : cL1.regs.X6 = b5)
    (hb6v : cL1.regs.X7 = b6) (hb7v : cL1.gpioMask = b7)
    (hz2a : nttZu idx2 = z2a) (hz2b : nttZu (idx2 + 1) = z2b)
    (hz2c : nttZu (idx2 + 2) = z2c) (hz2d : nttZu (idx2 + 3) = z2d)
    (hsp28 : bioReadWord32 cfg.cid sh₁ (spInit + 28#32) = ra)
    (hsp48₁ : bioReadWord32 cfg.cid sh₁ (spInit + 48#32) = mlkemQInv32Bv)
    (him₁ : ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img)
    (hChkSwar : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (swarPlOps cfg.subrOff) = true)
    (hChkZ2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x284 + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
       (0x288 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x28c + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x29c + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 2⟩, 4),
       (0x2a0 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x2a4 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2b4 + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 4⟩, 4),
       (0x2b8 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x2bc + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2cc + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 6⟩, 4),
       (0x2d0 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x2d4 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true)
    (hChkL2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x290 + cfg.subrOff, .ADD .x9 .x0 .x13, 2),
       (0x292 + cfg.subrOff, .JAL .x1 (.int64 (-182)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x294 + cfg.subrOff, .SUB .x13 .x12 .x8, 4),
       (0x298 + cfg.subrOff, .ADD .x12 .x12 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2a8 + cfg.subrOff, .ADD .x9 .x0 .x15, 2),
       (0x2aa + cfg.subrOff, .JAL .x1 (.int64 (-206)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2ac + cfg.subrOff, .SUB .x15 .x14 .x8, 4),
       (0x2b0 + cfg.subrOff, .ADD .x14 .x14 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2c0 + cfg.subrOff, .ADD .x9 .x0 .x6, 2),
       (0x2c2 + cfg.subrOff, .JAL .x1 (.int64 (-230)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2c4 + cfg.subrOff, .SUB .x6 .x5 .x8, 4),
       (0x2c8 + cfg.subrOff, .ADD .x5 .x5 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2d8 + cfg.subrOff, .ADD .x9 .x0 .x26, 2),
       (0x2da + cfg.subrOff, .JAL .x1 (.int64 (-254)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2dc + cfg.subrOff, .SUB .x26 .x7 .x8, 4),
       (0x2e0 + cfg.subrOff, .ADD .x7 .x7 .x8, 4)] = true)
    (hChkEpi : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2e4 + cfg.subrOff, .LW .x1 ⟨.x2, .int64 28⟩, 2),
       (0x2e6 + cfg.subrOff, .JALR .x0 .x1 (.int64 0), 2)] = true) :
    ∃ (c₁ : BioCoreState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid cL1 sh₁ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = ra &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X10 = cL1.regs.X10 ∧ c₁.regs.X11 = mlkemMask16Bv ∧
      c₁.regs.X12 = b0 + bvSwarPl b1 z2a ∧ c₁.regs.X13 = b0 - bvSwarPl b1 z2a ∧
      c₁.regs.X14 = b2 + bvSwarPl b3 z2b ∧ c₁.regs.X15 = b2 - bvSwarPl b3 z2b ∧
      c₁.regs.X5 = b4 + bvSwarPl b5 z2c ∧ c₁.regs.X6 = b4 - bvSwarPl b5 z2c ∧
      c₁.regs.X7 = b6 + bvSwarPl b7 z2d ∧ c₁.gpioMask = b6 - bvSwarPl b7 z2d := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x300 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  let p2Addr := cfg.roBase + BitVec.ofNat 32 (48 + 2 * idx2)
  obtain ⟨t20, ht20⟩ : ∃ x, bvSwarPl b1 z2a = x := ⟨_, rfl⟩
  obtain ⟨t21, ht21⟩ : ∃ x, bvSwarPl b3 z2b = x := ⟨_, rfl⟩
  obtain ⟨t22, ht22⟩ : ∃ x, bvSwarPl b5 z2c = x := ⟨_, rfl⟩
  obtain ⟨t23, ht23⟩ : ∃ x, bvSwarPl b7 z2d = x := ⟨_, rfl⟩
  obtain ⟨c0v, hc0v⟩ : ∃ x, b0 + t20 = x := ⟨_, rfl⟩
  obtain ⟨c1v, hc1v⟩ : ∃ x, b0 - t20 = x := ⟨_, rfl⟩
  obtain ⟨c2v, hc2v⟩ : ∃ x, b2 + t21 = x := ⟨_, rfl⟩
  obtain ⟨c3v, hc3v⟩ : ∃ x, b2 - t21 = x := ⟨_, rfl⟩
  obtain ⟨c4v, hc4v⟩ : ∃ x, b4 + t22 = x := ⟨_, rfl⟩
  obtain ⟨c5v, hc5v⟩ : ∃ x, b4 - t22 = x := ⟨_, rfl⟩
  obtain ⟨c6v, hc6v⟩ : ∃ x, b6 + t23 = x := ⟨_, rfl⟩
  obtain ⟨c7v, hc7v⟩ : ∃ x, b6 - t23 = x := ⟨_, rfl⟩
  have hP2Off : ∀ d : Nat, d < 4 → p2Addr + BitVec.ofNat 32 (2 * d) =
      cfg.roBase + BitVec.ofNat 32 (48 + 2 * (idx2 + d)) := by
    intro d hd
    dsimp only [p2Addr]
    apply BitVec.eq_of_toNat_eq
    have hro := hok.roBaseEq
    have hmax := hok.maxBytesEq
    have htf := hok.imemLenLt
    unfold imemWordsOfImage at htf
    rw [List.length_append, packHalfwordsToWords32_length] at htf
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨_, hZ2a⟩ := load_ntt_zu_exec hok (pcBase := 0x284) (zOff := 0) (zIdx := idx2)
    (c₀ := cL1) (sh₀ := sh₁) (by omega) (by decide) (by omega) (by omega) hoffLt hpc hnt hnp hx2
    (by simpa [p2Addr] using hx4) hsp48₁ him₁ hChkZ2.1
  let cZ2a : BioCoreState :=
    { cL1 with pc := BitVec.ofNat 32 (0x290 + cfg.subrOff),
               regs := { cL1.regs with X8 := mlkemQInv32Bv }, eventMask := z2a }
  rw [hz2a] at hZ2a
  obtain ⟨pcs20, hB20⟩ := r8_std_bfly_exec hok (pcBase := 0x290) (rA := .x12) (rB := .x13)
    (c₀ := cZ2a) (sh₀ := sh₁) (by omega) (by omega) (by decide) hoffLt (by simp) (by simp)
      (by decide)
    rfl hnt hnp hx3 hx11 him₁ hChkSwar hChkL2.1 hChkL2.2.1
  let c2a : BioCoreState :=
    { cZ2a with pc := BitVec.ofNat 32 (0x29c + cfg.subrOff),
                regs := { cZ2a.regs with X1 := BitVec.ofNat 32 (0x294 + cfg.subrOff),
                                         X8 := t20, X9 := bvPlantardU (b1 &&& mlkemMask16Bv) z2a,
                                         X12 := c0v, X13 := c1v } }
  have hB20' : ∀ clks, clks.length = 13 → CoreIoExec cfg.cid cZ2a sh₁ clks c2a sh₁ [] pcs20 :=
    fun clks hcl => (congrArg (fun x => CoreIoExec cfg.cid cZ2a sh₁ clks x sh₁ [] pcs20) (by
      rw [bioGetReg_x12, bioGetReg_x13, bioSetReg_x13, bioSetReg_x12]
      dsimp only [cZ2a, c2a, BioRegs.set]
      rw [hb0v, hb1v, ht20, hc0v, hc1v])).mp (hB20 clks hcl)
  obtain ⟨_, hZ2b⟩ := load_ntt_zu_exec hok (pcBase := 0x29c) (zOff := 2) (zIdx := idx2 + 1)
    (c₀ := c2a) (sh₀ := sh₁) (by omega) (by decide) (by omega) (by omega) hoffLt rfl hnt hnp hx2
    (by simpa [c2a, cZ2a, hx4, p2Addr] using hP2Off 1 (by omega)) hsp48₁ him₁ hChkZ2.2.1
  let cZ2b : BioCoreState :=
    { c2a with pc := BitVec.ofNat 32 (0x2a8 + cfg.subrOff),
               regs := { c2a.regs with X8 := mlkemQInv32Bv }, eventMask := z2b }
  rw [hz2b] at hZ2b
  obtain ⟨pcs21, hB21⟩ := r8_std_bfly_exec hok (pcBase := 0x2a8) (rA := .x14) (rB := .x15)
    (c₀ := cZ2b) (sh₀ := sh₁) (by omega) (by omega) (by decide) hoffLt (by simp) (by simp)
      (by decide)
    rfl hnt hnp hx3 hx11 him₁ hChkSwar hChkL2.2.2.1 hChkL2.2.2.2.1
  let c2b : BioCoreState :=
    { cZ2b with pc := BitVec.ofNat 32 (0x2b4 + cfg.subrOff),
                regs := { cZ2b.regs with X1 := BitVec.ofNat 32 (0x2ac + cfg.subrOff),
                                         X8 := t21, X9 := bvPlantardU (b3 &&& mlkemMask16Bv) z2b,
                                         X14 := c2v, X15 := c3v } }
  have hB21' : ∀ clks, clks.length = 13 → CoreIoExec cfg.cid cZ2b sh₁ clks c2b sh₁ [] pcs21 :=
    fun clks hcl => (congrArg (fun x => CoreIoExec cfg.cid cZ2b sh₁ clks x sh₁ [] pcs21) (by
      rw [bioGetReg_x14, bioGetReg_x15, bioSetReg_x15, bioSetReg_x14]
      dsimp only [cZ2b, c2b, c2a, cZ2a, BioRegs.set]
      rw [hb2v, hb3v, ht21, hc2v, hc3v])).mp (hB21 clks hcl)
  obtain ⟨_, hZ2c⟩ := load_ntt_zu_exec hok (pcBase := 0x2b4) (zOff := 4) (zIdx := idx2 + 2)
    (c₀ := c2b) (sh₀ := sh₁) (by omega) (by decide) (by omega) (by omega) hoffLt rfl hnt hnp hx2
    (by
      simpa [c2b, cZ2b, c2a, cZ2a, hx4, p2Addr] using hP2Off 2 (by omega))
    hsp48₁ him₁ hChkZ2.2.2.1
  let cZ2c : BioCoreState :=
    { c2b with pc := BitVec.ofNat 32 (0x2c0 + cfg.subrOff),
               regs := { c2b.regs with X8 := mlkemQInv32Bv }, eventMask := z2c }
  rw [hz2c] at hZ2c
  obtain ⟨pcs22, hB22⟩ := r8_std_bfly_exec hok (pcBase := 0x2c0) (rA := .x5) (rB := .x6)
    (c₀ := cZ2c) (sh₀ := sh₁) (by omega) (by omega) (by decide) hoffLt (by simp) (by simp)
      (by decide)
    rfl hnt hnp hx3 hx11 him₁ hChkSwar hChkL2.2.2.2.2.1 hChkL2.2.2.2.2.2.1
  let c2c : BioCoreState :=
    { cZ2c with pc := BitVec.ofNat 32 (0x2cc + cfg.subrOff),
                regs := { cZ2c.regs with X1 := BitVec.ofNat 32 (0x2c4 + cfg.subrOff),
                                         X5 := c4v, X6 := c5v, X8 := t22,
                                         X9 := bvPlantardU (b5 &&& mlkemMask16Bv) z2c } }
  have hB22' : ∀ clks, clks.length = 13 → CoreIoExec cfg.cid cZ2c sh₁ clks c2c sh₁ [] pcs22 :=
    fun clks hcl => (congrArg (fun x => CoreIoExec cfg.cid cZ2c sh₁ clks x sh₁ [] pcs22) (by
      rw [bioGetReg_x5, bioGetReg_x6, bioSetReg_x6, bioSetReg_x5]
      dsimp only [cZ2c, c2c, c2b, cZ2b, c2a, cZ2a, BioRegs.set]
      rw [hb4v, hb5v, ht22, hc4v, hc5v])).mp (hB22 clks hcl)
  obtain ⟨_, hZ2d⟩ := load_ntt_zu_exec hok (pcBase := 0x2cc) (zOff := 6) (zIdx := idx2 + 3)
    (c₀ := c2c) (sh₀ := sh₁) (by omega) (by decide) (by omega) hi2 hoffLt rfl hnt hnp hx2
    (by simpa [c2c, cZ2c, c2b, cZ2b, c2a, cZ2a, hx4, p2Addr] using hP2Off 3 (by omega)) hsp48₁ him₁
    hChkZ2.2.2.2
  let cZ2d : BioCoreState :=
    { c2c with pc := BitVec.ofNat 32 (0x2d8 + cfg.subrOff),
               regs := { c2c.regs with X8 := mlkemQInv32Bv }, eventMask := z2d }
  rw [hz2d] at hZ2d
  obtain ⟨pcs23, hB23⟩ := r8_std_bfly_exec hok (pcBase := 0x2d8) (rA := .x7) (rB := .x26)
    (c₀ := cZ2d) (sh₀ := sh₁) (by omega) (by omega) (by decide) hoffLt (by simp) (by simp)
      (by decide)
    rfl hnt hnp hx3 hx11 him₁ hChkSwar hChkL2.2.2.2.2.2.2.1 hChkL2.2.2.2.2.2.2.2
  let c2d : BioCoreState :=
    { cZ2d with pc := BitVec.ofNat 32 (0x2e4 + cfg.subrOff),
                regs := { cZ2d.regs with X1 := BitVec.ofNat 32 (0x2dc + cfg.subrOff),
                                         X7 := c6v, X8 := t23,
                                         X9 := bvPlantardU (b7 &&& mlkemMask16Bv) z2d },
                gpioMask := c7v }
  have hB23' : ∀ clks, clks.length = 13 → CoreIoExec cfg.cid cZ2d sh₁ clks c2d sh₁ [] pcs23 :=
    fun clks hcl => (congrArg (fun x => CoreIoExec cfg.cid cZ2d sh₁ clks x sh₁ [] pcs23) (by
      rw [bioGetReg_x7, bioGetReg_x26, bioSetReg_x26, bioSetReg_x7]
      dsimp only [cZ2d, c2d, c2c, cZ2c, c2b, cZ2b, c2a, cZ2a, BioRegs.set]
      rw [hb6v, hb7v, ht23, hc6v, hc7v])).mp (hB23 clks hcl)
  let cE1 : BioCoreState :=
    { c2d with pc := BitVec.ofNat 32 (0x2e6 + cfg.subrOff), regs := { c2d.regs with X1 := ra } }
  let c₁ : BioCoreState := { cE1 with pc := ra &&& ~~~1#32 }
  have hEpiEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x2e4 + cfg.subrOff, .LW .x1 ⟨.x2, .int64 28⟩, 2),
       (0x2e6 + cfg.subrOff, .JALR .x0 .x1 (.int64 0), 2)] c2d sh₁ = some (c₁, sh₁) :=
    evalBioBlockSafe_cons (c₁ := cE1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show c2d.regs.X2 = spInit from hx2,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl, hsp28, bioSetReg_x1,
        show c2d.pc = BitVec.ofNat 32 (0x2e4 + cfg.subrOff) from rfl,
        hShift 0x2e4 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cE1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x1, show cE1.regs.X1 = ra from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, bioSetReg_x0])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hEpi, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c2d) (sh₀ := sh₁) hnt hnp him₁ hChkEpi hEpiEv
  have hSeq := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq
    (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hZ2a hB20') hZ2b)
    hB21') hZ2c) hB22') hZ2d) hB23') hEpi
  exact ⟨c₁, _, _, (fun clks hcl => by
      have h := hSeq clks hcl
      simp only [List.append_nil] at h
      exact h),
    rfl, hnt, hnp, hx2, hx3, rfl, hx11,
    by change c0v = _; rw [← hc0v, ← ht20], by change c1v = _; rw [← hc1v, ← ht20],
    by change c2v = _; rw [← hc2v, ← ht21], by change c3v = _; rw [← hc3v, ← ht21],
    by change c4v = _; rw [← hc4v, ← ht22], by change c5v = _; rw [← hc5v, ← ht22],
    by change c6v = _; rw [← hc6v, ← ht23], by change c7v = _; rw [← hc7v, ← ht23]⟩

theorem radix8_ct_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {idx0 idx1 idx2 : Nat} {polyA vecBuf : List (BitVec 32)}
    (hi0 : idx0 < 128) (hi1 : idx1 + 1 < 128) (hi2 : idx2 + 3 < 128) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x1fc + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx11 : c₀.regs.X11 = mlkemMask16Bv)
    (hsp32 : bioReadWord32 cfg.cid sh₀ (spInit + 32#32) = cfg.roBase +
      BitVec.ofNat 32 (48 + 2 * idx0))
    (hsp36 : bioReadWord32 cfg.cid sh₀ (spInit + 36#32) = cfg.roBase +
      BitVec.ofNat 32 (48 + 2 * idx1))
    (hsp40 : bioReadWord32 cfg.cid sh₀ (spInit + 40#32) = cfg.roBase +
      BitVec.ofNat 32 (48 + 2 * idx2))
    (hsp48 : bioReadWord32 cfg.cid sh₀ (spInit + 48#32) = mlkemQInv32Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkSwar : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (swarPlOps cfg.subrOff) = true)
    (hChkPro : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x1fc + cfg.subrOff, .SW .x1 ⟨.x2, .int64 28⟩, 2),
       (0x1fe + cfg.subrOff, .LW .x4 ⟨.x2, .int64 32⟩, 2)] = true)
    (hChkZ : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x200 + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
       (0x204 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x208 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x23c + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
       (0x240 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x244 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x260 + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 2⟩, 4),
       (0x264 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x268 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x284 + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
       (0x288 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x28c + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x29c + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 2⟩, 4),
       (0x2a0 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x2a4 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2b4 + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 4⟩, 4),
       (0x2b8 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x2bc + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2cc + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 6⟩, 4),
       (0x2d0 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x2d4 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true)
    (hChkL0 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x20c + cfg.subrOff, .ADD .x9 .x0 .x5, 2),
       (0x20e + cfg.subrOff, .JAL .x1 (.int64 (-50)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x210 + cfg.subrOff, .SUB .x5 .x12 .x8, 4),
       (0x214 + cfg.subrOff, .ADD .x12 .x12 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x218 + cfg.subrOff, .ADD .x9 .x0 .x6, 2),
       (0x21a + cfg.subrOff, .JAL .x1 (.int64 (-62)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x21c + cfg.subrOff, .SUB .x6 .x13 .x8, 4),
       (0x220 + cfg.subrOff, .ADDI .x9 .x7 (.int64 0), 4),
       (0x224 + cfg.subrOff, .ADD .x13 .x13 .x8, 2),
       (0x226 + cfg.subrOff, .JAL .x1 (.int64 (-74)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x228 + cfg.subrOff, .SUB .x7 .x14 .x8, 4),
       (0x22c + cfg.subrOff, .ADDI .x9 .x26 (.int64 0), 4),
       (0x230 + cfg.subrOff, .ADD .x14 .x14 .x8, 2),
       (0x232 + cfg.subrOff, .JAL .x1 (.int64 (-86)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x234 + cfg.subrOff, .SUB .x26 .x15 .x8, 4),
       (0x238 + cfg.subrOff, .LW .x4 ⟨.x2, .int64 36⟩, 2),
       (0x23a + cfg.subrOff, .ADD .x15 .x15 .x8, 2)] = true)
    (hChkL1 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x248 + cfg.subrOff, .ADD .x9 .x0 .x14, 2),
       (0x24a + cfg.subrOff, .JAL .x1 (.int64 (-110)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x24c + cfg.subrOff, .SUB .x14 .x12 .x8, 4),
       (0x250 + cfg.subrOff, .ADD .x12 .x12 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x254 + cfg.subrOff, .ADD .x9 .x0 .x15, 2),
       (0x256 + cfg.subrOff, .JAL .x1 (.int64 (-122)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x258 + cfg.subrOff, .SUB .x15 .x13 .x8, 4),
       (0x25c + cfg.subrOff, .ADD .x13 .x13 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x26c + cfg.subrOff, .ADD .x9 .x0 .x7, 2),
       (0x26e + cfg.subrOff, .JAL .x1 (.int64 (-146)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x270 + cfg.subrOff, .SUB .x7 .x5 .x8, 4),
       (0x274 + cfg.subrOff, .ADD .x5 .x5 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x278 + cfg.subrOff, .ADD .x9 .x0 .x26, 2),
       (0x27a + cfg.subrOff, .JAL .x1 (.int64 (-158)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x27c + cfg.subrOff, .SUB .x26 .x6 .x8, 4),
       (0x280 + cfg.subrOff, .LW .x4 ⟨.x2, .int64 40⟩, 2),
       (0x282 + cfg.subrOff, .ADD .x6 .x6 .x8, 2)] = true)
    (hChkL2 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x290 + cfg.subrOff, .ADD .x9 .x0 .x13, 2),
       (0x292 + cfg.subrOff, .JAL .x1 (.int64 (-182)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x294 + cfg.subrOff, .SUB .x13 .x12 .x8, 4),
       (0x298 + cfg.subrOff, .ADD .x12 .x12 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2a8 + cfg.subrOff, .ADD .x9 .x0 .x15, 2),
       (0x2aa + cfg.subrOff, .JAL .x1 (.int64 (-206)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2ac + cfg.subrOff, .SUB .x15 .x14 .x8, 4),
       (0x2b0 + cfg.subrOff, .ADD .x14 .x14 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2c0 + cfg.subrOff, .ADD .x9 .x0 .x6, 2),
       (0x2c2 + cfg.subrOff, .JAL .x1 (.int64 (-230)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2c4 + cfg.subrOff, .SUB .x6 .x5 .x8, 4),
       (0x2c8 + cfg.subrOff, .ADD .x5 .x5 .x8, 4)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2d8 + cfg.subrOff, .ADD .x9 .x0 .x26, 2),
       (0x2da + cfg.subrOff, .JAL .x1 (.int64 (-254)), 2)] = true ∧
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2dc + cfg.subrOff, .SUB .x26 .x7 .x8, 4),
       (0x2e0 + cfg.subrOff, .ADD .x7 .x7 .x8, 4)] = true)
    (hChkEpi : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x2e4 + cfg.subrOff, .LW .x1 ⟨.x2, .int64 28⟩, 2),
       (0x2e6 + cfg.subrOff, .JALR .x0 .x1 (.int64 0), 2)] = true) :
    let inp : Ntt8 := ⟨c₀.regs.X12, c₀.regs.X13, c₀.regs.X14, c₀.regs.X15,
                       c₀.regs.X5, c₀.regs.X6, c₀.regs.X7, c₀.gpioMask⟩
    let res := radix8CtSpec (nttZu idx0) (nttZu idx1) (nttZu (idx1 + 1))
      (nttZu idx2) (nttZu (idx2 + 1)) (nttZu (idx2 + 2)) (nttZu (idx2 + 3)) inp
    let sh₁ := bioWriteWord32 cfg.cid sh₀ (spInit + 28#32) c₀.regs.X1
    ∃ (c₁ : BioCoreState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X10 = c₀.regs.X10 ∧ c₁.regs.X11 = mlkemMask16Bv ∧
      c₁.regs.X12 = res.v0 ∧ c₁.regs.X13 = res.v1 ∧ c₁.regs.X14 = res.v2 ∧ c₁.regs.X15 = res.v3 ∧
      c₁.regs.X5 = res.v4 ∧ c₁.regs.X6 = res.v5 ∧ c₁.regs.X7 = res.v6 ∧ c₁.gpioMask = res.v7 ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      (∀ off : Nat, off < 64 → off % 4 = 0 → off ≠ 28 →
        bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 off) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 off)) ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x300 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hEvenPc : ∀ a, a < 0x300 → a % 2 = 0 →
      BitVec.ofNat 32 (a + cfg.subrOff) &&& ~~~1#32 = BitVec.ofNat 32 (a + cfg.subrOff) := by
    intro a ha h2
    have h1 := bv32_nextPc_even (a + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    simpa using h1
  let sh₁ := bioWriteWord32 cfg.cid sh₀ (spInit + 28#32) c₀.regs.X1
  have hSpOther : ∀ off : Nat, off < 64 → off % 4 = 0 → off ≠ 28 →
      bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 off) =
        bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 off) := by
    intro off hoff h4 hne
    exact bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ (spInit + 28#32)
      (spInit + BitVec.ofNat 32 off) c₀.regs.X1 (by decide)
      (by simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hsp28 : bioReadWord32 cfg.cid sh₁ (spInit + 28#32) = c₀.regs.X1 :=
    bioReadWord32_bioWriteWord32_eq cfg.cid sh₀ (spInit + 28#32) c₀.regs.X1 (by decide)
  have hsp32₁ : bioReadWord32 cfg.cid sh₁ (spInit + 32#32) = cfg.roBase +
    BitVec.ofNat 32 (48 + 2 * idx0) :=
    (hSpOther 32 (by omega) (by decide) (by omega)).trans hsp32
  have hsp36₁ : bioReadWord32 cfg.cid sh₁ (spInit + 36#32) = cfg.roBase +
    BitVec.ofNat 32 (48 + 2 * idx1) :=
    (hSpOther 36 (by omega) (by decide) (by omega)).trans hsp36
  have hsp40₁ : bioReadWord32 cfg.cid sh₁ (spInit + 40#32) = cfg.roBase +
    BitVec.ofNat 32 (48 + 2 * idx2) :=
    (hSpOther 40 (by omega) (by decide) (by omega)).trans hsp40
  have hsp48₁ : bioReadWord32 cfg.cid sh₁ (spInit + 48#32) = mlkemQInv32Bv :=
    (hSpOther 48 (by omega) (by decide) (by omega)).trans hsp48
  -- Prologue: save ra -> sp[28], load x4 <- sp[32]
  let p0Addr := cfg.roBase + BitVec.ofNat 32 (48 + 2 * idx0)
  let cP1 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x1fe + cfg.subrOff) }
  let cP2 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x200 + cfg.subrOff),
                                      regs := { c₀.regs with X4 := p0Addr } }
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x1fc + cfg.subrOff, .SW .x1 ⟨.x2, .int64 28⟩, 2),
       (0x1fe + cfg.subrOff, .LW .x4 ⟨.x2, .int64 32⟩, 2)] c₀ sh₀ = some (cP2, sh₁) :=
    evalBioBlockSafe_cons (c₁ := cP1) (sh₁ := sh₁) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x2, bioGetReg_x1, hx2,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
        ite_eq_left (by decide : spInit.toNat ≤ (spInit + 28#32).toNat),
        ite_eq_left (by decide : (spInit + 28#32).toNat < 0x1000),
        hShift 0x1fc 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP2) (sh₁ := sh₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cP1.regs.X2 = spInit from hx2,
        show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl, hsp32₁, bioSetReg_x4,
        show cP1.pc = BitVec.ofNat 32 (0x1fe + cfg.subrOff) from rfl,
        hShift 0x1fe 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, cP2, BioRegs.set, p0Addr])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPro, _, _, him₁⟩ := coreIoExec_bioBlock hok _ hnt hnp him hChkPro hProEv
  -- Opaque FVars for all 7 zetas & all 24 intermediate butterfly outputs!
  obtain ⟨z0, hz0⟩ : ∃ x, nttZu idx0 = x := ⟨_, rfl⟩
  obtain ⟨z1a, hz1a⟩ : ∃ x, nttZu idx1 = x := ⟨_, rfl⟩
  obtain ⟨z1b, hz1b⟩ : ∃ x, nttZu (idx1 + 1) = x := ⟨_, rfl⟩
  obtain ⟨z2a, hz2a⟩ : ∃ x, nttZu idx2 = x := ⟨_, rfl⟩
  obtain ⟨z2b, hz2b⟩ : ∃ x, nttZu (idx2 + 1) = x := ⟨_, rfl⟩
  obtain ⟨z2c, hz2c⟩ : ∃ x, nttZu (idx2 + 2) = x := ⟨_, rfl⟩
  obtain ⟨z2d, hz2d⟩ : ∃ x, nttZu (idx2 + 3) = x := ⟨_, rfl⟩
  -- Layer 0 (0x200..0x23c)
  let v0 := c₀.regs.X12; let v1 := c₀.regs.X13; let v2 := c₀.regs.X14; let v3 := c₀.regs.X15
  let v4 := c₀.regs.X5;  let v5 := c₀.regs.X6;  let v6 := c₀.regs.X7;  let v7 := c₀.gpioMask
  obtain ⟨cL0, _, _, hL0Exec, hpcL0, hntL0, hnpL0, hx2L0, hx3L0, hx4L0, hx10L0, hx11L0,
    ha0v, ha1v, ha2v, ha3v, ha4v, ha5v, ha6v, ha7v⟩ :=
    radix8_ct_layer0_exec hok hi0 hoffLt (cP2 := cP2) (sh₁ := sh₁) (idx1 := idx1)
      rfl hnt hnp hx2 hx3 rfl hx11 rfl rfl rfl rfl rfl rfl rfl rfl hz0 hsp36₁ hsp48₁ him₁
      hChkSwar hChkZ.1 hChkL0
  obtain ⟨a0, ha0⟩ : ∃ x, v0 + bvSwarPl v4 z0 = x := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ x, v1 + bvSwarPl v5 z0 = x := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x, v2 + bvSwarPl v6 z0 = x := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ x, v3 + bvSwarPl v7 z0 = x := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ x, v0 - bvSwarPl v4 z0 = x := ⟨_, rfl⟩
  obtain ⟨a5, ha5⟩ : ∃ x, v1 - bvSwarPl v5 z0 = x := ⟨_, rfl⟩
  obtain ⟨a6, ha6⟩ : ∃ x, v2 - bvSwarPl v6 z0 = x := ⟨_, rfl⟩
  obtain ⟨a7, ha7⟩ : ∃ x, v3 - bvSwarPl v7 z0 = x := ⟨_, rfl⟩
  rw [ha0] at ha0v
  rw [ha1] at ha1v
  rw [ha2] at ha2v
  rw [ha3] at ha3v
  rw [ha4] at ha4v
  rw [ha5] at ha5v
  rw [ha6] at ha6v
  rw [ha7] at ha7v
  -- Layer 1: z1a -> (x12,x14), (x13,x15); z1b -> (x5,x7), (x6,x26) + lw x4, 40(sp)
  obtain ⟨t10, ht10⟩ : ∃ x, bvSwarPl a2 z1a = x := ⟨_, rfl⟩
  obtain ⟨t11, ht11⟩ : ∃ x, bvSwarPl a3 z1a = x := ⟨_, rfl⟩
  obtain ⟨t12, ht12⟩ : ∃ x, bvSwarPl a6 z1b = x := ⟨_, rfl⟩
  obtain ⟨t13, ht13⟩ : ∃ x, bvSwarPl a7 z1b = x := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ x, a0 + t10 = x := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ x, a0 - t10 = x := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ x, a1 + t11 = x := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ x, a1 - t11 = x := ⟨_, rfl⟩
  obtain ⟨b4, hb4⟩ : ∃ x, a4 + t12 = x := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ x, a4 - t12 = x := ⟨_, rfl⟩
  obtain ⟨b5, hb5⟩ : ∃ x, a5 + t13 = x := ⟨_, rfl⟩
  obtain ⟨b7, hb7⟩ : ∃ x, a5 - t13 = x := ⟨_, rfl⟩
  obtain ⟨_, hZ1a⟩ := load_ntt_zu_exec hok (pcBase := 0x23c) (zOff := 0) (zIdx := idx1)
    (c₀ := cL0) (sh₀ := sh₁) (by omega) (by decide) (by omega) (by omega) hoffLt hpcL0 hntL0 hnpL0
    hx2L0 (by simpa using hx4L0) hsp48₁ him₁ hChkZ.2.1
  let cZ1a : BioCoreState :=
    { cL0 with pc := BitVec.ofNat 32 (0x248 + cfg.subrOff),
               regs := { cL0.regs with X8 := mlkemQInv32Bv }, eventMask := z1a }
  rw [hz1a] at hZ1a
  obtain ⟨pcs10, hB10⟩ := r8_std_bfly_exec hok (pcBase := 0x248) (rA := .x12) (rB := .x14)
    (c₀ := cZ1a) (sh₀ := sh₁) (by omega) (by omega) (by decide) hoffLt (by simp) (by simp)
      (by decide)
    rfl hntL0 hnpL0 hx3L0 hx11L0 him₁ hChkSwar hChkL1.1 hChkL1.2.1
  let c1a : BioCoreState :=
    { cZ1a with pc := BitVec.ofNat 32 (0x254 + cfg.subrOff),
                regs := { cZ1a.regs with X1 := BitVec.ofNat 32 (0x24c + cfg.subrOff),
                                         X8 := t10, X9 := bvPlantardU (a2 &&& mlkemMask16Bv) z1a,
                                         X12 := b0, X14 := b2 } }
  have hB10' : ∀ clks, clks.length = 13 → CoreIoExec cfg.cid cZ1a sh₁ clks c1a sh₁ [] pcs10 :=
    fun clks hcl => (congrArg (fun x => CoreIoExec cfg.cid cZ1a sh₁ clks x sh₁ [] pcs10) (by
      rw [bioGetReg_x12, bioGetReg_x14, bioSetReg_x14, bioSetReg_x12]
      dsimp only [cZ1a, c1a, BioRegs.set]
      rw [ha0v, ha2v, ht10, hb0, hb2])).mp (hB10 clks hcl)
  obtain ⟨pcs11, hB11⟩ := r8_std_bfly_exec hok (pcBase := 0x254) (rA := .x13) (rB := .x15)
    (c₀ := c1a) (sh₀ := sh₁) (by omega) (by omega) (by decide) hoffLt (by simp) (by simp)
      (by decide)
    rfl hntL0 hnpL0 hx3L0 hx11L0 him₁ hChkSwar hChkL1.2.2.1 hChkL1.2.2.2.1
  let c1b : BioCoreState :=
    { c1a with pc := BitVec.ofNat 32 (0x260 + cfg.subrOff),
               regs := { c1a.regs with X1 := BitVec.ofNat 32 (0x258 + cfg.subrOff),
                                       X8 := t11, X9 := bvPlantardU (a3 &&& mlkemMask16Bv) z1a,
                                       X13 := b1, X15 := b3 } }
  have hB11' : ∀ clks, clks.length = 13 → CoreIoExec cfg.cid c1a sh₁ clks c1b sh₁ [] pcs11 :=
    fun clks hcl => (congrArg (fun x => CoreIoExec cfg.cid c1a sh₁ clks x sh₁ [] pcs11) (by
      rw [bioGetReg_x13, bioGetReg_x15, bioSetReg_x15, bioSetReg_x13]
      dsimp only [c1a, c1b, cZ1a, BioRegs.set]
      rw [ha1v, ha3v, ht11, hb1, hb3])).mp (hB11 clks hcl)
  have hP1Plus2 : cfg.roBase + BitVec.ofNat 32 (48 + 2 * idx1) + 2#32 =
      cfg.roBase + BitVec.ofNat 32 (48 + 2 * (idx1 + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hro := hok.roBaseEq
    have hmax := hok.maxBytesEq
    have htf := hok.imemLenLt
    unfold imemWordsOfImage at htf
    rw [List.length_append, packHalfwordsToWords32_length] at htf
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨_, hZ1b⟩ := load_ntt_zu_exec hok (pcBase := 0x260) (zOff := 2) (zIdx := idx1 + 1)
    (c₀ := c1b) (sh₀ := sh₁) (by omega) (by decide) (by omega) hi1 hoffLt rfl hntL0 hnpL0 hx2L0
    (by simpa [c1b, c1a, cZ1a, hx4L0] using hP1Plus2) hsp48₁ him₁ hChkZ.2.2.1
  let cZ1b : BioCoreState :=
    { c1b with pc := BitVec.ofNat 32 (0x26c + cfg.subrOff),
               regs := { c1b.regs with X8 := mlkemQInv32Bv }, eventMask := z1b }
  rw [hz1b] at hZ1b
  obtain ⟨pcs12, hB12⟩ := r8_std_bfly_exec hok (pcBase := 0x26c) (rA := .x5) (rB := .x7)
    (c₀ := cZ1b) (sh₀ := sh₁) (by omega) (by omega) (by decide) hoffLt (by simp) (by simp)
      (by decide)
    rfl hntL0 hnpL0 hx3L0 hx11L0 him₁ hChkSwar hChkL1.2.2.2.2.1 hChkL1.2.2.2.2.2.1
  let c1c : BioCoreState :=
    { cZ1b with pc := BitVec.ofNat 32 (0x278 + cfg.subrOff),
                regs := { cZ1b.regs with X1 := BitVec.ofNat 32 (0x270 + cfg.subrOff),
                                         X5 := b4, X7 := b6, X8 := t12,
                                         X9 := bvPlantardU (a6 &&& mlkemMask16Bv) z1b } }
  have hB12' : ∀ clks, clks.length = 13 → CoreIoExec cfg.cid cZ1b sh₁ clks c1c sh₁ [] pcs12 :=
    fun clks hcl => (congrArg (fun x => CoreIoExec cfg.cid cZ1b sh₁ clks x sh₁ [] pcs12) (by
      rw [bioGetReg_x5, bioGetReg_x7, bioSetReg_x7, bioSetReg_x5]
      dsimp only [cZ1b, c1c, c1b, c1a, cZ1a, BioRegs.set]
      rw [ha4v, ha6v, ht12, hb4, hb6])).mp (hB12 clks hcl)
  let p2Addr := cfg.roBase + BitVec.ofNat 32 (48 + 2 * idx2)
  let c1d1 : BioCoreState :=
    { c1c with pc := BitVec.ofNat 32 (0x27a + cfg.subrOff), regs := { c1c.regs with X9 := a7 } }
  let c1d2 : BioCoreState :=
    { c1c with pc := BitVec.ofNat 32 (0x1dc + cfg.subrOff),
               regs := { c1c.regs with X1 := BitVec.ofNat 32 (0x27c + cfg.subrOff), X9 := a7 } }
  have h1dEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x278 + cfg.subrOff, .ADD .x9 .x0 .x26, 2),
       (0x27a + cfg.subrOff, .JAL .x1 (.int64 (-158)), 2)] c1c sh₁ = some (c1d2, sh₁) :=
    evalBioBlockSafe_cons (c₁ := c1d1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x26, show c1c.gpioMask = a7 from ha7v, BitVec.zero_add,
        bioSetReg_x9, show c1c.pc = BitVec.ofNat 32 (0x278 + cfg.subrOff) from rfl,
        hShift 0x278 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c1d1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c1d2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub : (BitVec.ofNat 32 (0x27a + cfg.subrOff) + (-158 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x1dc + cfg.subrOff) :=
        bv32_shift_pc_sub 0x27a cfg.subrOff 158 (by omega) (by decide) hse (by decide) (by omega)
      rw [show c1d1.pc = BitVec.ofNat 32 (0x27a + cfg.subrOff) from rfl,
        hShift 0x27a 2 (by omega) (by omega) (by decide) (by decide), hSub, bioSetReg_x1]
      dsimp only [c1d1, c1d2, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨h1d, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c1c) (sh₀ := sh₁) hntL0 hnpL0 him₁ hChkL1.2.2.2.2.2.2.1 h1dEv
  have hSw13 :=
    swar_pl_exec hok hoffLt (c₀ := c1d2) (sh₀ := sh₁) rfl hntL0 hnpL0 hx3L0 hx11L0 him₁ hChkSwar
  let c1e0 : BioCoreState :=
    { c1d2 with pc := BitVec.ofNat 32 (0x27c + cfg.subrOff),
                regs := { c1d2.regs with X8 := t13,
                                         X9 := bvPlantardU (a7 &&& mlkemMask16Bv) z1b } }
  have hSw13' : ∀ clks, clks.length = 9 → CoreIoExec cfg.cid c1d2 sh₁ clks c1e0 sh₁ []
      ((swarPlOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1)) := by
    intro clks hcl
    have h := hSw13 clks hcl
    dsimp only [c1d2] at h
    rw [hEvenPc 0x27c (by omega) (by decide), ht13] at h
    exact h
  let c1e1 : BioCoreState :=
    { c1e0 with pc := BitVec.ofNat 32 (0x280 + cfg.subrOff), gpioMask := b7 }
  let c1e2 : BioCoreState :=
    { c1e0 with pc := BitVec.ofNat 32 (0x282 + cfg.subrOff),
                regs := { c1e0.regs with X4 := p2Addr }, gpioMask := b7 }
  let cL1 : BioCoreState :=
    { c1e0 with pc := BitVec.ofNat 32 (0x284 + cfg.subrOff),
                regs := { c1e0.regs with X4 := p2Addr, X6 := b5 }, gpioMask := b7 }
  have h1eEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x27c + cfg.subrOff, .SUB .x26 .x6 .x8, 4),
       (0x280 + cfg.subrOff, .LW .x4 ⟨.x2, .int64 40⟩, 2),
       (0x282 + cfg.subrOff, .ADD .x6 .x6 .x8, 2)] c1e0 sh₁ = some (cL1, sh₁) :=
    evalBioBlockSafe_cons (c₁ := c1e1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x6, bioGetReg_x8, show c1e0.regs.X6 = a5 from ha5v,
        show c1e0.regs.X8 = t13 from rfl, hb7, bioSetReg_x26,
        show c1e0.pc = BitVec.ofNat 32 (0x27c + cfg.subrOff) from rfl,
        hShift 0x27c 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := c1e2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show c1e1.regs.X2 = spInit from hx2L0,
        show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl, hsp40₁, bioSetReg_x4,
        show c1e1.pc = BitVec.ofNat 32 (0x280 + cfg.subrOff) from rfl,
        hShift 0x280 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c1e1, c1e2, BioRegs.set, p2Addr]) <|
    evalBioBlockSafe_cons (c₁ := cL1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x6, bioGetReg_x8, show c1e2.regs.X6 = a5 from ha5v,
        show c1e2.regs.X8 = t13 from rfl, hb5, bioSetReg_x6,
        show c1e2.pc = BitVec.ofNat 32 (0x282 + cfg.subrOff) from rfl,
        hShift 0x282 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c1e2, cL1, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨h1e, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := c1e0) (sh₀ := sh₁) hntL0 hnpL0 him₁ hChkL1.2.2.2.2.2.2.2 h1eEv
  -- Layer 2 + Epilogue (0x284..0x2e6)
  obtain ⟨c₁, _, _, hL2Exec, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx10₁, hx11₁,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ :=
    radix8_ct_layer2_epi_exec hok hi2 hoffLt (cL1 := cL1) (sh₁ := sh₁) (ra := c₀.regs.X1)
      rfl hntL0 hnpL0 hx2L0 hx3L0 rfl hx11L0 rfl rfl rfl rfl rfl rfl rfl rfl
      hz2a hz2b hz2c hz2d hsp28 hsp48₁ him₁ hChkSwar hChkZ.2.2.2 hChkL2 hChkEpi
  have hSeqL1 := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq
    (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hPro hL0Exec) hZ1a) hB10') hB11') hZ1b)
    hB12') h1d) (coreIoExec_seq hSw13' h1e)
  have hSeqAll := coreIoExec_seq hSeqL1 hL2Exec
  have hSpecEq : radix8CtSpec (nttZu idx0) (nttZu idx1) (nttZu (idx1 + 1))
      (nttZu idx2) (nttZu (idx2 + 1)) (nttZu (idx2 + 2)) (nttZu (idx2 + 3))
      ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ =
      ⟨b0 + bvSwarPl b1 z2a, b0 - bvSwarPl b1 z2a, b2 + bvSwarPl b3 z2b, b2 - bvSwarPl b3 z2b,
       b4 + bvSwarPl b5 z2c, b4 - bvSwarPl b5 z2c, b6 + bvSwarPl b7 z2d, b6 - bvSwarPl b7 z2d⟩ := by
    dsimp only [radix8CtSpec, swarCt]
    rw [hz0, hz1a, hz1b, hz2a, hz2b, hz2c, hz2d, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
      ht10, ht11, ht12, ht13, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hpa₁ : readBioWords cfg.cid sh₁ polyABase 128 = polyA :=
    (readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ (spInit + 28#32) c₀.regs.X1 polyABase 128
      (by decide) (by decide) (by decide)).trans hpa
  have hvb₁ : readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf :=
    (readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ (spInit + 28#32) c₀.regs.X1 vecBufBase 128
      (by decide) (by decide) (by decide)).trans hvb
  rw [hSpecEq]
  exact ⟨c₁, _, _, (fun clks hcl => by
      have h := hSeqAll clks hcl
      simp only [List.append_nil] at h
      exact h),
    hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx10₁.trans hx10L0, hx11₁,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, him₁, hSpOther, hpa₁, hvb₁⟩

theorem c1_radix8_checks :
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes (swarPlOps 0) = true ∧
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes
      [(0x1fc, .SW .x1 ⟨.x2, .int64 28⟩, 2), (0x1fe, .LW .x4 ⟨.x2, .int64 32⟩, 2)] = true ∧
    checkBioBlock (imgHwChunks c1Cfg.img) c1Cfg.maxBytes
      [(0x2e4, .LW .x1 ⟨.x2, .int64 28⟩, 2), (0x2e6, .JALR .x0 .x1 (.int64 0), 2)] = true := by
  decide

theorem c2_radix8_checks :
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes (swarPlOps 0x18) = true ∧
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      [(0x1fc + 0x18, .SW .x1 ⟨.x2, .int64 28⟩, 2), (0x1fe + 0x18, .LW .x4 ⟨.x2, .int64 32⟩, 2)] =
        true ∧
    checkBioBlock (imgHwChunks c2Cfg.img) c2Cfg.maxBytes
      [(0x2e4 + 0x18, .LW .x1 ⟨.x2, .int64 28⟩, 2), (0x2e6 + 0x18, .JALR .x0 .x1 (.int64 0), 2)] =
        true := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
