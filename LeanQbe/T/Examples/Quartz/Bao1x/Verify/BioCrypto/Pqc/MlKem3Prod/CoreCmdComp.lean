/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreSubrNttInvExec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreSubrCbdDecomp
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Composite Production Commands: CMD 4, CMD 10, CMD 14 (`MlKem3Prod.CoreCmdComp`)

Unified end-to-end `CoreStreamExec` proofs over `BioIsa.stepCore` for BOTH Core 1 (`c1Cfg`) and
Core 2 (`c2Cfg`) covering the three composite ML-KEM-768 commands:

1. **`.L_cbd_done` (`0x6b8..0x700 + subrOff → 0x20`):** runs `.L_ntt_poly_a`, optionally pins
   `POLY_A → VEC_BUF` (`flag & 2`), optionally accumulates `POLY_A += VEC_BUF` (`flag & 8`), and
   optionally encodes & pushes `POLY_A` via `.L_enc12_poly_a` (`flag & 4`), returning to `0x20`.
2. **CMD 4 (`.L_cmd_cbd_ntt`, `0x6ac + subrOff → 0x20`):** pops `flag` and 32 CBD words, runs
   `.L_cbd2_poly_a (mode = 0)` + `.L_cbd_done`, preserving `MlKemCoreInv`.
3. **CMD 14 (`.L_cmd_decomp_du_ntt_pin`, `0x940 + tailOff → 0x20`):** streams `d = 10`
   decompressed words via `.L_decomp_d (mode = 0)`, stores `flag = 2`, and jumps to `.L_cbd_done`
   (forward NTT + pin into `VEC_BUF`), preserving `MlKemCoreInv`.
4. **CMD 10 (`.L_cmd_intt_cbd_comp`, `0x880 + subrOff → 0x20`):** pops `arg = d` (`d ∈ {4, 10}`,
   `foFlag = 0`), runs `.L_intt_1c` → `.L_cbd2_poly_a (mode = 1)` → `.L_comp_pack (push mode)`,
   preserving `MlKemCoreInv`.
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

/-! ## 0. Functional Specifications for `.L_cbd_done`, CMD 4, CMD 10, CMD 14 -/

/-- Resulting `VEC_BUF` after `.L_cbd_done` given `flag`, input `polyA`, and prior `vecBuf`. -/
def cbdDoneVecBuf (flag : BitVec 32) (polyA vecBuf : List (BitVec 32)) : List (BitVec 32) :=
  if (flag &&& 2#32) != 0#32 then fwNttPolyA polyA else vecBuf

/-- Resulting `POLY_A` after `.L_cbd_done` given `flag`, input `polyA`, and prior `vecBuf`. -/
def cbdDonePolyA (flag : BitVec 32) (polyA vecBuf : List (BitVec 32)) : List (BitVec 32) :=
  let pNtt := fwNttPolyA polyA
  let vb1 := cbdDoneVecBuf flag polyA vecBuf
  if (flag &&& 8#32) != 0#32 then List.zipWith (· + ·) pNtt vb1 else pNtt

/-- FIFO IO trace emitted by `.L_cbd_done` (empty unless `flag & 4 ≠ 0`). -/
def cbdDoneIo (cfg : MlKemCoreCfg) (flag : BitVec 32) (polyA vecBuf : List (BitVec 32)) :
    List BioIoOp :=
  if (flag &&& 4#32) != 0#32 then
    (enc12PackWords (cbdDonePolyA flag polyA vecBuf)).map (BioIoOp.fifoPush cfg.fifoId) ++
      [.evWait cfg.waitMask 0xff000000#32]
  else []

theorem cbdDoneVecBuf_length (flag : BitVec 32) {polyA vecBuf : List (BitVec 32)}
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128) :
    (cbdDoneVecBuf flag polyA vecBuf).length = 128 := by
  unfold cbdDoneVecBuf
  split
  · rw [fwNttPolyA_length, hpaL]
  · exact hvbL

theorem cbdDonePolyA_length (flag : BitVec 32) {polyA vecBuf : List (BitVec 32)}
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128) :
    (cbdDonePolyA flag polyA vecBuf).length = 128 := by
  unfold cbdDonePolyA
  split
  · rw [List.length_zipWith, fwNttPolyA_length, hpaL, cbdDoneVecBuf_length flag hpaL hvbL]; simp
  · rw [fwNttPolyA_length, hpaL]

/-- Resulting `POLY_A` after CMD 10 (`.L_intt_1c` followed by `.L_cbd2_poly_a (mode = 1)`). -/
def cmd10PolyA (cbdWords polyA : List (BitVec 32)) : List (BitVec 32) :=
  c12Cbd2ApplyWords 1#32 0 cbdWords (fwInttPolyA polyA)

theorem decompRun_length (d start n : Nat) (acc : BitVec 32) (bits : Nat)
    (words polyA : List (BitVec 32)) :
    (decompRun d start n acc bits words polyA).1.length = polyA.length := by
  induction n generalizing start acc bits words polyA with
  | zero => rfl
  | succ k ih => unfold decompRun; dsimp only; rw [ih, setPolyHalf_length]

theorem cmd10PolyA_length (cbdWords : List (BitVec 32)) {polyA : List (BitVec 32)}
    (hpaL : polyA.length = 128) : (cmd10PolyA cbdWords polyA).length = 128 := by
  unfold cmd10PolyA; rw [c12Cbd2ApplyWords_length, fwInttPolyA_length, hpaL]

/-! ## 1. Pure Loops in `.L_cbd_done`: Copy (`POLY_A → VEC_BUF`) & Add (`POLY_A += VEC_BUF`) -/

def cbdCopyLoopOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x6cc + o, .LW .x10 ⟨.x11, .int64 0⟩, 2),
   (0x6ce + o, .SW .x10 ⟨.x12, .int64 0⟩, 2),
   (0x6d0 + o, .ADDI .x11 .x11 (.int64 4), 2),
   (0x6d2 + o, .ADDI .x12 .x12 (.int64 4), 2),
   (0x6d4 + o, .BNE .x11 .x15 (.int64 (-8)), 4)]

noncomputable def cbdAddLoopOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x6e8 + o, .LW .x10 ⟨.x11, .int64 0⟩, 2),
   (0x6ea + o, .LW .x14 ⟨.x12, .int64 0⟩, 2),
   (0x6ec + o, .ADD .x10 .x10 .x14, 2),
   (0x6ee + o, .SW .x10 ⟨.x11, .int64 0⟩, 2),
   (0x6f0 + o, .ADDI .x11 .x11 (.int64 4), 2),
   (0x6f2 + o, .ADDI .x12 .x12 (.int64 4), 2),
   (0x6f4 + o, .BNE .x11 .x15 (.int64 (-12)), 4)]

private theorem cbd_copy_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (k : Nat) (hk : k ≤ 128) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {polyA curVB : List (BitVec 32)} {flag : BitVec 32} (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x6cc + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx7 : c₀.regs.X7 = flag)
    (hx8 : c₀.regs.X8 = cfg.roBase) (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx11 : c₀.regs.X11 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = vecBufBase + BitVec.ofNat 32 (4 * k))
    (hx15 : c₀.regs.X15 = vecBufBase)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128) (hvbL : curVB.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = curVB)
    (hpref : ∀ i (hi : i < k), curVB[i]'(by rw [hvbL]; omega) = polyA[i]'(by rw [hpaL]; omega))
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbdCopyLoopOps cfg.subrOff) = true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks, clks.length = nSteps → CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      (k < 128 → c₁.pc = BitVec.ofNat 32 (0x6d8 + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X7 = flag ∧
      c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = polyA := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x710 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  induction hrem : 128 - k generalizing k c₀ sh₀ curVB with
  | zero =>
    have hkEq : k = 128 := by omega
    subst hkEq
    have hEq : curVB = polyA := List.ext_getElem (by omega) (fun i hi _ => hpref i (by omega))
    exact ⟨c₀, sh₀, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hnt, hnp, hx2, hx3, hx4, hx7, hx8, hx9, him, rfl, hpa,
        hvb.trans hEq⟩
  | succ r ih =>
    have hkLt : k < 128 := by omega
    obtain ⟨w, hw⟩ : ∃ x, polyA[k]'(by omega) = x := ⟨_, rfl⟩
    let addrA := polyABase + BitVec.ofNat 32 (4 * k)
    let addrV := vecBufBase + BitVec.ofNat 32 (4 * k)
    have hRa : bioReadWord32 cfg.cid sh₀ (addrA + (0 : Int64).toBitVec.setWidth 32) = w := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have h := readBioWords_getElem cfg.cid sh₀ polyABase hkLt
      simp only [hpa] at h; exact h.symm.trans hw
    have hVNat : addrV.toNat = 0xe00 + 4 * k := by
      simp [addrV, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hAddA : addrA + 4#32 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [addrA, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hAddV : addrV + 4#32 = vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [addrV, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hBne : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != vecBufBase) =
      decide (k + 1 < 128) := by
      by_cases hlt : k + 1 < 128
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have hk127 : k = 127 := by omega
        subst hk127; decide
    let sh1 := bioWriteWord32 cfg.cid sh₀ addrV w
    let x11N := polyABase + BitVec.ofNat 32 (4 * (k + 1))
    let x12N := vecBufBase + BitVec.ofNat 32 (4 * (k + 1))
    let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x6cc + cfg.subrOff else 0x6d8 + cfg.subrOff)
    let mk (pcO : Nat) (r10 r11 r12 : BitVec 32) : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                regs := { c₀.regs with X10 := r10, X11 := r11, X12 := r12 } }
    let c1 := mk 0x6ce w addrA addrV
    let c2 := mk 0x6d0 w addrA addrV
    let c3 := mk 0x6d2 w x11N addrV
    let c4 := mk 0x6d4 w x11N x12N
    let c5 : BioCoreState := { c4 with pc := nextPc }
    have hEv : evalBioBlockSafe cfg.cid spInit.toNat (cbdCopyLoopOps cfg.subrOff) c₀ sh₀ =
      some (c5, sh1) :=
      evalBioBlockSafe_cons (c₁ := c1) (sh₁ := sh₀) hpc (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc, bioGetReg_x11, hx11, hRa, bioSetReg_x10,
          hShift 0x6cc 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c1, mk, addrA, addrV, BioRegs.set]; rw [hx11, hx12]) <|
      evalBioBlockSafe_cons (c₁ := c2) (sh₁ := sh1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x10, show c1.regs.X12 = addrV from rfl, show c1.regs.X10 =
          w from rfl,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          ite_eq_left (by rw [hVNat]; simp [spInit]; omega), ite_eq_left (by rw [hVNat]; omega),
          show c1.pc = BitVec.ofNat 32 (0x6ce + cfg.subrOff) from rfl,
          hShift 0x6ce 2 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := c3) (sh₁ := sh1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, show c2.regs.X11 = addrA from rfl,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
          hAddA, bioSetReg_x11, show c2.pc = BitVec.ofNat 32 (0x6d0 + cfg.subrOff) from rfl,
          hShift 0x6d0 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c2, c3, mk, x11N, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c4) (sh₁ := sh1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, show c3.regs.X12 = addrV from rfl,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
          hAddV, bioSetReg_x12, show c3.pc = BitVec.ofNat 32 (0x6d2 + cfg.subrOff) from rfl,
          hShift 0x6d2 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c3, c4, mk, x12N, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c5) (sh₁ := sh1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, bioGetReg_x15, show c4.regs.X11 = x11N from rfl, show c4.regs.X15 =
          vecBufBase from hx15,
          hBne, show c4.pc = BitVec.ofNat 32 (0x6d4 + cfg.subrOff) from rfl]
        by_cases hlt : k + 1 < 128
        · have hBack : (BitVec.ofNat 32 (0x6d4 + cfg.subrOff) +
            (-8 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x6cc + cfg.subrOff) :=
            bv32_shift_pc_sub 0x6d4 cfg.subrOff 8 (by omega) (by decide) hse (by decide) (by omega)
          simp only [c5, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [c5, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x6d4 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hIter, _, _, him1⟩ :=
      coreIoExec_bioBlock hok (cbdCopyLoopOps cfg.subrOff) hnt hnp him hChk hEv
    have hsp1 : bioReadWord32 cfg.cid sh1 spInit = bioReadWord32 cfg.cid sh₀ spInit :=
      bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ addrV spInit w (by rw [hVNat]; omega) (by decide)
        (by rw [hVNat]; simp [spInit]; omega)
    have hpa1 : readBioWords cfg.cid sh1 polyABase 128 = polyA :=
      (readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ addrV w polyABase 128 (by rw [hVNat]; omega)
        (by decide) (by rw [hVNat]; simp [polyABase]; omega)).trans hpa
    have hvb1 : readBioWords cfg.cid sh1 vecBufBase 128 = curVB.set k w := by
      rw [← hvb]; exact readBioWords_bioWriteWord32_set cfg.cid sh₀ vecBufBase 128 k w (by decide)
        (by decide) hkLt
    have hpref1 : ∀ i (hi : i < k + 1), (curVB.set k w)[i]'(by simp [hvbL]; omega) =
      polyA[i]'(by rw [hpaL]; omega) := by
      intro i hi
      by_cases heq : i = k
      · subst heq; simp [hw]
      · rw [List.getElem_set_ne (by omega)]; exact hpref i (by omega)
    cases r with
    | zero =>
      have hk127 : k = 127 := by omega
      have hEq : curVB.set k w = polyA :=
        List.ext_getElem (by simp [hvbL, hpaL]) (fun i hi _ =>
          hpref1 i (by simp [hvbL] at hi; omega))
      refine ⟨c5, sh1, _, _, hIter, fun _ => by simp [c5, nextPc, hk127], hnt, hnp, hx2, hx3, hx4,
        hx7,
        hx8, hx9, him1, hsp1, hpa1, hvb1.trans hEq⟩
    | succ r' =>
      have hk1Lt : k + 1 < 128 := by omega
      obtain ⟨c₁, sh₁, _, _, hRest, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx71, hx81, hx91, him1',
        hsp1', hpa1', hvb1'⟩ :=
        ih (k + 1) (by omega) (c₀ := c5) (sh₀ := sh1) (curVB := curVB.set k w)
          (by simp [c5, nextPc, hk1Lt]) hnt hnp hx2 hx3 hx4 hx7 hx8 hx9 rfl rfl hx15 him1
          (by simp [hvbL]) hpa1 hvb1 hpref1 (by omega)
      have hSeq := coreIoExec_seq hIter hRest
      exact ⟨c₁, sh₁, _, _,
        (fun clks hcl => by have h := hSeq clks hcl; rw [List.append_nil] at h; exact h),
        fun _ => hpc1 hk1Lt, hnt1, hnp1, hx21, hx31, hx41, hx71, hx81, hx91, him1',
          hsp1'.trans hsp1, hpa1', hvb1'⟩

private theorem cbd_add_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (k : Nat) (hk : k ≤ 128) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {origPA curPA vecBuf : List (BitVec 32)} {flag : BitVec 32} (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x6e8 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx7 : c₀.regs.X7 = flag)
    (hx8 : c₀.regs.X8 = cfg.roBase) (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx11 : c₀.regs.X11 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = vecBufBase + BitVec.ofNat 32 (4 * k))
    (hx15 : c₀.regs.X15 = vecBufBase)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hOrigL : origPA.length = 128) (hpaL : curPA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hpref : ∀ i (hi : i < k), curPA[i]'(by rw [hpaL]; omega) = origPA[i]'(by rw [hOrigL]; omega) +
      vecBuf[i]'(by rw [hvbL]; omega))
    (hsuff : ∀ i (_hi1 : k ≤ i) (hi2 : i < 128), curPA[i]'(by rw [hpaL]; omega) =
      origPA[i]'(by rw [hOrigL]; omega))
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (cbdAddLoopOps cfg.subrOff) = true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks, clks.length = nSteps → CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      (k < 128 → c₁.pc = BitVec.ofNat 32 (0x6f8 + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X7 = flag ∧
      c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = List.zipWith (· + ·) origPA vecBuf ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x710 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  induction hrem : 128 - k generalizing k c₀ sh₀ curPA with
  | zero =>
    have hkEq : k = 128 := by omega
    subst hkEq
    have hEq : curPA = List.zipWith (· + ·) origPA vecBuf :=
      List.ext_getElem (by simp [hpaL, hOrigL, hvbL]) (fun i hi _ => by
        rw [List.getElem_zipWith]; exact hpref i (by omega))
    exact ⟨c₀, sh₀, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hnt, hnp, hx2, hx3, hx4, hx7, hx8, hx9, him, rfl, hpa.trans hEq,
        hvb⟩
  | succ r ih =>
    have hkLt : k < 128 := by omega
    obtain ⟨wa, hwa⟩ : ∃ x, origPA[k]'(by omega) = x := ⟨_, rfl⟩
    obtain ⟨wv, hwv⟩ : ∃ x, vecBuf[k]'(by omega) = x := ⟨_, rfl⟩
    obtain ⟨ws, hws⟩ : ∃ x, wa + wv = x := ⟨_, rfl⟩
    let addrA := polyABase + BitVec.ofNat 32 (4 * k)
    let addrV := vecBufBase + BitVec.ofNat 32 (4 * k)
    have hRa : bioReadWord32 cfg.cid sh₀ (addrA + (0 : Int64).toBitVec.setWidth 32) = wa := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have h := readBioWords_getElem cfg.cid sh₀ polyABase hkLt
      simp only [hpa] at h; exact h.symm.trans ((hsuff k (by omega) hkLt).trans hwa)
    have hRv : bioReadWord32 cfg.cid sh₀ (addrV + (0 : Int64).toBitVec.setWidth 32) = wv := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have h := readBioWords_getElem cfg.cid sh₀ vecBufBase hkLt
      simp only [hvb] at h; exact h.symm.trans hwv
    have hANat : addrA.toNat = 0xc00 + 4 * k := by
      simp [addrA, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hAddA : addrA + 4#32 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [addrA, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hAddV : addrV + 4#32 = vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [addrV, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hBne : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != vecBufBase) =
      decide (k + 1 < 128) := by
      by_cases hlt : k + 1 < 128
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have hk127 : k = 127 := by omega
        subst hk127; decide
    let sh1 := bioWriteWord32 cfg.cid sh₀ addrA ws
    let x11N := polyABase + BitVec.ofNat 32 (4 * (k + 1))
    let x12N := vecBufBase + BitVec.ofNat 32 (4 * (k + 1))
    let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x6e8 + cfg.subrOff else 0x6f8 + cfg.subrOff)
    let mk (pcO : Nat) (r10 r11 r12 r14 : BitVec 32) : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                regs := { c₀.regs with X10 := r10, X11 := r11, X12 := r12, X14 := r14 } }
    let c1 := mk 0x6ea wa addrA addrV c₀.regs.X14
    let c2 := mk 0x6ec wa addrA addrV wv
    let c3 := mk 0x6ee ws addrA addrV wv
    let c4 := mk 0x6f0 ws addrA addrV wv
    let c5 := mk 0x6f2 ws x11N addrV wv
    let c6 := mk 0x6f4 ws x11N x12N wv
    let c7 : BioCoreState := { c6 with pc := nextPc }
    have hEv : evalBioBlockSafe cfg.cid spInit.toNat (cbdAddLoopOps cfg.subrOff) c₀ sh₀ =
      some (c7, sh1) :=
      evalBioBlockSafe_cons (c₁ := c1) (sh₁ := sh₀) hpc (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc, bioGetReg_x11, hx11, hRa, bioSetReg_x10,
          hShift 0x6e8 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c1, mk, addrA, addrV, BioRegs.set]; rw [hx11, hx12]) <|
      evalBioBlockSafe_cons (c₁ := c2) (sh₁ := sh₀) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, show c1.regs.X12 = addrV from rfl, hRv, bioSetReg_x14,
          show c1.pc = BitVec.ofNat 32 (0x6ea + cfg.subrOff) from rfl,
          hShift 0x6ea 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c1, c2, mk, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c3) (sh₁ := sh₀) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x14, show c2.regs.X10 = wa from rfl, show c2.regs.X14 =
          wv from rfl,
          hws, bioSetReg_x10, show c2.pc = BitVec.ofNat 32 (0x6ec + cfg.subrOff) from rfl,
          hShift 0x6ec 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c2, c3, mk, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c4) (sh₁ := sh1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, bioGetReg_x10, show c3.regs.X11 = addrA from rfl, show c3.regs.X10 =
          ws from rfl,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          ite_eq_left (by rw [hANat]; simp [spInit]; omega), ite_eq_left (by rw [hANat]; omega),
          show c3.pc = BitVec.ofNat 32 (0x6ee + cfg.subrOff) from rfl,
          hShift 0x6ee 2 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := c5) (sh₁ := sh1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, show c4.regs.X11 = addrA from rfl,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
          hAddA, bioSetReg_x11, show c4.pc = BitVec.ofNat 32 (0x6f0 + cfg.subrOff) from rfl,
          hShift 0x6f0 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c4, c5, mk, x11N, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c6) (sh₁ := sh1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, show c5.regs.X12 = addrV from rfl,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
          hAddV, bioSetReg_x12, show c5.pc = BitVec.ofNat 32 (0x6f2 + cfg.subrOff) from rfl,
          hShift 0x6f2 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c5, c6, mk, x12N, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c7) (sh₁ := sh1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x11, bioGetReg_x15, show c6.regs.X11 = x11N from rfl, show c6.regs.X15 =
          vecBufBase from hx15,
          hBne, show c6.pc = BitVec.ofNat 32 (0x6f4 + cfg.subrOff) from rfl]
        by_cases hlt : k + 1 < 128
        · have hBack : (BitVec.ofNat 32 (0x6f4 + cfg.subrOff) +
            (-12 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x6e8 + cfg.subrOff) :=
            bv32_shift_pc_sub 0x6f4 cfg.subrOff 12 (by omega) (by decide) hse (by decide) (by omega)
          simp only [c7, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [c7, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x6f4 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hIter, _, _, him1⟩ :=
      coreIoExec_bioBlock hok (cbdAddLoopOps cfg.subrOff) hnt hnp him hChk hEv
    have ⟨hpa1, hvb1, hSp1⟩ := polyA_writeWord_frame (sh := sh₀) (base := k) 0 ws (by omega) hpa hvb
    have hpa1' : readBioWords cfg.cid sh1 polyABase 128 = curPA.set k ws := by
      simpa [sh1, addrA] using hpa1
    have hvb1' : readBioWords cfg.cid sh1 vecBufBase 128 = vecBuf := by
      simpa [sh1, addrA] using hvb1
    have hsp1 : bioReadWord32 cfg.cid sh1 spInit = bioReadWord32 cfg.cid sh₀ spInit := by
      simpa [sh1, addrA] using hSp1 0 (by omega) (by decide)
    have hpref1 : ∀ i (hi : i < k + 1), (curPA.set k ws)[i]'(by simp [hpaL]; omega) =
        origPA[i]'(by rw [hOrigL]; omega) + vecBuf[i]'(by rw [hvbL]; omega) := by
      intro i hi
      by_cases heq : i = k
      · subst heq; simp [← hws, ← hwa, ← hwv]
      · rw [List.getElem_set_ne (by omega)]; exact hpref i (by omega)
    have hsuff1 : ∀ i (hi1 : k + 1 ≤ i) (hi2 : i < 128),
      (curPA.set k ws)[i]'(by simp [hpaL]; omega) =
        origPA[i]'(by rw [hOrigL]; omega) := by
      intro i hi1 hi2; rw [List.getElem_set_ne (by omega)]; exact hsuff i (by omega) hi2
    cases r with
    | zero =>
      have hk127 : k = 127 := by omega
      have hEq : curPA.set k ws = List.zipWith (· + ·) origPA vecBuf :=
        List.ext_getElem (by simp [hpaL, hOrigL, hvbL]) (fun i hi _ => by
          rw [List.getElem_zipWith]; exact hpref1 i (by simp [hpaL] at hi; omega))
      refine ⟨c7, sh1, _, _, hIter, fun _ => by simp [c7, nextPc, hk127], hnt, hnp, hx2, hx3, hx4,
        hx7,
        hx8, hx9, him1, hsp1, hpa1'.trans hEq, hvb1'⟩
    | succ r' =>
      have hk1Lt : k + 1 < 128 := by omega
      obtain ⟨c₁, sh₁, _, _, hRest, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx71, hx81, hx91, him1',
        hsp1', hpa1'', hvb1''⟩ :=
        ih (k + 1) (by omega) (c₀ := c7) (sh₀ := sh1) (curPA := curPA.set k ws)
          (by simp [c7, nextPc, hk1Lt]) hnt hnp hx2 hx3 hx4 hx7 hx8 hx9 rfl rfl hx15 him1
          (by simp [hpaL]) hpa1' hvb1' hpref1 hsuff1 (by omega)
      have hSeq := coreIoExec_seq hIter hRest
      exact ⟨c₁, sh₁, _, _,
        (fun clks hcl => by have h := hSeq clks hcl; rw [List.append_nil] at h; exact h),
        fun _ => hpc1 hk1Lt, hnt1, hnp1, hx21, hx31, hx41, hx71, hx81, hx91, him1',
          hsp1'.trans hsp1, hpa1'', hvb1''⟩

/-! ## 2. Shared `.L_cbd_done` (`0x6b8..0x700 + subrOff → 0x20`) -/

def cbdDoneStaticOk (cfg : MlKemCoreCfg) : Prop :=
  let hws := imgHwChunks cfg.img; let m := cfg.maxBytes; let o := cfg.subrOff
  checkBioOpAt hws m (0x6b8 + o) (.JAL .x1 (.int64 (-976))) 2 = true ∧
  checkBioBlock hws m
    [(0x6ba + o, .LW .x7 ⟨.x2, .int64 8⟩, 2),
     (0x6bc + o, .ANDI .x10 .x7 (.int64 2), 4),
     (0x6c0 + o, .BEQ .x10 .x0 (.int64 24), 4)] = true ∧
  checkBioBlock hws m
    [(0x6c4 + o, .ADDI .x11 .x2 (.int64 64), 2),
     (0x6c6 + o, .ADDI .x12 .x2 (.int64 576), 2),
     (0x6c8 + o, .ADDI .x15 .x11 (.int64 512), 4)] = true ∧
  checkBioBlock hws m (cbdCopyLoopOps o) = true ∧
  checkBioBlock hws m
    [(0x6d8 + o, .ANDI .x10 .x7 (.int64 8), 4),
     (0x6dc + o, .BEQ .x10 .x0 (.int64 28), 4)] = true ∧
  checkBioBlock hws m
    [(0x6e0 + o, .ADDI .x11 .x2 (.int64 64), 2),
     (0x6e2 + o, .ADDI .x12 .x2 (.int64 576), 2),
     (0x6e4 + o, .ADDI .x15 .x11 (.int64 512), 4)] = true ∧
  checkBioBlock hws m (cbdAddLoopOps o) = true ∧
  checkBioBlock hws m
    [(0x6f8 + o, .ANDI .x10 .x7 (.int64 4), 4),
     (0x6fc + o, .BEQ .x10 .x0 (.int64 (-(Int64.ofNat (1756 + o)))), 4)] = true ∧
  checkBioOpAt hws m (0x700 + o) (.JAL .x0 (.int64 (-364))) 4 = true

theorem c1_cbdDoneStaticOk : cbdDoneStaticOk c1Cfg := by
  unfold cbdDoneStaticOk; repeat (first | refine And.intro ?_ ?_ | decide)

theorem c2_cbdDoneStaticOk : cbdDoneStaticOk c2Cfg := by
  unfold cbdDoneStaticOk; repeat (first | refine And.intro ?_ ?_ | decide)

/-- Complete `CoreStreamExec` for `.L_cbd_done` (`0x6b8 + subrOff → 0x20`) for ANY 32-bit `flag`
stored at `sp[8]`, covering all 8 combinations of `{pin (2), add (8), enc12 (4)}`. -/
theorem cbd_done_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag : BitVec 32} {polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x6b8 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hsp8 : bioReadWord32 cfg.cid sh₀ (spInit + 8#32) = flag)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hNttOk : nttFullStaticOk cfg) (hDoneOk : cbdDoneStaticOk cfg)
    (hEnc12 : ∀ {cE : BioCoreState} {shE : BioSharedState} {pE vE : List (BitVec 32)},
      cE.pc = BitVec.ofNat 32 (0x594 + cfg.subrOff) → cE.trapped = false → cE.pendingWb = none →
      cE.regs.X2 = spInit → cE.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cE.regs.X4 = mlkemQInv32Bv → cE.regs.X8 = cfg.roBase → cE.regs.X9 = mlkemMask16Bv →
      ImemMatchesImage (shE.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid shE spInit = BitVec.ofNat 32 phase →
      pE.length = 128 → vE.length = 128 →
      readBioWords cfg.cid shE polyABase 128 = pE → readBioWords cfg.cid shE vecBufBase 128 = vE →
      ∃ cF shF, CoreStreamExec cfg.cid cE shE
        ((enc12PackWords pE).map (BioIoOp.fifoPush cfg.fifoId) ++
          [.evWait cfg.waitMask 0xff000000#32]) cF shF ∧
        MlKemCoreInv cfg.cid cfg.img cfg.roBase cF shF phase pE vE) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ (cbdDoneIo cfg flag polyA vecBuf) c₁ sh₁ ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase
        (cbdDonePolyA flag polyA vecBuf) (cbdDoneVecBuf flag polyA vecBuf) := by
  rcases hDoneOk with ⟨hChkCall, hChkBit2, hChkCpH, hChkCpL, hChkBit8, hChkAdH, hChkAdL, hChkBit4,
    hChkEncJ⟩
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x710 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  -- 1. `c.jal .L_ntt_poly_a` at `0x6b8 + subrOff`
  let cCall : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x2e8 + cfg.subrOff),
              regs := c₀.regs.set .x1 (BitVec.ofNat 32 (0x6ba + cfg.subrOff)) }
  have hCall : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid c₀ sh₀ clks cCall sh₀ [] [BitVec.ofNat 32 (0x6b8 + cfg.subrOff)] :=
    coreIoExec_pureStep_at hok (0x6b8 +
      cfg.subrOff) (.JAL .x1 (.int64 (-976))) 2 hpc hnt hnp him hChkCall (by
      have hRa := hShift 0x6b8 2 (by omega) (by omega) (by decide) (by decide)
      have hTgt : (BitVec.ofNat 32 (0x6b8 + cfg.subrOff) + (-976 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x2e8 + cfg.subrOff) :=
        bv32_shift_pc_sub 0x6b8 cfg.subrOff 976 (by omega) (by decide) hse (by decide) (by omega)
      dsimp only [evalBioOp]; rw [hpc, hRa, hTgt, bioSetReg_x1])
  obtain ⟨cN, shN, _, _, hNtt, hpcN, hntN, hnpN, hx2N, hx3N, hx4N, hx8N, hx9N, himN,
    hsp0N, hsp8N, hpaN, hvbN⟩ :=
    ntt_poly_a_exec hok (c₀ := cCall) (sh₀ := sh₀) hoffLt rfl hnt hnp hx2 hx3 hx4 hx8 hx9 him hpaL
      hpa hvb hNttOk
  have hpcN' : cN.pc = BitVec.ofNat 32 (0x6ba + cfg.subrOff) := by
    rw [hpcN, show cCall.regs.X1 = BitVec.ofNat 32 (0x6ba + cfg.subrOff) from rfl]
    have h := bv32_nextPc_even (0x6ba + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    rw [BitVec.add_zero] at h; exact h
  obtain ⟨pNtt, hpNtt⟩ : ∃ x, fwNttPolyA polyA = x := ⟨_, rfl⟩
  have hpaN' : readBioWords cfg.cid shN polyABase 128 = pNtt := hpaN.trans hpNtt
  have hpNttL : pNtt.length = 128 := by rw [← hpNtt, fwNttPolyA_length, hpaL]
  have hsp0N' : bioReadWord32 cfg.cid shN spInit = BitVec.ofNat 32 phase := hsp0N.trans hsp0
  have hsp8N' : bioReadWord32 cfg.cid shN (spInit + 8#32) = flag := hsp8N.trans hsp8
  have sNtt : CoreStreamExec cfg.cid c₀ sh₀ [] cN shN := by
    have h := (CoreStreamExec.of_coreIoExec hCall).trans (CoreStreamExec.of_coreIoExec hNtt)
    rw [List.append_nil] at h; exact h
  -- 2. Test `flag &&& 2#32` (`0x6ba..0x6c0 -> 0x6c4 or 0x6d8`)
  let b2 : Bool := (flag &&& 2#32) != 0#32
  let cB2_1 : BioCoreState := { cN with pc := BitVec.ofNat 32 (0x6bc + cfg.subrOff),
                                        regs := { cN.regs with X7 := flag } }
  let cB2_2 : BioCoreState := { cB2_1 with pc := BitVec.ofNat 32 (0x6c0 + cfg.subrOff),
                                           regs := { cB2_1.regs with X10 := flag &&& 2#32 } }
  let cB2_3 : BioCoreState :=
    { cB2_2 with pc := BitVec.ofNat 32 ((if b2 then 0x6c4 else 0x6d8) + cfg.subrOff) }
  have hB2Ev : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x6ba + cfg.subrOff, .LW .x7 ⟨.x2, .int64 8⟩, 2),
       (0x6bc + cfg.subrOff, .ANDI .x10 .x7 (.int64 2), 4),
       (0x6c0 + cfg.subrOff, .BEQ .x10 .x0 (.int64 24), 4)] cN shN = some (cB2_3, shN) :=
    evalBioBlockSafe_cons (c₁ := cB2_1) (sh₁ := shN) hpcN' (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcN', bioGetReg_x2, hx2N, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, hsp8N',
        bioSetReg_x7, hShift 0x6ba 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cB2_1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cB2_2) (sh₁ := shN) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x7, show cB2_1.regs.X7 = flag from rfl, show (2 : Int64).toBitVec.setWidth 32 =
        2#32 from rfl,
        bioSetReg_x10, show cB2_1.pc = BitVec.ofNat 32 (0x6bc + cfg.subrOff) from rfl,
        hShift 0x6bc 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cB2_1, cB2_2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cB2_3) (sh₁ := shN) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x0, show cB2_2.regs.X10 = flag &&& 2#32 from rfl,
        show cB2_2.pc = BitVec.ofNat 32 (0x6c0 + cfg.subrOff) from rfl,
        show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl]
      by_cases h2 : (flag &&& 2#32) == 0#32
      · have hb2f : b2 = false := by simp [b2, bne, h2]
        simp only [cB2_3, hb2f, h2, Bool.false_eq_true, ↓reduceIte,
          hShift 0x6c0 24 (by omega) (by omega) (by decide) (by decide)]
      · have h2f : ((flag &&& 2#32) == 0#32) = false := Bool.eq_false_iff.mpr h2
        have hb2t : b2 = true := by simp [b2, bne, h2f]
        simp only [cB2_3, hb2t, h2f, Bool.false_eq_true, ↓reduceIte,
          hShift 0x6c0 4 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hB2, _, _, _⟩ := coreIoExec_bioBlock hok _ hntN hnpN himN hChkBit2 hB2Ev
  obtain ⟨vb1, hvb1Def⟩ : ∃ x, (if b2 then pNtt else vecBuf) = x := ⟨_, rfl⟩
  have hvb1L : vb1.length = 128 := by
    rw [← hvb1Def]; by_cases h : b2 = true <;> simp [h, hpNttL, hvbL]
  have hAfter2 : ∃ c2 sh2, CoreStreamExec cfg.cid cB2_3 shN [] c2 sh2 ∧
      c2.pc = BitVec.ofNat 32 (0x6d8 + cfg.subrOff) ∧ c2.trapped = false ∧ c2.pendingWb = none ∧
      c2.regs.X2 = spInit ∧ c2.regs.X3 = BitVec.ofNat 32 mlkemQ ∧ c2.regs.X4 = mlkemQInv32Bv ∧
      c2.regs.X7 = flag ∧ c2.regs.X8 = cfg.roBase ∧ c2.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh2.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh2 spInit = BitVec.ofNat 32 phase ∧
      readBioWords cfg.cid sh2 polyABase 128 = pNtt ∧ readBioWords cfg.cid sh2 vecBufBase 128 =
        vb1 := by
    by_cases hb2t : b2 = true
    · let cH1 : BioCoreState := { cB2_3 with pc := BitVec.ofNat 32 (0x6c6 + cfg.subrOff),
                                             regs := { cB2_3.regs with X11 := polyABase } }
      let cH2 : BioCoreState := { cH1 with pc := BitVec.ofNat 32 (0x6c8 + cfg.subrOff),
                                           regs := { cH1.regs with X12 := vecBufBase } }
      let cH3 : BioCoreState := { cH2 with pc := BitVec.ofNat 32 (0x6cc + cfg.subrOff),
                                           regs := { cH2.regs with X15 := vecBufBase } }
      have hpcB : cB2_3.pc = BitVec.ofNat 32 (0x6c4 + cfg.subrOff) := by simp [cB2_3, hb2t]
      have hHEv : evalBioBlockSafe cfg.cid spInit.toNat
          [(0x6c4 + cfg.subrOff, .ADDI .x11 .x2 (.int64 64), 2),
           (0x6c6 + cfg.subrOff, .ADDI .x12 .x2 (.int64 576), 2),
           (0x6c8 + cfg.subrOff, .ADDI .x15 .x11 (.int64 512), 4)] cB2_3 shN = some (cH3, shN) :=
        evalBioBlockSafe_cons (c₁ := cH1) (sh₁ := shN) hpcB (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpcB, bioGetReg_x2, hx2N, show spInit + (64 : Int64).toBitVec.setWidth 32 =
            polyABase by decide,
            bioSetReg_x11, hShift 0x6c4 2 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cH1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cH2) (sh₁ := shN) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x2, show cH1.regs.X2 = spInit from hx2N,
            show spInit + (576 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x12,
            show cH1.pc = BitVec.ofNat 32 (0x6c6 + cfg.subrOff) from rfl,
            hShift 0x6c6 2 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cH1, cH2, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cH3) (sh₁ := shN) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x11, show cH2.regs.X11 = polyABase from rfl,
            show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide,
              bioSetReg_x15,
            show cH2.pc = BitVec.ofNat 32 (0x6c8 + cfg.subrOff) from rfl,
            hShift 0x6c8 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cH2, cH3, BioRegs.set])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨hH, _, _, _⟩ := coreIoExec_bioBlock hok _ (c₀ := cB2_3) hntN hnpN himN hChkCpH hHEv
      obtain ⟨cC, shC, _, _, hCp, hpcC, hntC, hnpC, hx2C, hx3C, hx4C, hx7C, hx8C, hx9C, himC,
        hspC, hpaC, hvbC⟩ :=
        cbd_copy_loop_exec hok 0 (by omega) (c₀ := cH3) (sh₀ := shN) (polyA := pNtt)
          (curVB := vecBuf)
          (flag := flag) hoffLt rfl hntN hnpN hx2N hx3N hx4N rfl hx8N hx9N
          (by change polyABase = _; decide) (by change vecBufBase = _; decide) rfl himN hpNttL hvbL
          hpaN' hvbN (fun _ h => absurd h (by omega)) hChkCpL
      have hS := (CoreStreamExec.of_coreIoExec hH).trans (CoreStreamExec.of_coreIoExec hCp)
      rw [List.append_nil] at hS
      exact ⟨cC, shC, hS, hpcC (by omega), hntC, hnpC, hx2C, hx3C, hx4C, hx7C, hx8C, hx9C, himC,
        hspC.trans hsp0N', hpaC, hvbC.trans (by rw [← hvb1Def, hb2t]; rfl)⟩
    · have hb2f : b2 = false := by revert hb2t; cases b2 <;> simp
      exact ⟨cB2_3, shN, CoreStreamExec.refl _ _, by simp [cB2_3, hb2f], hntN, hnpN, hx2N, hx3N,
        hx4N,
        rfl, hx8N, hx9N, himN, hsp0N', hpaN', hvbN.trans (by rw [← hvb1Def, hb2f]; rfl)⟩
  obtain ⟨c2, sh2, s2, hpc2, hnt2, hnp2, hx2_2, hx3_2, hx4_2, hx7_2, hx8_2, hx9_2, him2, hsp0_2,
    hpa2, hvb2⟩ := hAfter2
  -- 3. Test `flag &&& 8#32` (`0x6d8..0x6dc -> 0x6e0 or 0x6f8`)
  let b8 : Bool := (flag &&& 8#32) != 0#32
  let cB8_1 : BioCoreState := { c2 with pc := BitVec.ofNat 32 (0x6dc + cfg.subrOff),
                                        regs := { c2.regs with X10 := flag &&& 8#32 } }
  let cB8_2 : BioCoreState :=
    { cB8_1 with pc := BitVec.ofNat 32 ((if b8 then 0x6e0 else 0x6f8) + cfg.subrOff) }
  have hB8Ev : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x6d8 + cfg.subrOff, .ANDI .x10 .x7 (.int64 8), 4),
       (0x6dc + cfg.subrOff, .BEQ .x10 .x0 (.int64 28), 4)] c2 sh2 = some (cB8_2, sh2) :=
    evalBioBlockSafe_cons (c₁ := cB8_1) (sh₁ := sh2) hpc2 (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc2, bioGetReg_x7, hx7_2, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        bioSetReg_x10, hShift 0x6d8 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cB8_1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cB8_2) (sh₁ := sh2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x0, show cB8_1.regs.X10 = flag &&& 8#32 from rfl,
        show cB8_1.pc = BitVec.ofNat 32 (0x6dc + cfg.subrOff) from rfl,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl]
      by_cases h8 : (flag &&& 8#32) == 0#32
      · have hb8f : b8 = false := by simp [b8, bne, h8]
        simp only [cB8_2, hb8f, h8, Bool.false_eq_true, ↓reduceIte,
          hShift 0x6dc 28 (by omega) (by omega) (by decide) (by decide)]
      · have h8f : ((flag &&& 8#32) == 0#32) = false := Bool.eq_false_iff.mpr h8
        have hb8t : b8 = true := by simp [b8, bne, h8f]
        simp only [cB8_2, hb8t, h8f, Bool.false_eq_true, ↓reduceIte,
          hShift 0x6dc 4 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hB8, _, _, _⟩ := coreIoExec_bioBlock hok _ hnt2 hnp2 him2 hChkBit8 hB8Ev
  obtain ⟨paFin, hpaFinDef⟩ : ∃ x, (if b8 then List.zipWith (· + ·) pNtt vb1 else pNtt) = x :=
    ⟨_, rfl⟩
  have hpaFinL : paFin.length = 128 := by
    rw [← hpaFinDef]; by_cases h : b8 = true <;> simp [h, List.length_zipWith, hpNttL, hvb1L]
  have hAfter8 : ∃ c3 sh3, CoreStreamExec cfg.cid cB8_2 sh2 [] c3 sh3 ∧
      c3.pc = BitVec.ofNat 32 (0x6f8 + cfg.subrOff) ∧ c3.trapped = false ∧ c3.pendingWb = none ∧
      c3.regs.X2 = spInit ∧ c3.regs.X3 = BitVec.ofNat 32 mlkemQ ∧ c3.regs.X4 = mlkemQInv32Bv ∧
      c3.regs.X7 = flag ∧ c3.regs.X8 = cfg.roBase ∧ c3.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh3.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh3 spInit = BitVec.ofNat 32 phase ∧
      readBioWords cfg.cid sh3 polyABase 128 = paFin ∧ readBioWords cfg.cid sh3 vecBufBase 128 =
        vb1 := by
    by_cases hb8t : b8 = true
    · let cH1 : BioCoreState := { cB8_2 with pc := BitVec.ofNat 32 (0x6e2 + cfg.subrOff),
                                             regs := { cB8_2.regs with X11 := polyABase } }
      let cH2 : BioCoreState := { cH1 with pc := BitVec.ofNat 32 (0x6e4 + cfg.subrOff),
                                           regs := { cH1.regs with X12 := vecBufBase } }
      let cH3 : BioCoreState := { cH2 with pc := BitVec.ofNat 32 (0x6e8 + cfg.subrOff),
                                           regs := { cH2.regs with X15 := vecBufBase } }
      have hpcB : cB8_2.pc = BitVec.ofNat 32 (0x6e0 + cfg.subrOff) := by simp [cB8_2, hb8t]
      have hHEv : evalBioBlockSafe cfg.cid spInit.toNat
          [(0x6e0 + cfg.subrOff, .ADDI .x11 .x2 (.int64 64), 2),
           (0x6e2 + cfg.subrOff, .ADDI .x12 .x2 (.int64 576), 2),
           (0x6e4 + cfg.subrOff, .ADDI .x15 .x11 (.int64 512), 4)] cB8_2 sh2 = some (cH3, sh2) :=
        evalBioBlockSafe_cons (c₁ := cH1) (sh₁ := sh2) hpcB (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [hpcB, bioGetReg_x2, hx2_2, show spInit + (64 : Int64).toBitVec.setWidth 32 =
            polyABase by decide,
            bioSetReg_x11, hShift 0x6e0 2 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cH1, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cH2) (sh₁ := sh2) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x2, show cH1.regs.X2 = spInit from hx2_2,
            show spInit + (576 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x12,
            show cH1.pc = BitVec.ofNat 32 (0x6e2 + cfg.subrOff) from rfl,
            hShift 0x6e2 2 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cH1, cH2, BioRegs.set]) <|
        evalBioBlockSafe_cons (c₁ := cH3) (sh₁ := sh2) rfl (by
          dsimp only [evalBioOpSafe, evalBioOp]
          rw [bioGetReg_x11, show cH2.regs.X11 = polyABase from rfl,
            show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide,
              bioSetReg_x15,
            show cH2.pc = BitVec.ofNat 32 (0x6e4 + cfg.subrOff) from rfl,
            hShift 0x6e4 4 (by omega) (by omega) (by decide) (by decide)]
          dsimp only [cH2, cH3, BioRegs.set])
        (evalBioBlockSafe_nil _ _ _ _)
      have ⟨hH, _, _, _⟩ := coreIoExec_bioBlock hok _ (c₀ := cB8_2) hnt2 hnp2 him2 hChkAdH hHEv
      obtain ⟨cA, shA, _, _, hAd, hpcA, hntA, hnpA, hx2A, hx3A, hx4A, hx7A, hx8A, hx9A, himA,
        hspA, hpaA, hvbA⟩ :=
        cbd_add_loop_exec hok 0 (by omega) (c₀ := cH3) (sh₀ := sh2) (origPA := pNtt) (curPA := pNtt)
          (vecBuf := vb1) (flag := flag) hoffLt rfl hnt2 hnp2 hx2_2 hx3_2 hx4_2 hx7_2 hx8_2 hx9_2
          (by change polyABase = _; decide) (by change vecBufBase = _; decide)
          rfl him2 hpNttL hpNttL
          hvb1L hpa2 hvb2 (fun _ h => absurd h (by omega)) (fun _ _ _ => rfl) hChkAdL
      have hS := (CoreStreamExec.of_coreIoExec hH).trans (CoreStreamExec.of_coreIoExec hAd)
      rw [List.append_nil] at hS
      exact ⟨cA, shA, hS, hpcA (by omega), hntA, hnpA, hx2A, hx3A, hx4A, hx7A, hx8A, hx9A, himA,
        hspA.trans hsp0_2, hpaA.trans (by rw [← hpaFinDef, hb8t]; rfl), hvbA⟩
    · have hb8f : b8 = false := by revert hb8t; cases b8 <;> simp
      exact ⟨cB8_2, sh2, CoreStreamExec.refl _ _, by simp [cB8_2, hb8f], hnt2, hnp2, hx2_2, hx3_2,
        hx4_2,
        hx7_2, hx8_2, hx9_2, him2, hsp0_2, hpa2.trans (by rw [← hpaFinDef, hb8f]; rfl), hvb2⟩
  obtain ⟨c3, sh3, s3, hpc3, hnt3, hnp3, hx2_3, hx3_3, hx4_3, hx7_3, hx8_3, hx9_3, him3, hsp0_3,
    hpa3, hvb3⟩ := hAfter8
  -- 4. Test `flag &&& 4#32` (`0x6f8..0x6fc -> 0x20 or 0x700 -> .L_enc12_poly_a`)
  let b4 : Bool := (flag &&& 4#32) != 0#32
  let cB4_1 : BioCoreState := { c3 with pc := BitVec.ofNat 32 (0x6fc + cfg.subrOff),
                                        regs := { c3.regs with X10 := flag &&& 4#32 } }
  let cB4_2 : BioCoreState :=
    { cB4_1 with pc := if b4 then BitVec.ofNat 32 (0x700 + cfg.subrOff) else 0x20#32 }
  have hB4Ev : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x6f8 + cfg.subrOff, .ANDI .x10 .x7 (.int64 4), 4),
       (0x6fc + cfg.subrOff, .BEQ .x10 .x0 (.int64 (-(Int64.ofNat (1756 + cfg.subrOff)))), 4)]
      c3 sh3 = some (cB4_2, sh3) :=
    evalBioBlockSafe_cons (c₁ := cB4_1) (sh₁ := sh3) hpc3 (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc3, bioGetReg_x7, hx7_3, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        bioSetReg_x10, hShift 0x6f8 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cB4_1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cB4_2) (sh₁ := sh3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x0, show cB4_1.regs.X10 = flag &&& 4#32 from rfl,
        show cB4_1.pc = BitVec.ofNat 32 (0x6fc + cfg.subrOff) from rfl]
      by_cases h4 : (flag &&& 4#32) == 0#32
      · have hb4f : b4 = false := by simp [b4, bne, h4]
        have hSub := bv32_pc_sub_imm (0x6fc + cfg.subrOff) (1756 + cfg.subrOff)
          (by omega) (by omega) (by omega) (by omega)
        rw [show 0x6fc + cfg.subrOff - (1756 + cfg.subrOff) = 0x20 by omega] at hSub
        simp only [cB4_2, hb4f, h4, Bool.false_eq_true, ↓reduceIte, hSub]
      · have h4f : ((flag &&& 4#32) == 0#32) = false := Bool.eq_false_iff.mpr h4
        have hb4t : b4 = true := by simp [b4, bne, h4f]
        simp only [cB4_2, hb4t, h4f, Bool.false_eq_true, ↓reduceIte,
          hShift 0x6fc 4 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hB4, _, _, _⟩ := coreIoExec_bioBlock hok _ hnt3 hnp3 him3 hChkBit4 hB4Ev
  have sTo4 : CoreStreamExec cfg.cid c₀ sh₀ [] cB4_2 sh3 := by
    have h := sNtt.trans ((CoreStreamExec.of_coreIoExec hB2).trans (s2.trans
      ((CoreStreamExec.of_coreIoExec hB8).trans (s3.trans (CoreStreamExec.of_coreIoExec hB4)))))
    simp only [List.append_nil] at h; exact h
  have hvbEq : vb1 = cbdDoneVecBuf flag polyA vecBuf := by
    rw [← hvb1Def, ← hpNtt]; rfl
  have hpaEq : paFin = cbdDonePolyA flag polyA vecBuf := by
    rw [← hpaFinDef, hvbEq, ← hpNtt]; rfl
  by_cases hb4t : b4 = true
  · let cEnc : BioCoreState := { cB4_2 with pc := BitVec.ofNat 32 (0x594 + cfg.subrOff) }
    have hpc700 : cB4_2.pc = BitVec.ofNat 32 (0x700 + cfg.subrOff) := by simp [cB4_2, hb4t]
    have hEncJ : ∀ clks, clks.length = 1 →
        CoreIoExec cfg.cid cB4_2 sh3 clks cEnc sh3 [] [BitVec.ofNat 32 (0x700 + cfg.subrOff)] :=
      coreIoExec_pureStep_at hok (0x700 +
        cfg.subrOff) (.JAL .x0 (.int64 (-364))) 4 hpc700 hnt3 hnp3 him3 hChkEncJ (by
        have hTgt : (BitVec.ofNat 32 (0x700 + cfg.subrOff) +
          (-364 : Int64).toBitVec.setWidth 32) &&&
            ~~~1#32 = BitVec.ofNat 32 (0x594 + cfg.subrOff) :=
          bv32_shift_pc_sub 0x700 cfg.subrOff 364 (by omega) (by decide) hse (by decide) (by omega)
        dsimp only [evalBioOp]; rw [hpc700, hTgt, bioSetReg_x0])
    obtain ⟨cF, shF, sEnc, hInvF⟩ :=
      hEnc12 (cE := cEnc) (shE := sh3) (pE := paFin) (vE := vb1) rfl hnt3 hnp3 hx2_3 hx3_3 hx4_3
        hx8_3 hx9_3 him3 hsp0_3 hpaFinL hvb1L hpa3 hvb3
    have hFull := sTo4.trans ((CoreStreamExec.of_coreIoExec hEncJ).trans sEnc)
    rw [List.nil_append, List.nil_append] at hFull
    have hIo : cbdDoneIo cfg flag polyA vecBuf =
        (enc12PackWords paFin).map (BioIoOp.fifoPush cfg.fifoId) ++
          [.evWait cfg.waitMask 0xff000000#32] := by
      unfold cbdDoneIo; rw [← hpaEq]; simp [b4] at hb4t; simp [hb4t]
    rw [hIo]; rw [hpaEq, hvbEq] at hInvF
    exact ⟨cF, shF, hFull, hInvF⟩
  · have hb4f : b4 = false := by revert hb4t; cases b4 <;> simp
    have hIo : cbdDoneIo cfg flag polyA vecBuf = [] := by
      unfold cbdDoneIo; simp [b4] at hb4f; simp [hb4f]
    rw [hIo]
    exact ⟨cB4_2, sh3, sTo4, by simp [cB4_2, hb4f], hnt3, hnp3, hx2_3, hx3_3, hx4_3, hx8_3, hx9_3,
      him3, hph, hsp0_3, by rw [← hpaEq]; exact hpaFinL, by rw [← hvbEq]; exact hvb1L,
      hpa3.trans hpaEq, hvb3.trans hvbEq⟩

/-! ## 3. CMD 4 (`.L_cmd_cbd_ntt`), CMD 14 (`.L_cmd_decomp_du_ntt_pin`), CMD 10
(`.L_cmd_intt_cbd_comp`) -/

/-- Complete end-to-end `CoreStreamExec` for **CMD 4** (`.L_cmd_cbd_ntt`, `0x6ac + subrOff → 0x20`).
-/
theorem cmd_cbd_ntt_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag : BitVec 32} {cbdWords polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100) (_hwL : cbdWords.length = 32)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x6ac + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (_hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (_hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkPop : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x6ac + cfg.subrOff)
      (.ADDI .x15 (fifoReg cfg.fifoId) (.int64 0)) 4 = true)
    (hChkPro : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x6b0 + cfg.subrOff, .SW .x15 ⟨.x2, .int64 8⟩, 2),
       (0x6b2 + cfg.subrOff, .ADDI .x15 .x0 (.int64 0), 2),
       (0x6b4 + cfg.subrOff, .JAL .x1 (.int64 (-1352)), 4)] = true)
    (hCbd : ∀ {cC : BioCoreState} {shC : BioSharedState},
      cC.pc = BitVec.ofNat 32 (0x16c + cfg.subrOff) → cC.trapped = false → cC.pendingWb = none →
      cC.regs.X2 = spInit → cC.regs.X3 = BitVec.ofNat 32 mlkemQ → cC.regs.X4 = mlkemQInv32Bv →
      cC.regs.X8 = cfg.roBase → cC.regs.X9 = mlkemMask16Bv → cC.regs.X15 = 0#32 →
      ImemMatchesImage (shC.imems.get cfg.cid) cfg.img →
      readBioWords cfg.cid shC polyABase 128 = polyA → readBioWords cfg.cid shC vecBufBase 128 =
        vecBuf →
      ∃ cD shD, CoreStreamExec cfg.cid cC shC (cbdWords.map (BioIoOp.fifoPop cfg.fifoId)) cD shD ∧
        cD.pc = cC.regs.X1 &&& ~~~1#32 ∧ cD.trapped = false ∧ cD.pendingWb = none ∧
        cD.regs.X2 = spInit ∧ cD.regs.X3 = BitVec.ofNat 32 mlkemQ ∧ cD.regs.X4 = mlkemQInv32Bv ∧
        cD.regs.X8 = cfg.roBase ∧ cD.regs.X9 = mlkemMask16Bv ∧
        ImemMatchesImage (shD.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid shD spInit = bioReadWord32 cfg.cid shC spInit ∧
        bioReadWord32 cfg.cid shD (spInit + 8#32) = bioReadWord32 cfg.cid shC (spInit + 8#32) ∧
        readBioWords cfg.cid shD polyABase 128 = c12Cbd2ApplyWords 0#32 0 cbdWords polyA ∧
        readBioWords cfg.cid shD vecBufBase 128 = vecBuf)
    (hDone : ∀ {cD : BioCoreState} {shD : BioSharedState} {pD : List (BitVec 32)},
      cD.pc = BitVec.ofNat 32 (0x6b8 + cfg.subrOff) → cD.trapped = false → cD.pendingWb = none →
      cD.regs.X2 = spInit → cD.regs.X3 = BitVec.ofNat 32 mlkemQ → cD.regs.X4 = mlkemQInv32Bv →
      cD.regs.X8 = cfg.roBase → cD.regs.X9 = mlkemMask16Bv →
      ImemMatchesImage (shD.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid shD spInit = BitVec.ofNat 32 phase →
      bioReadWord32 cfg.cid shD (spInit + 8#32) = flag →
      pD.length = 128 → readBioWords cfg.cid shD polyABase 128 = pD →
      readBioWords cfg.cid shD vecBufBase 128 = vecBuf →
      ∃ cF shF, CoreStreamExec cfg.cid cD shD (cbdDoneIo cfg flag pD vecBuf) cF shF ∧
        MlKemCoreInv cfg.cid cfg.img cfg.roBase cF shF phase
          (cbdDonePolyA flag pD vecBuf) (cbdDoneVecBuf flag pD vecBuf)) :
    let pCbd := c12Cbd2ApplyWords 0#32 0 cbdWords polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀
        (.fifoPop cfg.fifoId flag :: cbdWords.map (BioIoOp.fifoPop cfg.fifoId) ++
          cbdDoneIo cfg flag pCbd vecBuf) c₁ sh₁ ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase
        (cbdDonePolyA flag pCbd vecBuf) (cbdDoneVecBuf flag pCbd vecBuf) := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x710 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  -- 1. Pop `flag` into `x15` at `0x6ac + subrOff`
  let shIn := withFifoAndEvents sh₀ (fifoWithWord cfg.fifoId flag) 0#24
  have hPop1 := coreIoExec_fifoPop_addi_at hok (0x6ac + cfg.subrOff) 4 (c := c₀) (sh := shIn)
    (fid := cfg.fifoId) (rd := .x15) hpc hnt hnp him (by decide) (by decide)
    (fifoWithWord_entries cfg.fifoId flag) hChkPop
  have hPcPop : ((BitVec.ofNat 32 (0x6ac + cfg.subrOff) &&& ~~~1#32) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (0x6b0 + cfg.subrOff) := by
    rw [show BitVec.ofNat 32 (0x6ac + cfg.subrOff) &&& ~~~1#32 =
      BitVec.ofNat 32 (0x6ac + cfg.subrOff) from
      bv32_nextPc_even (0x6ac + cfg.subrOff) 0 (by omega) (by decide) (by omega) |> fun h =>
        by simpa using h]
    exact hShift 0x6ac 4 (by omega) (by omega) (by decide) (by decide)
  rw [hPcPop] at hPop1
  let cPop : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x6b0 + cfg.subrOff), regs := c₀.regs.set .x15 flag }
  let shPop := { shIn with fifos := shIn.fifos.set cfg.fifoId (shIn.fifos.get cfg.fifoId).pop.2 }
  -- 2. Store `flag` to `sp[8]`, set `x15 := 0`, `jal x1, .L_cbd2_poly_a`
  let shSt := bioWriteWord32 cfg.cid shPop (spInit + BitVec.ofNat 32 8) flag
  have hF8 :=
    stack_writeWord_frame (cid := cfg.cid) (sh := shPop) 8 flag (by omega) (by decide) hpa hvb
  let cP1 : BioCoreState := { cPop with pc := BitVec.ofNat 32 (0x6b2 + cfg.subrOff) }
  let cP2 : BioCoreState := { cP1 with pc := BitVec.ofNat 32 (0x6b4 + cfg.subrOff),
                                       regs := { cPop.regs with X15 := 0#32 } }
  let cP3 : BioCoreState :=
    { cP2 with pc := BitVec.ofNat 32 (0x16c + cfg.subrOff),
                                       regs :=
                { cP2.regs with X1 := BitVec.ofNat 32 (0x6b8 +
                                         cfg.subrOff) } }
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x6b0 + cfg.subrOff, .SW .x15 ⟨.x2, .int64 8⟩, 2),
       (0x6b2 + cfg.subrOff, .ADDI .x15 .x0 (.int64 0), 2),
       (0x6b4 + cfg.subrOff, .JAL .x1 (.int64 (-1352)), 4)] cPop shPop = some (cP3, shSt) :=
    evalBioBlockSafe_cons (c₁ := cP1) (sh₁ := shSt) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x15, show cPop.regs.X2 = spInit from hx2, show cPop.regs.X15 =
        flag from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl,
        ite_eq_left (by decide), ite_eq_left (by decide),
        show cPop.pc = BitVec.ofNat 32 (0x6b0 + cfg.subrOff) from rfl,
        hShift 0x6b0 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP2) (sh₁ := shSt) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, BitVec.zero_add, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        bioSetReg_x15, show cP1.pc = BitVec.ofNat 32 (0x6b2 + cfg.subrOff) from rfl,
        hShift 0x6b2 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, cP2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP3) (sh₁ := shSt) rfl (by
      have hRa := hShift 0x6b4 4 (by omega) (by omega) (by decide) (by decide)
      have hTgt : (BitVec.ofNat 32 (0x6b4 + cfg.subrOff) + (-1352 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x16c + cfg.subrOff) :=
        bv32_shift_pc_sub 0x6b4 cfg.subrOff 1352 (by omega) (by decide) hse (by decide) (by omega)
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [show cP2.pc = BitVec.ofNat 32 (0x6b4 + cfg.subrOff) from rfl, hRa, hTgt, bioSetReg_x1]
      dsimp only [cP2, cP3, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPro, _, _, himSt⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := cPop) (sh₀ := shPop) hnt hnp him hChkPro hProEv
  -- 3. `.L_cbd2_poly_a (mode = 0)` + `.L_cbd_done`
  obtain ⟨cD, shD, sCbd, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hsp0D, hsp8D, hpaD,
    hvbD⟩ :=
    hCbd (cC := cP3) (shC := shSt) rfl hnt hnp hx2 hx3 hx4 hx8 hx9 rfl himSt hF8.2.2.1 hF8.2.2.2
  have hpcD' : cD.pc = BitVec.ofNat 32 (0x6b8 + cfg.subrOff) := by
    rw [hpcD, show cP3.regs.X1 = BitVec.ofNat 32 (0x6b8 + cfg.subrOff) from rfl]
    have h := bv32_nextPc_even (0x6b8 + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    rw [BitVec.add_zero] at h; exact h
  have hsp0D' : bioReadWord32 cfg.cid shD spInit = BitVec.ofNat 32 phase :=
    hsp0D.trans ((hF8.2.1 0 (by omega) (by decide) (by omega)).trans hsp0)
  have hsp8D' : bioReadWord32 cfg.cid shD (spInit + 8#32) = flag := hsp8D.trans hF8.1
  obtain ⟨cF, shF, sDone, hInvF⟩ :=
    hDone (cD := cD) (shD := shD) (pD := c12Cbd2ApplyWords 0#32 0 cbdWords polyA) hpcD' hntD hnpD
      hx2D hx3D hx4D hx8D hx9D himD hsp0D' hsp8D' (by rw [c12Cbd2ApplyWords_length, hpaL]) hpaD hvbD
  have sAll :=
    (CoreStreamExec.env (sh₀ := sh₀) (sh₀' := shIn) rfl rfl
      (CoreStreamExec.of_coreIoExec hPop1)).trans
      ((CoreStreamExec.of_coreIoExec hPro).trans (sCbd.trans sDone))
  rw [List.nil_append] at sAll
  exact ⟨cF, shF, sAll, hInvF⟩

/-- Single-step pure `CoreIoExec` for a 16-bit compressed instruction anywhere in `.text`,
including the final 2-byte instruction at `pc = maxBytes - 2` (where `bioDecode` depends only on
the low 16 bits since `lo16.extractLsb' 0 2 ≠ 3#2`). -/
private theorem coreIoExec_c16_pure_at {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c c' : BioCoreState} {sh sh' : BioSharedState} (pc : Nat) (op : Operation)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hpcEven : pc % 2 = 0) (hlt : pc + 2 ≤ cfg.maxBytes)
    (hchk : let lo := chunksGetHw (imgHwChunks cfg.img) (pc / 2)
            (lo.extractLsb' 0 2 != 3#2) &&
            (match bioDecode lo 0#32 with
             | some d => bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = 2)
             | none => false) && opUsesOnlyRv32eScratchRegs op = true)
    (hev : evalBioOp cfg.cid op 2 c sh = some (c', sh')) :
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks c' sh' [] [BitVec.ofNat 32 pc] := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
  rcases hchk with ⟨⟨hcomp, hdec0⟩, hscr⟩
  have htf := hok.textFit; rw [packHalfwordsToWords32_length] at htf
  have hmb := hok.maxBytesEq
  have hlt32 : pc < 2 ^ 32 := by omega
  have heven : c.pc &&& ~~~1#32 = c.pc := by
    rw [hpc]
    have hmod : (BitVec.ofNat 32 pc).toNat % 2 = 0 := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hpcEven]
    wnf_omega
  have hloEq : bioFetchHalf cfg.cid sh (c.pc &&& ~~~1#32) =
    chunksGetHw (imgHwChunks cfg.img) (pc / 2) := by
    rw [heven, hpc]
    have hcode := imemMatchesImage_codeMatches him hok.textFit
    have hImgSz : (imgTextBytes cfg.img).size = 2 * cfg.img.textHalfwords.length := by
      rw [imgTextBytes_size]; have := hok.textEven; omega
    have hByte : ∀ k < 2, bioReadByte cfg.cid sh (BitVec.ofNat 32 (pc + k)) =
        (byteAt (imgTextBytes cfg.img) (pc + k)).toBitVec := fun k hk => by
      have ha : BitVec.ofNat 32 (pc + k) = 0#32 + BitVec.ofNat 32 (pc + k) := by simp
      rw [ha]; exact hcode.2.2 (pc + k) (by rw [hImgSz]; omega)
    have hpcMod : (BitVec.ofNat 32 pc).toNat = pc := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
    have hw : bioReadWord32 cfg.cid sh (BitVec.ofNat 32 pc + 1#32) =
        bioReadWord32 cfg.cid sh (BitVec.ofNat 32 pc) := by
      unfold bioReadWord32 routeAddr
      rw [show (BitVec.ofNat 32 pc + 1#32) &&& ~~~3#32 = BitVec.ofNat 32 pc &&& ~~~3#32 by
        have hp2 : (BitVec.ofNat 32 pc).toNat % 2 = 0 := by rw [hpcMod]; exact hpcEven
        wnf_omega]
    have hRead : bioReadHalf cfg.cid sh (BitVec.ofNat 32 pc) =
        bioReadByte cfg.cid sh (BitVec.ofNat 32 (pc + 1)) ++
          bioReadByte cfg.cid sh (BitVec.ofNat 32 pc) := by
      have h1 : BitVec.ofNat 32 pc + 1#32 = BitVec.ofNat 32 (pc + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [← h1]; unfold bioReadHalf bioReadByte; rw [hw]
      have hmod0 : (BitVec.extractLsb' 0 2 (BitVec.ofNat 32 pc)).toNat = pc % 4 := by
        simp [BitVec.extractLsb', hpcMod]
      have hmod1 : (BitVec.extractLsb' 0 2 (BitVec.ofNat 32 pc + 1#32)).toNat = (pc + 1) % 4 := by
        simp [BitVec.extractLsb', BitVec.toNat_add, hpcMod]
      have hbit1 : (BitVec.ofNat 32 pc).getLsbD 1 = decide (pc % 4 = 2) := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hpcMod]
        have : pc / 2 % 2 = 1 ↔ pc % 4 = 2 := by omega
        by_cases h : pc % 4 = 2 <;> simp [h, show pc / 2 % 2 = 1 ↔ pc % 4 = 2 by omega]
      rw [hmod0, hmod1, hbit1]
      by_cases h4 : pc % 4 = 2
      · have h41 : (pc + 1) % 4 = 3 := by omega
        simp only [h4, h41, decide_true, ↓reduceIte]; wnf_omega
      · have h40 : pc % 4 = 0 := by omega
        have h41 : (pc + 1) % 4 = 1 := by omega
        simp only [h40, h41, show decide (0 = 2) = false by decide, Bool.false_eq_true,
          ↓reduceIte]; wnf_omega
    have hB0 : bioReadByte cfg.cid sh (BitVec.ofNat 32 pc) =
        (byteAt (imgTextBytes cfg.img) pc).toBitVec := by
      simpa using hByte 0 (by omega)
    change bioReadHalf cfg.cid sh (BitVec.ofNat 32 pc) = _
    rw [hRead, hByte 1 (by omega), hB0,
      byteAt_imgTextBytes_eq cfg.img (pc + 1) hok.textEven (by omega),
      byteAt_imgTextBytes_eq cfg.img pc hok.textEven (by omega),
      show (pc + 1) / 2 = pc / 2 by omega, show (pc + 1) % 2 = 1 by omega, show pc % 2 = 0 by omega]
    generalize chunksGetHw (imgHwChunks cfg.img) (pc / 2) = v
    wnf_omega
  have hDecEq : bioDecode (bioFetchHalf cfg.cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cfg.cid sh (c.pc &&& ~~~1#32)) =
      bioDecode (chunksGetHw (imgHwChunks cfg.img) (pc / 2)) 0#32 := by
    rw [hloEq]; unfold bioDecode
    have hnf : ((chunksGetHw (imgHwChunks cfg.img) (pc / 2)).extractLsb' 0 2 == 3#2) = false := by
      simp [hcomp]
    simp [hnf]
  cases hd : bioDecode (chunksGetHw (imgHwChunks cfg.img) (pc / 2)) 0#32 with
  | none => rw [hd] at hdec0; cases hdec0
  | some d =>
    rw [hd] at hdec0 hDecEq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec0
    rcases hdec0 with ⟨⟨hwf, hopEq⟩, hszEq⟩
    refine coreIoExec_one fun clk => ?_
    have h := coreIoExec_evalBioOp clk hnt hnp heven hDecEq hwf (hopEq ▸ hscr) (hopEq ▸ hszEq ▸ hev)
    rwa [hpc] at h

/-- Complete end-to-end `CoreStreamExec` for **CMD 14** (`.L_cmd_decomp_du_ntt_pin`,
`0x940 + tailOff → 0x20`): streams `d = 10` decompressed words into `POLY_A`, runs forward NTT,
and pins the result into `VEC_BUF` (`flag = 2`), returning to `0x20` with `MlKemCoreInv`! -/
theorem cmd_decomp_du_ntt_pin_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100) (htailLt : cfg.tailOff < 0x100) (hle : cfg.subrOff ≤ cfg.tailOff)
    (_hwsLen : 32 * words.length ≥ 2560)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x940 + cfg.tailOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (_hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (_hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkPre : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x940 + cfg.tailOff, .ADDI .x10 .x0 (.int64 10), 2),
       (0x942 + cfg.tailOff, .ADDI .x15 .x0 (.int64 0), 2),
       (0x944 + cfg.tailOff, .JAL .x1 (.int64 (-(Int64.ofNat (2144 + cfg.tailOff - cfg.subrOff)))),
         4)] = true)
    (hChkPost : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x948 + cfg.tailOff, .ADDI .x10 .x0 (.int64 2), 4),
       (0x94c + cfg.tailOff, .SW .x10 ⟨.x2, .int64 8⟩, 2)] = true)
    (hEndFit : 0x94e + cfg.tailOff + 2 ≤ cfg.maxBytes)
    (hChkEnd : let lo := chunksGetHw (imgHwChunks cfg.img) ((0x94e + cfg.tailOff) / 2)
      let op := Operation.JAL .x0 (.int64 (-(Int64.ofNat (662 + cfg.tailOff - cfg.subrOff))))
      (lo.extractLsb' 0 2 != 3#2) &&
      (match bioDecode lo 0#32 with
       | some d => bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = 2)
       | none => false) && opUsesOnlyRv32eScratchRegs op = true)
    (hDecomp : ∀ {cD : BioCoreState} {shD : BioSharedState},
      cD.pc = BitVec.ofNat 32 (0xe4 + cfg.subrOff) → cD.trapped = false → cD.pendingWb = none →
      cD.regs.X2 = spInit → cD.regs.X3 = BitVec.ofNat 32 mlkemQ → cD.regs.X4 = mlkemQInv32Bv →
      cD.regs.X8 = cfg.roBase → cD.regs.X9 = mlkemMask16Bv →
      cD.regs.X10 = 10#32 → cD.regs.X15 = 0#32 →
      ImemMatchesImage (shD.imems.get cfg.cid) cfg.img →
      readBioWords cfg.cid shD polyABase 128 = polyA → readBioWords cfg.cid shD vecBufBase 128 =
        vecBuf →
      let res := decompRun 10 0 256 0#32 0 words polyA
      ∃ cE shE, CoreStreamExec cfg.cid cD shD (res.2.map (BioIoOp.fifoPop cfg.fifoId)) cE shE ∧
        cE.pc = cD.regs.X1 &&& ~~~1#32 ∧ cE.trapped = false ∧ cE.pendingWb = none ∧
        cE.regs.X2 = spInit ∧ cE.regs.X3 = BitVec.ofNat 32 mlkemQ ∧ cE.regs.X4 = mlkemQInv32Bv ∧
        cE.regs.X8 = cfg.roBase ∧ cE.regs.X9 = mlkemMask16Bv ∧
        ImemMatchesImage (shE.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid shE spInit = bioReadWord32 cfg.cid shD spInit ∧
        readBioWords cfg.cid shE polyABase 128 = res.1 ∧
        readBioWords cfg.cid shE vecBufBase 128 = vecBuf)
    (hDone : ∀ {cD : BioCoreState} {shD : BioSharedState} {pD : List (BitVec 32)},
      cD.pc = BitVec.ofNat 32 (0x6b8 + cfg.subrOff) → cD.trapped = false → cD.pendingWb = none →
      cD.regs.X2 = spInit → cD.regs.X3 = BitVec.ofNat 32 mlkemQ → cD.regs.X4 = mlkemQInv32Bv →
      cD.regs.X8 = cfg.roBase → cD.regs.X9 = mlkemMask16Bv →
      ImemMatchesImage (shD.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid shD spInit = BitVec.ofNat 32 phase →
      bioReadWord32 cfg.cid shD (spInit + 8#32) = 2#32 →
      pD.length = 128 → readBioWords cfg.cid shD polyABase 128 = pD →
      readBioWords cfg.cid shD vecBufBase 128 = vecBuf →
      ∃ cF shF, CoreStreamExec cfg.cid cD shD (cbdDoneIo cfg 2#32 pD vecBuf) cF shF ∧
        MlKemCoreInv cfg.cid cfg.img cfg.roBase cF shF phase
          (cbdDonePolyA 2#32 pD vecBuf) (cbdDoneVecBuf 2#32 pD vecBuf)) :
    let res := decompRun 10 0 256 0#32 0 words polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ (res.2.map (BioIoOp.fifoPop cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase (fwNttPolyA res.1) (fwNttPolyA res.1) :=
        by
  have hte := hok.tailOffEven; have hse := hok.subrOffEven
  have hShiftT : ∀ a sz, a < 0x980 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.tailOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.tailOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.tailOff sz h2 hte hs2 (by omega)
  let c1 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x942 + cfg.tailOff),
                                     regs := { c₀.regs with X10 := 10#32 } }
  let c2 : BioCoreState := { c1 with pc := BitVec.ofNat 32 (0x944 + cfg.tailOff),
                                     regs := { c1.regs with X15 := 0#32 } }
  let c3 : BioCoreState :=
    { c2 with pc := BitVec.ofNat 32 (0xe4 + cfg.subrOff),
                                     regs :=
                { c2.regs with X1 := BitVec.ofNat 32 (0x948 +
                                       cfg.tailOff) } }
  have hPreEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x940 + cfg.tailOff, .ADDI .x10 .x0 (.int64 10), 2),
       (0x942 + cfg.tailOff, .ADDI .x15 .x0 (.int64 0), 2),
       (0x944 + cfg.tailOff, .JAL .x1 (.int64 (-(Int64.ofNat (2144 + cfg.tailOff - cfg.subrOff)))),
         4)]
      c₀ sh₀ = some (c3, sh₀) :=
    evalBioBlockSafe_cons (c₁ := c1) (sh₁ := sh₀) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x0, BitVec.zero_add, show (10 : Int64).toBitVec.setWidth 32 =
        10#32 from rfl,
        bioSetReg_x10, hShiftT 0x940 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c2) (sh₁ := sh₀) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, BitVec.zero_add, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        bioSetReg_x15, show c1.pc = BitVec.ofNat 32 (0x942 + cfg.tailOff) from rfl,
        hShiftT 0x942 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c1, c2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c3) (sh₁ := sh₀) rfl (by
      have hRa := hShiftT 0x944 4 (by omega) (by omega) (by decide) (by decide)
      have hSub := bv32_pc_sub_imm (0x944 + cfg.tailOff) (2144 + cfg.tailOff - cfg.subrOff)
        (by omega) (by omega) (by omega) (by omega)
      rw [show 0x944 + cfg.tailOff - (2144 + cfg.tailOff - cfg.subrOff) = 0xe4 +
        cfg.subrOff by omega] at hSub
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [show c2.pc = BitVec.ofNat 32 (0x944 + cfg.tailOff) from rfl, hRa, hSub, bioSetReg_x1]
      dsimp only [c2, c3, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPre, _, _, _⟩ := coreIoExec_bioBlock hok _ hnt hnp him hChkPre hPreEv
  obtain ⟨cE, shE, sDec, hpcE, hntE, hnpE, hx2E, hx3E, hx4E, hx8E, hx9E, himE, hsp0E, hpaE, hvbE⟩ :=
    hDecomp (cD := c3) (shD := sh₀) rfl hnt hnp hx2 hx3 hx4 hx8 hx9 rfl rfl him hpa hvb
  have hpcE' : cE.pc = BitVec.ofNat 32 (0x948 + cfg.tailOff) := by
    rw [hpcE, show c3.regs.X1 = BitVec.ofNat 32 (0x948 + cfg.tailOff) from rfl]
    have h := bv32_nextPc_even (0x948 + cfg.tailOff) 0 (by omega) (by decide) (by omega)
    rw [BitVec.add_zero] at h; exact h
  let shSt := bioWriteWord32 cfg.cid shE (spInit + BitVec.ofNat 32 8) 2#32
  have hF8 :=
    stack_writeWord_frame (cid := cfg.cid) (sh := shE) 8 2#32 (by omega) (by decide) hpaE hvbE
  let cP1 : BioCoreState := { cE with pc := BitVec.ofNat 32 (0x94c + cfg.tailOff),
                                      regs := { cE.regs with X10 := 2#32 } }
  let cP2 : BioCoreState := { cP1 with pc := BitVec.ofNat 32 (0x94e + cfg.tailOff) }
  let cP3 : BioCoreState := { cP2 with pc := BitVec.ofNat 32 (0x6b8 + cfg.subrOff) }
  have hPostEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x948 + cfg.tailOff, .ADDI .x10 .x0 (.int64 2), 4),
       (0x94c + cfg.tailOff, .SW .x10 ⟨.x2, .int64 8⟩, 2)]
      cE shE = some (cP2, shSt) :=
    evalBioBlockSafe_cons (c₁ := cP1) (sh₁ := shE) hpcE' (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcE', bioGetReg_x0, BitVec.zero_add, show (2 : Int64).toBitVec.setWidth 32 =
        2#32 from rfl,
        bioSetReg_x10, hShiftT 0x948 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP2) (sh₁ := shSt) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x10, show cP1.regs.X2 = spInit from hx2E, show cP1.regs.X10 =
        2#32 from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl,
        ite_eq_left (by decide), ite_eq_left (by decide),
        show cP1.pc = BitVec.ofNat 32 (0x94c + cfg.tailOff) from rfl,
        hShiftT 0x94c 2 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPost, _, _, himSt⟩ := coreIoExec_bioBlock hok _ hntE hnpE himE hChkPost hPostEv
  have hEndJ := coreIoExec_c16_pure_at hok (0x94e + cfg.tailOff)
    (.JAL .x0 (.int64 (-(Int64.ofNat (662 + cfg.tailOff - cfg.subrOff)))))
    (c := cP2) (c' := cP3) (sh := shSt) (sh' := shSt) rfl hntE hnpE himSt (by omega) hEndFit hChkEnd
      (by
      have hSub := bv32_pc_sub_imm (0x94e + cfg.tailOff) (662 + cfg.tailOff - cfg.subrOff)
        (by omega) (by omega) (by omega) (by omega)
      rw [show 0x94e + cfg.tailOff - (662 + cfg.tailOff - cfg.subrOff) = 0x6b8 +
        cfg.subrOff by omega] at hSub
      dsimp only [evalBioOp]
      rw [show cP2.pc = BitVec.ofNat 32 (0x94e + cfg.tailOff) from rfl, hSub, bioSetReg_x0])
  obtain ⟨cF, shF, sDone, hInvF⟩ :=
    hDone (cD := cP3) (shD := shSt) (pD := (decompRun 10 0 256 0#32 0 words polyA).1) rfl hntE hnpE
      hx2E hx3E hx4E hx8E hx9E himSt
        ((hF8.2.1 0 (by omega) (by decide) (by omega)).trans (hsp0E.trans hsp0))
      hF8.1 (by rw [decompRun_length, hpaL]) hF8.2.2.1 hF8.2.2.2
  have hIo2 : cbdDoneIo cfg 2#32 (decompRun 10 0 256 0#32 0 words polyA).1 vecBuf = [] := by
    unfold cbdDoneIo; simp [show ((2#32 : BitVec 32) &&& 4#32) = 0#32 by decide]
  have hPa2 : cbdDonePolyA 2#32 (decompRun 10 0 256 0#32 0 words polyA).1 vecBuf =
      fwNttPolyA (decompRun 10 0 256 0#32 0 words polyA).1 := by
    unfold cbdDonePolyA; simp [show ((2#32 : BitVec 32) &&& 8#32) = 0#32 by decide]
  have hVb2 : cbdDoneVecBuf 2#32 (decompRun 10 0 256 0#32 0 words polyA).1 vecBuf =
      fwNttPolyA (decompRun 10 0 256 0#32 0 words polyA).1 := by
    unfold cbdDoneVecBuf; simp
  rw [hIo2] at sDone; rw [hPa2, hVb2] at hInvF
  have sAll := (CoreStreamExec.of_coreIoExec hPre).trans
    (sDec.trans ((CoreStreamExec.of_coreIoExec hPost).trans
      ((CoreStreamExec.of_coreIoExec hEndJ).trans sDone)))
  simp only [List.nil_append, List.append_nil] at sAll
  exact ⟨cF, shF, sAll, hInvF⟩

/-- Complete end-to-end `CoreStreamExec` for **CMD 10** (`.L_cmd_intt_cbd_comp`,
`0x880 + subrOff → 0x20`, push mode `foFlag = 0`, `d ∈ {4, 10}`): runs `.L_intt_1c` →
`.L_cbd2_poly_a (mode = 1)` → `.L_comp_pack` and returns to `0x20` with `MlKemCoreInv`! -/
theorem cmd_intt_cbd_comp_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase d : Nat}
    {cbdWords polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10) (hoffLt : cfg.subrOff < 0x100) (_hwL : cbdWords.length = 32)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x880 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (_hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (_hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkPop : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes (0x880 + cfg.subrOff)
      (.ADD .x10 .x0 (fifoReg cfg.fifoId)) 2 = true)
    (hChkSt : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x882 + cfg.subrOff, .SW .x10 ⟨.x2, .int64 8⟩, 2),
       (0x884 + cfg.subrOff, .JAL .x1 (.int64 (-1100)), 2)] = true)
    (hChkMid : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x886 + cfg.subrOff, .ADDI .x15 .x0 (.int64 1), 2),
       (0x888 + cfg.subrOff, .JAL .x1 (.int64 (-1820)), 4)] = true)
    (hChkTail : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x88c + cfg.subrOff, .LW .x11 ⟨.x2, .int64 8⟩, 4),
       (0x890 + cfg.subrOff, .ANDI .x10 .x11 (.int64 255), 4),
       (0x894 + cfg.subrOff, .SRLI .x11 .x11 8, 2),
       (0x896 + cfg.subrOff, .JAL .x0 (.int64 (-662)), 2)] = true)
    (hInttOk : inttFullStaticOk cfg)
    (hCbd : ∀ {cC : BioCoreState} {shC : BioSharedState} {pI : List (BitVec 32)},
      cC.pc = BitVec.ofNat 32 (0x16c + cfg.subrOff) → cC.trapped = false → cC.pendingWb = none →
      cC.regs.X2 = spInit → cC.regs.X3 = BitVec.ofNat 32 mlkemQ → cC.regs.X4 = mlkemQInv32Bv →
      cC.regs.X8 = cfg.roBase → cC.regs.X9 = mlkemMask16Bv → cC.regs.X15 = 1#32 →
      ImemMatchesImage (shC.imems.get cfg.cid) cfg.img → pI.length = 128 →
      readBioWords cfg.cid shC polyABase 128 = pI → readBioWords cfg.cid shC vecBufBase 128 =
        vecBuf →
      ∃ cD shD, CoreStreamExec cfg.cid cC shC (cbdWords.map (BioIoOp.fifoPop cfg.fifoId)) cD shD ∧
        cD.pc = cC.regs.X1 &&& ~~~1#32 ∧ cD.trapped = false ∧ cD.pendingWb = none ∧
        cD.regs.X2 = spInit ∧ cD.regs.X3 = BitVec.ofNat 32 mlkemQ ∧ cD.regs.X4 = mlkemQInv32Bv ∧
        cD.regs.X8 = cfg.roBase ∧ cD.regs.X9 = mlkemMask16Bv ∧
        ImemMatchesImage (shD.imems.get cfg.cid) cfg.img ∧
        bioReadWord32 cfg.cid shD spInit = bioReadWord32 cfg.cid shC spInit ∧
        bioReadWord32 cfg.cid shD (spInit + 8#32) = bioReadWord32 cfg.cid shC (spInit + 8#32) ∧
        readBioWords cfg.cid shD polyABase 128 = c12Cbd2ApplyWords 1#32 0 cbdWords pI ∧
        readBioWords cfg.cid shD vecBufBase 128 = vecBuf)
    (hComp : ∀ {cC : BioCoreState} {shC : BioSharedState} {pC : List (BitVec 32)},
      cC.pc = BitVec.ofNat 32 (0x600 + cfg.subrOff) → cC.trapped = false → cC.pendingWb = none →
      cC.regs.X2 = spInit → cC.regs.X3 = BitVec.ofNat 32 mlkemQ → cC.regs.X4 = mlkemQInv32Bv →
      cC.regs.X8 = cfg.roBase → cC.regs.X9 = mlkemMask16Bv →
      cC.regs.X10 = BitVec.ofNat 32 d → cC.regs.X11 = 0#32 →
      ImemMatchesImage (shC.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid shC spInit = BitVec.ofNat 32 phase →
      pC.length = 128 → readBioWords cfg.cid shC polyABase 128 = pC →
      readBioWords cfg.cid shC vecBufBase 128 = vecBuf →
      ∃ cF shF, CoreStreamExec cfg.cid cC shC
        ((compPackWords d pC).map (BioIoOp.fifoPush cfg.fifoId) ++
          [.evWait cfg.waitMask 0xff000000#32]) cF shF ∧
        MlKemCoreInv cfg.cid cfg.img cfg.roBase cF shF phase pC vecBuf) :
    let pOut := cmd10PolyA cbdWords polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀
        (.fifoPop cfg.fifoId (BitVec.ofNat 32 d) ::
          cbdWords.map (BioIoOp.fifoPop cfg.fifoId) ++
          (compPackWords d pOut).map (BioIoOp.fifoPush cfg.fifoId) ++
          [.evWait cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₁ phase pOut vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x8b0 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  let arg : BitVec 32 := BitVec.ofNat 32 d
  have hAnd255 : arg &&& 255#32 = arg := by rcases hd with rfl | rfl <;> decide
  have hShr8 : arg >>> 8 = 0#32 := by rcases hd with rfl | rfl <;> decide
  -- 1. Pop `arg = d` via `c.mv x10, fifo` at `0x880 + subrOff`
  let shIn := withFifoAndEvents sh₀ (fifoWithWord cfg.fifoId arg) 0#24
  have hPop1 := coreIoExec_fifoPop_cmv_at hok (0x880 + cfg.subrOff) 2 (c := c₀) (sh := shIn)
    (fid := cfg.fifoId) (rd := .x10) hpc hnt hnp him (by decide) (by decide)
    (fifoWithWord_entries cfg.fifoId arg) hChkPop
  have hPcPop : ((BitVec.ofNat 32 (0x880 + cfg.subrOff) &&& ~~~1#32) + 2#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (0x882 + cfg.subrOff) := by
    rw [show BitVec.ofNat 32 (0x880 + cfg.subrOff) &&& ~~~1#32 =
      BitVec.ofNat 32 (0x880 + cfg.subrOff) from
      bv32_nextPc_even (0x880 + cfg.subrOff) 0 (by omega) (by decide) (by omega) |> fun h =>
        by simpa using h]
    exact hShift 0x880 2 (by omega) (by omega) (by decide) (by decide)
  rw [hPcPop] at hPop1
  let cPop : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x882 + cfg.subrOff), regs := c₀.regs.set .x10 arg }
  let shPop := { shIn with fifos := shIn.fifos.set cfg.fifoId (shIn.fifos.get cfg.fifoId).pop.2 }
  -- 2. Store `arg` at `sp[8]`, `c.jal .L_intt_1c`
  let shSt := bioWriteWord32 cfg.cid shPop (spInit + BitVec.ofNat 32 8) arg
  have hF8 :=
    stack_writeWord_frame (cid := cfg.cid) (sh := shPop) 8 arg (by omega) (by decide) hpa hvb
  let cS1 : BioCoreState := { cPop with pc := BitVec.ofNat 32 (0x884 + cfg.subrOff) }
  let cS2 : BioCoreState :=
    { cS1 with pc := BitVec.ofNat 32 (0x438 + cfg.subrOff),
                                       regs :=
                { cPop.regs with X1 := BitVec.ofNat 32 (0x886 +
                                         cfg.subrOff) } }
  have hStEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x882 + cfg.subrOff, .SW .x10 ⟨.x2, .int64 8⟩, 2),
       (0x884 + cfg.subrOff, .JAL .x1 (.int64 (-1100)), 2)] cPop shPop = some (cS2, shSt) :=
    evalBioBlockSafe_cons (c₁ := cS1) (sh₁ := shSt) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x10, show cPop.regs.X2 = spInit from hx2, show cPop.regs.X10 =
        arg from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl,
        ite_eq_left (by decide), ite_eq_left (by decide),
        show cPop.pc = BitVec.ofNat 32 (0x882 + cfg.subrOff) from rfl,
        hShift 0x882 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cS2) (sh₁ := shSt) rfl (by
      have hRa := hShift 0x884 2 (by omega) (by omega) (by decide) (by decide)
      have hTgt : (BitVec.ofNat 32 (0x884 + cfg.subrOff) + (-1100 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x438 + cfg.subrOff) :=
        bv32_shift_pc_sub 0x884 cfg.subrOff 1100 (by omega) (by decide) hse (by decide) (by omega)
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [show cS1.pc = BitVec.ofNat 32 (0x884 + cfg.subrOff) from rfl, hRa, hTgt, bioSetReg_x1]
      dsimp only [cS1, cS2, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hSt, _, _, himSt⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := cPop) (sh₀ := shPop) hnt hnp him hChkSt hStEv
  -- 3. `.L_intt_1c`
  obtain ⟨cI, shI, _, _, hIntt, hpcI, hntI, hnpI, hx2I, hx3I, hx4I, hx8I, hx9I, himI, hsp0I, hsp8I,
    hpaI, hvbI⟩ :=
    intt_1c_exec hok (c₀ := cS2) (sh₀ := shSt) hoffLt rfl hnt hnp hx2 hx3 hx4 hx8 hx9 himSt hpaL
      hF8.2.2.1 hF8.2.2.2 hInttOk
  have hpcI' : cI.pc = BitVec.ofNat 32 (0x886 + cfg.subrOff) := by
    rw [hpcI, show cS2.regs.X1 = BitVec.ofNat 32 (0x886 + cfg.subrOff) from rfl]
    have h := bv32_nextPc_even (0x886 + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    rw [BitVec.add_zero] at h; exact h
  -- 4. `c.li x15, 1; jal x1, .L_cbd2_poly_a`
  let cM1 : BioCoreState := { cI with pc := BitVec.ofNat 32 (0x888 + cfg.subrOff),
                                      regs := { cI.regs with X15 := 1#32 } }
  let cM2 : BioCoreState :=
    { cM1 with pc := BitVec.ofNat 32 (0x16c + cfg.subrOff),
                                       regs :=
                { cM1.regs with X1 := BitVec.ofNat 32 (0x88c +
                                         cfg.subrOff) } }
  have hMidEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x886 + cfg.subrOff, .ADDI .x15 .x0 (.int64 1), 2),
       (0x888 + cfg.subrOff, .JAL .x1 (.int64 (-1820)), 4)] cI shI = some (cM2, shI) :=
    evalBioBlockSafe_cons (c₁ := cM1) (sh₁ := shI) hpcI' (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcI', bioGetReg_x0, BitVec.zero_add, show (1 : Int64).toBitVec.setWidth 32 =
        1#32 from rfl,
        bioSetReg_x15, hShift 0x886 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cM1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cM2) (sh₁ := shI) rfl (by
      have hRa := hShift 0x888 4 (by omega) (by omega) (by decide) (by decide)
      have hTgt : (BitVec.ofNat 32 (0x888 + cfg.subrOff) + (-1820 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x16c + cfg.subrOff) :=
        bv32_shift_pc_sub 0x888 cfg.subrOff 1820 (by omega) (by decide) hse (by decide) (by omega)
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [show cM1.pc = BitVec.ofNat 32 (0x888 + cfg.subrOff) from rfl, hRa, hTgt, bioSetReg_x1]
      dsimp only [cM1, cM2, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hMid, _, _, _⟩ := coreIoExec_bioBlock hok _ hntI hnpI himI hChkMid hMidEv
  -- 5. `.L_cbd2_poly_a (mode = 1)`
  obtain ⟨cD, shD, sCbd, hpcD, hntD, hnpD, hx2D, hx3D, hx4D, hx8D, hx9D, himD, hsp0D, hsp8D, hpaD,
    hvbD⟩ :=
    hCbd (cC := cM2) (shC := shI) (pI := fwInttPolyA polyA) rfl hntI hnpI hx2I hx3I hx4I hx8I hx9I
      rfl
      himI (by rw [fwInttPolyA_length, hpaL]) hpaI hvbI
  have hpcD' : cD.pc = BitVec.ofNat 32 (0x88c + cfg.subrOff) := by
    rw [hpcD, show cM2.regs.X1 = BitVec.ofNat 32 (0x88c + cfg.subrOff) from rfl]
    have h := bv32_nextPc_even (0x88c + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    rw [BitVec.add_zero] at h; exact h
  have hsp0D' : bioReadWord32 cfg.cid shD spInit = BitVec.ofNat 32 phase :=
    hsp0D.trans (hsp0I.trans ((hF8.2.1 0 (by omega) (by decide) (by omega)).trans hsp0))
  have hsp8D' : bioReadWord32 cfg.cid shD (spInit + 8#32) = arg := hsp8D.trans (hsp8I.trans hF8.1)
  -- 6. Tail (`0x88c..0x896 -> 0x600 + subrOff`) + `.L_comp_pack`
  let cT1 : BioCoreState := { cD with pc := BitVec.ofNat 32 (0x890 + cfg.subrOff),
                                      regs := { cD.regs with X11 := arg } }
  let cT2 : BioCoreState := { cT1 with pc := BitVec.ofNat 32 (0x894 + cfg.subrOff),
                                       regs := { cT1.regs with X10 := arg } }
  let cT3 : BioCoreState := { cT2 with pc := BitVec.ofNat 32 (0x896 + cfg.subrOff),
                                       regs := { cT2.regs with X11 := 0#32 } }
  let cT4 : BioCoreState := { cT3 with pc := BitVec.ofNat 32 (0x600 + cfg.subrOff) }
  have hTailEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(0x88c + cfg.subrOff, .LW .x11 ⟨.x2, .int64 8⟩, 4),
       (0x890 + cfg.subrOff, .ANDI .x10 .x11 (.int64 255), 4),
       (0x894 + cfg.subrOff, .SRLI .x11 .x11 8, 2),
       (0x896 + cfg.subrOff, .JAL .x0 (.int64 (-662)), 2)] cD shD = some (cT4, shD) :=
    evalBioBlockSafe_cons (c₁ := cT1) (sh₁ := shD) hpcD' (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcD', bioGetReg_x2, hx2D, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, hsp8D',
        bioSetReg_x11, hShift 0x88c 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cT1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cT2) (sh₁ := shD) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, show cT1.regs.X11 = arg from rfl, show (255 : Int64).toBitVec.setWidth 32 =
        255#32 from rfl,
        hAnd255, bioSetReg_x10, show cT1.pc = BitVec.ofNat 32 (0x890 + cfg.subrOff) from rfl,
        hShift 0x890 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cT1, cT2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cT3) (sh₁ := shD) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, show cT2.regs.X11 = arg from rfl, ite_eq_left (by omega : 8 < 32), hShr8,
        bioSetReg_x11, show cT2.pc = BitVec.ofNat 32 (0x894 + cfg.subrOff) from rfl,
        hShift 0x894 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cT2, cT3, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cT4) (sh₁ := shD) rfl (by
      have hTgt : (BitVec.ofNat 32 (0x896 + cfg.subrOff) + (-662 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x600 + cfg.subrOff) :=
        bv32_shift_pc_sub 0x896 cfg.subrOff 662 (by omega) (by decide) hse (by decide) (by omega)
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [show cT3.pc = BitVec.ofNat 32 (0x896 + cfg.subrOff) from rfl, hTgt, bioSetReg_x0])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hTail, _, _, _⟩ := coreIoExec_bioBlock hok _ hntD hnpD himD hChkTail hTailEv
  obtain ⟨cF, shF, sComp, hInvF⟩ :=
    hComp (cC := cT4) (shC := shD) (pC := cmd10PolyA cbdWords polyA) rfl hntD hnpD hx2D hx3D hx4D
      hx8D hx9D rfl rfl himD hsp0D' (cmd10PolyA_length cbdWords hpaL) hpaD hvbD
  have sAll :=
    (CoreStreamExec.env (sh₀ := sh₀) (sh₀' := shIn) rfl rfl
      (CoreStreamExec.of_coreIoExec hPop1)).trans
      ((CoreStreamExec.of_coreIoExec hSt).trans
        ((CoreStreamExec.of_coreIoExec hIntt).trans
          ((CoreStreamExec.of_coreIoExec hMid).trans
            (sCbd.trans ((CoreStreamExec.of_coreIoExec hTail).trans sComp)))))
  simp only [List.nil_append, List.append_assoc, List.cons_append] at sAll ⊢
  exact ⟨cF, shF, sAll, hInvF⟩

/-! ## 4. Concrete Core 1 & Core 2 Instantiations (CMDs 4, 10, 14) -/

theorem c1_cbd_done_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag : BitVec 32} {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = 0x6b8#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hsp8 : bioReadWord32 c1Cfg.cid sh₀ (spInit + 8#32) = flag)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀ (cbdDoneIo c1Cfg flag polyA vecBuf) c₁ sh₁ ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase
        (cbdDonePolyA flag polyA vecBuf) (cbdDoneVecBuf flag polyA vecBuf) :=
  cbd_done_exec c1Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp0 hsp8 hpaL hvbL hpa
    hvb
    c1_nttFullStaticOk c1_cbdDoneStaticOk
      (fun hpcE hntE hnpE hx2E hx3E hx4E hx8E hx9E himE hspE hpaEL hvbEL hpaE hvbE =>
      c1_enc12_poly_a_exec hpcE hntE hnpE hx2E hx3E hx4E hx8E hx9E himE hph hspE hpaEL hvbEL hpaE
        hvbE)

theorem c2_cbd_done_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag : BitVec 32} {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 (0x6b8 + 0x18))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hsp8 : bioReadWord32 c2Cfg.cid sh₀ (spInit + 8#32) = flag)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ (cbdDoneIo c2Cfg flag polyA vecBuf) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase
        (cbdDonePolyA flag polyA vecBuf) (cbdDoneVecBuf flag polyA vecBuf) :=
  cbd_done_exec c2Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp0 hsp8 hpaL hvbL hpa
    hvb
    c2_nttFullStaticOk c2_cbdDoneStaticOk
      (fun hpcE hntE hnpE hx2E hx3E hx4E hx8E hx9E himE hspE hpaEL hvbEL hpaE hvbE =>
      c2_enc12_poly_a_exec hpcE hntE hnpE hx2E hx3E hx4E hx8E hx9E himE hph hspE hpaEL hvbEL hpaE
        hvbE)

theorem c1_cmd_cbd_ntt_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag : BitVec 32} {cbdWords polyA vecBuf : List (BitVec 32)}
    (hwL : cbdWords.length = 32)
    (hpc : c₀.pc = c1CmdTarget ⟨4, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let pCbd := c12Cbd2ApplyWords 0#32 0 cbdWords polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀
        (.fifoPop c1Cfg.fifoId flag :: cbdWords.map (BioIoOp.fifoPop c1Cfg.fifoId) ++
          cbdDoneIo c1Cfg flag pCbd vecBuf) c₁ sh₁ ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase
        (cbdDonePolyA flag pCbd vecBuf) (cbdDoneVecBuf flag pCbd vecBuf) :=
  cmd_cbd_ntt_exec c1Cfg_ok (by decide) hwL hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp0 hpaL hvbL
    hpa hvb
    (by decide) (by decide)
    (fun hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx15C himC hpaC hvbC =>
      c1_cbd2_poly_a_exec hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx15C himC hwL hpaL hpaC hvbC)
    (fun hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hsp0D hsp8D hpaDL hpaD hvbD =>
      c1_cbd_done_exec hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hsp0D hsp8D hpaDL hvbL hpaD
        hvbD)

theorem c2_cmd_cbd_ntt_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {flag : BitVec 32} {cbdWords polyA vecBuf : List (BitVec 32)}
    (hwL : cbdWords.length = 32)
    (hpc : c₀.pc = c2CmdTarget ⟨4, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let pCbd := c12Cbd2ApplyWords 0#32 0 cbdWords polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        (.fifoPop c2Cfg.fifoId flag :: cbdWords.map (BioIoOp.fifoPop c2Cfg.fifoId) ++
          cbdDoneIo c2Cfg flag pCbd vecBuf) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase
        (cbdDonePolyA flag pCbd vecBuf) (cbdDoneVecBuf flag pCbd vecBuf) :=
  cmd_cbd_ntt_exec c2Cfg_ok (by decide) hwL hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp0 hpaL hvbL
    hpa hvb
    (by decide) (by decide)
    (fun hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx15C himC hpaC hvbC =>
      c2_cbd2_poly_a_exec hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx15C himC hwL hpaL hpaC hvbC)
    (fun hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hsp0D hsp8D hpaDL hpaD hvbD =>
      c2_cbd_done_exec hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hsp0D hsp8D hpaDL hvbL hpaD
        hvbD)

theorem c1_cmd_decomp_du_ntt_pin_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)} (hwsLen : 32 * words.length ≥ 2560)
    (hpc : c₀.pc = c1CmdTarget ⟨14, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let res := decompRun 10 0 256 0#32 0 words polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀ (res.2.map (BioIoOp.fifoPop c1Cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase (fwNttPolyA res.1)
        (fwNttPolyA res.1) :=
  cmd_decomp_du_ntt_pin_exec c1Cfg_ok (by decide) (by decide) (by decide) hwsLen hpc hnt hnp
    hx2 hx3 hx4 hx8 hx9 him hph hsp0 hpaL hvbL hpa hvb (by decide) (by decide) (by decide)
      (by decide)
    (fun hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D hx10D hx15D himD hpaD hvbD =>
      c1_decomp_d_mode0_exec (.inr rfl) hwsLen hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D hx10D hx15D
        himD hpaL hpaD hvbD)
    (fun hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hsp0D hsp8D hpaDL hpaD hvbD =>
      c1_cbd_done_exec hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hsp0D hsp8D hpaDL hvbL hpaD
        hvbD)

theorem c2_cmd_decomp_du_ntt_pin_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {words polyA vecBuf : List (BitVec 32)} (hwsLen : 32 * words.length ≥ 2560)
    (hpc : c₀.pc = c2CmdTarget ⟨14, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let res := decompRun 10 0 256 0#32 0 words polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀ (res.2.map (BioIoOp.fifoPop c2Cfg.fifoId)) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase (fwNttPolyA res.1)
        (fwNttPolyA res.1) :=
  cmd_decomp_du_ntt_pin_exec c2Cfg_ok (by decide) (by decide) (by decide) hwsLen hpc hnt hnp
    hx2 hx3 hx4 hx8 hx9 him hph hsp0 hpaL hvbL hpa hvb (by decide) (by decide) (by decide)
      (by decide)
    (fun hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D hx10D hx15D himD hpaD hvbD =>
      c2_decomp_d_mode0_exec (.inr rfl) hwsLen hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D hx10D hx15D
        himD hpaL hpaD hvbD)
    (fun hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hsp0D hsp8D hpaDL hpaD hvbD =>
      c2_cbd_done_exec hpcD hntD hnpD hx2D hx3D hx4D hx8D hx9D himD hph hsp0D hsp8D hpaDL hvbL hpaD
        hvbD)

theorem c1_cmd_intt_cbd_comp_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase d : Nat}
    {cbdWords polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10) (hwL : cbdWords.length = 32)
    (hpc : c₀.pc = c1CmdTarget ⟨10, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let pOut := cmd10PolyA cbdWords polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c1Cfg.cid c₀ sh₀
        (.fifoPop c1Cfg.fifoId (BitVec.ofNat 32 d) ::
          cbdWords.map (BioIoOp.fifoPop c1Cfg.fifoId) ++
          (compPackWords d pOut).map (BioIoOp.fifoPush c1Cfg.fifoId) ++
          [.evWait c1Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ phase pOut vecBuf :=
  cmd_intt_cbd_comp_exec c1Cfg_ok hd (by decide) hwL hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp0
    hpaL hvbL hpa hvb (by decide) (by decide) (by decide) (by decide) c1_inttFullStaticOk
    (fun hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx15C himC hpaIL hpaC hvbC =>
      c1_cbd2_poly_a_exec hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx15C himC hwL hpaIL hpaC hvbC)
    (fun hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx10C hx11C himC hsp0C hpaCL hpaC hvbC =>
      c1_comp_pack_push_exec hd hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx10C hx11C himC hph hsp0C
        hpaCL hvbL hpaC hvbC)

theorem c2_cmd_intt_cbd_comp_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase d : Nat}
    {cbdWords polyA vecBuf : List (BitVec 32)}
    (hd : d = 4 ∨ d = 10) (hwL : cbdWords.length = 32)
    (hpc : c₀.pc = c2CmdTarget ⟨10, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp0 : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    let pOut := cmd10PolyA cbdWords polyA
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec c2Cfg.cid c₀ sh₀
        (.fifoPop c2Cfg.fifoId (BitVec.ofNat 32 d) ::
          cbdWords.map (BioIoOp.fifoPop c2Cfg.fifoId) ++
          (compPackWords d pOut).map (BioIoOp.fifoPush c2Cfg.fifoId) ++
          [.evWait c2Cfg.waitMask 0xff000000#32]) c₁ sh₁ ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ phase pOut vecBuf :=
  cmd_intt_cbd_comp_exec c2Cfg_ok hd (by decide) hwL hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hph hsp0
    hpaL hvbL hpa hvb (by decide) (by decide) (by decide) (by decide) c2_inttFullStaticOk
    (fun hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx15C himC hpaIL hpaC hvbC =>
      c2_cbd2_poly_a_exec hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx15C himC hwL hpaIL hpaC hvbC)
    (fun hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx10C hx11C himC hsp0C hpaCL hpaC hvbC =>
      c2_comp_pack_push_exec hd hpcC hntC hnpC hx2C hx3C hx4C hx8C hx9C hx10C hx11C himC hph hsp0C
        hpaCL hvbL hpaC hvbC)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
