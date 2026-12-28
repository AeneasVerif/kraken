/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreSubrNttFwd
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core Forward `.L_ntt_poly_a` Driver (`MlKem3Prod.CoreSubrNttFull`)

Complete unified pure `CoreIoExec` proof (ZERO FIFO IO!) for `.L_ntt_poly_a`
(`0x2e8..0x436 + subrOff → ra`) on BOTH Core 1 (`c1Cfg`) and Core 2 (`c2Cfg`):
pre-bias `+ QQ7` (`0x5b075b07#32`), Pass 1 (`L0..L2`, 16 × `radix8_ct_exec`),
Pass 2 (`L3..L5`, 8 × 2 × `radix8_ct_exec`), and Pass 3 (`L6`, 64 inline SWAR butterflies),
producing `fwNttPolyA polyA`, restoring `(x1, x4, x8, x9)`, and preserving `sp[0]`, `sp[8]`,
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

/-! ## 0. Compact Pure Memory Helpers for `POLY_A` Word & Stack Reads/Writes -/

/-- Exact `bioReadWord32` at `polyABase + 4 * idx` from `readBioWords ... polyABase 128 = polyA`. -/
theorem polyA_readWord {cid : CoreId} {sh : BioSharedState} {polyA : List (BitVec 32)}
    {base : Nat} (off : Nat) (h : base + off < 128)
    (hpa : readBioWords cid sh polyABase 128 = polyA) :
    bioReadWord32 cid sh
      (polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (4 * off)).toBitVec.setWidth 32) =
      polyA.getD (base + off) 0#32 := by
  subst hpa
  rw [int64_ofNat_sw32 (4 * off) (by omega)]
  have hAddr : polyABase + BitVec.ofNat 32 (4 * base) + BitVec.ofNat 32 (4 * off) =
      polyABase + BitVec.ofNat 32 (4 * (base + off)) := by
    apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hAddr, ← readBioWords_getElem cid sh polyABase h,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [readBioWords_length]; exact h)]
  rfl

/-- Exact `bioWriteWord32` at `polyABase + 4 * (base + off)` updating `polyA`, preserving stack
slots `< 64` and `VEC_BUF`. -/
theorem polyA_writeWord_frame {cid : CoreId} {sh : BioSharedState} {polyA vecBuf : List (BitVec 32)}
    {base : Nat} (off : Nat) (v : BitVec 32) (h : base + off < 128)
    (hpa : readBioWords cid sh polyABase 128 = polyA)
    (hvb : readBioWords cid sh vecBufBase 128 = vecBuf) :
    let a := polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (4 * off)).toBitVec.setWidth 32
    let sh' := bioWriteWord32 cid sh a v
    readBioWords cid sh' polyABase 128 = polyA.set (base + off) v ∧
    readBioWords cid sh' vecBufBase 128 = vecBuf ∧
    (∀ so : Nat, so < 64 → so % 4 = 0 →
      bioReadWord32 cid sh' (spInit + BitVec.ofNat 32 so) =
        bioReadWord32 cid sh (spInit + BitVec.ofNat 32 so)) := by
  dsimp only
  have hAddr : polyABase + BitVec.ofNat 32 (4 * base) +
    (Int64.ofNat (4 * off)).toBitVec.setWidth 32 =
      polyABase + BitVec.ofNat 32 (4 * (base + off)) := by
    rw [int64_ofNat_sw32 (4 * off) (by omega)]
    apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hNat : (polyABase + BitVec.ofNat 32 (4 * (base + off))).toNat = 0xc00 + 4 *
    (base + off) := by
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hAddr]
  refine ⟨?_, ?_, ?_⟩
  · rw [readBioWords_bioWriteWord32_set cid sh polyABase 128 (base +
      off) v (by decide) (by decide) h, hpa]
  · rw [readBioWords_bioWriteWord32_disjoint cid sh _ v vecBufBase 128 (by rw [hNat]; omega)
      (by decide) (by rw [hNat]; simp [vecBufBase]; omega), hvb]
  · intro so hso _
    exact bioReadWord32_bioWriteWord32_ne cid sh _ (spInit + BitVec.ofNat 32 so) v
      (by rw [hNat]; omega) (by simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [hNat]; simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- Read-after-write frame for a stack write at `spInit + off` (`off ∈ {24,32,36,40,44,48,56}`). -/
theorem stack_writeWord_frame {cid : CoreId} {sh : BioSharedState} {polyA vecBuf : List (BitVec 32)}
    (off : Nat) (v : BitVec 32) (hoff : off < 64) (h4 : off % 4 = 0)
    (hpa : readBioWords cid sh polyABase 128 = polyA)
    (hvb : readBioWords cid sh vecBufBase 128 = vecBuf) :
    let sh' := bioWriteWord32 cid sh (spInit + BitVec.ofNat 32 off) v
    bioReadWord32 cid sh' (spInit + BitVec.ofNat 32 off) = v ∧
    (∀ so : Nat, so < 64 → so % 4 = 0 → so ≠ off →
      bioReadWord32 cid sh' (spInit + BitVec.ofNat 32 so) =
        bioReadWord32 cid sh (spInit + BitVec.ofNat 32 so)) ∧
    readBioWords cid sh' polyABase 128 = polyA ∧
    readBioWords cid sh' vecBufBase 128 = vecBuf := by
  dsimp only
  have hNat : (spInit + BitVec.ofNat 32 off).toNat = 0xbc0 + off := by
    simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨bioReadWord32_bioWriteWord32_eq cid sh _ v (by rw [hNat]; omega), ?_, ?_, ?_⟩
  · intro so hso hs4 hne
    exact bioReadWord32_bioWriteWord32_ne cid sh _ (spInit + BitVec.ofNat 32 so) v
      (by rw [hNat]; omega) (by simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [hNat]; simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · rw [readBioWords_bioWriteWord32_disjoint cid sh _ v polyABase 128 (by rw [hNat]; omega)
      (by decide) (by rw [hNat]; simp [polyABase]; omega), hpa]
  · rw [readBioWords_bioWriteWord32_disjoint cid sh _ v vecBufBase 128 (by rw [hNat]; omega)
      (by decide) (by rw [hNat]; simp [vecBufBase]; omega), hvb]

/-! ## 1. Pre-Bias Loop (`0x2f8..0x300 + subrOff`, 64 Words `+= 0x5b075b07#32`) -/

def nttPrebiasOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x2f8 + off, .LW .x12 ⟨.x10, .int64 0⟩, 2),
   (0x2fa + off, .ADD .x12 .x12 .x27, 2),
   (0x2fc + off, .SW .x12 ⟨.x10, .int64 0⟩, 2),
   (0x2fe + off, .ADDI .x10 .x10 (.int64 4), 2),
   (0x300 + off, .BNE .x10 .x11 (.int64 (-8)), 4)]

/-- Full 64-word pre-bias loop `k .. 64` of `.L_ntt_poly_a`. -/
theorem ntt_prebias_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (k : Nat) (hk : k ≤ 64) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {curPA vecBuf : List (BitVec 32)} (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x2f8 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx8 : c₀.regs.X8 = cfg.roBase) (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx11 : c₀.regs.X11 = polyABase + 256#32)
    (hx27 : c₀.eventMask = 0x5b075b07#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : curPA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (nttPrebiasOps cfg.subrOff) = true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      (k < 64 → c₁.pc = BitVec.ofNat 32 (0x304 + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid sh₁ polyABase 128 =
        (List.range' k (64 - k)).foldl (fun pa j =>
          pa.set j (pa.getD j 0#32 + 0x5b075b07#32)) curPA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x320 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  induction hrem : 64 - k generalizing k c₀ sh₀ curPA with
  | zero =>
    have hkEq : k = 64 := by omega
    subst hkEq
    exact ⟨c₀, sh₀, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hnt, hnp, hx2, hx3, hx8, hx9, him, fun _ _ _ => rfl, hpa, hvb⟩
  | succ r ih =>
    have hkLt : k < 64 := by omega
    obtain ⟨qq7, hqq7⟩ : ∃ x : BitVec 32, (0x5b075b07#32 : BitVec 32) = x := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ x : BitVec 32, curPA.getD k 0#32 = x := ⟨_, rfl⟩
    obtain ⟨w', hw'⟩ : ∃ x : BitVec 32, w + qq7 = x := ⟨_, rfl⟩
    have hReadW : bioReadWord32 cfg.cid sh₀
        (polyABase + BitVec.ofNat 32 (4 * k) + (0 : Int64).toBitVec.setWidth 32) = w :=
      (polyA_readWord (base := k) 0 (by omega) hpa).trans hw
    have hPAAddr : (polyABase + BitVec.ofNat 32 (4 * k)).toNat = 0xc00 + 4 * k := by
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hAdd4 : polyABase + BitVec.ofNat 32 (4 * k) + 4#32 = polyABase +
      BitVec.ofNat 32 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBne : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != polyABase + 256#32) =
      decide (k + 1 < 64) := by
      by_cases hlt : k + 1 < 64
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have hk63 : k = 63 := by omega
        subst hk63; decide
    let shM := bioWriteWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) w'
    let nextPc := BitVec.ofNat 32 (if k + 1 < 64 then 0x2f8 + cfg.subrOff else 0x304 + cfg.subrOff)
    let cM1 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x2fa + cfg.subrOff),
                                        regs := { c₀.regs with X12 := w } }
    let cM2 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x2fc + cfg.subrOff),
                                        regs := { c₀.regs with X12 := w' } }
    let cM3 : BioCoreState := { cM2 with pc := BitVec.ofNat 32 (0x2fe + cfg.subrOff) }
    let cM4 : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (0x300 + cfg.subrOff),
                                        regs :=
                { c₀.regs with X10 := polyABase +
                                          BitVec.ofNat 32 (4 * (k + 1)),
                                                               X12 := w' } }
    let cM : BioCoreState := { cM4 with pc := nextPc }
    have hEv : evalBioBlockSafe cfg.cid spInit.toNat (nttPrebiasOps cfg.subrOff) c₀ sh₀ =
      some (cM, shM) :=
      evalBioBlockSafe_cons (c₁ := cM1) hpc (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc, bioGetReg_x10, hx10, hReadW, bioSetReg_x12,
          hShift 0x2f8 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cM1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cM2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x27, show cM1.regs.X12 = w from rfl,
          show cM1.eventMask = qq7 from hx27.trans hqq7, hw', bioSetReg_x12,
          show cM1.pc = BitVec.ofNat 32 (0x2fa + cfg.subrOff) from rfl,
          hShift 0x2fa 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cM1, cM2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cM3) (sh₁ := shM) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x12, show cM2.regs.X10 = polyABase +
          BitVec.ofNat 32 (4 * k) from hx10,
          show cM2.regs.X12 = w' from rfl, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero, ite_eq_left (by rw [hPAAddr]; simp [spInit]; omega),
          ite_eq_left (by rw [hPAAddr]; omega),
          show cM2.pc = BitVec.ofNat 32 (0x2fc + cfg.subrOff) from rfl,
          hShift 0x2fc 2 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := cM4) (sh₁ := shM) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cM3.regs.X10 = polyABase + BitVec.ofNat 32 (4 * k) from hx10,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hAdd4, bioSetReg_x10,
          show cM3.pc = BitVec.ofNat 32 (0x2fe + cfg.subrOff) from rfl,
          hShift 0x2fe 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cM3, cM2, cM4, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cM) (sh₁ := shM) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x11,
          show cM4.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) from rfl,
          show cM4.regs.X11 = polyABase + 256#32 from hx11, hBne,
          show cM4.pc = BitVec.ofNat 32 (0x300 + cfg.subrOff) from rfl]
        by_cases hlt : k + 1 < 64
        · have hBack : (BitVec.ofNat 32 (0x300 + cfg.subrOff) +
            (-8 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x2f8 + cfg.subrOff) :=
            bv32_shift_pc_sub 0x300 cfg.subrOff 8 (by omega) (by decide) hse (by decide) (by omega)
          simp only [cM, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [cM, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x300 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hIter, _, _, himM⟩ :=
      coreIoExec_bioBlock hok (nttPrebiasOps cfg.subrOff) hnt hnp him hChk hEv
    have ⟨hpaM, hvbM, hSpM⟩ := polyA_writeWord_frame (base := k) 0 w' (by omega) hpa hvb
    have hpaM' : readBioWords cfg.cid shM polyABase 128 = curPA.set k w' := by
      simpa [shM] using hpaM
    have hvbM' : readBioWords cfg.cid shM vecBufBase 128 = vecBuf := by
      simpa [shM] using hvbM
    have hSpM' : ∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid shM (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so) := by
      intro so hso hs4; simpa [shM] using hSpM so hso hs4
    have hW'Eq : w' = curPA.getD k 0#32 + 0x5b075b07#32 := by rw [← hw', ← hw, ← hqq7]
    cases r with
    | zero =>
      have hk63 : k = 63 := by omega
      subst hk63
      refine ⟨cM, shM, _, _, hIter, fun _ => by simp [cM, nextPc], hnt, hnp, hx2, hx3, hx8, hx9,
        himM, hSpM', ?_, hvbM'⟩
      rw [hpaM', hW'Eq]; rfl
    | succ r' =>
      have hk1Lt : k + 1 < 64 := by omega
      obtain ⟨c₁, sh₁, pcsR, nR, hRest, hpc1, hnt1, hnp1, hx21, hx31, hx81, hx91,
        him1, hSp1, hpa1, hvb1⟩ :=
        ih (k + 1) (by omega) (c₀ := cM) (sh₀ := shM) (curPA := curPA.set k w')
          (by simp [cM, nextPc, hk1Lt]) hnt hnp hx2 hx3 hx8 hx9 rfl hx11 hx27 himM
          (by simp [hpaL]) hpaM' hvbM' (by omega)
      have hSeq := coreIoExec_seq hIter hRest
      refine ⟨c₁, sh₁, _, _,
        (fun clks hcl => by have h := hSeq clks hcl; rw [List.append_nil] at h; exact h),
        fun _ => hpc1 hk1Lt, hnt1, hnp1, hx21, hx31, hx81, hx91, him1,
        fun so hso hs4 => (hSp1 so hso hs4).trans (hSpM' so hso hs4), ?_, hvb1⟩
      rw [hpa1, hW'Eq]
      conv => rhs; rw [List.range'_succ, List.foldl_cons]

/-! ## 2. Unified 8-Word Load + Radix-8 Call + 8-Word Store Step (Pass 1 & Pass 2!) -/

private theorem ntt_r8_step_load_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {pcLoad stride sz0 sz1 sz2 sz3 base : Nat}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {curPA : List (BitVec 32)}
    (hsz0 : sz0 = 2 ∨ sz0 = 4) (hsz1 : sz1 = 2 ∨ sz1 = 4)
    (hsz2 : sz2 = 2 ∨ sz2 = 4) (hsz3 : sz3 = 2 ∨ sz3 = 4)
    (hpcLo : 0x300 ≤ pcLoad) (hpcHi : pcLoad < 0x3c0) (hpcEv : pcLoad % 2 = 0)
    (hBaseHi : base + 7 * stride < 128) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (pcLoad + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base))
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hChkL :
      let p1 := pcLoad + sz0; let p2 := p1 + sz1; let p3 := p2 + sz2; let p4 := p3 + sz3
      let pJal := p4 + 16
      checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
        [(pcLoad + cfg.subrOff, .LW .x12 ⟨.x10, .int64 0⟩, sz0),
         (p1 + cfg.subrOff, .LW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * stride))⟩, sz1),
         (p2 + cfg.subrOff, .LW .x14 ⟨.x10, .int64 (Int64.ofNat (8 * stride))⟩, sz2),
         (p3 + cfg.subrOff, .LW .x15 ⟨.x10, .int64 (Int64.ofNat (12 * stride))⟩, sz3),
         (p4 + cfg.subrOff, .LW .x5 ⟨.x10, .int64 (Int64.ofNat (16 * stride))⟩, 4),
         (p4 + 4 + cfg.subrOff, .LW .x6 ⟨.x10, .int64 (Int64.ofNat (20 * stride))⟩, 4),
         (p4 + 8 + cfg.subrOff, .LW .x7 ⟨.x10, .int64 (Int64.ofNat (24 * stride))⟩, 4),
         (p4 + 12 + cfg.subrOff, .LW .x26 ⟨.x10, .int64 (Int64.ofNat (28 * stride))⟩, 4),
         (pJal + cfg.subrOff, .JAL .x1 (.int64 (-(Int64.ofNat (pJal - 0x1fc)))), 4)] = true) :
    let pSt := pcLoad + sz0 + sz1 + sz2 + sz3 + 20
    let cCall : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (0x1fc + cfg.subrOff),
                regs := { c₀.regs with
                  X1 := BitVec.ofNat 32 (pSt + cfg.subrOff),
                  X5 := curPA.getD (base + stride * 4) 0#32,
                  X6 := curPA.getD (base + stride * 5) 0#32,
                  X7 := curPA.getD (base + stride * 6) 0#32,
                  X12 := curPA.getD (base + stride * 0) 0#32,
                  X13 := curPA.getD (base + stride * 1) 0#32,
                  X14 := curPA.getD (base + stride * 2) 0#32,
                  X15 := curPA.getD (base + stride * 3) 0#32 },
                gpioMask := curPA.getD (base + stride * 7) 0#32 }
    ∃ (pcs : List (BitVec 32)),
      ∀ clks : List (BitVec 30), clks.length = 9 →
        CoreIoExec cfg.cid c₀ sh₀ clks cCall sh₀ [] pcs := by
  dsimp only at hChkL ⊢
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x500 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have ⟨hsz0e, hsz0lt⟩ : sz0 % 2 = 0 ∧ sz0 < 32 := by rcases hsz0 with rfl | rfl <;> decide
  have ⟨hsz1e, hsz1lt⟩ : sz1 % 2 = 0 ∧ sz1 < 32 := by rcases hsz1 with rfl | rfl <;> decide
  have ⟨hsz2e, hsz2lt⟩ : sz2 % 2 = 0 ∧ sz2 < 32 := by rcases hsz2 with rfl | rfl <;> decide
  have ⟨hsz3e, hsz3lt⟩ : sz3 % 2 = 0 ∧ sz3 < 32 := by rcases hsz3 with rfl | rfl <;> decide
  let p1 := pcLoad + sz0; let p2 := p1 + sz1; let p3 := p2 + sz2; let p4 := p3 + sz3
  let pJal := p4 + 16; let pSt := pJal + 4
  obtain ⟨w0, hw0⟩ : ∃ x, curPA.getD (base + stride * 0) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ x, curPA.getD (base + stride * 1) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ x, curPA.getD (base + stride * 2) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ x, curPA.getD (base + stride * 3) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ x, curPA.getD (base + stride * 4) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w5, hw5⟩ : ∃ x, curPA.getD (base + stride * 5) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w6, hw6⟩ : ∃ x, curPA.getD (base + stride * 6) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w7, hw7⟩ : ∃ x, curPA.getD (base + stride * 7) 0#32 = x := ⟨_, rfl⟩
  have hrW : ∀ m : Nat, m < 8 →
      bioReadWord32 cfg.cid sh₀
        (polyABase + BitVec.ofNat 32 (4 * base) +
          (Int64.ofNat (4 * (m * stride))).toBitVec.setWidth 32) =
        curPA.getD (base + stride * m) 0#32 := by
    intro m hm
    have hmul : m * stride ≤ 7 * stride := Nat.mul_le_mul_right stride (by omega)
    have h := polyA_readWord (base := base) (m * stride) (by omega) hpa
    simpa [Nat.mul_comm m stride] using h
  let loadOps : List (Nat × Operation × Nat) :=
    [(pcLoad + cfg.subrOff, .LW .x12 ⟨.x10, .int64 0⟩, sz0),
     (p1 + cfg.subrOff, .LW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * stride))⟩, sz1),
     (p2 + cfg.subrOff, .LW .x14 ⟨.x10, .int64 (Int64.ofNat (8 * stride))⟩, sz2),
     (p3 + cfg.subrOff, .LW .x15 ⟨.x10, .int64 (Int64.ofNat (12 * stride))⟩, sz3),
     (p4 + cfg.subrOff, .LW .x5 ⟨.x10, .int64 (Int64.ofNat (16 * stride))⟩, 4),
     (p4 + 4 + cfg.subrOff, .LW .x6 ⟨.x10, .int64 (Int64.ofNat (20 * stride))⟩, 4),
     (p4 + 8 + cfg.subrOff, .LW .x7 ⟨.x10, .int64 (Int64.ofNat (24 * stride))⟩, 4),
     (p4 + 12 + cfg.subrOff, .LW .x26 ⟨.x10, .int64 (Int64.ofNat (28 * stride))⟩, 4),
     (pJal + cfg.subrOff, .JAL .x1 (.int64 (-(Int64.ofNat (pJal - 0x1fc)))), 4)]
  let mkL (pcO : Nat) (r1 r5 r6 r7 r12 r13 r14 r15 gm : BitVec 32) : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
              regs := { c₀.regs with X1 := r1, X5 := r5, X6 := r6, X7 := r7,
                                     X12 := r12, X13 := r13, X14 := r14, X15 := r15 },
              gpioMask := gm }
  let cL1 := mkL p1 c₀.regs.X1 c₀.regs.X5 c₀.regs.X6 c₀.regs.X7
    w0 c₀.regs.X13 c₀.regs.X14 c₀.regs.X15 c₀.gpioMask
  let cL2 := mkL p2 c₀.regs.X1 c₀.regs.X5 c₀.regs.X6 c₀.regs.X7
    w0 w1 c₀.regs.X14 c₀.regs.X15 c₀.gpioMask
  let cL3 := mkL p3 c₀.regs.X1 c₀.regs.X5 c₀.regs.X6 c₀.regs.X7
    w0 w1 w2 c₀.regs.X15 c₀.gpioMask
  let cL4 := mkL p4 c₀.regs.X1 c₀.regs.X5 c₀.regs.X6 c₀.regs.X7 w0 w1 w2 w3 c₀.gpioMask
  let cL5 := mkL (p4 + 4) c₀.regs.X1 w4 c₀.regs.X6 c₀.regs.X7 w0 w1 w2 w3 c₀.gpioMask
  let cL6 := mkL (p4 + 8) c₀.regs.X1 w4 w5 c₀.regs.X7 w0 w1 w2 w3 c₀.gpioMask
  let cL7 := mkL (p4 + 12) c₀.regs.X1 w4 w5 w6 w0 w1 w2 w3 c₀.gpioMask
  let cL8 := mkL pJal c₀.regs.X1 w4 w5 w6 w0 w1 w2 w3 w7
  let cCall := mkL 0x1fc (BitVec.ofNat 32 (pSt + cfg.subrOff)) w4 w5 w6 w0 w1 w2 w3 w7
  have hLoadEv : evalBioBlockSafe cfg.cid spInit.toNat loadOps c₀ sh₀ = some (cCall, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cL1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x10, hx10, show (0 : Int64) = Int64.ofNat (4 * (0 * stride)) by simp,
        hrW 0 (by omega), hw0, bioSetReg_x12, hShift pcLoad sz0 (by omega) hsz0lt hpcEv hsz0e]
      dsimp only [cL1, mkL, p1, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cL2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cL1.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) from hx10,
        show 4 * stride = 4 * (1 * stride) by omega, hrW 1 (by omega), hw1, bioSetReg_x13,
        show cL1.pc = BitVec.ofNat 32 (p1 + cfg.subrOff) from rfl,
        hShift p1 sz1 (by omega) hsz1lt (by omega) hsz1e]
      dsimp only [cL1, cL2, mkL, p2, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cL3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cL2.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) from hx10,
        show 8 * stride = 4 * (2 * stride) by omega, hrW 2 (by omega), hw2, bioSetReg_x14,
        show cL2.pc = BitVec.ofNat 32 (p2 + cfg.subrOff) from rfl,
        hShift p2 sz2 (by omega) hsz2lt (by omega) hsz2e]
      dsimp only [cL2, cL3, mkL, p3, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cL4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cL3.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) from hx10,
        show 12 * stride = 4 * (3 * stride) by omega, hrW 3 (by omega), hw3, bioSetReg_x15,
        show cL3.pc = BitVec.ofNat 32 (p3 + cfg.subrOff) from rfl,
        hShift p3 sz3 (by omega) hsz3lt (by omega) hsz3e]
      dsimp only [cL3, cL4, mkL, p4, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cL5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cL4.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) from hx10,
        show 16 * stride = 4 * (4 * stride) by omega, hrW 4 (by omega), hw4, bioSetReg_x5,
        show cL4.pc = BitVec.ofNat 32 (p4 + cfg.subrOff) from rfl,
        hShift p4 4 (by omega) (by omega) (by omega) (by decide)]
      dsimp only [cL4, cL5, mkL, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cL6) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cL5.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) from hx10,
        show 20 * stride = 4 * (5 * stride) by omega, hrW 5 (by omega), hw5, bioSetReg_x6,
        show cL5.pc = BitVec.ofNat 32 (p4 + 4 + cfg.subrOff) from rfl,
        hShift (p4 + 4) 4 (by omega) (by omega) (by omega) (by decide)]
      dsimp only [cL5, cL6, mkL, BioRegs.set, show p4 + 4 + 4 = p4 + 8 by omega]) <|
    evalBioBlockSafe_cons (c₁ := cL7) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cL6.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) from hx10,
        show 24 * stride = 4 * (6 * stride) by omega, hrW 6 (by omega), hw6, bioSetReg_x7,
        show cL6.pc = BitVec.ofNat 32 (p4 + 8 + cfg.subrOff) from rfl,
        hShift (p4 + 8) 4 (by omega) (by omega) (by omega) (by decide)]
      dsimp only [cL6, cL7, mkL, BioRegs.set, show p4 + 8 + 4 = p4 + 12 by omega]) <|
    evalBioBlockSafe_cons (c₁ := cL8) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cL7.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) from hx10,
        show 28 * stride = 4 * (7 * stride) by omega, hrW 7 (by omega), hw7, bioSetReg_x26,
        show cL7.pc = BitVec.ofNat 32 (p4 + 12 + cfg.subrOff) from rfl,
        hShift (p4 + 12) 4 (by omega) (by omega) (by omega) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cCall) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      have hSub := bv32_shift_pc_sub pJal cfg.subrOff (pJal - 0x1fc)
        (by omega) (by omega) hse (by omega) (by omega)
      rw [show pJal - (pJal - 0x1fc) = 0x1fc by omega] at hSub
      rw [show cL8.pc = BitVec.ofNat 32 (pJal + cfg.subrOff) from rfl,
        hShift pJal 4 (by omega) (by omega) (by omega) (by decide), hSub, bioSetReg_x1]
      dsimp only [cL8, cCall, mkL, pSt, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hLoad, _, _, _⟩ := coreIoExec_bioBlock hok _ hnt hnp him hChkL hLoadEv
  dsimp only [cCall, mkL, pSt, pJal, p4, p3, p2, p1] at hLoad
  rw [show pcLoad + sz0 + sz1 + sz2 + sz3 + 16 + 4 = pcLoad + sz0 + sz1 + sz2 + sz3 + 20 by omega]
    at hLoad
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  exact ⟨_, hLoad⟩

/-- Exact 1-step pure `CoreIoExec` for BOTH Pass 1 (`stride = 16`, `pcLoad = 0x320`, `limit = 64`)
and Pass 2 inner (`stride = 2`, `pcLoad = 0x388`, `limit = 16 * b + 2`):
loads 8 words from `POLY_A[base + stride * (0..7)]`, invokes `radix8_ct_exec`, stores 8 words
back, increments `x10 += 4`, and branches back iff `base + 1 < limit`. -/
theorem ntt_r8_step_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {pcLoad stride base limit idx0 idx1 idx2 : Nat}
    {sz0 sz1 sz2 sz3 : Nat}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {curPA vecBuf : List (BitVec 32)}
    (hpcLo : 0x300 ≤ pcLoad) (hpcHi : pcLoad < 0x3c0) (hpcEv : pcLoad % 2 = 0)
    (hsz0 : sz0 = 2 ∨ sz0 = 4) (hsz1 : sz1 = 2 ∨ sz1 = 4)
    (hsz2 : sz2 = 2 ∨ sz2 = 4) (hsz3 : sz3 = 2 ∨ sz3 = 4)
    (hEnd : base + 7 * stride < 128) (hBaseLt : base < limit) (hLimLe : limit ≤ 128)
    (hi0 : idx0 < 128) (hi1 : idx1 + 1 < 128) (hi2 : idx2 + 3 < 128) (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (pcLoad + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base))
    (hx11 : c₀.regs.X11 = mlkemMask16Bv)
    (hsp32 : bioReadWord32 cfg.cid sh₀ (spInit + 32#32) = cfg.roBase +
      BitVec.ofNat 32 (48 + 2 * idx0))
    (hsp36 : bioReadWord32 cfg.cid sh₀ (spInit + 36#32) = cfg.roBase +
      BitVec.ofNat 32 (48 + 2 * idx1))
    (hsp40 : bioReadWord32 cfg.cid sh₀ (spInit + 40#32) = cfg.roBase +
      BitVec.ofNat 32 (48 + 2 * idx2))
    (hsp44 : bioReadWord32 cfg.cid sh₀ (spInit + 44#32) = polyABase + BitVec.ofNat 32 (4 * limit))
    (hsp48 : bioReadWord32 cfg.cid sh₀ (spInit + 48#32) = mlkemQInv32Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (_hpaL : curPA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    -- Load 8 + jal radix8 + Store 8 + adv + bne checks
    (hChks : let p1 := pcLoad + sz0
     let p2 := p1 + sz1
     let p3 := p2 + sz2
     let p4 := p3 + sz3
     let pJal := p4 + 16
     let pSt := pJal + 4
     let s1 := pSt + sz0
     let s2 := s1 + sz1
     let s3 := s2 + sz2
     let s4 := s3 + sz3
     let pAdv := s4 + 16
     checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
       [(pcLoad + cfg.subrOff, .LW .x12 ⟨.x10, .int64 0⟩, sz0),
        (p1 + cfg.subrOff, .LW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * stride))⟩, sz1),
        (p2 + cfg.subrOff, .LW .x14 ⟨.x10, .int64 (Int64.ofNat (8 * stride))⟩, sz2),
        (p3 + cfg.subrOff, .LW .x15 ⟨.x10, .int64 (Int64.ofNat (12 * stride))⟩, sz3),
        (p4 + cfg.subrOff, .LW .x5 ⟨.x10, .int64 (Int64.ofNat (16 * stride))⟩, 4),
        (p4 + 4 + cfg.subrOff, .LW .x6 ⟨.x10, .int64 (Int64.ofNat (20 * stride))⟩, 4),
        (p4 + 8 + cfg.subrOff, .LW .x7 ⟨.x10, .int64 (Int64.ofNat (24 * stride))⟩, 4),
        (p4 + 12 + cfg.subrOff, .LW .x26 ⟨.x10, .int64 (Int64.ofNat (28 * stride))⟩, 4),
        (pJal + cfg.subrOff, .JAL .x1 (.int64 (-(Int64.ofNat (pJal - 0x1fc)))), 4)] = true ∧
     checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
       [(pSt + cfg.subrOff, .SW .x12 ⟨.x10, .int64 0⟩, sz0),
        (s1 + cfg.subrOff, .SW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * stride))⟩, sz1),
        (s2 + cfg.subrOff, .SW .x14 ⟨.x10, .int64 (Int64.ofNat (8 * stride))⟩, sz2),
        (s3 + cfg.subrOff, .SW .x15 ⟨.x10, .int64 (Int64.ofNat (12 * stride))⟩, sz3),
        (s4 + cfg.subrOff, .SW .x5 ⟨.x10, .int64 (Int64.ofNat (16 * stride))⟩, 4),
        (s4 + 4 + cfg.subrOff, .SW .x6 ⟨.x10, .int64 (Int64.ofNat (20 * stride))⟩, 4),
        (s4 + 8 + cfg.subrOff, .SW .x7 ⟨.x10, .int64 (Int64.ofNat (24 * stride))⟩, 4),
        (s4 + 12 + cfg.subrOff, .SW .x26 ⟨.x10, .int64 (Int64.ofNat (28 * stride))⟩, 4),
        (pAdv + cfg.subrOff, .ADDI .x10 .x10 (.int64 4), 2),
        (pAdv + 2 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 44⟩, 2),
        (pAdv + 4 + cfg.subrOff, .BNE .x10 .x8 (.int64 (-(Int64.ofNat (pAdv + 4 - pcLoad)))), 4)] =
          true)
    -- Radix-8 subroutine check bundle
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
    let pExit := pcLoad + sz0 + sz1 + sz2 + sz3 + 20 + sz0 + sz1 + sz2 + sz3 + 24
    let nextPc :=
      BitVec.ofNat 32 (if base + 1 < limit then pcLoad + cfg.subrOff else pExit + cfg.subrOff)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (base + 1)) ∧
      c₁.regs.X11 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 → so ≠ 28 →
        bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid sh₁ polyABase 128 =
        applyRadix8At curPA base stride (nttZu idx0) (nttZu idx1) (nttZu (idx1 + 1))
          (nttZu idx2) (nttZu (idx2 + 1)) (nttZu (idx2 + 2)) (nttZu (idx2 + 3)) ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x440 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have ⟨hsz0e, hsz0lt⟩ : sz0 % 2 = 0 ∧ sz0 < 32 := by rcases hsz0 with rfl | rfl <;> decide
  have ⟨hsz1e, hsz1lt⟩ : sz1 % 2 = 0 ∧ sz1 < 32 := by rcases hsz1 with rfl | rfl <;> decide
  have ⟨hsz2e, hsz2lt⟩ : sz2 % 2 = 0 ∧ sz2 < 32 := by rcases hsz2 with rfl | rfl <;> decide
  have ⟨hsz3e, hsz3lt⟩ : sz3 % 2 = 0 ∧ sz3 < 32 := by rcases hsz3 with rfl | rfl <;> decide
  let p1 := pcLoad + sz0; let p2 := p1 + sz1; let p3 := p2 + sz2; let p4 := p3 + sz3
  let pJal := p4 + 16; let pSt := pJal + 4
  let s1 := pSt + sz0; let s2 := s1 + sz1; let s3 := s2 + sz2; let s4 := s3 + sz3
  let pAdv := s4 + 16; let pExit := pAdv + 8
  -- Opaque FVars for the 8 loaded words
  obtain ⟨w0, hw0⟩ : ∃ x, curPA.getD (base + stride * 0) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ x, curPA.getD (base + stride * 1) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ x, curPA.getD (base + stride * 2) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ x, curPA.getD (base + stride * 3) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ x, curPA.getD (base + stride * 4) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w5, hw5⟩ : ∃ x, curPA.getD (base + stride * 5) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w6, hw6⟩ : ∃ x, curPA.getD (base + stride * 6) 0#32 = x := ⟨_, rfl⟩
  obtain ⟨w7, hw7⟩ : ∃ x, curPA.getD (base + stride * 7) 0#32 = x := ⟨_, rfl⟩
  let storeOps : List (Nat × Operation × Nat) :=
    [(pSt + cfg.subrOff, .SW .x12 ⟨.x10, .int64 0⟩, sz0),
     (s1 + cfg.subrOff, .SW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * stride))⟩, sz1),
     (s2 + cfg.subrOff, .SW .x14 ⟨.x10, .int64 (Int64.ofNat (8 * stride))⟩, sz2),
     (s3 + cfg.subrOff, .SW .x15 ⟨.x10, .int64 (Int64.ofNat (12 * stride))⟩, sz3),
     (s4 + cfg.subrOff, .SW .x5 ⟨.x10, .int64 (Int64.ofNat (16 * stride))⟩, 4),
     (s4 + 4 + cfg.subrOff, .SW .x6 ⟨.x10, .int64 (Int64.ofNat (20 * stride))⟩, 4),
     (s4 + 8 + cfg.subrOff, .SW .x7 ⟨.x10, .int64 (Int64.ofNat (24 * stride))⟩, 4),
     (s4 + 12 + cfg.subrOff, .SW .x26 ⟨.x10, .int64 (Int64.ofNat (28 * stride))⟩, 4),
     (pAdv + cfg.subrOff, .ADDI .x10 .x10 (.int64 4), 2),
     (pAdv + 2 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 44⟩, 2),
     (pAdv + 4 + cfg.subrOff, .BNE .x10 .x8 (.int64 (-(Int64.ofNat (pAdv + 4 - pcLoad)))), 4)]
  -- Phase 1: load 8 words + jal .L_radix8_ct
  obtain ⟨_, hLoad⟩ := ntt_r8_step_load_exec hok hsz0 hsz1 hsz2 hsz3 hpcLo hpcHi hpcEv hEnd
    hoffLt hpc hnt hnp hx10 him hpa hChks.1
  let cCall : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x1fc + cfg.subrOff), gpioMask := w7,
              regs := { c₀.regs with
                X1 := BitVec.ofNat 32 (pSt + cfg.subrOff), X5 := w4, X6 := w5, X7 := w6,
                X12 := w0, X13 := w1, X14 := w2, X15 := w3 } }
  rw [show pcLoad + sz0 + sz1 + sz2 + sz3 + 20 = pSt by omega,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] at hLoad
  -- Phase 2: call radix8_ct_exec!
  obtain ⟨cR, pcsR, nR, hR8, hpcR, hntR, hnpR, hx2R, hx3R, hx10R, hx11R,
    hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, himR, hSpR, hpaR, hvbR⟩ :=
    radix8_ct_exec hok hi0 hi1 hi2 hoffLt (c₀ := cCall) (sh₀ := sh₀) rfl hnt hnp hx2 hx3 hx11
      hsp32 hsp36 hsp40 hsp48 him hpa hvb hChkSwar hChkPro hChkZ hChkL0 hChkL1 hChkL2 hChkEpi
  have hpcR' : cR.pc = BitVec.ofNat 32 (pSt + cfg.subrOff) := by
    have h1 := bv32_nextPc_even (pSt + cfg.subrOff) 0 (by omega) (by decide) (by omega)
    dsimp only [cCall] at hpcR
    rw [show BitVec.ofNat 32 (pSt + cfg.subrOff) &&& ~~~1#32 =
      BitVec.ofNat 32 (pSt + cfg.subrOff) by
      simpa using h1] at hpcR
    exact hpcR
  -- Phase 3: store 8 results back + adv x10 + lw x8, 44(sp) + bne
  let shR := bioWriteWord32 cfg.cid sh₀ (spInit + 28#32) (BitVec.ofNat 32 (pSt + cfg.subrOff))
  obtain ⟨o0, ho0⟩ : ∃ x, cR.regs.X12 = x := ⟨_, rfl⟩
  obtain ⟨o1, ho1⟩ : ∃ x, cR.regs.X13 = x := ⟨_, rfl⟩
  obtain ⟨o2, ho2⟩ : ∃ x, cR.regs.X14 = x := ⟨_, rfl⟩
  obtain ⟨o3, ho3⟩ : ∃ x, cR.regs.X15 = x := ⟨_, rfl⟩
  obtain ⟨o4, ho4⟩ : ∃ x, cR.regs.X5 = x := ⟨_, rfl⟩
  obtain ⟨o5, ho5⟩ : ∃ x, cR.regs.X6 = x := ⟨_, rfl⟩
  obtain ⟨o6, ho6⟩ : ∃ x, cR.regs.X7 = x := ⟨_, rfl⟩
  obtain ⟨o7, ho7⟩ : ∃ x, cR.gpioMask = x := ⟨_, rfl⟩
  let addrOf (m : Nat) : BitVec 32 :=
    polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (4 * (m * stride))).toBitVec.setWidth 32
  have hAddrNat : ∀ m : Nat, m < 8 → (addrOf m).toNat = 0xc00 + 4 * (base + m * stride) := by
    intro m hm
    have hmul : m * stride ≤ 7 * stride := Nat.mul_le_mul_right stride (by omega)
    dsimp only [addrOf]; rw [int64_ofNat_sw32 (4 * (m * stride)) (by omega)]
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let sh1 := bioWriteWord32 cfg.cid shR (addrOf 0) o0
  let sh2 := bioWriteWord32 cfg.cid sh1 (addrOf 1) o1
  let sh3 := bioWriteWord32 cfg.cid sh2 (addrOf 2) o2
  let sh4 := bioWriteWord32 cfg.cid sh3 (addrOf 3) o3
  let sh5 := bioWriteWord32 cfg.cid sh4 (addrOf 4) o4
  let sh6 := bioWriteWord32 cfg.cid sh5 (addrOf 5) o5
  let sh7 := bioWriteWord32 cfg.cid sh6 (addrOf 6) o6
  let sh8 := bioWriteWord32 cfg.cid sh7 (addrOf 7) o7
  have hF0 := polyA_writeWord_frame (sh := shR) (base := base) (0 * stride) o0 (by omega) hpaR hvbR
  have hF1 :=
    polyA_writeWord_frame (sh := sh1) (base := base) (1 * stride) o1 (by omega) hF0.1 hF0.2.1
  have hF2 :=
    polyA_writeWord_frame (sh := sh2) (base := base) (2 * stride) o2 (by omega) hF1.1 hF1.2.1
  have hF3 :=
    polyA_writeWord_frame (sh := sh3) (base := base) (3 * stride) o3 (by omega) hF2.1 hF2.2.1
  have hF4 :=
    polyA_writeWord_frame (sh := sh4) (base := base) (4 * stride) o4 (by omega) hF3.1 hF3.2.1
  have hF5 :=
    polyA_writeWord_frame (sh := sh5) (base := base) (5 * stride) o5 (by omega) hF4.1 hF4.2.1
  have hF6 :=
    polyA_writeWord_frame (sh := sh6) (base := base) (6 * stride) o6 (by omega) hF5.1 hF5.2.1
  have hF7 :=
    polyA_writeWord_frame (sh := sh7) (base := base) (7 * stride) o7 (by omega) hF6.1 hF6.2.1
  have hSp8 : ∀ so : Nat, so < 64 → so % 4 = 0 → so ≠ 28 →
      bioReadWord32 cfg.cid sh8 (spInit + BitVec.ofNat 32 so) =
        bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so) := by
    intro so hso hs4 hne
    exact (hF7.2.2 so hso hs4).trans ((hF6.2.2 so hso hs4).trans ((hF5.2.2 so hso hs4).trans
      ((hF4.2.2 so hso hs4).trans ((hF3.2.2 so hso hs4).trans ((hF2.2.2 so hso hs4).trans
      ((hF1.2.2 so hso hs4).trans ((hF0.2.2 so hso hs4).trans (hSpR so hso hs4 hne))))))))
  have hsp44_8 : bioReadWord32 cfg.cid sh8 (spInit + 44#32) = polyABase +
    BitVec.ofNat 32 (4 * limit) :=
    (hSp8 44 (by omega) (by decide) (by omega)).trans hsp44
  have hAdd4 : polyABase + BitVec.ofNat 32 (4 * base) + 4#32 = polyABase +
    BitVec.ofNat 32 (4 * (base + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hBne : (polyABase + BitVec.ofNat 32 (4 * (base + 1)) != polyABase +
    BitVec.ofNat 32 (4 * limit)) =
      decide (base + 1 < limit) := by
    by_cases hlt : base + 1 < limit
    · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    · have heq : base + 1 = limit := by omega
      rw [heq]; simp only [bne_self_eq_false, Nat.lt_irrefl, decide_false]
  let nextPc :=
    BitVec.ofNat 32 (if base + 1 < limit then pcLoad + cfg.subrOff else pExit + cfg.subrOff)
  let cS1 : BioCoreState := { cR with pc := BitVec.ofNat 32 (s1 + cfg.subrOff) }
  let cS2 : BioCoreState := { cR with pc := BitVec.ofNat 32 (s2 + cfg.subrOff) }
  let cS3 : BioCoreState := { cR with pc := BitVec.ofNat 32 (s3 + cfg.subrOff) }
  let cS4 : BioCoreState := { cR with pc := BitVec.ofNat 32 (s4 + cfg.subrOff) }
  let cS5 : BioCoreState := { cR with pc := BitVec.ofNat 32 (s4 + 4 + cfg.subrOff) }
  let cS6 : BioCoreState := { cR with pc := BitVec.ofNat 32 (s4 + 8 + cfg.subrOff) }
  let cS7 : BioCoreState := { cR with pc := BitVec.ofNat 32 (s4 + 12 + cfg.subrOff) }
  let cS8 : BioCoreState := { cR with pc := BitVec.ofNat 32 (pAdv + cfg.subrOff) }
  let cS9 : BioCoreState :=
    { cR with pc := BitVec.ofNat 32 (pAdv + 2 + cfg.subrOff),
                                      regs :=
                { cR.regs with X10 := polyABase +
                                        BitVec.ofNat 32 (4 * (base + 1)) } }
  let cS10 : BioCoreState :=
    { cR with pc := BitVec.ofNat 32 (pAdv + 4 + cfg.subrOff),
                                       regs :=
                { cR.regs with X8 := polyABase +
                                         BitVec.ofNat 32 (4 * limit),
                                                              X10 := polyABase +
                                                                BitVec.ofNat 32 (4 * (base + 1)) } }
  let c₁ : BioCoreState := { cS10 with pc := nextPc }
  have hx10R' : cR.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) := hx10R.trans hx10
  have hStEv : evalBioBlockSafe cfg.cid spInit.toNat storeOps cR shR = some (c₁, sh8) :=
    evalBioBlockSafe_cons (c₁ := cS1) (sh₁ := sh1) hpcR' (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcR', bioGetReg_x10, bioGetReg_x12, hx10R', ho0,
        show (0 : Int64) = Int64.ofNat (4 * (0 * stride)) by simp,
        ite_eq_left (by rw [hAddrNat 0 (by omega)]; simp [spInit]; omega),
        ite_eq_left (by rw [hAddrNat 0 (by omega)]; omega),
        hShift pSt sz0 (by omega) hsz0lt (by omega) hsz0e]) <|
    evalBioBlockSafe_cons (c₁ := cS2) (sh₁ := sh2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x13, show cS1.regs.X10 = polyABase +
        BitVec.ofNat 32 (4 * base) from hx10R',
        show cS1.regs.X13 = o1 from ho1, show 4 * stride = 4 * (1 * stride) by omega,
        ite_eq_left (by rw [hAddrNat 1 (by omega)]; simp [spInit]; omega),
        ite_eq_left (by rw [hAddrNat 1 (by omega)]; omega),
        show cS1.pc = BitVec.ofNat 32 (s1 + cfg.subrOff) from rfl,
        hShift s1 sz1 (by omega) hsz1lt (by omega) hsz1e]) <|
    evalBioBlockSafe_cons (c₁ := cS3) (sh₁ := sh3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x14, show cS2.regs.X10 = polyABase +
        BitVec.ofNat 32 (4 * base) from hx10R',
        show cS2.regs.X14 = o2 from ho2, show 8 * stride = 4 * (2 * stride) by omega,
        ite_eq_left (by rw [hAddrNat 2 (by omega)]; simp [spInit]; omega),
        ite_eq_left (by rw [hAddrNat 2 (by omega)]; omega),
        show cS2.pc = BitVec.ofNat 32 (s2 + cfg.subrOff) from rfl,
        hShift s2 sz2 (by omega) hsz2lt (by omega) hsz2e]) <|
    evalBioBlockSafe_cons (c₁ := cS4) (sh₁ := sh4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x15, show cS3.regs.X10 = polyABase +
        BitVec.ofNat 32 (4 * base) from hx10R',
        show cS3.regs.X15 = o3 from ho3, show 12 * stride = 4 * (3 * stride) by omega,
        ite_eq_left (by rw [hAddrNat 3 (by omega)]; simp [spInit]; omega),
        ite_eq_left (by rw [hAddrNat 3 (by omega)]; omega),
        show cS3.pc = BitVec.ofNat 32 (s3 + cfg.subrOff) from rfl,
        hShift s3 sz3 (by omega) hsz3lt (by omega) hsz3e]) <|
    evalBioBlockSafe_cons (c₁ := cS5) (sh₁ := sh5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x5, show cS4.regs.X10 = polyABase +
        BitVec.ofNat 32 (4 * base) from hx10R',
        show cS4.regs.X5 = o4 from ho4, show 16 * stride = 4 * (4 * stride) by omega,
        ite_eq_left (by rw [hAddrNat 4 (by omega)]; simp [spInit]; omega),
        ite_eq_left (by rw [hAddrNat 4 (by omega)]; omega),
        show cS4.pc = BitVec.ofNat 32 (s4 + cfg.subrOff) from rfl,
        hShift s4 4 (by omega) (by omega) (by omega) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cS6) (sh₁ := sh6) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x6, show cS5.regs.X10 = polyABase +
        BitVec.ofNat 32 (4 * base) from hx10R',
        show cS5.regs.X6 = o5 from ho5, show 20 * stride = 4 * (5 * stride) by omega,
        ite_eq_left (by rw [hAddrNat 5 (by omega)]; simp [spInit]; omega),
        ite_eq_left (by rw [hAddrNat 5 (by omega)]; omega),
        show cS5.pc = BitVec.ofNat 32 (s4 + 4 + cfg.subrOff) from rfl,
        hShift (s4 + 4) 4 (by omega) (by omega) (by omega) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cS7) (sh₁ := sh7) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x7, show cS6.regs.X10 = polyABase +
        BitVec.ofNat 32 (4 * base) from hx10R',
        show cS6.regs.X7 = o6 from ho6, show 24 * stride = 4 * (6 * stride) by omega,
        ite_eq_left (by rw [hAddrNat 6 (by omega)]; simp [spInit]; omega),
        ite_eq_left (by rw [hAddrNat 6 (by omega)]; omega),
        show cS6.pc = BitVec.ofNat 32 (s4 + 8 + cfg.subrOff) from rfl,
        hShift (s4 + 8) 4 (by omega) (by omega) (by omega) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cS8) (sh₁ := sh8) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x26, show cS7.regs.X10 = polyABase +
        BitVec.ofNat 32 (4 * base) from hx10R',
        show cS7.gpioMask = o7 from ho7, show 28 * stride = 4 * (7 * stride) by omega,
        ite_eq_left (by rw [hAddrNat 7 (by omega)]; simp [spInit]; omega),
        ite_eq_left (by rw [hAddrNat 7 (by omega)]; omega),
        show cS7.pc = BitVec.ofNat 32 (s4 + 12 + cfg.subrOff) from rfl,
        hShift (s4 + 12) 4 (by omega) (by omega) (by omega) (by decide)]
      dsimp only [cS7, cS8, pAdv, sh8, addrOf]
      rw [← ho7]) <|
    evalBioBlockSafe_cons (c₁ := cS9) (sh₁ := sh8) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cS8.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) from hx10R',
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hAdd4, bioSetReg_x10,
        show cS8.pc = BitVec.ofNat 32 (pAdv + cfg.subrOff) from rfl,
        hShift pAdv 2 (by omega) (by omega) (by omega) (by decide)]
      dsimp only [cS8, cS9, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS10) (sh₁ := sh8) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cS9.regs.X2 = spInit from hx2R,
        show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl, hsp44_8, bioSetReg_x8,
        show cS9.pc = BitVec.ofNat 32 (pAdv + 2 + cfg.subrOff) from rfl,
        hShift (pAdv + 2) 2 (by omega) (by omega) (by omega) (by decide)]
      dsimp only [cS9, cS10, BioRegs.set, show pAdv + 2 + 2 = pAdv + 4 by omega]) <|
    evalBioBlockSafe_cons (c₁ := c₁) (sh₁ := sh8) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x8,
        show cS10.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (base + 1)) from rfl,
        show cS10.regs.X8 = polyABase + BitVec.ofNat 32 (4 * limit) from rfl, hBne,
        show cS10.pc = BitVec.ofNat 32 (pAdv + 4 + cfg.subrOff) from rfl]
      by_cases hlt : base + 1 < limit
      · have hBack := bv32_shift_pc_sub (pAdv + 4) cfg.subrOff (pAdv + 4 - pcLoad)
          (by omega) (by omega) hse (by omega) (by omega)
        rw [show pAdv + 4 - (pAdv + 4 - pcLoad) = pcLoad by omega] at hBack
        simp only [c₁, nextPc, hlt, decide_true, ↓reduceIte, hBack]
      · simp only [c₁, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
          hShift (pAdv + 4) 4 (by omega) (by omega) (by omega) (by decide),
          show pAdv + 4 + 4 = pExit by omega])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hSt, _, _, him8⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := cR) (sh₀ := shR) hntR hnpR himR hChks.2 hStEv
  have hPa8 : readBioWords cfg.cid sh8 polyABase 128 =
      applyRadix8At curPA base stride (nttZu idx0) (nttZu idx1) (nttZu (idx1 + 1))
        (nttZu idx2) (nttZu (idx2 + 1)) (nttZu (idx2 + 2)) (nttZu (idx2 + 3)) := by
    rw [hF7.1]
    dsimp only [applyRadix8At]
    rw [← ho0, ← ho1, ← ho2, ← ho3, ← ho4, ← ho5, ← ho6, ← ho7,
      hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
    dsimp only [cCall]
    rw [← hw0, ← hw1, ← hw2, ← hw3, ← hw4, ← hw5, ← hw6, ← hw7]
    rw [show 0 * stride = 0 by omega, Nat.add_zero, show 1 * stride = stride by omega]
  have hSeq := coreIoExec_seq (coreIoExec_seq hLoad hR8) hSt
  exact ⟨c₁, sh8, _, _, (fun clks hcl => by
      have h := hSeq clks hcl; rw [List.append_nil, List.append_nil] at h; exact h),
    rfl, hntR, hnpR, hx2R, hx3R, rfl, hx11R, him8, hSp8, hPa8, hF7.2.1⟩

/-! ## 3. Pass 3 (`0x3ec..0x428 + subrOff`, 64 Inline SWAR Butterflies) -/

noncomputable def nttPass3HeadOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x3ec + off, .LW .x12 ⟨.x10, .int64 0⟩, 2),
   (0x3ee + off, .LW .x13 ⟨.x10, .int64 4⟩, 2)]

noncomputable def nttPass3BodyOps (off : Nat) : List (Nat × Operation × Nat) :=
  [(0x3fc + off, .SRLI .x8 .x13 16, 4),
   (0x400 + off, .AND .x9 .x13 .x11, 4),
   (0x404 + off, .MUL .x8 .x8 .x27, 4),
   (0x408 + off, .MUL .x9 .x9 .x27, 4),
   (0x40c + off, .MULHU .x8 .x8 .x3, 4),
   (0x410 + off, .MULHU .x9 .x9 .x3, 4),
   (0x414 + off, .SLLI .x8 .x8 16, 2),
   (0x416 + off, .OR .x8 .x8 .x9, 2),
   (0x418 + off, .SUB .x13 .x12 .x8, 4),
   (0x41c + off, .ADD .x12 .x12 .x8, 4),
   (0x420 + off, .SW .x12 ⟨.x10, .int64 0⟩, 2),
   (0x422 + off, .SW .x13 ⟨.x10, .int64 4⟩, 2),
   (0x424 + off, .ADDI .x10 .x10 (.int64 8), 2),
   (0x426 + off, .ADDI .x4 .x4 (.int64 2), 2),
   (0x428 + off, .BNE .x10 .x5 (.int64 (-60)), 4)]

/-- Full 64-butterfly Pass 3 loop `j .. 64` of `.L_ntt_poly_a`. -/
theorem ntt_pass3_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (j : Nat) (hj : j ≤ 64) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {curPA vecBuf : List (BitVec 32)} (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x3ec + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + j)))
    (hx5 : c₀.regs.X5 = vecBufBase)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (8 * j))
    (hx11 : c₀.regs.X11 = mlkemMask16Bv)
    (hsp48 : bioReadWord32 cfg.cid sh₀ (spInit + 48#32) = mlkemQInv32Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : curPA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChkH : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (nttPass3HeadOps cfg.subrOff) = true)
    (hChkZ : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x3f0 + cfg.subrOff, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
       (0x3f4 + cfg.subrOff, .LW .x8 ⟨.x2, .int64 48⟩, 4),
       (0x3f8 + cfg.subrOff, .MUL .x27 .x27 .x8, 4)] = true)
    (hChkB : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (nttPass3BodyOps cfg.subrOff) =
      true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      (j < 64 → c₁.pc = BitVec.ofNat 32 (0x42c + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X11 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid sh₁ polyABase 128 =
        (List.range' j (64 - j)).foldl (fun pa i =>
          let a := pa.getD (2 * i) 0#32
          let b := pa.getD (2 * i + 1) 0#32
          let (a', b') := swarCt a b (nttZu (64 + i))
          (pa.set (2 * i) a').set (2 * i + 1) b') curPA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x440 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  induction hrem : 64 - j generalizing j c₀ sh₀ curPA with
  | zero =>
    have hjEq : j = 64 := by omega
    subst hjEq
    exact ⟨c₀, sh₀, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hnt, hnp, hx2, hx3, hx11, him, fun _ _ _ => rfl, hpa, hvb⟩
  | succ r ih =>
    have hjLt : j < 64 := by omega
    obtain ⟨a, ha⟩ : ∃ x, curPA.getD (2 * j) 0#32 = x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ x, curPA.getD (2 * j + 1) 0#32 = x := ⟨_, rfl⟩
    obtain ⟨zu, hzu⟩ : ∃ x, nttZu (64 + j) = x := ⟨_, rfl⟩
    have hx10' : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (2 * j)) := by
      simpa [show 4 * (2 * j) = 8 * j by omega] using hx10
    have hRa : bioReadWord32 cfg.cid sh₀
        (polyABase + BitVec.ofNat 32 (4 * (2 * j)) + (0 : Int64).toBitVec.setWidth 32) = a :=
      (polyA_readWord (base := 2 * j) 0 (by omega) hpa).trans ha
    have hRb : bioReadWord32 cfg.cid sh₀
        (polyABase + BitVec.ofNat 32 (4 * (2 * j)) + (4 : Int64).toBitVec.setWidth 32) = b :=
      (polyA_readWord (base := 2 * j) 1 (by omega) hpa).trans hb
    let cH1 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x3ee + cfg.subrOff),
                                        regs := { c₀.regs with X12 := a } }
    let cH2 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x3f0 + cfg.subrOff),
                                        regs := { c₀.regs with X12 := a, X13 := b } }
    have hEvH : evalBioBlockSafe cfg.cid spInit.toNat (nttPass3HeadOps cfg.subrOff) c₀ sh₀ =
      some (cH2, sh₀) :=
      evalBioBlockSafe_cons (c₁ := cH1) hpc (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc, bioGetReg_x10, hx10', hRa, bioSetReg_x12,
          hShift 0x3ec 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cH1, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cH2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cH1.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (2 * j)) from hx10',
          hRb, bioSetReg_x13, show cH1.pc = BitVec.ofNat 32 (0x3ee + cfg.subrOff) from rfl,
          hShift 0x3ee 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cH1, cH2, BioRegs.set])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hH, _, _, _⟩ :=
      coreIoExec_bioBlock hok (nttPass3HeadOps cfg.subrOff) hnt hnp him hChkH hEvH
    obtain ⟨_, hZ⟩ := load_ntt_zu_exec hok (pcBase := 0x3f0) (zOff := 0) (zIdx := 64 + j)
      (c₀ := cH2) (sh₀ := sh₀) (by omega) (by decide) (by omega) (by omega) hoffLt rfl hnt hnp hx2
      (by simpa [cH2] using hx4) hsp48 him hChkZ
    let cZ : BioCoreState := { cH2 with pc := BitVec.ofNat 32 (0x3fc + cfg.subrOff),
                                        regs := { cH2.regs with X8 := mlkemQInv32Bv }, eventMask :=
                                          zu }
    rw [hzu] at hZ
    -- Inline SWAR butterfly + stores + pointer advances
    obtain ⟨hi, hhi⟩ : ∃ x, b >>> 16 = x := ⟨_, rfl⟩
    obtain ⟨lo, hlo⟩ : ∃ x, b &&& mlkemMask16Bv = x := ⟨_, rfl⟩
    obtain ⟨hiZ, hhiZ⟩ : ∃ x, hi * zu = x := ⟨_, rfl⟩
    obtain ⟨loZ, hloZ⟩ : ∃ x, lo * zu = x := ⟨_, rfl⟩
    obtain ⟨hiP, hhiP⟩ : ∃ x, bvPlantardU hi zu = x := ⟨_, rfl⟩
    obtain ⟨loP, hloP⟩ : ∃ x, bvPlantardU lo zu = x := ⟨_, rfl⟩
    obtain ⟨hiS, hhiS⟩ : ∃ x, hiP <<< 16 = x := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ x, hiS ||| loP = x := ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ : ∃ x, a + t = x := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ x, a - t = x := ⟨_, rfl⟩
    have hPlHi : ((hiZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      hiP := by
      rw [← hhiZ, ← hhiP]; rfl
    have hPlLo : ((loZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      loP := by
      rw [← hloZ, ← hloP]; rfl
    have hTEq : t = bvSwarPl b zu := by rw [← ht, ← hhiS, ← hhiP, ← hloP, ← hhi, ← hlo]; rfl
    let addr0 := polyABase + BitVec.ofNat 32 (4 * (2 * j)) + (0 : Int64).toBitVec.setWidth 32
    let addr1 := polyABase + BitVec.ofNat 32 (4 * (2 * j)) + (4 : Int64).toBitVec.setWidth 32
    have hA0Nat : addr0.toNat = 0xc00 + 8 * j := by
      simp [addr0, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hA1Nat : addr1.toNat = 0xc00 + 8 * j + 4 := by
      simp [addr1, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hAdd8 : polyABase + BitVec.ofNat 32 (4 * (2 * j)) + 8#32 = polyABase +
      BitVec.ofNat 32 (8 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hAddZ2 : cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + j)) + 2#32 =
        cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + (j + 1))) := by
      apply BitVec.eq_of_toNat_eq
      have hro := hok.roBaseEq; have hmax := hok.maxBytesEq; have htf := hok.imemLenLt
      unfold imemWordsOfImage at htf; rw [List.length_append, packHalfwordsToWords32_length] at htf
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBne : (polyABase + BitVec.ofNat 32 (8 * (j + 1)) != vecBufBase) =
      decide (j + 1 < 64) := by
      by_cases hlt : j + 1 < 64
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have hj63 : j = 63 := by omega
        subst hj63; decide
    let shM1 := bioWriteWord32 cfg.cid sh₀ addr0 a'
    let shM2 := bioWriteWord32 cfg.cid shM1 addr1 b'
    let nextPc := BitVec.ofNat 32 (if j + 1 < 64 then 0x3ec + cfg.subrOff else 0x42c + cfg.subrOff)
    let mkB (pcO : Nat) (r4 r8 r9 r10 r12 r13 : BitVec 32) : BioCoreState :=
      { cZ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                regs :=
                { cZ.regs with
                  X4 := r4, X8 := r8, X9 := r9, X10 := r10, X12 := r12,
                  X13 := r13 } }
    let x40 := cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + j))
    let x41 := cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + (j + 1)))
    let x100 := polyABase + BitVec.ofNat 32 (4 * (2 * j))
    let x101 := polyABase + BitVec.ofNat 32 (8 * (j + 1))
    let cB1  := mkB 0x400 x40 hi cZ.regs.X9 x100 a b
    let cB2  := mkB 0x404 x40 hi lo x100 a b
    let cB3  := mkB 0x408 x40 hiZ lo x100 a b
    let cB4  := mkB 0x40c x40 hiZ loZ x100 a b
    let cB5  := mkB 0x410 x40 hiP loZ x100 a b
    let cB6  := mkB 0x414 x40 hiP loP x100 a b
    let cB7  := mkB 0x416 x40 hiS loP x100 a b
    let cB8  := mkB 0x418 x40 t loP x100 a b
    let cB9  := mkB 0x41c x40 t loP x100 a b'
    let cB10 := mkB 0x420 x40 t loP x100 a' b'
    let cB11 := mkB 0x422 x40 t loP x100 a' b'
    let cB12 := mkB 0x424 x40 t loP x100 a' b'
    let cB13 := mkB 0x426 x40 t loP x101 a' b'
    let cB14 := mkB 0x428 x41 t loP x101 a' b'
    let cM : BioCoreState := { cB14 with pc := nextPc }
    have hEvB : evalBioBlockSafe cfg.cid spInit.toNat (nttPass3BodyOps cfg.subrOff) cZ sh₀ =
      some (cM, shM2) :=
      evalBioBlockSafe_cons (c₁ := cB1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, show cZ.regs.X13 = b from rfl, ite_eq_left (by omega : 16 < 32), hhi,
          bioSetReg_x8, show cZ.pc = BitVec.ofNat 32 (0x3fc + cfg.subrOff) from rfl,
          hShift 0x3fc 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB1, mkB, BioRegs.set, x40, x100]
        rw [show cZ.regs.X4 = _ from hx4, show cZ.regs.X10 = _ from hx10']) <|
      evalBioBlockSafe_cons (c₁ := cB2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x11, show cB1.regs.X13 = b from rfl,
          show cB1.regs.X11 = mlkemMask16Bv from hx11, hlo, bioSetReg_x9,
          show cB1.pc = BitVec.ofNat 32 (0x400 + cfg.subrOff) from rfl,
          hShift 0x400 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB1, cB2, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x8, bioGetReg_x27, show cB2.regs.X8 = hi from rfl, show cB2.eventMask =
          zu from rfl,
          hhiZ, bioSetReg_x8, show cB2.pc = BitVec.ofNat 32 (0x404 + cfg.subrOff) from rfl,
          hShift 0x404 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB2, cB3, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB4) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x9, bioGetReg_x27, show cB3.regs.X9 = lo from rfl, show cB3.eventMask =
          zu from rfl,
          hloZ, bioSetReg_x9, show cB3.pc = BitVec.ofNat 32 (0x408 + cfg.subrOff) from rfl,
          hShift 0x408 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB3, cB4, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB5) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x8, bioGetReg_x3, show cB4.regs.X8 = hiZ from rfl,
          show cB4.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlHi, bioSetReg_x8,
          show cB4.pc = BitVec.ofNat 32 (0x40c + cfg.subrOff) from rfl,
          hShift 0x40c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB4, cB5, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB6) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x9, bioGetReg_x3, show cB5.regs.X9 = loZ from rfl,
          show cB5.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlLo, bioSetReg_x9,
          show cB5.pc = BitVec.ofNat 32 (0x410 + cfg.subrOff) from rfl,
          hShift 0x410 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB5, cB6, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB7) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x8, show cB6.regs.X8 = hiP from rfl, ite_eq_left (by omega : 16 < 32), hhiS,
          bioSetReg_x8, show cB6.pc = BitVec.ofNat 32 (0x414 + cfg.subrOff) from rfl,
          hShift 0x414 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB6, cB7, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB8) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x8, bioGetReg_x9, show cB7.regs.X8 = hiS from rfl, show cB7.regs.X9 =
          loP from rfl,
          ht, bioSetReg_x8, show cB7.pc = BitVec.ofNat 32 (0x416 + cfg.subrOff) from rfl,
          hShift 0x416 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB7, cB8, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB9) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x8, show cB8.regs.X12 = a from rfl, show cB8.regs.X8 =
          t from rfl,
          hb', bioSetReg_x13, show cB8.pc = BitVec.ofNat 32 (0x418 + cfg.subrOff) from rfl,
          hShift 0x418 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB8, cB9, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB10) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x8, show cB9.regs.X12 = a from rfl, show cB9.regs.X8 =
          t from rfl,
          ha', bioSetReg_x12, show cB9.pc = BitVec.ofNat 32 (0x41c + cfg.subrOff) from rfl,
          hShift 0x41c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB9, cB10, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB11) (sh₁ := shM1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x12, show cB10.regs.X10 = x100 from rfl, show cB10.regs.X12 =
          a' from rfl,
          ite_eq_left (by rw [hA0Nat]; simp [spInit]; omega),
          ite_eq_left (by rw [hA0Nat]; omega),
          show cB10.pc = BitVec.ofNat 32 (0x420 + cfg.subrOff) from rfl,
          hShift 0x420 2 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := cB12) (sh₁ := shM2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x13, show cB11.regs.X10 = x100 from rfl, show cB11.regs.X13 =
          b' from rfl,
          ite_eq_left (by rw [hA1Nat]; simp [spInit]; omega),
          ite_eq_left (by rw [hA1Nat]; omega),
          show cB11.pc = BitVec.ofNat 32 (0x422 + cfg.subrOff) from rfl,
          hShift 0x422 2 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := cB13) (sh₁ := shM2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show cB12.regs.X10 = x100 from rfl,
          show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, hAdd8, bioSetReg_x10,
          show cB12.pc = BitVec.ofNat 32 (0x424 + cfg.subrOff) from rfl,
          hShift 0x424 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB12, cB13, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cB14) (sh₁ := shM2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x4, show cB13.regs.X4 = x40 from rfl,
          show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl, hAddZ2, bioSetReg_x4,
          show cB13.pc = BitVec.ofNat 32 (0x426 + cfg.subrOff) from rfl,
          hShift 0x426 2 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [cB13, cB14, mkB, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := cM) (sh₁ := shM2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x5, show cB14.regs.X10 = x101 from rfl,
          show cB14.regs.X5 = vecBufBase from hx5, hBne,
          show cB14.pc = BitVec.ofNat 32 (0x428 + cfg.subrOff) from rfl]
        by_cases hlt : j + 1 < 64
        · have hBack : (BitVec.ofNat 32 (0x428 + cfg.subrOff) +
            (-60 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x3ec + cfg.subrOff) :=
            bv32_shift_pc_sub 0x428 cfg.subrOff 60 (by omega) (by decide) hse (by decide) (by omega)
          simp only [cM, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [cM, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x428 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hB, _, _, himM⟩ :=
      coreIoExec_bioBlock hok (nttPass3BodyOps cfg.subrOff) (c₀ := cZ) hnt hnp him hChkB hEvB
    have hF0 := polyA_writeWord_frame (sh := sh₀) (base := 2 * j) 0 a' (by omega) hpa hvb
    have hF1 := polyA_writeWord_frame (sh := shM1) (base := 2 * j) 1 b' (by omega) hF0.1 hF0.2.1
    have hSpM : ∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid shM2 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so) :=
      fun so hso hs4 => (hF1.2.2 so hso hs4).trans (hF0.2.2 so hso hs4)
    have hPairEq : (curPA.set (2 * j) a').set (2 * j + 1) b' =
        (let p := swarCt (curPA.getD (2 * j) 0#32) (curPA.getD (2 * j + 1) 0#32) (nttZu (64 + j));
         (curPA.set (2 * j) p.1).set (2 * j + 1) p.2) := by
      dsimp only [swarCt]; rw [ha, hb, hzu, ← hTEq, ha', hb']
    have hStep := coreIoExec_seq (coreIoExec_seq hH hZ) hB
    cases r with
    | zero =>
      have hj63 : j = 63 := by omega
      subst hj63
      refine ⟨cM, shM2, _, _, (fun clks hcl => by
          have h := hStep clks hcl; rw [List.append_nil, List.append_nil] at h; exact h),
        fun _ => by simp [cM, nextPc], hnt, hnp, hx2, hx3, hx11, himM, hSpM, ?_, hF1.2.1⟩
      exact hF1.1.trans hPairEq
    | succ r' =>
      have hj1Lt : j + 1 < 64 := by omega
      obtain ⟨c₁, sh₁, pcsR, nR, hRest, hpc1, hnt1, hnp1, hx21, hx31, hx111,
        him1, hSp1, hpa1, hvb1⟩ :=
        ih (j +
          1) (by omega) (c₀ := cM) (sh₀ := shM2) (curPA := (curPA.set (2 * j) a').set (2 * j +
            1) b')
          (by simp [cM, nextPc, hj1Lt]) hnt hnp hx2 hx3 rfl hx5 rfl hx11
          ((hSpM 48 (by omega) (by decide)).trans hsp48) himM (by simp [hpaL])
          hF1.1 hF1.2.1 (by omega)
      have hSeq := coreIoExec_seq hStep hRest
      refine ⟨c₁, sh₁, _, _, (fun clks hcl => by
          have h := hSeq clks hcl; simp only [List.append_nil] at h; exact h),
        fun _ => hpc1 hj1Lt, hnt1, hnp1, hx21, hx31, hx111, him1,
        fun so hso hs4 => (hSp1 so hso hs4).trans (hSpM so hso hs4), ?_, hvb1⟩
      rw [hpa1, hPairEq]
      conv => rhs; rw [List.range'_succ, List.foldl_cons]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
