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
    (a sz : Nat) (ha : a < 0x450 ∧ a % 2 = 0 ∧ sz < 64 ∧ sz % 2 = 0) :
    (BitVec.ofNat 32 (a + off) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 ((a + sz) + off) :=
  bv32_shift_pc_add a off sz ha.2.1 hoff ha.2.2.2 (by omega)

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
          $ts,*, Int64.toBitVec_ofNat, BitVec.reduceSetWidth,
          Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod]
      try rfl))

local macro "bio_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat bio_step [$ts,*]
    try exact evalBioBlockSafe_nil _ _ _ _))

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
    apply BitVec.eq_of_toNat_eq
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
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
    apply BitVec.eq_of_toNat_eq
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hNat : (polyABase + BitVec.ofNat 32 (4 * (base + off))).toNat = 0xc00 + 4 *
    (base + off) := by
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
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
    simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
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
  have hShift := bv32_shift_add hse hoffLt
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
    have hReadW : bioReadWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) = w := by
      simpa using (polyA_readWord (base := k) 0 (by omega) hpa).trans hw
    have hPAAddr : (polyABase + BitVec.ofNat 32 (4 * k)).toNat = 0xc00 + 4 * k := by
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hAdd4 : polyABase + BitVec.ofNat 32 (4 * k) + 4#32 = polyABase +
      BitVec.ofNat 32 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hBne : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != polyABase + 256#32) =
      decide (k + 1 < 64) := by
      by_cases hlt : k + 1 < 64
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        omega
      · have hk63 : k = 63 := by omega
        subst hk63
        decide
    have hBack : (BitVec.ofNat 32 (0x300 + cfg.subrOff) + (-8 : Int64).toBitVec.setWidth 32) &&&
        ~~~1#32 = BitVec.ofNat 32 (0x2f8 + cfg.subrOff) :=
      bv32_shift_pc_sub 0x300 cfg.subrOff 8 (by omega) (by decide) hse (by decide) (by omega)
    let shM := bioWriteWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) w'
    let nextPc := BitVec.ofNat 32 (if k + 1 < 64 then 0x2f8 + cfg.subrOff else 0x304 + cfg.subrOff)
    let cM : BioCoreState :=
      { c₀ with pc := nextPc,
                regs := { c₀.regs with X10 := polyABase + BitVec.ofNat 32 (4 * (k + 1)),
                                       X12 := w' } }
    have hEv : evalBioBlockSafe cfg.cid spInit.toNat (nttPrebiasOps cfg.subrOff) c₀ sh₀ =
      some (cM, shM) := by
      dsimp only [nttPrebiasOps]
      bio_run [hShift, hx10, hx11, hx27.trans hqq7, hReadW, hw', hAdd4, hBne, hBack,
        show spInit.toNat ≤ (polyABase + BitVec.ofNat 32 (4 * k)).toNat by
          rw [hPAAddr]
          simp [spInit]
          omega,
        show (polyABase + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 by rw [hPAAddr]; omega]
      dsimp only [evalBioBlockSafe, cM, nextPc, shM]
      by_cases hlt : k + 1 < 64 <;> simp [hlt, hx11, hx27, hqq7]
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
      intro so hso hs4
      simpa [shM] using hSpM so hso hs4
    have hW'Eq : w' = curPA.getD k 0#32 + 0x5b075b07#32 := by rw [← hw', ← hw, ← hqq7]
    cases r with
    | zero =>
      have hk63 : k = 63 := by omega
      subst hk63
      refine ⟨cM, shM, _, _, hIter, fun _ => by simp [cM, nextPc], hnt, hnp, hx2, hx3, hx8, hx9,
        himM, hSpM', ?_, hvbM'⟩
      rw [hpaM', hW'Eq]
      rfl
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
  let cCall : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x1fc + cfg.subrOff),
              regs := { c₀.regs with X1 := BitVec.ofNat 32 (pSt + cfg.subrOff),
                                     X5 := w4, X6 := w5, X7 := w6,
                                     X12 := w0, X13 := w1, X14 := w2, X15 := w3 },
              gpioMask := w7 }
  have hSub : (BitVec.ofNat 32 (pJal + cfg.subrOff) +
      (-(Int64.ofNat (pJal - 0x1fc))).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (0x1fc + cfg.subrOff) := by
    have h := bv32_shift_pc_sub pJal cfg.subrOff (pJal - 0x1fc)
      (by omega) (by omega) hse (by omega) (by omega)
    rwa [show pJal - (pJal - 0x1fc) = 0x1fc by omega] at h
  have hP0 := hShift pcLoad sz0 (by omega) hsz0lt hpcEv hsz0e
  have hP1 := hShift p1 sz1 (by omega) hsz1lt (by omega) hsz1e
  have hP2 := hShift p2 sz2 (by omega) hsz2lt (by omega) hsz2e
  have hP3 := hShift p3 sz3 (by omega) hsz3lt (by omega) hsz3e
  have hP4 := hShift p4 4 (by omega) (by omega) (by omega) (by decide)
  have hP5 : (BitVec.ofNat 32 (p4 + 4 + cfg.subrOff) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (p4 + 8 + cfg.subrOff) := by
    simpa [show p4 + 4 + 4 = p4 + 8 by omega] using
      hShift (p4 + 4) 4 (by omega) (by omega) (by omega) (by decide)
  have hP6 : (BitVec.ofNat 32 (p4 + 8 + cfg.subrOff) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (p4 + 12 + cfg.subrOff) := by
    simpa [show p4 + 8 + 4 = p4 + 12 by omega] using
      hShift (p4 + 8) 4 (by omega) (by omega) (by omega) (by decide)
  have hP7 : (BitVec.ofNat 32 (p4 + 12 + cfg.subrOff) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pJal + cfg.subrOff) := by
    simpa [pJal, show p4 + 12 + 4 = p4 + 16 by omega] using
      hShift (p4 + 12) 4 (by omega) (by omega) (by omega) (by decide)
  have hP8 : (BitVec.ofNat 32 (pJal + cfg.subrOff) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pSt + cfg.subrOff) :=
    hShift pJal 4 (by omega) (by omega) (by omega) (by decide)
  have hR0 : bioReadWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * base)) = w0 := by
    simpa using (hrW 0 (by omega)).trans hw0
  have hR1 : bioReadWord32 cfg.cid sh₀
      (polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (4 * stride)).toBitVec.setWidth 32) =
      w1 := by
        simpa [show 4 * (1 * stride) = 4 * stride by omega] using (hrW 1 (by omega)).trans hw1
  have hR2 : bioReadWord32 cfg.cid sh₀
      (polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (8 * stride)).toBitVec.setWidth 32) =
      w2 := by
        simpa [show 4 * (2 * stride) = 8 * stride by omega] using (hrW 2 (by omega)).trans hw2
  have hR3 : bioReadWord32 cfg.cid sh₀
      (polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (12 * stride)).toBitVec.setWidth 32) =
      w3 := by
        simpa [show 4 * (3 * stride) = 12 * stride by omega] using (hrW 3 (by omega)).trans hw3
  have hR4 : bioReadWord32 cfg.cid sh₀
      (polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (16 * stride)).toBitVec.setWidth 32) =
      w4 := by
        simpa [show 4 * (4 * stride) = 16 * stride by omega] using (hrW 4 (by omega)).trans hw4
  have hR5 : bioReadWord32 cfg.cid sh₀
      (polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (20 * stride)).toBitVec.setWidth 32) =
      w5 := by
        simpa [show 4 * (5 * stride) = 20 * stride by omega] using (hrW 5 (by omega)).trans hw5
  have hR6 : bioReadWord32 cfg.cid sh₀
      (polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (24 * stride)).toBitVec.setWidth 32) =
      w6 := by
        simpa [show 4 * (6 * stride) = 24 * stride by omega] using (hrW 6 (by omega)).trans hw6
  have hR7 : bioReadWord32 cfg.cid sh₀
      (polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat (28 * stride)).toBitVec.setWidth 32) =
      w7 := by
        simpa [show 4 * (7 * stride) = 28 * stride by omega] using (hrW 7 (by omega)).trans hw7
  have hLoadEv : evalBioBlockSafe cfg.cid spInit.toNat loadOps c₀ sh₀ = some (cCall, sh₀) := by
    dsimp only [loadOps]
    bio_run [hx10, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7,
      hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hSub]
    simp only [evalBioBlockSafe, cCall, hx10]
  have ⟨hLoad, _, _, _⟩ := coreIoExec_bioBlock hok _ hnt hnp him hChkL hLoadEv
  dsimp only [cCall, pSt, pJal, p4, p3, p2, p1] at hLoad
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
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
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
    apply BitVec.eq_of_toNat_eq
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBne : (polyABase + BitVec.ofNat 32 (4 * (base + 1)) != polyABase +
    BitVec.ofNat 32 (4 * limit)) =
      decide (base + 1 < limit) := by
    by_cases hlt : base + 1 < limit
    · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      omega
    · have heq : base + 1 = limit := by omega
      rw [heq]
      simp only [bne_self_eq_false, Nat.lt_irrefl, decide_false]
  let nextPc :=
    BitVec.ofNat 32 (if base + 1 < limit then pcLoad + cfg.subrOff else pExit + cfg.subrOff)
  let c₁ : BioCoreState :=
    { cR with pc := nextPc,
              regs := { cR.regs with X8 := polyABase + BitVec.ofNat 32 (4 * limit),
                                     X10 := polyABase + BitVec.ofNat 32 (4 * (base + 1)) } }
  have hx10R' : cR.regs.X10 = polyABase + BitVec.ofNat 32 (4 * base) := hx10R.trans hx10
  have hBndGe : ∀ m : Nat, m < 8 → spInit.toNat ≤ (addrOf m).toNat := fun m hm => by
    rw [hAddrNat m hm]
    simp [spInit]
    omega
  have hBndLt : ∀ m : Nat, m < 8 → (addrOf m).toNat < 0x1000 := fun m hm => by
    have : m * stride ≤ 7 * stride := Nat.mul_le_mul_right stride (by omega)
    rw [hAddrNat m hm]
    omega
  have hBack : (BitVec.ofNat 32 (pAdv + 4 + cfg.subrOff) +
      (-(Int64.ofNat (pAdv + 4 - pcLoad))).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pcLoad + cfg.subrOff) := by
    have h := bv32_shift_pc_sub (pAdv + 4) cfg.subrOff (pAdv + 4 - pcLoad)
      (by omega) (by omega) hse (by omega) (by omega)
    rwa [show pAdv + 4 - (pAdv + 4 - pcLoad) = pcLoad by omega] at h
  have hS0 : (BitVec.ofNat 32 (pSt + cfg.subrOff) + BitVec.ofNat 32 sz0) &&& ~~~1#32 =
      BitVec.ofNat 32 (s1 + cfg.subrOff) := hShift pSt sz0 (by omega) hsz0lt (by omega) hsz0e
  have hS1 : (BitVec.ofNat 32 (s1 + cfg.subrOff) + BitVec.ofNat 32 sz1) &&& ~~~1#32 =
      BitVec.ofNat 32 (s2 + cfg.subrOff) := hShift s1 sz1 (by omega) hsz1lt (by omega) hsz1e
  have hS2 : (BitVec.ofNat 32 (s2 + cfg.subrOff) + BitVec.ofNat 32 sz2) &&& ~~~1#32 =
      BitVec.ofNat 32 (s3 + cfg.subrOff) := hShift s2 sz2 (by omega) hsz2lt (by omega) hsz2e
  have hS3 : (BitVec.ofNat 32 (s3 + cfg.subrOff) + BitVec.ofNat 32 sz3) &&& ~~~1#32 =
      BitVec.ofNat 32 (s4 + cfg.subrOff) := hShift s3 sz3 (by omega) hsz3lt (by omega) hsz3e
  have hS4 := hShift s4 4 (by omega) (by omega) (by omega) (by decide)
  have hS5 : (BitVec.ofNat 32 (s4 + 4 + cfg.subrOff) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (s4 + 8 + cfg.subrOff) := by
    simpa [show s4 + 4 + 4 = s4 + 8 by omega] using
      hShift (s4 + 4) 4 (by omega) (by omega) (by omega) (by decide)
  have hS6 : (BitVec.ofNat 32 (s4 + 8 + cfg.subrOff) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (s4 + 12 + cfg.subrOff) := by
    simpa [show s4 + 8 + 4 = s4 + 12 by omega] using
      hShift (s4 + 8) 4 (by omega) (by omega) (by omega) (by decide)
  have hS7 : (BitVec.ofNat 32 (s4 + 12 + cfg.subrOff) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pAdv + cfg.subrOff) := by
    simpa [pAdv, show s4 + 12 + 4 = s4 + 16 by omega] using
      hShift (s4 + 12) 4 (by omega) (by omega) (by omega) (by decide)
  have hS8 := hShift pAdv 2 (by omega) (by omega) (by omega) (by decide)
  have hS9 : (BitVec.ofNat 32 (pAdv + 2 + cfg.subrOff) + 2#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pAdv + 4 + cfg.subrOff) := by
    simpa [show pAdv + 2 + 2 = pAdv + 4 by omega] using
      hShift (pAdv + 2) 2 (by omega) (by omega) (by omega) (by decide)
  have hS10 : (BitVec.ofNat 32 (pAdv + 4 + cfg.subrOff) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pExit + cfg.subrOff) := by
    simpa [pExit, show pAdv + 4 + 4 = pAdv + 8 by omega] using
      hShift (pAdv + 4) 4 (by omega) (by omega) (by omega) (by decide)
  have hSw : ∀ (m : Nat) (hm : m < 8) (pcS pcN sz : Nat) (rs : Reg) (v : BitVec 32)
      (off : Int64) (shCur : BioSharedState),
      bioGetReg { cR with pc := BitVec.ofNat 32 (pcS + cfg.subrOff) } rs = v →
      polyABase + BitVec.ofNat 32 (4 * base) + off.toBitVec.setWidth 32 = addrOf m →
      (BitVec.ofNat 32 (pcS + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 (pcN + cfg.subrOff) →
      evalBioOpSafe cfg.cid spInit.toNat (.SW rs ⟨.x10, .int64 off⟩) sz
        { cR with pc := BitVec.ofNat 32 (pcS + cfg.subrOff) } shCur =
        some ({ cR with pc := BitVec.ofNat 32 (pcN + cfg.subrOff) },
          bioWriteWord32 cfg.cid shCur (addrOf m) v) := by
    intro m hm pcS pcN sz rs v off shCur hv hoff hpcS
    dsimp only [evalBioOpSafe, evalBioOp]
    rw [bioGetReg_x10, hx10R', hoff,
      ite_eq_left (hBndGe m hm), ite_eq_left (hBndLt m hm), hv, hpcS]
  have hOff (m k : Nat) (hk : k = 4 * (m * stride) := by omega) :
      polyABase + BitVec.ofNat 32 (4 * base) + (Int64.ofNat k).toBitVec.setWidth 32 = addrOf m := by
    subst hk
    rfl
  have hStEv : evalBioBlockSafe cfg.cid spInit.toNat storeOps cR shR = some (c₁, sh8) := by
    refine evalBioBlockSafe_cons_rw hpcR' (hSw 0 (by omega) pSt s1 sz0 .x12 o0 0 shR
        (by rw [bioGetReg_x12]; exact ho0) (by simp [addrOf]) hS0) <|
      evalBioBlockSafe_cons_rw rfl (hSw 1 (by omega) s1 s2 sz1 .x13 o1 _ sh1
        (by rw [bioGetReg_x13]; exact ho1) (hOff 1 (4 * stride)) hS1) <|
      evalBioBlockSafe_cons_rw rfl (hSw 2 (by omega) s2 s3 sz2 .x14 o2 _ sh2
        (by rw [bioGetReg_x14]; exact ho2) (hOff 2 (8 * stride)) hS2) <|
      evalBioBlockSafe_cons_rw rfl (hSw 3 (by omega) s3 s4 sz3 .x15 o3 _ sh3
        (by rw [bioGetReg_x15]; exact ho3) (hOff 3 (12 * stride)) hS3) <|
      evalBioBlockSafe_cons_rw rfl (hSw 4 (by omega) s4 (s4 + 4) 4 .x5 o4 _ sh4
        (by rw [bioGetReg_x5]; exact ho4) (hOff 4 (16 * stride)) hS4) <|
      evalBioBlockSafe_cons_rw rfl (hSw 5 (by omega) (s4 + 4) (s4 + 8) 4 .x6 o5 _ sh5
        (by rw [bioGetReg_x6]; exact ho5) (hOff 5 (20 * stride)) hS5) <|
      evalBioBlockSafe_cons_rw rfl (hSw 6 (by omega) (s4 + 8) (s4 + 12) 4 .x7 o6 _ sh6
        (by rw [bioGetReg_x7]; exact ho6) (hOff 6 (24 * stride)) hS6) <|
      evalBioBlockSafe_cons_rw rfl (hSw 7 (by omega) (s4 + 12) pAdv 4 .x26 o7 _ sh7
        (by rw [bioGetReg_x26]; exact ho7) (hOff 7 (28 * stride)) hS7) ?_
    bio_run [hx10R', hS8, hS9, hS10, hAdd4, hx2R,
      show bioWriteWord32 cfg.cid sh7 (addrOf 7) o7 = sh8 from rfl, hsp44_8, hBne, hBack]
    by_cases hlt : base + 1 < limit <;>
      simp only [evalBioBlockSafe, c₁, nextPc, hlt, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, hx2R]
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
  have hShift := bv32_shift_add hse hoffLt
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
    have hRa : bioReadWord32 cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * (2 * j))) = a := by
      simpa using (polyA_readWord (base := 2 * j) 0 (by omega) hpa).trans ha
    have hRb : bioReadWord32 cfg.cid sh₀
        (polyABase + BitVec.ofNat 32 (4 * (2 * j)) + 4#32) = b :=
      (polyA_readWord (base := 2 * j) 1 (by omega) hpa).trans hb
    let cH2 : BioCoreState := { c₀ with pc := BitVec.ofNat 32 (0x3f0 + cfg.subrOff),
                                        regs := { c₀.regs with X12 := a, X13 := b } }
    have hEvH : evalBioBlockSafe cfg.cid spInit.toNat (nttPass3HeadOps cfg.subrOff) c₀ sh₀ =
      some (cH2, sh₀) := by
      dsimp only [nttPass3HeadOps]
      bio_run [hShift, hx10', hRa, hRb]
      simp only [evalBioBlockSafe, cH2, hx10']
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
      hiP := by rw [← hhiZ, ← hhiP]; rfl
    have hPlLo : ((loZ.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      loP := by rw [← hloZ, ← hloP]; rfl
    have hTEq : t = bvSwarPl b zu := by rw [← ht, ← hhiS, ← hhiP, ← hloP, ← hhi, ← hlo]; rfl
    let addr0 := polyABase + BitVec.ofNat 32 (4 * (2 * j)) + (0 : Int64).toBitVec.setWidth 32
    let addr1 := polyABase + BitVec.ofNat 32 (4 * (2 * j)) + (4 : Int64).toBitVec.setWidth 32
    have hA0Nat : addr0.toNat = 0xc00 + 8 * j := by
      simp [addr0, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hA1Nat : addr1.toNat = 0xc00 + 8 * j + 4 := by
      simp [addr1, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hAdd8 : polyABase + BitVec.ofNat 32 (4 * (2 * j)) + 8#32 = polyABase +
      BitVec.ofNat 32 (8 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hAddZ2 : cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + j)) + 2#32 =
        cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + (j + 1))) := by
      apply BitVec.eq_of_toNat_eq
      have hro := hok.roBaseEq; have hmax := hok.maxBytesEq; have htf := hok.imemLenLt
      unfold imemWordsOfImage at htf
      rw [List.length_append, packHalfwordsToWords32_length] at htf
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hBne : (polyABase + BitVec.ofNat 32 (8 * (j + 1)) != vecBufBase) =
      decide (j + 1 < 64) := by
      by_cases hlt : j + 1 < 64
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        omega
      · have hj63 : j = 63 := by omega
        subst hj63
        decide
    have hBack : (BitVec.ofNat 32 (0x428 + cfg.subrOff) + (-60 : Int64).toBitVec.setWidth 32) &&&
        ~~~1#32 = BitVec.ofNat 32 (0x3ec + cfg.subrOff) :=
      bv32_shift_pc_sub 0x428 cfg.subrOff 60 (by omega) (by decide) hse (by decide) (by omega)
    let shM1 := bioWriteWord32 cfg.cid sh₀ addr0 a'
    let shM2 := bioWriteWord32 cfg.cid shM1 addr1 b'
    let nextPc := BitVec.ofNat 32 (if j + 1 < 64 then 0x3ec + cfg.subrOff else 0x42c + cfg.subrOff)
    let x41 := cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + (j + 1)))
    let x101 := polyABase + BitVec.ofNat 32 (8 * (j + 1))
    let cM : BioCoreState :=
      { cZ with pc := nextPc,
                regs := { cZ.regs with X4 := x41, X8 := t, X9 := loP, X10 := x101,
                                       X12 := a', X13 := b' } }
    have hEvB : evalBioBlockSafe cfg.cid spInit.toNat (nttPass3BodyOps cfg.subrOff) cZ sh₀ =
      some (cM, shM2) := by
      dsimp only [nttPass3BodyOps]
      bio_run [hShift, show cZ.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3,
        show cZ.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * (64 + j)) from hx4,
        show cZ.regs.X5 = vecBufBase from hx5,
        show cZ.regs.X10 = polyABase + BitVec.ofNat 32 (4 * (2 * j)) from hx10',
        show cZ.regs.X11 = mlkemMask16Bv from hx11, show cZ.regs.X12 = a from rfl,
        show cZ.regs.X13 = b from rfl, show cZ.eventMask = zu from rfl,
        hhi, hlo, hhiZ, hloZ, hPlHi, hPlLo, hhiS, ht, hb', ha', hAdd8, hAddZ2, hBne, hBack,
        show spInit.toNat ≤ (polyABase + BitVec.ofNat 32 (4 * (2 * j))).toNat by
          simpa [addr0, spInit] using show 0xbc0 ≤ addr0.toNat by rw [hA0Nat]; omega,
        show (polyABase + BitVec.ofNat 32 (4 * (2 * j))).toNat < 0x1000 by
          simpa [addr0] using show addr0.toNat < 0x1000 by rw [hA0Nat]; omega,
        show spInit.toNat ≤ (polyABase + BitVec.ofNat 32 (4 * (2 * j)) + 4#32).toNat by
          simpa [addr1, spInit] using show 0xbc0 ≤ addr1.toNat by rw [hA1Nat]; omega,
        show (polyABase + BitVec.ofNat 32 (4 * (2 * j)) + 4#32).toNat < 0x1000 by
          simpa [addr1] using show addr1.toNat < 0x1000 by rw [hA1Nat]; omega]
      dsimp only [evalBioBlockSafe, cM, nextPc, x41, x101, shM2, shM1, addr0, addr1]
      by_cases hlt : j + 1 < 64 <;> simp [hlt, cZ, cH2, hx3, hx5, hx11]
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
      dsimp only [swarCt]
      rw [ha, hb, hzu, ← hTEq, ha', hb']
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
