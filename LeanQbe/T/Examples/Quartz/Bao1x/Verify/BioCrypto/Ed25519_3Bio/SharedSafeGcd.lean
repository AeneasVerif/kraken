/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedSafeGcdA
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Shared SafeGCD Subroutines Across Cores 0, 1, 2 (`Ed25519_3Bio.SharedSafeGcd`)

Re-exports `SharedSafeGcdA` (Core 0 `sg_update_de`, Core 1 `sg_limb0_reg`, `sg_update_fg`,
`sg_update_fg8`) and proves Core 2's 2x-unrolled SWAR `divsteps_swar_half` (`0x0394 -> ret`)
and `divsteps_n` (`0x0448 -> ret`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

private abbrev c2S : Fin 3 := ⟨2, by decide⟩

/-! ## 5. Core 2 `divsteps_swar_half` (`0x0394 -> ret`) & `divsteps_n` (`0x0448 -> ret`) -/

private noncomputable def swarInitOps : List (Nat × MiniOp × Nat) :=
  [(0x394, .imm .addi .x8 .x0 1, 2),
   (0x396, .imm .lui .x9 .x0 16, 2),
   (0x398, .imm .addi .x4 .x0 5, 2)]

private noncomputable def swarStepAOps (base : Nat) : List (Nat × MiniOp × Nat) :=
  [(base,      .imm .slli .x13 .x12 31, 4),
   (base + 4,  .imm .srai .x14 .x10 31, 4),
   (base + 8,  .imm .srai .x13 .x13 31, 2),
   (base + 10, .bin .and .x14 .x14 .x13, 2),
   (base + 12, .bin .xor .x10 .x10 .x14, 2),
   (base + 14, .imm .addi .x10 .x10 (-1), 2)]

private noncomputable def swarStepBOps (base : Nat) : List (Nat × MiniOp × Nat) :=
  [(base + 16, .bin .and .x15 .x11 .x13, 4),
   (base + 20, .bin .xor .x15 .x15 .x14, 2),
   (base + 22, .bin .sub .x15 .x15 .x14, 2),
   (base + 24, .bin .xor .x3 .x11 .x12, 4),
   (base + 28, .bin .and .x3 .x3 .x14, 4),
   (base + 32, .bin .xor .x11 .x11 .x3, 4),
   (base + 36, .bin .add .x12 .x12 .x15, 2),
   (base + 38, .imm .srai .x12 .x12 1, 2)]

private noncomputable def swarStepCOps (base : Nat) : List (Nat × MiniOp × Nat) :=
  [(base + 40, .bin .and .x15 .x8 .x13, 4),
   (base + 44, .bin .xor .x15 .x15 .x14, 2),
   (base + 46, .bin .sub .x15 .x15 .x14, 2),
   (base + 48, .bin .xor .x13 .x8 .x9, 4),
   (base + 52, .bin .and .x13 .x13 .x14, 2),
   (base + 54, .bin .xor .x8 .x8 .x13, 2),
   (base + 56, .bin .add .x9 .x9 .x15, 2),
   (base + 58, .imm .slli .x8 .x8 1, 2)]

private noncomputable def swarUnpackAOps : List (Nat × MiniOp × Nat) :=
  [(0x424, .imm .lui .x14 .x0 6, 2),
   (0x426, .bin .add .x15 .x0 .x9, 2),
   (0x428, .imm .slli .x15 .x15 16, 2),
   (0x42a, .imm .srai .x15 .x15 16, 2),
   (0x42c, .bin .sub .x9 .x9 .x15, 2),
   (0x42e, .imm .srai .x9 .x9 16, 2),
   (0x430, .bin .add .x13 .x0 .x8, 2),
   (0x432, .bin .add .x13 .x13 .x14, 2)]

private noncomputable def swarUnpackBOps : List (Nat × MiniOp × Nat) :=
  [(0x434, .imm .slli .x13 .x13 16, 2),
   (0x436, .imm .srli .x13 .x13 16, 2),
   (0x438, .bin .sub .x13 .x13 .x14, 2),
   (0x43a, .bin .sub .x8 .x8 .x13, 2),
   (0x43c, .imm .lui .x4 .x0 393216, 4),
   (0x440, .bin .add .x8 .x8 .x4, 2),
   (0x442, .imm .srli .x8 .x8 16, 2),
   (0x444, .bin .sub .x8 .x8 .x14, 2)]

private noncomputable def divstepsMidOps : List (Nat × MiniOp × Nat) :=
  [(0x44c, .bin .add .x26 .x0 .x13, 2),
   (0x44e, .bin .add .x27 .x0 .x8, 2),
   (0x450, .bin .add .x5 .x0 .x15, 2),
   (0x452, .bin .add .x6 .x0 .x9, 2)]

private noncomputable def divstepsMulAOps : List (Nat × MiniOp × Nat) :=
  [(0x456, .bin .mul .x14 .x13 .x26, 4),
   (0x45a, .bin .mul .x3 .x8 .x5, 4),
   (0x45e, .bin .mul .x5 .x9 .x5, 4),
   (0x462, .bin .mul .x4 .x15 .x26, 4),
   (0x466, .bin .add .x14 .x14 .x3, 2),
   (0x468, .bin .add .x5 .x5 .x4, 2),
   (0x46a, .bin .mul .x3 .x13 .x27, 4),
   (0x46e, .bin .mul .x4 .x8 .x6, 4)]

private noncomputable def divstepsMulBOps : List (Nat × MiniOp × Nat) :=
  [(0x472, .bin .mul .x6 .x9 .x6, 4),
   (0x476, .bin .add .x3 .x3 .x4, 2),
   (0x478, .bin .add .x8 .x0 .x14, 2),
   (0x47a, .bin .mul .x4 .x15 .x27, 4),
   (0x47e, .bin .add .x6 .x6 .x4, 2),
   (0x480, .bin .add .x9 .x0 .x3, 2),
   (0x482, .lw .x1 .x2 8, 2)]

private theorem sgC2Swar_dec (base : Nat) (hb : base = 0x3a4 ∨ base = 0x3e0) :
    decodeSLBlock c2S base 6 = some (swarStepAOps base) ∧
    decodeSLBlock c2S (base + 16) 8 = some (swarStepBOps base) ∧
    decodeSLBlock c2S (base + 40) 8 = some (swarStepCOps base) := by
  rcases hb with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem sgC2_dec :
    decodeSLBlock c2S 0x394 3 = some swarInitOps ∧
    checkBranchAt c2S 0x39a 0 .x7 .x0 10 4 = true ∧
    decodeSLBlock c2S 0x39e 1 = some [(0x39e, .imm .addi .x4 .x0 8, 2)] ∧
    checkJalAt c2S 0x3a0 .x0 64 2 = true ∧
    decodeSLBlock c2S 0x41c 1 = some [(0x41c, .imm .addi .x4 .x4 (-1), 4)] ∧
    checkBranchAt c2S 0x420 1 .x4 .x0 (-124) 4 = true ∧
    decodeSLBlock c2S 0x424 8 = some swarUnpackAOps ∧
    decodeSLBlock c2S 0x434 8 = some swarUnpackBOps ∧
    checkRetAt c2S 0x446 = true ∧
    decodeSLBlock c2S 0x448 1 = some [(0x448, .sw .x1 .x2 8, 2)] ∧
    checkJalAt c2S 0x44a .x1 (-182) 2 = true ∧
    decodeSLBlock c2S 0x44c 4 = some divstepsMidOps ∧
    checkJalAt c2S 0x454 .x1 (-192) 2 = true ∧
    decodeSLBlock c2S 0x456 8 = some divstepsMulAOps ∧
    decodeSLBlock c2S 0x472 7 = some divstepsMulBOps ∧
    checkRetAt c2S 0x484 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem swarStep_exec (base : Nat) (hbase : base = 0x3a4 ∨ base = 0x3e0)
    (st : BioCoreState) (im : Imem) (sw : SwarRegState)
    (hld : coreImemLoaded c2S im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 base)
    (hm : st.regs.X10 = sw.m) (hf : st.regs.X11 = sw.f0) (hg : st.regs.X12 = sw.g0)
    (huv : st.regs.X8 = sw.uv) (hqr : st.regs.X9 = sw.qr) :
    let sw' := divstep2SwarStep sw
    CoreIoExec (activeCoreId c2S) (pureOffsTrace 0 (swarStepOffs base))
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im ∧ coreImemLoaded c2S m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (base + 60) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X4 = st.regs.X4 ∧
        s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask ∧
        s.regs.X10 = sw'.m ∧ s.regs.X11 = sw'.f0 ∧ s.regs.X12 = sw'.g0 ∧
        s.regs.X8 = sw'.uv ∧ s.regs.X9 = sw'.qr) := by
  rcases st with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hm hf hg huv hqr ⊢
  subst tr
  subst pw
  subst pc0
  subst hm
  subst hf
  subst hg
  subst huv
  subst hqr
  have hpc16 : BitVec.ofNat 32 base + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (base + 16) := by rcases hbase with rfl | rfl <;> decide
  have hpc40 : BitVec.ofNat 32 (base + 16) + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (base + 40) := by rcases hbase with rfl | rfl <;> decide
  have hpc60 : BitVec.ofNat 32 (base + 40) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (base + 60) := by rcases hbase with rfl | rfl <;> decide
  have h31 : (31 : Int64).toBitVec.toNat = 31 := by decide
  have h1 : (1 : Int64).toBitVec.toNat = 1 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) := by decide
  obtain ⟨a3, ha3⟩ : ∃ x, x = (sw.g0 <<< 31).sshiftRight 31 := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ x, x = (sw.m.sshiftRight 31) &&& a3 := ⟨_, rfl⟩
  let m' := (sw.m ^^^ a4) + BitVec.ofInt 32 (-1)
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 base, ⟨y1, y2, y3, y4, y5, y6, y7, sw.uv, sw.qr, sw.m, sw.f0, sw.g0,
      y13, y14, y15⟩, gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock c2S base 6 (swarStepAOps base) st0 im []
    (sgC2Swar_dec base hbase).1 hld rfl rfl rfl
    (by
      dsimp [st0, swarStepAOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, swarStepAOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hA
  simp only [h31, hm1, hpc16, ← ha3, ← ha4] at hA
  let stA : BioCoreState :=
    ⟨BitVec.ofNat 32 (base + 16), ⟨y1, y2, y3, y4, y5, y6, y7, sw.uv, sw.qr, m', sw.f0, sw.g0,
      a3, a4, y15⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock c2S (base + 16) 8 (swarStepBOps base) stA im []
    (sgC2Swar_dec base hbase).2.1 hld rfl rfl rfl
    (by
      dsimp [stA, swarStepBOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [stA, swarStepBOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hB
  simp only [h1, hpc40] at hB
  let a5fg := ((sw.f0 &&& a3) ^^^ a4) - a4
  let f0' := sw.f0 ^^^ ((sw.f0 ^^^ sw.g0) &&& a4)
  let g0' := (sw.g0 + a5fg).sshiftRight 1
  let stB : BioCoreState :=
    ⟨BitVec.ofNat 32 (base + 40), ⟨y1, y2, (sw.f0 ^^^ sw.g0) &&& a4, y4, y5, y6, y7, sw.uv, sw.qr,
      m', f0', g0', a3, a4, a5fg⟩, gm, em, false, none⟩
  have hC := coreIoExec_of_slBlock c2S (base + 40) 8 (swarStepCOps base) stB im []
    (sgC2Swar_dec base hbase).2.2 hld rfl rfl rfl
    (by
      dsimp [stB, swarStepCOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [stB, swarStepCOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hC
  simp only [h1, hpc60] at hC
  have hTr : pureOffsTrace 0 (swarStepOffs base) =
      pureOffsTrace 0 [base, base + 4, base + 8, base + 10, base + 12, base + 14] ++
      (pureOffsTrace 0 [base + 16, base + 20, base + 22, base + 24, base + 28, base + 32,
        base + 36, base + 38] ++
       pureOffsTrace 0 [base + 40, base + 44, base + 46, base + 48, base + 52, base + 54,
        base + 56, base + 58]) := by
    simp only [swarStepOffs, pureOffsTrace, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
  rw [hTr]
  simp only [pureOffsTrace, List.map_cons, List.map_nil, Nat.zero_add]
  refine hA.bind fun sA mA ⟨hsA, hmA, _, _, _⟩ => ?_
  have hsA' : sA = stA := hsA
  subst hsA'
  rw [hmA]
  refine hB.bind fun sB mB ⟨hsB, hmB, _, _, _⟩ => ?_
  have hsB' : sB = stB := hsB
  subst hsB'
  rw [hmB]
  refine hC.conseq (fun _ _ h => h) fun sC mC ⟨hsC, hmC, hldC, _, _⟩ => ?_
  rw [hmC] at hldC ⊢
  rw [hsC]
  dsimp only [divstep2SwarStep]
  rw [← ha3, ← ha4]
  exact ⟨rfl, hldC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem divstep2SwarN_succ (k : Nat) (st : SwarRegState) :
    divstep2SwarN (k + 1) st = divstep2SwarN k (divstep2SwarStep st) :=
  divstep2SwarN.eq_2 st k

private theorem swarLoop_exec :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 → ∀ (st : BioCoreState) (im : Imem) (sw : SwarRegState),
      coreImemLoaded c2S im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x3a4#32 → st.regs.X4 = BitVec.ofNat 32 k →
      st.regs.X10 = sw.m → st.regs.X11 = sw.f0 → st.regs.X12 = sw.g0 →
      st.regs.X8 = sw.uv → st.regs.X9 = sw.qr →
      let sw' := divstep2SwarN (2 * k) sw
      let pair := swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420]
      CoreIoExec (activeCoreId c2S) (pureOffsTrace 0 (List.replicate k pair).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = im ∧ coreImemLoaded c2S m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x424#32 ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
          s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask ∧
          s.regs.X10 = sw'.m ∧ s.regs.X11 = sw'.f0 ∧ s.regs.X12 = sw'.g0 ∧
          s.regs.X8 = sw'.uv ∧ s.regs.X9 = sw'.qr) := by
  intro k
  induction k with
  | zero =>
    intro hk
    omega
  | succ m ih =>
    intro hk hle st im sw hld hnt hnp hpc hcnt hm hf hg huv hqr
    have hS1 := swarStep_exec 0x3a4 (.inl rfl) st im sw hld hnt hnp hpc hm hf hg huv hqr
    obtain ⟨sw1, hsw1⟩ : ∃ x, x = divstep2SwarStep sw := ⟨_, rfl⟩
    obtain ⟨sw2, hsw2⟩ : ∃ x, x = divstep2SwarStep sw1 := ⟨_, rfl⟩
    rw [← hsw1] at hS1
    have hTrStep : pureOffsTrace 0 (List.replicate (m + 1)
          (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420])).flatten =
        pureOffsTrace 0 (swarStepOffs 0x3a4) ++
        (pureOffsTrace 0 (swarStepOffs 0x3e0) ++
         ([(0x41c#32, .pure)] ++ ([(0x420#32, .pure)] ++
          pureOffsTrace 0 (List.replicate m
            (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420])).flatten))) := by
      simp [List.replicate_succ, pureOffsTrace]
    dsimp only
    rw [hTrStep]
    refine hS1.bind fun s1 m1 h1 => ?_
    rcases h1 with ⟨hm1, hld1, hnt1, hnp1, hpc1, h1_1, h2_1, h4_1, h5_1, h6_1, h7_1,
      hgm1, hem1, hm_1, hf_1, hg_1, huv_1, hqr_1⟩
    rw [hm1] at hld1 ⊢
    have hS2 := swarStep_exec 0x3e0 (.inr rfl) s1 im sw1
      hld1 hnt1 hnp1 hpc1 hm_1 hf_1 hg_1 huv_1 hqr_1
    rw [← hsw2] at hS2
    refine hS2.bind fun s2 m2 h2 => ?_
    rcases h2 with ⟨hm2, hld2, hnt2, hnp2, hpc2, h1_2, h2_2, h4_2, h5_2, h6_2, h7_2,
      hgm2, hem2, hm_2, hf_2, hg_2, huv_2, hqr_2⟩
    rw [hm2] at hld2 ⊢
    rcases s2 with ⟨pc2, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
      gm2, em2, tr2, pw2⟩
    dsimp only at hnt2 hnp2 hpc2 h1_2 h2_2 h4_2 h5_2 h6_2
    dsimp only at h7_2 hgm2 hem2 hm_2 hf_2 hg_2 huv_2 hqr_2 ⊢
    subst tr2
    subst pw2
    subst pc2
    have h4' : b4 = BitVec.ofNat 32 (m + 1) := h4_2.trans (h4_1.trans hcnt)
    subst h4'
    let st2 : BioCoreState :=
      ⟨0x41c#32, ⟨b1, b2, b3, BitVec.ofNat 32 (m + 1), b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
        b15⟩, gm2, em2, false, none⟩
    have hDec := coreIoExec_of_slBlock c2S 0x41c 1 _ st2 im []
      sgC2_dec.2.2.2.2.1 hld2 rfl rfl rfl
      (by
        dsimp [st2, SLBlockPre, MiniPre, execMini]
        exact ⟨trivial, trivial⟩)
    dsimp only [st2, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set] at hDec
    simp only [show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
      show (0x41c#32 : BitVec 32) + 4#32 = 0x420#32 by decide,
      bv32_ofNat_sub1 (m + 1) hk (by omega), Nat.add_sub_cancel] at hDec
    refine hDec.bind fun s3 m3 ⟨hs3, hm3, hld3, _, _⟩ => ?_
    rw [hm3] at hld3 ⊢
    let st3 : BioCoreState :=
      ⟨0x420#32, ⟨b1, b2, b3, BitVec.ofNat 32 m, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
        gm2, em2, false, none⟩
    have hs3' : s3 = st3 := hs3
    subst hs3'
    have hBr := coreIoExec_branch c2S 0x420 1 .x4 .x0 (-124) 4 0x3a4#32 0x424#32 st3 im
      sgC2_dec.2.2.2.2.2.1 (by decide) (by decide) hld3 rfl rfl rfl
    refine hBr.bind fun s4 m4 ⟨hs4, hm4, hld4, _, _⟩ => ?_
    rw [hm4] at hld4 ⊢
    dsimp only [st3, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs4
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false by decide, Bool.false_eq_true,
        ↓reduceIte] at hs4
      refine .nil fun sF mF ⟨hsF, hmF⟩ => ?_
      rw [hsF, hmF, hs4]
      have h2eq : divstep2SwarN (2 * 1) sw = sw2 := by
        rw [show 2 * 1 = 0 + 1 + 1 from rfl, divstep2SwarN_succ, ← hsw1, divstep2SwarN_succ, ← hsw2]
        rfl
      rw [h2eq]
      exact ⟨rfl, hld4, rfl, rfl, rfl, h1_2.trans h1_1, h2_2.trans h2_1, h5_2.trans h5_1,
        h6_2.trans h6_1, h7_2.trans h7_1, hgm2.trans hgm1, hem2.trans hem1,
        hm_2, hf_2, hg_2, huv_2, hqr_2⟩
    | succ m' =>
      have hne : (BitVec.ofNat 32 (m' + 1) != 0#32) = true := by
        have hcc : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 ∨ m' = 5 ∨ m' = 6 := by omega
        rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp only [hne, ↓reduceIte] at hs4
      let st4 : BioCoreState :=
        ⟨0x3a4#32, ⟨b1, b2, b3, BitVec.ofNat 32 (m' + 1), b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15⟩, gm2, em2, false, none⟩
      have hs4' : s4 = st4 := hs4
      subst hs4'
      have hRec := ih (by omega) (by omega) st4 im sw2
        hld4 rfl rfl rfl rfl hm_2 hf_2 hg_2 huv_2 hqr_2
      refine hRec.conseq (fun _ _ h => h) fun sF mF hF => ?_
      rcases hF with ⟨hmF, hldF, hntF, hnpF, hpcF, h1F, h2F, h5F, h6F, h7F, hgmF, hemF,
        hmF', hfF', hgF', huvF', hqrF'⟩
      dsimp only [st4] at h1F h2F h5F h6F h7F hgmF hemF
      have hN : divstep2SwarN (2 * (m' + 1)) sw2 = divstep2SwarN (2 * (m' + 1 + 1)) sw := by
        rw [show 2 * (m' + 1 + 1) = (2 * (m' + 1)) + 1 + 1 by omega,
          divstep2SwarN_succ, ← hsw1, divstep2SwarN_succ, ← hsw2]
      rw [hN] at hmF' hfF' hgF' huvF' hqrF'
      exact ⟨hmF, hldF, hntF, hnpF, hpcF,
        h1F.trans (h1_2.trans h1_1), h2F.trans (h2_2.trans h2_1), h5F.trans (h5_2.trans h5_1),
        h6F.trans (h6_2.trans h6_1), h7F.trans (h7_2.trans h7_1),
        hgmF.trans (hgm2.trans hgm1), hemF.trans (hem2.trans hem1),
        hmF', hfF', hgF', huvF', hqrF'⟩

@[expose] public section

/-- **Core 2 `divsteps_swar_half` (`0x0394 -> ret`):** executes 10 SWAR divsteps (`t2 = 0`)
or 15 SWAR divsteps (`t2 ≠ 0`) and unpacks `(m, f0, g0, u, v, q, r)` into
`(a0, a1, a2, a3, s0, a5, s1)` matching `SwarDivstepMath.divstepsSwarHalf`. -/
theorem divsteps_swar_half_exec (st0 : BioCoreState) (im0 : Imem) (is10 : Bool)
    (hload : coreImemLoaded ⟨2, by decide⟩ im0) (hnt : st0.trapped = false)
    (hnp : st0.pendingWb = none) (hpc : st0.pc = 0x394#32)
    (ht2 : (st0.regs.X7 == 0#32) = is10) :
    let res := divstepsSwarHalf (if is10 then 10 else 15) st0.regs.X10 st0.regs.X11 st0.regs.X12
    CoreIoExec (activeCoreId ⟨2, by decide⟩) (divstepsSwarHalfTr is10)
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = im0 ∧ coreImemLoaded ⟨2, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧
        s.regs.X5 = st0.regs.X5 ∧ s.regs.X6 = st0.regs.X6 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask ∧
        s.regs.X10 = res.m ∧ s.regs.X11 = res.f0 ∧ s.regs.X12 = res.g0 ∧
        s.regs.X13 = res.u ∧ s.regs.X8 = res.v ∧ s.regs.X15 = res.q ∧ s.regs.X9 = res.r) := by
  rcases st0 with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, m0, f0, g0, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ht2 ⊢
  subst tr
  subst pw
  subst pc0
  let st0 : BioCoreState :=
    ⟨0x394#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, m0, f0, g0, y13, y14, y15⟩, gm, em, false, none⟩
  have hInit := coreIoExec_of_slBlock c2S 0x394 3 swarInitOps st0 im0 [] sgC2_dec.1
    hload rfl rfl rfl
    (by
      dsimp [st0, swarInitOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, swarInitOps, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hInit
  simp only [show (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide,
    show (16 : Int64).toBitVec.setWidth 32 <<< 12 = 0x10000#32 by decide,
    show (5 : Int64).toBitVec.setWidth 32 = 5#32 by decide,
    show (0x394#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x39a#32 by decide, BitVec.zero_add] at hInit
  let stI : BioCoreState :=
    ⟨0x39a#32, ⟨y1, y2, y3, 5#32, y5, y6, y7, 1#32, 0x10000#32, m0, f0, g0, y13, y14, y15⟩,
      gm, em, false, none⟩
  let sw0 : SwarRegState := ⟨m0, f0, g0, 1#32, 0x10000#32⟩
  obtain ⟨swEnd, hswEnd⟩ : ∃ x, x = divstep2SwarN (if is10 then 10 else 15) sw0 := ⟨_, rfl⟩
  have hMain : CoreIoExec (activeCoreId c2S)
      (pureOffsTrace 0 ([0x39a] ++
        if is10 then
          (List.replicate 5 (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420])).flatten
        else
          [0x39e, 0x3a0] ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420] ++
          (List.replicate 7 (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420])).flatten))
      (fun s m => s = stI ∧ m = im0)
      (fun s m =>
        m = im0 ∧ coreImemLoaded c2S m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x424#32 ∧
        s.regs.X1 = y1 ∧ s.regs.X2 = y2 ∧ s.regs.X5 = y5 ∧ s.regs.X6 = y6 ∧ s.regs.X7 = y7 ∧
        s.gpioMask = gm ∧ s.eventMask = em ∧
        s.regs.X10 = swEnd.m ∧ s.regs.X11 = swEnd.f0 ∧ s.regs.X12 = swEnd.g0 ∧
        s.regs.X8 = swEnd.uv ∧ s.regs.X9 = swEnd.qr) := by
    have hBr := coreIoExec_branch c2S 0x39a 0 .x7 .x0 10 4 0x3a4#32 0x39e#32 stI im0
      sgC2_dec.2.1 (by decide) (by decide) hload rfl rfl rfl
    cases is10 with
    | true =>
      have hTr10 : pureOffsTrace 0 ([0x39a] ++
            (List.replicate 5 (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++
              [0x41c, 0x420])).flatten) =
          [(0x39a#32, .pure)] ++ pureOffsTrace 0
            (List.replicate 5 (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++
              [0x41c, 0x420])).flatten := rfl
      simp only [↓reduceIte, hTr10]
      refine hBr.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      rw [hm1] at hld1 ⊢
      dsimp only [stI, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs1
      simp only [ht2, ↓reduceIte] at hs1
      have hL := swarLoop_exec 5 (by decide) (by decide) s1 im0 sw0 hld1 hnt1 hnp1
        (by rw [hs1]) (by rw [hs1]) (by rw [hs1]) (by rw [hs1]) (by rw [hs1])
        (by rw [hs1]) (by rw [hs1])
      refine hL.conseq (fun _ _ h => h) fun sF mF hF => ?_
      rw [hswEnd]
      simpa only [hs1, show 2 * 5 = 10 from rfl, ↓reduceIte] using hF
    | false =>
      have hTr15 : pureOffsTrace 0 ([0x39a] ++ ([0x39e, 0x3a0] ++ swarStepOffs 0x3e0 ++
            [0x41c, 0x420] ++ (List.replicate 7
              (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420])).flatten)) =
          [(0x39a#32, .pure)] ++ ([(0x39e#32, .pure)] ++ ([(0x3a0#32, .pure)] ++
            (pureOffsTrace 0 (swarStepOffs 0x3e0) ++ ([(0x41c#32, .pure)] ++
              ([(0x420#32, .pure)] ++ pureOffsTrace 0 (List.replicate 7
                (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420])).flatten))))) := by
        simp [pureOffsTrace]
      simp only [Bool.false_eq_true, ↓reduceIte, hTr15]
      refine hBr.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      rw [hm1] at hld1 ⊢
      dsimp only [stI, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs1
      simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hs1
      let st1 : BioCoreState :=
        ⟨0x39e#32, ⟨y1, y2, y3, 5#32, y5, y6, y7, 1#32, 0x10000#32, m0, f0, g0, y13, y14, y15⟩,
          gm, em, false, none⟩
      have hs1' : s1 = st1 := hs1
      subst hs1'
      have hLi8 := coreIoExec_of_slBlock c2S 0x39e 1 _ st1 im0 [] sgC2_dec.2.2.1 hld1 rfl rfl rfl
        (by
          dsimp [SLBlockPre, MiniPre, execMini]
          exact ⟨trivial, trivial⟩)
      dsimp only [st1, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set] at hLi8
      simp only [show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide, BitVec.zero_add,
        show (0x39e#32 : BitVec 32) + 2#32 = 0x3a0#32 by decide] at hLi8
      refine hLi8.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
      rw [hm2] at hld2 ⊢
      let st2 : BioCoreState :=
        ⟨0x3a0#32, ⟨y1, y2, y3, 8#32, y5, y6, y7, 1#32, 0x10000#32, m0, f0, g0, y13, y14, y15⟩,
          gm, em, false, none⟩
      have hs2' : s2 = st2 := hs2
      subst hs2'
      have hJ := coreIoExec_jal c2S 0x3a0 .x0 64 2 0x3a2#32 0x3e0#32 st2 im0
        sgC2_dec.2.2.2.1 (by decide) (by decide) hld2 rfl rfl rfl
      refine hJ.bind fun s3 m3 ⟨hs3, hm3, hld3, _, _⟩ => ?_
      rw [hm3] at hld3 ⊢
      dsimp only [st2, X25519_1Bio.setSReg] at hs3
      let st3 : BioCoreState :=
        ⟨0x3e0#32, ⟨y1, y2, y3, 8#32, y5, y6, y7, 1#32, 0x10000#32, m0, f0, g0, y13, y14, y15⟩,
          gm, em, false, none⟩
      have hs3' : s3 = st3 := hs3
      subst hs3'
      have hS0 := swarStep_exec 0x3e0 (.inr rfl) st3 im0 sw0 hld3 rfl rfl rfl rfl rfl rfl rfl rfl
      obtain ⟨sw1, hsw1⟩ : ∃ x, x = divstep2SwarStep sw0 := ⟨_, rfl⟩
      rw [← hsw1] at hS0
      refine hS0.bind fun s4 m4 h4 => ?_
      rcases h4 with ⟨hm4, hld4, hnt4, hnp4, hpc4, h1_4, h2_4, h4_4, h5_4, h6_4, h7_4,
        hgm4, hem4, hm_4, hf_4, hg_4, huv_4, hqr_4⟩
      rw [hm4] at hld4 ⊢
      rcases s4 with ⟨pc4, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩,
        gm4, em4, tr4, pw4⟩
      dsimp only [st3] at hnt4 hnp4 hpc4 h1_4 h2_4 h4_4 h5_4 h6_4
      dsimp only [st3] at h7_4 hgm4 hem4 hm_4 hf_4 hg_4 huv_4 hqr_4 ⊢
      subst tr4
      subst pw4
      subst pc4
      subst c4
      let st4 : BioCoreState :=
        ⟨0x41c#32, ⟨c1, c2, c3, 8#32, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩,
          gm4, em4, false, none⟩
      have hDec := coreIoExec_of_slBlock c2S 0x41c 1 _ st4 im0 []
        sgC2_dec.2.2.2.2.1 hld4 rfl rfl rfl
        (by
          dsimp [st4, SLBlockPre, MiniPre, execMini]
          exact ⟨trivial, trivial⟩)
      dsimp only [st4, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set] at hDec
      simp only [show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
        show (0x41c#32 : BitVec 32) + 4#32 = 0x420#32 by decide,
        show (8#32 : BitVec 32) + 0xffffffff#32 = 7#32 by decide] at hDec
      refine hDec.bind fun s5 m5 ⟨hs5, hm5, hld5, _, _⟩ => ?_
      rw [hm5] at hld5 ⊢
      let st5 : BioCoreState :=
        ⟨0x420#32, ⟨c1, c2, c3, 7#32, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩,
          gm4, em4, false, none⟩
      have hs5' : s5 = st5 := hs5
      subst hs5'
      have hBr5 := coreIoExec_branch c2S 0x420 1 .x4 .x0 (-124) 4 0x3a4#32 0x424#32 st5 im0
        sgC2_dec.2.2.2.2.2.1 (by decide) (by decide) hld5 rfl rfl rfl
      refine hBr5.bind fun s6 m6 ⟨hs6, hm6, hld6, _, _⟩ => ?_
      rw [hm6] at hld6 ⊢
      dsimp only [st5, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs6
      simp only [show ((7#32 : BitVec 32) != 0#32) = true by decide, ↓reduceIte] at hs6
      let st6 : BioCoreState :=
        ⟨0x3a4#32, ⟨c1, c2, c3, 7#32, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩,
          gm4, em4, false, none⟩
      have hs6' : s6 = st6 := hs6
      subst hs6'
      have hL := swarLoop_exec 7 (by decide) (by decide) st6 im0 sw1
        hld6 rfl rfl rfl rfl hm_4 hf_4 hg_4 huv_4 hqr_4
      refine hL.conseq (fun _ _ h => h) fun sF mF hF => ?_
      rcases hF with ⟨hmF, hldF, hntF, hnpF, hpcF, h1F, h2F, h5F, h6F, h7F, hgmF, hemF,
        hmF', hfF', hgF', huvF', hqrF'⟩
      dsimp only [st6] at h1F h2F h5F h6F h7F hgmF hemF
      have h15 : divstep2SwarN (2 * 7) sw1 = swEnd := by
        rw [hswEnd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (15 : Nat) = 2 * 7 + 1 from rfl, divstep2SwarN_succ (2 * 7) sw0, ← hsw1]
      rw [h15] at hmF' hfF' hgF' huvF' hqrF'
      exact ⟨hmF, hldF, hntF, hnpF, hpcF, h1F.trans h1_4, h2F.trans h2_4, h5F.trans h5_4,
        h6F.trans h6_4, h7F.trans h7_4, hgmF.trans hgm4, hemF.trans hem4,
        hmF', hfF', hgF', huvF', hqrF'⟩
  have hTrFull : divstepsSwarHalfTr is10 =
      pureOffsTrace 0 [0x394, 0x396, 0x398] ++
      (pureOffsTrace 0 ([0x39a] ++
        if is10 then
          (List.replicate 5 (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420])).flatten
        else
          [0x39e, 0x3a0] ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420] ++
          (List.replicate 7 (swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++
            [0x41c, 0x420])).flatten) ++
       (pureOffsTrace 0 [0x424, 0x426, 0x428, 0x42a, 0x42c, 0x42e, 0x430, 0x432] ++
        (pureOffsTrace 0 [0x434, 0x436, 0x438, 0x43a, 0x43c, 0x440, 0x442, 0x444] ++
         [(0x446#32, .pure)]))) := by
    cases is10 <;> simp [divstepsSwarHalfTr, pureOffsTrace]
  rw [hTrFull]
  refine hInit.bind fun sI mI ⟨hsI, hmI, _, _, _⟩ => ?_
  have hsI' : sI = stI := hsI
  subst hsI'
  rw [hmI]
  refine hMain.bind fun sM mM hM => ?_
  rcases hM with ⟨hmM, hldM, hntM, hnpM, hpcM, h1M, h2M, h5M, h6M, h7M, hgmM, hemM,
    hmM', hfM', hgM', huvM', hqrM'⟩
  rw [hmM] at hldM ⊢
  rcases sM with ⟨pcM, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    pgm, pem, ptr, ppw⟩
  dsimp only at hntM hnpM hpcM h1M h2M h5M h6M h7M hgmM hemM hmM' hfM' hgM' huvM' hqrM' ⊢
  subst ptr
  subst ppw
  subst pcM
  subst p1
  subst p2
  subst p5
  subst p6
  subst p7
  subst pgm
  subst pem
  subst p10
  subst p11
  subst p12
  subst p8
  subst p9
  let stM : BioCoreState :=
    ⟨0x424#32, ⟨y1, y2, p3, p4, y5, y6, y7, swEnd.uv, swEnd.qr, swEnd.m, swEnd.f0, swEnd.g0,
      p13, p14, p15⟩, gm, em, false, none⟩
  have hUA := coreIoExec_of_slBlock c2S 0x424 8 swarUnpackAOps stM im0 []
    sgC2_dec.2.2.2.2.2.2.1 hldM rfl rfl rfl
    (by
      dsimp [stM, swarUnpackAOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [stM, swarUnpackAOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hUA
  simp only [show (6 : Int64).toBitVec.setWidth 32 <<< 12 = 0x6000#32 by decide,
    show (16 : Int64).toBitVec.toNat = 16 by decide, BitVec.zero_add,
    show (0x424#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0x434#32 by decide] at hUA
  refine hUA.bind fun sUA mUA ⟨hsUA, hmUA, hldUA, _, _⟩ => ?_
  rw [hmUA] at hldUA ⊢
  let qOut := (swEnd.qr <<< 16).sshiftRight 16
  let rOut := (swEnd.qr - qOut).sshiftRight 16
  let stUA : BioCoreState :=
    ⟨0x434#32, ⟨y1, y2, p3, p4, y5, y6, y7, swEnd.uv, rOut, swEnd.m, swEnd.f0, swEnd.g0,
      swEnd.uv + 0x6000#32, 0x6000#32, qOut⟩, gm, em, false, none⟩
  have hsUA' : sUA = stUA := hsUA
  subst hsUA'
  have hUB := coreIoExec_of_slBlock c2S 0x434 8 swarUnpackBOps stUA im0 []
    sgC2_dec.2.2.2.2.2.2.2.1 hldUA rfl rfl rfl
    (by
      dsimp [stUA, swarUnpackBOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [stUA, swarUnpackBOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hUB
  simp only [show (393216 : Int64).toBitVec.setWidth 32 <<< 12 = 0x60000000#32 by decide,
    show (16 : Int64).toBitVec.toNat = 16 by decide,
    show (0x434#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 =
      0x446#32 by decide] at hUB
  refine hUB.bind fun sUB mUB ⟨hsUB, hmUB, hldUB, _, _⟩ => ?_
  rw [hmUB] at hldUB ⊢
  let uOut := (((swEnd.uv + 0x6000#32) <<< 16).ushiftRight 16) - 0x6000#32
  let vOut := (((swEnd.uv - uOut) + 0x60000000#32).ushiftRight 16) - 0x6000#32
  let stUB : BioCoreState :=
    ⟨0x446#32, ⟨y1, y2, p3, 0x60000000#32, y5, y6, y7, vOut, rOut, swEnd.m, swEnd.f0, swEnd.g0,
      uOut, 0x6000#32, qOut⟩, gm, em, false, none⟩
  have hsUB' : sUB = stUB := hsUB
  subst hsUB'
  have hRet := coreIoExec_ret c2S 0x446 stUB im0 sgC2_dec.2.2.2.2.2.2.2.2.1
    hldUB rfl rfl rfl
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, _, _⟩ => ?_
  rw [hmF] at hldF ⊢
  rw [hsF]
  dsimp only [stUB, divstepsSwarHalf, unpackBiasedUV, unpackSignedQR]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [← hswEnd]
  exact ⟨rfl, hldF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Core 2 `divsteps_n` (`0x0448 -> ret`):** executes two SWAR halves (`10+10` when `t2 = 0`,
`15+15` when `t2 ≠ 0`) and multiplies their 2×2 transition matrices into `(s0, s1, t0, t1)`
matching `SafeGcdMath.divstepsN_bv32 (if is10 then 2 else 3) m f0 g0`.
Saves/restores `ra` at `8(sp)` and preserves `sp, t2` and all IMEM outside `8(sp)`. -/
theorem divsteps_n_exec (st0 : BioCoreState) (im0 : Imem) (is10 : Bool)
    (hload : coreImemLoaded ⟨2, by decide⟩ im0) (hnt : st0.trapped = false)
    (hnp : st0.pendingWb = none) (hpc : st0.pc = 0x448#32)
    (ht2 : (st0.regs.X7 == 0#32) = is10)
    (hSp8 : isCoreStackAddr ⟨2, by decide⟩ (st0.regs.X2 + 8#32)) :
    let (m', u, v, q, r) :=
      divstepsN_bv32 (if is10 then 2 else 3) st0.regs.X10 st0.regs.X11 st0.regs.X12
    CoreIoExec (activeCoreId ⟨2, by decide⟩) (divstepsNTr is10)
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = im0.writeWord ((st0.regs.X2 + 8#32).extractLsb' 2 10) st0.regs.X1 ∧
        coreImemLoaded ⟨2, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X10 = m' ∧ s.regs.X8 = u ∧ s.regs.X9 = v ∧ s.regs.X5 = q ∧ s.regs.X6 = r) := by
  rcases st0 with ⟨pc0, ⟨ra0, sp, y3, y4, y5, y6, t2, y8, y9, m0, f0, g0, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ht2 hSp8 ⊢
  subst tr
  subst pw
  subst pc0
  let st0 : BioCoreState :=
    ⟨0x448#32, ⟨ra0, sp, y3, y4, y5, y6, t2, y8, y9, m0, f0, g0, y13, y14, y15⟩, gm, em, false,
      none⟩
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hSw := coreIoExec_of_slBlock c2S 0x448 1 _ st0 im0 []
    sgC2_dec.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl
    (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      simp only [h8]
      exact ⟨hSp8, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, X25519_1Bio.getSReg, BioRegs.get] at hSw
  simp only [h8, show (0x448#32 : BitVec 32) + 2#32 = 0x44a#32 by decide] at hSw
  have hTr : divstepsNTr is10 =
      [(0x448#32, .pure)] ++
      ([(0x44a#32, .pure)] ++
       (divstepsSwarHalfTr is10 ++
        (pureOffsTrace 0 [0x44c, 0x44e, 0x450, 0x452] ++
         ([(0x454#32, .pure)] ++
          (divstepsSwarHalfTr is10 ++
           (pureOffsTrace 0 [0x456, 0x45a, 0x45e, 0x462, 0x466, 0x468, 0x46a, 0x46e] ++
            (pureOffsTrace 0 [0x472, 0x476, 0x478, 0x47a, 0x47e, 0x480, 0x482] ++
             [(0x484#32, .pure)]))))))) := by
    simp [divstepsNTr, pureOffsTrace, List.append_assoc]
  rw [hTr]
  refine hSw.bind fun s1 m1 ⟨hs1, hm1, hld1, _, _⟩ => ?_
  let im1 := im0.writeWord ((sp + 8#32).extractLsb' 2 10) ra0
  have hm1' : m1 = im1 := hm1
  subst hm1'
  let st1 : BioCoreState :=
    ⟨0x44a#32, ⟨ra0, sp, y3, y4, y5, y6, t2, y8, y9, m0, f0, g0, y13, y14, y15⟩, gm, em, false,
      none⟩
  have hs1' : s1 = st1 := hs1
  subst hs1'
  have hJ1 := coreIoExec_jal c2S 0x44a .x1 (-182) 2 0x44c#32 0x394#32 st1 im1
    sgC2_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 rfl rfl rfl
  refine hJ1.bind fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  rw [hm2] at hld2 ⊢
  dsimp only [st1, X25519_1Bio.setSReg, BioRegs.set] at hs2
  let st2 : BioCoreState :=
    ⟨0x394#32, ⟨0x44c#32, sp, y3, y4, y5, y6, t2, y8, y9, m0, f0, g0, y13, y14, y15⟩,
      gm, em, false, none⟩
  have hs2' : s2 = st2 := hs2
  subst hs2'
  have hH1 := divsteps_swar_half_exec st2 im1 is10 hld2 rfl rfl rfl ht2
  obtain ⟨h1, hh1⟩ : ∃ x, x = divstepsSwarHalf (if is10 then 10 else 15) m0 f0 g0 := ⟨_, rfl⟩
  rw [← hh1] at hH1
  refine hH1.bind fun s3 m3 h3 => ?_
  rcases h3 with ⟨hm3, hld3, hnt3, hnp3, hpc3, _, h2_3, _, _, h7_3, _, _,
    hm_3, hf_3, hg_3, hu_3, hv_3, hq_3, hr_3⟩
  rw [hm3] at hld3 ⊢
  rcases s3 with ⟨pc3, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    gm3, em3, tr3, pw3⟩
  dsimp only [st2] at hnt3 hnp3 hpc3 h2_3 h7_3 hm_3 hf_3 hg_3 hu_3 hv_3 hq_3 hr_3 ⊢
  subst tr3
  subst pw3
  subst a2
  subst a7
  subst a10
  subst a11
  subst a12
  subst a13
  subst a8
  subst a15
  subst a9
  have hpc44c : pc3 = 0x44c#32 := by
    rw [hpc3]
    decide
  subst hpc44c
  let st3 : BioCoreState :=
    ⟨0x44c#32, ⟨a1, sp, a3, a4, a5, a6, t2, h1.v, h1.r, h1.m, h1.f0, h1.g0, h1.u, a14, h1.q⟩,
      gm3, em3, false, none⟩
  have hMid := coreIoExec_of_slBlock c2S 0x44c 4 divstepsMidOps st3 im1 []
    sgC2_dec.2.2.2.2.2.2.2.2.2.2.2.1 hld3 rfl rfl rfl
    (by
      dsimp [st3, divstepsMidOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st3, divstepsMidOps, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMid
  simp only [BitVec.zero_add,
    show (0x44c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x454#32 by decide] at hMid
  refine hMid.bind fun s4 m4 ⟨hs4, hm4, hld4, _, _⟩ => ?_
  rw [hm4] at hld4 ⊢
  let st4 : BioCoreState :=
    ⟨0x454#32, ⟨a1, sp, a3, a4, h1.q, h1.r, t2, h1.v, h1.r, h1.m, h1.f0, h1.g0, h1.u, a14, h1.q⟩,
      h1.u, h1.v, false, none⟩
  have hs4' : s4 = st4 := hs4
  subst hs4'
  have hJ2 := coreIoExec_jal c2S 0x454 .x1 (-192) 2 0x456#32 0x394#32 st4 im1
    sgC2_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 rfl rfl rfl
  refine hJ2.bind fun s5 m5 ⟨hs5, hm5, hld5, _, _⟩ => ?_
  rw [hm5] at hld5 ⊢
  dsimp only [st4, X25519_1Bio.setSReg, BioRegs.set] at hs5
  let st5 : BioCoreState :=
    ⟨0x394#32, ⟨0x456#32, sp, a3, a4, h1.q, h1.r, t2, h1.v, h1.r, h1.m, h1.f0, h1.g0, h1.u, a14,
      h1.q⟩, h1.u, h1.v, false, none⟩
  have hs5' : s5 = st5 := hs5
  subst hs5'
  have hH2 := divsteps_swar_half_exec st5 im1 is10 hld5 rfl rfl rfl ht2
  obtain ⟨h2, hh2⟩ : ∃ x, x = divstepsSwarHalf (if is10 then 10 else 15) h1.m h1.f0 h1.g0 :=
    ⟨_, rfl⟩
  dsimp only [st5] at hH2
  rw [← hh2] at hH2
  refine hH2.bind fun s6 m6 h6 => ?_
  rcases h6 with ⟨hm6, hld6, hnt6, hnp6, hpc6, _, h2_6, h5_6, h6_6, h7_6, hgm6, hem6,
    hm_6, hf_6, hg_6, hu_6, hv_6, hq_6, hr_6⟩
  rw [hm6] at hld6 ⊢
  rcases s6 with ⟨pc6, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
    gm6, em6, tr6, pw6⟩
  dsimp only at hnt6 hnp6 hpc6 h2_6 h5_6 h6_6 h7_6 hgm6 hem6 hm_6 hf_6 hg_6 hu_6 hv_6 hq_6 hr_6 ⊢
  subst tr6
  subst pw6
  subst b2
  subst b5
  subst b6
  subst b7
  subst gm6
  subst em6
  subst b10
  subst b11
  subst b12
  subst b13
  subst b8
  subst b15
  subst b9
  have hpc456 : pc6 = 0x456#32 := by
    rw [hpc6]
    decide
  subst hpc456
  let st6 : BioCoreState :=
    ⟨0x456#32, ⟨b1, sp, b3, b4, h1.q, h1.r, t2, h2.v, h2.r, h2.m, h2.f0, h2.g0, h2.u, b14, h2.q⟩,
      h1.u, h1.v, false, none⟩
  have hMA := coreIoExec_of_slBlock c2S 0x456 8 divstepsMulAOps st6 im1 []
    sgC2_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld6 rfl rfl rfl
    (by
      dsimp [st6, divstepsMulAOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st6, divstepsMulAOps, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMA
  simp only [show (0x456#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      0x472#32 by decide] at hMA
  refine hMA.bind fun s7 m7 ⟨hs7, hm7, hld7, _, _⟩ => ?_
  rw [hm7] at hld7 ⊢
  let st7 : BioCoreState :=
    ⟨0x472#32, ⟨b1, sp, h2.u * h1.v, h2.v * h1.r, h2.r * h1.q + h2.q * h1.u, h1.r, t2, h2.v, h2.r,
      h2.m, h2.f0, h2.g0, h2.u, h2.u * h1.u + h2.v * h1.q, h2.q⟩, h1.u, h1.v, false, none⟩
  have hs7' : s7 = st7 := hs7
  subst hs7'
  have hMB := coreIoExec_of_slBlock c2S 0x472 7 divstepsMulBOps st7 im1 []
    sgC2_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld7 rfl rfl rfl
    (by
      dsimp only [st7, divstepsMulBOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3]
      simp only [h8]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, ⟨hSp8.2.1, hSp8.2.2⟩, trivial⟩)
  dsimp only [st7, divstepsMulBOps, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMB
  simp only [BitVec.zero_add, h8,
    show (0x472#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 =
      0x484#32 by decide] at hMB
  refine hMB.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  rw [hm8] at hld8 ⊢
  have hpc484 : s8.pc = 0x484#32 := by rw [hs8]
  have hRet := coreIoExec_ret c2S 0x484 s8 im1 sgC2_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hld8 hnt8 hnp8 hpc484
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, _, _⟩ => ?_
  rw [hmF] at hldF ⊢
  rw [hsF, hs8]
  dsimp only [im1]
  rw [WordMem.readWord_writeWord_same]
  have hkEq : 5 * (if is10 = true then 2 else 3) = if is10 = true then 10 else 15 := by
    cases is10 <;> decide
  dsimp only [divstepsN_bv32]
  rw [hkEq, ← hh1, ← hh2]
  exact ⟨rfl, hldF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    BitVec.add_comm _ _, BitVec.add_comm _ _⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
