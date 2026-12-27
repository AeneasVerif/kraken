/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedAddSubA
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Shared Field Add / Sub / Dbl Subroutines (`Ed25519_3Bio.SharedAddSub`)

Re-exports `SharedAddSubA` (`fe_sub_ba_fifo`, `fe_add_fifo`) and adds:
3. `fe_sub_s_fifo` (Core 0, `0x00e0 -> ret`): FIFO-popping `out = local - pop(x18)` (`pfSub8`).
4. `fe_dbl` (Core 2, `0x0008 -> ret`): memory (`a1 ≠ 0`) and FIFO `x19` (`a1 = 0`) `pfDbl8`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

private noncomputable def addSubRetOps : List (Nat × MiniOp × Nat) :=
  [(0x74, .sw .x15 .x10 0, 2), (0x76, .imm .addi .x10 .x10 (-28), 2)]

/-! ## 5. Core 0 `fe_sub_s_fifo` (`0x00e0 -> ret`) -/

private abbrev c0F : Fin 3 := ⟨0, by decide⟩
private abbrev c2F : Fin 3 := ⟨2, by decide⟩

private noncomputable def subSFifoProlOps : List (Nat × MiniOp × Nat) :=
  [(0xe0,  .lw .x13 .x11 28, 2),
   (0xe2,  .fifoPop .x14 ⟨2, by decide⟩, 2),
   (0xe4,  .bin .sltu .x8 .x13 .x14, 4),
   (0xe8,  .bin .sub .x13 .x13 .x14, 2),
   (0xea,  .imm .slli .x8 .x8 1, 2),
   (0xec,  .imm .srli .x14 .x13 31, 4),
   (0xf0,  .bin .sub .x8 .x8 .x14, 2),
   (0xf2,  .imm .addi .x9 .x0 19, 2),
   (0xf4,  .imm .addi .x8 .x8 1, 4),
   (0xf8,  .bin .mul .x8 .x8 .x9, 4),
   (0xfc,  .imm .lui .x5 .x0 524288, 4),
   (0x100, .bin .or .x5 .x5 .x13, 4),
   (0x104, .imm .addi .x15 .x0 7, 2)]

private noncomputable def subSFifoBodyOps : List (Nat × MiniOp × Nat) :=
  [(0x106, .lw .x13 .x11 0, 2),
   (0x108, .bin .sltu .x9 .x13 .x8, 4),
   (0x10c, .fifoPop .x14 ⟨2, by decide⟩, 2),
   (0x10e, .bin .sub .x13 .x13 .x8, 2),
   (0x110, .bin .sltu .x8 .x13 .x14, 4),
   (0x114, .bin .sub .x13 .x13 .x14, 2),
   (0x116, .sw .x13 .x10 0, 2),
   (0x118, .bin .add .x8 .x8 .x9, 2),
   (0x11a, .imm .addi .x10 .x10 4, 2),
   (0x11c, .imm .addi .x11 .x11 4, 2),
   (0x11e, .imm .addi .x15 .x15 (-1), 2)]

private noncomputable def subSFifoEpiOps : List (Nat × MiniOp × Nat) :=
  [(0x122, .bin .add .x15 .x0 .x5, 2),
   (0x124, .bin .sub .x15 .x15 .x8, 2)]

private theorem feSubSFifo_dec :
    decodeSLBlock c0F 0xe0 13 = some subSFifoProlOps ∧
    decodeSLBlock c0F 0x106 11 = some subSFifoBodyOps ∧
    checkBranchAt c0F 0x120 1 .x15 .x0 (-26) 2 = true ∧
    decodeSLBlock c0F 0x122 2 = some subSFifoEpiOps ∧
    checkJalAt c0F 0x126 .x0 (-178) 2 = true ∧
    decodeSLBlock c0F 0x74 2 = some addSubRetOps ∧
    checkRetAt c0F 0x78 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private noncomputable def pfSubChain : List (BitVec 32) → List (BitVec 32) → BitVec 32 →
    List (BitVec 32) × BitVec 32
  | [], _, bor => ([], bor)
  | a :: ar, b :: br, bor =>
    let (w, bor') := pfSubStepE a b bor
    let (ws, borF) := pfSubChain ar br bor'
    (w :: ws, borF)
  | _, _, bor => ([], bor)

private theorem pfSubChain_eq_pfSub8 (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 bor0 hi7 :
  BitVec 32)
    (hbor : bor0 =
      ((((if a7.ult b7 then 1#32 else 0#32) <<< 1) - (a7 - b7).ushiftRight 31) + 1#32) * 19#32)
    (hhi : hi7 = 0x80000000#32 ||| (a7 - b7)) :
    (pfSubChain [a0, a1, a2, a3, a4, a5, a6] [b0, b1, b2, b3, b4, b5, b6] bor0).1 ++
      [hi7 - (pfSubChain [a0, a1, a2, a3, a4, a5, a6] [b0, b1, b2, b3, b4, b5, b6] bor0).2] =
    pfSub8 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] := by
  unfold pfSub8
  dsimp only [pfSubChain]
  rw [← hbor, ← hhi]
  rcases pfSubStepE a0 b0 bor0 with ⟨w0, c0⟩
  rcases pfSubStepE a1 b1 c0 with ⟨w1, c1⟩
  rcases pfSubStepE a2 b2 c1 with ⟨w2, c2⟩
  rcases pfSubStepE a3 b3 c2 with ⟨w3, c3⟩
  rcases pfSubStepE a4 b4 c3 with ⟨w4, c4⟩
  rcases pfSubStepE a5 b5 c4 with ⟨w5, c5⟩
  rcases pfSubStepE a6 b6 c5 with ⟨w6, c6⟩
  rfl

private theorem subSFifoLoop_exec :
    ∀ (n : Nat), 1 ≤ n → n ≤ 7 → ∀ (st : BioCoreState) (im : Imem)
      (loc sVals : List (BitVec 32)),
      loc.length = n → sVals.length = n →
      isCoreStackRange c0F st.regs.X10 n →
      isLocalWordRange st.regs.X11 n →
      (st.regs.X10 = st.regs.X11 ∨ rangesDisjoint st.regs.X10 (4 * n) st.regs.X11 (4 * n)) →
      readWords im st.regs.X11 n = loc →
      coreImemLoaded c0F im →
      st.trapped = false → st.pendingWb = none →
      st.pc = 0x106#32 → st.regs.X15 = BitVec.ofNat 32 n →
      let res := pfSubChain loc sVals st.regs.X8
      CoreIoExec (activeCoreId c0F) (sVals.map subSFifoStepTr).flatten
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = writeWords im st.regs.X10 res.1 ∧
          coreImemLoaded c0F m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x122#32 ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
          s.regs.X4 = st.regs.X4 ∧ s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧
          s.regs.X7 = st.regs.X7 ∧ s.regs.X8 = res.2 ∧
          s.regs.X10 = st.regs.X10 + BitVec.ofNat 32 (4 * n) ∧
          s.regs.X12 = st.regs.X12 ∧ s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro hn hn7 st im loc sVals hll hsl hDst hSrc hRel hRead hload hnt hnp hpc hcnt
    rcases loc with _ | ⟨a, ar⟩
    · cases hll
    rcases sVals with _ | ⟨sv, sr⟩
    · cases hsl
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      gm, em, tr, pw⟩
    dsimp only [isCoreStackRange, isLocalWordRange, rangesDisjoint] at hDst hSrc hRel
    dsimp only at hRead hnt hnp hpc hcnt ⊢
    subst tr
    subst pw
    subst pc0
    subst r15
    simp only [readWords, List.cons.injEq] at hRead
    rcases hRead with ⟨ha0, hArRead⟩
    have hSrc0 : isLocalWordAddr r11 := ⟨by omega, hSrc.1⟩
    have hDst0 : isCoreStackAddr c0F r10 := ⟨hDst.1, by omega, hDst.2.1⟩
    let st0 : BioCoreState :=
      ⟨0x106#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
        BitVec.ofNat 32 (k + 1)⟩, gm, em, false, none⟩
    have hBlk := coreIoExec_of_slBlock c0F 0x106 11 subSFifoBodyOps st0 im [sv] feSubSFifo_dec.2.1
      hload rfl rfl rfl
      (by
        dsimp only [st0, subSFifoBodyOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
          X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
        simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero]
        exact ⟨hSrc0, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, hDst0, trivial,
          trivial, trivial, trivial, trivial⟩)
    dsimp only [st0, subSFifoBodyOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set,
      List.headD, List.tail] at hBlk
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
      show (0x106#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
        2#32 + 2#32 = 0x120#32 by decide,
      bv32_ofNat_sub1 (k + 1) (by omega) (by omega), Nat.add_sub_cancel,
      BitVec.add_zero, ha0] at hBlk
    have hTrStep : ((sv :: sr).map subSFifoStepTr).flatten =
        [(0x106#32, .pure), (0x108#32, .pure), (0x10c#32, .fifoPop ⟨2, by decide⟩ sv),
         (0x10e#32, .pure), (0x110#32, .pure), (0x114#32, .pure), (0x116#32, .pure),
         (0x118#32, .pure), (0x11a#32, .pure), (0x11c#32, .pure), (0x11e#32, .pure)] ++
        ([(0x120#32, .pure)] ++ (sr.map subSFifoStepTr).flatten) := by
      simp [subSFifoStepTr, pureOffsTrace]
    rw [hTrStep]
    refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    let b1 : BitVec 32 := if a.ult r8 then 1#32 else 0#32
    let d1 := a - r8
    let b2 : BitVec 32 := if d1.ult sv then 1#32 else 0#32
    let outW := d1 - sv
    let bor' := b2 + b1
    let st1 : BioCoreState :=
      ⟨0x120#32, ⟨r1, r2, r3, r4, r5, r6, r7, bor', b1, r10 + 4#32, r11 + 4#32, r12, outW, sv,
        BitVec.ofNat 32 k⟩, gm, em, false, none⟩
    have hs1' : s1 = st1 := hs1
    subst hs1'
    have hBr := coreIoExec_branch c0F 0x120 1 .x15 .x0 (-26) 2 0x106#32 0x122#32 st1 m1
      feSubSFifo_dec.2.2.1 (by decide) (by decide) hld1 rfl rfl rfl
    refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    dsimp only [st1, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs2
    have hm2' : m2 = im.writeWord (r10.extractLsb' 2 10) outW := hm2.trans hm1
    cases k with
    | zero =>
      cases ar with
      | cons _ _ => simp at hll
      | nil =>
        cases sr with
        | cons _ _ => simp at hsl
        | nil =>
          have hs2z : s2 =
              ⟨0x122#32, ⟨r1, r2, r3, r4, r5, r6, r7, bor', b1, r10 + 4#32, r11 + 4#32, r12,
                outW, sv, BitVec.ofNat 32 0⟩, gm, em, false, none⟩ := by
            simpa only [show (BitVec.ofNat 32 0 != 0#32) = false by decide, Bool.false_eq_true,
              ↓reduceIte] using hs2
          refine .nil fun s m ⟨hs, hm⟩ => ?_
          subst hs
          subst hm
          refine ⟨hm2', hld2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            rw [hs2z]
          all_goals rfl
    | succ k' =>
      have hne0 : (BitVec.ofNat 32 (k' + 1) != 0#32) = true := by
        simp only [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hs2s : s2 =
          ⟨0x106#32, ⟨r1, r2, r3, r4, r5, r6, r7, bor', b1, r10 + 4#32, r11 + 4#32, r12,
            outW, sv, BitVec.ofNat 32 (k' + 1)⟩, gm, em, false, none⟩ := by
        simpa only [hne0, ↓reduceIte] using hs2
      have hDst4 : (r10 + 4#32).toNat = r10.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hSrc4 : (r11 + 4#32).toNat = r11.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hRel' : r10 + 4#32 = r11 + 4#32 ∨
          rangesDisjoint (r10 + 4#32) (4 * (k' + 1)) (r11 + 4#32) (4 * (k' + 1)) := by
        rcases hRel with heq | hdisj
        · left
          rw [heq]
        · right
          rcases hdisj with hd | hd
          · left
            omega
          · right
            omega
      have hRead' : readWords m2 (r11 + 4#32) (k' + 1) = ar := by
        rw [hm2', ← hArRead]
        apply readWords_eq_of_agreeOutside
          (lo := r10.toNat / 4) (hi := r10.toNat / 4 + 1)
        · exact imemAgreeOutside_writeWord
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega)
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega) _
        · omega
        · omega
        · rcases hRel with heq | hdisj
          · right
            rw [heq]
            omega
          · rcases hdisj with hd | hd
            · right
              omega
            · left
              omega
      have hRec := ih (by omega) (by omega) s2 m2 ar sr (by simpa using hll) (by simpa using hsl)
        (by
          rw [hs2s]
          dsimp only
          exact ⟨by omega, by omega, by omega⟩)
        (by
          rw [hs2s]
          dsimp only
          exact ⟨by omega, by omega⟩)
        (by
          rw [hs2s]
          exact hRel') (by
            rw [hs2s]
            exact hRead')
        hld2 (by rw [hs2s]) (by rw [hs2s]) (by rw [hs2s]) (by rw [hs2s])
      refine hRec.conseq (fun _ _ h => h) fun s m hm => ?_
      rcases hm with ⟨hmW, hld', hnt', hnp', hpc', h1, h2, h3, h4, h5, h6, h7, h8, h10, h12,
        h26, h27⟩
      rw [hs2s] at hmW h1 h2 h3 h4 h5 h6 h7 h8 h10 h12 h26 h27
      dsimp only at hmW h1 h2 h3 h4 h5 h6 h7 h8 h10 h12 h26 h27
      rw [hm2'] at hmW
      have hAdd10 : r10 + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          r10 + BitVec.ofNat 32 (4 * (k' + 2)) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
        omega
      simp only [pfSubChain, pfSubStepE, writeWords]
      exact ⟨hmW, hld', hnt', hnp', hpc', h1, h2, h3, h4, h5, h6, h7, h8,
        by rw [h10, hAdd10], h12, h26, h27⟩

@[expose] public section

/-- Exact zero-Kraken-TCB `CoreIoExec` specification of Core 0's `fe_sub_s_fifo` (`0x00e0 -> ret`):
pops `S[7], S[0..6]` from `x18` (FIFO 2) and computes `out = pfSub8 loc sVals` (`a0 = a1 - S`). -/
theorem fe_sub_s_fifo_exec (st0 : BioCoreState) (im0 : Imem) (loc sVals : List (BitVec 32))
    (hloc : loc.length = 8) (hs : sVals.length = 8)
    (hDst : isCoreStackRange ⟨0, by decide⟩ st0.regs.X10 8)
    (hSrc : isLocalWordRange st0.regs.X11 8)
    (hRel : st0.regs.X10 = st0.regs.X11 ∨ rangesDisjoint st0.regs.X10 32 st0.regs.X11 32)
    (hRead : readWords im0 st0.regs.X11 8 = loc)
    (hload : coreImemLoaded ⟨0, by decide⟩ im0)
    (hnt : st0.trapped = false) (hnp : st0.pendingWb = none)
    (hpc : st0.pc = 0xe0#32) :
    CoreIoExec (activeCoreId ⟨0, by decide⟩) (feSubSFifoTr sVals)
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = writeWords im0 st0.regs.X10 (pfSub8 loc sVals) ∧
        coreImemLoaded ⟨0, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X3 = st0.regs.X3 ∧
        s.regs.X4 = st0.regs.X4 ∧ s.regs.X6 = st0.regs.X6 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X10 = st0.regs.X10 ∧ s.regs.X12 = st0.regs.X12 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask ∧
        readWords m st0.regs.X10 8 = pfSub8 loc sVals ∧
        ((limbs32Val (readWords m st0.regs.X10 8) : Int) % (p25519 : Int)) =
          ((limbs32Val loc : Int) - (limbs32Val sVals : Int)) % (p25519 : Int)) := by
  rcases loc with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hloc
  rcases sVals with
    _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hs
  rcases st0 with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only [isCoreStackRange, isLocalWordRange, rangesDisjoint] at hDst hSrc hRel
  dsimp only at hRead hnt hnp hpc ⊢
  subst tr
  subst pw
  subst pc0
  have hR7 : im0.readWord ((src + 28#32).extractLsb' 2 10) = a7 :=
    readWord_at_k hRead ⟨7, by decide⟩
  have hSrc7 : isLocalWordAddr (src + 28#32) := localAddr_of_range hSrc ⟨7, by decide⟩
  have hDst7 : isCoreStackAddr c0F (dst + 28#32) := stackAddr_of_range hDst ⟨7, by decide⟩
  let st0 : BioCoreState :=
    ⟨0xe0#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩, gm, em, false,
      none⟩
  have hProl := coreIoExec_of_slBlock c0F 0xe0 13 subSFifoProlOps st0 im0 [s7] feSubSFifo_dec.1
    hload rfl rfl rfl
    (by
      dsimp only [st0, subSFifoProlOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide]
      exact ⟨hSrc7, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, subSFifoProlOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set,
    List.headD, List.tail] at hProl
  simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 by decide,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide,
    show (7 : Int64).toBitVec.setWidth 32 = 7#32 by decide,
    show (1 : Int64).toBitVec.toNat = 1 by decide,
    show (31 : Int64).toBitVec.toNat = 31 by decide,
    show (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 by decide,
    show (0xe0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      4#32 + 4#32 + 4#32 + 2#32 = 0x106#32 by decide,
    BitVec.zero_add, hR7] at hProl
  obtain ⟨bor0, hbor0⟩ : ∃ x,
      x = ((((if a7.ult s7 then 1#32 else 0#32) <<< 1) - (a7 - s7).ushiftRight 31) +
        1#32) * 19#32 :=
    ⟨_, rfl⟩
  obtain ⟨x5v, hx5v⟩ : ∃ x, x = (0x80000000#32 ||| (a7 - s7)) := ⟨_, rfl⟩
  rw [← hbor0, ← hx5v] at hProl
  have hTr : feSubSFifoTr [s0, s1, s2, s3, s4, s5, s6, s7] =
      ([(0xe0#32, .pure), (0xe2#32, .fifoPop ⟨2, by decide⟩ s7)] ++
        pureOffsTrace 0 [0xe4, 0xe8, 0xea, 0xec, 0xf0, 0xf2, 0xf4, 0xf8, 0xfc, 0x100, 0x104]) ++
      (([s0, s1, s2, s3, s4, s5, s6].map subSFifoStepTr).flatten ++
       ([(0x122#32, .pure), (0x124#32, .pure)] ++
        ([(0x126#32, .pure)] ++
         ([(0x74#32, .pure), (0x76#32, .pure)] ++ [(0x78#32, .pure)])))) := by
    simp [feSubSFifoTr, pureOffsTrace]
  rw [hTr]
  refine hProl.bind fun sP mP ⟨hsP, hmP, hldP, hntP, hnpP⟩ => ?_
  rw [hmP] at hldP ⊢
  let stP : BioCoreState :=
    ⟨0x106#32, ⟨y1, y2, y3, y4, x5v, y6, y7, bor0, 19#32, dst, src, y12, a7 - s7,
      (a7 - s7).ushiftRight 31, 7#32⟩, gm, em, false, none⟩
  have hsP' : sP = stP := hsP
  subst hsP'
  have hRead7 : readWords im0 src 7 = [a0, a1, a2, a3, a4, a5, a6] := by
    have := congrArg (List.take 7) hRead
    simpa [readWords] using this
  have hLoop := subSFifoLoop_exec 7 (by decide) (by decide) stP im0
    [a0, a1, a2, a3, a4, a5, a6] [s0, s1, s2, s3, s4, s5, s6] rfl rfl
    (by
      dsimp only [stP, isCoreStackRange]
      exact ⟨hDst.1, hDst.2.1, by omega⟩)
    (by
      dsimp only [stP, isLocalWordRange]
      exact ⟨hSrc.1, by omega⟩)
    (by
      dsimp only [stP, rangesDisjoint]
      exact hRel.elim (fun h => .inl h)
        (fun h => .inr (h.elim (fun d => .inl (by omega)) (fun d => .inr (by omega)))))
    hRead7 hldP rfl rfl rfl rfl
  refine hLoop.bind fun sL mL hL => ?_
  rcases hL with ⟨hmL, hldL, hntL, hnpL, hpcL, h1L, h2L, h3L, h4L, h5L, h6L, h7L, h8L,
    h10L, h12L, h26L, h27L⟩
  have hEpi := coreIoExec_of_slBlock c0F 0x122 2 subSFifoEpiOps sL mL [] feSubSFifo_dec.2.2.2.1
    hldL hntL hnpL hpcL
    (by
      dsimp [subSFifoEpiOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial⟩)
  dsimp only [subSFifoEpiOps, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEpi
  simp only [BitVec.zero_add] at hEpi
  refine hEpi.bind fun sE mE ⟨hsE, hmE, hldE, hntE, hnpE⟩ => ?_
  rw [hmE] at hldE ⊢
  subst hsE
  have hpc126 : sL.pc + 2#32 + 2#32 = 0x126#32 := by
    rw [hpcL]
    decide
  have hJal := coreIoExec_jal c0F 0x126 .x0 (-178) 2 0x128#32 0x74#32 _ mL
    feSubSFifo_dec.2.2.2.2.1 (by decide) (by decide) hldE hntE hnpE hpc126
  refine hJal.bind fun sJ mJ ⟨hsJ, hmJ, hldJ, hntJ, hnpJ⟩ => ?_
  rw [hmJ] at hldJ ⊢
  dsimp only [X25519_1Bio.setSReg] at hsJ
  let stJ : BioCoreState :=
    { sL with pc := 0x74#32, regs := { sL.regs with X15 := sL.regs.X5 - sL.regs.X8 } }
  have hsJ' : sJ = stJ := hsJ
  subst hsJ'
  have hRetBlk := coreIoExec_of_slBlock c0F 0x74 2 addSubRetOps stJ mL []
    feSubSFifo_dec.2.2.2.2.2.1 hldJ hntJ hnpJ rfl
    (by
      dsimp only [stJ, addSubRetOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalImmOp3]
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero, h10L]
      exact ⟨hDst7, trivial, trivial⟩)
  dsimp only [stJ, addSubRetOps, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hRetBlk
  refine hRetBlk.bind fun sR mR ⟨hsR, hmR, hldR, hntR, hnpR⟩ => ?_
  have hBack : dst + BitVec.ofNat 32 (4 * 7) + (-28 : Int64).toBitVec.setWidth 32 = dst := by
    rw [BitVec.add_assoc]
    simp
  dsimp only [stP] at h10L
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero, h10L,
    hBack] at hsR hmR
  subst hsR
  subst hmR
  have hpc78 : (0x74#32 : BitVec 32) + 2#32 + 2#32 = 0x78#32 := by decide
  have hRet := coreIoExec_ret c0F 0x78 _ _ feSubSFifo_dec.2.2.2.2.2.2 hldR hntR hnpR hpc78
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, hntF, hnpF⟩ => ?_
  subst hsF
  subst hmF
  have hOutM : mL.writeWord ((dst +
    BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) (sL.regs.X5 - sL.regs.X8) =
      writeWords im0 dst
        (pfSub8 [a0, a1, a2, a3, a4, a5, a6, a7] [s0, s1, s2, s3, s4, s5, s6, s7]) := by
    rw [hmL, h5L, h8L]
    dsimp only [stP]
    have hstep := im_writeWords_step im0 dst
      (pfSubChain [a0, a1, a2, a3, a4, a5, a6] [s0, s1, s2, s3, s4, s5, s6] bor0).1
      (x5v - (pfSubChain [a0, a1, a2, a3, a4, a5, a6] [s0, s1, s2, s3, s4, s5, s6] bor0).2)
    have hlen7 : (pfSubChain [a0, a1, a2, a3, a4, a5, a6] [s0, s1, s2, s3, s4, s5,
      s6] bor0).1.length = 7 := by
      simp [pfSubChain]
    rw [hlen7, pfSubChain_eq_pfSub8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbor0 hx5v] at hstep
    exact hstep
  have hSubMod := pfSub8_mod (a := [a0, a1, a2, a3, a4, a5, a6, a7])
    (b := [s0, s1, s2, s3, s4, s5, s6, s7]) rfl rfl
  have hReadOut : readWords (writeWords im0 dst
      (pfSub8 [a0, a1, a2, a3, a4, a5, a6, a7] [s0, s1, s2, s3, s4, s5, s6, s7])) dst 8 =
      pfSub8 [a0, a1, a2, a3, a4, a5, a6, a7] [s0, s1, s2, s3, s4, s5, s6, s7] := by
    have := readWords_writeWords_same im0 dst
      (pfSub8 [a0, a1, a2, a3, a4, a5, a6, a7] [s0, s1, s2, s3, s4, s5, s6, s7])
      hDst.2.1 (by
        rw [hSubMod.1]
        exact hDst.2.2)
    simpa [hSubMod.1] using this
  dsimp only
  rw [hOutM] at hldF ⊢
  exact ⟨rfl, hldF, hntF, hnpF, by rw [h1L], h1L, h2L, h3L, h4L, h6L, h7L, rfl, h12L, h26L, h27L,
    hReadOut, (by
      rw [hReadOut]
      exact hSubMod.2)⟩

end

/-! ## 6. Core 2 `fe_dbl` (Memory & FIFO `x19` Modes, `0x0008 -> ret`) -/

private noncomputable def dblPrefoldOps : List (Nat × MiniOp × Nat) :=
  [(0x10, .imm .addi .x9 .x0 19, 2),
   (0x12, .imm .srli .x5 .x15 30, 4),
   (0x16, .bin .mul .x5 .x5 .x9, 4),
   (0x1a, .imm .slli .x15 .x15 2, 2),
   (0x1c, .imm .srli .x15 .x15 1, 2),
   (0x1e, .imm .addi .x8 .x0 7, 2)]

private noncomputable def dblMemBodyOps : List (Nat × MiniOp × Nat) :=
  [(0x24, .lw .x13 .x11 0, 2),
   (0x26, .bin .add .x14 .x0 .x13, 2),
   (0x28, .imm .srli .x14 .x14 31, 2),
   (0x2a, .imm .slli .x13 .x13 1, 2),
   (0x2c, .bin .add .x13 .x13 .x5, 2),
   (0x2e, .sw .x13 .x10 0, 2),
   (0x30, .bin .sltu .x5 .x13 .x5, 4),
   (0x34, .bin .add .x5 .x5 .x14, 2),
   (0x36, .imm .addi .x11 .x11 4, 2),
   (0x38, .imm .addi .x10 .x10 4, 2),
   (0x3a, .imm .addi .x8 .x8 (-1), 2)]

private noncomputable def dblFifoBodyOps : List (Nat × MiniOp × Nat) :=
  [(0x48, .fifoPop .x13 ⟨3, by decide⟩, 2),
   (0x4a, .bin .add .x14 .x0 .x13, 2),
   (0x4c, .imm .srli .x14 .x14 31, 2),
   (0x4e, .imm .slli .x13 .x13 1, 2),
   (0x50, .bin .add .x13 .x13 .x5, 2),
   (0x52, .sw .x13 .x10 0, 2),
   (0x54, .bin .sltu .x5 .x13 .x5, 4),
   (0x58, .bin .add .x5 .x5 .x14, 2),
   (0x5a, .imm .addi .x10 .x10 4, 2),
   (0x5c, .imm .addi .x8 .x8 (-1), 2)]

private noncomputable def dblRetOps : List (Nat × MiniOp × Nat) :=
  [(0x3e, .bin .add .x15 .x15 .x5, 2),
   (0x40, .sw .x15 .x10 0, 2),
   (0x42, .imm .addi .x10 .x10 (-28), 2)]

private theorem feDbl_dec :
    checkBranchAt c2F 0x08 0 .x11 .x0 6 2 = true ∧
    decodeSLBlock c2F 0x0a 1 = some [(0x0a, .lw .x15 .x11 28, 2)] ∧
    checkJalAt c2F 0x0c .x0 4 2 = true ∧
    decodeSLBlock c2F 0x0e 1 = some [(0x0e, .fifoPop .x15 ⟨3, by decide⟩, 2)] ∧
    decodeSLBlock c2F 0x10 6 = some dblPrefoldOps ∧
    checkBranchAt c2F 0x20 0 .x11 .x0 40 2 = true ∧
    decodeSLBlock c2F 0x22 1 = some [(0x22, .nop, 2)] ∧
    decodeSLBlock c2F 0x24 11 = some dblMemBodyOps ∧
    checkBranchAt c2F 0x3c 1 .x8 .x0 (-24) 2 = true ∧
    decodeSLBlock c2F 0x3e 3 = some dblRetOps ∧
    checkRetAt c2F 0x44 = true ∧
    decodeSLBlock c2F 0x48 10 = some dblFifoBodyOps ∧
    checkBranchAt c2F 0x5e 1 .x8 .x0 (-22) 2 = true ∧
    checkJalAt c2F 0x60 .x0 (-34) 2 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private noncomputable def pfDblChain : List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | [], cin => ([], cin)
  | a :: ar, cin =>
    let (w, c') := pfDblStep a cin
    let (ws, cF) := pfDblChain ar c'
    (w :: ws, cF)

private theorem pfDblChain_eq_pfDbl8 (a0 a1 a2 a3 a4 a5 a6 a7 cin0 hi7 : BitVec 32)
    (hcin : cin0 = a7.ushiftRight 30 * 19#32) (hhi : hi7 = (a7 <<< 2).ushiftRight 1) :
    (pfDblChain [a0, a1, a2, a3, a4, a5, a6] cin0).1 ++
      [hi7 + (pfDblChain [a0, a1, a2, a3, a4, a5, a6] cin0).2] =
    pfDbl8 [a0, a1, a2, a3, a4, a5, a6, a7] := by
  unfold pfDbl8
  dsimp only [pfDblChain]
  rw [← hcin, ← hhi]
  rcases pfDblStep a0 cin0 with ⟨w0, c0⟩
  rcases pfDblStep a1 c0 with ⟨w1, c1⟩
  rcases pfDblStep a2 c1 with ⟨w2, c2⟩
  rcases pfDblStep a3 c2 with ⟨w3, c3⟩
  rcases pfDblStep a4 c3 with ⟨w4, c4⟩
  rcases pfDblStep a5 c4 with ⟨w5, c5⟩
  rcases pfDblStep a6 c5 with ⟨w6, c6⟩
  rfl

private theorem dblMemLoop_exec :
    ∀ (n : Nat), 1 ≤ n → n ≤ 7 → ∀ (st : BioCoreState) (im : Imem)
      (xs : List (BitVec 32)),
      xs.length = n →
      isCoreStackRange c2F st.regs.X10 n →
      isLocalWordRange st.regs.X11 n →
      (st.regs.X10 = st.regs.X11 ∨ rangesDisjoint st.regs.X10 (4 * n) st.regs.X11 (4 * n)) →
      readWords im st.regs.X11 n = xs →
      coreImemLoaded c2F im →
      st.trapped = false → st.pendingWb = none →
      st.pc = 0x24#32 → st.regs.X8 = BitVec.ofNat 32 n →
      let res := pfDblChain xs st.regs.X5
      CoreIoExec (activeCoreId c2F)
        (pureOffsTrace 0 (List.replicate n
          [0x24, 0x26, 0x28, 0x2a, 0x2c, 0x2e, 0x30, 0x34, 0x36, 0x38, 0x3a, 0x3c]).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = writeWords im st.regs.X10 res.1 ∧
          coreImemLoaded c2F m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x3e#32 ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
          s.regs.X4 = st.regs.X4 ∧ s.regs.X5 = res.2 ∧ s.regs.X6 = st.regs.X6 ∧
          s.regs.X7 = st.regs.X7 ∧ s.regs.X10 = st.regs.X10 + BitVec.ofNat 32 (4 * n) ∧
          s.regs.X12 = st.regs.X12 ∧ s.regs.X15 = st.regs.X15 ∧
          s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro hn hn7 st im xs hxl hDst hSrc hRel hRead hload hnt hnp hpc hcnt
    rcases xs with _ | ⟨x, xr⟩
    · cases hxl
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      gm, em, tr, pw⟩
    dsimp only [isCoreStackRange, isLocalWordRange, rangesDisjoint] at hDst hSrc hRel
    dsimp only at hRead hnt hnp hpc hcnt ⊢
    subst tr
    subst pw
    subst pc0
    subst r8
    simp only [readWords, List.cons.injEq] at hRead
    rcases hRead with ⟨hx0, hXrRead⟩
    have hSrc0 : isLocalWordAddr r11 := ⟨by omega, hSrc.1⟩
    have hDst0 : isCoreStackAddr c2F r10 := ⟨hDst.1, by omega, hDst.2.1⟩
    let st0 : BioCoreState :=
      ⟨0x24#32, ⟨r1, r2, r3, r4, r5, r6, r7, BitVec.ofNat 32 (k + 1), r9, r10, r11, r12, r13,
        r14, r15⟩, gm, em, false, none⟩
    have hBlk := coreIoExec_of_slBlock c2F 0x24 11 dblMemBodyOps st0 im []
      feDbl_dec.2.2.2.2.2.2.2.1 hload rfl rfl rfl
      (by
        dsimp only [st0, dblMemBodyOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
          X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
        simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero]
        exact ⟨hSrc0, trivial, trivial, trivial, trivial, hDst0, trivial, trivial, trivial,
          trivial, trivial, trivial⟩)
    dsimp only [st0, dblMemBodyOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBlk
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
      show (1 : Int64).toBitVec.toNat = 1 by decide,
      show (31 : Int64).toBitVec.toNat = 31 by decide,
      show (0x24#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 +
        2#32 + 2#32 = 0x3c#32 by decide,
      bv32_ofNat_sub1 (k + 1) (by omega) (by omega), Nat.add_sub_cancel,
      BitVec.zero_add, BitVec.add_zero, hx0] at hBlk
    have hTrStep :
        pureOffsTrace 0 (List.replicate (k + 1)
          [0x24, 0x26, 0x28, 0x2a, 0x2c, 0x2e, 0x30, 0x34, 0x36, 0x38, 0x3a, 0x3c]).flatten =
        [(0x24#32, .pure), (0x26#32, .pure), (0x28#32, .pure), (0x2a#32, .pure),
         (0x2c#32, .pure), (0x2e#32, .pure), (0x30#32, .pure), (0x34#32, .pure),
         (0x36#32, .pure), (0x38#32, .pure), (0x3a#32, .pure)] ++
        ([(0x3c#32, .pure)] ++
          pureOffsTrace 0 (List.replicate k
            [0x24, 0x26, 0x28, 0x2a, 0x2c, 0x2e, 0x30, 0x34, 0x36, 0x38, 0x3a, 0x3c]).flatten) := by
      simp [List.replicate_succ, pureOffsTrace]
    rw [hTrStep]
    refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    let outW := (x <<< 1) + r5
    let c' : BitVec 32 := (if outW.ult r5 then 1#32 else 0#32) + x.ushiftRight 31
    let st1 : BioCoreState :=
      ⟨0x3c#32, ⟨r1, r2, r3, r4, c', r6, r7, BitVec.ofNat 32 k, r9, r10 + 4#32, r11 + 4#32, r12,
        outW, x.ushiftRight 31, r15⟩, gm, em, false, none⟩
    have hs1' : s1 = st1 := hs1
    subst hs1'
    have hBr := coreIoExec_branch c2F 0x3c 1 .x8 .x0 (-24) 2 0x24#32 0x3e#32 st1 m1
      feDbl_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 rfl rfl rfl
    refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    dsimp only [st1, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs2
    have hm2' : m2 = im.writeWord (r10.extractLsb' 2 10) outW := hm2.trans hm1
    cases k with
    | zero =>
      cases xr with
      | cons _ _ => simp at hxl
      | nil =>
        have hs2z : s2 =
            ⟨0x3e#32, ⟨r1, r2, r3, r4, c', r6, r7, BitVec.ofNat 32 0, r9, r10 + 4#32, r11 + 4#32,
              r12, outW, x.ushiftRight 31, r15⟩, gm, em, false, none⟩ := by
          simpa only [show (BitVec.ofNat 32 0 != 0#32) = false by decide, Bool.false_eq_true,
            ↓reduceIte] using hs2
        refine .nil fun s m ⟨hs, hm⟩ => ?_
        subst hs
        subst hm
        refine ⟨hm2', hld2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [hs2z]
        all_goals rfl
    | succ k' =>
      have hne0 : (BitVec.ofNat 32 (k' + 1) != 0#32) = true := by
        simp only [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hs2s : s2 =
          ⟨0x24#32, ⟨r1, r2, r3, r4, c', r6, r7, BitVec.ofNat 32 (k' + 1), r9, r10 + 4#32,
            r11 + 4#32, r12, outW, x.ushiftRight 31, r15⟩, gm, em, false, none⟩ := by
        simpa only [hne0, ↓reduceIte] using hs2
      have hDst4 : (r10 + 4#32).toNat = r10.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hSrc4 : (r11 + 4#32).toNat = r11.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hRel' : r10 + 4#32 = r11 + 4#32 ∨
          rangesDisjoint (r10 + 4#32) (4 * (k' + 1)) (r11 + 4#32) (4 * (k' + 1)) := by
        rcases hRel with heq | hdisj
        · left
          rw [heq]
        · right
          rcases hdisj with hd | hd
          · left
            omega
          · right
            omega
      have hRead' : readWords m2 (r11 + 4#32) (k' + 1) = xr := by
        rw [hm2', ← hXrRead]
        apply readWords_eq_of_agreeOutside
          (lo := r10.toNat / 4) (hi := r10.toNat / 4 + 1)
        · exact imemAgreeOutside_writeWord
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega)
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega) _
        · omega
        · omega
        · rcases hRel with heq | hdisj
          · right
            rw [heq]
            omega
          · rcases hdisj with hd | hd
            · right
              omega
            · left
              omega
      have hRec := ih (by omega) (by omega) s2 m2 xr (by simpa using hxl)
        (by
          rw [hs2s]
          dsimp only
          exact ⟨by omega, by omega, by omega⟩)
        (by
          rw [hs2s]
          dsimp only
          exact ⟨by omega, by omega⟩)
        (by
          rw [hs2s]
          exact hRel') (by
            rw [hs2s]
            exact hRead')
        hld2 (by rw [hs2s]) (by rw [hs2s]) (by rw [hs2s]) (by rw [hs2s])
      refine hRec.conseq (fun _ _ h => h) fun s m hm => ?_
      rcases hm with ⟨hmW, hld', hnt', hnp', hpc', h1, h2, h3, h4, h5, h6, h7, h10, h12, h15,
        h26, h27⟩
      rw [hs2s] at hmW h1 h2 h3 h4 h5 h6 h7 h10 h12 h15 h26 h27
      dsimp only at hmW h1 h2 h3 h4 h5 h6 h7 h10 h12 h15 h26 h27
      rw [hm2'] at hmW
      have hAdd10 : r10 + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          r10 + BitVec.ofNat 32 (4 * (k' + 2)) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
        omega
      simp only [pfDblChain, pfDblStep, writeWords]
      exact ⟨hmW, hld', hnt', hnp', hpc', h1, h2, h3, h4, h5, h6, h7,
        by rw [h10, hAdd10], h12, h15, h26, h27⟩

private theorem dblFifoLoop_exec :
    ∀ (n : Nat), 1 ≤ n → n ≤ 7 → ∀ (st : BioCoreState) (im : Imem)
      (xs : List (BitVec 32)),
      xs.length = n →
      isCoreStackRange c2F st.regs.X10 n →
      coreImemLoaded c2F im →
      st.trapped = false → st.pendingWb = none →
      st.pc = 0x48#32 → st.regs.X8 = BitVec.ofNat 32 n →
      let res := pfDblChain xs st.regs.X5
      CoreIoExec (activeCoreId c2F) (xs.map feDblFifoStepTr).flatten
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = writeWords im st.regs.X10 res.1 ∧
          coreImemLoaded c2F m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x60#32 ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
          s.regs.X4 = st.regs.X4 ∧ s.regs.X5 = res.2 ∧ s.regs.X6 = st.regs.X6 ∧
          s.regs.X7 = st.regs.X7 ∧ s.regs.X10 = st.regs.X10 + BitVec.ofNat 32 (4 * n) ∧
          s.regs.X12 = st.regs.X12 ∧ s.regs.X15 = st.regs.X15 ∧
          s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro hn hn7 st im xs hxl hDst hload hnt hnp hpc hcnt
    rcases xs with _ | ⟨x, xr⟩
    · cases hxl
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      gm, em, tr, pw⟩
    dsimp only [isCoreStackRange] at hDst
    dsimp only at hnt hnp hpc hcnt ⊢
    subst tr
    subst pw
    subst pc0
    subst r8
    have hDst0 : isCoreStackAddr c2F r10 := ⟨hDst.1, by omega, hDst.2.1⟩
    let st0 : BioCoreState :=
      ⟨0x48#32, ⟨r1, r2, r3, r4, r5, r6, r7, BitVec.ofNat 32 (k + 1), r9, r10, r11, r12, r13,
        r14, r15⟩, gm, em, false, none⟩
    have hBlk := coreIoExec_of_slBlock c2F 0x48 10 dblFifoBodyOps st0 im [x]
      feDbl_dec.2.2.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl
      (by
        dsimp only [st0, dblFifoBodyOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
          X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
        simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero]
        exact ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, hDst0, trivial, trivial,
          trivial, trivial, trivial⟩)
    dsimp only [st0, dblFifoBodyOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set,
      List.headD, List.tail] at hBlk
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
      show (1 : Int64).toBitVec.toNat = 1 by decide,
      show (31 : Int64).toBitVec.toNat = 31 by decide,
      show (0x48#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 +
        2#32 = 0x5e#32 by decide,
      bv32_ofNat_sub1 (k + 1) (by omega) (by omega), Nat.add_sub_cancel,
      BitVec.zero_add, BitVec.add_zero] at hBlk
    have hTrStep : ((x :: xr).map feDblFifoStepTr).flatten =
        [(0x48#32, .fifoPop ⟨3, by decide⟩ x),
         (0x4a#32, .pure), (0x4c#32, .pure), (0x4e#32, .pure), (0x50#32, .pure),
         (0x52#32, .pure), (0x54#32, .pure), (0x58#32, .pure), (0x5a#32, .pure),
         (0x5c#32, .pure)] ++
        ([(0x5e#32, .pure)] ++ (xr.map feDblFifoStepTr).flatten) := by
      simp [feDblFifoStepTr, pureOffsTrace]
    rw [hTrStep]
    refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    let outW := (x <<< 1) + r5
    let c' : BitVec 32 := (if outW.ult r5 then 1#32 else 0#32) + x.ushiftRight 31
    let st1 : BioCoreState :=
      ⟨0x5e#32, ⟨r1, r2, r3, r4, c', r6, r7, BitVec.ofNat 32 k, r9, r10 + 4#32, r11, r12,
        outW, x.ushiftRight 31, r15⟩, gm, em, false, none⟩
    have hs1' : s1 = st1 := hs1
    subst hs1'
    have hBr := coreIoExec_branch c2F 0x5e 1 .x8 .x0 (-22) 2 0x48#32 0x60#32 st1 m1
      feDbl_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 rfl rfl rfl
    refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    dsimp only [st1, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs2
    have hm2' : m2 = im.writeWord (r10.extractLsb' 2 10) outW := hm2.trans hm1
    cases k with
    | zero =>
      cases xr with
      | cons _ _ => simp at hxl
      | nil =>
        have hs2z : s2 =
            ⟨0x60#32, ⟨r1, r2, r3, r4, c', r6, r7, BitVec.ofNat 32 0, r9, r10 + 4#32, r11, r12,
              outW, x.ushiftRight 31, r15⟩, gm, em, false, none⟩ := by
          simpa only [show (BitVec.ofNat 32 0 != 0#32) = false by decide, Bool.false_eq_true,
            ↓reduceIte] using hs2
        refine .nil fun s m ⟨hs, hm⟩ => ?_
        subst hs
        subst hm
        refine ⟨hm2', hld2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [hs2z]
        all_goals rfl
    | succ k' =>
      have hne0 : (BitVec.ofNat 32 (k' + 1) != 0#32) = true := by
        simp only [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hs2s : s2 =
          ⟨0x48#32, ⟨r1, r2, r3, r4, c', r6, r7, BitVec.ofNat 32 (k' + 1), r9, r10 + 4#32, r11,
            r12, outW, x.ushiftRight 31, r15⟩, gm, em, false, none⟩ := by
        simpa only [hne0, ↓reduceIte] using hs2
      have hDst4 : (r10 + 4#32).toNat = r10.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hRec := ih (by omega) (by omega) s2 m2 xr (by simpa using hxl)
        (by
          rw [hs2s]
          dsimp only
          exact ⟨by omega, by omega, by omega⟩)
        hld2 (by rw [hs2s]) (by rw [hs2s]) (by rw [hs2s]) (by rw [hs2s])
      refine hRec.conseq (fun _ _ h => h) fun s m hm => ?_
      rcases hm with ⟨hmW, hld', hnt', hnp', hpc', h1, h2, h3, h4, h5, h6, h7, h10, h12, h15,
        h26, h27⟩
      rw [hs2s] at hmW h1 h2 h3 h4 h5 h6 h7 h10 h12 h15 h26 h27
      dsimp only at hmW h1 h2 h3 h4 h5 h6 h7 h10 h12 h15 h26 h27
      rw [hm2'] at hmW
      have hAdd10 : r10 + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          r10 + BitVec.ofNat 32 (4 * (k' + 2)) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
        omega
      simp only [pfDblChain, pfDblStep, writeWords]
      exact ⟨hmW, hld', hnt', hnp', hpc', h1, h2, h3, h4, h5, h6, h7,
        by rw [h10, hAdd10], h12, h15, h26, h27⟩

@[expose] public section

/-- Exact zero-Kraken-TCB `CoreIoExec` specification of Core 2's `fe_dbl` in memory mode
(`a1 ≠ 0`, `0x0008 -> ret`, `out = pfDbl8 xs = 2 * xs mod p25519`, in-place safe!). -/
theorem fe_dbl_mem_shared_exec (st0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxs : xs.length = 8) (hSrcNe0 : st0.regs.X11 ≠ 0#32)
    (hDst : isCoreStackRange ⟨2, by decide⟩ st0.regs.X10 8)
    (hSrc : isLocalWordRange st0.regs.X11 8)
    (hRel : st0.regs.X10 = st0.regs.X11 ∨ rangesDisjoint st0.regs.X10 32 st0.regs.X11 32)
    (hRead : readWords im0 st0.regs.X11 8 = xs)
    (hload : coreImemLoaded ⟨2, by decide⟩ im0)
    (hnt : st0.trapped = false) (hnp : st0.pendingWb = none)
    (hpc : st0.pc = 0x08#32) :
    CoreIoExec (activeCoreId ⟨2, by decide⟩) feDblMemTr
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = writeWords im0 st0.regs.X10 (pfDbl8 xs) ∧
        coreImemLoaded ⟨2, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X3 = st0.regs.X3 ∧
        s.regs.X4 = st0.regs.X4 ∧ s.regs.X6 = st0.regs.X6 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X10 = st0.regs.X10 ∧ s.regs.X12 = st0.regs.X12 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask ∧
        readWords m st0.regs.X10 8 = pfDbl8 xs ∧
        limbs32Val (readWords m st0.regs.X10 8) % p25519 = (2 * limbs32Val xs) % p25519) := by
  rcases xs with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxs
  rcases st0 with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only [isCoreStackRange, isLocalWordRange, rangesDisjoint] at hDst hSrc hRel
  dsimp only at hSrcNe0 hRead hnt hnp hpc ⊢
  subst tr
  subst pw
  subst pc0
  have hR7 : im0.readWord ((src + 28#32).extractLsb' 2 10) = a7 :=
    readWord_at_k hRead ⟨7, by decide⟩
  have hSrc7 : isLocalWordAddr (src + 28#32) := localAddr_of_range hSrc ⟨7, by decide⟩
  have hDst7 : isCoreStackAddr c2F (dst + 28#32) := stackAddr_of_range hDst ⟨7, by decide⟩
  have hBeqFalse : (src == 0#32) = false := beq_false_of_ne hSrcNe0
  let st0 : BioCoreState :=
    ⟨0x08#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩, gm, em, false,
      none⟩
  have hTr : feDblMemTr =
      [(0x08#32, .pure)] ++
      ([(0x0a#32, .pure)] ++
       ([(0x0c#32, .pure)] ++
        (pureOffsTrace 0 [0x10, 0x12, 0x16, 0x1a, 0x1c, 0x1e] ++
         ([(0x20#32, .pure)] ++
          ([(0x22#32, .pure)] ++
           (pureOffsTrace 0 (List.replicate 7
             [0x24, 0x26, 0x28, 0x2a, 0x2c, 0x2e, 0x30, 0x34, 0x36, 0x38, 0x3a, 0x3c]).flatten ++
            ([(0x3e#32, .pure), (0x40#32, .pure), (0x42#32, .pure)] ++
             [(0x44#32, .pure)]))))))) := by
    simp [feDblMemTr, pureOffsTrace]
  rw [hTr]
  have hB1 := coreIoExec_branch c2F 0x08 0 .x11 .x0 6 2 0x0e#32 0x0a#32 st0 im0
    feDbl_dec.1 (by decide) (by decide) hload rfl rfl rfl
  refine hB1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  rw [hm1] at hld1 ⊢
  dsimp only [st0, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs1
  simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte] at hs1
  let st1 : BioCoreState :=
    ⟨0x0a#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩, gm, em, false,
      none⟩
  have hs1' : s1 = st1 := hs1
  subst hs1'
  have hLw := coreIoExec_of_slBlock c2F 0x0a 1 _ st1 im0 [] feDbl_dec.2.1 hld1 rfl rfl rfl
    (by
      dsimp only [st1, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide]
      exact ⟨hSrc7, trivial⟩)
  dsimp only [st1, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLw
  simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide,
    show (0x0a#32 : BitVec 32) + 2#32 = 0x0c#32 by decide, hR7] at hLw
  refine hLw.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  rw [hm2] at hld2 ⊢
  let st2 : BioCoreState :=
    ⟨0x0c#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, a7⟩, gm, em, false,
      none⟩
  have hs2' : s2 = st2 := hs2
  subst hs2'
  have hJal := coreIoExec_jal c2F 0x0c .x0 4 2 0x0e#32 0x10#32 st2 im0 feDbl_dec.2.2.1
    (by decide) (by decide) hld2 rfl rfl rfl
  refine hJal.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  rw [hm3] at hld3 ⊢
  dsimp only [X25519_1Bio.setSReg, st2] at hs3
  let st3 : BioCoreState :=
    ⟨0x10#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, a7⟩, gm, em, false,
      none⟩
  have hs3' : s3 = st3 := hs3
  subst hs3'
  have hPre := coreIoExec_of_slBlock c2F 0x10 6 dblPrefoldOps st3 im0 [] feDbl_dec.2.2.2.2.1
    hld3 rfl rfl rfl
    (by
      dsimp [st3, dblPrefoldOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st3, dblPrefoldOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  simp only [show (19 : Int64).toBitVec.setWidth 32 = 19#32 by decide,
    show (7 : Int64).toBitVec.setWidth 32 = 7#32 by decide,
    show (30 : Int64).toBitVec.toNat = 30 by decide,
    show (2 : Int64).toBitVec.toNat = 2 by decide,
    show (1 : Int64).toBitVec.toNat = 1 by decide,
    show (0x10#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0x20#32 by decide,
    BitVec.zero_add] at hPre
  obtain ⟨cin0, hcin0⟩ : ∃ x, x = a7.ushiftRight 30 * 19#32 := ⟨_, rfl⟩
  obtain ⟨hi7, hhi7⟩ : ∃ x, x = (a7 <<< 2).ushiftRight 1 := ⟨_, rfl⟩
  rw [← hcin0, ← hhi7] at hPre
  refine hPre.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  rw [hm4] at hld4 ⊢
  let st4 : BioCoreState :=
    ⟨0x20#32, ⟨y1, y2, y3, y4, cin0, y6, y7, 7#32, 19#32, dst, src, y12, y13, y14, hi7⟩,
      gm, em, false, none⟩
  have hs4' : s4 = st4 := hs4
  subst hs4'
  have hB2 := coreIoExec_branch c2F 0x20 0 .x11 .x0 40 2 0x48#32 0x22#32 st4 im0
    feDbl_dec.2.2.2.2.2.1 (by decide) (by decide) hld4 rfl rfl rfl
  refine hB2.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  rw [hm5] at hld5 ⊢
  dsimp only [st4, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs5
  simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte] at hs5
  let st5 : BioCoreState :=
    ⟨0x22#32, ⟨y1, y2, y3, y4, cin0, y6, y7, 7#32, 19#32, dst, src, y12, y13, y14, hi7⟩,
      gm, em, false, none⟩
  have hs5' : s5 = st5 := hs5
  subst hs5'
  have hNop := coreIoExec_of_slBlock c2F 0x22 1 _ st5 im0 [] feDbl_dec.2.2.2.2.2.2.1
    hld5 rfl rfl rfl (by
      dsimp [SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial⟩)
  dsimp only [st5, evalSLBlock, execMini] at hNop
  simp only [show (0x22#32 : BitVec 32) + 2#32 = 0x24#32 by decide] at hNop
  refine hNop.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  rw [hm6] at hld6 ⊢
  let st6 : BioCoreState :=
    ⟨0x24#32, ⟨y1, y2, y3, y4, cin0, y6, y7, 7#32, 19#32, dst, src, y12, y13, y14, hi7⟩,
      gm, em, false, none⟩
  have hs6' : s6 = st6 := hs6
  subst hs6'
  have hRead7 : readWords im0 src 7 = [a0, a1, a2, a3, a4, a5, a6] := by
    have := congrArg (List.take 7) hRead
    simpa [readWords] using this
  have hLoop := dblMemLoop_exec 7 (by decide) (by decide) st6 im0
    [a0, a1, a2, a3, a4, a5, a6] rfl
    (by
      dsimp only [st6, isCoreStackRange]
      exact ⟨hDst.1, hDst.2.1, by omega⟩)
    (by
      dsimp only [st6, isLocalWordRange]
      exact ⟨hSrc.1, by omega⟩)
    (by
      dsimp only [st6, rangesDisjoint]
      exact hRel.elim (fun h => .inl h)
        (fun h => .inr (h.elim (fun d => .inl (by omega)) (fun d => .inr (by omega)))))
    hRead7 hld6 rfl rfl rfl rfl
  refine hLoop.bind fun sL mL hL => ?_
  rcases hL with ⟨hmL, hldL, hntL, hnpL, hpcL, h1L, h2L, h3L, h4L, h5L, h6L, h7L,
    h10L, h12L, h15L, h26L, h27L⟩
  have hRetBlk := coreIoExec_of_slBlock c2F 0x3e 3 dblRetOps sL mL []
    feDbl_dec.2.2.2.2.2.2.2.2.2.1 hldL hntL hnpL hpcL
    (by
      dsimp only [dblRetOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero, h10L]
      exact ⟨trivial, hDst7, trivial, trivial⟩)
  dsimp only [dblRetOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hRetBlk
  refine hRetBlk.bind fun sE mE ⟨hsE, hmE, hldE, hntE, hnpE⟩ => ?_
  have hBack : dst + BitVec.ofNat 32 (4 * 7) + (-28 : Int64).toBitVec.setWidth 32 = dst := by
    rw [BitVec.add_assoc]
    simp
  dsimp only [st6] at h10L
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero, h10L,
    hBack] at hsE hmE
  subst hsE
  subst hmE
  have hpc44 : sL.pc + 2#32 + 2#32 + 2#32 = 0x44#32 := by
    rw [hpcL]
    decide
  have hRet := coreIoExec_ret c2F 0x44 _ _ feDbl_dec.2.2.2.2.2.2.2.2.2.2.1 hldE hntE hnpE hpc44
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, hntF, hnpF⟩ => ?_
  subst hsF
  subst hmF
  have hOutM : mL.writeWord ((dst + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) (sL.regs.X15 +
    sL.regs.X5) =
      writeWords im0 dst (pfDbl8 [a0, a1, a2, a3, a4, a5, a6, a7]) := by
    rw [hmL, h15L, h5L]
    dsimp only [st6]
    have hstep := im_writeWords_step im0 dst
      (pfDblChain [a0, a1, a2, a3, a4, a5, a6] cin0).1
      (hi7 + (pfDblChain [a0, a1, a2, a3, a4, a5, a6] cin0).2)
    have hlen7 : (pfDblChain [a0, a1, a2, a3, a4, a5, a6] cin0).1.length = 7 := by
      simp [pfDblChain]
    rw [hlen7, pfDblChain_eq_pfDbl8 _ _ _ _ _ _ _ _ _ _ hcin0 hhi7] at hstep
    exact hstep
  have hDblMod := pfDbl8_mod (a := [a0, a1, a2, a3, a4, a5, a6, a7]) rfl
  have hReadOut : readWords (writeWords im0 dst
      (pfDbl8 [a0, a1, a2, a3, a4, a5, a6, a7])) dst 8 =
      pfDbl8 [a0, a1, a2, a3, a4, a5, a6, a7] := by
    have := readWords_writeWords_same im0 dst
      (pfDbl8 [a0, a1, a2, a3, a4, a5, a6, a7]) hDst.2.1 (by
        rw [hDblMod.1]
        exact hDst.2.2)
    simpa [hDblMod.1] using this
  dsimp only
  rw [hOutM] at hldF ⊢
  exact ⟨rfl, hldF, hntF, hnpF, by rw [h1L], h1L, h2L, h3L, h4L, h6L, h7L, rfl, h12L, h26L, h27L,
    hReadOut, (by
      rw [hReadOut]
      exact hDblMod.2)⟩

/-- Exact zero-Kraken-TCB `CoreIoExec` specification of Core 2's `fe_dbl` in FIFO `x19` mode
(`a1 = 0`, `0x0008 -> ret`, popping `xs[7], xs[0..6]` from `x19` (FIFO 3) and writing
`pfDbl8 xs = 2 * xs mod p25519` to `[a0, a0+32)`). -/
theorem fe_dbl_fifo_shared_exec (st0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxs : xs.length = 8) (hSrc0 : st0.regs.X11 = 0#32)
    (hDst : isCoreStackRange ⟨2, by decide⟩ st0.regs.X10 8)
    (hload : coreImemLoaded ⟨2, by decide⟩ im0)
    (hnt : st0.trapped = false) (hnp : st0.pendingWb = none)
    (hpc : st0.pc = 0x08#32) :
    CoreIoExec (activeCoreId ⟨2, by decide⟩) (feDblFifoTr xs)
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = writeWords im0 st0.regs.X10 (pfDbl8 xs) ∧
        coreImemLoaded ⟨2, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X3 = st0.regs.X3 ∧
        s.regs.X4 = st0.regs.X4 ∧ s.regs.X6 = st0.regs.X6 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X10 = st0.regs.X10 ∧ s.regs.X12 = st0.regs.X12 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask ∧
        readWords m st0.regs.X10 8 = pfDbl8 xs ∧
        limbs32Val (readWords m st0.regs.X10 8) % p25519 = (2 * limbs32Val xs) % p25519) := by
  rcases xs with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxs
  rcases st0 with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only [isCoreStackRange] at hDst
  dsimp only at hSrc0 hnt hnp hpc ⊢
  subst tr
  subst pw
  subst pc0
  subst src
  have hDst7 : isCoreStackAddr c2F (dst + 28#32) := stackAddr_of_range hDst ⟨7, by decide⟩
  let st0 : BioCoreState :=
    ⟨0x08#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, 0#32, y12, y13, y14, y15⟩, gm, em, false,
      none⟩
  have hTr : feDblFifoTr [a0, a1, a2, a3, a4, a5, a6, a7] =
      [(0x08#32, .pure)] ++
      ([(0x0e#32, .fifoPop ⟨3, by decide⟩ a7)] ++
       (pureOffsTrace 0 [0x10, 0x12, 0x16, 0x1a, 0x1c, 0x1e] ++
        ([(0x20#32, .pure)] ++
         (([a0, a1, a2, a3, a4, a5, a6].map feDblFifoStepTr).flatten ++
          ([(0x60#32, .pure)] ++
           ([(0x3e#32, .pure), (0x40#32, .pure), (0x42#32, .pure)] ++
            [(0x44#32, .pure)])))))) := by
    simp [feDblFifoTr, pureOffsTrace]
  rw [hTr]
  have hB1 := coreIoExec_branch c2F 0x08 0 .x11 .x0 6 2 0x0e#32 0x0a#32 st0 im0
    feDbl_dec.1 (by decide) (by decide) hload rfl rfl rfl
  refine hB1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  rw [hm1] at hld1 ⊢
  dsimp only [st0, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs1
  simp only [show ((0#32 : BitVec 32) == 0#32) = true by decide, ↓reduceIte] at hs1
  let st1 : BioCoreState :=
    ⟨0x0e#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, 0#32, y12, y13, y14, y15⟩, gm, em, false,
      none⟩
  have hs1' : s1 = st1 := hs1
  subst hs1'
  have hPop := coreIoExec_of_slBlock c2F 0x0e 1 _ st1 im0 [a7] feDbl_dec.2.2.2.1 hld1 rfl rfl rfl
    (by
      dsimp [SLBlockPre, MiniPre, execMini]
      exact ⟨List.cons_ne_nil _ _, trivial⟩)
  dsimp only [st1, evalSLBlock, execMini, X25519_1Bio.setSReg, BioRegs.set,
    List.headD, List.tail] at hPop
  simp only [show (0x0e#32 : BitVec 32) + 2#32 = 0x10#32 by decide] at hPop
  refine hPop.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  rw [hm2] at hld2 ⊢
  let st2 : BioCoreState :=
    ⟨0x10#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, 0#32, y12, y13, y14, a7⟩, gm, em, false,
      none⟩
  have hs2' : s2 = st2 := hs2
  subst hs2'
  have hPre := coreIoExec_of_slBlock c2F 0x10 6 dblPrefoldOps st2 im0 [] feDbl_dec.2.2.2.2.1
    hld2 rfl rfl rfl
    (by
      dsimp [st2, dblPrefoldOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st2, dblPrefoldOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  simp only [show (19 : Int64).toBitVec.setWidth 32 = 19#32 by decide,
    show (7 : Int64).toBitVec.setWidth 32 = 7#32 by decide,
    show (30 : Int64).toBitVec.toNat = 30 by decide,
    show (2 : Int64).toBitVec.toNat = 2 by decide,
    show (1 : Int64).toBitVec.toNat = 1 by decide,
    show (0x10#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0x20#32 by decide,
    BitVec.zero_add] at hPre
  obtain ⟨cin0, hcin0⟩ : ∃ x, x = a7.ushiftRight 30 * 19#32 := ⟨_, rfl⟩
  obtain ⟨hi7, hhi7⟩ : ∃ x, x = (a7 <<< 2).ushiftRight 1 := ⟨_, rfl⟩
  rw [← hcin0, ← hhi7] at hPre
  refine hPre.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  rw [hm3] at hld3 ⊢
  let st3 : BioCoreState :=
    ⟨0x20#32, ⟨y1, y2, y3, y4, cin0, y6, y7, 7#32, 19#32, dst, 0#32, y12, y13, y14, hi7⟩,
      gm, em, false, none⟩
  have hs3' : s3 = st3 := hs3
  subst hs3'
  have hB2 := coreIoExec_branch c2F 0x20 0 .x11 .x0 40 2 0x48#32 0x22#32 st3 im0
    feDbl_dec.2.2.2.2.2.1 (by decide) (by decide) hld3 rfl rfl rfl
  refine hB2.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  rw [hm4] at hld4 ⊢
  dsimp only [st3, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs4
  simp only [show ((0#32 : BitVec 32) == 0#32) = true by decide, ↓reduceIte] at hs4
  let st4 : BioCoreState :=
    ⟨0x48#32, ⟨y1, y2, y3, y4, cin0, y6, y7, 7#32, 19#32, dst, 0#32, y12, y13, y14, hi7⟩,
      gm, em, false, none⟩
  have hs4' : s4 = st4 := hs4
  subst hs4'
  have hLoop := dblFifoLoop_exec 7 (by decide) (by decide) st4 im0
    [a0, a1, a2, a3, a4, a5, a6] rfl
    (by
      dsimp only [st4, isCoreStackRange]
      exact ⟨hDst.1, hDst.2.1, by omega⟩)
    hld4 rfl rfl rfl rfl
  refine hLoop.bind fun sL mL hL => ?_
  rcases hL with ⟨hmL, hldL, hntL, hnpL, hpcL, h1L, h2L, h3L, h4L, h5L, h6L, h7L,
    h10L, h12L, h15L, h26L, h27L⟩
  have hJal := coreIoExec_jal c2F 0x60 .x0 (-34) 2 0x62#32 0x3e#32 sL mL
    feDbl_dec.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) hldL hntL hnpL hpcL
  refine hJal.bind fun sJ mJ ⟨hsJ, hmJ, hldJ, hntJ, hnpJ⟩ => ?_
  rw [hmJ] at hldJ ⊢
  dsimp only [X25519_1Bio.setSReg] at hsJ
  let stJ : BioCoreState := { sL with pc := 0x3e#32 }
  have hsJ' : sJ = stJ := hsJ
  subst hsJ'
  have hRetBlk := coreIoExec_of_slBlock c2F 0x3e 3 dblRetOps stJ mL []
    feDbl_dec.2.2.2.2.2.2.2.2.2.1 hldJ hntJ hnpJ rfl
    (by
      dsimp only [stJ, dblRetOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero, h10L]
      exact ⟨trivial, hDst7, trivial, trivial⟩)
  dsimp only [stJ, dblRetOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hRetBlk
  refine hRetBlk.bind fun sE mE ⟨hsE, hmE, hldE, hntE, hnpE⟩ => ?_
  have hBack : dst + BitVec.ofNat 32 (4 * 7) + (-28 : Int64).toBitVec.setWidth 32 = dst := by
    rw [BitVec.add_assoc]
    simp
  dsimp only [st4] at h10L
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero, h10L,
    hBack] at hsE hmE
  subst hsE
  subst hmE
  have hpc44 : (0x3e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x44#32 := by decide
  have hRet := coreIoExec_ret c2F 0x44 _ _ feDbl_dec.2.2.2.2.2.2.2.2.2.2.1 hldE hntE hnpE hpc44
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, hntF, hnpF⟩ => ?_
  subst hsF
  subst hmF
  have hOutM : mL.writeWord ((dst + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) (sL.regs.X15 +
    sL.regs.X5) =
      writeWords im0 dst (pfDbl8 [a0, a1, a2, a3, a4, a5, a6, a7]) := by
    rw [hmL, h15L, h5L]
    dsimp only [st4]
    have hstep := im_writeWords_step im0 dst
      (pfDblChain [a0, a1, a2, a3, a4, a5, a6] cin0).1
      (hi7 + (pfDblChain [a0, a1, a2, a3, a4, a5, a6] cin0).2)
    have hlen7 : (pfDblChain [a0, a1, a2, a3, a4, a5, a6] cin0).1.length = 7 := by
      simp [pfDblChain]
    rw [hlen7, pfDblChain_eq_pfDbl8 _ _ _ _ _ _ _ _ _ _ hcin0 hhi7] at hstep
    exact hstep
  have hDblMod := pfDbl8_mod (a := [a0, a1, a2, a3, a4, a5, a6, a7]) rfl
  have hReadOut : readWords (writeWords im0 dst
      (pfDbl8 [a0, a1, a2, a3, a4, a5, a6, a7])) dst 8 =
      pfDbl8 [a0, a1, a2, a3, a4, a5, a6, a7] := by
    have := readWords_writeWords_same im0 dst
      (pfDbl8 [a0, a1, a2, a3, a4, a5, a6, a7]) hDst.2.1 (by
        rw [hDblMod.1]
        exact hDst.2.2)
    simpa [hDblMod.1] using this
  dsimp only
  rw [hOutM] at hldF ⊢
  exact ⟨rfl, hldF, hntF, hnpF, by rw [h1L], h1L, h2L, h3L, h4L, h6L, h7L, rfl, h12L, h26L, h27L,
    hReadOut, (by
      rw [hReadOut]
      exact hDblMod.2)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
