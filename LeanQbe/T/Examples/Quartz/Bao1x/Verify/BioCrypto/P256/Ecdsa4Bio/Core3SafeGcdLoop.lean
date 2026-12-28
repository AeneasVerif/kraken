/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core3SafeGcdIo
import Kraken.RISCV.Regs

/-!
# Core 3 SafeGCD `fg_worker` Round & Final-Round Waves (`Ecdsa4Bio.Core3SafeGcdLoop`)

Completes `fg_worker` (`0x08a8 .. 0x095c`) by proving:
1. `fgWorkerRound_io`: one full non-last round (`2 ≤ st.rem ≤ 20`), from `h=1116` back to `h=1116`,
   exact `fgRoundStep` transition, constant PC trace `fgRoundPcs st.mode (st.rem - 1)`.
2. `fgWorkerLast_io`: the final round (`st.rem = 1`), from `h=1116` through `.Lfgw_last` + `mv x17,
a5` + `ret`,
   exact `fgLastStep` transition, constant PC trace `fgLastPcs st.mode`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_lp {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem wordsAt_split_take_drop (addr : BitVec 32) (n : Nat) (ws : List (BitVec 32))
    (hle : n ≤ ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    WordsAt addr ws = WordsAt addr (ws.take n) ⋆
      WordsAt (addr + BitVec.ofNat 32 (4 * n)) (ws.drop n) := by
  have h1 : ws = ws.take n ++ ws.drop n := (List.take_append_drop n ws).symm
  have hlen : (ws.take n).length = n := by rw [List.length_take]; omega
  calc WordsAt addr ws = WordsAt addr (ws.take n ++ ws.drop n) := congrArg (WordsAt addr) h1
    _ = WordsAt addr (ws.take n) ⋆
      WordsAt (addr + BitVec.ofNat 32 (4 * (ws.take n).length)) (ws.drop n) :=
      wordsAt_append addr (ws.take n) (ws.drop n)
        (by simp only [List.length_take, List.length_drop]; omega)
    _ = WordsAt addr (ws.take n) ⋆ WordsAt (addr + BitVec.ofNat 32 (4 * n)) (ws.drop n) := by
      rw [hlen]

private theorem wordsAt_replacePrefix (addr : BitVec 32) (n : Nat) (pfx old : List (BitVec 32))
    (hp : pfx.length = n) (hfit : 4 * (n + old.length) ≤ 2 ^ 32) :
    WordsAt addr (replacePrefix n pfx old) =
      WordsAt addr pfx ⋆ WordsAt (addr + BitVec.ofNat 32 (4 * n)) (old.drop n) := by
  unfold replacePrefix
  rw [wordsAt_append addr pfx (old.drop n) (by simp only [hp, List.length_drop]; omega), hp]

private theorem wordsAt_cons_lp (addr w : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt addr (w :: ws) = Eq ((UInt32.ofBitVec w).At addr) ⋆ WordsAt (addr + 4#32) ws := rfl

private theorem c3_fgLoop_chks :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1144)
      [(2, ⟨.LW .a3 ⟨.sp, .int64 132⟩⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1145)
      [(2, ⟨.BNE .a3 .x0 (.int64 20)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1146) fgLimb0Pre1Body = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1149)
      [(2, ⟨.JAL .ra (.int64 (-554))⟩)] = true ∧
    checkBioInsnAt (c23TextWords 3) 1150 2 (.ADD (fifoReg 1) .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1151) fgLimb0Pre2Body = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1153)
      [(2, ⟨.JAL .ra (.int64 (-562))⟩)] = true ∧
    checkBioInsnAt (c23TextWords 3) 1154 2 (.ADD (fifoReg 1) .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1155) fgShrinkPreBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1158)
      [(4, ⟨.BGE .a3 .a4 (.int64 12)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1160) fgShrinkSmallBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1164) fgCall1PreBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1173)
      [(2, ⟨.JAL .ra (.int64 (-546))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1174) fgCall2PreBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1184)
      [(2, ⟨.JAL .ra (.int64 (-568))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1185)
      [(2, ⟨.JAL .x0 (.int64 (-138))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1186) fgLastPreBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1195)
      [(2, ⟨.JAL .ra (.int64 (-590))⟩)] = true ∧
    checkBioInsnAt (c23TextWords 3) 1196 2 (.ADD (fifoReg 1) .x0 .a5) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1197)
      [(2, ⟨.LW .ra ⟨.sp, .int64 128⟩⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1198)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel⟩

private theorem fgShrink_slt_iff {rem' : Nat} (h1 : 1 ≤ rem') (h2 : rem' ≤ 19) :
    (!((BitVec.ofNat 32 rem').slt 11#32)) = decide (11 ≤ rem') := by
  have hc : rem' = 1 ∨ rem' = 2 ∨ rem' = 3 ∨ rem' = 4 ∨ rem' = 5 ∨ rem' = 6 ∨ rem' = 7 ∨
      rem' = 8 ∨ rem' = 9 ∨ rem' = 10 ∨ rem' = 11 ∨ rem' = 12 ∨ rem' = 13 ∨ rem' = 14 ∨
      rem' = 15 ∨ rem' = 16 ∨ rem' = 17 ∨ rem' = 18 ∨ rem' = 19 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fgShrink_small_val {rem' : Nat} (h1 : 1 ≤ rem') (h2 : rem' < 11) :
    (((BitVec.ofNat 32 rem' + (1 : Int64).toBitVec.setWidth 32) >>> 1) +
      (2 : Int64).toBitVec.setWidth 32) = BitVec.ofNat 32 (fgShrinkT1 rem') := by
  match rem', h1, h2 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ | 10,
      _, _ =>
    decide

/-- **Final Round Wave (`st.rem = 1`, `0x08b8 .. 0x095c` -> `ret`):**
runs Phase A (master: `divsteps_n` + push 4w to `x17`; worker: pop 4w from `x19`),
jumps to `.Lfgw_last` (`0x0944`), runs `sg_update_fg` (`t1 = 2`, 3 limbs), pushes top sign word
`a5` to `x17`, reloads `ra` from `128(sp)`, and returns to `st.ra`. -/
theorem fgWorkerLast_io {sp : BitVec 32} {st : FgState}
    {uIn vIn qIn rIn : BitVec 32} {es1 rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1116))
    (hspAl : isAligned .W32 sp = true) (hraEven : st.ra.getLsbD 0 = false)
    (hstWf : st.wf) (hrem : st.rem = 1)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ FgFrame sp st ⋆ R)
    (hf1 : (shared₀.fifos.get 1).entries = es1)
    (hcap1 : es1.length + (if st.mode then 5 else 1) ≤ 8)
    (hpop3 : st.mode = false → (shared₀.fifos.get 3).entries = [uIn, vIn, qIn, rIn] ++ rest3) :
    let res := fgLastStep st (uIn, vIn, qIn, rIn)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fgLastPcs st.mode).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' res.2.1 (fgLastPcs st.mode)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (st.ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ FgFrame sp res.1 ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .ra = st.ra ∧
      (shared'.fifos.get 1).entries =
        (if st.mode then es1 ++ [res.1.u, res.1.v, res.1.q, res.1.r, res.2.2] else es1 ++
          [res.2.2]) ∧
      (st.mode = false → (shared'.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → (st.mode = true ∨ f ≠ 3) → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro res
  have ⟨hA9, hG9, hB9⟩ := hstWf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cLastPre, cJalSg, cPushA5, cLwRa, cRet⟩ :=
    c3_fgLoop_chks
  -- 1. Phase A -> lands at 2 * 1186 (.Lfgw_last)
  have hPhaseA :=
    fgWorkerPhaseA_io hrel₀ hlocal₀ hpc₀ hspAl hstWf (by omega) (by omega) hsp hmem hf1
      (fun hm => by rw [hm] at hcap1; simp only [↓reduceIte] at hcap1; omega) hpop3
  dsimp only [res, fgLastStep] at hPhaseA ⊢
  generalize divstepsNSwar st.delta (st.fBuf.headD 0#32) (st.bufG.headD 0#32) = ds at hPhaseA ⊢
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, _, _, hf1_1, hf3_1, hev1, hfl1, hdom1,
    hoff1⟩ := hPhaseA
  have hpc1' : ks1.pc = pcAt 0#32 (2 * 1186) := by
    rw [hpc1, hrem, show ((1 == 1) : Bool) = true from rfl, ite_eq_left rfl]
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  let d' := if st.mode then ds.1 else st.delta
  let u' := if st.mode then ds.2.1 else uIn
  let v' := if st.mode then ds.2.2.1 else vIn
  let q' := if st.mode then ds.2.2.2.1 else qIn
  let r' := if st.mode then ds.2.2.2.2 else rIn
  let dsRa' := if st.mode then BitVec.ofNat 32 (2 * 1124) else st.dsRa
  let stA : FgState :=
    { st with u := u', v := v', q := q', r := r', rem := st.rem - 1, delta := d', dsRa := dsRa' }
  have hdm1u : ks1.data.dmem =⋆ WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆
      WordsAt (sp + 72#32) st.bufB ⋆
      Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R := by
    exact hdm1
  let dstPtr := (st.pingWord ^^^ 72#32) + sp
  let fPtr := st.pingWord + sp
  -- 2. Setup call to sg_update_fg (1186..1195)
  obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, ha0_2, ha1_2, ha2_2, hs0_2, hs1_2, ht1_2, hsp2⟩, _,
    hoff2⟩ :=
    step_pureSL hR1 hloc1 hpc1' cLastPre (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1195) ∧ ms.data.dmem = ks1.data.dmem ∧
      ms.data.regs.get .a0 = dstPtr ∧ ms.data.regs.get .a1 = fPtr ∧
      ms.data.regs.get .a2 = sp + 36#32 ∧ ms.data.regs.get .s0 = u' ∧
      ms.data.regs.get .s1 = v' ∧ ms.data.regs.get .t1 = 2#32 ∧ ms.data.regs.get .sp = sp) (by
      unfold fgLastPreBody
      refine sl_lw (v := st.pingWord)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by rw [hsp1]; exact (congrFun (by ac_rfl) _).mp hdm1u)
        (by rw [hsp1]; exact isAligned_w32_add hspAl 140 (by decide)) fun q1 hq1 => ?_
      refine sl_xori (v := st.pingWord ^^^ 72#32) (by rw [hq1]; rget_simp; rfl) fun q2 hq2 => ?_
      refine sl_add (v := dstPtr) (by rw [hq2, hq1]; rget_simp; rw [hsp1]) fun q3 hq3 => ?_
      refine sl_add (v := fPtr) (by rw [hq3, hq2, hq1]; rget_simp; rw [hsp1]) fun q4 hq4 => ?_
      refine sl_addi (v := sp + 36#32)
        (by rw [hq4, hq3, hq2, hq1]; rget_simp; rw [hsp1]; rfl) fun q5 hq5 => ?_
      refine sl_lw (v := u')
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆ Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by
          rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hsp1]; exact (congrFun
            (by ac_rfl) _).mp hdm1u)
        (by
          rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hsp1]; exact isAligned_w32_add hspAl 108
            (by decide)) fun q6 hq6 => ?_
      refine sl_lw (v := v')
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by
          rw [hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hsp1]; exact (congrFun
            (by ac_rfl) _).mp hdm1u)
        (by
          rw [hq6, hq5, hq4, hq3, hq2,
            hq1]; rget_simp; rw [hsp1]; exact isAligned_w32_add hspAl 112
            (by decide)) fun q7 hq7 => ?_
      refine sl_addi (v := 2#32)
        (by rw [hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; rfl) fun q8 hq8 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_lp rfl, rfl,
        by rw [hq8, hq7, hq6, hq5, hq4, hq3]; rget_simp,
        by rw [hq8, hq7, hq6, hq5, hq4]; rget_simp,
        by rw [hq8, hq7, hq6, hq5]; rget_simp,
        by rw [hq8, hq7, hq6]; rget_simp,
        by rw [hq8, hq7]; rget_simp,
        by rw [hq8]; rget_simp,
        by rw [hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; exact hsp1⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm2])
  -- 3. JAL ra, sg_update_fg (1195 -> 900, returns to 1196)
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hr3, hdm3, _, hoff3⟩ :=
    step_pureJal hR2 hloc2 hpc2 cJalSg (tgtOff := 2 * 900) (by decide) (by decide)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hloc1
    (by intro a; rw [hdm3, hdm2])
  have hDstAl : isAligned .W32 dstPtr = true := by
    cases hping : st.ping <;> simp only [dstPtr, FgState.pingWord, hping, Bool.false_eq_true,
      ↓reduceIte]
    · rw [show (0#32 ^^^ 72#32 : BitVec 32) = 72#32 from rfl,
        BitVec.add_comm]; exact isAligned_w32_add hspAl 72 (by decide)
    · rw [show (72#32 ^^^ 72#32 : BitVec 32) = 0#32 from rfl, BitVec.zero_add]; exact hspAl
  have hFAl : isAligned .W32 fPtr = true := by
    cases hping : st.ping <;> simp only [fPtr, FgState.pingWord, hping, Bool.false_eq_true,
      ↓reduceIte]
    · rw [BitVec.zero_add]; exact hspAl
    · rw [BitVec.add_comm]; exact isAligned_w32_add hspAl 72 (by decide)
  -- Split 3-limb slices out of FgFrame sp stA
  let sgRes := sgUpdateFgWords u' v' (st.fBuf.take 3) (st.bufG.take 3)
  let bufA' := if st.ping then replacePrefix 3 sgRes.1 st.bufA else st.bufA
  let bufB' := if st.ping then st.bufB else replacePrefix 3 sgRes.1 st.bufB
  let stFin : FgState := { stA with bufA := bufA', bufB := bufB' }
  have hSplit3 : ∃ R3,
      (ks3.data.dmem =⋆ (WordsAt dstPtr (st.fNextBuf.take 3) ⋆ WordsAt fPtr (st.fBuf.take 3) ⋆
        WordsAt (sp + 36#32) (st.bufG.take 3)) ⋆ R3) ∧
      (∀ dm, (dm =⋆ (WordsAt dstPtr sgRes.1 ⋆ WordsAt fPtr (st.fBuf.take 3) ⋆
          WordsAt (sp + 36#32) (st.bufG.take 3)) ⋆ R3) →
        (dm =⋆ FgFrame sp stFin ⋆ R)) := by
    have hSgLen : sgRes.1.length = 3 :=
      (sgUpdateFgWords_len u' v' (st.fBuf.take 3) (st.bufG.take 3)
        (by intro h; cases hping : st.ping <;> simp [FgState.fBuf, hping] at h
            · rw [h] at hA9; simp at hA9
            · rw [h] at hB9; simp at hB9)
        (by cases hping : st.ping <;> simp [FgState.fBuf, hping, hA9, hG9, hB9])).trans
        (by cases hping : st.ping <;> simp [FgState.fBuf, hping, hA9, hB9])
    let Rrest :=
      Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R
    cases hping : st.ping
    · have hdst : dstPtr = sp + 72#32 := by
        simp only [dstPtr, FgState.pingWord, hping, Bool.false_eq_true, ↓reduceIte,
          show (0#32 ^^^ 72#32 : BitVec 32) = 72#32 from rfl, BitVec.add_comm]
      have hf : fPtr = sp := by
        simp only [fPtr, FgState.pingWord, hping, Bool.false_eq_true,
        ↓reduceIte, BitVec.zero_add]
      refine ⟨WordsAt (sp + BitVec.ofNat 32 (4 * 3)) (st.bufA.drop 3) ⋆
        WordsAt (sp + 36#32 + BitVec.ofNat 32 (4 * 3)) (st.bufG.drop 3) ⋆
        WordsAt (sp + 72#32 + BitVec.ofNat 32 (4 * 3)) (st.bufB.drop 3) ⋆ Rrest, ?_, fun dm hdm =>
          ?_⟩
      · rw [hdm3, hdm2, hdst, hf]
        simp only [FgState.fBuf, FgState.fNextBuf, hping, Bool.false_eq_true, ↓reduceIte]
        have h := hdm1u
        rw [wordsAt_split_take_drop sp 3 st.bufA (by omega) (by omega),
            wordsAt_split_take_drop (sp + 36#32) 3 st.bufG (by omega) (by omega),
            wordsAt_split_take_drop (sp + 72#32) 3 st.bufB (by omega) (by omega)] at h
        dsimp only [Rrest]
        exact (congrFun (by ac_rfl) _).mp h
      · rw [hdst, hf] at hdm
        simp only [FgState.fBuf, hping, Bool.false_eq_true, ↓reduceIte] at hdm
        unfold FgFrame; dsimp only [stFin, stA, bufA', bufB', FgState.modeWord, FgState.pingWord]
        simp only [hping, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Rrest, FgState.modeWord, FgState.pingWord] at hdm
        simp only [hping, Bool.false_eq_true, ↓reduceIte] at hdm
        rw [wordsAt_split_take_drop sp 3 st.bufA (by omega) (by omega),
            wordsAt_split_take_drop (sp + 36#32) 3 st.bufG (by omega) (by omega),
            wordsAt_replacePrefix (sp + 72#32) 3 sgRes.1 st.bufB hSgLen (by omega)]
        exact (congrFun (by ac_rfl) _).mp hdm
    · have hdst : dstPtr = sp := by
        simp only [dstPtr, FgState.pingWord, hping, ↓reduceIte,
          show (72#32 ^^^ 72#32 : BitVec 32) = 0#32 from rfl, BitVec.zero_add]
      have hf : fPtr = sp + 72#32 := by
        simp only [fPtr, FgState.pingWord, hping, ↓reduceIte,
        BitVec.add_comm]
      refine ⟨WordsAt (sp + BitVec.ofNat 32 (4 * 3)) (st.bufA.drop 3) ⋆
        WordsAt (sp + 36#32 + BitVec.ofNat 32 (4 * 3)) (st.bufG.drop 3) ⋆
        WordsAt (sp + 72#32 + BitVec.ofNat 32 (4 * 3)) (st.bufB.drop 3) ⋆ Rrest, ?_, fun dm hdm =>
          ?_⟩
      · rw [hdm3, hdm2, hdst, hf]
        simp only [FgState.fBuf, FgState.fNextBuf, hping, ↓reduceIte]
        have h := hdm1u
        rw [wordsAt_split_take_drop sp 3 st.bufA (by omega) (by omega),
            wordsAt_split_take_drop (sp + 36#32) 3 st.bufG (by omega) (by omega),
            wordsAt_split_take_drop (sp + 72#32) 3 st.bufB (by omega) (by omega)] at h
        dsimp only [Rrest]
        exact (congrFun (by ac_rfl) _).mp h
      · rw [hdst, hf] at hdm
        simp only [FgState.fBuf, hping, ↓reduceIte] at hdm
        unfold FgFrame; dsimp only [stFin, stA, bufA', bufB', FgState.modeWord, FgState.pingWord]
        simp only [hping, ↓reduceIte]
        dsimp only [Rrest, FgState.modeWord, FgState.pingWord] at hdm
        simp only [hping, ↓reduceIte] at hdm
        rw [wordsAt_replacePrefix sp 3 sgRes.1 st.bufA hSgLen (by omega),
            wordsAt_split_take_drop (sp + 36#32) 3 st.bufG (by omega) (by omega),
            wordsAt_split_take_drop (sp + 72#32) 3 st.bufB (by omega) (by omega)]
        exact (congrFun (by ac_rfl) _).mp hdm
  obtain ⟨R3, hMem3, hJoin3⟩ := hSplit3
  have hTake3F : (st.fBuf.take 3).length = 3 := by
    cases hping : st.ping <;> simp [FgState.fBuf, hping, hstWf.1, hstWf.2.2]
  have hTake3N : (st.fNextBuf.take 3).length = 3 := by
    cases hping : st.ping <;> simp [FgState.fNextBuf, hping, hstWf.1, hstWf.2.2]
  have hTake3G : (st.bufG.take 3).length = 3 := by simp [hstWf.2.1]
  have hRaSg : (BitVec.ofNat 32 (2 * 1195) + 2#32) = BitVec.ofNat 32 (2 * 1196) := by decide
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hdm4, ha5_4, hsp4, _, _, hdom4, hoff4⟩ :=
    sgUpdateFg_io false (outPtr := dstPtr) (fPtr := fPtr) (gPtr := sp + 36#32)
      (s0 := u') (s1 := v') (sp := sp) (ra := BitVec.ofNat 32 (2 * 1196)) (x26 :=
        ks3.data.regs.get .x26)
      (f := st.fBuf.take 3) (g := st.bufG.take 3) (outOlds := st.fNextBuf.take 3) (R := R3)
      hR3 hloc3 hpc3 hDstAl hFAl (isAligned_w32_add hspAl 36 (by decide)) (by decide)
      (by omega) (by omega) (by omega) (fun h => by cases h) (fun _ => by omega)
      (by rw [hr3]; rget_simp; exact ha0_2) (by rw [hr3]; rget_simp; exact ha1_2)
      (by rw [hr3]; rget_simp; exact ha2_2) (by rw [hr3]; rget_simp; exact hs0_2)
      (by rw [hr3]; rget_simp; exact hs1_2) (by rw [hr3]; rget_simp; rw [ht1_2, hTake3F])
      (by rw [hr3]; rget_simp; exact hsp2) (by rw [hr3]; rget_simp; exact hRaSg) rfl
      (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hMem3)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hdm4' : ks4.data.dmem =⋆ FgFrame sp stFin ⋆ R :=
    hJoin3 ks4.data.dmem (by simpa only [Bool.false_eq_true, ↓reduceIte] using hdm4)
  have hloc4 := bioLocalSramDom_of_iff hloc3 hdom4
  have hpc4' : ks4.pc = pcAt 0#32 (2 * 1196) := by rw [hpc4]; decide
  -- 4. Push sign word a5 to x17 (1196)
  let es1Pre := if st.mode then es1 ++ [u', v', q', r'] else es1
  have hf4_1 : (sh4.fifos.get 1).entries = es1Pre := by
    rw [hsh4f, hsh3f, hsh2f]
    cases hm : st.mode
    · simp only [es1Pre, hm, Bool.false_eq_true, ↓reduceIte]
      rw [(hf3_1 hm).2 1 (by decide)]; exact hf1
    · simp only [es1Pre, hm, ↓reduceIte]; exact (hf1_1 hm).1
  have hcap4 : es1Pre.length < 8 := by
    cases hm : st.mode <;> simp only [es1Pre, hm, Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_cons, List.length_nil] at hcap1 ⊢ <;> omega
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hd5, hf5, hf5o, hev5, hfl5, hoff5⟩ :=
    step_pushFifo_ex (v := sgRes.2) hR4 hpc4' (Or.inl rfl) cPushA5 (by decide) ha5_4 hf4_1 hcap4
  have hdm5 : ks5.data.dmem = ks4.data.dmem := congrArg MachineData.dmem hd5
  have hr5 : ks5.data.regs = ks4.data.regs := congrArg MachineData.regs hd5
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc4 (by intro a; rw [hdm5])
  -- 5. Reload ra (1197) & ret (1198)
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, hra6, hsp6⟩, _, hoff6⟩ :=
    step_pureSL hR5 hloc5 (hpc5.trans (pcAt_eq_lp rfl)) cLwRa (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1198) ∧ ms.data.dmem = ks4.data.dmem ∧
      ms.data.regs.get .ra = st.ra ∧ ms.data.regs.get .sp = sp) (by
      refine sl_lw (v := st.ra)
        (R := WordsAt sp bufA' ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) bufB' ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by rw [hr5, hsp4, hdm5]; unfold FgFrame at hdm4'
            have hmEq : stFin.modeWord = st.modeWord := rfl
            have hpEq : stFin.pingWord = st.pingWord := rfl
            rw [hmEq, hpEq] at hdm4'
            dsimp only [stFin, stA] at hdm4'
            exact (congrFun (by ac_rfl) _).mp hdm4')
        (by rw [hr5, hsp4]; exact isAligned_w32_add hspAl 128 (by decide)) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_lp rfl, hdm5, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; rw [hr5]; exact hsp4⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hloc4 (by intro a; rw [hdm6])
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hd7, _, hoff7⟩ :=
    step_pureJr hR6 hloc6 hpc6 cRet hra6 hraEven
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6) hE7
  have h1197 : blockPcs 0#32 (2 * 1197) [(2, ⟨.LW .ra ⟨.sp,
    .int64 128⟩⟩)] = [BitVec.ofNat 32 (2 * 1197)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : ((((((fgPhaseAPcs st.mode ++ blockPcs 0#32 (2 * 1186) fgLastPreBody) ++
      [BitVec.ofNat 32 (2 * 1195)]) ++ sgUpdateFgPcs ((st.fBuf.take 3).length - 1)) ++
      [BitVec.ofNat 32 (2 * 1196)]) ++
        blockPcs 0#32 (2 * 1197) [(2, ⟨.LW .ra ⟨.sp, .int64 128⟩⟩)]) ++
      [BitVec.ofNat 32 (2 * 1198)]) = fgLastPcs st.mode := by
    rw [hTake3F, h1197]; simp only [fgLastPcs, List.append_assoc, List.cons_append, List.nil_append]
  have hoffAll : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh7 := by
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hfl1]
    have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    have f5 : sh5.filter = shared₀.filter := by rw [hfl5, f4]
    have d4 : ∀ a, a ∈ ks4.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
      by rw [hdom4 a, hdm3, hdm2, hdom1 a]
    exact bioOffDmemPreserved_trans'' (fun a => by rw [hdm6, d4 a]) (by rw [hsh6fl, f5])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, d4 a]) f5
        (bioOffDmemPreserved_trans'' d4 f4
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm3, hdm2, hdom1 a]) f3
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdom1 a]) f2
              (bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2) hoff3) hoff4) hoff5) hoff6) hoff7
  refine ⟨c7, sh7, ks7, fun clks hlen => ?_, hR7, hpc7, ?_,
    by rw [congrArg MachineData.regs hd7]; exact hsp6,
    by rw [congrArg MachineData.regs hd7]; exact hra6,
    ?_, ?_, ?_, by rw [hsh7e, hsh6e, hev5, hsh4e, hsh3e, hsh2e, hev1],
    by rw [hsh7fl, hsh6fl, hfl5, hsh4fl, hsh3fl, hsh2fl, hfl1],
    fun a => by rw [congrArg MachineData.dmem hd7, hdm6, hdom4 a, hdm3, hdm2, hdom1 a], hoffAll⟩
  · have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
    cases hm : st.mode <;>
      simpa only [hm, Bool.false_eq_true, ↓reduceIte, u', v', q', r', sgRes, List.cons_append,
        List.nil_append] using h
  · rw [congrArg MachineData.dmem hd7, hdm6]
    cases hm : st.mode <;>
      simpa only [hm, hrem, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, stFin, stA, bufA', bufB',
        sgRes, d', u', v', q', r', dsRa'] using hdm4'
  · rw [hsh7f, hsh6f, hf5]
    cases hm : st.mode <;>
      simp only [es1Pre, hm, Bool.false_eq_true, ↓reduceIte, sgRes, u', v', q', r',
        List.append_assoc, List.cons_append, List.nil_append]
  · intro hm; rw [hsh7f, hsh6f, hf5o 3 (by decide), hsh4f, hsh3f, hsh2f]; exact (hf3_1 hm).1
  · intro f hf1' h3; rw [hsh7f, hsh6f, hf5o f hf1', hsh4f, hsh3f, hsh2f]
    cases hm : st.mode
    · rcases h3 with h | hne3
      · simp [hm] at h
      · exact (hf3_1 hm).2 f hne3
    · exact (hf1_1 hm).2 f hf1'

private theorem fgWorkerRound_limb0_io {sp : BitVec 32} {st : FgState}
    {d' u' v' q' r' dsRa' : BitVec 32} {es1 rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {c1 : BioCoreState} {sh1 : BioSharedState} {ks1 : MachineState 32}
    (hR1 : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c1 sh1 ks1)
    (hloc1 : BioLocalSramDom ks1.data.dmem)
    (hpc1' : ks1.pc = pcAt 0#32 (2 * 1144))
    (hspAl : isAligned .W32 sp = true) (hstWf : st.wf)
    (hsp1 : ks1.data.regs.get .sp = sp)
    (hs0_1 : ks1.data.regs.get .s0 = u') (hs1_1 : ks1.data.regs.get .s1 = v')
    (hdm1u : ks1.data.dmem =⋆ WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆
      WordsAt (sp + 72#32) st.bufB ⋆
      Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
    (hcap1 : es1.length + (if st.mode then 4 else 2) ≤ 8)
    (hf1_1 : st.mode = true → (sh1.fifos.get 1).entries = es1 ++ [u', v', q', r'] ∧
      ∀ f : FifoId, f ≠ 1 → sh1.fifos.get f = sh1.fifos.get f)
    (hf3_1 : st.mode = false → (sh1.fifos.get 3).entries = rest3 ∧
      (sh1.fifos.get 1).entries = es1) :
    let f0 := st.fBuf.headD 0#32
    let f1 := (st.fBuf.drop 1).headD 0#32
    let g0 := st.bufG.headD 0#32
    let g1 := (st.bufG.drop 1).headD 0#32
    let ops2 : List BioIoOp :=
      if st.mode then []
      else [.fifoPush 1 (sgLimb0Word u' v' f0 f1 g0 g1),
            .fifoPush 1 (sgLimb0Word q' r' f0 f1 g0 g1)]
    let l0Pcs : List (BitVec 32) :=
      if st.mode then []
      else blockPcs 0#32 (2 * 1146) fgLimb0Pre1Body ++ [BitVec.ofNat 32 (2 * 1149)] ++ sgLimb0Pcs ++
        [BitVec.ofNat 32 (2 * 1150)] ++ blockPcs 0#32 (2 * 1151) fgLimb0Pre2Body ++
        [BitVec.ofNat 32 (2 * 1153)] ++ sgLimb0Pcs ++ [BitVec.ofNat 32 (2 * 1154)]
    let pcs := (blockPcs 0#32 (2 * 1144) [(2, ⟨.LW .a3 ⟨.sp, .int64 132⟩⟩)] ++
      [BitVec.ofNat 32 (2 * 1145)]) ++ l0Pcs
    ∃ (c4 : BioCoreState) (sh4 : BioSharedState) (ks4 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 c1 sh1 clks c4 sh4 ops2 pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c4 sh4 ks4 ∧
      ks4.pc = pcAt 0#32 (2 * 1155) ∧
      ks4.data.dmem = ks1.data.dmem ∧
      ks4.data.regs.get .sp = sp ∧
      (sh4.fifos.get 1).entries =
        (if st.mode then es1 ++ [u', v', q', r']
         else es1 ++ [sgLimb0Word u' v' f0 f1 g0 g1, sgLimb0Word q' r' f0 f1 g0 g1]) ∧
      (st.mode = false → (sh4.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → sh4.fifos.get f = sh1.fifos.get f) ∧
      sh4.eventBits = sh1.eventBits ∧
      sh4.filter = sh1.filter ∧
      bioOffDmemPreserved 3 ks1.data.dmem sh1 sh4 := by
  intro f0 f1 g0 g1 ops2 l0Pcs pcs
  have ⟨hA9, hG9, hB9⟩ := hstWf
  obtain ⟨cLwM, cBneM, cL0Pre1, cJalL0a, cPushL0a, cL0Pre2, cJalL0b, cPushL0b, _⟩ := c3_fgLoop_chks
  -- 2. Check mode (1144..1145) + worker 2× sg_limb0 (1146..1154) -> arrive at 1155
  obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, ha3_2, hsp2, hs0_2, hs1_2⟩, _, hoff2⟩ :=
    step_pureSL hR1 hloc1 hpc1' cLwM (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1145) ∧ ms.data.dmem = ks1.data.dmem ∧
      ms.data.regs.get .a3 = st.modeWord ∧ ms.data.regs.get .sp = sp ∧
      ms.data.regs.get .s0 = u' ∧ ms.data.regs.get .s1 = v') (by
      refine sl_lw (v := st.modeWord)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
            Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by rw [hsp1]; exact (congrFun (by ac_rfl) _).mp hdm1u)
        (by rw [hsp1]; exact isAligned_w32_add hspAl 132 (by decide)) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_lp rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp1, by rw [hq1]; rget_simp; exact hs0_1,
        by rw [hq1]; rget_simp; exact hs1_1⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm2])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
    step_pureBne hR2 hloc2 hpc2 cBneM (tgtOff := 2 * 1155) (by decide) (by decide)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hr3 : ks3.data.regs = ks2.data.regs := congrArg MachineData.regs hd3
  have hdm3 : ks3.data.dmem = ks1.data.dmem := (congrArg MachineData.dmem hd3).trans hdm2
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm3])
  let fPtr := st.pingWord + sp
  have hFAl : isAligned .W32 fPtr = true := by
    cases hping : st.ping <;> simp only [fPtr, FgState.pingWord, hping, Bool.false_eq_true,
      ↓reduceIte]
    · rw [BitVec.zero_add]; exact hspAl
    · rw [BitVec.add_comm]; exact isAligned_w32_add hspAl 72 (by decide)
  have hL0 : ∃ c4 sh4 ks4,
      (∀ clks : List (BitVec 30), clks.length = l0Pcs.length →
        CoreIoExec 3 c3 sh3 clks c4 sh4 ops2 l0Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c4 sh4 ks4 ∧
      ks4.pc = pcAt 0#32 (2 * 1155) ∧
      ks4.data.dmem = ks1.data.dmem ∧
      ks4.data.regs.get .sp = sp ∧
      (sh4.fifos.get 1).entries =
        (if st.mode then es1 ++ [u', v', q', r']
         else es1 ++ [sgLimb0Word u' v' f0 f1 g0 g1, sgLimb0Word q' r' f0 f1 g0 g1]) ∧
      (st.mode = false → (sh4.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → sh4.fifos.get f = sh1.fifos.get f) ∧
      sh4.eventBits = sh1.eventBits ∧
      sh4.filter = sh1.filter ∧
      bioOffDmemPreserved 3 ks3.data.dmem sh3 sh4 := by
    cases hm : st.mode
    · -- WORKER mode (`mode = false`): 2× sg_limb0 + 2× push x17
      have hpc3' : ks3.pc = pcAt 0#32 (2 * 1146) := by
        have hm0 : st.modeWord = 0#32 := by simp [FgState.modeWord, hm]
        rewrite [hpc3, ha3_2, hm0, RegFile.get_x0,
          show ((0#32 : BitVec 32) != 0#32) = false from rfl, ite_eq_right Bool.false_ne_true]
        exact pcAt_eq_lp rfl
      have hMemL0 : ∃ Rl0, ks1.data.dmem =⋆
          Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ Eq ((UInt32.ofBitVec f1).At (fPtr + 4#32)) ⋆
          Eq ((UInt32.ofBitVec g0).At (sp + 36#32)) ⋆
            Eq ((UInt32.ofBitVec g1).At (sp + 36#32 + 4#32)) ⋆ Rl0 := by
        cases hA : st.bufA with
        | nil => rw [hA] at hA9; simp at hA9
        | cons a0 aR =>
          cases aR with
          | nil => rw [hA] at hA9; simp at hA9
          | cons a1 aR2 =>
            cases hG : st.bufG with
            | nil => rw [hG] at hG9; simp at hG9
            | cons g0' gR =>
              cases gR with
              | nil => rw [hG] at hG9; simp at hG9
              | cons g1' gR2 =>
                cases hB : st.bufB with
                | nil => rw [hB] at hB9; simp at hB9
                | cons b0 bR =>
                  cases bR with
                  | nil => rw [hB] at hB9; simp at hB9
                  | cons b1 bR2 =>
                    cases hping : st.ping
                    · refine ⟨WordsAt (sp + 4#32 + 4#32) aR2 ⋆
                        WordsAt (sp + 36#32 + 4#32 + 4#32) gR2 ⋆
                        WordsAt (sp + 72#32) (b0 :: b1 :: bR2) ⋆
                        Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆
                          Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
                        Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆
                          Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
                        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
                        Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
                          Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
                        Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
                          Eq ((UInt32.ofBitVec 0#32).At (sp + 140#32)) ⋆
                        Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R, ?_⟩
                      have h := hdm1u
                      simp only [f0, f1, g0, g1, fPtr, FgState.fBuf, FgState.pingWord, hping, hA,
                        hG, hB,
                        Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, List.drop,
                          List.headD] at h ⊢
                      rw [wordsAt_cons_lp sp, wordsAt_cons_lp (sp + 4#32),
                          wordsAt_cons_lp (sp + 36#32), wordsAt_cons_lp (sp + 36#32 + 4#32)] at h
                      exact (congrFun (by ac_rfl) _).mp h
                    · refine ⟨WordsAt sp (a0 :: a1 :: aR2) ⋆
                        WordsAt (sp + 36#32 + 4#32 + 4#32) gR2 ⋆
                        WordsAt (sp + 72#32 + 4#32 + 4#32) bR2 ⋆
                        Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆
                          Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
                        Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆
                          Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
                        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
                        Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
                          Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
                        Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
                          Eq ((UInt32.ofBitVec 72#32).At (sp + 140#32)) ⋆
                        Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R, ?_⟩
                      have h := hdm1u
                      simp only [f0, f1, g0, g1, fPtr, FgState.fBuf, FgState.pingWord, hping, hA,
                        hG, hB,
                        ↓reduceIte, List.drop, List.headD] at h ⊢
                      rw [wordsAt_cons_lp (sp + 72#32), wordsAt_cons_lp (sp + 72#32 + 4#32),
                          wordsAt_cons_lp (sp + 36#32), wordsAt_cons_lp (sp + 36#32 + 4#32)] at h
                      rw [BitVec.add_comm 72#32 sp]; exact (congrFun (by ac_rfl) _).mp h
      obtain ⟨Rl0, hMl0⟩ := hMemL0
      obtain ⟨c3a, sh3a, ks3a, hE3a, hR3a, ⟨hpc3a, hdm3a, ha1_3a, ha2_3a, hs0_3a, hs1_3a, hsp3a⟩,
        _, hoff3a⟩ :=
        step_pureSL hR3 hloc3 hpc3' cL0Pre1 (P := fun ms =>
          ms.pc = pcAt 0#32 (2 * 1149) ∧ ms.data.dmem = ks1.data.dmem ∧
          ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = sp + 36#32 ∧
          ms.data.regs.get .s0 = u' ∧ ms.data.regs.get .s1 = v' ∧ ms.data.regs.get .sp = sp) (by
          unfold fgLimb0Pre1Body
          refine sl_lw (v := st.pingWord)
            (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
              Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆
                Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
              Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆
                Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
              Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
              Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
                Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
              Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
                Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
            (by rw [hr3, hsp2, hdm3]; exact (congrFun (by ac_rfl) _).mp hdm1u)
            (by rw [hr3, hsp2]; exact isAligned_w32_add hspAl 140 (by decide)) fun q1 hq1 => ?_
          refine sl_add (v := fPtr) (by rw [hq1]; rget_simp; rw [hr3, hsp2]) fun q2 hq2 => ?_
          refine sl_addi (v := sp + 36#32)
            (by rw [hq2, hq1]; rget_simp; rw [hr3, hsp2]; rfl) fun q3 hq3 => ?_
          refine execStraightLineCT_nil ⟨⟨pcAt_eq_lp rfl, hdm3,
            by rw [hq3, hq2]; rget_simp, by rw [hq3]; rget_simp,
            by rw [hq3, hq2, hq1]; rget_simp; rw [hr3]; exact hs0_2,
            by rw [hq3, hq2, hq1]; rget_simp; rw [hr3]; exact hs1_2,
            by rw [hq3, hq2, hq1]; rget_simp; rw [hr3]; exact hsp2⟩, ?_⟩
          repeat rw [fetchPcsOfLeak_append]
          simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
      have ⟨hsh3af, hsh3ae, hsh3afl⟩ := coreIoExec_comm_nil hE3a
      have hloc3a : BioLocalSramDom ks3a.data.dmem := bioLocalSramDom_of_iff hloc1
        (by intro a; rw [hdm3a])
      obtain ⟨c3b, sh3b, ks3b, hE3b, hR3b, hpc3b, hr3b, hdm3b, _, hoff3b⟩ :=
        step_pureJal hR3a hloc3a hpc3a cJalL0a (tgtOff := 2 * 872) (by decide) (by decide)
      have ⟨hsh3bf, hsh3be, hsh3bfl⟩ := coreIoExec_comm_nil hE3b
      have hloc3b : BioLocalSramDom ks3b.data.dmem := bioLocalSramDom_of_iff hloc1
        (by intro a; rw [hdm3b, hdm3a])
      obtain ⟨c3c, sh3c, ks3c, hE3c, hR3c, hpc3c, hdm3c, ha3_3c, ha1_3c, ha2_3c, _, _, hsp3c, _,
        hoff3c⟩ :=
        sgLimb0_io (fPtr := fPtr) (gPtr := sp + 36#32) (s0 := u') (s1 := v') (sp := sp)
          (ra := BitVec.ofNat 32 (2 * 1150)) (R := Rl0)
          hR3b hloc3b hpc3b hFAl (isAligned_w32_add hspAl 36 (by decide)) (by decide)
          (by rw [hr3b]; rget_simp; exact ha1_3a) (by rw [hr3b]; rget_simp; exact ha2_3a)
          (by rw [hr3b]; rget_simp; exact hs0_3a) (by rw [hr3b]; rget_simp; exact hs1_3a)
          (by rw [hr3b]; rget_simp; exact hsp3a) (by rw [hr3b]; rget_simp; rfl)
          (by rw [hdm3b, hdm3a]; exact hMl0)
      have ⟨hsh3cf, hsh3ce, hsh3cfl⟩ := coreIoExec_comm_nil hE3c
      have hf3c_1 : (sh3c.fifos.get 1).entries = es1 := by
        rw [hsh3cf, hsh3bf, hsh3af, hsh3f, hsh2f]; exact (hf3_1 hm).2
      have hcapW : es1.length + 2 ≤ 8 := by
        rw [hm] at hcap1; simp only [Bool.false_eq_true,
        ↓reduceIte] at hcap1; exact hcap1
      obtain ⟨c3d, sh3d, ks3d, hE3d, hR3d, hpc3d, hd3d, hf3d, hf3do, hev3d, hfl3d, hoff3d⟩ :=
        step_pushFifo_ex (v := sgLimb0Word u' v' f0 f1 g0 g1) hR3c (by rw [hpc3c]; decide)
          (Or.inl rfl) cPushL0a (by decide) ha3_3c hf3c_1 (by omega)
      have hdm3d : ks3d.data.dmem = ks1.data.dmem :=
        (congrArg MachineData.dmem hd3d).trans (hdm3c.trans (hdm3b.trans hdm3a))
      have hr3d : ks3d.data.regs = ks3c.data.regs := congrArg MachineData.regs hd3d
      have hloc3d : BioLocalSramDom ks3d.data.dmem := bioLocalSramDom_of_iff hloc1
        (by intro a; rw [hdm3d])
      obtain ⟨c3e, sh3e, ks3e, hE3e, hR3e, ⟨hpc3e, hdm3e, ha1_3e, ha2_3e, hs0_3e, hs1_3e, hsp3e⟩,
        _, hoff3e⟩ :=
        step_pureSL hR3d hloc3d (hpc3d.trans (pcAt_eq_lp rfl)) cL0Pre2 (P := fun ms =>
          ms.pc = pcAt 0#32 (2 * 1153) ∧ ms.data.dmem = ks1.data.dmem ∧
          ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = sp + 36#32 ∧
          ms.data.regs.get .s0 = q' ∧ ms.data.regs.get .s1 = r' ∧ ms.data.regs.get .sp = sp) (by
          unfold fgLimb0Pre2Body
          refine sl_lw (v := q')
            (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
              Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆
                Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
              Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
              Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
              Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
                Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
              Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
                Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
              Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
            (by rw [hr3d, hsp3c, hdm3d]; exact (congrFun (by ac_rfl) _).mp hdm1u)
            (by rw [hr3d, hsp3c]; exact isAligned_w32_add hspAl 116 (by decide)) fun q1 hq1 => ?_
          refine sl_lw (v := r')
            (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
              Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆
                Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
              Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆
              Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
              Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
                Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
              Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
                Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
              Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
            (by
              rw [hq1]; rget_simp; rw [hr3d, hsp3c, hdm3d]; exact (congrFun (by ac_rfl) _).mp hdm1u)
            (by
              rw [hq1]; rget_simp; rw [hr3d, hsp3c]; exact isAligned_w32_add hspAl 120
                (by decide)) fun q2 hq2 => ?_
          refine execStraightLineCT_nil ⟨⟨pcAt_eq_lp rfl, hdm3d,
            by rw [hq2, hq1]; rget_simp; rw [hr3d]; exact ha1_3c,
            by rw [hq2, hq1]; rget_simp; rw [hr3d]; exact ha2_3c,
            by rw [hq2, hq1]; rget_simp, by rw [hq2]; rget_simp,
            by rw [hq2, hq1]; rget_simp; rw [hr3d]; exact hsp3c⟩, ?_⟩
          repeat rw [fetchPcsOfLeak_append]
          simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
      have ⟨hsh3ef, hsh3ee, hsh3efl⟩ := coreIoExec_comm_nil hE3e
      have hloc3e : BioLocalSramDom ks3e.data.dmem := bioLocalSramDom_of_iff hloc1
        (by intro a; rw [hdm3e])
      obtain ⟨c3f, sh3f, ks3f, hE3f, hR3f, hpc3f, hr3f, hdm3f, _, hoff3f⟩ :=
        step_pureJal hR3e hloc3e hpc3e cJalL0b (tgtOff := 2 * 872) (by decide) (by decide)
      have ⟨hsh3ff, hsh3fe, hsh3ffl⟩ := coreIoExec_comm_nil hE3f
      have hloc3f : BioLocalSramDom ks3f.data.dmem := bioLocalSramDom_of_iff hloc1
        (by intro a; rw [hdm3f, hdm3e])
      obtain ⟨c3g, sh3g, ks3g, hE3g, hR3g, hpc3g, hdm3g, ha3_3g, _, _, _, _, hsp3g, _, hoff3g⟩ :=
        sgLimb0_io (fPtr := fPtr) (gPtr := sp + 36#32) (s0 := q') (s1 := r') (sp := sp)
          (ra := BitVec.ofNat 32 (2 * 1154)) (R := Rl0)
          hR3f hloc3f hpc3f hFAl (isAligned_w32_add hspAl 36 (by decide)) (by decide)
          (by rw [hr3f]; rget_simp; exact ha1_3e) (by rw [hr3f]; rget_simp; exact ha2_3e)
          (by rw [hr3f]; rget_simp; exact hs0_3e) (by rw [hr3f]; rget_simp; exact hs1_3e)
          (by rw [hr3f]; rget_simp; exact hsp3e) (by rw [hr3f]; rget_simp; rfl)
          (by rw [hdm3f, hdm3e]; exact hMl0)
      have ⟨hsh3gf, hsh3ge, hsh3gfl⟩ := coreIoExec_comm_nil hE3g
      obtain ⟨c3h, sh3h, ks3h, hE3h, hR3h, hpc3h, hd3h, hf3h, hf3ho, hev3h, hfl3h, hoff3h⟩ :=
        step_pushFifo_ex (v := sgLimb0Word q' r' f0 f1 g0 g1)
          (es := es1 ++ [sgLimb0Word u' v' f0 f1 g0 g1]) hR3g (by rw [hpc3g]; decide)
          (Or.inl rfl) cPushL0b (by decide) ha3_3g
          (by rw [hsh3gf, hsh3ff, hsh3ef]; exact hf3d)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      have hEl0 :=
        coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
        (coreIoExec_chain_nilL (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE3a hE3b) hE3c) hE3d)
        hE3e) hE3f) hE3g) hE3h
      have hPl0 : (((((((blockPcs 0#32 (2 * 1146) fgLimb0Pre1Body ++
        [BitVec.ofNat 32 (2 * 1149)]) ++
          sgLimb0Pcs) ++ [BitVec.ofNat 32 (2 * 1150)]) ++
            blockPcs 0#32 (2 * 1151) fgLimb0Pre2Body) ++
          [BitVec.ofNat 32 (2 * 1153)]) ++ sgLimb0Pcs) ++ [BitVec.ofNat 32 (2 * 1154)]) = l0Pcs :=
            by
        simp only [l0Pcs, hm, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      have hoffL0 : bioOffDmemPreserved 3 ks3.data.dmem sh3 sh3h := by
        have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
            (hd : dm₁ = ks3.data.dmem) (hf : sh₁.filter = sh3.filter)
            (h1 : bioOffDmemPreserved 3 ks3.data.dmem sh3 sh₁)
            (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) =>
            bioOffDmemPreserved_trans'' (by intro a; rw [hd]) hf h1 h2
        have fb : sh3b.filter = sh3.filter := by rw [hsh3bfl, hsh3afl]
        have fc : sh3c.filter = sh3.filter := by rw [hsh3cfl, fb]
        have fd : sh3d.filter = sh3.filter := by rw [hfl3d, fc]
        have fe : sh3e.filter = sh3.filter := by rw [hsh3efl, fd]
        have ff : sh3f.filter = sh3.filter := by rw [hsh3ffl, fe]
        exact htr (by rw [hdm3g, hdm3f, hdm3e, hdm3]) (by rw [hsh3gfl, ff])
          (htr (by rw [hdm3f, hdm3e, hdm3]) ff
            (htr (by rw [hdm3e, hdm3]) fe
              (htr (by rw [hdm3d, hdm3]) fd
                (htr (by rw [hdm3c, hdm3b, hdm3a, hdm3]) fc
                  (htr (by rw [hdm3b, hdm3a, hdm3]) fb
                    (htr (by rw [hdm3a,
                              hdm3]) hsh3afl hoff3a hoff3b) hoff3c) hoff3d) hoff3e) hoff3f) hoff3g)
                      hoff3h
      refine ⟨c3h, sh3h, ks3h, fun clks hlen => ?_, hR3h, hpc3h.trans (pcAt_eq_lp rfl),
        by rw [congrArg MachineData.dmem hd3h, hdm3g, hdm3f, hdm3e],
        by rw [congrArg MachineData.regs hd3h]; exact hsp3g,
        by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hf3h, List.append_assoc]; rfl,
        fun _ => by
          rw [hf3ho 3 (by decide), hsh3gf, hsh3ff, hsh3ef, hf3do 3 (by decide),
            hsh3cf, hsh3bf, hsh3af, hsh3f, hsh2f]
          exact (hf3_1 hm).1,
        fun f hf1' => by
          rw [hf3ho f hf1', hsh3gf, hsh3ff, hsh3ef, hf3do f hf1', hsh3cf, hsh3bf, hsh3af, hsh3f,
            hsh2f],
        by rw [hev3h, hsh3ge, hsh3fe, hsh3ee, hev3d, hsh3ce, hsh3be, hsh3ae, hsh3e, hsh2e],
        by rw [hfl3h, hsh3gfl, hsh3ffl, hsh3efl, hfl3d, hsh3cfl, hsh3bfl, hsh3afl, hsh3fl, hsh2fl],
            hoffL0⟩
      have h := coreIoExec_castPcs (hEl0 clks (by rw [hPl0]; exact hlen)) hPl0
      simpa only [ops2, hm, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append] using h
    · -- MASTER mode (`mode = true`): BNE taken directly to 2 * 1155
      have hpc3' : ks3.pc = pcAt 0#32 (2 * 1155) := by
        have hm1 : st.modeWord = 1#32 := by simp [FgState.modeWord, hm]
        rw [hpc3, ha3_2, hm1, RegFile.get_x0,
          show ((1#32 : BitVec 32) != 0#32) = true from rfl, ite_eq_left rfl]
      exact ⟨c3, sh3, ks3, fun clks hlen => by
          simp only [l0Pcs, hm, ↓reduceIte, List.length_nil] at hlen
          cases clks with
          | nil => simpa only [ops2, l0Pcs, hm, ↓reduceIte] using CoreIoExec.refl 3 c3 sh3
          | cons _ _ => simp at hlen,
        hR3, hpc3', hdm3, by rw [hr3]; exact hsp2,
        by simp only [↓reduceIte]; rw [hsh3f, hsh2f]; exact (hf1_1 hm).1,
        fun hf => absurd hf (by simp),
        fun f _ => by rw [hsh3f, hsh2f],
        by rw [hsh3e, hsh2e], by rw [hsh3fl, hsh2fl],
        ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  obtain ⟨c4, sh4, ks4, hEL0, hR4, hpc4, hdm4, hsp4, hf4_1, hf4_3, hf4_o, hev4, hfl4, hoff4⟩ := hL0
  have hoff14 : bioOffDmemPreserved 3 ks1.data.dmem sh1 sh4 :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm3]) (by rw [hsh3fl, hsh2fl])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2]) hsh2fl hoff2 hoff3) hoff4
  exact ⟨c4, sh4, ks4, coreIoExec_chain_nilL (coreIoExec_chain_nilR hE2 hE3) hEL0,
    hR4, hpc4, hdm4, hsp4, hf4_1, hf4_3, hf4_o, hev4, hfl4, hoff14⟩

private theorem fgWorkerRound_shrink_io {sp : BitVec 32} {st : FgState}
    {d' u' v' q' r' dsRa' : BitVec 32} {R : Mem 32 → Prop}
    {c4 : BioCoreState} {sh4 : BioSharedState} {ks4 : MachineState 32}
    (hR4 : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c4 sh4 ks4)
    (hloc4 : BioLocalSramDom ks4.data.dmem)
    (hpc4 : ks4.pc = pcAt 0#32 (2 * 1155))
    (hspAl : isAligned .W32 sp = true) (hrem2 : 2 ≤ st.rem) (hremLt : st.rem ≤ 20)
    (hsp4 : ks4.data.regs.get .sp = sp)
    (hdm1u : ks4.data.dmem =⋆ WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆
      WordsAt (sp + 72#32) st.bufB ⋆
      Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R) :
    let rem' := st.rem - 1
    let t1 := fgShrinkT1 rem'
    let shTailPcs := if 11 ≤ rem' then [] else blockPcs 0#32 (2 * 1160) fgShrinkSmallBody
    let pcs :=
      (blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [BitVec.ofNat 32 (2 * 1158)]) ++ shTailPcs
    ∃ (c7 : BioCoreState) (sh7 : BioSharedState) (ks7 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 c4 sh4 clks c7 sh7 [] pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c7 sh7 ks7 ∧
      ks7.pc = pcAt 0#32 (2 * 1164) ∧ ks7.data.dmem = ks4.data.dmem ∧
      ks7.data.regs.get .t1 = BitVec.ofNat 32 t1 ∧ ks7.data.regs.get .sp = sp ∧
      sh7.fifos = sh4.fifos ∧ sh7.eventBits = sh4.eventBits ∧ sh7.filter = sh4.filter ∧
      bioOffDmemPreserved 3 ks4.data.dmem sh4 sh7 := by
  intro rem' t1 shTailPcs pcs
  obtain ⟨_, _, _, _, _, _, _, _, cShPre, cBgeSh, cShSm, _⟩ := c3_fgLoop_chks
  have hloc1 := hloc4
  have hdm4 : ks4.data.dmem = ks4.data.dmem := rfl
  obtain ⟨c5, sh5, ks5, hE5, hR5, ⟨hpc5, hdm5, ha3_5, ht1_5, ha4_5, hsp5⟩, _, hoff5⟩ :=
    step_pureSL hR4 hloc4 hpc4 cShPre (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1158) ∧ ms.data.dmem = ks4.data.dmem ∧
      ms.data.regs.get .a3 = BitVec.ofNat 32 rem' ∧ ms.data.regs.get .t1 = 8#32 ∧
      ms.data.regs.get .a4 = 11#32 ∧ ms.data.regs.get .sp = sp) (by
      unfold fgShrinkPreBody
      refine sl_lw (v := BitVec.ofNat 32 rem')
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by rw [hsp4, hdm4]; exact (congrFun (by ac_rfl) _).mp hdm1u)
        (by rw [hsp4]; exact isAligned_w32_add hspAl 124 (by decide)) fun q1 hq1 => ?_
      refine sl_addi (v := 8#32) (by rw [hq1]; rget_simp; rfl) fun q2 hq2 => ?_
      refine sl_addi (v := 11#32) (by rw [hq2, hq1]; rget_simp; rfl) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_lp rfl, hdm4,
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact hsp4⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm5])
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, hd6, _, hoff6⟩ :=
    step_pureBge hR5 hloc5 hpc5 cBgeSh (tgtOff := 2 * 1164) (by decide) (by decide)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hr6 : ks6.data.regs = ks5.data.regs := congrArg MachineData.regs hd6
  have hdm6 : ks6.data.dmem = ks4.data.dmem := (congrArg MachineData.dmem hd6).trans hdm5
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm6])
  have hSh : ∃ c7 sh7 ks7,
      (∀ clks : List (BitVec 30), clks.length = shTailPcs.length →
        CoreIoExec 3 c6 sh6 clks c7 sh7 [] shTailPcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c7 sh7 ks7 ∧
      ks7.pc = pcAt 0#32 (2 * 1164) ∧ ks7.data.dmem = ks4.data.dmem ∧
      ks7.data.regs.get .t1 = BitVec.ofNat 32 t1 ∧ ks7.data.regs.get .sp = sp ∧
      sh7.fifos = sh6.fifos ∧ sh7.eventBits = sh6.eventBits ∧ sh7.filter = sh6.filter ∧
      bioOffDmemPreserved 3 ks6.data.dmem sh6 sh7 := by
    by_cases h11 : 11 ≤ rem'
    · have hpc6' : ks6.pc = pcAt 0#32 (2 * 1164) := by
        rw [hpc6, ha3_5, ha4_5, fgShrink_slt_iff (by omega)
          (by omega), decide_eq_true h11, ite_eq_left rfl]
      exact ⟨c6, sh6, ks6, fun clks hlen => by
          simp only [shTailPcs, h11, ↓reduceIte, List.length_nil] at hlen
          cases clks with
          | nil => simpa only [shTailPcs, h11, ↓reduceIte] using CoreIoExec.refl 3 c6 sh6
          | cons _ _ => simp at hlen,
        hR6, hpc6', hdm6, by rw [hr6, ht1_5]; simp [t1, fgShrinkT1, h11], by rw [hr6]; exact hsp5,
        rfl, rfl, rfl, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
    · have hpc6' : ks6.pc = pcAt 0#32 (2 * 1160) := by
        rewrite [hpc6, ha3_5, ha4_5, fgShrink_slt_iff (by omega) (by omega), decide_eq_false h11,
          ite_eq_right Bool.false_ne_true]
        exact pcAt_eq_lp rfl
      obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, ht1_7, hsp7⟩, _, hoff7⟩ :=
        step_pureSL hR6 hloc6 hpc6' cShSm (P := fun ms =>
          ms.pc = pcAt 0#32 (2 * 1164) ∧ ms.data.dmem = ks4.data.dmem ∧
          ms.data.regs.get .t1 = BitVec.ofNat 32 t1 ∧ ms.data.regs.get .sp = sp) (by
          unfold fgShrinkSmallBody
          refine sl_addi (v := BitVec.ofNat 32 rem' + (1 : Int64).toBitVec.setWidth 32)
            (by rw [hr6, ha3_5]) fun q1 hq1 => ?_
          refine sl_srli (v := (BitVec.ofNat 32 rem' + (1 : Int64).toBitVec.setWidth 32) >>> 1)
            (by decide) (by rw [hq1]; rget_simp; rfl) fun q2 hq2 => ?_
          refine sl_addi (v := BitVec.ofNat 32 t1)
            (by
              rw [hq2]; rget_simp; exact fgShrink_small_val (by omega) (by omega)) fun q3 hq3 => ?_
          refine sl_add (v := BitVec.ofNat 32 t1) (by rw [hq3]; rget_simp) fun q4 hq4 => ?_
          refine execStraightLineCT_nil ⟨⟨pcAt_eq_lp rfl, hdm6, by rw [hq4]; rget_simp,
            by rw [hq4, hq3, hq2, hq1]; rget_simp; rw [hr6]; exact hsp5⟩, ?_⟩
          repeat rw [fetchPcsOfLeak_append]
          simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
      have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
      exact ⟨c7, sh7, ks7, fun clks hlen => by
          simpa only [shTailPcs, h11, ↓reduceIte] using hE7 clks
            (by simpa only [shTailPcs, h11, ↓reduceIte] using hlen),
        hR7, hpc7, hdm7, ht1_7, hsp7, hsh7f, hsh7e, hsh7fl, hoff7⟩
  obtain ⟨c7, sh7, ks7, hESh, hR7, hpc7, hdm7, ht1_7, hsp7, hsh7f, hsh7e, hsh7fl, hoff7⟩ := hSh
  exact ⟨c7, sh7, ks7, coreIoExec_chain_nilR (coreIoExec_chain_nilR hE5 hE6) hESh,
    hR7, hpc7, hdm7, ht1_7, hsp7, by rw [hsh7f, hsh6f, hsh5f], by rw [hsh7e, hsh6e, hsh5e],
    by rw [hsh7fl, hsh6fl, hsh5fl],
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm6]) (by rw [hsh6fl, hsh5fl])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5]) hsh5fl hoff5 hoff6) hoff7⟩

private theorem fgWorkerRound_call1_io {sp : BitVec 32} {st : FgState}
    {d' u' v' q' r' dsRa' : BitVec 32} {R : Mem 32 → Prop}
    {c4 : BioCoreState} {sh4 : BioSharedState} {ks4 : MachineState 32}
    (hR4 : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c4 sh4 ks4)
    (hloc4 : BioLocalSramDom ks4.data.dmem)
    (hpc4 : ks4.pc = pcAt 0#32 (2 * 1155))
    (hspAl : isAligned .W32 sp = true) (hstWf : st.wf)
    (hrem2 : 2 ≤ st.rem) (hremLt : st.rem ≤ 20)
    (hsp4 : ks4.data.regs.get .sp = sp)
    (hdm1u : ks4.data.dmem =⋆ WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆
      WordsAt (sp + 72#32) st.bufB ⋆
      Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R) :
    let rem' := st.rem - 1
    let t1 := fgShrinkT1 rem'
    let nLimbs := t1 + 1
    let fNew := (sgUpdateFgWords u' v' (st.fBuf.take nLimbs) (st.bufG.take nLimbs)).1
    let bufA' := if st.ping then replacePrefix nLimbs fNew st.bufA else st.bufA
    let bufB' := if st.ping then st.bufB else replacePrefix nLimbs fNew st.bufB
    let stC1 : FgState :=
      { st with
        bufA := bufA', bufB := bufB', u := u', v := v', q := q', r := r',
        rem := rem', delta := d', dsRa := dsRa' }
    let shTailPcs := if 11 ≤ rem' then [] else blockPcs 0#32 (2 * 1160) fgShrinkSmallBody
    let pcs :=
      (((((blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [BitVec.ofNat 32 (2 * 1158)]) ++
      shTailPcs) ++ blockPcs 0#32 (2 * 1164) fgCall1PreBody) ++
        [BitVec.ofNat 32 (2 * 1173)]) ++ sgUpdateFgPcs t1)
    ∃ (c10 : BioCoreState) (sh10 : BioSharedState) (ks10 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 c4 sh4 clks c10 sh10 [] pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c10 sh10 ks10 ∧
      ks10.pc = Int64.ofBitVec ((BitVec.ofNat 32 (2 * 1174)).zeroExtend 64) ∧
      (ks10.data.dmem =⋆ FgFrame sp stC1 ⋆ R) ∧
      ks10.data.regs.get .sp = sp ∧
      ks10.data.regs.get .x26 = BitVec.ofNat 32 t1 ∧
      sh10.fifos = sh4.fifos ∧ sh10.eventBits = sh4.eventBits ∧ sh10.filter = sh4.filter ∧
      (∀ a, a ∈ ks10.data.dmem ↔ a ∈ ks4.data.dmem) ∧
      bioOffDmemPreserved 3 ks4.data.dmem sh4 sh10 := by
  intro rem' t1 nLimbs fNew bufA' bufB' stC1 shTailPcs pcs
  have ⟨hA9, hG9, hB9⟩ := hstWf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cC1Pre, cJalC1, _, _, _,
    _, _, _, _, _⟩ := c3_fgLoop_chks
  let stA : FgState :=
    { st with u := u', v := v', q := q', r := r', rem := rem', delta := d', dsRa := dsRa' }
  let fPtr := st.pingWord + sp
  have hFAl : isAligned .W32 fPtr = true := by
    cases hping : st.ping <;> simp only [fPtr, FgState.pingWord, hping, Bool.false_eq_true,
      ↓reduceIte]
    · rw [BitVec.zero_add]; exact hspAl
    · rw [BitVec.add_comm]; exact isAligned_w32_add hspAl 72 (by decide)
  have hloc1 := hloc4
  have ht1B := fgShrinkT1_bounds (rem' := rem') (by omega) (by omega)
  obtain ⟨c7, sh7, ks7, hESh, hR7, hpc7, hdm7, ht1_7, hsp7, hsh7f, hsh7e, hsh7fl, hoff47⟩ :=
    fgWorkerRound_shrink_io hR4 hloc4 hpc4 hspAl hrem2 hremLt hsp4 hdm1u
  have hloc7 : BioLocalSramDom ks7.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm7])
  -- 4. Call 1 sg_update_fg (alias = false, 1164..1173)
  let dstPtr := (st.pingWord ^^^ 72#32) + sp
  have hDstAl : isAligned .W32 dstPtr = true := by
    cases hping : st.ping <;> simp only [dstPtr, FgState.pingWord, hping, Bool.false_eq_true,
      ↓reduceIte]
    · rw [show (0#32 ^^^ 72#32 : BitVec 32) = 72#32 from rfl,
        BitVec.add_comm]; exact isAligned_w32_add hspAl 72 (by decide)
    · rw [show (72#32 ^^^ 72#32 : BitVec 32) = 0#32 from rfl, BitVec.zero_add]; exact hspAl
  obtain ⟨c8, sh8, ks8, hE8, hR8, ⟨hpc8, hdm8, hx26_8, ha0_8, ha1_8, ha2_8, hs0_8, hs1_8, ht1_8,
    hsp8⟩, _, hoff8⟩ :=
    step_pureSL hR7 hloc7 hpc7 cC1Pre (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1173) ∧ ms.data.dmem = ks4.data.dmem ∧
      ms.data.regs.get .x26 = BitVec.ofNat 32 t1 ∧ ms.data.regs.get .a0 = dstPtr ∧
      ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = sp + 36#32 ∧
      ms.data.regs.get .s0 = u' ∧ ms.data.regs.get .s1 = v' ∧
      ms.data.regs.get .t1 = BitVec.ofNat 32 t1 ∧ ms.data.regs.get .sp = sp) (by
      unfold fgCall1PreBody
      refine sl_add (v := BitVec.ofNat 32 t1) (by rget_simp; exact ht1_7) fun q1 hq1 => ?_
      refine sl_lw (v := st.pingWord)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem')).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by rw [hq1]; rget_simp; rw [hsp7, hdm7]; exact (congrFun (by ac_rfl) _).mp hdm1u)
        (by
          rw [hq1]; rget_simp; rw [hsp7]; exact isAligned_w32_add hspAl 140
            (by decide)) fun q2 hq2 => ?_
      refine sl_xori (v := st.pingWord ^^^ 72#32) (by rw [hq2]; rget_simp; rfl) fun q3 hq3 => ?_
      refine sl_add (v := dstPtr) (by rw [hq3, hq2, hq1]; rget_simp; rw [hsp7]) fun q4 hq4 => ?_
      refine sl_add (v := fPtr) (by rw [hq4, hq3, hq2, hq1]; rget_simp; rw [hsp7]) fun q5 hq5 => ?_
      refine sl_addi (v := sp + 36#32)
        (by rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hsp7]; rfl) fun q6 hq6 => ?_
      refine sl_lw (v := u')
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆ Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem')).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by
          rw [hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hsp7, hdm7]; exact (congrFun
            (by ac_rfl) _).mp hdm1u)
        (by
          rw [hq6, hq5, hq4, hq3, hq2,
            hq1]; rget_simp; rw [hsp7]; exact isAligned_w32_add hspAl 108
            (by decide)) fun q7 hq7 => ?_
      refine sl_lw (v := v')
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem')).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by
          rw [hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hsp7, hdm7]; exact (congrFun
            (by ac_rfl) _).mp hdm1u)
        (by
          rw [hq7, hq6, hq5, hq4, hq3, hq2,
            hq1]; rget_simp; rw [hsp7]; exact isAligned_w32_add hspAl 112
            (by decide)) fun q8 hq8 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_lp rfl, hdm7,
        by rw [hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp,
        by rw [hq8, hq7, hq6, hq5, hq4]; rget_simp,
        by rw [hq8, hq7, hq6, hq5]; rget_simp,
        by rw [hq8, hq7, hq6]; rget_simp,
        by rw [hq8, hq7]; rget_simp, by rw [hq8]; rget_simp,
        by rw [hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; exact ht1_7,
        by rw [hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; exact hsp7⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh8f, hsh8e, hsh8fl⟩ := coreIoExec_comm_nil hE8
  have hloc8 : BioLocalSramDom ks8.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm8])
  obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, hr9, hdm9, _, hoff9⟩ :=
    step_pureJal hR8 hloc8 hpc8 cJalC1 (tgtOff := 2 * 900) (by decide) (by decide)
  have ⟨hsh9f, hsh9e, hsh9fl⟩ := coreIoExec_comm_nil hE9
  have hloc9 : BioLocalSramDom ks9.data.dmem := bioLocalSramDom_of_iff hloc1
    (by intro a; rw [hdm9, hdm8])
  have hTakeF : (st.fBuf.take nLimbs).length = nLimbs := by
    cases hping : st.ping <;>
      simp only [FgState.fBuf, hping, Bool.false_eq_true, ↓reduceIte, List.length_take, hA9,
        hB9] <;>
      omega
  have hTakeN : (st.fNextBuf.take nLimbs).length = nLimbs := by
    cases hping : st.ping <;>
      simp only [FgState.fNextBuf, hping, Bool.false_eq_true, ↓reduceIte, List.length_take, hA9,
        hB9] <;>
      omega
  have hTakeG : (st.bufG.take nLimbs).length = nLimbs := by simp only [List.length_take, hG9]; omega
  have hfNewL : fNew.length = nLimbs :=
    (sgUpdateFgWords_len u' v' _ _ (by intro h; rw [h] at hTakeF; simp at hTakeF)
      (by omega)).trans hTakeF
  have hSplit1 : ∃ R1,
      (ks9.data.dmem =⋆ (WordsAt dstPtr (st.fNextBuf.take nLimbs) ⋆
        WordsAt fPtr (st.fBuf.take nLimbs) ⋆
        WordsAt (sp + 36#32) (st.bufG.take nLimbs)) ⋆ R1) ∧
      (∀ dm, (dm =⋆ (WordsAt dstPtr fNew ⋆ WordsAt fPtr (st.fBuf.take nLimbs) ⋆
          WordsAt (sp + 36#32) (st.bufG.take nLimbs)) ⋆ R1) →
        (dm =⋆ FgFrame sp stC1 ⋆ R)) := by
    let Rrest :=
      Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem')).At (sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R
    cases hping : st.ping
    · have hdst : dstPtr = sp + 72#32 := by
        simp only [dstPtr, FgState.pingWord, hping, Bool.false_eq_true, ↓reduceIte,
          show (0#32 ^^^ 72#32 : BitVec 32) = 72#32 from rfl, BitVec.add_comm]
      have hf : fPtr = sp := by
        simp only [fPtr, FgState.pingWord, hping, Bool.false_eq_true,
        ↓reduceIte, BitVec.zero_add]
      refine ⟨WordsAt (sp + BitVec.ofNat 32 (4 * nLimbs)) (st.bufA.drop nLimbs) ⋆
        WordsAt (sp + 36#32 + BitVec.ofNat 32 (4 * nLimbs)) (st.bufG.drop nLimbs) ⋆
        WordsAt (sp + 72#32 + BitVec.ofNat 32 (4 * nLimbs)) (st.bufB.drop nLimbs) ⋆
          Rrest, ?_, fun dm hdm => ?_⟩
      · rw [hdm9, hdm8, hdst, hf]
        simp only [FgState.fBuf, FgState.fNextBuf, hping, Bool.false_eq_true, ↓reduceIte]
        have h := hdm1u
        rw [wordsAt_split_take_drop sp nLimbs st.bufA (by omega) (by omega),
            wordsAt_split_take_drop (sp + 36#32) nLimbs st.bufG (by omega) (by omega),
            wordsAt_split_take_drop (sp + 72#32) nLimbs st.bufB (by omega) (by omega)] at h
        dsimp only [Rrest, rem']
        exact (congrFun (by ac_rfl) _).mp h
      · rw [hdst, hf] at hdm
        simp only [FgState.fBuf, hping, Bool.false_eq_true, ↓reduceIte] at hdm
        unfold FgFrame
        dsimp only [stC1, stA, bufA', bufB', rem', FgState.modeWord, FgState.pingWord]
        simp only [hping, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Rrest, rem', FgState.modeWord, FgState.pingWord] at hdm
        simp only [hping, Bool.false_eq_true, ↓reduceIte] at hdm
        rw [wordsAt_split_take_drop sp nLimbs st.bufA (by omega) (by omega),
            wordsAt_split_take_drop (sp + 36#32) nLimbs st.bufG (by omega) (by omega),
            wordsAt_replacePrefix (sp + 72#32) nLimbs fNew st.bufB hfNewL (by omega)]
        exact (congrFun (by ac_rfl) _).mp hdm
    · have hdst : dstPtr = sp := by
        simp only [dstPtr, FgState.pingWord, hping, ↓reduceIte,
          show (72#32 ^^^ 72#32 : BitVec 32) = 0#32 from rfl, BitVec.zero_add]
      have hf : fPtr = sp + 72#32 := by
        simp only [fPtr, FgState.pingWord, hping, ↓reduceIte,
        BitVec.add_comm]
      refine ⟨WordsAt (sp + BitVec.ofNat 32 (4 * nLimbs)) (st.bufA.drop nLimbs) ⋆
        WordsAt (sp + 36#32 + BitVec.ofNat 32 (4 * nLimbs)) (st.bufG.drop nLimbs) ⋆
        WordsAt (sp + 72#32 + BitVec.ofNat 32 (4 * nLimbs)) (st.bufB.drop nLimbs) ⋆
          Rrest, ?_, fun dm hdm => ?_⟩
      · rw [hdm9, hdm8, hdst, hf]
        simp only [FgState.fBuf, FgState.fNextBuf, hping, ↓reduceIte]
        have h := hdm1u
        rw [wordsAt_split_take_drop sp nLimbs st.bufA (by omega) (by omega),
            wordsAt_split_take_drop (sp + 36#32) nLimbs st.bufG (by omega) (by omega),
            wordsAt_split_take_drop (sp + 72#32) nLimbs st.bufB (by omega) (by omega)] at h
        dsimp only [Rrest, rem']
        exact (congrFun (by ac_rfl) _).mp h
      · rw [hdst, hf] at hdm
        simp only [FgState.fBuf, hping, ↓reduceIte] at hdm
        unfold FgFrame
        dsimp only [stC1, stA, bufA', bufB', rem', FgState.modeWord, FgState.pingWord]
        simp only [hping, ↓reduceIte]
        dsimp only [Rrest, rem', FgState.modeWord, FgState.pingWord] at hdm
        simp only [hping, ↓reduceIte] at hdm
        rw [wordsAt_replacePrefix sp nLimbs fNew st.bufA hfNewL (by omega),
            wordsAt_split_take_drop (sp + 36#32) nLimbs st.bufG (by omega) (by omega),
            wordsAt_split_take_drop (sp + 72#32) nLimbs st.bufB (by omega) (by omega)]
        exact (congrFun (by ac_rfl) _).mp hdm
  obtain ⟨R1, hMem9, hJoin1⟩ := hSplit1
  obtain ⟨c10, sh10, ks10, hE10, hR10, hpc10, hdm10, _, hsp10, _, hx26_10, hdom10, hoff10⟩ :=
    sgUpdateFg_io false (outPtr := dstPtr) (fPtr := fPtr) (gPtr := sp + 36#32)
      (s0 := u') (s1 := v') (sp := sp) (ra := BitVec.ofNat 32 (2 * 1174)) (x26 :=
        BitVec.ofNat 32 t1)
      (f := st.fBuf.take nLimbs) (g := st.bufG.take nLimbs) (outOlds :=
        st.fNextBuf.take nLimbs) (R := R1)
      hR9 hloc9 hpc9 hDstAl hFAl (isAligned_w32_add hspAl 36 (by decide)) (by decide)
      (by omega) (by omega) (by omega) (fun h => by cases h) (fun _ => by omega)
      (by rw [hr9]; rget_simp; exact ha0_8) (by rw [hr9]; rget_simp; exact ha1_8)
      (by rw [hr9]; rget_simp; exact ha2_8) (by rw [hr9]; rget_simp; exact hs0_8)
      (by
        rw [hr9]; rget_simp; exact hs1_8)
          (by rw [hr9]; rget_simp; rw [ht1_8, hTakeF]; simp [nLimbs])
      (by rw [hr9]; rget_simp; exact hsp8) (by rw [hr9]; rget_simp; decide)
      (by rw [hr9]; rget_simp; exact hx26_8)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hMem9)
  have ⟨hsh10f, hsh10e, hsh10fl⟩ := coreIoExec_comm_nil hE10
  have hdm10' : ks10.data.dmem =⋆ FgFrame sp stC1 ⋆ R :=
    hJoin1 ks10.data.dmem (by simpa only [Bool.false_eq_true, ↓reduceIte] using hdm10)
  have hE10All := coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR hESh hE8) hE9) hE10
  have hPcs1 : (((((blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [BitVec.ofNat 32 (2 * 1158)]) ++
      shTailPcs) ++ blockPcs 0#32 (2 * 1164) fgCall1PreBody) ++
        [BitVec.ofNat 32 (2 * 1173)]) ++
      sgUpdateFgPcs ((st.fBuf.take nLimbs).length - 1)) = pcs := by
    rw [hTakeF]; dsimp only [pcs, nLimbs]; rw [Nat.add_sub_cancel]
  have f8 : sh8.filter = sh4.filter := by rw [hsh8fl, hsh7fl]
  have f9 : sh9.filter = sh4.filter := by rw [hsh9fl, f8]
  have hoff10All : bioOffDmemPreserved 3 ks4.data.dmem sh4 sh10 :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm9, hdm8]) f9
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm8]) f8
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm7]) hsh7fl hoff47 hoff8) hoff9) hoff10
  exact ⟨c10, sh10, ks10,
    fun clks hlen => coreIoExec_castPcs (hE10All clks (by rw [hPcs1]; exact hlen)) hPcs1,
    hR10, hpc10, hdm10', hsp10, hx26_10,
    by rw [hsh10f, hsh9f, hsh8f, hsh7f],
    by rw [hsh10e, hsh9e, hsh8e, hsh7e],
    by rw [hsh10fl, hsh9fl, hsh8fl, hsh7fl],
    fun a => by rw [hdom10 a, hdm9, hdm8], hoff10All⟩

private theorem fgWorkerRound_updates_io {sp : BitVec 32} {st : FgState}
    {d' u' v' q' r' dsRa' : BitVec 32} {R : Mem 32 → Prop}
    {c4 : BioCoreState} {sh4 : BioSharedState} {ks4 : MachineState 32}
    (hR4 : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c4 sh4 ks4)
    (hloc4 : BioLocalSramDom ks4.data.dmem)
    (hpc4 : ks4.pc = pcAt 0#32 (2 * 1155))
    (hspAl : isAligned .W32 sp = true) (hstWf : st.wf)
    (hrem2 : 2 ≤ st.rem) (hremLt : st.rem ≤ 20)
    (hsp4 : ks4.data.regs.get .sp = sp)
    (hdm1u : ks4.data.dmem =⋆ WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆
      WordsAt (sp + 72#32) st.bufB ⋆
      Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (st.rem - 1))).At (sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R) :
    let rem' := st.rem - 1
    let t1 := fgShrinkT1 rem'
    let nLimbs := t1 + 1
    let fNew := (sgUpdateFgWords u' v' (st.fBuf.take nLimbs) (st.bufG.take nLimbs)).1
    let gNew := (sgUpdateFgWords q' r' (st.fBuf.take nLimbs) (st.bufG.take nLimbs)).1
    let bufA' := if st.ping then replacePrefix nLimbs fNew st.bufA else st.bufA
    let bufB' := if st.ping then st.bufB else replacePrefix nLimbs fNew st.bufB
    let stFin : FgState :=
      { bufA := bufA', bufG := replacePrefix nLimbs gNew st.bufG, bufB := bufB',
        u := u', v := v', q := q', r := r', rem := rem', ra := st.ra,
        mode := st.mode, delta := d', ping := !st.ping, dsRa := dsRa' }
    let shTailPcs := if 11 ≤ rem' then [] else blockPcs 0#32 (2 * 1160) fgShrinkSmallBody
    let pcs :=
      (((((((((blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [BitVec.ofNat 32 (2 * 1158)]) ++
      shTailPcs) ++
      blockPcs 0#32 (2 * 1164) fgCall1PreBody) ++ [BitVec.ofNat 32 (2 * 1173)]) ++
      sgUpdateFgPcs t1) ++ blockPcs 0#32 (2 * 1174) fgCall2PreBody) ++
        [BitVec.ofNat 32 (2 * 1184)]) ++
      sgUpdateFgPcs t1) ++ [BitVec.ofNat 32 (2 * 1185)])
    ∃ (c14 : BioCoreState) (sh14 : BioSharedState) (ks14 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 c4 sh4 clks c14 sh14 [] pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c14 sh14 ks14 ∧
      ks14.pc = pcAt 0#32 (2 * 1116) ∧
      (ks14.data.dmem =⋆ FgFrame sp stFin ⋆ R) ∧
      ks14.data.regs.get .sp = sp ∧
      sh14.fifos = sh4.fifos ∧ sh14.eventBits = sh4.eventBits ∧ sh14.filter = sh4.filter ∧
      (∀ a, a ∈ ks14.data.dmem ↔ a ∈ ks4.data.dmem) ∧
      bioOffDmemPreserved 3 ks4.data.dmem sh4 sh14 := by
  intro rem' t1 nLimbs fNew gNew bufA' bufB' stFin shTailPcs pcs
  have ⟨hA9, hG9, hB9⟩ := hstWf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, cC2Pre, cJalC2, cJmpLoop,
    _, _, _, _, _⟩ := c3_fgLoop_chks
  let stA : FgState :=
    { st with u := u', v := v', q := q', r := r', rem := rem', delta := d', dsRa := dsRa' }
  let stC1 : FgState := { stA with bufA := bufA', bufB := bufB' }
  let fPtr := st.pingWord + sp
  have hFAl : isAligned .W32 fPtr = true := by
    cases hping : st.ping <;> simp only [fPtr, FgState.pingWord, hping, Bool.false_eq_true,
      ↓reduceIte]
    · rw [BitVec.zero_add]; exact hspAl
    · rw [BitVec.add_comm]; exact isAligned_w32_add hspAl 72 (by decide)
  have ht1B := fgShrinkT1_bounds (rem' := rem') (by omega) (by omega)
  have hTakeF : (st.fBuf.take nLimbs).length = nLimbs := by
    cases hping : st.ping <;>
      simp only [FgState.fBuf, hping, Bool.false_eq_true, ↓reduceIte,
        List.length_take, hA9, hB9] <;>
      omega
  have hTakeG : (st.bufG.take nLimbs).length = nLimbs := by
    simp only [List.length_take, hG9]; omega
  have hfNewL : fNew.length = nLimbs :=
    (sgUpdateFgWords_len u' v' _ _ (by intro h; rw [h] at hTakeF; simp at hTakeF)
      (by omega)).trans hTakeF
  have hgNewL : gNew.length = nLimbs :=
    (sgUpdateFgWords_len q' r' _ _ (by intro h; rw [h] at hTakeF; simp at hTakeF)
      (by omega)).trans hTakeF
  obtain ⟨c10, sh10, ks10, hE10All, hR10, hpc10, hdm10', hsp10, hx26_10,
      hsh10f, hsh10e, hsh10fl, hdom10, hoff10All⟩ :=
    fgWorkerRound_call1_io hR4 hloc4 hpc4 hspAl hstWf hrem2 hremLt hsp4 hdm1u
  have hloc10 := bioLocalSramDom_of_iff hloc4 hdom10
  -- 5. Call 2 sg_update_fg (alias = true, flip ping, 1174..1185) -> loop back to 1116
  let stC1Flip : FgState := { stC1 with ping := !st.ping }
  have hPingFlip : st.pingWord ^^^ 72#32 = stC1Flip.pingWord := by
    cases hping : st.ping <;> simp [stC1Flip, FgState.pingWord, hping] <;> decide
  obtain ⟨c11, sh11, ks11, hE11, hR11, ⟨hpc11, hdm11, ha0_11, ha1_11, ha2_11, hs0_11, hs1_11,
    ht1_11, hsp11⟩, hdom11, hoff11⟩ :=
    step_pureSL hR10 hloc10 (by rw [hpc10]; decide) cC2Pre (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1184) ∧ (ms.data.dmem =⋆ FgFrame sp stC1Flip ⋆ R) ∧
      ms.data.regs.get .a0 = sp + 36#32 ∧ ms.data.regs.get .a1 = fPtr ∧
      ms.data.regs.get .a2 = sp + 36#32 ∧ ms.data.regs.get .s0 = q' ∧
      ms.data.regs.get .s1 = r' ∧ ms.data.regs.get .t1 = BitVec.ofNat 32 t1 ∧
      ms.data.regs.get .sp = sp) (by
      unfold fgCall2PreBody
      refine sl_lw (v := st.pingWord)
        (R := WordsAt sp bufA' ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) bufB' ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem')).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by rw [hsp10]; unfold FgFrame at hdm10'
            have hmEq : stC1.modeWord = st.modeWord := rfl
            have hpEq : stC1.pingWord = st.pingWord := rfl
            rw [hmEq, hpEq] at hdm10'
            dsimp only [stC1, stA] at hdm10'
            exact (congrFun (by ac_rfl) _).mp hdm10')
        (by rw [hsp10]; exact isAligned_w32_add hspAl 140 (by decide)) fun q1 hq1 => ?_
      refine sl_xori (v := stC1Flip.pingWord)
        (by rw [hq1]; rget_simp; exact hPingFlip) fun q2 hq2 => ?_
      refine sl_sw (old := UInt32.ofBitVec st.pingWord)
        (R := WordsAt sp bufA' ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) bufB' ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem')).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by rw [hq2, hq1]; rget_simp; rw [hsp10]; unfold FgFrame at hdm10'
            have hmEq : stC1.modeWord = st.modeWord := rfl
            have hpEq : stC1.pingWord = st.pingWord := rfl
            rw [hmEq, hpEq] at hdm10'
            dsimp only [stC1, stA] at hdm10'
            exact (congrFun (by ac_rfl) _).mp hdm10')
        (by
          rw [hq2, hq1]; rget_simp; rw [hsp10]; exact isAligned_w32_add hspAl 140
            (by decide)) fun d1 hd1 => ?_
      rw [show q2.get .sp + (140 : Int64).toBitVec.setWidth 32 =
        sp + 140#32 by rw [hq2, hq1]; rget_simp; rw [hsp10]; rfl,
          show q2.get .a4 = stC1Flip.pingWord by rw [hq2]; rget_simp] at hd1
      refine sl_add (v := fPtr) (by rw [hq2, hq1]; rget_simp; rw [hsp10]) fun q3 hq3 => ?_
      refine sl_addi (v := sp + 36#32)
        (by rw [hq3, hq2, hq1]; rget_simp; rw [hsp10]; rfl) fun q4 hq4 => ?_
      refine sl_add (v := sp + 36#32) (by rw [hq4]; rget_simp) fun q5 hq5 => ?_
      refine sl_lw (v := q')
        (R := WordsAt sp bufA' ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) bufB' ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem')).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec stC1Flip.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by
          rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hsp10]; exact (congrFun
            (by ac_rfl) _).mp hd1)
        (by
          rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hsp10]; exact isAligned_w32_add hspAl 116
            (by decide)) fun q6 hq6 => ?_
      refine sl_lw (v := r')
        (R := WordsAt sp bufA' ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) bufB' ⋆
          Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem')).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec stC1Flip.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R)
        (by
          rw [hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hsp10]; exact (congrFun
            (by ac_rfl) _).mp hd1)
        (by
          rw [hq6, hq5, hq4, hq3, hq2,
            hq1]; rget_simp; rw [hsp10]; exact isAligned_w32_add hspAl 120
            (by decide)) fun q7 hq7 => ?_
      refine sl_add (v := BitVec.ofNat 32 t1)
        (by rw [hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; exact hx26_10) fun q8 hq8 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_lp rfl,
        by unfold FgFrame
           have hmEq : stC1Flip.modeWord = st.modeWord := rfl
           rw [hmEq]
           dsimp only [stC1Flip, stC1, stA] at hd1 ⊢
           exact (congrFun (by ac_rfl) _).mp hd1,
        by rw [hq8, hq7, hq6, hq5, hq4]; rget_simp,
        by rw [hq8, hq7, hq6, hq5, hq4, hq3]; rget_simp,
        by rw [hq8, hq7, hq6, hq5]; rget_simp,
        by rw [hq8, hq7, hq6]; rget_simp, by rw [hq8, hq7]; rget_simp, by rw [hq8]; rget_simp,
        by rw [hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; exact hsp10⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh11f, hsh11e, hsh11fl⟩ := coreIoExec_comm_nil hE11
  have hloc11 := bioLocalSramDom_of_iff hloc10 hdom11
  obtain ⟨c12, sh12, ks12, hE12, hR12, hpc12, hr12, hdm12, _, hoff12⟩ :=
    step_pureJal hR11 hloc11 hpc11 cJalC2 (tgtOff := 2 * 900) (by decide) (by decide)
  have ⟨hsh12f, hsh12e, hsh12fl⟩ := coreIoExec_comm_nil hE12
  have hloc12 : BioLocalSramDom ks12.data.dmem := bioLocalSramDom_of_iff hloc11
    (by intro a; rw [hdm12])
  have hSplit2 : ∃ R2,
      (ks12.data.dmem =⋆ (WordsAt fPtr (st.fBuf.take nLimbs) ⋆
        WordsAt (sp + 36#32) (st.bufG.take nLimbs)) ⋆ R2) ∧
      (∀ dm, (dm =⋆ (WordsAt fPtr (st.fBuf.take nLimbs) ⋆ WordsAt (sp + 36#32) gNew) ⋆ R2) →
        (dm =⋆ FgFrame sp stFin ⋆ R)) := by
    let Rrest :=
      Eq ((UInt32.ofBitVec u').At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v').At (sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec q').At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r').At (sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem')).At (sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec d').At (sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec stC1Flip.pingWord).At (sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec dsRa').At (sp - 16#32)) ⋆ R
    cases hping : st.ping
    · have hf : fPtr = sp := by
        simp only [fPtr, FgState.pingWord, hping, Bool.false_eq_true,
        ↓reduceIte, BitVec.zero_add]
      refine ⟨WordsAt (sp + BitVec.ofNat 32 (4 * nLimbs)) (st.bufA.drop nLimbs) ⋆
        WordsAt (sp + 36#32 + BitVec.ofNat 32 (4 * nLimbs)) (st.bufG.drop nLimbs) ⋆
        WordsAt (sp + 72#32) bufB' ⋆ Rrest, ?_, fun dm hdm => ?_⟩
      · rw [hdm12, hf]; simp only [FgState.fBuf, hping, Bool.false_eq_true, ↓reduceIte]
        unfold FgFrame at hdm11; dsimp only [stC1Flip, stC1, stA, bufA', FgState.modeWord,
          FgState.pingWord] at hdm11 ⊢
        simp only [hping, Bool.false_eq_true, ↓reduceIte] at hdm11
        dsimp only [Rrest, stC1Flip, stC1, stA, FgState.modeWord, FgState.pingWord]
        simp only [hping]
        rw [wordsAt_split_take_drop sp nLimbs st.bufA (by omega) (by omega),
            wordsAt_split_take_drop (sp + 36#32) nLimbs st.bufG (by omega) (by omega)] at hdm11
        exact (congrFun (by ac_rfl) _).mp hdm11
      · rw [hf] at hdm; simp only [FgState.fBuf, hping, Bool.false_eq_true, ↓reduceIte] at hdm
        unfold FgFrame; dsimp only [stFin, stC1Flip, stC1, stA, bufA', FgState.modeWord,
          FgState.pingWord]
        simp only [hping, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Rrest, stC1Flip, stC1, stA, FgState.modeWord, FgState.pingWord] at hdm
        simp only [hping] at hdm
        rw [wordsAt_split_take_drop sp nLimbs st.bufA (by omega) (by omega),
            wordsAt_replacePrefix (sp + 36#32) nLimbs gNew st.bufG hgNewL (by omega)]
        exact (congrFun (by ac_rfl) _).mp hdm
    · have hf : fPtr = sp + 72#32 := by
        simp only [fPtr, FgState.pingWord, hping, ↓reduceIte,
        BitVec.add_comm]
      refine ⟨WordsAt sp bufA' ⋆
        WordsAt (sp + 36#32 + BitVec.ofNat 32 (4 * nLimbs)) (st.bufG.drop nLimbs) ⋆
        WordsAt (sp + 72#32 + BitVec.ofNat 32 (4 * nLimbs)) (st.bufB.drop nLimbs) ⋆
          Rrest, ?_, fun dm hdm => ?_⟩
      · rw [hdm12, hf]; simp only [FgState.fBuf, hping, ↓reduceIte]
        unfold FgFrame at hdm11; dsimp only [stC1Flip, stC1, stA, bufB', FgState.modeWord,
          FgState.pingWord] at hdm11 ⊢
        simp only [hping, ↓reduceIte] at hdm11
        dsimp only [Rrest, stC1Flip, stC1, stA, FgState.modeWord, FgState.pingWord]
        simp only [hping]
        rw [wordsAt_split_take_drop (sp + 72#32) nLimbs st.bufB (by omega) (by omega),
            wordsAt_split_take_drop (sp + 36#32) nLimbs st.bufG (by omega) (by omega)] at hdm11
        exact (congrFun (by ac_rfl) _).mp hdm11
      · rw [hf] at hdm; simp only [FgState.fBuf, hping, ↓reduceIte] at hdm
        unfold FgFrame; dsimp only [stFin, stC1Flip, stC1, stA, bufB', FgState.modeWord,
          FgState.pingWord]
        simp only [hping, ↓reduceIte]
        dsimp only [Rrest, stC1Flip, stC1, stA, FgState.modeWord, FgState.pingWord] at hdm
        simp only [hping] at hdm
        rw [wordsAt_split_take_drop (sp + 72#32) nLimbs st.bufB (by omega) (by omega),
            wordsAt_replacePrefix (sp + 36#32) nLimbs gNew st.bufG hgNewL (by omega)]
        exact (congrFun (by ac_rfl) _).mp hdm
  obtain ⟨R2, hMem12, hJoin2⟩ := hSplit2
  obtain ⟨c13, sh13, ks13, hE13, hR13, hpc13, hdm13, _, hsp13, _, _, hdom13, hoff13⟩ :=
    sgUpdateFg_io true (outPtr := sp + 36#32) (fPtr := fPtr) (gPtr := sp + 36#32)
      (s0 := q') (s1 := r') (sp := sp) (ra := BitVec.ofNat 32 (2 * 1185)) (x26 :=
        ks12.data.regs.get .x26)
      (f := st.fBuf.take nLimbs) (g := st.bufG.take nLimbs) (outOlds := []) (R := R2)
      hR12 hloc12 hpc12 (isAligned_w32_add hspAl 36 (by decide)) hFAl
      (isAligned_w32_add hspAl 36 (by decide)) (by decide)
      (by omega) (by omega) (by omega) (fun _ => rfl) (fun h => by cases h)
      (by rw [hr12]; rget_simp; exact ha0_11) (by rw [hr12]; rget_simp; exact ha1_11)
      (by rw [hr12]; rget_simp; exact ha2_11) (by rw [hr12]; rget_simp; exact hs0_11)
      (by
        rw [hr12]; rget_simp; exact hs1_11)
          (by rw [hr12]; rget_simp; rw [ht1_11, hTakeF]; simp [nLimbs])
      (by rw [hr12]; rget_simp; exact hsp11) (by rw [hr12]; rget_simp; decide) rfl
      (by simp only [↓reduceIte]; exact hMem12)
  have ⟨hsh13f, hsh13e, hsh13fl⟩ := coreIoExec_comm_nil hE13
  have hdm13' : ks13.data.dmem =⋆ FgFrame sp stFin ⋆ R :=
    hJoin2 ks13.data.dmem (by simpa only [↓reduceIte] using hdm13)
  have hloc13 := bioLocalSramDom_of_iff hloc12 hdom13
  obtain ⟨c14, sh14, ks14, hE14, hR14, hpc14, hr14, hdm14, _, hoff14⟩ :=
    step_pureJal hR13 hloc13 (by rw [hpc13]; decide) cJmpLoop (tgtOff := 2 * 1116) (by decide)
      (by decide)
  have ⟨hsh14f, hsh14e, hsh14fl⟩ := coreIoExec_comm_nil hE14
  rw [RegFile.set_x0] at hr14
  have hE514 := coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE10All hE11) hE12) hE13) hE14
  have hPcs5 : (((((((((blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++
    [BitVec.ofNat 32 (2 * 1158)]) ++ shTailPcs) ++
      blockPcs 0#32 (2 * 1164) fgCall1PreBody) ++ [BitVec.ofNat 32 (2 * 1173)]) ++
      sgUpdateFgPcs t1) ++
      blockPcs 0#32 (2 * 1174) fgCall2PreBody) ++ [BitVec.ofNat 32 (2 * 1184)]) ++
      sgUpdateFgPcs ((st.fBuf.take nLimbs).length - 1)) ++ [BitVec.ofNat 32 (2 * 1185)]) = pcs := by
    rw [hTakeF]; dsimp only [pcs, nLimbs]; rw [Nat.add_sub_cancel]
  have hoff514 : bioOffDmemPreserved 3 ks4.data.dmem sh4 sh14 := by
    have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
        (hd : ∀ a, a ∈ dm₁ ↔ a ∈ ks4.data.dmem) (hf : sh₁.filter = sh4.filter)
        (h1 : bioOffDmemPreserved 3 ks4.data.dmem sh4 sh₁)
        (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) =>
        bioOffDmemPreserved_trans'' hd hf h1 h2
    have f11 : sh11.filter = sh4.filter := by rw [hsh11fl, hsh10fl]
    have f12 : sh12.filter = sh4.filter := by rw [hsh12fl, f11]
    have d11 : ∀ a, a ∈ ks11.data.dmem ↔ a ∈ ks4.data.dmem := fun a => by rw [hdom11 a, hdom10 a]
    have d13 : ∀ a, a ∈ ks13.data.dmem ↔ a ∈ ks4.data.dmem := fun a =>
      by rw [hdom13 a, hdm12, d11 a]
    exact htr d13 (by rw [hsh13fl, f12])
      (htr (fun a => by rw [hdm12, d11 a]) f12
        (htr d11 f11 (htr hdom10 hsh10fl hoff10All hoff11) hoff12)
        hoff13) hoff14
  exact ⟨c14, sh14, ks14,
    fun clks hlen => coreIoExec_castPcs (hE514 clks (by rw [hPcs5]; exact hlen)) hPcs5,
    hR14, hpc14, by rw [hdm14]; exact hdm13', by rw [hr14]; exact hsp13,
    by rw [hsh14f, hsh13f, hsh12f, hsh11f, hsh10f],
    by rw [hsh14e, hsh13e, hsh12e, hsh11e, hsh10e],
    by rw [hsh14fl, hsh13fl, hsh12fl, hsh11fl, hsh10fl],
    fun a => by rw [hdm14, hdom13 a, hdm12, hdom11 a, hdom10 a], hoff514⟩

/-- **Non-last round of `fg_worker` (`2 ≤ st.rem ≤ 20`):** executes Phase A, worker `2× sg_limb0`
(if `mode = false`), shrinking `t1` update, `2× sg_update_fg`, flips `ping`, decrements `rem`,
and loops back to `h=1116` (`0x08b8`). Bounded depth-8 FIFO safe: ≤ 4 pushes per wave! -/
theorem fgWorkerRound_io {sp : BitVec 32} {st : FgState}
    {uIn vIn qIn rIn : BitVec 32} {es1 rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1116))
    (hspAl : isAligned .W32 sp = true) (hstWf : st.wf)
    (hrem2 : 2 ≤ st.rem) (hremLt : st.rem ≤ 20)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ FgFrame sp st ⋆ R)
    (hf1 : (shared₀.fifos.get 1).entries = es1)
    (hcap1 : es1.length + (if st.mode then 4 else 2) ≤ 8)
    (hpop3 : st.mode = false → (shared₀.fifos.get 3).entries = [uIn, vIn, qIn, rIn] ++ rest3) :
    let res := fgRoundStep st (uIn, vIn, qIn, rIn)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fgRoundPcs st.mode (st.rem - 1)).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' res.2 (fgRoundPcs st.mode (st.rem - 1))) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1116) ∧
      (ks'.data.dmem =⋆ FgFrame sp res.1 ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      (shared'.fifos.get 1).entries =
        (if st.mode then es1 ++ [res.1.u, res.1.v, res.1.q, res.1.r]
         else es1 ++ [sgLimb0Word uIn vIn (st.fBuf.headD 0#32) ((st.fBuf.drop 1).headD 0#32)
                        (st.bufG.headD 0#32) ((st.bufG.drop 1).headD 0#32),
                      sgLimb0Word qIn rIn (st.fBuf.headD 0#32) ((st.fBuf.drop 1).headD 0#32)
                        (st.bufG.headD 0#32) ((st.bufG.drop 1).headD 0#32)]) ∧
      (st.mode = false → (shared'.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → (st.mode = true ∨ f ≠ 3) → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro res
  have hPhaseA :=
    fgWorkerPhaseA_io hrel₀ hlocal₀ hpc₀ hspAl hstWf (by omega) hremLt hsp hmem hf1
      (fun hm => by rw [hm] at hcap1; simp only [↓reduceIte] at hcap1; exact hcap1) hpop3
  dsimp only [res, fgRoundStep] at hPhaseA ⊢
  generalize divstepsNSwar st.delta (st.fBuf.headD 0#32) (st.bufG.headD 0#32) = ds at hPhaseA ⊢
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, hs0_1, hs1_1, hf1_1, hf3_1, hev1, hfl1, hdom1,
    hoff1⟩ := hPhaseA
  have hpc1' : ks1.pc = pcAt 0#32 (2 * 1144) := by
    rw [hpc1, beq_false_of_ne (by omega : st.rem ≠ 1), ite_eq_right Bool.false_ne_true]
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  let d' := if st.mode then ds.1 else st.delta
  let u' := if st.mode then ds.2.1 else uIn
  let v' := if st.mode then ds.2.2.1 else vIn
  let q' := if st.mode then ds.2.2.2.1 else qIn
  let r' := if st.mode then ds.2.2.2.2 else rIn
  let dsRa' := if st.mode then BitVec.ofNat 32 (2 * 1124) else st.dsRa
  obtain ⟨c4, sh4, ks4, hE14, hR4, hpc4, hdm4, hsp4, hf4_1, hf4_3, hf4_o, hev4, hfl4, hoff14⟩ :=
    fgWorkerRound_limb0_io (d' := d') (u' := u') (v' := v') (q' := q') (r' := r') (dsRa' := dsRa')
      (es1 := es1) (rest3 := rest3) hR1 hloc1 hpc1' hspAl hstWf hsp1 hs0_1 hs1_1 hdm1 hcap1
      (fun hm => ⟨(hf1_1 hm).1, fun _ _ => rfl⟩)
      (fun hm => ⟨(hf3_1 hm).1, by rw [(hf3_1 hm).2 1 (by decide)]; exact hf1⟩)
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm4])
  obtain ⟨c14, sh14, ks14, hE414, hR14, hpc14, hdm14, hsp14, hf14, hev14, hfl14, hdom14, hoff414⟩ :=
    fgWorkerRound_updates_io (d' := d') (u' := u') (v' := v') (q' := q') (r' := r') (dsRa' := dsRa')
      hR4 hloc4 hpc4 hspAl hstWf hrem2 hremLt hsp4 (by rw [hdm4]; exact hdm1)
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain hE1 hE14) hE414
  have h1144 : blockPcs 0#32 (2 * 1144) [(2, ⟨.LW .a3 ⟨.sp,
    .int64 132⟩⟩)] = [BitVec.ofNat 32 (2 * 1144)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (fgPhaseAPcs st.mode ++
    ((blockPcs 0#32 (2 * 1144) [(2, ⟨.LW .a3 ⟨.sp, .int64 132⟩⟩)] ++
      [BitVec.ofNat 32 (2 * 1145)]) ++
      (if st.mode then [] else blockPcs 0#32 (2 * 1146) fgLimb0Pre1Body ++
        [BitVec.ofNat 32 (2 * 1149)] ++
        sgLimb0Pcs ++ [BitVec.ofNat 32 (2 * 1150)] ++ blockPcs 0#32 (2 * 1151) fgLimb0Pre2Body ++
        [BitVec.ofNat 32 (2 * 1153)] ++ sgLimb0Pcs ++ [BitVec.ofNat 32 (2 * 1154)]))) ++
      (((((((((blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [BitVec.ofNat 32 (2 * 1158)]) ++
        (if 11 ≤ st.rem - 1 then [] else blockPcs 0#32 (2 * 1160) fgShrinkSmallBody)) ++
        blockPcs 0#32 (2 * 1164) fgCall1PreBody) ++ [BitVec.ofNat 32 (2 * 1173)]) ++
        sgUpdateFgPcs (fgShrinkT1 (st.rem - 1))) ++
        blockPcs 0#32 (2 * 1174) fgCall2PreBody) ++ [BitVec.ofNat 32 (2 * 1184)]) ++
        sgUpdateFgPcs (fgShrinkT1 (st.rem - 1))) ++ [BitVec.ofNat 32 (2 * 1185)]) =
      fgRoundPcs st.mode (st.rem - 1) := by
    rw [h1144]; simp only [fgRoundPcs, List.append_assoc, List.cons_append, List.nil_append]
  have hoffAll : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh14 :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, hdom1 a]) (by rw [hfl4, hfl1])
      (bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff14) hoff414
  refine ⟨c14, sh14, ks14, fun clks hlen => ?_, hR14, hpc14, ?_, hsp14, ?_,
    fun hm => by rw [hf14]; exact hf4_3 hm,
    fun f hf1' h3 => by
      rw [hf14, hf4_o f hf1']
      rcases h3 with hm | hne3
      · exact (hf1_1 hm).2 f hf1'
      · cases hm : st.mode
        · exact (hf3_1 hm).2 f hne3
        · exact (hf1_1 hm).2 f hf1',
    by rw [hev14, hev4, hev1], by rw [hfl14, hfl4, hfl1],
    fun a => by rw [hdom14 a, hdm4, hdom1 a], hoffAll⟩
  · have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
    cases hm : st.mode <;>
      simpa only [hm, Bool.false_eq_true, ↓reduceIte, u', v', q', r',
        List.append_nil, List.cons_append, List.nil_append] using h
  · cases hm : st.mode <;>
      simpa only [hm, Bool.false_eq_true, ↓reduceIte, d', u', v', q', r', dsRa'] using hdm14
  · rw [hf14]
    cases hm : st.mode <;>
      simpa only [hm, Bool.false_eq_true, ↓reduceIte, u', v', q', r'] using hf4_1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
