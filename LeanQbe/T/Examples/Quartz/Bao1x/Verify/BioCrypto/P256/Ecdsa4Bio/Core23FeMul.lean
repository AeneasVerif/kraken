/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FeMulMontRed
import Kraken.RISCV.Regs

/-!
# Shared Core 2 & 3 `fe_mul` (`0x01c0`, `FE_MUL_E10_COMPACT`) `CoreIoExec` Proof
(`Ecdsa4Bio.Core23FeMul`)

Completes the full CT + separation + `CoreIoExec` proof of `fe_mul` (`0x01c0 .. 0x0516` + tail
`.Llazy_fold_add_reg` at `0x0164`) for **BOTH Core 2 (`fid = 2`, `x18`) and Core 3 (`fid = 3`,
`x19`)**:
aliasing-safe (`FrameRead8`), private-FIFO balanced (`entries = []` before and after; all other
FIFOs, events, filter, and frame memory preserved), constant PC trace (`feMulPcs`), producing
`evalWords32 res = feLazyMul (evalWords32 as_) (evalWords32 bs)` (`res < 2^256`,
`res % p256 = montMul a b`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq' {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem vec4_eq {α : Type} {a b : Vec4 α} (h : ∀ i : Fin 4, a.get i = b.get i) : a = b := by
  cases a; cases b; congr 1
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3

theorem sharedFieldImg_subimage_text {cid : CoreId} (hcid : cid = 2 ∨ cid = 3) :
    SubImageAt (c23TextBytes cid) sharedFieldImg 0#32 0x0008#32 := by
  have hslice : ((c23TextWords cid).drop 2).take 110 = sharedFieldWords := by
    rcases hcid with rfl | rfl <;> decide +kernel
  have hfit : 4 * (c23TextWords cid).length < 2 ^ 32 := by
    rw [c23TextWords_length]; rcases hcid with rfl | rfl <;> decide
  have hlen : 2 + sharedFieldWords.length ≤ (c23TextWords cid).length := by
    rw [c23TextWords_length, sharedFieldWords_length]
    rcases hcid with rfl | rfl <;> decide
  exact subImageAt_of_wordSlice (w0 := 2) hfit hlen
    (by rw [sharedFieldWords_length]; exact hslice)

noncomputable def feMulProlBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-12))⟩), (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩)
  , (2, ⟨.SW .a0 ⟨.sp, .int64 4⟩⟩), (2, ⟨.SW .a1 ⟨.sp, .int64 8⟩⟩)
  , (2, ⟨.ADDI .a3 .x0 (.int64 0)⟩) ]

noncomputable def feMulP2Setup : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .a1 .a1 (.int64 16)⟩), (2, ⟨.SW .x0 ⟨.sp, .int64 8⟩⟩) ]

noncomputable def feMulEpilPost : List (Nat × Instr) :=
  [ (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩), (2, ⟨.LW .a0 ⟨.sp, .int64 4⟩⟩)
  , (2, ⟨.ADDI .sp .sp (.int64 12)⟩) ]

noncomputable def lazyFoldAddPcs : List (BitVec 32) :=
  fetchPcsOfLeak (lazyFoldAddLeak 0#32 0#32)

theorem fetchPcsOfLeak_lazyFoldAddLeak (o ra : BitVec 32) :
    fetchPcsOfLeak (lazyFoldAddLeak o ra) = lazyFoldAddPcs := by
  simp only [lazyFoldAddPcs, lazyFoldAddLeak, fetchPcsOfLeak]

noncomputable def feMulPushZeroPcs : List (BitVec 32) :=
  [ BitVec.ofNat 32 (2 * 229), BitVec.ofNat 32 (2 * 230), BitVec.ofNat 32 (2 * 231)
  , BitVec.ofNat 32 (2 * 232), BitVec.ofNat 32 (2 * 233), BitVec.ofNat 32 (2 * 234)
  , BitVec.ofNat 32 (2 * 235), BitVec.ofNat 32 (2 * 236) ]

noncomputable def feMulPopUPcs : List (BitVec 32) :=
  [ BitVec.ofNat 32 (2 * 639), BitVec.ofNat 32 (2 * 640), BitVec.ofNat 32 (2 * 641)
  , BitVec.ofNat 32 (2 * 642), BitVec.ofNat 32 (2 * 643), BitVec.ofNat 32 (2 * 644)
  , BitVec.ofNat 32 (2 * 645), BitVec.ofNat 32 (2 * 646) ]

noncomputable def feMulPcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 224) feMulProlBody ++ feMulPushZeroPcs ++
  [ BitVec.ofNat 32 (2 * 237) ] ++ c1cPassMulPcs ++ montRed4Pcs ++
  [ BitVec.ofNat 32 (2 * 632) ] ++ blockPcs 0#32 (2 * 634) feMulP2Setup ++
  [ BitVec.ofNat 32 (2 * 636) ] ++ c1cPassMulPcs ++ montRed4Pcs ++
  [ BitVec.ofNat 32 (2 * 632), BitVec.ofNat 32 (2 * 638) ] ++ feMulPopUPcs ++
  blockPcs 0#32 (2 * 647) feMulEpilPost ++ [ BitVec.ofNat 32 (2 * 650) ] ++ lazyFoldAddPcs

private theorem c23_feMul_wrap_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 224) feMulProlBody = true ∧
    checkBioInsnAt (c23TextWords cid) 229 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords cid) 230 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords cid) 231 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords cid) 232 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords cid) 233 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords cid) 234 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords cid) 235 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords cid) 236 2 (.ADD (fifoReg cid) .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 237)
      [(2, ⟨.ADDI .a0 .x0 (.int64 0)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 632)
      [(4, ⟨.BEQ .a1 .x0 (.int64 12)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 634) feMulP2Setup = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 636)
      [(4, ⟨.JAL .x0 (.int64 (-796))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 638)
      [(2, ⟨.ADD .a5 .x0 .a0⟩)] = true ∧
    checkBioInsnAt (c23TextWords cid) 639 2 (.ADD .s0 .x0 (fifoReg cid)) = true ∧
    checkBioInsnAt (c23TextWords cid) 640 2 (.ADD .s1 .x0 (fifoReg cid)) = true ∧
    checkBioInsnAt (c23TextWords cid) 641 2 (.ADD .gp .x0 (fifoReg cid)) = true ∧
    checkBioInsnAt (c23TextWords cid) 642 2 (.ADD .tp .x0 (fifoReg cid)) = true ∧
    checkBioInsnAt (c23TextWords cid) 643 2 (.ADD .x26 .x0 (fifoReg cid)) = true ∧
    checkBioInsnAt (c23TextWords cid) 644 2 (.ADD .x27 .x0 (fifoReg cid)) = true ∧
    checkBioInsnAt (c23TextWords cid) 645 2 (.ADD .a1 .x0 (fifoReg cid)) = true ∧
    checkBioInsnAt (c23TextWords cid) 646 2 (.ADD .a2 .x0 (fifoReg cid)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 647) feMulEpilPost = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 650)
      [(4, ⟨.JAL .x0 (.int64 (-944))⟩)] = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem frameRead8_split4 {dm : Mem 32} {outPtr ptr : BitVec 32}
    {oldWs : List (BitVec 32)} {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32} {S R : Mem 32 → Prop}
    (hmem : dm =⋆ WordsAt outPtr oldWs ⋆ S ⋆ R)
    (hslot : FrameRead8 outPtr oldWs R ptr [a0, a1, a2, a3, a4, a5, a6, a7]) :
    (∃ R1, dm =⋆ WordsAt ptr [a0, a1, a2, a3] ⋆ R1) ∧
    (∃ R2, dm =⋆ WordsAt (ptr + 16#32) [a4, a5, a6, a7] ⋆ R2) := by
  have hApp : WordsAt ptr [a0, a1, a2, a3, a4, a5, a6, a7] =
      WordsAt ptr [a0, a1, a2, a3] ⋆ WordsAt (ptr + 16#32) [a4, a5, a6, a7] :=
    wordsAt_append ptr [a0, a1, a2, a3] [a4, a5, a6, a7] (by simp)
  rcases hslot with ⟨_, ⟨rfl, rfl⟩ | ⟨R', hR⟩⟩
  · rw [hApp] at hmem
    exact ⟨⟨WordsAt (ptr + 16#32) [a4, a5, a6, a7] ⋆ S ⋆ R, (congrFun (by ac_rfl) dm).mp hmem⟩,
           ⟨WordsAt ptr [a0, a1, a2, a3] ⋆ S ⋆ R, (congrFun (by ac_rfl) dm).mp hmem⟩⟩
  · rw [hR, hApp] at hmem
    exact ⟨⟨WordsAt outPtr oldWs ⋆ S ⋆ WordsAt (ptr + 16#32) [a4, a5, a6, a7] ⋆ R',
            (congrFun (by ac_rfl) dm).mp hmem⟩,
           ⟨WordsAt outPtr oldWs ⋆ S ⋆ WordsAt ptr [a0, a1, a2, a3] ⋆ R',
            (congrFun (by ac_rfl) dm).mp hmem⟩⟩

private theorem lazyFoldAddLeak_fetchPure (outPtr ra : BitVec 32) :
    ∀ pc ∈ fetchPcsOfLeak (lazyFoldAddLeak outPtr ra),
      BioFetchPureAt sharedFieldImg 0x0008#32 pc := by
  have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
    rw [sharedFieldWords_length]; decide
  have h5 := bioFetchPureAt_of_halfStream (h0 := 174) hfit (by decide) lazyFoldAdd_stream_ok
  intro pc hm
  simp only [lazyFoldAddLeak, fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact h5 _ (by decide)

private theorem sharedCommStateEq_privFifo {sh₀ sh₁ : BioSharedState} {fid : FifoId}
  {u7 : BitVec 32}
    (he0 : (sh₀.fifos.get fid).entries = [])
    (he1 : (sh₁.fifos.get fid).entries = [])
    (hlr1 : (sh₁.fifos.get fid).lastRead = u7)
    (hfOth : ∀ f : FifoId, f ≠ fid → sh₁.fifos.get f = sh₀.fifos.get f)
    (hev : sh₁.eventBits = sh₀.eventBits) (hfe : sh₁.fifoEvents = sh₀.fifoEvents)
    (hext : sh₁.extMem = sh₀.extMem) (hflt : sh₁.filter = sh₀.filter)
    (hirq : sh₁.irqCfg = sh₀.irqCfg) :
    SharedCommStateEq sh₁ (applyBioIoOps sh₀ [.fifoPush fid u7, .fifoPop fid u7]) := by
  have hff : sh₁.fifos = (applyBioIoOps sh₀ [.fifoPush fid u7, .fifoPop fid u7]).fifos := by
    refine vec4_eq fun f => ?_
    simp only [applyBioIoOps, List.foldl_cons, List.foldl_nil, applyBioIoOp]
    by_cases hf : f = fid
    · subst hf
      rw [Vec4.get_set_same, Vec4.get_set_same]
      have hp : ((sh₀.fifos.get f).push u7).entries = [u7] := by
        rw [bioFifo_entries_push (by rw [he0]; decide), he0]; rfl
      cases hq : sh₁.fifos.get f with
      | mk e lr =>
        simp only [hq] at he1 hlr1
        subst he1 hlr1
        simp only [BioFifo.pop, hp]
    · rw [Vec4.get_set_of_ne _ (Ne.symm hf), Vec4.get_set_of_ne _ (Ne.symm hf)]
      exact hfOth f hf
  exact ⟨hff, hev, hfe, hext, hflt, hirq⟩

private theorem applyBioIoOps_preserves (s : BioSharedState) (ops : List BioIoOp) :
    (applyBioIoOps s ops).fifoEvents = s.fifoEvents ∧
    (applyBioIoOps s ops).extMem = s.extMem ∧
    (applyBioIoOps s ops).irqCfg = s.irqCfg := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons o r ih => cases o <;> exact ih _

private theorem feMulPushZeros_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 229))
    (ha3 : ks₀.data.regs.get .a3 = 0#32)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = feMulPushZeroPcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          (List.replicate 8 (.fifoPush cid 0#32)) feMulPushZeroPcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 237) ∧
      ks'.data = ks₀.data ∧
      (shared'.fifos.get cid).entries = List.replicate 8 0#32 ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, cZ0, cZ1, cZ2, cZ3, cZ4, cZ5, cZ6, cZ7, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    c23_feMul_wrap_chks cid hcid
  obtain ⟨c1, sh1, ks1, hE0, hR1, hpc1, hd1, hf1, hf1o, hev1, hfl1, hoff1⟩ :=
    step_pushFifo_ex (v := 0#32) hrel₀ hpc₀ (Or.inl rfl) cZ0 (by decide) ha3 hfEmpty (by simp)
  obtain ⟨c2, sh2, ks2, hE1, hR2, hpc2, hd2, hf2, hf2o, hev2, hfl2, hoff2⟩ :=
    step_pushFifo_ex (v := 0#32) hR1 (hpc1.trans (pcAt_eq' rfl)) (Or.inl rfl) cZ1 (by decide)
      (by rw [hd1]; exact ha3) hf1 (by simp)
  obtain ⟨c3, sh3, ks3, hE2, hR3, hpc3, hd3, hf3, hf3o, hev3, hfl3, hoff3⟩ :=
    step_pushFifo_ex (v := 0#32) hR2 (hpc2.trans (pcAt_eq' rfl)) (Or.inl rfl) cZ2 (by decide)
      (by rw [hd2, hd1]; exact ha3) hf2 (by simp)
  obtain ⟨c4, sh4, ks4, hE3, hR4, hpc4, hd4, hf4, hf4o, hev4, hfl4, hoff4⟩ :=
    step_pushFifo_ex (v := 0#32) hR3 (hpc3.trans (pcAt_eq' rfl)) (Or.inl rfl) cZ3 (by decide)
      (by rw [hd3, hd2, hd1]; exact ha3) hf3 (by simp)
  obtain ⟨c5, sh5, ks5, hE4, hR5, hpc5, hd5, hf5, hf5o, hev5, hfl5, hoff5⟩ :=
    step_pushFifo_ex (v := 0#32) hR4 (hpc4.trans (pcAt_eq' rfl)) (Or.inl rfl) cZ4 (by decide)
      (by rw [hd4, hd3, hd2, hd1]; exact ha3) hf4 (by simp)
  obtain ⟨c6, sh6, ks6, hE5, hR6, hpc6, hd6, hf6, hf6o, hev6, hfl6, hoff6⟩ :=
    step_pushFifo_ex (v := 0#32) hR5 (hpc5.trans (pcAt_eq' rfl)) (Or.inl rfl) cZ5 (by decide)
      (by rw [hd5, hd4, hd3, hd2, hd1]; exact ha3) hf5 (by simp)
  obtain ⟨c7, sh7, ks7, hE6, hR7, hpc7, hd7, hf7, hf7o, hev7, hfl7, hoff7⟩ :=
    step_pushFifo_ex (v := 0#32) hR6 (hpc6.trans (pcAt_eq' rfl)) (Or.inl rfl) cZ6 (by decide)
      (by rw [hd6, hd5, hd4, hd3, hd2, hd1]; exact ha3) hf6 (by simp)
  obtain ⟨c8, sh8, ks8, hE7, hR8, hpc8, hd8, hf8, hf8o, hev8, hfl8, hoff8⟩ :=
    step_pushFifo_ex (v := 0#32) hR7 (hpc7.trans (pcAt_eq' rfl)) (Or.inl rfl) cZ7 (by decide)
      (by rw [hd7, hd6, hd5, hd4, hd3, hd2, hd1]; exact ha3) hf7 (by simp)
  have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
      (hd : dm₁ = ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
      (h1 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh₁)
      (h2 : bioOffDmemPreserved cid dm₁ sh₁ sh₂) =>
      bioOffDmemPreserved_trans'' (by intro a; rw [hd]) hf h1 h2
  have hfl4' : sh4.filter = shared₀.filter := by rw [hfl4, hfl3, hfl2, hfl1]
  have h04 := htr (by rw [hd3, hd2, hd1]) (by rw [hfl3, hfl2, hfl1])
    (htr (by rw [hd2, hd1]) (by rw [hfl2, hfl1]) (htr (by rw [hd1]) hfl1 hoff1 hoff2) hoff3) hoff4
  have h08 := htr (by rw [hd7, hd6, hd5, hd4, hd3, hd2, hd1]) (by rw [hfl7, hfl6, hfl5, hfl4'])
    (htr (by rw [hd6, hd5, hd4, hd3, hd2, hd1]) (by rw [hfl6, hfl5, hfl4'])
      (htr (by rw [hd5, hd4, hd3, hd2, hd1]) (by rw [hfl5, hfl4'])
        (htr (by rw [hd4, hd3, hd2, hd1]) hfl4' h04 hoff5) hoff6) hoff7) hoff8
  refine ⟨c8, sh8, ks8, ?_, hR8, hpc8.trans (pcAt_eq' rfl),
    by rw [hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1], hf8,
    fun f hf =>
      by rw [hf8o f hf, hf7o f hf, hf6o f hf, hf5o f hf, hf4o f hf, hf3o f hf, hf2o f hf,
          hf1o f hf],
    by rw [hev8, hev7, hev6, hev5, hev4, hev3, hev2, hev1],
    by rw [hfl8, hfl7, hfl6, hfl5, hfl4'], h08⟩
  have hc := coreIoExec_chain (coreIoExec_chain (coreIoExec_chain (coreIoExec_chain
    (coreIoExec_chain (coreIoExec_chain (coreIoExec_chain hE0 hE1) hE2) hE3) hE4) hE5) hE6) hE7
  intro clks hlen
  exact coreIoExec_castPcs (hc clks (by simpa [feMulPushZeroPcs] using hlen))
    (by simp [feMulPushZeroPcs])

private theorem feMulPopU_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 639))
    (hfifo : (shared₀.fifos.get cid).entries = [u0, u1, u2, u3, u4, u5, u6, u7]) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = feMulPopUPcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [ .fifoPop cid u0, .fifoPop cid u1, .fifoPop cid u2, .fifoPop cid u3
          , .fifoPop cid u4, .fifoPop cid u5, .fifoPop cid u6, .fifoPop cid u7 ] feMulPopUPcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 647) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs = (((((((ks₀.data.regs.set .s0 u0).set .s1 u1).set .gp u2).set .tp u3).set
        .x26 u4).set .x27 u5).set .a1 u6).set .a2 u7 ∧
      (shared'.fifos.get cid).entries = [] ∧
      (shared'.fifos.get cid).lastRead = u7 ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    cP0, cP1, cP2, cP3, cP4, cP5, cP6, cP7, _, _⟩ := c23_feMul_wrap_chks cid hcid
  obtain ⟨c1, sh1, ks1, hE0, hR1, hpc1, hr1, hdm1, hf1, _, hf1o, hev1, hfl1, hoff1⟩ :=
    step_popFifo_add_ex hrel₀ hpc₀ (Or.inl rfl) cP0 (by decide) (by decide) (by decide) hfifo
  obtain ⟨c2, sh2, ks2, hE1, hR2, hpc2, hr2, hdm2, hf2, _, hf2o, hev2, hfl2, hoff2⟩ :=
    step_popFifo_add_ex hR1 (hpc1.trans (pcAt_eq' rfl)) (Or.inl rfl) cP1 (by decide) (by decide)
      (by decide) hf1
  obtain ⟨c3, sh3, ks3, hE2, hR3, hpc3, hr3, hdm3, hf3, _, hf3o, hev3, hfl3, hoff3⟩ :=
    step_popFifo_add_ex hR2 (hpc2.trans (pcAt_eq' rfl)) (Or.inl rfl) cP2 (by decide) (by decide)
      (by decide) hf2
  obtain ⟨c4, sh4, ks4, hE3, hR4, hpc4, hr4, hdm4, hf4, _, hf4o, hev4, hfl4, hoff4⟩ :=
    step_popFifo_add_ex hR3 (hpc3.trans (pcAt_eq' rfl)) (Or.inl rfl) cP3 (by decide) (by decide)
      (by decide) hf3
  obtain ⟨c5, sh5, ks5, hE4, hR5, hpc5, hr5, hdm5, hf5, _, hf5o, hev5, hfl5, hoff5⟩ :=
    step_popFifo_add_ex hR4 (hpc4.trans (pcAt_eq' rfl)) (Or.inl rfl) cP4 (by decide) (by decide)
      (by decide) hf4
  obtain ⟨c6, sh6, ks6, hE5, hR6, hpc6, hr6, hdm6, hf6, _, hf6o, hev6, hfl6, hoff6⟩ :=
    step_popFifo_add_ex hR5 (hpc5.trans (pcAt_eq' rfl)) (Or.inl rfl) cP5 (by decide) (by decide)
      (by decide) hf5
  obtain ⟨c7, sh7, ks7, hE6, hR7, hpc7, hr7, hdm7, hf7, _, hf7o, hev7, hfl7, hoff7⟩ :=
    step_popFifo_add_ex hR6 (hpc6.trans (pcAt_eq' rfl)) (Or.inl rfl) cP6 (by decide) (by decide)
      (by decide) hf6
  obtain ⟨c8, sh8, ks8, hE7, hR8, hpc8, hr8, hdm8, hf8, hlr8, hf8o, hev8, hfl8, hoff8⟩ :=
    step_popFifo_add_ex hR7 (hpc7.trans (pcAt_eq' rfl)) (Or.inl rfl) cP7 (by decide) (by decide)
      (by decide) hf7
  have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
      (hd : dm₁ = ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
      (h1 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh₁)
      (h2 : bioOffDmemPreserved cid dm₁ sh₁ sh₂) =>
      bioOffDmemPreserved_trans'' (by intro a; rw [hd]) hf h1 h2
  have hfl4' : sh4.filter = shared₀.filter := by rw [hfl4, hfl3, hfl2, hfl1]
  have h04 := htr (by rw [hdm3, hdm2, hdm1]) (by rw [hfl3, hfl2, hfl1])
    (htr (by rw [hdm2, hdm1]) (by rw [hfl2, hfl1]) (htr hdm1 hfl1 hoff1 hoff2) hoff3) hoff4
  have h08 := htr (by rw [hdm7, hdm6, hdm5, hdm4, hdm3, hdm2, hdm1])
    (by rw [hfl7, hfl6, hfl5, hfl4'])
    (htr (by rw [hdm6, hdm5, hdm4, hdm3, hdm2, hdm1]) (by rw [hfl6, hfl5, hfl4'])
      (htr (by rw [hdm5, hdm4, hdm3, hdm2, hdm1]) (by rw [hfl5, hfl4'])
        (htr (by rw [hdm4, hdm3, hdm2, hdm1]) hfl4' h04 hoff5) hoff6) hoff7) hoff8
  refine ⟨c8, sh8, ks8, ?_, hR8, hpc8.trans (pcAt_eq' rfl),
    by rw [hdm8, hdm7, hdm6, hdm5, hdm4, hdm3, hdm2, hdm1],
    by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; simp only [RegFile.get_x0, BitVec.zero_add],
    hf8, hlr8,
    fun f hf =>
      by rw [hf8o f hf, hf7o f hf, hf6o f hf, hf5o f hf, hf4o f hf, hf3o f hf, hf2o f hf,
          hf1o f hf],
    by rw [hev8, hev7, hev6, hev5, hev4, hev3, hev2, hev1],
    by rw [hfl8, hfl7, hfl6, hfl5, hfl4'], h08⟩
  have hc := coreIoExec_chain (coreIoExec_chain (coreIoExec_chain (coreIoExec_chain
    (coreIoExec_chain (coreIoExec_chain (coreIoExec_chain hE0 hE1) hE2) hE3) hE4) hE5) hE6) hE7
  intro clks hlen
  exact coreIoExec_castPcs (hc clks (by simpa [feMulPopUPcs] using hlen)) (by simp [feMulPopUPcs])

private theorem feMul_epilFold_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp sp' outPtr ra u0 u1 u2' u3 u4 u5 u6 u7 c8v : BitVec 32} {oldWs : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 639))
    (hsp'Def : sp' = sp - 12#32)
    (hspAl : isAligned .W32 sp = true) (hoAl : isAligned .W32 outPtr = true)
    (hraEven : ra.getLsbD 0 = false) (hoL : oldWs.length = 8)
    (hsp : ks₀.data.regs.get .sp = sp')
    (ha5 : ks₀.data.regs.get .a5 = c8v)
    (hmem : ks₀.data.dmem =⋆ WordsAt outPtr oldWs ⋆
      Eq ((UInt32.ofBitVec ra).At sp') ⋆
      Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32)) ⋆ R)
    (hfifo : (shared₀.fifos.get cid).entries = [u0, u1, u2', u3, u4, u5, u6, u7]) :
    let res := lazyFoldAddWords u0 u1 u2' u3 u4 u5 u6 u7 c8v
    let pcs := ((feMulPopUPcs ++ blockPcs 0#32 (2 * 647) feMulEpilPost) ++
      [BitVec.ofNat 32 (2 * 650)]) ++ lazyFoldAddPcs
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (ops : List BioIoOp),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' ops pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt outPtr res ⋆
        Eq ((UInt32.ofBitVec ra).At sp') ⋆
        Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32)) ⋆ R) ∧
      ks'.data.regs.get .a0 = outPtr ∧
      ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .ra = ra ∧
      (shared'.fifos.get cid).entries = [] ∧
      (shared'.fifos.get cid).lastRead = u7 ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  intro res pcs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cEpil, cTailJ⟩ :=
    c23_feMul_wrap_chks cid hcid
  have hsp'Al : isAligned .W32 sp' = true := by
    have h : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 12) := by
      rw [hsp'Def, BitVec.sub_eq_add_neg]; rfl
    rw [h]; exact isAligned_w32_add hspAl (2 ^ 32 - 12) (by decide)
  have hspBack : sp' + (12 : Int64).toBitVec.setWidth 32 = sp := by
    rw [hsp'Def, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have : (-(12#32 : BitVec 32) + (12 : Int64).toBitVec.setWidth 32) = 0#32 := by decide
    rw [this, BitVec.add_zero]
  have h0Eq : ∀ x : BitVec 32, x + (0 : Int64).toBitVec.setWidth 32 = x := fun x => by
    change x + 0#32 = x; exact BitVec.add_zero x
  have h4Eq : ∀ x : BitVec 32, x + (4 : Int64).toBitVec.setWidth 32 = x + 4#32 := fun _ => rfl
  obtain ⟨cp, shp, ksp, hEp, hRp, hpcp, hdmp, hrp, hfp, hlrp, hfpo, hevp, hflp, hoffp⟩ :=
    feMulPopU_io hcid hrel₀ hpc₀ hfifo
  have hlocp : BioLocalSramDom ksp.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdmp])
  obtain ⟨c12, sh12, ks12, hE12, hR12,
    ⟨hpc12, hdm12, hs0_12, hs1_12, hgp_12, htp_12, hx26_12, hx27_12, ha1_12, ha2_12,
      ha5_12, hra_12, ha0_12, hsp_12⟩, _, hoff12⟩ :=
    step_pureSL hRp hlocp hpcp cEpil (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 650) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .s0 = u0 ∧ ms.data.regs.get .s1 = u1 ∧
      ms.data.regs.get .gp = u2' ∧ ms.data.regs.get .tp = u3 ∧
      ms.data.regs.get .x26 = u4 ∧ ms.data.regs.get .x27 = u5 ∧
      ms.data.regs.get .a1 = u6 ∧ ms.data.regs.get .a2 = u7 ∧
      ms.data.regs.get .a5 = c8v ∧ ms.data.regs.get .ra = ra ∧
      ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .sp = sp) (by
      unfold feMulEpilPost
      have hsp_p : ksp.data.regs.get .sp = sp' := by rw [hrp]; rget_simp; exact hsp
      have ha5_p : ksp.data.regs.get .a5 = c8v := by rw [hrp]; rget_simp; exact ha5
      refine sl_lw (v := ra)
        (R := WordsAt outPtr oldWs ⋆ Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32)) ⋆ R)
        (by rw [hsp_p, h0Eq, hdmp]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hsp_p, h0Eq]; exact hsp'Al) fun r1 hr1' => ?_
      refine sl_lw (v := outPtr)
        (R := WordsAt outPtr oldWs ⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32)) ⋆ R)
        (by rw [hr1']; rget_simp; rw [hsp_p, h4Eq, hdmp]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hr1']; rget_simp; rw [hsp_p, h4Eq]; exact isAligned_w32_add hsp'Al 4 (by decide))
        fun r2 hr2' => ?_
      refine sl_addi (v := sp) (by rw [hr2', hr1']; rget_simp; rw [hsp_p]; exact hspBack)
        fun r3 hr3' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq' rfl, hdmp,
        by rw [hr3', hr2', hr1', hrp]; rget_simp, by rw [hr3', hr2', hr1', hrp]; rget_simp,
        by rw [hr3', hr2', hr1', hrp]; rget_simp, by rw [hr3', hr2', hr1', hrp]; rget_simp,
        by rw [hr3', hr2', hr1', hrp]; rget_simp, by rw [hr3', hr2', hr1', hrp]; rget_simp,
        by rw [hr3', hr2', hr1', hrp]; rget_simp, by rw [hr3', hr2', hr1', hrp]; rget_simp,
        by rw [hr3', hr2', hr1']; rget_simp; exact ha5_p,
        by rw [hr3', hr2', hr1']; rget_simp, by rw [hr3', hr2']; rget_simp,
        by rw [hr3']; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh12f, hsh12e, hsh12fl⟩ := coreIoExec_comm_nil hE12
  have hloc12 : BioLocalSramDom ks12.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm12])
  obtain ⟨c13, sh13, ks13, hE13, hR13, hpc13, hr13, hdm13, _, hoff13⟩ :=
    step_pureJal hR12 hloc12 hpc12 cTailJ (tgtOff := 0x0164) (by decide) (by decide)
  have ⟨hsh13f, hsh13e, hsh13fl⟩ := coreIoExec_comm_nil hE13
  rw [RegFile.set_x0] at hr13
  have hloc13 : BioLocalSramDom ks13.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm13, hdm12])
  have hFoldCt := lazyFoldAdd_ct
    (R := Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32)) ⋆ R)
    hoAl hraEven hoL ks13.data.regs ks13.data.dmem ks13.data.csrs []
    (by rw [hr13]; exact ha0_12) (by rw [hr13]; exact hra_12)
    (by rw [hdm13, hdm12]; exact (congrFun (by ac_rfl) _).mp hmem)
  have hResEq : lazyFoldAddWords (ks13.data.regs.get .s0) (ks13.data.regs.get .s1)
      (ks13.data.regs.get .gp) (ks13.data.regs.get .tp) (ks13.data.regs.get .x26)
      (ks13.data.regs.get .x27) (ks13.data.regs.get .a1) (ks13.data.regs.get .a2)
      (ks13.data.regs.get .a5) = res := by
    rw [hr13, hs0_12, hs1_12, hgp_12, htp_12, hx26_12, hx27_12, ha1_12, ha2_12, ha5_12]
  rw [hResEq] at hFoldCt
  have hks13 : (⟨⟨⟨ks13.data.regs, ks13.data.dmem, ks13.data.csrs⟩, pcAt 0x0008#32 0x15c⟩,
      []⟩ : MachineStateCT 32) = ⟨ks13, []⟩ := by
    cases ks13 with | mk d pc => cases d; dsimp only at hpc13; rw [hpc13]; rfl
  rw [hks13] at hFoldCt
  let Qfold : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
    (ms.data.dmem =⋆ WordsAt outPtr res ⋆
      Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32)) ⋆ R) ∧
    ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧
    L = lazyFoldAddLeak outPtr ra
  have hevF : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt sharedFieldImg 0x0008#32 pc) ∧ Qfold st.ms L)
      ⟨ks13, []⟩ :=
    eventually_trans _ _ _ _ hFoldCt fun st h => .done _
      ⟨lazyFoldAddLeak outPtr ra, h.2.2.2.2.2, lazyFoldAddLeak_fetchPure outPtr ra,
        ⟨h.1, (congrFun (by ac_rfl) _).mp h.2.1, h.2.2.1,
         by rw [h.2.2.2.1, hr13]; exact hsp_12, h.2.2.2.2.1, rfl⟩⟩
  obtain ⟨LF, cF, shF, ksF, hEF, hRF, ⟨hpcF, hdmF, ha0F, hspF, hraF, rfl⟩, hdomF, hoffF⟩ :=
    coreIoExec_of_eventually_subimage_fetchPure (P := Qfold)
      (sharedFieldImg_subimage_text hcid) hR13 hloc13 hevF
  rw [fetchPcsOfLeak_lazyFoldAddLeak] at hEF
  have ⟨hshFf, hshFe, hshFfl⟩ := coreIoExec_comm_nil hEF
  have hoffAll : bioOffDmemPreserved cid ks₀.data.dmem shared₀ shF :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm13, hdm12]) (by rw [hsh13fl, hsh12fl, hflp])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm12]) (by rw [hsh12fl, hflp])
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdmp]) hflp hoffp hoff12) hoff13) hoffF
  exact ⟨cF, shF, ksF, _,
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hEp hE12) hE13) hEF,
    hRF, hpcF, hdmF, ha0F, hspF, hraF,
    by rw [hshFf, hsh13f, hsh12f]; exact hfp,
    by rw [hshFf, hsh13f, hsh12f]; exact hlrp,
    fun f hf => by rw [hshFf, hsh13f, hsh12f, hfpo f hf],
    by rw [hshFe, hsh13e, hsh12e, hevp],
    by rw [hshFfl, hsh13fl, hsh12fl, hflp],
    fun a => by rw [hdomF a, hdm13, hdm12], hoffAll⟩

/-- **Shared Core 2 & 3 `CoreIoExec` Contract for `fe_mul` (`0x01c0`).**
Uses ONLY core `cid`'s private FIFO (`x18` on C2, `x19` on C3) starting and ending EMPTY,
leaving all other FIFOs, events, and memory frames untouched! -/
theorem feMul_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp outPtr aPtr bPtr ra s0Old s1Old s2Old : BitVec 32}
    {oldWs as_ bs : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 224))
    (hspAl : isAligned .W32 sp = true) (hoAl : isAligned .W32 outPtr = true)
    (haAl : isAligned .W32 aPtr = true) (hbAl : isAligned .W32 bPtr = true)
    (haNe0 : aPtr ≠ 0#32) (hraEven : ra.getLsbD 0 = false)
    (hoL : oldWs.length = 8) (haL : as_.length = 8) (hbL : bs.length = 8)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = outPtr)
    (ha1 : ks₀.data.regs.get .a1 = aPtr) (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt outPtr oldWs ⋆
      Eq ((UInt32.ofBitVec s0Old).At (sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec s1Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec s2Old).At (sp - 4#32)) ⋆ R)
    (haSlot : FrameRead8 outPtr oldWs R aPtr as_)
    (hbSlot : FrameRead8 outPtr oldWs R bPtr bs)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (res : List (BitVec 32)) (u7 : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = feMulPcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPush cid u7, .fifoPop cid u7] feMulPcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      res.length = 8 ∧
      evalWords32 res = feLazyMul (evalWords32 as_) (evalWords32 bs) ∧
      evalWords32 res < 2 ^ 256 ∧
      evalWords32 res % p256 = montMul (evalWords32 as_) (evalWords32 bs) ∧
      (ks'.data.dmem =⋆ WordsAt outPtr res ⋆
        Eq ((UInt32.ofBitVec ra).At (sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec outPtr).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp - 4#32)) ⋆ R) ∧
      ks'.data.regs.get .a0 = outPtr ∧
      ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .ra = ra ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  match as_, haL with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    obtain ⟨cProl, _, _, _, _, _, _, _, _, cLiA0,
      cBeqA1, cP2Set, cJmpP2, cMvA5, _, _, _, _, _, _, _, _, _, _⟩ :=
      c23_feMul_wrap_chks cid hcid
    let sp' := sp - 12#32
    have hsp'Al : isAligned .W32 sp' = true := by
      have h : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 12) := by
        dsimp only [sp']; rw [BitVec.sub_eq_add_neg]; rfl
      rw [h]; exact isAligned_w32_add hspAl (2 ^ 32 - 12) (by decide)
    have hsp'Eq : sp + (-12 : Int64).toBitVec.setWidth 32 = sp' := by
      dsimp only [sp']; rw [BitVec.sub_eq_add_neg]; rfl
    have hsp4 : sp' + 4#32 = sp - 8#32 := by
      dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have hsp8 : sp' + 8#32 = sp - 4#32 := by
      dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have h0Eq : ∀ x : BitVec 32, x + (0 : Int64).toBitVec.setWidth 32 = x := fun x => by
      change x + 0#32 = x; exact BitVec.add_zero x
    have h4Eq : ∀ x : BitVec 32, x + (4 : Int64).toBitVec.setWidth 32 = x + 4#32 := fun _ => rfl
    have h8Eq : ∀ x : BitVec 32, x + (8 : Int64).toBitVec.setWidth 32 = x + 8#32 := fun _ => rfl
    -- 1. Prologue (0x01c0..0x01ca)
    obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, hdom1, hoff1⟩ :=
      step_pureSL hrel₀ hlocal₀ hpc₀ cProl (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 229) ∧
        (ms.data.dmem =⋆ WordsAt outPtr oldWs ⋆
          Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
          Eq ((UInt32.ofBitVec aPtr).At (sp' + 8#32)) ⋆ R) ∧
        ms.data.regs = (ks₀.data.regs.set .sp sp').set .a3 0#32) (by
        unfold feMulProlBody
        rw [← hsp4, ← hsp8] at hmem
        refine sl_addi (v := sp') (by rw [hsp]; exact hsp'Eq) fun r1 hr1' => ?_
        refine sl_sw (old := UInt32.ofBitVec s0Old)
          (R := WordsAt outPtr oldWs ⋆ Eq ((UInt32.ofBitVec s1Old).At (sp' + 4#32)) ⋆
            Eq ((UInt32.ofBitVec s2Old).At (sp' + 8#32)) ⋆ R)
          (by rw [hr1']; rget_simp; rw [h0Eq]; exact (congrFun (by ac_rfl) _).mp hmem)
          (by rw [hr1']; rget_simp; rw [h0Eq]; exact hsp'Al) fun d1 hd1 => ?_
        rw [show r1.get .sp + (0 : Int64).toBitVec.setWidth 32 =
          sp' by rw [hr1']; rget_simp; exact h0Eq _,
            show r1.get .ra = ra by rw [hr1']; rget_simp; exact hra] at hd1
        refine sl_sw (old := UInt32.ofBitVec s1Old)
          (R := WordsAt outPtr oldWs ⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆
            Eq ((UInt32.ofBitVec s2Old).At (sp' + 8#32)) ⋆ R)
          (by rw [hr1']; rget_simp; rw [h4Eq]; exact (congrFun (by ac_rfl) _).mp hd1)
          (by
            rw [hr1']; rget_simp; rw [h4Eq]; exact isAligned_w32_add hsp'Al 4
              (by decide)) fun d2 hd2 => ?_
        rw [show r1.get .sp + (4 : Int64).toBitVec.setWidth 32 =
          sp' + 4#32 by rw [hr1']; rget_simp; rfl,
            show r1.get .a0 = outPtr by rw [hr1']; rget_simp; exact ha0] at hd2
        refine sl_sw (old := UInt32.ofBitVec s2Old)
          (R := WordsAt outPtr oldWs ⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆
            Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆ R)
          (by rw [hr1']; rget_simp; rw [h8Eq]; exact (congrFun (by ac_rfl) _).mp hd2)
          (by
            rw [hr1']; rget_simp; rw [h8Eq]; exact isAligned_w32_add hsp'Al 8
              (by decide)) fun d3 hd3 => ?_
        rw [show r1.get .sp + (8 : Int64).toBitVec.setWidth 32 =
          sp' + 8#32 by rw [hr1']; rget_simp; rfl,
            show r1.get .a1 = aPtr by rw [hr1']; rget_simp; exact ha1] at hd3
        refine sl_addi (v := 0#32) (by rw [hr1']; rget_simp; rfl) fun r2 hr2' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq' rfl, (congrFun
          (by ac_rfl) _).mp hd3, by rw [hr2', hr1']⟩, ?_⟩
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
    have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
    have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
    -- 2. Push 8 zeros + li a0, 0
    obtain ⟨cz, shz, ksz, hEz, hRz, hpcz, hdz, hfz, hfzo, hevz, hflz, hoffz⟩ :=
      feMulPushZeros_io hcid hR1 hpc1 (by rw [hr1]; rget_simp) (by rw [hsh1f]; exact hfEmpty)
    have hlocz : BioLocalSramDom ksz.data.dmem := bioLocalSramDom_of_iff hloc1
      (by intro a; rw [hdz])
    obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, hr2⟩, _, hoff2⟩ :=
      step_pureSL hRz hlocz hpcz cLiA0 (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 238) ∧ ms.data.dmem = ks1.data.dmem ∧
        ms.data.regs = ks1.data.regs.set .a0 0#32) (by
        refine sl_addi (v := 0#32) (by rget_simp; rfl) fun r1 hr1' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq' rfl, by change ksz.data.dmem = _; rw [hdz],
          by dsimp only; rw [hr1']; change ksz.data.regs.set _ _ = _; rw [hdz]⟩, ?_⟩
        simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
    have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
    have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1
      (by intro a; rw [hdm2])
    have hdm1' : ks1.data.dmem =⋆ WordsAt outPtr oldWs ⋆
        (Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
         Eq ((UInt32.ofBitVec aPtr).At (sp' + 8#32))) ⋆ R := (congrFun (by ac_rfl) _).mp hdm1
    have ⟨hAlo, _⟩ := frameRead8_split4 hdm1' haSlot
    have hB8 : Words8In ks1.data.dmem bPtr bs :=
      frameRead8_to_words8In (R := (Eq ((UInt32.ofBitVec ra).At sp') ⋆
        Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
        Eq ((UInt32.ofBitVec aPtr).At (sp' + 8#32))) ⋆ R) ((congrFun (by ac_rfl) _).mp hdm1)
        ⟨hbSlot.1, hbSlot.2.imp id fun ⟨R', hR'⟩ => ⟨(Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
          Eq ((UInt32.ofBitVec aPtr).At (sp' + 8#32))) ⋆ R', by rw [hR']; ac_rfl⟩⟩
    -- 3. Pass 1: c1cPassMul_io + montRed4_io
    rcases hPM1 : c1cPassMul a0 a1 a2 a3 bs (List.replicate 8 0#32) with ⟨s1, c1w⟩
    have hPM1L := c1cPassMul_spec a0 a1 a2 a3 hbL (show (List.replicate 8 0#32).length = 8 from rfl)
    rw [hPM1] at hPM1L
    match s1, hPM1L.1, c1w, hPM1L.2.1 with
    | [s10, s11, s12, s13, s14, s15, s16, s17], _, [c10, c11, c12, c13], _ =>
      have hp1 := c1cPassMul_io hcid hR2 hloc2 hpc2 haAl hbAl hbL
        (show (List.replicate 8 0#32).length = 8 from rfl)
        (by rw [hr2]; rget_simp; rw [hr1]; rget_simp; exact ha1)
        (by rw [hr2]; rget_simp; rw [hr1]; rget_simp; exact ha2)
        (hdm2 ▸ hAlo) (hdm2 ▸ hB8) (by rw [hsh2f]; exact hfz)
      rw [hPM1] at hp1
      obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, ha0_3, ha2_3, ht0_3, ht1_3, ht2_3, hx26_3,
        hf3, hf3o, hev3, hfl3, _, hoff3⟩ := hp1
      have hloc3 : BioLocalSramDom ks3.data.dmem :=
        bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm3, hdm2])
      rcases hMR1 : montRed4Words s10 s11 s12 s13 s14 s15 s16 s17 c10 c11 c12 c13 0#32 with ⟨w1,
        w8_1⟩
      have hmr1 := montRed4_io (a1Saved := aPtr) (t0 := c10) (t1 := c11) (t2 := c12) (x26 := c13)
        (w8 := 0#32)
        (Rstk := WordsAt outPtr oldWs ⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆ R)
        hcid hR3 hloc3 hpc3 hsp'Al
        (by rw [hsp3, hr2]; rget_simp; rw [hr1]; rget_simp)
        (by rw [ha0_3, hr2]; rget_simp) ha2_3 ht0_3 ht1_3 ht2_3 hx26_3
        (by rw [hdm3, hdm2]; exact (congrFun (by ac_rfl) _).mp hdm1) hf3
      rw [hMR1] at hmr1
      obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hdm4, hsp4', ha2_4, ha1_4, ha0_4, hf4, hf4o, hev4,
        hfl4, _, hoff4⟩ := hmr1
      have hloc4 : BioLocalSramDom ks4.data.dmem :=
        bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm4, hdm3, hdm2])
      -- 4. Loop back to Pass 2
      obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hd5, _, hoff5⟩ :=
        step_pureBeq hR4 hloc4 hpc4 cBeqA1 (tgtOff := 2 * 638) (by decide) (by decide)
      have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
      have hpc5' : ks5.pc = pcAt 0#32 (2 * 634) := by
        rw [hpc5, ha1_4, RegFile.get_x0, show (aPtr == 0#32) = false from beq_false_of_ne haNe0]
        exact pcAt_eq' rfl
      have hloc5 : BioLocalSramDom ks5.data.dmem :=
        bioLocalSramDom_of_iff hloc1 (by intro a; rw [hd5, hdm4, hdm3, hdm2])
      obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, hr6⟩, hdom6, hoff6⟩ :=
        step_pureSL hR5 hloc5 hpc5' cP2Set (P := fun ms =>
          ms.pc = pcAt 0#32 (2 * 636) ∧
          (ms.data.dmem =⋆ WordsAt outPtr oldWs ⋆
            Eq ((UInt32.ofBitVec ra).At sp') ⋆
            Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
            Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32)) ⋆ R) ∧
          ms.data.regs = ks5.data.regs.set .a1 (aPtr + 16#32)) (by
          unfold feMulP2Setup
          have ha1_5 : ks5.data.regs.get .a1 = aPtr := by rw [hd5]; exact ha1_4
          have hsp_5 : ks5.data.regs.get .sp = sp' := by rw [hd5]; exact hsp4'
          have hdm5 : ks5.data.dmem = ks1.data.dmem := by rw [hd5, hdm4, hdm3, hdm2]
          refine sl_addi (v := aPtr + 16#32) (by
            change ks5.data.regs.get .a1 + _ = _; rw [ha1_5]; rfl) fun r1 hr1' => ?_
          refine sl_sw (old := UInt32.ofBitVec aPtr)
            (R := WordsAt outPtr oldWs ⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆
              Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆ R)
            (by rw [hr1']; rget_simp
                change ks5.data.dmem =⋆ Eq ((UInt32.ofBitVec aPtr).At (ks5.data.regs.get .sp +
                  _)) ⋆ _
                rw [hsp_5, h8Eq, hdm5]; exact (congrFun (by ac_rfl) _).mp hdm1)
            (by rw [hr1']; rget_simp
                change isAligned .W32 (ks5.data.regs.get .sp + _) = true
                rw [hsp_5, h8Eq]; exact isAligned_w32_add hsp'Al 8 (by decide))
            fun d1 hd1 => ?_
          rw [show r1.get .sp + (8 : Int64).toBitVec.setWidth 32 = sp' + 8#32 by
                rw [hr1']; rget_simp; change ks5.data.regs.get .sp + _ = _; rw [hsp_5]; rfl,
              show r1.get .x0 = 0#32 by rw [hr1']; rget_simp] at hd1
          refine execStraightLineCT_nil ⟨⟨pcAt_eq' rfl, (congrFun (by ac_rfl) _).mp hd1, hr1'⟩, ?_⟩
          repeat rw [fetchPcsOfLeak_append]
          simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
      have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
      have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
      obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
        step_pureJal hR6 hloc6 hpc6 cJmpP2 (tgtOff := 2 * 238) (by decide) (by decide)
      have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
      rw [RegFile.set_x0] at hr7
      have hloc7 : BioLocalSramDom ks7.data.dmem :=
        bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm7])
      -- 5. Pass 2: c1cPassMul_io + montRed4_io
      have hdm6' : ks6.data.dmem =⋆ WordsAt outPtr oldWs ⋆
          (Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
           Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32))) ⋆ R := (congrFun (by ac_rfl) _).mp hdm6
      have ⟨_, hAhi6⟩ := frameRead8_split4 hdm6' haSlot
      have hB8_6 : Words8In ks6.data.dmem bPtr bs :=
        frameRead8_to_words8In (R := (Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32))) ⋆ R) ((congrFun (by ac_rfl) _).mp hdm6)
          ⟨hbSlot.1, hbSlot.2.imp id fun ⟨R', hR'⟩ => ⟨(Eq ((UInt32.ofBitVec ra).At sp') ⋆
            Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆
            Eq ((UInt32.ofBitVec 0#32).At (sp' + 8#32))) ⋆ R', by rw [hR']; ac_rfl⟩⟩
      have hw1L : w1.length = 8 := by
        have h := montRed4Words_spec s10 s11 s12 s13 s14 s15 s16 s17 c10 c11 c12 c13 0#32
          (by decide)
        rw [hMR1] at h; exact h.1
      rcases hPM2 : c1cPassMul a4 a5 a6 a7 bs w1 with ⟨s2, c2w⟩
      have hPM2L := c1cPassMul_spec a4 a5 a6 a7 hbL hw1L
      rw [hPM2] at hPM2L
      match s2, hPM2L.1, c2w, hPM2L.2.1 with
      | [s20, s21, s22, s23, s24, s25, s26, s27], _, [c20, c21, c22, c23], _ =>
        have hp2 := c1cPassMul_io hcid hR7 hloc7 hpc7
          (isAligned_w32_add haAl 16 (by decide)) hbAl hbL hw1L
          (by rw [hr7, hr6]; rget_simp)
          (by rw [hr7, hr6]; rget_simp; rw [hd5]; exact ha2_4)
          (hdm7 ▸ hAhi6) (hdm7 ▸ hB8_6) (by rw [hsh7f, hsh6f, hsh5f]; exact hf4)
        rw [hPM2] at hp2
        obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hdm8, hsp8', ha0_8, ha2_8, ht0_8, ht1_8, ht2_8,
          hx26_8, hf8, hf8o, hev8, hfl8, _, hoff8⟩ := hp2
        have hloc8 : BioLocalSramDom ks8.data.dmem :=
          bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm8, hdm7])
        rcases hMR2 : montRed4Words s20 s21 s22 s23 s24 s25 s26 s27 c20 c21 c22 c23 w8_1 with ⟨u2,
          c8v⟩
        have hu2L : u2.length = 8 := by
          have hw8_1_le : w8_1.toNat ≤ 1 := by
            have hR1 := montRed4Words_spec s10 s11 s12 s13 s14 s15 s16 s17 c10 c11 c12 c13 0#32
              (by decide)
            rw [hMR1] at hR1
            have hR1E := hR1.2
            have hZ8 : evalWords32 (List.replicate 8 0#32) = 0 := by decide
            have haLo : evalWords32 [a0, a1, a2, a3] =
                evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] % 2 ^ 128 := by
              have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
              simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]; omega
            have hP1E := hPM1L.2.2
            rw [hZ8, Nat.zero_add, haLo] at hP1E
            simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at hR1E
            rw [hP1E] at hR1E
            have ⟨_, hW1Lt⟩ := feLazyMulPass1_le_max
              (a := evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32_8_lt hbL)
            change evalWords32 w1 + 2 ^ 256 * w8_1.toNat =
              feLazyMulPass1 (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) at hR1E
            omega
          have h := montRed4Words_spec s20 s21 s22 s23 s24 s25 s26 s27 c20 c21 c22 c23 w8_1 hw8_1_le
          rw [hMR2] at h; exact h.1
        match u2, hu2L with
        | [u0, u1, u2', u3, u4, u5, u6, u7], _ =>
          have hmr2 := montRed4_io (a1Saved := 0#32) (t0 := c20) (t1 := c21) (t2 := c22)
            (x26 := c23) (w8 := w8_1)
            (Rstk := WordsAt outPtr oldWs ⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆
              Eq ((UInt32.ofBitVec outPtr).At (sp' + 4#32)) ⋆ R)
            hcid hR8 hloc8 hpc8 hsp'Al
            (by rw [hsp8', hr7, hr6]; rget_simp; rw [hd5]; exact hsp4')
            (by rw [ha0_8, hr7, hr6]; rget_simp; rw [hd5]; exact ha0_4)
            ha2_8 ht0_8 ht1_8 ht2_8 hx26_8
            (by rw [hdm8, hdm7]; exact (congrFun (by ac_rfl) _).mp hdm6) hf8
          rw [hMR2] at hmr2
          obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, hdm9, hsp9, ha2_9, ha1_9, ha0_9, hf9, hf9o, hev9,
            hfl9, _, hoff9⟩ := hmr2
          have hloc9 : BioLocalSramDom ks9.data.dmem :=
            bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm9, hdm8, hdm7])
          -- 6. Exit branch + mv a5, a0 + pop u0..u7 + epilogue + j 0x0164
          obtain ⟨c10, sh10, ks10, hE10, hR10, hpc10, hd10, _, hoff10⟩ :=
            step_pureBeq hR9 hloc9 hpc9 cBeqA1 (tgtOff := 2 * 638) (by decide) (by decide)
          have ⟨hsh10f, hsh10e, hsh10fl⟩ := coreIoExec_comm_nil hE10
          have hpc10' : ks10.pc = pcAt 0#32 (2 * 638) := by rw [hpc10, ha1_9, RegFile.get_x0]; rfl
          have hloc10 : BioLocalSramDom ks10.data.dmem :=
            bioLocalSramDom_of_iff hloc6 (by intro a; rw [hd10, hdm9, hdm8, hdm7])
          obtain ⟨c11, sh11, ks11, hE11, hR11, ⟨hpc11, hdm11, hr11⟩, _, hoff11⟩ :=
            step_pureSL hR10 hloc10 hpc10' cMvA5 (P := fun ms =>
              ms.pc = pcAt 0#32 (2 * 639) ∧ ms.data.dmem = ks6.data.dmem ∧
              ms.data.regs = ks10.data.regs.set .a5 c8v) (by
              refine sl_add (v := c8v) (by
                rw [RegFile.get_x0, BitVec.zero_add]
                change ks10.data.regs.get .a0 = c8v; rw [hd10]; exact ha0_9)
                fun r1 hr1' => ?_
              refine execStraightLineCT_nil ⟨⟨pcAt_eq' rfl,
                by change ks10.data.dmem = _; rw [hd10, hdm9, hdm8, hdm7], hr1'⟩, ?_⟩
              simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
          have ⟨hsh11f, hsh11e, hsh11fl⟩ := coreIoExec_comm_nil hE11
          have hloc11 : BioLocalSramDom ks11.data.dmem :=
            bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm11])
          let res := lazyFoldAddWords u0 u1 u2' u3 u4 u5 u6 u7 c8v
          obtain ⟨cF, shF, ksF, _, hEF, hRF, hpcF, hdmF, ha0F, hspF, hraF,
              hfp, hlrp, hfpo, hevp, hflp, hdomF, hoffF⟩ :=
            feMul_epilFold_io (sp' := sp') (c8v := c8v) (R := R) hcid hR11 hloc11 hpc11
              rfl hspAl hoAl hraEven hoL
              (by rw [hr11]; rget_simp; rw [hd10]; exact hsp9)
              (by rw [hr11]; rget_simp)
              (by rw [hdm11]; exact (congrFun (by ac_rfl) _).mp hdm6)
              (by rw [hsh11f, hsh10f]; exact hf9)
          have hResSpec : res.length = 8 ∧
              evalWords32 res = feLazyMul (evalWords32 [a0, a1, a2, a3, a4, a5, a6,
                a7]) (evalWords32 bs) ∧
              evalWords32 res < 2 ^ 256 ∧
              evalWords32 res % p256 =
                montMul (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) := by
            have hEqW : res = feMulWords [a0, a1, a2, a3, a4, a5, a6, a7] bs := by
              simp only [feMulWords, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD, hPM1, hMR1, hPM2, hMR2]; rfl
            rw [hEqW]; exact evalWords32_feMulWords rfl hbL
          have hshFEq : (shF.fifos.get cid).entries = [] ∧ (shF.fifos.get cid).lastRead = u7 ∧
              (∀ f : FifoId, f ≠ cid → shF.fifos.get f = shared₀.fifos.get f) ∧
              shF.eventBits = shared₀.eventBits ∧ shF.filter = shared₀.filter :=
            ⟨hfp, hlrp,
             fun f hf => by
               rw [hfpo f hf, hsh11f, hsh10f, hf9o f hf, hf8o f hf,
                 hsh7f, hsh6f, hsh5f, hf4o f hf, hf3o f hf, hsh2f, hfzo f hf, hsh1f],
             by rw [hevp, hsh11e, hsh10e, hev9, hev8, hsh7e, hsh6e, hsh5e,
               hev4, hev3, hsh2e, hevz, hsh1e],
             by rw [hflp, hsh11fl, hsh10fl, hfl9, hfl8, hsh7fl, hsh6fl,
               hsh5fl, hfl4, hfl3, hsh2fl, hflz, hsh1fl]⟩
          have hExecAll : ∀ clks : List (BitVec 30), clks.length = feMulPcs.length →
              CoreIoExec cid core₀ shared₀ clks cF shF [.fifoPush cid u7,
                .fifoPop cid u7] feMulPcs := by
            have hz := coreIoExec_chain_nilR (coreIoExec_chain_nilL hE1 hEz) hE2
            have hp12 := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
              (coreIoExec_chain (coreIoExec_chain hz hE3) hE4) hE5) hE6) hE7
            have hp22 := coreIoExec_chain_nilR (coreIoExec_chain_nilR
              (coreIoExec_chain (coreIoExec_chain hp12 hE8) hE9) hE10) hE11
            have hpAll := coreIoExec_chain hp22 hEF
            have h237 : blockPcs 0#32 (2 * 237) [(2, ⟨.ADDI .a0 .x0 (.int64 0)⟩)] =
                [BitVec.ofNat 32 (2 * 237)] := by simp only [blockPcs, BitVec.zero_add]
            have h638 : blockPcs 0#32 (2 * 638) [(2, ⟨.ADD .a5 .x0 .a0⟩)] =
                [BitVec.ofNat 32 (2 * 638)] := by simp only [blockPcs, BitVec.zero_add]
            have hPcs : (((((((((((blockPcs 0#32 (2 * 224) feMulProlBody ++ feMulPushZeroPcs) ++
                blockPcs 0#32 (2 * 237) [(2, ⟨.ADDI .a0 .x0 (.int64 0)⟩)]) ++ c1cPassMulPcs) ++
                montRed4Pcs) ++ [BitVec.ofNat 32 (2 * 632)]) ++
                blockPcs 0#32 (2 * 634) feMulP2Setup) ++ [BitVec.ofNat 32 (2 * 636)]) ++
                c1cPassMulPcs) ++ montRed4Pcs) ++ [BitVec.ofNat 32 (2 * 632)]) ++
                blockPcs 0#32 (2 * 638) [(2, ⟨.ADD .a5 .x0 .a0⟩)]) ++
                (((feMulPopUPcs ++ blockPcs 0#32 (2 * 647) feMulEpilPost) ++
                  [BitVec.ofNat 32 (2 * 650)]) ++ lazyFoldAddPcs) = feMulPcs := by
              rw [h237, h638]
              simp only [feMulPcs, List.append_assoc, List.cons_append, List.nil_append]
            intro clks hlen
            have hraw := coreIoExec_castPcs (hpAll clks (by rw [hPcs]; exact hlen)) hPcs
            have hcomm := hraw.comm_eq
            have hpr := applyBioIoOps_preserves shared₀
            exact { hraw with comm_eq :=
              (sharedCommStateEq_privFifo hfEmpty hshFEq.1 hshFEq.2.1
                hshFEq.2.2.1 hshFEq.2.2.2.1 (hcomm.2.2.1.trans (hpr _).1)
                (hcomm.2.2.2.1.trans (hpr _).2.1) hshFEq.2.2.2.2
                (hcomm.2.2.2.2.2.trans (hpr _).2.2)) }
          have hdomAll : ∀ a, a ∈ ksF.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by
            rw [hdomF a, hdm11, hdom6 a, hd5, hdm4, hdm3, hdm2, hdom1 a]
          have hoffAll : bioOffDmemPreserved cid ks₀.data.dmem shared₀ shF := by
            have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
                (hd : ∀ a, a ∈ dm₁ ↔ a ∈ ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
                (h1 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh₁)
                (h2 : bioOffDmemPreserved cid dm₁ sh₁ sh₂) =>
                bioOffDmemPreserved_trans'' hd hf h1 h2
            have fz : shz.filter = shared₀.filter := by rw [hflz, hsh1fl]
            have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, fz]
            have f5 : sh5.filter = shared₀.filter := by rw [hsh5fl, hfl4, hfl3, f2]
            have f7 : sh7.filter = shared₀.filter := by rw [hsh7fl, hsh6fl, f5]
            have f10 : sh10.filter = shared₀.filter := by rw [hsh10fl, hfl9, hfl8, f7]
            have f11 : sh11.filter = shared₀.filter := by rw [hsh11fl, f10]
            have hdom6' : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by
              rw [hdom6, hd5, hdm4, hdm3, hdm2, hdom1]
            have hz := htr hdom1 hsh1fl hoff1 hoffz
            have h2 := htr (fun a => by rw [hdz, hdom1]) fz hz hoff2
            have h3 := htr (fun a => by rw [hdm2, hdom1]) f2 h2 hoff3
            have h4 := htr (fun a => by rw [hdm3, hdm2, hdom1]) (by rw [hfl3, f2]) h3 hoff4
            have h5 := htr (fun a =>
              by rw [hdm4, hdm3, hdm2, hdom1]) (by rw [hfl4, hfl3, f2]) h4 hoff5
            have h6 := htr (fun a => by rw [hd5, hdm4, hdm3, hdm2, hdom1]) f5 h5 hoff6
            have h7 := htr hdom6' (by rw [hsh6fl, f5]) h6 hoff7
            have h8 := htr (fun a => by rw [hdm7, hdom6']) f7 h7 hoff8
            have h9 := htr (fun a => by rw [hdm8, hdm7, hdom6']) (by rw [hfl8, f7]) h8 hoff9
            have h10 := htr (fun a =>
              by rw [hdm9, hdm8, hdm7, hdom6']) (by rw [hfl9, hfl8, f7]) h9 hoff10
            have h11 := htr (fun a => by rw [hd10, hdm9, hdm8, hdm7, hdom6']) f10 h10 hoff11
            exact htr (fun a => by rw [hdm11, hdom6']) f11 h11 hoffF
          rw [hsp4, hsp8] at hdmF
          exact ⟨cF, shF, ksF, res, u7, hExecAll, hRF, hpcF, hResSpec.1, hResSpec.2.1,
            hResSpec.2.2.1,
            hResSpec.2.2.2, hdmF, ha0F, hspF, hraF, hshFEq.1, hshFEq.2.2.1, hshFEq.2.2.2.1,
            hshFEq.2.2.2.2, hdomAll, hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
