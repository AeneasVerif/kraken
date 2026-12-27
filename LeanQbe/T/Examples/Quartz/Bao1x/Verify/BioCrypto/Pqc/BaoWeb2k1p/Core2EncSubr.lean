/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2EncSpec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

noncomputable def encFlagAt (kind : Fin 4) (biasMode buf cmpMode : Bool)
    (st : Fin 392 → BitVec 32) (expWs : List (BitVec 32)) (initFlag : BitVec 32) (m : Nat) :
    BitVec 32 :=
  let d := core2KindD kind
  let encWs := byteEncodeWords d (core2EncPoly kind biasMode buf st)
  if cmpMode then
    (List.range (bitWriterWords d m)).foldl
      (fun acc w => acc ||| (expWs.getD w 0#32 ^^^ encWs.getD w 0#32)) initFlag
  else initFlag

def encInv (kind : Fin 4) (biasMode buf cmpMode : Bool)
    (st : Fin 392 → BitVec 32) (expWs : List (BitVec 32)) (initFlag : BitVec 32)
    (sh₀ : BioSharedState) (i : Nat) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  let d := core2KindD kind
  let g := core2EncPoly kind biasMode buf st
  let base := polyBufWordOff buf
  ∃ acc,
    c.trapped = false ∧ c.pendingWb = none ∧
    c.pc = (if i = 256 then 0x634#32 else 0x5e8#32) ∧
    c.regs.get .x2 = 0x09e0#32 ∧ c.regs.get .x3 = 3329#32 ∧
    c.regs.get .x4 = BitVec.ofNat 32 (32 - d) ∧
    c.regs.get .x5 = BitVec.ofNat 32 d ∧
    c.regs.get .x6 = core2EncMulK kind ∧
    (kind.val ≠ 3 → c.regs.get .x7 = core2EncAddK kind biasMode) ∧
    c.regs.get .x8 = acc ∧
    c.regs.get .x9 = BitVec.ofNat 32 (bitWriterNbits d i) ∧
    c.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * base + i)) ∧
    c.regs.get .x11 = polyBufAddr buf + 512#32 ∧
    (c.eventMask == 0#32) = !cmpMode ∧
    BitWriterInv d g i acc ∧
    Core2ImemLoaded sh.imems ∧
    readBioWords 2 sh 0x09e0#32 392 =
      List.ofFn (c2StackSet st ⟨3, by decide⟩
                                        (encFlagAt kind biasMode buf cmpMode st expWs initFlag i)) ∧
    (sh.fifos.get ⟨2, by decide⟩).entries = [] ∧
    (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh.fifos.get f' = sh₀.fifos.get f') ∧
    sh.eventBits = sh₀.eventBits ∧ sh.fifoEvents = sh₀.fifoEvents

theorem enc_end_step {kind : Fin 4} {biasMode buf cmpMode : Bool}
    {st : Fin 392 → BitVec 32} {expWs : List (BitVec 32)} {initFlag : BitVec 32}
    {sh₀ : BioSharedState} {i : Nat} (hi : i < 256)
    {cM : BioCoreState} {shM : BioSharedState} {acc' : BitVec 32}
    (hntM : cM.trapped = false) (hnpM : cM.pendingWb = none) (hpcM : cM.pc = 0x630#32)
    (h2M : cM.regs.get .x2 = 0x09e0#32) (h3M : cM.regs.get .x3 = 3329#32)
    (h4M : cM.regs.get .x4 = BitVec.ofNat 32 (32 - core2KindD kind))
    (h5M : cM.regs.get .x5 = BitVec.ofNat 32 (core2KindD kind))
    (h6M : cM.regs.get .x6 = core2EncMulK kind)
    (h7M : kind.val ≠ 3 → cM.regs.get .x7 = core2EncAddK kind biasMode)
    (h8M : cM.regs.get .x8 = acc')
    (h9M : cM.regs.get .x9 = BitVec.ofNat 32 (bitWriterNbits (core2KindD kind) (i + 1)))
    (h10M : cM.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + (i + 1))))
    (h11M : cM.regs.get .x11 = polyBufAddr buf + 512#32)
    (h27M : (cM.eventMask == 0#32) = !cmpMode)
    (hbwM : BitWriterInv (core2KindD kind) (core2EncPoly kind biasMode buf st) (i + 1) acc')
    (himM : Core2ImemLoaded shM.imems)
    (hstM : readBioWords 2 shM 0x09e0#32 392 =
      List.ofFn (c2StackSet st ⟨3, by decide⟩
                                        (encFlagAt kind biasMode buf cmpMode st expWs initFlag (i +
                                          1))))
    (hEmpM : (shM.fifos.get ⟨2, by decide⟩).entries = [])
    (hOthM : ∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → shM.fifos.get f' = sh₀.fifos.get f')
    (hevM : shM.eventBits = sh₀.eventBits) (hfevM : shM.fifoEvents = sh₀.fifoEvents) :
    ∃ c' sh', encInv kind biasMode buf cmpMode st expWs initFlag sh₀ (i + 1) c' sh' ∧
      Core2StreamExec cM shM c' sh' [] [] [] [0x630#32] := by
  let base := polyBufWordOff buf
  let flagAt := encFlagAt kind biasMode buf cmpMode st expWs initFlag
  have hbne : (cM.toScratchRegFile.get .x10 != cM.toScratchRegFile.get .x11) =
      decide (i + 1 ≠ 256) := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
      BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h10M, h11M]
    dsimp only [polyBufAddr, base]
    by_cases he : i + 1 = 256
    · rw [he]; simp only [ne_eq, not_true_eq_false, decide_false]; cases buf <;> decide
    · have hne : 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + (i + 1))) ≠
          0x09e0#32 + BitVec.ofNat 32 (4 * polyBufWordOff buf) + 512#32 := by
        intro h; have h1 := congrArg BitVec.toNat h
        cases buf <;> (simp only [polyBufWordOff, BitVec.toNat_add,
          BitVec.toNat_ofNat] at h1; omega)
      simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
  have bEnd := c2_step_branch (d := ⟨cM.toScratchRegFile,
      mkCore2Mem (c2StackSet st ⟨3, by decide⟩ (flagAt (i + 1))), {}⟩) (tgt := 0x5e8)
    (taken := decide (i + 1 ≠ 256)) (by decide) (by decide) (by decide)
    (c2_fd 0x630 4 ⟨.BNE .x10 .x11 (.int64 (-72))⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x10, .x11, rfl, hbne⟩)) (by decide)
  have hPcN : (if decide (i + 1 ≠ 256) = true then 0x5e8 else 0x630 + 4) =
      if i + 1 = 256 then 0x634 else 0x5e8 := by by_cases h : i + 1 = 256 <;> simp [h]
  rw [hPcN] at bEnd
  obtain ⟨c', sh', hEx', hnt', hnp', hpc', hreg', _, h27', him', hst', hfif', hev', hfev'⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by by_cases h : i + 1 = 256 <;> simp [h])
      hntM hnpM hpcM himM hstM bEnd
      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
        (c2LeakSafe_cons trivial c2LeakSafe_nil))
  have hpcEq : c'.pc = if i + 1 = 256 then 0x634#32 else 0x5e8#32 := by
    rw [hpc']; by_cases h : i + 1 = 256 <;> simp [h]
  have hRegEq : ∀ r : Reg, r.toNat < 16 → c'.regs.get r = cM.regs.get r := fun r hlt => by
    rw [hreg' r hlt, BioCoreState.toScratchRegFile_get_lt16 _ hlt]
  refine ⟨c', sh', ⟨acc', hnt', hnp', hpcEq,
    by rw [hRegEq .x2 (by decide), h2M], by rw [hRegEq .x3 (by decide), h3M],
    by rw [hRegEq .x4 (by decide), h4M], by rw [hRegEq .x5 (by decide), h5M],
    by rw [hRegEq .x6 (by decide), h6M], fun hn => by rw [hRegEq .x7 (by decide), h7M hn],
    by rw [hRegEq .x8 (by decide), h8M], by rw [hRegEq .x9 (by decide), h9M],
    by rw [hRegEq .x10 (by decide), h10M], by rw [hRegEq .x11 (by decide), h11M],
    by rw [h27', BioCoreState.toScratchRegFile_get_x27, h27M], hbwM, him', hst',
    by rw [hfif']; exact hEmpM, fun f' hf' => by rw [hfif']; exact hOthM f' hf',
    hev'.trans hevM, hfev'.trans hfevM⟩,
    by simpa only [fetchPcsOfLeak] using Core2StreamExec.coreBurst hEx' core2SafeOps_nil⟩

theorem enc_sh_step {kind : Fin 4} {biasMode buf cmpMode : Bool}
    {st : Fin 392 → BitVec 32} {expWs : List (BitVec 32)} {initFlag : BitVec 32}
    {sh₀ : BioSharedState} {i : Nat} {v : BitVec 32}
    (hi : i < 256)
    (hEm : bitWriterEmits (core2KindD kind) i = true)
    (hBw2 : BitWriterInv (core2KindD kind) (core2EncPoly kind biasMode buf st) (i + 1)
      (v >>> (32 - bitWriterNbits (core2KindD kind) i)))
    {cS : BioCoreState} {shS : BioSharedState}
    (hntS : cS.trapped = false) (hnpS : cS.pendingWb = none) (hpcS : cS.pc = 0x624#32)
    (h2S : cS.regs.get .x2 = 0x09e0#32) (h3S : cS.regs.get .x3 = 3329#32)
    (h4S : cS.regs.get .x4 = BitVec.ofNat 32 (32 - core2KindD kind))
    (h5S : cS.regs.get .x5 = BitVec.ofNat 32 (core2KindD kind))
    (h6S : cS.regs.get .x6 = core2EncMulK kind)
    (h7S : kind.val ≠ 3 → cS.regs.get .x7 = core2EncAddK kind biasMode)
    (h9S : cS.regs.get .x9 = BitVec.ofNat 32 (bitWriterNbits (core2KindD kind) i + core2KindD kind))
    (h10S : cS.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + (i + 1))))
    (h11S : cS.regs.get .x11 = polyBufAddr buf + 512#32)
    (h13S : cS.regs.get .x13 = v) (h27S : (cS.eventMask == 0#32) = !cmpMode)
    (himS : Core2ImemLoaded shS.imems)
    (hstS : readBioWords 2 shS 0x09e0#32 392 =
      List.ofFn (c2StackSet st ⟨3, by decide⟩
                                        (encFlagAt kind biasMode buf cmpMode st expWs initFlag (i +
                                          1))))
    (hEmpS : (shS.fifos.get ⟨2, by decide⟩).entries = [])
    (hOthS : ∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → shS.fifos.get f' = sh₀.fifos.get f')
    (hevS : shS.eventBits = sh₀.eventBits) (hfevS : shS.fifoEvents = sh₀.fifoEvents) :
    ∃ c' sh', encInv kind biasMode buf cmpMode st expWs initFlag sh₀ (i + 1) c' sh' ∧
      Core2StreamExec cS shS c' sh' [] [] [] [0x624#32, 0x628#32, 0x62c#32, 0x630#32] := by
  let d := core2KindD kind
  have hd12 : d ≤ 12 := (show ∀ k : Fin 4, core2KindD k ≤ 12 by decide) kind
  have hnb32 : bitWriterNbits d i < 32 := bitWriterNbits_lt32 d i
  have hge32 : 32 ≤ bitWriterNbits d i + d := by unfold bitWriterEmits at hEm; simpa using hEm
  have hnbNext : bitWriterNbits d (i + 1) = bitWriterNbits d i + d - 32 := by
    rw [bitWriterNbits_succ d i hd12, hEm]; rfl
  let flagAt := encFlagAt kind biasMode buf cmpMode st expWs initFlag
  let stNext := c2StackSet st ⟨3, by decide⟩ (flagAt (i + 1))
  have q0 := c2_step_imm (d := ⟨cS.toScratchRegFile, mkCore2Mem stNext, {}⟩) (rd := .x9)
    (v := BitVec.ofNat 32 (bitWriterNbits d (i + 1))) (by decide)
    (c2_fd 0x624 4 ⟨.ADDI .x9 .x9 (.int64 (-32))⟩ (by decide +kernel))
    (Or.inl ⟨.x9, -32, rfl, by
      rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h9S, hnbNext]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h32 : (BitVec.setWidth 32 (Int64.toBitVec (-32))).toNat = 2 ^ 32 - 32 := by decide
      rw [h32]; dsimp only [d] at hnb32 hd12 hge32 ⊢; omega⟩)
  let rq1 := cS.toScratchRegFile.set .x9 (BitVec.ofNat 32 (bitWriterNbits d (i + 1)))
  have q1 := c2_step_alu3 (d := ⟨rq1, mkCore2Mem stNext, {}⟩) (rd := .x15)
    (v := BitVec.ofNat 32 (32 - bitWriterNbits d i)) (by decide)
    (c2_fd 0x628 4 ⟨.SUB .x15 .x5 .x9⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x5, .x9, rfl, by
      dsimp only [rq1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
        h5S, hnbNext]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega⟩))
  let rq2 := rq1.set .x15 (BitVec.ofNat 32 (32 - bitWriterNbits d i))
  have hShMod : (32 - bitWriterNbits d i) % 32 = 32 - bitWriterNbits d i := by omega
  have q2 := c2_step_alu3 (d := ⟨rq2, mkCore2Mem stNext, {}⟩) (rd := .x8)
    (v := v >>> (32 - bitWriterNbits d i)) (by decide)
    (c2_fd 0x62c 4 ⟨.SRL .x8 .x13 .x15⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x15, rfl, by
      dsimp only [rq2, rq1]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h13S, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 32 - bitWriterNbits d i < 2 ^ 32), hShMod]; rfl⟩))))))))
  let rq3 := rq2.set .x8 (v >>> (32 - bitWriterNbits d i))
  obtain ⟨cM, shM, hExM, hntM, hnpM, hpcM, hregM, _, h27M, himM, hstM, hfifM, hevM, hfevM⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntS hnpS hpcS himS hstS
      ((q0.trans q1).trans q2) (c2LeakSafe_check_events _ (by decide +kernel))
  have hrq3P : ∀ r : Reg, r.toNat < 16 → r ≠ .x8 → r ≠ .x9 → r ≠ .x15 →
      cM.regs.get r = cS.regs.get r := by
    intro r hlt h8 h9 h15; rw [hregM r hlt]; dsimp only [rq3, rq2, rq1]
    rw [RegFile.get_set_of_ne _ h8.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ h9.symm, BioCoreState.toScratchRegFile_get_lt16 _ hlt]
  obtain ⟨c', sh', hInv', hRunE⟩ := enc_end_step hi hntM hnpM hpcM
    (by rw [hrq3P .x2 (by decide) (by decide) (by decide) (by decide), h2S])
    (by rw [hrq3P .x3 (by decide) (by decide) (by decide) (by decide), h3S])
    (by rw [hrq3P .x4 (by decide) (by decide) (by decide) (by decide), h4S])
    (by rw [hrq3P .x5 (by decide) (by decide) (by decide) (by decide), h5S])
    (by rw [hrq3P .x6 (by decide) (by decide) (by decide) (by decide), h6S])
    (fun hn => by rw [hrq3P .x7 (by decide) (by decide) (by decide) (by decide), h7S hn])
    (by rw [hregM .x8 (by decide)]; exact RegFile.get_set_same _ (by decide) _)
    (by rw [hregM .x9 (by decide)]; dsimp only [rq3, rq2]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    (by rw [hrq3P .x10 (by decide) (by decide) (by decide) (by decide), h10S])
    (by rw [hrq3P .x11 (by decide) (by decide) (by decide) (by decide), h11S])
    (by rw [h27M]; dsimp only [rq3, rq2, rq1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_x27, h27S])
    hBw2 himM hstM (by rw [hfifM]; exact hEmpS)
    (fun f' hf' => by rw [hfifM]; exact hOthS f' hf')
    (hevM.trans hevS) (hfevM.trans hfevS)
  exact ⟨c', sh', hInv', by
    simpa only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append, List.append_nil,
      List.cons_append] using (Core2StreamExec.coreBurst hExM core2SafeOps_nil).trans hRunE⟩

theorem enc_emit_step {kind : Fin 4} {biasMode buf cmpMode : Bool}
    {st : Fin 392 → BitVec 32} {expWs : List (BitVec 32)} {initFlag : BitVec 32}
    {c1 : BioCoreState} {sh₀ sh1 : BioSharedState} {i : Nat} {v acc1 : BitVec 32}
    (hi : i < 256)
    (hEm : bitWriterEmits (core2KindD kind) i = true)
    (hBw1 : acc1 = byteEncodeWord (core2KindD kind) (core2EncPoly kind biasMode buf st)
      (bitWriterWords (core2KindD kind) i))
    (hBw2 : BitWriterInv (core2KindD kind) (core2EncPoly kind biasMode buf st) (i + 1)
      (v >>> (32 - bitWriterNbits (core2KindD kind) i)))
    (hnt1 : c1.trapped = false) (hnp1 : c1.pendingWb = none)
    (hpc1 : c1.pc = BitVec.ofNat 32 (if (!cmpMode) = true then 0x620 else 0x610 + 4))
    (h1_2 : c1.regs.get .x2 = 0x09e0#32) (h1_3 : c1.regs.get .x3 = 3329#32)
    (h1_4 : c1.regs.get .x4 = BitVec.ofNat 32 (32 - core2KindD kind))
    (h1_5 : c1.regs.get .x5 = BitVec.ofNat 32 (core2KindD kind))
    (h1_6 : c1.regs.get .x6 = core2EncMulK kind)
    (h1_7 : kind.val ≠ 3 → c1.regs.get .x7 = core2EncAddK kind biasMode)
    (h1_8 : c1.regs.get .x8 = acc1)
    (h1_9 : c1.regs.get .x9 = BitVec.ofNat 32 (bitWriterNbits (core2KindD kind) i +
      core2KindD kind))
    (h1_10 : c1.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * polyBufWordOff buf + (i +
      1))))
    (h1_11 : c1.regs.get .x11 = polyBufAddr buf + 512#32)
    (h1_13 : c1.regs.get .x13 = v) (h1_27 : (c1.eventMask == 0#32) = !cmpMode)
    (him1 : Core2ImemLoaded sh1.imems)
    (hst1M : readBioWords 2 sh1 0x09e0#32 392 =
      List.ofFn (c2StackSet st ⟨3, by decide⟩
                                        (encFlagAt kind biasMode buf cmpMode st expWs initFlag i)))
    (hEmp1 : (sh1.fifos.get ⟨2, by decide⟩).entries = [])
    (hOth1 : ∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh1.fifos.get f' = sh₀.fifos.get f')
    (hev1 : sh1.eventBits = sh₀.eventBits) (hfev1 : sh1.fifoEvents = sh₀.fifoEvents) :
    let d := core2KindD kind
    let g := core2EncPoly kind biasMode buf st
    let inE := if cmpMode then [(⟨2, by decide⟩, expWs.getD (bitWriterWords d i) 0#32)] else []
    let outE := if !cmpMode then [byteEncodeWord d g (bitWriterWords d i)] else []
    let pcsE := (if cmpMode then [0x614#32, 0x616#32, 0x618#32, 0x61a#32, 0x61c#32, 0x61e#32]
                 else [0x620#32]) ++ [0x624#32, 0x628#32, 0x62c#32, 0x630#32]
    ∃ c' sh' opsE,
      encInv kind biasMode buf cmpMode st expWs initFlag sh₀ (i + 1) c' sh' ∧
      Core2StreamExec c1 sh1 c' sh' inE outE opsE pcsE := by
  intro d g inE outE pcsE
  have hd1 : 1 ≤ d := (show ∀ k : Fin 4, 1 ≤ core2KindD k by decide) kind
  have hd12 : d ≤ 12 := (show ∀ k : Fin 4, core2KindD k ≤ 12 by decide) kind
  have hwNext : bitWriterWords d (i + 1) = bitWriterWords d i + 1 := by
    rw [bitWriterWords_succ d i hd12, hEm]; rfl
  let flagAt := encFlagAt kind biasMode buf cmpMode st expWs initFlag
  let stI := c2StackSet st ⟨3, by decide⟩ (flagAt i)
  let encWs := byteEncodeWords d g
  by_cases hCmp : cmpMode = true
  · simp only [hCmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    let wExp := expWs.getD (bitWriterWords d i) 0#32
    let shP : BioSharedState :=
      { sh1 with fifos := sh1.fifos.set ⟨2, by decide⟩ ((sh1.fifos.get ⟨2, by decide⟩).push wExp) }
    have hPush : Core2StreamExec c1 sh1 c1 shP [(⟨2, by decide⟩, wExp)] [] [] [] :=
      Core2StreamExec.peerPush (c := c1) (sh := sh1) (fid := ⟨2, by decide⟩) (v := wExp) (by decide)
        (by rw [hEmp1]; decide)
    have hEntP : (shP.fifos.get ⟨2, by decide⟩).entries = [wExp] := by
      dsimp only [shP]; rw [Vec4.get_set_same]; unfold BioFifo.push BioFifo.writable
      rw [hEmp1]
      simp only [List.length_nil, bioFifoDepth, show 0 < 9 by decide, decide_true,
        ↓reduceIte, List.nil_append]
    have hPopIo := fun clk => core2_io_fifoPop (c := c1) (sh := shP) (pc := 0x614) (sz := 2)
      (fid := ⟨2, by decide⟩) (rd := .x14) (v := wExp) (rest := [])
      (ins := ⟨.ADD .x14 .x0 .x18⟩) clk hnt1 hnp1 hpc1 him1
      (by decide +kernel) (Or.inr rfl) (by decide) (by decide) (by decide) hEntP
    let c2 : BioCoreState :=
      { c1 with pc := ((0x614#32 &&& ~~~1#32) + 2#32) &&& ~~~1#32, regs := c1.regs.set .x14 wExp }
    let sh2 : BioSharedState :=
      { shP with fifos := shP.fifos.set ⟨2, by decide⟩ (shP.fifos.get ⟨2, by decide⟩).pop.2 }
    have hExPop : ∀ clks : List (BitVec 30), clks.length = ([0x614#32] : List (BitVec 32)).length →
        CoreIoExec 2 c1 shP clks c2 sh2 [.fifoPop ⟨2, by decide⟩ wExp] [0x614#32] := by
      intro clks hlen; rcases clks with _ | ⟨clk, rest⟩
      · simp at hlen
      · cases rest with
        | cons _ _ => simp at hlen
        | nil => simpa only [hpc1] using (hPopIo clk).1
    have hSafePop : Core2SafeOps [.fifoPop ⟨2, by decide⟩ wExp] := (hPopIo 0#30).2.1
    have hpc2 : c2.pc = 0x616#32 := by dsimp only [c2]; decide
    have him2 : Core2ImemLoaded sh2.imems := by rw [(hPopIo 0#30).2.2.2.2.1]; exact him1
    have hst2 : readBioWords 2 sh2 0x09e0#32 392 = List.ofFn stI := hst1M
    have hc2Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x14 → c2.regs.get r = c1.regs.get r := by
      intro r hlt h14; dsimp only [c2]; rw [BioRegs.get_set_of_ne _ h14.symm]
    have hWlt : bitWriterWords d i < 8 * d := by
      unfold bitWriterWords
      have hmul : i * d < 256 * d := Nat.mul_lt_mul_of_pos_right hi (by omega)
      have hmul' : d * i < d * 256 := Nat.mul_lt_mul_of_pos_left hi (by omega)
      omega
    have hEncGet : encWs.getD (bitWriterWords d i) 0#32 = acc1 := by
      rw [hBw1]; dsimp only [encWs, byteEncodeWords]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hWlt]; rfl
    have hFlagNext : flagAt (i + 1) = flagAt i ||| (wExp ^^^ acc1) := by
      dsimp only [flagAt, encFlagAt, wExp, d, g, encWs] at hwNext hEncGet ⊢
      simp only [hCmp, ↓reduceIte, hwNext, List.range_succ,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hEncGet]
    have m0 := c2_step_alu3 (d := ⟨c2.toScratchRegFile, mkCore2Mem stI, {}⟩) (rd := .x14)
      (v := wExp ^^^ acc1) (by decide) (c2_fd 0x616 2 ⟨.XOR .x14 .x14 .x8⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x8, rfl, by
        rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hc2Pres .x8 (by decide) (by decide),
          h1_8]
        dsimp only [c2]; rw [BioRegs.get_set_same _ (by decide) (by decide)]⟩))))
    let rm1 := c2.toScratchRegFile.set .x14 (wExp ^^^ acc1)
    have hstI3 : stI ⟨3, by decide⟩ = flagAt i := by dsimp only [stI]; exact c2StackSet_same _ _ _
    have m1 := c2_step_lw_stack (regs := rm1) (st := stI) (csrs := {}) (idx := ⟨3, by decide⟩)
      (by decide) (c2_fd 0x618 2 ⟨.LW .x15
        { base := .x2, offset := .int64 12 }⟩ (by decide +kernel))
      (by dsimp only [rm1]; rw [RegFile.get_set_of_ne _ (by decide),
        BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
        hc2Pres .x2 (by decide) (by decide), h1_2]; decide)
    rw [hstI3] at m1; let rm2 := rm1.set .x15 (flagAt i)
    have m2 := c2_step_alu3 (d := ⟨rm2, mkCore2Mem stI, {}⟩) (rd := .x15)
      (v := flagAt (i + 1)) (by decide) (c2_fd 0x61a 2 ⟨.OR .x15 .x15 .x14⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x14, rfl, by
        dsimp only [rm2, rm1]; rw [RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
          hFlagNext]⟩)))))
    let rm3 := rm2.set .x15 (flagAt (i + 1))
    have m3 := c2_step_sw_stack (regs := rm3) (st := stI) (csrs := {}) (idx := ⟨3, by decide⟩)
      (by decide) (c2_fd 0x61c 2 ⟨.SW .x15
        { base := .x2, offset := .int64 12 }⟩ (by decide +kernel))
      (by dsimp only [rm3, rm2, rm1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
        hc2Pres .x2 (by decide) (by decide), h1_2]; decide)
    rw [RegFile.get_set_same _ (by decide)] at m3
    have hstSet : c2StackSet stI ⟨3, by decide⟩ (flagAt (i + 1)) =
        c2StackSet st ⟨3, by decide⟩ (flagAt (i + 1)) := by
      funext j; dsimp only [stI]; by_cases h : j = ⟨3, by decide⟩
      · subst h; rw [c2StackSet_same, c2StackSet_same]
      · rw [c2StackSet_ne _ h, c2StackSet_ne _ h, c2StackSet_ne _ h]
    rw [hstSet] at m3
    have m4 := c2_step_jal (d := ⟨rm3, mkCore2Mem (c2StackSet st ⟨3, by decide⟩ (flagAt (i + 1))),
        {}⟩) (tgt := 0x624) (by decide) (by decide) (by decide)
      (c2_fd 0x61e 2 ⟨.JAL .x0 (.int64 6)⟩ (by decide +kernel)) (by decide)
    rw [RegFile.set_x0] at m4
    obtain ⟨c3, sh3, hEx3, hnt3, hnp3, hpc3, hreg3, _, h27_3, him3, hst3, hfif3, hev3, hfev3⟩ :=
      c2Reach_to_coreIoExec (core₀ := c2) (by decide) (by decide) (by decide) hnt1 hnp1 hpc2
        him2 hst2 ((((m0.trans m1).trans m2).trans m3).trans m4)
        (c2LeakSafe_check_events _ (by decide +kernel))
    have hc3Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x14 → r ≠ .x15 →
        c3.regs.get r = c1.regs.get r := by
      intro r hlt h14 h15; rw [hreg3 r hlt]; dsimp only [rm3, rm2, rm1]
      rw [RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h15.symm,
        RegFile.get_set_of_ne _ h14.symm, BioCoreState.toScratchRegFile_get_lt16 _ hlt,
        hc2Pres r hlt h14]
    obtain ⟨c', sh', hInv', hRunSh⟩ := enc_sh_step hi hEm hBw2 hnt3 hnp3 hpc3
      (by rw [hc3Pres .x2 (by decide) (by decide) (by decide), h1_2])
      (by rw [hc3Pres .x3 (by decide) (by decide) (by decide), h1_3])
      (by rw [hc3Pres .x4 (by decide) (by decide) (by decide), h1_4])
      (by rw [hc3Pres .x5 (by decide) (by decide) (by decide), h1_5])
      (by rw [hc3Pres .x6 (by decide) (by decide) (by decide), h1_6])
      (fun hn => by rw [hc3Pres .x7 (by decide) (by decide) (by decide), h1_7 hn])
      (by rw [hc3Pres .x9 (by decide) (by decide) (by decide), h1_9])
      (by rw [hc3Pres .x10 (by decide) (by decide) (by decide), h1_10])
      (by rw [hc3Pres .x11 (by decide) (by decide) (by decide), h1_11])
      (by rw [hc3Pres .x13 (by decide) (by decide) (by decide), h1_13])
      (by rw [h27_3]; dsimp only [rm3, rm2, rm1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        BioCoreState.toScratchRegFile_get_x27, h1_27])
      him3 hst3
      (by rw [hfif3]; dsimp only [sh2]; rw [Vec4.get_set_same, BioFifo.pop, hEntP])
      (fun f' hf' => by
        rw [hfif3]; dsimp only [sh2, shP]
        rw [Vec4.get_set_of_ne _ hf'.symm, Vec4.get_set_of_ne _ hf'.symm, hOth1 f' hf'])
      (hev3.trans hev1) (hfev3.trans hfev1)
    have hTot := ((hPush.trans (Core2StreamExec.coreBurst hExPop hSafePop)).trans
      (Core2StreamExec.coreBurst hEx3 core2SafeOps_nil)).trans hRunSh
    exact ⟨c', sh', _, hInv', by
      simpa only [inE, outE, pcsE, hCmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append, List.append_nil,
        List.cons_append, List.append_assoc, wExp] using hTot⟩
  · have hCmpF : cmpMode = false := Bool.eq_false_iff.mpr hCmp
    simp only [hCmpF, Bool.not_false, ↓reduceIte] at hpc1
    have hPushIo := fun clk => core2_io_fifoPush2 (c := c1) (sh := sh1) (pc := 0x620) (sz := 4)
      (rs := .x8) (es := []) (ins := ⟨.ADDI .x18 .x8 (.int64 0)⟩) clk hnt1 hnp1 hpc1 him1
      (by decide +kernel) (Or.inl rfl) (by decide) hEmp1 (by decide)
    let c2 : BioCoreState := { c1 with pc := ((0x620#32 &&& ~~~1#32) + 4#32) &&& ~~~1#32 }
    let sh2 : BioSharedState :=
      { sh1 with fifos := sh1.fifos.set ⟨2, by decide⟩ ((sh1.fifos.get ⟨2, by decide⟩).push acc1) }
    have hExPush : ∀ clks : List (BitVec 30), clks.length = ([0x620#32] : List (BitVec 32)).length →
        CoreIoExec 2 c1 sh1 clks c2 sh2 [.fifoPush ⟨2, by decide⟩ acc1] [0x620#32] := by
      intro clks hlen; rcases clks with _ | ⟨clk, rest⟩
      · simp at hlen
      · cases rest with
        | cons _ _ => simp at hlen
        | nil => simpa only [hpc1, h1_8] using (hPushIo clk).1
    have hSafePush : Core2SafeOps [.fifoPush ⟨2, by decide⟩ acc1] := by
      simpa only [h1_8] using (hPushIo 0#30).2.1
    have hEnt2 : (sh2.fifos.get ⟨2, by decide⟩).entries = [acc1] := by
      dsimp only [sh2]; rw [Vec4.get_set_same]; unfold BioFifo.push BioFifo.writable
      rw [hEmp1]
      simp only [List.length_nil, bioFifoDepth, show 0 < 9 by decide, decide_true,
        ↓reduceIte, List.nil_append]
    let sh3 : BioSharedState :=
      { sh2 with fifos := sh2.fifos.set ⟨2, by decide⟩ (sh2.fifos.get ⟨2, by decide⟩).pop.2 }
    have hDrain : Core2StreamExec c2 sh2 c2 sh3 [] [acc1] [] [] :=
      Core2StreamExec.hostDrain2 (c := c2) (sh := sh2) (v := acc1) (rest := []) hEnt2
    have hpc2 : c2.pc = 0x624#32 := by dsimp only [c2]; decide
    have him3 : Core2ImemLoaded sh3.imems := by dsimp only [sh3, sh2]; exact him1
    have hFlagEq : flagAt (i + 1) = flagAt i := by dsimp only [flagAt, encFlagAt]; simp [hCmpF]
    have hst3 : readBioWords 2 sh3 0x09e0#32 392 =
        List.ofFn (c2StackSet st ⟨3, by decide⟩ (flagAt (i + 1))) := by
      rw [hFlagEq]; exact hst1M
    obtain ⟨c', sh', hInv', hRunSh⟩ := enc_sh_step (cS := c2) hi hEm hBw2 hnt1 hnp1 hpc2
      h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 h1_9 h1_10 h1_11 h1_13 h1_27 him3 hst3
      (by dsimp only [sh3]; rw [Vec4.get_set_same, BioFifo.pop, hEnt2])
      (fun f' hf' => by
        dsimp only [sh3, sh2]
        rw [Vec4.get_set_of_ne _ hf'.symm, Vec4.get_set_of_ne _ hf'.symm, hOth1 f' hf'])
      hev1 hfev1
    have hTot := ((Core2StreamExec.coreBurst hExPush hSafePush).trans hDrain).trans hRunSh
    rw [hBw1] at hTot
    exact ⟨c', sh', _, hInv', by
      simpa only [inE, outE, pcsE, hCmpF, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using hTot⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
