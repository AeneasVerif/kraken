/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeMulCompactPass

/-!
# Shared Relocatable `FE_MUL_COMPACT` Kernel (`P256.Ecdh3Bio.FeMulCompactKernel`)

Verifies the 620-byte shared-loop 4-limb-window `FE_MUL_COMPACT` Montgomery multiplication kernel
ONCE over `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`), with 1-line `SubImageAt` certificates
into BOTH `p256_ecdh_3core_c1@0x2e0` and `p256_ecdh_3core_c2@0x22c`, falling straight into
`.Lmont_red8_lazy`:
1. Pure `u32` `L_WMAC_PP`, `.Llmul_j0_tail`, and `L_P2_STEP` carry-chain arithmetic lemmas.
2. Generic `eval_wmac` and `lP2Step_spec` (reused for all 4 rotations in `.Llmul_4b`).
3. Single 4×8-limb pass lemma `lmulPass_spec` applied twice (`x.lo * y` then `x.hi * y`).
4. Full composition with `P256.Subr.MontKernels.montRed8Lazy_spec` yielding
   `out.val < 2^256 ∧ out.val % p256 = montMul x.val y.val` with secret-independent `LeakTrace`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

noncomputable def feMulCompactBodyLeak (base xPtr yPtr sp : BitVec 32) : LeakTrace 32 :=
  [LeakEvent.fetch (base + 0x38#32) 2,
   .fetch (base + 0x3a#32) 2, .store (sp + 64#32) .W32,
   .fetch (base + 0x3c#32) 2, .store (sp + 68#32) .W32,
   .fetch (base + 0x3e#32) 2, .store (sp + 72#32) .W32,
   .fetch (base + 0x40#32) 2, .store sp .W32,
   .fetch (base + 0x42#32) 2, .store (sp + 4#32) .W32,
   .fetch (base + 0x44#32) 2, .store (sp + 8#32) .W32,
   .fetch (base + 0x46#32) 2, .store (sp + 12#32) .W32,
   .fetch (base + 0x48#32) 2, .store (sp + 16#32) .W32,
   .fetch (base + 0x4a#32) 2, .store (sp + 20#32) .W32,
   .fetch (base + 0x4c#32) 2, .store (sp + 24#32) .W32,
   .fetch (base + 0x4e#32) 2, .store (sp + 28#32) .W32,
   .fetch (base + 0x50#32) 2, .fetch (base + 0x52#32) 2] ++
  lmulPassLeak base xPtr sp yPtr ++
  [LeakEvent.fetch (base + 0x240#32) 4, .fetch (base + 0x244#32) 4,
   .fetch (base + 0x248#32) 4, .branch false,
   .fetch (base + 0x24c#32) 2, .store (sp + 32#32) .W32,
   .fetch (base + 0x24e#32) 2, .store (sp + 36#32) .W32,
   .fetch (base + 0x250#32) 2, .store (sp + 40#32) .W32,
   .fetch (base + 0x252#32) 2, .store (sp + 44#32) .W32,
   .fetch (base + 0x254#32) 2, .load (sp + 72#32) .W32,
   .fetch (base + 0x256#32) 2, .fetch (base + 0x258#32) 4, .fetch (base + 0x25c#32) 4,
   .fetch (base + 0x260#32) 4, .jump] ++
  lmulPassLeak base (xPtr + 16#32) (sp + 16#32) yPtr ++
  [LeakEvent.fetch (base + 0x240#32) 4, .fetch (base + 0x244#32) 4,
   .fetch (base + 0x248#32) 4, .branch true,
   .fetch (base + 0x264#32) 2, .store (sp + 48#32) .W32,
   .fetch (base + 0x266#32) 2, .store (sp + 52#32) .W32,
   .fetch (base + 0x268#32) 2, .store (sp + 56#32) .W32,
   .fetch (base + 0x26a#32) 2]

/-- Factored prologue part 1 (`+0x38..+0x48`): allocate frame, save `ra/a0/a1`, zero `0..12(sp)`. -/
private theorem feMulCompactPrologue1_spec {subrBase sp0 outPtr xPtr yPtr : BitVec 32}
    {scratch : List (BitVec 32)} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true) (hlen : scratch.length = 20)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = outPtr)
    (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hmem : d.dmem =⋆ wordsAt (sp0 - 80#32) scratch ⋆ R) :
    let sp := sp0 - 80#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x48 ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a1 = xPtr ∧
        st.ms.data.regs.get .a2 = yPtr ∧
        (∃ (fr : List (BitVec 32)) (hfrLen : fr.length = 20),
          (∀ (i : Nat) (hi : i < 4), fr[i]'(by omega) = 0#32) ∧
          fr[16]'(by omega) = d.regs.get .ra ∧ fr[17]'(by omega) = outPtr ∧
          fr[18]'(by omega) = xPtr ∧ (st.ms.data.dmem =⋆ wordsAt sp fr ⋆ R)) ∧
        st.leak = tr ++
          [LeakEvent.fetch (subrBase + 0x38#32) 2,
           .fetch (subrBase + 0x3a#32) 2, .store (sp + 64#32) .W32,
           .fetch (subrBase + 0x3c#32) 2, .store (sp + 68#32) .W32,
           .fetch (subrBase + 0x3e#32) 2, .store (sp + 72#32) .W32,
           .fetch (subrBase + 0x40#32) 2, .store sp .W32,
           .fetch (subrBase + 0x42#32) 2, .store (sp + 4#32) .W32,
           .fetch (subrBase + 0x44#32) 2, .store (sp + 8#32) .W32,
           .fetch (subrBase + 0x46#32) 2, .store (sp + 12#32) .W32])
      ⟨⟨d, pcAt subrBase 0x38⟩, tr⟩ := by
  have hsz := feMulCompactSubr_size
  let sp := sp0 - 80#32
  have hspEq : sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp]
    have h80 : (-80 : Int64).toBitVec.setWidth 32 = -80#32 := rfl
    rw [h80, ← BitVec.sub_eq_add_neg sp0 80#32]
  have hspAl' : isAligned .W32 sp = true := hspEq ▸ isAligned_sub80 hspAl
  refine reloc_aluBlock_step [(2, .ADDI .sp .sp (.int64 (-80)))] hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h3a : 0x38 + blockByteSize [(2, .ADDI .sp .sp (.int64 (-80)))] = 0x3a := rfl
  rw [h3a]
  obtain ⟨rf1, hrf1⟩ : ∃ r, evalAluOps d.regs [(2, .ADDI .sp .sp (.int64 (-80)))] = r := ⟨_, rfl⟩
  have hrf1E : rf1.get .sp = sp ∧ rf1.get .ra = d.regs.get .ra ∧
      rf1.get .a0 = outPtr ∧ rf1.get .a1 = xPtr ∧ rf1.get .a2 = yPtr ∧ rf1.get .x0 = 0#32 := by
    rw [← hrf1]; dsimp only [evalAluOps, evalAluOp32]
    refine ⟨by rw [RegFile.get_set_same _ (by decide), hsp, hspEq],
      RegFile.get_set_of_ne _ (by decide) _, (RegFile.get_set_of_ne _ (by decide) _).trans ha0,
      (RegFile.get_set_of_ne _ (by decide) _).trans ha1,
      (RegFile.get_set_of_ne _ (by decide) _).trans ha2, rfl⟩
  rw [hrf1]
  refine sw_wordsAt_step (off := 0x3a) (sz := 2) (idx := 16) (rs2 := .ra)
    hal hfit (by omega) (by omega) hspAl' hrf1E.1 (decodeAt_of_hws (by decide) (by decide)) hmem
      fun dm1 h1 => ?_
  refine sw_wordsAt_step (off := 0x3c) (sz := 2) (idx := 17) (rs2 := .a0)
    hal hfit (by omega) (by simp [hlen]) hspAl' hrf1E.1 (decodeAt_of_hws (by decide) (by decide)) h1
      fun dm2 h2 => ?_
  refine sw_wordsAt_step (off := 0x3e) (sz := 2) (idx := 18) (rs2 := .a1)
    hal hfit (by omega) (by simp [hlen]) hspAl' hrf1E.1 (decodeAt_of_hws (by decide) (by decide)) h2
      fun dm3 h3 => ?_
  refine sw_wordsAt_step (off := 0x40) (sz := 2) (idx := 0) (rs2 := .x0)
    hal hfit (by omega) (by simp [hlen]) hspAl' hrf1E.1 (decodeAt_of_hws (by decide) (by decide)) h3
      fun dm4 h4 => ?_
  refine sw_wordsAt_step (off := 0x42) (sz := 2) (idx := 1) (rs2 := .x0)
    hal hfit (by omega) (by simp [hlen]) hspAl' hrf1E.1 (decodeAt_of_hws (by decide) (by decide)) h4
      fun dm5 h5 => ?_
  refine sw_wordsAt_step (off := 0x44) (sz := 2) (idx := 2) (rs2 := .x0)
    hal hfit (by omega) (by simp [hlen]) hspAl' hrf1E.1 (decodeAt_of_hws (by decide) (by decide)) h5
      fun dm6 h6 => ?_
  refine sw_wordsAt_step (off := 0x46) (sz := 2) (idx := 3) (rs2 := .x0)
    hal hfit (by omega) (by simp [hlen]) hspAl' hrf1E.1 (decodeAt_of_hws (by decide) (by decide)) h6
      fun dm7 h7 => ?_
  refine .done _ ⟨rfl, hrf1E.1, hrf1E.2.2.2.1, hrf1E.2.2.2.2.1,
    ⟨_, by simp [hlen], ?_, ?_, ?_, ?_, h7⟩, ?_⟩
  · intro i hi
    rcases i with _ | _ | _ | _ | i
    all_goals first | omega | (repeat first | (rw [List.getElem_set_self]; rfl) |
      (rw [List.getElem_set_ne (by omega)]))
  · repeat (rw [List.getElem_set_ne (by omega)])
    rw [List.getElem_set_self]; exact hrf1E.2.1
  · repeat (rw [List.getElem_set_ne (by omega)])
    rw [List.getElem_set_self]; exact hrf1E.2.2.1
  · repeat (rw [List.getElem_set_ne (by omega)])
    rw [List.getElem_set_self]; exact hrf1E.2.2.2.1
  · dsimp only [sp]; simp only [aluBlockLeak, List.append_assoc, List.cons_append, List.nil_append]
    have h0 : (sp0 - 80#32) + BitVec.ofNat 32 (4 * 0) = sp0 - 80#32 := by simp
    rw [h0]

/-- Factored prologue (`+0x38..+0x54`): allocate 80B frame, save `ra/a0/a1`, zero `0..28(sp)`. -/
private theorem feMulCompactPrologue_spec {subrBase sp0 outPtr xPtr yPtr : BitVec 32}
    {scratch : List (BitVec 32)} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true) (hlen : scratch.length = 20)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = outPtr)
    (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hmem : d.dmem =⋆ wordsAt (sp0 - 80#32) scratch ⋆ R) :
    let sp := sp0 - 80#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x54 ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a0 = xPtr ∧
        st.ms.data.regs.get .a1 = sp ∧ st.ms.data.regs.get .a2 = yPtr ∧
        (∃ (fr0 : List (BitVec 32)) (hfr0Len : fr0.length = 20),
          (∀ (i : Nat) (hi : i < 8), fr0[i]'(by omega) = 0#32) ∧
          fr0[16]'(by omega) = d.regs.get .ra ∧
          fr0[17]'(by omega) = outPtr ∧
          fr0[18]'(by omega) = xPtr ∧
          (st.ms.data.dmem =⋆ wordsAt sp fr0 ⋆ R)) ∧
        st.leak = tr ++
          [LeakEvent.fetch (subrBase + 0x38#32) 2,
           .fetch (subrBase + 0x3a#32) 2, .store (sp + 64#32) .W32,
           .fetch (subrBase + 0x3c#32) 2, .store (sp + 68#32) .W32,
           .fetch (subrBase + 0x3e#32) 2, .store (sp + 72#32) .W32,
           .fetch (subrBase + 0x40#32) 2, .store sp .W32,
           .fetch (subrBase + 0x42#32) 2, .store (sp + 4#32) .W32,
           .fetch (subrBase + 0x44#32) 2, .store (sp + 8#32) .W32,
           .fetch (subrBase + 0x46#32) 2, .store (sp + 12#32) .W32,
           .fetch (subrBase + 0x48#32) 2, .store (sp + 16#32) .W32,
           .fetch (subrBase + 0x4a#32) 2, .store (sp + 20#32) .W32,
           .fetch (subrBase + 0x4c#32) 2, .store (sp + 24#32) .W32,
           .fetch (subrBase + 0x4e#32) 2, .store (sp + 28#32) .W32,
           .fetch (subrBase + 0x50#32) 2, .fetch (subrBase + 0x52#32) 2])
      ⟨⟨d, pcAt subrBase 0x38⟩, tr⟩ := by
  have hsz := feMulCompactSubr_size
  let sp := sp0 - 80#32
  have hspEq : sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp]
    have h80 : (-80 : Int64).toBitVec.setWidth 32 = -80#32 := rfl
    rw [h80, ← BitVec.sub_eq_add_neg sp0 80#32]
  have hspAl' : isAligned .W32 sp = true := hspEq ▸ isAligned_sub80 hspAl
  refine eventually_trans _ _ _ _
    (feMulCompactPrologue1_spec hal hfit hspAl hlen hsp ha0 ha1 ha2 hmem) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hsp1, ha11, ha21, ⟨fr1, hfr1Len, hfr1Z, hfr1Ra, hfr1Out, hfr1X,
    hdm1⟩, hlk1⟩
  dsimp only at hpc1 hsp1 ha11 ha21 hfr1Len hfr1Z hfr1Ra hfr1Out hfr1X hdm1 hlk1
  subst hpc1 hlk1
  refine sw_wordsAt_step (off := 0x48) (sz := 2) (idx := 4) (rs2 := .x0)
    hal hfit (by omega) (by omega) hspAl' hsp1 (decodeAt_of_hws (by decide) (by decide)) hdm1
      fun dm8 h8 => ?_
  refine sw_wordsAt_step (off := 0x4a) (sz := 2) (idx := 5) (rs2 := .x0)
    hal hfit (by omega) (by simp [hfr1Len]) hspAl' hsp1 (decodeAt_of_hws (by decide) (by decide)) h8
      fun dm9 h9 => ?_
  refine sw_wordsAt_step (off := 0x4c) (sz := 2) (idx := 6) (rs2 := .x0)
    hal hfit (by omega) (by simp [hfr1Len]) hspAl' hsp1 (decodeAt_of_hws (by decide) (by decide)) h9
      fun dm10 h10 => ?_
  refine sw_wordsAt_step (off := 0x4e) (sz := 2) (idx := 7) (rs2 := .x0)
    hal hfit (by omega) (by simp [hfr1Len]) hspAl' hsp1 (decodeAt_of_hws (by decide) (by decide))
      h10 fun dm11 h11 => ?_
  let mvOps : List (Nat × Operation) := [(2, .ADD .a0 .x0 .a1), (2, .ADD .a1 .x0 .sp)]
  refine reloc_aluBlock_step mvOps hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h54 : 0x4e + 2 + blockByteSize mvOps = 0x54 := rfl
  rw [h54]
  have hmv : let rf2 := evalAluOps d1.regs mvOps
      rf2.get .sp = sp ∧ rf2.get .a0 = xPtr ∧ rf2.get .a1 = sp ∧ rf2.get .a2 = yPtr := by
    dsimp only [mvOps, evalAluOps, evalAluOp32]
    have hx0 : d1.regs.get .x0 = 0#32 := rfl
    refine ⟨by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp1],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hx0,
        BitVec.zero_add, ha11],
      by rw [RegFile.get_set_same _ (by decide), show (d1.regs.set .a0 _).get .x0 = 0#32 from rfl,
        BitVec.zero_add, RegFile.get_set_of_ne _ (by decide), hsp1],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha21]⟩
  refine .done _ ⟨rfl, hmv.1, hmv.2.1, hmv.2.2.1, hmv.2.2.2, ⟨_, by simp [hfr1Len], ?_, ?_, ?_, ?_,
    h11⟩, ?_⟩
  · intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hfr1Z 0 (by omega)
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hfr1Z 1 (by omega)
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hfr1Z 2 (by omega)
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hfr1Z 3 (by omega)
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega), List.getElem_set_self]; rfl
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_self]; rfl
    · rw [List.getElem_set_ne (by omega), List.getElem_set_self]; rfl
    · rw [List.getElem_set_self]; rfl
    · omega
  · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hfr1Ra
  · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hfr1Out
  · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hfr1X
  · dsimp only [sp]
    simp only [mvOps, aluBlockLeak, List.append_assoc, List.cons_append, List.nil_append]

private def fmcPdOps : List (Nat × Operation) :=
  [(4, .SUB .a3 .a1 .sp), (4, .ADDI .a3 .a3 (.int64 (-32)))]

private def fmcSetOps : List (Nat × Operation) :=
  [(2, .ADDI .a0 .a0 (.int64 16)), (4, .ADDI .a2 .a2 (.int64 (-16))),
   (4, .ADDI .a1 .sp (.int64 16))]

private theorem fmc_tail_dec :
    (decide (decodeHwsAluBlock feMulCompactHws (0x240 / 2) fmcPdOps.length = some fmcPdOps) &&
     decide (decodeHwsAt feMulCompactHws (0x248 / 2) = some (4, ⟨.BEQ .a3 .x0 (.int64 28)⟩)) &&
     decide (decodeHwsAt feMulCompactHws (0x24c / 2) = some (2, ⟨.SW .t0 ⟨.sp, .int64 32⟩⟩)) &&
     decide (decodeHwsAt feMulCompactHws (0x24e / 2) = some (2, ⟨.SW .t1 ⟨.sp, .int64 36⟩⟩)) &&
     decide (decodeHwsAt feMulCompactHws (0x250 / 2) = some (2, ⟨.SW .t2 ⟨.sp, .int64 40⟩⟩)) &&
     decide (decodeHwsAt feMulCompactHws (0x252 / 2) = some (2, ⟨.SW .x26 ⟨.sp, .int64 44⟩⟩)) &&
     decide (decodeHwsAt feMulCompactHws (0x254 / 2) = some (2, ⟨.LW .a0 ⟨.sp, .int64 72⟩⟩)) &&
     decide (decodeHwsAluBlock feMulCompactHws (0x256 / 2) fmcSetOps.length = some fmcSetOps) &&
     decide (decodeHwsAt feMulCompactHws (0x260 / 2) = some (4, ⟨.JAL .x0 (.int64 (-524))⟩)) &&
     decide (decodeHwsAt feMulCompactHws (0x264 / 2) = some (2, ⟨.SW .t0 ⟨.sp, .int64 48⟩⟩)) &&
     decide (decodeHwsAt feMulCompactHws (0x266 / 2) = some (2, ⟨.SW .t1 ⟨.sp, .int64 52⟩⟩)) &&
     decide (decodeHwsAt feMulCompactHws (0x268 / 2) = some (2, ⟨.SW .t2 ⟨.sp, .int64 56⟩⟩)) &&
     decide (decodeHwsAluBlock feMulCompactHws (0x26a / 2) 1 = some [(2,
       .ADD .t2 .x0 .x26)])) = true := by
  decide

private theorem fmc_tail_dec_parts :
    decodeAluBlock feMulCompactSubr 0x240 fmcPdOps.length = some fmcPdOps ∧
    decodeAt feMulCompactSubr 0x248 = some (4, ⟨.BEQ .a3 .x0 (.int64 28)⟩) ∧
    decodeAt feMulCompactSubr 0x24c = some (2, ⟨.SW .t0 ⟨.sp, .int64 32⟩⟩) ∧
    decodeAt feMulCompactSubr 0x24e = some (2, ⟨.SW .t1 ⟨.sp, .int64 36⟩⟩) ∧
    decodeAt feMulCompactSubr 0x250 = some (2, ⟨.SW .t2 ⟨.sp, .int64 40⟩⟩) ∧
    decodeAt feMulCompactSubr 0x252 = some (2, ⟨.SW .x26 ⟨.sp, .int64 44⟩⟩) ∧
    decodeAt feMulCompactSubr 0x254 = some (2, ⟨.LW .a0 ⟨.sp, .int64 72⟩⟩) ∧
    decodeAluBlock feMulCompactSubr 0x256 fmcSetOps.length = some fmcSetOps ∧
    decodeAt feMulCompactSubr 0x260 = some (4, ⟨.JAL .x0 (.int64 (-524))⟩) ∧
    decodeAt feMulCompactSubr 0x264 = some (2, ⟨.SW .t0 ⟨.sp, .int64 48⟩⟩) ∧
    decodeAt feMulCompactSubr 0x266 = some (2, ⟨.SW .t1 ⟨.sp, .int64 52⟩⟩) ∧
    decodeAt feMulCompactSubr 0x268 = some (2, ⟨.SW .t2 ⟨.sp, .int64 56⟩⟩) ∧
    decodeAluBlock feMulCompactSubr 0x26a 1 = some [(2, .ADD .t2 .x0 .x26)] := by
  have h := fmc_tail_dec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  exact ⟨decodeAluBlock_of_hws rfl h1, decodeAt_of_hws rfl h2, decodeAt_of_hws rfl h3,
    decodeAt_of_hws rfl h4, decodeAt_of_hws rfl h5, decodeAt_of_hws rfl h6,
    decodeAt_of_hws rfl h7, decodeAluBlock_of_hws rfl h8, decodeAt_of_hws rfl h9,
    decodeAt_of_hws rfl h10, decodeAt_of_hws rfl h11, decodeAt_of_hws rfl h12,
    decodeAluBlock_of_hws (ops := [(2, .ADD .t2 .x0 .x26)]) rfl h13⟩

/-- Factored mid-pass transition (`0x240 -> 0x54`): stores Pass-0 carry words `t0..x26` to
`32..44(sp)`, reloads `xPtr` from `72(sp)`, advances `a0 = xPtr + 16`, `a1 = sp + 16`,
  `a2 = yPtr`. -/
private theorem feMulCompactMid_spec {subrBase sp xPtr yPtr : BitVec 32}
    {fr1 : List (BitVec 32)} {d1 : MachineData 32} {R : Mem 32 → Prop} {tr1 : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32)
    (hspAl' : isAligned .W32 sp = true) (hfr1Len : fr1.length = 20)
    (hsp1 : d1.regs.get .sp = sp) (ha11 : d1.regs.get .a1 = sp + 16#32)
    (ha21 : d1.regs.get .a2 = yPtr + 16#32) (hfr1_18 : fr1[18]'(by omega) = xPtr)
    (hdm1 : d1.dmem =⋆ wordsAt sp fr1 ⋆ R) :
    let frMid := (((fr1.set 8 (d1.regs.get .t0)).set 9 (d1.regs.get .t1)).set 10
      (d1.regs.get .t2)).set 11 (d1.regs.get .x26)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x54 ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a0 = xPtr + 16#32 ∧
        st.ms.data.regs.get .a1 = sp + 16#32 ∧ st.ms.data.regs.get .a2 = yPtr ∧
        (st.ms.data.dmem =⋆ wordsAt sp frMid ⋆ R) ∧
        st.leak = tr1 ++
          [LeakEvent.fetch (subrBase + 0x240#32) 4, .fetch (subrBase + 0x244#32) 4,
           .fetch (subrBase + 0x248#32) 4, .branch false,
           .fetch (subrBase + 0x24c#32) 2, .store (sp + 32#32) .W32,
           .fetch (subrBase + 0x24e#32) 2, .store (sp + 36#32) .W32,
           .fetch (subrBase + 0x250#32) 2, .store (sp + 40#32) .W32,
           .fetch (subrBase + 0x252#32) 2, .store (sp + 44#32) .W32,
           .fetch (subrBase + 0x254#32) 2, .load (sp + 72#32) .W32,
           .fetch (subrBase + 0x256#32) 2, .fetch (subrBase + 0x258#32) 4,
           .fetch (subrBase + 0x25c#32) 4, .fetch (subrBase + 0x260#32) 4, .jump])
      ⟨⟨d1, pcAt subrBase 0x240⟩, tr1⟩ := by
  have hsz := feMulCompactSubr_size
  have hdec := fmc_tail_dec_parts
  refine reloc_aluBlock_step fmcPdOps hal hfit hdec.1 ?_
  have h248 : 0x240 + blockByteSize fmcPdOps = 0x248 := rfl
  rw [h248]
  obtain ⟨rfP1, hrfP1⟩ : ∃ r, evalAluOps d1.regs fmcPdOps = r := ⟨_, rfl⟩
  have hrfP1E : rfP1.get .a3 = -16#32 ∧ ∀ r, r ≠ .a3 → rfP1.get r = d1.regs.get r := by
    rw [← hrfP1]; dsimp only [fmcPdOps, evalAluOps, evalAluOp32]
    refine ⟨by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide),
        ha11, hsp1, BitVec.add_comm sp 16#32, BitVec.add_sub_cancel]; rfl,
      fun r hr => by rw [RegFile.get_set_of_ne _ hr.symm, RegFile.get_set_of_ne _ hr.symm]⟩
  rw [hrfP1]
  refine reloc_beq_step (off := 0x248) (sz := 4) (rs1 := .a3) (rs2 := .x0) (delta := 28)
    hal hfit (by omega) hdec.2.1
    (fun _ => by rw [show (28 : Int64).toInt = 28 from rfl]; decide)
    (fun _ => by rw [show (28 : Int64).toInt = 28 from rfl]; omega)
    (fun _ => by rw [show (28 : Int64).toInt = 28 from rfl]; decide) ?_
  have hne16 : (rfP1.get .a3 == rfP1.get .x0) = false := by
    rw [hrfP1E.1, show rfP1.get .x0 = 0#32 from rfl]; rfl
  rw [hne16]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hspP1 : rfP1.get .sp = sp := (hrfP1E.2 .sp (by decide)).trans hsp1
  refine sw_wordsAt_step (off := 0x24c) (sz := 2) (idx := 8) (rs2 := .t0)
    hal hfit (by omega) (by omega) hspAl' hspP1 hdec.2.2.1 hdm1 fun dmS0 hS0 => ?_
  refine sw_wordsAt_step (off := 0x24e) (sz := 2) (idx := 9) (rs2 := .t1)
    hal hfit (by omega) (by simp [hfr1Len]) hspAl' hspP1 hdec.2.2.2.1 hS0 fun dmS1 hS1 => ?_
  refine sw_wordsAt_step (off := 0x250) (sz := 2) (idx := 10) (rs2 := .t2)
    hal hfit (by omega) (by simp [hfr1Len]) hspAl' hspP1 hdec.2.2.2.2.1 hS1 fun dmS2 hS2 => ?_
  refine sw_wordsAt_step (off := 0x252) (sz := 2) (idx := 11) (rs2 := .x26)
    hal hfit (by omega) (by simp [hfr1Len]) hspAl' hspP1 hdec.2.2.2.2.2.1 hS2 fun dmS3 hS3 => ?_
  have htEq : (((fr1.set 8 (rfP1.get .t0)).set 9 (rfP1.get .t1)).set 10 (rfP1.get .t2)).set 11
    (rfP1.get .x26) =
      (((fr1.set 8 (d1.regs.get .t0)).set 9 (d1.regs.get .t1)).set 10 (d1.regs.get .t2)).set 11
        (d1.regs.get .x26) := by
    rw [hrfP1E.2 .t0 (by decide), hrfP1E.2 .t1 (by decide), hrfP1E.2 .t2 (by decide),
      hrfP1E.2 .x26 (by decide)]
  rw [htEq] at hS3
  have hM :=
    list_set4_8_11 fr1 (d1.regs.get .t0) (d1.regs.get .t1) (d1.regs.get .t2) (d1.regs.get .x26)
      hfr1Len
  obtain ⟨Fx18, hFx18⟩ := wordsAt_read_cell hS3 (i := 18) (by rw [hM.1]; omega)
  rw [hM.2.2.2.2.2.2 18 (by decide) (by decide), hfr1_18] at hFx18
  refine reloc_lw_step (off := 0x254) (sz := 2) (rd := .a0) (rs1 := .sp) (imm := 72)
    (v := xPtr) (R := Fx18) hal hfit (by omega) hdec.2.2.2.2.2.2.1
    (by rw [hspP1]; exact hFx18) (by rw [hspP1]; exact isAligned_add_mul4 hspAl' 18) ?_
  refine reloc_aluBlock_step fmcSetOps hal hfit hdec.2.2.2.2.2.2.2.1 ?_
  have h260 : 0x254 + 2 + blockByteSize fmcSetOps = 0x260 := rfl
  rw [h260]
  obtain ⟨rfS2, hrfS2⟩ : ∃ r, evalAluOps (rfP1.set .a0 xPtr) fmcSetOps = r := ⟨_, rfl⟩
  have hrfS2E : rfS2.get .sp = sp ∧ rfS2.get .a0 = xPtr + 16#32 ∧
      rfS2.get .a1 = sp + 16#32 ∧ rfS2.get .a2 = yPtr := by
    rw [← hrfS2]; dsimp only [fmcSetOps, evalAluOps, evalAluOp32]
    refine ⟨by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hspP1,
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]; rfl,
      by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hspP1]; rfl,
      by
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          (hrfP1E.2 .a2 (by decide)), ha21, BitVec.add_assoc,
          show (16#32 : BitVec 32) + (-16 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]⟩
  rw [hrfS2]
  refine reloc_jal_step (off := 0x260) (sz := 4) (rd := .x0) (delta := -524)
    hal hfit (by omega) hdec.2.2.2.2.2.2.2.2.1
    (by rw [show (-524 : Int64).toInt = -524 from rfl]; decide)
    (by rw [show (-524 : Int64).toInt = -524 from rfl]; omega)
    (by rw [show (-524 : Int64).toInt = -524 from rfl]; decide) ?_
  have hx0_s2 : rfS2.set .x0 (subrBase + BitVec.ofNat 32 (0x260 + 4)) = rfS2 := by
    simp [RegFile.set]
  have h54pc : (((0x260 : Nat) : Int) + (-524 : Int64).toInt).toNat = 0x54 := by
    rw [show (-524 : Int64).toInt = -524 from rfl]; decide
  rw [hx0_s2, h54pc]
  refine .done _ ⟨rfl, hrfS2E.1, hrfS2E.2.1, hrfS2E.2.2.1, hrfS2E.2.2.2, hS3, ?_⟩
  rw [hspP1]
  have h72 : (72 : Int64).toBitVec.setWidth 32 = 72#32 := rfl
  simp only [fmcPdOps, fmcSetOps, aluBlockLeak, h72, List.append_assoc, List.cons_append,
    List.nil_append]

/-- Factored epilogue (`0x240 -> 0x26c`): branches to `.Llmul_done`, stores `t0..t2` to
  `48..56(sp)`,
and moves `t2 := x26`. -/
private theorem feMulCompactEnd_spec {subrBase sp : BitVec 32}
    {fr2 : List (BitVec 32)} {d2 : MachineData 32} {R : Mem 32 → Prop} {tr2 : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32)
    (hspAl' : isAligned .W32 sp = true) (hfr2Len : fr2.length = 20)
    (hsp2 : d2.regs.get .sp = sp) (ha12 : d2.regs.get .a1 = sp + 16#32 + 16#32)
    (hdm2 : d2.dmem =⋆ wordsAt sp fr2 ⋆ R) :
    let frF := ((fr2.set 12 (d2.regs.get .t0)).set 13 (d2.regs.get .t1)).set 14 (d2.regs.get .t2)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x26c ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .t2 = d2.regs.get .x26 ∧
        (st.ms.data.dmem =⋆ wordsAt sp frF ⋆ R) ∧
        st.leak = tr2 ++
          [LeakEvent.fetch (subrBase + 0x240#32) 4, .fetch (subrBase + 0x244#32) 4,
           .fetch (subrBase + 0x248#32) 4, .branch true,
           .fetch (subrBase + 0x264#32) 2, .store (sp + 48#32) .W32,
           .fetch (subrBase + 0x266#32) 2, .store (sp + 52#32) .W32,
           .fetch (subrBase + 0x268#32) 2, .store (sp + 56#32) .W32,
           .fetch (subrBase + 0x26a#32) 2])
      ⟨⟨d2, pcAt subrBase 0x240⟩, tr2⟩ := by
  have hsz := feMulCompactSubr_size
  have hdec := fmc_tail_dec_parts
  refine reloc_aluBlock_step fmcPdOps hal hfit hdec.1 ?_
  have h248 : 0x240 + blockByteSize fmcPdOps = 0x248 := rfl
  rw [h248]
  obtain ⟨rfP2, hrfP2⟩ : ∃ r, evalAluOps d2.regs fmcPdOps = r := ⟨_, rfl⟩
  have hrfP2E : rfP2.get .a3 = 0#32 ∧ ∀ r, r ≠ .a3 → rfP2.get r = d2.regs.get r := by
    rw [← hrfP2]; dsimp only [fmcPdOps, evalAluOps, evalAluOp32]
    refine ⟨by
        rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide), ha12, hsp2,
          BitVec.add_assoc sp 16#32 16#32, BitVec.add_comm sp, BitVec.add_sub_cancel]; rfl,
      fun r hr => by rw [RegFile.get_set_of_ne _ hr.symm, RegFile.get_set_of_ne _ hr.symm]⟩
  rw [hrfP2]
  refine reloc_beq_step (off := 0x248) (sz := 4) (rs1 := .a3) (rs2 := .x0) (delta := 28)
    hal hfit (by omega) hdec.2.1
    (fun _ => by rw [show (28 : Int64).toInt = 28 from rfl]; decide)
    (fun _ => by rw [show (28 : Int64).toInt = 28 from rfl]; omega)
    (fun _ => by rw [show (28 : Int64).toInt = 28 from rfl]; decide) ?_
  have heq0 : (rfP2.get .a3 == rfP2.get .x0) = true := by
    rw [hrfP2E.1, show rfP2.get .x0 = 0#32 from rfl]; rfl
  have h264pc : (((0x248 : Nat) : Int) + (28 : Int64).toInt).toNat = 0x264 := by
    rw [show (28 : Int64).toInt = 28 from rfl]; decide
  rw [heq0]; simp only [↓reduceIte]; rw [h264pc]
  have hspP2 : rfP2.get .sp = sp := (hrfP2E.2 .sp (by decide)).trans hsp2
  refine sw_wordsAt_step (off := 0x264) (sz := 2) (idx := 12) (rs2 := .t0)
    hal hfit (by omega) (by omega) hspAl' hspP2 hdec.2.2.2.2.2.2.2.2.2.1 hdm2 fun dmF0 hF0 => ?_
  refine sw_wordsAt_step (off := 0x266) (sz := 2) (idx := 13) (rs2 := .t1)
    hal hfit (by omega) (by simp [hfr2Len]) hspAl' hspP2 hdec.2.2.2.2.2.2.2.2.2.2.1 hF0 fun dmF1 hF1
      => ?_
  refine sw_wordsAt_step (off := 0x268) (sz := 2) (idx := 14) (rs2 := .t2)
    hal hfit (by omega) (by simp [hfr2Len]) hspAl' hspP2 hdec.2.2.2.2.2.2.2.2.2.2.2.1 hF1 fun dmF2
      hF2 => ?_
  refine reloc_aluBlock_step [(2, .ADD .t2 .x0 .x26)] hal hfit hdec.2.2.2.2.2.2.2.2.2.2.2.2 ?_
  have h26c : 0x268 + 2 + blockByteSize [(2, .ADD .t2 .x0 .x26)] = 0x26c := rfl
  rw [h26c]
  have htEq : ((fr2.set 12 (rfP2.get .t0)).set 13 (rfP2.get .t1)).set 14 (rfP2.get .t2) =
      ((fr2.set 12 (d2.regs.get .t0)).set 13 (d2.regs.get .t1)).set 14 (d2.regs.get .t2) := by
    rw [hrfP2E.2 .t0 (by decide), hrfP2E.2 .t1 (by decide), hrfP2E.2 .t2 (by decide)]
  rw [htEq] at hF2
  refine .done _ ⟨rfl,
    by dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hspP2],
    by dsimp only [evalAluOps, evalAluOp32]
       rw [RegFile.get_set_same _ (by decide), show rfP2.get .x0 = 0#32 from rfl, BitVec.zero_add,
         hrfP2E.2 .x26 (by decide)],
    hF2, by simp only [fmcPdOps, aluBlockLeak, List.append_assoc, List.cons_append,
      List.nil_append]⟩

/-- Full 620-byte `FE_MUL_COMPACT` body spec (`+0x38 -> +0x26c`): computes exact 512-bit
`T = x * y` in `0..56(sp)` and `t2 = T[15]`, ready to fall straight into `.Lmont_red8_lazy`. -/
theorem feMulCompactBody_spec {subrBase sp0 outPtr xPtr yPtr : BitVec 32}
    {x y : Fe8} {scratch : List (BitVec 32)} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true) (hxAl : isAligned .W32 xPtr = true)
    (hyAl : isAligned .W32 yPtr = true) (hlen : scratch.length = 20)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = outPtr)
    (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hmem : d.dmem =⋆ wordsAt (sp0 - 80#32) scratch ⋆ R)
    (hxDisj : ∀ fr : List (BitVec 32), fr.length = 20 →
      ∀ dm', (dm' =⋆ wordsAt (sp0 - 80#32) fr ⋆ R) → Fe8Readable dm' xPtr x)
    (hyDisj : ∀ fr : List (BitVec 32), fr.length = 20 →
      ∀ dm', (dm' =⋆ wordsAt (sp0 - 80#32) fr ⋆ R) → Fe8Readable dm' yPtr y) :
    let sp := sp0 - 80#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x26c ∧
        st.ms.data.regs.get .sp = sp ∧
        (∃ (T : Fe16) (frame' : List (BitVec 32)),
          T.val = x.val * y.val ∧
          T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) ∧
          st.ms.data.regs.get .t2 = T.hi.l7 ∧
          frame'.length = 20 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          MontRed8FrameReadable st.ms.data.dmem sp T (d.regs.get .ra) outPtr) ∧
        st.leak = tr ++ feMulCompactBodyLeak subrBase xPtr yPtr sp)
      ⟨⟨d, pcAt subrBase 0x38⟩, tr⟩ := by
  let sp := sp0 - 80#32
  have hspEq : sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp]
    have h80 : (-80 : Int64).toBitVec.setWidth 32 = -80#32 := rfl
    rw [h80, ← BitVec.sub_eq_add_neg sp0 80#32]
  have hspAl' : isAligned .W32 sp = true := hspEq ▸ isAligned_sub80 hspAl
  -- 1. Prologue
  refine eventually_trans _ _ _ _
    (feMulCompactPrologue_spec hal hfit hspAl hlen hsp ha0 ha1 ha2 hmem) ?_
  rintro ⟨⟨d0, pc0⟩, tr0⟩ ⟨hpc0, hsp0, ha00, ha10, ha20, ⟨fr0, hfr0Len, hfr0Z, hfr0Ra, hfr0Out,
    hfr0X, hdm0⟩, hlk0⟩
  dsimp only at hpc0 hsp0 ha00 ha10 ha20 hfr0Len hfr0Z hfr0Ra hfr0Out hfr0X hdm0 hlk0
  subst hpc0 hlk0
  -- 2. Pass 0
  refine eventually_trans _ _ _ _
    (lmulPass_spec (baseIdx := 0) hal hfit hspAl' hxAl hyAl hfr0Len (Or.inl rfl)
      hsp0 ha00 (by simpa using ha10) ha20 (fe4Readable_lo (hxDisj fr0 hfr0Len d0.dmem hdm0))
      (hyDisj fr0 hfr0Len d0.dmem hdm0) hdm0 hyDisj) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hsp1, ha11, ha21, ⟨fr1, hfr1Len, _, hfr1Hi, hdm1, hsum1⟩, hlk1⟩
  dsimp only at hpc1 hsp1 ha11 ha21 hfr1Len hfr1Hi hdm1 hsum1 hlk1
  subst hpc1 hlk1
  simp only [Nat.mul_zero, BitVec.add_zero] at ha11
  -- 3. Mid-pass transition
  refine eventually_trans _ _ _ _
    (feMulCompactMid_spec hal hfit hspAl' hfr1Len hsp1 ha11 ha21
      ((hfr1Hi 18 (by decide) (by decide)).trans hfr0X) hdm1) ?_
  rintro ⟨⟨dM, pcM⟩, trM⟩ ⟨hpcM, hspM, ha0M, ha1M, ha2M, hdmM, hlkM⟩
  dsimp only at hpcM hspM ha0M ha1M ha2M hdmM hlkM
  subst hpcM hlkM
  let frMid := (((fr1.set 8 (d1.regs.get .t0)).set 9 (d1.regs.get .t1)).set 10
    (d1.regs.get .t2)).set 11 (d1.regs.get .x26)
  have hM :=
    list_set4_8_11 fr1 (d1.regs.get .t0) (d1.regs.get .t1) (d1.regs.get .t2) (d1.regs.get .x26)
      hfr1Len
  -- 4. Pass 1
  refine eventually_trans _ _ _ _
    (lmulPass_spec (baseIdx := 4) hal hfit hspAl' (isAligned_add_mul4 hxAl 4) hyAl hM.1
      (Or.inr rfl) hspM ha0M ha1M ha2M
      (fe4Readable_hi (hxDisj frMid hM.1 dM.dmem hdmM))
      (hyDisj frMid hM.1 dM.dmem hdmM) hdmM hyDisj) ?_
  rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hsp2, ha12, ha22, ⟨fr2, hfr2Len, hfr2Lo, hfr2Hi, hdm2, hsum2⟩,
    hlk2⟩
  dsimp only at hpc2 hsp2 ha12 ha22 hfr2Len hfr2Lo hfr2Hi hdm2 hsum2 hlk2
  subst hpc2 hlk2
  -- 5. Epilogue
  refine eventually_trans _ _ _ _
    (feMulCompactEnd_spec hal hfit hspAl' hfr2Len hsp2 ha12 hdm2) ?_
  rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨hpcF, hspF, ht2F, hdmF, hlkF⟩
  dsimp only at hpcF hspF ht2F hdmF hlkF
  let frF := ((fr2.set 12 (d2.regs.get .t0)).set 13 (d2.regs.get .t1)).set 14 (d2.regs.get .t2)
  have hF := list_set3_12_14 fr2 (d2.regs.get .t0) (d2.regs.get .t1) (d2.regs.get .t2) hfr2Len
  have hfrFLen : frF.length = 20 := hF.1
  let T : Fe16 :=
    ⟨⟨frF[0]'(by omega), frF[1]'(by omega), frF[2]'(by omega), frF[3]'(by omega),
      frF[4]'(by omega), frF[5]'(by omega), frF[6]'(by omega), frF[7]'(by omega)⟩,
     ⟨frF[8]'(by omega), frF[9]'(by omega), frF[10]'(by omega), frF[11]'(by omega),
      frF[12]'(by omega), frF[13]'(by omega), frF[14]'(by omega), d2.regs.get .x26⟩⟩
  have hZeroFr0 : evalWords32 ((fr0.drop 0).take 8) = 0 := by
    have h8 : (fr0.drop 0).take 8 = List.replicate 8 0#32 := by
      apply List.ext_getElem
      · simp [hfr0Len]
      · intro i hi _; simp only [List.getElem_take, List.getElem_drop, Nat.zero_add,
          List.getElem_replicate]; exact hfr0Z i (by simp [hfr0Len] at hi; exact hi)
    rw [h8]; decide
  have hTval : T.val = x.val * y.val := by
    rw [hZeroFr0, Nat.zero_add] at hsum1
    dsimp only at hM hF
    have hfrMidLen : frMid.length = 20 := hM.1
    rw [evalWords32_drop_take8 fr1 0 hfr1Len (by omega)] at hsum1
    rw [evalWords32_drop_take8 fr2 4 hfr2Len (by omega),
      evalWords32_drop_take8 frMid 4 hfrMidLen (by omega)] at hsum2
    have hm4 : frMid[4]'(by omega) = fr1[4]'(by omega) := hM.2.1 4 (by decide)
    have hm5 : frMid[5]'(by omega) = fr1[5]'(by omega) := hM.2.1 5 (by decide)
    have hm6 : frMid[6]'(by omega) = fr1[6]'(by omega) := hM.2.1 6 (by decide)
    have hm7 : frMid[7]'(by omega) = fr1[7]'(by omega) := hM.2.1 7 (by decide)
    have hm8 : frMid[8]'(by omega) = d1.regs.get .t0 := hM.2.2.1
    have hm9 : frMid[9]'(by omega) = d1.regs.get .t1 := hM.2.2.2.1
    have hm10 : frMid[10]'(by omega) = d1.regs.get .t2 := hM.2.2.2.2.1
    have hm11 : frMid[11]'(by omega) = d1.regs.get .x26 := hM.2.2.2.2.2.1
    rw [hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11] at hsum2
    have hxySplit : x.val * y.val = (fe8Lo4 x).val * y.val + 2 ^ 128 * ((fe8Hi4 x).val * y.val) :=
      by
      rw [fe8_val_split4 x, Nat.add_mul, Nat.mul_assoc]
    rw [hxySplit]
    dsimp only [T, Fe16.val]
    change ((frF[0]'(by omega)).toNat + 2 ^ 32 * (frF[1]'(by omega)).toNat +
      2 ^ 64 * (frF[2]'(by omega)).toNat + 2 ^ 96 * (frF[3]'(by omega)).toNat +
      2 ^ 128 * (frF[4]'(by omega)).toNat + 2 ^ 160 * (frF[5]'(by omega)).toNat +
      2 ^ 192 * (frF[6]'(by omega)).toNat + 2 ^ 224 * (frF[7]'(by omega)).toNat) +
      2 ^ 256 * ((frF[8]'(by omega)).toNat + 2 ^ 32 * (frF[9]'(by omega)).toNat +
      2 ^ 64 * (frF[10]'(by omega)).toNat + 2 ^ 96 * (frF[11]'(by omega)).toNat +
      2 ^ 128 * (frF[12]'(by omega)).toNat + 2 ^ 160 * (frF[13]'(by omega)).toNat +
      2 ^ 192 * (frF[14]'(by omega)).toNat + 2 ^ 224 * (d2.regs.get .x26).toNat) = _
    have hf12 : frF[12]'(by omega) = d2.regs.get .t0 := hF.2.2.1
    have hf13 : frF[13]'(by omega) = d2.regs.get .t1 := hF.2.2.2.1
    have hf14 : frF[14]'(by omega) = d2.regs.get .t2 := hF.2.2.2.2.1
    rw [hF.2.1 0 (by decide), hF.2.1 1 (by decide), hF.2.1 2 (by decide), hF.2.1 3 (by decide),
      hF.2.1 4 (by decide), hF.2.1 5 (by decide), hF.2.1 6 (by decide), hF.2.1 7 (by decide),
      hF.2.1 8 (by decide), hF.2.1 9 (by decide), hF.2.1 10 (by decide), hF.2.1 11 (by decide),
      hf12, hf13, hf14,
      hfr2Lo 0 (by decide), hfr2Lo 1 (by decide), hfr2Lo 2 (by decide), hfr2Lo 3 (by decide),
      hM.2.1 0 (by decide), hM.2.1 1 (by decide), hM.2.1 2 (by decide), hM.2.1 3 (by decide)]
    exact mul8x8_combine_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsum1 hsum2
  have hfrF16 : frF[16]'(by omega) = d.regs.get .ra := by
    rw [hF.2.2.2.2.2 16 (by decide) (by decide), hfr2Hi 16 (by decide) (by decide),
      hM.2.2.2.2.2.2 16 (by decide) (by decide), hfr1Hi 16 (by decide) (by decide), hfr0Ra]
  have hfrF17 : frF[17]'(by omega) = outPtr := by
    rw [hF.2.2.2.2.2 17 (by decide) (by decide), hfr2Hi 17 (by decide) (by decide),
      hM.2.2.2.2.2.2 17 (by decide) (by decide), hfr1Hi 17 (by decide) (by decide), hfr0Out]
  have hMfr : MontRed8FrameReadable dF.dmem sp T (d.regs.get .ra) outPtr := by
    rw [← hfrF16, ← hfrF17]
    exact montRed8FrameReadable_of_wordsAt hfrFLen hdmF
  have hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    hTval ▸ Nat.mul_le_mul (by have := x.val_lt; omega) (by have := y.val_lt; omega)
  refine .done _ ⟨hpcF, hspF, ⟨T, frF, hTval, hTle, ht2F, hfrFLen, hdmF, hMfr⟩, ?_⟩
  rw [hlkF]; dsimp only [sp]
  simp only [feMulCompactBodyLeak, Nat.mul_zero, BitVec.add_zero,
    List.append_assoc, List.cons_append, List.nil_append]

/-- End-to-end relocatable `FE_MUL_COMPACT` + `.Lmont_red8_lazy` spec for C1 (`0x2e0`) and
C2 (`0x22c`): computes `out ≡ x * y * R⁻¹ mod p256` with `out < 2^256`, preserving `a0, ra, sp`. -/
theorem feMulCompact_spec {img : ByteArray}
    {baseAddr mulBase redBase foldBase sp0 outPtr xPtr yPtr : BitVec 32}
    {x y old : Fe8} {scratch : List (BitVec 32)} {d : MachineData 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {deltaFold : Int64}
    (halImg : baseAddr.toNat % 2 = 0) (hfitImg : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hsubMul : SubImageAt img feMulCompactSubr baseAddr mulBase)
    (hsubRed : SubImageAt img montRed8BodySubr baseAddr redBase)
    (hsubFold : SubImageAt img lazyFoldAddSubr baseAddr foldBase)
    (halMul : mulBase.toNat % 2 = 0) (halRed : redBase.toNat % 2 = 0)
    (halFold : foldBase.toNat % 2 = 0)
    (hFallthrough : mulBase + 0x26c#32 = redBase)
    (hjRedOff : redBase.toNat - baseAddr.toNat + 468 < img.size)
    (hjRedDec : decodeAt img (redBase.toNat - baseAddr.toNat + 468) =
      some (4, ⟨.JAL .x0 (.int64 deltaFold)⟩))
    (hjRedTgt : ((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + deltaFold.toInt =
      ((foldBase.toNat - baseAddr.toNat : Nat) : Int))
    (hspAl : isAligned .W32 sp0 = true) (houtAl : isAligned .W32 outPtr = true)
    (hxAl : isAligned .W32 xPtr = true) (hyAl : isAligned .W32 yPtr = true)
    (hlen : scratch.length = 20)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = outPtr)
    (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hmem : d.dmem =⋆ wordsAt (sp0 - 80#32) scratch ⋆ (fe8At outPtr old ⋆ R))
    (hxDisj : ∀ fr : List (BitVec 32), fr.length = 20 →
      ∀ dm', (dm' =⋆ wordsAt (sp0 - 80#32) fr ⋆ (fe8At outPtr old ⋆ R)) → Fe8Readable dm' xPtr x)
    (hyDisj : ∀ fr : List (BitVec 32), fr.length = 20 →
      ∀ dm', (dm' =⋆ wordsAt (sp0 - 80#32) fr ⋆ (fe8At outPtr old ⋆ R)) → Fe8Readable dm' yPtr y) :
    let sp := sp0 - 80#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .sp = sp0 ∧
        (∃ (out : Fe8) (frame' : List (BitVec 32)),
          out.val < 2 ^ 256 ∧
          out.val % p256 = montMul x.val y.val ∧
          frame'.length = 20 ∧
          st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ (fe8At outPtr out ⋆ R)) ∧
        st.leak = tr ++ feMulCompactBodyLeak mulBase xPtr yPtr sp ++
          montRed8BodyLeak redBase sp ++
          [LeakEvent.fetch (redBase + 468#32) 4, .jump] ++
          lazyFoldAddLeak foldBase outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt mulBase 0x38⟩, tr⟩ := by
  have hfitM : mulBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32 := by
    have := hsubMul.1; have := hsubMul.2.2.1; omega
  have hev1 := eventually_byteStepCT_subimage hsubMul
    (feMulCompactBody_spec (tr := tr) halMul hfitM hspAl hxAl hyAl hlen hsp ha0 ha1 ha2 hmem
      hxDisj hyDisj)
  refine eventually_trans _ _ _ _ hev1 ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hsp1, ⟨T, frame', hTval, hTle, ht21, hlen', hmem1, hMfr⟩, hlk1⟩
  dsimp only at hpc1 hsp1 hTval hTle ht21 hlen' hmem1 hMfr hlk1
  have hpcRed : pc1 = pcAt redBase 0 := by
    rw [hpc1]; unfold pcAt; rw [hFallthrough, BitVec.add_zero]
  subst hpcRed hlk1
  have hspAl' : isAligned .W32 (sp0 - 80#32) = true := by
    have h80 : sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp0 - 80#32 := by
      apply BitVec.eq_of_toNat_eq
      have h : ((-80 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 80 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_sub, h]; simp; omega
    exact h80 ▸ isAligned_sub80 hspAl
  have hmem1' : d1.dmem =⋆ fe8At outPtr old ⋆ (wordsAt (sp0 - 80#32) frame' ⋆ R) := by ecancel
  refine eventually_trans _ _ _ _
    (montRed8Lazy_spec halImg hfitImg hsubRed hsubFold halRed halFold hjRedOff hjRedDec hjRedTgt
      hspAl' houtAl hsp1 ht21 hTle hMfr hmem1') ?_
  rintro st ⟨hpc2, ha02, hra2, hsp2, ⟨out, houtLt, _, houtMul, hmem2⟩, hlk2⟩
  have hspRest : sp0 - 80#32 + 80#32 = sp0 := BitVec.sub_add_cancel sp0 80#32
  refine .done _ ⟨hpc2, ha02, hra2, hsp2.trans hspRest,
    ⟨out, frame', houtLt, houtMul x.val y.val hTval, hlen', by ecancel⟩, by rw [hlk2]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
