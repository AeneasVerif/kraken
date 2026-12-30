/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.SubrBarrettA
import Kraken.RISCV.Regs

/-!
# `CtReach` Subroutine Specs: `barrett_mod_n` Steps 3–5 & Full Compute Span (`OnlineS.SubrBarrett`)

Proves exact `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`) functional correctness and
secret-independent leakage traces for:
1. `barrett_mod_n` Step 3 (`0x092c..0x0ab4`, words `587..684`):
   `P_lo[0..8] = (q * n256Lo4) mod 2^288`.
2. `barrett_mod_n` Step 4 (`0x0ab4..0x0ca4`, words `685..808`): fused 9-limb `rem = T - q * n256`.
3. `barrett_mod_n` Step 5 (`0x0ca4..0x0ce4`, words `809..824`):
   2× `csub_N_9` + store `out[0..7]` + `ret`.
4. Full `barrett_mod_n_spec` (`0x0644..ret`, `evalWords32 out = T % n256`).
5. Full `onlineS_compute_span_spec` (`0x0d20..0x0d54`): all 4 calls in `main` between the two
   `mv _, x31` clock reads, computing exact `s = k⁻¹ · (z + r · d) mod n256`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `barrett_mod_n` Step 3 (`0x092c..0x0ab4`, words `587..684`): `P_lo mod 2^288` -/

noncomputable def barrettStep3PreSpecs : List WordSpec :=
  [ .w32 ⟨.LUI .x11 (.int64 1)⟩
  , .w32 ⟨.ADDI .x11 .x11 (.int64 (-624))⟩
  , .w32 ⟨.LW .x8 { base := .x11, offset := .int64 0 }⟩
  , .w32 ⟨.LW .x9 { base := .x11, offset := .int64 4 }⟩
  , .w32 ⟨.LW .x3 { base := .x11, offset := .int64 8 }⟩
  , .w32 ⟨.LW .x4 { base := .x11, offset := .int64 12 }⟩
  , .w32 ⟨.ADDI .x5 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x6 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x7 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x26 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x10 .x2 (.int64 64)⟩
  , .w32 ⟨.ADDI .x12 .x2 (.int64 112)⟩
  , .w32 ⟨.JAL .x1 (.int64 (-2388))⟩ ]

noncomputable def barrettStep3J5Specs : List WordSpec :=
  [ .w32 ⟨.LW .x27 { base := .x12, offset := .int64 4 }⟩ ] ++
  wmac0WordSpecs .x8 .x6 .x11 ++
  [ .w32 ⟨.SW .x6 { base := .x10, offset := .int64 4 }⟩ ] ++
  wmacWordSpecs .x9 .x7 .x11 .x11 ++
  wmacWordSpecs .x3 .x26 .x11 .x11 ++
  [ .w32 ⟨.MUL .x13 .x4 .x27⟩
  , .w32 ⟨.ADD .x5 .x5 .x13⟩
  , .w32 ⟨.ADD .x5 .x5 .x11⟩ ]

noncomputable def barrettStep3J6Specs : List WordSpec :=
  [ .w32 ⟨.LW .x27 { base := .x12, offset := .int64 8 }⟩ ] ++
  wmac0WordSpecs .x8 .x7 .x11 ++
  [ .w32 ⟨.SW .x7 { base := .x10, offset := .int64 8 }⟩ ] ++
  wmacWordSpecs .x9 .x26 .x11 .x11 ++
  [ .w32 ⟨.MUL .x13 .x3 .x27⟩
  , .w32 ⟨.ADD .x5 .x5 .x13⟩
  , .w32 ⟨.ADD .x5 .x5 .x11⟩ ]

noncomputable def barrettStep3J7Specs : List WordSpec :=
  [ .w32 ⟨.LW .x27 { base := .x12, offset := .int64 12 }⟩ ] ++
  wmac0WordSpecs .x8 .x26 .x11 ++
  [ .w32 ⟨.SW .x26 { base := .x10, offset := .int64 12 }⟩ ] ++
  [ .w32 ⟨.MUL .x13 .x9 .x27⟩
  , .w32 ⟨.ADD .x5 .x5 .x13⟩
  , .w32 ⟨.ADD .x15 .x5 .x11⟩ ]

theorem barrettStep3_words_ok :
    checkWordSpecs 587 barrettStep3PreSpecs = true ∧
    checkWordSpecs 600 (p1StepWordSpecs 0 .x5 .x6 .x7 .x26) = true ∧
    checkWordSpecs 631 barrettStep3J5Specs = true ∧
    checkWordSpecs 657 barrettStep3J6Specs = true ∧
    checkWordSpecs 675 barrettStep3J7Specs = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

noncomputable def barrettStep3Leak : LeakTrace 32 :=
  [ .fetch 0x92c#32 4, .fetch 0x930#32 4
  , .fetch 0x934#32 4, .load (0x0d90#32 + BitVec.ofNat 32 (4 * 0)) .W32
  , .fetch 0x938#32 4, .load (0x0d90#32 + BitVec.ofNat 32 (4 * 1)) .W32
  , .fetch 0x93c#32 4, .load (0x0d90#32 + BitVec.ofNat 32 (4 * 2)) .W32
  , .fetch 0x940#32 4, .load (0x0d90#32 + BitVec.ofNat 32 (4 * 3)) .W32
  , .fetch 0x944#32 4, .fetch 0x948#32 4, .fetch 0x94c#32 4, .fetch 0x950#32 4
  , .fetch 0x954#32 4, .fetch 0x958#32 4
  , .fetch 0x95c#32 4, .jump ] ++ p1_4x_leak 16 28 0x960#32 ++
  p1StepLeak 600 20 32 0 ++
  [ .fetch (BitVec.ofNat 32 (4 * 631)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 33)) .W32 ] ++
  wmac0Leak (4 * 632) ++
  [ .fetch (BitVec.ofNat 32 (4 * 637)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 21)) .W32 ] ++
  wmacLeak (4 * 638) ++ wmacLeak (4 * 646) ++ fetch3Leak (4 * 654) ++
  [ .fetch (BitVec.ofNat 32 (4 * 657)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 34)) .W32 ] ++
  wmac0Leak (4 * 658) ++
  [ .fetch (BitVec.ofNat 32 (4 * 663)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 22)) .W32 ] ++
  wmacLeak (4 * 664) ++ fetch3Leak (4 * 672) ++
  [ .fetch (BitVec.ofNat 32 (4 * 675)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 35)) .W32 ] ++
  wmac0Leak (4 * 676) ++
  [ .fetch (BitVec.ofNat 32 (4 * 681)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 23)) .W32 ] ++
  fetch3Leak (4 * 682)

/-- Opaque 3-step `MUL x13, ai, x27; ADD x5, x5, x13; ADD dst, x5, x11` helper for Step 3 tail. -/
theorem ct_mul_add2_ex {sw : Nat} {ai dst : Reg}
    {regs : RegFile 32} {mem : Mem 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 3 ≤ 853)
    (hai : ai ≠ .x13) (hdst : dst ≠ .x0)
    (hSpecs : checkWordSpecs sw
      [ .w32 ⟨.MUL .x13 ai .x27⟩, .w32 ⟨.ADD .x5 .x5 .x13⟩, .w32 ⟨.ADD dst .x5 .x11⟩ ] = true) :
    let v := regs.get .x5 + regs.get ai * regs.get .x27 + regs.get .x11
    ∃ regs' : RegFile 32,
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mem, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mem, csrs⟩, Int64.ofNat (4 * (sw + 3))⟩
        (fetch3Leak (4 * sw)) ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x5 → r ≠ dst → regs'.get r = regs.get r) ∧
      regs'.get dst = v := by
  have h0 : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw)) =
      some (4, ⟨.MUL .x13 ai .x27⟩) := by
    have t := fetchDecode_compute_of_w32 hSpecs (i := 0) (by simp) rfl (by omega) (by omega)
    rwa [Nat.add_zero] at t
  have h1 : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw + 4)) =
      some (4, ⟨.ADD .x5 .x5 .x13⟩) := by
    simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 hSpecs (i := 1) (by simp) rfl (by omega) (by omega)
  have h2 : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw + 8)) =
      some (4, ⟨.ADD dst .x5 .x11⟩) := by
    simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 hSpecs (i := 2) (by simp) rfl (by omega) (by omega)
  let p := regs.get ai * regs.get .x27
  let t := regs.get .x5 + p
  let v := t + regs.get .x11
  have s0 := ct_step_alu3 (d := ⟨regs, mem, csrs⟩) (pc := 4 * sw) (sz := 4) (v := p) (by omega) h0
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ai, .x27, rfl, rfl⟩))))))
  let r1 := regs.set .x13 p
  have s1 := ct_step_alu3 (d := ⟨r1, mem, csrs⟩) (pc := 4 * sw + 4) (sz := 4) (v := t) (by omega) h1
    (Or.inl ⟨.x5, .x13, rfl, by
      rw [RegFile.get_set_of_ne regs (by decide), RegFile.get_set_same regs (by decide)]⟩)
  let r2 := r1.set .x5 t
  have s2 := ct_step_alu3 (d := ⟨r2, mem, csrs⟩) (pc := 4 * sw + 8) (sz := 4) (v := v) (by omega) h2
    (Or.inl ⟨.x5, .x11, rfl, by
      rw [RegFile.get_set_same r1 (by decide), RegFile.get_set_of_ne r1 (by decide),
        RegFile.get_set_of_ne regs (by decide)]⟩)
  let r3 := r2.set dst v
  have _ := hai
  refine ⟨r3, ?_, fun r h13 h5 hd => ?_, RegFile.get_set_same r2 hdst _⟩
  · rw [show 4 * sw + 8 + 4 = 4 * (sw + 3) by omega] at s2
    simpa [fetch3Leak, List.append_assoc] using (s0.trans s1).trans s2
  · dsimp only [r3, r2, r1]
    rw [RegFile.get_set_of_ne _ hd.symm, RegFile.get_set_of_ne _ h5.symm,
      RegFile.get_set_of_ne _ h13.symm]

/-- **Headline (`barrett_mod_n` Step 3, `0x092c..0x0ab4`):**
Computes `P_lo[0..7]` in stack slots `16..23` and `P_lo[8]` in `a5` satisfying
`evalWords32 (P_lo[0..7] ++ [a5]) = (evalWords32 q * n256Lo4) % 2^288`, preserving all slots
outside `16..23`. -/
theorem barrett_step3_spec
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hsp : regs.get .x2 = 0x0ed0#32) :
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x092c⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofNat 0x0ab4⟩
        barrettStep3Leak ∧
      regs'.get .x2 = 0x0ed0#32 ∧
      (∀ i : Fin 76, ¬(16 ≤ i.val ∧ i.val < 24) → st' i = st i) ∧
      evalWords32 (stackSlice st' 16 8 (by decide) ++ [regs'.get .x15]) =
        (evalWords32 (stackSlice st 28 8 (by decide)) * n256Lo4) % 2 ^ 288 := by
  have ⟨hPre, hJ4, hJ5, hJ6, hJ7⟩ := barrettStep3_words_ok
  have hfd : ∀ (i : Nat) (hi : i < barrettStep3PreSpecs.length) (ins : Instr),
      barrettStep3PreSpecs[i] = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (587 + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hPre hi hsp (by omega) (by simp [barrettStep3PreSpecs] at hi; omega)
  -- Setup + p1_4x (j = 0..3 -> P[0..3] at slots 16..19)
  have s0 := ct_step_imm (d := ⟨regs, mkOnlineSMem st, csrs⟩) (v := 0x1000#32) (by omega)
    (hfd 0 (by decide) _ rfl) (Or.inr (Or.inl ⟨1, rfl, by decide⟩))
  let r0 := regs.set .x11 0x1000#32
  have s1 := ct_step_imm (d := ⟨r0, mkOnlineSMem st, csrs⟩) (v := 0x0d90#32) (by omega)
    (hfd 1 (by decide) _ rfl)
    (Or.inl ⟨.x11, -624, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r1 := r0.set .x11 0x0d90#32
  have s2 := ct_step_lw_rodata (regs := r1) (st := st) (csrs := csrs) (idx := ⟨0, by decide⟩)
    (by omega) (hfd 2 (by decide) _ rfl) (by rw [RegFile.get_set_same _ (by decide)]; decide)
  let r2 := r1.set .x8 (onlineSRodataWords[0]'(by decide))
  have s3 := ct_step_lw_rodata (regs := r2) (st := st) (csrs := csrs) (idx := ⟨1, by decide⟩)
    (by omega) (hfd 3 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; decide)
  let r3 := r2.set .x9 (onlineSRodataWords[1]'(by decide))
  have s4 := ct_step_lw_rodata (regs := r3) (st := st) (csrs := csrs) (idx := ⟨2, by decide⟩)
    (by omega) (hfd 4 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]; decide)
  let r4 := r3.set .x3 (onlineSRodataWords[2]'(by decide))
  have s5 := ct_step_lw_rodata (regs := r4) (st := st) (csrs := csrs) (idx := ⟨3, by decide⟩)
    (by omega) (hfd 5 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; decide)
  let r5 := r4.set .x4 (onlineSRodataWords[3]'(by decide))
  have s6 := ct_step_imm (d := ⟨r5, mkOnlineSMem st, csrs⟩) (v := 0#32) (by omega)
    (hfd 6 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r6 := r5.set .x5 0#32
  have s7 := ct_step_imm (d := ⟨r6, mkOnlineSMem st, csrs⟩) (v := 0#32) (by omega)
    (hfd 7 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r7 := r6.set .x6 0#32
  have s8 := ct_step_imm (d := ⟨r7, mkOnlineSMem st, csrs⟩) (v := 0#32) (by omega)
    (hfd 8 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r8 := r7.set .x7 0#32
  have s9 := ct_step_imm (d := ⟨r8, mkOnlineSMem st, csrs⟩) (v := 0#32) (by omega)
    (hfd 9 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r9 := r8.set .x26 0#32
  have hr9_sp : r9.get .x2 = 0x0ed0#32 := by
    simp only [r9, r8, r7, r6, r5, r4, r3, r2, r1, r0]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact hsp
  have s10 := ct_step_imm (d := ⟨r9, mkOnlineSMem st, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 16)) (by omega) (hfd 10 (by decide) _ rfl)
    (Or.inl ⟨.x2, 64, rfl, by rw [hr9_sp]; decide⟩)
  let r10 := r9.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * 16))
  have s11 := ct_step_imm (d := ⟨r10, mkOnlineSMem st, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 28)) (by omega) (hfd 11 (by decide) _ rfl)
    (Or.inl ⟨.x2, 112, rfl, by rw [RegFile.get_set_of_ne r9 (by decide), hr9_sp]; decide⟩)
  let r11 := r10.set .x12 (0x0ed0#32 + BitVec.ofNat 32 (4 * 28))
  have s12 := ct_step_jal (d := ⟨r11, mkOnlineSMem st, csrs⟩) (tgt := 0x0008)
    (by omega) (by decide) (by decide) (hfd 12 (by decide) _ rfl) (by decide)
  obtain ⟨rP, stP, cP, hfP, ga0P, ga2P, hstP, hmP⟩ :=
    p1_4x_spec (oIdx := 16) (bIdx := 28) (ra := 0x960#32)
      (regs := r11.set .x1 0x960#32) (st := st) (csrs := csrs)
      (by decide) (by decide) (Or.inl (by decide))
      (RegFile.get_set_same r11 (r := .x1) (by decide) 0x960#32) (by decide)
      (by rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r10 (by decide),
          RegFile.get_set_same r9 (r := .x10) (by decide)])
      (by
        rw [RegFile.get_set_of_ne r11 (by decide),
          RegFile.get_set_same r10 (r := .x12) (by decide)])
  -- j = 4 via ct_p1_step (words 600..630)
  obtain ⟨r4s, p4, w1_4, w2_4, w3_4, w4_4, cJ4, hf4, g4_6, g4_7, g4_26, g4_5, hmJ4⟩ :=
    ct_p1_step (sw := 600) (j := 0) (oIdx := 20) (bIdx := 32)
      (w0 := .x5) (w1 := .x6) (w2 := .x7) (w3 := .x26)
      (regs := rP) (st := stP) (csrs := csrs) (by omega) (by omega) (by decide) (by decide)
      (by simp) hJ4 ga0P ga2P
  let st4 := stackSet stP ⟨20, by decide⟩ p4
  have hrP_n : rP.get .x8 = 0xfc632551#32 ∧ rP.get .x9 = 0xf3b9cac2#32 ∧
      rP.get .x3 = 0xa7179e84#32 ∧ rP.get .x4 = 0xbce6faad#32 ∧ rP.get .x2 = 0x0ed0#32 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfP .x8 (by simp)]; simp only [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [RegFile.get_set_same _ (by decide)]; rfl
    · rw [hfP .x9 (by simp)]; simp only [r11, r10, r9, r8, r7, r6, r5, r4, r3]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [RegFile.get_set_same _ (by decide)]; rfl
    · rw [hfP .x3 (by simp)]; simp only [r11, r10, r9, r8, r7, r6, r5, r4]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [RegFile.get_set_same _ (by decide)]; rfl
    · rw [hfP .x4 (by simp)]; simp only [r11, r10, r9, r8, r7, r6, r5]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [RegFile.get_set_same _ (by decide)]; rfl
    · rw [hfP .x2 (by simp), RegFile.get_set_of_ne r11 (by decide),
        RegFile.get_set_of_ne r10 (by decide), RegFile.get_set_of_ne r9 (by decide), hr9_sp]
  have hr4_fix : r4s.get .x8 = 0xfc632551#32 ∧ r4s.get .x9 = 0xf3b9cac2#32 ∧
      r4s.get .x3 = 0xa7179e84#32 ∧ r4s.get .x4 = 0xbce6faad#32 ∧ r4s.get .x2 = 0x0ed0#32 ∧
      r4s.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 20) ∧
      r4s.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 32) :=
    ⟨(hf4 .x8 (by simp)).trans hrP_n.1, (hf4 .x9 (by simp)).trans hrP_n.2.1,
     (hf4 .x3 (by simp)).trans hrP_n.2.2.1, (hf4 .x4 (by simp)).trans hrP_n.2.2.2.1,
     (hf4 .x2 (by simp)).trans hrP_n.2.2.2.2, (hf4 .x10 (by simp)).trans ga0P,
     (hf4 .x12 (by simp)).trans ga2P⟩
  -- j = 5 (631..656)
  unfold barrettStep3J5Specs at hJ5; simp only [List.append_assoc] at hJ5
  have h5lw := checkWordSpecs_append_left hJ5
  have h5r1 := checkWordSpecs_append_right_eq hJ5 (sw' := 632) rfl
  have h5w0 := checkWordSpecs_append_left h5r1
  have h5r2 := checkWordSpecs_append_right_eq h5r1 (sw' := 637) (by simp [wmac0WordSpecs])
  have h5sw := checkWordSpecs_append_left h5r2
  have h5r3 := checkWordSpecs_append_right_eq h5r2 (sw' := 638) rfl
  have h5w1 := checkWordSpecs_append_left h5r3
  have h5r4 := checkWordSpecs_append_right_eq h5r3 (sw' := 646) (by simp [wmacWordSpecs])
  have h5w2 := checkWordSpecs_append_left h5r4
  have h5tl := checkWordSpecs_append_right_eq h5r4 (sw' := 654) (by simp [wmacWordSpecs])
  obtain ⟨r5a, c5a, f5a, g5a⟩ := ct_lw_ex (sw := 631) (idx := ⟨33, by decide⟩)
    (regs := r4s) (st := st4) (csrs := csrs) (by omega) (by omega) (by decide) h5lw
    (by rw [hr4_fix.2.2.2.2.2.2]; decide)
  obtain ⟨r5b, p5, c5_1, c5b, f5b, g5b_6, g5b_11, hm5a⟩ := ct_wmac0_ex (sw := 632)
    (regs := r5a) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) h5w0 (by decide)
  have c5sw := ct_step_sw_stack (regs := r5b) (st := st4) (csrs := csrs) (pc := 4 * 637) (sz := 4)
    (idx := ⟨21, by decide⟩) (by omega)
    (by simpa using fetchDecode_compute_of_w32 h5sw (i := 0) (by decide) rfl (by omega) (by omega))
    (by rw [f5b .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      f5a .x10 (by decide), hr4_fix.2.2.2.2.2.1]; decide)
  rw [g5b_6, show 4 * 637 + 4 = 4 * 638 by omega] at c5sw
  let st5 := stackSet st4 ⟨21, by decide⟩ p5
  obtain ⟨r5c, w2_5, c5_2, c5c, f5c, g5c_7, g5c_11, hm5b⟩ := ct_wmac_ex (sw := 638)
    (regs := r5b) (mem := mkOnlineSMem st5) (csrs := csrs) (by omega) (by omega) h5w1 (by decide)
  obtain ⟨r5d, w3_5, c5_3, c5d, f5d, g5d_26, g5d_11, hm5c⟩ := ct_wmac_ex (sw := 646)
    (regs := r5c) (mem := mkOnlineSMem st5) (csrs := csrs) (by omega) (by omega) h5w2 (by decide)
  obtain ⟨r5e, c5e, f5e, g5e_5⟩ := ct_mul_add2_ex (sw := 654)
    (regs := r5d) (mem := mkOnlineSMem st5) (csrs := csrs) (by omega) (by omega)
    (by decide) (by decide) h5tl
  have h5fix : ∀ r : Reg, r ∈ ([.x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) →
      r5e.get r = r4s.get r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [f5e _ (by decide) (by decide) (by decide),
        f5d _ (by decide) (by decide) (by decide) (by decide) (by decide),
        f5c _ (by decide) (by decide) (by decide) (by decide) (by decide),
        f5b _ (by decide) (by decide) (by decide) (by decide) (by decide),
        f5a _ (by decide)]
  -- j = 6 (657..674)
  unfold barrettStep3J6Specs at hJ6; simp only [List.append_assoc] at hJ6
  have h6lw := checkWordSpecs_append_left hJ6
  have h6r1 := checkWordSpecs_append_right_eq hJ6 (sw' := 658) rfl
  have h6w0 := checkWordSpecs_append_left h6r1
  have h6r2 := checkWordSpecs_append_right_eq h6r1 (sw' := 663) (by simp [wmac0WordSpecs])
  have h6sw := checkWordSpecs_append_left h6r2
  have h6r3 := checkWordSpecs_append_right_eq h6r2 (sw' := 664) rfl
  have h6w1 := checkWordSpecs_append_left h6r3
  have h6tl := checkWordSpecs_append_right_eq h6r3 (sw' := 672) (by simp [wmacWordSpecs])
  obtain ⟨r6a, c6a, f6a, g6a⟩ := ct_lw_ex (sw := 657) (idx := ⟨34, by decide⟩)
    (regs := r5e) (st := st5) (csrs := csrs) (by omega) (by omega) (by decide) h6lw
    (by rw [h5fix .x12 (by simp), hr4_fix.2.2.2.2.2.2]; decide)
  obtain ⟨r6b, p6, c6_1, c6b, f6b, g6b_7, g6b_11, hm6a⟩ := ct_wmac0_ex (sw := 658)
    (regs := r6a) (mem := mkOnlineSMem st5) (csrs := csrs) (by omega) (by omega) h6w0 (by decide)
  have c6sw := ct_step_sw_stack (regs := r6b) (st := st5) (csrs := csrs) (pc := 4 * 663) (sz := 4)
    (idx := ⟨22, by decide⟩) (by omega)
    (by simpa using fetchDecode_compute_of_w32 h6sw (i := 0) (by decide) rfl (by omega) (by omega))
    (by rw [f6b .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      f6a .x10 (by decide), h5fix .x10 (by simp), hr4_fix.2.2.2.2.2.1]; decide)
  rw [g6b_7, show 4 * 663 + 4 = 4 * 664 by omega] at c6sw
  let st6 := stackSet st5 ⟨22, by decide⟩ p6
  obtain ⟨r6c, w3_6, c6_2, c6c, f6c, g6c_26, g6c_11, hm6b⟩ := ct_wmac_ex (sw := 664)
    (regs := r6b) (mem := mkOnlineSMem st6) (csrs := csrs) (by omega) (by omega) h6w1 (by decide)
  obtain ⟨r6d, c6d, f6d, g6d_5⟩ := ct_mul_add2_ex (sw := 672)
    (regs := r6c) (mem := mkOnlineSMem st6) (csrs := csrs) (by omega) (by omega)
    (by decide) (by decide) h6tl
  have h6fix : ∀ r : Reg, r ∈ ([.x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) →
      r6d.get r = r4s.get r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [f6d _ (by decide) (by decide) (by decide),
        f6c _ (by decide) (by decide) (by decide) (by decide) (by decide),
        f6b _ (by decide) (by decide) (by decide) (by decide) (by decide),
        f6a _ (by decide), h5fix _ (by simp)]
  -- j = 7 (675..684)
  unfold barrettStep3J7Specs at hJ7; simp only [List.append_assoc] at hJ7
  have h7lw := checkWordSpecs_append_left hJ7
  have h7r1 := checkWordSpecs_append_right_eq hJ7 (sw' := 676) rfl
  have h7w0 := checkWordSpecs_append_left h7r1
  have h7r2 := checkWordSpecs_append_right_eq h7r1 (sw' := 681) (by simp [wmac0WordSpecs])
  have h7sw := checkWordSpecs_append_left h7r2
  have h7tl := checkWordSpecs_append_right_eq h7r2 (sw' := 682) rfl
  obtain ⟨r7a, c7a, f7a, g7a⟩ := ct_lw_ex (sw := 675) (idx := ⟨35, by decide⟩)
    (regs := r6d) (st := st6) (csrs := csrs) (by omega) (by omega) (by decide) h7lw
    (by rw [h6fix .x12 (by simp), hr4_fix.2.2.2.2.2.2]; decide)
  obtain ⟨r7b, p7, c7_1, c7b, f7b, g7b_26, g7b_11, hm7a⟩ := ct_wmac0_ex (sw := 676)
    (regs := r7a) (mem := mkOnlineSMem st6) (csrs := csrs) (by omega) (by omega) h7w0 (by decide)
  have c7sw := ct_step_sw_stack (regs := r7b) (st := st6) (csrs := csrs) (pc := 4 * 681) (sz := 4)
    (idx := ⟨23, by decide⟩) (by omega)
    (by simpa using fetchDecode_compute_of_w32 h7sw (i := 0) (by decide) rfl (by omega) (by omega))
    (by rw [f7b .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      f7a .x10 (by decide), h6fix .x10 (by simp), hr4_fix.2.2.2.2.2.1]; decide)
  rw [g7b_26, show 4 * 681 + 4 = 4 * 682 by omega] at c7sw
  let st7 := stackSet st6 ⟨23, by decide⟩ p7
  obtain ⟨r7c, c7c, f7c, g7c_15⟩ := ct_mul_add2_ex (sw := 682)
    (regs := r7b) (mem := mkOnlineSMem st7) (csrs := csrs) (by omega) (by omega)
    (by decide) (by decide) h7tl
  have hst7_oth : ∀ i : Fin 76, ¬(16 ≤ i.val ∧ i.val < 24) → st7 i = st i := fun i hi => by
    simp only [st7, st6, st5, st4]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    exact hstP i (by omega)
  refine ⟨r7c, st7, ?_, ?_, hst7_oth, ?_⟩
  · have hP0 := (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans
      s7).trans s8).trans s9).trans s10).trans s11).trans s12
    have hP5 := ((((c5a.trans c5b).trans c5sw).trans c5c).trans c5d).trans c5e
    have hP6 := (((c6a.trans c6b).trans c6sw).trans c6c).trans c6d
    have hP7 := ((c7a.trans c7b).trans c7sw).trans c7c
    simpa [barrettStep3Leak, List.append_assoc] using
      (((((hP0.trans cP).trans cJ4).trans hP5).trans hP6).trans hP7)
  · rw [f7c .x2 (by decide) (by decide) (by decide),
      f7b .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
      f7a .x2 (by decide), h6fix .x2 (by simp), hr4_fix.2.2.2.2.1]
  · -- Stitch `barrett_step3_plo_alg`
    have hw0 : evalWords32 [(r11.set .x1 0x960#32).get .x5, (r11.set .x1 0x960#32).get .x6,
        (r11.set .x1 0x960#32).get .x7, (r11.set .x1 0x960#32).get .x26] = 0 := by
      have g5 : (r11.set .x1 0x960#32).get .x5 = 0#32 := by
        rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r10 (by decide),
          RegFile.get_set_of_ne r9 (by decide), RegFile.get_set_of_ne r8 (by decide),
          RegFile.get_set_of_ne r7 (by decide), RegFile.get_set_of_ne r6 (by decide),
          RegFile.get_set_same r5 (by decide)]
      have g6 : (r11.set .x1 0x960#32).get .x6 = 0#32 := by
        rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r10 (by decide),
          RegFile.get_set_of_ne r9 (by decide), RegFile.get_set_of_ne r8 (by decide),
          RegFile.get_set_of_ne r7 (by decide), RegFile.get_set_same r6 (by decide)]
      have g7 : (r11.set .x1 0x960#32).get .x7 = 0#32 := by
        rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r10 (by decide),
          RegFile.get_set_of_ne r9 (by decide), RegFile.get_set_of_ne r8 (by decide),
          RegFile.get_set_same r7 (by decide)]
      have g26 : (r11.set .x1 0x960#32).get .x26 = 0#32 := by
        rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r10 (by decide),
          RegFile.get_set_of_ne r9 (by decide), RegFile.get_set_same r8 (by decide)]
      rw [g5, g6, g7, g26]; decide
    have hn4 : evalWords32 [(r11.set .x1 0x960#32).get .x8, (r11.set .x1 0x960#32).get .x9,
        (r11.set .x1 0x960#32).get .x3, (r11.set .x1 0x960#32).get .x4] =
        evalWords32 [0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32] := by
      rw [← hfP .x8 (by simp), ← hfP .x9 (by simp), ← hfP .x3 (by simp), ← hfP .x4 (by simp),
        hrP_n.1, hrP_n.2.1, hrP_n.2.2.1, hrP_n.2.2.2.1]
    have hP03 : stackSlice st7 16 4 (by decide) = stackSlice stP 16 4 (by decide) :=
      stackSlice_eq_of_eq _ fun k hk => by
        simp only [st7, st6, st5, st4]
        repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hP47 : stackSlice st7 20 4 (by decide) = [p4, p5, p6, p7] :=
      stackSlice_set4 stP 20 (by decide) p4 p5 p6 p7
    have hQ03 : stackSlice st 28 4 (by decide) =
        [st ⟨28, by decide⟩, st ⟨29, by decide⟩, st ⟨30, by decide⟩, st ⟨31, by decide⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _; rw [stackSlice_length] at hk; rw [stackSlice_getElem _ _ _ _ hk]
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    have hQ8 : stackSlice st 28 8 (by decide) =
        [st ⟨28, by decide⟩, st ⟨29, by decide⟩, st ⟨30, by decide⟩, st ⟨31, by decide⟩,
         st ⟨32, by decide⟩, st ⟨33, by decide⟩, st ⟨34, by decide⟩, st ⟨35, by decide⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _; rw [stackSlice_length] at hk; rw [stackSlice_getElem _ _ _ _ hk]
      have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hP03_l : stackSlice stP 16 4 (by decide) =
        [stP ⟨16, by decide⟩, stP ⟨17, by decide⟩, stP ⟨18, by decide⟩, stP ⟨19, by decide⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _; rw [stackSlice_length] at hk; rw [stackSlice_getElem _ _ _ _ hk]
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    have hP9 : stackSlice st7 16 8 (by decide) ++ [r7c.get .x15] =
        [stP ⟨16, by decide⟩, stP ⟨17, by decide⟩, stP ⟨18, by decide⟩, stP ⟨19, by decide⟩,
         p4, p5, p6, p7, r7c.get .x15] := by
      rw [stackSlice_split8 st7 16 (by decide), hP03, hP03_l, hP47]; rfl
    rw [hP9, hQ8, ← evalWords32_constNLo4]
    have hstP32 : stP ⟨32, by decide⟩ = st ⟨32, by decide⟩ := hstP _ (by decide)
    have hst4_33 : st4 ⟨33, by decide⟩ = st ⟨33, by decide⟩ :=
      (stackSet_ne stP (by decide) p4).trans (hstP _ (by decide))
    have hst5_34 : st5 ⟨34, by decide⟩ = st ⟨34, by decide⟩ :=
      (stackSet_ne st4 (by decide) p5).trans
        ((stackSet_ne stP (by decide) p4).trans (hstP _ (by decide)))
    have hst6_35 : st6 ⟨35, by decide⟩ = st ⟨35, by decide⟩ :=
      (stackSet_ne st5 (by decide) p6).trans
        ((stackSet_ne st4 (by decide) p5).trans
          ((stackSet_ne stP (by decide) p4).trans (hstP _ (by decide))))
    rw [hw0, hn4, hP03_l, hQ03, Nat.zero_add] at hmP
    rw [hrP_n.1, hrP_n.2.1, hrP_n.2.2.1, hrP_n.2.2.2.1, hstP32] at hmJ4
    have hm5a' : p5.toNat + 2 ^ 32 * c5_1.toNat =
        w1_4.toNat + (0xfc632551#32 : BitVec 32).toNat * (st ⟨33, by decide⟩).toNat := by
      rw [f5a .x6 (by decide), g4_6, f5a .x8 (by decide), hr4_fix.1, g5a, hst4_33] at hm5a
      exact hm5a
    have hm5b' : w2_5.toNat + 2 ^ 32 * c5_2.toNat =
        w2_4.toNat + (0xf3b9cac2#32 : BitVec 32).toNat * (st ⟨33, by decide⟩).toNat +
          c5_1.toNat := by
      rw [f5b .x7 (by decide) (by decide) (by decide) (by decide) (by decide), f5a .x7 (by decide),
        g4_7, f5b .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5a .x9 (by decide),
        hr4_fix.2.1, f5b .x27 (by decide) (by decide) (by decide) (by decide) (by decide), g5a,
        hst4_33, g5b_11] at hm5b
      exact hm5b
    have hm5c' : w3_5.toNat + 2 ^ 32 * c5_3.toNat =
        w3_4.toNat + (0xa7179e84#32 : BitVec 32).toNat * (st ⟨33, by decide⟩).toNat +
          c5_2.toNat := by
      rw [f5c .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5b .x26 (by decide) (by decide) (by decide) (by decide) (by decide), f5a .x26 (by decide),
        g4_26, f5c .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5b .x3 (by decide) (by decide) (by decide) (by decide) (by decide), f5a .x3 (by decide),
        hr4_fix.2.2.1, f5c .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5b .x27 (by decide) (by decide) (by decide) (by decide) (by decide), g5a, hst4_33,
        g5c_11] at hm5c
      exact hm5c
    have hm5d' : r5e.get .x5 = w4_4 + 0xbce6faad#32 * st ⟨33, by decide⟩ + c5_3 := by
      rw [f5d .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5c .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5b .x5 (by decide) (by decide) (by decide) (by decide) (by decide), f5a .x5 (by decide),
        g4_5, f5d .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5c .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5b .x4 (by decide) (by decide) (by decide) (by decide) (by decide), f5a .x4 (by decide),
        hr4_fix.2.2.2.1, f5d .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5c .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        f5b .x27 (by decide) (by decide) (by decide) (by decide) (by decide), g5a, hst4_33,
        g5d_11] at g5e_5
      exact g5e_5
    have hm6a' : p6.toNat + 2 ^ 32 * c6_1.toNat =
        w2_5.toNat + (0xfc632551#32 : BitVec 32).toNat * (st ⟨34, by decide⟩).toNat := by
      rw [f6a .x7 (by decide), f5e .x7 (by decide) (by decide) (by decide),
        f5d .x7 (by decide) (by decide) (by decide) (by decide) (by decide), g5c_7,
        f6a .x8 (by decide), h5fix .x8 (by simp), hr4_fix.1, g6a, hst5_34] at hm6a
      exact hm6a
    have hm6b' : w3_6.toNat + 2 ^ 32 * c6_2.toNat =
        w3_5.toNat + (0xf3b9cac2#32 : BitVec 32).toNat * (st ⟨34, by decide⟩).toNat +
          c6_1.toNat := by
      rw [f6b .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
        f6a .x26 (by decide),
        f5e .x26 (by decide) (by decide) (by decide), g5d_26,
        f6b .x9 (by decide) (by decide) (by decide) (by decide) (by decide), f6a .x9 (by decide),
        h5fix .x9 (by simp), hr4_fix.2.1,
        f6b .x27 (by decide) (by decide) (by decide) (by decide) (by decide), g6a, hst5_34,
        g6b_11] at hm6b
      exact hm6b
    have hm6c' : r6d.get .x5 = r5e.get .x5 + 0xa7179e84#32 * st ⟨34, by decide⟩ + c6_2 := by
      rw [f6c .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
        f6b .x5 (by decide) (by decide) (by decide) (by decide) (by decide), f6a .x5 (by decide),
        f6c .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        f6b .x3 (by decide) (by decide) (by decide) (by decide) (by decide), f6a .x3 (by decide),
        h5fix .x3 (by simp), hr4_fix.2.2.1,
        f6c .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        f6b .x27 (by decide) (by decide) (by decide) (by decide) (by decide), g6a, hst5_34,
        g6c_11] at g6d_5
      exact g6d_5
    have hm7a' : p7.toNat + 2 ^ 32 * c7_1.toNat =
        w3_6.toNat + (0xfc632551#32 : BitVec 32).toNat * (st ⟨35, by decide⟩).toNat := by
      rw [f7a .x26 (by decide), f6d .x26 (by decide) (by decide) (by decide), g6c_26,
        f7a .x8 (by decide), h6fix .x8 (by simp), hr4_fix.1, g7a, hst6_35] at hm7a
      exact hm7a
    have hm7b' : r7c.get .x15 = r6d.get .x5 + 0xf3b9cac2#32 * st ⟨35, by decide⟩ + c7_1 := by
      rw [f7b .x5 (by decide) (by decide) (by decide) (by decide) (by decide), f7a .x5 (by decide),
        f7b .x9 (by decide) (by decide) (by decide) (by decide) (by decide), f7a .x9 (by decide),
        h6fix .x9 (by simp), hr4_fix.2.1,
        f7b .x27 (by decide) (by decide) (by decide) (by decide) (by decide), g7a, hst6_35,
        g7b_11] at g7c_15
      exact g7c_15
    exact barrett_step3_plo_alg hmP hmJ4 hm5a' hm5b' hm5c' hm5d' hm6a' hm6b' hm6c' hm7a' hm7b'

/-! ## 2. `barrett_mod_n` Step 4 (`0x0ab4..0x0ca4`, words `685..808`): `rem = T - q * n256` -/

noncomputable def barrettStep4LoSpecs : List WordSpec :=
  [ .w32 ⟨.LW .x13 { base := .x2, offset := .int64 0 }⟩
  , .w32 ⟨.LW .x14 { base := .x2, offset := .int64 64 }⟩
  , .w32 ⟨.SLTU .x9 .x13 .x14⟩
  , .w32 ⟨.SUB .x5 .x13 .x14⟩
  , .w32 ⟨.LW .x13 { base := .x2, offset := .int64 4 }⟩
  , .w32 ⟨.LW .x14 { base := .x2, offset := .int64 68 }⟩
  , .w32 ⟨.SLTU .x3 .x13 .x14⟩
  , .w32 ⟨.SUB .x13 .x13 .x14⟩
  , .w32 ⟨.SLTU .x4 .x13 .x9⟩
  , .w32 ⟨.SUB .x6 .x13 .x9⟩
  , .w32 ⟨.ADD .x9 .x3 .x4⟩
  , .w32 ⟨.LW .x13 { base := .x2, offset := .int64 8 }⟩
  , .w32 ⟨.LW .x14 { base := .x2, offset := .int64 72 }⟩
  , .w32 ⟨.SLTU .x3 .x13 .x14⟩
  , .w32 ⟨.SUB .x13 .x13 .x14⟩
  , .w32 ⟨.SLTU .x4 .x13 .x9⟩
  , .w32 ⟨.SUB .x7 .x13 .x9⟩
  , .w32 ⟨.ADD .x9 .x3 .x4⟩
  , .w32 ⟨.LW .x13 { base := .x2, offset := .int64 12 }⟩
  , .w32 ⟨.LW .x14 { base := .x2, offset := .int64 76 }⟩
  , .w32 ⟨.SLTU .x3 .x13 .x14⟩
  , .w32 ⟨.SUB .x13 .x13 .x14⟩
  , .w32 ⟨.SLTU .x4 .x13 .x9⟩
  , .w32 ⟨.SUB .x27 .x13 .x9⟩
  , .w32 ⟨.ADD .x9 .x3 .x4⟩
  , .w32 ⟨.SUB .x8 .x0 .x9⟩
  , .w32 ⟨.SRAI .x9 .x8 31⟩
  , .w32 ⟨.ADDI .x11 .x2 (.int64 112)⟩
  , .w32 ⟨.ADDI .x12 .x2 (.int64 64)⟩ ]

noncomputable def barrettStep4R4Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x2, offset := .int64 16 }⟩ ] ++ saccAddWordSpecs .x14 ++
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 16 }⟩ ] ++ saccSubWordSpecs .x14 ++
  [ .w32 ⟨.LW .x3 { base := .x11, offset := .int64 0 }⟩ ] ++ saccAddWordSpecs .x3 ++
  [ .w32 ⟨.SW .x8 { base := .x2, offset := .int64 256 }⟩ ] ++ saccShiftWordSpecs

noncomputable def barrettStep4R5Specs : List WordSpec :=
  [ .w16 ⟨.LW .x14 { base := .x2, offset := .int64 20 }⟩
         ⟨.LW .x13 { base := .x12, offset := .int64 20 }⟩
  , .w16 ⟨.ADD .x4 .x0 .x13⟩ ⟨.ADDI .x0 .x0 (.int64 0)⟩ ] ++
  saccAddWordSpecs .x14 ++ saccSubWordSpecs .x4 ++
  [ .w32 ⟨.LW .x26 { base := .x11, offset := .int64 4 }⟩ ] ++ saccAddWordSpecs .x26 ++
  [ .w32 ⟨.SW .x8 { base := .x2, offset := .int64 260 }⟩ ] ++ saccShiftWordSpecs

noncomputable def barrettStep4R6Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x2, offset := .int64 24 }⟩ ] ++ saccAddWordSpecs .x14 ++
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 24 }⟩ ] ++ saccSubWordSpecs .x14 ++
  [ .w32 ⟨.LW .x4 { base := .x11, offset := .int64 8 }⟩ ] ++ saccAddWordSpecs .x4 ++
  saccSubWordSpecs .x3 ++ [ .w32 ⟨.SW .x8 { base := .x2, offset := .int64 264 }⟩ ] ++
  saccShiftWordSpecs

noncomputable def barrettStep4R7Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x2, offset := .int64 28 }⟩ ] ++ saccAddWordSpecs .x14 ++
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 28 }⟩ ] ++ saccSubWordSpecs .x14 ++
  [ .w32 ⟨.LW .x14 { base := .x11, offset := .int64 12 }⟩ ] ++ saccAddWordSpecs .x14 ++
  saccSubWordSpecs .x26 ++ saccAddWordSpecs .x3 ++
  [ .w32 ⟨.SW .x8 { base := .x2, offset := .int64 268 }⟩ ] ++ saccShiftWordSpecs

noncomputable def barrettStep4R8Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x2, offset := .int64 32 }⟩ ] ++ saccAddWordSpecs .x14 ++
  saccSubWordSpecs .x15 ++
  [ .w32 ⟨.LW .x14 { base := .x11, offset := .int64 16 }⟩ ] ++ saccAddWordSpecs .x14 ++
  saccSubWordSpecs .x4 ++ saccAddWordSpecs .x26 ++ saccSubWordSpecs .x3 ++
  [ .w32 ⟨.ADDI .x15 .x8 (.int64 0)⟩
  , .w32 ⟨.ADDI .x8 .x27 (.int64 0)⟩
  , .w32 ⟨.LW .x9 { base := .x2, offset := .int64 256 }⟩
  , .w32 ⟨.LW .x3 { base := .x2, offset := .int64 260 }⟩
  , .w32 ⟨.LW .x4 { base := .x2, offset := .int64 264 }⟩
  , .w32 ⟨.LW .x26 { base := .x2, offset := .int64 268 }⟩ ]

theorem barrettStep4_words_ok :
    checkWordSpecs 685 barrettStep4LoSpecs = true ∧
    checkWordSpecs 714 barrettStep4R4Specs = true ∧
    checkWordSpecs 729 barrettStep4R5Specs = true ∧
    checkWordSpecs 744 barrettStep4R6Specs = true ∧
    checkWordSpecs 762 barrettStep4R7Specs = true ∧
    checkWordSpecs 783 barrettStep4R8Specs = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Opaque 7-step borrow-propagating subtraction `rem[idx] = T[idx] - P[idx] - s1` into `dst`. -/
theorem ct_sub_limb_ex {sw idx : Nat} {dst : Reg}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 7 ≤ 853) (hidx : idx < 4)
    (hdst : dst ≠ .x0 ∧ dst ≠ .x2 ∧ dst ≠ .x3 ∧ dst ≠ .x4 ∧ dst ≠ .x9 ∧ dst ≠ .x13 ∧ dst ≠ .x14)
    (hSpecs : checkWordSpecs sw
      [ .w32 ⟨.LW .x13 { base := .x2, offset := .int64 (Int64.ofNat (4 * idx)) }⟩
      , .w32 ⟨.LW .x14 { base := .x2, offset := .int64 (Int64.ofNat (64 + 4 * idx)) }⟩
      , .w32 ⟨.SLTU .x3 .x13 .x14⟩
      , .w32 ⟨.SUB .x13 .x13 .x14⟩
      , .w32 ⟨.SLTU .x4 .x13 .x9⟩
      , .w32 ⟨.SUB dst .x13 .x9⟩
      , .w32 ⟨.ADD .x9 .x3 .x4⟩ ] = true)
    (hsp : regs.get .x2 = 0x0ed0#32) (hbin : (regs.get .x9).toNat ≤ 1) :
    ∃ (regs' : RegFile 32) (d bout : BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * (sw + 7))⟩
        [ .fetch (BitVec.ofNat 32 (4 * sw)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * idx)) .W32
        , .fetch (BitVec.ofNat 32 (4 * (sw + 1))) 4
        , .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (16 + idx))) .W32
        , .fetch (BitVec.ofNat 32 (4 * (sw + 2))) 4, .fetch (BitVec.ofNat 32 (4 * (sw + 3))) 4
        , .fetch (BitVec.ofNat 32 (4 * (sw + 4))) 4, .fetch (BitVec.ofNat 32 (4 * (sw + 5))) 4
        , .fetch (BitVec.ofNat 32 (4 * (sw + 6))) 4 ] ∧
      (∀ r : Reg, r ≠ .x3 → r ≠ .x4 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ dst →
        regs'.get r = regs.get r) ∧
      regs'.get dst = d ∧ regs'.get .x9 = bout ∧
      d.toNat + (st ⟨16 + idx, by omega⟩).toNat + (regs.get .x9).toNat =
        (st ⟨idx, by omega⟩).toNat + 2 ^ 32 * bout.toNat ∧
      bout.toNat ≤ 1 := by
  have hfd : ∀ (i : Nat) (hi : i < 7) (ins : Instr),
      ([ .w32 ⟨.LW .x13 { base := .x2, offset := .int64 (Int64.ofNat (4 * idx)) }⟩
       , .w32 ⟨.LW .x14 { base := .x2, offset := .int64 (Int64.ofNat (64 + 4 * idx)) }⟩
       , .w32 ⟨.SLTU .x3 .x13 .x14⟩, .w32 ⟨.SUB .x13 .x13 .x14⟩
       , .w32 ⟨.SLTU .x4 .x13 .x9⟩, .w32 ⟨.SUB dst .x13 .x9⟩
       , .w32 ⟨.ADD .x9 .x3 .x4⟩ ] : List WordSpec)[i]'(by simp; omega) = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (sw + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hSpecs (i := i) (by simp; omega) hsp (by omega) (by omega)
  let x := st ⟨idx, by omega⟩
  let y := st ⟨16 + idx, by omega⟩
  let bin := regs.get .x9
  let b1 : BitVec 32 := if x.ult y then 1#32 else 0#32
  let d1 := x - y
  let b2 : BitVec 32 := if d1.ult bin then 1#32 else 0#32
  let d := d1 - bin
  let bout := b1 + b2
  have h0 : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw)) =
      some (4, ⟨.LW .x13 { base := .x2, offset := .int64 (Int64.ofNat (4 * idx)) }⟩) := by
    have t := hfd 0 (by omega) _ rfl; rwa [Nat.add_zero] at t
  have s0 := ct_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (pc := 4 * sw) (sz := 4)
    (idx := ⟨idx, by omega⟩) (by omega) h0
    (by rw [hsp]; simpa using stackAddr_add 0 idx (by omega))
  let r1 := regs.set .x13 x
  have s1 := ct_step_lw_stack (regs := r1) (st := st) (csrs := csrs) (pc := 4 * (sw + 1)) (sz := 4)
    (idx := ⟨16 + idx, by omega⟩) (by omega) (hfd 1 (by omega) _ rfl)
    (by rw [RegFile.get_set_of_ne regs (by decide), hsp]
        have h16 := stackAddr_add_imm 0 (64 + 4 * idx) (by omega)
        simpa [Nat.mul_add] using h16)
  let r2 := r1.set .x14 y
  have s2 := ct_step_alu3 (d := ⟨r2, mkOnlineSMem st, csrs⟩) (pc := 4 * (sw + 2)) (sz := 4)
    (v := b1) (by omega) (hfd 2 (by omega) _ rfl)
    (Or.inr (Or.inr (Or.inl ⟨.x13, .x14, rfl, by
      rw [RegFile.get_set_of_ne r1 (by decide), RegFile.get_set_same regs (by decide),
        RegFile.get_set_same r1 (by decide)]⟩)))
  let r3 := r2.set .x3 b1
  have s3 := ct_step_alu3 (d := ⟨r3, mkOnlineSMem st, csrs⟩) (pc := 4 * (sw + 3)) (sz := 4)
    (v := d1) (by omega) (hfd 3 (by omega) _ rfl)
    (Or.inr (Or.inl ⟨.x13, .x14, rfl, by
      rw [RegFile.get_set_of_ne r2 (by decide), RegFile.get_set_of_ne r1 (by decide),
        RegFile.get_set_same regs (by decide), RegFile.get_set_of_ne r2 (by decide),
        RegFile.get_set_same r1 (by decide)]⟩))
  let r4 := r3.set .x13 d1
  have hr4_9 : r4.get .x9 = bin := by
    dsimp only [r4, r3, r2, r1]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
  have s4 := ct_step_alu3 (d := ⟨r4, mkOnlineSMem st, csrs⟩) (pc := 4 * (sw + 4)) (sz := 4)
    (v := b2) (by omega) (hfd 4 (by omega) _ rfl)
    (Or.inr (Or.inr (Or.inl ⟨.x13, .x9, rfl, by
      rw [RegFile.get_set_same r3 (by decide), hr4_9]⟩)))
  let r5 := r4.set .x4 b2
  have s5 := ct_step_alu3 (d := ⟨r5, mkOnlineSMem st, csrs⟩) (pc := 4 * (sw + 5)) (sz := 4)
    (v := d) (by omega) (hfd 5 (by omega) _ rfl)
    (Or.inr (Or.inl ⟨.x13, .x9, rfl, by
      rw [RegFile.get_set_of_ne r4 (by decide), RegFile.get_set_same r3 (by decide),
        RegFile.get_set_of_ne r4 (by decide), hr4_9]⟩))
  let r6 := r5.set dst d
  have s6 := ct_step_alu3 (d := ⟨r6, mkOnlineSMem st, csrs⟩) (pc := 4 * (sw + 6)) (sz := 4)
    (v := bout) (by omega) (hfd 6 (by omega) _ rfl)
    (Or.inl ⟨.x3, .x4, rfl, by
      rw [RegFile.get_set_of_ne r5 hdst.2.2.1, RegFile.get_set_of_ne r4 (by decide),
        RegFile.get_set_of_ne r3 (by decide), RegFile.get_set_same r2 (by decide),
        RegFile.get_set_of_ne r5 hdst.2.2.2.1, RegFile.get_set_same r4 (by decide)]⟩)
  let r7 := r6.set .x9 bout
  have ⟨hEq, hBle⟩ := u32_sbb_borrow_spec x y bin hbin
  refine ⟨r7, d, bout, ?_, fun r h3 h4 h9 h13 h14 hd => ?_, ?_,
    RegFile.get_set_same r6 (by decide) _,
    hEq, hBle⟩
  · rw [show 4 * sw + 4 = 4 * (sw + 1) by omega] at s0
    rw [show 4 * (sw + 1) + 4 = 4 * (sw + 2) by omega] at s1
    rw [show 4 * (sw + 2) + 4 = 4 * (sw + 3) by omega] at s2
    rw [show 4 * (sw + 3) + 4 = 4 * (sw + 4) by omega] at s3
    rw [show 4 * (sw + 4) + 4 = 4 * (sw + 5) by omega] at s4
    rw [show 4 * (sw + 5) + 4 = 4 * (sw + 6) by omega] at s5
    rw [show 4 * (sw + 6) + 4 = 4 * (sw + 7) by omega] at s6
    simpa [List.append_assoc] using
      (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6
  · rw [RegFile.get_set_of_ne r6 h9.symm, RegFile.get_set_of_ne r5 hd.symm,
      RegFile.get_set_of_ne r4 h4.symm, RegFile.get_set_of_ne r3 h13.symm,
      RegFile.get_set_of_ne r2 h3.symm, RegFile.get_set_of_ne r1 h14.symm,
      RegFile.get_set_of_ne regs h13.symm]
  · rw [RegFile.get_set_of_ne r6 hdst.2.2.2.2.1.symm, RegFile.get_set_same r5 hdst.1]

noncomputable def barrettStep4LoLeak : LeakTrace 32 :=
  [ .fetch 0xab4#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 0)) .W32
  , .fetch 0xab8#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 16)) .W32
  , .fetch 0xabc#32 4, .fetch 0xac0#32 4
  , .fetch (BitVec.ofNat 32 (4 * 689)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 1)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 690)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 17)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 691)) 4, .fetch (BitVec.ofNat 32 (4 * 692)) 4
  , .fetch (BitVec.ofNat 32 (4 * 693)) 4, .fetch (BitVec.ofNat 32 (4 * 694)) 4
  , .fetch (BitVec.ofNat 32 (4 * 695)) 4
  , .fetch (BitVec.ofNat 32 (4 * 696)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 2)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 697)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 18)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 698)) 4, .fetch (BitVec.ofNat 32 (4 * 699)) 4
  , .fetch (BitVec.ofNat 32 (4 * 700)) 4, .fetch (BitVec.ofNat 32 (4 * 701)) 4
  , .fetch (BitVec.ofNat 32 (4 * 702)) 4
  , .fetch (BitVec.ofNat 32 (4 * 703)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 3)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 704)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 19)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 705)) 4, .fetch (BitVec.ofNat 32 (4 * 706)) 4
  , .fetch (BitVec.ofNat 32 (4 * 707)) 4, .fetch (BitVec.ofNat 32 (4 * 708)) 4
  , .fetch (BitVec.ofNat 32 (4 * 709)) 4
  , .fetch (BitVec.ofNat 32 (4 * 710)) 4, .fetch (BitVec.ofNat 32 (4 * 711)) 4
  , .fetch (BitVec.ofNat 32 (4 * 712)) 4, .fetch (BitVec.ofNat 32 (4 * 713)) 4 ]

noncomputable def barrettStep4MidLeak : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 (4 * 714)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 4)) .W32 ] ++
  fetch3Leak (4 * 715) ++
  [ .fetch (BitVec.ofNat 32 (4 * 718)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 20)) .W32 ] ++
  fetch3Leak (4 * 719) ++
  [ .fetch (BitVec.ofNat 32 (4 * 722)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 28)) .W32 ] ++
  fetch3Leak (4 * 723) ++
  [ .fetch (BitVec.ofNat 32 (4 * 726)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 64)) .W32 ] ++
  fetch2Leak (4 * 727) ++
  [ .fetch (BitVec.ofNat 32 (4 * 729)) 2, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 5)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 729 + 2)) 2, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 21)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 730)) 2, .fetch (BitVec.ofNat 32 (4 * 730 + 2)) 2 ] ++
  fetch3Leak (4 * 731) ++ fetch3Leak (4 * 734) ++
  [ .fetch (BitVec.ofNat 32 (4 * 737)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 29)) .W32 ] ++
  fetch3Leak (4 * 738) ++
  [ .fetch (BitVec.ofNat 32 (4 * 741)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 65)) .W32 ] ++
  fetch2Leak (4 * 742) ++
  [ .fetch (BitVec.ofNat 32 (4 * 744)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 6)) .W32 ] ++
  fetch3Leak (4 * 745) ++
  [ .fetch (BitVec.ofNat 32 (4 * 748)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 22)) .W32 ] ++
  fetch3Leak (4 * 749) ++
  [ .fetch (BitVec.ofNat 32 (4 * 752)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 30)) .W32 ] ++
  fetch3Leak (4 * 753) ++ fetch3Leak (4 * 756) ++
  [ .fetch (BitVec.ofNat 32 (4 * 759)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 66)) .W32 ] ++
  fetch2Leak (4 * 760)

noncomputable def barrettStep4HiLeak : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 (4 * 762)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 7)) .W32 ] ++
  fetch3Leak (4 * 763) ++
  [ .fetch (BitVec.ofNat 32 (4 * 766)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 23)) .W32 ] ++
  fetch3Leak (4 * 767) ++
  [ .fetch (BitVec.ofNat 32 (4 * 770)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 31)) .W32 ] ++
  fetch3Leak (4 * 771) ++ fetch3Leak (4 * 774) ++ fetch3Leak (4 * 777) ++
  [ .fetch (BitVec.ofNat 32 (4 * 780)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 67)) .W32 ] ++
  fetch2Leak (4 * 781) ++
  [ .fetch (BitVec.ofNat 32 (4 * 783)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 8)) .W32 ] ++
  fetch3Leak (4 * 784) ++ fetch3Leak (4 * 787) ++
  [ .fetch (BitVec.ofNat 32 (4 * 790)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 32)) .W32 ] ++
  fetch3Leak (4 * 791) ++ fetch3Leak (4 * 794) ++ fetch3Leak (4 * 797) ++ fetch3Leak (4 * 800) ++
  [ .fetch (BitVec.ofNat 32 (4 * 803)) 4, .fetch (BitVec.ofNat 32 (4 * 804)) 4
  , .fetch (BitVec.ofNat 32 (4 * 805)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 64)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 806)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 65)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 807)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 66)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 808)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 67)) .W32 ]

noncomputable def barrettStep4Leak : LeakTrace 32 :=
  barrettStep4LoLeak ++ barrettStep4MidLeak ++ barrettStep4HiLeak

theorem barrett_step4_lo_spec
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hsp : regs.get .x2 = 0x0ed0#32) :
    ∃ (q7 : RegFile 32) (b0v b1v b2v b3v : BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0ab4⟩
        ⟨⟨q7, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * 714)⟩
        barrettStep4LoLeak ∧
      q7.get .x2 = 0x0ed0#32 ∧
      q7.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) ∧
      q7.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) ∧
      q7.get .x15 = regs.get .x15 ∧
      saccVal (q7.get .x8) (q7.get .x9) = -(b3v.toNat : Int) ∧
      -1 ≤ (q7.get .x9).toInt ∧ (q7.get .x9).toInt ≤ 0 ∧
      (q7.get .x5).toNat + (st ⟨16, by decide⟩).toNat =
        (st ⟨0, by decide⟩).toNat + 2 ^ 32 * b0v.toNat ∧
      (q7.get .x6).toNat + (st ⟨17, by decide⟩).toNat + b0v.toNat =
        (st ⟨1, by decide⟩).toNat + 2 ^ 32 * b1v.toNat ∧
      (q7.get .x7).toNat + (st ⟨18, by decide⟩).toNat + b1v.toNat =
        (st ⟨2, by decide⟩).toNat + 2 ^ 32 * b2v.toNat ∧
      (q7.get .x27).toNat + (st ⟨19, by decide⟩).toNat + b2v.toNat =
        (st ⟨3, by decide⟩).toNat + 2 ^ 32 * b3v.toNat := by
  have ⟨hLo, _, _, _, _, _⟩ := barrettStep4_words_ok
  -- Step 4a: rem[0..3] (words 685..713)
  unfold barrettStep4LoSpecs at hLo
  have hfdLo : ∀ (i : Nat) (hi : i < 29) (ins : Instr),
      (barrettStep4LoSpecs[i]'(by simp [barrettStep4LoSpecs]; omega)) = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (685 + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hLo (i := i) (by simp; omega) hsp
      (by omega) (by omega)
  have hSub1 : checkWordSpecs 689
      [ .w32 ⟨.LW .x13 { base := .x2, offset := .int64 4 }⟩
      , .w32 ⟨.LW .x14 { base := .x2, offset := .int64 68 }⟩
      , .w32 ⟨.SLTU .x3 .x13 .x14⟩, .w32 ⟨.SUB .x13 .x13 .x14⟩
      , .w32 ⟨.SLTU .x4 .x13 .x9⟩, .w32 ⟨.SUB .x6 .x13 .x9⟩
      , .w32 ⟨.ADD .x9 .x3 .x4⟩ ] = true := by decide +kernel
  have hSub2 : checkWordSpecs 696
      [ .w32 ⟨.LW .x13 { base := .x2, offset := .int64 8 }⟩
      , .w32 ⟨.LW .x14 { base := .x2, offset := .int64 72 }⟩
      , .w32 ⟨.SLTU .x3 .x13 .x14⟩, .w32 ⟨.SUB .x13 .x13 .x14⟩
      , .w32 ⟨.SLTU .x4 .x13 .x9⟩, .w32 ⟨.SUB .x7 .x13 .x9⟩
      , .w32 ⟨.ADD .x9 .x3 .x4⟩ ] = true := by decide +kernel
  have hSub3 : checkWordSpecs 703
      [ .w32 ⟨.LW .x13 { base := .x2, offset := .int64 12 }⟩
      , .w32 ⟨.LW .x14 { base := .x2, offset := .int64 76 }⟩
      , .w32 ⟨.SLTU .x3 .x13 .x14⟩, .w32 ⟨.SUB .x13 .x13 .x14⟩
      , .w32 ⟨.SLTU .x4 .x13 .x9⟩, .w32 ⟨.SUB .x27 .x13 .x9⟩
      , .w32 ⟨.ADD .x9 .x3 .x4⟩ ] = true := by decide +kernel
  let t0v := st ⟨0, by decide⟩; let p0v := st ⟨16, by decide⟩
  let b0v : BitVec 32 := if t0v.ult p0v then 1#32 else 0#32
  let r0v := t0v - p0v
  have s0a := ct_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨0, by decide⟩)
    (by omega) (hfdLo 0 (by decide) _ rfl) (by rw [hsp]; decide)
  let q0a := regs.set .x13 t0v
  have s0b := ct_step_lw_stack (regs := q0a) (st := st) (csrs := csrs) (idx := ⟨16, by decide⟩)
    (by omega) (hfdLo 1 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne regs (by decide), hsp]; decide)
  let q0b := q0a.set .x14 p0v
  have s0c := ct_step_alu3 (d := ⟨q0b, mkOnlineSMem st, csrs⟩) (v := b0v) (by omega)
    (hfdLo 2 (by decide) _ rfl)
    (Or.inr (Or.inr (Or.inl ⟨.x13, .x14, rfl, by
      rw [RegFile.get_set_of_ne q0a (by decide), RegFile.get_set_same regs (by decide),
        RegFile.get_set_same q0a (by decide)]⟩)))
  let q0c := q0b.set .x9 b0v
  have s0d := ct_step_alu3 (d := ⟨q0c, mkOnlineSMem st, csrs⟩) (v := r0v) (by omega)
    (hfdLo 3 (by decide) _ rfl)
    (Or.inr (Or.inl ⟨.x13, .x14, rfl, by
      dsimp only [q0c, q0b, q0a]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]⟩))
  let q0 := q0c.set .x5 r0v
  have ⟨hr0, hb0⟩ := u32_sub_borrow_spec t0v p0v
  have hq0_sp : q0.get .x2 = 0x0ed0#32 := by
    dsimp only [q0, q0c, q0b, q0a]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hsp
  have hq0_9 : q0.get .x9 = b0v := by
    rw [RegFile.get_set_of_ne q0c (by decide), RegFile.get_set_same q0b (by decide)]
  obtain ⟨q1, r1v, b1v, cSub1, fq1, gq1_6, gq1_9, hr1, hb1⟩ := ct_sub_limb_ex (sw := 689) (idx := 1)
    (dst := .x6) (regs := q0) (st := st) (csrs := csrs) (by omega) (by omega) (by decide)
    (by decide) hSub1 hq0_sp (by rw [hq0_9]; exact hb0)
  obtain ⟨q2, r2v, b2v, cSub2, fq2, gq2_7, gq2_9, hr2, hb2⟩ := ct_sub_limb_ex (sw := 696) (idx := 2)
    (dst := .x7) (regs := q1) (st := st) (csrs := csrs) (by omega) (by omega) (by decide)
    (by decide) hSub2
    (by
      rw [fq1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hq0_sp])
    (by rw [gq1_9]; exact hb1)
  obtain ⟨q3, r3v, b3v, cSub3, fq3, gq3_27, gq3_9, hr3, hb3⟩ :=
    ct_sub_limb_ex (sw := 703) (idx := 3)
    (dst := .x27) (regs := q2) (st := st) (csrs := csrs) (by omega) (by omega) (by decide)
    (by decide) hSub3
    (by
      rw [fq2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fq1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hq0_sp])
    (by rw [gq2_9]; exact hb2)
  have hq3_sp : q3.get .x2 = 0x0ed0#32 := by
    rw [fq3 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fq2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fq1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hq0_sp]
  let negB3 := 0#32 - b3v
  have s710 := ct_step_alu3 (d := ⟨q3, mkOnlineSMem st, csrs⟩) (v := negB3) (by omega)
    (hfdLo 25 (by decide) _ rfl) (Or.inr (Or.inl ⟨.x0, .x9, rfl, by rw [gq3_9]; rfl⟩))
  let q4 := q3.set .x8 negB3
  have s711 := ct_step_imm (d := ⟨q4, mkOnlineSMem st, csrs⟩) (v := negB3.sshiftRight 31) (by omega)
    (hfdLo 26 (by decide) _ rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x8, 31, rfl, by decide,
      by rw [RegFile.get_set_same q3 (by decide)]⟩)))))
  let q5 := q4.set .x9 (negB3.sshiftRight 31)
  have s712 := ct_step_imm (d := ⟨q5, mkOnlineSMem st, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 28)) (by omega) (hfdLo 27 (by decide) _ rfl)
    (Or.inl ⟨.x2, 112, rfl, by
      dsimp only [q5, q4]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hq3_sp]; decide⟩)
  let q6 := q5.set .x11 (0x0ed0#32 + BitVec.ofNat 32 (4 * 28))
  have s713 := ct_step_imm (d := ⟨q6, mkOnlineSMem st, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 16)) (by omega) (hfdLo 28 (by decide) _ rfl)
    (Or.inl ⟨.x2, 64, rfl, by
      dsimp only [q6, q5, q4]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [hq3_sp]; decide⟩)
  let q7 := q6.set .x12 (0x0ed0#32 + BitVec.ofNat 32 (4 * 16))
  have hnegB3 : negB3.toInt = -(b3v.toNat : Int) ∧ -1 ≤ (negB3.sshiftRight 31).toInt ∧
      (negB3.sshiftRight 31).toInt ≤ 0 := by
    have h01 : b3v = 0#32 ∨ b3v = 1#32 := by
      rcases (by omega : b3v.toNat = 0 ∨ b3v.toNat = 1) with h0 | h1
      · exact Or.inl (BitVec.eq_of_toNat_eq h0)
      · exact Or.inr (BitVec.eq_of_toNat_eq h1)
    rcases h01 with rfl | rfl <;> (dsimp only [negB3]; decide)
  have hq7_sacc : saccVal (q7.get .x8) (q7.get .x9) = -(b3v.toNat : Int) ∧
      -1 ≤ (q7.get .x9).toInt ∧ (q7.get .x9).toInt ≤ 0 := by
    have g8 : q7.get .x8 = negB3 := by
      dsimp only [q7, q6, q5, q4]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      exact RegFile.get_set_same _ (by decide) _
    have g9 : q7.get .x9 = negB3.sshiftRight 31 := by
      dsimp only [q7, q6, q5]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      exact RegFile.get_set_same _ (by decide) _
    rw [g8, g9]
    exact ⟨(sacc_init_spec negB3).trans hnegB3.1, hnegB3.2.1, hnegB3.2.2⟩
  have hq7_fix : q7.get .x2 = 0x0ed0#32 ∧ q7.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) ∧
      q7.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) ∧
      q7.get .x5 = r0v ∧ q7.get .x6 = r1v ∧ q7.get .x7 = r2v ∧ q7.get .x27 = r3v ∧
      q7.get .x15 = regs.get .x15 := by
    have hq3_5 : q3.get .x5 = r0v := by
      rw [fq3 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fq2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fq1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact RegFile.get_set_same q0c (by decide) r0v
    have hq3_6 : q3.get .x6 = r1v := by
      rw [fq3 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fq2 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), gq1_6]
    have hq3_7 : q3.get .x7 = r2v := by
      rw [fq3 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), gq2_7]
    have hq3_15 : q3.get .x15 = regs.get .x15 := by
      rw [fq3 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fq2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fq1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      dsimp only [q0, q0c, q0b, q0a]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    refine ⟨?_, ?_, RegFile.get_set_same q6 (by decide) _, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [q7, q6, q5, q4]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hq3_sp
    · rw [RegFile.get_set_of_ne q6 (by decide), RegFile.get_set_same q5 (by decide)]
    · dsimp only [q7, q6, q5, q4]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hq3_5
    · dsimp only [q7, q6, q5, q4]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hq3_6
    · dsimp only [q7, q6, q5, q4]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hq3_7
    · dsimp only [q7, q6, q5, q4]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact gq3_27
    · dsimp only [q7, q6, q5, q4]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hq3_15
  refine ⟨q7, b0v, b1v, b2v, b3v, ?_, hq7_fix.1, hq7_fix.2.1, hq7_fix.2.2.1,
    hq7_fix.2.2.2.2.2.2.2, hq7_sacc.1, hq7_sacc.2.1, hq7_sacc.2.2, ?_, ?_, ?_, ?_⟩
  · simpa [barrettStep4LoLeak, List.append_assoc, q7] using
      ((((((((((s0a.trans s0b).trans s0c).trans s0d).trans cSub1).trans cSub2).trans
        cSub3).trans s710).trans s711).trans s712).trans s713)
  · rw [hq7_fix.2.2.2.1]; exact hr0
  · rw [hq7_fix.2.2.2.2.1]; rwa [hq0_9] at hr1
  · rw [hq7_fix.2.2.2.2.2.1]; rwa [gq1_9] at hr2
  · rw [hq7_fix.2.2.2.2.2.2.1]; rwa [gq2_9] at hr3

theorem barrett_step4_mid_spec
    {q7 : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hq7_sp : q7.get .x2 = 0x0ed0#32)
    (hq7_11 : q7.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28))
    (hq7_12 : q7.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16))
    (hbLo : -1 ≤ (q7.get .x9).toInt) (hbHi : (q7.get .x9).toInt ≤ 0) :
    ∃ (u6 : RegFile 32) (st3 : Fin 76 → BitVec 32) (c4 c5 c6 : Int),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨q7, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * 714)⟩
        ⟨⟨u6, mkOnlineSMem st3, csrs⟩, Int64.ofNat (4 * 762)⟩
        barrettStep4MidLeak ∧
      (∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x26 →
        u6.get r = q7.get r) ∧
      u6.get .x3 = st ⟨28, by decide⟩ ∧
      u6.get .x26 = st ⟨29, by decide⟩ ∧
      u6.get .x4 = st ⟨30, by decide⟩ ∧
      (∀ i : Fin 76, ¬(64 ≤ i.val ∧ i.val < 67) → st3 i = st i) ∧
      saccVal (u6.get .x8) (u6.get .x9) = c6 ∧
      -4 ≤ (u6.get .x9).toInt ∧ (u6.get .x9).toInt ≤ 4 ∧
      (st3 ⟨64, by decide⟩).toNat + 2 ^ 32 * c4 =
        saccVal (q7.get .x8) (q7.get .x9) + (st ⟨4, by decide⟩).toNat -
          (st ⟨20, by decide⟩).toNat + (st ⟨28, by decide⟩).toNat ∧
      (st3 ⟨65, by decide⟩).toNat + 2 ^ 32 * c5 =
        c4 + (st ⟨5, by decide⟩).toNat - (st ⟨21, by decide⟩).toNat +
          (st ⟨29, by decide⟩).toNat ∧
      (st3 ⟨66, by decide⟩).toNat + 2 ^ 32 * c6 =
        c5 + (st ⟨6, by decide⟩).toNat - (st ⟨22, by decide⟩).toNat +
          (st ⟨30, by decide⟩).toNat - (st ⟨28, by decide⟩).toNat := by
  have ⟨_, hR4, hR5, hR6, _, _⟩ := barrettStep4_words_ok
  have hq7_fix : q7.get .x2 = 0x0ed0#32 ∧ q7.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) ∧
      q7.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) := ⟨hq7_sp, hq7_11, hq7_12⟩
  have hq7_sacc : -1 ≤ (q7.get .x9).toInt ∧ (q7.get .x9).toInt ≤ 0 := ⟨hbLo, hbHi⟩
  -- rem[4] (714..728)
  unfold barrettStep4R4Specs at hR4; simp only [List.append_assoc] at hR4
  have h4a := checkWordSpecs_append_left hR4
  have h4r1 := checkWordSpecs_append_right_eq hR4 (sw' := 715) rfl
  have h4b := checkWordSpecs_append_left h4r1
  have h4r2 := checkWordSpecs_append_right_eq h4r1 (sw' := 718) (by simp [saccAddWordSpecs])
  have h4c := checkWordSpecs_append_left h4r2
  have h4r3 := checkWordSpecs_append_right_eq h4r2 (sw' := 719) rfl
  have h4d := checkWordSpecs_append_left h4r3
  have h4r4 := checkWordSpecs_append_right_eq h4r3 (sw' := 722) (by simp [saccSubWordSpecs])
  have h4e := checkWordSpecs_append_left h4r4
  have h4r5 := checkWordSpecs_append_right_eq h4r4 (sw' := 723) rfl
  have h4f := checkWordSpecs_append_left h4r5
  have h4r6 := checkWordSpecs_append_right_eq h4r5 (sw' := 726) (by simp [saccAddWordSpecs])
  have h4sw := checkWordSpecs_append_left h4r6
  have h4sh := checkWordSpecs_append_right_eq h4r6 (sw' := 727) rfl
  obtain ⟨u4a, c4a, f4a, g4a⟩ := ct_lw_ex (sw := 714) (idx := ⟨4, by decide⟩)
    (regs := q7) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h4a
    (by rw [hq7_fix.1]; decide)
  obtain ⟨u4b, c4b, f4b, v4b, b4blo, b4bhi⟩ := ct_sacc_add_ex (sw := 715) (reg := .x14)
    (regs := u4a) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h4b
    (by rw [f4a .x9 (by decide)]; omega)
  rw [f4a .x9 (by decide)] at b4blo b4bhi
  obtain ⟨u4c, c4c, f4c, g4c⟩ := ct_lw_ex (sw := 718) (idx := ⟨20, by decide⟩)
    (regs := u4b) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h4c
    (by
      rw [f4b .x12 (by decide) (by decide) (by decide), f4a .x12 (by decide), hq7_fix.2.2]
      decide)
  obtain ⟨u4d, c4d, f4d, v4d, b4dlo, b4dhi⟩ := ct_sacc_sub_ex (sw := 719) (reg := .x14)
    (regs := u4c) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h4d
    (by rw [f4c .x9 (by decide)]; omega)
  rw [f4c .x9 (by decide)] at b4dlo b4dhi
  obtain ⟨u4e, c4e, f4e, g4e⟩ := ct_lw_ex (sw := 722) (idx := ⟨28, by decide⟩)
    (regs := u4d) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h4e
    (by rw [f4d .x11 (by decide) (by decide) (by decide), f4c .x11 (by decide),
      f4b .x11 (by decide) (by decide) (by decide), f4a .x11 (by decide), hq7_fix.2.1]; decide)
  obtain ⟨u4f, c4f, f4f, v4f, _, _⟩ := ct_sacc_add_ex (sw := 723) (reg := .x3)
    (regs := u4e) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h4f
    (by rw [f4e .x9 (by decide)]; omega)
  have h4p : ∀ r, r ≠ .x3 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → u4f.get r = q7.get r :=
    fun r h3 h8 h9 h13 h14 => by
      rw [f4f r h8 h9 h13, f4e r h3, f4d r h8 h9 h13, f4c r h14, f4b r h8 h9 h13, f4a r h14]
  have c4sw := ct_sw_s0_ex (sw := 726) (idx := ⟨64, by decide⟩)
    (regs := u4f) (st := st) (csrs := csrs) (by omega) (by omega) h4sw
    (by rw [h4p .x2 (by decide) (by decide) (by decide) (by decide) (by decide), hq7_fix.1]; decide)
  let st1 := stackSet st ⟨64, by decide⟩ (u4f.get .x8)
  obtain ⟨u4, c4s, f4s, v4s, b4lo, b4hi⟩ := ct_sacc_shift_ex (sw := 727)
    (regs := u4f) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) h4sh
  have hu4p : ∀ r, r ≠ .x3 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → u4.get r = q7.get r :=
    fun r h3 h8 h9 h13 h14 => (f4s r h8 h9).trans (h4p r h3 h8 h9 h13 h14)
  have hu4_3 : u4.get .x3 = st ⟨28, by decide⟩ := by
    rw [f4s .x3 (by decide) (by decide), f4f .x3 (by decide) (by decide) (by decide), g4e]
  -- rem[5] (729..744)
  unfold barrettStep4R5Specs at hR5; simp only [List.append_assoc] at hR5
  have h5p := checkWordSpecs_append_left hR5
  have h5r1 := checkWordSpecs_append_right_eq hR5 (sw' := 731) rfl
  have h5a := checkWordSpecs_append_left h5r1
  have h5r2 := checkWordSpecs_append_right_eq h5r1 (sw' := 734) (by simp [saccAddWordSpecs])
  have h5b := checkWordSpecs_append_left h5r2
  have h5r3 := checkWordSpecs_append_right_eq h5r2 (sw' := 737) (by simp [saccSubWordSpecs])
  have h5c := checkWordSpecs_append_left h5r3
  have h5r4 := checkWordSpecs_append_right_eq h5r3 (sw' := 738) rfl
  have h5d := checkWordSpecs_append_left h5r4
  have h5r5 := checkWordSpecs_append_right_eq h5r4 (sw' := 741) (by simp [saccAddWordSpecs])
  have h5sw := checkWordSpecs_append_left h5r5
  have h5sh := checkWordSpecs_append_right_eq h5r5 (sw' := 742) rfl
  have h5fd0 := fetchDecode_compute_of_w16 h5p (i := 0) (by decide) rfl (by omega) (by omega)
  have h5fd1 := fetchDecode_compute_of_w16 h5p (i := 1) (by decide) rfl (by omega) (by omega)
  have s5p0 := ct_step_lw_stack (regs := u4) (st := st1) (csrs := csrs) (pc := 4 * 729) (sz := 2)
    (idx := ⟨5, by decide⟩) (by omega) (by simpa using h5fd0.1)
    (by
      rw [hu4p .x2 (by decide) (by decide) (by decide) (by decide) (by decide), hq7_fix.1]
      decide)
  let p5a := u4.set .x14 (st1 ⟨5, by decide⟩)
  have s5p1 := ct_step_lw_stack (regs := p5a) (st := st1) (csrs := csrs) (pc := 4 * 729 + 2)
    (sz := 2) (idx := ⟨21, by decide⟩) (by omega) (by simpa using h5fd0.2)
    (by rw [RegFile.get_set_of_ne u4 (by decide),
      hu4p .x12 (by decide) (by decide) (by decide) (by decide) (by decide), hq7_fix.2.2]; decide)
  let p5b := p5a.set .x13 (st1 ⟨21, by decide⟩)
  have s5p2 := ct_step_alu3 (d := ⟨p5b, mkOnlineSMem st1, csrs⟩) (pc := 4 * 730) (sz := 2)
    (v := st1 ⟨21, by decide⟩) (by omega) (by simpa using h5fd1.1)
    (Or.inl ⟨.x0, .x13, rfl, by
      rw [show p5b.get .x0 = 0#32 from rfl, RegFile.get_set_same p5a (r := .x13) (by decide)]
      simp⟩)
  let p5c := p5b.set .x4 (st1 ⟨21, by decide⟩)
  have s5p3 := ct_step_imm (d := ⟨p5c, mkOnlineSMem st1, csrs⟩) (pc := 4 * 730 + 2) (sz := 2)
    (v := 0#32) (by omega) (by simpa using h5fd1.2) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  have hset0 : p5c.set .x0 0#32 = p5c := rfl
  rw [hset0, show 4 * 730 + 2 + 2 = 4 * 731 by omega] at s5p3
  have hp5p : ∀ r, r ≠ .x4 → r ≠ .x13 → r ≠ .x14 → p5c.get r = u4.get r := fun r h4 h13 h14 => by
    dsimp only [p5c, p5b, p5a]
    rw [RegFile.get_set_of_ne _ h4.symm, RegFile.get_set_of_ne _ h13.symm,
      RegFile.get_set_of_ne _ h14.symm]
  obtain ⟨u5a, c5a, f5a, v5a, b5alo, b5ahi⟩ := ct_sacc_add_ex (sw := 731) (reg := .x14)
    (regs := p5c) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) (by decide) h5a
    (by rw [hp5p .x9 (by decide) (by decide) (by decide)]; omega)
  rw [hp5p .x9 (by decide) (by decide) (by decide)] at b5alo b5ahi
  obtain ⟨u5b, c5b, f5b, v5b, b5blo, b5bhi⟩ := ct_sacc_sub_ex (sw := 734) (reg := .x4)
    (regs := u5a) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) (by decide) h5b
    (by omega)
  obtain ⟨u5c, c5c, f5c, g5c⟩ := ct_lw_ex (sw := 737) (idx := ⟨29, by decide⟩)
    (regs := u5b) (st := st1) (csrs := csrs) (by omega) (by omega) (by decide) h5c
    (by
      rw [f5b .x11 (by decide) (by decide) (by decide),
        f5a .x11 (by decide) (by decide) (by decide),
      hp5p .x11 (by decide) (by decide) (by decide),
      hu4p .x11 (by decide) (by decide) (by decide) (by decide) (by decide), hq7_fix.2.1]; decide)
  obtain ⟨u5d, c5d, f5d, v5d, _, _⟩ := ct_sacc_add_ex (sw := 738) (reg := .x26)
    (regs := u5c) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) (by decide) h5d
    (by rw [f5c .x9 (by decide)]; omega)
  have h5p' : ∀ r, r ≠ .x4 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x26 →
      u5d.get r = u4.get r := fun r h4 h8 h9 h13 h14 h26 => by
    rw [f5d r h8 h9 h13, f5c r h26, f5b r h8 h9 h13, f5a r h8 h9 h13, hp5p r h4 h13 h14]
  have c5sw := ct_sw_s0_ex (sw := 741) (idx := ⟨65, by decide⟩)
    (regs := u5d) (st := st1) (csrs := csrs) (by omega) (by omega) h5sw
    (by rw [h5p' .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hu4p .x2 (by decide) (by decide) (by decide) (by decide) (by decide), hq7_fix.1]; decide)
  let st2 := stackSet st1 ⟨65, by decide⟩ (u5d.get .x8)
  obtain ⟨u5, c5s, f5s, v5s, b5lo, b5hi⟩ := ct_sacc_shift_ex (sw := 742)
    (regs := u5d) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) h5sh
  have hu5p : ∀ r, r ≠ .x4 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x26 →
      u5.get r = u4.get r := fun r h4 h8 h9 h13 h14 h26 =>
    (f5s r h8 h9).trans (h5p' r h4 h8 h9 h13 h14 h26)
  have hu5_26 : u5.get .x26 = st ⟨29, by decide⟩ := by
    rw [f5s .x26 (by decide) (by decide), f5d .x26 (by decide) (by decide) (by decide), g5c]
    exact stackSet_ne st (by decide) _
  -- rem[6] (744..761)
  unfold barrettStep4R6Specs at hR6; simp only [List.append_assoc] at hR6
  have h6a := checkWordSpecs_append_left hR6
  have h6r1 := checkWordSpecs_append_right_eq hR6 (sw' := 745) rfl
  have h6b := checkWordSpecs_append_left h6r1
  have h6r2 := checkWordSpecs_append_right_eq h6r1 (sw' := 748) (by simp [saccAddWordSpecs])
  have h6c := checkWordSpecs_append_left h6r2
  have h6r3 := checkWordSpecs_append_right_eq h6r2 (sw' := 749) rfl
  have h6d := checkWordSpecs_append_left h6r3
  have h6r4 := checkWordSpecs_append_right_eq h6r3 (sw' := 752) (by simp [saccSubWordSpecs])
  have h6e := checkWordSpecs_append_left h6r4
  have h6r5 := checkWordSpecs_append_right_eq h6r4 (sw' := 753) rfl
  have h6f := checkWordSpecs_append_left h6r5
  have h6r6 := checkWordSpecs_append_right_eq h6r5 (sw' := 756) (by simp [saccAddWordSpecs])
  have h6g := checkWordSpecs_append_left h6r6
  have h6r7 := checkWordSpecs_append_right_eq h6r6 (sw' := 759) (by simp [saccSubWordSpecs])
  have h6sw := checkWordSpecs_append_left h6r7
  have h6sh := checkWordSpecs_append_right_eq h6r7 (sw' := 760) rfl
  obtain ⟨u6a, c6a, f6a, g6a⟩ := ct_lw_ex (sw := 744) (idx := ⟨6, by decide⟩)
    (regs := u5) (st := st2) (csrs := csrs) (by omega) (by omega) (by decide) h6a
    (by rw [hu5p .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hu4p .x2 (by decide) (by decide) (by decide) (by decide) (by decide), hq7_fix.1]; decide)
  obtain ⟨u6b, c6b, f6b, v6b, b6blo, b6bhi⟩ := ct_sacc_add_ex (sw := 745) (reg := .x14)
    (regs := u6a) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) (by decide) h6b
    (by rw [f6a .x9 (by decide)]; omega)
  rw [f6a .x9 (by decide)] at b6blo b6bhi
  obtain ⟨u6c, c6c, f6c, g6c⟩ := ct_lw_ex (sw := 748) (idx := ⟨22, by decide⟩)
    (regs := u6b) (st := st2) (csrs := csrs) (by omega) (by omega) (by decide) h6c
    (by rw [f6b .x12 (by decide) (by decide) (by decide), f6a .x12 (by decide),
      hu5p .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hu4p .x12 (by decide) (by decide) (by decide) (by decide) (by decide), hq7_fix.2.2]; decide)
  obtain ⟨u6d, c6d, f6d, v6d, b6dlo, b6dhi⟩ := ct_sacc_sub_ex (sw := 749) (reg := .x14)
    (regs := u6c) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) (by decide) h6d
    (by rw [f6c .x9 (by decide)]; omega)
  rw [f6c .x9 (by decide)] at b6dlo b6dhi
  obtain ⟨u6e, c6e, f6e, g6e⟩ := ct_lw_ex (sw := 752) (idx := ⟨30, by decide⟩)
    (regs := u6d) (st := st2) (csrs := csrs) (by omega) (by omega) (by decide) h6e
    (by rw [f6d .x11 (by decide) (by decide) (by decide), f6c .x11 (by decide),
      f6b .x11 (by decide) (by decide) (by decide), f6a .x11 (by decide),
      hu5p .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hu4p .x11 (by decide) (by decide) (by decide) (by decide) (by decide), hq7_fix.2.1]; decide)
  obtain ⟨u6f, c6f, f6f, v6f, b6flo, b6fhi⟩ := ct_sacc_add_ex (sw := 753) (reg := .x4)
    (regs := u6e) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) (by decide) h6f
    (by rw [f6e .x9 (by decide)]; omega)
  rw [f6e .x9 (by decide)] at b6flo b6fhi
  obtain ⟨u6g, c6g, f6g, v6g, _, _⟩ := ct_sacc_sub_ex (sw := 756) (reg := .x3)
    (regs := u6f) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) (by decide) h6g
    (by omega)
  have h6p' : ∀ r, r ≠ .x4 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → u6g.get r = u5.get r :=
    fun r h4 h8 h9 h13 h14 => by
      rw [f6g r h8 h9 h13, f6f r h8 h9 h13, f6e r h4, f6d r h8 h9 h13,
        f6c r h14, f6b r h8 h9 h13, f6a r h14]
  have c6sw := ct_sw_s0_ex (sw := 759) (idx := ⟨66, by decide⟩)
    (regs := u6g) (st := st2) (csrs := csrs) (by omega) (by omega) h6sw
    (by rw [h6p' .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hu5p .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hu4p .x2 (by decide) (by decide) (by decide) (by decide) (by decide), hq7_fix.1]; decide)
  let st3 := stackSet st2 ⟨66, by decide⟩ (u6g.get .x8)
  obtain ⟨u6, c6s, f6s, v6s, b6lo, b6hi⟩ := ct_sacc_shift_ex (sw := 760)
    (regs := u6g) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) h6sh
  have hu6p : ∀ r, r ≠ .x4 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → u6.get r = u5.get r :=
    fun r h4 h8 h9 h13 h14 => (f6s r h8 h9).trans (h6p' r h4 h8 h9 h13 h14)
  have hu6_4 : u6.get .x4 = st ⟨30, by decide⟩ := by
    rw [f6s .x4 (by decide) (by decide), f6g .x4 (by decide) (by decide) (by decide),
      f6f .x4 (by decide) (by decide) (by decide), g6e]
    simp only [st2, st1]; rw [stackSet_ne _ (by decide), stackSet_ne _ (by decide)]
  have hst_lt : ∀ (s : Fin 76 → BitVec 32), (s = st1 ∨ s = st2) →
      ∀ i : Fin 76, i.val < 64 → s i = st i := fun s hs i hi => by
    rcases hs with rfl | rfl <;>
      (simp only [st2, st1]; repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)]))
  refine ⟨u6, st3, (u4f.get .x9).toInt, (u5d.get .x9).toInt, (u6g.get .x9).toInt, ?_,
    fun r h3 h4 h8 h9 h13 h14 h26 =>
      (hu6p r h4 h8 h9 h13 h14).trans
        ((hu5p r h4 h8 h9 h13 h14 h26).trans (hu4p r h3 h8 h9 h13 h14)),
    (hu6p .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hu5p .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hu4_3),
    (hu6p .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu5_26,
    hu6_4, fun i hi => by
      simp only [st3, st2, st1]
      repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)]),
    v6s, by omega, by omega, ?_, ?_, ?_⟩
  · have hC4 :=
      (((((((c4a.trans c4b).trans c4c).trans c4d).trans c4e).trans c4f).trans c4sw).trans c4s)
    have hC5 := (((((((((s5p0.trans s5p1).trans s5p2).trans s5p3).trans c5a).trans c5b).trans
      c5c).trans c5d).trans c5sw).trans c5s)
    have hC6 := ((((((((c6a.trans c6b).trans c6c).trans c6d).trans c6e).trans c6f).trans
      c6g).trans c6sw).trans c6s)
    simpa [barrettStep4MidLeak, List.append_assoc] using (hC4.trans hC5).trans hC6
  · have hs64 : st3 ⟨64, by decide⟩ = u4f.get .x8 := by
      simp only [st3, st2, st1]
      rw [stackSet_ne _ (by decide), stackSet_ne _ (by decide), stackSet_same]
    rw [hs64, ← saccVal_eq, v4f, f4e .x8 (by decide), f4e .x9 (by decide), v4d,
      f4c .x8 (by decide), f4c .x9 (by decide), v4b, f4a .x8 (by decide), f4a .x9 (by decide),
      g4a, g4c, g4e]
  · have hs65 : st3 ⟨65, by decide⟩ = u5d.get .x8 := by
      simp only [st3, st2]; rw [stackSet_ne _ (by decide), stackSet_same]
    rw [hs65, ← saccVal_eq, v5d, f5c .x8 (by decide), f5c .x9 (by decide), v5b, v5a,
      hp5p .x8 (by decide) (by decide) (by decide), hp5p .x9 (by decide) (by decide) (by decide),
      v4s, g5c, f5a .x4 (by decide) (by decide) (by decide),
      RegFile.get_set_same p5b (by decide),
      show p5c.get .x14 = st1 ⟨5, by decide⟩ by
        rw [RegFile.get_set_of_ne p5b (by decide), RegFile.get_set_of_ne p5a (by decide),
          RegFile.get_set_same u4 (by decide)],
      hst_lt st1 (Or.inl rfl) ⟨5, by decide⟩ (by decide),
      hst_lt st1 (Or.inl rfl) ⟨21, by decide⟩ (by decide),
      hst_lt st1 (Or.inl rfl) ⟨29, by decide⟩ (by decide)]
  · have hs66 : st3 ⟨66, by decide⟩ = u6g.get .x8 := stackSet_same ..
    rw [hs66, ← saccVal_eq, v6g, v6f, f6e .x8 (by decide), f6e .x9 (by decide), v6d,
      f6c .x8 (by decide), f6c .x9 (by decide), v6b, f6a .x8 (by decide), f6a .x9 (by decide),
      v5s, g6a, g6c, g6e,
      hst_lt st2 (Or.inr rfl) ⟨6, by decide⟩ (by decide),
      hst_lt st2 (Or.inr rfl) ⟨22, by decide⟩ (by decide),
      hst_lt st2 (Or.inr rfl) ⟨30, by decide⟩ (by decide),
      f6f .x3 (by decide) (by decide) (by decide), f6e .x3 (by decide),
      f6d .x3 (by decide) (by decide) (by decide), f6c .x3 (by decide),
      f6b .x3 (by decide) (by decide) (by decide), f6a .x3 (by decide),
      hu5p .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hu4_3]

theorem barrett_step4_hi_spec
    {u6 : RegFile 32} {st3 : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hu6_sp : u6.get .x2 = 0x0ed0#32)
    (hu6_11 : u6.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28))
    (hu6_12 : u6.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16))
    (hbLo : -4 ≤ (u6.get .x9).toInt) (hbHi : (u6.get .x9).toInt ≤ 4) :
    ∃ (t6 : RegFile 32) (st4 : Fin 76 → BitVec 32) (c7 c8 : Int),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨u6, mkOnlineSMem st3, csrs⟩, Int64.ofNat (4 * 762)⟩
        ⟨⟨t6, mkOnlineSMem st4, csrs⟩, Int64.ofNat 0x0ca4⟩
        barrettStep4HiLeak ∧
      t6.get .x2 = 0x0ed0#32 ∧
      (∀ i : Fin 76, i.val ≠ 67 → st4 i = st3 i) ∧
      t6.get .x5 = u6.get .x5 ∧ t6.get .x6 = u6.get .x6 ∧ t6.get .x7 = u6.get .x7 ∧
      t6.get .x8 = u6.get .x27 ∧ t6.get .x9 = st3 ⟨64, by decide⟩ ∧
      t6.get .x3 = st3 ⟨65, by decide⟩ ∧ t6.get .x4 = st3 ⟨66, by decide⟩ ∧
      (t6.get .x26).toNat + 2 ^ 32 * c7 =
        saccVal (u6.get .x8) (u6.get .x9) + (st3 ⟨7, by decide⟩).toNat -
          (st3 ⟨23, by decide⟩).toNat + (st3 ⟨31, by decide⟩).toNat -
          (u6.get .x26).toNat + (u6.get .x3).toNat ∧
      (t6.get .x15).toNat + 2 ^ 32 * c8 =
        c7 + (st3 ⟨8, by decide⟩).toNat - (u6.get .x15).toNat +
          (st3 ⟨32, by decide⟩).toNat - (u6.get .x4).toNat +
          (u6.get .x26).toNat - (u6.get .x3).toNat := by
  have ⟨_, _, _, _, hR7, hR8⟩ := barrettStep4_words_ok
  -- rem[7] (762..782)
  unfold barrettStep4R7Specs at hR7; simp only [List.append_assoc] at hR7
  have h7a := checkWordSpecs_append_left hR7
  have h7r1 := checkWordSpecs_append_right_eq hR7 (sw' := 763) rfl
  have h7b := checkWordSpecs_append_left h7r1
  have h7r2 := checkWordSpecs_append_right_eq h7r1 (sw' := 766) (by simp [saccAddWordSpecs])
  have h7c := checkWordSpecs_append_left h7r2
  have h7r3 := checkWordSpecs_append_right_eq h7r2 (sw' := 767) rfl
  have h7d := checkWordSpecs_append_left h7r3
  have h7r4 := checkWordSpecs_append_right_eq h7r3 (sw' := 770) (by simp [saccSubWordSpecs])
  have h7e := checkWordSpecs_append_left h7r4
  have h7r5 := checkWordSpecs_append_right_eq h7r4 (sw' := 771) rfl
  have h7f := checkWordSpecs_append_left h7r5
  have h7r6 := checkWordSpecs_append_right_eq h7r5 (sw' := 774) (by simp [saccAddWordSpecs])
  have h7g := checkWordSpecs_append_left h7r6
  have h7r7 := checkWordSpecs_append_right_eq h7r6 (sw' := 777) (by simp [saccSubWordSpecs])
  have h7h := checkWordSpecs_append_left h7r7
  have h7r8 := checkWordSpecs_append_right_eq h7r7 (sw' := 780) (by simp [saccAddWordSpecs])
  have h7sw := checkWordSpecs_append_left h7r8
  have h7sh := checkWordSpecs_append_right_eq h7r8 (sw' := 781) rfl
  obtain ⟨u7a, c7a, f7a, g7a⟩ := ct_lw_ex (sw := 762) (idx := ⟨7, by decide⟩)
    (regs := u6) (st := st3) (csrs := csrs) (by omega) (by omega) (by decide) h7a
    (by rw [hu6_sp]; decide)
  obtain ⟨u7b, c7b, f7b, v7b, b7blo, b7bhi⟩ := ct_sacc_add_ex (sw := 763) (reg := .x14)
    (regs := u7a) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) (by decide) h7b
    (by rw [f7a .x9 (by decide)]; omega)
  rw [f7a .x9 (by decide)] at b7blo b7bhi
  obtain ⟨u7c, c7c, f7c, g7c⟩ := ct_lw_ex (sw := 766) (idx := ⟨23, by decide⟩)
    (regs := u7b) (st := st3) (csrs := csrs) (by omega) (by omega) (by decide) h7c
    (by rw [f7b .x12 (by decide) (by decide) (by decide), f7a .x12 (by decide), hu6_12]; decide)
  obtain ⟨u7d, c7d, f7d, v7d, b7dlo, b7dhi⟩ := ct_sacc_sub_ex (sw := 767) (reg := .x14)
    (regs := u7c) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) (by decide) h7d
    (by rw [f7c .x9 (by decide)]; omega)
  rw [f7c .x9 (by decide)] at b7dlo b7dhi
  obtain ⟨u7e, c7e, f7e, g7e⟩ := ct_lw_ex (sw := 770) (idx := ⟨31, by decide⟩)
    (regs := u7d) (st := st3) (csrs := csrs) (by omega) (by omega) (by decide) h7e
    (by rw [f7d .x11 (by decide) (by decide) (by decide), f7c .x11 (by decide),
      f7b .x11 (by decide) (by decide) (by decide), f7a .x11 (by decide), hu6_11]; decide)
  obtain ⟨u7f, c7f, f7f, v7f, b7flo, b7fhi⟩ := ct_sacc_add_ex (sw := 771) (reg := .x14)
    (regs := u7e) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) (by decide) h7f
    (by rw [f7e .x9 (by decide)]; omega)
  rw [f7e .x9 (by decide)] at b7flo b7fhi
  obtain ⟨u7g, c7g, f7g, v7g, b7glo, b7ghi⟩ := ct_sacc_sub_ex (sw := 774) (reg := .x26)
    (regs := u7f) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) (by decide) h7g
    (by omega)
  obtain ⟨u7h, c7h, f7h, v7h, _, _⟩ := ct_sacc_add_ex (sw := 777) (reg := .x3)
    (regs := u7g) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) (by decide) h7h
    (by omega)
  have h7p' : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → u7h.get r = u6.get r :=
    fun r h8 h9 h13 h14 => by
      rw [f7h r h8 h9 h13, f7g r h8 h9 h13, f7f r h8 h9 h13, f7e r h14,
        f7d r h8 h9 h13, f7c r h14, f7b r h8 h9 h13, f7a r h14]
  have c7sw := ct_sw_s0_ex (sw := 780) (idx := ⟨67, by decide⟩)
    (regs := u7h) (st := st3) (csrs := csrs) (by omega) (by omega) h7sw
    (by rw [h7p' .x2 (by decide) (by decide) (by decide) (by decide), hu6_sp]; decide)
  let st4 := stackSet st3 ⟨67, by decide⟩ (u7h.get .x8)
  obtain ⟨u7, c7s, f7s, v7s, b7lo, b7hi⟩ := ct_sacc_shift_ex (sw := 781)
    (regs := u7h) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) h7sh
  have hu7p : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → u7.get r = u6.get r :=
    fun r h8 h9 h13 h14 => (f7s r h8 h9).trans (h7p' r h8 h9 h13 h14)
  -- rem[8] + reload s0..x26 (783..808)
  unfold barrettStep4R8Specs at hR8; simp only [List.append_assoc] at hR8
  have h8a := checkWordSpecs_append_left hR8
  have h8r1 := checkWordSpecs_append_right_eq hR8 (sw' := 784) rfl
  have h8b := checkWordSpecs_append_left h8r1
  have h8r2 := checkWordSpecs_append_right_eq h8r1 (sw' := 787) (by simp [saccAddWordSpecs])
  have h8c := checkWordSpecs_append_left h8r2
  have h8r3 := checkWordSpecs_append_right_eq h8r2 (sw' := 790) (by simp [saccSubWordSpecs])
  have h8d := checkWordSpecs_append_left h8r3
  have h8r4 := checkWordSpecs_append_right_eq h8r3 (sw' := 791) rfl
  have h8e := checkWordSpecs_append_left h8r4
  have h8r5 := checkWordSpecs_append_right_eq h8r4 (sw' := 794) (by simp [saccAddWordSpecs])
  have h8f := checkWordSpecs_append_left h8r5
  have h8r6 := checkWordSpecs_append_right_eq h8r5 (sw' := 797) (by simp [saccSubWordSpecs])
  have h8g := checkWordSpecs_append_left h8r6
  have h8r7 := checkWordSpecs_append_right_eq h8r6 (sw' := 800) (by simp [saccAddWordSpecs])
  have h8h := checkWordSpecs_append_left h8r7
  have h8tl := checkWordSpecs_append_right_eq h8r7 (sw' := 803) (by simp [saccSubWordSpecs])
  have hu7_sp : u7.get .x2 = 0x0ed0#32 :=
    (hu7p .x2 (by decide) (by decide) (by decide) (by decide)).trans hu6_sp
  obtain ⟨u8a, c8a, f8a, g8a⟩ := ct_lw_ex (sw := 783) (idx := ⟨8, by decide⟩)
    (regs := u7) (st := st4) (csrs := csrs) (by omega) (by omega) (by decide) h8a
    (by rw [hu7_sp]; decide)
  obtain ⟨u8b, c8b, f8b, v8b, b8blo, b8bhi⟩ := ct_sacc_add_ex (sw := 784) (reg := .x14)
    (regs := u8a) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) (by decide) h8b
    (by rw [f8a .x9 (by decide)]; omega)
  rw [f8a .x9 (by decide)] at b8blo b8bhi
  obtain ⟨u8c, c8c, f8c, v8c, b8clo, b8chi⟩ := ct_sacc_sub_ex (sw := 787) (reg := .x15)
    (regs := u8b) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) (by decide) h8c
    (by omega)
  obtain ⟨u8d, c8d, f8d, g8d⟩ := ct_lw_ex (sw := 790) (idx := ⟨32, by decide⟩)
    (regs := u8c) (st := st4) (csrs := csrs) (by omega) (by omega) (by decide) h8d
    (by
      rw [f8c .x11 (by decide) (by decide) (by decide),
        f8b .x11 (by decide) (by decide) (by decide), f8a .x11 (by decide),
        hu7p .x11 (by decide) (by decide) (by decide) (by decide), hu6_11]
      decide)
  obtain ⟨u8e, c8e, f8e, v8e, b8elo, b8ehi⟩ := ct_sacc_add_ex (sw := 791) (reg := .x14)
    (regs := u8d) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) (by decide) h8e
    (by rw [f8d .x9 (by decide)]; omega)
  rw [f8d .x9 (by decide)] at b8elo b8ehi
  obtain ⟨u8f, c8f, f8f, v8f, b8flo, b8fhi⟩ := ct_sacc_sub_ex (sw := 794) (reg := .x4)
    (regs := u8e) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) (by decide) h8f
    (by omega)
  obtain ⟨u8g, c8g, f8g, v8g, b8glo, b8ghi⟩ := ct_sacc_add_ex (sw := 797) (reg := .x26)
    (regs := u8f) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) (by decide) h8g
    (by omega)
  obtain ⟨u8h, c8h, f8h, v8h, _, _⟩ := ct_sacc_sub_ex (sw := 800) (reg := .x3)
    (regs := u8g) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) (by decide) h8h
    (by omega)
  have h8p' : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → u8h.get r = u7.get r :=
    fun r h8 h9 h13 h14 => by
      rw [f8h r h8 h9 h13, f8g r h8 h9 h13, f8f r h8 h9 h13, f8e r h8 h9 h13,
        f8d r h14, f8c r h8 h9 h13, f8b r h8 h9 h13, f8a r h14]
  -- Tail (803..808): mv a5, s0; mv s0, x27; lw s1..x26, 256..268(sp)
  have s804 := ct_step_imm (d := ⟨u8h, mkOnlineSMem st4, csrs⟩) (v := u8h.get .x8) (by omega)
    (fetchDecode_compute_of_w32 h8tl (i := 0) (by decide) rfl (by omega) (by omega))
    (Or.inl ⟨.x8, 0, rfl, by simp⟩)
  let t1 := u8h.set .x15 (u8h.get .x8)
  have s805 := ct_step_imm (d := ⟨t1, mkOnlineSMem st4, csrs⟩) (v := u6.get .x27) (by omega)
    (fetchDecode_compute_of_w32 h8tl (i := 1) (by decide) rfl (by omega) (by omega))
    (Or.inl ⟨.x27, 0, rfl, by
      rw [RegFile.get_set_of_ne u8h (by decide),
        h8p' .x27 (by decide) (by decide) (by decide) (by decide),
        hu7p .x27 (by decide) (by decide) (by decide) (by decide)]; simp⟩)
  let t2 := t1.set .x8 (u6.get .x27)
  have ht2_sp : t2.get .x2 = 0x0ed0#32 := by
    rw [RegFile.get_set_of_ne t1 (by decide), RegFile.get_set_of_ne u8h (by decide),
      h8p' .x2 (by decide) (by decide) (by decide) (by decide), hu7_sp]
  have s806 := ct_step_lw_stack (regs := t2) (st := st4) (csrs := csrs) (idx := ⟨64, by decide⟩)
    (by omega) (fetchDecode_compute_of_w32 h8tl (i := 2) (by decide) rfl (by omega) (by omega))
    (by rw [ht2_sp]; decide)
  let t3 := t2.set .x9 (st4 ⟨64, by decide⟩)
  have s807 := ct_step_lw_stack (regs := t3) (st := st4) (csrs := csrs) (idx := ⟨65, by decide⟩)
    (by omega) (fetchDecode_compute_of_w32 h8tl (i := 3) (by decide) rfl (by omega) (by omega))
    (by rw [RegFile.get_set_of_ne t2 (by decide), ht2_sp]; decide)
  let t4 := t3.set .x3 (st4 ⟨65, by decide⟩)
  have s808 := ct_step_lw_stack (regs := t4) (st := st4) (csrs := csrs) (idx := ⟨66, by decide⟩)
    (by omega) (fetchDecode_compute_of_w32 h8tl (i := 4) (by decide) rfl (by omega) (by omega))
    (by
      rw [RegFile.get_set_of_ne t3 (by decide), RegFile.get_set_of_ne t2 (by decide), ht2_sp]
      decide)
  let t5 := t4.set .x4 (st4 ⟨66, by decide⟩)
  have s809 := ct_step_lw_stack (regs := t5) (st := st4) (csrs := csrs) (idx := ⟨67, by decide⟩)
    (by omega) (fetchDecode_compute_of_w32 h8tl (i := 5) (by decide) rfl (by omega) (by omega))
    (by rw [RegFile.get_set_of_ne t4 (by decide), RegFile.get_set_of_ne t3 (by decide),
      RegFile.get_set_of_ne t2 (by decide), ht2_sp]; decide)
  let t6 := t5.set .x26 (st4 ⟨67, by decide⟩)
  have hst4_ne : ∀ i : Fin 76, i.val ≠ 67 → st4 i = st3 i := fun i hi =>
    stackSet_ne st3 (by simp only [ne_eq, Fin.ext_iff]; exact hi) _
  have ht6_26 : t6.get .x26 = u7h.get .x8 := by
    rw [RegFile.get_set_same t5 (by decide)]; exact stackSet_same ..
  have ht6_15 : t6.get .x15 = u8h.get .x8 := by
    dsimp only [t6, t5, t4, t3, t2]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact RegFile.get_set_same u8h (by decide) _
  refine ⟨t6, st4, (u7h.get .x9).toInt, (u8h.get .x9).toInt, ?_, ?_, hst4_ne,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hC7 := (((((((((c7a.trans c7b).trans c7c).trans c7d).trans c7e).trans c7f).trans
      c7g).trans c7h).trans c7sw).trans c7s)
    have hC8 := (((((((((((((c8a.trans c8b).trans c8c).trans c8d).trans c8e).trans c8f).trans
      c8g).trans c8h).trans s804).trans s805).trans s806).trans s807).trans s808).trans s809)
    simpa [barrettStep4HiLeak, List.append_assoc, t6] using hC7.trans hC8
  · dsimp only [t6, t5, t4, t3]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact ht2_sp
  · dsimp only [t6, t5, t4, t3, t2, t1]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    rw [h8p' .x5 (by decide) (by decide) (by decide) (by decide),
      hu7p .x5 (by decide) (by decide) (by decide) (by decide)]
  · dsimp only [t6, t5, t4, t3, t2, t1]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    rw [h8p' .x6 (by decide) (by decide) (by decide) (by decide),
      hu7p .x6 (by decide) (by decide) (by decide) (by decide)]
  · dsimp only [t6, t5, t4, t3, t2, t1]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    rw [h8p' .x7 (by decide) (by decide) (by decide) (by decide),
      hu7p .x7 (by decide) (by decide) (by decide) (by decide)]
  · dsimp only [t6, t5, t4, t3]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact RegFile.get_set_same t1 (by decide) _
  · dsimp only [t6, t5, t4]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    rw [RegFile.get_set_same t2 (by decide), hst4_ne _ (by decide)]
  · dsimp only [t6, t5]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    rw [RegFile.get_set_same t3 (by decide), hst4_ne _ (by decide)]
  · dsimp only [t6]; rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same t4 (by decide),
      hst4_ne _ (by decide)]
  · rw [ht6_26, ← saccVal_eq, v7h, v7g, v7f, f7e .x8 (by decide), f7e .x9 (by decide), v7d,
      f7c .x8 (by decide), f7c .x9 (by decide), v7b, f7a .x8 (by decide), f7a .x9 (by decide),
      g7a, g7c, g7e,
      f7f .x26 (by decide) (by decide) (by decide), f7e .x26 (by decide),
      f7d .x26 (by decide) (by decide) (by decide), f7c .x26 (by decide),
      f7b .x26 (by decide) (by decide) (by decide), f7a .x26 (by decide),
      f7g .x3 (by decide) (by decide) (by decide), f7f .x3 (by decide) (by decide) (by decide),
      f7e .x3 (by decide), f7d .x3 (by decide) (by decide) (by decide), f7c .x3 (by decide),
      f7b .x3 (by decide) (by decide) (by decide), f7a .x3 (by decide)]
  · rw [ht6_15, ← saccVal_eq, v8h, v8g, v8f, v8e, f8d .x8 (by decide), f8d .x9 (by decide), v8c,
      v8b, f8a .x8 (by decide), f8a .x9 (by decide), v7s, g8a, g8d,
      hst4_ne ⟨8, by decide⟩ (by decide), hst4_ne ⟨32, by decide⟩ (by decide),
      f8b .x15 (by decide) (by decide) (by decide), f8a .x15 (by decide),
      hu7p .x15 (by decide) (by decide) (by decide) (by decide),
      f8e .x4 (by decide) (by decide) (by decide), f8d .x4 (by decide),
      f8c .x4 (by decide) (by decide) (by decide), f8b .x4 (by decide) (by decide) (by decide),
      f8a .x4 (by decide), hu7p .x4 (by decide) (by decide) (by decide) (by decide),
      f8f .x26 (by decide) (by decide) (by decide), f8e .x26 (by decide) (by decide) (by decide),
      f8d .x26 (by decide), f8c .x26 (by decide) (by decide) (by decide),
      f8b .x26 (by decide) (by decide) (by decide), f8a .x26 (by decide),
      hu7p .x26 (by decide) (by decide) (by decide) (by decide),
      f8g .x3 (by decide) (by decide) (by decide), f8f .x3 (by decide) (by decide) (by decide),
      f8e .x3 (by decide) (by decide) (by decide), f8d .x3 (by decide),
      f8c .x3 (by decide) (by decide) (by decide), f8b .x3 (by decide) (by decide) (by decide),
      f8a .x3 (by decide), hu7p .x3 (by decide) (by decide) (by decide) (by decide)]

/-- **Headline (`barrett_mod_n` Step 4, `0x0ab4..0x0ca4`):**
Fuses `rem[0..8] = (T[0..8] - P_lo[0..8] + (q<<128) - (q<<192) + (q<<224) - (q<<256)) mod 2^288`
into `(t0, t1, t2, s0, s1, gp, tp, x26, a5)`, proving `evalWords32 rem = T - q * n256`. -/
theorem barrett_step4_spec {T : Nat} (hT : T < 2 ^ 512)
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hsp : regs.get .x2 = 0x0ed0#32)
    (hTlo : evalWords32 (stackSlice st 0 9 (by decide)) = T % 2 ^ 288)
    (hQ : evalWords32 (stackSlice st 28 8 (by decide)) = onlineSBarrettQ T)
    (hPlo : evalWords32 (stackSlice st 16 8 (by decide) ++ [regs.get .x15]) =
      (onlineSBarrettQ T * n256Lo4) % 2 ^ 288) :
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0ab4⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofNat 0x0ca4⟩
        barrettStep4Leak ∧
      regs'.get .x2 = 0x0ed0#32 ∧
      (∀ i : Fin 76, ¬(64 ≤ i.val ∧ i.val < 68) → st' i = st i) ∧
      evalWords32 [regs'.get .x5, regs'.get .x6, regs'.get .x7, regs'.get .x8,
        regs'.get .x9, regs'.get .x3, regs'.get .x4, regs'.get .x26, regs'.get .x15] =
        T - onlineSBarrettQ T * n256 := by
  obtain ⟨q7, b0v, b1v, b2v, b3v, cLo, hq7_sp, hq7_11, hq7_12, hq7_15, hq7_sacc, hbLo0, hbHi0,
    hr0, hr1, hr2, hr3⟩ := barrett_step4_lo_spec (regs := regs) (st := st) (csrs := csrs) hsp
  obtain ⟨u6, st3, c4, c5, c6, cMid, hu6_f, hu6_3, hu6_26, hu6_4, hst3, hu6_sacc, hbLo1, hbHi1,
    hr4, hr5, hr6⟩ := barrett_step4_mid_spec hq7_sp hq7_11 hq7_12 hbLo0 hbHi0
  have hu6_sp : u6.get .x2 = 0x0ed0#32 :=
    (hu6_f .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hq7_sp
  have hu6_11 : u6.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) :=
    (hu6_f .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hq7_11
  have hu6_12 : u6.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) :=
    (hu6_f .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hq7_12
  obtain ⟨t6, st4, c7, c8, cHi, ht6_sp, hst4, ht6_5, ht6_6, ht6_7, ht6_8, ht6_9, ht6_3, ht6_4,
    hr7, hr8⟩ := barrett_step4_hi_spec hu6_sp hu6_11 hu6_12 hbLo1 hbHi1
  refine ⟨t6, st4, ?_, ht6_sp, fun i hi => (hst4 i (by omega)).trans (hst3 i (by omega)), ?_⟩
  · simpa [barrettStep4Leak, List.append_assoc] using (cLo.trans cMid).trans cHi
  · have hT9 : stackSlice st 0 9 (by decide) =
        [st ⟨0, by decide⟩, st ⟨1, by decide⟩, st ⟨2, by decide⟩, st ⟨3, by decide⟩,
         st ⟨4, by decide⟩, st ⟨5, by decide⟩, st ⟨6, by decide⟩, st ⟨7, by decide⟩,
         st ⟨8, by decide⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _; rw [stackSlice_length] at hk; rw [stackSlice_getElem _ _ _ _ hk]
      have h9 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hQ8 : stackSlice st 28 8 (by decide) =
        [st ⟨28, by decide⟩, st ⟨29, by decide⟩, st ⟨30, by decide⟩, st ⟨31, by decide⟩,
         st ⟨32, by decide⟩, st ⟨33, by decide⟩, st ⟨34, by decide⟩, st ⟨35, by decide⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _; rw [stackSlice_length] at hk; rw [stackSlice_getElem _ _ _ _ hk]
      have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hP9 : stackSlice st 16 8 (by decide) ++ [regs.get .x15] =
        [st ⟨16, by decide⟩, st ⟨17, by decide⟩, st ⟨18, by decide⟩, st ⟨19, by decide⟩,
         st ⟨20, by decide⟩, st ⟨21, by decide⟩, st ⟨22, by decide⟩, st ⟨23, by decide⟩,
         regs.get .x15] := by
      have hP8 : stackSlice st 16 8 (by decide) =
          [st ⟨16, by decide⟩, st ⟨17, by decide⟩, st ⟨18, by decide⟩, st ⟨19, by decide⟩,
           st ⟨20, by decide⟩, st ⟨21, by decide⟩, st ⟨22, by decide⟩, st ⟨23, by decide⟩] := by
        apply List.ext_getElem (by simp [stackSlice_length])
        intro k hk _; rw [stackSlice_length] at hk; rw [stackSlice_getElem _ _ _ _ hk]
        have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hP8]; rfl
    rw [hT9] at hTlo; rw [hQ8] at hQ; rw [hP9] at hPlo
    rw [ht6_5, ht6_6, ht6_7, ht6_8, ht6_9, ht6_3, ht6_4,
      hu6_f .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hu6_f .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hu6_f .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hu6_f .x27 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
    rw [hq7_sacc] at hr4
    rw [hu6_sacc, hst3 ⟨7, by decide⟩ (by decide), hst3 ⟨23, by decide⟩ (by decide),
      hst3 ⟨31, by decide⟩ (by decide), hu6_26, hu6_3] at hr7
    rw [hst3 ⟨8, by decide⟩ (by decide), hst3 ⟨32, by decide⟩ (by decide),
      hu6_f .x15 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide),
      hq7_15, hu6_4, hu6_26, hu6_3] at hr8
    exact barrett_step4_rem_alg hT hTlo hQ hPlo hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8

/-! ## 3. `barrett_mod_n` Step 5 (`0x0ca4..0x0ce4`, words `809..824`) & Full `barrett_mod_n_spec` -/

noncomputable def barrettStep5Specs : List WordSpec :=
  [ .w32 ⟨.ADDI .x11 .x2 (.int64 240)⟩
  , .w32 ⟨.LUI .x12 (.int64 1)⟩
  , .w32 ⟨.ADDI .x12 .x12 (.int64 (-624))⟩
  , .w32 ⟨.JAL .x1 (.int64 (-2000))⟩
  , .w32 ⟨.JAL .x1 (.int64 (-2004))⟩
  , .w32 ⟨.LW .x10 { base := .x2, offset := .int64 296 }⟩
  , .w32 ⟨.SW .x5 { base := .x10, offset := .int64 0 }⟩
  , .w32 ⟨.SW .x6 { base := .x10, offset := .int64 4 }⟩
  , .w32 ⟨.SW .x7 { base := .x10, offset := .int64 8 }⟩
  , .w32 ⟨.SW .x8 { base := .x10, offset := .int64 12 }⟩
  , .w32 ⟨.SW .x9 { base := .x10, offset := .int64 16 }⟩
  , .w32 ⟨.SW .x3 { base := .x10, offset := .int64 20 }⟩
  , .w32 ⟨.SW .x4 { base := .x10, offset := .int64 24 }⟩
  , .w32 ⟨.SW .x26 { base := .x10, offset := .int64 28 }⟩
  , .w32 ⟨.LW .x1 { base := .x2, offset := .int64 292 }⟩
  , .w16 ⟨.JALR .x0 .x1 (.int64 0)⟩ ⟨.ADDI .x0 .x0 (.int64 0)⟩ ]

theorem barrettStep5_words_ok : checkWordSpecs 809 barrettStep5Specs = true := by decide +kernel

noncomputable def barrettStep5Leak (outIdx : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0xca4#32 4, .fetch 0xca8#32 4, .fetch 0xcac#32 4
  , .fetch 0xcb0#32 4, .jump ] ++ csub_N_9_leak 0xcb4#32 ++
  [ .fetch 0xcb4#32 4, .jump ] ++ csub_N_9_leak 0xcb8#32 ++
  [ .fetch 0xcb8#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 74)) .W32
  , .fetch 0xcbc#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * outIdx)) .W32
  , .fetch 0xcc0#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (outIdx + 1))) .W32
  , .fetch 0xcc4#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (outIdx + 2))) .W32
  , .fetch 0xcc8#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (outIdx + 3))) .W32
  , .fetch 0xccc#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (outIdx + 4))) .W32
  , .fetch 0xcd0#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (outIdx + 5))) .W32
  , .fetch 0xcd4#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (outIdx + 6))) .W32
  , .fetch 0xcd8#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (outIdx + 7))) .W32
  , .fetch 0xcdc#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 73)) .W32
  , .fetch 0xce0#32 2, .jalr ra ]

/-- Step 5 (`0x0ca4..ret`): 2× `csub_N_9` reduces `rem < 3 * n256` to canonical `rem % n256`,
stores the 8-limb result at `outIdx..outIdx+7`, reloads `ra`, and returns. -/
theorem barrett_step5_spec {outIdx : Nat} {ra : BitVec 32} {rem : Nat}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hoLo : 36 ≤ outIdx) (hoHi : outIdx + 8 ≤ 60) (hraEven : ra.toNat % 2 = 0)
    (hsp : regs.get .x2 = 0x0ed0#32)
    (h73 : st ⟨73, by decide⟩ = ra)
    (h74 : st ⟨74, by decide⟩ = 0x0ed0#32 + BitVec.ofNat 32 (4 * outIdx))
    (hRem : evalWords32 [regs.get .x5, regs.get .x6, regs.get .x7, regs.get .x8,
      regs.get .x9, regs.get .x3, regs.get .x4, regs.get .x26, regs.get .x15] = rem)
    (hLt3 : rem < 3 * n256) :
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0ca4⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
        (barrettStep5Leak outIdx ra) ∧
      regs'.get .x2 = 0x0ed0#32 ∧ regs'.get .x1 = ra ∧
      (∀ i : Fin 76, ¬(outIdx ≤ i.val ∧ i.val < outIdx + 8) →
        ¬(60 ≤ i.val ∧ i.val < 68) → st' i = st i) ∧
      evalWords32 (stackSlice st' outIdx 8 (by omega)) = csubN (csubN rem) := by
  have hS := barrettStep5_words_ok
  have hfd : ∀ (i : Nat) (hi : i < 15) (ins : Instr),
      (barrettStep5Specs[i]'(by simp [barrettStep5Specs]; omega)) = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (809 + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hS (i := i) (by simp [barrettStep5Specs]; omega) hsp
      (by omega) (by omega)
  have hfd15 := fetchDecode_compute_of_w16 hS (i := 15) (by decide) rfl (by omega) (by omega)
  -- a5 < 3 < 2^31 before each csub_N_9
  have hTopBound : ∀ (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 32),
      evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7, w8] < 3 * n256 → w8.toNat < 2 ^ 31 := by
    intro w0 w1 w2 w3 w4 w5 w6 w7 w8 hlt
    have h9 : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7, w8] =
        evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 2 ^ 256 * w8.toNat := by
      simpa [evalWords32_cons, evalWords32_nil] using
        evalWords32_append [w0, w1, w2, w3, w4, w5, w6, w7] [w8]
    have hn := n256_lt_pow256
    omega
  have ha5_0 : (regs.get .x15).toNat < 2 ^ 31 := hTopBound _ _ _ _ _ _ _ _ _ (hRem ▸ hLt3)
  have s0 := ct_step_imm (d := ⟨regs, mkOnlineSMem st, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 60)) (by omega) (hfd 0 (by decide) _ rfl)
    (Or.inl ⟨.x2, 240, rfl, by rw [hsp]; decide⟩)
  let r0 := regs.set .x11 (0x0ed0#32 + BitVec.ofNat 32 (4 * 60))
  have s1 := ct_step_imm (d := ⟨r0, mkOnlineSMem st, csrs⟩) (v := 0x1000#32) (by omega)
    (hfd 1 (by decide) _ rfl) (Or.inr (Or.inl ⟨1, rfl, by decide⟩))
  let r1 := r0.set .x12 0x1000#32
  have s2 := ct_step_imm (d := ⟨r1, mkOnlineSMem st, csrs⟩)
    (v := 0x0d90#32 + BitVec.ofNat 32 (4 * 0)) (by omega) (hfd 2 (by decide) _ rfl)
    (Or.inl ⟨.x12, -624, rfl, by rw [RegFile.get_set_same r0 (by decide)]; decide⟩)
  let r2 := r1.set .x12 (0x0d90#32 + BitVec.ofNat 32 (4 * 0))
  have s3 := ct_step_jal (d := ⟨r2, mkOnlineSMem st, csrs⟩) (tgt := 0x04e0)
    (by omega) (by decide) (by decide) (hfd 3 (by decide) _ rfl) (by decide)
  have hr2_eq : ∀ r : Reg, r ≠ .x11 → r ≠ .x12 → r ≠ .x1 →
      (r2.set .x1 0xcb4#32).get r = regs.get r :=
    fun r h11 h12 h1 => by
      dsimp only [r2, r1, r0]
      rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h12.symm,
        RegFile.get_set_of_ne _ h12.symm, RegFile.get_set_of_ne _ h11.symm]
  obtain ⟨rA, stA, cA, hfA, hstA, hmA⟩ :=
    csub_N_9_spec (ra := 0xcb4#32) (regs := r2.set .x1 0xcb4#32) (st := st) (csrs := csrs)
      (RegFile.get_set_same r2 (r := .x1) (by decide) 0xcb4#32) (by decide)
      (by dsimp only [r2, r1]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
          exact RegFile.get_set_same regs (r := .x11) (by decide) _)
      (by
        rw [RegFile.get_set_of_ne r2 (by decide)]
        exact RegFile.get_set_same r1 (r := .x12) (by decide) _)
      (by rw [hr2_eq .x15 (by decide) (by decide) (by decide)]; exact ha5_0)
  rw [hr2_eq .x5 (by decide) (by decide) (by decide),
    hr2_eq .x6 (by decide) (by decide) (by decide),
    hr2_eq .x7 (by decide) (by decide) (by decide), hr2_eq .x8 (by decide) (by decide) (by decide),
    hr2_eq .x9 (by decide) (by decide) (by decide), hr2_eq .x3 (by decide) (by decide) (by decide),
    hr2_eq .x4 (by decide) (by decide) (by decide), hr2_eq .x26 (by decide) (by decide) (by decide),
    hr2_eq .x15 (by decide) (by decide) (by decide), hRem] at hmA
  have hcsub1_lt : csubN rem < 2 * n256 := by unfold csubN; split <;> omega
  have ha5_1 : ((rA.set .x1 0xcb8#32).get .x15).toNat < 2 ^ 31 := by
    rw [RegFile.get_set_of_ne rA (by decide)]
    exact hTopBound _ _ _ _ _ _ _ _ _ (by rw [hmA]; omega)
  have s4 := ct_step_jal (d := ⟨rA, mkOnlineSMem stA, csrs⟩) (tgt := 0x04e0)
    (by omega) (by decide) (by decide) (hfd 4 (by decide) _ rfl) (by decide)
  obtain ⟨rB, stB, cB, hfB, hstB, hmB⟩ :=
    csub_N_9_spec (ra := 0xcb8#32) (regs := rA.set .x1 0xcb8#32) (st := stA) (csrs := csrs)
      (RegFile.get_set_same rA (r := .x1) (by decide) 0xcb8#32) (by decide)
      (by rw [RegFile.get_set_of_ne rA (by decide), hfA .x11 (by simp)]
          dsimp only [r2, r1]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
          exact RegFile.get_set_same regs (r := .x11) (by decide) _)
      (by rw [RegFile.get_set_of_ne rA (by decide), hfA .x12 (by simp),
          RegFile.get_set_of_ne r2 (by decide)]
          exact RegFile.get_set_same r1 (r := .x12) (by decide) _)
      ha5_1
  simp only [RegFile.get_set_of_ne rA (by decide : Reg.x1 ≠ .x5),
    RegFile.get_set_of_ne rA (by decide : Reg.x1 ≠ .x6),
    RegFile.get_set_of_ne rA (by decide : Reg.x1 ≠ .x7),
    RegFile.get_set_of_ne rA (by decide : Reg.x1 ≠ .x8),
    RegFile.get_set_of_ne rA (by decide : Reg.x1 ≠ .x9),
    RegFile.get_set_of_ne rA (by decide : Reg.x1 ≠ .x3),
    RegFile.get_set_of_ne rA (by decide : Reg.x1 ≠ .x4),
    RegFile.get_set_of_ne rA (by decide : Reg.x1 ≠ .x26),
    RegFile.get_set_of_ne rA (by decide : Reg.x1 ≠ .x15), hmA] at hmB
  have hrB_sp : rB.get .x2 = 0x0ed0#32 := by
    rw [hfB .x2 (by simp), RegFile.get_set_of_ne rA (by decide), hfA .x2 (by simp),
      hr2_eq .x2 (by decide) (by decide) (by decide), hsp]
  have hstB_73 : stB ⟨73, by decide⟩ = ra :=
    (hstB _ (by decide)).trans ((hstA _ (by decide)).trans h73)
  have hstB_74 : stB ⟨74, by decide⟩ = 0x0ed0#32 + BitVec.ofNat 32 (4 * outIdx) :=
    (hstB _ (by decide)).trans ((hstA _ (by decide)).trans h74)
  -- Load a0 = out_ptr, store 8 limbs, reload ra, ret
  have s5 := ct_step_lw_stack (regs := rB) (st := stB) (csrs := csrs) (idx := ⟨74, by decide⟩)
    (by omega) (hfd 5 (by decide) _ rfl) (by rw [hrB_sp]; decide)
  rw [hstB_74] at s5
  let rC := rB.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * outIdx))
  have hrC_a0 : rC.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * outIdx) :=
    RegFile.get_set_same rB (by decide) _
  have s6 := ct_step_sw_stack (regs := rC) (st := stB) (csrs := csrs) (idx := ⟨outIdx, by omega⟩)
    (by omega) (hfd 6 (by decide) _ rfl) (by rw [hrC_a0]; simp)
  let st1 := stackSet stB ⟨outIdx, by omega⟩ (rC.get .x5)
  have s7 := ct_step_sw_stack (regs := rC) (st := st1) (csrs := csrs)
    (idx := ⟨outIdx + 1, by omega⟩)
    (by omega) (hfd 7 (by decide) _ rfl) (by rw [hrC_a0]; exact stackAddr_add outIdx 1 (by omega))
  let st2 := stackSet st1 ⟨outIdx + 1, by omega⟩ (rC.get .x6)
  have s8 := ct_step_sw_stack (regs := rC) (st := st2) (csrs := csrs)
    (idx := ⟨outIdx + 2, by omega⟩)
    (by omega) (hfd 8 (by decide) _ rfl) (by rw [hrC_a0]; exact stackAddr_add outIdx 2 (by omega))
  let st3 := stackSet st2 ⟨outIdx + 2, by omega⟩ (rC.get .x7)
  have s9 := ct_step_sw_stack (regs := rC) (st := st3) (csrs := csrs)
    (idx := ⟨outIdx + 3, by omega⟩)
    (by omega) (hfd 9 (by decide) _ rfl) (by rw [hrC_a0]; exact stackAddr_add outIdx 3 (by omega))
  let st4 := stackSet st3 ⟨outIdx + 3, by omega⟩ (rC.get .x8)
  have s10 := ct_step_sw_stack (regs := rC) (st := st4) (csrs := csrs)
    (idx := ⟨outIdx + 4, by omega⟩)
    (by omega) (hfd 10 (by decide) _ rfl) (by rw [hrC_a0]; exact stackAddr_add outIdx 4 (by omega))
  let st5 := stackSet st4 ⟨outIdx + 4, by omega⟩ (rC.get .x9)
  have s11 := ct_step_sw_stack (regs := rC) (st := st5) (csrs := csrs)
    (idx := ⟨outIdx + 5, by omega⟩)
    (by omega) (hfd 11 (by decide) _ rfl) (by rw [hrC_a0]; exact stackAddr_add outIdx 5 (by omega))
  let st6 := stackSet st5 ⟨outIdx + 5, by omega⟩ (rC.get .x3)
  have s12 := ct_step_sw_stack (regs := rC) (st := st6) (csrs := csrs)
    (idx := ⟨outIdx + 6, by omega⟩)
    (by omega) (hfd 12 (by decide) _ rfl) (by rw [hrC_a0]; exact stackAddr_add outIdx 6 (by omega))
  let st7 := stackSet st6 ⟨outIdx + 6, by omega⟩ (rC.get .x4)
  have s13 := ct_step_sw_stack (regs := rC) (st := st7) (csrs := csrs)
    (idx := ⟨outIdx + 7, by omega⟩)
    (by omega) (hfd 13 (by decide) _ rfl) (by rw [hrC_a0]; exact stackAddr_add outIdx 7 (by omega))
  let st8 := stackSet st7 ⟨outIdx + 7, by omega⟩ (rC.get .x26)
  have hst8_73 : st8 ⟨73, by decide⟩ = ra := by
    simp only [st8, st7, st6, st5, st4, st3, st2, st1]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    exact hstB_73
  have s14 := ct_step_lw_stack (regs := rC) (st := st8) (csrs := csrs) (idx := ⟨73, by decide⟩)
    (by omega) (hfd 14 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne rB (by decide), hrB_sp]; decide)
  rw [hst8_73] at s14
  let rF := rC.set .x1 ra
  have s15 := ct_step_ret (d := ⟨rF, mkOnlineSMem st8, csrs⟩) (ra := ra) (by omega) hraEven
    hfd15.1 (RegFile.get_set_same rC (r := .x1) (by decide) ra)
  refine ⟨rF, st8, ?_, ?_, RegFile.get_set_same rC (r := .x1) (by decide) ra, ?_, ?_⟩
  · have hPre := ((((s0.trans s1).trans s2).trans s3).trans cA).trans (s4.trans cB)
    have hPost := (((((((((s5.trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans
      s12).trans s13).trans s14).trans s15
    simpa [barrettStep5Leak, List.append_assoc] using hPre.trans hPost
  · rw [RegFile.get_set_of_ne rC (by decide), RegFile.get_set_of_ne rB (by decide), hrB_sp]
  · intro i hOut h60
    simp only [st8, st7, st6, st5, st4, st3, st2, st1]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    exact (hstB i h60).trans (hstA i h60)
  · have hOut8 : stackSlice st8 outIdx 8 (by omega) =
        [rB.get .x5, rB.get .x6, rB.get .x7, rB.get .x8,
         rB.get .x9, rB.get .x3, rB.get .x4, rB.get .x26] := by
      have hLo : stackSlice st8 outIdx 4 (by omega) =
          [rB.get .x5, rB.get .x6, rB.get .x7, rB.get .x8] := by
        have hEq : stackSlice st8 outIdx 4 (by omega) =
            stackSlice (stackSet (stackSet (stackSet (stackSet stB ⟨outIdx, by omega⟩ (rC.get .x5))
              ⟨outIdx + 1, by omega⟩ (rC.get .x6)) ⟨outIdx + 2, by omega⟩ (rC.get .x7))
              ⟨outIdx + 3, by omega⟩ (rC.get .x8)) outIdx 4 (by omega) :=
          stackSlice_eq_of_eq _ fun k hk => by
            simp only [st8, st7, st6, st5, st4, st3, st2, st1]
            repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
        rw [hEq, stackSlice_set4]
        simp only [rC, RegFile.get_set_of_ne rB (by decide : Reg.x10 ≠ .x5),
          RegFile.get_set_of_ne rB (by decide : Reg.x10 ≠ .x6),
          RegFile.get_set_of_ne rB (by decide : Reg.x10 ≠ .x7),
          RegFile.get_set_of_ne rB (by decide : Reg.x10 ≠ .x8)]
      have hHi : stackSlice st8 (outIdx + 4) 4 (by omega) =
          [rB.get .x9, rB.get .x3, rB.get .x4, rB.get .x26] := by
        have hEq := stackSlice_set4 st4 (outIdx + 4) (by omega)
          (rC.get .x9) (rC.get .x3) (rC.get .x4) (rC.get .x26)
        have hSt : st8 = stackSet (stackSet (stackSet
            (stackSet st4 ⟨outIdx + 4, by omega⟩ (rC.get .x9))
            ⟨outIdx + 4 + 1, by omega⟩ (rC.get .x3)) ⟨outIdx + 4 + 2, by omega⟩ (rC.get .x4))
            ⟨outIdx + 4 + 3, by omega⟩ (rC.get .x26) := rfl
        rw [hSt, hEq]
        simp only [rC, RegFile.get_set_of_ne rB (by decide : Reg.x10 ≠ .x9),
          RegFile.get_set_of_ne rB (by decide : Reg.x10 ≠ .x3),
          RegFile.get_set_of_ne rB (by decide : Reg.x10 ≠ .x4),
          RegFile.get_set_of_ne rB (by decide : Reg.x10 ≠ .x26)]
      rw [stackSlice_split8 st8 outIdx (by omega), hLo, hHi]; rfl
    have h9 : evalWords32 [rB.get .x5, rB.get .x6, rB.get .x7, rB.get .x8,
        rB.get .x9, rB.get .x3, rB.get .x4, rB.get .x26, rB.get .x15] =
        evalWords32 [rB.get .x5, rB.get .x6, rB.get .x7, rB.get .x8,
          rB.get .x9, rB.get .x3, rB.get .x4, rB.get .x26] + 2 ^ 256 * (rB.get .x15).toNat := by
      simpa [evalWords32_cons, evalWords32_nil] using
        evalWords32_append [rB.get .x5, rB.get .x6, rB.get .x7, rB.get .x8,
          rB.get .x9, rB.get .x3, rB.get .x4, rB.get .x26] [rB.get .x15]
    have hlt256 : csubN (csubN rem) < 2 ^ 256 :=
      Nat.lt_trans (csubN_spec hcsub1_lt).2 n256_lt_pow256
    rw [hOut8]
    omega

/-! ## 4. Full `barrett_mod_n_spec` (`0x0644..ret`) & `onlineS_compute_span_spec` -/

noncomputable def barrett_mod_n_leak (outIdx : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  barrettStep1Leak ++ barrettStep2Leak ++ barrettStep3Leak ++ barrettStep4Leak ++
  barrettStep5Leak outIdx ra

/-- **Headline (`barrett_mod_n` Specification, `0x0644..ret`):**
For any `T = evalWords32 (stackSlice st 0 16) < n256 * 2^256` and `outIdx ∈ [36, 52]` (such as
slot 36 = `144(sp)`), reduces `T mod n256` canonically into `outIdx..outIdx+7`, preserving `sp`,
`ra`, and all stack slots in `[36..59] \ [outIdx..outIdx+7]` plus slot `72` (`start_cycle`). -/
theorem barrett_mod_n_spec {outIdx : Nat} {ra : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hoLo : 36 ≤ outIdx) (hoHi : outIdx + 8 ≤ 60)
    (hsp : regs.get .x2 = 0x0ed0#32)
    (hra : regs.get .x1 = ra) (hraEven : ra.toNat % 2 = 0)
    (ha0 : regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * outIdx))
    (hT : evalWords32 (stackSlice st 0 16 (by decide)) < n256 * 2 ^ 256) :
    let T := evalWords32 (stackSlice st 0 16 (by decide))
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0644⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
        (barrett_mod_n_leak outIdx ra) ∧
      regs'.get .x2 = 0x0ed0#32 ∧ regs'.get .x1 = ra ∧
      (∀ i : Fin 76, ¬(outIdx ≤ i.val ∧ i.val < outIdx + 8) →
        (36 ≤ i.val ∧ i.val < 60 ∨ i.val = 72) → st' i = st i) ∧
      evalWords32 (stackSlice st' outIdx 8 (by omega)) = T % n256 ∧
      evalWords32 (stackSlice st' outIdx 8 (by omega)) < n256 := by
  let T := evalWords32 (stackSlice st 0 16 (by decide))
  have hT512 : T < 2 ^ 512 := by
    have h512 : (2 ^ 512 : Nat) = 2 ^ 256 * 2 ^ 256 := by rw [← Nat.pow_add]
    have hlt := Nat.mul_lt_mul_of_pos_right n256_lt_pow256 (Nat.two_pow_pos 256)
    exact Nat.lt_trans hT (h512 ▸ hlt)
  have hH : evalWords32 (stackSlice st 8 8 (by decide)) = T / 2 ^ 256 := by
    have h16 : stackSlice st 0 16 (by decide) =
        stackSlice st 0 8 (by decide) ++ stackSlice st 8 8 (by decide) := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro i hi _; rw [stackSlice_length] at hi; rw [stackSlice_getElem _ _ _ _ hi]
      by_cases h8 : i < 8
      · rw [List.getElem_append_left (by rw [stackSlice_length]; omega),
          stackSlice_getElem _ _ _ _ h8]
      · rw [List.getElem_append_right (by rw [stackSlice_length]; omega),
          stackSlice_getElem _ _ _ _ (by rw [stackSlice_length]; omega)]
        congr 1; simp only [Fin.ext_iff, stackSlice_length]; omega
    have hTeq : T = evalWords32 (stackSlice st 0 8 (by decide) ++ stackSlice st 8 8 (by decide)) :=
      congrArg evalWords32 h16
    rw [hTeq]
    exact (evalWords32_16_div_pow256 _ _ (stackSlice_length ..)).symm
  have hHhi : evalWords32 (stackSlice st 12 4 (by decide)) = T / 2 ^ 256 / 2 ^ 128 := by
    rw [← hH, stackSlice_split8 st 8 (by decide), evalWords32_append, stackSlice_length]
    change evalWords32 (stackSlice st 12 4 (by decide)) =
      (evalWords32 (stackSlice st 8 4 (by decide)) +
        2 ^ 128 * evalWords32 (stackSlice st 12 4 (by decide))) / 2 ^ 128
    have hlt : evalWords32 (stackSlice st 8 4 (by decide)) < 2 ^ 128 := by
      simpa [stackSlice_length] using evalWords32_lt_pow (stackSlice st 8 4 (by decide))
    omega
  have hTlo : evalWords32 (stackSlice st 0 9 (by decide)) = T % 2 ^ 288 := by
    have h16 : stackSlice st 0 16 (by decide) =
        stackSlice st 0 9 (by decide) ++ stackSlice st 9 7 (by decide) := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro i hi _; rw [stackSlice_length] at hi; rw [stackSlice_getElem _ _ _ _ hi]
      by_cases h9 : i < 9
      · rw [List.getElem_append_left (by rw [stackSlice_length]; omega),
          stackSlice_getElem _ _ _ _ h9]
      · rw [List.getElem_append_right (by rw [stackSlice_length]; omega),
          stackSlice_getElem _ _ _ _ (by rw [stackSlice_length]; omega)]
        congr 1; simp only [Fin.ext_iff, stackSlice_length]; omega
    have hlt9 : evalWords32 (stackSlice st 0 9 (by decide)) < 2 ^ 288 := by
      simpa [stackSlice_length] using evalWords32_lt_pow (stackSlice st 0 9 (by decide))
    dsimp only [T]; rw [h16, evalWords32_append, stackSlice_length]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt9]
  -- Step 1
  obtain ⟨r1, st1, c1, hsp1, h1_73, h1_74, hst1, hM1⟩ :=
    barrett_step1_spec (regs := regs) (st := st) (csrs := csrs) hsp hra ha0
  have hH1 : evalWords32 (stackSlice st1 8 8 (by decide)) = T / 2 ^ 256 := by
    rw [stackSlice_eq_of_eq _ fun k hk =>
      hst1 ⟨8 + k, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
    exact hH
  -- Step 2
  obtain ⟨r2, st2, c2, hsp2, hst2, hQ2⟩ :=
    barrett_step2_spec hT (regs := r1) (st := st1) (csrs := csrs) hsp1 hH1 (by rw [hM1, hHhi])
  -- Step 3
  obtain ⟨r3, st3, c3, hsp3, hst3, hP3⟩ :=
    barrett_step3_spec (regs := r2) (st := st2) (csrs := csrs) hsp2
  rw [hQ2] at hP3
  -- Step 4
  have hTlo3 : evalWords32 (stackSlice st3 0 9 (by decide)) = T % 2 ^ 288 := by
    rw [stackSlice_eq_of_eq _ fun k hk =>
      (hst3 ⟨0 + k, by omega⟩ (by dsimp; omega)).trans
      ((hst2 ⟨0 + k, by omega⟩ (by dsimp; omega)).trans
        (hst1 ⟨0 + k, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)))]
    exact hTlo
  have hQ3 : evalWords32 (stackSlice st3 28 8 (by decide)) = onlineSBarrettQ T := by
    rw [stackSlice_eq_of_eq _ fun k hk => hst3 ⟨28 + k, by omega⟩ (by dsimp; omega)]
    exact hQ2
  obtain ⟨r4, st4, c4, hsp4, hst4, hRem4⟩ :=
    barrett_step4_spec hT512 (regs := r3) (st := st3) (csrs := csrs) hsp3 hTlo3 hQ3 hP3
  -- Step 5
  have ⟨hlo, _, hlt3, h3n⟩ := onlineSBarrett_bounds hT512
  have h4_73 : st4 ⟨73, by decide⟩ = ra :=
    (hst4 _ (by decide)).trans ((hst3 _ (by decide)).trans ((hst2 _ (by decide)).trans h1_73))
  have h4_74 : st4 ⟨74, by decide⟩ = 0x0ed0#32 + BitVec.ofNat 32 (4 * outIdx) :=
    (hst4 _ (by decide)).trans ((hst3 _ (by decide)).trans ((hst2 _ (by decide)).trans h1_74))
  obtain ⟨r5, st5, c5, hsp5, hra5, hst5, hOut5⟩ :=
    barrett_step5_spec hoLo hoHi hraEven hsp4 h4_73 h4_74 hRem4 hlt3
  -- Connect `csubN (csubN (T - q * n256)) = T % n256` via `onlineSBarrett_correct`
  have ⟨hBarEq, hBarLt⟩ := onlineSBarrett_correct hT512
  have hRemMod : (T + 2 ^ 288 - (onlineSBarrettQ T * n256) % 2 ^ 288) % 2 ^ 288 =
      T - onlineSBarrettQ T * n256 := by
    have hlt288 : T - onlineSBarrettQ T * n256 < 2 ^ 288 := Nat.lt_trans hlt3 h3n
    have hd : T = (T - onlineSBarrettQ T * n256) + onlineSBarrettQ T * n256 :=
      (Nat.sub_add_cancel hlo).symm
    have hqdiv := Nat.div_add_mod (onlineSBarrettQ T * n256) (2 ^ 288)
    have hrew : T + 2 ^ 288 - (onlineSBarrettQ T * n256) % 2 ^ 288 =
        (T - onlineSBarrettQ T * n256) + 2 ^ 288 * (onlineSBarrettQ T * n256 / 2 ^ 288 + 1) := by
      omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt288]
  have hOutEq : csubN (csubN (T - onlineSBarrettQ T * n256)) = T % n256 := by
    rw [← hRemMod]; exact hBarEq
  refine ⟨r5, st5, ?_, hsp5, hra5, fun i hOut hKeep => ?_, hOut5.trans hOutEq,
    (hOut5.trans hOutEq) ▸ (hBarEq ▸ hBarLt)⟩
  · simp only [barrett_mod_n_leak, List.append_assoc]
    exact c1.trans (c2.trans (c3.trans (c4.trans c5)))
  · rcases hKeep with ⟨h36, h60⟩ | h72
    · exact (hst5 i hOut (by omega)).trans ((hst4 i (by omega)).trans
        ((hst3 i (by omega)).trans ((hst2 i (by omega)).trans
          (hst1 i (by omega) (by omega) (by omega)))))
    · exact (hst5 i hOut (by omega)).trans ((hst4 i (by omega)).trans
        ((hst3 i (by omega)).trans ((hst2 i (by omega)).trans
          (hst1 i (by omega) (by omega) (by omega)))))

noncomputable def mainComputeCallSpecs : List WordSpec :=
  [ .w32 ⟨.SW .x10 { base := .x2, offset := .int64 288 }⟩
  , .w32 ⟨.ADDI .x11 .x2 (.int64 176)⟩
  , .w32 ⟨.ADDI .x12 .x2 (.int64 144)⟩
  , .w32 ⟨.ADDI .x14 .x0 (.int64 1)⟩
  , .w32 ⟨.JAL .x1 (.int64 (-2288))⟩
  , .w32 ⟨.ADDI .x10 .x2 (.int64 144)⟩
  , .w32 ⟨.JAL .x1 (.int64 (-1780))⟩
  , .w32 ⟨.ADDI .x11 .x2 (.int64 208)⟩
  , .w32 ⟨.ADDI .x12 .x2 (.int64 144)⟩
  , .w32 ⟨.ADDI .x14 .x0 (.int64 0)⟩
  , .w32 ⟨.JAL .x1 (.int64 (-2312))⟩
  , .w32 ⟨.ADDI .x10 .x2 (.int64 144)⟩
  , .w32 ⟨.JAL .x1 (.int64 (-1804))⟩ ]

theorem mainComputeCall_words_ok : checkWordSpecs 840 mainComputeCallSpecs = true := by
  decide +kernel

/-- Exact secret-independent `CtProfile.bao1x` leakage trace of the entire pure compute span
(`0x0d20..0x0d54`) of `p256_1core_online_s`. -/
noncomputable def onlineSComputeLeak : LeakTrace 32 :=
  [ .fetch 0xd20#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 72)) .W32
  , .fetch 0xd24#32 4, .fetch 0xd28#32 4, .fetch 0xd2c#32 4
  , .fetch 0xd30#32 4, .jump ] ++ mul_8x8_mac_leak 44 36 true 0xd34#32 ++
  [ .fetch 0xd34#32 4, .fetch 0xd38#32 4, .jump ] ++ barrett_mod_n_leak 36 0xd3c#32 ++
  [ .fetch 0xd3c#32 4, .fetch 0xd40#32 4, .fetch 0xd44#32 4
  , .fetch 0xd48#32 4, .jump ] ++ mul_8x8_mac_leak 52 36 false 0xd4c#32 ++
  [ .fetch 0xd4c#32 4, .fetch 0xd50#32 4, .jump ] ++ barrett_mod_n_leak 36 0xd54#32

/-- **Headline (`onlineS_compute_span_spec`, `0x0d20..0x0d54`):**
Executes the entire pure compute span of `p256_1core_online_s` directly over
`Kraken.RISCV.CT.byteStepCT Config.rv32imc CtProfile.bao1x`:
saves `start_cycle` at `288(sp)` (slot 72), computes `T1 = z + r * d`, `U = T1 mod n256`,
`T2 = k_inv * U`, `s = T2 mod n256` into `144..175(sp)` (slots `36..43`), preserves `sp = 0x0ed0`
and `start_cycle`, and emits the 100% secret-independent leak trace `onlineSComputeLeak`. -/
theorem onlineS_compute_span_spec {startClk : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hsp : regs.get .x2 = 0x0ed0#32) (ha0 : regs.get .x10 = startClk)
    (hr : evalWords32 (stackSlice st 44 8 (by decide)) < n256)
    (hd : evalWords32 (stackSlice st 36 8 (by decide)) < n256)
    (hk : evalWords32 (stackSlice st 52 8 (by decide)) < n256) :
    let rVal := evalWords32 (stackSlice st 44 8 (by decide))
    let dVal := evalWords32 (stackSlice st 36 8 (by decide))
    let zVal := evalWords32 (stackSlice st 0 8 (by decide))
    let kInvVal := evalWords32 (stackSlice st 52 8 (by decide))
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0d20⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofNat 0x0d54⟩
        onlineSComputeLeak ∧
      regs'.get .x2 = 0x0ed0#32 ∧
      st' ⟨72, by decide⟩ = startClk ∧
      evalWords32 (stackSlice st' 36 8 (by decide)) = (kInvVal * (zVal + rVal * dVal)) % n256 ∧
      evalWords32 (stackSlice st' 36 8 (by decide)) < n256 := by
  have hS := mainComputeCall_words_ok
  have hfd : ∀ (i : Nat) (hi : i < 13) (ins : Instr),
      (mainComputeCallSpecs[i]'(by simp [mainComputeCallSpecs]; omega)) = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (840 + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hS (i := i) (by simp [mainComputeCallSpecs]; omega) hsp
      (by omega) (by omega)
  have hz : evalWords32 (stackSlice st 0 8 (by decide)) < 2 ^ 256 :=
    evalWords32_8_lt (stackSlice_length ..)
  have ⟨hB1, _, hB2, _⟩ := ecdsa_onlineS_bounds hr hd hz hk
  -- sw a0, 288(sp); call 1: mul_8x8_mac(176, 144, 1)
  have s0 := ct_step_sw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨72, by decide⟩)
    (by omega) (hfd 0 (by decide) _ rfl) (by rw [hsp]; decide)
  rw [ha0] at s0
  let st0 := stackSet st ⟨72, by decide⟩ startClk
  have s1 := ct_step_imm (d := ⟨regs, mkOnlineSMem st0, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 44)) (by omega) (hfd 1 (by decide) _ rfl)
    (Or.inl ⟨.x2, 176, rfl, by rw [hsp]; decide⟩)
  let r1 := regs.set .x11 (0x0ed0#32 + BitVec.ofNat 32 (4 * 44))
  have s2 := ct_step_imm (d := ⟨r1, mkOnlineSMem st0, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 36)) (by omega) (hfd 2 (by decide) _ rfl)
    (Or.inl ⟨.x2, 144, rfl, by rw [RegFile.get_set_of_ne regs (by decide), hsp]; decide⟩)
  let r2 := r1.set .x12 (0x0ed0#32 + BitVec.ofNat 32 (4 * 36))
  have s3 := ct_step_imm (d := ⟨r2, mkOnlineSMem st0, csrs⟩) (v := 1#32) (by omega)
    (hfd 3 (by decide) _ rfl) (Or.inl ⟨.x0, 1, rfl, rfl⟩)
  let r3 := r2.set .x14 1#32
  have s4 := ct_step_jal (d := ⟨r3, mkOnlineSMem st0, csrs⟩) (tgt := 0x0440)
    (by omega) (by decide) (by decide) (hfd 4 (by decide) _ rfl) (by decide)
  obtain ⟨rM1, stM1, cM1, hspM1, _, hstM1, hT1⟩ :=
    mul_8x8_mac_spec (aIdx := 44) (bIdx := 36) (mode := true) (ra := 0xd34#32)
      (regs := r3.set .x1 0xd34#32) (st := st0) (csrs := csrs)
      (by decide) (by decide) (by decide) (by decide)
      (by dsimp only [r3, r2, r1]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hsp)
      (RegFile.get_set_same r3 (r := .x1) (by decide) 0xd34#32) (by decide)
      (by dsimp only [r3, r2]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
          exact RegFile.get_set_same regs (r := .x11) (by decide) _)
      (by dsimp only [r3]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
          exact RegFile.get_set_same r1 (r := .x12) (by decide) _)
      (by
        rw [RegFile.get_set_of_ne r3 (by decide)]
        exact RegFile.get_set_same r2 (r := .x14) (by decide) _)
  have hst0_lt : ∀ i : Fin 76, i.val < 72 → st0 i = st i := fun i hi =>
    stackSet_ne st (by simp only [ne_eq, Fin.ext_iff]; omega) startClk
  have hT1_eq : evalWords32 (stackSlice stM1 0 16 (by decide)) =
      evalWords32 (stackSlice st 0 8 (by decide)) +
      evalWords32 (stackSlice st 44 8 (by decide)) *
        evalWords32 (stackSlice st 36 8 (by decide)) := by
    simp only [↓reduceIte,
      stackSlice_eq_of_eq (by decide : 0 + 8 ≤ 76) fun k hk => hst0_lt _ (by dsimp; omega),
      stackSlice_eq_of_eq (by decide : 44 + 8 ≤ 76) fun k hk => hst0_lt _ (by dsimp; omega),
      stackSlice_eq_of_eq (by decide : 36 + 8 ≤ 76) fun k hk => hst0_lt _ (by dsimp; omega)] at hT1
    exact hT1
  -- call 2: barrett_mod_n(144) -> U at slots 36..43
  have s5 := ct_step_imm (d := ⟨rM1, mkOnlineSMem stM1, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 36)) (by omega) (hfd 5 (by decide) _ rfl)
    (Or.inl ⟨.x2, 144, rfl, by rw [hspM1]; decide⟩)
  let r5 := rM1.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * 36))
  have s6 := ct_step_jal (d := ⟨r5, mkOnlineSMem stM1, csrs⟩) (tgt := 0x0644)
    (by omega) (by decide) (by decide) (hfd 6 (by decide) _ rfl) (by decide)
  obtain ⟨rB1, stB1, cB1, hspB1, _, hstB1, hU_eq, _⟩ :=
    barrett_mod_n_spec (outIdx := 36) (ra := 0xd3c#32)
      (regs := r5.set .x1 0xd3c#32) (st := stM1) (csrs := csrs)
      (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne r5 (by decide), RegFile.get_set_of_ne rM1 (by decide), hspM1])
      (RegFile.get_set_same r5 (r := .x1) (by decide) 0xd3c#32) (by decide)
      (by
        rw [RegFile.get_set_of_ne r5 (by decide)]
        exact RegFile.get_set_same rM1 (r := .x10) (by decide) _)
      (by rw [hT1_eq]; exact hB1)
  rw [hT1_eq] at hU_eq
  -- call 3: mul_8x8_mac(208, 144, 0) -> T2 = k_inv * U
  have s7 := ct_step_imm (d := ⟨rB1, mkOnlineSMem stB1, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 52)) (by omega) (hfd 7 (by decide) _ rfl)
    (Or.inl ⟨.x2, 208, rfl, by rw [hspB1]; decide⟩)
  let r7 := rB1.set .x11 (0x0ed0#32 + BitVec.ofNat 32 (4 * 52))
  have s8 := ct_step_imm (d := ⟨r7, mkOnlineSMem stB1, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 36)) (by omega) (hfd 8 (by decide) _ rfl)
    (Or.inl ⟨.x2, 144, rfl, by rw [RegFile.get_set_of_ne rB1 (by decide), hspB1]; decide⟩)
  let r8 := r7.set .x12 (0x0ed0#32 + BitVec.ofNat 32 (4 * 36))
  have s9 := ct_step_imm (d := ⟨r8, mkOnlineSMem stB1, csrs⟩) (v := 0#32) (by omega)
    (hfd 9 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r9 := r8.set .x14 0#32
  have s10 := ct_step_jal (d := ⟨r9, mkOnlineSMem stB1, csrs⟩) (tgt := 0x0440)
    (by omega) (by decide) (by decide) (hfd 10 (by decide) _ rfl) (by decide)
  obtain ⟨rM2, stM2, cM2, hspM2, _, hstM2, hT2⟩ :=
    mul_8x8_mac_spec (aIdx := 52) (bIdx := 36) (mode := false) (ra := 0xd4c#32)
      (regs := r9.set .x1 0xd4c#32) (st := stB1) (csrs := csrs)
      (by decide) (by decide) (by decide) (by decide)
      (by dsimp only [r9, r8, r7]; repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hspB1)
      (RegFile.get_set_same r9 (r := .x1) (by decide) 0xd4c#32) (by decide)
      (by dsimp only [r9, r8]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
          exact RegFile.get_set_same rB1 (r := .x11) (by decide) _)
      (by dsimp only [r9]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
          exact RegFile.get_set_same r7 (r := .x12) (by decide) _)
      (by
        rw [RegFile.get_set_of_ne r9 (by decide)]
        exact RegFile.get_set_same r8 (r := .x14) (by decide) _)
  have hKinv_eq : stackSlice stB1 52 8 (by decide) = stackSlice st 52 8 (by decide) :=
    stackSlice_eq_of_eq _ fun k hk =>
      (hstB1 _ (by dsimp; omega) (Or.inl (by dsimp; omega))).trans
        ((hstM1 _ (by dsimp; omega) (by dsimp; omega)).trans (hst0_lt _ (by dsimp; omega)))
  have hT2_eq : evalWords32 (stackSlice stM2 0 16 (by decide)) =
      evalWords32 (stackSlice st 52 8 (by decide)) *
        ((evalWords32 (stackSlice st 0 8 (by decide)) +
          evalWords32 (stackSlice st 44 8 (by decide)) *
            evalWords32 (stackSlice st 36 8 (by decide))) % n256) := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hKinv_eq, hU_eq] at hT2
    exact hT2
  -- call 4: barrett_mod_n(144) -> s at slots 36..43
  have s11 := ct_step_imm (d := ⟨rM2, mkOnlineSMem stM2, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 36)) (by omega) (hfd 11 (by decide) _ rfl)
    (Or.inl ⟨.x2, 144, rfl, by rw [hspM2]; decide⟩)
  let r11 := rM2.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * 36))
  have s12 := ct_step_jal (d := ⟨r11, mkOnlineSMem stM2, csrs⟩) (tgt := 0x0644)
    (by omega) (by decide) (by decide) (hfd 12 (by decide) _ rfl) (by decide)
  obtain ⟨rB2, stB2, cB2, hspB2, _, hstB2, hS_eq, hS_lt⟩ :=
    barrett_mod_n_spec (outIdx := 36) (ra := 0xd54#32)
      (regs := r11.set .x1 0xd54#32) (st := stM2) (csrs := csrs)
      (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne rM2 (by decide), hspM2])
      (RegFile.get_set_same r11 (r := .x1) (by decide) 0xd54#32) (by decide)
      (by
        rw [RegFile.get_set_of_ne r11 (by decide)]
        exact RegFile.get_set_same rM2 (r := .x10) (by decide) _)
      (by rw [hT2_eq]; exact hB2)
  have hModReduce : evalWords32 (stackSlice stB2 36 8 (by decide)) =
      (evalWords32 (stackSlice st 52 8 (by decide)) *
        (evalWords32 (stackSlice st 0 8 (by decide)) +
          evalWords32 (stackSlice st 44 8 (by decide)) *
            evalWords32 (stackSlice st 36 8 (by decide)))) % n256 := by
    rw [hS_eq, hT2_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  refine ⟨rB2, stB2, ?_, hspB2, ?_, hModReduce, hS_lt⟩
  · rw [show Int64.ofBitVec ((0xd34#32).zeroExtend 64) = Int64.ofNat 0x0d34 by decide] at cM1
    rw [show Int64.ofBitVec ((0xd3c#32).zeroExtend 64) = Int64.ofNat 0x0d3c by decide] at cB1
    rw [show Int64.ofBitVec ((0xd4c#32).zeroExtend 64) = Int64.ofNat 0x0d4c by decide] at cM2
    rw [show Int64.ofBitVec ((0xd54#32).zeroExtend 64) = Int64.ofNat 0x0d54 by decide] at cB2
    have hA :=
      (((((s0.trans s1).trans s2).trans s3).trans s4).trans cM1).trans ((s5.trans s6).trans cB1)
    have hB := (((((s7.trans s8).trans s9).trans s10).trans cM2).trans ((s11.trans s12).trans cB2))
    have hAB := hA.trans hB
    simp only [List.cons_append, List.nil_append, List.append_assoc] at hAB
    simpa only [onlineSComputeLeak, List.cons_append, List.nil_append, List.append_assoc] using hAB
  · exact (hstB2 _ (by decide) (Or.inr rfl)).trans
      ((hstM2 _ (by decide) (by decide)).trans
        ((hstB1 _ (by decide) (Or.inr rfl)).trans
          ((hstM1 _ (by decide) (by decide)).trans (stackSet_same st ⟨72, by decide⟩ startClk))))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
