/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.PhaseADriverCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Verified 20-Batch SafeGCD Driver (`P256.PhaseB.PhaseADriver`)

Completes the 20-batch SafeGCD inversion driver (`0x0d70..0x0e80`) on top of `PhaseADriverCore`:
`phaseA_batch_de_step`, `phaseA_batch_step`, `phaseA_last_batch`, `phaseA_loop_run`, and the
top-level `phaseA_driver_spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

private def PhaseADePost (k b : Nat) (tr : LeakTrace 32)
    (stk4 f0Ws f1Ws gWs metaWs pad1 : List (BitVec 32)) (R : Mem 32 → Prop)
    (st : MachineStateCT 32) : Prop :=
  let rn := divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)
  st.ms.pc = Int64.ofNat 0x0e36 ∧
  st.ms.data.regs.get .x2 = 0x0f10#32 ∧
  (∃ d0Ws' d1Ws' eWs',
    d0Ws'.length = 8 ∧ d1Ws'.length = 8 ∧ eWs'.length = 8 ∧
    (1 ≤ b + 1 → b + 1 ≤ 7 →
      evalSigned32 ((if (b + 1) % 2 = 0 then d0Ws' else d1Ws').take (b + 1)) = rn.2.2.2.v ∧
      evalSigned32 (eWs'.take (b + 1)) = rn.2.2.2.r ∧
      rn.2.2.2.v.natAbs ≤ 2 ^ (30 * (b + 1)) ∧ rn.2.2.2.r.natAbs ≤ 2 ^ (30 * (b + 1))) ∧
    (8 ≤ b + 1 →
      (evalWords32 (if (b + 1) % 2 = 0 then d0Ws' else d1Ws') : Int) % (n256 : Int) =
        rn.2.2.2.v % (n256 : Int) ∧
      (evalWords32 eWs' : Int) % (n256 : Int) = rn.2.2.2.r % (n256 : Int)) ∧
    (st.ms.data.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs' metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
  st.leak = tr ++ phaseADeLeak b

private theorem phaseA_batch_de_unred_post {k b : Nat}
    {d2 : MachineData 32} {tr tr2 : LeakTrace 32}
    {stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs' metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hb0 : b ≠ 0) (hb7 : b ≤ 7)
    (hd0' : d0Ws'.length = 8) (hd1' : d1Ws'.length = 8) (he' : eWs'.length = 8)
    (hmetaL : metaWs.length = 8) (hsp2 : d2.regs.get .x2 = 0x0f10#32)
    (hmeta2 : metaWs[2]'(by omega) = if b % 2 = 0 then 0#32 else 32#32)
    (hmeta6 : metaWs[6]'(by omega) = BitVec.ofNat 32 (b + 1))
    (hdN : evalSigned32 ((if (b + 1) % 2 = 0 then d0Ws' else d1Ws').take (b + 1)) =
      (divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)).2.2.2.v)
    (heN : evalSigned32 (eWs'.take (b + 1)) =
      (divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)).2.2.2.r)
    (hvrBnd : (divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)).2.2.2.v.natAbs ≤ 2 ^ (30 *
      (b + 1)) ∧
      (divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)).2.2.2.r.natAbs ≤ 2 ^ (30 * (b + 1)))
    (hdm2 : d2.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs' metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (htr2 : tr2 = tr ++ [.fetch 0x0ddc#32 4, .branch true,
       .fetch 0x0de8#32 2, .fetch 0x0dea#32 4, .branch false,
       .fetch 0x0dee#32 4, .fetch 0x0df2#32 2, .jump] ++
      ctDeUnredLeak (if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32)
        (if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32) 0x0fbc#32 b 0x0df4#32 ++
      [.fetch 0x0df4#32 2, .load 0x0fe8#32 .W32, .fetch 0x0df6#32 2, .load 0x0fec#32 .W32,
       .fetch 0x0df8#32 2, .load 0x0ff4#32 .W32, .fetch 0x0dfa#32 4,
       .fetch 0x0dfe#32 2, .load 0x0fe4#32 .W32,
       .fetch 0x0e00#32 2, .fetch 0x0e02#32 2, .fetch 0x0e04#32 2, .fetch 0x0e06#32 2,
       .fetch 0x0e08#32 2, .jump] ++
      ctDeUnredLeak 0x0fbc#32 (if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32) 0x0fbc#32 b 0x0e0a#32) :
    Eventually byteStepCTPure (PhaseADePost k b tr stk4 f0Ws f1Ws gWs metaWs pad1 R)
      ⟨⟨d2, Int64.ofNat 0x0e0a⟩, tr2⟩ := by
  have hro2 : RodataInv d2.dmem :=
    ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs' metaWs pad1 ⋆ R, fperm% [phaseAFrame] hdm2⟩
  refine phaseA_lw_meta (rd := .x15) (rs1 := .x2) (imm := 228) (i := 6)
    (by decide) (by decide) (by decide) (by
      rw [hsp2]
      decide) hmetaL (by omega) hdm2 ?_
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x14 .x0 (.int64 8)⟩)]) hro2 (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x14 .x0 (.int64 8)⟩)] = 2 by decide]
  by_cases hbEq7 : b = 7
  · subst hbEq7
    refine pure_step_branch (sz := 4) (op := .BNE .x15 .x14 (.int64 40))
      (taken := false) (tgt := 0x0e36) (by decide) hro2 (by decide) (by decide)
      ⟨.x15, .x14, Or.inr (Or.inl ⟨rfl, (by
        rf_norm [hmeta6]
        decide)⟩)⟩
      (fun h => absurd h (by decide)) ?_
    refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 212) (i := 2)
      (by decide) (by decide) (by decide) (by
        rf_norm [hsp2]
        decide) hmetaL (by omega) hdm2 ?_
    let proPtrBlk : List (Nat × Instr) := [
      (4, ⟨.XORI .x14 .x13 (.int64 32)⟩),
      (2, ⟨.ADDI .x10 .x2 (.int64 108)⟩),
      (2, ⟨.ADD .x10 .x10 .x14⟩)
    ]
    refine aluBlockPure_sound (block := proPtrBlk) hro2 (by decide) ?_
    rw [show blockBytes proPtrBlk = 8 by decide]
    refine pure_step_jal (sz := 2) (tgt := 0x0aa8) (rd := .x1) (imm := -884)
      (by decide) hro2 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    have hpow240 : 2 ^ (30 * (7 + 1)) < n256 := by decide
    have hdTake8 : d0Ws'.take 8 = d0Ws' := List.take_of_length_le (by omega)
    have heTake8 : eWs'.take 8 = eWs' := List.take_of_length_le (by omega)
    simp only [show (7 + 1) % 2 = 0 from rfl, ↓reduceIte, hdTake8] at hdN
    rw [heTake8] at heN
    have hdRng : -((n256 : Int)) < evalSigned32 d0Ws' ∧ evalSigned32 d0Ws' < (n256 : Int) := by
      rw [hdN]
      have := hvrBnd.1
      omega
    have heRng : -((n256 : Int)) < evalSigned32 eWs' ∧ evalSigned32 eWs' < (n256 : Int) := by
      rw [heN]
      have := hvrBnd.2
      omega
    refine eventually_bind (ct_promote_n_spec (bufPtr := 0x0f7c#32) (retPc := 0x0e1e#32)
      (bufWs := d0Ws')
      (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
        wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f9c#32 d1Ws' ⋆ wordsAt 0x0fbc#32 eWs' ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R)
      hd0' (by decide) (by decide) (by rf_norm)
      (by
        rf_norm [proPtrBlk, hsp2, hmeta2]
        decide) hdRng
      (fperm% [phaseAFrame] hdm2))
      fun stP1 hstP1 => ?_
    rcases stP1 with ⟨⟨dP1, pcP1⟩, trP1⟩
    rcases hstP1 with ⟨hpcP1, _, hspP1, ⟨d0Fin, hd0FinL, _, hd0FinMod, hdmP1⟩, hlkP1⟩
    dsimp only at hpcP1 hspP1 hd0FinMod hdmP1 hlkP1
    have hpcP1Eq : pcP1 = Int64.ofNat 0x0e1e :=
      hpcP1.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
    subst hpcP1Eq
    have hspP1' : dP1.regs.get .x2 = 0x0f10#32 := by
      rw [hspP1]
      rf_norm [proPtrBlk, hsp2]
    have hroP1 : RodataInv dP1.dmem :=
      ⟨wordsAt 0x0f7c#32 d0Fin ⋆ wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆
        wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f9c#32 d1Ws' ⋆
        wordsAt 0x0fbc#32 eWs' ⋆ wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R,
        fperm% [phaseAFrame] hdmP1⟩
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x10 .x2 (.int64 172)⟩)]) hroP1 (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x10 .x2 (.int64 172)⟩)] = 2 by decide]
    refine pure_step_jal (sz := 2) (tgt := 0x0aa8) (rd := .x1) (imm := -888)
      (by decide) hroP1 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_bind (ct_promote_n_spec (bufPtr := 0x0fbc#32) (retPc := 0x0e22#32)
      (bufWs := eWs')
      (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
        wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Fin ⋆ wordsAt 0x0f9c#32 d1Ws' ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R)
      he' (by decide) (by decide) (by rf_norm) (by
        rf_norm [hspP1']
        decide) heRng
      (fperm% [phaseAFrame] hdmP1)) fun stP2 hstP2 => ?_
    rcases stP2 with ⟨⟨dP2, pcP2⟩, trP2⟩
    rcases hstP2 with ⟨hpcP2, _, hspP2, ⟨eFin, heFinL, _, heFinMod, hdmP2⟩, hlkP2⟩
    dsimp only at hpcP2 hspP2 heFinMod hdmP2 hlkP2
    have hpcP2Eq : pcP2 = Int64.ofNat 0x0e22 :=
      hpcP2.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
    subst hpcP2Eq
    have hspP2' : dP2.regs.get .x2 = 0x0f10#32 := by
      rw [hspP2]
      rf_norm [hspP1']
    have hroP2 : RodataInv dP2.dmem :=
      ⟨wordsAt 0x0fbc#32 eFin ⋆ wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆
        wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Fin ⋆
        wordsAt 0x0f9c#32 d1Ws' ⋆ wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R,
        fperm% [phaseAFrame] hdmP2⟩
    refine pure_step_jal (sz := 2) (tgt := 0x0e36) (rd := .x0) (imm := 20)
      (by decide) hroP2 (by decide) (by decide) (by decide) (by decide) (by decide) (.done _ ?_)
    refine ⟨rfl, by rf_norm [hspP2'],
      ⟨d0Fin, d1Ws', eFin, hd0FinL, hd1', heFinL, fun _ h => by omega,
        fun _ => ⟨by simpa [hdN] using hd0FinMod, by simpa [heN] using heFinMod⟩,
        fperm% [phaseAFrame] hdmP2⟩, ?_⟩
    rw [hlkP2, hlkP1, htr2]
    dsimp only [phaseADeLeak, proPtrBlk, aluBlockLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · have hne8 : (BitVec.ofNat 32 (b + 1) != 8#32) = true := by
      rw [bne_iff_ne]
      intro h
      have hn := congrArg BitVec.toNat h
      simp at hn
      omega
    refine pure_step_branch (sz := 4) (op := .BNE .x15 .x14 (.int64 40))
      (taken := true) (tgt := 0x0e36) (by decide) hro2 (by decide) (by decide)
      ⟨.x15, .x14, Or.inr (Or.inl ⟨rfl, (by
        rf_norm [hmeta6]
        exact hne8.symm)⟩)⟩
      (fun _ => ⟨by decide, by decide, by decide⟩) (.done _ ?_)
    refine ⟨rfl, by rf_norm [hsp2],
      ⟨d0Ws', d1Ws', eWs', hd0', hd1', he',
        fun _ _ => ⟨hdN, heN, hvrBnd.1, hvrBnd.2⟩, fun h => by omega, hdm2⟩, ?_⟩
    rw [htr2]
    dsimp only [phaseADeLeak]
    simp only [hb0, hb7, hbEq7, ↓reduceIte,
      show (b != 7) = true from by simp [hbEq7], aluBlockLeak, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl

private theorem phaseA_batch_de_reduced {k b : Nat} {s30 : DivstepState}
    {d : MachineData 32} {tr trIn : LeakTrace 32}
    {stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hb8 : 8 ≤ b) (hd0L : d0Ws.length = 8) (hd1L : d1Ws.length = 8) (heL : eWs.length = 8)
    (hmetaL : metaWs.length = 8)
    (hsp : d.regs.get .x2 = 0x0f10#32)
    (hmeta2 : metaWs[2]'(by omega) = if b % 2 = 0 then 0#32 else 32#32)
    (hmeta3 : metaWs[3]'(by omega) = BitVec.ofInt 32 s30.mat.q)
    (hmeta4 : metaWs[4]'(by omega) = BitVec.ofInt 32 s30.mat.r)
    (h8 : d.regs.get .x8 = BitVec.ofInt 32 s30.mat.u)
    (h9 : d.regs.get .x9 = BitVec.ofInt 32 s30.mat.v)
    (h10 : d.regs.get .x10 = if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32)
    (h11 : d.regs.get .x11 = if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32)
    (h12 : d.regs.get .x12 = 0x0fbc#32)
    (hl1 : s30.mat.u.natAbs + s30.mat.v.natAbs ≤ 2 ^ 30 ∧
      s30.mat.q.natAbs + s30.mat.r.natAbs ≤ 2 ^ 30)
    (hvn : (divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)).2.2.2.v =
      s30.mat.u * (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.v +
      s30.mat.v * (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.r)
    (hrn : (divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)).2.2.2.r =
      s30.mat.q * (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.v +
      s30.mat.r * (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.r)
    (hdMod : (evalWords32 (if b % 2 = 0 then d0Ws else d1Ws) : Int) % (n256 : Int) =
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.v % (n256 : Int))
    (heMod : (evalWords32 eWs : Int) % (n256 : Int) =
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.r % (n256 : Int))
    (hmem : d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (htrIn : trIn = tr ++ [.fetch 0x0ddc#32 4, .branch true,
      .fetch 0x0de8#32 2, .fetch 0x0dea#32 4, .branch true]) :
    Eventually byteStepCTPure (PhaseADePost k b tr stk4 f0Ws f1Ws gWs metaWs pad1 R)
      ⟨⟨d, Int64.ofNat 0x0e24⟩, trIn⟩ := by
  have hb0 : b ≠ 0 := by omega
  have hb7 : ¬ b ≤ 7 := by omega
  have hro : RodataInv d.dmem :=
    ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆ R, fperm% [phaseAFrame] hmem⟩
  have huInt := bv32_ofInt_toInt_small (x := s30.mat.u) (by omega)
  have hvInt := bv32_ofInt_toInt_small (x := s30.mat.v) (by omega)
  have hqInt := bv32_ofInt_toInt_small (x := s30.mat.q) (by omega)
  have hrInt := bv32_ofInt_toInt_small (x := s30.mat.r) (by omega)
  have hModComb : ∀ (a c dVal eVal mv mr : Int),
      dVal % (n256 : Int) = mv % (n256 : Int) → eVal % (n256 : Int) = mr % (n256 : Int) →
      (a * dVal + c * eVal) % (n256 : Int) = (a * mv + c * mr) % (n256 : Int) :=
    fun a c dVal eVal mv mr hd he => by
      rw [Int.add_emod, Int.mul_emod a dVal, hd, ← Int.mul_emod a mv,
        Int.mul_emod c eVal, he, ← Int.mul_emod c mr, ← Int.add_emod]
  refine pure_step_jal (sz := 2) (tgt := 0x076c) (rd := .x1) (imm := -1720)
    (by decide) hro (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  have hSecondDe : ∀ (d1 : MachineData 32) (tr1 : LeakTrace 32) (d0Ws' d1Ws' : List (BitVec 32)),
      d0Ws'.length = 8 → d1Ws'.length = 8 →
      d1.regs.get .x2 = 0x0f10#32 →
      (if b % 2 = 0 then d0Ws' else d1Ws') = (if b % 2 = 0 then d0Ws else d1Ws) →
      (evalWords32 (if (b + 1) % 2 = 0 then d0Ws' else d1Ws') : Int) % (n256 : Int) =
        (divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)).2.2.2.v % (n256 : Int) →
      (d1.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs metaWs pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      tr1 = tr ++ [.fetch 0x0ddc#32 4, .branch true,
         .fetch 0x0de8#32 2, .fetch 0x0dea#32 4, .branch true,
         .fetch 0x0e24#32 2, .jump] ++
        sgUpdateDeNLeak (if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32)
          (if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32) 0x0fbc#32 0x0e26#32 →
      Eventually byteStepCTPure (PhaseADePost k b tr stk4 f0Ws f1Ws gWs metaWs pad1 R)
        ⟨⟨d1, Int64.ofNat 0x0e26⟩, tr1⟩ := by
    intro d1 tr1 d0Ws' d1Ws' hd0' hd1' hsp1 hdCurEq hdNMod hdm1 htr1
    have hro1 : RodataInv d1.dmem :=
      ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs metaWs pad1 ⋆ R, fperm% [phaseAFrame] hdm1⟩
    refine phaseA_lw_meta (rd := .x8) (rs1 := .x2) (imm := 216) (i := 3)
      (by decide) (by decide) (by decide) (by
        rw [hsp1]
        decide) hmetaL (by omega) hdm1 ?_
    refine phaseA_lw_meta (rd := .x9) (rs1 := .x2) (imm := 220) (i := 4)
      (by decide) (by decide) (by decide) (by
        rf_norm [hsp1]
        decide) hmetaL (by omega) hdm1 ?_
    refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 212) (i := 2)
      (by decide) (by decide) (by decide) (by
        rf_norm [hsp1]
        decide) hmetaL (by omega) hdm1 ?_
    let ePtrBlk : List (Nat × Instr) := [
      (2, ⟨.ADDI .x11 .x2 (.int64 108)⟩), (2, ⟨.ADD .x11 .x11 .x13⟩),
      (2, ⟨.ADDI .x10 .x2 (.int64 172)⟩), (2, ⟨.ADD .x12 .x0 .x10⟩)
    ]
    refine aluBlockPure_sound (block := ePtrBlk) hro1 (by decide) ?_
    rw [show blockBytes ePtrBlk = 8 by decide]
    refine pure_step_jal (sz := 2) (tgt := 0x076c) (rd := .x1) (imm := -1736)
      (by decide) hro1 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    let dCurWs := if b % 2 = 0 then d0Ws else d1Ws
    let dCurPtr : BitVec 32 := if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32
    have hdCurL : dCurWs.length = 8 := by
      by_cases h : b % 2 = 0 <;> simp [dCurWs, h, hd0L, hd1L]
    have hdmE : d1.dmem =⋆ deMem true 0x0fbc#32 dCurPtr 0x0fbc#32 eWs dCurWs eWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆
        (wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
         wordsAt 0x0f58#32 gWs ⋆
         wordsAt (if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32)
           (if b % 2 = 0 then d1Ws' else d0Ws') ⋆
         wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R) := by
      by_cases he : b % 2 = 0 <;> (
        simp only [deMem, dCurPtr, dCurWs, he, ↓reduceIte] at hdCurEq ⊢
        rw [← hdCurEq]
        exact fperm% [phaseAFrame] hdm1)
    refine eventually_bind (sg_update_de_n_spec (inplace := true) (outPtr := 0x0fbc#32)
      (dPtr := dCurPtr) (ePtr := 0x0fbc#32) (retPc := 0x0e36#32)
      (u := BitVec.ofInt 32 s30.mat.q) (v := BitVec.ofInt 32 s30.mat.r)
      (outWs := eWs) (dWs := dCurWs) (eWs := eWs)
      (fun _ => ⟨rfl, rfl⟩) heL hdCurL heL
      (by decide) (by
        dsimp only [dCurPtr]
        split <;> decide) (by decide) (by decide)
      (by rf_norm) (by
        rf_norm [ePtrBlk, hsp1]
        decide)
      (by
        rf_norm [ePtrBlk, dCurPtr, hsp1, hmeta2]
        split <;> decide)
      (by
        rf_norm [ePtrBlk, hsp1]
        decide)
      (by rf_norm [ePtrBlk, hmeta3])
      (by rf_norm [ePtrBlk, hmeta4])
      (by
        rw [hqInt, hrInt]
        exact hl1.2) hdmE) fun stE hstE => ?_
    rcases stE with ⟨⟨d2, pc2⟩, tr2⟩
    rcases hstE with ⟨hpc2, _, hsp2, _, _, ⟨eWs', he', _, hEvEMod, hdm2⟩, hlk2⟩
    dsimp only at hpc2 hsp2 hEvEMod hdm2 hlk2
    have hpc2Eq : pc2 = Int64.ofNat 0x0e36 :=
      hpc2.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
    subst hpc2Eq
    rw [hqInt, hrInt, hModComb _ _ _ _ _ _ hdMod heMod, ← hrn] at hEvEMod
    have hdm2F : d2.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs' metaWs pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
      by_cases he : b % 2 = 0 <;> (
        simp only [deMem, dCurPtr, dCurWs, he, ↓reduceIte] at hdCurEq hdm2 ⊢
        rw [← hdCurEq] at hdm2
        exact fperm% [phaseAFrame] hdm2)
    refine .done _ ⟨rfl, (by
      rw [hsp2]
      rf_norm [ePtrBlk, hsp1]),
      ⟨d0Ws', d1Ws', eWs', hd0', hd1', he', fun _ h => by omega,
        fun _ => ⟨hdNMod, hEvEMod⟩, hdm2F⟩, ?_⟩
    rw [hlk2, htr1]
    dsimp only [phaseADeLeak, ePtrBlk, aluBlockLeak]
    simp only [hb0, hb7, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  let dCurWs := if b % 2 = 0 then d0Ws else d1Ws
  let dOutWs := if b % 2 = 0 then d1Ws else d0Ws
  let dCurPtr : BitVec 32 := if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32
  let dOutPtr : BitVec 32 := if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32
  have hdCurL : dCurWs.length = 8 := by
    by_cases h : b % 2 = 0 <;> simp [dCurWs, h, hd0L, hd1L]
  have hdOutL : dOutWs.length = 8 := by
    by_cases h : b % 2 = 0 <;> simp [dOutWs, h, hd0L, hd1L]
  have hdm1In : d.dmem =⋆ deMem false dOutPtr dCurPtr 0x0fbc#32 dOutWs dCurWs eWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆
      (wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
       wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R) := by
    by_cases he : b % 2 = 0 <;> (
      simp only [deMem, dOutPtr, dCurPtr, dOutWs, dCurWs, he, Bool.false_eq_true, ↓reduceIte]
      exact fperm% [phaseAFrame] hmem)
  refine eventually_bind (sg_update_de_n_spec (inplace := false) (outPtr := dOutPtr)
    (dPtr := dCurPtr) (ePtr := 0x0fbc#32) (retPc := 0x0e26#32)
    (u := BitVec.ofInt 32 s30.mat.u) (v := BitVec.ofInt 32 s30.mat.v)
    (outWs := dOutWs) (dWs := dCurWs) (eWs := eWs)
    (fun h => absurd h (by decide)) hdOutL hdCurL heL
    (by
      dsimp only [dOutPtr]
      split <;> decide) (by
        dsimp only [dCurPtr]
        split <;> decide)
    (by decide) (by decide) (by rf_norm) (by rf_norm [h10, dOutPtr]) (by rf_norm [h11, dCurPtr])
    (by rf_norm [h12]) (by rf_norm [h8]) (by rf_norm [h9])
    (by
      rw [huInt, hvInt]
      exact hl1.1) hdm1In) fun st1 hst1 => ?_
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  rcases hst1 with ⟨hpc1, _, hsp1, _, _, ⟨dOut', hdOut', _, hEvDMod, hdm1⟩, hlk1⟩
  dsimp only at hpc1 hsp1 hEvDMod hdm1 hlk1
  have hpc1Eq : pc1 = Int64.ofNat 0x0e26 :=
    hpc1.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  subst hpc1Eq
  rw [huInt, hvInt, hModComb _ _ _ _ _ _ hdMod heMod, ← hvn] at hEvDMod
  by_cases he : b % 2 = 0
  · have hne1 : (b + 1) % 2 ≠ 0 := by omega
    simp only [deMem, dOutPtr, dCurPtr, dCurWs, he, Bool.false_eq_true,
      ↓reduceIte] at hdm1 hlk1
    exact hSecondDe d1 tr1 d0Ws dOut' hd0L hdOut' (by
      rw [hsp1]
      rf_norm [hsp])
      (by simp [he]) (by
        simp only [hne1, ↓reduceIte]
        exact hEvDMod)
      (fperm% [phaseAFrame] hdm1)
      (by
        rw [hlk1, htrIn]
        simp only [he, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append])
  · have he1 : (b + 1) % 2 = 0 := by omega
    simp only [deMem, dOutPtr, dCurPtr, dCurWs, he, Bool.false_eq_true,
      ↓reduceIte] at hdm1 hlk1
    exact hSecondDe d1 tr1 dOut' d1Ws hdOut' hd1L (by
      rw [hsp1]
      rf_norm [hsp])
      (by simp [he]) (by
        simp only [he1, ↓reduceIte]
        exact hEvDMod)
      (fperm% [phaseAFrame] hdm1)
      (by
        rw [hlk1, htrIn]
        simp only [he, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append])

private theorem phaseA_batch_de_step {k b : Nat} {m_b : Int}
    {d : MachineData 32} {tr : LeakTrace 32}
    {stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hb : b ≤ 18) (hk1 : 1 ≤ k) (hklt : k < n256)
    (_hstkL : stk4.length = 4) (_hf0L : f0Ws.length = 9) (_hf1L : f1Ws.length =
      9) (_hgL : gWs.length = 9)
    (hd0L : d0Ws.length = 8) (hd1L : d1Ws.length = 8) (heL : eWs.length = 8)
    (hmetaL : metaWs.length = 8) (_hpadL : pad1.length = 1)
    (hsp : d.regs.get .x2 = 0x0f10#32)
    (hm_b : -(2 * m_b + 1) = (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).1)
    (hmeta2 : metaWs[2]'(by omega) = if b % 2 = 0 then 0#32 else 32#32)
    (hmeta3 : metaWs[3]'(by omega) = BitVec.ofInt 32 (mDivstep2N 30 ⟨m_b,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.1,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.1, SwarMat.id⟩).mat.q)
    (hmeta4 : metaWs[4]'(by omega) = BitVec.ofInt 32 (mDivstep2N 30 ⟨m_b,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.1,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.1, SwarMat.id⟩).mat.r)
    (hmeta6 : metaWs[6]'(by omega) = BitVec.ofNat 32 (b + 1))
    (h8 : d.regs.get .x8 = BitVec.ofInt 32 (mDivstep2N 30 ⟨m_b,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.1,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.1, SwarMat.id⟩).mat.u)
    (h9 : d.regs.get .x9 = BitVec.ofInt 32 (mDivstep2N 30 ⟨m_b,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.1,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.1, SwarMat.id⟩).mat.v)
    (h10 : d.regs.get .x10 = if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32)
    (h11 : d.regs.get .x11 = if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32)
    (h12 : d.regs.get .x12 = 0x0fbc#32) (h14 : d.regs.get .x14 = 1#32)
    (h15 : d.regs.get .x15 = BitVec.ofNat 32 (b + 1))
    (hdeUnred : 1 ≤ b → b ≤ 7 →
      evalSigned32 ((if b % 2 = 0 then d0Ws else d1Ws).take b) =
        (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.v ∧
      evalSigned32 (eWs.take b) = (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.r ∧
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.v.natAbs ≤ 2 ^ (30 * b) ∧
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.r.natAbs ≤ 2 ^ (30 * b))
    (hdeRed : 8 ≤ b →
      (evalWords32 (if b % 2 = 0 then d0Ws else d1Ws) : Int) % (n256 : Int) =
        (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.v % (n256 : Int) ∧
      (evalWords32 eWs : Int) % (n256 : Int) =
        (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.2.r % (n256 : Int))
    (hmem : d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure (PhaseADePost k b tr stk4 f0Ws f1Ws gWs metaWs pad1 R)
      ⟨⟨d, Int64.ofNat 0x0ddc⟩, tr⟩ := by
  have hbr := batch_divstep_30_bridge b k hk1 hklt m_b hm_b
  rcases hiter : divstep2Iter (30 * b) 1 (n256 : Int) (k : Int) with ⟨d_b, f_b, g_b, mat_b⟩
  rcases hiterN : divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int) with ⟨d_n, f_n, g_n, mat_n⟩
  dsimp only at hbr
  rw [hiter, hiterN] at hbr
  rw [hiter] at hmeta3 hmeta4 h8 h9 hdeUnred hdeRed
  dsimp only at hbr hmeta3 hmeta4 h8 h9 hdeUnred hdeRed ⊢
  have hro : RodataInv d.dmem :=
    ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆ R, (by fperm [phaseAFrame] hmem)⟩
  obtain ⟨s30, hs30⟩ : ∃ s, s = mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩ := ⟨_, rfl⟩
  have hl1 := mDivstep2N_l1_bounds 30 m_b f_b g_b
  rw [← hs30] at hbr hmeta3 hmeta4 h8 h9 hl1
  dsimp only [SwarMat.l1Row1, SwarMat.l1Row2] at hl1
  have huInt := bv32_ofInt_toInt_small (x := s30.mat.u) (by omega)
  have hvInt := bv32_ofInt_toInt_small (x := s30.mat.v) (by omega)
  have hqInt := bv32_ofInt_toInt_small (x := s30.mat.q) (by omega)
  have hrInt := bv32_ofInt_toInt_small (x := s30.mat.r) (by omega)
  by_cases hb0 : b = 0
  · subst hb0
    unfold PhaseADePost
    rw [hiterN]
    simp only [phaseADeLeak, ↓reduceIte, show (0 : Nat) % 2 = 0 from rfl,
      show (0 + 1) % 2 ≠ 0 from by decide] at hmeta2 h10 h11 ⊢
    refine pure_step_branch (sz := 4) (op := .BNE .x15 .x14 (.int64 12))
      (taken := false) (tgt := 0x0de8) (by decide) hro (by decide) (by decide)
      ⟨.x15, .x14, Or.inr (Or.inl ⟨rfl, (by
        rw [h15, h14]
        decide)⟩)⟩
      (fun h => absurd h (by decide)) ?_
    refine pure_step_sw (sz := 2) (rs2 := .x9) (rs1 := .x10) (imm := 0)
      (base := 0x0f9c#32) (ws := d1Ws)
      (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
        wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 0) (by decide) (by decide) (by decide) (by
        rw [h10]
        decide) (by omega) (by omega)
      (by decide) (fperm% [phaseAFrame] hmem) fun dm1 hdm1 =>
      ⟨⟨wordsAt 0x0f9c#32 _ ⋆ wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆
        wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆
        wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R,
        (by fperm [phaseAFrame] hdm1)⟩, ?_⟩
    rw [h9] at hdm1
    have hro1 : RodataInv dm1 :=
      ⟨wordsAt 0x0f9c#32 _ ⋆ wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆
        wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆
        wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R,
        (by fperm [phaseAFrame] hdm1)⟩
    refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x2) (imm := 220)
      (base := 0x0fdc#32) (ws := metaWs)
      (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
        wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆
        wordsAt 0x0f9c#32 (d1Ws.set 0 (BitVec.ofInt 32 s30.mat.v)) ⋆ wordsAt 0x0fbc#32 eWs ⋆
        wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 4) (by decide) hro1 (by decide) (by decide) (by
        rw [hsp]
        decide) (by omega) (by omega)
      (by decide) ((by fperm [phaseAFrame] hdm1)) ?_
    refine pure_step_sw (sz := 2) (rs2 := .x14) (rs1 := .x2) (imm := 172)
      (base := 0x0fbc#32) (ws := eWs)
      (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
        wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆
        wordsAt 0x0f9c#32 (d1Ws.set 0 (BitVec.ofInt 32 s30.mat.v)) ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 0) (by decide) (by decide) (by decide) (by
        rf_norm [hsp]
        decide) (by omega) (by omega)
      (by decide) ((by fperm [phaseAFrame] hdm1)) fun dm2 hdm2 =>
      ⟨⟨wordsAt 0x0fbc#32 _ ⋆ wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆
        wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆
        wordsAt 0x0f9c#32 (d1Ws.set 0 (BitVec.ofInt 32 s30.mat.v)) ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R, (by fperm [phaseAFrame] hdm2)⟩, ?_⟩
    have hrReg : (d.regs.set .x14 (metaWs[4]'(by omega))).get .x14 = BitVec.ofInt 32 s30.mat.r := by
      rf_norm [hmeta4]
    rw [hrReg] at hdm2
    have hro2 : RodataInv dm2 :=
      ⟨wordsAt 0x0fbc#32 _ ⋆ wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆
        wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆
        wordsAt 0x0f9c#32 (d1Ws.set 0 (BitVec.ofInt 32 s30.mat.v)) ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R, (by fperm [phaseAFrame] hdm2)⟩
    refine pure_step_jal (sz := 2) (tgt := 0x0e36) (rd := .x0) (imm := 80)
      (by decide) hro2 (by decide) (by decide) (by decide) (by decide) (by decide) (.done _ ?_)
    have hmat0 : mat_b = DivstepMat.id := by
      simp [divstep2Iter] at hiter
      exact hiter.2.2.2.symm
    have hvn : mat_n.v = s30.mat.v := by
      have := hbr.2.2.2.2.2.1
      rw [hmat0] at this
      simp [DivstepMat.id] at this
      exact this.symm
    have hrn : mat_n.r = s30.mat.r := by
      have := hbr.2.2.2.2.2.2
      rw [hmat0] at this
      simp [DivstepMat.id] at this
      exact this.symm
    refine ⟨rfl, by rf_norm [hsp],
      ⟨d0Ws, d1Ws.set 0 (BitVec.ofInt 32 s30.mat.v), eWs.set 0 (BitVec.ofInt 32 s30.mat.r),
        hd0L, by simp [hd1L], by simp [heL], fun _ _ => ?_, fun h => by omega,
        fperm% [phaseAFrame] hdm2⟩, ?_⟩
    · have ht1 : ∀ ws : List (BitVec 32), ∀ w : BitVec 32, ws.length = 8 →
          evalSigned32 ((ws.set 0 w).take 1) = w.toInt := fun ws w hlen => by
        cases ws with | nil => simp at hlen | cons _ _ => simp [evalSigned32_singleton]
      rw [ht1 d1Ws _ hd1L, ht1 eWs _ heL, hvInt, hrInt, hvn, hrn]
      exact ⟨rfl, rfl, by omega, by omega⟩
    · simp only [List.append_assoc, List.cons_append, List.nil_append,
        show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
      rfl
  · -- `b ≥ 1`: branch at `0x0ddc` is taken -> `0x0de8`
    have hne1 : (BitVec.ofNat 32 (b + 1) != 1#32) = true := by
      rw [bne_iff_ne]
      intro h
      have hn := congrArg BitVec.toNat h
      simp at hn
      omega
    refine pure_step_branch (sz := 4) (op := .BNE .x15 .x14 (.int64 12))
      (taken := true) (tgt := 0x0de8) (by decide) hro (by decide) (by decide)
      ⟨.x15, .x14, Or.inr (Or.inl ⟨rfl, by rw [h15, h14, hne1]⟩)⟩
      (fun _ => ⟨by decide, by decide, by decide⟩) ?_
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x14 .x0 (.int64 8)⟩)]) hro (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x14 .x0 (.int64 8)⟩)] = 2 by decide]
    by_cases hb7 : b ≤ 7
    · -- Case 2: `1 ≤ b ≤ 7`: `ct_de_unred` × 2 + optional `ct_promote_n` × 2 at `b = 7`
      have hbltF : (8#32 : BitVec 32).slt (BitVec.ofNat 32 (b + 1)) = false := by
        rw [BitVec.slt, decide_eq_false_iff_not, show (8#32 : BitVec 32).toInt = 8 by decide,
          BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        split <;> omega
      refine pure_step_branch (sz := 4) (op := .BLT .x14 .x15 (.int64 58))
        (taken := false) (tgt := 0x0e24) (by decide) hro (by decide) (by decide)
        ⟨.x14, .x15, Or.inr (Or.inr (Or.inl ⟨rfl, (by
          rf_norm [h15]
          exact hbltF.symm)⟩))⟩
        (fun h => absurd h (by decide)) ?_
      refine aluBlockPure_sound (block := [(4, ⟨.ADDI .x6 .x15 (.int64 (-1))⟩)]) hro (by decide) ?_
      rw [show blockBytes [(4, ⟨.ADDI .x6 .x15 (.int64 (-1))⟩)] = 4 by decide]
      refine pure_step_jal (sz := 2) (tgt := 0x0a30) (rd := .x1) (imm := -962)
        (by decide) hro (by decide) (by decide) (by decide) (by decide) (by decide) ?_
      have ⟨hdEv, heEv, hdAbs, heAbs⟩ := hdeUnred (by omega) hb7
      have hbDec : BitVec.ofNat 32 (b + 1) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 b := by
        exact bv32_add_neg1_eq (by omega) (by omega)
      have hvrBnd := mat_vr_bound_step hl1.1 hl1.2 hdAbs heAbs
      rw [hbr.2.2.2.2.2.1, hbr.2.2.2.2.2.2] at hvrBnd
      have hSecondUnred : ∀ (d1 : MachineData 32) (tr1 : LeakTrace 32) (d0Ws' d1Ws' : List
        (BitVec 32)),
          d0Ws'.length = 8 → d1Ws'.length = 8 →
          d1.regs.get .x2 = 0x0f10#32 →
          (if b % 2 = 0 then d0Ws' else d1Ws') = (if b % 2 = 0 then d0Ws else d1Ws) →
          evalSigned32 ((if (b + 1) % 2 = 0 then d0Ws' else d1Ws').take (b + 1)) = mat_n.v →
          (d1.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs metaWs pad1 ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
          tr1 = tr ++ [.fetch 0x0ddc#32 4, .branch true,
             .fetch 0x0de8#32 2, .fetch 0x0dea#32 4, .branch false,
             .fetch 0x0dee#32 4, .fetch 0x0df2#32 2, .jump] ++
            ctDeUnredLeak (if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32)
              (if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32) 0x0fbc#32 b 0x0df4#32 →
          Eventually byteStepCTPure (PhaseADePost k b tr stk4 f0Ws f1Ws gWs metaWs pad1 R)
            ⟨⟨d1, Int64.ofNat 0x0df4⟩, tr1⟩ := by
        intro d1 tr1 d0Ws' d1Ws' hd0' hd1' hsp1 hdCurEq hdN hdm1 htr1
        have hro1 : RodataInv d1.dmem :=
          ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs metaWs pad1 ⋆ R,
            fperm% [phaseAFrame] hdm1⟩
        refine phaseA_lw_meta (rd := .x8) (rs1 := .x2) (imm := 216) (i := 3)
          (by decide) (by decide) (by decide) (by
            rw [hsp1]
            decide) hmetaL (by omega) hdm1 ?_
        refine phaseA_lw_meta (rd := .x9) (rs1 := .x2) (imm := 220) (i := 4)
          (by decide) (by decide) (by decide) (by
            rf_norm [hsp1]
            decide) hmetaL (by omega) hdm1 ?_
        refine phaseA_lw_meta (rd := .x15) (rs1 := .x2) (imm := 228) (i := 6)
          (by decide) (by decide) (by decide) (by
            rf_norm [hsp1]
            decide) hmetaL (by omega) hdm1 ?_
        refine aluBlockPure_sound (block := [(4, ⟨.ADDI .x6 .x15 (.int64 (-1))⟩)]) hro1 (by
          decide) ?_
        rw [show blockBytes [(4, ⟨.ADDI .x6 .x15 (.int64 (-1))⟩)] = 4 by decide]
        refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 212) (i := 2)
          (by decide) (by decide) (by decide) (by
            rf_norm [hsp1]
            decide) hmetaL (by omega) hdm1 ?_
        let ePtrBlk : List (Nat × Instr) := [
          (2, ⟨.ADDI .x11 .x2 (.int64 108)⟩), (2, ⟨.ADD .x11 .x11 .x13⟩),
          (2, ⟨.ADDI .x10 .x2 (.int64 172)⟩), (2, ⟨.ADD .x12 .x0 .x10⟩)
        ]
        refine aluBlockPure_sound (block := ePtrBlk) hro1 (by decide) ?_
        rw [show blockBytes ePtrBlk = 8 by decide]
        refine pure_step_jal (sz := 2) (tgt := 0x0a30) (rd := .x1) (imm := -984)
          (by decide) hro1 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
        let dCurWs := if b % 2 = 0 then d0Ws else d1Ws
        let dCurPtr : BitVec 32 := if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32
        have hdCurL : dCurWs.length = 8 := by
          dsimp only [dCurWs]
          split <;> assumption
        have hdmE : d1.dmem =⋆ deMem true 0x0fbc#32 dCurPtr 0x0fbc#32 eWs dCurWs eWs ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆
            (wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
             wordsAt 0x0f58#32 gWs ⋆
             wordsAt (if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32)
               (if b % 2 = 0 then d1Ws' else d0Ws') ⋆
             wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R) := by
          by_cases he : b % 2 = 0 <;> (
            simp only [deMem, dCurPtr, dCurWs, he, ↓reduceIte] at hdCurEq ⊢
            rw [← hdCurEq]
            exact fperm% [phaseAFrame] hdm1)
        refine eventually_bind (ct_de_unred_spec (inplace := true) (outPtr := 0x0fbc#32)
          (dPtr := dCurPtr) (ePtr := 0x0fbc#32) (retPc := 0x0e0a#32)
          (u := BitVec.ofInt 32 s30.mat.q) (v := BitVec.ofInt 32 s30.mat.r) (m := b)
          (outWs := eWs) (dWs := dCurWs) (eWs := eWs)
          (by omega) hb7 (fun _ => ⟨rfl, rfl⟩) heL hdCurL heL
          (by decide) (by
            dsimp only [dCurPtr]
            split <;> decide) (by decide) (by decide)
          (by rf_norm) (by
            rf_norm [ePtrBlk, hmeta6]
            exact hbDec)
          (by rf_norm [ePtrBlk, hmeta3])
          (by rf_norm [ePtrBlk, hmeta4])
          (by
            rf_norm [ePtrBlk, hsp1]
            decide)
          (by
            rf_norm [ePtrBlk, dCurPtr, hsp1, hmeta2]
            split <;> decide)
          (by
            rf_norm [ePtrBlk, hsp1]
            decide)
          (by
            rw [hqInt, hrInt]
            exact hl1.2) hdmE) fun stE hstE => ?_
        rcases stE with ⟨⟨d2, pc2⟩, tr2⟩
        rcases hstE with ⟨hpc2, _, hsp2, _, _, ⟨eWs', he', hEvE, hdm2⟩, hlk2⟩
        dsimp only at hpc2 hsp2 hEvE hdm2 hlk2
        have hpc2Eq : pc2 = Int64.ofNat 0x0e0a :=
          hpc2.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
        subst hpc2Eq
        rw [hqInt, hrInt, hdEv, heEv, hbr.2.2.2.2.2.2] at hEvE
        have hdm2F : d2.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws' d1Ws' eWs' metaWs pad1 ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
          by_cases he : b % 2 = 0 <;> (
            simp only [deMem, dCurPtr, dCurWs, he, ↓reduceIte] at hdCurEq hdm2 ⊢
            rw [← hdCurEq] at hdm2
            exact fperm% [phaseAFrame] hdm2)
        exact phaseA_batch_de_unred_post hb0 hb7 hd0' hd1' he' hmetaL
          (by
            rw [hsp2]
            rf_norm [ePtrBlk, hsp1]) hmeta2 hmeta6
          (by
            rw [hiterN]
            exact hdN) (by
              rw [hiterN]
              exact hEvE)
          (by
            rw [hiterN]
            exact hvrBnd) hdm2F
          (by
            rw [hlk2, htr1]
            dsimp only [ePtrBlk, aluBlockLeak]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            rfl)
      let dCurWs := if b % 2 = 0 then d0Ws else d1Ws
      let dOutWs := if b % 2 = 0 then d1Ws else d0Ws
      let dCurPtr : BitVec 32 := if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32
      let dOutPtr : BitVec 32 := if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32
      have hdCurL : dCurWs.length = 8 := by
        dsimp only [dCurWs]
        split <;> assumption
      have hdOutL : dOutWs.length = 8 := by
        dsimp only [dOutWs]
        split <;> assumption
      have hdm1In : d.dmem =⋆ deMem false dOutPtr dCurPtr 0x0fbc#32 dOutWs dCurWs eWs ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆
          (wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
           wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R) := by
        by_cases he : b % 2 = 0 <;> (
          simp only [deMem, dOutPtr, dCurPtr, dOutWs, dCurWs, he, Bool.false_eq_true, ↓reduceIte]
          exact fperm% [phaseAFrame] hmem)
      refine eventually_bind (ct_de_unred_spec (inplace := false) (outPtr := dOutPtr)
        (dPtr := dCurPtr) (ePtr := 0x0fbc#32) (retPc := 0x0df4#32)
        (u := BitVec.ofInt 32 s30.mat.u) (v := BitVec.ofInt 32 s30.mat.v) (m := b)
        (outWs := dOutWs) (dWs := dCurWs) (eWs := eWs)
        (by omega) hb7 (fun h => absurd h (by decide)) hdOutL hdCurL heL
        (by
          dsimp only [dOutPtr]
          split <;> decide) (by
            dsimp only [dCurPtr]
            split <;> decide)
        (by decide) (by decide) (by rf_norm) (by
          rf_norm [h15]
          exact hbDec)
        (by rf_norm [h8]) (by rf_norm [h9]) (by rf_norm [h10, dOutPtr])
        (by rf_norm [h11, dCurPtr]) (by rf_norm [h12]) (by
          rw [huInt, hvInt]
          exact hl1.1)
        hdm1In) fun st1 hst1 => ?_
      rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
      rcases hst1 with ⟨hpc1, _, hsp1, _, _, ⟨dOut', hdOut', hEvD, hdm1⟩, hlk1⟩
      dsimp only at hpc1 hsp1 hEvD hdm1 hlk1
      have hpc1Eq : pc1 = Int64.ofNat 0x0df4 :=
        hpc1.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
      subst hpc1Eq
      rw [huInt, hvInt, hdEv, heEv, hbr.2.2.2.2.2.1] at hEvD
      by_cases he : b % 2 = 0
      · have hne1 : (b + 1) % 2 ≠ 0 := by omega
        simp only [deMem, dOutPtr, dCurPtr, dCurWs, he, Bool.false_eq_true, ↓reduceIte]
          at hdm1 hlk1
        exact hSecondUnred d1 tr1 d0Ws dOut' hd0L hdOut' (by
          rw [hsp1]
          rf_norm [hsp])
          (by simp [he]) (by
            simp only [hne1, ↓reduceIte]
            exact hEvD)
          (fperm% [phaseAFrame] hdm1)
          (by
            rw [hlk1]
            simp only [he, ↓reduceIte, aluBlockLeak, List.append_assoc,
            List.cons_append, List.nil_append])
      · have he1 : (b + 1) % 2 = 0 := by omega
        simp only [deMem, dOutPtr, dCurPtr, dCurWs, he, Bool.false_eq_true, ↓reduceIte]
          at hdm1 hlk1
        exact hSecondUnred d1 tr1 dOut' d1Ws hdOut' hd1L (by
          rw [hsp1]
          rf_norm [hsp])
          (by simp [he]) (by
            simp only [he1, ↓reduceIte]
            exact hEvD)
          (fperm% [phaseAFrame] hdm1)
          (by
            rw [hlk1]
            simp only [he, ↓reduceIte, aluBlockLeak, List.append_assoc,
            List.cons_append, List.nil_append])
    · have hbltT : (8#32 : BitVec 32).slt (BitVec.ofNat 32 (b + 1)) = true := by
        rw [BitVec.slt, decide_eq_true_eq, show (8#32 : BitVec 32).toInt = 8 by decide,
          BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        split <;> omega
      refine pure_step_branch (sz := 4) (op := .BLT .x14 .x15 (.int64 58))
        (taken := true) (tgt := 0x0e24) (by decide) hro (by decide) (by decide)
        ⟨.x14, .x15, Or.inr (Or.inr (Or.inl ⟨rfl, (by
          rf_norm [h15]
          exact hbltT.symm)⟩))⟩
        (fun _ => ⟨by decide, by decide, by decide⟩) ?_
      have ⟨hdMod, heMod⟩ := hdeRed (by omega)
      exact phaseA_batch_de_reduced (by omega) hd0L hd1L heL hmetaL
        (by rf_norm [hsp]) hmeta2 hmeta3 hmeta4 (by rf_norm [h8]) (by rf_norm [h9])
        (by rf_norm [h10]) (by rf_norm [h11]) (by rf_norm [h12]) hl1
        (by
          rw [hiterN, hiter]
          exact hbr.2.2.2.2.2.1.symm)
        (by
          rw [hiterN, hiter]
          exact hbr.2.2.2.2.2.2.symm)
        (by
          rw [hiter]
          exact hdMod) (by
            rw [hiter]
            exact heMod) hmem
        (by
          simp only [aluBlockLeak, ↓reduceIte, List.append_assoc, List.cons_append,
            List.nil_append])

private theorem phaseA_batch_step {k b : Nat} {startCyc : BitVec 32}
    {d : MachineData 32} {tr : LeakTrace 32}
    {stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hb : b ≤ 18) (hk1 : 1 ≤ k) (hklt : k < n256)
    (hsp : d.regs.get .x2 = 0x0f10#32)
    (hinv : PhaseABatchInv k startCyc b stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1)
    (hmem : d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofNat 0x0d80 ∧
        st.ms.data.regs.get .x2 = 0x0f10#32 ∧
        (∃ stk4' f0Ws' f1Ws' gWs' d0Ws' d1Ws' eWs' meta',
          PhaseABatchInv k startCyc (b + 1) stk4' f0Ws' f1Ws' gWs' d0Ws' d1Ws' eWs' meta' pad1 ∧
          (st.ms.data.dmem =⋆ phaseAFrame stk4' f0Ws' f1Ws' gWs' d0Ws' d1Ws' eWs' meta' pad1 ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ phaseABatchLeak b)
      ⟨⟨d, Int64.ofNat 0x0d80⟩, tr⟩ := by
  have hinv0 := hinv
  rcases hinv with ⟨hstkL, hf0L, hf1L, hgL, hd0L, hd1L, heL, hmetaL, hpadL, hrest⟩
  rcases hiter : divstep2Iter (30 * b) 1 (n256 : Int) (k : Int) with ⟨d_b, f_b, g_b, mat_b⟩
  rw [hiter] at hrest
  rcases hrest with ⟨_, hmeta1, hmeta2, _, hmeta6, hmeta7, hfEv, hgEv, hdeU, hdeR⟩
  refine eventually_bind (phaseA_divsteps_header (by omega) hk1 hklt hsp hinv0 hmem) fun st1 hst1 =>
    ?_
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  dsimp only at hst1
  rw [hiter] at hst1
  dsimp only at hst1
  rcases hst1 with ⟨hpc1, hsp1, h13_1, ⟨m_b, stk4', hm_b, hstk', hu1, hv1, _, _, _, _, _, _, hdm1⟩,
    hlk1⟩
  have hbne19 : b ≠ 19 := by omega
  simp only [hbne19, ↓reduceIte] at hpc1
  subst hpc1
  obtain ⟨s30, hs30⟩ : ∃ s, s = mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩ := ⟨_, rfl⟩
  rw [← hs30] at hu1 hv1 hdm1
  let meta1 := (((metaWs.set 0 (BitVec.ofInt 32 s30.m)).set 3
    (BitVec.ofInt 32 s30.mat.q)).set 4 (BitVec.ofInt 32 s30.mat.r)).set 5 (BitVec.ofNat 32 (19 - b))
  have hm1L : meta1.length = 8 := by simp [meta1, hmetaL]
  refine eventually_bind (phaseA_batch_fg_step (k := k) (b := b) (_startCyc := startCyc) (m_b :=
    m_b)
    (metaWs := meta1) hb hk1 hklt hstk' hf0L hf1L hgL hd0L hd1L heL hm1L hpadL hsp1 h13_1
    (by
      rw [hiter]
      exact hm_b)
    (by
      dsimp only [meta1]
      simp only [List.getElem_set_ne (by decide : 5 ≠ 1),
      List.getElem_set_ne (by decide : 4 ≠ 1), List.getElem_set_ne (by decide : 3 ≠ 1),
      List.getElem_set_ne (by decide : 0 ≠ 1)]
      exact hmeta1)
    (by
      dsimp only [meta1]
      simp only [List.getElem_set_ne (by decide : 5 ≠ 2),
      List.getElem_set_ne (by decide : 4 ≠ 2), List.getElem_set_ne (by decide : 3 ≠ 2),
      List.getElem_set_ne (by decide : 0 ≠ 2)]
      exact hmeta2)
    (by
      rw [hiter]
      dsimp only [meta1]
      rw [← hs30]
      simp)
    (by
      rw [hiter]
      dsimp only [meta1]
      rw [← hs30]
      simp)
    (by
      dsimp only [meta1]
      simp only [List.getElem_set_ne (by decide : 5 ≠ 6),
      List.getElem_set_ne (by decide : 4 ≠ 6), List.getElem_set_ne (by decide : 3 ≠ 6),
      List.getElem_set_ne (by decide : 0 ≠ 6)]
      exact hmeta6)
    (by
      rw [hiter]
      dsimp only
      rw [← hs30]
      exact hu1)
    (by
      rw [hiter]
      dsimp only
      rw [← hs30]
      exact hv1)
    (by
      rw [hiter]
      exact hfEv) (by
        rw [hiter]
        exact hgEv) hdm1) fun st2 hst2 => ?_
  rcases st2 with ⟨⟨d2, pc2⟩, tr2⟩
  rcases hiterN : divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int) with ⟨d_n, f_n, g_n, mat_n⟩
  dsimp only at hst2
  rw [hiter, hiterN] at hst2
  dsimp only at hst2
  rw [← hs30] at hst2
  rcases hst2 with ⟨hpc2, hsp2, hu2, hv2, h10_2, h11_2, h12_2, h14_2, h15_2,
    ⟨stk4'', f0Ws', f1Ws', gWs', hstk'', hf0', hf1', hg', hfN, hgN, hdm2⟩, hlk2⟩
  subst hpc2
  let meta2 := meta1.set 6 (BitVec.ofNat 32 (b + 1))
  have hm2L : meta2.length = 8 := by simp [meta2, hm1L]
  refine eventually_bind (phaseA_batch_de_step (k := k) (b := b) (m_b := m_b)
    (metaWs := meta2) hb hk1 hklt hstk'' hf0' hf1' hg' hd0L hd1L heL hm2L hpadL hsp2
    (by
      rw [hiter]
      exact hm_b)
    (by
      dsimp only [meta2, meta1]
      simp [hmeta2])
    (by
      rw [hiter]
      dsimp only [meta2, meta1]
      rw [← hs30]
      simp)
    (by
      rw [hiter]
      dsimp only [meta2, meta1]
      rw [← hs30]
      simp)
    (by
      dsimp only [meta2]
      simp)
    (by
      rw [hiter]
      dsimp only
      rw [← hs30]
      exact hu2)
    (by
      rw [hiter]
      dsimp only
      rw [← hs30]
      exact hv2) h10_2 h11_2 h12_2 h14_2 h15_2
    (by
      rw [hiter]
      exact hdeU) (by
        rw [hiter]
        exact hdeR) hdm2) fun st3 hst3 => ?_
  rcases st3 with ⟨⟨d3, pc3⟩, tr3⟩
  dsimp only [PhaseADePost] at hst3
  rw [hiterN] at hst3
  dsimp only at hst3
  rcases hst3 with ⟨hpc3, hsp3, ⟨d0Ws', d1Ws', eWs', hd0', hd1', he', hdeU', hdeR', hdm3⟩, hlk3⟩
  subst hpc3
  refine phaseA_toggle_loop (b := b) hm2L hsp3
    (by
      dsimp only [meta2, meta1]
      simp [hmeta1])
    (by
      dsimp only [meta2, meta1]
      simp [hmeta2]) hdm3 fun d4 hsp4 hdm4 => .done _ ?_
  have hbr := batch_divstep_30_bridge b k hk1 hklt m_b (by
    rw [hiter]
    exact hm_b)
  have hbd := batch_bounds_at (b + 1) (by omega) k hk1 hklt
  dsimp only at hbr hbd
  rw [hiter, hiterN] at hbr
  rw [hiterN] at hbd
  dsimp only at hbr hbd
  rw [← hs30] at hbr
  let metaFin := (meta2.set 1 (if (b + 1) % 2 = 0 then 0#32 else 36#32)).set 2
    (if (b + 1) % 2 = 0 then 0#32 else 32#32)
  refine ⟨rfl, hsp4, ⟨stk4'', f0Ws', f1Ws', gWs', d0Ws', d1Ws', eWs', metaFin, ?_, hdm4⟩, ?_⟩
  · refine ⟨hstk'', hf0', hf1', hg', hd0', hd1', he', by simp [metaFin, hm2L], hpadL, ?_⟩
    rw [hiterN]
    refine ⟨⟨s30.m, hbr.1, by omega, by omega, (by
      dsimp only [metaFin, meta2, meta1]
      simp)⟩,
      by
        dsimp only [metaFin]
        simp,
      by
        dsimp only [metaFin]
        simp,
      by
        dsimp only [metaFin, meta2, meta1]
        simp [show 20 - (b + 1) = 19 - b by omega],
      by
        dsimp only [metaFin, meta2]
        simp,
      by
        dsimp only [metaFin, meta2, meta1]
        simp [hmeta7],
      hfN, hgN, hdeU', hdeR'⟩
  · rw [hlk3, hlk2, hlk1]
    dsimp only [phaseABatchLeak]
    simp only [List.append_assoc]

private theorem phaseA_last_batch {k : Nat} {startCyc : BitVec 32}
    {d : MachineData 32} {tr : LeakTrace 32}
    {stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hk1 : 1 ≤ k) (hklt : k < n256)
    (hsp : d.regs.get .x2 = 0x0f10#32)
    (hinv : PhaseABatchInv k startCyc 19 stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1)
    (hmem : d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofNat 0x0bdc ∧
        st.ms.data.regs.get .x1 = 0x0e82#32 ∧
        st.ms.data.regs.get .x2 = 0x0f10#32 ∧
        st.ms.data.regs.get .x10 = 0x0f7c#32 ∧
        st.ms.data.regs.get .x11 = 0x0fd0#32 ∧
        (∃ stk4' f0Ws' d0Fin meta',
          stk4'.length = 4 ∧ f0Ws'.length = 9 ∧ d0Fin.length = 8 ∧
          ∃ (_ : meta'.length = 8),
          meta'[7]'(by omega) = startCyc ∧
          evalWords32 d0Fin < n256 ∧
          (evalWords32 d0Fin * k) % n256 = 2 ^ 600 % n256 ∧
          (st.ms.data.dmem =⋆ phaseAFrame stk4' f0Ws' f1Ws gWs d0Fin d1Ws eWs meta' pad1 ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ phaseALastLeak)
      ⟨⟨d, Int64.ofNat 0x0d80⟩, tr⟩ := by
  have hinv0 := hinv
  rcases hinv with ⟨hstkL, hf0L, hf1L, hgL, hd0L, hd1L, heL, hmetaL, hpadL, hrest⟩
  rcases hiter : divstep2Iter (30 * 19) 1 (n256 : Int) (k : Int) with ⟨d19, f19, g19, mat19⟩
  rw [hiter] at hrest
  rcases hrest with ⟨_, hmeta1, hmeta2, _, _, hmeta7, hfEv, hgEv, _, hdeR⟩
  have ⟨hdMod, heMod⟩ := hdeR (by decide)
  simp only [show (19 : Nat) % 2 ≠ 0 from by decide, ↓reduceIte] at hmeta1 hmeta2 hfEv hdMod
  refine eventually_bind (phaseA_divsteps_header (by decide) hk1 hklt hsp hinv0 hmem) fun st1 hst1
    => ?_
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  dsimp only at hst1
  rw [hiter] at hst1
  dsimp only at hst1
  rcases hst1 with ⟨hpc1, hsp1, _, ⟨m19, stk4', hm19, hstk', hu1, hv1, huInt, hvInt, _, _, hl1u, _,
    hdm1⟩, hlk1⟩
  simp only [↓reduceIte] at hpc1
  subst hpc1
  obtain ⟨s30, hs30⟩ : ∃ s, s = mDivstep2N 30 ⟨m19, f19, g19, SwarMat.id⟩ := ⟨_, rfl⟩
  rw [← hs30] at hu1 hv1 huInt hvInt hl1u hdm1
  let meta1 := (((metaWs.set 0 (BitVec.ofInt 32 s30.m)).set 3
    (BitVec.ofInt 32 s30.mat.q)).set 4 (BitVec.ofInt 32 s30.mat.r)).set 5 0#32
  have hm1L : meta1.length = 8 := by simp [meta1, hmetaL]
  have hro1 : RodataInv d1.dmem :=
    ⟨phaseAFrame stk4' f0Ws f1Ws gWs d0Ws d1Ws eWs meta1 pad1 ⋆ R, (by fperm [phaseAFrame] hdm1)⟩
  let Rmeta1 : Mem 32 → Prop :=
    wordsAt 0x0f00#32 stk4' ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
    wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆
    wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R
  -- 1. `.Lsg_last` (`0x0e48..0x0e5e`): call `sg_update_fg` (`n = 2`) to get `f20 ∈ {+1, -1}`
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x2) (imm := 208)
    (base := 0x0fdc#32) (ws := meta1) (R := Rmeta1) (i := 1)
    (by decide) hro1 (by decide) (by decide) (by
      rw [hsp1]
      decide) (by omega) (by omega)
    (by decide) (fperm% [phaseAFrame, Rmeta1] hdm1) ?_
  let lastFgBlk : List (Nat × Instr) := [
    (4, ⟨.ADD .x11 .x2 .x13⟩),
    (4, ⟨.XORI .x14 .x13 (.int64 36)⟩),
    (4, ⟨.ADD .x10 .x2 .x14⟩),
    (2, ⟨.ADDI .x12 .x2 (.int64 72)⟩),
    (2, ⟨.ADDI .x6 .x0 (.int64 2)⟩)
  ]
  refine aluBlockPure_sound (block := lastFgBlk) hro1 (by decide) ?_
  rw [show blockBytes lastFgBlk = 16 by decide]
  refine pure_step_jal (sz := 4) (tgt := 0x03c0) (rd := .x1) (imm := -2714)
    (by decide) hro1 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  rcases hiter20 : divstep2Iter 600 1 (n256 : Int) (k : Int) with ⟨d20, f20, g20, mat20⟩
  have hbr := batch_divstep_30_bridge 19 k hk1 hklt m19 (by
    rw [hiter]
    exact hm19)
  have hconv := divstep2_600_converges_n256 k (by
    rw [Nat.mod_eq_of_lt hklt]
    omega)
  dsimp only at hbr
  rw [show 30 * (19 + 1) = 600 from rfl, hiter, hiter20] at hbr
  have hconv20 := hconv d20 f20 g20 mat20 ((Nat.mod_eq_of_lt hklt).symm ▸ hiter20)
  dsimp only at hbr hconv20
  rw [← hs30] at hbr
  have hf20Bnd : f20.natAbs < 2 ^ (32 * (2 + 1) - 1) := by
    rcases hconv20.1 with rfl | rfl <;> decide
  have hm1_1 : meta1[1]'(by omega) = 36#32 := by
    dsimp only [meta1]
    simp [hmeta1]
  have hm1_2 : meta1[2]'(by omega) = 32#32 := by
    dsimp only [meta1]
    simp [hmeta2]
  have hm1_7 : meta1[7]'(by omega) = startCyc := by
    dsimp only [meta1]
    simp [hmeta7]
  refine eventually_bind (sg_update_fg_spec (outPtr := 0x0f10#32) (fPtr := 0x0f34#32)
    (gPtr := 0x0f58#32) (retPc := 0x0e5e#32)
    (u := BitVec.ofInt 32 s30.mat.u) (v := BitVec.ofInt 32 s30.mat.v)
    (n := 2) (outWs := f0Ws) (fWs := f1Ws) (gWs := gWs)
    (R := wordsAt 0x0f00#32 stk4' ⋆ wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆
      wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0fdc#32 meta1 ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R)
    (by decide) (by decide) hf0L hf1L hgL
    (by decide) (by decide) (by decide) (by decide)
    (by
      rf_norm [lastFgBlk, hsp1, hm1_1]
      decide)
    (by
      rf_norm [lastFgBlk, hsp1, hm1_1]
      decide)
    (by
      rf_norm [lastFgBlk, hsp1]
      decide)
    (by rf_norm [lastFgBlk, hu1])
    (by rf_norm [lastFgBlk, hv1])
    (by
      rf_norm [lastFgBlk]
      decide)
    (by rf_norm)
    (by
      rw [huInt, hvInt]
      exact hl1u)
    (by
      rw [show phaseBBatchT1 (19 + 1) = 2 from rfl] at hfEv hgEv
      rw [huInt, hvInt, hfEv, hgEv]
      exact hbr.2.1)
    (by
      rw [show phaseBBatchT1 (19 + 1) = 2 from rfl] at hfEv hgEv
      rw [huInt, hvInt, hfEv, hgEv, hbr.2.2.2.1]
      exact hf20Bnd)
    (fperm% [phaseAFrame] hdm1)) fun st2 hst2 => ?_
  rcases st2 with ⟨⟨d2, pc2⟩, tr2⟩
  rcases hst2 with ⟨hpc2, f0Ws', hf0', hdm2, hEvF20, hf0Reg, hsp2, hu2, hv2, hlk2⟩
  dsimp only at hpc2 hdm2 hEvF20 hf0Reg hsp2 hu2 hv2 hlk2
  have hpc2Eq : pc2 = Int64.ofNat 0x0e5e := hpc2.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  subst hpc2Eq
  have hsp2' : d2.regs.get .x2 = 0x0f10#32 := by
    rw [hsp2]
    rf_norm [lastFgBlk, hsp1]
  rw [show phaseBBatchT1 (19 + 1) = 2 from rfl] at hfEv hgEv
  rw [huInt, hvInt, hfEv, hgEv, hbr.2.2.2.1] at hEvF20
  let f0 := d2.regs.get .x15
  have hf0Sign : (f20 = 1 ∧ f0.sshiftRight 31 = 0#32) ∨
      (f20 = -1 ∧ f0.sshiftRight 31 = 0xffffffff#32) := by
    have hsum := evalSigned32_take_succ f0Ws' (n := 2) (by omega)
    rw [hEvF20] at hsum
    have hlo := evalWords32_lt_pow (f0Ws'.take 2)
    rw [List.length_take_of_le (by omega)] at hlo
    rcases hconv20.1 with h1 | hm1
    · left
      refine ⟨h1, ?_⟩
      rw [h1] at hsum
      have ht0 : (f0Ws'[2]'(by omega)).toInt = 0 := by omega
      have hbv0 : f0Ws'[2]'(by omega) = 0#32 := BitVec.eq_of_toInt_eq ht0
      dsimp only [f0]
      rw [hf0Reg, hbv0]
      decide
    · right
      refine ⟨hm1, ?_⟩
      rw [hm1] at hsum
      have htm1 : (f0Ws'[2]'(by omega)).toInt = -1 := by omega
      have hbvm1 : f0Ws'[2]'(by omega) = 0xffffffff#32 := BitVec.eq_of_toInt_eq htm1
      dsimp only [f0]
      rw [hf0Reg, hbvm1]
      decide
  -- 2. Store `f0` at `metaWs[3]`, compute `d_cur = 0x0f9c`, `d_other = 0x0f7c`, store at
  -- `metaWs[5]`
  have hdm2F : d2.dmem =⋆ phaseAFrame stk4' f0Ws' f1Ws gWs d0Ws d1Ws eWs meta1 pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := fperm% [phaseAFrame] hdm2
  refine phaseA_sw_meta (rs2 := .x15) (rs1 := .x2) (imm := 216) (i := 3)
    (by decide) (by decide) (by decide) (by
      rw [hsp2']
      decide) hm1L (by omega) hdm2F
    fun dm2a hdm2a => ?_
  let meta2 := meta1.set 3 f0
  have hm2L : meta2.length = 8 := by simp [meta2, hm1L]
  have hro2a : RodataInv dm2a :=
    ⟨phaseAFrame stk4' f0Ws' f1Ws gWs d0Ws d1Ws eWs meta2 pad1 ⋆ R, fperm% [phaseAFrame] hdm2a⟩
  refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 212) (i := 2)
    (by decide) (by decide) (by decide) (by
      rw [hsp2']
      decide) hm2L (by omega) hdm2a ?_
  let lastDePre : List (Nat × Instr) := [
    (2, ⟨.ADDI .x11 .x2 (.int64 108)⟩), (2, ⟨.ADD .x11 .x11 .x13⟩),
    (4, ⟨.XORI .x14 .x13 (.int64 32)⟩), (2, ⟨.ADDI .x10 .x2 (.int64 108)⟩),
    (2, ⟨.ADD .x10 .x10 .x14⟩)
  ]
  refine aluBlockPure_sound (block := lastDePre) hro2a (by decide) ?_
  rw [show blockBytes lastDePre = 12 by decide]
  have hm2_2 : meta2[2]'(by omega) = 32#32 := by
    dsimp only [meta2]
    simp [hm1_2]
  have h10_d0 : (evalAluBlock (0x0e5e + 2 + 2) lastDePre (d2.regs.set .x13 (meta2[2]'(by
    omega)))).get .x10 =
      0x0f7c#32 := by
        rf_norm [lastDePre, hsp2', hm2_2]
        decide
  have h11_d1 : (evalAluBlock (0x0e5e + 2 + 2) lastDePre (d2.regs.set .x13 (meta2[2]'(by
    omega)))).get .x11 =
      0x0f9c#32 := by
        rf_norm [lastDePre, hsp2', hm2_2]
        decide
  refine phaseA_sw_meta (rs2 := .x10) (rs1 := .x2) (imm := 224) (i := 5)
    (by decide) (by decide) (by decide) (by
      rf_norm [lastDePre, hsp2']
      decide)
    hm2L (by omega) hdm2a fun dm2b hdm2b => ?_
  rw [h10_d0] at hdm2b
  let meta3 := meta2.set 5 0x0f7c#32
  have hm3L : meta3.length = 8 := by simp [meta3, hm2L]
  have hro2b : RodataInv dm2b :=
    ⟨phaseAFrame stk4' f0Ws' f1Ws gWs d0Ws d1Ws eWs meta3 pad1 ⋆ R, fperm% [phaseAFrame] hdm2b⟩
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x12 .x2 (.int64 172)⟩)]) hro2b (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x12 .x2 (.int64 172)⟩)] = 2 by decide]
  refine pure_step_jal (sz := 2) (tgt := 0x076c) (rd := .x1) (imm := -1798)
    (by decide) hro2b (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_bind (sg_update_de_n_spec (inplace := false) (outPtr := 0x0f7c#32)
    (dPtr := 0x0f9c#32) (ePtr := 0x0fbc#32) (retPc := 0x0e74#32)
    (u := BitVec.ofInt 32 s30.mat.u) (v := BitVec.ofInt 32 s30.mat.v)
    (outWs := d0Ws) (dWs := d1Ws) (eWs := eWs)
    (R := wordsAt 0x0f00#32 stk4' ⋆ wordsAt 0x0f10#32 f0Ws' ⋆ wordsAt 0x0f34#32 f1Ws ⋆
      wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0fdc#32 meta3 ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R)
    (fun h => absurd h (by decide)) hd0L hd1L heL
    (by decide) (by decide) (by decide) (by decide) (by rf_norm)
    (by rf_norm [h10_d0]) (by rf_norm [h11_d1])
    (by
      rf_norm [lastDePre, hsp2']
      decide)
    (by rf_norm [lastDePre, hu2])
    (by rf_norm [lastDePre, hv2])
    (by
      rw [huInt, hvInt]
      exact hl1u)
    (by
      simp only [deMem, Bool.false_eq_true, ↓reduceIte]
      exact fperm% [phaseAFrame] hdm2b))
    fun st3 hst3 => ?_
  rcases st3 with ⟨⟨d3, pc3⟩, tr3⟩
  rcases hst3 with ⟨hpc3, _, hsp3, _, _, ⟨d0Mid, hd0MidL, _, hd0MidMod, hdm3⟩, hlk3⟩
  dsimp only at hpc3 hsp3 hd0MidMod hdm3 hlk3
  have hpc3Eq : pc3 = Int64.ofNat 0x0e74 := hpc3.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  subst hpc3Eq
  have hsp3' : d3.regs.get .x2 = 0x0f10#32 := by
    rw [hsp3]
    rf_norm [lastDePre, hsp2']
  have hd0Mod20 : (evalWords32 d0Mid : Int) % (n256 : Int) = mat20.v % (n256 : Int) := by
    rw [huInt, hvInt] at hd0MidMod
    have hcomb : (s30.mat.u * (evalWords32 d1Ws : Int) + s30.mat.v * (evalWords32 eWs : Int)) %
      (n256 : Int) =
        (s30.mat.u * mat19.v + s30.mat.v * mat19.r) % (n256 : Int) := by
      rw [Int.add_emod, Int.mul_emod s30.mat.u, Int.mul_emod s30.mat.v, hdMod, heMod,
        ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]
    rw [hd0MidMod, hcomb, hbr.2.2.2.2.2.1]
  have hid : (f20 * mat20.v * (k : Int)) % (n256 : Int) =
    ((2 ^ 600 : Nat) : Int) % (n256 : Int) := by
    have h0 := divstep2_600_mod_identity n256_odd (e0 := 1) (target := 2 ^ safeGcdSteps600)
      (congrArg (· % n256) (Nat.mul_one _)) hiter20 hconv20.1
    have hS : safeGcdSteps600 = 600 := rfl
    rw [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, hS] at h0
    exact h0
  have hnzMid : evalWords32 d0Mid % n256 ≠ 0 := by
    intro h0
    have h0I : (evalWords32 d0Mid : Int) % (n256 : Int) = 0 := by exact_mod_cast h0
    rw [h0I] at hd0Mod20
    have hm0 : (f20 * mat20.v * (k : Int)) % (n256 : Int) = 0 := by
      rw [Int.mul_emod (f20 * mat20.v), Int.mul_emod f20 mat20.v, ← hd0Mod20,
        Int.mul_zero, Int.zero_emod, Int.zero_mul, Int.zero_emod]
    rw [hm0] at hid
    have hcop : Nat.Coprime (2 ^ 600) n256 := (by decide : Nat.Coprime 2 n256).pow_left 600
    have hneNat : 2 ^ 600 % n256 ≠ 0 := fun hdvd => by
      have h1 : n256 ∣ 2 ^ 600 := Nat.dvd_of_mod_eq_zero hdvd
      have h2 := Nat.dvd_gcd h1 (Nat.dvd_refl n256)
      rw [hcop.gcd_eq_one] at h2
      exact absurd (Nat.le_of_dvd (by decide) h2) (by decide)
    have hne : ((2 ^ 600 : Nat) : Int) % (n256 : Int) ≠ 0 := fun heq => by
      rw [← Int.natCast_emod] at heq
      exact hneNat (Int.ofNat.inj heq)
    exact hne hid.symm
  -- 3. `0x0e74..0x0e7a`: call `sg_finalize_n(0x0f7c, f0, 0x0f10)` using `f0Ws'.take 8`
  have hdm3' : d3.dmem =⋆ wordsAt 0x0fdc#32 meta3 ⋆ wordsAt 0x0f00#32 stk4' ⋆
      wordsAt 0x0f10#32 (f0Ws'.take 8) ⋆ wordsAt 0x0f30#32 (f0Ws'.drop 8) ⋆
      wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Mid ⋆
      wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
    simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hdm3
    have hsplit : wordsAt 0x0f10#32 f0Ws' =
        wordsAt 0x0f10#32 (f0Ws'.take 8) ⋆ wordsAt 0x0f30#32 (f0Ws'.drop 8) := by
      have h := wordsAt_append 0x0f10#32 (f0Ws'.take 8) (f0Ws'.drop 8) (by simp [hf0'])
      rw [List.take_append_drop, List.length_take_of_le (by omega)] at h
      simpa only [show 0x0f10#32 + BitVec.ofNat 32 (4 * 8) = 0x0f30#32 by decide] using h
    rw [hsplit] at hdm3
    fperm [phaseAFrame] hdm3
  have hro3 : RodataInv d3.dmem :=
    ⟨wordsAt 0x0fdc#32 meta3 ⋆ wordsAt 0x0f00#32 stk4' ⋆ wordsAt 0x0f10#32 (f0Ws'.take 8) ⋆
      wordsAt 0x0f30#32 (f0Ws'.drop 8) ⋆ wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆
      wordsAt 0x0f7c#32 d0Mid ⋆ wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆
      wordsAt 0x0ffc#32 pad1 ⋆ R, (by fperm [phaseAFrame] hdm3')⟩
  let Rmeta3 : Mem 32 → Prop :=
    wordsAt 0x0f00#32 stk4' ⋆ wordsAt 0x0f10#32 (f0Ws'.take 8) ⋆ wordsAt 0x0f30#32 (f0Ws'.drop 8) ⋆
    wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Mid ⋆
    wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆
    wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R
  refine pure_step_lw (sz := 2) (rd := .x10) (rs1 := .x2) (imm := 224)
    (base := 0x0fdc#32) (ws := meta3) (R := Rmeta3) (i := 5)
    (by decide) hro3 (by decide) (by decide) (by
      rw [hsp3']
      decide) (by omega) (by omega)
    (by decide) (by
      dsimp only [Rmeta3]
      fperm [phaseAFrame] hdm3') ?_
  refine pure_step_lw (sz := 2) (rd := .x11) (rs1 := .x2) (imm := 216)
    (base := 0x0fdc#32) (ws := meta3) (R := Rmeta3) (i := 3)
    (by decide) hro3 (by decide) (by decide) (by
      rf_norm [hsp3']
      decide) (by omega) (by omega)
    (by decide) (by
      dsimp only [Rmeta3]
      fperm [phaseAFrame] hdm3') ?_
  refine aluBlockPure_sound (block := [(2, ⟨.ADD .x12 .x0 .x2⟩)]) hro3 (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADD .x12 .x0 .x2⟩)] = 2 by decide]
  refine pure_step_jal (sz := 2) (tgt := 0x095c) (rd := .x1) (imm := -1310)
    (by decide) hro3 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  have hm3_5 : meta3[5]'(by omega) = 0x0f7c#32 := by
    dsimp only [meta3]
    simp
  have hm3_3 : meta3[3]'(by omega) = f0 := by
    dsimp only [meta3, meta2]
    simp
  have hm3_7 : meta3[7]'(by omega) = startCyc := by
    dsimp only [meta3, meta2]
    simp [hm1_7]
  refine eventually_bind (sg_finalize_n_spec (outPtr := 0x0f7c#32) (tmpPtr := 0x0f10#32)
    (retPc := 0x0e7c#32) (f0 := f0) (f20 := f20)
    (outWs := d0Mid) (tmpWs := f0Ws'.take 8)
    (R := wordsAt 0x0f00#32 stk4' ⋆ wordsAt 0x0f30#32 (f0Ws'.drop 8) ⋆ wordsAt 0x0f34#32 f1Ws ⋆
      wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆
      wordsAt 0x0fdc#32 meta3 ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R)
    hd0MidL (by simp [hf0']) (by decide) (by decide) (by decide)
    (by rf_norm) (by rf_norm [hm3_5]) (by rf_norm [hm3_3])
    (by
      rf_norm [BitVec.zero_add]
      exact hsp3')
    hf0Sign hnzMid ((by fperm [phaseAFrame] hdm3'))) fun st4 hst4 => ?_
  rcases st4 with ⟨⟨d4, pc4⟩, tr4⟩
  rcases hst4 with ⟨hpc4, _, hsp4, ⟨d0Fin, tmpFin, hd0FinL, htmpFinL, hd0FinLt, hd0FinMod, hdm4⟩,
    hlk4⟩
  dsimp only at hpc4 hsp4 hd0FinLt hd0FinMod hdm4 hlk4
  have hpc4Eq : pc4 = Int64.ofNat 0x0e7c := hpc4.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  subst hpc4Eq
  have hsp4' : d4.regs.get .x2 = 0x0f10#32 := by
    rw [hsp4]
    rf_norm [hsp3']
  let f0Ws'' := tmpFin ++ f0Ws'.drop 8
  have hf0''L : f0Ws''.length = 9 := by simp [f0Ws'', htmpFinL, hf0']
  have hdm4' : d4.dmem =⋆ phaseAFrame stk4' f0Ws'' f1Ws gWs d0Fin d1Ws eWs meta3 pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
    have hjoin : wordsAt 0x0f10#32 f0Ws'' =
        wordsAt 0x0f10#32 tmpFin ⋆ wordsAt 0x0f30#32 (f0Ws'.drop 8) := by
      have h := wordsAt_append 0x0f10#32 tmpFin (f0Ws'.drop 8) (by simp [htmpFinL, hf0'])
      rw [htmpFinL] at h
      simpa only [show 0x0f10#32 + BitVec.ofNat 32 (4 * 8) = 0x0f30#32 by decide] using h
    dsimp only [phaseAFrame]
    rw [hjoin]
    fperm [phaseAFrame] hdm4
  -- 4. `0x0e7c..0x0e80`: load `a0 = 0x0f7c`, `a1 = 0x0fd0`, `jal x1, 0x0bdc`
  have hro4 : RodataInv d4.dmem :=
    ⟨phaseAFrame stk4' f0Ws'' f1Ws gWs d0Fin d1Ws eWs meta3 pad1 ⋆ R, fperm% [phaseAFrame] hdm4'⟩
  refine phaseA_lw_meta (rd := .x10) (rs1 := .x2) (imm := 224) (i := 5)
    (by decide) (by decide) (by decide) (by
      rw [hsp4']
      decide) hm3L (by omega) hdm4' ?_
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x11 .x2 (.int64 192)⟩)]) hro4 (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x11 .x2 (.int64 192)⟩)] = 2 by decide]
  refine pure_step_jal (sz := 2) (tgt := 0x0bdc) (rd := .x1) (imm := -676)
    (by decide) hro4 (by decide) (by decide) (by decide) (by decide) (by decide) (.done _ ?_)
  have hdkMod : (evalWords32 d0Fin * k) % n256 = 2 ^ 600 % n256 := by
    have hI : ((evalWords32 d0Fin : Int) * (k : Int)) % (n256 : Int) =
        ((2 ^ 600 : Nat) : Int) % (n256 : Int) := by
      rw [Int.mul_emod, hd0FinMod, Int.mul_emod f20, hd0Mod20, ← Int.mul_emod f20, ← Int.mul_emod]
      exact hid
    rw [← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod] at hI
    exact Int.ofNat.inj hI
  refine ⟨rfl, by rf_norm, by rf_norm [hsp4'], by rf_norm [hm3_5],
    by
      rf_norm [hsp4']
      decide,
    ⟨stk4', f0Ws'', d0Fin, meta3, hstk', hf0''L, hd0FinL, hm3L, hm3_7, hd0FinLt, hdkMod, hdm4'⟩, ?_⟩
  rw [hlk4, hlk3, hlk2, hlk1]
  dsimp only [phaseALastLeak, phaseAHeadLeak]
  simp only [show (19 : Nat) % 2 ≠ 0 from by decide, ↓reduceIte, aluBlockLeak,
    List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem phaseA_loop_run {k : Nat} {startCyc : BitVec 32} {R : Mem 32 → Prop}
    (hk1 : 1 ≤ k) (hklt : k < n256) :
    ∀ (rem b : Nat) (d : MachineData 32) (tr : LeakTrace 32)
      (stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)),
      b + rem = 19 →
      d.regs.get .x2 = 0x0f10#32 →
      PhaseABatchInv k startCyc b stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 →
      (d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure
        (fun st =>
          st.ms.pc = Int64.ofNat 0x0bdc ∧
          st.ms.data.regs.get .x1 = 0x0e82#32 ∧
          st.ms.data.regs.get .x2 = 0x0f10#32 ∧
          st.ms.data.regs.get .x10 = 0x0f7c#32 ∧
          st.ms.data.regs.get .x11 = 0x0fd0#32 ∧
          (∃ stk4' f0Ws' f1Ws' gWs' d0Fin d1Ws' eWs' meta',
            stk4'.length = 4 ∧ f0Ws'.length = 9 ∧ f1Ws'.length = 9 ∧ gWs'.length = 9 ∧
            d0Fin.length = 8 ∧ d1Ws'.length = 8 ∧ eWs'.length = 8 ∧
            ∃ (_ : meta'.length = 8),
            meta'[7]'(by omega) = startCyc ∧
            evalWords32 d0Fin < n256 ∧
            (evalWords32 d0Fin * k) % n256 = 2 ^ 600 % n256 ∧
            (st.ms.data.dmem =⋆ phaseAFrame stk4' f0Ws' f1Ws' gWs' d0Fin d1Ws' eWs' meta' pad1 ⋆
              wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
          st.leak = tr ++ phaseALoopLeak rem)
        ⟨⟨d, Int64.ofNat 0x0d80⟩, tr⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro b d tr stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 hbr hsp hinv hmem
    have hb19 : b = 19 := by omega
    subst hb19
    have ⟨_, _, hf1L, hgL, _, hd1L, heL, _, _, _⟩ := hinv
    refine eventually_mono (phaseA_last_batch hk1 hklt hsp hinv hmem) fun st hst => ?_
    rcases hst with ⟨hpc, h1, h2, h10, h11,
      ⟨stk4', f0Ws', d0Fin, meta', hstk', hf0', hd0', hm', hm7, hlt, hmod, hdm'⟩, hlk⟩
    exact ⟨hpc, h1, h2, h10, h11,
      ⟨stk4', f0Ws', f1Ws, gWs, d0Fin, d1Ws, eWs, meta',
        hstk', hf0', hf1L, hgL, hd0', hd1L, heL, hm', hm7, hlt, hmod, hdm'⟩, hlk⟩
  | succ r ih =>
    intro b d tr stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 hbr hsp hinv hmem
    refine eventually_bind (phaseA_batch_step (by omega) hk1 hklt hsp hinv hmem) fun st1 hst1 => ?_
    rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
    rcases hst1 with ⟨hpc1, hsp1, ⟨stk4', f0Ws', f1Ws', gWs', d0Ws', d1Ws', eWs', meta',
      hinv1, hdm1⟩, hlk1⟩
    subst hpc1
    refine eventually_mono (ih (b + 1) d1 tr1 stk4' f0Ws' f1Ws' gWs' d0Ws' d1Ws' eWs' meta' pad1
      (by omega) hsp1 hinv1 hdm1) fun st hst => ?_
    rcases hst with ⟨hpc, h1, h2, h10, h11, hEx, hlk⟩
    dsimp only at hlk1
    refine ⟨hpc, h1, h2, h10, h11, hEx, ?_⟩
    rw [hlk, hlk1, phaseALoopLeak, show 19 - (r + 1) = b by omega, List.append_assoc]

/-- Exact CT machine-code spec for the entire SafeGCD driver (`0x0d70..0x0e80`) in `main`:
initializes `metaWs`, executes 20 shrinking-limb divstep batches (600 divsteps total), finalizes
`d_final < n256` with `(d_final * k) % n256 = 2^600 % n256`, preserves `startCyc` at `metaWs[7]`
(`0x0ff8`), and calls `mul_inv2_88_n` at `0x0bdc` with `x1 = 0x0e82#32`, `x10 = 0x0f7c#32`,
`x11 = 0x0fd0#32`, with secret-independent CT leak trace `phaseADriverLeak`. -/
theorem phaseA_driver_spec {d : MachineData 32} {tr : LeakTrace 32}
    {startCyc : BitVec 32} {kWs stk4 f1Ws d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hkL : kWs.length = 8) (hk1 : 1 ≤ evalWords32 kWs) (hklt : evalWords32 kWs < n256)
    (hstkL : stk4.length = 4) (hf1L : f1Ws.length = 9)
    (hd0L : d0Ws.length = 8) (hd1L : d1Ws.length = 8) (heL : eWs.length = 8)
    (hmetaL : metaWs.length = 8) (hpadL : pad1.length = 1)
    (hsp : d.regs.get .x2 = 0x0f10#32) (h13 : d.regs.get .x13 = startCyc)
    (hmem : d.dmem =⋆ phaseAFrame stk4 (phaseBNWords ++ [0#32]) f1Ws (kWs ++ [0#32])
      d0Ws d1Ws eWs metaWs pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofNat 0x0bdc ∧
        st.ms.data.regs.get .x1 = 0x0e82#32 ∧
        st.ms.data.regs.get .x2 = 0x0f10#32 ∧
        st.ms.data.regs.get .x10 = 0x0f7c#32 ∧
        st.ms.data.regs.get .x11 = 0x0fd0#32 ∧
        (∃ stk4' f0Ws' f1Ws' gWs' d0Fin d1Ws' eWs' meta',
          stk4'.length = 4 ∧ f0Ws'.length = 9 ∧ f1Ws'.length = 9 ∧ gWs'.length = 9 ∧
          d0Fin.length = 8 ∧ d1Ws'.length = 8 ∧ eWs'.length = 8 ∧
          ∃ (_ : meta'.length = 8),
          meta'[7]'(by omega) = startCyc ∧
          evalWords32 d0Fin < n256 ∧
          (evalWords32 d0Fin * evalWords32 kWs) % n256 = 2 ^ 600 % n256 ∧
          (st.ms.data.dmem =⋆ phaseAFrame stk4' f0Ws' f1Ws' gWs' d0Fin d1Ws' eWs' meta' pad1 ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ phaseADriverLeak)
      ⟨⟨d, Int64.ofNat 0x0d70⟩, tr⟩ := by
  rcases d with ⟨regs, dmem, csrs⟩
  dsimp only at hsp h13 hmem ⊢
  let f0Init := phaseBNWords ++ [0#32]
  let gInit := kWs ++ [0#32]
  have hf0L : f0Init.length = 9 := by decide
  have hgL : gInit.length = 9 := by simp [gInit, hkL]
  refine phaseA_sw_meta (rs2 := .x13) (rs1 := .x2) (imm := 232) (i := 7)
    (by decide) (by decide) (by decide) (by
      rw [hsp]
      decide) hmetaL (by omega) hmem
    fun dm1 hdm1 => ?_
  rw [h13] at hdm1
  let m1 := metaWs.set 7 startCyc
  have hro1 : RodataInv dm1 :=
    ⟨phaseAFrame stk4 f0Init f1Ws gInit d0Ws d1Ws eWs m1 pad1 ⋆ R, fperm% [phaseAFrame] hdm1⟩
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x13 .x0 (.int64 (-1))⟩)]) hro1 (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x13 .x0 (.int64 (-1))⟩)] = 2 by decide]
  refine phaseA_sw_meta (rs2 := .x13) (rs1 := .x2) (imm := 204) (i := 0)
    (by decide) (by decide) (by decide) (by
      rf_norm [hsp]
      decide) (by simp [hmetaL])
    (by omega) hdm1 fun dm2 hdm2 => ?_
  let m2 := m1.set 0 (BitVec.ofInt 32 (-1))
  have hm2eq : (evalAluBlock (0x0d70 + 2) [(2, ⟨.ADDI .x13 .x0 (.int64 (-1))⟩)] regs).get .x13 =
      BitVec.ofInt 32 (-1) := by
        rf_norm
        decide
  rw [hm2eq] at hdm2
  refine phaseA_sw_meta (rs2 := .x0) (rs1 := .x2) (imm := 208) (i := 1)
    (by decide) (by decide) (by decide) (by
      rf_norm [hsp]
      decide) (by simp [hmetaL])
    (by omega) hdm2 fun dm3 hdm3 => ?_
  have hx0_1 : (evalAluBlock (0x0d70 + 2) [(2, ⟨.ADDI .x13 .x0 (.int64 (-1))⟩)] regs).get .x0 =
      0#32 := by rf_norm
  rw [hx0_1] at hdm3
  let m3 := m2.set 1 0#32
  refine phaseA_sw_meta (rs2 := .x0) (rs1 := .x2) (imm := 212) (i := 2)
    (by decide) (by decide) (by decide) (by
      rf_norm [hsp]
      decide) (by simp [hmetaL])
    (by omega) hdm3 fun dm4 hdm4 => ?_
  rw [hx0_1] at hdm4
  let m4 := m3.set 2 0#32
  have hro4 : RodataInv dm4 :=
    ⟨phaseAFrame stk4 f0Init f1Ws gInit d0Ws d1Ws eWs m4 pad1 ⋆ R, fperm% [phaseAFrame] hdm4⟩
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x13 .x0 (.int64 20)⟩)]) hro4 (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x13 .x0 (.int64 20)⟩)] = 2 by decide]
  refine phaseA_sw_meta (rs2 := .x13) (rs1 := .x2) (imm := 224) (i := 5)
    (by decide) (by decide) (by decide) (by
      rf_norm [hsp]
      decide)
    (by simp [hmetaL]) (by omega) hdm4 fun dm5 hdm5 => ?_
  have h20eq : ∀ rf, (evalAluBlock (0x0d70 + 2 + 2 + 2 + 2 + 2)
      [(2, ⟨.ADDI .x13 .x0 (.int64 20)⟩)] rf).get .x13 = 20#32 := fun _ => by
        rf_norm
        decide
  rw [h20eq] at hdm5
  let m5 := m4.set 5 20#32
  refine phaseA_sw_meta (rs2 := .x0) (rs1 := .x2) (imm := 228) (i := 6)
    (by decide) (by decide) (by decide) (by
      rf_norm [hsp]
      decide)
    (by simp [hmetaL]) (by omega) hdm5 fun dm6 hdm6 => ?_
  have hx0_2 : ∀ rf, (evalAluBlock (0x0d70 + 2 + 2 + 2 + 2 + 2)
      [(2, ⟨.ADDI .x13 .x0 (.int64 20)⟩)] rf).get .x0 = 0#32 := fun _ => by rf_norm
  rw [hx0_2] at hdm6
  let m6 := m5.set 6 0#32
  have hinv0 : PhaseABatchInv (evalWords32 kWs) startCyc 0
      stk4 f0Init f1Ws gInit d0Ws d1Ws eWs m6 pad1 := by
    refine ⟨hstkL, hf0L, hf1L, hgL, hd0L, hd1L, heL, by simp [m6, m5, m4, m3, m2, m1, hmetaL],
      hpadL, ?_⟩
    simp only [Nat.mul_zero, divstep2Iter, phaseBBatchT1, Nat.zero_mod, ↓reduceIte,
      Nat.sub_zero, show (20 - 1 : Nat) / 2 + 3 = 12 from rfl, show min 8 12 = 8 from rfl]
    refine ⟨⟨-1, by decide, by decide, by decide, (by
      dsimp only [m6, m5, m4, m3, m2, m1]
      simp)⟩,
      by
        dsimp only [m6, m5, m4, m3, m2, m1]
        simp,
      by
        dsimp only [m6, m5, m4, m3, m2, m1]
        simp,
      by
        dsimp only [m6, m5, m4, m3, m2, m1]
        simp,
      by
        dsimp only [m6, m5, m4, m3, m2, m1]
        simp,
      by
        dsimp only [m6, m5, m4, m3, m2, m1]
        simp,
      ?_, ?_, fun h _ => by omega, fun h => by omega⟩
    · have h := evalSigned32_take_succ f0Init (n := 8) (by decide)
      rw [List.take_of_length_le (by decide : f0Init.length ≤ 9)] at h
      have htk : f0Init.take 8 = phaseBNWords := by decide
      have hl8 : f0Init[8]'(by decide) = 0#32 := by decide
      rw [show (if 20 - (0 + 1) = 0 then 2 else 8) + 1 = 9 from rfl,
        List.take_of_length_le (by decide : f0Init.length ≤ 9),
        h, htk, hl8, show (0#32 : BitVec 32).toInt = 0 by decide, Int.mul_zero, Int.add_zero]
      decide
    · have h := evalSigned32_take_succ gInit (n := 8) (by simp [gInit, hkL])
      rw [List.take_of_length_le (by simp [gInit, hkL])] at h
      have htk : gInit.take 8 = kWs := by
        dsimp only [gInit]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hl8 : gInit[8]'(by simp [gInit, hkL]) = 0#32 := by
        dsimp only [gInit]
        rw [List.getElem_append_right (by omega)]
        simp [hkL]
      rw [show (if 20 - (0 + 1) = 0 then 2 else 8) + 1 = 9 from rfl,
        List.take_of_length_le (by simp [gInit, hkL]),
        h, htk, hl8, show (0#32 : BitVec 32).toInt = 0 by decide, Int.mul_zero, Int.add_zero]
  refine eventually_mono (phaseA_loop_run hk1 hklt 19 0 _ _ stk4 f0Init f1Ws gInit d0Ws d1Ws eWs m6
    pad1
    rfl (by rf_norm [hsp]) hinv0 hdm6) fun st hst => ?_
  rcases hst with ⟨hpc, h1, h2, h10, h11, hEx, hlk⟩
  refine ⟨hpc, h1, h2, h10, h11, hEx, ?_⟩
  rw [hlk]
  dsimp only [phaseADriverLeak]
  simp only [aluBlockLeak, List.append_assoc, List.cons_append, List.nil_append]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
