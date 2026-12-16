/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0VkCopyPartA
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Reusable Symbolic `val_copy_vk` Transfer (`FiveCoreBoot0VkCopy`)

Re-exports `FiveCoreBoot0VkCopyPartA` and proves ALU/control step soundness, `vRun_sound`,
closed-term `decide` certificates, and `fiveCore_val_copy_vk_symbolic` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Ed25519

private theorem v_step_alu_sound (env : MmioEnv 32) {t0 pc dt sz : Nat} {x : BitVec 32}
    {w : Nat → BitVec 32} {r : FR32} {lo hi : FSram} {s' : FState} {st : MmioState 32}
    {fop : FOp} {op : Operation}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : VStateMatches t0 w ⟨pc, dt, r, lo, hi⟩ st)
    (hd : boot0FetchDecode (BitVec.ofNat 32 pc) = some (sz, ⟨op⟩))
    (hComp : fCompileOp pc sz op = some fop)
    (hAlu : (∃ rd rs1 imm, op = .ADDI rd rs1 (.int64 imm)) ∨
            (∃ rd rs1 imm, op = .ANDI rd rs1 (.int64 imm)) ∨
            (∃ rd rs1 sh, op = .SLLI rd rs1 sh) ∨
            (∃ rd r1 r2,
              op = .ADD rd r1 r2 ∨ op = .SUB rd r1 r2 ∨ op = .AND rd r1 r2 ∨ op = .OR rd r1 r2) ∨
            (∃ rd imm, op = .LUI rd (.int64 imm) ∨ op = .AUIPC rd (.int64 imm)))
    (hStep : vExecOp fop dt (dt + 1) r lo hi = some s') :
    ∃ st',
      Boot0Step env st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧ VStateMatches t0 w s' st' :=
      by
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtEq := v_nextPc_eq pc sz
  have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
  have hEnvN : RxEnvAgrees t0 env (fun _ _ _ => none) := fun _ _ _ _ h => by cases h
  have hMRx0 := vToRx_matches hM
  rcases hAlu with ⟨rd, rs1, imm, rfl⟩ | ⟨rd, rs1, imm, rfl⟩ | ⟨rd, rs1, sh, rfl⟩ |
    ⟨rd, r1, r2, rfl | rfl | rfl | rfl⟩ | ⟨rd, imm, rfl | rfl⟩
  · -- ADDI
    unfold fCompileOp at hComp; dsimp only at hComp
    by_cases hRs0 : (rs1.toFin.val == 0) = true
    · rw [ite_eq_left hRs0] at hComp; injection hComp with hC'; subst hC'
      unfold vExecOp at hStep; dsimp only at hStep
      cases hSet : r.set rd.toFin.val (imm.toBitVec.setWidth 32).toNat with
      | mk rl rh =>
        rw [hSet] at hStep; injection hStep with hEq; subst hEq
        have hRsX0 : rs1 = .x0 := Reg.toFin_inj.mp (Fin.ext (beq_iff_eq.mp hRs0)); subst hRsX0
        have hEx : rxExecOp x (fun _ _ _ => none) sz (.ADDI rd .x0 (.int64 imm)) (vToRx w ⟨pc, dt,
          r, lo, hi⟩) =
            some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
              regs :=
                (vToRx w ⟨pc, dt, r, lo, hi⟩).regs.set rd (some (imm.toBitVec.setWidth 32)) } := by
          unfold rxExecOp rxExecAluI; dsimp only
          rw [hPcRx, hNxtEq, vToRx_regs_get, show r.get Reg.x0.toFin.val = 0 by cases r; rfl,
              show vValToOpt w 0 = some 0#32 from rfl]; simp [BitVec.zero_add]; rfl
        obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
        have hM'' :=
          v_matches_of_rx_reg (newV := (imm.toBitVec.setWidth 32).toNat) hNxtLt hM' (fun v hv => by
          rw [vValToOpt_lt (show _ < FUnk from BitVec.isLt _)] at hv; injection hv with he; subst he
          rw [v_bv32_ofNat_toNat])
        rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
    · rw [ite_eq_right hRs0] at hComp; injection hComp with hC'; subst hC'
      unfold vExecOp at hStep; dsimp only at hStep
      let newV := if (imm.toBitVec.setWidth 32).toNat == 0 then r.get rs1.toFin.val
          else if r.get rs1.toFin.val < FUnk then
            (r.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk else FUnk
      cases hSet : r.set rd.toFin.val newV with
      | mk rl rh =>
        rw [hSet] at hStep; injection hStep with hEq; subst hEq
        have hEx : rxExecOp x (fun _ _ _ => none) sz (.ADDI rd rs1 (.int64 imm)) (vToRx w ⟨pc, dt,
          r, lo, hi⟩) =
            some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
              regs :=
                (vToRx w ⟨pc, dt, r, lo,
                hi⟩).regs.set rd ((vValToOpt w (r.get rs1.toFin.val)).map (· +
                imm.toBitVec.setWidth 32)) } := by
          unfold rxExecOp rxExecAluI; dsimp only; rw [hPcRx, hNxtEq, vToRx_regs_get]; rfl
        obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
        have hM'' := v_matches_of_rx_reg (newV := newV) hNxtLt hM' (fun v hv => by
          dsimp only [newV] at hv
          by_cases hI0 : (imm.toBitVec.setWidth 32).toNat = 0
          · simp only [hI0, beq_self_eq_true, ↓reduceIte] at hv
            have hImmZ : imm.toBitVec.setWidth 32 = 0#32 := BitVec.eq_of_toNat_eq hI0
            rw [hv, hImmZ]; simp
          · simp only [beq_false_of_ne hI0, Bool.false_eq_true, ↓reduceIte] at hv
            by_cases hLt : r.get rs1.toFin.val < FUnk
            · simp only [hLt, ↓reduceIte] at hv
              rw [vValToOpt_lt (Nat.mod_lt _ (by decide))] at hv; injection hv with he; subst he
              rw [vValToOpt_lt hLt]; simp only [Option.map_some, Option.some.injEq]
              exact (congrArg (BitVec.ofNat 32 (r.get rs1.toFin.val) +
                ·) (v_bv32_ofNat_toNat _)).symm.trans
                (v_bv32_add_nat hLt (BitVec.isLt _))
            · simp only [hLt, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
        rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
  · -- ANDI
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; dsimp only at hStep
    let newV :=
      if r.get rs1.toFin.val < FUnk then r.get rs1.toFin.val &&&
      (imm.toBitVec.setWidth 32).toNat else FUnk
    cases hSet : r.set rd.toFin.val newV with
    | mk rl rh =>
      rw [hSet] at hStep; injection hStep with hEq; subst hEq
      have hEx : rxExecOp x (fun _ _ _ => none) sz (.ANDI rd rs1 (.int64 imm)) (vToRx w ⟨pc, dt, r,
        lo, hi⟩) =
          some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
            pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
            regs :=
              (vToRx w ⟨pc, dt, r, lo,
              hi⟩).regs.set rd ((vValToOpt w (r.get rs1.toFin.val)).map (· &&&
              imm.toBitVec.setWidth 32)) } := by
        unfold rxExecOp rxExecAluI; dsimp only; rw [hPcRx, hNxtEq, vToRx_regs_get]; rfl
      obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
      have hM'' := v_matches_of_rx_reg (newV := newV) hNxtLt hM' (fun v hv => by
        dsimp only [newV] at hv
        by_cases hLt : r.get rs1.toFin.val < FUnk
        · simp only [hLt, ↓reduceIte] at hv
          have hALt : (r.get rs1.toFin.val &&& (imm.toBitVec.setWidth 32).toNat) < FUnk :=
            Nat.lt_of_le_of_lt Nat.and_le_left hLt
          rw [vValToOpt_lt hALt] at hv; injection hv with he; subst he
          rw [vValToOpt_lt hLt]; simp only [Option.map_some, Option.some.injEq]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hLt]
        · simp only [hLt, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
      rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
  · -- SLLI
    unfold fCompileOp at hComp; dsimp only at hComp
    by_cases hSh : sh < 32
    · rw [ite_eq_left hSh] at hComp; injection hComp with hC'; subst hC'
      unfold vExecOp at hStep; dsimp only at hStep
      let newV := if r.get rs1.toFin.val < FUnk then (r.get rs1.toFin.val <<< sh) % FUnk else FUnk
      cases hSet : r.set rd.toFin.val newV with
      | mk rl rh =>
        rw [hSet] at hStep; injection hStep with hEq; subst hEq
        have hEx : rxExecOp x (fun _ _ _ => none) sz (.SLLI rd rs1 sh) (vToRx w ⟨pc, dt, r, lo,
          hi⟩) =
            some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
              regs :=
                (vToRx w ⟨pc, dt, r, lo,
                hi⟩).regs.set rd
                ((vValToOpt w (r.get rs1.toFin.val)).map (fun bv : BitVec 32 => bv <<< sh)) } := by
          unfold rxExecOp rxExecAluI; dsimp only; rw [ite_eq_left hSh, hPcRx, hNxtEq,
            vToRx_regs_get]; rfl
        obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
        have hM'' := v_matches_of_rx_reg (newV := newV) hNxtLt hM' (fun v hv => by
          dsimp only [newV] at hv
          by_cases hLt : r.get rs1.toFin.val < FUnk
          · simp only [hLt, ↓reduceIte] at hv
            rw [vValToOpt_lt (Nat.mod_lt _ (by decide))] at hv; injection hv with he; subst he
            rw [vValToOpt_lt hLt]; simp only [Option.map_some, Option.some.injEq]
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt,
              Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : _ < 2 ^ 32)]
          · simp only [hLt, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
        rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
    · rw [ite_eq_right hSh] at hComp; cases hComp
  · -- ADD
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; dsimp only at hStep
    let newV :=
      if r.get r1.toFin.val < FUnk &&
      r.get r2.toFin.val < FUnk then (r.get r1.toFin.val + r.get r2.toFin.val) % FUnk else FUnk
    cases hSet : r.set rd.toFin.val newV with
    | mk rl rh =>
      rw [hSet] at hStep; injection hStep with hEq; subst hEq
      have hEx : rxExecOp x (fun _ _ _ => none) sz (.ADD rd r1 r2) (vToRx w ⟨pc, dt, r, lo, hi⟩) =
          some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
            pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
            regs :=
              (vToRx w ⟨pc, dt, r, lo,
              hi⟩).regs.set rd (rxOptBin (· +
              ·) (vValToOpt w (r.get r1.toFin.val)) (vValToOpt w (r.get r2.toFin.val))) } := by
        unfold rxExecOp rxExecAluI rxExecAluR; dsimp only; rw [hPcRx, hNxtEq, vToRx_regs_get,
          vToRx_regs_get]; rfl
      obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
      have hM'' := v_matches_of_rx_reg (newV := newV) hNxtLt hM' (fun v hv => by
        dsimp only [newV] at hv
        by_cases hLt : r.get r1.toFin.val < FUnk ∧ r.get r2.toFin.val < FUnk
        · simp only [hLt.1, hLt.2, decide_true, Bool.and_self, ↓reduceIte] at hv
          rw [vValToOpt_lt (Nat.mod_lt _ (by decide))] at hv; injection hv with he; subst he
          rw [vValToOpt_lt hLt.1,
            vValToOpt_lt hLt.2]; unfold rxOptBin; exact congrArg some (v_bv32_add_nat hLt.1 hLt.2)
        · have hF : (decide (r.get r1.toFin.val < FUnk) &&
            decide (r.get r2.toFin.val < FUnk)) = false := by
            simp only [Bool.and_eq_false_iff,
              decide_eq_false_iff_not]; by_cases h1 : r.get r1.toFin.val < FUnk
            · exact Or.inr (fun h2 => hLt ⟨h1, h2⟩)
            · exact Or.inl h1
          simp only [hF, Bool.false_eq_true, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
      rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
  · -- SUB
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; dsimp only at hStep
    let newV :=
      if r.get r1.toFin.val < FUnk &&
      r.get r2.toFin.val < FUnk then (r.get r1.toFin.val + (FUnk - r.get r2.toFin.val)) % FUnk else
      FUnk
    cases hSet : r.set rd.toFin.val newV with
    | mk rl rh =>
      rw [hSet] at hStep; injection hStep with hEq; subst hEq
      have hEx : rxExecOp x (fun _ _ _ => none) sz (.SUB rd r1 r2) (vToRx w ⟨pc, dt, r, lo, hi⟩) =
          some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
            pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
            regs :=
              (vToRx w ⟨pc, dt, r, lo,
              hi⟩).regs.set rd (rxOptBin (· -
              ·) (vValToOpt w (r.get r1.toFin.val)) (vValToOpt w (r.get r2.toFin.val))) } := by
        unfold rxExecOp rxExecAluI rxExecAluR; dsimp only; rw [hPcRx, hNxtEq, vToRx_regs_get,
          vToRx_regs_get]; rfl
      obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
      have hM'' := v_matches_of_rx_reg (newV := newV) hNxtLt hM' (fun v hv => by
        dsimp only [newV] at hv
        by_cases hLt : r.get r1.toFin.val < FUnk ∧ r.get r2.toFin.val < FUnk
        · simp only [hLt.1, hLt.2, decide_true, Bool.and_self, ↓reduceIte] at hv
          rw [vValToOpt_lt (Nat.mod_lt _ (by decide))] at hv; injection hv with he; subst he
          rw [vValToOpt_lt hLt.1, vValToOpt_lt hLt.2]; unfold rxOptBin; dsimp only; congr 1
          apply BitVec.eq_of_toNat_eq
          have hModLt : (r.get r1.toFin.val + (FUnk - r.get r2.toFin.val)) % FUnk < 2 ^ 32 :=
            Nat.mod_lt _ (by decide)
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt.1,
            Nat.mod_eq_of_lt hLt.2,
            Nat.mod_eq_of_lt hModLt]
          change (2 ^ 32 - r.get r2.toFin.val + r.get r1.toFin.val) % 2 ^ 32 =
            (r.get r1.toFin.val + (2 ^ 32 - r.get r2.toFin.val)) % 2 ^ 32; rw [Nat.add_comm]
        · have hF : (decide (r.get r1.toFin.val < FUnk) &&
            decide (r.get r2.toFin.val < FUnk)) = false := by
            simp only [Bool.and_eq_false_iff,
              decide_eq_false_iff_not]; by_cases h1 : r.get r1.toFin.val < FUnk
            · exact Or.inr (fun h2 => hLt ⟨h1, h2⟩)
            · exact Or.inl h1
          simp only [hF, Bool.false_eq_true, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
      rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
  · -- AND
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; dsimp only at hStep
    let newV :=
      if r.get r1.toFin.val < FUnk && r.get r2.toFin.val < FUnk then r.get r1.toFin.val &&&
      r.get r2.toFin.val else FUnk
    cases hSet : r.set rd.toFin.val newV with
    | mk rl rh =>
      rw [hSet] at hStep; injection hStep with hEq; subst hEq
      have hEx : rxExecOp x (fun _ _ _ => none) sz (.AND rd r1 r2) (vToRx w ⟨pc, dt, r, lo, hi⟩) =
          some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
            pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
            regs :=
              (vToRx w ⟨pc, dt, r, lo,
              hi⟩).regs.set rd (rxOptBin (· &&&
              ·) (vValToOpt w (r.get r1.toFin.val)) (vValToOpt w (r.get r2.toFin.val))) } := by
        unfold rxExecOp rxExecAluI rxExecAluR; dsimp only; rw [hPcRx, hNxtEq, vToRx_regs_get,
          vToRx_regs_get]; rfl
      obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
      have hM'' := v_matches_of_rx_reg (newV := newV) hNxtLt hM' (fun v hv => by
        dsimp only [newV] at hv
        by_cases hLt : r.get r1.toFin.val < FUnk ∧ r.get r2.toFin.val < FUnk
        · simp only [hLt.1, hLt.2, decide_true, Bool.and_self, ↓reduceIte] at hv
          have hALt : (r.get r1.toFin.val &&& r.get r2.toFin.val) < FUnk :=
            Nat.lt_of_le_of_lt Nat.and_le_left hLt.1
          rw [vValToOpt_lt hALt] at hv; injection hv with he; subst he
          rw [vValToOpt_lt hLt.1, vValToOpt_lt hLt.2]; unfold rxOptBin; dsimp only; congr 1
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt.1,
            Nat.mod_eq_of_lt hLt.2]
        · have hF : (decide (r.get r1.toFin.val < FUnk) &&
            decide (r.get r2.toFin.val < FUnk)) = false := by
            simp only [Bool.and_eq_false_iff,
              decide_eq_false_iff_not]; by_cases h1 : r.get r1.toFin.val < FUnk
            · exact Or.inr (fun h2 => hLt ⟨h1, h2⟩)
            · exact Or.inl h1
          simp only [hF, Bool.false_eq_true, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
      rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
  · -- OR
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; dsimp only at hStep
    let newV :=
      if r.get r1.toFin.val < FUnk && r.get r2.toFin.val < FUnk then r.get r1.toFin.val |||
      r.get r2.toFin.val else FUnk
    cases hSet : r.set rd.toFin.val newV with
    | mk rl rh =>
      rw [hSet] at hStep; injection hStep with hEq; subst hEq
      have hEx : rxExecOp x (fun _ _ _ => none) sz (.OR rd r1 r2) (vToRx w ⟨pc, dt, r, lo, hi⟩) =
          some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
            pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
            regs :=
              (vToRx w ⟨pc, dt, r, lo,
              hi⟩).regs.set rd (rxOptBin (· |||
              ·) (vValToOpt w (r.get r1.toFin.val)) (vValToOpt w (r.get r2.toFin.val))) } := by
        unfold rxExecOp rxExecAluI rxExecAluR; dsimp only; rw [hPcRx, hNxtEq, vToRx_regs_get,
          vToRx_regs_get]; rfl
      obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
      have hM'' := v_matches_of_rx_reg (newV := newV) hNxtLt hM' (fun v hv => by
        dsimp only [newV] at hv
        by_cases hLt : r.get r1.toFin.val < FUnk ∧ r.get r2.toFin.val < FUnk
        · simp only [hLt.1, hLt.2, decide_true, Bool.and_self, ↓reduceIte] at hv
          have hOLt : (r.get r1.toFin.val ||| r.get r2.toFin.val) < FUnk :=
            Nat.or_lt_two_pow (show _ < 2 ^ 32 from hLt.1) (show _ < 2 ^ 32 from hLt.2)
          rw [vValToOpt_lt hOLt] at hv; injection hv with he; subst he
          rw [vValToOpt_lt hLt.1, vValToOpt_lt hLt.2]; unfold rxOptBin; dsimp only; congr 1
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt.1, Nat.mod_eq_of_lt hLt.2]
        · have hF : (decide (r.get r1.toFin.val < FUnk) &&
            decide (r.get r2.toFin.val < FUnk)) = false := by
            simp only [Bool.and_eq_false_iff,
              decide_eq_false_iff_not]; by_cases h1 : r.get r1.toFin.val < FUnk
            · exact Or.inr (fun h2 => hLt ⟨h1, h2⟩)
            · exact Or.inl h1
          simp only [hF, Bool.false_eq_true, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
      rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
  · -- LUI
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; dsimp only at hStep
    cases hSet : r.set rd.toFin.val ((imm.toBitVec.setWidth 32 <<< 12).toNat) with
    | mk rl rh =>
      rw [hSet] at hStep; injection hStep with hEq; subst hEq
      have hEx : rxExecOp x (fun _ _ _ => none) sz (.LUI rd (.int64 imm)) (vToRx w ⟨pc, dt, r, lo,
        hi⟩) =
          some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
            pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
            regs :=
              (vToRx w ⟨pc, dt, r, lo,
              hi⟩).regs.set rd (some (imm.toBitVec.setWidth 32 <<< 12)) } := by
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only; rw [hPcRx, hNxtEq]; rfl
      obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
      have hM'' :=
        v_matches_of_rx_reg (newV := (imm.toBitVec.setWidth 32 <<< 12).toNat) hNxtLt hM'
        (fun v hv => by
        rw [vValToOpt_lt (show _ < FUnk from BitVec.isLt _)] at hv; injection hv with he; subst he
        rw [v_bv32_ofNat_toNat])
      rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
  · -- AUIPC
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; dsimp only at hStep
    cases hSet : r.set rd.toFin.val ((BitVec.ofNat 32 pc +
      (imm.toBitVec.setWidth 32 <<< 12)).toNat) with
    | mk rl rh =>
      rw [hSet] at hStep; injection hStep with hEq; subst hEq
      have hEx : rxExecOp x (fun _ _ _ => none) sz (.AUIPC rd (.int64 imm)) (vToRx w ⟨pc, dt, r, lo,
        hi⟩) =
          some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
            pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
            regs :=
              (vToRx w ⟨pc, dt, r, lo,
              hi⟩).regs.set rd (some (BitVec.ofNat 32 pc + (imm.toBitVec.setWidth 32 <<< 12))) } :=
              by
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only; rw [hPcRx, hNxtEq]; rfl
      obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
      have hM'' :=
        v_matches_of_rx_reg (newV := (BitVec.ofNat 32 pc +
        (imm.toBitVec.setWidth 32 <<< 12)).toNat) hNxtLt hM' (fun v hv => by
        rw [vValToOpt_lt (show _ < FUnk from BitVec.isLt _)] at hv; injection hv with he; subst he
        rw [v_bv32_ofNat_toNat])
      rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩

private theorem v_step_ctrl_sound (env : MmioEnv 32) {t0 pc dt sz : Nat} {x : BitVec 32}
    {w : Nat → BitVec 32} {r : FR32} {lo hi : FSram} {s' : FState} {st : MmioState 32}
    {fop : FOp} {op : Operation}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : VStateMatches t0 w ⟨pc, dt, r, lo, hi⟩ st)
    (hd : boot0FetchDecode (BitVec.ofNat 32 pc) = some (sz, ⟨op⟩))
    (hComp : fCompileOp pc sz op = some fop)
    (hCtrl : (∃ rd imm, op = .JAL rd (.int64 imm)) ∨
             (∃ rd rs1 imm, op = .JALR rd rs1 (.int64 imm)) ∨
             (∃ r1 r2 imm, op = .BEQ r1 r2 (.int64 imm) ∨ op = .BNE r1 r2 (.int64 imm) ∨
               op = .BLTU r1 r2 (.int64 imm) ∨ op = .BGEU r1 r2 (.int64 imm)) ∨
             (∃ a b, op = .FENCE a b) ∨ op = .FENCE_I)
    (hStep : vExecOp fop dt (dt + 1) r lo hi = some s') :
    ∃ st',
      Boot0Step env st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧ VStateMatches t0 w s' st' :=
      by
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtEq := v_nextPc_eq pc sz
  have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
  have hEnvN : RxEnvAgrees t0 env (fun _ _ _ => none) := fun _ _ _ _ h => by cases h
  have hMRx0 := vToRx_matches hM
  rcases hCtrl with ⟨rd, imm, rfl⟩ | ⟨rd, rs1, imm, rfl⟩ | ⟨r1, r2, imm, hBrOp⟩ | ⟨a, b, rfl⟩ | rfl
  · -- JAL
    unfold fCompileOp at hComp; dsimp only at hComp
    by_cases hEv : ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 == 0) = true
    · rw [ite_eq_left hEv] at hComp; injection hComp with hC'; subst hC'
      unfold vExecOp at hStep; dsimp only at hStep
      let tgt := (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat
      cases hSet : r.set rd.toFin.val ((pc + sz) % FUnk) with
      | mk rl rh =>
        rw [hSet] at hStep; injection hStep with hEq; subst hEq
        have hEx : rxExecOp x (fun _ _ _ => none) sz (.JAL rd (.int64 imm)) (vToRx w ⟨pc, dt, r, lo,
          hi⟩) =
            some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := BitVec.ofNat 32 tgt, dt := dt + 1,
              regs :=
                (vToRx w ⟨pc, dt, r, lo,
                hi⟩).regs.set rd (some (BitVec.ofNat 32 ((pc + sz) % FUnk))) } := by
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
          rw [hPcRx, hNxtEq, ite_eq_left (beq_iff_eq.mp hEv),
            show BitVec.ofNat 32 tgt = _ from v_bv32_ofNat_toNat _]; rfl
        obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
        have hM'' :=
          v_matches_of_rx_reg (newV := (pc + sz) % FUnk) (BitVec.isLt _) hM'
          (fun v hv => by rw [vValToOpt_lt hNxtLt] at hv; exact hv)
        rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
    · rw [ite_eq_right hEv] at hComp; cases hComp
  · -- JALR
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; dsimp only at hStep
    by_cases hb : r.get rs1.toFin.val < FUnk
    · rw [ite_eq_left hb] at hStep
      let tgt := ((r.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk) &&& 0xFFFF_FFFE
      have hTgtLt : tgt < FUnk := Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
      have hTgtEq : (BitVec.ofNat 32 (r.get rs1.toFin.val) + imm.toBitVec.setWidth 32) &&&
        ~~~1#32 = BitVec.ofNat 32 tgt := by
        have hA :=
          (congrArg (BitVec.ofNat 32 (r.get rs1.toFin.val) +
          ·) (v_bv32_ofNat_toNat (imm.toBitVec.setWidth 32))).symm.trans
          (v_bv32_add_nat hb (BitVec.isLt (imm.toBitVec.setWidth 32)))
        rw [hA]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : _ < 2 ^ 32),
          Nat.mod_eq_of_lt hTgtLt]; rfl
      have hTgtEv : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTgtLt]; dsimp only [tgt]
        have h0 : (((r.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk) &&&
          0xFFFF_FFFE).testBit 0 = false := by
          rw [Nat.testBit_and, show (0xFFFF_FFFE : Nat).testBit 0 = false by decide, Bool.and_false]
        rw [Nat.testBit_zero] at h0; simp only [decide_eq_false_iff_not] at h0; omega
      cases hSet : r.set rd.toFin.val ((pc + sz) % FUnk) with
      | mk rl rh =>
        rw [hSet] at hStep; injection hStep with hEq; subst hEq
        have hEx : rxExecOp x (fun _ _ _ => none) sz (.JALR rd rs1 (.int64 imm)) (vToRx w ⟨pc, dt,
          r, lo, hi⟩) =
            some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := BitVec.ofNat 32 tgt, dt := dt + 1,
              regs :=
                (vToRx w ⟨pc, dt, r, lo,
                hi⟩).regs.set rd (some (BitVec.ofNat 32 ((pc + sz) % FUnk))) } := by
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
          rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
          rw [hPcRx, hNxtEq, hTgtEq, ite_eq_left hTgtEv]; rfl
        obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
        have hM'' :=
          v_matches_of_rx_reg (newV := (pc + sz) % FUnk) hTgtLt hM'
          (fun v hv => by rw [vValToOpt_lt hNxtLt] at hv; exact hv)
        rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
    · rw [ite_eq_right hb] at hStep; cases hStep
  · -- BEQ / BNE / BLTU / BGEU
    let tgt := (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat
    have hTgtBv : BitVec.ofNat 32 tgt = BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32 :=
      v_bv32_ofNat_toNat _
    have hTgtLt : tgt < FUnk := BitVec.isLt _
    have hBr : ∀ (hEv1 : (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
        (hEv2 : (pc + sz) % FUnk % 2 = 0) (c : Bool),
        let dst := if c = true then BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32
                   else BitVec.ofNat 32 ((pc + sz) % FUnk)
        (if dst.toNat % 2 = 0 then
          some
            { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := dst,
              dt := (vToRx w ⟨pc, dt, r, lo, hi⟩).dt + 1 } else none) =
        some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
          pc := BitVec.ofNat 32 (if c = true then tgt else (pc + sz) % FUnk), dt := dt + 1 } := by
      intro hEv1 hEv2 c
      have hEvN : (BitVec.ofNat 32 ((pc + sz) % FUnk)).toNat % 2 = 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNxtLt]; exact hEv2
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, hEvN]; rfl
      · simp only [↓reduceIte, hEv1, hTgtBv]; rfl
    have hEqBv : ∀ (h1 : r.get r1.toFin.val < FUnk) (h2 : r.get r2.toFin.val < FUnk),
        (BitVec.ofNat 32 (r.get r1.toFin.val) == BitVec.ofNat 32 (r.get r2.toFin.val)) =
        (r.get r1.toFin.val == r.get r2.toFin.val) := by
      intro h1 h2; by_cases h : r.get r1.toFin.val = r.get r2.toFin.val
      · simp [h]
      · rw [beq_false_of_ne h, beq_false_of_ne (fun hBv => h (by
          have hN := congrArg BitVec.toNat hBv
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hN; exact hN))]
    have hUltBv : ∀ (h1 : r.get r1.toFin.val < FUnk) (h2 : r.get r2.toFin.val < FUnk),
        (BitVec.ofNat 32 (r.get r1.toFin.val)).ult (BitVec.ofNat 32 (r.get r2.toFin.val)) =
        decide (r.get r1.toFin.val < r.get r2.toFin.val) := by
      intro h1 h2; unfold BitVec.ult; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h2]
    rcases hBrOp with rfl | rfl | rfl | rfl
    · unfold fCompileOp at hComp; dsimp only at hComp
      by_cases hEv : ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 == 0 &&
          (pc + sz) % 0x1_0000_0000 % 2 == 0) = true
      · rw [ite_eq_left hEv] at hComp; simp only [Bool.and_eq_true, beq_iff_eq] at hEv
        injection hComp with hC'; subst hC'; unfold vExecOp at hStep; dsimp only at hStep
        by_cases hLt : (r.get r1.toFin.val < FUnk && r.get r2.toFin.val < FUnk) = true
        · rw [ite_eq_left hLt] at hStep; simp only [Bool.and_eq_true, decide_eq_true_eq] at hLt
          injection hStep with hEq; subst hEq
          have hEx : rxExecOp x (fun _ _ _ => none) sz (.BEQ r1 r2 (.int64 imm)) (vToRx w ⟨pc, dt,
            r, lo, hi⟩) =
              some { vToRx w ⟨pc, dt, r, lo,
                hi⟩ with pc :=
                BitVec.ofNat 32 (if (r.get r1.toFin.val == r.get r2.toFin.val) =
                true then tgt else (pc + sz) % FUnk), dt := dt + 1 } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
            rw [vToRx_regs_get, vToRx_regs_get, vValToOpt_lt hLt.1, vValToOpt_lt hLt.2]; dsimp only
            rw [hPcRx, hNxtEq, hEqBv hLt.1 hLt.2, hBr hEv.1 hEv.2 _]
          obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
          exact ⟨st', hB, hInv', v_matches_of_rx_plain (by split <;> assumption) hM'⟩
        · rw [ite_eq_right hLt] at hStep; cases hStep
      · rw [ite_eq_right hEv] at hComp; cases hComp
    · unfold fCompileOp at hComp; dsimp only at hComp
      by_cases hEv : ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 == 0 &&
          (pc + sz) % 0x1_0000_0000 % 2 == 0) = true
      · rw [ite_eq_left hEv] at hComp; simp only [Bool.and_eq_true, beq_iff_eq] at hEv
        injection hComp with hC'; subst hC'; unfold vExecOp at hStep; dsimp only at hStep
        by_cases hLt : (r.get r1.toFin.val < FUnk && r.get r2.toFin.val < FUnk) = true
        · rw [ite_eq_left hLt] at hStep; simp only [Bool.and_eq_true, decide_eq_true_eq] at hLt
          injection hStep with hEq; subst hEq
          have hNeBv
            : (BitVec.ofNat 32 (r.get r1.toFin.val) != BitVec.ofNat 32 (r.get r2.toFin.val)) =
              (r.get r1.toFin.val != r.get r2.toFin.val) := by simp [bne, hEqBv hLt.1 hLt.2]
          have hEx : rxExecOp x (fun _ _ _ => none) sz (.BNE r1 r2 (.int64 imm)) (vToRx w ⟨pc, dt,
            r, lo, hi⟩) =
              some { vToRx w ⟨pc, dt, r, lo,
                hi⟩ with pc :=
                BitVec.ofNat 32 (if (r.get r1.toFin.val != r.get r2.toFin.val) =
                true then tgt else (pc + sz) % FUnk), dt := dt + 1 } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
            rw [vToRx_regs_get, vToRx_regs_get, vValToOpt_lt hLt.1, vValToOpt_lt hLt.2]; dsimp only
            rw [hPcRx, hNxtEq, hNeBv, hBr hEv.1 hEv.2 _]
          obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
          exact ⟨st', hB, hInv', v_matches_of_rx_plain (by split <;> assumption) hM'⟩
        · rw [ite_eq_right hLt] at hStep; cases hStep
      · rw [ite_eq_right hEv] at hComp; cases hComp
    · unfold fCompileOp at hComp; dsimp only at hComp
      by_cases hEv : ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 == 0 &&
          (pc + sz) % 0x1_0000_0000 % 2 == 0) = true
      · rw [ite_eq_left hEv] at hComp; simp only [Bool.and_eq_true, beq_iff_eq] at hEv
        injection hComp with hC'; subst hC'; unfold vExecOp at hStep; dsimp only at hStep
        by_cases hLt : (r.get r1.toFin.val < FUnk && r.get r2.toFin.val < FUnk) = true
        · rw [ite_eq_left hLt] at hStep; simp only [Bool.and_eq_true, decide_eq_true_eq] at hLt
          injection hStep with hEq; subst hEq
          have hEx : rxExecOp x (fun _ _ _ => none) sz (.BLTU r1 r2 (.int64 imm)) (vToRx w ⟨pc, dt,
            r, lo, hi⟩) =
              some { vToRx w ⟨pc, dt, r, lo,
                hi⟩ with pc :=
                BitVec.ofNat 32 (if r.get r1.toFin.val < r.get r2.toFin.val then tgt else (pc +
                sz) % FUnk), dt := dt + 1 } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
            rw [vToRx_regs_get, vToRx_regs_get, vValToOpt_lt hLt.1, vValToOpt_lt hLt.2]; dsimp only
            rw [hPcRx, hNxtEq, hUltBv hLt.1 hLt.2, hBr hEv.1 hEv.2 _]; simp only [decide_eq_true_eq]
          obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
          exact ⟨st', hB, hInv', v_matches_of_rx_plain (by split <;> assumption) hM'⟩
        · rw [ite_eq_right hLt] at hStep; cases hStep
      · rw [ite_eq_right hEv] at hComp; cases hComp
    · unfold fCompileOp at hComp; dsimp only at hComp
      by_cases hEv : ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 == 0 &&
          (pc + sz) % 0x1_0000_0000 % 2 == 0) = true
      · rw [ite_eq_left hEv] at hComp; simp only [Bool.and_eq_true, beq_iff_eq] at hEv
        injection hComp with hC'; subst hC'; unfold vExecOp at hStep; dsimp only at hStep
        by_cases hLt : (r.get r1.toFin.val < FUnk && r.get r2.toFin.val < FUnk) = true
        · rw [ite_eq_left hLt] at hStep; simp only [Bool.and_eq_true, decide_eq_true_eq] at hLt
          injection hStep with hEq; subst hEq
          have hGeuBv
            : (!(BitVec.ofNat 32 (r.get r1.toFin.val)).ult (BitVec.ofNat 32 (r.get r2.toFin.val))) =
              decide (r.get r2.toFin.val ≤ r.get r1.toFin.val) := by
            rw [hUltBv hLt.1 hLt.2]
            by_cases h : r.get r1.toFin.val < r.get r2.toFin.val <;> simp [h] <;> omega
          have hEx : rxExecOp x (fun _ _ _ => none) sz (.BGEU r1 r2 (.int64 imm)) (vToRx w ⟨pc, dt,
            r, lo, hi⟩) =
              some { vToRx w ⟨pc, dt, r, lo,
                hi⟩ with pc :=
                BitVec.ofNat 32 (if r.get r2.toFin.val ≤ r.get r1.toFin.val then tgt else (pc +
                sz) % FUnk), dt := dt + 1 } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
            rw [vToRx_regs_get, vToRx_regs_get, vValToOpt_lt hLt.1, vValToOpt_lt hLt.2]; dsimp only
            rw [hPcRx, hNxtEq, hGeuBv, hBr hEv.1 hEv.2 _]; simp only [decide_eq_true_eq]
          obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
          exact ⟨st', hB, hInv', v_matches_of_rx_plain (by split <;> assumption) hM'⟩
        · rw [ite_eq_right hLt] at hStep; cases hStep
      · rw [ite_eq_right hEv] at hComp; cases hComp
  · -- FENCE
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; injection hStep with hEq; subst hEq
    have hEx : rxExecOp x (fun _ _ _ => none) sz (.FENCE a b) (vToRx w ⟨pc, dt, r, lo, hi⟩) =
        some
          { vToRx w ⟨pc, dt, r, lo, hi⟩ with
            pc := BitVec.ofNat 32 ((pc + sz) % FUnk),
            dt := dt + 1 } := by
      unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only; rw [hPcRx, hNxtEq]; rfl
    obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
    exact ⟨st', hB, hInv', v_matches_of_rx_plain hNxtLt hM'⟩
  · -- FENCE_I
    unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
    unfold vExecOp at hStep; injection hStep with hEq; subst hEq
    have hEx : rxExecOp x (fun _ _ _ => none) sz .FENCE_I (vToRx w ⟨pc, dt, r, lo, hi⟩) =
        some
          { vToRx w ⟨pc, dt, r, lo, hi⟩ with
            pc := BitVec.ofNat 32 ((pc + sz) % FUnk),
            dt := dt + 1 } := by
      unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only; rw [hPcRx, hNxtEq]; rfl
    obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
    exact ⟨st', hB, hInv', v_matches_of_rx_plain hNxtLt hM'⟩

private theorem v_step_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {w : Nat → BitVec 32}
    {cache : FCache} {s s' : FState} {st : MmioState 32}
    (hCache : FCacheValid (fun _ => true) cache)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : VStateMatches t0 w s st)
    (hStep : vStep cache s = some s') :
    ∃ st',
      Boot0Step env st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧ VStateMatches t0 w s' st' :=
      by
  rcases s with ⟨pc, dt, r, lo, hi⟩
  unfold vStep at hStep; dsimp only at hStep
  split at hStep
  · cases hStep
  · rename_i hCond
    have hC : (0x6000_0000 ≤ pc && pc < 0x6000_0000 + 0x14004 && pc % 2 == 0) = true := by
      cases hc : (0x6000_0000 ≤ pc && pc < 0x6000_0000 + 0x14004 && pc % 2 == 0)
      · rw [hc] at hCond; simp at hCond
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
    cases hGet : cache.get 8 ((pc - 0x6000_0000) / 2) with
    | none => rw [hGet] at hStep; cases hStep
    | some fop =>
      rw [hGet] at hStep; dsimp only at hStep
      split at hStep
      · cases hStep
      · obtain ⟨_, sz, op, hd, hComp⟩ := hCache pc fop hC.1.1 hC.1.2 hC.2 hGet
        cases op with
        | LW rd me =>
          rcases me with ⟨rs1, off⟩; cases off with
          | int64 imm =>
            unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
            exact v_step_lw_sound env hInv hM hd hStep
          | _ => cases hComp
        | SW rs2 me =>
          rcases me with ⟨rs1, off⟩; cases off with
          | int64 imm =>
            unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
            exact v_step_sw_sound env hInv hM hd hStep
          | _ => cases hComp
        | LBU rd me =>
          rcases me with ⟨rs1, off⟩; cases off with
          | int64 imm =>
            unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
            exact v_step_lbu_sound env hInv hM hd hStep
          | _ => cases hComp
        | SB rs2 me =>
          rcases me with ⟨rs1, off⟩; cases off with
          | int64 imm =>
            unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
            exact v_step_sb_sound env hInv hM hd hStep
          | _ => cases hComp
        | AMO_W aop rd r1 r2 =>
          cases aop with
          | or =>
            unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
            exact v_step_amo_sound env hInv hM hd hStep
          | _ => cases hComp
        | ADDI rd rs1 off =>
          cases off with
          | int64 imm =>
              exact v_step_alu_sound env hInv hM hd hComp (Or.inl ⟨rd, rs1, imm, rfl⟩) hStep
          | _ => cases hComp
        | ANDI rd rs1 off =>
          cases off with
          | int64 imm =>
              exact v_step_alu_sound env hInv hM hd hComp (Or.inr (Or.inl ⟨rd, rs1, imm,
              rfl⟩)) hStep
          | _ => cases hComp
        | SLLI rd rs1 sh =>
            exact v_step_alu_sound env hInv hM hd hComp (Or.inr (Or.inr (Or.inl ⟨rd, rs1, sh,
            rfl⟩))) hStep
        | ADD rd r1 r2 =>
            exact v_step_alu_sound env hInv hM hd hComp (Or.inr (Or.inr (Or.inr (Or.inl ⟨rd, r1, r2,
            Or.inl rfl⟩)))) hStep
        | SUB rd r1 r2 =>
            exact v_step_alu_sound env hInv hM hd hComp (Or.inr (Or.inr (Or.inr (Or.inl ⟨rd, r1, r2,
            Or.inr (Or.inl rfl)⟩)))) hStep
        | AND rd r1 r2 =>
            exact v_step_alu_sound env hInv hM hd hComp (Or.inr (Or.inr (Or.inr (Or.inl ⟨rd, r1, r2,
            Or.inr (Or.inr (Or.inl rfl))⟩)))) hStep
        | OR rd r1 r2 =>
            exact v_step_alu_sound env hInv hM hd hComp (Or.inr (Or.inr (Or.inr (Or.inl ⟨rd, r1, r2,
            Or.inr (Or.inr (Or.inr rfl))⟩)))) hStep
        | LUI rd off =>
          cases off with
          | int64 imm =>
            exact v_step_alu_sound env hInv hM hd hComp
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨rd, imm, Or.inl rfl⟩)))) hStep
          | _ => cases hComp
        | AUIPC rd off =>
          cases off with
          | int64 imm =>
            exact v_step_alu_sound env hInv hM hd hComp
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨rd, imm, Or.inr rfl⟩)))) hStep
          | _ => cases hComp
        | JAL rd off =>
          cases off with
          | int64 imm => exact v_step_ctrl_sound env hInv hM hd hComp (Or.inl ⟨rd, imm, rfl⟩) hStep
          | _ => cases hComp
        | JALR rd rs1 off =>
          cases off with
          | int64 imm =>
            exact v_step_ctrl_sound env hInv hM hd hComp
              (Or.inr (Or.inl ⟨rd, rs1, imm, rfl⟩)) hStep
          | _ => cases hComp
        | BEQ r1 r2 off =>
          cases off with
          | int64 imm =>
            exact v_step_ctrl_sound env hInv hM hd hComp
              (Or.inr (Or.inr (Or.inl ⟨r1, r2, imm, Or.inl rfl⟩))) hStep
          | _ => cases hComp
        | BNE r1 r2 off =>
          cases off with
          | int64 imm =>
            exact v_step_ctrl_sound env hInv hM hd hComp
              (Or.inr (Or.inr (Or.inl ⟨r1, r2, imm, Or.inr (Or.inl rfl)⟩))) hStep
          | _ => cases hComp
        | BLTU r1 r2 off =>
          cases off with
          | int64 imm =>
            exact v_step_ctrl_sound env hInv hM hd hComp
              (Or.inr (Or.inr (Or.inl ⟨r1, r2, imm, Or.inr (Or.inr (Or.inl rfl))⟩))) hStep
          | _ => cases hComp
        | BGEU r1 r2 off =>
          cases off with
          | int64 imm =>
            exact v_step_ctrl_sound env hInv hM hd hComp
              (Or.inr (Or.inr (Or.inl ⟨r1, r2, imm, Or.inr (Or.inr (Or.inr rfl))⟩))) hStep
          | _ => cases hComp
        | FENCE a b =>
          exact v_step_ctrl_sound env hInv hM hd hComp
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)))) hStep
        | FENCE_I =>
          exact v_step_ctrl_sound env hInv hM hd hComp
            (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hStep
        | CFLUSH_D_L1 =>
          unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
          unfold vExecOp at hStep; injection hStep with hEq; subst hEq
          have hEx : rxExecOp x (fun _ _ _ => none) sz .CFLUSH_D_L1 (vToRx w ⟨pc, dt, r, lo, hi⟩) =
              some
                { vToRx w ⟨pc, dt, r, lo, hi⟩ with
                  pc := BitVec.ofNat 32 ((pc + sz) % FUnk),
                  dt := dt + 1 } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
            have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
            rw [hPcRx, v_nextPc_eq]; rfl
          obtain ⟨st', hB, hInv', _, _, _, hM'⟩ :=
            rxExecOp_sound env (fun _ _ _ _ h => by cases h) hInv (vToRx_matches hM) hd hEx
          exact ⟨st', hB, hInv', v_matches_of_rx_plain (Nat.mod_lt _ (by decide)) hM'⟩
        | ORI _ _ off | XORI _ _ off | SLTI _ _ off | SLTIU _ _ off =>
          cases off with
          | int64 _ => unfold fCompileOp at hComp; injection hComp with hC'; subst hC'; cases hStep
          | _ => cases hComp
        | BLT _ _ off | BGE _ _ off =>
          cases off with
          | int64 imm =>
            unfold fCompileOp at hComp; dsimp only at hComp
            by_cases hEv : ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 == 0 &&
                (pc + sz) % 0x1_0000_0000 % 2 == 0) = true
            · rw [ite_eq_left hEv] at hComp; injection hComp with hC'; subst hC'; cases hStep
            · rw [ite_eq_right hEv] at hComp; cases hComp
          | _ => cases hComp
        | SRLI _ _ sh | SRAI _ _ sh =>
          unfold fCompileOp at hComp; dsimp only at hComp
          by_cases hSh : sh < 32
          · rw [ite_eq_left hSh] at hComp; injection hComp with hC'; subst hC'; cases hStep
          · rw [ite_eq_right hSh] at hComp; cases hComp
        | SLL _ _ _|SRL _ _ _|SRA _ _ _|XOR _ _ _|SLT _ _ _|SLTU _ _ _|MUL _ _ _|MULHU _ _ _ =>
          unfold fCompileOp at hComp; injection hComp with hC'; subst hC'; cases hStep
        | LB _ me | LH _ me | LHU _ me | SH _ me =>
          rcases me with ⟨_, off⟩; cases off with
          | int64 _ => unfold fCompileOp at hComp; injection hComp with hC'; subst hC'; cases hStep
          | _ => cases hComp
        | _ => cases hComp

private theorem vRunSmall_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {w : Nat → BitVec 32}
    {cache : FCache} (hCache : FCacheValid (fun _ => true) cache) :
    ∀ (n : Nat) {s s' : FState} {st : MmioState 32},
      FiveCoreRealMemInv x st.mach.data.dmem → VStateMatches t0 w s st →
      vRunSmall cache n s = some s' →
      ∃ st',
        Boot0Steps env n st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
        VStateMatches t0 w s' st'
  | 0, s, s', st, hInv, hM, hRun => by
    unfold vRunSmall at hRun; injection hRun with hEq; subst hEq
    exact ⟨st, .refl (cfg := bao1xCfg) _, hInv, hM⟩
  | n + 1, s, s', st, hInv, hM, hRun => by
    unfold vRunSmall at hRun
    cases h1 : vStep cache s with
    | none => rw [h1] at hRun; cases hRun
    | some s1 =>
      rw [h1] at hRun
      obtain ⟨st1, hB1, hInv1, hM1⟩ := v_step_sound env hCache hInv hM h1
      obtain ⟨st2, hB2, hInv2, hM2⟩ := vRunSmall_sound env hCache n hInv1 hM1 hRun
      exact ⟨st2, .step hB1 hB2, hInv2, hM2⟩

private theorem vRun_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {w : Nat → BitVec 32}
    {cache : FCache} (hCache : FCacheValid (fun _ => true) cache) :
    ∀ (fuel n : Nat) {s s' : FState} {st : MmioState 32},
      FiveCoreRealMemInv x st.mach.data.dmem → VStateMatches t0 w s st →
      vRun cache fuel n s = some s' →
      ∃ st',
        Boot0Steps env n st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
        VStateMatches t0 w s' st'
  | 0, n, s, s', st, hInv, hM, hRun => by
    unfold vRun at hRun; split at hRun
    · rename_i h0; have hn : n = 0 := beq_iff_eq.mp h0; subst hn
      injection hRun with hEq; subst hEq
      exact ⟨st, .refl (cfg := bao1xCfg) _, hInv, hM⟩
    · cases hRun
  | f + 1, n, s, s', st, hInv, hM, hRun => by
    unfold vRun at hRun
    by_cases hLe : n ≤ 16
    · rw [ite_eq_left hLe] at hRun; exact vRunSmall_sound env hCache n hInv hM hRun
    · rw [ite_eq_right hLe] at hRun; dsimp only at hRun
      cases h1 : vRun cache f (n / 2) s with
      | none => rw [h1] at hRun; cases hRun
      | some s1 =>
        rw [h1] at hRun
        obtain ⟨st1, hB1, hInv1, hM1⟩ := vRun_sound env hCache f (n / 2) hInv hM h1
        obtain ⟨st2, hB2, hInv2, hM2⟩ := vRun_sound env hCache f (n - n / 2) hInv1 hM1 hRun
        have hAll := boot0Steps_trans hB1 hB2
        rw [show n / 2 + (n - n / 2) = n by omega] at hAll
        exact ⟨st2, hAll, hInv2, hM2⟩

/-! ## 3. Closed-Term `decide` Certificates & Public `fiveCore_val_copy_vk_symbolic` (`<= std3`) -/

private theorem vkFCache_valid : FCacheValid (fun _ => true) vkFCache :=
  fCachePopTree_valid (fun _ => true) vkCopyRanges (.leaf none) (fCacheEmpty_valid _)

private theorem vCheckKey_0 : vCheckKey ⟨0, by decide⟩ = true := by decide
private theorem vCheckKey_1 : vCheckKey ⟨1, by decide⟩ = true := by decide
private theorem vCheckKey_2 : vCheckKey ⟨2, by decide⟩ = true := by decide
private theorem vCheckKey_3 : vCheckKey ⟨3, by decide⟩ = true := by decide

private theorem vCheckKey_all (k : Fin 4) : vCheckKey k = true := by
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ => exact vCheckKey_0
  | 1, _ => exact vCheckKey_1
  | 2, _ => exact vCheckKey_2
  | 3, _ => exact vCheckKey_3

private theorem vkPkWordsNat_byte_eq (k : Fin 4) :
    ∀ i < 32,
      (BitVec.ofNat 32 ((vkPkWordsNat k).getD (i / 4) 0)).extractLsb' (8 * (i % 4)) 8 =
        (bao1xBoot0Pubkeys k).pk.extractLsb' (8 * i) 8 := by
  have hChk : ∀ (kv : Nat) (hkv : kv < 4)
      (hAll : ((List.range 32).all fun j =>
        (BitVec.ofNat 32 ((vkPkWordsNat ⟨kv, hkv⟩).getD (j / 4) 0)).extractLsb' (8 * (j % 4)) 8 ==
          (bao1xBoot0Pubkeys ⟨kv, hkv⟩).pk.extractLsb' (8 * j) 8) = true),
      ∀ i < 32,
        (BitVec.ofNat 32 ((vkPkWordsNat ⟨kv, hkv⟩).getD (i / 4) 0)).extractLsb' (8 * (i % 4)) 8 =
          (bao1xBoot0Pubkeys ⟨kv, hkv⟩).pk.extractLsb' (8 * i) 8 := by
    intro kv hkv hAll i hi; simp only [List.all_eq_true, List.mem_range,
      beq_iff_eq] at hAll; exact hAll i hi
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ => exact hChk 0 (by decide) (by decide)
  | 1, _ => exact hChk 1 (by decide) (by decide)
  | 2, _ => exact hChk 2 (by decide) (by decide)
  | 3, _ => exact hChk 3 (by decide) (by decide)

private theorem vkPkWordsNat_lt (k : Fin 4) : ∀ j < 8, (vkPkWordsNat k).getD j 0 < FUnk := by
  have hChk : ∀ (kv : Nat) (hkv : kv < 4)
      (hAll : ([0, 1, 2, 3, 4, 5, 6,
        7].all fun j => decide ((vkPkWordsNat ⟨kv, hkv⟩).getD j 0 < FUnk)) = true),
      ∀ j < 8, (vkPkWordsNat ⟨kv, hkv⟩).getD j 0 < FUnk := by
    intro kv hkv hAll j hj
    simp only [List.all_eq_true, decide_eq_true_eq] at hAll
    exact hAll j (by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ => exact hChk 0 (by decide) (by decide)
  | 1, _ => exact hChk 1 (by decide) (by decide)
  | 2, _ => exact hChk 2 (by decide) (by decide)
  | 3, _ => exact hChk 3 (by decide) (by decide)

private theorem vk_loadByte_of_loadWord {d : Mem 32} {base : BitVec 32} {w : BitVec 32}
    (hW : Mem.loadInt d base 4 = some (w.toNat : Int)) (off : Nat) (hOff : off < 4) :
    memLoadU8 d (base + BitVec.ofNat 32 off) (UInt8.ofBitVec (w.extractLsb' (8 * off) 8)) := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hW
  change (([0, 1, 2,
    3].map fun j => d.get? (base + BitVec.ofNat 32 j)).mapM id).map Int.ofBytes = _ at hW
  cases h0 : d.get? (base + BitVec.ofNat 32 0) with
  | none =>
    simp only [List.map_cons, List.map_nil, h0, List.mapM_cons, id_eq, Option.pure_def,
      Option.bind_eq_bind, Option.bind_none, Option.map_none] at hW; cases hW
  | some b0 =>
    cases h1 : d.get? (base + BitVec.ofNat 32 1) with
    | none =>
      simp only [List.map_cons, List.map_nil, h0, h1, List.mapM_cons, id_eq, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none] at hW; cases hW
    | some b1 =>
      cases h2 : d.get? (base + BitVec.ofNat 32 2) with
      | none =>
        simp only [List.map_cons, List.map_nil, h0, h1, h2, List.mapM_cons, id_eq, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none] at hW; cases hW
      | some b2 =>
        cases h3 : d.get? (base + BitVec.ofNat 32 3) with
        | none =>
          simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, List.mapM_cons, id_eq,
            Option.pure_def,
            Option.bind_eq_bind, Option.bind_some, Option.bind_none,
              Option.map_none] at hW; cases hW
        | some b3 =>
          simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, List.mapM_cons, List.mapM_nil,
            id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Option.some.injEq, Int.ofBytes, List.foldr_cons, List.foldr_nil] at hW
          have hWnat : w.toNat =
            b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by omega
          have hByte : ∀ (b : UInt8) (k : Nat), d.get? (base + BitVec.ofNat 32 k) = some b →
              b.toNat = (w.extractLsb' (8 * k) 8).toNat →
              memLoadU8 d (base + BitVec.ofNat 32 k) (UInt8.ofBitVec (w.extractLsb' (8 * k) 8)) :=
                by
            intro b k hG hEq; unfold memLoadU8
            rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
            simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hG,
              List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind,
              Option.bind_some, Option.map_some, Option.some.injEq, Int.ofBytes, List.foldr_cons,
              List.foldr_nil, Int.zero_mul, Int.zero_add]
            exact congrArg Int.ofNat hEq
          have hb0 : b0.toNat < 256 := b0.toBitVec.isLt; have hb1 : b1.toNat < 256 :=
            b1.toBitVec.isLt
          have hb2 : b2.toNat < 256 := b2.toBitVec.isLt; have hb3 : b3.toNat < 256 :=
            b3.toBitVec.isLt
          match off, hOff with
          | 0, _ => exact hByte b0 0 h0 (by simp [BitVec.extractLsb'_toNat, hWnat])
          | 1, _ =>
              exact hByte b1 1 h1 (by
              simp [BitVec.extractLsb'_toNat, hWnat,
              Nat.shiftRight_eq_div_pow]; omega)
          | 2, _ =>
              exact hByte b2 2 h2 (by
              simp [BitVec.extractLsb'_toNat, hWnat,
              Nat.shiftRight_eq_div_pow]; omega)
          | 3, _ =>
              exact hByte b3 3 h3 (by
              simp [BitVec.extractLsb'_toNat, hWnat,
              Nat.shiftRight_eq_div_pow]; omega)

private theorem vExtIdxTree_all_iff {p : Nat → Bool}
    (h : vExtIdxTree.all p = true) : ∀ i < 40, p i = true := by
  simp only [vExtIdxTree, FChunks.all, Bool.and_eq_true, List.all_eq_true] at h
  intro i hi
  by_cases h8 : i < 8
  · exact h.1.1 i (by match i, h8 with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => simp)
  · by_cases h16 : i < 16
    · exact h.1.2 i (by
        have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨
          i = 15 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    · by_cases h24 : i < 24
      · exact h.2.1.1 i (by
          have : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨
            i = 23 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      · by_cases h32 : i < 32
        · exact h.2.1.2 i (by
            have : i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨
              i = 31 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
        · exact h.2.2 i (by
            have : i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨
              i = 39 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)

private theorem v_foldListR_cons (acc : FR32) (p : Nat × Nat) (xs : List (Nat × Nat)) :
    fFoldListR acc (p :: xs) = fFoldListR (acc.set p.1 p.2) xs := by
  rw [fFoldListR]

private theorem v_addr_div4_mod4 (base : BitVec 32) (i : Nat) (hi : i < 32) :
    base + BitVec.ofNat 32 (4 * (i / 4)) + BitVec.ofNat 32 (i % 4) =
      base + BitVec.ofNat 32 i := by
  rw [BitVec.add_assoc]; apply congrArg (base + ·); apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * (i / 4) < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : i % 4 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 4 * (i / 4) + i % 4 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 32)]
  omega

private theorem vSymHiTree_ok :
    vSymHiTree.all (fun p => (p.1 == 3599 && p.2 == 1) ||
      (3600 ≤ p.1 && p.1 < 3640 && p.2 == FUnk + 1 + (p.1 - 3600))) = true := by decide

private theorem vInitState_matches (k : Fin 4) {st : MmioState 32} {w : Nat → BitVec 32}
    (hPc : st.mach.pc = pc64 0x6000_ad70#32)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hS0 : st.mach.data.regs.get .s0 = 0#32)
    (hS8 : st.mach.data.regs.get .s8 = 0x611f_f9ec#32)
    (hS11 : st.mach.data.regs.get .s11 = BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val))
    (hLo2 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 2)) 4 = some 0)
    (hLo3 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 3)) 4 = some 0)
    (hLo5 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 5)) 4 =
      some 0x6100_6000)
    (hLo6 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6)) 4 =
      some 0x6100_6000)
    (hLo7 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 7)) 4 =
      some 0x6104_6000)
    (hLo6144 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6144)) 4 =
      some 0x40000)
    (hLo6145 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6145)) 4 =
      some 0)
    (hTag : Mem.loadInt st.mach.data.dmem 0x611f_f83c#32 4 = some 1)
    (hwIn : ∀ i < 40,
      memLoadU32 st.mach.data.dmem (0x611f_f840#32 + BitVec.ofNat 32 (4 * i)) (w i)) :
    VStateMatches st.tick w (vInitState k) st := by
  refine ⟨show 0x6000_ad70 < FUnk by decide, hPc, (Nat.add_zero _).symm, ?_, ?_, ?_⟩
  · dsimp only [vInitState, mkFSnapTree, fFoldTreeR]
    rw [v_foldListR_cons, v_foldListR_cons, v_foldListR_cons, v_foldListR_cons]
    dsimp only [fFoldListR]
    have hBase : ∀ r : Reg, ∀ v,
      vValToOpt w (FR32.empty.get r.toFin.val) = some v → st.mach.data.regs.get r = v := by
      intro r v hv; by_cases h0 : r.toFin.val = 0
      · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx
        have hZ : vValToOpt w (FR32.empty.get Reg.x0.toFin.val) = some 0#32 := rfl
        rw [hZ] at hv; rw [← Option.some.inj hv]; exact regFile_get_x0 _
      · have hU : FR32.empty.get r.toFin.val = FUnk := by
          have : ∀ i < 32, i ≠ 0 → FR32.empty.get i = FUnk := by
            intro i hi hne; match i, hi, hne with
            | 0, _, hne => exact absurd rfl hne
            | 1,_,_|2,_,_|3,_,_|4,_,_|5,_,_|6,_,_|7,_,_|8,_,_|9,_,_|10,_,_|11,_,_|12,_,_|13,_,_
            | 14,_,_|15,_,_
            | 16,_,_|17,_,_|18,_,_|19,_,_|20,_,_|21,_,_|22,_,_|23,_,_|24,_,_|25,_,_|26,_,_|27,_,_
            | 28,_,_|29,_,_|30,_,_|31,_,_ => rfl
            | _ + 32, hi, _ => omega
          exact this r.toFin.val r.toFin.isLt h0
        rw [hU, vValToOpt_unk] at hv; cases hv
    have hSetR : ∀ (acc : FR32) (idx val : Nat), idx < 32 →
        (∀ r : Reg, ∀ v, vValToOpt w (acc.get r.toFin.val) = some v → st.mach.data.regs.get r = v) →
        (∀ r : Reg, r.toFin.val = idx → ∀ v,
          vValToOpt w val = some v → st.mach.data.regs.get r = v) →
        (∀ r : Reg, ∀ v,
          vValToOpt w ((acc.set idx val).get r.toFin.val) = some v → st.mach.data.regs.get r = v) :=
          by
      intro acc idx val hLt hAcc hOne r v hv
      rw [fr32_get_set _ idx r.toFin.val val hLt r.toFin.isLt] at hv
      by_cases h0 : r.toFin.val = 0
      · simp only [h0, ↓reduceIte] at hv
        have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx
        have hZ : vValToOpt w 0 = some 0#32 := rfl
        rw [hZ] at hv; rw [← Option.some.inj hv]; exact regFile_get_x0 _
      · simp only [h0, ↓reduceIte] at hv
        by_cases hEq : r.toFin.val = idx
        · simp only [hEq, ↓reduceIte] at hv; exact hOne r hEq v hv
        · simp only [hEq, ↓reduceIte] at hv; exact hAcc r v hv
    exact hSetR _ 27 (0x6000_00bc + 36 * k.val) (by decide)
      (hSetR _ 24 0x611f_f9ec (by decide)
        (hSetR _ 8 0 (by decide) (hSetR _ 2 0x611f_f42c (by decide) hBase
        (fun r hr v hv => by
          have hrx : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst hrx
          rw [vValToOpt_lt (show 0x611f_f42c < FUnk by decide)] at hv
          rw [← Option.some.inj hv]; exact hSp))
        (fun r hr v hv => by
          have hrx : r = .s0 := Reg.toFin_inj.mp (Fin.ext hr); subst hrx
          rw [vValToOpt_lt (show 0 < FUnk by decide)] at hv
          rw [← Option.some.inj hv]; exact hS0))
        (fun r hr v hv => by
          have hrx : r = .s8 := Reg.toFin_inj.mp (Fin.ext hr); subst hrx
          rw [vValToOpt_lt (show 0x611f_f9ec < FUnk by decide)] at hv
          rw [← Option.some.inj hv]; exact hS8))
      (fun r hr v hv => by
        have hrx : r = .s11 := Reg.toFin_inj.mp (Fin.ext hr); subst hrx
        have hKLt : 0x6000_00bc + 36 * k.val < FUnk := by have := k.isLt; change _ < 2 ^ 32; omega
        rw [vValToOpt_lt hKLt] at hv; rw [← Option.some.inj hv]
        rw [hS11]; apply BitVec.eq_of_toNat_eq
        have h1 : (BOOT0_START + 0xbc#32).toNat = 0x6000_00bc := by decide
        have hk4 := k.isLt
        rw [bv32_add_ofNat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKLt]; omega)
  · dsimp only [vInitState, mkFSnapTree, fFoldTreeT]
    have hLoOk : ∀ p ∈ [(2, 0), (3, 0), (5, 0x6100_6000), (6, 0x6100_6000), (7, 0x6104_6000),
      (6144, 0x40000), (6145, 0)],
        p.1 < 4 ^ 7 ∧ ∀ v, vValToOpt w p.2 = some v →
          Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * p.1)) 4 =
            some (v.toNat : Int) := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, fun v hv => by
          rw [vValToOpt_lt (show 0 < FUnk by decide)] at hv; rw [← Option.some.inj hv]
          exact hLo2⟩
      · exact ⟨by decide, fun v hv => by
          rw [vValToOpt_lt (show 0 < FUnk by decide)] at hv; rw [← Option.some.inj hv]
          exact hLo3⟩
      · exact ⟨by decide, fun v hv => by
          rw [vValToOpt_lt (show 0x6100_6000 < FUnk by decide)] at hv; rw [← Option.some.inj hv]
          exact hLo5⟩
      · exact ⟨by decide, fun v hv => by
          rw [vValToOpt_lt (show 0x6100_6000 < FUnk by decide)] at hv; rw [← Option.some.inj hv]
          exact hLo6⟩
      · exact ⟨by decide, fun v hv => by
          rw [vValToOpt_lt (show 0x6104_6000 < FUnk by decide)] at hv; rw [← Option.some.inj hv]
          exact hLo7⟩
      · exact ⟨by decide, fun v hv => by
          rw [vValToOpt_lt (show 0x40000 < FUnk by decide)] at hv; rw [← Option.some.inj hv]
          exact hLo6144⟩
      · exact ⟨by decide, fun v hv => by
          rw [vValToOpt_lt (show 0 < FUnk by decide)] at hv; rw [← Option.some.inj hv]
          exact hLo6145⟩
    have hSetL : ∀ (l : List (Nat × Nat)) (acc : FSram),
        (∀ i v, i < 4 ^ 7 → vValToOpt w (acc.get 7 i) = some v →
          Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * i)) 4 =
            some (v.toNat : Int)) →
        (∀ p ∈ l, p.1 < 4 ^ 7 ∧ ∀ v, vValToOpt w p.2 = some v →
          Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * p.1)) 4 =
            some (v.toNat : Int)) →
        ∀ i v,
          i < 4 ^ 7 →
          vValToOpt w ((fFoldListT (fun t p => t.set 7 p.1 p.2) acc l).get 7 i) = some v →
          Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * i)) 4 =
            some (v.toNat : Int) := by
      intro l; induction l with
      | nil => intro acc h _; exact h
      | cons p rest ih =>
        intro acc hAcc hMem
        have hp := hMem p (List.mem_cons_self ..)
        have h1 : ∀ i v, i < 4 ^ 7 → vValToOpt w ((acc.set 7 p.1 p.2).get 7 i) = some v →
            Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * i)) 4 =
              some (v.toNat : Int) := by
          intro i v hi hv
          by_cases hEq : p.1 = i
          · subst hEq; rw [Tree4.get_set_same] at hv; exact hp.2 v hv
          · rw [Tree4.get_set_ne 7 _ p.1 i _ hp.1 hi hEq] at hv; exact hAcc i v hi hv
        unfold fFoldListT
        cases hs : acc.set 7 p.1 p.2 with
        | leaf u => rw [hs] at h1; exact ih _ h1 (fun q hq => hMem q (List.mem_cons_of_mem _ hq))
        | node c0 c1 c2 c3 =>
            rw [hs] at h1; exact ih _ h1 (fun q hq => hMem q (List.mem_cons_of_mem _ hq))
    exact hSetL _ (.leaf FUnk) (fun i _ _ hv => by
      have hU : Tree4.get 7 (Tree4.leaf FUnk) i = FUnk := rfl
      rw [hU, vValToOpt_unk] at hv; cases hv) hLoOk
  · dsimp only [vInitState, mkFSnapTree]
    have hHiOne : ∀ (p : Nat × Nat),
        ((p = (3599, 1)) ∨ (∃ j < 40, p = (3600 + j, FUnk + 1 + j))) →
        p.1 < 4 ^ 6 ∧ ∀ v, vValToOpt w p.2 = some v →
          Mem.loadInt st.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * p.1)) 4 =
            some (v.toNat : Int) := by
      intro p hp; rcases hp with rfl | ⟨j, hj, rfl⟩
      · exact ⟨by decide, fun v hv => by
          rw [vValToOpt_lt (show 1 < FUnk by decide)] at hv; rw [← Option.some.inj hv]
          exact hTag⟩
      · refine ⟨by change 3600 + j < 4096; omega, fun v hv => ?_⟩
        unfold vValToOpt at hv; rw [ite_eq_right (by omega), ite_eq_right (by simp; omega)] at hv
        rw [← Option.some.inj hv]
        have hSub : FUnk + 1 + j - FUnk - 1 = j := by omega
        rw [hSub]
        have hAddr : RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (3600 + j)) =
            0x611f_f840#32 + BitVec.ofNat 32 (4 * j) := by
          apply BitVec.eq_of_toNat_eq
          have h1 : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
          have h2 : (0x611f_f840#32 : BitVec 32).toNat = 0x611f_f840 := by decide
          rw [bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)]; omega
        rw [hAddr]; exact hwIn j hj
    have hTreeOk : ∀ (c : FChunks (Nat × Nat)) (acc : FSram),
        (∀ i v, i < 4 ^ 6 → vValToOpt w (acc.get 6 i) = some v →
          Mem.loadInt st.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * i)) 4 =
            some (v.toNat : Int)) →
        c.all (fun p => (p.1 == 3599 && p.2 == 1) ||
          (3600 ≤ p.1 && p.1 < 3640 && p.2 == FUnk + 1 + (p.1 - 3600))) = true →
        ∀ i v,
          i < 4 ^ 6 →
          vValToOpt w ((fFoldTreeT (fun t p => t.set 6 p.1 p.2) acc c).get 6 i) = some v →
          Mem.loadInt st.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * i)) 4 =
            some (v.toNat : Int) := by
      intro c; induction c with
      | leaf xs =>
        intro acc hAcc hAll
        unfold FChunks.all at hAll; simp only [List.all_eq_true] at hAll; unfold fFoldTreeT
        have hL : ∀ (l : List (Nat × Nat)) (t : FSram),
            (∀ i v, i < 4 ^ 6 → vValToOpt w (t.get 6 i) = some v →
              Mem.loadInt st.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * i)) 4 =
                some (v.toNat : Int)) →
            (∀ p ∈ l,
              ((p.1 == 3599 && p.2 == 1) ||
              (3600 ≤ p.1 && p.1 < 3640 && p.2 == FUnk + 1 + (p.1 - 3600))) = true) →
            ∀ i v,
              i < 4 ^ 6 →
              vValToOpt w ((fFoldListT (fun t p => t.set 6 p.1 p.2) t l).get 6 i) = some v →
              Mem.loadInt st.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * i)) 4 =
                some (v.toNat : Int) := by
          intro l; induction l with
          | nil => intro t ht _; exact ht
          | cons p rest ih =>
            intro t ht hm
            have hpB := hm p (List.mem_cons_self ..)
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpB
            have hpProp : p = (3599, 1) ∨ ∃ j < 40, p = (3600 + j, FUnk + 1 + j) := by
              rcases hpB with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
              · left; rcases p with ⟨a, b⟩; dsimp only at h1 h2; subst h1; subst h2; rfl
              · right; refine ⟨p.1 - 3600, by omega, ?_⟩
                rcases p with ⟨a, b⟩; dsimp only at h1 h2 h3; exact Prod.ext (by omega) h3
            have hp := hHiOne p hpProp
            have h1 : ∀ i v, i < 4 ^ 6 → vValToOpt w ((t.set 6 p.1 p.2).get 6 i) = some v →
                Mem.loadInt st.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * i)) 4 =
                  some (v.toNat : Int) := by
              intro i v hi hv
              by_cases hEq : p.1 = i
              · subst hEq; rw [Tree4.get_set_same] at hv; exact hp.2 v hv
              · rw [Tree4.get_set_ne 6 _ p.1 i _ hp.1 hi hEq] at hv; exact ht i v hi hv
            unfold fFoldListT
            cases hs : t.set 6 p.1 p.2 with
            | leaf u => rw [hs] at h1; exact ih _ h1 (fun q hq => hm q (List.mem_cons_of_mem _ hq))
            | node c0 c1 c2 c3 =>
                rw [hs] at h1; exact ih _ h1 (fun q hq => hm q (List.mem_cons_of_mem _ hq))
        exact hL xs acc hAcc hAll
      | node l r ihl ihr =>
        intro acc hAcc hAll
        unfold FChunks.all at hAll; simp only [Bool.and_eq_true] at hAll; unfold fFoldTreeT
        have h1 := ihl acc hAcc hAll.1
        cases hl : fFoldTreeT (fun t p => t.set 6 p.1 p.2) acc l with
        | leaf u => rw [hl] at h1; exact ihr _ h1 hAll.2
        | node c0 c1 c2 c3 => rw [hl] at h1; exact ihr _ h1 hAll.2
    exact hTreeOk vSymHiTree (.leaf FUnk) (fun i _ _ hv => by
      have hU : Tree4.get 6 (Tree4.leaf FUnk) i = FUnk := rfl
      rw [hU, vValToOpt_unk] at hv; cases hv) vSymHiTree_ok

public section

/-- **Reusable Symbolic `val_copy_vk` Transfer Theorem (`0x6000_ad70 → 0x6000_ae9a`, `<= std3`):**
Executes `857` real instructions (`479 + 1 + 377`) on arbitrary `A : ExtPoint` at `0x611f_f840`,
producing both `ValidateImageRun` discriminant gates (`stVkChk` at `0x6000_ae36` with `s4 = 1`,
`stAfterVk` at `0x6000_ae3a`) AND `MemHasVerifyingKey st'.mach.data.dmem 0x611f_f5c4
(bao1xBoot0Pubkeys k).pk`! -/
theorem fiveCore_val_copy_vk_symbolic (env : MmioEnv 32) {x : BitVec 32} (k : Fin 4)
    {st : MmioState 32} {A : ExtPoint}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_ad70#32)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hS0 : st.mach.data.regs.get .s0 = 0#32)
    (hS8 : st.mach.data.regs.get .s8 = 0x611f_f9ec#32)
    (hS11 : st.mach.data.regs.get .s11 = BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val))
    (hLo2 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 2)) 4 = some 0)
    (hLo3 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 3)) 4 = some 0)
    (hLo5 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 5)) 4 =
      some 0x6100_6000)
    (hLo6 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6)) 4 =
      some 0x6100_6000)
    (hLo7 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 7)) 4 =
      some 0x6104_6000)
    (hLo6144 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6144)) 4 =
      some 0x40000)
    (hLo6145 : Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6145)) 4 =
      some 0)
    (hTag : Mem.loadInt st.mach.data.dmem 0x611f_f83c#32 4 = some 1)
    (hDec : edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys k).pk) = some A)
    (hExt : MemHasExtPoint160 st.mach.data.dmem 0x611f_f840#32 A) :
    ∃ stVkChk stAfterVk st',
      Boot0Steps env 479 st stVkChk ∧
      stVkChk.mach.pc = pc64 0x6000_ae36#32 ∧
      stVkChk.mach.data.regs.get .s4 = 1#32 ∧
      Boot0Steps env 1 stVkChk stAfterVk ∧
      stAfterVk.mach.pc = pc64 0x6000_ae3a#32 ∧
      Boot0Steps env 377 stAfterVk st' ∧
      st'.mach.pc = pc64 0x6000_ae9a#32 ∧
      MemHasVerifyingKey st'.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys k).pk := by
  obtain ⟨w, hwIn, hwOut⟩ := memHasExtPoint160_extract40 hExt
  have hChk := vCheckKey_all k
  unfold vCheckKey at hChk
  cases hR1 : vRun vkFCache 10 479 (vInitState k) with
  | none => rw [hR1] at hChk; cases hChk
  | some s1 =>
    rw [hR1] at hChk; dsimp only at hChk
    split at hChk
    · cases hChk
    · rename_i hS1Cond
      have hS1Pc : s1.pc = 0x6000_ae36 := by
        by_cases h : s1.pc = 0x6000_ae36; exact h; exfalso; exact hS1Cond (by simp [bne_iff_ne, h])
      have hS1S4 : s1.regs.get 20 = 1 := by
        by_cases h : s1.regs.get 20 = 1; exact h; exfalso; exact hS1Cond (by simp [bne_iff_ne, h])
      cases hR2 : vRun vkFCache 2 1 s1 with
      | none => rw [hR2] at hChk; cases hChk
      | some s2 =>
        rw [hR2] at hChk; dsimp only at hChk
        split at hChk
        · cases hChk
        · rename_i hS2Cond
          have hS2Pc : s2.pc = 0x6000_ae3a := by
            by_cases h : s2.pc = 0x6000_ae3a; exact h; exfalso; exact hS2Cond (by
              simp [bne_iff_ne,
              h])
          cases hR3 : vRun vkFCache 10 377 s2 with
          | none => rw [hR3] at hChk; cases hChk
          | some s3 =>
            rw [hR3] at hChk; dsimp only at hChk
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hChk
            rcases hChk with ⟨⟨hS3Pc, hS3Pk⟩, hS3Ext⟩
            have hS3ExtAll := vExtIdxTree_all_iff hS3Ext
            have hM0 : VStateMatches st.tick w (vInitState k) st :=
              vInitState_matches k hPc hSp hS0 hS8 hS11 hLo2 hLo3 hLo5 hLo6 hLo7 hLo6144 hLo6145
                hTag hwIn
            obtain ⟨st1, hB1, hInv1, hM1⟩ := vRun_sound env vkFCache_valid 10 479 hInv hM0 hR1
            obtain ⟨st2, hB2, hInv2, hM2⟩ := vRun_sound env vkFCache_valid 2 1 hInv1 hM1 hR2
            obtain ⟨st3, hB3, _, hM3⟩ := vRun_sound env vkFCache_valid 10 377 hInv2 hM2 hR3
            have hPkW : ∀ j < 8, Mem.loadInt st3.mach.data.dmem
                (0x611f_f5c4#32 + BitVec.ofNat 32 (4 * j)) 4 =
                some ((BitVec.ofNat 32 ((vkPkWordsNat k).getD j 0)).toNat : Int) := by
              intro j hj
              have hEqW : s3.sramHi.get 6 (3441 + j) = (vkPkWordsNat k).getD j 0 :=
                hS3Pk j (by match j, hj with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => simp)
              have hAddr : 0x611f_f5c4#32 + BitVec.ofNat 32 (4 * j) =
                  RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (3441 + j)) := by
                apply BitVec.eq_of_toNat_eq
                have h1 : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
                have h2 : (0x611f_f5c4#32 : BitVec 32).toNat = 0x611f_f5c4 := by decide
                rw [bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)]; omega
              rw [hAddr]
              exact hM3.2.2.2.2.2 (3441 + j) _ (by change 3441 + j < 4096; omega)
                (by rw [hEqW, vValToOpt_lt (vkPkWordsNat_lt k j hj)])
            have hExtW : ∀ i < 40, memLoadU32 st3.mach.data.dmem
                (0x611f_f5c4#32 + 32#32 + BitVec.ofNat 32 (4 * i)) (w i) := by
              intro i hi
              have hEqW : s3.sramHi.get 6 (3449 + i) = FUnk + 1 + i :=
                beq_iff_eq.mp (hS3ExtAll i hi)
              have hAddr : 0x611f_f5c4#32 + 32#32 + BitVec.ofNat 32 (4 * i) =
                  RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (3449 + i)) := by
                rw [show (0x611f_f5c4#32 : BitVec 32) + 32#32 = 0x611f_f5e4#32 by decide]
                apply BitVec.eq_of_toNat_eq
                have h1 : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
                have h2 : (0x611f_f5e4#32 : BitVec 32).toNat = 0x611f_f5e4 := by decide
                rw [bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)]; omega
              rw [hAddr]
              exact hM3.2.2.2.2.2 (3449 + i) (w i) (by change 3449 + i < 4096; omega) (by
                rw [hEqW]; unfold vValToOpt
                rw [ite_eq_right (by omega), ite_eq_right (by simp; omega)]
                exact congrArg (fun j => some (w j)) (by omega))
            have hPk32 : memLoadPk32 st3.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys k).pk :=
              by
              intro i hi
              have hB := vk_loadByte_of_loadWord (hPkW (i / 4) (by omega)) (i % 4) (by omega)
              rw [v_addr_div4_mod4 0x611f_f5c4#32 i hi, vkPkWordsNat_byte_eq k i hi] at hB
              exact hB
            exact ⟨st1, st2, st3, hB1, by rw [hM1.2.1, hS1Pc],
              hM1.2.2.2.1 .s4 1#32 (by
                change vValToOpt w (s1.regs.get 20) =
                some 1#32; rw [hS1S4]; rfl),
              hB2, by rw [hM2.2.1, hS2Pc], hB3, by rw [hM3.2.1, hS3Pc],
              ⟨hPk32, A, hDec, hwOut st3.mach.data.dmem (0x611f_f5c4#32 + 32#32) hExtW⟩⟩

end -- public section

/-! ## 4. Tier-0 Axiom Hygiene Guard (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_val_copy_vk_symbolic'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_val_copy_vk_symbolic

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
