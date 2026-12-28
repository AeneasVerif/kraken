/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.MainPhase2Loop
import Kraken.RISCV.Regs

/-!
# Phase-2 Epilogue & Complete Core-0 Execution (`0x0 -> halt 0x924`, 825,175 Steps)

Completes the full binary verification of `p256_1core_xyzz_kg`:
1. **`p2_epil_exec`** (`0x8ea -> halt 0x924`, 1,330 steps): freezes `d_20`, conditionally negates
   according to the sign of `f_600 ∈ {-1, 1}`, pops stashed `X_mont` from `FIFO2`, multiplies
   `fe_mul_ip(X_mont, ZZ_raw⁻¹)` -> `x_affine`, freezes to canonical `[0, p256)`, samples
   `endClk = clks[1278]` from `x31`, computes 30-bit cycle delta `(endClk - startClk)`, pushes
   8-word `x_affine` to `FIFO2` and cycle delta to `FIFO3`, restores `sp`, and halts at `0x924`.
2. **`xyzzKg_core0_full_exec`** (`0x0 -> halt 0x924`, 825,175 steps): end-to-end Core-0 `XyzzExec`
   for ANY secret scalar `1 ≤ k < n256` and ANY 825,175-step clock schedule `clks`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Epilogue Specs, Static Checks & Full PC Trace (`0x8ea..0x924`, `0x0..0x924`) -/

noncomputable def p2EpilFrz1Pre : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x10 .x2 (.int64 0xac)⟩), (2, ⟨.ADD .x11 .x0 .x10⟩) ]

noncomputable def p2EpilCnegPre : List (Nat × Instr) :=
  [ (2, ⟨.SRLI .x12 .x12 31⟩), (2, ⟨.ADD .x11 .x0 .x10⟩) ]

noncomputable def p2Pop8Pre : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x10 .x0 .x2⟩), (2, ⟨.ADDI .x11 .x0 (.int64 8)⟩) ]

noncomputable def p2Pop8Body : List (Nat × Instr) :=
  [ (2, ⟨.SW .x13 ⟨.x10, .int64 0⟩⟩), (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩)
  , (2, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩) ]

noncomputable def p2MulPre : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x10 .x0 .x2⟩), (2, ⟨.ADDI .x12 .x2 (.int64 0xac)⟩) ]

noncomputable def p2ClkOutPre : List (Nat × Instr) :=
  [ (2, ⟨.SUB .x13 .x13 .x14⟩), (2, ⟨.SLLI .x13 .x13 2⟩)
  , (2, ⟨.SRLI .x13 .x13 2⟩), (2, ⟨.ADD .x10 .x0 .x2⟩) ]

private theorem p2_epil_checks :
    checkBioIoOp 0x8ea 2 (.ADD (fifoReg 1) .x0 .x15) = true ∧
    checkHalfSpecs 0x8ec p2EpilFrz1Pre = true ∧
    checkHalfSpecs 0x8f0 [(2, ⟨.JAL .x1 (.int64 (-544))⟩)] = true ∧
    checkBioIoOp 0x8f2 2 (.ADD .x12 .x0 (fifoReg 1)) = true ∧
    checkHalfSpecs 0x8f4 p2EpilCnegPre = true ∧
    checkHalfSpecs 0x8f8 [(2, ⟨.JAL .x1 (.int64 (-636))⟩)] = true ∧
    checkHalfSpecs 0x8fa p2Pop8Pre = true ∧
    checkBioIoOp 0x8fe 2 (.ADD .x13 .x0 (fifoReg 2)) = true ∧
    checkHalfSpecs 0x900 p2Pop8Body = true ∧
    checkHalfSpecs 0x906 [(2, ⟨.BNE .x11 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfSpecs 0x908 p2MulPre = true ∧
    checkHalfSpecs 0x90c [(2, ⟨.JAL .x1 (.int64 (-1746))⟩)] = true ∧
    checkHalfSpecs 0x90e [(2, ⟨.ADD .x11 .x0 .x10⟩)] = true ∧
    checkHalfSpecs 0x910 [(2, ⟨.JAL .x1 (.int64 (-576))⟩)] = true ∧
    checkBioIoOp 0x912 2 (.ADD .x13 .x0 .x31) = true ∧
    checkBioIoOp 0x914 2 (.ADD .x14 .x0 (fifoReg 3)) = true ∧
    checkHalfSpecs 0x916 p2ClkOutPre = true ∧
    checkHalfSpecs 0x91e [(2, ⟨.JAL .x1 (.int64 (-1970))⟩)] = true ∧
    checkBioIoOp 0x920 2 (.ADD (fifoReg 3) .x0 .x13) = true ∧
    checkHalfSpecs 0x922 [(2, ⟨.ADDI .x2 .x2 (.int64 0xd0)⟩)] = true := by decide +kernel

private theorem p2_pcs_pure_epil :
    checkPcsValidPureFast [0x8ec, 0x8ee, 0x8f0, 0x8f4, 0x8f6, 0x8f8, 0x8fa, 0x8fc,
      0x900, 0x902, 0x904, 0x906, 0x908, 0x90a, 0x90c, 0x90e, 0x910, 0x916, 0x918,
      0x91a, 0x91c, 0x91e, 0x922] = true := by decide +kernel

noncomputable def p2Pop8IterPcs : List (BitVec 32) :=
  [0x8fe#32, 0x900#32, 0x902#32, 0x904#32, 0x906#32]

noncomputable def p2EpilPcs : List (BitVec 32) :=
  [0x8ea#32, 0x8ec#32, 0x8ee#32, 0x8f0#32] ++ feFreezePcs ++
  [0x8f2#32, 0x8f4#32, 0x8f6#32, 0x8f8#32] ++ feCnegPPcs ++
  [0x8fa#32, 0x8fc#32] ++ repeatPcs 8 p2Pop8IterPcs ++
  [0x908#32, 0x90a#32, 0x90c#32] ++ feMulIpPcs ++
  [0x90e#32, 0x910#32] ++ feFreezePcs ++
  [0x912#32, 0x914#32, 0x916#32, 0x918#32, 0x91a#32, 0x91c#32, 0x91e#32] ++ push8X18Pcs ++
  [0x920#32, 0x922#32, 0x924#32]

noncomputable def phase2Pcs : List (BitVec 32) :=
  p2SetupPcs ++ p2SgLoopPcs ++ p2EpilPcs

noncomputable def xyzzKgFullPcs : List (BitVec 32) :=
  phase1Pcs ++ phase2Pcs

theorem p2EpilPcs_length : p2EpilPcs.length = 1330 := by
  have h1 : p2Pop8IterPcs.length = 5 := by decide
  simp only [p2EpilPcs, List.length_append, List.length_cons, List.length_nil,
    feFreezePcs_length, feCnegPPcs_length, repeatPcs_length, h1, feMulIpPcs_length,
    push8X18Pcs_length]

theorem phase2Pcs_length : phase2Pcs.length = 50640 := by
  simp only [phase2Pcs, List.length_append, p2SetupPcs_length, p2SgLoopPcs_length,
    p2EpilPcs_length]

theorem xyzzKgFullPcs_length : xyzzKgFullPcs.length = 825175 := by
  simp only [xyzzKgFullPcs, List.length_append, phase1Pcs_length, phase2Pcs_length]

/-! ## 2. FIFO2 8-Word Pop Loop (`0x8fe..0x908`) & BitVec Cycle Delta Helper -/

private theorem bv32_clk_delta (endClk startClk : BitVec 30) :
    ((((0#2 : BitVec 2) ++ endClk) - ((0#2 : BitVec 2) ++ startClk)) <<< 2) >>> 2 =
      (0#2 : BitVec 2) ++ (endClk - startClk) := by
  apply BitVec.eq_of_toNat_eq
  have he := endClk.isLt; have hs := startClk.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
    BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.zero_mod, Nat.zero_mul, Nat.zero_or]
  omega

private theorem prod4_exists {α β γ δ : Type} (p : α × β × γ × δ) :
    ∃ a b c d, p = (a, b, c, d) :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, rfl⟩

private theorem feCnegP_dOut_eq (d : Nat) (f6 v : Int) (hf : f6 = 1 ∨ f6 = -1)
    (hmod : (d : Int) % (p256 : Int) = (v * (constE0SgPZz : Int)) % (p256 : Int))
    (hdnz : d % p256 ≠ 0) :
    feCnegP (d % p256) (decide (f6 < 0)) =
      ((f6 * v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat := by
  have hdModN : ((d % p256 : Nat) : Int) = (v * (constE0SgPZz : Int)) % (p256 : Int) := by
    rw [Int.natCast_emod]; exact hmod
  have hmodLt : d % p256 < p256 := Nat.mod_lt _ p256_pos
  rcases hf with rfl | rfl
  · simp only [show ¬ ((1 : Int) < 0) by decide, decide_false, feCnegP, Bool.false_eq_true,
      ↓reduceIte, Int.one_mul]
    change d % p256 = ((v * (constE0SgPZz : Int)) % (p256 : Int)).toNat
    rw [← hdModN, Int.toNat_natCast]
  · simp only [show ((-1 : Int) < 0) by decide, decide_true, feCnegP, ↓reduceIte]
    have hneg1 : (-1 : Int) * v * (constE0SgPZz : Int) = -(v * (constE0SgPZz : Int)) := by grind
    rw [hneg1]
    change p256 - d % p256 = ((-(v * (constE0SgPZz : Int))) % (p256 : Int)).toNat
    have hnz : (v * (constE0SgPZz : Int)) % (p256 : Int) ≠ 0 := by
      rw [← hdModN]; intro h; exact hdnz (by omega)
    have hnegE : (-(v * (constE0SgPZz : Int))) % (p256 : Int) =
        (p256 : Int) - (v * (constE0SgPZz : Int)) % (p256 : Int) := by
      have h1 := @Int.neg_emod (v * (constE0SgPZz : Int)) (p256 : Int)
      have hndvd : ¬ ((p256 : Int) ∣ v * (constE0SgPZz : Int)) :=
        fun hd => hnz (Int.emod_eq_zero_of_dvd hd)
      rw [ite_eq_right hndvd] at h1
      have h2 : (p256 : Int).natAbs = p256 := rfl
      rw [h2] at h1; exact h1
    rw [hnegE, ← hdModN]; omega

private theorem p2_pop8_loop_exec :
    ∀ (n : Nat), 1 ≤ n → n ≤ 8 →
      ∀ {c₀ : BioCoreState} {sh₀ : BioSharedState}
        {regs : RegFile 32} {st : Fin 65 → BitVec 32} {ws : List (BitVec 32)},
        ws.length = n →
        XyzzRel c₀ sh₀ regs st 0x8fe →
        regs.get .x10 = sgSlotAddr (21 - n) →
        regs.get .x11 = BitVec.ofNat 32 n →
        (sh₀.fifos.get 2).entries = ws →
        ∃ c₁ sh₁ regs₁ ops,
          (∀ clks : List (BitVec 30), clks.length = 5 * n →
            XyzzExec c₀ sh₀ clks c₁ sh₁ ops (repeatPcs n p2Pop8IterPcs)) ∧
          XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st (21 - n) ws) 0x908 ∧
          (∀ r : Reg, r = .x2 → regs₁.get r = regs.get r) ∧
          (sh₁.fifos.get 2).entries = [] ∧
          (∀ fid : FifoId, fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc := p2_epil_checks; have hp := p2_pcs_pure_epil
  intro n
  induction n with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hk8 c₀ sh₀ regs st ws hwsLen hrel₀ h10 h11 hf2
    cases ws with
    | nil => simp at hwsLen
    | cons w rest =>
      have hrestLen : rest.length = k := by simpa using hwsLen
      -- `0x8fe`: pop `w` from FIFO2 into `x13`
      obtain ⟨cA, shA, eA, relA, hf2A, hoA⟩ := xyzz_fifoPop_ex (fid := 2)
        hc.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) hrel₀ hf2
      -- `0x900..0x906`: `sw x13, 0(x10); addi x10, x10, 4; addi x11, x11, -1`
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have hsub : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k :=
        bv32_sub1_nat k
      have hbd := sgSlotAddr_bounds (i := 21 - (k + 1)) (by omega)
      have hadd4 : sgSlotAddr (21 - (k + 1)) + 4#32 = sgSlotAddr (21 - k) := by
        unfold sgSlotAddr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      let st1 := stackSet st ⟨21 - (k + 1), by omega⟩ w
      have hst1 : ∀ h, stackSet st ⟨((sgSlotAddr (21 - (k + 1))).toNat - 0x0efc) / 4, h⟩ w = st1 :=
        fun h => by dsimp only [st1]; rw [sgSlotAddr_fin (by omega) h]
      let rA := regs.set .x13 w
      let rB := (rA.set .x10 (sgSlotAddr (21 - k))).set .x11 (BitVec.ofNat 32 k)
      have hx900 : execPureBlock rA st 0x900 p2Pop8Body =
          some (rB, st1, [.fetch 0x900#32 2, .store (sgSlotAddr (21 - (k + 1))) .W32,
                          .fetch 0x902#32 2, .fetch 0x904#32 2]) := by
        simp only [p2Pop8Body, execPureBlock, execPureOp, rB, rA, RegFile.get_set_same,
          RegFile.get_set_of_ne, h10, h11, h0i, BitVec.add_zero, hbd.1, hbd.2.1, hbd.2.2,
          and_self, ↓reduceDIte, hst1, h4i, hadd4, hsub, ne_eq, reduceCtorEq, not_false_eq_true,
          List.append_nil, List.cons_append, List.nil_append]
      have hctB := ctReach_cast
        (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide)
          hc.2.2.2.2.2.2.2.2.1 hx900)
        rfl (by rw [show 0x900 + instrsBytes p2Pop8Body = 0x906 by decide]) rfl
      have hlkB := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hx900
      have hfd06 := (fetchDecode_of_halfSpecs_head (by decide) (by decide)
        hc.2.2.2.2.2.2.2.2.2.1).1
      have hbrP : ∀ b, checkLeakValidPure [.fetch 0x906#32 2, .branch b] = true := fun b =>
        checkLeakValidPure_of_fetch_mem (pure_sublist (xs := [0x906]) hp (by decide)) (by
          intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> first | decide | trivial)
      cases k with
      | zero =>
        have hnil : rest = [] := List.eq_nil_of_length_eq_zero hrestLen
        subst hnil
        have hneF : (rB.get .x11 != rB.get .x0) = false := by
          dsimp only [rB]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide
        have hctBr := ctReach_cast
          (ct_step_branch (d := ⟨rB, mkXyzzKgMem st1, {}⟩) (tgt := 0x8fe) (taken := false)
            (by decide) (by decide) (by decide) hfd06
            (Or.inr (Or.inl ⟨.x11, .x0, -8, rfl, hneF, by decide⟩))) rfl rfl rfl
        have hLp : checkLeakValidPure ([.fetch 0x900#32 2, .store (sgSlotAddr (21 - 1)) .W32,
            .fetch 0x902#32 2, .fetch 0x904#32 2] ++ [.fetch 0x906#32 2, .branch false]) = true :=
              by
          rw [checkLeakValidPure_append, hlkB.1, hbrP false]; rfl
        obtain ⟨cB, shB, eB, relB, fB⟩ := xyzzExec_of_ctReach relA (hctB.trans hctBr) hLp
          (by decide) (by decide)
        have hstEq : st1 = stackWriteSlice st (21 - 1) [w] := by
          funext i; dsimp only [st1]; unfold stackSet stackWriteSlice
          by_cases hi : i = ⟨20, by decide⟩
          · subst hi; simp
          · have hne : ¬ (20 ≤ i.val ∧ i.val < 20 + [w].length) := by
              simp only [List.length_cons, List.length_nil]
              intro hc'; exact hi (Fin.ext (by dsimp; omega))
            rw [ite_eq_right hi, dite_eq_right hne]
        rw [hstEq] at relB
        have eAll := xyzz_seq_exec (xyzz_one_exec eA) eB
        have hEx := xyzz_exec_cast eAll (n' := 5 * 1) (pcs' := repeatPcs 1 p2Pop8IterPcs)
          (by simp [fetchPcsOfLeak])
          (by simp [repeatPcs, p2Pop8IterPcs, fetchPcsOfLeak])
        exact ⟨cB, shB, rB, _, hEx, relB, fun r hr => by subst hr; simp [rB, rA,
          RegFile.get_set_of_ne],
          by rw [fB, hf2A], fun fid hne => by rw [fB, hoA fid hne]⟩
      | succ k' =>
        have hneT : (rB.get .x11 != rB.get .x0) = true := by
          dsimp only [rB]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0, bne_iff_ne]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 32)] at this
          omega
        have hctBr := ctReach_cast
          (ct_step_branch (d := ⟨rB, mkXyzzKgMem st1, {}⟩) (tgt := 0x8fe) (taken := true)
            (by decide) (by decide) (by decide) hfd06
            (Or.inr (Or.inl ⟨.x11, .x0, -8, rfl, hneT, by decide⟩))) rfl rfl rfl
        have hLp : checkLeakValidPure ([.fetch 0x900#32 2, .store (sgSlotAddr (21 - (k' + 2))) .W32,
            .fetch 0x902#32 2, .fetch 0x904#32 2] ++ [.fetch 0x906#32 2, .branch true]) = true := by
          rw [checkLeakValidPure_append, hlkB.1, hbrP true]; rfl
        obtain ⟨cB, shB, eB, relB, fB⟩ := xyzzExec_of_ctReach relA (hctB.trans hctBr) hLp
          (by decide) (by decide)
        obtain ⟨cC, shC, rC, _, eC, relC, hpC, hf2C, hoC⟩ :=
          ih (by omega) (by omega) hrestLen relB
            (by simp [rB, RegFile.get_set_of_ne, RegFile.get_set_same])
            (by simp [rB, RegFile.get_set_same]) (by rw [fB, hf2A])
        have hstEq : stackWriteSlice st1 (21 - (k' + 1)) rest =
            stackWriteSlice st (21 - (k' + 2)) (w :: rest) := by
          funext i; dsimp only [st1]; unfold stackWriteSlice stackSet
          by_cases h1 : 21 - (k' + 1) ≤ i.val ∧ i.val < 21 - (k' + 1) + rest.length
          · have h2 : 21 - (k' + 2) ≤ i.val ∧ i.val < 21 - (k' + 2) + (w :: rest).length := by
              simp only [List.length_cons]; omega
            rw [dite_eq_left h1, dite_eq_left h2]
            have hidx : i.val - (21 - (k' + 2)) = (i.val - (21 - (k' + 1))) + 1 := by omega
            simp only [hidx, List.getElem_cons_succ]
          · by_cases h0 : i = ⟨21 - (k' + 2), by omega⟩
            · subst h0
              have h2 : 21 - (k' + 2) ≤ 21 - (k' + 2) ∧
                  21 - (k' + 2) < 21 - (k' + 2) + (w :: rest).length := by
                simp only [List.length_cons]; omega
              rw [dite_eq_right h1, ite_eq_left rfl, dite_eq_left h2]
              simp only [Nat.sub_self, List.getElem_cons_zero]
            · have h2 : ¬ (21 - (k' + 2) ≤ i.val ∧ i.val < 21 - (k' + 2) + (w :: rest).length) := by
                simp only [List.length_cons]; intro hc'; exact h0 (Fin.ext (by dsimp; omega))
              rw [dite_eq_right h1, ite_eq_right h0, dite_eq_right h2]
        rw [hstEq] at relC
        have eAll := xyzz_seq_exec (xyzz_seq_exec (xyzz_one_exec eA) eB) eC
        have hEx := xyzz_exec_cast eAll (n' := 5 * (k' + 2))
          (pcs' := repeatPcs (k' + 2) p2Pop8IterPcs)
          (by simp [fetchPcsOfLeak]; omega)
          (by
            rw [show repeatPcs (k' + 2) p2Pop8IterPcs =
              p2Pop8IterPcs ++ repeatPcs (k' + 1) p2Pop8IterPcs from rfl]
            simp [p2Pop8IterPcs, fetchPcsOfLeak])
        exact ⟨cC, shC, rC, _, hEx, relC,
          fun r hr => by rw [hpC r hr]; subst hr; simp [rB, rA, RegFile.get_set_of_ne],
          hf2C, fun fid hne => by rw [hoC fid hne, fB, hoA fid hne]⟩

/-! ## 3. Phase-2 Epilogue (`p2_epil_exec`, `0x8ea -> halt 0x924`, 1,330 Steps) -/

/-- Exact `XyzzExec` spec for the Phase-2 epilogue (`0x8ea -> halt 0x924`, 1,330 steps). -/
theorem p2_epil_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {X ZZ : Nat} {xMontWs : List (BitVec 32)} {startClk : BitVec 30}
    {clks : List (BitVec 30)}
    {d6 f6 g6 : Int} {m6 : DivstepMat}
    (hZZ : ZZ % p256 ≠ 0)
    (hiter : divstep2Iter safeGcdSteps600 1 (p256 : Int) ((toMont ZZ : Nat) : Int) = (d6, f6, g6,
      m6))
    (hxLen : xMontWs.length = 8) (hxMod : evalWords32 xMontWs % p256 = toMont X)
    (hcl : clks.length = 1330)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x8ea)
    (hsp : regs.get .x2 = sgSlotAddr 13)
    (h15 : regs.get .x15 = st ⟨34, by decide⟩)
    (hf600 : evalSignedStack st 31 3 (by decide) = f6)
    (hd600 : (evalWords32 (stackSlice st 56 8 (by decide)) : Int) % (p256 : Int) =
      (m6.v * (constE0SgPZz : Int)) % (p256 : Int))
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = xMontWs)
    (hf3 : (sh₀.fifos.get 3).entries = [0#2 ++ startClk]) :
    let dOut := ((f6 * m6.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat
    ∃ c₁ sh₁ ops xOutWs,
      XyzzExec c₀ sh₀ clks c₁ sh₁ ops p2EpilPcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x0924#32 ∧ XyzzKgImemLoaded sh₁.imems ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = xOutWs ∧
      xOutWs.length = 8 ∧
      evalWords32 xOutWs = (X * dOut) % p256 ∧
      evalWords32 xOutWs < p256 ∧
      (sh₁.fifos.get 3).entries = [0#2 ++ (clks.getD 1278 0#30 - startClk)] := by
  dsimp only
  have hc := p2_epil_checks; have hp := p2_pcs_pure_epil
  have hsg := safegcd_600_direct_zz_inv X ZZ hZZ d6 f6 g6 m6 hiter
  dsimp only at hsg
  -- `0x8ea`: push `x15` (`fTop`) to FIFO1
  obtain ⟨cA, shA, eA, relA, hf1A, hoA⟩ := xyzz_fifoPush_ex (fid := 1) hc.1
    (by decide) (by decide) hrel₀ (by rw [hf1]; decide)
  -- `0x8ec..0x8f0`: `fe_freeze(sp+172, sp+172)` (`dst = 56, src = 56`)
  have ha56 : sgSlotAddr 13 + (0xac : Int64).toBitVec.setWidth 32 = sgSlotAddr 56 := by decide
  let rB0 := (regs.set .x10 (sgSlotAddr 56)).set .x11 (sgSlotAddr 56)
  have hxEC : execPureBlock regs st 0x8ec p2EpilFrz1Pre =
      some (rB0, st, [.fetch 0x8ec#32 2, .fetch 0x8ee#32 2]) := by
    simp only [p2EpilFrz1Pre, execPureBlock, execPureOp, rB0, RegFile.get_x0, BitVec.zero_add,
      hsp, ha56, List.append_nil, List.cons_append, List.nil_append]
    rw [RegFile.get_set_same regs (by decide)]
  obtain ⟨cB0, shB0, eB0, relB0, fB0⟩ := xyzz_setup_and_jal (pc0 := 0x8ec) (pcJal := 0x8f0)
    (tgt := 0x6d0) (imm := -544) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.2.1 (pure_sublist hp (by decide)) hc.2.2.1
    (pure_sublist hp (by decide)) (by decide) relA _ hxEC
  obtain ⟨cB, shB, rB, dFrzWs, _, hdFrzLen, hdFrzEv, eB, relB, hpB, hf0B, hoB⟩ :=
    feFreeze_exec (dst := 56) (src := 56) (raPc :=
      0x8f2) (by decide) (by decide) (Or.inl (by decide))
      (by decide) (by decide) relB0
      (by simp [rB0, RegFile.get_set_of_ne, RegFile.get_set_same, sgSlotAddr])
      (by simp [rB0, RegFile.get_set_of_ne, RegFile.get_set_same, sgSlotAddr])
      (by simp [RegFile.get_set_same])
      (by rw [fB0, hoA 0 (by decide), hf0])
  let stB := stackWriteSlice st 56 dFrzWs
  -- `0x8f2`: pop `fTop` from FIFO1 into `x12`
  have hf1B : (shB.fifos.get 1).entries = [st ⟨34, by decide⟩] := by
    rw [hoB 1 (by decide), fB0, hf1A, hf1, h15]; rfl
  obtain ⟨cC0, shC0, eC0, relC0, hf1C0, hoC0⟩ := xyzz_fifoPop_ex (fid := 1) hc.2.2.2.1
    (by decide) (by decide) (by decide) relB hf1B
  -- `0x8f4..0x8f8`: `srli a2, a2, 31; mv a1, a0; jal fe_cneg_p`
  have hB10 : rB.get .x10 = sgSlotAddr 56 := by
    rw [hpB .x10 (by simp)]; simp [rB0, RegFile.get_set_of_ne, RegFile.get_set_same]
  have hBsp : rB.get .x2 = sgSlotAddr 13 := by
    rw [hpB .x2 (by simp)]; simp [rB0, RegFile.get_set_of_ne, hsp]
  have hshr31 : (st ⟨34, by decide⟩) >>> 31 = if decide (f6 < 0) then 1#32 else 0#32 :=
    evalSignedStack_unit_top_shr31 (by decide) hsg.1 hf600
  let rC0 := ((rB.set .x12 (st ⟨34, by decide⟩)).set .x12
    (if decide (f6 < 0) then 1#32 else 0#32)).set .x11 (sgSlotAddr 56)
  have hxF4 : execPureBlock (rB.set .x12 (st ⟨34, by decide⟩)) stB 0x8f4 p2EpilCnegPre =
      some (rC0, stB, [.fetch 0x8f4#32 2, .fetch 0x8f6#32 2]) := by
    have hlt31 : (31 : Nat) < 32 := by decide
    have hshr31' : (st ⟨34, by decide⟩).ushiftRight 31 = if decide (f6 < 0) then 1#32 else 0#32 :=
      hshr31
    simp only [p2EpilCnegPre, execPureBlock, execPureOp, rC0, RegFile.get_x0, BitVec.zero_add,
      hlt31, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
    rw [RegFile.get_set_same rB (by decide), hshr31',
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hB10]
  obtain ⟨cC1, shC1, eC1, relC1, fC1⟩ := xyzz_setup_and_jal (pc0 := 0x8f4) (pcJal := 0x8f8)
    (tgt := 0x67c) (imm := -636) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.2.2.2.2.1 (pure_sublist hp (by decide)) hc.2.2.2.2.2.1
    (pure_sublist hp (by decide)) (by decide) relC0 _ hxF4
  have hstB56 : evalStack8 stB 56 (by decide) = evalStack8 st 56 (by decide) % p256 := by
    dsimp only [stB]; unfold evalStack8
    rw [stackSlice_writeSlice_same st 56 8 dFrzWs (by decide) hdFrzLen, hdFrzEv]; rfl
  obtain ⟨cC, shC, rC, dOutWs, hdOutLen, hdOutEv, eC, relC, hpC, fC⟩ :=
    feCnegP_exec (dst := 56) (raPc := 0x8fa) (s := .stack 56 (by decide))
      (neg := decide (f6 < 0)) (by decide) (Or.inl rfl)
      (by rw [MemSrc.eval_stack, hstB56]; exact Nat.mod_lt _ p256_pos)
      (by decide) (by decide) relC1
      (by simp [rC0, RegFile.get_set_of_ne, hB10, sgSlotAddr])
      (by simp [rC0, RegFile.get_set_of_ne, RegFile.get_set_same, MemSrc.baseAddr, sgSlotAddr])
      (by simp [rC0, RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_same])
  let stC := stackWriteSlice stB 56 dOutWs
  -- Verify `evalWords32 dOutWs = dOut`!
  have hdNz : evalWords32 (stackSlice st 56 8 (by decide)) % p256 ≠ 0 := by
    intro h0
    have hm0 : (m6.v * (constE0SgPZz : Int)) % (p256 : Int) = 0 := by
      rw [← hd600, ← Int.natCast_emod, h0]; rfl
    have hf0 : (f6 * m6.v * (constE0SgPZz : Int)) % (p256 : Int) = 0 := by
      rw [Int.mul_assoc, Int.mul_emod, hm0, Int.mul_zero, Int.zero_emod]
    have hinv := hsg.2.2.2.1
    change (ZZ * ((f6 * m6.v * (constE0SgPZz : Int)) % (p256 : Int)).toNat) % p256 = 1 at hinv
    rw [hf0] at hinv
    simp at hinv
  have hdOutEq : evalWords32 dOutWs =
      ((f6 * m6.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat := by
    rw [hdOutEv, MemSrc.eval_stack, hstB56]
    exact feCnegP_dOut_eq (evalWords32 (stackSlice st 56 8 (by decide))) f6 m6.v hsg.1 hd600 hdNz
  -- `0x8fa..0x908`: pop 8 words of `X_mont` from FIFO2 into `st[13..20]`
  have hCsp : rC.get .x2 = sgSlotAddr 13 := by
    rw [hpC .x2 (by simp)]; simp [rC0, RegFile.get_set_of_ne, hBsp]
  let rD0 := (rC.set .x10 (sgSlotAddr 13)).set .x11 8#32
  have hxFA : execPureBlock rC stC 0x8fa p2Pop8Pre =
      some (rD0, stC, [.fetch 0x8fa#32 2, .fetch 0x8fc#32 2]) := by
    simp only [p2Pop8Pre, execPureBlock, execPureOp, rD0, RegFile.get_x0, BitVec.zero_add,
      hCsp, List.append_nil, List.cons_append, List.nil_append]; rfl
  obtain ⟨cD0, shD0, eD0, relD0, fD0⟩ := xyzz_exec_pureBlock (pcEnd := 0x8fe) relC
    (by decide) (by decide) (by decide) (by decide) hc.2.2.2.2.2.2.1
    (pure_sublist hp (by decide)) hxFA
  have hf2D0 : (shD0.fifos.get 2).entries = xMontWs := by
    rw [fD0, fC, fC1, hoC0 2 (by decide), hoB 2 (by decide), fB0, hoA 2 (by decide), hf2]
  obtain ⟨cD, shD, rD, _, eD, relD, hpD, hf2D, hoD⟩ :=
    p2_pop8_loop_exec 8 (by decide) (by decide) hxLen relD0
      (by simp [rD0, RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [rD0, RegFile.get_set_same]) hf2D0
  let stD := stackWriteSlice stC 13 xMontWs
  -- `0x908..0x90c`: `fe_mul_ip(sp, sp+172)` (`dst = 13, s2 = .stack 56`)
  have hDsp : rD.get .x2 = sgSlotAddr 13 := by
    rw [hpD .x2 rfl]; simp [rD0, RegFile.get_set_of_ne, hCsp]
  let rE0 := (rD.set .x10 (sgSlotAddr 13)).set .x12 (sgSlotAddr 56)
  have hx908 : execPureBlock rD stD 0x908 p2MulPre =
      some (rE0, stD, [.fetch 0x908#32 2, .fetch 0x90a#32 2]) := by
    simp only [p2MulPre, execPureBlock, execPureOp, rE0, RegFile.get_set_of_ne, RegFile.get_x0,
      BitVec.zero_add, hDsp, ha56, ne_eq, reduceCtorEq, not_false_eq_true, List.append_nil,
      List.cons_append, List.nil_append]
  obtain ⟨cE0, shE0, eE0, relE0, fE0⟩ := xyzz_setup_and_jal (pc0 := 0x908) (pcJal := 0x90c)
    (tgt := 0x23a) (imm := -1746) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide))
    hc.2.2.2.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide)) (by decide) relD _ hx908
  obtain ⟨cE, shE, rE, mulWs, _, hmulLen, hmulEv, eE, relE, hpE, hf0E, hf2E, hoE⟩ :=
    feMulIp_exec (dst := 13) (raPc := 0x90e) (s2 := .stack 56 (by decide))
      (by decide) (by decide) (by decide) relE0
      (by simp [rE0, RegFile.get_set_of_ne, RegFile.get_set_same, sgSlotAddr])
      (by simp [rE0, RegFile.get_set_of_ne, RegFile.get_set_same, MemSrc.baseAddr, sgSlotAddr])
      (by simp [RegFile.get_set_same])
      (by rw [fE0, hoD 0 (by decide), fD0, fC, fC1, hoC0 0 (by decide), hf0B])
      (by rw [fE0, hf2D])
  let stE := stackWriteSlice stD 13 mulWs
  -- `0x90e..0x910`: `fe_freeze(sp, sp)` (`dst = 13, src = 13`)
  have hE10 : rE.get .x10 = sgSlotAddr 13 := by
    rw [hpE .x10 (by simp)]; simp [rE0, RegFile.get_set_of_ne, RegFile.get_set_same]
  have hEsp : rE.get .x2 = sgSlotAddr 13 := by
    rw [hpE .x2 (by simp)]; simp [rE0, RegFile.get_set_of_ne, hDsp]
  have hx90E : execPureBlock rE stE 0x90e [(2, ⟨.ADD .x11 .x0 .x10⟩)] =
      some (rE.set .x11 (sgSlotAddr 13), stE, [.fetch 0x90e#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, hE10, List.append_nil]
  obtain ⟨cF0, shF0, eF0, relF0, fF0⟩ := xyzz_setup_and_jal (pc0 := 0x90e) (pcJal := 0x910)
    (tgt := 0x6d0) (imm := -576) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide))
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide)) (by decide) relE _ hx90E
  obtain ⟨cF, shF, rF, xOutWs, _, hxOutLen, hxOutEv, eF, relF, hpF, hf0F, hoF⟩ :=
    feFreeze_exec (dst := 13) (src := 13) (raPc :=
      0x912) (by decide) (by decide) (Or.inl (by decide))
      (by decide) (by decide) relF0
      (by simp [RegFile.get_set_of_ne, hE10, sgSlotAddr])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same, sgSlotAddr])
      (by simp [RegFile.get_set_same]) (by rw [fF0, hf0E])
  let stF := stackWriteSlice stE 13 xOutWs
  -- Verify `evalWords32 xOutWs = (X * dOut) % p256`!
  have hxOutVal : evalWords32 xOutWs =
      (X * ((f6 * m6.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat) % p256 := by
    have hstD13 : evalStack8 stD 13 (by decide) = evalWords32 xMontWs := by
      dsimp only [stD]; unfold evalStack8
      rw [stackSlice_writeSlice_same stC 13 8 xMontWs (by decide) hxLen]
    have hstD56 : evalStack8 stD 56 (by decide) = evalWords32 dOutWs := by
      dsimp only [stD, stC]; unfold evalStack8
      rw [stackSlice_writeSlice_disj stC 13 56 8 xMontWs (by decide) (by rw [hxLen]; omega),
        stackSlice_writeSlice_same stB 56 8 dOutWs (by decide) hdOutLen]
    have hstE13 : evalStack8 stE 13 (by decide) = evalWords32 mulWs := by
      dsimp only [stE]; unfold evalStack8
      rw [stackSlice_writeSlice_same stD 13 8 mulWs (by decide) hmulLen]
    rw [hxOutEv, hstE13, hmulEv, MemSrc.eval_stack, hstD13, hstD56,
      feLazyMul_mod_eq_montMul (evalWords32_8_lt hxLen) (evalWords32_8_lt hdOutLen),
      hxMod, hdOutEq, Nat.mod_eq_of_lt hsg.2.2.1]
    exact hsg.2.2.2.2
  -- Prefix `0x8ea..0x912` has exact length 1278!
  have ePre := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_one_exec eA) eB0) eB) (xyzz_one_exec eC0)) eC1) eC) eD0) eD) eE0) eE) eF0) eF
  have hPreLen : (clks.take 1278).length = 1278 := by simp [hcl]
  have hExecPre := ePre (clks.take 1278) (by
    rw [hPreLen]; simp only [List.length_cons, List.length_nil, p2EpilFrz1Pre, p2EpilCnegPre,
      p2Pop8Pre, p2MulPre])
  -- `0x912`: `mv a3, x31` (`clkRead` at `clks[1278]`!)
  let endClk : BitVec 30 := clks.getD 1278 0#30
  have h1278 : 1278 < clks.length := by omega
  have hdrop1278 : clks.drop 1278 = endClk :: clks.drop 1279 := by
    have h1 := List.drop_eq_getElem_cons h1278
    have h2 : clks[1278]'h1278 = endClk := by
      simp [endClk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1278]
    rwa [h2] at h1
  obtain ⟨hv12, d12, hdec12, hsz12, hop12, hwf12⟩ :=
    bioIoOp_of_check hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hG1 := xyzz_step_clkRead (d := d12) (rd := .x13) endClk relF hv12 hdec12 hwf12 hop12
    (by decide) (by decide) (by rw [hsz12]; decide)
  rw [hsz12] at hG1
  let cG1 := { cF with pc := BitVec.ofNat 32 (0x912 + 2),
                       regs := cF.regs.set .x13 ((0#2 : BitVec 2) ++ endClk) }
  -- `0x914`: `mv a4, x19` (pop `0#2 ++ startClk` from FIFO3)
  have hf3F : (shF.fifos.get 3).entries = [0#2 ++ startClk] := by
    rw [hoF 3 (by decide), fF0, hoE 3 (by decide) (by decide), fE0, hoD 3 (by decide),
      fD0, fC, fC1, hoC0 3 (by decide), hoB 3 (by decide), fB0, hoA 3 (by decide), hf3]
  obtain ⟨cG2, shG2, eG2, relG2, hf3G2, hoG2⟩ := xyzz_fifoPop_ex (fid := 3)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) hG1.2 hf3F
  -- `0x916..0x91e`: compute cycle delta, `mv a0, sp; jal push8_x18`
  have hFsp : rF.get .x2 = sgSlotAddr 13 := by
    rw [hpF .x2 (by simp)]; simp [RegFile.get_set_of_ne, hEsp]
  let rG2 := (rF.set .x13 ((0#2 : BitVec 2) ++ endClk)).set .x14 ((0#2 : BitVec 2) ++ startClk)
  let delta : BitVec 32 := (0#2 : BitVec 2) ++ (endClk - startClk)
  have hrun916 : ∃ rH0 LH0, execPureBlock rG2 stF 0x916 p2ClkOutPre = some (rH0, stF, LH0) ∧
      rH0.get .x2 = sgSlotAddr 13 ∧ rH0.get .x10 = sgSlotAddr 13 ∧ rH0.get .x13 = delta := by
    simp only [p2ClkOutPre, execPureBlock, execPureOp, rG2, RegFile.get_set_same,
      RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, ne_eq,
      reduceCtorEq, not_false_eq_true]
    exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, hFsp],
      by simp [RegFile.get_set_same, hFsp],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same, delta, bv32_clk_delta]⟩
  obtain ⟨rH0, LH0, hex916, hH0sp, hH010, hH013⟩ := hrun916
  obtain ⟨cH0, shH0, eH0, relH0, fH0⟩ := xyzz_setup_and_jal (pc0 := 0x916) (pcJal := 0x91e)
    (tgt := 0x16c) (imm := -1970) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide))
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide)) (by decide) relG2 _ hex916
  have hf2H0 : (shH0.fifos.get 2).entries = [] := by
    rw [fH0, hoG2 2 (by decide), hoF 2 (by decide), fF0, hf2E]
  obtain ⟨cH, shH, rH, _, eH, relH, hpH, hf2H, hoH⟩ :=
    push8X18_exec (src := 13) (raPc := 0x920) (by decide) (by decide) (by decide) relH0
      (by simp [RegFile.get_set_of_ne, hH010, sgSlotAddr])
      (by simp [RegFile.get_set_same]) hf2H0
  -- `0x920`: `mv x19, a3` (push `delta` into FIFO3)
  have hf3H : (shH.fifos.get 3).entries = [] := by rw [hoH 3 (by decide), fH0, hf3G2]
  obtain ⟨cI, shI, eI, relI, hf3I, hoI⟩ := xyzz_fifoPush_ex (fid := 3)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) relH (by rw [hf3H]; decide)
  -- `0x922`: `addi sp, sp, 208`
  have hx922 : execPureBlock rH stF 0x922 [(2, ⟨.ADDI .x2 .x2 (.int64 0xd0)⟩)] =
      some (rH.set .x2 (rH.get .x2 + (0xd0 : Int64).toBitVec.setWidth 32), stF,
        [.fetch 0x922#32 2]) := by
    simp only [execPureBlock, execPureOp, List.append_nil]
  obtain ⟨cJ, shJ, eJ, relJ, fJ⟩ := xyzz_exec_pureBlock (pcEnd := 0x924) relI
    (by decide) (by decide) (by decide) (by decide)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (pure_sublist hp (by decide)) hx922
  -- `0x924`: `unimp` halt!
  have eTail := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_one_exec eG2) eH0) eH) (xyzz_one_exec eI)) eJ)
    (xyzz_one_exec fun clk => xyzz_step_halt clk relJ)
  have hExecTail := eTail (clks.drop 1279) (by simp [hcl, p2ClkOutPre])
  have hAll := (hExecPre.trans hG1.1).trans hExecTail
  have hClksEq : clks.take 1278 ++ [endClk] ++ clks.drop 1279 = clks := by
    rw [List.append_assoc, List.singleton_append, ← hdrop1278, List.take_append_drop]
  rw [hClksEq] at hAll
  have hPcsEq :
      [0x8ea#32] ++ ((blockPcs 0x8ec p2EpilFrz1Pre).map (BitVec.ofNat 32) ++ [0x8f0#32]) ++
        feFreezePcs ++ [0x8f2#32] ++
        ((blockPcs 0x8f4 p2EpilCnegPre).map (BitVec.ofNat 32) ++ [0x8f8#32]) ++
        feCnegPPcs ++ (blockPcs 0x8fa p2Pop8Pre).map (BitVec.ofNat 32) ++
        repeatPcs 8 p2Pop8IterPcs ++
        ((blockPcs 0x908 p2MulPre).map (BitVec.ofNat 32) ++ [0x90c#32]) ++
        feMulIpPcs ++
        ((blockPcs 0x90e [(2, ⟨.ADD .x11 .x0 .x10⟩)]).map (BitVec.ofNat 32) ++ [0x910#32]) ++
        feFreezePcs ++ [0x912#32] ++
      ([0x914#32] ++ ((blockPcs 0x916 p2ClkOutPre).map (BitVec.ofNat 32) ++ [0x91e#32]) ++
        push8X18Pcs ++ [0x920#32] ++
        (blockPcs (0x920 + 2) [(2, ⟨.ADDI .x2 .x2 (.int64 0xd0)⟩)]).map (BitVec.ofNat 32) ++
        [0x924#32]) = p2EpilPcs := by
    simp only [p2EpilPcs, blockPcs, p2EpilFrz1Pre, p2EpilCnegPre, p2Pop8Pre, p2MulPre,
      p2ClkOutPre, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
  rw [hPcsEq] at hAll
  have hstF13 : stackSlice stF 13 8 (by decide) = xOutWs :=
    stackSlice_writeSlice_same stE 13 8 xOutWs (by decide) hxOutLen
  have hH13 : rH.get .x13 = delta := by
    rw [hpH .x13 (by simp), RegFile.get_set_of_ne _ (by decide), hH013]
  exact ⟨{ cJ with trapped := true }, shJ, _, xOutWs, hAll, rfl, relJ.2.2.2.1, relJ.1,
    by rw [fJ, hoI 0 (by decide), hoH 0 (by decide), fH0, hoG2 0 (by decide), hf0F],
    by rw [fJ, hoI 1 (by decide), hoH 1 (by decide), fH0, hoG2 1 (by decide), hoF 1 (by decide),
      fF0, hoE 1 (by decide) (by decide), fE0, hoD 1 (by decide), fD0, fC, fC1, hf1C0],
    by rw [fJ, hoI 2 (by decide), hf2H, hstF13],
    hxOutLen, hxOutVal, by rw [hxOutVal]; exact Nat.mod_lt _ p256_pos,
    by rw [fJ, hf3I, hf3H, hH13]; rfl⟩

/-! ## 4. Complete Core-0 Binary Execution (`xyzzKg_core0_full_exec`, 825,175 Steps) -/

/-- **Complete Core-0 Execution Theorem (`xyzzKg_core0_full_exec`, 825,175 steps):**
For ANY valid secret scalar `kWords` (`kWords.length = 8`, `1 ≤ k < n256`) and ANY clock schedule
`clks` of length `xyzzKgFullPcs.length = 825,175`, executing `p256_1core_xyzz_kg` on BIO Core 0
from `pc = 0#32` halts cleanly in `trapped = true` at `pc = 0x0924#32`, preserves
`XyzzKgImemLoaded`, drains `FIFO0/1` to `[]`, emits canonical 8-word `x_affine(k * G)` (`< p256`)
to `FIFO2`, and emits exact 30-bit cycle delta `0#2 ++ (clks.getD 825123 0#30 - clks.getD 4 0#30)`
to `FIFO3`! -/
theorem xyzzKg_core0_full_exec
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {kWords : List (BitVec 32)} {clks : List (BitVec 30)}
    (hkLen : kWords.length = 8)
    (hk1 : 1 ≤ evalWords32 kWords) (hkLt : evalWords32 kWords < n256)
    (hcl : clks.length = xyzzKgFullPcs.length)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none) (hPc : c₀.pc = 0#32)
    (hLoad : XyzzKgImemLoaded sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = kWords)
    (hF1 : (sh₀.fifos.get 1).entries = [])
    (hF2 : (sh₀.fifos.get 2).entries = [])
    (hF3 : (sh₀.fifos.get 3).entries = []) :
    ∃ c₁ sh₁ ops xOutWs,
      XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzKgFullPcs ∧
      c₁.trapped = true ∧
      c₁.pc = 0x0924#32 ∧
      XyzzKgImemLoaded sh₁.imems ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = xOutWs ∧
      xOutWs.length = 8 ∧
      evalWords32 xOutWs = (p256ScalarMul (evalWords32 kWords) Gx Gy).1 ∧
      evalWords32 xOutWs < p256 ∧
      (sh₁.fifos.get 3).entries =
        [0#2 ++ (clks.getD 825123 0#30 - clks.getD 4 0#30)] := by
  have hclN : clks.length = 825175 := hcl.trans xyzzKgFullPcs_length
  -- Phase 1 (`0x0 -> 0x81c`, 774,535 steps)
  obtain ⟨c1, sh1, r1, st1, ops1, X, ZZ, e1, rel1, sp1, hZZnz, hX1, hZZ1, hAffRel,
    f0_1, f1_1, f2_1, f3_1⟩ :=
    phase1_exec (clks := clks.take 774535) hkLen hk1 hkLt
      (by rw [List.length_take]; omega) hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  -- Phase 2 Setup (`0x81c -> 0x890`, 329 steps)
  obtain ⟨c2, sh2, r2, st2, ops2, e2, rel2, sp2, hg2, hf2s, hd2, he2, hm2,
    f0_2, f1_2, f2_2, f3_2⟩ :=
    p2_setup_exec rel1 sp1 hZZ1 f0_1 f1_1 f2_1
  -- Phase 2 20-Batch SafeGCD Loop (`0x890 -> 0x8ea`, 48,981 steps)
  have htoMontPos : 0 < toMont ZZ ∧ toMont ZZ < p256 := by
    refine ⟨?_, Nat.mod_lt _ p256_pos⟩
    by_cases htm0 : toMont ZZ = 0
    · exfalso
      have hmul : (ZZ * p256R * p256RInv) % p256 = 0 := by
        rw [Nat.mul_mod, show ZZ * p256R % p256 = toMont ZZ from rfl, htm0, Nat.zero_mul,
          Nat.zero_mod]
      rw [Nat.mul_assoc, Nat.mul_mod, p256R_mul_RInv, Nat.mul_one, Nat.mod_mod] at hmul
      exact hZZnz hmul
    · omega
  obtain ⟨d6, f6, g6, m6, h600⟩ :=
    prod4_exists (divstep2Iter safeGcdSteps600 1 (p256 : Int) ((toMont ZZ : Nat) : Int))
  obtain ⟨c3, sh3, r3, st3, ops3, e3, rel3, sp3, h15_3, hf600, hd600,
    f0_3, f1_3, f2_3, f3_3⟩ :=
    p2_sg_loop_exec htoMontPos.1 htoMontPos.2 20 (by decide) (by decide)
      (dk := 1) (fk := (p256 : Int)) (gk := (toMont ZZ : Int)) (mb := -1) (mk := DivstepMat.id)
      rfl (by decide) rel2 sp2 hm2 hf2s hg2
      (by rw [hd2]; simp [DivstepMat.id]) (by rw [he2]; simp [DivstepMat.id]) f0_2 f1_2
      d6 f6 g6 m6 h600
  -- Phase 2 Epilogue (`0x8ea -> halt 0x924`, 1,330 steps)
  let startClk : BitVec 30 := (clks.take 774535).getD 4 0#30
  have hstartEq : startClk = clks.getD 4 0#30 := by
    simp [startClk, List.getD_eq_getElem?_getD, show 4 < 774535 by decide,
      show 4 < clks.length by omega]
  have hf3_3' : (sh3.fifos.get 3).entries = [0#2 ++ startClk] := by
    rw [f3_3, f3_2, f3_1]
  have hxMod : evalWords32 (stackSlice st1 0 8 (by decide)) % p256 = toMont X := hX1
  obtain ⟨c4, sh4, ops4, xOutWs, e4, hTr, hPc4, hIm4, f0_4, f1_4, f2_4, hxOutLen, hxOutVal,
    hxOutLt, f3_4⟩ :=
    p2_epil_exec (clks := clks.drop 823845) hZZnz h600 (stackSlice_length ..) hxMod
      (by simp [hclN]) rel3 sp3 h15_3 hf600 hd600 f0_3 f1_3 (by rw [f2_3, f2_2]) hf3_3'
  -- Compose all 4 segments!
  have hSub20 : (20 - 20 : Nat) = 0 := rfl
  rw [hSub20] at e3
  have eMid := xyzz_seq_exec e2 e3
  have hExecMid := eMid ((clks.drop 774535).take 49310) (by
    have hlen : (sgLoopFromPcs 0 20).length = 48981 := by
      rw [← p2SgLoopPcs.eq_def]; exact p2SgLoopPcs_length
    rw [List.length_take, List.length_drop, hlen, hclN]; decide)
  have hAll := (e1.trans hExecMid).trans e4
  have hClksEq : clks.take 774535 ++ (clks.drop 774535).take 49310 ++ clks.drop 823845 = clks := by
    have h1 := (List.take_append_drop 49310 (clks.drop 774535)).symm
    rw [List.drop_drop] at h1
    have h2 : 774535 + 49310 = 823845 := rfl
    rw [h2] at h1
    rw [List.append_assoc, ← h1, List.take_append_drop]
  rw [hClksEq] at hAll
  have hPcsEq : phase1Pcs ++ (p2SetupPcs ++ sgLoopFromPcs 0 20) ++ p2EpilPcs = xyzzKgFullPcs := by
    simp only [xyzzKgFullPcs, phase2Pcs, p2SgLoopPcs, List.append_assoc]
  rw [hPcsEq] at hAll
  -- Final curve identity: `(X * dOut) % p256 = (p256ScalarMul k Gx Gy).1`
  have hsg := safegcd_600_direct_zz_inv X ZZ hZZnz d6 f6 g6 m6 h600
  dsimp only at hsg
  obtain ⟨xK, _, _, hxKLt, _, hxKEq, _⟩ := p256AffZMul_oddAdjust_x hk1 hkLt
  have hxFinal : evalWords32 xOutWs = (p256ScalarMul (evalWords32 kWords) Gx Gy).1 := by
    rw [hxOutVal, ← hxKEq]
    rw [← hxKEq] at hAffRel
    let dOut := ((f6 * m6.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat
    have hinv : (ZZ * dOut) % p256 = 1 := hsg.2.2.2.1
    calc (X * dOut) % p256
        = (X % p256 * (dOut % p256)) % p256 := Nat.mul_mod ..
      _ = ((ZZ * xK) % p256 * (dOut % p256)) % p256 := by rw [← hAffRel]
      _ = (ZZ * xK * dOut) % p256 := (Nat.mul_mod ..).symm
      _ = (xK * (ZZ * dOut)) % p256 := by rw [Nat.mul_comm ZZ xK, Nat.mul_assoc]
      _ = (xK % p256 * ((ZZ * dOut) % p256)) % p256 := Nat.mul_mod ..
      _ = xK % p256 := by rw [hinv, Nat.mul_one, Nat.mod_mod]
      _ = xK := Nat.mod_eq_of_lt hxKLt
  have hendEq : (clks.drop 823845).getD 1278 0#30 = clks.getD 825123 0#30 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hendEq, hstartEq] at f3_4
  exact ⟨c4, sh4, _, xOutWs, hAll, hTr, hPc4, hIm4, f0_4, f1_4, f2_4, hxOutLen,
    hxFinal, hxOutLt, f3_4⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
