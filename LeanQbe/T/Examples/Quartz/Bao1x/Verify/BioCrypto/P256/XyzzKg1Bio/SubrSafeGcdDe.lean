/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrSafeGcdMac
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
import Kraken.RISCV.Regs

/-!
# Constant-Time SafeGCD `(d, e)` Update Mod `p256` (`sg_update_de_p`, `0xa60..0xadc`)

Exact `XyzzExec` specification for `sg_update_de_p(a0 = dst, s0 = u, s1 = v)` (`0xa7c..0xa8a`,
calling `.Le14_de_mac` at `0xa60` and two `.Lde_p_fold` passes at `0xa8a`, 544 steps total,
0 FIFO I/O, 100% pure CT):
computes exact `sgUpdateDe2Fold p256Delta u.toInt v.toInt d e ∈ [0, 2^256)` congruent to
`u * d + v * e (mod p256)` at `st[dst .. dst + 7]` for both `dst = 56` (`d_new`) and in-place
`dst = 48` (`e`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Instruction Specs, Static Checks & PC Trace (`0xa60..0xadc`) -/

noncomputable def sgDeMacPreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x11 .x2 (.int64 108)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 140)⟩)
  , (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)
  , (2, ⟨.ADD .x27 .x0 .x10⟩) ]

noncomputable def sgDeMacPostSpecs : List (Nat × Instr) :=
  [ (4, ⟨.SW .x15 ⟨.x27, .int64 0⟩⟩), (2, ⟨.ADDI .x27 .x27 (.int64 4)⟩)
  , (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩) ]

noncomputable def sgDeFoldPreSpecs : List (Nat × Instr) :=
  [ (4, ⟨.ADDI .x11 .x0 (.int64 0xc9)⟩), (4, ⟨.ADDI .x12 .x0 (.int64 0x48)⟩)
  , (2, ⟨.ADDI .x9 .x0 (.int64 0)⟩), (2, ⟨.ADD .x26 .x0 .x10⟩) ]

noncomputable def sgDeFoldBodyA : List (Nat × Instr) :=
  [ (4, ⟨.ANDI .x13 .x12 (.int64 1)⟩), (4, ⟨.SUB .x13 .x0 .x13⟩)
  , (4, ⟨.XOR .x14 .x5 .x13⟩), (2, ⟨.SUB .x14 .x14 .x13⟩)
  , (4, ⟨.ANDI .x13 .x11 (.int64 1)⟩), (4, ⟨.SUB .x13 .x0 .x13⟩) ]

noncomputable def sgDeFoldBodyB : List (Nat × Instr) :=
  [ (2, ⟨.AND .x14 .x14 .x13⟩), (4, ⟨.SRAI .x3 .x14 31⟩)
  , (2, ⟨.LW .x13 ⟨.x10, .int64 0⟩⟩), (4, ⟨.SRAI .x4 .x9 31⟩)
  , (2, ⟨.ADD .x13 .x13 .x9⟩), (4, ⟨.SLTU .x27 .x13 .x9⟩) ]

noncomputable def sgDeFoldBodyC : List (Nat × Instr) :=
  [ (4, ⟨.ADD .x9 .x4 .x27⟩), (2, ⟨.ADD .x13 .x13 .x14⟩)
  , (4, ⟨.SLTU .x14 .x13 .x14⟩), (2, ⟨.ADD .x9 .x9 .x3⟩)
  , (2, ⟨.ADD .x9 .x9 .x14⟩), (2, ⟨.SW .x13 ⟨.x10, .int64 0⟩⟩) ]

noncomputable def sgDeFoldBodyD : List (Nat × Instr) :=
  [ (2, ⟨.SRLI .x12 .x12 1⟩), (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩), (2, ⟨.SRLI .x11 .x11 1⟩) ]

noncomputable def sgDeFoldEpilSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x10 .x0 .x26⟩), (2, ⟨.ADD .x5 .x0 .x9⟩) ]

private theorem de_checks_1 :
    checkHalfSpecs 0xa60 sgDeMacPreSpecs = true ∧
    checkHalfSpecs 0xa6a [(4, ⟨.JAL .x26 (.int64 (-148))⟩)] = true ∧
    checkHalfSpecs 0xa6e sgDeMacPostSpecs = true ∧
    checkHalfSpecs 0xa76 [(4, ⟨.BNE .x6 .x0 (.int64 (-12))⟩)] = true ∧
    checkHalfSpecs 0xa7a [(2, ⟨.JALR .x0 .x7 (.int64 0)⟩)] = true := by decide +kernel

private theorem de_checks_2 :
    checkHalfSpecs 0xa7c [(4, ⟨.JAL .x7 (.int64 (-28))⟩)] = true ∧
    checkHalfSpecs 0xa80 [(4, ⟨.JAL .x7 (.int64 10)⟩)] = true ∧
    checkHalfSpecs 0xa84 [(4, ⟨.JAL .x7 (.int64 6)⟩)] = true ∧
    checkHalfSpecs 0xa88 [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true ∧
    checkHalfSpecs 0xa8a sgDeFoldPreSpecs = true := by decide +kernel

private theorem de_checks_3 :
    checkHalfSpecs 0xa96 sgDeFoldBodyA = true ∧
    checkHalfSpecs 0xaac sgDeFoldBodyB = true ∧
    checkHalfSpecs 0xabe sgDeFoldBodyC = true ∧
    checkHalfSpecs 0xace sgDeFoldBodyD = true ∧
    checkHalfSpecs 0xad4 [(2, ⟨.BNE .x11 .x0 (.int64 (-62))⟩)] = true ∧
    checkHalfSpecs 0xad6 sgDeFoldEpilSpecs = true ∧
    checkHalfSpecs 0xada [(2, ⟨.JALR .x0 .x7 (.int64 0)⟩)] = true := by decide +kernel

private theorem de_pcs_pure_1 :
    checkPcsValidPureFast (blockPcs 0xa60 sgDeMacPreSpecs) = true ∧
    checkPcsValidPureFast [0xa6a] = true ∧
    checkPcsValidPureFast (blockPcs 0xa6e sgDeMacPostSpecs) = true ∧
    checkPcsValidPureFast [0xa76] = true ∧
    checkPcsValidPureFast [0xa7a] = true := by decide +kernel

private theorem de_pcs_pure_2 :
    checkPcsValidPureFast [0xa7c] = true ∧
    checkPcsValidPureFast [0xa80] = true ∧
    checkPcsValidPureFast [0xa84] = true ∧
    checkPcsValidPureFast [0xa88] = true ∧
    checkPcsValidPureFast (blockPcs 0xa8a sgDeFoldPreSpecs) = true := by decide +kernel

private theorem de_pcs_pure_3 :
    checkPcsValidPureFast (blockPcs 0xa96 sgDeFoldBodyA) = true ∧
    checkPcsValidPureFast (blockPcs 0xaac sgDeFoldBodyB) = true ∧
    checkPcsValidPureFast (blockPcs 0xabe sgDeFoldBodyC) = true ∧
    checkPcsValidPureFast (blockPcs 0xace sgDeFoldBodyD) = true ∧
    checkPcsValidPureFast [0xad4] = true ∧
    checkPcsValidPureFast (blockPcs 0xad6 sgDeFoldEpilSpecs) = true ∧
    checkPcsValidPureFast [0xada] = true := by decide +kernel

noncomputable def sgDeMacIterPcs : List (BitVec 32) :=
  [0xa6a#32] ++ sgMacStepPcs ++ (blockPcs 0xa6e sgDeMacPostSpecs).map (BitVec.ofNat 32) ++
  [0xa76#32]

noncomputable def sgDeMacPcs : List (BitVec 32) :=
  (blockPcs 0xa60 sgDeMacPreSpecs).map (BitVec.ofNat 32) ++
  repeatPcs 8 sgDeMacIterPcs ++ [0xa7a#32]

noncomputable def sgDeFoldIterPcs : List (BitVec 32) :=
  (blockPcs 0xa96 sgDeFoldBodyA).map (BitVec.ofNat 32) ++
  (blockPcs 0xaac sgDeFoldBodyB).map (BitVec.ofNat 32) ++
  (blockPcs 0xabe sgDeFoldBodyC).map (BitVec.ofNat 32) ++
  (blockPcs 0xace sgDeFoldBodyD).map (BitVec.ofNat 32) ++ [0xad4#32]

noncomputable def sgDeFoldPcs : List (BitVec 32) :=
  (blockPcs 0xa8a sgDeFoldPreSpecs).map (BitVec.ofNat 32) ++
  repeatPcs 8 sgDeFoldIterPcs ++
  (blockPcs 0xad6 sgDeFoldEpilSpecs).map (BitVec.ofNat 32) ++ [0xada#32]

noncomputable def sgUpdateDePPcs : List (BitVec 32) :=
  [0xa7c#32] ++ sgDeMacPcs ++ [0xa80#32] ++ sgDeFoldPcs ++ [0xa84#32] ++ sgDeFoldPcs ++ [0xa88#32]

theorem sgDeMacPcs_length : sgDeMacPcs.length = 190 := by
  have h1 : sgDeMacIterPcs.length = 23 := by decide
  simp only [sgDeMacPcs, List.length_append, List.length_map, blockPcs_length, repeatPcs_length,
    h1, List.length_cons, List.length_nil, sgDeMacPreSpecs]

theorem sgDeFoldPcs_length : sgDeFoldPcs.length = 183 := by
  have h1 : sgDeFoldIterPcs.length = 22 := by decide
  simp only [sgDeFoldPcs, List.length_append, List.length_map, blockPcs_length, repeatPcs_length,
    h1, List.length_cons, List.length_nil, sgDeFoldPreSpecs, sgDeFoldEpilSpecs]

theorem sgUpdateDePPcs_length : sgUpdateDePPcs.length = 560 := by
  simp only [sgUpdateDePPcs, List.length_append, sgDeMacPcs_length, sgDeFoldPcs_length,
    List.length_cons, List.length_nil]

/-! ## 2. Arithmetic Helpers & `.Le14_de_mac` (`0xa60..0xa7c`) -/

private theorem pure_ctrl_ok {pc : Nat} {ev : LeakEvent 32}
    (hp : checkPcsValidPureFast [pc] = true)
    (hsz : Nat)
    (hev : match ev with | .fetch _ _ | .store _ _ => False | _ => True) :
    checkLeakValidPure [.fetch (BitVec.ofNat 32 pc) hsz, ev] = true :=
  checkLeakValidPure_of_fetch_mem hp (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [BitVec.toNat_ofNat, List.mem_singleton]
      have hlt : pc < 2780 := by
        simp only [checkPcsValidPureFast, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq] at hp
        exact hp.1.1.2
      exact Nat.mod_eq_of_lt (by omega)
    · cases e <;> simp at hev ⊢)

private theorem stackSlice_succ_de (st : Fin 65 → BitVec 32) (base n : Nat)
    (h : base + (n + 1) ≤ 65) :
    stackSlice st base (n + 1) h =
      st ⟨base, by omega⟩ :: stackSlice st (base + 1) n (by omega) := by
  apply List.ext_getElem (by simp [stackSlice_length])
  intro i hi _
  rw [stackSlice_length] at hi
  rw [stackSlice_getElem _ _ _ _ hi]
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero]
    exact congrArg st (Fin.ext (by dsimp only; omega))
  | succ k =>
    simp only [List.getElem_cons_succ, stackSlice_getElem _ _ _ _ (by omega : k < n)]
    exact congrArg st (Fin.ext (by dsimp only; omega))

private theorem de_mac_loop_ct (cnt : Nat) {regs : RegFile 32} {st0 st : Fin 65 → BitVec 32}
    {dst idx : Nat} {u v : BitVec 32}
    (hcnt1 : 1 ≤ cnt) (hbound : idx + cnt ≤ 8) (hdst : dst = 48 ∨ (56 ≤ dst ∧ dst + 8 ≤ 65))
    (hdAg : ∀ j : Nat, idx ≤ j → (hj : j < 8) → st ⟨40 + j, by omega⟩ = st0 ⟨40 + j, by omega⟩)
    (heAg : ∀ j : Nat, idx ≤ j → (hj : j < 8) → st ⟨48 + j, by omega⟩ = st0 ⟨48 + j, by omega⟩)
    (h11 : regs.get .x11 = sgSlotAddr (40 + idx)) (h12 : regs.get .x12 = sgSlotAddr (48 + idx))
    (h27 : regs.get .x27 = sgSlotAddr (dst + idx))
    (h6 : regs.get .x6 = BitVec.ofNat 32 cnt) (h8 : regs.get .x8 = u) (h9 : regs.get .x9 = v)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc_lo : -(2 ^ 30 : Int) ≤ (regs.get .x5).toInt)
    (hc_hi : (regs.get .x5).toInt < (2 ^ 30 : Int)) :
    ∃ regs₁ st₁ L,
      -(2 ^ 30 : Int) ≤ (regs₁.get .x5).toInt ∧ (regs₁.get .x5).toInt < (2 ^ 30 : Int) ∧
      (∀ s : Fin 65, ¬ (dst + idx ≤ s.val ∧ s.val < dst + idx + cnt) → st₁ s = st s) ∧
      (evalWords32 (stackSlice st₁ (dst + idx) cnt (by omega)) : Int) +
        (2 ^ (32 * cnt) : Int) * (regs₁.get .x5).toInt =
        u.toInt * (evalWords32 (stackSlice st0 (40 + idx) cnt (by omega)) : Int) +
        v.toInt * (evalWords32 (stackSlice st0 (48 + idx) cnt (by omega)) : Int) +
        (regs.get .x5).toInt ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x7 ∨ r = .x8 ∨ r = .x9 ∨ r = .x10 →
        regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = repeatPcs cnt sgDeMacIterPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa6a⟩
        ⟨⟨regs₁, mkXyzzKgMem st₁, {}⟩, Int64.ofNat 0xa7a⟩ L := by
  induction cnt generalizing regs st idx with
  | zero => omega
  | succ k ih =>
    have hc := de_checks_1
    have hp := de_pcs_pure_1
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hfd6a := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.1).1
    have hctJ := ct_step_jal (d := ⟨regs, mkXyzzKgMem st, {}⟩) (tgt := 0x9d6)
      (by decide) (by decide) (by decide) hfd6a (by decide)
    have hJP := pure_ctrl_ok hp.2.1 4 (ev := .jump) trivial
    obtain ⟨r1, LM, hM_eq, hM_clo, hM_chi, hM_11, hM_12, hM_pres, hLMp, hLMpcs, hctM⟩ :=
      sgMacStep_ct (regs := regs.set .x26 (BitVec.ofNat 32 0xa6e)) (st := st)
        (sF := 40 + idx) (sG := 48 + idx) (retPc := 0xa6e)
        (by omega) (by omega) (by decide) (by decide)
        (by rw [RegFile.get_set_of_ne _ (by decide), h11])
        (by rw [RegFile.get_set_of_ne _ (by decide), h12])
        (by simp [RegFile.get_set_same])
        (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h8, h9]
            exact huv)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hc_lo)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hc_hi)
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), h8, h9, hdAg idx (Nat.le_refl _) (by omega),
      heAg idx (Nat.le_refl _) (by omega)] at hM_eq
    -- `0xa6e..0xa76`: `sw x15, 0(x27); addi x27, 4; addi x6, -1`
    have hdstSlot : dst + idx < 65 := by omega
    have h1_27 : r1.get .x27 = sgSlotAddr (dst + idx) := by
      rw [hM_pres .x27 (by simp), RegFile.get_set_of_ne _ (by decide), h27]
    have h1_6 : r1.get .x6 = BitVec.ofNat 32 (k + 1) := by
      rw [hM_pres .x6 (by simp), RegFile.get_set_of_ne _ (by decide), h6]
    have ha0 : sgSlotAddr (dst + idx) + 0#32 = sgSlotAddr (dst + idx) := BitVec.add_zero _
    have ha4 : sgSlotAddr (dst + idx) + 4#32 = sgSlotAddr (dst + idx + 1) :=
      sgSlotAddr_add4 (dst + idx)
    have hbd := sgSlotAddr_bounds hdstSlot
    have hsub : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k :=
      bv32_sub1_nat k
    let st' := stackSet st ⟨dst + idx, hdstSlot⟩ (r1.get .x15)
    have hupd : ∀ h, stackSet st ⟨((sgSlotAddr (dst + idx)).toNat - 0x0efc) / 4, h⟩ (r1.get .x15) =
        st' := fun h => by dsimp only [st']; rw [sgSlotAddr_fin hdstSlot h]
    have hrunP : ∃ r2 L2, execPureBlock r1 st 0xa6e sgDeMacPostSpecs = some (r2, st', L2) ∧
        r2.get .x27 = sgSlotAddr (dst + idx + 1) ∧ r2.get .x6 = BitVec.ofNat 32 k ∧
        (∀ r : Reg, r ≠ .x27 → r ≠ .x6 → r2.get r = r1.get r) := by
      simp only [sgDeMacPostSpecs, execPureBlock, execPureOp, RegFile.get_set_of_ne, h1_27, h1_6,
        h0i, h4i, ha0, ha4, hbd.1, hbd.2.1, hbd.2.2, and_self, ↓reduceDIte, hupd, hsub, ne_eq,
        reduceCtorEq, not_false_eq_true]
      refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_same], fun r h27n h6n => ?_⟩
      rw [RegFile.get_set_of_ne _ (Ne.symm h6n), RegFile.get_set_of_ne _ (Ne.symm h27n)]
    obtain ⟨r2, L2, hex2, h2_27, h2_6, hp2⟩ := hrunP
    have hct2 := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.1 hex2)
      rfl (by rw [show 0xa6e + instrsBytes sgDeMacPostSpecs = 0xa76 by decide]) rfl
    have hlk2 := execPureBlock_leak_spec (by decide) hp.2.2.1 hex2
    have hfd76 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.1).1
    have hpres2 : ∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x7 ∨ r = .x8 ∨ r = .x9 ∨ r = .x10 →
        r2.get r = regs.get r := fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [hp2 _ (by decide) (by decide), hM_pres _ (by simp), RegFile.get_set_of_ne _ (by decide)]
    cases k with
    | zero =>
      have hneF : (r2.get .x6 != r2.get .x0) = false := by rw [h2_6, RegFile.get_x0]; decide
      have hctBr : CtReach ⟨⟨r2, mkXyzzKgMem st', {}⟩, Int64.ofNat 0xa76⟩
          ⟨⟨r2, mkXyzzKgMem st', {}⟩, Int64.ofNat 0xa7a⟩ [.fetch 0xa76#32 4, .branch false] :=
        ctReach_cast
          (ct_step_branch (d := ⟨r2, mkXyzzKgMem st', {}⟩) (tgt := 0xa6a) (taken := false)
            (by decide) (by decide) (by decide) hfd76
            (Or.inr (Or.inl ⟨.x6, .x0, -12, rfl, hneF, by decide⟩)))
          rfl rfl rfl
      have hBrP := pure_ctrl_ok hp.2.2.2.1 4 (ev := .branch false) trivial
      have h2_5 : r2.get .x5 = r1.get .x5 := hp2 .x5 (by decide) (by decide)
      refine ⟨r2, st', (([.fetch 0xa6a#32 4, .jump] ++ LM) ++ L2) ++ [.fetch 0xa76#32 4,
        .branch false],
        h2_5 ▸ hM_clo, h2_5 ▸ hM_chi,
        fun s hs => stackSet_ne st (fun heq => hs (by rw [heq]; dsimp only; omega)) (r1.get .x15),
        ?_, hpres2, ?_, ?_, ((hctJ.trans hctM).trans hct2).trans hctBr⟩
      · have hss1 : stackSlice st' (dst + idx) 1 (by omega) = [r1.get .x15] := by
          rw [stackSlice_succ_de]; simp [st', stackSet_same]; rfl
        have hssF : stackSlice st0 (40 + idx) 1 (by omega) = [st0 ⟨40 + idx, by omega⟩] := by
          rw [stackSlice_succ_de]; rfl
        have hssG : stackSlice st0 (48 + idx) 1 (by omega) = [st0 ⟨48 + idx, by omega⟩] := by
          rw [stackSlice_succ_de]; rfl
        rw [hss1, hssF, hssG, h2_5]
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
        exact hM_eq
      · simp only [checkLeakValidPure_append, hJP, hLMp, hlk2.1, hBrP]; rfl
      · simp only [fetchPcsOfLeak_append, hLMpcs, hlk2.2.1, fetchPcsOfLeak, repeatPcs,
          sgDeMacIterPcs, List.append_assoc, List.append_nil]
    | succ k' =>
      have hneT : (r2.get .x6 != r2.get .x0) = true := by
        rw [h2_6, RegFile.get_x0, bne_iff_ne]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 32)] at this
        omega
      have hctBr := ctReach_cast
        (ct_step_branch (d := ⟨r2, mkXyzzKgMem st', {}⟩) (tgt := 0xa6a) (taken := true)
          (by decide) (by decide) (by decide) hfd76
          (Or.inr (Or.inl ⟨.x6, .x0, -12, rfl, hneT, by decide⟩)))
        rfl rfl rfl
      have hBrP := pure_ctrl_ok hp.2.2.2.1 4 (ev := .branch true) trivial
      have h2_5 : r2.get .x5 = r1.get .x5 := hp2 .x5 (by decide) (by decide)
      have hst'Ne : ∀ s : Fin 65, s.val ≠ dst + idx → st' s = st s := fun s hs =>
        stackSet_ne st (fun heq => hs (congrArg Fin.val heq)) (r1.get .x15)
      have h2_11 : r2.get .x11 = sgSlotAddr (40 + (idx + 1)) := by
        rw [hp2 .x11 (by decide) (by decide), hM_11]; exact congrArg sgSlotAddr (by omega)
      have h2_12 : r2.get .x12 = sgSlotAddr (48 + (idx + 1)) := by
        rw [hp2 .x12 (by decide) (by decide), hM_12]; exact congrArg sgSlotAddr (by omega)
      have h2_27' : r2.get .x27 = sgSlotAddr (dst + (idx + 1)) := by
        rw [h2_27]; exact congrArg sgSlotAddr (by omega)
      obtain ⟨r3, st1, LR, h3_clo, h3_chi, hst1_pres, hmath, h3_pres, hLRp, hLRpcs, hctR⟩ :=
        ih (regs := r2) (st := st') (idx := idx + 1) (by omega) (by omega)
          (fun j hj1 hj2 => by
            rw [hst'Ne ⟨40 + j, by omega⟩ (by dsimp only; omega)]
            exact hdAg j (by omega) hj2)
          (fun j hj1 hj2 => by
            rw [hst'Ne ⟨48 + j, by omega⟩ (by dsimp only; omega)]
            exact heAg j (by omega) hj2)
          h2_11 h2_12 h2_27' h2_6 (by rw [hpres2 .x8 (by simp), h8])
          (by rw [hpres2 .x9 (by simp), h9]) (h2_5 ▸ hM_clo) (h2_5 ▸ hM_chi)
      have hst1_w0 : st1 ⟨dst + idx, hdstSlot⟩ = r1.get .x15 := by
        rw [hst1_pres ⟨dst + idx, hdstSlot⟩ (by dsimp only; omega)]
        exact stackSet_same st ⟨dst + idx, hdstSlot⟩ (r1.get .x15)
      have hss1 : stackSlice st1 (dst + idx) (k' + 2) (by omega) =
          r1.get .x15 :: stackSlice st1 (dst + (idx + 1)) (k' + 1) (by omega) := by
        rw [stackSlice_succ_de, hst1_w0,
          stackSlice_congr_base (b₂ := dst + (idx + 1)) (by omega) (by omega) (by omega)]
      have hssF : stackSlice st0 (40 + idx) (k' + 2) (by omega) =
          st0 ⟨40 + idx, by omega⟩ :: stackSlice st0 (40 + (idx + 1)) (k' + 1) (by omega) := by
        rw [stackSlice_succ_de,
          stackSlice_congr_base (b₂ := 40 + (idx + 1)) (by omega) (by omega) (by omega)]
      have hssG : stackSlice st0 (48 + idx) (k' + 2) (by omega) =
          st0 ⟨48 + idx, by omega⟩ :: stackSlice st0 (48 + (idx + 1)) (k' + 1) (by omega) := by
        rw [stackSlice_succ_de,
          stackSlice_congr_base (b₂ := 48 + (idx + 1)) (by omega) (by omega) (by omega)]
      refine ⟨r3, st1, ((([.fetch 0xa6a#32 4, .jump] ++ LM) ++ L2) ++
          [.fetch 0xa76#32 4, .branch true]) ++ LR,
        h3_clo, h3_chi,
        fun s hs => by rw [hst1_pres s (by omega), hst'Ne s (by omega)],
        ?_, fun r hr => (h3_pres r hr).trans (hpres2 r hr),
        ?_, ?_, (((hctJ.trans hctM).trans hct2).trans hctBr).trans hctR⟩
      · rw [hss1, hssF, hssG, evalWords32_cons, evalWords32_cons, evalWords32_cons]
        simp only [Int.natCast_add, Int.natCast_mul]
        have h232 : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := rfl
        rw [h232]
        have hpow : (2 ^ (32 * (k' + 2)) : Int) = (2 ^ 32 : Int) * (2 ^ (32 * (k' + 1)) : Int) := by
          rw [show 32 * (k' + 2) = 32 + 32 * (k' + 1) by omega, Int.pow_add]
        rw [h2_5] at hmath
        have hsc := congrArg ((2 ^ 32 : Int) * ·) hmath
        rw [hpow]
        grind
      · simp only [checkLeakValidPure_append, hJP, hLMp, hlk2.1, hBrP, hLRp]; rfl
      · simp only [fetchPcsOfLeak_append, hLMpcs, hlk2.2.1, hLRpcs, fetchPcsOfLeak, repeatPcs,
          sgDeMacIterPcs, List.append_assoc, List.cons_append, List.nil_append]

private theorem sgDeMac_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst retPc : Nat} {u v : BitVec 32}
    (hdst : dst = 48 ∨ (56 ≤ dst ∧ dst + 8 ≤ 65))
    (hretLt : retPc < 2780) (hretEv : retPc % 2 = 0)
    (hsp : regs.get .x2 = sgSlotAddr 13) (h10 : regs.get .x10 = sgSlotAddr dst)
    (h7 : regs.get .x7 = BitVec.ofNat 32 retPc)
    (h8 : regs.get .x8 = u) (h9 : regs.get .x9 = v)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    ∃ regs₁ st₁ L,
      -(2 ^ 30 : Int) ≤ (regs₁.get .x5).toInt ∧ (regs₁.get .x5).toInt < (2 ^ 30 : Int) ∧
      (∀ s : Fin 65, ¬ (dst ≤ s.val ∧ s.val < dst + 8) → st₁ s = st s) ∧
      (evalWords32 (stackSlice st₁ dst 8 (by omega)) : Int) +
        (2 ^ 256 : Int) * (regs₁.get .x5).toInt =
        u.toInt * (evalWords32 (stackSlice st 40 8 (by decide)) : Int) +
        v.toInt * (evalWords32 (stackSlice st 48 8 (by decide)) : Int) ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x8 ∨ r = .x9 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = sgDeMacPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa60⟩
        ⟨⟨regs₁, mkXyzzKgMem st₁, {}⟩, Int64.ofNat retPc⟩ L := by
  have hc := de_checks_1
  have hp := de_pcs_pure_1
  have h108 : (108 : Int64).toBitVec.setWidth 32 = 108#32 := by decide
  have h140 : (140 : Int64).toBitVec.setWidth 32 = 140#32 := by decide
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h8i : (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 := by decide
  have ha40 : sgSlotAddr 13 + 108#32 = sgSlotAddr 40 := by decide
  have ha48 : sgSlotAddr 13 + 140#32 = sgSlotAddr 48 := by decide
  have hrunPre : ∃ r0 L0, execPureBlock regs st 0xa60 sgDeMacPreSpecs = some (r0, st, L0) ∧
      r0.get .x11 = sgSlotAddr 40 ∧ r0.get .x12 = sgSlotAddr 48 ∧ r0.get .x5 = 0#32 ∧
      r0.get .x6 = BitVec.ofNat 32 8 ∧ r0.get .x27 = sgSlotAddr dst ∧
      (∀ r : Reg, r ≠ .x11 → r ≠ .x12 → r ≠ .x5 → r ≠ .x6 → r ≠ .x27 → r0.get r = regs.get r) := by
    simp only [sgDeMacPreSpecs, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
      BitVec.zero_add, hsp, h10, h108, h140, h0i, h8i, ha40, ha48, ne_eq, reduceCtorEq,
      not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h11n h12n h5n h6n h27n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h27n), RegFile.get_set_of_ne _ (Ne.symm h6n),
      RegFile.get_set_of_ne _ (Ne.symm h5n), RegFile.get_set_of_ne _ (Ne.symm h12n),
      RegFile.get_set_of_ne _ (Ne.symm h11n)]
  obtain ⟨r0, L0, hex0, h0_11, h0_12, h0_5, h0_6, h0_27, hp0⟩ := hrunPre
  have hct0 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.1 hex0)
    rfl (by rw [show 0xa60 + instrsBytes sgDeMacPreSpecs = 0xa6a by decide]) rfl
  have hlk0 := execPureBlock_leak_spec (by decide) hp.1 hex0
  obtain ⟨r1, st1, LL, h1_clo, h1_chi, hst1_pres, hmath, h1_pres, hLLp, hLLpcs, hctL⟩ :=
    de_mac_loop_ct 8 (regs := r0) (st0 := st) (st := st) (dst := dst) (idx := 0) (u := u) (v := v)
      (by decide) (by decide) hdst (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      h0_11 h0_12 h0_27 h0_6
      (by rw [hp0 .x8 (by decide) (by decide) (by decide) (by decide) (by decide), h8])
      (by rw [hp0 .x9 (by decide) (by decide) (by decide) (by decide) (by decide), h9])
      huv (by rw [h0_5]; decide) (by rw [h0_5]; decide)
  have hfd7a := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2).1
  have h1_7 : r1.get .x7 = BitVec.ofNat 32 retPc := by
    rw [h1_pres .x7 (by simp), hp0 .x7 (by decide) (by decide) (by decide) (by decide) (by decide),
      h7]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨r1, mkXyzzKgMem st1, {}⟩) (by decide)
      (by simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : retPc < 2 ^ 32)]; exact hretEv)
      hfd7a h1_7)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hRetP := pure_ctrl_ok hp.2.2.2.2 2 (ev := .jalr (BitVec.ofNat 32 retPc)) trivial
  rw [h0_5, show (0#32 : BitVec 32).toInt = 0 by decide, Int.add_zero] at hmath
  have hss1 : stackSlice st1 (dst + 0) 8 (by omega) = stackSlice st1 dst 8 (by omega) :=
    stackSlice_congr_base (by omega) (by omega) (Nat.add_zero dst)
  rw [hss1] at hmath
  refine ⟨r1, st1, (L0 ++ LL) ++ [.fetch 0xa7a#32 2, .jalr (BitVec.ofNat 32 retPc)],
    h1_clo, h1_chi, fun s hs => hst1_pres s (by omega), hmath,
    fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        rw [h1_pres _ (by simp), hp0 _ (by decide) (by decide) (by decide) (by decide) (by decide)],
    ?_, ?_, (hct0.trans hctL).trans hctRet⟩
  · simp only [checkLeakValidPure_append, hlk0.1, hLLp, hRetP]; rfl
  · simp only [fetchPcsOfLeak_append, hlk0.2.1, hLLpcs, fetchPcsOfLeak, sgDeMacPcs,
      List.append_assoc]

/-! ## 3. `.Lde_p_fold` (`0xa8a..0xadc`) & `sg_update_de_p` (`0xa7c..0xa8a`) -/

/-- Exact signed limb coefficient encoded by `(m11 % 2, m12 % 2)` in `.Lde_p_fold`. -/
noncomputable def foldCoeff (m11 m12 : Nat) : Int :=
  if m11 % 2 = 0 then 0 else if m12 % 2 = 1 then -1 else 1

/-- Weighted sum of remaining `cnt` fold coefficients for `(m11, m12)`. -/
noncomputable def foldPoly : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | k + 1, m11, m12 => foldCoeff m11 m12 + (2 ^ 32 : Int) * foldPoly k (m11 / 2) (m12 / 2)

private theorem foldPoly_p256Delta : foldPoly 8 0xc9 0x48 = (p256Delta : Int) := by
  decide

private theorem fold_term_exact (Q : BitVec 32) (m11 m12 : Nat)
    (hQ_lo : -(2 ^ 30 : Int) ≤ Q.toInt) (hQ_hi : Q.toInt < (2 ^ 30 : Int)) :
    let mNeg := 0#32 - (BitVec.ofNat 32 m12 &&& 1#32)
    let mNz := 0#32 - (BitVec.ofNat 32 m11 &&& 1#32)
    let term := ((Q ^^^ mNeg) - mNeg) &&& mNz
    term.toInt = foldCoeff m11 m12 * Q.toInt := by
  dsimp only
  have hbit : ∀ n : Nat, (BitVec.ofNat 32 n &&& 1#32) = if n % 2 = 1 then 1#32 else 0#32 :=
    fun n => by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 32 n &&& 1#32).toNat = (n % 2 ^ 32) &&& 1 := by
      simp [BitVec.toNat_and]
    rw [h1, Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)]
    by_cases hodd : n % 2 = 1 <;> simp [hodd]
    omega
  rw [hbit m12, hbit m11]
  unfold foldCoeff
  by_cases h11 : m11 % 2 = 0
  · simp [h11]
  · have h11' : m11 % 2 = 1 := by omega
    rw [ite_eq_left h11', ite_eq_right h11]
    simp only [show (0#32 : BitVec 32) - 1#32 = BitVec.allOnes 32 by decide, BitVec.and_allOnes]
    by_cases h12 : m12 % 2 = 1
    · rw [ite_eq_left h12, ite_eq_left h12]
      simp only [show (0#32 : BitVec 32) - 1#32 = BitVec.allOnes 32 by decide]
      have hneg : (Q ^^^ BitVec.allOnes 32) - BitVec.allOnes 32 = -Q := by
        apply BitVec.eq_of_toNat_eq
        have hq := Q.isLt
        have hx : (Q ^^^ BitVec.allOnes 32).toNat = 2 ^ 32 - 1 - Q.toNat := by
          rw [BitVec.xor_allOnes, BitVec.toNat_not]
        simp only [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_allOnes, hx]
        omega
      rw [hneg]
      have hqi := Q.toInt_eq_toNat_cond
      have hni := (-Q).toInt_eq_toNat_cond
      have hnn : (-Q).toNat = (2 ^ 32 - Q.toNat) % 2 ^ 32 := BitVec.toNat_neg Q
      have hql := Q.isLt
      omega
    · rw [ite_eq_right h12, ite_eq_right h12]
      simp only [BitVec.sub_zero, BitVec.xor_zero, Int.one_mul]

private theorem fold_step_arith (w carry term : BitVec 32)
    (hc_lo : -2 ≤ carry.toInt) (hc_hi : carry.toInt ≤ 2)
    (ht_lo : -(2 ^ 30 : Int) ≤ term.toInt) (ht_hi : term.toInt ≤ (2 ^ 30 : Int)) :
    let w1 := w + carry
    let k1 : BitVec 32 := if BitVec.ult w1 carry then 1#32 else 0#32
    let w2 := w1 + term
    let k2 : BitVec 32 := if BitVec.ult w2 term then 1#32 else 0#32
    let c' := (carry.sshiftRight 31 + k1) + term.sshiftRight 31 + k2
    (w2.toNat : Int) + (2 ^ 32 : Int) * c'.toInt = (w.toNat : Int) + carry.toInt + term.toInt ∧
    -1 ≤ c'.toInt ∧ c'.toInt ≤ 1 := by
  dsimp only
  have hcarry : ∀ a b : BitVec 32,
      ((a + b).toNat : Int) +
        (2 ^ 32 : Int) * ((if BitVec.ult (a + b) b then (1#32 : BitVec 32) else 0#32).toNat : Int) =
      (a.toNat : Int) + (b.toNat : Int) := fun a b => by
    have ha := a.isLt
    have hb := b.isLt
    have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add a b
    by_cases hov : a.toNat + b.toNat < 2 ^ 32
    · have hult : BitVec.ult (a + b) b = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hadd, Nat.mod_eq_of_lt hov]
        omega
      simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      rw [hadd, Nat.mod_eq_of_lt hov]
      omega
    · have hult : BitVec.ult (a + b) b = true := by
        simp only [BitVec.ult, decide_eq_true_eq, hadd]
        omega
      simp only [hult, ↓reduceIte, BitVec.toNat_ofNat]
      rw [hadd]
      omega
  have hsgn : ∀ x : BitVec 32,
      (x.toNat : Int) + (2 ^ 32 : Int) * (x.sshiftRight 31).toInt = x.toInt := fun x => by
    have hxi := x.toInt_eq_toNat_cond
    have hxl := x.isLt
    have hsh : (x.sshiftRight 31).toInt = x.toInt / 2 ^ 31 := by
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      rfl
    have hxr : -(2 ^ 31 : Int) ≤ x.toInt ∧ x.toInt < (2 ^ 31 : Int) := ⟨x.le_toInt, x.toInt_lt⟩
    rw [hsh]
    omega
  have h1 := hcarry w carry
  have h2 := hcarry (w + carry) term
  have hsC := hsgn carry
  have hsT := hsgn term
  let k1 : BitVec 32 := if BitVec.ult (w + carry) carry then 1#32 else 0#32
  let k2 : BitVec 32 := if BitVec.ult (w + carry + term) term then 1#32 else 0#32
  let q : Int := (carry.sshiftRight 31).toInt + (k1.toNat : Int) + (term.sshiftRight 31).toInt +
    (k2.toNat : Int)
  have hqS : ((w + carry + term).toNat : Int) + (2 ^ 32 : Int) * q =
      (w.toNat : Int) + carry.toInt + term.toInt := by
    dsimp only [q, k1, k2]; omega
  have hwLt := w.isLt
  have hw2Lt := (w + carry + term).isLt
  have hqB : -1 ≤ q ∧ q ≤ 1 := by omega
  have hqEq : ((carry.sshiftRight 31 + k1) + term.sshiftRight 31 + k2).toInt = q := by
    have h32 : ∀ x : BitVec 32, (x.toInt : Int) % (2 ^ 32 : Int) = (x.toNat : Int) := fun x => by
      have := x.toInt_eq_toNat_cond; have := x.isLt; omega
    have hk1 : k1.toInt = (k1.toNat : Int) := by
      by_cases hb : BitVec.ult (w + carry) carry <;> simp [k1, hb]
    have hk2 : k2.toInt = (k2.toNat : Int) := by
      by_cases hb : BitVec.ult (w + carry + term) term <;> simp [k2, hb]
    have hmod : ((carry.sshiftRight 31 + k1) + term.sshiftRight 31 + k2).toInt % (2 ^ 32 : Int) =
        q % (2 ^ 32 : Int) := by
      rw [h32]
      simp only [BitVec.toNat_add]
      have h1' := h32 (carry.sshiftRight 31)
      have h2' := h32 k1
      have h3' := h32 (term.sshiftRight 31)
      have h4' := h32 k2
      dsimp only [q]; omega
    have hlt1 := ((carry.sshiftRight 31 + k1) + term.sshiftRight 31 + k2).le_toInt
    have hlt2 := ((carry.sshiftRight 31 + k1) + term.sshiftRight 31 + k2).toInt_lt
    omega
  rw [hqEq]
  exact ⟨hqS, hqB.1, hqB.2⟩

private theorem fold_step_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst m11 m12 : Nat} {Q carry : BitVec 32}
    (hdst : dst < 65) (hm11Pos : 1 ≤ m11) (hm11Lt : m11 < 256) (hm12Lt : m12 < 256)
    (h10 : regs.get .x10 = sgSlotAddr dst)
    (h11 : regs.get .x11 = BitVec.ofNat 32 m11) (h12 : regs.get .x12 = BitVec.ofNat 32 m12)
    (h5 : regs.get .x5 = Q) (h9 : regs.get .x9 = carry)
    (hQ_lo : -(2 ^ 30 : Int) ≤ Q.toInt) (hQ_hi : Q.toInt < (2 ^ 30 : Int))
    (hc_lo : -1 ≤ carry.toInt) (hc_hi : carry.toInt ≤ 1) :
    let tgt := if decide (m11 / 2 ≠ 0) then 0xa96 else 0xad6
    ∃ regs₁ w' L,
      ((w'.toNat : Int) + (2 ^ 32 : Int) * (regs₁.get .x9).toInt =
        ((st ⟨dst, hdst⟩).toNat : Int) + carry.toInt + foldCoeff m11 m12 * Q.toInt) ∧
      -1 ≤ (regs₁.get .x9).toInt ∧ (regs₁.get .x9).toInt ≤ 1 ∧
      regs₁.get .x10 = sgSlotAddr (dst + 1) ∧
      regs₁.get .x11 = BitVec.ofNat 32 (m11 / 2) ∧
      regs₁.get .x12 = BitVec.ofNat 32 (m12 / 2) ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x5 ∨ r = .x7 ∨ r = .x8 ∨ r = .x26 →
        regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = sgDeFoldIterPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa96⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackSet st ⟨dst, hdst⟩ w'), {}⟩, Int64.ofNat tgt⟩ L := by
  dsimp only
  have hc := de_checks_3
  have hp := de_pcs_pure_3
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h1i : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have ha0 : sgSlotAddr dst + 0#32 = sgSlotAddr dst := BitVec.add_zero _
  have ha4 : sgSlotAddr dst + 4#32 = sgSlotAddr (dst + 1) := sgSlotAddr_add4 dst
  have hbd := sgSlotAddr_bounds hdst
  obtain ⟨w, hw⟩ : ∃ v, st ⟨dst, hdst⟩ = v := ⟨_, rfl⟩
  have hstW : ∀ h, st ⟨((sgSlotAddr dst).toNat - 0x0efc) / 4, h⟩ = w := fun h => by
    rw [sgSlotAddr_fin hdst h]; exact hw
  obtain ⟨mNeg, hmNeg⟩ : ∃ v, 0#32 - (BitVec.ofNat 32 m12 &&& 1#32) = v := ⟨_, rfl⟩
  obtain ⟨tNeg, htNeg⟩ : ∃ v, (Q ^^^ mNeg) - mNeg = v := ⟨_, rfl⟩
  obtain ⟨mNz, hmNz⟩ : ∃ v, 0#32 - (BitVec.ofNat 32 m11 &&& 1#32) = v := ⟨_, rfl⟩
  obtain ⟨term, hterm⟩ : ∃ v, tNeg &&& mNz = v := ⟨_, rfl⟩
  obtain ⟨tHi, htHi⟩ : ∃ v, term.sshiftRight 31 = v := ⟨_, rfl⟩
  obtain ⟨cHi, hcHi⟩ : ∃ v, carry.sshiftRight 31 = v := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ v, w + carry = v := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v : BitVec 32, (if BitVec.ult w1 carry then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ v, w1 + term = v := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ v : BitVec 32, (if BitVec.ult w2 term then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ v, (cHi + k1) + tHi + k2 = v := ⟨_, rfl⟩
  have hrunA : ∃ rA LA, execPureBlock regs st 0xa96 sgDeFoldBodyA = some (rA, st, LA) ∧
      rA.get .x14 = tNeg ∧ rA.get .x13 = mNz ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → rA.get r = regs.get r) := by
    simp only [sgDeFoldBodyA, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne,
      RegFile.get_x0, h11, h12, h5, h1i, hmNeg, htNeg, hmNz, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h13 h14 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h14),
      RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨rA, LA, hexA, hA14, hA13, hpA⟩ := hrunA
  have hA10 : rA.get .x10 = sgSlotAddr dst := by rw [hpA .x10 (by decide) (by decide), h10]
  have hA9 : rA.get .x9 = carry := by rw [hpA .x9 (by decide) (by decide), h9]
  have hrunB : ∃ rB LB, execPureBlock rA st 0xaac sgDeFoldBodyB = some (rB, st, LB) ∧
      rB.get .x14 = term ∧ rB.get .x3 = tHi ∧ rB.get .x4 = cHi ∧
      rB.get .x13 = w1 ∧ rB.get .x27 = k1 ∧
      (∀ r : Reg, r ≠ .x14 → r ≠ .x3 → r ≠ .x13 → r ≠ .x4 → r ≠ .x27 → rB.get r = rA.get r) := by
    simp only [sgDeFoldBodyB, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne,
      hA14, hA13, hA10, hA9, h0i, ha0, hbd.1, hbd.2.1, hbd.2.2, and_self, ↓reduceDIte, hstW,
      hterm, htHi, hcHi, hw1, hk1, ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT, ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h14 h3 h13 h4 h27 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h27), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h4), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h3), RegFile.get_set_of_ne _ (Ne.symm h14)]
  obtain ⟨rB, LB, hexB, hB14, hB3, hB4, hB13, hB27, hpB⟩ := hrunB
  have hB10 : rB.get .x10 = sgSlotAddr dst := by
    rw [hpB .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hA10]
  have hupd : ∀ h, stackSet st ⟨((sgSlotAddr dst).toNat - 0x0efc) / 4, h⟩ w2 =
      stackSet st ⟨dst, hdst⟩ w2 := fun h => by rw [sgSlotAddr_fin hdst h]
  have hrunC : ∃ rC LC, execPureBlock rB st 0xabe sgDeFoldBodyC =
      some (rC, stackSet st ⟨dst, hdst⟩ w2, LC) ∧
      rC.get .x9 = c' ∧
      (∀ r : Reg, r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → rC.get r = rB.get r) := by
    simp only [sgDeFoldBodyC, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne,
      hB4, hB27, hB13, hB14, hB3, hB10, h0i, ha0, hbd.1, hbd.2.1, hbd.2.2, and_self, ↓reduceDIte,
      hw2, hk2, hc', hupd, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same], fun r h9n h13 h14 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h9n), RegFile.get_set_of_ne _ (Ne.symm h9n),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h9n)]
  obtain ⟨rC, LC, hexC, hC9, hpC⟩ := hrunC
  have hC10 : rC.get .x10 = sgSlotAddr dst := by
    rw [hpC .x10 (by decide) (by decide) (by decide), hB10]
  have hC11 : rC.get .x11 = BitVec.ofNat 32 m11 := by
    rw [hpC .x11 (by decide) (by decide) (by decide),
      hpB .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpA .x11 (by decide) (by decide), h11]
  have hC12 : rC.get .x12 = BitVec.ofNat 32 m12 := by
    rw [hpC .x12 (by decide) (by decide) (by decide),
      hpB .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpA .x12 (by decide) (by decide), h12]
  have hshr : ∀ n : Nat, n < 256 → (BitVec.ofNat 32 n).ushiftRight 1 = BitVec.ofNat 32 (n / 2) :=
    fun n hn => by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 32 n).toNat >>> 1 = (BitVec.ofNat 32 (n / 2)).toNat
      rw [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  have hshr11 := hshr m11 hm11Lt
  have hshr12 := hshr m12 hm12Lt
  have hrunD : ∃ rD LD, execPureBlock rC (stackSet st ⟨dst, hdst⟩ w2) 0xace sgDeFoldBodyD =
      some (rD, stackSet st ⟨dst, hdst⟩ w2, LD) ∧
      rD.get .x12 = BitVec.ofNat 32 (m12 / 2) ∧ rD.get .x10 = sgSlotAddr (dst + 1) ∧
      rD.get .x11 = BitVec.ofNat 32 (m11 / 2) ∧
      (∀ r : Reg, r ≠ .x12 → r ≠ .x10 → r ≠ .x11 → rD.get r = rC.get r) := by
    simp only [sgDeFoldBodyD, execPureBlock, execPureOp, RegFile.get_set_of_ne, hC12, hC10, hC11,
      h4i, ha4, hshr11, hshr12, ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT, ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h12n h10n h11n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h11n), RegFile.get_set_of_ne _ (Ne.symm h10n),
      RegFile.get_set_of_ne _ (Ne.symm h12n)]
  obtain ⟨rD, LD, hexD, hD12, hD10, hD11, hpD⟩ := hrunD
  have hctA := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.1 hexA)
    rfl (by rw [show 0xa96 + instrsBytes sgDeFoldBodyA = 0xaac by decide]) rfl
  have hctB := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.1 hexB)
    rfl (by rw [show 0xaac + instrsBytes sgDeFoldBodyB = 0xabe by decide]) rfl
  have hctC := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.1 hexC)
    rfl (by rw [show 0xabe + instrsBytes sgDeFoldBodyC = 0xace by decide]) rfl
  have hctD := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.1 hexD)
    rfl (by rw [show 0xace + instrsBytes sgDeFoldBodyD = 0xad4 by decide]) rfl
  have hlkA := execPureBlock_leak_spec (by decide) hp.1 hexA
  have hlkB := execPureBlock_leak_spec (by decide) hp.2.1 hexB
  have hlkC := execPureBlock_leak_spec (by decide) hp.2.2.1 hexC
  have hlkD := execPureBlock_leak_spec (by decide) hp.2.2.2.1 hexD
  have hfdd4 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2.1).1
  have hne : (rD.get .x11 != rD.get .x0) = decide (m11 / 2 ≠ 0) := by
    rw [hD11, RegFile.get_x0]
    by_cases hz : m11 / 2 = 0
    · simp [hz]
    · simp only [hz, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m11 / 2 < 2 ^ 32)] at this
      omega
  have hbr := ct_step_branch (d := ⟨rD, mkXyzzKgMem (stackSet st ⟨dst, hdst⟩ w2), {}⟩)
    (tgt := 0xa96) (taken := decide (m11 / 2 ≠ 0)) (by decide) (by decide) (by decide) hfdd4
    (Or.inr (Or.inl ⟨.x11, .x0, -62, rfl, hne, by decide⟩))
  have hbr' : CtReach ⟨⟨rD, mkXyzzKgMem (stackSet st ⟨dst, hdst⟩ w2), {}⟩, Int64.ofNat 0xad4⟩
      ⟨⟨rD, mkXyzzKgMem (stackSet st ⟨dst, hdst⟩ w2), {}⟩,
        Int64.ofNat (if decide (m11 / 2 ≠ 0) then 0xa96 else 0xad6)⟩
      [.fetch 0xad4#32 2, .branch (decide (m11 / 2 ≠ 0))] :=
    ctReach_cast hbr rfl (by cases decide (m11 / 2 ≠ 0) <;> rfl) rfl
  have hbrP := pure_ctrl_ok hp.2.2.2.2.1 2 (ev := .branch (decide (m11 / 2 ≠ 0))) trivial
  have htermEq : term.toInt = foldCoeff m11 m12 * Q.toInt := by
    rw [← hterm, ← htNeg, ← hmNeg, ← hmNz]
    exact fold_term_exact Q m11 m12 hQ_lo hQ_hi
  have htermRng : -(2 ^ 30 : Int) ≤ term.toInt ∧ term.toInt ≤ (2 ^ 30 : Int) := by
    rw [htermEq]
    unfold foldCoeff
    by_cases h11z : m11 % 2 = 0
    · simp only [h11z, ↓reduceIte]; omega
    · simp only [h11z, ↓reduceIte]
      by_cases h12o : m12 % 2 = 1 <;> simp only [h12o, ↓reduceIte] <;> omega
  have harith := fold_step_arith w carry term (by omega) (by omega) htermRng.1 htermRng.2
  dsimp only at harith
  have hD9 : rD.get .x9 = c' := by rw [hpD .x9 (by decide) (by decide) (by decide), hC9]
  have hc'Eq : c' = (carry.sshiftRight 31 + if BitVec.ult (w + carry) carry then 1#32 else 0#32) +
      term.sshiftRight 31 + if BitVec.ult (w + carry + term) term then 1#32 else 0#32 := by
    rw [← hc', ← hcHi, ← hk1, ← htHi, ← hk2, ← hw2, ← hw1]
  have hw2Eq : w2 = w + carry + term := by rw [← hw2, ← hw1]
  refine ⟨rD, w2, (((LA ++ LB) ++ LC) ++ LD) ++ [.fetch 0xad4#32 2, .branch (decide (m11 / 2 ≠ 0))],
    by rw [hD9, hc'Eq, hw2Eq, hw, ← htermEq]; exact harith.1,
    by rw [hD9, hc'Eq]; exact harith.2.1,
    by rw [hD9, hc'Eq]; exact harith.2.2,
    hD10, hD11, hD12,
    fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [hpD _ (by decide) (by decide) (by decide), hpC _ (by decide) (by decide) (by decide),
          hpB _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hpA _ (by decide) (by decide)],
    ?_, ?_, (((hctA.trans hctB).trans hctC).trans hctD).trans hbr'⟩
  · simp only [checkLeakValidPure_append, hlkA.1, hlkB.1, hlkC.1, hlkD.1, hbrP]; rfl
  · simp only [fetchPcsOfLeak_append, hlkA.2.1, hlkB.2.1, hlkC.2.1, hlkD.2.1, fetchPcsOfLeak,
      sgDeFoldIterPcs, List.append_assoc]

private theorem fold_loop_ct (cnt : Nat) {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst m11 m12 : Nat} {Q carry : BitVec 32}
    (hcnt1 : 1 ≤ cnt) (hdst : dst + cnt ≤ 65)
    (hm11Lo : 2 ^ (cnt - 1) ≤ m11) (hm11Hi : m11 < 2 ^ cnt) (hcnt8 : cnt ≤ 8) (hm12Lt : m12 < 256)
    (h10 : regs.get .x10 = sgSlotAddr dst)
    (h11 : regs.get .x11 = BitVec.ofNat 32 m11) (h12 : regs.get .x12 = BitVec.ofNat 32 m12)
    (h5 : regs.get .x5 = Q) (h9 : regs.get .x9 = carry)
    (hQ_lo : -(2 ^ 30 : Int) ≤ Q.toInt) (hQ_hi : Q.toInt < (2 ^ 30 : Int))
    (hc_lo : -1 ≤ carry.toInt) (hc_hi : carry.toInt ≤ 1) :
    ∃ regs₁ st₁ L,
      -1 ≤ (regs₁.get .x9).toInt ∧ (regs₁.get .x9).toInt ≤ 1 ∧
      (∀ s : Fin 65, ¬ (dst ≤ s.val ∧ s.val < dst + cnt) → st₁ s = st s) ∧
      (evalWords32 (stackSlice st₁ dst cnt hdst) : Int) +
        (2 ^ (32 * cnt) : Int) * (regs₁.get .x9).toInt =
        (evalWords32 (stackSlice st dst cnt hdst) : Int) + carry.toInt +
        foldPoly cnt m11 m12 * Q.toInt ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x5 ∨ r = .x7 ∨ r = .x8 ∨ r = .x26 →
        regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = repeatPcs cnt sgDeFoldIterPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa96⟩
        ⟨⟨regs₁, mkXyzzKgMem st₁, {}⟩, Int64.ofNat 0xad6⟩ L := by
  induction cnt generalizing regs st dst m11 m12 carry with
  | zero => omega
  | succ k ih =>
    have hkSub : k + 1 - 1 = k := by omega
    rw [hkSub] at hm11Lo
    have hpowLe : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpowGe : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hm11Lt256 : m11 < 256 := by
      have h2 : 2 ^ (k + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hcnt8
      omega
    obtain ⟨r1, w', L1, harith, h1_clo, h1_chi, h1_10, h1_11, h1_12, h1_pres, hL1p, hL1pcs, hct1⟩ :=
      fold_step_ct (regs := regs) (st := st) (dst := dst) (m11 := m11) (m12 := m12)
        (Q := Q) (carry := carry) (by omega) (by omega) hm11Lt256 hm12Lt
        h10 h11 h12 h5 h9 hQ_lo hQ_hi hc_lo hc_hi
    let st' := stackSet st ⟨dst, by omega⟩ w'
    cases k with
    | zero =>
      have hm11Div : m11 / 2 = 0 := by omega
      have hct1' : CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa96⟩
          ⟨⟨r1, mkXyzzKgMem st', {}⟩, Int64.ofNat 0xad6⟩ L1 :=
        ctReach_cast hct1 rfl (by
          have hf : decide (m11 / 2 ≠ 0) = false := by rw [hm11Div]; decide
          rw [hf]; rfl) rfl
      refine ⟨r1, st', L1, h1_clo, h1_chi,
        fun s hs => stackSet_ne st (fun heq => hs (by rw [heq]; dsimp only; omega)) w',
        ?_, h1_pres, hL1p, by simp [repeatPcs, hL1pcs], hct1'⟩
      have hss1 : stackSlice st' dst 1 hdst = [w'] := by
        dsimp only [st']; rw [stackSlice_succ_de, stackSet_same]; rfl
      have hss0 : stackSlice st dst 1 hdst = [st ⟨dst, by omega⟩] := by
        rw [stackSlice_succ_de]; rfl
      rw [hss1, hss0]
      simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero, foldPoly,
        Int.mul_zero, Int.add_zero]
      exact harith
    | succ k' =>
      have hpowK : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; omega
      have hpowK2 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ]; omega
      have hm11Ne : m11 / 2 ≠ 0 := by
        have : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by decide)
        omega
      have hct1' : CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa96⟩
          ⟨⟨r1, mkXyzzKgMem st', {}⟩, Int64.ofNat 0xa96⟩ L1 :=
        ctReach_cast hct1 rfl (by
          have ht : decide (m11 / 2 ≠ 0) = true := decide_eq_true hm11Ne
          rw [ht]; rfl) rfl
      have hsubK : k' + 1 - 1 = k' := by omega
      obtain ⟨r2, st1, L2, h2_clo, h2_chi, hst1_pres, hmath, h2_pres, hL2p, hL2pcs, hct2⟩ :=
        ih (regs := r1) (st := st') (dst := dst + 1) (m11 := m11 / 2) (m12 := m12 / 2)
          (carry := r1.get .x9) (by omega) (by omega) (by rw [hsubK]; omega) (by omega)
          (by omega) (by omega) h1_10 h1_11 h1_12 (by rw [h1_pres .x5 (by simp), h5]) rfl
          h1_clo h1_chi
      have hst1_w' : st1 ⟨dst, by omega⟩ = w' := by
        rw [hst1_pres ⟨dst, by omega⟩ (by dsimp only; omega)]
        exact stackSet_same st ⟨dst, by omega⟩ w'
      have hss1 : stackSlice st1 dst (k' + 2) hdst =
          w' :: stackSlice st1 (dst + 1) (k' + 1) (by omega) := by
        rw [stackSlice_succ_de, hst1_w']
      have hss0 : stackSlice st dst (k' + 2) hdst =
          st ⟨dst, by omega⟩ :: stackSlice st (dst + 1) (k' + 1) (by omega) :=
        stackSlice_succ_de st dst (k' + 1) hdst
      have hss' : stackSlice st' (dst + 1) (k' + 1) (by omega) =
          stackSlice st (dst + 1) (k' + 1) (by omega) :=
        stackSlice_congr_eq (by omega) (fun i _ =>
          stackSet_ne st (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega) w')
      rw [hss'] at hmath
      refine ⟨r2, st1, L1 ++ L2, h2_clo, h2_chi,
        fun s hs => by
          rw [hst1_pres s (by omega)]
          exact stackSet_ne st (fun heq => hs (by rw [heq]; dsimp only; omega)) w',
        ?_, fun r hr => (h2_pres r hr).trans (h1_pres r hr),
        by rw [checkLeakValidPure_append, hL1p, hL2p]; rfl,
        by rw [fetchPcsOfLeak_append, hL1pcs, hL2pcs]; rfl,
        hct1'.trans hct2⟩
      rw [hss1, hss0, evalWords32_cons, evalWords32_cons, foldPoly]
      simp only [Int.natCast_add, Int.natCast_mul]
      have h232 : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := rfl
      rw [h232]
      have hpow : (2 ^ (32 * (k' + 2)) : Int) = (2 ^ 32 : Int) * (2 ^ (32 * (k' + 1)) : Int) := by
        rw [show 32 * (k' + 2) = 32 + 32 * (k' + 1) by omega, Int.pow_add]
      have hsc := congrArg ((2 ^ 32 : Int) * ·) hmath
      rw [hpow]
      grind

private theorem sgDePFold_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst retPc : Nat} {Q : BitVec 32}
    (hdst : dst + 8 ≤ 65) (hretLt : retPc < 2780) (hretEv : retPc % 2 = 0)
    (h10 : regs.get .x10 = sgSlotAddr dst) (h5 : regs.get .x5 = Q)
    (h7 : regs.get .x7 = BitVec.ofNat 32 retPc)
    (hQ_lo : -(2 ^ 30 : Int) ≤ Q.toInt) (hQ_hi : Q.toInt < (2 ^ 30 : Int)) :
    ∃ regs₁ st₁ L,
      -1 ≤ (regs₁.get .x5).toInt ∧ (regs₁.get .x5).toInt ≤ 1 ∧
      (∀ s : Fin 65, ¬ (dst ≤ s.val ∧ s.val < dst + 8) → st₁ s = st s) ∧
      (evalWords32 (stackSlice st₁ dst 8 hdst) : Int) +
        (2 ^ 256 : Int) * (regs₁.get .x5).toInt =
        (evalWords32 (stackSlice st dst 8 hdst) : Int) + Q.toInt * (p256Delta : Int) ∧
      regs₁.get .x10 = sgSlotAddr dst ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x8 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = sgDeFoldPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa8a⟩
        ⟨⟨regs₁, mkXyzzKgMem st₁, {}⟩, Int64.ofNat retPc⟩ L := by
  have hc2 := de_checks_2
  have hc3 := de_checks_3
  have hp2 := de_pcs_pure_2
  have hp3 := de_pcs_pure_3
  have hc9 : (0xc9 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 0xc9 := by decide
  have h48 : (0x48 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 0x48 := by decide
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have hrunPre : ∃ r0 L0, execPureBlock regs st 0xa8a sgDeFoldPreSpecs = some (r0, st, L0) ∧
      r0.get .x11 = BitVec.ofNat 32 0xc9 ∧ r0.get .x12 = BitVec.ofNat 32 0x48 ∧
      r0.get .x9 = 0#32 ∧ r0.get .x26 = sgSlotAddr dst ∧
      (∀ r : Reg, r ≠ .x11 → r ≠ .x12 → r ≠ .x9 → r ≠ .x26 → r0.get r = regs.get r) := by
    simp only [sgDeFoldPreSpecs, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
      BitVec.zero_add, h10, hc9, h48, h0i, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h11n h12n h9n h26n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h26n), RegFile.get_set_of_ne _ (Ne.symm h9n),
      RegFile.get_set_of_ne _ (Ne.symm h12n), RegFile.get_set_of_ne _ (Ne.symm h11n)]
  obtain ⟨r0, L0, hex0, h0_11, h0_12, h0_9, h0_26, hp0⟩ := hrunPre
  have hct0 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc2.2.2.2.2 hex0)
    rfl (by rw [show 0xa8a + instrsBytes sgDeFoldPreSpecs = 0xa96 by decide]) rfl
  have hlk0 := execPureBlock_leak_spec (by decide) hp2.2.2.2.2 hex0
  obtain ⟨r1, st1, LL, h1_clo, h1_chi, hst1_pres, hmath, h1_pres, hLLp, hLLpcs, hctL⟩ :=
    fold_loop_ct 8 (regs := r0) (st := st) (dst := dst) (m11 := 0xc9) (m12 := 0x48)
      (Q := Q) (carry := 0#32) (by decide) hdst (by decide) (by decide) (by decide) (by decide)
      (by rw [hp0 .x10 (by decide) (by decide) (by decide) (by decide), h10])
      h0_11 h0_12 (by rw [hp0 .x5 (by decide) (by decide) (by decide) (by decide), h5])
      h0_9 hQ_lo hQ_hi (by decide) (by decide)
  have h1_26 : r1.get .x26 = sgSlotAddr dst := by rw [h1_pres .x26 (by simp), h0_26]
  have hrunEp : ∃ r2 L2, execPureBlock r1 st1 0xad6 sgDeFoldEpilSpecs = some (r2, st1, L2) ∧
      r2.get .x10 = sgSlotAddr dst ∧ r2.get .x5 = r1.get .x9 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x5 → r2.get r = r1.get r) := by
    simp only [sgDeFoldEpilSpecs, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
      BitVec.zero_add, h1_26, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h10n h5n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h5n), RegFile.get_set_of_ne _ (Ne.symm h10n)]
  obtain ⟨r2, L2, hex2, h2_10, h2_5, hp2_r⟩ := hrunEp
  have hct2 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc3.2.2.2.2.2.1 hex2)
    rfl (by rw [show 0xad6 + instrsBytes sgDeFoldEpilSpecs = 0xada by decide]) rfl
  have hlk2 := execPureBlock_leak_spec (by decide) hp3.2.2.2.2.2.1 hex2
  have hfd := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc3.2.2.2.2.2.2).1
  have h2_7 : r2.get .x7 = BitVec.ofNat 32 retPc := by
    rw [hp2_r .x7 (by decide) (by decide), h1_pres .x7 (by simp),
      hp0 .x7 (by decide) (by decide) (by decide) (by decide), h7]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨r2, mkXyzzKgMem st1, {}⟩) (by decide)
      (by simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : retPc < 2 ^ 32)]; exact hretEv)
      hfd h2_7)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hRetP := pure_ctrl_ok hp3.2.2.2.2.2.2 2 (ev := .jalr (BitVec.ofNat 32 retPc)) trivial
  rw [show (0#32 : BitVec 32).toInt = 0 by decide, Int.add_zero, foldPoly_p256Delta,
    Int.mul_comm (p256Delta : Int) Q.toInt] at hmath
  refine ⟨r2, st1, ((L0 ++ LL) ++ L2) ++ [.fetch 0xada#32 2, .jalr (BitVec.ofNat 32 retPc)],
    h2_5 ▸ h1_clo, h2_5 ▸ h1_chi, hst1_pres, h2_5 ▸ hmath, h2_10,
    fun r hr => by
      rcases hr with rfl | rfl | rfl <;>
        rw [hp2_r _ (by decide) (by decide), h1_pres _ (by simp),
          hp0 _ (by decide) (by decide) (by decide) (by decide)],
    ?_, ?_, ((hct0.trans hctL).trans hct2).trans hctRet⟩
  · simp only [checkLeakValidPure_append, hlk0.1, hLLp, hlk2.1, hRetP]; rfl
  · simp only [fetchPcsOfLeak_append, hlk0.2.1, hLLpcs, hlk2.2.1, fetchPcsOfLeak, sgDeFoldPcs,
      List.append_assoc]

/-- Exact `XyzzExec` specification for `sg_update_de_p(a0 = dst, s0 = u, s1 = v)`
(`0xa7c..0xa8a`, 560 steps, 0 FIFO I/O, 100% pure CT):
computes exact `out = sgUpdateDe2Fold p256Delta u.toInt v.toInt D E ∈ [0, 2^256)` congruent to
`u * D + v * E (mod p256)` at `st[dst .. dst + 7]`, preserving all other stack words, `sp`, `ra`,
and all FIFOs. -/
theorem sgUpdateDeP_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {dst raPc : Nat} {u v : BitVec 32}
    (hdst : dst = 48 ∨ (56 ≤ dst ∧ dst + 8 ≤ 65))
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0xa7c)
    (hsp : regs.get .x2 = sgSlotAddr 13) (h10 : regs.get .x10 = sgSlotAddr dst)
    (h8 : regs.get .x8 = u) (h9 : regs.get .x9 = v)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    let D := evalWords32 (stackSlice st 40 8 (by decide))
    let E := evalWords32 (stackSlice st 48 8 (by decide))
    ∃ c₁ sh₁ regs₁ st₁,
      (∀ clks : List (BitVec 30), clks.length = 560 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] sgUpdateDePPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ raPc ∧
      (evalWords32 (stackSlice st₁ dst 8 (by omega)) : Int) =
        sgUpdateDe2Fold p256Delta u.toInt v.toInt D E ∧
      (∀ s : Fin 65, ¬ (dst ≤ s.val ∧ s.val < dst + 8) → st₁ s = st s) ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 → regs₁.get r = regs.get r) ∧
      sh₁.fifos = sh₀.fifos := by
  dsimp only
  have hc := de_checks_2
  have hp := de_pcs_pure_2
  -- `0xa7c`: `jal x7, 0xa60` (ret `0xa80`) + `.Le14_de_mac`
  have hfd7c := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.1).1
  have hctJ0 := ct_step_jal (d := ⟨regs, mkXyzzKgMem st, {}⟩) (tgt := 0xa60)
    (by decide) (by decide) (by decide) hfd7c (by decide)
  have hJ0P := pure_ctrl_ok hp.1 4 (ev := .jump) trivial
  obtain ⟨r1, st1, L1, h1_clo, h1_chi, hst1_pres, hmath1, h1_pres, hL1p, hL1pcs, hct1⟩ :=
    sgDeMac_ct (regs := regs.set .x7 (BitVec.ofNat 32 0xa80)) (st := st)
      (dst := dst) (retPc := 0xa80) hdst (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide), hsp])
      (by rw [RegFile.get_set_of_ne _ (by decide), h10])
      (by simp [RegFile.get_set_same])
      (by rw [RegFile.get_set_of_ne _ (by decide), h8])
      (by rw [RegFile.get_set_of_ne _ (by decide), h9]) huv
  -- `0xa80`: `jal x7, 0xa8a` (ret `0xa84`) + `.Lde_p_fold` #1
  have hfd80 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.1).1
  have hctJ1 := ct_step_jal (d := ⟨r1, mkXyzzKgMem st1, {}⟩) (tgt := 0xa8a)
    (by decide) (by decide) (by decide) hfd80 (by decide)
  have hJ1P := pure_ctrl_ok hp.2.1 4 (ev := .jump) trivial
  obtain ⟨r2, st2, L2, h2_clo, h2_chi, hst2_pres, hmath2, h2_10, h2_pres, hL2p, hL2pcs, hct2⟩ :=
    sgDePFold_ct (regs := r1.set .x7 (BitVec.ofNat 32 0xa84)) (st := st1)
      (dst := dst) (retPc := 0xa84) (Q := r1.get .x5) (by omega) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide), h1_pres .x10 (by simp),
        RegFile.get_set_of_ne _ (by decide), h10])
      (by rw [RegFile.get_set_of_ne _ (by decide)])
      (by simp [RegFile.get_set_same]) h1_clo h1_chi
  -- `0xa84`: `jal x7, 0xa8a` (ret `0xa88`) + `.Lde_p_fold` #2
  have hfd84 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.1).1
  have hctJ2 := ct_step_jal (d := ⟨r2, mkXyzzKgMem st2, {}⟩) (tgt := 0xa8a)
    (by decide) (by decide) (by decide) hfd84 (by decide)
  have hJ2P := pure_ctrl_ok hp.2.2.1 4 (ev := .jump) trivial
  obtain ⟨r3, st3, L3, _, _, hst3_pres, hmath3, _, h3_pres, hL3p, hL3pcs, hct3⟩ :=
    sgDePFold_ct (regs := r2.set .x7 (BitVec.ofNat 32 0xa88)) (st := st2)
      (dst := dst) (retPc := 0xa88) (Q := r2.get .x5) (by omega) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide), h2_10])
      (by rw [RegFile.get_set_of_ne _ (by decide)])
      (by simp [RegFile.get_set_same]) (by omega) (by omega)
  have hpres : ∀ r : Reg, r = .x1 ∨ r = .x2 → r3.get r = regs.get r := fun r hr => by
    rcases hr with rfl | rfl <;>
      rw [h3_pres _ (by simp), RegFile.get_set_of_ne _ (by decide), h2_pres _ (by simp),
        RegFile.get_set_of_ne _ (by decide), h1_pres _ (by simp),
        RegFile.get_set_of_ne _ (by decide)]
  -- `0xa88`: `ret`
  have hfd88 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.1).1
  have hra3 : r3.get .x1 = BitVec.ofNat 32 raPc := by rw [hpres .x1 (Or.inl rfl), hra]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨r3, mkXyzzKgMem st3, {}⟩) (by decide)
      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      hfd88 hra3)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hRetP := pure_ctrl_ok hp.2.2.2.1 2 (ev := .jalr (BitVec.ofNat 32 raPc)) trivial
  have hctAll :=
    (((((hctJ0.trans hct1).trans hctJ1).trans hct2).trans hctJ2).trans hct3).trans hctRet
  have hLp : checkLeakValidPure (((((([.fetch 0xa7c#32 4, .jump] ++ L1) ++
      [.fetch 0xa80#32 4, .jump]) ++ L2) ++ [.fetch 0xa84#32 4, .jump]) ++ L3) ++
      [.fetch 0xa88#32 2, .jalr (BitVec.ofNat 32 raPc)]) = true := by
    simp only [checkLeakValidPure_append, hJ0P, hL1p, hJ1P, hL2p, hJ2P, hL3p, hRetP]; rfl
  have hPcs : fetchPcsOfLeak (((((([.fetch 0xa7c#32 4, .jump] ++ L1) ++
      [.fetch 0xa80#32 4, .jump]) ++ L2) ++ [.fetch 0xa84#32 4, .jump]) ++ L3) ++
      [.fetch 0xa88#32 2, .jalr (BitVec.ofNat 32 raPc)]) = sgUpdateDePPcs := by
    simp only [fetchPcsOfLeak_append, hL1pcs, hL2pcs, hL3pcs, fetchPcsOfLeak, sgUpdateDePPcs,
      List.append_assoc]
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ := xyzzExec_of_ctReach hrel₀ hctAll hLp hraLt hraEv
  -- Exact match with `P256SafeGcdMath.sgUpdateDe2Fold`
  have h8lt : ∀ (s : Fin 65 → BitVec 32) (b : Nat) (hb : b + 8 ≤ 65),
      evalWords32 (stackSlice s b 8 hb) < 2 ^ 256 := fun s b hb => by
    have h := evalWords32_lt_pow (stackSlice s b 8 hb)
    rwa [stackSlice_length] at h
  have hL1lt : (evalWords32 (stackSlice st1 dst 8 (by omega)) : Int) < (2 ^ 256 : Int) := by
    exact_mod_cast h8lt st1 dst (by omega)
  have hL2lt : (evalWords32 (stackSlice st2 dst 8 (by omega)) : Int) < (2 ^ 256 : Int) := by
    exact_mod_cast h8lt st2 dst (by omega)
  have hL3lt : (evalWords32 (stackSlice st3 dst 8 (by omega)) : Int) < (2 ^ 256 : Int) := by
    exact_mod_cast h8lt st3 dst (by omega)
  have hsplit : ∀ (a b S : Int), 0 ≤ a → a < (2 ^ 256 : Int) →
      a + (2 ^ 256 : Int) * b = S → a = S.emod (2 ^ 256 : Int) ∧ b = S.ediv (2 ^ 256 : Int) := by
    intro a b S ha0 ha1 hEq
    constructor
    · change a = S % (2 ^ 256 : Int)
      rw [← hEq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha0 ha1]
    · change b = S / (2 ^ 256 : Int)
      rw [← hEq, Int.add_mul_ediv_left a b (by decide : (2 ^ 256 : Int) ≠ 0),
        Int.ediv_eq_zero_of_lt ha0 ha1, Int.zero_add]
  have h1sp := hsplit _ _ _ (Int.natCast_nonneg _) hL1lt hmath1
  have h2sp := hsplit _ _ _ (Int.natCast_nonneg _) hL2lt hmath2
  have hspec := sgUpdateDeP_spec (h8lt st 40 (by decide)) (h8lt st 48 (by decide)) huv
  have hmath3' : (evalWords32 (stackSlice st3 dst 8 (by omega)) : Int) +
      (2 ^ 256 : Int) * (r3.get .x5).toInt =
      sgUpdateDe2Fold p256Delta u.toInt v.toInt
        (evalWords32 (stackSlice st 40 8 (by decide)))
        (evalWords32 (stackSlice st 48 8 (by decide))) := by
    unfold sgUpdateDe2Fold
    dsimp only
    rw [hmath3, h2sp.1, h2sp.2, h1sp.1, h1sp.2]
  have hq2Zero : (r3.get .x5).toInt = 0 := by omega
  have hdeEq : (evalWords32 (stackSlice st3 dst 8 (by omega)) : Int) =
      sgUpdateDe2Fold p256Delta u.toInt v.toInt
        (evalWords32 (stackSlice st 40 8 (by decide)))
        (evalWords32 (stackSlice st 48 8 (by decide))) := by
    rw [hq2Zero, Int.mul_zero, Int.add_zero] at hmath3'
    exact hmath3'
  refine ⟨c₁, sh₁, r3, st3, fun clks hcl => ?_, hrel₁, hdeEq,
    fun s hs => by rw [hst3_pres s hs, hst2_pres s hs, hst1_pres s hs],
    hpres, hfif₁⟩
  rw [← hPcs]
  exact hEx clks (by rw [hPcs, sgUpdateDePPcs_length]; exact hcl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
