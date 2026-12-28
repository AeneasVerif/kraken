/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeAdd
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# FIFO0-Backed P-256 Canonical Reduction (`fe_freeze`)

Exact `XyzzExec` machine-code proof for `fe_freeze` (`0x6d0..0x724`, 208 steps):
computes `evalStack8 st src % p256 < p256`, alias-safe whenever `dst ≤ src ∨ src + 8 ≤ dst`
(covering both in-place `dst = src` and `fe_freeze(sp+52, sp+64)` in Phase 2 setup!).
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

private theorem sbbStep_pair_spec (a b br : BitVec 32) (hbr : br.toNat ≤ 1) :
    (sbbStep a b br).2.toNat ≤ 1 ∧
    (sbbStep a b br).1.toNat + b.toNat + br.toNat =
      a.toNat + 2 ^ 32 * (sbbStep a b br).2.toNat := by
  have h1 := sbb32_spec a br
  have h2 := sbb32_spec (a - br) b
  dsimp only [sbbStep] at h1 h2 ⊢
  have hlt1 := h1.1
  have hlt2 := h2.1
  have ha := a.isLt
  have hb := b.isLt
  have hsub := (a - br).isLt
  have hnoBoth : ¬ ((if BitVec.ult (a - br) b then 1#32 else 0#32).toNat = 1 ∧
      (if BitVec.ult a br then 1#32 else 0#32).toNat = 1) := by omega
  have hadd : ((if BitVec.ult (a - br) b then 1#32 else 0#32) +
      (if BitVec.ult a br then 1#32 else 0#32)).toNat =
      (if BitVec.ult (a - br) b then 1#32 else 0#32).toNat +
      (if BitVec.ult a br then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  rw [hadd]
  omega

/-! ## 3. `fe_freeze` (`0x6d0..0x724`, 208 Steps, Alias-Safe for `dst ≤ src ∨ src + 8 ≤ dst`) -/

noncomputable def feFrzPreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x12 .x0 .x11⟩)
  , (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩)
  , (4, ⟨.ADDI .x9 .x0 (.int64 135)⟩)
  , (4, ⟨.ADDI .x8 .x0 (.int64 64)⟩) ]

noncomputable def feFrzLp1PreSpecs : List (Nat × Instr) :=
  [ (4, ⟨.ANDI .x14 .x9 (.int64 1)⟩)
  , (4, ⟨.SUB .x14 .x0 .x14⟩)
  , (4, ⟨.ANDI .x15 .x8 (.int64 1)⟩)
  , (2, ⟨.OR .x14 .x14 .x15⟩)
  , (2, ⟨.LW .x13 { base := .x12, offset := .int64 0 }⟩)
  , (4, ⟨.SLTU .x15 .x13 .x5⟩)
  , (4, ⟨.SUB .x13 .x13 .x5⟩)
  , (4, ⟨.SLTU .x5 .x13 .x14⟩)
  , (2, ⟨.SUB .x13 .x13 .x14⟩) ]

noncomputable def feFrzLp1PostSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x5 .x5 .x15⟩)
  , (2, ⟨.SRLI .x8 .x8 1⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩)
  , (2, ⟨.SRLI .x9 .x9 1⟩) ]

noncomputable def feFrzMidSpecs : List (Nat × Instr) :=
  [ (4, ⟨.SUB .x8 .x0 .x5⟩)
  , (2, ⟨.ADD .x12 .x0 .x10⟩)
  , (2, ⟨.ADDI .x9 .x0 (.int64 8)⟩) ]

noncomputable def feFrzLp2PostSpecs : List (Nat × Instr) :=
  [ (2, ⟨.XOR .x13 .x13 .x14⟩)
  , (2, ⟨.AND .x13 .x13 .x8⟩)
  , (2, ⟨.XOR .x13 .x13 .x14⟩)
  , (2, ⟨.SW .x13 { base := .x12, offset := .int64 0 }⟩)
  , (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩)
  , (2, ⟨.ADDI .x9 .x9 (.int64 (-1))⟩) ]

theorem feFrz_pre_ok : checkHalfSpecs 0x6d0 feFrzPreSpecs = true := by decide +kernel
theorem feFrz_lp1Pre_ok : checkHalfSpecs 0x6dc feFrzLp1PreSpecs = true := by decide +kernel
theorem feFrz_lp1Post_ok : checkHalfSpecs 0x6fc feFrzLp1PostSpecs = true := by decide +kernel
theorem feFrz_bne1_ok : checkHalfSpecs 0x704 [(2, ⟨.BNE .x9 .x0 (.int64 (-40))⟩)] = true := by
  decide +kernel
theorem feFrz_mid_ok : checkHalfSpecs 0x706 feFrzMidSpecs = true := by decide +kernel
theorem feFrz_lw2_ok :
    checkHalfSpecs 0x70e [(2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)] = true := by
  decide +kernel
theorem feFrz_lp2Post_ok : checkHalfSpecs 0x712 feFrzLp2PostSpecs = true := by decide +kernel
theorem feFrz_bne2_ok : checkHalfSpecs 0x720 [(2, ⟨.BNE .x9 .x0 (.int64 (-18))⟩)] = true := by
  decide +kernel
theorem feFrz_ret_ok : checkHalfSpecs 0x722 [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by
  decide +kernel

private theorem feFrz_io6fa : checkBioIoOp 0x6fa 2 (.ADD .x16 .x0 .x13) = true := by decide +kernel
private theorem feFrz_io710 : checkBioIoOp 0x710 2 (.ADD .x14 .x0 .x16) = true := by decide +kernel

/-- Exact secret-independent PC trace of `fe_freeze` (208 steps). -/
noncomputable def feFreezePcs : List (BitVec 32) :=
  (blockPcs 0x6d0 feFrzPreSpecs).map (BitVec.ofNat 32) ++
  (List.replicate 8
    ((blockPcs 0x6dc feFrzLp1PreSpecs).map (BitVec.ofNat 32) ++ [0x6fa#32] ++
     (blockPcs 0x6fc feFrzLp1PostSpecs).map (BitVec.ofNat 32) ++ [0x704#32])).flatten ++
  (blockPcs 0x706 feFrzMidSpecs).map (BitVec.ofNat 32) ++
  (List.replicate 8
    ([0x70e#32, 0x710#32] ++
     (blockPcs 0x712 feFrzLp2PostSpecs).map (BitVec.ofNat 32) ++ [0x720#32])).flatten ++
  [0x722#32]

theorem feFreezePcs_length : feFreezePcs.length = 208 := by
  unfold feFreezePcs
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.length_map,
    blockPcs_length, List.length_cons, List.length_nil]
  decide

/-- The 8 32-bit limbs of `p256` generated on the fly by `(s1 = 0x87 >>> k, s0 = 0x40 >>> k)`. -/
noncomputable def p256LimbBv (k : Nat) : BitVec 32 :=
  (0#32 - (((135#32 : BitVec 32).ushiftRight k) &&& 1#32)) |||
  (((64#32 : BitVec 32).ushiftRight k) &&& 1#32)

private theorem evalWords32_p256LimbBv :
    evalWords32 (List.ofFn fun i : Fin 8 => p256LimbBv i.val) = p256 := by decide

/-- Recursively accumulate `m` limbs of `x - p256` in Pass 1 of `fe_freeze`. -/
noncomputable def feFrzSubAcc (st : Fin 65 → BitVec 32) (src : Nat) (hsrc : src + 8 ≤ 65) :
    Nat → List (BitVec 32) × BitVec 32
  | 0 => ([], 0#32)
  | m + 1 =>
    let prev := feFrzSubAcc st src hsrc m
    if hm : m < 8 then
      let p := sbbStep (st ⟨src + m, by omega⟩) (p256LimbBv m) prev.2
      (prev.1 ++ [p.1], p.2)
    else prev

private theorem evalWords32_singleton_frz (w : BitVec 32) : evalWords32 [w] = w.toNat := by
  simp [evalWords32, LimbGrind.evalRadix]

private theorem feFrzSubAcc_spec (st : Fin 65 → BitVec 32) (src : Nat) (hsrc : src + 8 ≤ 65)
    (m : Nat) (hm : m ≤ 8) :
    let res := feFrzSubAcc st src hsrc m
    res.1.length = m ∧ res.2.toNat ≤ 1 ∧
    evalWords32 res.1 + evalWords32 (List.ofFn fun i : Fin m => p256LimbBv i.val) =
      evalWords32 (stackSlice st src m (by omega)) + 2 ^ (32 * m) * res.2.toNat := by
  induction m with
  | zero => simp [feFrzSubAcc, stackSlice, evalWords32, LimbGrind.evalRadix]
  | succ k ih =>
    obtain ⟨hlen, hbr, heq⟩ := ih (by omega)
    have hk : k < 8 := by omega
    dsimp only [feFrzSubAcc]
    rw [dite_eq_left hk]
    let prev := feFrzSubAcc st src hsrc k
    let p := sbbStep (st ⟨src + k, by omega⟩) (p256LimbBv k) prev.2
    have hp := sbbStep_pair_spec (st ⟨src + k, by omega⟩) (p256LimbBv k) prev.2 hbr
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by
      rw [show 32 * (k + 1) = 32 * k + 32 by omega, Nat.pow_add]
    have hsl : stackSlice st src (k + 1) (by omega) =
        stackSlice st src k (by omega) ++ [st ⟨src + k, by omega⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro j hj _
      rw [stackSlice_length] at hj
      rw [stackSlice_getElem _ _ _ _ hj]
      by_cases hjk : j < k
      · rw [List.getElem_append_left (by rw [stackSlice_length]; exact hjk),
          stackSlice_getElem _ _ _ _ hjk]
      · have : j = k := by omega
        subst this
        rw [List.getElem_append_right (by rw [stackSlice_length]; exact Nat.le_refl _)]
        simp [stackSlice_length]
    have hpl : (List.ofFn fun i : Fin (k + 1) => p256LimbBv i.val) =
        (List.ofFn fun i : Fin k => p256LimbBv i.val) ++ [p256LimbBv k] := by
      apply List.ext_getElem (by simp)
      intro j hj _
      simp at hj
      simp only [List.getElem_ofFn]
      by_cases hjk : j < k
      · rw [List.getElem_append_left (by simp; exact hjk)]
        simp
      · have : j = k := by omega
        subst this
        rw [List.getElem_append_right (by simp)]
        simp
    refine ⟨by simp [hlen], hp.1, ?_⟩
    rw [evalWords32_append, hlen, evalWords32_singleton_frz, hpl, evalWords32_append,
      List.length_ofFn, evalWords32_singleton_frz, hsl, evalWords32_append, stackSlice_length,
      evalWords32_singleton_frz, hpow]
    have hmul : 2 ^ (32 * k) * (p.1.toNat + (p256LimbBv k).toNat + prev.2.toNat) =
        2 ^ (32 * k) * ((st ⟨src + k, by omega⟩).toNat + 2 ^ 32 * p.2.toNat) :=
      congrArg (2 ^ (32 * k) * ·) hp.2
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at hmul
    lia

private theorem feFrz_lp1_iter_exec {c : BioCoreState} {sh : BioSharedState}
    {r : RegFile 32} {st : Fin 65 → BitVec 32} {src k : Nat}
    (hsrc : src + 8 ≤ 65) (hk : k < 8)
    (hrel : XyzzRel c sh r st 0x6dc)
    (ha2 : r.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + k)))
    (ht0 : r.get .x5 = (feFrzSubAcc st src hsrc k).2)
    (hs1 : r.get .x9 = (135#32 : BitVec 32).ushiftRight k)
    (hs0 : r.get .x8 = (64#32 : BitVec 32).ushiftRight k)
    (hf0 : (sh.fifos.get 0).entries = (feFrzSubAcc st src hsrc k).1) :
    let next := feFrzSubAcc st src hsrc (k + 1)
    ∃ c' sh' r',
      (∀ clks : List (BitVec 30), clks.length = 15 →
        XyzzExec c sh clks c' sh'
          [.fifoPush 0 (sbbStep (st ⟨src + k, by omega⟩) (p256LimbBv k)
            (feFrzSubAcc st src hsrc k).2).1]
          ((blockPcs 0x6dc feFrzLp1PreSpecs).map (BitVec.ofNat 32) ++ [0x6fa#32] ++
           (blockPcs 0x6fc feFrzLp1PostSpecs).map (BitVec.ofNat 32) ++ [0x704#32])) ∧
      XyzzRel c' sh' r' st (if k < 7 then 0x6dc else 0x706) ∧
      (∀ reg : Reg, reg = .x2 ∨ reg = .x1 ∨ reg = .x10 ∨ reg = .x11 → r'.get reg = r.get reg) ∧
      r'.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + k + 1)) ∧
      r'.get .x5 = next.2 ∧
      r'.get .x9 = (135#32 : BitVec 32).ushiftRight (k + 1) ∧
      r'.get .x8 = (64#32 : BitVec 32).ushiftRight (k + 1) ∧
      (sh'.fifos.get 0).entries = next.1 ∧
      (∀ fid : FifoId, fid ≠ 0 → sh'.fifos.get fid = sh.fifos.get fid) := by
  have hpreLen : (feFrzSubAcc st src hsrc k).1.length = k :=
    (feFrzSubAcc_spec st src hsrc k (by omega)).1
  obtain ⟨brIn, hbrIn⟩ : ∃ v, (feFrzSubAcc st src hsrc k).2 = v := ⟨_, rfl⟩
  let a := st ⟨src + k, by omega⟩
  let pl := p256LimbBv k
  let b1 := if BitVec.ult a brIn then 1#32 else 0#32
  let t := a - brIn
  let b2 := if BitVec.ult t pl then 1#32 else 0#32
  let d := t - pl
  have ht0' : r.get .x5 = brIn := ht0.trans hbrIn
  have hrunPre : ∃ r1 L1,
      execPureBlock r st 0x6dc feFrzLp1PreSpecs = some (r1, st, L1) ∧
      r1.get .x13 = d ∧ r1.get .x5 = b2 ∧ r1.get .x15 = b1 ∧
      r1.get .x12 = r.get .x12 ∧ r1.get .x8 = r.get .x8 ∧ r1.get .x9 = r.get .x9 ∧
      (∀ reg : Reg, reg = .x2 ∨ reg = .x1 ∨ reg = .x10 ∨ reg = .x11 → r1.get reg = r.get reg) := by
    simp only [feFrzLp1PreSpecs, execPureBlock, execPureOp,
      RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0, ha2, ht0', hs1, hs0,
      ne_eq, reduceCtorEq, not_false_eq_true,
      stackAddr_bounds (src + k) 0 0 rfl (by omega), and_self, ↓reduceDIte,
      stackAddr_idx (src + k) 0 0 rfl (by omega)]
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun reg hreg => ?_⟩
    · simp [RegFile.get_set_same, d, t, a, pl, p256LimbBv]
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne, b2, t, a, pl, p256LimbBv]
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne, b1, a]
    · simp [RegFile.get_set_of_ne, ha2]
    · simp [RegFile.get_set_of_ne, hs0]
    · simp [RegFile.get_set_of_ne, hs1]
    · rcases hreg with rfl | rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨r1, L1, hex1, h13_1, h5_1, h15_1, h12_1, h8_1, h9_1, hpres1⟩ := hrunPre
  have hbytes1 : instrsBytes feFrzLp1PreSpecs = 0x1e := by decide
  have hleak1 := execPureBlock_leak_spec (by rw [hbytes1]; decide)
    (by decide +kernel : checkPcsValidPureFast (blockPcs 0x6dc feFrzLp1PreSpecs) = true) hex1
  have hct1 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by rw [hbytes1]; decide)
      feFrz_lp1Pre_ok hex1)
    rfl (by rw [show 0x6dc + instrsBytes feFrzLp1PreSpecs = 0x6fa by rw [hbytes1]]) rfl
  obtain ⟨c1, sh1, hEx1, hrel1, hfif1⟩ := xyzzExec_of_ctReach hrel hct1 hleak1.1
    (by decide) (by decide)
  have hw0 : (sh1.fifos.get 0).writable = true := by
    simp only [BioFifo.writable, hfif1, hf0, hpreLen, decide_eq_true_eq]
    unfold bioFifoDepth; omega
  obtain ⟨hPush, hrel2, hf0_2, hoth2⟩ := xyzz_step_mv_fifoPush (fid := 0) feFrz_io6fa
    (by decide) (by decide) hrel1 hw0
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hshr : ∀ w : BitVec 32, (w.ushiftRight k).ushiftRight 1 = w.ushiftRight (k + 1) := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight]
    congr 1
    omega
  have h1lt32 : (1 : Nat) < 32 := by decide
  have hrunPost : ∃ r3 L3,
      execPureBlock r1 st 0x6fc feFrzLp1PostSpecs = some (r3, st, L3) ∧
      r3.get .x5 = b2 + b1 ∧
      r3.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + k + 1)) ∧
      r3.get .x9 = (135#32 : BitVec 32).ushiftRight (k + 1) ∧
      r3.get .x8 = (64#32 : BitVec 32).ushiftRight (k + 1) ∧
      (∀ reg : Reg, reg = .x2 ∨ reg = .x1 ∨ reg = .x10 ∨ reg = .x11 → r3.get reg = r.get reg) := by
    simp only [feFrzLp1PostSpecs, execPureBlock, execPureOp, h1lt32, ↓reduceIte,
      RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      h5_1, h15_1, h12_1, h8_1, h9_1, ha2, hs0, hs1, h4, stackAddr_add4, hshr]
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, fun reg hreg => ?_⟩
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · simp [RegFile.get_set_same]
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · rcases hreg with rfl | rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne, hpres1]
  obtain ⟨r3, L3, hex3, h5_3, h12_3, h9_3, h8_3, hpres3⟩ := hrunPost
  have hbytes3 : instrsBytes feFrzLp1PostSpecs = 8 := by decide
  have hleak3 := execPureBlock_leak_spec (by rw [hbytes3]; decide)
    (by decide +kernel : checkPcsValidPureFast (blockPcs 0x6fc feFrzLp1PostSpecs) = true) hex3
  have hct3 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by rw [hbytes3]; decide)
      feFrz_lp1Post_ok hex3)
    rfl (by rw [show 0x6fc + instrsBytes feFrzLp1PostSpecs = 0x704 by rw [hbytes3]]) rfl
  have h704 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) feFrz_bne1_ok).1
  have hbrCond : (r3.get .x9 != r3.get .x0) = decide (k < 7) := by
    rw [h9_3, RegFile.get_x0]
    have h8c : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases h8c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbr := ct_step_branch (d := ⟨r3, mkXyzzKgMem st, {}⟩) (tgt := 0x6dc)
    (taken := decide (k < 7)) (by decide) (by decide) (by decide) h704
    (Or.inr (Or.inl ⟨.x9, .x0, -40, rfl, hbrCond, by decide⟩))
  have hpcTgt : (if decide (k < 7) = true then 0x6dc else 0x704 + 2) =
      (if k < 7 then 0x6dc else 0x706) := by by_cases h7 : k < 7 <;> simp [h7]
  have hctPost := ctReach_cast (hct3.trans hbr) rfl (by rw [hpcTgt]) rfl
  have hbrPure : checkLeakValidPure [.fetch 0x704#32 2, .branch (decide (k < 7))] = true :=
    checkLeakValidPure_of_fetch_mem
      (by decide +kernel : checkPcsValidPureFast [0x704] = true)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨c3, sh3, hEx3, hrel3, hfif3⟩ := xyzzExec_of_ctReach hrel2 hctPost
    (by rw [checkLeakValidPure_append, hleak3.1, hbrPure]; rfl)
    (by split <;> decide) (by split <;> decide)
  have hnextDef : feFrzSubAcc st src hsrc (k + 1) =
      ((feFrzSubAcc st src hsrc k).1 ++ [d], b2 + b1) := by
    simp only [feFrzSubAcc, dite_eq_left hk, hbrIn, sbbStep, a, pl, b1, t, b2, d]
  refine ⟨c3, sh3, r3, fun clks hcl => ?_, hrel3, hpres3, h12_3,
    by rw [hnextDef]; exact h5_3, h9_3, h8_3,
    by rw [hnextDef, hfif3, hf0_2, hfif1, hf0, h13_1],
    fun fid hne => by rw [hfif3, hoth2 fid hne, hfif1]⟩
  have hsp1 : clks = clks.take 9 ++ [clks[9]'(by omega)] ++ clks.drop 10 := by
    have := (List.take_append_drop 9 clks).symm
    have hd : clks.drop 9 = clks[9]'(by omega) :: clks.drop 10 :=
      List.drop_eq_getElem_cons (by omega)
    rw [hd] at this
    simpa only [List.append_assoc, List.singleton_append] using this
  rw [hsp1]
  have hA := hEx1 (clks.take 9) (by simp [hleak1.2.2, hcl, feFrzLp1PreSpecs])
  have hB := hPush (clks[9]'(by omega))
  have hC := hEx3 (clks.drop 10) (by
    rw [fetchPcsOfLeak_append, List.length_append, hleak3.2.2]
    simp [hcl, feFrzLp1PostSpecs, fetchPcsOfLeak])
  have hcomp := (hA.trans hB).trans hC
  rw [hleak1.2.1, fetchPcsOfLeak_append, hleak3.2.1] at hcomp
  have hBrPcs : fetchPcsOfLeak [.fetch 0x704#32 2, .branch (decide (k < 7))] = [0x704#32] := rfl
  rw [hBrPcs, h13_1] at hcomp
  simp only [List.nil_append, List.append_nil, List.append_assoc] at hcomp
  have hdEq : d = (sbbStep (st ⟨src + k, by omega⟩) (p256LimbBv k)
      (feFrzSubAcc st src hsrc k).2).1 := by
    simp only [sbbStep, hbrIn, a, pl, t, d]
  rw [hdEq] at hcomp
  simpa only [List.append_assoc] using hcomp

private theorem muxWord_spec (x d : BitVec 32) (br : BitVec 32) (hbr : br.toNat ≤ 1) :
    d ^^^ ((x ^^^ d) &&& (0#32 - br)) = if br = 1#32 then x else d := by
  have h01 : br = 0#32 ∨ br = 1#32 := by
    have : br.toNat = 0 ∨ br.toNat = 1 := by omega
    rcases this with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  rcases h01 with rfl | rfl
  · simp
  · have hm : (0#32 - 1#32 : BitVec 32) = BitVec.allOnes 32 := by decide
    simp only [hm, ↓reduceIte, BitVec.and_allOnes]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp; cases x.getLsbD i <;> cases d.getLsbD i <;> rfl

/-- Full `XyzzExec` spec for `fe_freeze(a0=dst, a1=src)` (`0x6d0` → `raPc`, 208 steps):
writes canonical `evalStack8 st src % p256 < p256` at `dst` (alias-safe whenever
`dst ≤ src ∨ src + 8 ≤ dst`). -/
theorem feFreeze_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {dst src raPc : Nat}
    (hdst : dst + 8 ≤ 65) (hsrc : src + 8 ≤ 65)
    (halias : dst ≤ src ∨ src + 8 ≤ dst)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x6d0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hf0 : (sh₀.fifos.get 0).entries = []) :
    ∃ c₁ sh₁ regs₁ outWs ops,
      outWs.length = 8 ∧
      evalWords32 outWs = evalStack8 st src hsrc % p256 ∧
      (∀ clks : List (BitVec 30), clks.length = 208 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops feFreezePcs) ∧
      XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st dst outWs) raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  -- Pre block `0x6d0..0x6dc`
  have hrunPre : ∃ rA LA,
      execPureBlock regs st 0x6d0 feFrzPreSpecs = some (rA, st, LA) ∧
      rA.get .x12 = regs.get .x11 ∧ rA.get .x5 = 0#32 ∧
      rA.get .x9 = 135#32 ∧ rA.get .x8 = 64#32 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 ∨ r = .x11 → rA.get r = regs.get r) := by
    simp only [feFrzPreSpecs, execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add]
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · simp [RegFile.get_set_same]
    · rcases hr with rfl | rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨rA, LA, hexA, h12A, h5A, h9A, h8A, hpresA⟩ := hrunPre
  have hleakA := execPureBlock_leak_spec (by decide)
    (by decide +kernel : checkPcsValidPureFast (blockPcs 0x6d0 feFrzPreSpecs) = true) hexA
  have hctA := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) feFrz_pre_ok hexA)
    rfl (by rw [show 0x6d0 + instrsBytes feFrzPreSpecs = 0x6dc by decide]) rfl
  obtain ⟨cA, shA, hExA, hrelA, hfifA⟩ := xyzzExec_of_ctReach hrel₀ hctA hleakA.1
    (by decide) (by decide)
  -- Pass 1 loop (8 × 15 = 120 steps)
  let lp1Pcs := (blockPcs 0x6dc feFrzLp1PreSpecs).map (BitVec.ofNat 32) ++ [0x6fa#32] ++
    (blockPcs 0x6fc feFrzLp1PostSpecs).map (BitVec.ofNat 32) ++ [0x704#32]
  have hLoop1 : ∀ (m : Nat) (hm : m ≤ 8),
      let acc := feFrzSubAcc st src hsrc m
      ∃ c' sh' r' ops1,
        (∀ clks : List (BitVec 30), clks.length = 15 * m →
          XyzzExec cA shA clks c' sh' ops1 (List.replicate m lp1Pcs).flatten) ∧
        XyzzRel c' sh' r' st (if m < 8 then 0x6dc else 0x706) ∧
        (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 ∨ r = .x11 → r'.get r = rA.get r) ∧
        r'.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + m)) ∧
        r'.get .x5 = acc.2 ∧
        r'.get .x9 = (135#32 : BitVec 32).ushiftRight m ∧
        r'.get .x8 = (64#32 : BitVec 32).ushiftRight m ∧
        (sh'.fifos.get 0).entries = acc.1 ∧
        (∀ fid : FifoId, fid ≠ 0 → sh'.fifos.get fid = sh₀.fifos.get fid) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨cA, shA, rA, [], fun clks hcl => ?_, hrelA, fun _ _ => rfl,
        by rw [h12A, ha1]; rfl, h5A, h9A, h8A, by rw [hfifA, hf0]; rfl,
        fun fid _ => by rw [hfifA]⟩
      cases clks with | nil => exact XyzzExec.refl hrelA.1 | cons _ _ => simp at hcl
    | succ k ih =>
      obtain ⟨cK, shK, rK, opsK, hExK, hrelK, hpresK, h12K, h5K, h9K, h8K, hf0K, hothK⟩ :=
        ih (by omega)
      have hk8 : k < 8 := by omega
      simp only [hk8, ↓reduceIte] at hrelK
      obtain ⟨cN, shN, rN, hExN, hrelN, hpresN, h12N, h5N, h9N, h8N, hf0N, hothN⟩ :=
        feFrz_lp1_iter_exec hsrc hk8 hrelK h12K h5K h9K h8K hf0K
      have hpcEq : (if k < 7 then 0x6dc else 0x706) = (if k + 1 < 8 then 0x6dc else 0x706) := by
        by_cases h7 : k < 7 <;> simp [h7, show (k + 1 < 8) ↔ (k < 7) by omega]
      rw [hpcEq] at hrelN
      refine ⟨cN, shN, rN,
        opsK ++ [.fifoPush 0 (sbbStep (st ⟨src + k, by omega⟩) (p256LimbBv k)
          (feFrzSubAcc st src hsrc k).2).1],
        fun clks hcl => ?_, hrelN,
        fun r hr => (hpresN r hr).trans (hpresK r hr), h12N, h5N, h9N, h8N, hf0N,
        fun fid hne => (hothN fid hne).trans (hothK fid hne)⟩
      rw [show clks = clks.take (15 * k) ++ clks.drop (15 * k) from (List.take_append_drop ..).symm]
      have hrep : (List.replicate (k + 1) lp1Pcs).flatten =
          (List.replicate k lp1Pcs).flatten ++ lp1Pcs := by
        rw [List.replicate_succ', List.flatten_append]; simp
      rw [hrep]
      exact (hExK (clks.take (15 * k)) (by simp [hcl])).trans
        (hExN (clks.drop (15 * k)) (by simp [hcl]; omega))
  obtain ⟨c1, sh1, r1, ops1, hEx1, hrel1, hpres1, _, h5_1, _, _, hf0_1, hoth1⟩ :=
    hLoop1 8 (Nat.le_refl _)
  simp only [Nat.lt_irrefl, ↓reduceIte] at hrel1
  -- Mid block `0x706..0x70e` (3 steps)
  have hAcc8 := feFrzSubAcc_spec st src hsrc 8 (Nat.le_refl _)
  generalize feFrzSubAcc st src hsrc 8 = acc8 at hAcc8 h5_1 hf0_1
  rcases acc8 with ⟨accWs, accBr⟩
  dsimp only at hAcc8 h5_1 hf0_1
  let mask := 0#32 - accBr
  have hrunMid : ∃ rM LM,
      execPureBlock r1 st 0x706 feFrzMidSpecs = some (rM, st, LM) ∧
      rM.get .x8 = mask ∧ rM.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      rM.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src) ∧ rM.get .x9 = 8#32 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → rM.get r = regs.get r) := by
    simp only [feFrzMidSpecs, execPureBlock, execPureOp,
      RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add,
      ne_eq, reduceCtorEq, not_false_eq_true, h5_1]
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne, mask]
    · simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
      rw [hpres1 .x10 (Or.inr (Or.inr (Or.inl rfl))),
        hpresA .x10 (Or.inr (Or.inr (Or.inl rfl))), ha0]
    · simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hpres1 .x11 (Or.inr (Or.inr (Or.inr rfl))),
        hpresA .x11 (Or.inr (Or.inr (Or.inr rfl))), ha1]
    · simp [RegFile.get_set_same]
    · rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne, hpres1, hpresA]
  obtain ⟨rM, LM, hexM, h8M, h12M, h11M, h9M, hpresM⟩ := hrunMid
  have hleakM := execPureBlock_leak_spec (by decide)
    (by decide +kernel : checkPcsValidPureFast (blockPcs 0x706 feFrzMidSpecs) = true) hexM
  have hctM := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) feFrz_mid_ok hexM)
    rfl (by rw [show 0x706 + instrsBytes feFrzMidSpecs = 0x70e by decide]) rfl
  obtain ⟨cM, shM, hExM, hrelM, hfifM⟩ := xyzzExec_of_ctReach hrel1 hctM hleakM.1
    (by decide) (by decide)
  -- Pass 2 mux loop (8 × 10 = 80 steps)
  let outWs : List (BitVec 32) := if accBr = 1#32 then stackSlice st src 8 hsrc else accWs
  have houtLen : outWs.length = 8 := by
    dsimp only [outWs]; split <;> simp [stackSlice_length, hAcc8.1]
  let lp2Pcs := [0x70e#32, 0x710#32] ++
    (blockPcs 0x712 feFrzLp2PostSpecs).map (BitVec.ofNat 32) ++ [0x720#32]
  have hLoop2 : ∀ (m : Nat) (hm : m ≤ 8),
      ∃ c' sh' r' ops2,
        (∀ clks : List (BitVec 30), clks.length = 10 * m →
          XyzzExec cM shM clks c' sh' ops2 (List.replicate m lp2Pcs).flatten) ∧
        XyzzRel c' sh' r' (stackWriteSlice st dst (outWs.take m))
          (if m < 8 then 0x70e else 0x722) ∧
        (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → r'.get r = regs.get r) ∧
        r'.get .x8 = mask ∧
        r'.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + m)) ∧
        r'.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (dst + m)) ∧
        r'.get .x9 = BitVec.ofNat 32 (8 - m) ∧
        (sh'.fifos.get 0).entries = accWs.drop m ∧
        (∀ fid : FifoId, fid ≠ 0 → sh'.fifos.get fid = sh₀.fifos.get fid) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨cM, shM, rM, [], fun clks hcl => ?_, by simpa [stackWriteSlice_nil] using hrelM,
        hpresM, h8M, h11M, h12M, h9M, by rw [hfifM, hf0_1]; rfl,
        fun fid hne => by rw [hfifM, hoth1 fid hne]⟩
      cases clks with | nil => exact XyzzExec.refl hrelM.1 | cons _ _ => simp at hcl
    | succ k ih =>
      obtain ⟨cK, shK, rK, opsK, hExK, hrelK, hpresK, h8K, h11K, h12K, h9K, hf0K, hothK⟩ :=
        ih (by omega)
      have hk8 : k < 8 := by omega
      simp only [hk8, ↓reduceIte] at hrelK
      let stK := stackWriteSlice st dst (outWs.take k)
      have hsrcPres : stK ⟨src + k, by omega⟩ = st ⟨src + k, by omega⟩ := by
        have hlenTk : (outWs.take k).length = k := by simp [houtLen]; omega
        unfold stK stackWriteSlice
        dsimp only
        have hno : ¬ (dst ≤ src + k ∧ src + k < dst + (outWs.take k).length) := by
          rw [hlenTk]
          rcases halias with hle | hge <;> omega
        rw [dite_eq_right hno]
      -- Step 1: `lw a3, 0(a1)` at `0x70e`
      have h70e := (fetchDecode_of_halfSpecs_head (by decide) (by decide) feFrz_lw2_ok).1
      have hlw := ct_step_lw_stack (regs := rK) (st := stK) (csrs := {})
        (idx := ⟨src + k, by omega⟩) (by decide) h70e (by simp [h11K])
      obtain ⟨cA2, shA2, hExA2, hrelA2, hfifA2⟩ := xyzzExec_of_ctReach hrelK hlw
        (checkLeakValidPure_of_fetch_mem
          (by decide +kernel : checkPcsValidPureFast [0x70e] = true)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> first | decide | trivial))
        (by decide) (by decide)
      -- Step 2: `mv a4, x16` at `0x710`
      let dk := accWs[k]'(by rw [hAcc8.1]; exact hk8)
      have hdropK : accWs.drop k = dk :: accWs.drop (k + 1) :=
        List.drop_eq_getElem_cons (by rw [hAcc8.1]; exact hk8)
      obtain ⟨hPop, hrelB2, hf0B2, hothB2⟩ := xyzz_step_mv_fifoPop (fid := 0) feFrz_io710
        (by decide) (by decide) (by decide) hrelA2 (by rw [hfifA2, hf0K, hdropK])
      -- Steps 3..10: mux + store + advance + bne (`0x712..0x722`)
      let rB2 := (rK.set .x13 (stK ⟨src + k, by omega⟩)).set .x14 dk
      let xk := st ⟨src + k, by omega⟩
      let wk := dk ^^^ ((xk ^^^ dk) &&& mask)
      have hwk : wk = outWs[k]'(by rw [houtLen]; exact hk8) := by
        dsimp only [wk, mask, outWs]
        rw [muxWord_spec xk dk accBr hAcc8.2.1]
        by_cases hbr1 : accBr = 1#32
        · simp only [hbr1, ↓reduceIte]
          rw [stackSlice_getElem _ _ _ _ hk8]
        · simp only [hbr1, ↓reduceIte]
          rfl
      have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hsub9 : BitVec.ofNat 32 (8 - k) + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (7 - k) := by
        rw [show 8 - k = (7 - k) + 1 by omega]; exact bv_sub1_ofNat (7 - k) (by omega)
      have hstStep : stackSet stK ⟨dst + k, by omega⟩ wk =
          stackWriteSlice st dst (outWs.take (k + 1)) := by
        have htk : outWs.take (k + 1) = outWs.take k ++ [outWs[k]'(by rw [houtLen]; exact hk8)] :=
          List.take_succ_eq_append_getElem (by rw [houtLen]; exact hk8)
        have hlenTk : (outWs.take k).length = k := by simp [houtLen]; omega
        have hlenTk1 : (outWs.take k ++ [outWs[k]'(by rw [houtLen]; exact hk8)]).length = k + 1 :=
          by
          simp [houtLen]
          omega
        funext i
        by_cases hi : i = ⟨dst + k, by omega⟩
        · subst hi
          rw [stackSet_same, htk, hwk]
          unfold stackWriteSlice
          dsimp only
          have hc : dst ≤ dst + k ∧
              dst + k < dst + (outWs.take k ++ [outWs[k]'(by rw [houtLen]; exact hk8)]).length := by
            rw [hlenTk1]
            omega
          rw [dite_eq_left hc]
          have hidx : dst + k - dst = k := by omega
          simp only [hidx]
          rw [List.getElem_append_right (by rw [hlenTk]; exact Nat.le_refl _)]
          simp [hlenTk]
        · rw [stackSet_ne stK hi, htk]
          unfold stK stackWriteSlice
          have hne : i.val ≠ dst + k := fun h => hi (Fin.ext h)
          by_cases hrange : dst ≤ i.val ∧ i.val < dst + k
          · have hc1 : dst ≤ i.val ∧ i.val < dst + (outWs.take k).length := by
              rw [hlenTk]
              omega
            have hc2 : dst ≤ i.val ∧
                i.val < dst + (outWs.take k ++ [outWs[k]'(by rw [houtLen]; exact hk8)]).length := by
              rw [hlenTk1]
              omega
            rw [dite_eq_left hc1, dite_eq_left hc2]
            rw [List.getElem_append_left (by rw [hlenTk]; omega)]
          · have hc1 : ¬ (dst ≤ i.val ∧ i.val < dst + (outWs.take k).length) := by
              rw [hlenTk]
              omega
            have hc2 : ¬ (dst ≤ i.val ∧
                i.val < dst + (outWs.take k ++ [outWs[k]'(by rw [houtLen]; exact hk8)]).length) :=
                  by
              rw [hlenTk1]
              omega
            rw [dite_eq_right hc1, dite_eq_right hc2]
      have hrunPost2 : ∃ rC2 LC2,
          execPureBlock rB2 stK 0x712 feFrzLp2PostSpecs =
            some (rC2, stackWriteSlice st dst (outWs.take (k + 1)), LC2) ∧
          rC2.get .x8 = mask ∧
          rC2.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + k + 1)) ∧
          rC2.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (dst + k + 1)) ∧
          rC2.get .x9 = BitVec.ofNat 32 (7 - k) ∧
          (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → rC2.get r = regs.get r) := by
        simp only [feFrzLp2PostSpecs, execPureBlock, execPureOp, rB2,
          RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
          hsrcPres, h8K, h11K, h12K, h9K, h4, stackAddr_add4, hsub9,
          stackAddr_bounds (dst + k) 0 0 rfl (by omega), and_self, ↓reduceDIte,
          stackAddr_idx (dst + k) 0 0 rfl (by omega)]
        have hwkEq : ((xk ^^^ dk) &&& mask) ^^^ dk = wk := BitVec.xor_comm _ _
        have hstStep' : stackSet stK ⟨dst + k + 0, by omega⟩ (((xk ^^^ dk) &&& mask) ^^^ dk) =
            stackWriteSlice st dst (outWs.take (k + 1)) := by
          rw [hwkEq]
          exact hstStep
        rw [hstStep']
        refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
        · simp [RegFile.get_set_of_ne, h8K]
        · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
        · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
        · simp [RegFile.get_set_same]
        · rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne, hpresK]
      obtain ⟨rC2, LC2, hexC2, h8C2, h11C2, h12C2, h9C2, hpresC2⟩ := hrunPost2
      have hbytesC2 : instrsBytes feFrzLp2PostSpecs = 14 := by decide
      have hleakC2 := execPureBlock_leak_spec (by rw [hbytesC2]; decide)
        (by decide +kernel : checkPcsValidPureFast (blockPcs 0x712 feFrzLp2PostSpecs) = true) hexC2
      have hctC2 := ctReach_cast
        (ctReach_of_execPureBlock (csrs := {}) (by decide) (by rw [hbytesC2]; decide)
          feFrz_lp2Post_ok hexC2)
        rfl (by rw [show 0x712 + instrsBytes feFrzLp2PostSpecs = 0x720 by rw [hbytesC2]]) rfl
      have h720 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) feFrz_bne2_ok).1
      have hbrCond : (rC2.get .x9 != rC2.get .x0) = decide (k < 7) := by
        rw [h9C2, RegFile.get_x0]
        by_cases h7 : k < 7
        · simp only [h7, decide_true, bne_iff_ne]
          intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
        · have hk7 : k = 7 := by omega
          subst hk7; decide
      have hbr := ct_step_branch
        (d := ⟨rC2, mkXyzzKgMem (stackWriteSlice st dst (outWs.take (k + 1))), {}⟩)
        (tgt := 0x70e) (taken := decide (k < 7)) (by decide) (by decide) (by decide) h720
        (Or.inr (Or.inl ⟨.x9, .x0, -18, rfl, hbrCond, by decide⟩))
      have hpcTgt : (if decide (k < 7) = true then 0x70e else 0x720 + 2) =
          (if k < 7 then 0x70e else 0x722) := by by_cases h7 : k < 7 <;> simp [h7]
      have hctPost2 := ctReach_cast (hctC2.trans hbr) rfl (by rw [hpcTgt]) rfl
      have hbrPure : checkLeakValidPure [.fetch 0x720#32 2, .branch (decide (k < 7))] = true :=
        checkLeakValidPure_of_fetch_mem
          (by decide +kernel : checkPcsValidPureFast [0x720] = true)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> first | decide | trivial)
      obtain ⟨cN, shN, hExN, hrelN, hfifN⟩ := xyzzExec_of_ctReach hrelB2 hctPost2
        (by rw [checkLeakValidPure_append, hleakC2.1, hbrPure]; rfl)
        (by split <;> decide) (by split <;> decide)
      have hpcEq : (if k < 7 then 0x70e else 0x722) = (if k + 1 < 8 then 0x70e else 0x722) := by
        by_cases h7 : k < 7 <;> simp [h7, show (k + 1 < 8) ↔ (k < 7) by omega]
      rw [hpcEq] at hrelN
      refine ⟨cN, shN, rC2, opsK ++ [.fifoPop 0 dk], fun clks hcl => ?_, hrelN, hpresC2,
        h8C2, h11C2, h12C2, by rw [h9C2, show 7 - k = 8 - (k + 1) by omega],
        by rw [hfifN, hf0B2], fun fid hne => by rw [hfifN, hothB2 fid hne, hfifA2, hothK fid hne]⟩
      have hsp2 : clks = clks.take (10 * k) ++ [clks[10 * k]'(by omega)] ++
          [clks[10 * k + 1]'(by omega)] ++ clks.drop (10 * k + 2) := by
        have h1' := (List.take_append_drop (10 * k) clks).symm
        have hd1 : clks.drop (10 * k) = clks[10 * k]'(by omega) :: clks.drop (10 * k + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hd2 : clks.drop (10 * k + 1) =
            clks[10 * k + 1]'(by omega) :: clks.drop (10 * k + 2) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hd1, hd2] at h1'
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1'
      rw [hsp2]
      have hrep : (List.replicate (k + 1) lp2Pcs).flatten =
          (List.replicate k lp2Pcs).flatten ++ lp2Pcs := by
        rw [List.replicate_succ', List.flatten_append]
        simp
      rw [hrep]
      have eK := hExK (clks.take (10 * k)) (by simp [hcl])
      have eA2 := hExA2 [clks[10 * k]'(by omega)] rfl
      have eB2 := hPop (clks[10 * k + 1]'(by omega))
      have eN := hExN (clks.drop (10 * k + 2)) (by
        rw [fetchPcsOfLeak_append, List.length_append, hleakC2.2.2]
        simp [hcl, feFrzLp2PostSpecs, fetchPcsOfLeak]
        omega)
      have hcomp := ((eK.trans eA2).trans eB2).trans eN
      rw [fetchPcsOfLeak_append, hleakC2.2.1] at hcomp
      have hPcs1 : fetchPcsOfLeak [.fetch 0x70e#32 2,
        .load (0x0efc#32 + BitVec.ofNat 32 (4 * (src + k))) .W32] =
          [0x70e#32] := rfl
      have hPcs2 : fetchPcsOfLeak [.fetch 0x720#32 2, .branch (decide (k < 7))] = [0x720#32] := rfl
      rw [hPcs1, hPcs2] at hcomp
      simp only [List.append_nil, List.append_assoc] at hcomp
      simpa only [lp2Pcs, List.cons_append, List.nil_append, List.append_assoc] using hcomp
  obtain ⟨c2, sh2, r2, ops2, hEx2, hrel2, hpres2, _, _, _, _, hf0_2, hoth2⟩ :=
    hLoop2 8 (Nat.le_refl _)
  simp only [Nat.lt_irrefl, ↓reduceIte, List.take_of_length_le (Nat.le_of_eq houtLen)] at hrel2
  -- Return `0x722` (`JALR .x0 .x1 0`)
  have h722 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) feFrz_ret_ok).1
  have hra2 : r2.get .x1 = BitVec.ofNat 32 raPc := by
    rw [hpres2 .x1 (Or.inr (Or.inl rfl)), hra]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨r2, mkXyzzKgMem (stackWriteSlice st dst outWs), {}⟩)
      (by decide)
      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      h722 hra2)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hretPure : checkLeakValidPure [.fetch 0x722#32 2, .jalr (BitVec.ofNat 32 raPc)] = true :=
    checkLeakValidPure_of_fetch_mem (by decide +kernel : checkPcsValidPureFast [0x722] = true)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨cF, shF, hExF, hrelF, hfifF⟩ := xyzzExec_of_ctReach hrel2 hctRet hretPure hraLt hraEv
  -- Arithmetic: `evalWords32 outWs = evalStack8 st src % p256`
  have hArith : evalWords32 outWs = evalStack8 st src hsrc % p256 := by
    have hsub := hAcc8.2.2
    rw [evalWords32_p256LimbBv] at hsub
    have hXlt := evalStack8_lt st src hsrc
    have hDlt : evalWords32 accWs < 2 ^ 256 := evalWords32_8_lt hAcc8.1
    have hp2 : 2 ^ 256 < 2 * p256 := pow256_lt_two_p256
    have hbr := hAcc8.2.1
    unfold evalStack8 at hXlt ⊢
    dsimp only [outWs]
    by_cases hbr1 : accBr = 1#32
    · rw [ite_eq_left hbr1]
      have hbrN : accBr.toNat = 1 := by rw [hbr1]; rfl
      rw [hbrN] at hsub
      have hltP : evalWords32 (stackSlice st src 8 hsrc) < p256 := by omega
      exact (Nat.mod_eq_of_lt hltP).symm
    · rw [ite_eq_right hbr1]
      have hbr0 : accBr.toNat = 0 := by
        have : accBr.toNat = 0 ∨ accBr.toNat = 1 := by omega
        rcases this with h | h
        · exact h
        · exact absurd (BitVec.eq_of_toNat_eq h) hbr1
      rw [hbr0] at hsub
      have hgeP : p256 ≤ evalWords32 (stackSlice st src 8 hsrc) := by omega
      have hlt2P : evalWords32 (stackSlice st src 8 hsrc) - p256 < p256 := by omega
      have hmod : evalWords32 (stackSlice st src 8 hsrc) % p256 =
          evalWords32 (stackSlice st src 8 hsrc) - p256 := by
        have h1' : evalWords32 (stackSlice st src 8 hsrc) =
            (evalWords32 (stackSlice st src 8 hsrc) - p256) + p256 := by omega
        calc evalWords32 (stackSlice st src 8 hsrc) % p256
            = ((evalWords32 (stackSlice st src 8 hsrc) - p256) + p256) % p256 :=
              congrArg (· % p256) h1'
          _ = (evalWords32 (stackSlice st src 8 hsrc) - p256) % p256 := Nat.add_mod_right _ _
          _ = evalWords32 (stackSlice st src 8 hsrc) - p256 := Nat.mod_eq_of_lt hlt2P
      omega
  refine ⟨cF, shF, r2, outWs, ops1 ++ ops2, houtLen, hArith, fun clks hcl => ?_, hrelF, hpres2,
    by rw [hfifF, hf0_2, List.drop_eq_nil_of_le (by rw [hAcc8.1]; exact Nat.le_refl _)],
    fun fid hne => by rw [hfifF, hoth2 fid hne]⟩
  have hsp : clks = clks.take 4 ++ (clks.drop 4).take 120 ++ (clks.drop 124).take 3 ++
      (clks.drop 127).take 80 ++ clks.drop 207 := by
    have h1' := (List.take_append_drop 4 clks).symm
    have h2' := (List.take_append_drop 120 (clks.drop 4)).symm
    have h3' := (List.take_append_drop 3 (clks.drop 124)).symm
    have h4' := (List.take_append_drop 80 (clks.drop 127)).symm
    simp only [List.drop_drop] at h2' h3' h4'
    rw [h4'] at h3'
    rw [h3'] at h2'
    rw [h2'] at h1'
    simpa [List.append_assoc] using h1'
  rw [hsp]
  have eA := hExA (clks.take 4) (by rw [hleakA.2.2]; simp [hcl, feFrzPreSpecs])
  have e1 := hEx1 ((clks.drop 4).take 120) (by simp [hcl])
  have eM := hExM ((clks.drop 124).take 3) (by rw [hleakM.2.2]; simp [hcl, feFrzMidSpecs])
  have e2 := hEx2 ((clks.drop 127).take 80) (by simp [hcl])
  have eF := hExF (clks.drop 207) (by simp [hcl, fetchPcsOfLeak])
  have hcomp := (((eA.trans e1).trans eM).trans e2).trans eF
  rw [hleakA.2.1, hleakM.2.1] at hcomp
  have hRetPcs : fetchPcsOfLeak [.fetch 0x722#32 2, .jalr (BitVec.ofNat 32 raPc)] = [0x722#32] :=
    rfl
  rw [hRetPcs] at hcomp
  simp only [List.nil_append, List.append_nil, List.append_assoc] at hcomp
  have hPcsEq : (blockPcs 0x6d0 feFrzPreSpecs).map (BitVec.ofNat 32) ++
      ((List.replicate 8 lp1Pcs).flatten ++
       ((blockPcs 0x706 feFrzMidSpecs).map (BitVec.ofNat 32) ++
        ((List.replicate 8 lp2Pcs).flatten ++ [0x722#32]))) = feFreezePcs := by
    simp only [feFreezePcs, lp1Pcs, lp2Pcs, List.append_assoc]
  rw [hPcsEq] at hcomp
  simpa only [List.append_assoc] using hcomp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
