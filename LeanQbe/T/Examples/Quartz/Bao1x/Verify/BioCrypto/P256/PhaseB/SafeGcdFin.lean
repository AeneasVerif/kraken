/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.SafeGcdDe
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Verified SafeGCD `sg_finalize_n`, `ct_de_unred` & `ct_promote_n` (`P256.PhaseB.SafeGcdFin`)

Native `byteStepCTPure` (`CtProfile.bao1x`) + `SeparationMem` (`wordsAt`) machine-code proofs
directly over `phaseBTextImg`:
1. `sg_finalize_n_spec` (`0x095c..0x0a2e`): constant-time reduction mod `n256` + conditional
   negation by `sign(f0)` (`f0 ∈ {+1, -1}`).
2. `ct_de_unred_spec` (`0x0a30..0x0aa8`): unreduced growing-limb `(u*d + v*e)` for batches 2..8
   (supports both disjoint and in-place `outPtr = ePtr`).
3. `ct_promote_n_spec` (`0x0aa8..0x0ade`): constant-time signed-to-unsigned promotion mod `n256`
   matching `Math.ct_promote_n_math`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Arithmetic Helpers -/

private theorem bv32_addr_step4 (base : BitVec 32) (j : Nat) :
    base + BitVec.ofNat 32 (4 * j) + (4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (j + 1)) := by
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  rw [h4, BitVec.add_assoc]
  congr 1
  wnf_omega

private theorem bv32_sub_borrow_exact (a b bin : BitVec 32) (hb : bin.toNat ≤ 1) :
    let b1 : BitVec 32 := if a.ult bin then 1#32 else 0#32
    let d1 := a - bin
    let b2 : BitVec 32 := if d1.ult b then 1#32 else 0#32
    let d2 := d1 - b
    let bout := b2 + b1
    d2.toNat + b.toNat + bin.toNat = a.toNat + 2 ^ 32 * bout.toNat ∧ bout.toNat ≤ 1 := by
  dsimp only
  have ha := a.isLt
  have hblt := b.isLt
  have hbin := bin.isLt
  have h1 : (a - bin).toNat + bin.toNat =
      a.toNat + 2 ^ 32 * (if a.ult bin then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_sub, BitVec.ult]
    by_cases h : a.toNat < bin.toNat
    · simp only [decide_eq_true h, ↓reduceIte, show (1#32 : BitVec 32).toNat = 1 from rfl]
      omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
        show (0#32 : BitVec 32).toNat = 0 from rfl]
      omega
  have h2 : ((a - bin) - b).toNat + b.toNat =
      (a - bin).toNat + 2 ^ 32 * (if (a - bin).ult b then 1#32 else 0#32).toNat := by
    have hd1 := (a - bin).isLt
    rw [BitVec.toNat_sub, BitVec.ult]
    by_cases h : (a - bin).toNat < b.toNat
    · simp only [decide_eq_true h, ↓reduceIte, show (1#32 : BitVec 32).toNat = 1 from rfl]
      omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
        show (0#32 : BitVec 32).toNat = 0 from rfl]
      omega
  have hb1B : (if a.ult bin then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hb2B : (if (a - bin).ult b then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hd2Lt := (a - bin - b).isLt
  have hsum : (if (a - bin).ult b then 1#32 else 0#32).toNat +
      (if a.ult bin then 1#32 else 0#32).toNat ≤ 1 := by omega
  have hadd : ((if (a - bin).ult b then 1#32 else 0#32) +
      (if a.ult bin then 1#32 else 0#32)).toNat =
      (if (a - bin).ult b then 1#32 else 0#32).toNat +
      (if a.ult bin then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [hadd]
  omega

private theorem bv32_mux_mask (a b m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    b ^^^ ((a ^^^ b) &&& m) = (if m = 0#32 then b else a) := by
  rcases hm with rfl | rfl
  · simp
  · simp only [show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    have h1 : ∀ x : BitVec 32, x &&& 0xffffffff#32 = x := fun x => by
      have : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide
      rw [this, BitVec.and_allOnes]
    rw [h1, ← BitVec.xor_assoc, BitVec.xor_comm b a, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]

private theorem bv32_add_carry_alt (a b cin : BitVec 32) (hc : cin.toNat ≤ 1) :
    let s1 := b + cin
    let c1 : BitVec 32 := if s1.ult cin then 1#32 else 0#32
    let s2 := a + s1
    let c2 : BitVec 32 := if s2.ult s1 then 1#32 else 0#32
    let cout := c2 + c1
    s2.toNat + 2 ^ 32 * cout.toNat = a.toNat + b.toNat + cin.toNat ∧ cout.toNat ≤ 1 := by
  dsimp only
  have h1 := u32_add_carry_spec cin b
  rw [BitVec.add_comm cin b] at h1
  have h2 := u32_add_carry_spec (b + cin) a
  rw [BitVec.add_comm (b + cin) a] at h2
  have hc1B : (if (b + cin).ult cin then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hc2B : (if (a + (b + cin)).ult (b + cin) then 1#32 else 0#32).toNat ≤ 1 := by
    split <;> decide
  have ha := a.isLt
  have hb := b.isLt
  have hs2 := (a + (b + cin)).isLt
  have hsum : (if (a + (b + cin)).ult (b + cin) then 1#32 else 0#32).toNat +
      (if (b + cin).ult cin then 1#32 else 0#32).toNat ≤ 1 := by omega
  have hadd : ((if (a + (b + cin)).ult (b + cin) then 1#32 else 0#32) +
      (if (b + cin).ult cin then 1#32 else 0#32)).toNat =
      (if (a + (b + cin)).ult (b + cin) then 1#32 else 0#32).toNat +
      (if (b + cin).ult cin then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [hadd]
  omega

private theorem bv32_bne_dec_spec {m : Nat} (hm : m ≤ 8) :
    (BitVec.ofNat 32 m != 0#32) = (m != 0) := by
  match m, hm with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide

private theorem phaseBNWords_eval : evalWords32 phaseBNWords = n256 := by decide

private theorem phaseBRodata_n_at (i : Nat) (hi : i < 8) :
    phaseBRodataWords[4 + i]'(by
      simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
      omega) =
      phaseBNWords[i]'(by
        simp [phaseBNWords]
        omega) := by
  simp only [phaseBRodataWords, List.getElem_append_right (show phaseBKnWords.length ≤ 4 + i by
    simp [phaseBKnWords])]
  simp [phaseBKnWords]

private theorem rodata_n_addr (i : Nat) :
    0x0edc#32 + BitVec.ofNat 32 (4 * i) = 0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i)) := by
  wnf_omega

/-! ## 2. `sg_finalize_n` (`0x095c..0x0a2e`) -/

noncomputable def fnInit1 : List (Nat × Instr) := [
  (4, ⟨.AUIPC .x7 (.int64 0)⟩),
  (4, ⟨.ADDI .x7 .x7 (.int64 1408)⟩),
  (2, ⟨.ADD .x14 .x0 .x10⟩),
  (2, ⟨.ADD .x15 .x0 .x12⟩),
  (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩),
  (2, ⟨.ADDI .x3 .x0 (.int64 8)⟩)
]

noncomputable def fnSub1A : List (Nat × Instr) := [
  (4, ⟨.SLTU .x6 .x13 .x5⟩),
  (4, ⟨.SUB .x13 .x13 .x5⟩),
  (4, ⟨.SLTU .x5 .x13 .x4⟩),
  (4, ⟨.SUB .x13 .x13 .x4⟩)
]

noncomputable def fnSub1B : List (Nat × Instr) := [
  (2, ⟨.ADD .x5 .x5 .x6⟩),
  (2, ⟨.ADDI .x14 .x14 (.int64 4)⟩),
  (2, ⟨.ADDI .x15 .x15 (.int64 4)⟩),
  (2, ⟨.ADDI .x3 .x3 (.int64 (-1))⟩),
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (4, ⟨.ADDI .x7 .x7 (.int64 4)⟩)
]

noncomputable def fnInit2 : List (Nat × Instr) := [
  (4, ⟨.SUB .x5 .x0 .x5⟩),
  (2, ⟨.ADD .x14 .x0 .x10⟩),
  (2, ⟨.ADD .x15 .x0 .x12⟩),
  (2, ⟨.ADDI .x3 .x0 (.int64 8)⟩),
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)
]

noncomputable def fnMux1A : List (Nat × Instr) := [
  (4, ⟨.XOR .x13 .x13 .x6⟩),
  (4, ⟨.AND .x13 .x13 .x5⟩),
  (4, ⟨.XOR .x13 .x6 .x13⟩)
]

noncomputable def fnMux1B : List (Nat × Instr) := [
  (2, ⟨.ADDI .x14 .x14 (.int64 4)⟩),
  (2, ⟨.ADDI .x15 .x15 (.int64 4)⟩),
  (2, ⟨.ADDI .x3 .x3 (.int64 (-1))⟩)
]

noncomputable def fnInit3 : List (Nat × Instr) := [
  (4, ⟨.ADDI .x7 .x7 (.int64 (-32))⟩),
  (2, ⟨.ADD .x14 .x0 .x10⟩),
  (2, ⟨.ADD .x15 .x0 .x12⟩),
  (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩),
  (2, ⟨.ADDI .x3 .x0 (.int64 8)⟩)
]

noncomputable def fnSub2A : List (Nat × Instr) := [
  (4, ⟨.SLTU .x6 .x4 .x5⟩),
  (4, ⟨.SUB .x4 .x4 .x5⟩),
  (4, ⟨.SLTU .x5 .x4 .x13⟩),
  (4, ⟨.SUB .x13 .x4 .x13⟩)
]

noncomputable def fnSub2B1 : List (Nat × Instr) := [
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (4, ⟨.ADD .x5 .x5 .x6⟩),
  (2, ⟨.ADDI .x14 .x14 (.int64 4)⟩),
  (2, ⟨.ADDI .x15 .x15 (.int64 4)⟩)
]

noncomputable def fnSub2B2 : List (Nat × Instr) := [
  (2, ⟨.ADDI .x3 .x3 (.int64 (-1))⟩),
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (4, ⟨.ADDI .x7 .x7 (.int64 4)⟩)
]

noncomputable def fnInit4 : List (Nat × Instr) := [
  (4, ⟨.SRAI .x11 .x11 31⟩),
  (2, ⟨.ADD .x14 .x0 .x10⟩),
  (2, ⟨.ADD .x15 .x0 .x12⟩),
  (2, ⟨.ADDI .x3 .x0 (.int64 8)⟩),
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)
]

noncomputable def fnMux2A : List (Nat × Instr) := [
  (4, ⟨.XOR .x6 .x6 .x13⟩),
  (4, ⟨.AND .x6 .x6 .x11⟩),
  (4, ⟨.XOR .x13 .x13 .x6⟩)
]

noncomputable def fnMux2B : List (Nat × Instr) := [
  (2, ⟨.ADDI .x14 .x14 (.int64 4)⟩),
  (2, ⟨.ADDI .x15 .x15 (.int64 4)⟩),
  (2, ⟨.ADDI .x3 .x3 (.int64 (-1))⟩)
]

noncomputable def fnSub1LoopLeak (outPtr tmpPtr : BitVec 32) (i : Nat) : Nat → LeakTrace 32
  | 0 => []
  | m + 1 =>
    [.fetch 0x096c#32 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32,
     .fetch 0x096e#32 2,
     .fetch 0x0970#32 4, .load (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) .W32] ++
    aluBlockLeak 0x0974 fnSub1A ++
    [.fetch 0x0984#32 2, .store (tmpPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
    aluBlockLeak 0x0986 fnSub1B ++
    [.fetch 0x0994#32 4, .branch (m != 0)] ++
    fnSub1LoopLeak outPtr tmpPtr (i + 1) m

noncomputable def fnMux1LoopLeak (outPtr tmpPtr : BitVec 32) (i : Nat) : Nat → LeakTrace 32
  | 0 => []
  | m + 1 =>
    [.fetch 0x09a4#32 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32,
     .fetch 0x09a6#32 2,
     .fetch 0x09a8#32 4, .load (tmpPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
    aluBlockLeak 0x09ac fnMux1A ++
    [.fetch 0x09b8#32 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
    aluBlockLeak 0x09ba fnMux1B ++
    [.fetch 0x09c0#32 4, .branch (m != 0)] ++
    fnMux1LoopLeak outPtr tmpPtr (i + 1) m

noncomputable def fnSub2LoopLeak (outPtr tmpPtr : BitVec 32) (i : Nat) : Nat → LeakTrace 32
  | 0 => []
  | m + 1 =>
    [.fetch 0x09d0#32 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32,
     .fetch 0x09d2#32 2,
     .fetch 0x09d4#32 4, .load (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) .W32] ++
    aluBlockLeak 0x09d8 fnSub2A ++
    [.fetch 0x09e8#32 2, .store (tmpPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
    aluBlockLeak 0x09ea fnSub2B1 ++ aluBlockLeak 0x09f4 fnSub2B2 ++
    [.fetch 0x09fc#32 4, .branch (m != 0)] ++
    fnSub2LoopLeak outPtr tmpPtr (i + 1) m

noncomputable def fnMux2LoopLeak (outPtr tmpPtr : BitVec 32) (i : Nat) : Nat → LeakTrace 32
  | 0 => []
  | m + 1 =>
    [.fetch 0x0a0c#32 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32,
     .fetch 0x0a0e#32 2,
     .fetch 0x0a10#32 4, .load (tmpPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
    aluBlockLeak 0x0a14 fnMux2A ++
    [.fetch 0x0a20#32 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
    aluBlockLeak 0x0a22 fnMux2B ++
    [.fetch 0x0a28#32 4, .branch (m != 0)] ++
    fnMux2LoopLeak outPtr tmpPtr (i + 1) m

/-- Public-only CT leak trace of `sg_finalize_n` (`0x095c..0x0a2e`). -/
noncomputable def sgFinalizeNLeak (outPtr tmpPtr retPc : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak 0x095c fnInit1 ++ fnSub1LoopLeak outPtr tmpPtr 0 8 ++
  aluBlockLeak 0x0998 fnInit2 ++ fnMux1LoopLeak outPtr tmpPtr 0 8 ++
  aluBlockLeak 0x09c4 fnInit3 ++ fnSub2LoopLeak outPtr tmpPtr 0 8 ++
  aluBlockLeak 0x0a00 fnInit4 ++ fnMux2LoopLeak outPtr tmpPtr 0 8 ++
  [.fetch 0x0a2c#32 2, .jalr retPc]

private theorem fn_sub1_loop {outPtr tmpPtr : BitVec 32} {outWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hoL : outWs.length = 8) (hoAl : outPtr.toNat % 4 = 0) (htAl : tmpPtr.toNat % 4 = 0) :
    ∀ (rem i : Nat) (d : MachineData 32) (tr : LeakTrace 32) (tmpWs : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → tmpWs.length = 8 →
      d.regs.get .x3 = BitVec.ofNat 32 rem →
      d.regs.get .x14 = outPtr + BitVec.ofNat 32 (4 * i) →
      d.regs.get .x15 = tmpPtr + BitVec.ofNat 32 (4 * i) →
      d.regs.get .x7 = 0x0edc#32 + BitVec.ofNat 32 (4 * i) →
      (d.regs.get .x5).toNat ≤ 1 →
      evalWords32 (tmpWs.take i) + evalWords32 (phaseBNWords.take i) =
        evalWords32 (outWs.take i) + 2 ^ (32 * i) * (d.regs.get .x5).toNat →
      (d.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure
        (fun st =>
          st.ms.pc = Int64.ofNat 0x0998 ∧
          st.ms.data.regs.get .x1 = d.regs.get .x1 ∧
          st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
          st.ms.data.regs.get .x10 = d.regs.get .x10 ∧
          st.ms.data.regs.get .x11 = d.regs.get .x11 ∧
          st.ms.data.regs.get .x12 = d.regs.get .x12 ∧
          st.ms.data.regs.get .x7 = 0x0edc#32 + BitVec.ofNat 32 32 ∧
          (st.ms.data.regs.get .x5).toNat ≤ 1 ∧
          (∃ tmpFin, tmpFin.length = 8 ∧
            evalWords32 tmpFin + n256 =
              evalWords32 outWs + 2 ^ 256 * (st.ms.data.regs.get .x5).toNat ∧
            (st.ms.data.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpFin ⋆
              wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
          st.leak = tr ++ fnSub1LoopLeak outPtr tmpPtr i rem)
        ⟨⟨d, Int64.ofNat 0x096c⟩, tr⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ h
    omega
  | succ m ih =>
    intro i d tr tmpWs _ hi htL h3 h14 h15 h7 hb hInv hmem
    have hro : RodataInv d.dmem :=
      ⟨wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpWs ⋆ R, fperm% hmem⟩
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have htAlI : isAligned .W32 (tmpPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hnAlI : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x14) (imm := 0)
      (base := outPtr) (ws := outWs)
      (R := wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) hro (by decide) (by decide)
      (by rw [h14, h0i, BitVec.add_zero]) (by omega) (by omega) hoAlI (fperm% hmem) ?_
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]) hro (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] = 2 by decide]
    refine pure_step_lw (sz := 4) (rd := .x4) (rs1 := .x7) (imm := 0)
      (base := 0x0ecc#32) (ws := phaseBRodataWords)
      (R := wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpWs ⋆ R) (i := 4 + i)
      (by decide) hro (by decide) (by decide)
      (by
        rf_norm [h7, h0i, BitVec.add_zero]
        exact rodata_n_addr i)
      (by
        simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
        omega) (by decide) hnAlI
      (fperm% hmem) ?_
    refine aluBlockPure_sound (block := fnSub1A) hro (by decide) ?_
    rw [show blockBytes fnSub1A = 16 by decide]
    refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x15) (imm := 0)
      (base := tmpPtr) (ws := tmpWs)
      (R := wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) (by decide) (by decide)
      (by rf_norm [fnSub1A, h15, h0i, BitVec.add_zero])
      (by omega) (by omega) htAlI (fperm% hmem) fun dm1 hdm1 =>
      ⟨⟨wordsAt outPtr outWs ⋆ wordsAt tmpPtr (tmpWs.set i _) ⋆ R, fperm% hdm1⟩, ?_⟩
    dsimp only at hdm1 ⊢
    have hro1 : RodataInv dm1 :=
      ⟨wordsAt outPtr outWs ⋆ wordsAt tmpPtr (tmpWs.set i _) ⋆ R, fperm% hdm1⟩
    refine aluBlockPure_sound (block := fnSub1B) hro1 (by decide) ?_
    rw [show blockBytes fnSub1B = 14 by decide]
    dsimp only
    have hsub := bv32_sub_borrow_exact (outWs[i]'(by omega))
      (phaseBNWords[i]'(by
        simp [phaseBNWords]
        omega)) (d.regs.get .x5) hb
    dsimp only at hsub
    have hnEq := phaseBRodata_n_at i (by omega)
    let rf1Pre := ((evalAluBlock (0x096c + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]
        (d.regs.set .x13 (outWs[i]'(by omega)))).set .x4
      (phaseBRodataWords[4 + i]'(by
        simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
        omega)))
    let w1 := (evalAluBlock (0x096c + 2 + 2 + 4) fnSub1A rf1Pre).get .x13
    change (wordsAt tmpPtr (tmpWs.set i w1) ⋆
      (wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) dm1 at hdm1
    have hwVal : w1 =
        outWs[i]'(by omega) - d.regs.get .x5 - phaseBNWords[i]'(by
          simp [phaseBNWords]
          omega) := by
      rf_norm [w1, fnSub1A, rf1Pre, hnEq]
    have hbVal : (evalAluBlock (0x096c + 2 + 2 + 4 + 16 + 2) fnSub1B
        (evalAluBlock (0x096c + 2 + 2 + 4) fnSub1A rf1Pre)).get .x5 =
        (if (outWs[i]'(by omega) - d.regs.get .x5).ult (phaseBNWords[i]'(by
          simp [phaseBNWords]
          omega))
          then 1#32 else 0#32) +
        (if (outWs[i]'(by omega)).ult (d.regs.get .x5) then 1#32 else 0#32) := by
      rf_norm [fnSub1B, fnSub1A, rf1Pre, hnEq]
    have h3Val : (evalAluBlock (0x096c + 2 + 2 + 4 + 16 + 2) fnSub1B
        (evalAluBlock (0x096c + 2 + 2 + 4) fnSub1A rf1Pre)).get .x3 = BitVec.ofNat 32 m := by
      rf_norm [fnSub1B, fnSub1A, rf1Pre, h3]
      exact bv32_add_neg1_eq (by omega) (by omega)
    have hInv' : evalWords32 ((tmpWs.set i w1).take (i + 1)) +
        evalWords32 (phaseBNWords.take (i + 1)) =
        evalWords32 (outWs.take (i + 1)) +
          2 ^ (32 * (i + 1)) * ((evalAluBlock (0x096c + 2 + 2 + 4 + 16 + 2) fnSub1B
            (evalAluBlock (0x096c + 2 + 2 + 4) fnSub1A rf1Pre)).get .x5).toNat := by
      have htake : (tmpWs.set i w1).take i = tmpWs.take i := by
        apply List.ext_getElem (by simp)
        intro k hk _
        rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by
          simp at hk
          omega)]
      rw [evalWords32_take_succ _ (by
        simp [htL]
        omega), htake,
        List.getElem_set_self (by
          simp [htL]
          omega),
        evalWords32_take_succ phaseBNWords (by
          simp [phaseBNWords]
          omega),
        evalWords32_take_succ outWs (by omega), hwVal, hbVal]
      have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow]
      have hmul : 2 ^ (32 * i) * ((outWs[i]'(by omega) - d.regs.get .x5 -
          phaseBNWords[i]'(by
            simp [phaseBNWords]
            omega)).toNat +
          (phaseBNWords[i]'(by
            simp [phaseBNWords]
            omega)).toNat + (d.regs.get .x5).toNat) =
          2 ^ (32 * i) * ((outWs[i]'(by omega)).toNat + 2 ^ 32 *
            ((if (outWs[i]'(by omega) - d.regs.get .x5).ult (phaseBNWords[i]'(by
              simp [phaseBNWords]
              omega))
              then 1#32 else 0#32) +
             (if (outWs[i]'(by omega)).ult (d.regs.get .x5) then 1#32 else 0#32)).toNat) :=
        congrArg (2 ^ (32 * i) * ·) hsub.1
      grind
    cases m with
    | zero =>
      have hi7 : i = 7 := by omega
      refine pure_step_branch (sz := 4) (op := .BNE .x3 .x0 (.int64 (-40)))
        (taken := false) (tgt := 0x096c) (by decide) hro1 (by decide) (by decide)
        ⟨.x3, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h3Val, RegFile.get_x0]
          decide)⟩)⟩
        (fun h => absurd h (by decide)) (.done _ ?_)
      have htk8 : ∀ ws : List (BitVec 32), ws.length = 8 → ws.take 8 = ws :=
        fun ws h => by rw [List.take_of_length_le (by omega)]
      rw [show i + 1 = 8 by omega, htk8 _ (by simp [htL]), htk8 phaseBNWords (by decide),
        htk8 outWs hoL, phaseBNWords_eval] at hInv'
      refine ⟨rfl,
        by rf_norm [fnSub1B, fnSub1A],
        by rf_norm [fnSub1B, fnSub1A],
        by rf_norm [fnSub1B, fnSub1A],
        by rf_norm [fnSub1B, fnSub1A],
        by rf_norm [fnSub1B, fnSub1A],
        by
          rf_norm [fnSub1B, fnSub1A, h7]
          simp [hi7],
        by
          rw [hbVal]
          exact hsub.2,
        ⟨tmpWs.set i w1, by simp [htL], hInv', fperm% hdm1⟩, ?_⟩
      dsimp only [fnSub1LoopLeak]
      rw [show aluBlockLeak (0x096c + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] =
        [.fetch 0x096e#32 2] from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl
    | succ m' =>
      refine pure_step_branch (sz := 4) (op := .BNE .x3 .x0 (.int64 (-40)))
        (taken := true) (tgt := 0x096c) (by decide) hro1 (by decide) (by decide)
        ⟨.x3, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h3Val, RegFile.get_x0]
          exact (bv32_bne_dec_spec (m := m' + 1) (by omega)).symm)⟩)⟩
        (fun _ => ⟨by decide, by decide, by decide⟩) ?_
      refine eventually_mono
        (ih (i + 1) _ _ (tmpWs.set i w1) (by omega) (by omega) (by simp [htL]) h3Val
          (by
            rf_norm [fnSub1B, fnSub1A, h14]
            exact bv32_addr_step4 outPtr i)
          (by
            rf_norm [fnSub1B, fnSub1A, h15]
            exact bv32_addr_step4 tmpPtr i)
          (by
            rf_norm [fnSub1B, fnSub1A, h7]
            exact bv32_addr_step4 0x0edc#32 i)
          (by
            rw [hbVal]
            exact hsub.2) hInv' (fperm% hdm1))
        fun st hst => ?_
      rcases hst with ⟨hpc, h1, h2, h10, h11, h12, h7', hb', hEx, hlk⟩
      refine ⟨hpc,
        by
          rw [h1]
          rf_norm [fnSub1B, fnSub1A],
        by
          rw [h2]
          rf_norm [fnSub1B, fnSub1A],
        by
          rw [h10]
          rf_norm [fnSub1B, fnSub1A],
        by
          rw [h11]
          rf_norm [fnSub1B, fnSub1A],
        by
          rw [h12]
          rf_norm [fnSub1B, fnSub1A],
        h7', hb', hEx, ?_⟩
      rw [hlk]
      dsimp only [fnSub1LoopLeak]
      rw [show aluBlockLeak (0x096c + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] =
        [.fetch 0x096e#32 2] from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl

private theorem fn_mux1_loop {outPtr tmpPtr mask : BitVec 32} {outOrig tmpWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hoL : outOrig.length = 8) (htL : tmpWs.length = 8)
    (hoAl : outPtr.toNat % 4 = 0) (htAl : tmpPtr.toNat % 4 = 0) :
    ∀ (rem i : Nat) (d : MachineData 32) (tr : LeakTrace 32) (outCur : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → (hoCurL : outCur.length = 8) →
      (∀ k (hk : k < 8), k < i → outCur[k]'(by omega) =
        if mask = 0#32 then tmpWs[k]'(by omega) else outOrig[k]'(by omega)) →
      (∀ k (hk : k < 8), i ≤ k → outCur[k]'(by omega) = outOrig[k]'(by omega)) →
      d.regs.get .x3 = BitVec.ofNat 32 rem →
      d.regs.get .x5 = mask →
      d.regs.get .x14 = outPtr + BitVec.ofNat 32 (4 * i) →
      d.regs.get .x15 = tmpPtr + BitVec.ofNat 32 (4 * i) →
      (d.dmem =⋆ wordsAt outPtr outCur ⋆ wordsAt tmpPtr tmpWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure
        (fun st =>
          st.ms.pc = Int64.ofNat 0x09c4 ∧
          st.ms.data.regs.get .x1 = d.regs.get .x1 ∧
          st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
          st.ms.data.regs.get .x7 = d.regs.get .x7 ∧
          st.ms.data.regs.get .x10 = d.regs.get .x10 ∧
          st.ms.data.regs.get .x11 = d.regs.get .x11 ∧
          st.ms.data.regs.get .x12 = d.regs.get .x12 ∧
          (st.ms.data.dmem =⋆ wordsAt outPtr (if mask = 0#32 then tmpWs else outOrig) ⋆
            wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
          st.leak = tr ++ fnMux1LoopLeak outPtr tmpPtr i rem)
        ⟨⟨d, Int64.ofNat 0x09a4⟩, tr⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ h
    omega
  | succ m ih =>
    intro i d tr outCur _ hi hoCurL hpre hsuf h3 h5 h14 h15 hmem
    have hro : RodataInv d.dmem :=
      ⟨wordsAt outPtr outCur ⋆ wordsAt tmpPtr tmpWs ⋆ R, fperm% hmem⟩
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have htAlI : isAligned .W32 (tmpPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x14) (imm := 0)
      (base := outPtr) (ws := outCur)
      (R := wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) hro (by decide) (by decide)
      (by rw [h14, h0i, BitVec.add_zero]) (by omega) (by omega) hoAlI (fperm% hmem) ?_
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]) hro (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] = 2 by decide]
    refine pure_step_lw (sz := 4) (rd := .x6) (rs1 := .x15) (imm := 0)
      (base := tmpPtr) (ws := tmpWs)
      (R := wordsAt outPtr outCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) hro (by decide) (by decide)
      (by rf_norm [h15, h0i, BitVec.add_zero]) (by omega) (by omega) htAlI
      (fperm% hmem) ?_
    refine aluBlockPure_sound (block := fnMux1A) hro (by decide) ?_
    rw [show blockBytes fnMux1A = 12 by decide]
    refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x14) (imm := 0)
      (base := outPtr) (ws := outCur)
      (R := wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) (by decide) (by decide)
      (by rf_norm [fnMux1A, h14, h0i, BitVec.add_zero])
      (by omega) (by omega) hoAlI (fperm% hmem) fun dm1 hdm1 =>
      ⟨⟨wordsAt outPtr (outCur.set i _) ⋆ wordsAt tmpPtr tmpWs ⋆ R, fperm% hdm1⟩, ?_⟩
    dsimp only at hdm1 ⊢
    have hro1 : RodataInv dm1 :=
      ⟨wordsAt outPtr (outCur.set i _) ⋆ wordsAt tmpPtr tmpWs ⋆ R, fperm% hdm1⟩
    refine aluBlockPure_sound (block := fnMux1B) hro1 (by decide) ?_
    rw [show blockBytes fnMux1B = 6 by decide]
    dsimp only
    let rfM1Pre := (evalAluBlock (0x09a4 + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]
        (d.regs.set .x13 (outCur[i]'(by omega)))).set .x6 (tmpWs[i]'(by omega))
    let wM1 := (evalAluBlock (0x09a4 + 2 + 2 + 4) fnMux1A rfM1Pre).get .x13
    change (wordsAt outPtr (outCur.set i wM1) ⋆
      (wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) dm1 at hdm1
    have hwVal : wM1 =
        if mask = 0#32 then tmpWs[i]'(by omega) else outOrig[i]'(by omega) := by
      rf_norm [wM1, fnMux1A, rfM1Pre]
      rw [h5, hsuf i (by omega) (Nat.le_refl i)]
      exact bv32_mux_mask _ _ mask hmask
    have h3Val : (evalAluBlock (0x09a4 + 2 + 2 + 4 + 12 + 2) fnMux1B
        (evalAluBlock (0x09a4 + 2 + 2 + 4) fnMux1A rfM1Pre)).get .x3 = BitVec.ofNat 32 m := by
      rf_norm [fnMux1B, fnMux1A, rfM1Pre, h3]
      exact bv32_add_neg1_eq (by omega) (by omega)
    cases m with
    | zero =>
      refine pure_step_branch (sz := 4) (op := .BNE .x3 .x0 (.int64 (-28)))
        (taken := false) (tgt := 0x09a4) (by decide) hro1 (by decide) (by decide)
        ⟨.x3, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h3Val, RegFile.get_x0]
          decide)⟩)⟩
        (fun h => absurd h (by decide)) (.done _ ?_)
      have houtEq : outCur.set i wM1 =
          if mask = 0#32 then tmpWs else outOrig := by
        apply List.ext_getElem (by split <;> simp [hoCurL, htL, hoL])
        intro k hk1 hk2
        by_cases hki : k = i
        · subst hki
          rw [List.getElem_set_self (by omega), hwVal]
          split <;> rfl
        · rw [List.getElem_set_ne (by omega)]
          have hlt : k < i := by
            simp [hoCurL] at hk1
            omega
          rw [hpre k (by
            simp [hoCurL] at hk1
            omega) hlt]
          split <;> rfl
      rw [houtEq] at hdm1
      refine ⟨rfl,
        by rf_norm [fnMux1B, fnMux1A],
        by rf_norm [fnMux1B, fnMux1A],
        by rf_norm [fnMux1B, fnMux1A],
        by rf_norm [fnMux1B, fnMux1A],
        by rf_norm [fnMux1B, fnMux1A],
        by rf_norm [fnMux1B, fnMux1A],
        fperm% hdm1, ?_⟩
      dsimp only [fnMux1LoopLeak]
      rw [show aluBlockLeak (0x09a4 + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] =
        [.fetch 0x09a6#32 2] from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl
    | succ m' =>
      refine pure_step_branch (sz := 4) (op := .BNE .x3 .x0 (.int64 (-28)))
        (taken := true) (tgt := 0x09a4) (by decide) hro1 (by decide) (by decide)
        ⟨.x3, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h3Val, RegFile.get_x0]
          exact (bv32_bne_dec_spec (m := m' + 1) (by omega)).symm)⟩)⟩
        (fun _ => ⟨by decide, by decide, by decide⟩) ?_
      refine eventually_mono
        (ih (i + 1) _ _ (outCur.set i wM1) (by omega) (by omega) (by simp [hoCurL])
          (fun k hk hlt => by
            by_cases hki : k = i
            · subst hki
              rw [List.getElem_set_self (by
                simp [hoCurL]
                omega)]
              exact hwVal
            · rw [List.getElem_set_ne (by omega)]
              exact hpre k hk (by omega))
          (fun k hk hge => (by
            rw [List.getElem_set_ne (by omega)]
            exact hsuf k hk (by omega)))
          h3Val (by rf_norm [fnMux1B, fnMux1A, h5])
          (by
            rf_norm [fnMux1B, fnMux1A, h14]
            exact bv32_addr_step4 outPtr i)
          (by
            rf_norm [fnMux1B, fnMux1A, h15]
            exact bv32_addr_step4 tmpPtr i)
          (fperm% hdm1))
        fun st hst => ?_
      rcases hst with ⟨hpc, h1, h2, h7, h10, h11, h12, hdm', hlk⟩
      refine ⟨hpc,
        by
          rw [h1]
          rf_norm [fnMux1B, fnMux1A],
        by
          rw [h2]
          rf_norm [fnMux1B, fnMux1A],
        by
          rw [h7]
          rf_norm [fnMux1B, fnMux1A],
        by
          rw [h10]
          rf_norm [fnMux1B, fnMux1A],
        by
          rw [h11]
          rf_norm [fnMux1B, fnMux1A],
        by
          rw [h12]
          rf_norm [fnMux1B, fnMux1A],
        hdm', ?_⟩
      rw [hlk]
      dsimp only [fnMux1LoopLeak]
      rw [show aluBlockLeak (0x09a4 + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] =
        [.fetch 0x09a6#32 2] from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl

private theorem fn_sub2_loop {outPtr tmpPtr : BitVec 32} {outWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hoL : outWs.length = 8) (hoAl : outPtr.toNat % 4 = 0) (htAl : tmpPtr.toNat % 4 = 0) :
    ∀ (rem i : Nat) (d : MachineData 32) (tr : LeakTrace 32) (tmpWs : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → tmpWs.length = 8 →
      d.regs.get .x3 = BitVec.ofNat 32 rem →
      d.regs.get .x14 = outPtr + BitVec.ofNat 32 (4 * i) →
      d.regs.get .x15 = tmpPtr + BitVec.ofNat 32 (4 * i) →
      d.regs.get .x7 = 0x0edc#32 + BitVec.ofNat 32 (4 * i) →
      (d.regs.get .x5).toNat ≤ 1 →
      evalWords32 (tmpWs.take i) + evalWords32 (outWs.take i) =
        evalWords32 (phaseBNWords.take i) + 2 ^ (32 * i) * (d.regs.get .x5).toNat →
      (d.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure
        (fun st =>
          st.ms.pc = Int64.ofNat 0x0a00 ∧
          st.ms.data.regs.get .x1 = d.regs.get .x1 ∧
          st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
          st.ms.data.regs.get .x10 = d.regs.get .x10 ∧
          st.ms.data.regs.get .x11 = d.regs.get .x11 ∧
          st.ms.data.regs.get .x12 = d.regs.get .x12 ∧
          (∃ tmpFin, tmpFin.length = 8 ∧
            evalWords32 tmpFin + evalWords32 outWs =
              n256 + 2 ^ 256 * (st.ms.data.regs.get .x5).toNat ∧
            (st.ms.data.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpFin ⋆
              wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
          st.leak = tr ++ fnSub2LoopLeak outPtr tmpPtr i rem)
        ⟨⟨d, Int64.ofNat 0x09d0⟩, tr⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ h
    omega
  | succ m ih =>
    intro i d tr tmpWs _ hi htL h3 h14 h15 h7 hb hInv hmem
    have hro : RodataInv d.dmem :=
      ⟨wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpWs ⋆ R, fperm% hmem⟩
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have htAlI : isAligned .W32 (tmpPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hnAlI : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x14) (imm := 0)
      (base := outPtr) (ws := outWs)
      (R := wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) hro (by decide) (by decide)
      (by rw [h14, h0i, BitVec.add_zero]) (by omega) (by omega) hoAlI (fperm% hmem) ?_
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]) hro (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] = 2 by decide]
    refine pure_step_lw (sz := 4) (rd := .x4) (rs1 := .x7) (imm := 0)
      (base := 0x0ecc#32) (ws := phaseBRodataWords)
      (R := wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpWs ⋆ R) (i := 4 + i)
      (by decide) hro (by decide) (by decide)
      (by
        rf_norm [h7, h0i, BitVec.add_zero]
        exact rodata_n_addr i)
      (by
        simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
        omega) (by decide) hnAlI
      (fperm% hmem) ?_
    refine aluBlockPure_sound (block := fnSub2A) hro (by decide) ?_
    rw [show blockBytes fnSub2A = 16 by decide]
    refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x15) (imm := 0)
      (base := tmpPtr) (ws := tmpWs)
      (R := wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) (by decide) (by decide)
      (by rf_norm [fnSub2A, h15, h0i, BitVec.add_zero])
      (by omega) (by omega) htAlI (fperm% hmem) fun dm1 hdm1 =>
      ⟨⟨wordsAt outPtr outWs ⋆ wordsAt tmpPtr (tmpWs.set i _) ⋆ R, fperm% hdm1⟩, ?_⟩
    dsimp only at hdm1 ⊢
    have hro1 : RodataInv dm1 :=
      ⟨wordsAt outPtr outWs ⋆ wordsAt tmpPtr (tmpWs.set i _) ⋆ R, fperm% hdm1⟩
    refine aluBlockPure_sound (block := fnSub2B1) hro1 (by decide) ?_
    rw [show blockBytes fnSub2B1 = 10 by decide]
    refine aluBlockPure_sound (block := fnSub2B2) hro1 (by decide) ?_
    rw [show blockBytes fnSub2B2 = 8 by decide]
    dsimp only
    have hsub := bv32_sub_borrow_exact (phaseBNWords[i]'(by
      simp [phaseBNWords]
      omega))
      (outWs[i]'(by omega)) (d.regs.get .x5) hb
    dsimp only at hsub
    have hnEq := phaseBRodata_n_at i (by omega)
    let rf2Pre := ((evalAluBlock (0x09d0 + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]
        (d.regs.set .x13 (outWs[i]'(by omega)))).set .x4
      (phaseBRodataWords[4 + i]'(by
        simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
        omega)))
    let w2 := (evalAluBlock (0x09d0 + 2 + 2 + 4) fnSub2A rf2Pre).get .x13
    change (wordsAt tmpPtr (tmpWs.set i w2) ⋆
      (wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) dm1 at hdm1
    have hwVal : w2 =
        phaseBNWords[i]'(by
          simp [phaseBNWords]
          omega) - d.regs.get .x5 - outWs[i]'(by omega) := by
      rf_norm [w2, fnSub2A, rf2Pre, hnEq]
    have hbVal : (evalAluBlock (0x09d0 + 2 + 2 + 4 + 16 + 2 + 10) fnSub2B2
        (evalAluBlock (0x09d0 + 2 + 2 + 4 + 16 + 2) fnSub2B1
          (evalAluBlock (0x09d0 + 2 + 2 + 4) fnSub2A rf2Pre))).get .x5 =
        (if (phaseBNWords[i]'(by
          simp [phaseBNWords]
          omega) - d.regs.get .x5).ult (outWs[i]'(by omega))
          then 1#32 else 0#32) +
        (if (phaseBNWords[i]'(by
          simp [phaseBNWords]
          omega)).ult (d.regs.get .x5) then 1#32 else 0#32) := by
      rf_norm [fnSub2B2, fnSub2B1, fnSub2A, rf2Pre, hnEq]
    have h3Val : (evalAluBlock (0x09d0 + 2 + 2 + 4 + 16 + 2 + 10) fnSub2B2
        (evalAluBlock (0x09d0 + 2 + 2 + 4 + 16 + 2) fnSub2B1
          (evalAluBlock (0x09d0 + 2 + 2 + 4) fnSub2A rf2Pre))).get .x3 = BitVec.ofNat 32 m := by
      rf_norm [fnSub2B2, fnSub2B1, fnSub2A, rf2Pre, h3]
      exact bv32_add_neg1_eq (by omega) (by omega)
    have hInv' : evalWords32 ((tmpWs.set i w2).take (i + 1)) +
        evalWords32 (outWs.take (i + 1)) =
        evalWords32 (phaseBNWords.take (i + 1)) +
          2 ^ (32 * (i + 1)) * ((evalAluBlock (0x09d0 + 2 + 2 + 4 + 16 + 2 + 10) fnSub2B2
            (evalAluBlock (0x09d0 + 2 + 2 + 4 + 16 + 2) fnSub2B1
              (evalAluBlock (0x09d0 + 2 + 2 + 4) fnSub2A rf2Pre))).get .x5).toNat := by
      have htake : (tmpWs.set i w2).take i = tmpWs.take i := by
        apply List.ext_getElem (by simp)
        intro k hk _
        rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by
          simp at hk
          omega)]
      rw [evalWords32_take_succ _ (by
        simp [htL]
        omega), htake,
        List.getElem_set_self (by
          simp [htL]
          omega),
        evalWords32_take_succ phaseBNWords (by
          simp [phaseBNWords]
          omega),
        evalWords32_take_succ outWs (by omega), hwVal, hbVal]
      have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow]
      have hmul := congrArg (2 ^ (32 * i) * ·) hsub.1
      grind
    cases m with
    | zero =>
      refine pure_step_branch (sz := 4) (op := .BNE .x3 .x0 (.int64 (-44)))
        (taken := false) (tgt := 0x09d0) (by decide) hro1 (by decide) (by decide)
        ⟨.x3, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h3Val, RegFile.get_x0]
          decide)⟩)⟩
        (fun h => absurd h (by decide)) (.done _ ?_)
      have htk8 : ∀ ws : List (BitVec 32), ws.length = 8 → ws.take 8 = ws :=
        fun ws h => by rw [List.take_of_length_le (by omega)]
      rw [show i + 1 = 8 by omega, htk8 _ (by simp [htL]), htk8 phaseBNWords (by decide),
        htk8 outWs hoL, phaseBNWords_eval] at hInv'
      refine ⟨rfl,
        by rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        by rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        by rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        by rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        by rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        ⟨tmpWs.set i w2, by simp [htL], hInv', fperm% hdm1⟩, ?_⟩
      dsimp only [fnSub2LoopLeak]
      rw [show aluBlockLeak (0x09d0 + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] =
        [.fetch 0x09d2#32 2] from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl
    | succ m' =>
      refine pure_step_branch (sz := 4) (op := .BNE .x3 .x0 (.int64 (-44)))
        (taken := true) (tgt := 0x09d0) (by decide) hro1 (by decide) (by decide)
        ⟨.x3, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h3Val, RegFile.get_x0]
          exact (bv32_bne_dec_spec (m := m' + 1) (by omega)).symm)⟩)⟩
        (fun _ => ⟨by decide, by decide, by decide⟩) ?_
      refine eventually_mono
        (ih (i + 1) _ _ (tmpWs.set i w2) (by omega) (by omega) (by simp [htL]) h3Val
          (by
            rf_norm [fnSub2B2, fnSub2B1, fnSub2A, h14]
            exact bv32_addr_step4 outPtr i)
          (by
            rf_norm [fnSub2B2, fnSub2B1, fnSub2A, h15]
            exact bv32_addr_step4 tmpPtr i)
          (by
            rf_norm [fnSub2B2, fnSub2B1, fnSub2A, h7]
            exact bv32_addr_step4 0x0edc#32 i)
          (by
            rw [hbVal]
            exact hsub.2) hInv' (fperm% hdm1))
        fun st hst => ?_
      rcases hst with ⟨hpc, h1, h2, h10, h11, h12, hEx, hlk⟩
      refine ⟨hpc,
        by
          rw [h1]
          rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        by
          rw [h2]
          rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        by
          rw [h10]
          rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        by
          rw [h11]
          rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        by
          rw [h12]
          rf_norm [fnSub2B2, fnSub2B1, fnSub2A],
        hEx, ?_⟩
      rw [hlk]
      dsimp only [fnSub2LoopLeak]
      rw [show aluBlockLeak (0x09d0 + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] =
        [.fetch 0x09d2#32 2] from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl

private theorem fn_mux2_loop {outPtr tmpPtr mask : BitVec 32} {outOrig tmpWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hoL : outOrig.length = 8) (htL : tmpWs.length = 8)
    (hoAl : outPtr.toNat % 4 = 0) (htAl : tmpPtr.toNat % 4 = 0) :
    ∀ (rem i : Nat) (d : MachineData 32) (tr : LeakTrace 32) (outCur : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → (hoCurL : outCur.length = 8) →
      (∀ k (hk : k < 8), k < i → outCur[k]'(by omega) =
        if mask = 0#32 then outOrig[k]'(by omega) else tmpWs[k]'(by omega)) →
      (∀ k (hk : k < 8), i ≤ k → outCur[k]'(by omega) = outOrig[k]'(by omega)) →
      d.regs.get .x3 = BitVec.ofNat 32 rem →
      d.regs.get .x11 = mask →
      d.regs.get .x14 = outPtr + BitVec.ofNat 32 (4 * i) →
      d.regs.get .x15 = tmpPtr + BitVec.ofNat 32 (4 * i) →
      (d.dmem =⋆ wordsAt outPtr outCur ⋆ wordsAt tmpPtr tmpWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure
        (fun st =>
          st.ms.pc = Int64.ofNat 0x0a2c ∧
          st.ms.data.regs.get .x1 = d.regs.get .x1 ∧
          st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
          (st.ms.data.dmem =⋆ wordsAt outPtr (if mask = 0#32 then outOrig else tmpWs) ⋆
            wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
          st.leak = tr ++ fnMux2LoopLeak outPtr tmpPtr i rem)
        ⟨⟨d, Int64.ofNat 0x0a0c⟩, tr⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ h
    omega
  | succ m ih =>
    intro i d tr outCur _ hi hoCurL hpre hsuf h3 h11 h14 h15 hmem
    have hro : RodataInv d.dmem :=
      ⟨wordsAt outPtr outCur ⋆ wordsAt tmpPtr tmpWs ⋆ R, fperm% hmem⟩
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have htAlI : isAligned .W32 (tmpPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x14) (imm := 0)
      (base := outPtr) (ws := outCur)
      (R := wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) hro (by decide) (by decide)
      (by rw [h14, h0i, BitVec.add_zero]) (by omega) (by omega) hoAlI (fperm% hmem) ?_
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]) hro (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] = 2 by decide]
    refine pure_step_lw (sz := 4) (rd := .x6) (rs1 := .x15) (imm := 0)
      (base := tmpPtr) (ws := tmpWs)
      (R := wordsAt outPtr outCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) hro (by decide) (by decide)
      (by rf_norm [h15, h0i, BitVec.add_zero]) (by omega) (by omega) htAlI
      (fperm% hmem) ?_
    refine aluBlockPure_sound (block := fnMux2A) hro (by decide) ?_
    rw [show blockBytes fnMux2A = 12 by decide]
    refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x14) (imm := 0)
      (base := outPtr) (ws := outCur)
      (R := wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) (by decide) (by decide)
      (by rf_norm [fnMux2A, h14, h0i, BitVec.add_zero])
      (by omega) (by omega) hoAlI (fperm% hmem) fun dm1 hdm1 =>
      ⟨⟨wordsAt outPtr (outCur.set i _) ⋆ wordsAt tmpPtr tmpWs ⋆ R, fperm% hdm1⟩, ?_⟩
    dsimp only at hdm1 ⊢
    have hro1 : RodataInv dm1 :=
      ⟨wordsAt outPtr (outCur.set i _) ⋆ wordsAt tmpPtr tmpWs ⋆ R, fperm% hdm1⟩
    refine aluBlockPure_sound (block := fnMux2B) hro1 (by decide) ?_
    rw [show blockBytes fnMux2B = 6 by decide]
    dsimp only
    let rfM2Pre := (evalAluBlock (0x0a0c + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]
        (d.regs.set .x13 (outCur[i]'(by omega)))).set .x6 (tmpWs[i]'(by omega))
    let wM2 := (evalAluBlock (0x0a0c + 2 + 2 + 4) fnMux2A rfM2Pre).get .x13
    change (wordsAt outPtr (outCur.set i wM2) ⋆
      (wordsAt tmpPtr tmpWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) dm1 at hdm1
    have hwVal : wM2 =
        if mask = 0#32 then outOrig[i]'(by omega) else tmpWs[i]'(by omega) := by
      rf_norm [wM2, fnMux2A, rfM2Pre]
      rw [h11, hsuf i (by omega) (Nat.le_refl i)]
      exact bv32_mux_mask _ _ mask hmask
    have h3Val : (evalAluBlock (0x0a0c + 2 + 2 + 4 + 12 + 2) fnMux2B
        (evalAluBlock (0x0a0c + 2 + 2 + 4) fnMux2A rfM2Pre)).get .x3 = BitVec.ofNat 32 m := by
      rf_norm [fnMux2B, fnMux2A, rfM2Pre, h3]
      exact bv32_add_neg1_eq (by omega) (by omega)
    cases m with
    | zero =>
      refine pure_step_branch (sz := 4) (op := .BNE .x3 .x0 (.int64 (-28)))
        (taken := false) (tgt := 0x0a0c) (by decide) hro1 (by decide) (by decide)
        ⟨.x3, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h3Val, RegFile.get_x0]
          decide)⟩)⟩
        (fun h => absurd h (by decide)) (.done _ ?_)
      have houtEq : outCur.set i wM2 =
          if mask = 0#32 then outOrig else tmpWs := by
        apply List.ext_getElem (by split <;> simp [hoCurL, htL, hoL])
        intro k hk1 hk2
        by_cases hki : k = i
        · subst hki
          rw [List.getElem_set_self (by omega), hwVal]
          split <;> rfl
        · rw [List.getElem_set_ne (by omega)]
          have hlt : k < i := by
            simp [hoCurL] at hk1
            omega
          rw [hpre k (by
            simp [hoCurL] at hk1
            omega) hlt]
          split <;> rfl
      rw [houtEq] at hdm1
      refine ⟨rfl,
        by rf_norm [fnMux2B, fnMux2A],
        by rf_norm [fnMux2B, fnMux2A],
        fperm% hdm1, ?_⟩
      dsimp only [fnMux2LoopLeak]
      rw [show aluBlockLeak (0x0a0c + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] =
        [.fetch 0x0a0e#32 2] from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl
    | succ m' =>
      refine pure_step_branch (sz := 4) (op := .BNE .x3 .x0 (.int64 (-28)))
        (taken := true) (tgt := 0x0a0c) (by decide) hro1 (by decide) (by decide)
        ⟨.x3, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h3Val, RegFile.get_x0]
          exact (bv32_bne_dec_spec (m := m' + 1) (by omega)).symm)⟩)⟩
        (fun _ => ⟨by decide, by decide, by decide⟩) ?_
      refine eventually_mono
        (ih (i + 1) _ _ (outCur.set i wM2) (by omega) (by omega) (by simp [hoCurL])
          (fun k hk hlt => by
            by_cases hki : k = i
            · subst hki
              rw [List.getElem_set_self (by
                simp [hoCurL]
                omega)]
              exact hwVal
            · rw [List.getElem_set_ne (by omega)]
              exact hpre k hk (by omega))
          (fun k hk hge => (by
            rw [List.getElem_set_ne (by omega)]
            exact hsuf k hk (by omega)))
          h3Val (by rf_norm [fnMux2B, fnMux2A, h11])
          (by
            rf_norm [fnMux2B, fnMux2A, h14]
            exact bv32_addr_step4 outPtr i)
          (by
            rf_norm [fnMux2B, fnMux2A, h15]
            exact bv32_addr_step4 tmpPtr i)
          (fperm% hdm1))
        fun st hst => ?_
      rcases hst with ⟨hpc, h1, h2, hdm', hlk⟩
      refine ⟨hpc,
        by
          rw [h1]
          rf_norm [fnMux2B, fnMux2A],
        by
          rw [h2]
          rf_norm [fnMux2B, fnMux2A],
        hdm', ?_⟩
      rw [hlk]
      dsimp only [fnMux2LoopLeak]
      rw [show aluBlockLeak (0x0a0c + 2) [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] =
        [.fetch 0x0a0e#32 2] from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl

/-- Exact CT machine-code spec for `sg_finalize_n` (`0x095c..0x0a2e`):
given `outWs` (`evalWords32 outWs < 2^256`) and `f0` whose arithmetic sign (`f0.sshiftRight 31`)
matches `f20 ∈ {+1, -1}` (`0#32` for `+1`, `0xffffffff#32` for `-1`), reduces
`out := (evalWords32 outWs) % n256` and if `f20 = -1` replaces it with `n256 - out`
(for `evalWords32 outWs % n256 ≠ 0`, exact canonical residue `(f20 * evalWords32 outWs) % n256`). -/
theorem sg_finalize_n_spec {d : MachineData 32} {tr : LeakTrace 32}
    {outPtr tmpPtr retPc f0 : BitVec 32} {f20 : Int} {outWs tmpWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hoL : outWs.length = 8) (htL : tmpWs.length = 8)
    (hoAl : outPtr.toNat % 4 = 0) (htAl : tmpPtr.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (h1 : d.regs.get .x1 = retPc) (h10 : d.regs.get .x10 = outPtr)
    (h11 : d.regs.get .x11 = f0) (h12 : d.regs.get .x12 = tmpPtr)
    (hf0 : (f20 = 1 ∧ f0.sshiftRight 31 = 0#32) ∨ (f20 = -1 ∧ f0.sshiftRight 31 = 0xffffffff#32))
    (hnz : evalWords32 outWs % n256 ≠ 0)
    (hmem : d.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
        st.ms.data.regs.get .x1 = retPc ∧
        st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
        (∃ outFin tmpFin, outFin.length = 8 ∧ tmpFin.length = 8 ∧
          evalWords32 outFin < n256 ∧
          (evalWords32 outFin : Int) % (n256 : Int) =
            (f20 * (evalWords32 outWs : Int)) % (n256 : Int) ∧
          (st.ms.data.dmem =⋆ wordsAt outPtr outFin ⋆ wordsAt tmpPtr tmpFin ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ sgFinalizeNLeak outPtr tmpPtr retPc)
      ⟨⟨d, Int64.ofNat 0x095c⟩, tr⟩ := by
  have hro : RodataInv d.dmem :=
    ⟨wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmpWs ⋆ R, fperm% hmem⟩
  refine aluBlockPure_sound (block := fnInit1) hro (by decide) ?_
  rw [show blockBytes fnInit1 = 16 by decide]
  have h7init : (evalAluBlock 0x095c fnInit1 d.regs).get .x7 = 0x0edc#32 := by
    rf_norm [fnInit1]
    decide
  refine eventually_bind (fn_sub1_loop hoL hoAl htAl 8 0 _ _ tmpWs (by decide) rfl htL
    (by
      rf_norm [fnInit1]
      rfl)
    (by
      rf_norm [fnInit1, BitVec.zero_add, h10]
      simp [BitVec.add_zero])
    (by
      rf_norm [fnInit1, BitVec.zero_add, h12]
      simp [BitVec.add_zero])
    (by
      rw [h7init]
      simp [BitVec.add_zero])
    (by
      rf_norm [fnInit1]
      decide)
    (by
      rf_norm [fnInit1]
      simp [evalWords32_nil])
    hmem) fun st1 hst1 => ?_
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  rcases hst1 with ⟨hpc1, h1_1, h1_2, h1_10, h1_11, h1_12, h1_7, h1_bB, ⟨tmp1, ht1L, ht1Eq, hdm1⟩,
    hlk1⟩
  dsimp only at hpc1 h1_1 h1_2 h1_10 h1_11 h1_12 h1_7 h1_bB ht1Eq hdm1 hlk1
  subst hpc1
  have h1_1' : d1.regs.get .x1 = retPc := by
    rw [h1_1]
    rf_norm [fnInit1, h1]
  have h1_2' : d1.regs.get .x2 = d.regs.get .x2 := by
    rw [h1_2]
    rf_norm [fnInit1]
  have h1_10' : d1.regs.get .x10 = outPtr := by
    rw [h1_10]
    rf_norm [fnInit1, h10]
  have h1_11' : d1.regs.get .x11 = f0 := by
    rw [h1_11]
    rf_norm [fnInit1, h11]
  have h1_12' : d1.regs.get .x12 = tmpPtr := by
    rw [h1_12]
    rf_norm [fnInit1, h12]
  have hro1 : RodataInv d1.dmem := ⟨wordsAt outPtr outWs ⋆ wordsAt tmpPtr tmp1 ⋆ R, fperm% hdm1⟩
  refine aluBlockPure_sound (block := fnInit2) hro1 (by decide) ?_
  rw [show blockBytes fnInit2 = 12 by decide]
  let mask1 := 0#32 - d1.regs.get .x5
  have hmask1 : mask1 = 0#32 ∨ mask1 = 0xffffffff#32 := by
    have hb := h1_bB
    rcases (by omega : (d1.regs.get .x5).toNat = 0 ∨ (d1.regs.get .x5).toNat = 1) with h0 | h1v
    · left
      have : d1.regs.get .x5 = 0#32 := BitVec.eq_of_toNat_eq h0
      dsimp only [mask1]
      rw [this]
      decide
    · right
      have : d1.regs.get .x5 = 1#32 := BitVec.eq_of_toNat_eq h1v
      dsimp only [mask1]
      rw [this]
      decide
  refine eventually_bind (fn_mux1_loop hmask1 hoL ht1L hoAl htAl 8 0 _ _ outWs (by decide) rfl hoL
    (fun _ _ h => by omega) (fun _ _ _ => rfl)
    (by
      rf_norm [fnInit2]
      rfl)
    (by rf_norm [fnInit2, mask1])
    (by
      rf_norm [fnInit2, BitVec.zero_add, h1_10']
      simp [BitVec.add_zero])
    (by
      rf_norm [fnInit2, BitVec.zero_add, h1_12']
      simp [BitVec.add_zero])
    hdm1) fun st2 hst2 => ?_
  rcases st2 with ⟨⟨d2, pc2⟩, tr2⟩
  rcases hst2 with ⟨hpc2, h2_1, h2_2, h2_7, h2_10, h2_11, h2_12, hdm2, hlk2⟩
  dsimp only at hpc2 h2_1 h2_2 h2_7 h2_10 h2_11 h2_12 hdm2 hlk2
  subst hpc2
  let out1 := if mask1 = 0#32 then tmp1 else outWs
  have hout1L : out1.length = 8 := by
    dsimp only [out1]
    split <;> assumption
  have hout1Mod : evalWords32 out1 = evalWords32 outWs % n256 ∧ evalWords32 out1 < n256 := by
    have hoLt : evalWords32 outWs < 2 ^ 256 := by
      have h := evalWords32_lt_pow outWs
      rwa [hoL] at h
    have htLt : evalWords32 tmp1 < 2 ^ 256 := by
      have h := evalWords32_lt_pow tmp1
      rwa [ht1L] at h
    have hn2 : 2 ^ 256 < 2 * n256 := by decide
    have hnPos : 0 < n256 := by decide
    rcases (by omega : (d1.regs.get .x5).toNat = 0 ∨ (d1.regs.get .x5).toNat = 1) with h0 | h1v
    · have hm0 : mask1 = 0#32 := by
        have : d1.regs.get .x5 = 0#32 := BitVec.eq_of_toNat_eq h0
        dsimp only [mask1]
        rw [this]
        decide
      rw [h0] at ht1Eq
      have h1 : evalWords32 tmp1 = evalWords32 outWs - n256 := by omega
      have h2 : n256 ≤ evalWords32 outWs := by omega
      have h3 : evalWords32 outWs - n256 < n256 := by omega
      dsimp only [out1]
      rw [ite_eq_left hm0, h1]
      refine ⟨?_, h3⟩
      have hmod : evalWords32 outWs % n256 = evalWords32 outWs - n256 := by
        rw [show evalWords32 outWs % n256 = ((evalWords32 outWs - n256) + n256) % n256 by
            congr 1
            omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h3]
      exact hmod.symm
    · have hm1 : mask1 ≠ 0#32 := by
        have : d1.regs.get .x5 = 1#32 := BitVec.eq_of_toNat_eq h1v
        dsimp only [mask1]
        rw [this]
        decide
      rw [h1v] at ht1Eq
      have hlt : evalWords32 outWs < n256 := by omega
      dsimp only [out1]
      rw [ite_eq_right hm1]
      exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩
  have h2_1' : d2.regs.get .x1 = retPc := by
    rw [h2_1]
    rf_norm [fnInit2, h1_1']
  have h2_2' : d2.regs.get .x2 = d.regs.get .x2 := by
    rw [h2_2]
    rf_norm [fnInit2, h1_2']
  have h2_7' : d2.regs.get .x7 = 0x0edc#32 + BitVec.ofNat 32 32 := by
    rw [h2_7]
    rf_norm [fnInit2, h1_7]
  have h2_10' : d2.regs.get .x10 = outPtr := by
    rw [h2_10]
    rf_norm [fnInit2, h1_10']
  have h2_11' : d2.regs.get .x11 = f0 := by
    rw [h2_11]
    rf_norm [fnInit2, h1_11']
  have h2_12' : d2.regs.get .x12 = tmpPtr := by
    rw [h2_12]
    rf_norm [fnInit2, h1_12']
  have hro2 : RodataInv d2.dmem := ⟨wordsAt outPtr out1 ⋆ wordsAt tmpPtr tmp1 ⋆ R, fperm% hdm2⟩
  refine aluBlockPure_sound (block := fnInit3) hro2 (by decide) ?_
  rw [show blockBytes fnInit3 = 12 by decide]
  have h7back : (evalAluBlock 0x09c4 fnInit3 d2.regs).get .x7 = 0x0edc#32 := by
    rf_norm [fnInit3, h2_7']
    decide
  refine eventually_bind (fn_sub2_loop hout1L hoAl htAl 8 0 _ _ tmp1 (by decide) rfl ht1L
    (by
      rf_norm [fnInit3]
      rfl)
    (by
      rf_norm [fnInit3, BitVec.zero_add, h2_10']
      simp [BitVec.add_zero])
    (by
      rf_norm [fnInit3, BitVec.zero_add, h2_12']
      simp [BitVec.add_zero])
    (by
      rw [h7back]
      simp [BitVec.add_zero])
    (by
      rf_norm [fnInit3]
      decide)
    (by
      rf_norm [fnInit3]
      simp [evalWords32_nil])
    hdm2) fun st3 hst3 => ?_
  rcases st3 with ⟨⟨d3, pc3⟩, tr3⟩
  rcases hst3 with ⟨hpc3, h3_1, h3_2, h3_10, h3_11, h3_12, ⟨tmp2, ht2L, ht2Eq, hdm3⟩, hlk3⟩
  dsimp only at hpc3 h3_1 h3_2 h3_10 h3_11 h3_12 ht2Eq hdm3 hlk3
  subst hpc3
  have h3_1' : d3.regs.get .x1 = retPc := by
    rw [h3_1]
    rf_norm [fnInit3, h2_1']
  have h3_2' : d3.regs.get .x2 = d.regs.get .x2 := by
    rw [h3_2]
    rf_norm [fnInit3, h2_2']
  have h3_10' : d3.regs.get .x10 = outPtr := by
    rw [h3_10]
    rf_norm [fnInit3, h2_10']
  have h3_11' : d3.regs.get .x11 = f0 := by
    rw [h3_11]
    rf_norm [fnInit3, h2_11']
  have h3_12' : d3.regs.get .x12 = tmpPtr := by
    rw [h3_12]
    rf_norm [fnInit3, h2_12']
  have htmp2Val : evalWords32 tmp2 = n256 - evalWords32 out1 := by
    have ht2Lt : evalWords32 tmp2 < 2 ^ 256 := by
      have h := evalWords32_lt_pow tmp2
      rwa [ht2L] at h
    have hnLt : n256 < 2 ^ 256 := by decide
    have hlt := hout1Mod.2
    have hb0 : (d3.regs.get .x5).toNat = 0 := by omega
    rw [hb0] at ht2Eq
    omega
  have hro3 : RodataInv d3.dmem := ⟨wordsAt outPtr out1 ⋆ wordsAt tmpPtr tmp2 ⋆ R, fperm% hdm3⟩
  refine aluBlockPure_sound (block := fnInit4) hro3 (by decide) ?_
  rw [show blockBytes fnInit4 = 12 by decide]
  let mask2 := f0.sshiftRight 31
  have hmask2 : mask2 = 0#32 ∨ mask2 = 0xffffffff#32 := by
    rcases hf0 with ⟨_, hm⟩ | ⟨_, hm⟩
    · exact Or.inl hm
    · exact Or.inr hm
  refine eventually_bind (fn_mux2_loop hmask2 hout1L ht2L hoAl htAl 8 0 _ _ out1 (by
    decide) rfl hout1L
    (fun _ _ h => by omega) (fun _ _ _ => rfl)
    (by
      rf_norm [fnInit4]
      rfl)
    (by rf_norm [fnInit4, mask2, h3_11'])
    (by
      rf_norm [fnInit4, BitVec.zero_add, h3_10']
      simp [BitVec.add_zero])
    (by
      rf_norm [fnInit4, BitVec.zero_add, h3_12']
      simp [BitVec.add_zero])
    hdm3) fun st4 hst4 => ?_
  rcases st4 with ⟨⟨d4, pc4⟩, tr4⟩
  rcases hst4 with ⟨hpc4, h4_1, h4_2, hdm4, hlk4⟩
  dsimp only at hpc4 h4_1 h4_2 hdm4 hlk4
  subst hpc4
  let outFin := if mask2 = 0#32 then out1 else tmp2
  have h4_1' : d4.regs.get .x1 = retPc := by
    rw [h4_1]
    rf_norm [fnInit4, h3_1']
  have h4_2' : d4.regs.get .x2 = d.regs.get .x2 := by
    rw [h4_2]
    rf_norm [fnInit4, h3_2']
  have hro4 : RodataInv d4.dmem := ⟨wordsAt outPtr outFin ⋆ wordsAt tmpPtr tmp2 ⋆ R, fperm% hdm4⟩
  refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) hro4 (by decide) (by decide) h4_1' hev
    (.done _ ?_)
  refine ⟨rfl, h4_1', h4_2', ⟨outFin, tmp2, (by
    dsimp only [outFin]
    split <;> assumption), ht2L, ?_, ?_, hdm4⟩, ?_⟩
  · rcases hf0 with ⟨_, hm⟩ | ⟨_, hm⟩
    · dsimp only [outFin, mask2]
      rw [ite_eq_left hm]
      exact hout1Mod.2
    · have hne : mask2 ≠ 0#32 := by
        dsimp only [mask2]
        rw [hm]
        decide
      dsimp only [outFin]
      rw [ite_eq_right hne, htmp2Val]
      omega
  · rcases hf0 with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · dsimp only [outFin, mask2]
      rw [ite_eq_left hm, Int.one_mul]
      rw [hout1Mod.1, ← Int.natCast_emod]
      have hlt : evalWords32 outWs % n256 < n256 := Nat.mod_lt _ (by decide)
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
    · have hne : mask2 ≠ 0#32 := by
        dsimp only [mask2]
        rw [hm]
        decide
      dsimp only [outFin]
      rw [ite_eq_right hne, htmp2Val, hout1Mod.1]
      have hpos : 0 < evalWords32 outWs % n256 := Nat.pos_of_ne_zero hnz
      have hlt : evalWords32 outWs % n256 < n256 := Nat.mod_lt _ (by decide)
      have hsub : ((n256 - evalWords32 outWs % n256 : Nat) : Int) =
          (n256 : Int) - ((evalWords32 outWs % n256 : Nat) : Int) := by omega
      rw [hsub, Int.emod_eq_of_lt (by omega) (by omega)]
      have hdiv := Int.mul_ediv_add_emod (evalWords32 outWs : Int) (n256 : Int)
      have hmodE : ((evalWords32 outWs % n256 : Nat) : Int) =
        (evalWords32 outWs : Int) % (n256 : Int) :=
        Int.natCast_emod _ _
      have hmNn : 0 ≤ (evalWords32 outWs : Int) % (n256 : Int) :=
        Int.emod_nonneg _ (by decide)
      have hmLt : (evalWords32 outWs : Int) % (n256 : Int) < (n256 : Int) :=
        Int.emod_lt_of_pos _ (by decide)
      have hmPos : 0 < (evalWords32 outWs : Int) % (n256 : Int) := by
        rw [← hmodE]
        exact_mod_cast hpos
      rw [hmodE]
      have hrew : -1 * (evalWords32 outWs : Int) =
          ((n256 : Int) - (evalWords32 outWs : Int) % (n256 : Int)) +
            (-((evalWords32 outWs : Int) / (n256 : Int)) - 1) * (n256 : Int) := by grind
      rw [hrew, Int.add_mul_emod_self_right]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · rw [hlk4, hlk3, hlk2, hlk1]
    dsimp only [sgFinalizeNLeak]
    simp only [List.append_assoc]

/-! ## 3. `ct_de_unred` (`0x0a30..0x0aa8`) -/

noncomputable def ctDeInit : List (Nat × Instr) := [
  (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩),
  (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)
]

noncomputable def ctDeU1 : List (Nat × Instr) := [
  (4, ⟨.MUL .x15 .x8 .x13⟩),
  (4, ⟨.MULHSU .x3 .x8 .x13⟩),
  (4, ⟨.MUL .x13 .x9 .x14⟩),
  (4, ⟨.MULHSU .x4 .x9 .x14⟩),
  (2, ⟨.ADD .x15 .x15 .x13⟩),
  (2, ⟨.ADD .x3 .x3 .x4⟩)
]

noncomputable def ctDeU2 : List (Nat × Instr) := [
  (4, ⟨.SLTU .x13 .x15 .x13⟩),
  (2, ⟨.ADD .x15 .x15 .x5⟩)
]

noncomputable def ctDeU3 : List (Nat × Instr) := [
  (4, ⟨.SLTU .x14 .x15 .x5⟩),
  (4, ⟨.SRAI .x5 .x5 31⟩),
  (2, ⟨.ADD .x5 .x5 .x3⟩),
  (2, ⟨.ADD .x5 .x5 .x13⟩),
  (2, ⟨.ADD .x5 .x5 .x14⟩)
]

noncomputable def ctDeU4 : List (Nat × Instr) := [
  (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
  (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩),
  (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩),
  (4, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)
]

noncomputable def ctDeS1 : List (Nat × Instr) := [
  (4, ⟨.MUL .x15 .x8 .x13⟩),
  (4, ⟨.MULH .x3 .x8 .x13⟩),
  (4, ⟨.MUL .x13 .x9 .x14⟩),
  (4, ⟨.MULH .x4 .x9 .x14⟩),
  (2, ⟨.ADD .x15 .x15 .x13⟩),
  (2, ⟨.ADD .x3 .x3 .x4⟩)
]

noncomputable def ctDeUnredLoopLeak (outPtr dPtr ePtr : BitVec 32) (j : Nat) : Nat → LeakTrace 32
  | 0 => []
  | r + 1 =>
    [.fetch 0x0a38#32 2, .load (dPtr + BitVec.ofNat 32 (4 * j)) .W32,
     .fetch 0x0a3a#32 2, .load (ePtr + BitVec.ofNat 32 (4 * j)) .W32] ++
    aluBlockLeak 0x0a3c ctDeU1 ++ aluBlockLeak 0x0a50 ctDeU2 ++
    [.fetch 0x0a56#32 2, .store (outPtr + BitVec.ofNat 32 (4 * j)) .W32] ++
    aluBlockLeak 0x0a58 ctDeU3 ++ aluBlockLeak 0x0a66 ctDeU4 ++
    [.fetch 0x0a70#32 4, .branch (r != 0)] ++
    ctDeUnredLoopLeak outPtr dPtr ePtr (j + 1) r

/-- Public-only CT leak trace of `ct_de_unred` (`0x0a30..0x0aa8`). -/
noncomputable def ctDeUnredLeak (outPtr dPtr ePtr : BitVec 32) (m : Nat)
    (retPc : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak 0x0a30 ctDeInit ++
  [.fetch 0x0a34#32 4, .branch (m == 1)] ++
  ctDeUnredLoopLeak outPtr dPtr ePtr 0 (m - 1) ++
  [.fetch 0x0a74#32 2, .load (dPtr + BitVec.ofNat 32 (4 * (m - 1))) .W32,
   .fetch 0x0a76#32 2, .load (ePtr + BitVec.ofNat 32 (4 * (m - 1))) .W32] ++
  aluBlockLeak 0x0a78 ctDeS1 ++ aluBlockLeak 0x0a8c ctDeU2 ++
  [.fetch 0x0a92#32 2, .store (outPtr + BitVec.ofNat 32 (4 * (m - 1))) .W32] ++
  aluBlockLeak 0x0a94 ctDeU3 ++
  [.fetch 0x0aa2#32 4, .store (outPtr + BitVec.ofNat 32 (4 * m)) .W32,
   .fetch 0x0aa6#32 2, .jalr retPc]

private theorem ct_de_unred_loop {inplace : Bool} {m : Nat}
    {outPtr dPtr ePtr u v : BitVec 32} {dWs eWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hm2 : 2 ≤ m) (hm7 : m ≤ 7) (hdL : dWs.length = 8) (heL : eWs.length = 8)
    (hoAl : outPtr.toNat % 4 = 0) (hdAl : dPtr.toNat % 4 = 0) (heAl : ePtr.toNat % 4 = 0)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (rem j : Nat) (d : MachineData 32) (tr : LeakTrace 32) (outCur : List (BitVec 32)),
      1 ≤ rem → j + rem = m - 1 → (hoCurL : outCur.length = 8) →
      (inplace = true → outPtr = ePtr ∧ ∀ k (hk : k < 8), j ≤ k → outCur[k]'(by omega) = eWs[k]'(by
        omega)) →
      d.regs.get .x6 = BitVec.ofNat 32 rem →
      d.regs.get .x8 = u → d.regs.get .x9 = v →
      d.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * j) →
      d.regs.get .x11 = dPtr + BitVec.ofNat 32 (4 * j) →
      d.regs.get .x12 = ePtr + BitVec.ofNat 32 (4 * j) →
      (d.regs.get .x5).toInt.natAbs ≤ 2 ^ 30 →
      ((evalWords32 (outCur.take j) : Int) + (2 ^ (32 * j) : Int) * (d.regs.get .x5).toInt =
        u.toInt * (evalWords32 (dWs.take j) : Int) + v.toInt * (evalWords32 (eWs.take j) : Int)) →
      (d.dmem =⋆ deMem inplace outPtr dPtr ePtr outCur dWs eWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure
        (fun st =>
          st.ms.pc = Int64.ofNat 0x0a74 ∧
          st.ms.data.regs.get .x1 = d.regs.get .x1 ∧
          st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
          st.ms.data.regs.get .x8 = u ∧
          st.ms.data.regs.get .x9 = v ∧
          st.ms.data.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * (m - 1)) ∧
          st.ms.data.regs.get .x11 = dPtr + BitVec.ofNat 32 (4 * (m - 1)) ∧
          st.ms.data.regs.get .x12 = ePtr + BitVec.ofNat 32 (4 * (m - 1)) ∧
          (st.ms.data.regs.get .x5).toInt.natAbs ≤ 2 ^ 30 ∧
          (∃ outFin, ∃ (hoFinL : outFin.length = 8),
            (inplace = true → ∀ k (hk : k < 8), m - 1 ≤ k → outFin[k]'(by omega) = eWs[k]'(by
              omega)) ∧
            (evalWords32 (outFin.take (m - 1)) : Int) +
              (2 ^ (32 * (m - 1)) : Int) * (st.ms.data.regs.get .x5).toInt =
              u.toInt * (evalWords32 (dWs.take (m - 1)) : Int) +
                v.toInt * (evalWords32 (eWs.take (m - 1)) : Int) ∧
            (st.ms.data.dmem =⋆ deMem inplace outPtr dPtr ePtr outFin dWs eWs ⋆
              wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
          st.leak = tr ++ ctDeUnredLoopLeak outPtr dPtr ePtr j rem)
        ⟨⟨d, Int64.ofNat 0x0a38⟩, tr⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ h
    omega
  | succ r ih =>
    intro j d tr outCur _ hj hoL hinp h6 h8 h9 h10 h11 h12 hcB hInv hmem
    have hro : RodataInv d.dmem :=
      ⟨deMem inplace outPtr dPtr ePtr outCur dWs eWs ⋆ R, fperm% hmem⟩
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hdAlJ : isAligned .W32 (dPtr + BitVec.ofNat 32 (4 * j)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have heAlJ : isAligned .W32 (ePtr + BitVec.ofNat 32 (4 * j)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hoAlJ : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * j)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hmemD : d.dmem =⋆ wordsAt dPtr dWs ⋆
        ((if inplace then wordsAt outPtr outCur else wordsAt outPtr outCur ⋆ wordsAt ePtr eWs) ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
      cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hmem ⊢ <;> fperm hmem
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0)
      (base := dPtr) (ws := dWs) (i := j) (by decide) hro (by decide) (by decide)
      (by rw [h11, h0i, BitVec.add_zero]) (by omega) (by omega) hdAlJ hmemD ?_
    let PostL : MachineStateCT 32 → Prop := fun st =>
      st.ms.pc = Int64.ofNat 0x0a74 ∧
      st.ms.data.regs.get .x1 = d.regs.get .x1 ∧
      st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
      st.ms.data.regs.get .x8 = u ∧
      st.ms.data.regs.get .x9 = v ∧
      st.ms.data.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * (m - 1)) ∧
      st.ms.data.regs.get .x11 = dPtr + BitVec.ofNat 32 (4 * (m - 1)) ∧
      st.ms.data.regs.get .x12 = ePtr + BitVec.ofNat 32 (4 * (m - 1)) ∧
      (st.ms.data.regs.get .x5).toInt.natAbs ≤ 2 ^ 30 ∧
      (∃ outFin, ∃ (hoFinL : outFin.length = 8),
        (inplace = true → ∀ k (hk : k < 8), m - 1 ≤ k → outFin[k]'(by omega) = eWs[k]'(by omega)) ∧
        (evalWords32 (outFin.take (m - 1)) : Int) +
          (2 ^ (32 * (m - 1)) : Int) * (st.ms.data.regs.get .x5).toInt =
          u.toInt * (evalWords32 (dWs.take (m - 1)) : Int) +
            v.toInt * (evalWords32 (eWs.take (m - 1)) : Int) ∧
        (st.ms.data.dmem =⋆ deMem inplace outPtr dPtr ePtr outFin dWs eWs ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
      st.leak = tr ++ ctDeUnredLoopLeak outPtr dPtr ePtr j (r + 1)
    have hbody : ∀ eVal : BitVec 32, eVal = eWs[j]'(by omega) →
        Eventually byteStepCTPure PostL
          ⟨⟨{ d with regs := (d.regs.set .x13 (dWs[j]'(by omega))).set .x14 eVal },
            Int64.ofNat (0x0a38 + 2 + 2)⟩,
            tr ++ [.fetch 0x0a38#32 2, .load (dPtr + BitVec.ofNat 32 (4 * j)) .W32] ++
              [.fetch 0x0a3a#32 2, .load (ePtr + BitVec.ofNat 32 (4 * j)) .W32]⟩ := by
      intro eVal heVal
      refine aluBlockPure_sound (block := ctDeU1) hro (by decide) ?_
      rw [show blockBytes ctDeU1 = 20 by decide]
      refine aluBlockPure_sound (block := ctDeU2) hro (by decide) ?_
      rw [show blockBytes ctDeU2 = 6 by decide]
      have hmemO : d.dmem =⋆ wordsAt outPtr outCur ⋆
          ((if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
        cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hmem ⊢ <;> fperm hmem
      refine pure_step_sw (sz := 2) (rs2 := .x15) (rs1 := .x10) (imm := 0)
        (base := outPtr) (ws := outCur) (i := j) (by decide) (by decide) (by decide)
        (by rf_norm [ctDeU2, ctDeU1, h10, h0i, BitVec.add_zero])
        (by omega) (by omega) hoAlJ hmemO fun dm1 hdm1 =>
        ⟨⟨wordsAt outPtr (outCur.set j _) ⋆
          (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
          fperm% hdm1⟩, ?_⟩
      dsimp only at hdm1 ⊢
      have hro1 : RodataInv dm1 :=
        ⟨wordsAt outPtr (outCur.set j _) ⋆
          (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
          fperm% hdm1⟩
      refine aluBlockPure_sound (block := ctDeU3) hro1 (by decide) ?_
      rw [show blockBytes ctDeU3 = 14 by decide]
      refine aluBlockPure_sound (block := ctDeU4) hro1 (by decide) ?_
      rw [show blockBytes ctDeU4 = 10 by decide]
      dsimp only
      have hmac := signed_mac2_u_step_exact u v (dWs[j]'(by omega)) (eWs[j]'(by omega))
        (d.regs.get .x5) huv hcB
      dsimp only at hmac
      let rfU0 := (d.regs.set .x13 (dWs[j]'(by omega))).set .x14 eVal
      let rfU2 := evalAluBlock (0x0a38 + 2 + 2 + 20) ctDeU2 (evalAluBlock
        (0x0a38 + 2 + 2) ctDeU1 rfU0)
      let wU := rfU2.get .x15
      change (wordsAt outPtr (outCur.set j wU) ⋆ _) dm1 at hdm1
      have hwVal : wU =
          u * dWs[j]'(by omega) + v * eWs[j]'(by omega) + d.regs.get .x5 := by
        rf_norm [wU, rfU2, rfU0, ctDeU2, ctDeU1, h8, h9, heVal]
      have hcVal : (evalAluBlock (0x0a38 + 2 + 2 + 20 + 6 + 2 + 14) ctDeU4
          (evalAluBlock (0x0a38 + 2 + 2 + 20 + 6 + 2) ctDeU3 rfU2)).get .x5 =
          (d.regs.get .x5).sshiftRight 31 +
            ((u.signExtend 64 * (dWs[j]'(by omega)).zeroExtend 64).extractLsb' 32 32 +
             (v.signExtend 64 * (eWs[j]'(by omega)).zeroExtend 64).extractLsb' 32 32) +
            (if (u * dWs[j]'(by omega) + v * eWs[j]'(by omega)).ult (v * eWs[j]'(by omega))
              then 1#32 else 0#32) +
            (if (u * dWs[j]'(by omega) + v * eWs[j]'(by
              omega) + d.regs.get .x5).ult (d.regs.get .x5)
              then 1#32 else 0#32) := by
        rf_norm [rfU2, rfU0, ctDeU4, ctDeU3, ctDeU2, ctDeU1]
        rw [h8, h9, heVal, rvMulhsu_eq_extract, rvMulhsu_eq_extract]
      have h6Val : (evalAluBlock (0x0a38 + 2 + 2 + 20 + 6 + 2 + 14) ctDeU4
          (evalAluBlock (0x0a38 + 2 + 2 + 20 + 6 + 2) ctDeU3 rfU2)).get .x6 =
            BitVec.ofNat 32 r := by
        rf_norm [rfU2, rfU0, ctDeU4, ctDeU3, ctDeU2, ctDeU1, h6]
        exact bv32_add_neg1_eq (by omega) (by omega)
      have hInv' : (evalWords32 ((outCur.set j wU).take (j + 1)) : Int) +
          (2 ^ (32 * (j + 1)) : Int) * ((evalAluBlock (0x0a38 + 2 + 2 + 20 + 6 + 2 + 14) ctDeU4
            (evalAluBlock (0x0a38 + 2 + 2 + 20 + 6 + 2) ctDeU3 rfU2)).get .x5).toInt =
          u.toInt * (evalWords32 (dWs.take (j + 1)) : Int) +
            v.toInt * (evalWords32 (eWs.take (j + 1)) : Int) := by
        have htake : (outCur.set j wU).take j = outCur.take j := by
          apply List.ext_getElem (by simp)
          intro k hk _
          rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by
            simp at hk
            omega)]
        rw [evalWords32_take_succ _ (by
          simp [hoL]
          omega), htake,
          List.getElem_set_self (by
            simp [hoL]
            omega),
          evalWords32_take_succ dWs (by omega), evalWords32_take_succ eWs (by omega),
          hwVal, hcVal]
        have hpow : (2 : Int) ^ (32 * (j + 1)) = (2 : Int) ^ (32 * j) * (2 ^ 32 : Int) := by
          rw [Nat.mul_add, Nat.mul_one, Int.pow_add]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl] at hInv ⊢
        have hmul := congrArg ((2 : Int) ^ (32 * j) * ·) hmac.1
        rw [hpow]
        grind
      have hmem1 : dm1 =⋆ deMem inplace outPtr dPtr ePtr (outCur.set j wU) dWs eWs ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
        cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hdm1 ⊢ <;> fperm hdm1
      cases r with
      | zero =>
        have hjEnd : j + 1 = m - 1 := by omega
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-56)))
          (taken := false) (tgt := 0x0a38) (by decide) hro1 (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, (by
            rw [h6Val, RegFile.get_x0]
            decide)⟩)⟩
          (fun h => absurd h (by decide)) (.done _ ?_)
        rw [hjEnd] at hInv'
        refine ⟨rfl,
          by rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1],
          by rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1],
          by rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h8],
          by rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h9],
          by
            rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h10, ← hjEnd]
            exact bv32_addr_step4 outPtr j,
          by
            rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h11, ← hjEnd]
            exact bv32_addr_step4 dPtr j,
          by
            rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h12, ← hjEnd]
            exact bv32_addr_step4 ePtr j,
          by
            rw [hcVal]
            exact hmac.2,
          ⟨outCur.set j wU, by simp [hoL], fun h k hk hge => by
            rw [List.getElem_set_ne (by omega)]
            exact (hinp h).2 k hk (by omega),
            hInv', hmem1⟩, ?_⟩
        dsimp only [ctDeUnredLoopLeak]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rfl
      | succ r' =>
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-56)))
          (taken := true) (tgt := 0x0a38) (by decide) hro1 (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, (by
            rw [h6Val, RegFile.get_x0]
            exact (bv32_bne_dec_spec (m := r' + 1) (by omega)).symm)⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩) ?_
        refine eventually_mono
          (ih (j + 1) _ _ (outCur.set j wU) (by omega) (by omega) (by simp [hoL])
            (fun h => ⟨(hinp h).1, fun k hk hge => by
              rw [List.getElem_set_ne (by omega)]
              exact (hinp h).2 k hk (by omega)⟩)
            h6Val
            (by rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h8])
            (by rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h9])
            (by
              rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h10]
              exact bv32_addr_step4 outPtr j)
            (by
              rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h11]
              exact bv32_addr_step4 dPtr j)
            (by
              rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1, h12]
              exact bv32_addr_step4 ePtr j)
            (by
              rw [hcVal]
              exact hmac.2) hInv' hmem1)
          fun st hst => ?_
        rcases hst with ⟨hpc, h1, h2, h8', h9', h10', h11', h12', hc', hEx, hlk⟩
        refine ⟨hpc,
          by
            rw [h1]
            rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1],
          by
            rw [h2]
            rf_norm [ctDeU4, ctDeU3, ctDeU2, ctDeU1],
          h8', h9', h10', h11', h12', hc', hEx, ?_⟩
        rw [hlk]
        dsimp only [ctDeUnredLoopLeak]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rfl
    cases hin : inplace
    · have hmemE : d.dmem =⋆ wordsAt ePtr eWs ⋆
          (wordsAt outPtr outCur ⋆ wordsAt dPtr dWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
        simp only [deMem, hin, Bool.false_eq_true, ↓reduceIte] at hmem
        fperm hmem
      refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0)
        (base := ePtr) (ws := eWs) (i := j) (by decide) hro (by decide) (by decide)
        (by rf_norm [h12, h0i, BitVec.add_zero]) (by omega) (by omega) heAlJ hmemE
        (by simpa [PostL, hin] using hbody _ rfl)
    · have ⟨heq, hsuf⟩ := hinp hin
      have hmemE : d.dmem =⋆ wordsAt ePtr outCur ⋆
          (wordsAt dPtr dWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
        simp only [deMem, hin, ↓reduceIte] at hmem
        rw [← heq]
        fperm hmem
      refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0)
        (base := ePtr) (ws := outCur) (i := j) (by decide) hro (by decide) (by decide)
        (by rf_norm [h12, h0i, BitVec.add_zero]) (by omega) (by omega) heAlJ hmemE
        (by simpa [PostL, hin] using hbody _ (hsuf j (by omega) (Nat.le_refl j)))

/-- Exact CT machine-code spec for `ct_de_unred` (`0x0a30..0x0aa8`):
computes signed `(m + 1)`-limb `out := u*d + v*e` from signed `m`-limb inputs (`1 ≤ m ≤ 7`),
supporting both disjoint (`inplace = false`) and in-place (`inplace = true`, `outPtr = ePtr`). -/
theorem ct_de_unred_spec {inplace : Bool} {d : MachineData 32} {tr : LeakTrace 32}
    {outPtr dPtr ePtr retPc u v : BitVec 32} {m : Nat}
    {outWs dWs eWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hm1 : 1 ≤ m) (hm7 : m ≤ 7)
    (hinp : inplace = true → outPtr = ePtr ∧ outWs = eWs)
    (hoL : outWs.length = 8) (hdL : dWs.length = 8) (heL : eWs.length = 8)
    (hoAl : outPtr.toNat % 4 = 0) (hdAl : dPtr.toNat % 4 = 0) (heAl : ePtr.toNat % 4 = 0)
    (hev : retPc.toNat % 2 = 0)
    (h1 : d.regs.get .x1 = retPc) (h6 : d.regs.get .x6 = BitVec.ofNat 32 m)
    (h8 : d.regs.get .x8 = u) (h9 : d.regs.get .x9 = v)
    (h10 : d.regs.get .x10 = outPtr) (h11 : d.regs.get .x11 = dPtr) (h12 : d.regs.get .x12 = ePtr)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hmem : d.dmem =⋆ deMem inplace outPtr dPtr ePtr outWs dWs eWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
        st.ms.data.regs.get .x1 = retPc ∧
        st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
        st.ms.data.regs.get .x8 = u ∧
        st.ms.data.regs.get .x9 = v ∧
        (∃ outFin, outFin.length = 8 ∧
          evalSigned32 (outFin.take (m + 1)) =
            u.toInt * evalSigned32 (dWs.take m) + v.toInt * evalSigned32 (eWs.take m) ∧
          (st.ms.data.dmem =⋆ deMem inplace outPtr dPtr ePtr outFin dWs eWs ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ ctDeUnredLeak outPtr dPtr ePtr m retPc)
      ⟨⟨d, Int64.ofNat 0x0a30⟩, tr⟩ := by
  have hro : RodataInv d.dmem :=
    ⟨deMem inplace outPtr dPtr ePtr outWs dWs eWs ⋆ R, fperm% hmem⟩
  refine aluBlockPure_sound (block := ctDeInit) hro (by decide) ?_
  rw [show blockBytes ctDeInit = 4 by decide]
  have h6dec : (evalAluBlock 0x0a30 ctDeInit d.regs).get .x6 = BitVec.ofNat 32 (m - 1) := by
    rf_norm [ctDeInit, h6]
    exact bv32_add_neg1_eq (by omega) (by omega)
  -- Shared final signed-limb continuation at `0x0a74..0x0aa8`
  let Post : MachineStateCT 32 → Prop := fun st =>
    st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
    st.ms.data.regs.get .x1 = retPc ∧
    st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
    st.ms.data.regs.get .x8 = u ∧
    st.ms.data.regs.get .x9 = v ∧
    (∃ outFin, outFin.length = 8 ∧
      evalSigned32 (outFin.take (m + 1)) =
        u.toInt * evalSigned32 (dWs.take m) + v.toInt * evalSigned32 (eWs.take m) ∧
      (st.ms.data.dmem =⋆ deMem inplace outPtr dPtr ePtr outFin dWs eWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
    st.leak = tr ++ ctDeUnredLeak outPtr dPtr ePtr m retPc
  have hfinal : ∀ (d0 : MachineData 32) (tr0 : LeakTrace 32) (outCur : List (BitVec 32)),
      (hoCurL : outCur.length = 8) →
      (inplace = true → ∀ k (hk : k < 8), m - 1 ≤ k → outCur[k]'(by omega) = eWs[k]'(by omega)) →
      d0.regs.get .x1 = retPc → d0.regs.get .x2 = d.regs.get .x2 →
      d0.regs.get .x8 = u → d0.regs.get .x9 = v →
      d0.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * (m - 1)) →
      d0.regs.get .x11 = dPtr + BitVec.ofNat 32 (4 * (m - 1)) →
      d0.regs.get .x12 = ePtr + BitVec.ofNat 32 (4 * (m - 1)) →
      (d0.regs.get .x5).toInt.natAbs ≤ 2 ^ 30 →
      ((evalWords32 (outCur.take (m - 1)) : Int) + (2 ^ (32 * (m - 1)) : Int) *
        (d0.regs.get .x5).toInt =
        u.toInt * (evalWords32 (dWs.take (m - 1)) : Int) +
          v.toInt * (evalWords32 (eWs.take (m - 1)) : Int)) →
      (d0.dmem =⋆ deMem inplace outPtr dPtr ePtr outCur dWs eWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      tr0 = tr ++ aluBlockLeak 0x0a30 ctDeInit ++ [.fetch 0x0a34#32 4, .branch (m == 1)] ++
        ctDeUnredLoopLeak outPtr dPtr ePtr 0 (m - 1) →
      Eventually byteStepCTPure Post ⟨⟨d0, Int64.ofNat 0x0a74⟩, tr0⟩ := by
    intro d0 tr0 outCur hoCurL hsuf0 hf1 hf2 hf8 hf9 hf10 hf11 hf12 hfcB hfInv hfm htr0
    have hro0 : RodataInv d0.dmem :=
      ⟨deMem inplace outPtr dPtr ePtr outCur dWs eWs ⋆ R, fperm% hfm⟩
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hdAlM : isAligned .W32 (dPtr + BitVec.ofNat 32 (4 * (m - 1))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have heAlM : isAligned .W32 (ePtr + BitVec.ofNat 32 (4 * (m - 1))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hoAlM : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * (m - 1))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hoAlM1 : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * m)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hmemD : d0.dmem =⋆ wordsAt dPtr dWs ⋆
        ((if inplace then wordsAt outPtr outCur else wordsAt outPtr outCur ⋆ wordsAt ePtr eWs) ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
      cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hfm ⊢ <;> fperm hfm
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0)
      (base := dPtr) (ws := dWs) (i := m - 1) (by decide) hro0 (by decide) (by decide)
      (by rw [hf11, h0i, BitVec.add_zero]) (by omega) (by omega) hdAlM hmemD ?_
    have htail : ∀ eVal : BitVec 32, eVal = eWs[m - 1]'(by omega) →
        Eventually byteStepCTPure Post
          ⟨⟨{ d0 with regs := (d0.regs.set .x13 (dWs[m - 1]'(by omega))).set .x14 eVal },
            Int64.ofNat (0x0a74 + 2 + 2)⟩,
            tr0 ++ [.fetch 0x0a74#32 2, .load (dPtr + BitVec.ofNat 32 (4 * (m - 1))) .W32] ++
              [.fetch 0x0a76#32 2, .load (ePtr + BitVec.ofNat 32 (4 * (m - 1))) .W32]⟩ := by
      intro eVal heVal
      refine aluBlockPure_sound (block := ctDeS1) hro0 (by decide) ?_
      rw [show blockBytes ctDeS1 = 20 by decide]
      refine aluBlockPure_sound (block := ctDeU2) hro0 (by decide) ?_
      rw [show blockBytes ctDeU2 = 6 by decide]
      have hmemO : d0.dmem =⋆ wordsAt outPtr outCur ⋆
          ((if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
        cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hfm ⊢ <;> fperm hfm
      refine pure_step_sw (sz := 2) (rs2 := .x15) (rs1 := .x10) (imm := 0)
        (base := outPtr) (ws := outCur) (i := m - 1) (by decide) (by decide) (by decide)
        (by rf_norm [ctDeU2, ctDeS1, hf10, h0i, BitVec.add_zero])
        (by omega) (by omega) hoAlM hmemO fun dm1 hdm1 =>
        ⟨⟨wordsAt outPtr (outCur.set (m - 1) _) ⋆
          (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
          fperm% hdm1⟩, ?_⟩
      have hro1 : RodataInv dm1 :=
        ⟨wordsAt outPtr (outCur.set (m - 1) _) ⋆
          (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
          fperm% hdm1⟩
      refine aluBlockPure_sound (block := ctDeU3) hro1 (by decide) ?_
      rw [show blockBytes ctDeU3 = 14 by decide]
      refine pure_step_sw (sz := 4) (rs2 := .x5) (rs1 := .x10) (imm := 4)
        (base := outPtr) (ws := outCur.set (m - 1) _) (i := m) (by decide) (by decide) (by decide)
        (by rf_norm [ctDeU3, ctDeU2, ctDeS1, hf10]
            simpa only [Nat.sub_add_cancel hm1] using bv32_addr_step4 outPtr (m - 1))
        (by
          simp [hoCurL]
          omega) (by simp [hoCurL]) hoAlM1 hdm1 fun dm2 hdm2 =>
        ⟨⟨wordsAt outPtr _ ⋆
          (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
          fperm% hdm2⟩, ?_⟩
      have hro2 : RodataInv dm2 :=
        ⟨wordsAt outPtr _ ⋆
          (if inplace then wordsAt dPtr dWs else wordsAt dPtr dWs ⋆ wordsAt ePtr eWs) ⋆ R,
          fperm% hdm2⟩
      dsimp only at hdm2 ⊢
      let rfS0 := (d0.regs.set .x13 (dWs[m - 1]'(by omega))).set .x14 eVal
      let rfS2 := evalAluBlock (0x0a74 + 2 + 2 + 20) ctDeU2 (evalAluBlock
        (0x0a74 + 2 + 2) ctDeS1 rfS0)
      let rfS3 := evalAluBlock (0x0a74 + 2 + 2 + 20 + 6 + 2) ctDeU3 rfS2
      let wLo := rfS2.get .x15
      let wHi := rfS3.get .x5
      change (wordsAt outPtr ((outCur.set (m - 1) wLo).set m wHi) ⋆ _) dm2 at hdm2
      have hret : rfS3.get .x1 = retPc := by
        rf_norm [rfS3, rfS2, rfS0, ctDeU3, ctDeU2, ctDeS1, hf1]
      refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) hro2 (by decide) (by decide) hret hev
        (.done _ ?_)
      have hmac := signed_mac2_s_step_exact u v (dWs[m - 1]'(by omega)) (eWs[m - 1]'(by omega))
        (d0.regs.get .x5) huv hfcB
      dsimp only at hmac
      have hwLo : wLo =
          u * dWs[m - 1]'(by omega) + v * eWs[m - 1]'(by omega) + d0.regs.get .x5 := by
        rf_norm [wLo, rfS2, rfS0, ctDeU2, ctDeS1, hf8, hf9, heVal]
      have hwHi : wHi =
          (d0.regs.get .x5).sshiftRight 31 +
            ((u.signExtend 64 * (dWs[m - 1]'(by omega)).signExtend 64).extractLsb' 32 32 +
             (v.signExtend 64 * (eWs[m - 1]'(by omega)).signExtend 64).extractLsb' 32 32) +
            (if (u * dWs[m - 1]'(by omega) + v * eWs[m - 1]'(by omega)).ult (v * eWs[m - 1]'(by
              omega))
              then 1#32 else 0#32) +
            (if (u * dWs[m - 1]'(by omega) + v * eWs[m - 1]'(by
              omega) + d0.regs.get .x5).ult (d0.regs.get .x5)
              then 1#32 else 0#32) := by
        rf_norm [wHi, rfS3, rfS2, rfS0, ctDeU3, ctDeU2, ctDeS1]
        rw [hf8, hf9, heVal, rvMulh_eq_extract, rvMulh_eq_extract]
      have hEv : evalSigned32 (((outCur.set (m - 1) wLo).set m wHi).take (m + 1)) =
          u.toInt * evalSigned32 (dWs.take m) + v.toInt * evalSigned32 (eWs.take m) := by
        have htk1 : (outCur.set (m - 1) wLo).take (m - 1) = outCur.take (m - 1) := by
          apply List.ext_getElem (by simp)
          intro k hk _
          rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by
            simp at hk
            omega)]
        have htk2 : ((outCur.set (m - 1) wLo).set m wHi).take m =
          (outCur.set (m - 1) wLo).take m := by
          apply List.ext_getElem (by simp)
          intro k hk _
          rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by
            simp at hk
            omega)]
        rw [evalSigned32_take_succ _ (by
          simp [hoCurL]
          omega), htk2,
          List.getElem_set_self (by
            simp [hoCurL]
            omega)]
        rw [show ((outCur.set (m - 1) wLo).take m) = (outCur.set (m - 1) wLo).take ((m - 1) + 1) by
            congr 1
            omega,
          evalWords32_take_succ _ (by
            simp [hoCurL]
            omega), htk1,
          List.getElem_set_self (by
            simp [hoCurL]
            omega),
          show dWs.take m = dWs.take ((m - 1) + 1) by
            congr 1
            omega,
          show eWs.take m = eWs.take ((m - 1) + 1) by
            congr 1
            omega,
          evalSigned32_take_succ dWs (by omega), evalSigned32_take_succ eWs (by omega),
          hwLo, hwHi]
        have hpow : (2 : Int) ^ (32 * m) = (2 : Int) ^ (32 * (m - 1)) * (2 ^ 32 : Int) := by
          rw [show 32 * m = 32 * (m - 1) + 32 by omega, Int.pow_add]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl] at hfInv ⊢
        have hmul := congrArg ((2 : Int) ^ (32 * (m - 1)) * ·) hmac.1
        rw [hpow]
        grind
      have hmem2 : dm2 =⋆ deMem inplace outPtr dPtr ePtr ((outCur.set
        (m - 1) wLo).set m wHi) dWs eWs ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
        cases inplace <;> simp only [deMem, Bool.false_eq_true, ↓reduceIte] at hdm2 ⊢ <;> fperm hdm2
      refine ⟨rfl, hret,
        by rf_norm [ctDeU3, ctDeU2, ctDeS1, hf2],
        by rf_norm [ctDeU3, ctDeU2, ctDeS1, hf8],
        by rf_norm [ctDeU3, ctDeU2, ctDeS1, hf9],
        ⟨(outCur.set (m - 1) wLo).set m wHi, by simp [hoCurL], hEv, hmem2⟩, ?_⟩
      rw [htr0]
      dsimp only [ctDeUnredLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    cases hin : inplace
    · have hmemE : d0.dmem =⋆ wordsAt ePtr eWs ⋆
          (wordsAt outPtr outCur ⋆ wordsAt dPtr dWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
        simp only [deMem, hin, Bool.false_eq_true, ↓reduceIte] at hfm
        fperm hfm
      refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0)
        (base := ePtr) (ws := eWs) (i := m - 1) (by decide) hro0 (by decide) (by decide)
        (by rf_norm [hf12, h0i, BitVec.add_zero]) (by omega) (by omega) heAlM hmemE
        (htail _ rfl)
    · have hmemE : d0.dmem =⋆ wordsAt ePtr outCur ⋆
          (wordsAt dPtr dWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) := by
        simp only [deMem, hin, ↓reduceIte] at hfm
        rw [← (hinp hin).1]
        fperm hfm
      refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0)
        (base := ePtr) (ws := outCur) (i := m - 1) (by decide) hro0 (by decide) (by decide)
        (by rf_norm [hf12, h0i, BitVec.add_zero]) (by omega) (by omega) heAlM hmemE
        (htail _ (hsuf0 hin (m - 1) (by omega) (Nat.le_refl _)))
  by_cases hmEq1 : m = 1
  · subst hmEq1
    refine pure_step_branch (sz := 4) (op := .BEQ .x6 .x0 (.int64 64))
      (taken := true) (tgt := 0x0a74) (by decide) hro (by decide) (by decide)
      ⟨.x6, .x0, Or.inl ⟨rfl, (by
        rw [h6dec, RegFile.get_x0]
        decide)⟩⟩
      (fun _ => ⟨by decide, by decide, by decide⟩) ?_
    exact hfinal _ _ outWs hoL (fun h k _ _ => by simp only [(hinp h).2])
      (by rf_norm [ctDeInit, h1])
      (by rf_norm [ctDeInit])
      (by rf_norm [ctDeInit, h8])
      (by rf_norm [ctDeInit, h9])
      (by
        rf_norm [ctDeInit, h10]
        simp [BitVec.add_zero])
      (by
        rf_norm [ctDeInit, h11]
        simp [BitVec.add_zero])
      (by
        rf_norm [ctDeInit, h12]
        simp [BitVec.add_zero])
      (by
        rf_norm [ctDeInit]
        decide)
      (by
        rf_norm [ctDeInit]
        simp [evalWords32_nil])
      hmem (by simp [show (1 : Nat) - 1 = 0 from rfl, ctDeUnredLoopLeak])
  · have hm2 : 2 ≤ m := by omega
    have hneq : (BitVec.ofNat 32 (m - 1) == 0#32) = false := by
      have h := bv32_bne_dec_spec (m := m - 1) (by omega)
      rw [beq_eq_false_iff_ne]
      intro heq
      have h0 : (BitVec.ofNat 32 (m - 1) != 0#32) = false := by simp [heq]
      rw [h0] at h
      have h1 : ((m - 1) != 0) = true := by
        simp
        omega
      rw [h1] at h
      cases h
    refine pure_step_branch (sz := 4) (op := .BEQ .x6 .x0 (.int64 64))
      (taken := false) (tgt := 0x0a74) (by decide) hro (by decide) (by decide)
      ⟨.x6, .x0, Or.inl ⟨rfl, by rw [h6dec, RegFile.get_x0, hneq]⟩⟩
      (fun h => absurd h (by decide)) ?_
    refine eventually_bind (ct_de_unred_loop hm2 hm7 hdL heL hoAl hdAl heAl huv (m - 1) 0 _ _ outWs
      (by omega) (by omega) hoL (fun h => ⟨(hinp h).1, fun k _ _ => by simp only [(hinp h).2]⟩)
      h6dec
      (by rf_norm [ctDeInit, h8])
      (by rf_norm [ctDeInit, h9])
      (by
        rf_norm [ctDeInit, h10]
        simp [BitVec.add_zero])
      (by
        rf_norm [ctDeInit, h11]
        simp [BitVec.add_zero])
      (by
        rf_norm [ctDeInit, h12]
        simp [BitVec.add_zero])
      (by
        rf_norm [ctDeInit]
        decide)
      (by
        rf_norm [ctDeInit]
        simp [evalWords32_nil])
      hmem) fun st1 hst1 => ?_
    rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
    rcases hst1 with ⟨hpc1, h1_1, h1_2, h1_8, h1_9, h1_10, h1_11, h1_12, h1_cB,
      ⟨out1, ho1L, hsuf1, h1_inv, hdm1⟩, hlk1⟩
    dsimp only at hpc1 h1_1 h1_2 h1_8 h1_9 h1_10 h1_11 h1_12 h1_cB hsuf1 h1_inv hdm1 hlk1
    subst hpc1
    exact hfinal d1 tr1 out1 ho1L hsuf1
      (by
        rw [h1_1]
        rf_norm [ctDeInit, h1])
      (by
        rw [h1_2]
        rf_norm [ctDeInit])
      h1_8 h1_9 h1_10 h1_11 h1_12 h1_cB h1_inv hdm1
      (by
        rw [hlk1]
        simp [show (m == 1) = false from by simp [hmEq1], List.append_assoc])

/-! ## 4. `ct_promote_n` (`0x0aa8..0x0ade`) -/

noncomputable def ctProInit : List (Nat × Instr) := [
  (4, ⟨.SRAI .x5 .x13 31⟩),
  (4, ⟨.LUI .x11 (.int64 1)⟩),
  (4, ⟨.ADDI .x11 .x11 (.int64 (-292))⟩),
  (2, ⟨.ADDI .x6 .x0 (.int64 0)⟩),
  (2, ⟨.ADDI .x7 .x0 (.int64 8)⟩)
]

noncomputable def ctProA : List (Nat × Instr) := [
  (4, ⟨.AND .x14 .x14 .x5⟩),
  (2, ⟨.ADD .x14 .x14 .x6⟩),
  (4, ⟨.SLTU .x15 .x14 .x6⟩),
  (2, ⟨.ADD .x13 .x13 .x14⟩)
]

noncomputable def ctProB : List (Nat × Instr) := [
  (4, ⟨.SLTU .x6 .x13 .x14⟩),
  (2, ⟨.ADD .x6 .x6 .x15⟩),
  (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
  (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩),
  (2, ⟨.ADDI .x7 .x7 (.int64 (-1))⟩)
]

noncomputable def ctPromoteNLoopLeak (bufPtr : BitVec 32) (i : Nat) : Nat → LeakTrace 32
  | 0 => []
  | m + 1 =>
    [.fetch 0x0aba#32 2, .load (bufPtr + BitVec.ofNat 32 (4 * i)) .W32,
     .fetch 0x0abc#32 2, .load (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) .W32] ++
    aluBlockLeak 0x0abe ctProA ++
    [.fetch 0x0aca#32 2, .store (bufPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
    aluBlockLeak 0x0acc ctProB ++
    [.fetch 0x0ad8#32 4, .branch (m != 0)] ++
    ctPromoteNLoopLeak bufPtr (i + 1) m

/-- Public-only CT leak trace of `ct_promote_n` (`0x0aa8..0x0ade`). -/
noncomputable def ctPromoteNLeak (bufPtr retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x0aa8#32 2, .load (bufPtr + 28#32) .W32] ++
  aluBlockLeak 0x0aaa ctProInit ++
  ctPromoteNLoopLeak bufPtr 0 8 ++
  [.fetch 0x0adc#32 2, .jalr retPc]

private theorem ct_promote_n_loop {bufPtr mask : BitVec 32} {bufOrig : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hbL : bufOrig.length = 8) (hbAl : bufPtr.toNat % 4 = 0) :
    ∀ (rem i : Nat) (d : MachineData 32) (tr : LeakTrace 32) (bufCur : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → (hbCurL : bufCur.length = 8) →
      (∀ k (hk : k < 8), i ≤ k → bufCur[k]'(by omega) = bufOrig[k]'(by omega)) →
      d.regs.get .x5 = mask →
      d.regs.get .x7 = BitVec.ofNat 32 rem →
      d.regs.get .x10 = bufPtr + BitVec.ofNat 32 (4 * i) →
      d.regs.get .x11 = 0x0edc#32 + BitVec.ofNat 32 (4 * i) →
      (d.regs.get .x6).toNat ≤ 1 →
      evalWords32 (bufCur.take i) + 2 ^ (32 * i) * (d.regs.get .x6).toNat =
        evalWords32 (bufOrig.take i) +
          (if mask = 0#32 then 0 else evalWords32 (phaseBNWords.take i)) →
      (d.dmem =⋆ wordsAt bufPtr bufCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure
        (fun st =>
          st.ms.pc = Int64.ofNat 0x0adc ∧
          st.ms.data.regs.get .x1 = d.regs.get .x1 ∧
          st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
          (∃ bufFin, bufFin.length = 8 ∧
            evalWords32 bufFin + 2 ^ 256 * (st.ms.data.regs.get .x6).toNat =
              evalWords32 bufOrig + (if mask = 0#32 then 0 else n256) ∧
            (st.ms.data.dmem =⋆ wordsAt bufPtr bufFin ⋆
              wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
          st.leak = tr ++ ctPromoteNLoopLeak bufPtr i rem)
        ⟨⟨d, Int64.ofNat 0x0aba⟩, tr⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ h
    omega
  | succ m ih =>
    intro i d tr bufCur _ hi hbCurL hsuf h5 h7 h10 h11 hcB hInv hmem
    have hro : RodataInv d.dmem := ⟨wordsAt bufPtr bufCur ⋆ R, fperm% hmem⟩
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hbAlI : isAligned .W32 (bufPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hnAlI : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := 0)
      (base := bufPtr) (ws := bufCur) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) hro (by decide) (by decide)
      (by rw [h10, h0i, BitVec.add_zero]) (by omega) (by omega) hbAlI (fperm% hmem) ?_
    refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x11) (imm := 0)
      (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := wordsAt bufPtr bufCur ⋆ R) (i := 4 + i)
      (by decide) hro (by decide) (by decide)
      (by
        rf_norm [h11, h0i, BitVec.add_zero]
        exact rodata_n_addr i)
      (by
        simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
        omega) (by decide) hnAlI
      (fperm% hmem) ?_
    refine aluBlockPure_sound (block := ctProA) hro (by decide) ?_
    rw [show blockBytes ctProA = 12 by decide]
    refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 0)
      (base := bufPtr) (ws := bufCur) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
      (by decide) (by decide) (by decide)
      (by rf_norm [ctProA, h10, h0i, BitVec.add_zero])
      (by omega) (by omega) hbAlI (fperm% hmem) fun dm1 hdm1 =>
      ⟨⟨wordsAt bufPtr (bufCur.set i _) ⋆ R, fperm% hdm1⟩, ?_⟩
    dsimp only at hdm1 ⊢
    have hro1 : RodataInv dm1 := ⟨wordsAt bufPtr (bufCur.set i _) ⋆ R, fperm% hdm1⟩
    refine aluBlockPure_sound (block := ctProB) hro1 (by decide) ?_
    rw [show blockBytes ctProB = 12 by decide]
    dsimp only
    have hnEq := phaseBRodata_n_at i (by omega)
    let nMask := (phaseBNWords[i]'(by
      simp [phaseBNWords]
      omega)) &&& mask
    have hnMaskVal : nMask.toNat =
        if mask = 0#32 then 0 else (phaseBNWords[i]'(by
          simp [phaseBNWords]
          omega)).toNat := by
      rcases hmask with rfl | rfl
      · dsimp only [nMask]
        simp
      · dsimp only [nMask]
        simp only [show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
        have : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide
        rw [this, BitVec.and_allOnes]
    have ha := bv32_add_carry_alt (bufOrig[i]'(by omega)) nMask (d.regs.get .x6) hcB
    dsimp only at ha
    let rfProPre := (d.regs.set .x13 (bufCur[i]'(by omega))).set .x14
      (phaseBRodataWords[4 + i]'(by
        simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
        omega))
    let wPro := (evalAluBlock (0x0aba + 2 + 2) ctProA rfProPre).get .x13
    change (wordsAt bufPtr (bufCur.set i wPro) ⋆ (wordsAt 0x0ecc#32 phaseBRodataWords ⋆
      R)) dm1 at hdm1
    have hwVal : wPro =
        bufOrig[i]'(by omega) + (nMask + d.regs.get .x6) := by
      rf_norm [wPro, ctProA, rfProPre, nMask]
      rw [h5, hnEq, hsuf i (by omega) (Nat.le_refl i)]
    have hcVal : (evalAluBlock (0x0aba + 2 + 2 + 12 + 2) ctProB
        (evalAluBlock (0x0aba + 2 + 2) ctProA rfProPre)).get .x6 =
        (if (bufOrig[i]'(by omega) + (nMask + d.regs.get .x6)).ult (nMask + d.regs.get .x6)
          then 1#32 else 0#32) +
        (if (nMask + d.regs.get .x6).ult (d.regs.get .x6) then 1#32 else 0#32) := by
      rf_norm [ctProB, ctProA, rfProPre, nMask]
      rw [h5, hnEq, hsuf i (by omega) (Nat.le_refl i)]
    have h7Val : (evalAluBlock (0x0aba + 2 + 2 + 12 + 2) ctProB
        (evalAluBlock (0x0aba + 2 + 2) ctProA rfProPre)).get .x7 = BitVec.ofNat 32 m := by
      rf_norm [ctProB, ctProA, rfProPre, h7]
      exact bv32_add_neg1_eq (by omega) (by omega)
    have hInv' : evalWords32 ((bufCur.set i wPro).take (i + 1)) +
        2 ^ (32 * (i + 1)) * ((evalAluBlock (0x0aba + 2 + 2 + 12 + 2) ctProB
          (evalAluBlock (0x0aba + 2 + 2) ctProA rfProPre)).get .x6).toNat =
        evalWords32 (bufOrig.take (i + 1)) +
          (if mask = 0#32 then 0 else evalWords32 (phaseBNWords.take (i + 1))) := by
      have htake : (bufCur.set i wPro).take i = bufCur.take i := by
        apply List.ext_getElem (by simp)
        intro k hk _
        rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by
          simp at hk
          omega)]
      rw [evalWords32_take_succ _ (by
        simp [hbCurL]
        omega), htake,
        List.getElem_set_self (by
          simp [hbCurL]
          omega),
        evalWords32_take_succ bufOrig (by omega), hwVal, hcVal]
      have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow]
      have hmul := congrArg (2 ^ (32 * i) * ·) ha.1
      by_cases hm0 : mask = 0#32
      · simp only [hm0, ↓reduceIte] at hInv hnMaskVal ⊢
        rw [hnMaskVal] at hmul
        grind
      · simp only [hm0, ↓reduceIte] at hInv hnMaskVal ⊢
        rw [evalWords32_take_succ phaseBNWords (by
          simp [phaseBNWords]
          omega)]
        rw [hnMaskVal] at hmul
        grind
    cases m with
    | zero =>
      refine pure_step_branch (sz := 4) (op := .BNE .x7 .x0 (.int64 (-30)))
        (taken := false) (tgt := 0x0aba) (by decide) hro1 (by decide) (by decide)
        ⟨.x7, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h7Val, RegFile.get_x0]
          decide)⟩)⟩
        (fun h => absurd h (by decide)) (.done _ ?_)
      have htk8 : ∀ ws : List (BitVec 32), ws.length = 8 → ws.take 8 = ws :=
        fun ws h => by rw [List.take_of_length_le (by omega)]
      rw [show i + 1 = 8 by omega, htk8 _ (by simp [hbCurL]), htk8 bufOrig hbL,
        htk8 phaseBNWords (by decide), phaseBNWords_eval] at hInv'
      refine ⟨rfl,
        by rf_norm [ctProB, ctProA],
        by rf_norm [ctProB, ctProA],
        ⟨bufCur.set i wPro, by simp [hbCurL], hInv', fperm% hdm1⟩, ?_⟩
      dsimp only [ctPromoteNLoopLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl
    | succ m' =>
      refine pure_step_branch (sz := 4) (op := .BNE .x7 .x0 (.int64 (-30)))
        (taken := true) (tgt := 0x0aba) (by decide) hro1 (by decide) (by decide)
        ⟨.x7, .x0, Or.inr (Or.inl ⟨rfl, (by
          rw [h7Val, RegFile.get_x0]
          exact (bv32_bne_dec_spec (m := m' + 1) (by omega)).symm)⟩)⟩
        (fun _ => ⟨by decide, by decide, by decide⟩) ?_
      refine eventually_mono
        (ih (i + 1) _ _ (bufCur.set i wPro) (by omega) (by omega) (by simp [hbCurL])
          (fun k hk hge => (by
            rw [List.getElem_set_ne (by omega)]
            exact hsuf k hk (by omega)))
          (by rf_norm [ctProB, ctProA, h5]) h7Val
          (by
            rf_norm [ctProB, ctProA, h10]
            exact bv32_addr_step4 bufPtr i)
          (by
            rf_norm [ctProB, ctProA, h11]
            exact bv32_addr_step4 0x0edc#32 i)
          (by
            rw [hcVal]
            exact ha.2) hInv' (fperm% hdm1))
        fun st hst => ?_
      rcases hst with ⟨hpc, h1, h2, hEx, hlk⟩
      refine ⟨hpc,
        by
          rw [h1]
          rf_norm [ctProB, ctProA],
        by
          rw [h2]
          rf_norm [ctProB, ctProA],
        hEx, ?_⟩
      rw [hlk]
      dsimp only [ctPromoteNLoopLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl

/-- Exact CT machine-code spec for `ct_promote_n` (`0x0aa8..0x0ade`):
promotes a signed 8-limb integer `x ∈ (-n256, n256)` in-place to an unsigned 8-limb integer
`x' ∈ [0, n256)` with `x' ≡ x (mod n256)`, matching `Math.ct_promote_n_math`. -/
theorem ct_promote_n_spec {d : MachineData 32} {tr : LeakTrace 32}
    {bufPtr retPc : BitVec 32} {bufWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hbL : bufWs.length = 8) (hbAl : bufPtr.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (h1 : d.regs.get .x1 = retPc) (h10 : d.regs.get .x10 = bufPtr)
    (hRng : -((n256 : Int)) < evalSigned32 bufWs ∧ evalSigned32 bufWs < (n256 : Int))
    (hmem : d.dmem =⋆ wordsAt bufPtr bufWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
        st.ms.data.regs.get .x1 = retPc ∧
        st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
        (∃ bufFin, bufFin.length = 8 ∧
          evalWords32 bufFin < n256 ∧
          (evalWords32 bufFin : Int) % (n256 : Int) = evalSigned32 bufWs % (n256 : Int) ∧
          (st.ms.data.dmem =⋆ wordsAt bufPtr bufFin ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ ctPromoteNLeak bufPtr retPc)
      ⟨⟨d, Int64.ofNat 0x0aa8⟩, tr⟩ := by
  have hro : RodataInv d.dmem := ⟨wordsAt bufPtr bufWs ⋆ R, fperm% hmem⟩
  have h28i : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hbAl7 : isAligned .W32 (bufPtr + BitVec.ofNat 32 (4 * 7)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := 28)
    (base := bufPtr) (ws := bufWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := 7)
    (by decide) hro (by decide) (by decide)
    (by rw [h10, h28i]) (by omega) (by omega) hbAl7 (fperm% hmem) ?_
  refine aluBlockPure_sound (block := ctProInit) hro (by decide) ?_
  rw [show blockBytes ctProInit = 16 by decide]
  let mask := (bufWs[7]'(by omega)).sshiftRight 31
  have hmask : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    have hs := sshiftRight31_toInt (bufWs[7]'(by omega))
    have hC := BitVec.toInt_eq_toNat_cond mask
    have hLt := mask.isLt
    dsimp only [mask] at hC hLt ⊢
    split at hs
    · right
      exact BitVec.eq_of_toNat_eq (by
        rw [show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]
        split at hC <;> omega)
    · left
      exact BitVec.eq_of_toNat_eq (by
        rw [show (0#32 : BitVec 32).toNat = 0 by decide]
        split at hC <;> omega)
  have h11init : (evalAluBlock (0x0aa8 + 2) ctProInit (d.regs.set .x13 (bufWs[7]'(by
    omega)))).get .x11 =
      0x0edc#32 := by
        rf_norm [ctProInit]
        decide
  refine eventually_bind (ct_promote_n_loop hmask hbL hbAl 8 0 _ _ bufWs (by decide) rfl hbL
    (fun _ _ _ => rfl)
    (by rf_norm [ctProInit, mask])
    (by
      rf_norm [ctProInit]
      rfl)
    (by
      rf_norm [ctProInit, h10]
      simp [BitVec.add_zero])
    (by
      rw [h11init]
      simp [BitVec.add_zero])
    (by
      rf_norm [ctProInit]
      decide)
    (by
      rf_norm [ctProInit]
      simp [evalWords32_nil])
    hmem) fun st1 hst1 => ?_
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  rcases hst1 with ⟨hpc1, h1_1, h1_2, ⟨bufFin, hfL, hfEq, hdm1⟩, hlk1⟩
  dsimp only at hpc1 h1_1 h1_2 hfEq hdm1 hlk1
  subst hpc1
  have h1_1' : d1.regs.get .x1 = retPc := by
    rw [h1_1]
    rf_norm [ctProInit, h1]
  have h1_2' : d1.regs.get .x2 = d.regs.get .x2 := by
    rw [h1_2]
    rf_norm [ctProInit]
  have hro1 : RodataInv d1.dmem := ⟨wordsAt bufPtr bufFin ⋆ R, fperm% hdm1⟩
  refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) hro1 (by decide) (by decide) h1_1' hev
    (.done _ ?_)
  have hSign : evalSigned32 bufWs =
      if (bufWs[7]'(by omega)).toInt < 0 then (evalWords32 bufWs : Int) - (2 ^ 256 : Int)
      else (evalWords32 bufWs : Int) := by
    have htk : bufWs.take 8 = bufWs := List.take_of_length_le (by omega)
    have h1 := evalSigned32_take_succ bufWs (n := 7) (by omega)
    have h2 := evalWords32_take_succ bufWs (j := 7) (by omega)
    rw [htk] at h1 h2
    have hC := BitVec.toInt_eq_toNat_cond (bufWs[7]'(by omega))
    have hLt := (bufWs[7]'(by omega)).isLt
    rw [h1, h2]
    split at hC <;> split <;> omega
  have hFinMath : evalWords32 bufFin < n256 ∧
      (evalWords32 bufFin : Int) % (n256 : Int) = evalSigned32 bufWs % (n256 : Int) := by
    have hfLt : evalWords32 bufFin < 2 ^ 256 := by
      have h := evalWords32_lt_pow bufFin
      rwa [hfL] at h
    have hbLt : evalWords32 bufWs < 2 ^ 256 := by
      have h := evalWords32_lt_pow bufWs
      rwa [hbL] at h
    have hs : mask.toInt = if (bufWs[7]'(by omega)).toInt < 0 then -1 else 0 :=
      sshiftRight31_toInt (bufWs[7]'(by omega))
    have hnLt : n256 < 2 ^ 256 := by decide
    by_cases hneg : (bufWs[7]'(by omega)).toInt < 0
    · have hne0 : mask ≠ 0#32 := by
        intro h0
        rw [ite_eq_left hneg] at hs
        rw [h0] at hs
        exact absurd hs (by decide)
      rw [ite_eq_right hne0] at hfEq
      rw [ite_eq_left hneg] at hSign
      have hc1 : (d1.regs.get .x6).toNat = 1 := by omega
      rw [hc1] at hfEq
      have hval : (evalWords32 bufFin : Int) = evalSigned32 bufWs + (n256 : Int) := by omega
      refine ⟨by omega, ?_⟩
      rw [hval, Int.add_emod_right]
    · have heq0 : mask = 0#32 := by
        rw [ite_eq_right hneg] at hs
        rcases hmask with h0 | hm1
        · exact h0
        · rw [hm1] at hs
          exact absurd hs (by decide)
      rw [ite_eq_left heq0] at hfEq
      rw [ite_eq_right hneg] at hSign
      have hc0 : (d1.regs.get .x6).toNat = 0 := by omega
      rw [hc0] at hfEq
      have hval : (evalWords32 bufFin : Int) = evalSigned32 bufWs := by omega
      exact ⟨by omega, by rw [hval]⟩
  refine ⟨rfl, h1_1', h1_2', ⟨bufFin, hfL, hFinMath.1, hFinMath.2, hdm1⟩, ?_⟩
  rw [hlk1]
  dsimp only [ctPromoteNLeak]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
