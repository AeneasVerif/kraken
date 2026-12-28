/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.PhaseBArith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Verified BIO-IO CIOS Multiply-Accumulate `fe_mac_mod_n` (`P256.PhaseB.PhaseBMac`)

Native `PhaseBExec` proof for `fe_mac_mod_n` (`0x0c7c..0x0d4c`) supporting BOTH call shapes
in `p256_1core_phase_b_ecdsa` (`hasC = true` for `r*d + z` and `hasC = false` for `kInv*rdz + 0`,
with in-place `outPtr = bPtr`), matching `Math.feMacModN` and `Math.feMacModN_spec_wide`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Std.ExtHashMap (emp)
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Pure-ALU Blocks & Public PC Trace -/

noncomputable def macCiosBodyA : List (Nat × Instr) := [
  (4, ⟨.MUL .x9 .x8 .x15⟩),
  (4, ⟨.MULHU .x15 .x8 .x15⟩)
]

noncomputable def macCiosBodyB : List (Nat × Instr) := [
  (4, ⟨.SLTU .x4 .x3 .x9⟩),
  (2, ⟨.ADD .x3 .x3 .x5⟩)
]

noncomputable def macCiosBodyC : List (Nat × Instr) := [
  (4, ⟨.SLTU .x9 .x3 .x5⟩),
  (4, ⟨.ADD .x5 .x15 .x4⟩),
  (2, ⟨.ADD .x5 .x5 .x9⟩),
  (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩),
  (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)
]

noncomputable def macSubA : List (Nat × Instr) := [
  (4, ⟨.SLTU .x8 .x13 .x5⟩),
  (4, ⟨.SUB .x13 .x13 .x5⟩),
  (4, ⟨.SLTU .x5 .x13 .x15⟩),
  (4, ⟨.SUB .x13 .x13 .x15⟩)
]

noncomputable def macSubB : List (Nat × Instr) := [
  (2, ⟨.ADD .x5 .x5 .x8⟩),
  (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
  (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩),
  (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)
]

noncomputable def macSelA : List (Nat × Instr) := [
  (4, ⟨.XOR .x15 .x15 .x13⟩),
  (4, ⟨.AND .x15 .x15 .x5⟩),
  (4, ⟨.XOR .x13 .x13 .x15⟩)
]

noncomputable def macSelB : List (Nat × Instr) := [
  (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
  (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)
]

def feMacInitIterPcs (hasC : Bool) : List (BitVec 32) :=
  if hasC then
    [0x0c86#32, 0x0c88#32, 0x0c8a#32, 0x0c8c#32, 0x0c8e#32, 0x0c90#32, 0x0c92#32]
  else
    [0x0c86#32, 0x0c88#32, 0x0c8e#32, 0x0c90#32, 0x0c92#32]

def feMacInnerIterPcs : List (BitVec 32) :=
  [0x0cb0#32, 0x0cb2#32, 0x0cb6#32, 0x0cba#32, 0x0cbe#32, 0x0cc2#32, 0x0cc4#32,
   0x0cc6#32, 0x0cca#32, 0x0cce#32, 0x0cd0#32, 0x0cd2#32, 0x0cd4#32]

def feMacOuterIterPcs : List (BitVec 32) :=
  [0x0ca8#32, 0x0caa#32, 0x0cac#32, 0x0cae#32] ++
  (List.replicate 8 feMacInnerIterPcs).flatten ++
  [0x0cd8#32, 0x0cda#32, 0x0cde#32] ++ mnRed1StepPcs ++
  [0x0ce2#32, 0x0ce4#32, 0x0ce8#32]

def feMacSubIterPcs : List (BitVec 32) :=
  [0x0cfa#32, 0x0cfc#32, 0x0cfe#32, 0x0d00#32, 0x0d04#32, 0x0d08#32, 0x0d0c#32,
   0x0d10#32, 0x0d12#32, 0x0d14#32, 0x0d16#32, 0x0d18#32, 0x0d1a#32]

def feMacSelIterPcs : List (BitVec 32) :=
  [0x0d2a#32, 0x0d2c#32, 0x0d2e#32, 0x0d32#32, 0x0d36#32, 0x0d3a#32,
   0x0d3c#32, 0x0d3e#32, 0x0d40#32]

/-- Public-only PC trace of `fe_mac_mod_n` (`0x0c7c..0x0d4c`), parameterized only by the public
call-site flag `hasC : Bool`. -/
def feMacModNPcs (hasC : Bool) : List (BitVec 32) :=
  [0x0c7c#32, 0x0c7e#32, 0x0c80#32, 0x0c82#32, 0x0c84#32] ++
  (List.replicate 8 (feMacInitIterPcs hasC)).flatten ++
  [0x0c96#32, 0x0c9a#32, 0x0c9e#32, 0x0ca2#32, 0x0ca6#32] ++
  (List.replicate 8 feMacOuterIterPcs).flatten ++
  [0x0cec#32, 0x0cee#32, 0x0cf2#32, 0x0cf6#32, 0x0cf8#32] ++
  (List.replicate 8 feMacSubIterPcs).flatten ++
  [0x0d1e#32, 0x0d22#32, 0x0d26#32, 0x0d28#32] ++
  (List.replicate 8 feMacSelIterPcs).flatten ++
  [0x0d44#32, 0x0d46#32, 0x0d48#32, 0x0d4a#32]

/-! ## 2. Arithmetic Helpers -/

private theorem flatten_replicate_cons {α : Type} (xs : List α) (n : Nat) :
    xs ++ (List.replicate n xs).flatten = (List.replicate (n + 1) xs).flatten := by
  rw [List.replicate_succ, List.flatten_cons]

private theorem bv32_addr_step4_mac (base : BitVec 32) (j : Nat) :
    base + BitVec.ofNat 32 (4 * j) + (4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (j + 1)) := by
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  rw [h4, BitVec.add_assoc]
  congr 1
  wnf_omega

private theorem bv32_bne_dec_8 {m : Nat} (hm : m ≤ 8) :
    (BitVec.ofNat 32 m != 0#32) = (m != 0) := by
  match m, hm with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide

private theorem mac_inner_step_exact (a_i b_j t_j c : BitVec 32) :
    let p := a_i * b_j
    let hi := rvMulhu a_i b_j
    let s1 := p + t_j
    let c1 : BitVec 32 := if s1.ult p then 1#32 else 0#32
    let u := s1 + c
    let c2 : BitVec 32 := if u.ult c then 1#32 else 0#32
    let cout := hi + c1 + c2
    u.toNat + 2 ^ 32 * cout.toNat = t_j.toNat + a_i.toNat * b_j.toNat + c.toNat := by
  dsimp only
  rw [rvMulhu_eq_extract]
  have hm := bv32_mul_mulhu_exact a_i b_j
  have ha1 := u32_add_carry_spec (a_i * b_j) t_j
  have ha2 := u32_add_carry_spec c (a_i * b_j + t_j)
  rw [BitVec.add_comm c (a_i * b_j + t_j)] at ha2
  have hc1B : (if (a_i * b_j + t_j).ult (a_i * b_j) then 1#32 else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hc2B : (if (a_i * b_j + t_j + c).ult c then 1#32 else 0#32).toNat ≤ 1 := by
    split <;> decide
  have haLt := a_i.isLt
  have hbLt := b_j.isLt
  have htLt := t_j.isLt
  have hcLt := c.isLt
  have htotLt : t_j.toNat + a_i.toNat * b_j.toNat + c.toNat < 2 ^ 64 := by
    have hprod : a_i.toNat * b_j.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcout : ((a_i.zeroExtend 64 * b_j.zeroExtend 64).extractLsb' 32 32 +
      (if (a_i * b_j + t_j).ult (a_i * b_j) then 1#32 else 0#32) +
      (if (a_i * b_j + t_j + c).ult c then 1#32 else 0#32)).toNat =
      ((a_i.zeroExtend 64 * b_j.zeroExtend 64).extractLsb' 32 32).toNat +
      (if (a_i * b_j + t_j).ult (a_i * b_j) then 1#32 else 0#32).toNat +
      (if (a_i * b_j + t_j + c).ult c then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by
      omega)]
  rw [hcout]
  omega

private theorem mac_sub_borrow_exact (a b bin : BitVec 32) (hb : bin.toNat ≤ 1) :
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
  have hadd : ((if (a - bin).ult b then 1#32 else 0#32) +
      (if a.ult bin then 1#32 else 0#32)).toNat =
      (if (a - bin).ult b then 1#32 else 0#32).toNat +
      (if a.ult bin then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [hadd]
  omega

private theorem mac_mux_mask (t d m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    d ^^^ ((t ^^^ d) &&& m) = (if m = 0#32 then d else t) := by
  rcases hm with rfl | rfl
  · simp
  · simp only [show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    have h1 : ∀ x : BitVec 32, x &&& 0xffffffff#32 = x := fun x => by
      have : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide
      rw [this, BitVec.and_allOnes]
    rw [h1, ← BitVec.xor_assoc, BitVec.xor_comm d t, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]

private theorem phaseBNWords_eval_mac : evalWords32 phaseBNWords = n256 := by decide

private theorem phaseBRodata_n_mac (i : Nat) (hi : i < 8) :
    phaseBRodataWords[4 + i]'(by
      simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
      omega) =
      phaseBNWords[i]'(by
        simp [phaseBNWords]
        omega) := by
  simp only [phaseBRodataWords, List.getElem_append_right (show phaseBKnWords.length ≤ 4 + i by
    simp [phaseBKnWords])]
  simp [phaseBKnWords]

private theorem rodata_n_addr_mac (i : Nat) :
    0x0edc#32 + BitVec.ofNat 32 (4 * i) = 0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i)) := by
  wnf_omega

private theorem evalWords32_drop_succ {ws : List (BitVec 32)} {i : Nat} (hi : i < ws.length) :
    evalWords32 (ws.drop i) = (ws[i]'hi).toNat + 2 ^ 32 * evalWords32 (ws.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, evalWords32_cons]

/-! ## 3. Init Loop (`0x0c86..0x0c96`) -/

private theorem fe_mac_init_loop {hasC : Bool} {cPtr : BitVec 32} {cWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hcL : cWs.length = 8)
    (hcCond : hasC = true → cPtr.toNat % 4 = 0 ∧ cPtr.toNat + 32 ≤ 2 ^ 32 ∧ cPtr ≠ 0#32) :
    ∀ (rem i : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (acc : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 →
      acc = (if hasC then cWs.take i else List.replicate i 0#32) →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0c86 →
      ks.data.regs.get .x6 = BitVec.ofNat 32 rem →
      ks.data.regs.get .x13 = (if hasC then cPtr + BitVec.ofNat 32 (4 * i) else 0#32) →
      (sh.fifos.get 0).entries = acc →
      (ks.data.dmem =⋆ (if hasC then wordsAt cPtr cWs else emp) ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32) (ops : List BioIoOp),
        (∀ clks, clks.length = ((List.replicate rem (feMacInitIterPcs hasC)).flatten).length →
          PhaseBExec core sh clks core' sh' ops (List.replicate rem
            (feMacInitIterPcs hasC)).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0c96 ∧
        ks'.data.dmem = ks.data.dmem ∧
        ks'.data.regs.get .x1 = ks.data.regs.get .x1 ∧
        ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
        ks'.data.regs.get .x11 = ks.data.regs.get .x11 ∧
        (sh'.fifos.get 0).entries = (if hasC then cWs else List.replicate 8 0#32) ∧
        (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ h
    omega
  | succ m ih =>
    intro i core sh ks acc _ hi hacc hrel hloc hro hpc h6 h13 hf0 hmem
    have hksEq := ms_eta hpc
    -- Step 1: `0x0c86..0x0c8e` (`li x15, 0; beqz x13, +6; [lw x15, 0(x13); addi x13, x13, 4]`)
    let vPush := if hasC then cWs[i]'(by omega) else 0#32
    let x13Next := if hasC then cPtr + BitVec.ofNat 32 (4 * (i + 1)) else 0#32
    let L1 : LeakTrace 32 :=
      if hasC then
        [.fetch 0x0c86#32 2, .fetch 0x0c88#32 2, .branch false,
         .fetch 0x0c8a#32 2, .load (cPtr + BitVec.ofNat 32 (4 * i)) .W32, .fetch 0x0c8c#32 2]
      else
        [.fetch 0x0c86#32 2, .fetch 0x0c88#32 2, .branch true]
    have hev1 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0c8e ∧
          (st.ms.data.dmem = ks.data.dmem ∧
           st.ms.data.regs.get .x1 = ks.data.regs.get .x1 ∧
           st.ms.data.regs.get .x2 = ks.data.regs.get .x2 ∧
           st.ms.data.regs.get .x6 = BitVec.ofNat 32 (m + 1) ∧
           st.ms.data.regs.get .x11 = ks.data.regs.get .x11 ∧
           st.ms.data.regs.get .x13 = x13Next ∧
           st.ms.data.regs.get .x15 = vPush) ∧
          st.leak = L1)
        ⟨{ data := ks.data, pc := Int64.ofNat 0x0c86 }, []⟩ := by
      refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x15 .x0 (.int64 0)⟩)]) hro (by decide) ?_
      rw [show blockBytes [(2, ⟨.ADDI .x15 .x0 (.int64 0)⟩)] = 2 by decide]
      cases hC : hasC
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h13 ⊢
        refine pure_step_branch (sz := 2) (op := .BEQ .x13 .x0 (.int64 6))
          (taken := true) (tgt := 0x0c8e) (by decide) hro (by decide) (by decide)
          ⟨.x13, .x0, Or.inl ⟨rfl, (by
            rf_norm [h13]
            decide)⟩⟩
          (fun _ => ⟨by decide, by decide, by decide⟩) (.done _ ?_)
        refine ⟨rfl, ⟨rfl, by rf_norm, by rf_norm, by rf_norm [h6], by rf_norm,
          by
            rf_norm
            simp [x13Next, hC, h13],
          by
            rf_norm
            simp [vPush, hC]⟩,
          by simp [L1, hC, aluBlockLeak]⟩
      · simp only [hC, ↓reduceIte] at h13 hmem ⊢
        have ⟨hcAl, hcFit, hcNe0⟩ := hcCond hC
        have hcAddNe0 : (cPtr + BitVec.ofNat 32 (4 * i) == 0#32) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have hn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
          have h0 : cPtr.toNat ≠ 0 := fun h => hcNe0 (BitVec.eq_of_toNat_eq h)
          omega
        refine pure_step_branch (sz := 2) (op := .BEQ .x13 .x0 (.int64 6))
          (taken := false) (tgt := 0x0c8e) (by decide) hro (by decide) (by decide)
          ⟨.x13, .x0, Or.inl ⟨rfl, by rf_norm [h13, hcAddNe0]⟩⟩
          (fun h => absurd h (by decide)) ?_
        have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
        have hcAlI : isAligned .W32 (cPtr + BitVec.ofNat 32 (4 * i)) = true :=
          isAligned_w32_of_mod (by wnf_omega)
        refine pure_step_lw (sz := 2) (rd := .x15) (rs1 := .x13) (imm := 0)
          (base := cPtr) (ws := cWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
          (by decide) hro (by decide) (by decide) (by rf_norm [h13, h0i, BitVec.add_zero])
          (by omega) (by omega) hcAlI (fperm% hmem) ?_
        refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x13 .x13 (.int64 4)⟩)]) hro (by decide) ?_
        rw [show blockBytes [(2, ⟨.ADDI .x13 .x13 (.int64 4)⟩)] = 2 by decide]
        refine .done _ ⟨rfl, ⟨rfl, by rf_norm, by rf_norm, by rf_norm [h6], by rf_norm,
          by
            rf_norm
            simp [x13Next, hC]
            rw [h13]
            exact bv32_addr_step4_mac cPtr i,
          by
            rf_norm
            simp [vPush, hC]⟩, by simp [L1, hC, aluBlockLeak]⟩
    rw [hksEq] at hev1
    obtain ⟨core1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1,
      ⟨hdm1, h1_1, h1_2, h1_6, h1_11, h1_13, h1_15⟩, hfif1, _, _⟩ :=
      phaseB_pure_lift hrel hloc hro hev1
    dsimp only at hdm1 h1_1 h1_2 h1_6 h1_11 h1_13 h1_15
    -- Step 2: `0x0c8e: c.mv x16, x15` (push `vPush` to FIFO 0)
    have haccLen : acc.length = i := by
      rw [hacc]
      cases hasC
      · simp
      · simp [List.length_take_of_le (by omega : i ≤ cWs.length)]
    have hpush := fun clk => phaseB_step_cmv_fifoPush (off := 0x0c8e) (sz := 2) (fid := 0) (rs :=
      .x15)
      clk hrel1 hro1 (corePc_of_rel_ofNat (by decide) hrel1 hpc1) (by decide) (by decide)
      (fifo_writable_of_lt (by
        rw [hfif1, hf0, haccLen]
        omega))
    obtain ⟨_, hrel2, hro2, hf0_2, hfo_2⟩ := hpush 0#30
    have hEx2 := phaseB_single_any (fun clk => (hpush clk).1)
    have hks2pc : Int64.ofBitVec ((BitVec.ofNat 32 (0x0c8e + 2)).zeroExtend 64) =
      Int64.ofNat 0x0c90 := by decide
    have hf0Next : ((sh1.fifos.set 0 ((sh1.fifos.get 0).push
      (ks1.data.regs.get .x15))).get 0).entries =
        if hasC then cWs.take (i + 1) else List.replicate (i + 1) 0#32 := by
      rw [hf0_2, hfif1, hf0, hacc, h1_15]
      dsimp only [vPush]
      cases hC : hasC
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply List.ext_getElem (by simp)
        intro k hk _
        by_cases hki : k < i
        · rw [List.getElem_append_left (by
          simp
          omega)]
          simp
        · rw [List.getElem_append_right (by
          simp
          omega)]
          simp [show k - i = 0 by
            simp at hk
            omega]
      · simp only [↓reduceIte, List.take_add_one,
          List.getElem?_eq_getElem (by omega : i < cWs.length), Option.toList_some]
    have h6dec : (evalAluBlock 0x0c90 [(2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks1.data.regs).get .x6 =
        BitVec.ofNat 32 m := by
          rf_norm [h1_6]
          exact bv32_add_neg1_eq (by omega) (by omega)
    cases m with
    | zero =>
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0c96 ∧
            (st.ms.data.dmem = ks1.data.dmem ∧
             st.ms.data.regs = evalAluBlock 0x0c90 [(2,
               ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks1.data.regs) ∧
            st.leak = [.fetch 0x0c90#32 2, .fetch 0x0c92#32 4, .branch false])
          ⟨{ data := ks1.data, pc := Int64.ofNat 0x0c90 }, []⟩ := by
        refine aluBlockPure_bindM (block := [(2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)]) hro2 (by decide)
          (P := fun rf => rf = evalAluBlock 0x0c90 [(2,
            ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks1.data.regs)
          rfl fun rf3 hrf3 => ?_
        rw [show blockBytes [(2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] = 2 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-12)))
          (taken := false) (tgt := 0x0c86) (by decide) (by exact hro2) (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, (by
            rw [hrf3, h6dec, rf_get_x0]
            decide)⟩)⟩
          (fun h => absurd h (by decide)) (.done _ ⟨rfl, ⟨rfl, hrf3⟩, rfl⟩)
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hdm3, hrf3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks2pc hrel2) hloc1 hro2 hev3
      dsimp only at hdm3 hrf3
      have hExAll := phaseB_seq (phaseB_seq hEx1 hEx2) hEx3
      rw [show (fetchPcsOfLeak L1 ++ [0x0c8e#32]) ++
          fetchPcsOfLeak [.fetch 0x0c90#32 2, .fetch 0x0c92#32 4, .branch false] =
          (List.replicate 1 (feMacInitIterPcs hasC)).flatten from by
        cases hasC <;> dsimp only [L1, feMacInitIterPcs, fetchPcsOfLeak] <;> rfl] at hExAll
      refine ⟨core3, sh3, ks3, _, hExAll, hrel3, hloc3, hro3, hpc3, hdm3.trans hdm1,
        by
          rw [hrf3]
          rf_norm [h1_1],
        by
          rw [hrf3]
          rf_norm [h1_2],
        by
          rw [hrf3]
          rf_norm [h1_11],
        by rw [hfif3, hf0Next, show i + 1 = 8 by omega]
           cases hasC
           · rfl
           · simp [List.take_of_length_le (by omega : cWs.length ≤ 8)],
        fun f hf => by rw [hfif3, hfo_2 f hf, hfif1]⟩
    | succ m' =>
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0c86 ∧
            (st.ms.data.dmem = ks1.data.dmem ∧
             st.ms.data.regs = evalAluBlock 0x0c90 [(2,
               ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks1.data.regs) ∧
            st.leak = [.fetch 0x0c90#32 2, .fetch 0x0c92#32 4, .branch true])
          ⟨{ data := ks1.data, pc := Int64.ofNat 0x0c90 }, []⟩ := by
        refine aluBlockPure_bindM (block := [(2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)]) hro2 (by decide)
          (P := fun rf => rf = evalAluBlock 0x0c90 [(2,
            ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks1.data.regs)
          rfl fun rf3 hrf3 => ?_
        rw [show blockBytes [(2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] = 2 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-12)))
          (taken := true) (tgt := 0x0c86) (by decide) (by exact hro2) (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [hrf3, h6dec, rf_get_x0]
            exact (bv32_bne_dec_8 (m := m' + 1) (by omega)).symm⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩) (.done _ ⟨rfl, ⟨rfl, hrf3⟩, rfl⟩)
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hdm3, hrf3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks2pc hrel2) hloc1 hro2 hev3
      dsimp only at hdm3 hrf3
      obtain ⟨coreF, shF, ksF, opsF, hExF, hrelF, hlocF, hroF, hpcF, hdmF, hF1, hF2, hF11, hf0F,
        hfoF⟩ :=
        ih (i + 1) core3 sh3 ks3 (if hasC then cWs.take (i + 1) else List.replicate (i + 1) 0#32)
          (by omega) (by omega) rfl hrel3 hloc3 hro3 hpc3 (by
            rw [hrf3]
            exact h6dec)
          (by
            rw [hrf3]
            rf_norm [h1_13, x13Next]) (by
              rw [hfif3]
              exact hf0Next)
          (by
            rw [hdm3, hdm1]
            exact hmem)
      have hExAll := phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) hEx3) hExF
      rw [show ((fetchPcsOfLeak L1 ++ [0x0c8e#32]) ++
          fetchPcsOfLeak [.fetch 0x0c90#32 2, .fetch 0x0c92#32 4, .branch true]) ++
          (List.replicate (m' + 1) (feMacInitIterPcs hasC)).flatten =
          (List.replicate (m' + 1 + 1) (feMacInitIterPcs hasC)).flatten from by
        have hhd : (fetchPcsOfLeak L1 ++ [0x0c8e#32]) ++
            fetchPcsOfLeak [.fetch 0x0c90#32 2, .fetch 0x0c92#32 4, .branch true] =
            feMacInitIterPcs hasC := by
          cases hasC <;> dsimp only [L1, feMacInitIterPcs, fetchPcsOfLeak] <;> rfl
        rw [hhd]
        exact flatten_replicate_cons _ _] at hExAll
      refine ⟨coreF, shF, ksF, _, hExAll, hrelF, hlocF, hroF, hpcF, hdmF.trans (hdm3.trans hdm1),
        by
          rw [hF1, hrf3]
          rf_norm [h1_1],
        by
          rw [hF2, hrf3]
          rf_norm [h1_2],
        by
          rw [hF11, hrf3]
          rf_norm [h1_11], hf0F,
        fun f hf => by rw [hfoF f hf, hfif3, hfo_2 f hf, hfif1]⟩

/-! ## 4. CIOS Inner & Outer Loops (`0x0ca8..0x0cec`) -/

private theorem fe_mac_inner_loop {bPtr a_i : BitVec 32} {bWs tWs : List (BitVec 32)}
    {R : Mem 32 → Prop} (hbL : bWs.length = 8) (htL : tWs.length = 8) (hbAl : bPtr.toNat % 4 = 0) :
    ∀ (rem j : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (uAcc : List (BitVec 32)),
      1 ≤ rem → j + rem = 8 → uAcc.length = j →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0cb0 →
      ks.data.regs.get .x6 = BitVec.ofNat 32 rem →
      ks.data.regs.get .x8 = a_i →
      ks.data.regs.get .x12 = bPtr + BitVec.ofNat 32 (4 * j) →
      (sh.fifos.get 0).entries = tWs.drop j ++ uAcc →
      (evalWords32 uAcc + 2 ^ (32 * j) * (ks.data.regs.get .x5).toNat =
        evalWords32 (tWs.take j) + a_i.toNat * evalWords32 (bWs.take j)) →
      (ks.data.dmem =⋆ wordsAt bPtr bWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32) (ops : List BioIoOp)
        (uWs : List (BitVec 32)),
        (∀ clks, clks.length = ((List.replicate rem feMacInnerIterPcs).flatten).length →
          PhaseBExec core sh clks core' sh' ops (List.replicate rem feMacInnerIterPcs).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0cd8 ∧
        ks'.data.dmem = ks.data.dmem ∧
        ks'.data.regs.get .x1 = ks.data.regs.get .x1 ∧
        ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
        ks'.data.regs.get .x11 = ks.data.regs.get .x11 ∧
        ks'.data.regs.get .x14 = ks.data.regs.get .x14 ∧
        ks'.data.regs.get .x26 = ks.data.regs.get .x26 ∧
        ks'.data.regs.get .x27 = ks.data.regs.get .x27 ∧
        uWs.length = 8 ∧
        (evalWords32 uWs + 2 ^ 256 * (ks'.data.regs.get .x5).toNat =
          evalWords32 tWs + a_i.toNat * evalWords32 bWs) ∧
        (sh'.fifos.get 0).entries = uWs ∧
        (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ h
    omega
  | succ m ih =>
    intro j core sh ks uAcc _ hj huL hrel hloc hro hpc h6 h8 h12 hf0 hInv hmem
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hbAlJ : isAligned .W32 (bPtr + BitVec.ofNat 32 (4 * j)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    -- 1. Pure `0x0cb0..0x0cba`: `lw x15, 0(x12); mul x9, x8, x15; mulhu x15, x8, x15`
    let L1 := [.fetch 0x0cb0#32 2, .load (bPtr + BitVec.ofNat 32 (4 * j)) .W32] ++
      aluBlockLeak 0x0cb2 macCiosBodyA
    have hev1 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0cba ∧
          (st.ms.data.dmem = ks.data.dmem ∧
           st.ms.data.regs = evalAluBlock 0x0cb2 macCiosBodyA
             (ks.data.regs.set .x15 (bWs[j]'(by omega)))) ∧
          st.leak = L1)
        ⟨{ data := ks.data, pc := Int64.ofNat 0x0cb0 }, []⟩ := by
      refine pure_step_lw (sz := 2) (rd := .x15) (rs1 := .x12) (imm := 0)
        (base := bPtr) (ws := bWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := j)
        (by decide) hro (by decide) (by decide) (by rw [h12, h0i, BitVec.add_zero])
        (by omega) (by omega) hbAlJ (fperm% hmem) ?_
      refine aluBlockPure_sound (block := macCiosBodyA) hro (by decide) ?_
      rw [show blockBytes macCiosBodyA = 8 by decide]
      exact .done _ ⟨rfl, ⟨rfl, rfl⟩, by simp [L1]⟩
    rw [ms_eta hpc] at hev1
    obtain ⟨core1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1, ⟨hdm1, hrf1⟩, hfif1, _, _⟩ :=
      phaseB_pure_lift hrel hloc hro hev1
    dsimp only at hdm1 hrf1
    -- 2. `0x0cba: add x3, x9, x16` (pop `tWs[j]`)
    have hf0split : tWs.drop j ++ uAcc = tWs[j]'(by omega) :: (tWs.drop (j + 1) ++ uAcc) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      rfl
    have hpop := fun clk => phaseB_step_add_fifoPop (off := 0x0cba) (sz := 4)
      (rd := .x3) (rs1 := .x9) (fid := 0) (v := tWs[j]'(by omega))
      (rest := tWs.drop (j + 1) ++ uAcc) clk hrel1 hro1
      (corePc_of_rel_ofNat (by decide) hrel1 hpc1) (by decide) (by decide) (by decide) (by decide)
      (by rw [hfif1, hf0, hf0split])
    obtain ⟨_, hrel2, hro2, hf0_2, hfo_2⟩ := hpop 0#30
    have hEx2 := phaseB_single_any (fun clk => (hpop clk).1)
    -- 3. Pure `0x0cbe..0x0cc4` (`macCiosBodyB`)
    have hks2pc : Int64.ofBitVec ((BitVec.ofNat 32 (0x0cba + 4)).zeroExtend 64) =
      Int64.ofNat 0x0cbe := by decide
    let rfPop := ks1.data.regs.set .x3 (ks1.data.regs.get .x9 + tWs[j]'(by omega))
    have hev3 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0cc4 ∧
          (st.ms.data.dmem = ks1.data.dmem ∧
           st.ms.data.regs = evalAluBlock 0x0cbe macCiosBodyB rfPop) ∧
          st.leak = aluBlockLeak 0x0cbe macCiosBodyB)
        ⟨{ data := { ks1.data with regs := rfPop }, pc := Int64.ofNat 0x0cbe }, []⟩ := by
      refine aluBlockPure_sound (block := macCiosBodyB) hro2 (by decide) ?_
      rw [show blockBytes macCiosBodyB = 6 by decide]
      exact .done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
    obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hdm3, hrf3⟩, hfif3, _, _⟩ :=
      phaseB_pure_lift (rel_pc_cast hks2pc hrel2) hloc1 hro2 hev3
    dsimp only at hdm3 hrf3
    -- 4. `0x0cc4: c.mv x16, x3` (push `u_j`)
    have hlenF : (tWs.drop (j + 1) ++ uAcc).length < 8 := by
      simp [List.length_drop, htL, huL]
      omega
    have hpush := fun clk => phaseB_step_cmv_fifoPush (off := 0x0cc4) (sz := 2) (fid := 0) (rs :=
      .x3)
      clk hrel3 hro3 (corePc_of_rel_ofNat (by decide) hrel3 hpc3) (by decide) (by decide)
      (fifo_writable_of_lt (by
        rw [hfif3, hf0_2]
        exact hlenF))
    obtain ⟨_, hrel4, hro4, hf0_4, hfo_4⟩ := hpush 0#30
    have hEx4 := phaseB_single_any (fun clk => (hpush clk).1)
    -- 5. Pure `0x0cc6..0x0cd8` (`macCiosBodyC` + `bne`)
    have hks4pc : Int64.ofBitVec ((BitVec.ofNat 32 (0x0cc4 + 2)).zeroExtend 64) =
      Int64.ofNat 0x0cc6 := by decide
    let u_j := ks3.data.regs.get .x3
    let rfC := evalAluBlock 0x0cc6 macCiosBodyC ks3.data.regs
    have huEq : u_j = a_i * bWs[j]'(by omega) + tWs[j]'(by omega) + ks.data.regs.get .x5 := by
      dsimp only [u_j]
      rw [hrf3]
      rf_norm [macCiosBodyB, rfPop]
      rw [hrf1]
      rf_norm [macCiosBodyA, h8]
    have hcEq : rfC.get .x5 = rvMulhu a_i (bWs[j]'(by omega)) +
        (if (a_i * bWs[j]'(by omega) + tWs[j]'(by omega)).ult (a_i * bWs[j]'(by
          omega)) then 1#32 else 0#32) +
        (if (a_i * bWs[j]'(by omega) + tWs[j]'(by omega) + ks.data.regs.get .x5).ult
          (ks.data.regs.get .x5)
          then 1#32 else 0#32) := by
      rf_norm [rfC, macCiosBodyC]
      rw [hrf3]
      rf_norm [macCiosBodyB, rfPop]
      rw [hrf1]
      rf_norm [macCiosBodyA, h8]
    have h6dec : rfC.get .x6 = BitVec.ofNat 32 m := by
      rf_norm [rfC, macCiosBodyC]
      rw [hrf3]
      rf_norm [macCiosBodyB, rfPop]
      rw [hrf1]
      rf_norm [macCiosBodyA, h6]
      exact bv32_add_neg1_eq (by omega) (by omega)
    have h12inc : rfC.get .x12 = bPtr + BitVec.ofNat 32 (4 * (j + 1)) := by
      rf_norm [rfC, macCiosBodyC]
      rw [hrf3]
      rf_norm [macCiosBodyB, rfPop]
      rw [hrf1]
      rf_norm [macCiosBodyA, h12]
      exact bv32_addr_step4_mac bPtr j
    have hInv' : evalWords32 (uAcc ++ [u_j]) + 2 ^ (32 * (j + 1)) * (rfC.get .x5).toNat =
        evalWords32 (tWs.take (j + 1)) + a_i.toNat * evalWords32 (bWs.take (j + 1)) := by
      have hst := mac_inner_step_exact a_i (bWs[j]'(by omega)) (tWs[j]'(by
        omega)) (ks.data.regs.get .x5)
      dsimp only at hst
      rw [evalWords32_append, huL, evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
        evalWords32_take_succ tWs (by omega), evalWords32_take_succ bWs (by omega), huEq, hcEq]
      have hpow : 2 ^ (32 * (j + 1)) = 2 ^ (32 * j) * 2 ^ 32 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have hmul := congrArg (2 ^ (32 * j) * ·) hst
      rw [hpow]
      grind
    cases m with
    | zero =>
      have hj7 : j = 7 := by omega
      have hev5 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0cd8 ∧
            (st.ms.data.dmem = ks3.data.dmem ∧ st.ms.data.regs = rfC) ∧
            st.leak = aluBlockLeak 0x0cc6 macCiosBodyC ++ [.fetch 0x0cd4#32 4, .branch false])
          ⟨{ data := ks3.data, pc := Int64.ofNat 0x0cc6 }, []⟩ := by
        refine aluBlockPure_bindM (block := macCiosBodyC) hro4 (by decide)
          (P := fun rf => rf = rfC) rfl fun rf5 hrf5 => ?_
        rw [show blockBytes macCiosBodyC = 14 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-36)))
          (taken := false) (tgt := 0x0cb0) (by decide) (by exact hro4) (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, (by
            rw [hrf5, h6dec, rf_get_x0]
            decide)⟩)⟩
          (fun h => absurd h (by decide)) (.done _ ⟨rfl, ⟨rfl, hrf5⟩, rfl⟩)
      obtain ⟨core5, sh5, ks5, hEx5, hrel5, hloc5, hro5, hpc5, ⟨hdm5, hrf5⟩, hfif5, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks4pc hrel4) hloc3 hro4 hev5
      dsimp only at hdm5 hrf5
      have hExAll := phaseB_seq (phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) hEx3) hEx4) hEx5
      rw [show ((((fetchPcsOfLeak L1 ++ [0x0cba#32]) ++
          fetchPcsOfLeak (aluBlockLeak 0x0cbe macCiosBodyB)) ++ [0x0cc4#32]) ++
          fetchPcsOfLeak (aluBlockLeak 0x0cc6 macCiosBodyC ++ [.fetch 0x0cd4#32 4,
            .branch false])) =
          (List.replicate 1 feMacInnerIterPcs).flatten from by
        dsimp only [L1, macCiosBodyA, macCiosBodyB, macCiosBodyC, feMacInnerIterPcs,
          aluBlockLeak, fetchPcsOfLeak]
        rfl] at hExAll
      rw [show j + 1 = 8 by omega, List.take_of_length_le (by omega : tWs.length ≤ 8),
        List.take_of_length_le (by omega : bWs.length ≤ 8)] at hInv'
      refine ⟨core5, sh5, ks5, _, uAcc ++ [u_j], hExAll, hrel5, hloc5, hro5, hpc5,
        hdm5.trans (hdm3.trans hdm1),
        by
          rw [hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          simp [huL]
          omega,
        by
          rw [hrf5]
          exact hInv',
        by rw [hfif5, hf0_4, hfif3, hf0_2, show j + 1 = 8 by omega,
          List.drop_of_length_le (by omega : tWs.length ≤ 8), List.nil_append],
        fun f hf => by rw [hfif5, hfo_4 f hf, hfif3, hfo_2 f hf, hfif1]⟩
    | succ m' =>
      have hev5 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0cb0 ∧
            (st.ms.data.dmem = ks3.data.dmem ∧ st.ms.data.regs = rfC) ∧
            st.leak = aluBlockLeak 0x0cc6 macCiosBodyC ++ [.fetch 0x0cd4#32 4, .branch true])
          ⟨{ data := ks3.data, pc := Int64.ofNat 0x0cc6 }, []⟩ := by
        refine aluBlockPure_bindM (block := macCiosBodyC) hro4 (by decide)
          (P := fun rf => rf = rfC) rfl fun rf5 hrf5 => ?_
        rw [show blockBytes macCiosBodyC = 14 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-36)))
          (taken := true) (tgt := 0x0cb0) (by decide) (by exact hro4) (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [hrf5, h6dec, rf_get_x0]
            exact (bv32_bne_dec_8 (m := m' + 1) (by omega)).symm⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩) (.done _ ⟨rfl, ⟨rfl, hrf5⟩, rfl⟩)
      obtain ⟨core5, sh5, ks5, hEx5, hrel5, hloc5, hro5, hpc5, ⟨hdm5, hrf5⟩, hfif5, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks4pc hrel4) hloc3 hro4 hev5
      dsimp only at hdm5 hrf5
      obtain ⟨coreF, shF, ksF, opsF, uWs, hExF, hrelF, hlocF, hroF, hpcF, hdmF,
        hF1, hF2, hF11, hF14, hF26, hF27, huWsL, hInvF, hf0F, hfoF⟩ :=
        ih (j + 1) core5 sh5 ks5 (uAcc ++ [u_j]) (by omega) (by omega) (by simp [huL])
          hrel5 hloc5 hro5 hpc5 (by
            rw [hrf5]
            exact h6dec)
          (by
            rw [hrf5]
            rf_norm [rfC, macCiosBodyC, hrf3]
            rf_norm [macCiosBodyB, rfPop, hrf1]
            rf_norm [macCiosBodyA, h8])
          (by
            rw [hrf5]
            exact h12inc)
          (by rw [hfif5, hf0_4, hfif3, hf0_2, List.append_assoc])
          (by
            rw [hrf5]
            exact hInv') (by
              rw [hdm5, hdm3, hdm1]
              exact hmem)
      have hExAll := phaseB_seq (phaseB_seq (phaseB_seq (phaseB_seq
        (phaseB_seq hEx1 hEx2) hEx3) hEx4) hEx5) hExF
      rw [show (((((fetchPcsOfLeak L1 ++ [0x0cba#32]) ++
          fetchPcsOfLeak (aluBlockLeak 0x0cbe macCiosBodyB)) ++ [0x0cc4#32]) ++
          fetchPcsOfLeak (aluBlockLeak 0x0cc6 macCiosBodyC ++ [.fetch 0x0cd4#32 4,
            .branch true])) ++
          (List.replicate (m' + 1) feMacInnerIterPcs).flatten) =
          (List.replicate (m' + 1 + 1) feMacInnerIterPcs).flatten from by
        have hhd : (((fetchPcsOfLeak L1 ++ [0x0cba#32]) ++
            fetchPcsOfLeak (aluBlockLeak 0x0cbe macCiosBodyB)) ++ [0x0cc4#32]) ++
            fetchPcsOfLeak (aluBlockLeak 0x0cc6 macCiosBodyC ++ [.fetch 0x0cd4#32 4,
              .branch true]) =
            feMacInnerIterPcs := by
          dsimp only [L1, macCiosBodyA, macCiosBodyB, macCiosBodyC, feMacInnerIterPcs,
            aluBlockLeak, fetchPcsOfLeak]
          rfl
        rw [hhd]
        exact flatten_replicate_cons _ _] at hExAll
      refine ⟨coreF, shF, ksF, _, uWs, hExAll, hrelF, hlocF, hroF, hpcF,
        hdmF.trans (hdm5.trans (hdm3.trans hdm1)),
        by
          rw [hF1, hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hF2, hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hF11, hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hF14, hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hF26, hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        by
          rw [hF27, hrf5]
          rf_norm [rfC, macCiosBodyC, hrf3]
          rf_norm [macCiosBodyB, rfPop, hrf1]
          rf_norm [macCiosBodyA],
        huWsL, hInvF, hf0F,
        fun f hf => by rw [hfoF f hf, hfif5, hfo_4 f hf, hfif3, hfo_2 f hf, hfif1]⟩

private theorem fe_mac_outer_loop {sp0 aPtr bPtr : BitVec 32} {stk4 aWs bWs : List (BitVec 32)}
    {R : Mem 32 → Prop} (hstkL : stk4.length = 4) (haL : aWs.length = 8) (hbL : bWs.length = 8)
    (hspAl : sp0.toNat % 4 = 0) (haAl : aPtr.toNat % 4 = 0) (hbAl : bPtr.toNat % 4 = 0)
    (hstk1 : stk4[1]'(by omega) = bPtr) (hbLt : evalWords32 bWs < n256) :
    ∀ (rem i : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (tWs : List (BitVec 32)) (t8 : BitVec 32),
      1 ≤ rem → i + rem = 8 → tWs.length = 8 →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0ca8 →
      ks.data.regs.get .x2 = sp0 - 16#32 →
      ks.data.regs.get .x11 = aPtr + BitVec.ofNat 32 (4 * i) →
      ks.data.regs.get .x14 = 0xee00bc4f#32 →
      ks.data.regs.get .x26 = BitVec.ofNat 32 rem →
      ks.data.regs.get .x27 = t8 →
      evalWords32 tWs + 2 ^ 256 * t8.toNat < 2 * n256 →
      (sh.fifos.get 0).entries = tWs →
      (ks.data.dmem =⋆ wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32) (ops : List BioIoOp)
        (tFin : List (BitVec 32)) (t8Fin : BitVec 32),
        (∀ clks, clks.length = ((List.replicate rem feMacOuterIterPcs).flatten).length →
          PhaseBExec core sh clks core' sh' ops (List.replicate rem feMacOuterIterPcs).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0cec ∧
        ks'.data.dmem = ks.data.dmem ∧
        ks'.data.regs.get .x1 = ks.data.regs.get .x1 ∧
        ks'.data.regs.get .x2 = sp0 - 16#32 ∧
        ks'.data.regs.get .x27 = t8Fin ∧
        tFin.length = 8 ∧
        evalWords32 tFin + 2 ^ 256 * t8Fin.toNat =
          ciosLoop32N rem (evalWords32 tWs + 2 ^ 256 * t8.toNat) (evalWords32 (aWs.drop i))
            (evalWords32 bWs) ∧
        evalWords32 tFin + 2 ^ 256 * t8Fin.toNat < 2 * n256 ∧
        (sh'.fifos.get 0).entries = tFin ∧
        (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ h
    omega
  | succ m ih =>
    intro i core sh ks tWs t8 _ hi htL hrel hloc hro hpc hsp h11 h14 h26 h27 hTlt hf0 hmem
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have haAlI : isAligned .W32 (aPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hspAl4 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 1)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    -- 1. Pure `0x0ca8..0x0cb0`
    let L1 : LeakTrace 32 :=
      [.fetch 0x0ca8#32 2, .load (aPtr + BitVec.ofNat 32 (4 * i)) .W32,
       .fetch 0x0caa#32 2, .load (sp0 - 16#32 + 4#32) .W32,
       .fetch 0x0cac#32 2, .fetch 0x0cae#32 2]
    have hev1 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0cb0 ∧
          (st.ms.data.dmem = ks.data.dmem ∧
           st.ms.data.regs.get .x1 = ks.data.regs.get .x1 ∧
           st.ms.data.regs.get .x2 = sp0 - 16#32 ∧
           st.ms.data.regs.get .x5 = 0#32 ∧
           st.ms.data.regs.get .x6 = 8#32 ∧
           st.ms.data.regs.get .x8 = aWs[i]'(by omega) ∧
           st.ms.data.regs.get .x11 = aPtr + BitVec.ofNat 32 (4 * i) ∧
           st.ms.data.regs.get .x12 = bPtr ∧
           st.ms.data.regs.get .x14 = 0xee00bc4f#32 ∧
           st.ms.data.regs.get .x26 = BitVec.ofNat 32 (m + 1) ∧
           st.ms.data.regs.get .x27 = t8) ∧
          st.leak = L1)
        ⟨{ data := ks.data, pc := Int64.ofNat 0x0ca8 }, []⟩ := by
      refine pure_step_lw (sz := 2) (rd := .x8) (rs1 := .x11) (imm := 0)
        (base := aPtr) (ws := aWs)
        (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt bPtr bWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆
          R)
        (i := i) (by decide) hro (by decide) (by decide) (by rw [h11, h0i, BitVec.add_zero])
        (by omega) (by omega) haAlI (fperm% hmem) ?_
      refine pure_step_lw (sz := 2) (rd := .x12) (rs1 := .x2) (imm := 4)
        (base := sp0 - 16#32) (ws := stk4)
        (R := wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
        (i := 1) (by decide) hro (by decide) (by decide) (by rf_norm [hsp, h4i])
        (by omega) (by omega) hspAl4 (fperm% hmem) ?_
      refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x5 .x0 (.int64 0)⟩),
        (2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)]) hro (by decide) ?_
      rw [show blockBytes [(2, ⟨.ADDI .x5 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)] = 4 by
        decide]
      refine .done _ ⟨rfl, ⟨rfl, by rf_norm, by rf_norm [hsp], (by
        rf_norm
        decide),
        by
          rf_norm
          decide, by rf_norm, by rf_norm [h11], by rf_norm [hstk1],
        by rf_norm [h14], by rf_norm [h26], by rf_norm [h27]⟩,
        by simp [L1, aluBlockLeak]⟩
    rw [ms_eta hpc] at hev1
    obtain ⟨core1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1,
      ⟨hdm1, h1_1, h1_2, h1_5, h1_6, h1_8, h1_11, h1_12, h1_14, h1_26, h1_27⟩, hfif1, _, _⟩ :=
      phaseB_pure_lift hrel hloc hro hev1
    dsimp only at hdm1 h1_1 h1_2 h1_5 h1_6 h1_8 h1_11 h1_12 h1_14 h1_26 h1_27
    -- 2. Inner CIOS loop `0x0cb0..0x0cd8`
    obtain ⟨core2, sh2, ks2, ops2, uWs, hEx2, hrel2, hloc2, hro2, hpc2, hdm2,
      h2_1, h2_2, h2_11, h2_14, h2_26, h2_27, huL, hInv2, hf0_2, hfo_2⟩ :=
      fe_mac_inner_loop (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt aPtr aWs ⋆ R) hbL htL hbAl
        8 0 core1 sh1 ks1 [] (by decide) rfl rfl hrel1 hloc1 hro1 hpc1 h1_6 h1_8
        (by
          rw [h1_12]
          simp [BitVec.add_zero]) (by
            rw [hfif1, hf0]
            simp)
        (by
          rw [h1_5]
          simp [evalWords32_nil]) (by
            rw [hdm1]
            fperm hmem)
    -- 3. Pure `0x0cd8..0x0ce2`: `add x27, x27, x5; sltu x10, x27, x5; jal x7, .Lmn_red_1step`
    let midBlk : List (Nat × Instr) := [
      (2, ⟨.ADD .x27 .x27 .x5⟩),
      (4, ⟨.SLTU .x10 .x27 .x5⟩)
    ]
    have hev3 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0ae0 ∧
          (st.ms.data.dmem = ks2.data.dmem ∧
           st.ms.data.regs = (evalAluBlock 0x0cd8 midBlk ks2.data.regs).set .x7 0x0ce2#32) ∧
          st.leak = aluBlockLeak 0x0cd8 midBlk ++ [.fetch 0x0cde#32 4, .jump])
        ⟨{ data := ks2.data, pc := Int64.ofNat 0x0cd8 }, []⟩ := by
      refine aluBlockPure_sound (block := midBlk) hro2 (by decide) ?_
      rw [show blockBytes midBlk = 6 by decide]
      refine pure_step_jal (sz := 4) (tgt := 0x0ae0) (rd := .x7) (imm := -510)
        (by decide) hro2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩)
    rw [ms_eta hpc2] at hev3
    obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hdm3, hrf3⟩, hfif3, _, _⟩ :=
      phaseB_pure_lift hrel2 hloc2 hro2 hev3
    dsimp only at hdm3 hrf3
    -- 4. Call `.Lmn_red_1step`
    match hU : uWs, huL with
    | [u0, u1, u2, u3, u4, u5, u6, u7], _ =>
      let t8' := t8 + ks2.data.regs.get .x5
      let t9' : BitVec 32 := if t8'.ult (ks2.data.regs.get .x5) then 1#32 else 0#32
      have ht9B : t9'.toNat ≤ 1 := by
        dsimp only [t9']
        split <;> decide
      obtain ⟨core4, sh4, ks4, ops4, v0, v1, v2, v3, v4, v5, v6, v7, v8,
        hEx4, hrel4, hloc4, hro4, hpc4, hdm4, h4_1, h4_2, h4_11, h4_14, h4_26, h4_27, hMont,
        hf0_4, hfo_4⟩ :=
        mn_red_1step_spec (t0 := u0) (t1 := u1) (t2 := u2) (t3 := u3) (t4 := u4) (t5 := u5)
          (t6 := u6) (t7 := u7) (t8 := t8') (t9 := t9') (retPc := 0x0ce2#32)
          hrel3 hloc3 hro3 hpc3 (by decide) (by rw [hfif3, hf0_2])
          (by
            rw [hrf3]
            rf_norm)
          (by
            rw [hrf3]
            rf_norm [midBlk, h2_14, h1_14])
          (by
            rw [hrf3]
            dsimp only [midBlk, t8']
            rf_norm [h2_27, h1_27])
          (by
            rw [hrf3]
            dsimp only [midBlk, t9', t8']
            rf_norm [h2_27, h1_27])
          ht9B
      have hCiosStep : evalWords32 [v0, v1, v2, v3, v4, v5, v6, v7] + 2 ^ 256 * v8.toNat =
          ciosStep32N (evalWords32 tWs + 2 ^ 256 * t8.toNat) (aWs[i]'(by
            omega)).toNat (evalWords32 bWs) ∧
          evalWords32 [v0, v1, v2, v3, v4, v5, v6, v7] + 2 ^ 256 * v8.toNat < 2 * n256 := by
        have hadd := u32_add_carry_spec (ks2.data.regs.get .x5) t8
        rw [BitVec.add_comm (ks2.data.regs.get .x5) t8] at hadd
        have hTsum : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 * t8'.toNat +
            2 ^ 256 * 2 ^ 32 * t9'.toNat =
            (evalWords32 tWs + 2 ^ 256 * t8.toNat) + (aWs[i]'(by
              omega)).toNat * evalWords32 bWs := by
          dsimp only [t8', t9']
          have hmul := congrArg (2 ^ 256 * ·) hadd.1
          rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at hmul
          omega
        have hpow288 : (2 : Nat) ^ (256 + 32) = 2 ^ 256 * 2 ^ 32 := Nat.pow_add 2 256 32
        rw [show (288 : Nat) = 256 + 32 from rfl] at hMont
        rw [hpow288, hTsum] at hMont
        have hsp := ciosStep32N_spec hTlt (aWs[i]'(by omega)).isLt hbLt
        exact ⟨hMont, hMont.symm ▸ hsp.1⟩
      -- 5. Pure `0x0ce2..0x0cec`: `addi x11, x11, 4; addi x26, x26, -1; bne x26, x0, -64`
      have hpc4Nat : ks4.pc = Int64.ofNat 0x0ce2 :=
        hpc4.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
      let tailBlk : List (Nat × Instr) := [
        (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩),
        (4, ⟨.ADDI .x26 .x26 (.int64 (-1))⟩)
      ]
      have h26dec : (evalAluBlock 0x0ce2 tailBlk ks4.data.regs).get .x26 = BitVec.ofNat 32 m := by
        rf_norm [tailBlk, h4_26, hrf3]
        rf_norm [midBlk]
        rw [h2_26, h1_26]
        exact bv32_add_neg1_eq (by omega) (by omega)
      have h11inc : (evalAluBlock 0x0ce2 tailBlk ks4.data.regs).get .x11 =
          aPtr + BitVec.ofNat 32 (4 * (i + 1)) := by
        rf_norm [tailBlk, h4_11, hrf3]
        rf_norm [midBlk]
        rw [h2_11, h1_11]
        exact bv32_addr_step4_mac aPtr i
      have hks4Eq := ms_eta hpc4Nat
      cases m with
      | zero =>
        have hi7 : i = 7 := by omega
        subst hi7
        have hev5 : Eventually byteStepCTPure
            (fun st => st.ms.pc = Int64.ofNat 0x0cec ∧
              (st.ms.data.dmem = ks4.data.dmem ∧
               st.ms.data.regs = evalAluBlock 0x0ce2 tailBlk ks4.data.regs) ∧
              st.leak = aluBlockLeak 0x0ce2 tailBlk ++ [.fetch 0x0ce8#32 4, .branch false])
            ⟨{ data := ks4.data, pc := Int64.ofNat 0x0ce2 }, []⟩ := by
          refine aluBlockPure_bindM (block := tailBlk) hro4 (by decide)
            (P := fun rf => rf = evalAluBlock 0x0ce2 tailBlk ks4.data.regs) rfl fun rf5 hrf5 => ?_
          rw [show blockBytes tailBlk = 6 by decide]
          refine pure_step_branch (sz := 4) (op := .BNE .x26 .x0 (.int64 (-64)))
            (taken := false) (tgt := 0x0ca8) (by decide) (by exact hro4) (by decide) (by decide)
            ⟨.x26, .x0, Or.inr (Or.inl ⟨rfl, (by
              rw [hrf5, h26dec, rf_get_x0]
              decide)⟩)⟩
            (fun h => absurd h (by decide)) (.done _ ⟨rfl, ⟨rfl, hrf5⟩, rfl⟩)
        rw [hks4Eq] at hev5
        obtain ⟨core5, sh5, ks5, hEx5, hrel5, hloc5, hro5, hpc5, ⟨hdm5, hrf5⟩, hfif5, _, _⟩ :=
          phaseB_pure_lift hrel4 hloc4 hro4 hev5
        dsimp only at hdm5 hrf5
        have hExAll := phaseB_seq (phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) hEx3) hEx4) hEx5
        rw [show ((((fetchPcsOfLeak L1 ++ (List.replicate 8 feMacInnerIterPcs).flatten) ++
            fetchPcsOfLeak (aluBlockLeak 0x0cd8 midBlk ++ [.fetch 0x0cde#32 4, .jump])) ++
            mnRed1StepPcs) ++
            fetchPcsOfLeak (aluBlockLeak 0x0ce2 tailBlk ++ [.fetch 0x0ce8#32 4, .branch false])) =
            (List.replicate 1 feMacOuterIterPcs).flatten from by
          dsimp only [L1, midBlk, tailBlk, feMacOuterIterPcs, aluBlockLeak, fetchPcsOfLeak]
          simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil,
            List.append_assoc, List.cons_append, List.nil_append]
          rfl] at hExAll
        have hDrop7 : evalWords32 (aWs.drop 7) % 2 ^ 32 = (aWs[7]'(by omega)).toNat := by
          rw [evalWords32_drop_succ (by omega), List.drop_of_length_le (by omega), evalWords32_nil]
          simp [Nat.mod_eq_of_lt (aWs[7]'(by omega)).isLt]
        refine ⟨core5, sh5, ks5, _, [v0, v1, v2, v3, v4, v5, v6, v7], v8,
          hExAll, hrel5, hloc5, hro5, hpc5,
          hdm5.trans (hdm4.trans (hdm3.trans (hdm2.trans hdm1))),
          by
            rw [hrf5]
            rf_norm [tailBlk, h4_1, hrf3]
            rf_norm [midBlk, h2_1, h1_1],
          by
            rw [hrf5]
            rf_norm [tailBlk, h4_2, hrf3]
            rf_norm [midBlk, h2_2, h1_2],
          by
            rw [hrf5]
            rf_norm [tailBlk, h4_27],
          rfl, by
            dsimp only [ciosLoop32N]
            rw [hDrop7]
            exact hCiosStep.1,
          hCiosStep.2, by rw [hfif5, hf0_4],
          fun f hf => by rw [hfif5, hfo_4 f hf, hfif3, hfo_2 f hf, hfif1]⟩
      | succ m' =>
        have hev5 : Eventually byteStepCTPure
            (fun st => st.ms.pc = Int64.ofNat 0x0ca8 ∧
              (st.ms.data.dmem = ks4.data.dmem ∧
               st.ms.data.regs = evalAluBlock 0x0ce2 tailBlk ks4.data.regs) ∧
              st.leak = aluBlockLeak 0x0ce2 tailBlk ++ [.fetch 0x0ce8#32 4, .branch true])
            ⟨{ data := ks4.data, pc := Int64.ofNat 0x0ce2 }, []⟩ := by
          refine aluBlockPure_bindM (block := tailBlk) hro4 (by decide)
            (P := fun rf => rf = evalAluBlock 0x0ce2 tailBlk ks4.data.regs) rfl fun rf5 hrf5 => ?_
          rw [show blockBytes tailBlk = 6 by decide]
          refine pure_step_branch (sz := 4) (op := .BNE .x26 .x0 (.int64 (-64)))
            (taken := true) (tgt := 0x0ca8) (by decide) (by exact hro4) (by decide) (by decide)
            ⟨.x26, .x0, Or.inr (Or.inl ⟨rfl, by
              rw [hrf5, h26dec, rf_get_x0]
              exact (bv32_bne_dec_8 (m := m' + 1) (by omega)).symm⟩)⟩
            (fun _ => ⟨by decide, by decide, by decide⟩) (.done _ ⟨rfl, ⟨rfl, hrf5⟩, rfl⟩)
        rw [hks4Eq] at hev5
        obtain ⟨core5, sh5, ks5, hEx5, hrel5, hloc5, hro5, hpc5, ⟨hdm5, hrf5⟩, hfif5, _, _⟩ :=
          phaseB_pure_lift hrel4 hloc4 hro4 hev5
        dsimp only at hdm5 hrf5
        obtain ⟨coreF, shF, ksF, opsF, tFin, t8Fin, hExF, hrelF, hlocF, hroF, hpcF, hdmF,
          hF1, hF2, hF27, htFinL, hCiosF, hCiosLt, hf0F, hfoF⟩ :=
          ih (i + 1) core5 sh5 ks5 [v0, v1, v2, v3, v4, v5, v6, v7] v8 (by omega) (by omega) rfl
            hrel5 hloc5 hro5 hpc5
            (by
              rw [hrf5]
              rf_norm [tailBlk, h4_2, hrf3]
              rf_norm [midBlk, h2_2, h1_2])
            (by
              rw [hrf5]
              exact h11inc)
            (by
              rw [hrf5]
              rf_norm [tailBlk, h4_14])
            (by
              rw [hrf5]
              exact h26dec)
            (by
              rw [hrf5]
              rf_norm [tailBlk, h4_27])
            hCiosStep.2 (by rw [hfif5, hf0_4])
            (by
              rw [hdm5, hdm4, hdm3, hdm2, hdm1]
              exact hmem)
        have hExAll := phaseB_seq (phaseB_seq (phaseB_seq (phaseB_seq
          (phaseB_seq hEx1 hEx2) hEx3) hEx4) hEx5) hExF
        rw [show (((((fetchPcsOfLeak L1 ++ (List.replicate 8 feMacInnerIterPcs).flatten) ++
            fetchPcsOfLeak (aluBlockLeak 0x0cd8 midBlk ++ [.fetch 0x0cde#32 4, .jump])) ++
            mnRed1StepPcs) ++
            fetchPcsOfLeak (aluBlockLeak 0x0ce2 tailBlk ++ [.fetch 0x0ce8#32 4, .branch true])) ++
            (List.replicate (m' + 1) feMacOuterIterPcs).flatten) =
            (List.replicate (m' + 1 + 1) feMacOuterIterPcs).flatten from by
          have hhd : (((fetchPcsOfLeak L1 ++ (List.replicate 8 feMacInnerIterPcs).flatten) ++
              fetchPcsOfLeak (aluBlockLeak 0x0cd8 midBlk ++ [.fetch 0x0cde#32 4, .jump])) ++
              mnRed1StepPcs) ++
              fetchPcsOfLeak (aluBlockLeak 0x0ce2 tailBlk ++ [.fetch 0x0ce8#32 4, .branch true]) =
              feMacOuterIterPcs := by
            dsimp only [L1, midBlk, tailBlk, feMacOuterIterPcs, aluBlockLeak, fetchPcsOfLeak]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            rfl
          rw [hhd]
          exact flatten_replicate_cons _ _] at hExAll
        have hDropStep : evalWords32 (aWs.drop i) % 2 ^ 32 = (aWs[i]'(by omega)).toNat ∧
            evalWords32 (aWs.drop i) / 2 ^ 32 = evalWords32 (aWs.drop (i + 1)) := by
          rw [evalWords32_drop_succ (by omega)]
          have hai := (aWs[i]'(by omega)).isLt
          omega
        refine ⟨coreF, shF, ksF, _, tFin, t8Fin, hExAll, hrelF, hlocF, hroF, hpcF,
          hdmF.trans (hdm5.trans (hdm4.trans (hdm3.trans (hdm2.trans hdm1)))),
          by
            rw [hF1, hrf5]
            rf_norm [tailBlk, h4_1, hrf3]
            rf_norm [midBlk, h2_1, h1_1],
          hF2, hF27, htFinL,
          by
            dsimp only [ciosLoop32N]
            rw [hDropStep.1, hDropStep.2, ← hCiosStep.1]
            exact hCiosF,
          hCiosLt, hf0F,
          fun f hf => by rw [hfoF f hf, hfif5, hfo_4 f hf, hfif3, hfo_2 f hf, hfif1]⟩

/-! ## 5. `.Lmn_sub` (`0x0cfa..0x0d1e`) & `.Lmn_sel` (`0x0d2a..0x0d44`) -/

private theorem fe_mac_sub_loop {outPtr : BitVec 32} {tWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (htL : tWs.length = 8) (hoAl : outPtr.toNat % 4 = 0) :
    ∀ (rem i : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (outCur : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → outCur.length = 8 →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0cfa →
      ks.data.regs.get .x6 = BitVec.ofNat 32 rem →
      ks.data.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * i) →
      ks.data.regs.get .x12 = 0x0edc#32 + BitVec.ofNat 32 (4 * i) →
      (ks.data.regs.get .x5).toNat ≤ 1 →
      (sh.fifos.get 0).entries = tWs.drop i →
      (sh.fifos.get 1).entries = tWs.take i →
      (evalWords32 (outCur.take i) + evalWords32 (phaseBNWords.take i) =
        evalWords32 (tWs.take i) + 2 ^ (32 * i) * (ks.data.regs.get .x5).toNat) →
      (ks.data.dmem =⋆ wordsAt outPtr outCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32) (ops : List BioIoOp)
        (diffWs : List (BitVec 32)),
        (∀ clks, clks.length = ((List.replicate rem feMacSubIterPcs).flatten).length →
          PhaseBExec core sh clks core' sh' ops (List.replicate rem feMacSubIterPcs).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0d1e ∧
        ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
        ks'.data.regs.get .x27 = ks.data.regs.get .x27 ∧
        (ks'.data.regs.get .x5).toNat ≤ 1 ∧
        diffWs.length = 8 ∧
        (evalWords32 diffWs + n256 = evalWords32 tWs + 2 ^ 256 * (ks'.data.regs.get .x5).toNat) ∧
        (ks'.data.dmem =⋆ wordsAt outPtr diffWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
        (sh'.fifos.get 0).entries = [] ∧
        (sh'.fifos.get 1).entries = tWs ∧
        (∀ f : FifoId, f ≠ 0 → f ≠ 1 → sh'.fifos.get f = sh.fifos.get f) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ h
    omega
  | succ m ih =>
    intro i core sh ks outCur _ hi hoL hrel hloc hro hpc h6 h10 h12 hb hf0 hf1 hInv hmem
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hnAlI : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    -- 1. `0x0cfa: c.mv x13, x16` (pop `tWs[i]` from FIFO 0)
    have hpop := fun clk => phaseB_step_add_fifoPop (off := 0x0cfa) (sz := 2)
      (rd := .x13) (rs1 := .x0) (fid := 0) (v := tWs[i]'(by omega)) (rest := tWs.drop (i + 1))
      clk hrel hro (corePc_of_rel_ofNat (by decide) hrel hpc)
      (by decide) (by decide) (by decide) (by decide) (by rw [hf0, List.drop_eq_getElem_cons (by
        omega)])
    obtain ⟨_, hrel1, hro1, hf0_1, hfo_1⟩ := hpop 0#30
    have hEx1 := phaseB_single_any (fun clk => (hpop clk).1)
    -- 2. `0x0cfc: c.mv x17, x13` (push `tWs[i]` to FIFO 1)
    have hks1pc : Int64.ofBitVec ((BitVec.ofNat 32 (0x0cfa + 2)).zeroExtend 64) =
      Int64.ofNat 0x0cfc := by decide
    have hf1_1 : ((sh.fifos.set 0 ((sh.fifos.get 0).pop.2)).get 1).entries.length < 8 := by
      rw [hfo_1 1 (by decide), hf1, List.length_take_of_le (by omega)]
      omega
    have hpush := fun clk => phaseB_step_cmv_fifoPush (off := 0x0cfc) (sz := 2) (fid := 1) (rs :=
      .x13)
      clk (rel_pc_cast hks1pc hrel1) hro1 (corePc_of_rel_ofNat (by
        decide) (rel_pc_cast hks1pc hrel1) rfl)
      (by decide) (by decide) (fifo_writable_of_lt hf1_1)
    obtain ⟨_, hrel2, hro2, hf1_2, hfo_2⟩ := hpush 0#30
    have hEx2 := phaseB_single_any (fun clk => (hpush clk).1)
    -- 3. Pure `0x0cfe..0x0d1e` (`lw N[i]`, `macSubA`, `sw`, `macSubB`, `bne`)
    have hks2pc : Int64.ofBitVec ((BitVec.ofNat 32 (0x0cfc + 2)).zeroExtend 64) =
      Int64.ofNat 0x0cfe := by decide
    let rfStart := ks.data.regs.set .x13 (ks.data.regs.get .x0 + tWs[i]'(by omega))
    let nVal := phaseBRodataWords[4 + i]'(by
      simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
      omega)
    let rfA := evalAluBlock 0x0d00 macSubA (rfStart.set .x15 nVal)
    let rfB := evalAluBlock 0x0d12 macSubB rfA
    have hnEq := phaseBRodata_n_mac i (by omega)
    have hsub := mac_sub_borrow_exact (tWs[i]'(by omega))
      (phaseBNWords[i]'(by
        simp [phaseBNWords]
        omega)) (ks.data.regs.get .x5) hb
    dsimp only at hsub
    have hwEq : rfA.get .x13 = tWs[i]'(by omega) - ks.data.regs.get .x5 -
        phaseBNWords[i]'(by
          simp [phaseBNWords]
          omega) := by
      rf_norm [rfA, rfStart, macSubA, nVal, BitVec.zero_add, hnEq]
    have hbEq : rfB.get .x5 =
        (if (tWs[i]'(by omega) - ks.data.regs.get .x5).ult (phaseBNWords[i]'(by
          simp [phaseBNWords]
          omega))
          then 1#32 else 0#32) +
        (if (tWs[i]'(by omega)).ult (ks.data.regs.get .x5) then 1#32 else 0#32) := by
      rf_norm [rfB, rfA, rfStart, macSubB, macSubA, nVal, BitVec.zero_add, hnEq]
    have h6dec : rfB.get .x6 = BitVec.ofNat 32 m := by
      rf_norm [rfB, rfA, rfStart, macSubB, macSubA, h6]
      exact bv32_add_neg1_eq (by omega) (by omega)
    have hInv' : evalWords32 ((outCur.set i (rfA.get .x13)).take (i + 1)) +
        evalWords32 (phaseBNWords.take (i + 1)) =
        evalWords32 (tWs.take (i + 1)) + 2 ^ (32 * (i + 1)) * (rfB.get .x5).toNat := by
      have htake : (outCur.set i (rfA.get .x13)).take i = outCur.take i := by
        apply List.ext_getElem (by simp)
        intro k hk _
        have hki : k < i := by
          simp only [List.length_take, List.length_set] at hk
          omega
        simp only [List.getElem_take, List.getElem_set_ne (by omega : i ≠ k)]
      rw [evalWords32_take_succ _ (by
        simp [hoL]
        omega), htake,
        List.getElem_set_self (by
          simp [hoL]
          omega),
        evalWords32_take_succ phaseBNWords (by
          simp [phaseBNWords]
          omega),
        evalWords32_take_succ tWs (by omega), hwEq, hbEq]
      have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have hmul := congrArg (2 ^ (32 * i) * ·) hsub.1
      rw [hpow]
      grind
    have hf1Next : (((sh.fifos.set 0 (sh.fifos.get 0).pop.2).set 1
        (((sh.fifos.set 0 (sh.fifos.get 0).pop.2).get 1).push (rfStart.get .x13))).get 1).entries =
        tWs.take (i + 1) := by
      rw [hf1_2, hfo_1 1 (by decide), hf1]
      have h13 : rfStart.get .x13 = tWs[i]'(by omega) := by rf_norm [rfStart, BitVec.zero_add]
      rw [h13, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    cases m with
    | zero =>
      let L3 := [.fetch 0x0cfe#32 2, .load (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) .W32] ++
        aluBlockLeak 0x0d00 macSubA ++ [.fetch 0x0d10#32 2,
          .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak 0x0d12 macSubB ++ [.fetch 0x0d1a#32 4, .branch false]
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0d1e ∧
            (st.ms.data.regs = rfB ∧
             (st.ms.data.dmem =⋆ wordsAt outPtr (outCur.set i (rfA.get .x13)) ⋆
               wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L3)
          ⟨{ data := { ks.data with regs := rfStart }, pc := Int64.ofNat 0x0cfe }, []⟩ := by
        refine pure_step_lw (sz := 2) (rd := .x15) (rs1 := .x12) (imm := 0)
          (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := wordsAt outPtr outCur ⋆ R) (i :=
            4 + i)
          (by decide) hro2 (by decide) (by decide)
          (by
            rf_norm [rfStart, h12, h0i, BitVec.add_zero]
            exact rodata_n_addr_mac i)
          (by
            simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
            omega) (by decide) hnAlI
          (fperm% hmem) ?_
        refine aluBlockPure_bindM (block := macSubA) (by exact hro2) (by decide)
          (P := fun rf => rf = rfA) rfl fun rfA' hrfA' => ?_
        rw [show blockBytes macSubA = 16 by decide]
        refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 0)
          (base := outPtr) (ws := outCur) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
          (by decide) (by decide) (by decide)
          (by
            rw [hrfA']
            rf_norm [rfA, macSubA, rfStart, h10, h0i, BitVec.add_zero])
          (by omega) (by omega) hoAlI (fperm% hmem) fun dm3 hdm3 =>
          ⟨⟨wordsAt outPtr (outCur.set i _) ⋆ R, fperm% hdm3⟩, ?_⟩
        rw [hrfA'] at hdm3
        have hro3 : RodataInv dm3 :=
          ⟨wordsAt outPtr (outCur.set i (rfA.get .x13)) ⋆ R, fperm% hdm3⟩
        refine aluBlockPure_bindM (block := macSubB) (by exact hro3) (by decide)
          (P := fun rf => rf = rfB) (by rw [hrfA']) fun rfB' hrfB' => ?_
        rw [show blockBytes macSubB = 8 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-32)))
          (taken := false) (tgt := 0x0cfa) (by decide) (by exact hro3) (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, (by
            rw [hrfB', h6dec, rf_get_x0]
            decide)⟩)⟩
          (fun h => absurd h (by decide))
          (.done _ ⟨rfl, ⟨hrfB', fperm% hdm3⟩, (by
            dsimp only [L3]
            simp [List.append_assoc])⟩)
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hrf3, hdm3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks2pc hrel2) hloc hro2 hev3
      dsimp only at hrf3 hdm3
      have hExAll := phaseB_seq (phaseB_seq hEx1 hEx2) hEx3
      rw [show ([0x0cfa#32] ++ [0x0cfc#32]) ++ fetchPcsOfLeak L3 =
          (List.replicate 1 feMacSubIterPcs).flatten from by
        dsimp only [L3, macSubA, macSubB, feMacSubIterPcs, aluBlockLeak, fetchPcsOfLeak]
        rfl] at hExAll
      rw [show i + 1 = 8 by omega, List.take_of_length_le (by simp [hoL]),
        List.take_of_length_le (by decide : phaseBNWords.length ≤ 8),
        List.take_of_length_le (by omega : tWs.length ≤ 8), phaseBNWords_eval_mac] at hInv'
      refine ⟨core3, sh3, ks3, _, outCur.set i (rfA.get .x13), hExAll, hrel3, hloc3, hro3, hpc3,
        by
          rw [hrf3]
          rf_norm [rfB, rfA, rfStart, macSubB, macSubA],
        by
          rw [hrf3]
          rf_norm [rfB, rfA, rfStart, macSubB, macSubA],
        by
          rw [hrf3, hbEq]
          exact hsub.2,
        by simp [hoL],
        by
          rw [hrf3]
          exact hInv', hdm3,
        by rw [hfif3, hfo_2 0 (by decide), hf0_1, show i + 1 = 8 by omega,
          List.drop_of_length_le (by omega)],
        by rw [hfif3, hf1Next, show i + 1 = 8 by omega, List.take_of_length_le (by omega)],
        fun f hf0' hf1' => by rw [hfif3, hfo_2 f hf1', hfo_1 f hf0']⟩
    | succ m' =>
      let L3 := [.fetch 0x0cfe#32 2, .load (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) .W32] ++
        aluBlockLeak 0x0d00 macSubA ++ [.fetch 0x0d10#32 2,
          .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak 0x0d12 macSubB ++ [.fetch 0x0d1a#32 4, .branch true]
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0cfa ∧
            (st.ms.data.regs = rfB ∧
             (st.ms.data.dmem =⋆ wordsAt outPtr (outCur.set i (rfA.get .x13)) ⋆
               wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L3)
          ⟨{ data := { ks.data with regs := rfStart }, pc := Int64.ofNat 0x0cfe }, []⟩ := by
        refine pure_step_lw (sz := 2) (rd := .x15) (rs1 := .x12) (imm := 0)
          (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := wordsAt outPtr outCur ⋆ R) (i :=
            4 + i)
          (by decide) hro2 (by decide) (by decide)
          (by
            rf_norm [rfStart, h12, h0i, BitVec.add_zero]
            exact rodata_n_addr_mac i)
          (by
            simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
            omega) (by decide) hnAlI
          (fperm% hmem) ?_
        refine aluBlockPure_bindM (block := macSubA) (by exact hro2) (by decide)
          (P := fun rf => rf = rfA) rfl fun rfA' hrfA' => ?_
        rw [show blockBytes macSubA = 16 by decide]
        refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 0)
          (base := outPtr) (ws := outCur) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
          (by decide) (by decide) (by decide)
          (by
            rw [hrfA']
            rf_norm [rfA, macSubA, rfStart, h10, h0i, BitVec.add_zero])
          (by omega) (by omega) hoAlI (fperm% hmem) fun dm3 hdm3 =>
          ⟨⟨wordsAt outPtr (outCur.set i _) ⋆ R, fperm% hdm3⟩, ?_⟩
        rw [hrfA'] at hdm3
        have hro3 : RodataInv dm3 :=
          ⟨wordsAt outPtr (outCur.set i (rfA.get .x13)) ⋆ R, fperm% hdm3⟩
        refine aluBlockPure_bindM (block := macSubB) (by exact hro3) (by decide)
          (P := fun rf => rf = rfB) (by rw [hrfA']) fun rfB' hrfB' => ?_
        rw [show blockBytes macSubB = 8 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-32)))
          (taken := true) (tgt := 0x0cfa) (by decide) (by exact hro3) (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [hrfB', h6dec, rf_get_x0]
            exact (bv32_bne_dec_8 (m := m' + 1) (by omega)).symm⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩)
          (.done _ ⟨rfl, ⟨hrfB', fperm% hdm3⟩, (by
            dsimp only [L3]
            simp [List.append_assoc])⟩)
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hrf3, hdm3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks2pc hrel2) hloc hro2 hev3
      dsimp only at hrf3 hdm3
      obtain ⟨coreF, shF, ksF, opsF, diffWs, hExF, hrelF, hlocF, hroF, hpcF, hF2, hF27, hFb,
        hdL, hDiffEq, hdmF, hf0F, hf1F, hfoF⟩ :=
        ih (i + 1) core3 sh3 ks3 (outCur.set i (rfA.get .x13)) (by omega) (by omega) (by simp [hoL])
          hrel3 hloc3 hro3 hpc3 (by
            rw [hrf3]
            exact h6dec)
          (by
            rw [hrf3]
            rf_norm [rfB, rfA, rfStart, macSubB, macSubA, h10]
            exact bv32_addr_step4_mac outPtr i)
          (by
            rw [hrf3]
            rf_norm [rfB, rfA, rfStart, macSubB, macSubA, h12]
            exact bv32_addr_step4_mac 0x0edc#32 i)
          (by
            rw [hrf3, hbEq]
            exact hsub.2)
          (by rw [hfif3, hfo_2 0 (by decide), hf0_1]) (by
            rw [hfif3]
            exact hf1Next)
          (by
            rw [hrf3]
            exact hInv') hdm3
      have hExAll := phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) hEx3) hExF
      rw [show (([0x0cfa#32] ++ [0x0cfc#32]) ++ fetchPcsOfLeak L3) ++
          (List.replicate (m' + 1) feMacSubIterPcs).flatten =
          (List.replicate (m' + 1 + 1) feMacSubIterPcs).flatten from by
        have hhd : ([0x0cfa#32] ++ [0x0cfc#32]) ++ fetchPcsOfLeak L3 = feMacSubIterPcs := by
          dsimp only [L3, macSubA, macSubB, feMacSubIterPcs, aluBlockLeak, fetchPcsOfLeak]
          rfl
        rw [hhd]
        exact flatten_replicate_cons _ _] at hExAll
      refine ⟨coreF, shF, ksF, _, diffWs, hExAll, hrelF, hlocF, hroF, hpcF,
        by
          rw [hF2, hrf3]
          rf_norm [rfB, rfA, rfStart, macSubB, macSubA],
        by
          rw [hF27, hrf3]
          rf_norm [rfB, rfA, rfStart, macSubB, macSubA],
        hFb, hdL, hDiffEq, hdmF, hf0F, hf1F,
        fun f hf0' hf1' => by rw [hfoF f hf0' hf1', hfif3, hfo_2 f hf1', hfo_1 f hf0']⟩

private theorem fe_mac_sel_loop {outPtr mask : BitVec 32} {diffOrig tWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdL : diffOrig.length = 8) (htL : tWs.length = 8) (hoAl : outPtr.toNat % 4 = 0) :
    ∀ (rem i : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (outCur : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → (hoL : outCur.length = 8) →
      (∀ k (hk : k < 8), k < i → outCur[k]'(by omega) =
        if mask = 0#32 then diffOrig[k]'(by omega) else tWs[k]'(by omega)) →
      (∀ k (hk : k < 8), i ≤ k → outCur[k]'(by omega) = diffOrig[k]'(by omega)) →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0d2a →
      ks.data.regs.get .x5 = mask →
      ks.data.regs.get .x6 = BitVec.ofNat 32 rem →
      ks.data.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * i) →
      (sh.fifos.get 1).entries = tWs.drop i →
      (ks.data.dmem =⋆ wordsAt outPtr outCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32) (ops : List BioIoOp),
        (∀ clks, clks.length = ((List.replicate rem feMacSelIterPcs).flatten).length →
          PhaseBExec core sh clks core' sh' ops (List.replicate rem feMacSelIterPcs).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0d44 ∧
        ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
        (ks'.data.dmem =⋆ wordsAt outPtr (if mask = 0#32 then diffOrig else tWs) ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
        (sh'.fifos.get 1).entries = [] ∧
        (∀ f : FifoId, f ≠ 1 → sh'.fifos.get f = sh.fifos.get f) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ h
    omega
  | succ m ih =>
    intro i core sh ks outCur _ hi hoL hpre hsuf hrel hloc hro hpc h5 h6 h10 hf1 hmem
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hoAlI : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    -- 1. `0x0d2a: lw x13, 0(x10)`
    have hev1 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0d2c ∧
          (st.ms.data.dmem = ks.data.dmem ∧
           st.ms.data.regs = ks.data.regs.set .x13 (outCur[i]'(by omega))) ∧
          st.leak = [.fetch 0x0d2a#32 2, .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32])
        ⟨{ data := ks.data, pc := Int64.ofNat 0x0d2a }, []⟩ := by
      refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := 0)
        (base := outPtr) (ws := outCur) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
        (by decide) hro (by decide) (by decide) (by rw [h10, h0i, BitVec.add_zero])
        (by omega) (by omega) hoAlI (fperm% hmem) (.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩)
    rw [ms_eta hpc] at hev1
    obtain ⟨core1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1, ⟨hdm1, hrf1⟩, hfif1, _, _⟩ :=
      phaseB_pure_lift hrel hloc hro hev1
    dsimp only at hdm1 hrf1
    -- 2. `0x0d2c: c.mv x15, x17` (pop `tWs[i]` from FIFO 1)
    have hpop := fun clk => phaseB_step_add_fifoPop (off := 0x0d2c) (sz := 2)
      (rd := .x15) (rs1 := .x0) (fid := 1) (v := tWs[i]'(by omega)) (rest := tWs.drop (i + 1))
      clk hrel1 hro1 (corePc_of_rel_ofNat (by decide) hrel1 hpc1)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hfif1, hf1, List.drop_eq_getElem_cons (by omega)])
    obtain ⟨_, hrel2, hro2, hf1_2, hfo_2⟩ := hpop 0#30
    have hEx2 := phaseB_single_any (fun clk => (hpop clk).1)
    -- 3. Pure `0x0d2e..0x0d44` (`macSelA`, `sw`, `macSelB`, `bne`)
    have hks2pc : Int64.ofBitVec ((BitVec.ofNat 32 (0x0d2c + 2)).zeroExtend 64) =
      Int64.ofNat 0x0d2e := by decide
    let rfPop := ks1.data.regs.set .x15 (ks1.data.regs.get .x0 + tWs[i]'(by omega))
    let rfA := evalAluBlock 0x0d2e macSelA rfPop
    let rfB := evalAluBlock 0x0d3c macSelB rfA
    have hwEq : rfA.get .x13 = if mask = 0#32 then diffOrig[i]'(by omega) else tWs[i]'(by
      omega) := by
      rf_norm [rfA, rfPop, macSelA, hrf1]
      rw [BitVec.zero_add, h5, hsuf i (by omega) (Nat.le_refl i)]
      exact mac_mux_mask _ _ mask hmask
    have h6dec : rfB.get .x6 = BitVec.ofNat 32 m := by
      rf_norm [rfB, rfA, rfPop, macSelB, macSelA, hrf1]
      rw [h6]
      exact bv32_add_neg1_eq (by omega) (by omega)
    cases m with
    | zero =>
      let L3 := aluBlockLeak 0x0d2e macSelA ++
        [.fetch 0x0d3a#32 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak 0x0d3c macSelB ++ [.fetch 0x0d40#32 4, .branch false]
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0d44 ∧
            (st.ms.data.regs = rfB ∧
             (st.ms.data.dmem =⋆ wordsAt outPtr (outCur.set i (rfA.get .x13)) ⋆
               wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L3)
          ⟨{ data := { ks1.data with regs := rfPop }, pc := Int64.ofNat 0x0d2e }, []⟩ := by
        refine aluBlockPure_bindM (block := macSelA) (by exact hro2) (by decide)
          (P := fun rf => rf = rfA) rfl fun rfA' hrfA' => ?_
        rw [show blockBytes macSelA = 12 by decide]
        refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 0)
          (base := outPtr) (ws := outCur) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
          (by decide) (by decide) (by decide)
          (by
            rw [hrfA']
            rf_norm [rfA, macSelA, rfPop, hrf1]
            rf_norm [h10, h0i, BitVec.add_zero])
          (by omega) (by omega) hoAlI (by
            rw [hdm1]
            fperm hmem)
          fun dm3 hdm3 => ⟨⟨wordsAt outPtr (outCur.set i _) ⋆ R, fperm% hdm3⟩, ?_⟩
        rw [hrfA'] at hdm3
        have hro3 : RodataInv dm3 :=
          ⟨wordsAt outPtr (outCur.set i (rfA.get .x13)) ⋆ R, fperm% hdm3⟩
        refine aluBlockPure_bindM (block := macSelB) (by exact hro3) (by decide)
          (P := fun rf => rf = rfB) (by rw [hrfA']) fun rfB' hrfB' => ?_
        rw [show blockBytes macSelB = 4 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-22)))
          (taken := false) (tgt := 0x0d2a) (by decide) (by exact hro3) (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, (by
            rw [hrfB', h6dec, rf_get_x0]
            decide)⟩)⟩
          (fun h => absurd h (by decide))
          (.done _ ⟨rfl, ⟨hrfB', fperm% hdm3⟩, (by
            dsimp only [L3]
            simp [List.append_assoc])⟩)
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hrf3, hdm3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks2pc hrel2) hloc1 hro2 hev3
      dsimp only at hrf3 hdm3
      have hExAll := phaseB_seq (phaseB_seq hEx1 hEx2) hEx3
      rw [show (fetchPcsOfLeak [.fetch 0x0d2a#32 2, .load (outPtr + BitVec.ofNat 32
        (4 * i)) .W32] ++
          [0x0d2c#32]) ++ fetchPcsOfLeak L3 = (List.replicate 1 feMacSelIterPcs).flatten from by
        dsimp only [L3, macSelA, macSelB, feMacSelIterPcs, aluBlockLeak, fetchPcsOfLeak]
        rfl] at hExAll
      have houtEq : outCur.set i (rfA.get .x13) = if mask = 0#32 then diffOrig else tWs := by
        apply List.ext_getElem (by split <;> simp [hoL, hdL, htL])
        intro k hk1 hk2
        by_cases hki : k = i
        · subst hki
          rw [List.getElem_set_self (by omega), hwEq]
          split <;> rfl
        · rw [List.getElem_set_ne (by omega)]
          have hlt : k < i := by
            simp [hoL] at hk1
            omega
          rw [hpre k (by
            simp [hoL] at hk1
            omega) hlt]
          split <;> rfl
      rw [houtEq] at hdm3
      refine ⟨core3, sh3, ks3, _, hExAll, hrel3, hloc3, hro3, hpc3,
        by
          rw [hrf3]
          rf_norm [rfB, rfA, rfPop, macSelB, macSelA, hrf1],
        hdm3, by rw [hfif3, hf1_2, show i + 1 = 8 by omega, List.drop_of_length_le (by omega)],
        fun f hf => by rw [hfif3, hfo_2 f hf, hfif1]⟩
    | succ m' =>
      let L3 := aluBlockLeak 0x0d2e macSelA ++
        [.fetch 0x0d3a#32 2, .store (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak 0x0d3c macSelB ++ [.fetch 0x0d40#32 4, .branch true]
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0d2a ∧
            (st.ms.data.regs = rfB ∧
             (st.ms.data.dmem =⋆ wordsAt outPtr (outCur.set i (rfA.get .x13)) ⋆
               wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L3)
          ⟨{ data := { ks1.data with regs := rfPop }, pc := Int64.ofNat 0x0d2e }, []⟩ := by
        refine aluBlockPure_bindM (block := macSelA) (by exact hro2) (by decide)
          (P := fun rf => rf = rfA) rfl fun rfA' hrfA' => ?_
        rw [show blockBytes macSelA = 12 by decide]
        refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 0)
          (base := outPtr) (ws := outCur) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
          (by decide) (by decide) (by decide)
          (by
            rw [hrfA']
            rf_norm [rfA, macSelA, rfPop, hrf1]
            rf_norm [h10, h0i, BitVec.add_zero])
          (by omega) (by omega) hoAlI (by
            rw [hdm1]
            fperm hmem)
          fun dm3 hdm3 => ⟨⟨wordsAt outPtr (outCur.set i _) ⋆ R, fperm% hdm3⟩, ?_⟩
        rw [hrfA'] at hdm3
        have hro3 : RodataInv dm3 :=
          ⟨wordsAt outPtr (outCur.set i (rfA.get .x13)) ⋆ R, fperm% hdm3⟩
        refine aluBlockPure_bindM (block := macSelB) (by exact hro3) (by decide)
          (P := fun rf => rf = rfB) (by rw [hrfA']) fun rfB' hrfB' => ?_
        rw [show blockBytes macSelB = 4 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-22)))
          (taken := true) (tgt := 0x0d2a) (by decide) (by exact hro3) (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [hrfB', h6dec, rf_get_x0]
            exact (bv32_bne_dec_8 (m := m' + 1) (by omega)).symm⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩)
          (.done _ ⟨rfl, ⟨hrfB', fperm% hdm3⟩, (by
            dsimp only [L3]
            simp [List.append_assoc])⟩)
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hrf3, hdm3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks2pc hrel2) hloc1 hro2 hev3
      dsimp only at hrf3 hdm3
      obtain ⟨coreF, shF, ksF, opsF, hExF, hrelF, hlocF, hroF, hpcF, hF2, hdmF, hf1F, hfoF⟩ :=
        ih (i + 1) core3 sh3 ks3 (outCur.set i (rfA.get .x13)) (by omega) (by omega) (by simp [hoL])
          (fun k hk hlt => by
            by_cases hki : k = i
            · subst hki
              rw [List.getElem_set_self (by
                simp [hoL]
                omega)]
              exact hwEq
            · rw [List.getElem_set_ne (by omega)]
              exact hpre k hk (by omega))
          (fun k hk hge => (by
            rw [List.getElem_set_ne (by omega : i ≠ k)]
            exact hsuf k hk (by omega)))
          hrel3 hloc3 hro3 hpc3
          (by
            rw [hrf3]
            rf_norm [rfB, rfA, rfPop, macSelB, macSelA, hrf1]
            rf_norm [h5])
          (by
            rw [hrf3]
            exact h6dec)
          (by
            rw [hrf3]
            rf_norm [rfB, rfA, rfPop, macSelB, macSelA, hrf1]
            rf_norm [h10]
            exact bv32_addr_step4_mac outPtr i)
          (by rw [hfif3, hf1_2]) hdm3
      have hExAll := phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) hEx3) hExF
      rw [show ((fetchPcsOfLeak [.fetch 0x0d2a#32 2, .load (outPtr + BitVec.ofNat 32
        (4 * i)) .W32] ++
          [0x0d2c#32]) ++ fetchPcsOfLeak L3) ++
          (List.replicate (m' + 1) feMacSelIterPcs).flatten =
          (List.replicate (m' + 1 + 1) feMacSelIterPcs).flatten from by
        have hhd : (fetchPcsOfLeak [.fetch 0x0d2a#32 2,
          .load (outPtr + BitVec.ofNat 32 (4 * i)) .W32] ++
            [0x0d2c#32]) ++ fetchPcsOfLeak L3 = feMacSelIterPcs := by
          dsimp only [L3, macSelA, macSelB, feMacSelIterPcs, aluBlockLeak, fetchPcsOfLeak]
          rfl
        rw [hhd]
        exact flatten_replicate_cons _ _] at hExAll
      refine ⟨coreF, shF, ksF, _, hExAll, hrelF, hlocF, hroF, hpcF,
        by
          rw [hF2, hrf3]
          rf_norm [rfB, rfA, rfPop, macSelB, macSelA, hrf1],
        hdmF, hf1F, fun f hf => by rw [hfoF f hf, hfif3, hfo_2 f hf, hfif1]⟩

/-! ## 6. Top-Level `fe_mac_mod_n_spec` (`0x0c7c..0x0d4c`) -/

private theorem fe_mac_prologue_exec {hasC : Bool}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {sp0 aPtr bPtr cPtr retPc : BitVec 32} {stk4 aWs bWs cWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hstkL : stk4.length = 4) (hspAl : sp0.toNat % 4 = 0)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat 0x0c7c)
    (h1 : ks.data.regs.get .x1 = retPc) (h2 : ks.data.regs.get .x2 = sp0)
    (h10 : ks.data.regs.get .x10 = bPtr) (h11 : ks.data.regs.get .x11 = aPtr)
    (h12 : ks.data.regs.get .x12 = bPtr)
    (h13 : ks.data.regs.get .x13 = if hasC then cPtr else 0#32)
    (hmem : ks.data.dmem =⋆ wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
      (if hasC then wordsAt cPtr cWs else emp) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    let stk1 := ((stk4.set 0 bPtr).set 1 bPtr).set 2 retPc
    ∃ (core0 : BioCoreState) (sh0 : BioSharedState) (ks0 : MachineState 32),
      (∀ clks, clks.length = ([0x0c7c#32, 0x0c7e#32, 0x0c80#32, 0x0c82#32, 0x0c84#32]).length →
        PhaseBExec core sh clks core0 sh0 []
          [0x0c7c#32, 0x0c7e#32, 0x0c80#32, 0x0c82#32, 0x0c84#32]) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core0 sh0 ks0 ∧
      BioLocalSramDom ks0.data.dmem ∧ RodataInv ks0.data.dmem ∧
      ks0.pc = Int64.ofNat 0x0c86 ∧
      ks0.data.regs.get .x1 = retPc ∧ ks0.data.regs.get .x2 = sp0 - 16#32 ∧
      ks0.data.regs.get .x6 = 8#32 ∧ ks0.data.regs.get .x11 = aPtr ∧
      ks0.data.regs.get .x13 = (if hasC then cPtr else 0#32) ∧
      (ks0.data.dmem =⋆ wordsAt (sp0 - 16#32) stk1 ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
        (if hasC then wordsAt cPtr cWs else emp) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
      sh0.fifos = sh.fifos := by
  intro stk1
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8i : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hsp16 : sp0 + (-16 : Int64).toBitVec.setWidth 32 = sp0 - 16#32 := by wnf_omega
  have hspAl0 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod (by wnf_omega)
  have hspAl4 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 1)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hspAl8 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 2)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  let L0 : LeakTrace 32 :=
    [.fetch 0x0c7c#32 2,
     .fetch 0x0c7e#32 2, .store (sp0 - 16#32 + BitVec.ofNat 32 (4 * 0)) .W32,
     .fetch 0x0c80#32 2, .store (sp0 - 16#32 + BitVec.ofNat 32 (4 * 1)) .W32,
     .fetch 0x0c82#32 2, .store (sp0 - 16#32 + BitVec.ofNat 32 (4 * 2)) .W32,
     .fetch 0x0c84#32 2]
  let Rrest : Mem 32 → Prop := wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
    (if hasC then wordsAt cPtr cWs else emp) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R
  have hev0 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0c86 ∧
        (st.ms.data.regs.get .x1 = retPc ∧ st.ms.data.regs.get .x2 = sp0 - 16#32 ∧
         st.ms.data.regs.get .x6 = 8#32 ∧ st.ms.data.regs.get .x11 = aPtr ∧
         st.ms.data.regs.get .x13 = (if hasC then cPtr else 0#32) ∧
         (st.ms.data.dmem =⋆ wordsAt (sp0 - 16#32) stk1 ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
           (if hasC then wordsAt cPtr cWs else emp) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = L0)
      ⟨{ data := ks.data, pc := Int64.ofNat 0x0c7c }, []⟩ := by
    refine aluBlockPure_bindM (block := [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)]) hro (by decide)
      (P := fun rf => rf.get .x2 = sp0 - 16#32 ∧ rf.get .x10 = bPtr ∧ rf.get .x12 = bPtr ∧
        rf.get .x1 = retPc ∧ rf.get .x11 = aPtr ∧
        rf.get .x13 = (if hasC then cPtr else 0#32))
      ⟨by rf_norm [h2, hsp16], by rf_norm [h10], by rf_norm [h12],
       by rf_norm [h1], by rf_norm [h11], by rf_norm [h13]⟩
      fun rf1 ⟨hr2, hr10, hr12, hr1, hr11, hr13⟩ => ?_
    rw [show blockBytes [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] = 2 by decide]
    refine pure_step_sw (sz := 2) (rs2 := .x10) (rs1 := .x2) (imm := 0)
      (base := sp0 - 16#32) (ws := stk4) (R := Rrest) (i := 0)
      (by decide) (by decide) (by decide) (by rw [hr2, h0i]) (by omega) (by omega) hspAl0
      (by
        dsimp only [Rrest]
        fperm hmem) fun dm1 hdm1 =>
      ⟨⟨wordsAt (sp0 - 16#32) (stk4.set 0 _) ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
        (if hasC then wordsAt cPtr cWs else emp) ⋆ R,
        by
          dsimp only [Rrest] at hdm1
          fperm hdm1⟩, ?_⟩
    rw [hr10] at hdm1
    refine pure_step_sw (sz := 2) (rs2 := .x12) (rs1 := .x2) (imm := 4)
      (base := sp0 - 16#32) (ws := stk4.set 0 bPtr) (R := Rrest) (i := 1)
      (by decide) (by decide) (by decide) (by rw [hr2, h4i]) (by simp [hstkL]) (by simp [hstkL])
      hspAl4 hdm1 fun dm2 hdm2 =>
      ⟨⟨wordsAt (sp0 - 16#32) _ ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
        (if hasC then wordsAt cPtr cWs else emp) ⋆ R,
        by
          dsimp only [Rrest] at hdm2
          fperm hdm2⟩, ?_⟩
    rw [hr12] at hdm2
    refine pure_step_sw (sz := 2) (rs2 := .x1) (rs1 := .x2) (imm := 8)
      (base := sp0 - 16#32) (ws := (stk4.set 0 bPtr).set 1 bPtr) (R := Rrest) (i := 2)
      (by decide) (by decide) (by decide) (by rw [hr2, h8i]) (by simp [hstkL]) (by simp [hstkL])
      hspAl8 hdm2 fun dm3 hdm3 =>
      ⟨⟨wordsAt (sp0 - 16#32) _ ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
        (if hasC then wordsAt cPtr cWs else emp) ⋆ R,
        by
          dsimp only [Rrest] at hdm3
          fperm hdm3⟩, ?_⟩
    rw [hr1] at hdm3
    have hro3 : RodataInv dm3 := ⟨wordsAt (sp0 - 16#32) stk1 ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
      (if hasC then wordsAt cPtr cWs else emp) ⋆ R,
      by
        dsimp only [Rrest, stk1] at hdm3 ⊢
        fperm hdm3⟩
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)]) hro3 (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)] = 2 by decide]
    refine .done _ ⟨rfl, ⟨by rf_norm [hr1], by rf_norm [hr2], (by
      rf_norm
      decide),
      by rf_norm [hr11], by rf_norm [hr13],
      by
        dsimp only [Rrest, stk1] at hdm3 ⊢
        fperm hdm3⟩,
      by
        dsimp only [L0]
        simp [aluBlockLeak]⟩
  rw [ms_eta hpc] at hev0
  obtain ⟨core0, sh0, ks0, hEx0, hrel0, hloc0, hro0, hpc0,
    ⟨h0_1, h0_2, h0_6, h0_11, h0_13, hdm0⟩, hfif0, _, _⟩ :=
    phaseB_pure_lift hrel hloc hro hev0
  exact ⟨core0, sh0, ks0, hEx0, hrel0, hloc0, hro0, hpc0, h0_1, h0_2, h0_6, h0_11, h0_13, hdm0,
    hfif0⟩

private theorem fe_mac_epilogue_exec {hasC : Bool}
    {core7 : BioCoreState} {sh7 : BioSharedState} {ks7 : MachineState 32}
    {sp0 aPtr bPtr cPtr retPc : BitVec 32} {stk4 aWs outFin cWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hstkL : stk4.length = 4) (hspAl : sp0.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (hrel7 : BioKrakenRelScratch 0 phaseBTextImg 0#32 core7 sh7 ks7)
    (hloc7 : BioLocalSramDom ks7.data.dmem) (hro7 : RodataInv ks7.data.dmem)
    (hpc7 : ks7.pc = Int64.ofNat 0x0d44)
    (h7_2 : ks7.data.regs.get .x2 = sp0 - 16#32)
    (hdm7 : ks7.data.dmem =⋆ wordsAt (sp0 - 16#32) (((stk4.set 0 bPtr).set 1 bPtr).set 2 retPc) ⋆
      wordsAt aPtr aWs ⋆ wordsAt bPtr outFin ⋆ (if hasC then wordsAt cPtr cWs else emp) ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    ∃ (core8 : BioCoreState) (sh8 : BioSharedState) (ks8 : MachineState 32),
      (∀ clks, clks.length = ([0x0d44#32, 0x0d46#32, 0x0d48#32, 0x0d4a#32]).length →
        PhaseBExec core7 sh7 clks core8 sh8 []
          [0x0d44#32, 0x0d46#32, 0x0d48#32, 0x0d4a#32]) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core8 sh8 ks8 ∧
      BioLocalSramDom ks8.data.dmem ∧ RodataInv ks8.data.dmem ∧
      ks8.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
      ks8.data.dmem = ks7.data.dmem ∧
      ks8.data.regs.get .x1 = retPc ∧ ks8.data.regs.get .x2 = sp0 ∧
      sh8.fifos = sh7.fifos := by
  let stk1 := ((stk4.set 0 bPtr).set 1 bPtr).set 2 retPc
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h8i : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hspAl0 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod (by wnf_omega)
  have hspAl8 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 2)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hspEnd : sp0 - 16#32 + (16 : Int64).toBitVec.setWidth 32 = sp0 := by wnf_omega
  let L8 : LeakTrace 32 :=
    [.fetch 0x0d44#32 2, .load (sp0 - 16#32 + BitVec.ofNat 32 (4 * 0)) .W32,
     .fetch 0x0d46#32 2, .load (sp0 - 16#32 + BitVec.ofNat 32 (4 * 2)) .W32,
     .fetch 0x0d48#32 2, .fetch 0x0d4a#32 2, .jalr retPc]
  have hev8 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
        (st.ms.data.dmem = ks7.data.dmem ∧
         st.ms.data.regs.get .x1 = retPc ∧ st.ms.data.regs.get .x2 = sp0) ∧
        st.leak = L8)
      ⟨{ data := ks7.data, pc := Int64.ofNat 0x0d44 }, []⟩ := by
    refine pure_step_lw (sz := 2) (rd := .x10) (rs1 := .x2) (imm := 0)
      (base := sp0 - 16#32) (ws := stk1)
      (R := wordsAt aPtr aWs ⋆ wordsAt bPtr outFin ⋆ (if hasC then wordsAt cPtr cWs else emp) ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 0) (by decide) hro7 (by decide) (by decide) (by rw [h7_2, h0i])
      (by simp [stk1, hstkL]) (by simp [stk1, hstkL]) hspAl0 (fperm% hdm7) ?_
    refine pure_step_lw (sz := 2) (rd := .x1) (rs1 := .x2) (imm := 8)
      (base := sp0 - 16#32) (ws := stk1)
      (R := wordsAt aPtr aWs ⋆ wordsAt bPtr outFin ⋆ (if hasC then wordsAt cPtr cWs else emp) ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 2) (by decide) hro7 (by decide) (by decide) (by rf_norm [h7_2, h8i])
      (by simp [stk1, hstkL]) (by simp [stk1, hstkL]) hspAl8 (fperm% hdm7) ?_
    refine aluBlockPure_bindM (block := [(2, ⟨.ADDI .x2 .x2 (.int64 16)⟩)]) hro7 (by decide)
      (P := fun rf => rf.get .x1 = retPc ∧ rf.get .x2 = sp0)
      ⟨(by
        rf_norm
        simp [stk1]), by
          rf_norm [h7_2]
          exact hspEnd⟩
      fun rf8 ⟨hr1, hr2⟩ => ?_
    rw [show blockBytes [(2, ⟨.ADDI .x2 .x2 (.int64 16)⟩)] = 2 by decide]
    refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) (by exact hro7) (by decide) (by decide)
      hr1 hev (.done _ ⟨rfl, ⟨rfl, hr1, hr2⟩, (by
        dsimp only [L8]
        simp [aluBlockLeak])⟩)
  rw [ms_eta hpc7] at hev8
  obtain ⟨core8, sh8, ks8, hEx8, hrel8, hloc8, hro8, hpc8, ⟨hdm8, h8_1, h8_2⟩, hfif8, _, _⟩ :=
    phaseB_pure_lift hrel7 hloc7 hro7 hev8
  exact ⟨core8, sh8, ks8, hEx8, hrel8, hloc8, hro8, hpc8, hdm8, h8_1, h8_2, hfif8⟩

/-- Exact CT machine-code spec for `fe_mac_mod_n` (`0x0c7c..0x0d4c`) with in-place `outPtr = bPtr`:
computes `bWs' := feMacModN (evalWords32 aWs) (evalWords32 bWs) (if hasC then evalWords32 cWs else
0)`
in `[0, n256)`, leaving FIFOs 0 & 1 empty and FIFOs 2 & 3 untouched, with secret-independent
PC trace `feMacModNPcs hasC`. -/
theorem fe_mac_mod_n_spec {hasC : Bool}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {sp0 aPtr bPtr cPtr retPc : BitVec 32} {stk4 aWs bWs cWs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hstkL : stk4.length = 4) (haL : aWs.length = 8) (hbL : bWs.length = 8) (hcL : cWs.length = 8)
    (hspAl : sp0.toNat % 4 = 0) (haAl : aPtr.toNat % 4 = 0) (hbAl : bPtr.toNat % 4 = 0)
    (hev : retPc.toNat % 2 = 0)
    (hcCond : hasC = true → cPtr.toNat % 4 = 0 ∧ cPtr.toNat + 32 ≤ 2 ^ 32 ∧ cPtr ≠ 0#32)
    (hbLt : evalWords32 bWs < n256)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat 0x0c7c)
    (h1 : ks.data.regs.get .x1 = retPc) (h2 : ks.data.regs.get .x2 = sp0)
    (h10 : ks.data.regs.get .x10 = bPtr) (h11 : ks.data.regs.get .x11 = aPtr)
    (h12 : ks.data.regs.get .x12 = bPtr) (h13 : ks.data.regs.get .x13 = if hasC then cPtr else 0#32)
    (hf0 : (sh.fifos.get 0).entries = []) (hf1 : (sh.fifos.get 1).entries = [])
    (hmem : ks.data.dmem =⋆ wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆
      (if hasC then wordsAt cPtr cWs else emp) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (ops : List BioIoOp) (outFin stk4' : List (BitVec 32)),
      (∀ clks, clks.length = (feMacModNPcs hasC).length →
        PhaseBExec core sh clks core' sh' ops (feMacModNPcs hasC)) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
      ks'.data.regs.get .x1 = retPc ∧
      ks'.data.regs.get .x2 = sp0 ∧
      outFin.length = 8 ∧ stk4'.length = 4 ∧
      evalWords32 outFin = feMacModN (evalWords32 aWs) (evalWords32 bWs)
        (if hasC then evalWords32 cWs else 0) ∧
      evalWords32 outFin < n256 ∧
      (ks'.data.dmem =⋆ wordsAt (sp0 - 16#32) stk4' ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr outFin ⋆
        (if hasC then wordsAt cPtr cWs else emp) ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (∀ f : FifoId, f ≠ 0 → f ≠ 1 → sh'.fifos.get f = sh.fifos.get f) := by
  -- 1. Prologue `0x0c7c..0x0c86`
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have hspAl0 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod (by wnf_omega)
  let stk1 := ((stk4.set 0 bPtr).set 1 bPtr).set 2 retPc
  obtain ⟨core0, sh0, ks0, hEx0, hrel0, hloc0, hro0, hpc0,
    h0_1, h0_2, h0_6, h0_11, h0_13, hdm0, hfif0⟩ :=
    fe_mac_prologue_exec hstkL hspAl hrel hloc hro hpc h1 h2 h10 h11 h12 h13 hmem
  -- 2. Init loop `0x0c86..0x0c96`
  obtain ⟨core1, sh1, ks1, ops1, hEx1, hrel1, hloc1, hro1, hpc1, hdm1, h1_1, h1_2, h1_11, hf0_1,
    hfo_1⟩ :=
    fe_mac_init_loop (hasC := hasC) (cPtr := cPtr) (cWs := cWs)
      (R := wordsAt (sp0 - 16#32) stk1 ⋆ wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆ R) hcL hcCond
      8 0 core0 sh0 ks0 [] (by decide) rfl (by cases hasC <;> rfl) hrel0 hloc0 hro0 hpc0 h0_6
      (by
        rw [h0_13]
        cases hasC <;> simp [BitVec.add_zero])
      (by rw [hfif0, hf0]) (fperm% hdm0)
  -- 3. Setup `0x0c96..0x0ca8`
  let setupBlk : List (Nat × Instr) := [
    (4, ⟨.LUI .x14 (.int64 974860)⟩),
    (4, ⟨.ADDI .x14 .x14 (.int64 (-945))⟩),
    (4, ⟨.ADDI .x27 .x0 (.int64 0)⟩),
    (4, ⟨.ADDI .x26 .x0 (.int64 8)⟩),
    (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)
  ]
  have hev2 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0ca8 ∧
        (st.ms.data.dmem = ks1.data.dmem ∧
         st.ms.data.regs = evalAluBlock 0x0c96 setupBlk ks1.data.regs) ∧
        st.leak = aluBlockLeak 0x0c96 setupBlk)
      ⟨{ data := ks1.data, pc := Int64.ofNat 0x0c96 }, []⟩ := by
    refine aluBlockPure_bindM (block := setupBlk) hro1 (by decide)
      (P := fun rf => rf = evalAluBlock 0x0c96 setupBlk ks1.data.regs) rfl fun rf2 hrf2 => ?_
    rw [show blockBytes setupBlk = 18 by decide]
    exact .done _ ⟨rfl, ⟨rfl, hrf2⟩, rfl⟩
  rw [ms_eta hpc1] at hev2
  obtain ⟨core2, sh2, ks2, hEx2, hrel2, hloc2, hro2, hpc2, ⟨hdm2, hrf2⟩, hfif2, _, _⟩ :=
    phaseB_pure_lift hrel1 hloc1 hro1 hev2
  dsimp only at hdm2 hrf2
  -- 4. Outer CIOS loop `0x0ca8..0x0cec`
  let tInit := if hasC then cWs else List.replicate 8 0#32
  have htInitL : tInit.length = 8 := by
    dsimp only [tInit]
    cases hasC <;> simp [hcL]
  have htInitVal : evalWords32 tInit = if hasC then evalWords32 cWs else 0 := by
    dsimp only [tInit]
    cases hasC
    · simp only [Bool.false_eq_true, ↓reduceIte]
      decide
    · rfl
  have htInitLt : evalWords32 tInit + 2 ^ 256 * (0#32 : BitVec 32).toNat < 2 * n256 := by
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    have hlt256 : evalWords32 tInit < 2 ^ 256 := by
      have h := evalWords32_lt_pow tInit
      rwa [htInitL] at h
    have hn2 : 2 ^ 256 < 2 * n256 := by decide
    omega
  obtain ⟨core3, sh3, ks3, ops3, tFin, t8Fin, hEx3, hrel3, hloc3, hro3, hpc3, hdm3,
    h3_1, h3_2, h3_27, htFinL, hCiosEq, hCiosLt, hf0_3, hfo_3⟩ :=
    fe_mac_outer_loop (stk4 := stk1) (R := (if hasC then wordsAt cPtr cWs else emp) ⋆ R)
      (by simp [stk1, hstkL]) haL hbL hspAl haAl hbAl (by simp [stk1]) hbLt
      8 0 core2 sh2 ks2 tInit 0#32 (by decide) rfl htInitL hrel2 hloc2 hro2 hpc2
      (by
        rw [hrf2]
        rf_norm [setupBlk, h1_2, h0_2])
      (by
        rw [hrf2]
        rf_norm [setupBlk, h1_11, h0_11]
        simp [BitVec.add_zero])
      (by
        rw [hrf2]
        rf_norm [setupBlk]
        decide)
      (by
        rw [hrf2]
        rf_norm [setupBlk]
        decide)
      (by
        rw [hrf2]
        rf_norm [setupBlk]
        decide)
      htInitLt (by rw [hfif2, hf0_1]) (by
        rw [hdm2, hdm1]
        fperm hdm0)
  -- 5. Setup `.Lmn_sub` (`0x0cec..0x0cfa`)
  let subInitBlk : List (Nat × Instr) := [
    (4, ⟨.LUI .x12 (.int64 1)⟩),
    (4, ⟨.ADDI .x12 .x12 (.int64 (-292))⟩),
    (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩),
    (2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)
  ]
  let L4 : LeakTrace 32 := [.fetch 0x0cec#32 2, .load (sp0 - 16#32 + BitVec.ofNat 32
    (4 * 0)) .W32] ++
    aluBlockLeak 0x0cee subInitBlk
  have hev4 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0cfa ∧
        (st.ms.data.dmem = ks3.data.dmem ∧
         st.ms.data.regs.get .x2 = sp0 - 16#32 ∧
         st.ms.data.regs.get .x5 = 0#32 ∧
         st.ms.data.regs.get .x6 = 8#32 ∧
         st.ms.data.regs.get .x10 = bPtr ∧
         st.ms.data.regs.get .x12 = 0x0edc#32 ∧
         st.ms.data.regs.get .x27 = t8Fin) ∧
        st.leak = L4)
      ⟨{ data := ks3.data, pc := Int64.ofNat 0x0cec }, []⟩ := by
    refine pure_step_lw (sz := 2) (rd := .x10) (rs1 := .x2) (imm := 0)
      (base := sp0 - 16#32) (ws := stk1)
      (R := wordsAt aPtr aWs ⋆ wordsAt bPtr bWs ⋆ (if hasC then wordsAt cPtr cWs else emp) ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 0) (by decide) hro3 (by decide) (by decide) (by rw [h3_2, h0i])
      (by simp [stk1, hstkL]) (by simp [stk1, hstkL]) hspAl0
      (by
        rw [hdm3, hdm2, hdm1]
        fperm hdm0) ?_
    refine aluBlockPure_sound (block := subInitBlk) hro3 (by decide) ?_
    rw [show blockBytes subInitBlk = 12 by decide]
    refine .done _ ⟨rfl, ⟨rfl, by rf_norm [subInitBlk, h3_2],
      by
        rf_norm [subInitBlk]
        decide,
      by
        rf_norm [subInitBlk]
        decide,
      by
        rf_norm [subInitBlk]
        simp [stk1],
      by
        rf_norm [subInitBlk]
        decide,
      by rf_norm [subInitBlk, h3_27]⟩, by simp [L4]⟩
  rw [ms_eta hpc3] at hev4
  obtain ⟨core4, sh4, ks4, hEx4, hrel4, hloc4, hro4, hpc4,
    ⟨hdm4, h4_2, h4_5, h4_6, h4_10, h4_12, h4_27⟩, hfif4, _, _⟩ :=
    phaseB_pure_lift hrel3 hloc3 hro3 hev4
  dsimp only at hdm4 h4_2 h4_5 h4_6 h4_10 h4_12 h4_27
  -- 6. `.Lmn_sub` loop (`0x0cfa..0x0d1e`)
  obtain ⟨core5, sh5, ks5, ops5, diffWs, hEx5, hrel5, hloc5, hro5, hpc5, h5_2, h5_27, h5_b,
    hdiffL, hdiffEq, hdm5, hf0_5, hf1_5, hfo_5⟩ :=
    fe_mac_sub_loop (R := wordsAt (sp0 - 16#32) stk1 ⋆ wordsAt aPtr aWs ⋆
      (if hasC then wordsAt cPtr cWs else emp) ⋆ R) htFinL hbAl 8 0 core4 sh4 ks4 bWs
      (by decide) rfl hbL hrel4 hloc4 hro4 hpc4 h4_6
      (by
        rw [h4_10]
        simp [BitVec.add_zero]) (by
          rw [h4_12]
          simp [BitVec.add_zero])
      (by
        rw [h4_5]
        decide) (by
          rw [hfif4, hf0_3]
          simp)
      (by
        rw [hfif4, hfo_3 1 (by decide), hfif2, hfo_1 1 (by decide), hfif0, hf1]
        rfl)
      (by
        rw [h4_5]
        simp [evalWords32_nil])
      (by
        rw [hdm4, hdm3, hdm2, hdm1]
        fperm hdm0)
  -- 7. Mask & setup `.Lmn_sel` (`0x0d1e..0x0d2a`)
  let selInitA : List (Nat × Instr) := [
    (4, ⟨.SUB .x5 .x27 .x5⟩),
    (4, ⟨.SRAI .x5 .x5 31⟩)
  ]
  let mask := (t8Fin - ks5.data.regs.get .x5).sshiftRight 31
  let L6 : LeakTrace 32 := aluBlockLeak 0x0d1e selInitA ++
    [.fetch 0x0d26#32 2, .load (sp0 - 16#32 + BitVec.ofNat 32 (4 * 0)) .W32, .fetch 0x0d28#32 2]
  have hev6 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0d2a ∧
        (st.ms.data.dmem = ks5.data.dmem ∧
         st.ms.data.regs.get .x2 = sp0 - 16#32 ∧
         st.ms.data.regs.get .x5 = mask ∧
         st.ms.data.regs.get .x6 = 8#32 ∧
         st.ms.data.regs.get .x10 = bPtr) ∧
        st.leak = L6)
      ⟨{ data := ks5.data, pc := Int64.ofNat 0x0d1e }, []⟩ := by
    refine aluBlockPure_bindM (block := selInitA) hro5 (by decide)
      (P := fun rf => rf.get .x2 = sp0 - 16#32 ∧ rf.get .x5 = mask)
      ⟨by rf_norm [selInitA, h5_2, h4_2],
       by rf_norm [selInitA, mask, h5_27, h4_27]⟩
      fun rfA ⟨hrA2, hrA5⟩ => ?_
    rw [show blockBytes selInitA = 8 by decide]
    refine pure_step_lw (sz := 2) (rd := .x10) (rs1 := .x2) (imm := 0)
      (base := sp0 - 16#32) (ws := stk1)
      (R := wordsAt aPtr aWs ⋆ wordsAt bPtr diffWs ⋆ (if hasC then wordsAt cPtr cWs else emp) ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 0) (by decide) (by exact hro5) (by decide) (by decide) (by rw [hrA2, h0i])
      (by simp [stk1, hstkL]) (by simp [stk1, hstkL]) hspAl0 (fperm% hdm5) ?_
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)]) hro5 (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)] = 2 by decide]
    refine .done _ ⟨rfl, ⟨rfl, by rf_norm [hrA2], by rf_norm [hrA5],
      by
        rf_norm
        decide,
      by
        rf_norm
        simp [stk1]⟩,
      by
        dsimp only [L6]
        simp [aluBlockLeak]⟩
  rw [ms_eta hpc5] at hev6
  obtain ⟨core6, sh6, ks6, hEx6, hrel6, hloc6, hro6, hpc6,
    ⟨hdm6, h6_2, h6_5, h6_6, h6_10⟩, hfif6, _, _⟩ :=
    phaseB_pure_lift hrel5 hloc5 hro5 hev6
  dsimp only at hdm6 h6_2 h6_5 h6_6 h6_10
  have ht8B : t8Fin.toNat ≤ 1 := by
    have hnLt : n256 < 2 ^ 256 := n256_lt_pow256
    omega
  have hmaskCases : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    have ht : t8Fin = 0#32 ∨ t8Fin = 1#32 := by
      rcases (by omega : t8Fin.toNat = 0 ∨ t8Fin.toNat = 1) with h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (BitVec.eq_of_toNat_eq h)
    have hb : ks5.data.regs.get .x5 = 0#32 ∨ ks5.data.regs.get .x5 = 1#32 := by
      rcases (by omega : (ks5.data.regs.get .x5).toNat = 0 ∨ (ks5.data.regs.get .x5).toNat =
        1) with h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (BitVec.eq_of_toNat_eq h)
    rcases ht with h1 | h1 <;> rcases hb with h2 | h2 <;>
      (dsimp only [mask]
       rw [h1, h2]
       decide)
  -- 8. `.Lmn_sel` loop (`0x0d2a..0x0d44`)
  obtain ⟨core7, sh7, ks7, ops7, hEx7, hrel7, hloc7, hro7, hpc7, h7_2, hdm7, hf1_7, hfo_7⟩ :=
    fe_mac_sel_loop (R := wordsAt (sp0 - 16#32) stk1 ⋆ wordsAt aPtr aWs ⋆
      (if hasC then wordsAt cPtr cWs else emp) ⋆ R) hmaskCases hdiffL htFinL hbAl 8 0
      core6 sh6 ks6 diffWs (by decide) rfl hdiffL (fun _ _ h => by omega) (fun _ _ _ => rfl)
      hrel6 hloc6 hro6 hpc6 h6_5 h6_6 (by
        rw [h6_10]
        simp [BitVec.add_zero])
      (by
        rw [hfif6, hf1_5]
        simp) (by
          rw [hdm6]
          fperm hdm5)
  -- 9. Epilogue `0x0d44..0x0d4c`
  let outFin := if mask = 0#32 then diffWs else tFin
  obtain ⟨core8, sh8, ks8, hEx8, hrel8, hloc8, hro8, hpc8, hdm8, h8_1, h8_2, hfif8⟩ :=
    fe_mac_epilogue_exec (hasC := hasC) (aPtr := aPtr) (bPtr := bPtr) (cPtr := cPtr)
      (aWs := aWs) (outFin := outFin) (cWs := cWs) (R := R)
      hstkL hspAl hev hrel7 hloc7 hro7 hpc7 (by rw [h7_2, h6_2])
      (fperm% hdm7)
  have hExecAll := phaseB_seq (phaseB_seq (phaseB_seq (phaseB_seq (phaseB_seq (phaseB_seq
    (phaseB_seq (phaseB_seq hEx0 hEx1) hEx2) hEx3) hEx4) hEx5) hEx6) hEx7) hEx8
  rw [show ((((((([0x0c7c#32, 0x0c7e#32, 0x0c80#32, 0x0c82#32, 0x0c84#32] ++
      (List.replicate 8 (feMacInitIterPcs hasC)).flatten) ++
      fetchPcsOfLeak (aluBlockLeak 0x0c96 setupBlk)) ++
      (List.replicate 8 feMacOuterIterPcs).flatten) ++
      fetchPcsOfLeak L4) ++
      (List.replicate 8 feMacSubIterPcs).flatten) ++
      fetchPcsOfLeak L6) ++
      (List.replicate 8 feMacSelIterPcs).flatten) ++
      [0x0d44#32, 0x0d46#32, 0x0d48#32, 0x0d4a#32] = feMacModNPcs hasC from by
    rw [show fetchPcsOfLeak (aluBlockLeak 0x0c96 setupBlk) =
        [0x0c96#32, 0x0c9a#32, 0x0c9e#32, 0x0ca2#32, 0x0ca6#32] from rfl,
      show fetchPcsOfLeak L4 = [0x0cec#32, 0x0cee#32, 0x0cf2#32, 0x0cf6#32, 0x0cf8#32] from rfl,
      show fetchPcsOfLeak L6 = [0x0d1e#32, 0x0d22#32, 0x0d26#32, 0x0d28#32] from rfl]
    simp only [feMacModNPcs, List.append_assoc]] at hExecAll
  -- Connect `outFin` to `Math.feMacModN`
  have houtMath : evalWords32 outFin = feMacModN (evalWords32 aWs) (evalWords32 bWs)
      (if hasC then evalWords32 cWs else 0) ∧ evalWords32 outFin < n256 := by
    have hTval : evalWords32 tFin + 2 ^ 256 * t8Fin.toNat =
        ciosLoop32N 8 (if hasC then evalWords32 cWs else 0) (evalWords32 aWs)
          (evalWords32 bWs) := by
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
      rw [h0, Nat.mul_zero, Nat.add_zero, htInitVal, List.drop_zero] at hCiosEq
      exact hCiosEq
    have hdLt : evalWords32 diffWs < 2 ^ 256 := by
      have h := evalWords32_lt_pow diffWs
      rwa [hdiffL] at h
    have htLt : evalWords32 tFin < 2 ^ 256 := by
      have h := evalWords32_lt_pow tFin
      rwa [htFinL] at h
    have hnLt : n256 < 2 ^ 256 := n256_lt_pow256
    dsimp only [feMacModN, csubN, outFin]
    rw [← hTval]
    have ht : t8Fin = 0#32 ∨ t8Fin = 1#32 := by
      rcases (by omega : t8Fin.toNat = 0 ∨ t8Fin.toNat = 1) with h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (BitVec.eq_of_toNat_eq h)
    have hb : ks5.data.regs.get .x5 = 0#32 ∨ ks5.data.regs.get .x5 = 1#32 := by
      rcases (by omega : (ks5.data.regs.get .x5).toNat = 0 ∨ (ks5.data.regs.get .x5).toNat =
        1) with h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (BitVec.eq_of_toNat_eq h)
    rcases ht with ht0 | ht1 <;> rcases hb with hb0 | hb1
    · have hm : mask = 0#32 := by
        dsimp only [mask]
        rw [ht0, hb0]
        decide
      rw [hm]
      simp only [↓reduceIte]
      rw [ht0] at hCiosLt ⊢
      rw [hb0] at hdiffEq
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
      rw [h0] at hCiosLt hdiffEq ⊢
      have hge : n256 ≤ evalWords32 tFin + 2 ^ 256 * 0 := by omega
      simp only [hge, ↓reduceIte]
      omega
    · have hm : mask ≠ 0#32 := by
        dsimp only [mask]
        rw [ht0, hb1]
        decide
      simp only [hm, ↓reduceIte]
      rw [ht0] at hCiosLt ⊢
      rw [hb1] at hdiffEq
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [h0] at hCiosLt ⊢
      rw [h1] at hdiffEq
      have hlt : ¬ n256 ≤ evalWords32 tFin + 2 ^ 256 * 0 := by omega
      simp only [hlt, ↓reduceIte]
      omega
    · have hm : mask = 0#32 := by
        dsimp only [mask]
        rw [ht1, hb0]
        decide
      rw [hm]
      simp only [↓reduceIte]
      rw [ht1] at hCiosLt ⊢
      rw [hb0] at hdiffEq
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [h1] at hCiosLt ⊢
      rw [h0] at hdiffEq
      omega
    · have hm : mask = 0#32 := by
        dsimp only [mask]
        rw [ht1, hb1]
        decide
      rw [hm]
      simp only [↓reduceIte]
      rw [ht1] at hCiosLt ⊢
      rw [hb1] at hdiffEq
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [h1] at hCiosLt hdiffEq ⊢
      have hge : n256 ≤ evalWords32 tFin + 2 ^ 256 * 1 := by omega
      simp only [hge, ↓reduceIte]
      omega
  refine ⟨core8, sh8, ks8, _, outFin, stk1, hExecAll, hrel8, hloc8, hro8, hpc8, h8_1, h8_2,
    by
      dsimp only [outFin]
      split <;> assumption, by simp [stk1, hstkL],
    houtMath.1, houtMath.2, by
      rw [hdm8]
      fperm hdm7,
    by rw [hfif8, hfo_7 0 (by decide), hfif6, hf0_5], by rw [hfif8, hf1_7],
    fun f hf0' hf1' => by
      rw [hfif8, hfo_7 f hf1', hfif6, hfo_5 f hf0' hf1', hfif4, hfo_3 f hf0', hfif2,
        hfo_1 f hf0', hfif0]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
