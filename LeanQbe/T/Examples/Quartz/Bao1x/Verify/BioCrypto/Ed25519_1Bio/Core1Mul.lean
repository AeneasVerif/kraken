/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1FieldLin

/-!
# Prime-Field Multiplication & Squaring (`fe_mul`, `fe_mul_ip`, `fe_sqr`) of `ed25519_1core`

Assembly-level `Core1Pure` verification directly on `ImageDataEd25519.ed25519_1core`:
- Unrestricted 256-bit 8-word inputs `A, B < 2^256`,
- Arbitrary aliasing among `dstW, src1W, src2W` (including `fe_mul_ip` and `fe_sqr`),
- Exact `memVal8 fs' dstW % p25519 = feMul (memVal8 fs src1W) (memVal8 fs src2W)`,
- Closed secret-independent PC traces `feMulPcs`, `feMulIpPcs`, `feSqrPcs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. Certified `fe_mul` Instruction Blocks & Single-Pass Kernel Check -/

def core1MulProBlk : List FastEntry := decodeRangeTree core1Tree 0x0ec 20
def core1MulJ0Blk : List FastEntry := decodeRangeTree core1Tree 0x3e0 16
def core1MulP4xBlk : List FastEntry := decodeRangeTree core1Tree 0x120 106
def core1MulP4TailBlk : List FastEntry := decodeRangeTree core1Tree 0x25c 37
def core1MulPass2Blk : List FastEntry := decodeRangeTree core1Tree 0x2d0 18
def core1MulRedPreBlk : List FastEntry := decodeRangeTree core1Tree 0x304 22
def core1MulRed2xBlk : List FastEntry := decodeRangeTree core1Tree 0x33e 25
def core1MulRedTailBlk : List FastEntry := decodeRangeTree core1Tree 0x382 34

def core1WmacPpOps (ai wdst cin cout : SReg) : List FastOp :=
  [.mul .x13 ai .x27, .mulhu cout ai .x27, .add .x13 .x13 cin, .add wdst wdst .x13,
   .sltu .x15 .x13 cin, .sltu .x13 wdst .x13, .add cout cout .x15, .add cout cout .x13]

def core1P2StepOps (boff spoff : BitVec 32) (w0 w1 w2 w3 : SReg) : List FastOp :=
  [.lw .x27 .x12 boff, .mul .x13 .x8 .x27, .mulhu .x1 .x8 .x27, .lw .x14 .x11 spoff,
   .add .x13 .x13 .x14, .sltu .x15 .x13 .x14, .add .x13 .x13 w0, .sw .x13 .x11 spoff,
   .sltu .x14 .x13 w0, .add .x1 .x1 .x15, .add .x1 .x1 .x14] ++
  core1WmacPpOps .x9 w1 .x1 .x14 ++
  core1WmacPpOps .x3 w2 .x14 .x1 ++
  core1WmacPpOps .x4 w3 .x1 w0

def core1RedBOps (idx : Nat) : List FastOp :=
  [.lw .x13 .x11 (BitVec.ofNat 32 (32 + idx * 4)), .mul .x15 .x13 .x7, .mulhu .x9 .x13 .x7,
   .lw .x14 .x11 (BitVec.ofNat 32 (idx * 4)), .add .x15 .x15 .x5, .sltu .x5 .x15 .x5,
   .add .x14 .x14 .x15, .sw .x14 .x10 (BitVec.ofNat 32 (idx * 4)), .sltu .x15 .x14 .x15,
   .add .x5 .x5 .x9, .add .x5 .x5 .x15]

def core1RedAOps (idx : Nat) : List FastOp :=
  [.lw .x13 .x11 (BitVec.ofNat 32 (32 + idx * 4)), .lw .x14 .x11 (BitVec.ofNat 32 (idx * 4)),
   .mul .x15 .x13 .x7, .mulhu .x9 .x13 .x7, .add .x15 .x15 .x5, .add .x14 .x14 .x15,
   .sltu .x5 .x15 .x5, .sltu .x15 .x14 .x15, .add .x5 .x5 .x9, .add .x5 .x5 .x15,
   .sw .x14 .x10 (BitVec.ofNat 32 (idx * 4))]

def core1RedRegAOps (spIdx a0Idx : Nat) (reg : SReg) : List FastOp :=
  [.lw .x14 .x2 (BitVec.ofNat 32 (spIdx * 4)), .mul .x15 reg .x7, .mulhu .x9 reg .x7,
   .add .x15 .x15 .x5, .add .x14 .x14 .x15, .sltu .x5 .x15 .x5, .sltu .x15 .x14 .x15,
   .add .x5 .x5 .x9, .add .x5 .x5 .x15, .sw .x14 .x10 (BitVec.ofNat 32 (a0Idx * 4))]

def core1MulBlockSpecs : List (Nat × Nat × Nat × List FastOp) := [
  (0x0ec, 20, 0x11e,
    [.addi .x2 .x2 0xffffffd0#32, .fifoPush 2 .x11, .fifoPush 2 .x10, .fifoPush 2 .x1,
     .sw .x0 .x2 4#32, .sw .x0 .x2 8#32, .sw .x0 .x2 12#32, .sw .x0 .x2 16#32,
     .sw .x0 .x2 20#32, .sw .x0 .x2 24#32, .sw .x0 .x2 28#32,
     .lw .x8 .x11 0#32, .lw .x3 .x11 8#32, .lw .x4 .x11 12#32, .lw .x9 .x11 4#32,
     .add .x11 .x0 .x2, .lw .x27 .x12 0#32, .mul .x13 .x8 .x27, .mulhu .x5 .x8 .x27,
     .sw .x13 .x11 0#32]),
  (0x3e0, 16, 0x412,
    [.mul .x6 .x9 .x27, .mulhu .x14 .x9 .x27, .add .x6 .x6 .x5, .addi .x10 .x0 2#32,
     .sltu .x15 .x6 .x5, .mul .x7 .x3 .x27, .mulhu .x5 .x3 .x27, .add .x14 .x14 .x15,
     .add .x7 .x7 .x14, .sltu .x15 .x7 .x14, .mul .x26 .x4 .x27, .add .x5 .x5 .x15,
     .add .x26 .x26 .x5, .sltu .x15 .x26 .x5, .mulhu .x5 .x4 .x27, .add .x5 .x5 .x15]),
  (0x120, 106, 0x25a,
    core1P2StepOps 4#32 4#32 .x6 .x7 .x26 .x5 ++
    core1P2StepOps 8#32 8#32 .x7 .x26 .x5 .x6 ++
    core1P2StepOps 12#32 12#32 .x26 .x5 .x6 .x7 ++ [.addi .x10 .x10 0xffffffff#32]),
  (0x25c, 37, 0x2c8,
    core1P2StepOps 16#32 16#32 .x5 .x6 .x7 .x26 ++
    [.addi .x12 .x12 16#32, .addi .x11 .x11 16#32]),
  (0x2d0, 18, 0x300,
    [.sw .x5 .x2 32#32, .sw .x6 .x2 36#32, .sw .x7 .x2 40#32, .sw .x26 .x2 44#32,
     .fifoPop .x10 2, .lw .x8 .x10 16#32, .lw .x3 .x10 24#32, .lw .x4 .x10 28#32,
     .lw .x9 .x10 20#32, .addi .x12 .x12 0xfffffff0#32, .lw .x27 .x12 0#32,
     .mul .x13 .x8 .x27, .mulhu .x5 .x8 .x27, .lw .x14 .x11 0#32, .add .x13 .x13 .x14,
     .sltu .x15 .x13 .x14, .sw .x13 .x11 0#32, .add .x5 .x5 .x15]),
  (0x304, 22, 0x33e,
    [.add .x3 .x0 .x5, .add .x27 .x0 .x6, .add .x6 .x0 .x7, .fifoPop .x10 2,
     .addi .x7 .x0 38#32, .mul .x15 .x26 .x7, .mulhu .x5 .x26 .x7, .lw .x14 .x2 28#32,
     .add .x14 .x14 .x15, .sltu .x8 .x14 .x15, .add .x5 .x5 .x8, .fifoPop .x1 2,
     .srli .x13 .x14 31, .slli .x5 .x5 1, .slli .x14 .x14 1, .or_ .x5 .x5 .x13,
     .addi .x15 .x0 19#32, .srli .x14 .x14 1, .mul .x5 .x5 .x15, .add .x11 .x0 .x2,
     .add .x12 .x0 .x14, .addi .x8 .x0 2#32]),
  (0x33e, 25, 0x380,
    core1RedBOps 0 ++ core1RedAOps 1 ++
    [.addi .x11 .x11 8#32, .addi .x10 .x10 8#32, .addi .x8 .x8 0xffffffff#32]),
  (0x382, 34, 0x3de,
    core1RedRegAOps 4 0 .x3 ++ core1RedRegAOps 5 1 .x27 ++ core1RedRegAOps 6 2 .x6 ++
    [.add .x12 .x12 .x5, .sw .x12 .x10 12#32, .addi .x10 .x10 0xfffffff0#32,
     .addi .x2 .x2 48#32])]

def core1MulCtrlSpecs : List FastEntry := [
  (0x0e8, .add .x12 .x0 .x10, 2), (0x0ea, .add .x11 .x0 .x10, 2),
  (0x11e, .jal .x1 0x000002c2#32, 2), (0x25a, .beq .x10 .x0 0x00000070#32, 2),
  (0x2c8, .jal .x0 0xfffffe58#32, 2), (0x2ca, .addi .x13 .x2 16#32, 2),
  (0x2cc, .bne .x11 .x13 0x00000038#32, 4), (0x300, .jal .x1 0x000000e0#32, 2),
  (0x302, .jal .x0 0xfffffe1e#32, 2), (0x380, .bne .x8 .x0 0xffffffbe#32, 2),
  (0x3de, .jalr .x0 .x1 0#32, 2), (0x412, .jalr .x0 .x1 0#32, 2)]

private def mulEqFastOp : FastOp → FastOp → Bool
  | .add a b c, .add a' b' c' | .sub a b c, .sub a' b' c' | .and_ a b c, .and_ a' b' c'
  | .or_ a b c, .or_ a' b' c' | .xor_ a b c, .xor_ a' b' c' | .sltu a b c, .sltu a' b' c'
  | .mul a b c, .mul a' b' c' | .mulh a b c, .mulh a' b' c' | .mulhsu a b c, .mulhsu a' b' c'
  | .mulhu a b c, .mulhu a' b' c' => (a == a') && (b == b') && (c == c')
  | .addi a b i, .addi a' b' i' | .andi a b i, .andi a' b' i' | .xori a b i, .xori a' b' i'
  | .sltiu a b i, .sltiu a' b' i' | .lw a b i, .lw a' b' i' | .sw a b i, .sw a' b' i'
  | .jalr a b i, .jalr a' b' i' | .beq a b i, .beq a' b' i' | .bne a b i, .bne a' b' i'
  | .bge a b i, .bge a' b' i' | .bltu a b i, .bltu a' b' i' => (a == a') && (b == b') && (i == i')
  | .slli a b s, .slli a' b' s' | .srli a b s, .srli a' b' s' | .srai a b s, .srai a' b' s' =>
    (a == a') && (b == b') && (s == s')
  | .lui a i, .lui a' i' | .jal a i, .jal a' i' => (a == a') && (i == i')
  | .fifoPop a f, .fifoPop a' f' => (a == a') && (f == f')
  | .fifoPush f a, .fifoPush f' a' => (f == f') && (a == a')
  | .readClk a, .readClk a' => a == a'
  | .pushClk f, .pushClk f' => f == f'
  | _, _ => false

private theorem mul_sreg_beq_eq {a b : SReg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h)

private theorem mulEqFastOp_eq {a b : FastOp} (h : mulEqFastOp a b = true) : a = b := by
  cases a <;> cases b <;>
    first
    | exact False.elim (Bool.false_ne_true h)
    | (simp only [mulEqFastOp, Bool.and_eq_true] at h
       try rcases h with ⟨⟨h1, h2⟩, h3⟩
       try rcases h with ⟨h1, h2⟩
       repeat (first
         | rw [mul_sreg_beq_eq h] | rw [mul_sreg_beq_eq h1]
         | rw [mul_sreg_beq_eq h2] | rw [mul_sreg_beq_eq h3])
       try simp_all)

private def mulListEqFastOp : List FastOp → List FastOp → Bool
  | [], [] => true
  | x :: xs, y :: ys => mulEqFastOp x y && mulListEqFastOp xs ys
  | _, _ => false

private theorem mulListEqFastOp_eq {xs ys : List FastOp} (h : mulListEqFastOp xs ys = true) : xs =
    ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true h)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (Bool.false_ne_true h)
    | cons y ys =>
      simp only [mulListEqFastOp, Bool.and_eq_true] at h
      rw [mulEqFastOp_eq h.1, ih h.2]

private noncomputable def checkCore1MulBlock (t : WordTree)
    (s : Nat × Nat × Nat × List FastOp) : Bool :=
  let (off, n, endOff, ops) := s
  let blk := decodeRangeTree t off n
  checkFastBlockTree t ed25519_1core.imageBytes blk &&
  checkStraightBlock blk off endOff &&
  mulListEqFastOp (stripNops (blk.map fun e => e.2.1)) ops

private noncomputable def checkCore1MulAll (t : WordTree) : Bool :=
  core1MulBlockSpecs.all (checkCore1MulBlock t) &&
  checkFastBlockTree t ed25519_1core.imageBytes core1MulCtrlSpecs

/-- Single-pass kernel certificate for ALL `fe_mul`/`fe_mul_ip`/`fe_sqr` blocks (~0.4s!). -/
private theorem core1_mul_all_ok : checkCore1MulAll core1Tree = true := by decide +kernel

theorem core1_mul_spec_at (k : Nat) (hk : k < core1MulBlockSpecs.length) :
    let s := core1MulBlockSpecs[k]
    checkFastBlockTree core1Tree ed25519_1core.imageBytes (decodeRangeTree core1Tree s.1 s.2.1) =
      true ∧
    checkStraightBlock (decodeRangeTree core1Tree s.1 s.2.1) s.1 s.2.2.1 = true ∧
    stripNops ((decodeRangeTree core1Tree s.1 s.2.1).map fun e => e.2.1) = s.2.2.2 := by
  have h1 := (Bool.and_eq_true _ _).mp core1_mul_all_ok |>.1
  have hb := List.all_eq_true.mp h1 _ (List.getElem_mem hk)
  simp only [checkCore1MulBlock, Bool.and_eq_true] at hb
  exact ⟨hb.1.1, hb.1.2, mulListEqFastOp_eq hb.2⟩

theorem core1_mul_ctrl_at (k : Nat) (hk : k < core1MulCtrlSpecs.length) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [core1MulCtrlSpecs[k]] = true := by
  have h2 := (Bool.and_eq_true _ _).mp core1_mul_all_ok |>.2
  simp only [checkFastBlockTree, List.all_cons, List.all_nil, Bool.and_true]
  exact List.all_eq_true.mp h2 _ (List.getElem_mem hk)

/-! ## 2. Pure 32-Bit MAC & Reduction Lemmas -/

theorem feMul_red_prefold_exact (p7 p15 : BitVec 32) :
    let lo := p15 * 38#32
    let hi := rvMulhu p15 38#32
    let s := p7 + lo
    let h := hi + (if s < lo then 1#32 else 0#32)
    let top := (h <<< 1) ||| (s >>> 31)
    let lo31 := (s <<< 1) >>> 1
    top.toNat ≤ 77 ∧ lo31.toNat < 2 ^ 31 ∧ (top * 19#32).toNat = 19 * top.toNat ∧
    p7.toNat + 38 * p15.toNat = lo31.toNat + 2 ^ 31 * top.toNat := by
  dsimp only
  have hm := bv32_mul_mulhu p15 38#32
  simp only [show (38#32 : BitVec 32).toNat = 38 from rfl] at hm
  have ha := bv32_add_carry p7 (p15 * 38#32)
  have hhiLt : (rvMulhu p15 38#32).toNat ≤ 37 := by have := p15.isLt; omega
  have hcLt : (if p7 + p15 * 38#32 < p15 * 38#32 then 1#32 else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hhVal : (rvMulhu p15 38#32 + (if p7 + p15 * 38#32 < p15 * 38#32 then 1#32 else 0#32)).toNat =
      (rvMulhu p15 38#32).toNat + (if p7 + p15 * 38#32 < p15 * 38#32 then 1#32 else 0#32).toNat :=
        by
    rw [BitVec.toNat_add]; omega
  have hs31 : ((p7 + p15 * 38#32) >>> 31).toNat = (p7 + p15 * 38#32).toNat / 2 ^ 31 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have htop : (((rvMulhu p15 38#32 + (if p7 + p15 * 38#32 <
    p15 * 38#32 then 1#32 else 0#32)) <<< 1) |||
      ((p7 + p15 * 38#32) >>> 31)).toNat =
      2 * (rvMulhu p15 38#32 + (if p7 + p15 * 38#32 < p15 * 38#32 then 1#32 else 0#32)).toNat +
      (p7 + p15 * 38#32).toNat / 2 ^ 31 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hs31, Nat.shiftLeft_eq]
    have hlt2 : (rvMulhu p15 38#32 + (if p7 + p15 * 38#32 <
      p15 * 38#32 then 1#32 else 0#32)).toNat * 2 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    have hb01 : (p7 + p15 * 38#32).toNat / 2 ^ 31 = 0 ∨ (p7 + p15 * 38#32).toNat / 2 ^ 31 = 1 := by
      have := (p7 + p15 * 38#32).isLt; omega
    rcases hb01 with h0 | h1
    · rw [h0, Nat.or_zero, Nat.add_zero, Nat.mul_comm]
    · rw [h1]
      apply Nat.eq_of_testBit_eq; intro i; cases i with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        rw [Nat.testBit_or, show (1 : Nat).testBit (k + 1) = false by
          rw [Nat.testBit_lt_two_pow (by
            have : 2 ^ 1 ≤ 2 ^ (k + 1) :=
              Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k + 1); omega)],
          Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
        congr 1; omega
  have hlo31 : (((p7 + p15 * 38#32) <<< 1) >>> 1).toNat = (p7 + p15 * 38#32).toNat % 2 ^ 31 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]; have := (p7 + p15 * 38#32).isLt; omega
  have hcEq : (if p7 + p15 * 38#32 < p15 * 38#32 then 1#32 else 0#32).toNat =
      if p7 + p15 * 38#32 < p15 * 38#32 then 1 else 0 := by split <;> rfl
  refine ⟨by omega, by omega, ?_, by omega⟩
  rw [BitVec.toNat_mul, htop]; simp only [BitVec.toNat_ofNat]; omega

theorem feMul_red_step_exact (lo hi cin : BitVec 32) (_hcin : cin.toNat ≤ 1463) :
    let plo := hi * 38#32
    let phi := rvMulhu hi 38#32
    let a5 := plo + cin
    let c1 := if a5 < cin then 1#32 else 0#32
    let a4 := lo + a5
    let c2 := if a4 < a5 then 1#32 else 0#32
    let cout := (c1 + phi) + c2
    cout.toNat ≤ 39 ∧ a4.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hi.toNat + cin.toNat := by
  dsimp only
  have hm := bv32_mul_mulhu hi 38#32
  simp only [show (38#32 : BitVec 32).toNat = 38 from rfl] at hm
  have h1 := bv32_add_carry (hi * 38#32) cin
  have h2 := bv32_add_carry lo (hi * 38#32 + cin)
  have hphi : (rvMulhu hi 38#32).toNat ≤ 37 := by have := hi.isLt; omega
  have hc1 : (if hi * 38#32 + cin < cin then 1#32 else 0#32).toNat =
      if hi * 38#32 + cin < cin then 1 else 0 := by split <;> rfl
  have hc2 : (if lo + (hi * 38#32 + cin) < hi * 38#32 + cin then 1#32 else 0#32).toNat =
      if lo + (hi * 38#32 + cin) < hi * 38#32 + cin then 1 else 0 := by split <;> rfl
  have hcout : ((if hi * 38#32 + cin < cin then 1#32 else 0#32) + rvMulhu hi 38#32 +
      (if lo + (hi * 38#32 + cin) < hi * 38#32 + cin then 1#32 else 0#32)).toNat =
      (if hi * 38#32 + cin < cin then 1#32 else 0#32).toNat + (rvMulhu hi 38#32).toNat +
      (if lo + (hi * 38#32 + cin) < hi * 38#32 + cin then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hc1, hc2]
    by_cases h1c : hi * 38#32 + cin < cin <;>
      by_cases h2c : lo + (hi * 38#32 + cin) < hi * 38#32 + cin <;>
      simp only [h1c, h2c, ↓reduceIte] <;> omega
  rw [hcout, hc1, hc2]
  by_cases h1c : hi * 38#32 + cin < cin <;>
    by_cases h2c : lo + (hi * 38#32 + cin) < hi * 38#32 + cin <;>
    simp only [h1c, h2c, ↓reduceIte] at h1 h2 ⊢ <;> omega

theorem bv32_wmac_pp_exact (w ai y cin : BitVec 32) :
    let lo := ai * y
    let hi := rvMulhu ai y
    let a3 := lo + cin
    let w' := w + a3
    let c1 := if a3 < cin then 1#32 else 0#32
    let c2 := if w' < a3 then 1#32 else 0#32
    let cout := (hi + c1) + c2
    w'.toNat + 2 ^ 32 * cout.toNat = w.toNat + ai.toNat * y.toNat + cin.toNat := by
  dsimp only
  have hm := bv32_mul_mulhu ai y
  have h1 := bv32_add_carry (ai * y) cin
  have h2 := bv32_add_carry w (ai * y + cin)
  have hprod : ai.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ai.isLt) (Nat.le_sub_one_of_lt y.isLt)
  have hc1 : (if ai * y + cin < cin then 1#32 else 0#32).toNat =
      if ai * y + cin < cin then 1 else 0 := by split <;> rfl
  have hc2 : (if w + (ai * y + cin) < ai * y + cin then 1#32 else 0#32).toNat =
      if w + (ai * y + cin) < ai * y + cin then 1 else 0 := by split <;> rfl
  have hsumLt : (rvMulhu ai y).toNat + (if ai * y + cin < cin then 1 else 0) +
      (if w + (ai * y + cin) < ai * y + cin then 1 else 0) < 2 ^ 32 := by
    have := w.isLt; have := cin.isLt; omega
  have hcout : ((rvMulhu ai y + (if ai * y + cin < cin then 1#32 else 0#32)) +
      (if w + (ai * y + cin) < ai * y + cin then 1#32 else 0#32)).toNat =
      (rvMulhu ai y).toNat + (if ai * y + cin < cin then 1#32 else 0#32).toNat +
      (if w + (ai * y + cin) < ai * y + cin then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hc1, hc2,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcout, hc1, hc2]
  generalize (rvMulhu ai y).toNat = H at hm ⊢
  generalize (ai * y).toNat = L at hm h1 ⊢
  generalize (ai * y + cin).toNat = A at h1 h2 ⊢
  generalize (w + (ai * y + cin)).toNat = W at h2 ⊢
  generalize (if ai * y + cin < cin then 1 else 0) = C1 at h1 ⊢
  generalize (if w + (ai * y + cin) < ai * y + cin then 1 else 0) = C2 at h2 ⊢
  omega

theorem execOpsPure_core1WmacPp (fs : FastState) (ai wdst cin cout : SReg)
    (hd1 : ai ≠ .x13) (_hd2 : ai ≠ .x15) (_hd3 : ai ≠ wdst) (_hd4 : ai ≠ cout)
    (hd5 : wdst ≠ .x13) (hd6 : wdst ≠ .x15) (_hd7 : wdst ≠ .x27) (hd8 : wdst ≠ cout)
    (hd9 : cout ≠ .x13) (hd10 : cout ≠ .x15) (_hd11 : cout ≠ .x27)
    (hd12 : cin ≠ .x13) (_hd13 : cin ≠ .x15) (hd14 : cin ≠ wdst) (hd15 : cin ≠ cout)
    (h0w : wdst ≠ .x0) (h0c : cout ≠ .x0) :
    let s' := execOpsPure (core1WmacPpOps ai wdst cin cout) fs
    opsReady ed25519_1core.imageBytes (core1WmacPpOps ai wdst cin cout) fs ∧
    (s'.getR wdst).toNat + 2 ^ 32 * (s'.getR cout).toNat =
      (fs.getR wdst).toNat + (fs.getR ai).toNat * (fs.getR .x27).toNat + (fs.getR cin).toNat ∧
    (∀ r, r ≠ .x13 → r ≠ .x15 → r ≠ wdst → r ≠ cout → s'.getR r = fs.getR r) ∧
    s'.mem = fs.mem ∧ s'.f0 = fs.f0 ∧ s'.f1 = fs.f1 ∧ s'.f2 = fs.f2 ∧ s'.f3 = fs.f3 := by
  have hEx := bv32_wmac_pp_exact (fs.getR wdst) (fs.getR ai) (fs.getR .x27) (fs.getR cin)
  dsimp only [core1WmacPpOps, opsReady, execOpsPure, execOpPure, fastOpReady]
  simp only [core1_getR_setR_ite, mem_setR, f0_setR, f1_setR, f2_setR, f3_setR,
    reduceCtorEq, ↓reduceIte, h0w, h0c, hd1, hd5, hd6, hd8, hd9, hd10, hd12, hd14, hd15,
    hd5.symm, hd8.symm, hd9.symm, true_and, and_true]
  refine ⟨hEx, fun r h13 h15 hw hc => ?_⟩
  simp [h13, h15, hw, hc]

theorem execOpsPure_core1P2Step (fs : FastState) (dstW srcW idx : Nat)
    (boff spoff : BitVec 32) (w0 w1 w2 w3 : SReg)
    (hb : boff = BitVec.ofNat 32 (4 * idx)) (hsp : spoff = BitVec.ofNat 32 (4 * idx))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * srcW))
    (hdLo : 966 ≤ dstW + idx) (hdHi : dstW + idx < 1024) (hsHi : srcW + idx < 1024)
    (hwPerm : (w0 = .x6 ∧ w1 = .x7 ∧ w2 = .x26 ∧ w3 = .x5) ∨
              (w0 = .x7 ∧ w1 = .x26 ∧ w2 = .x5 ∧ w3 = .x6) ∨
              (w0 = .x26 ∧ w1 = .x5 ∧ w2 = .x6 ∧ w3 = .x7) ∨
              (w0 = .x5 ∧ w1 = .x6 ∧ w2 = .x7 ∧ w3 = .x26)) :
    let s' := execOpsPure (core1P2StepOps boff spoff w0 w1 w2 w3) fs
    opsReady ed25519_1core.imageBytes (core1P2StepOps boff spoff w0 w1 w2 w3) fs ∧
    (s'.mem (BitVec.ofNat 10 (dstW + idx))).toNat +
      2 ^ 32 * limbs32Val [s'.getR w1, s'.getR w2, s'.getR w3, s'.getR w0] =
      (fs.mem (BitVec.ofNat 10 (dstW + idx))).toNat +
      limbs32Val [fs.getR w0, fs.getR w1, fs.getR w2, fs.getR w3] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] *
      (fs.mem (BitVec.ofNat 10 (srcW + idx))).toNat ∧
    (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (dstW + idx) → s'.mem a = fs.mem a) ∧
    (∀ r, r ∈ [.x2, .x8, .x9, .x3, .x4, .x10, .x11, .x12] → s'.getR r = fs.getR r) ∧
    s'.f0 = fs.f0 ∧ s'.f1 = fs.f1 ∧ s'.f2 = fs.f2 ∧ s'.f3 = fs.f3 := by
  subst hb; subst hsp
  have h1 := extractWordIdx_add srcW idx hsHi
  have h2 := extractWordIdx_add dstW idx hdHi
  have hlwS := bv32_lw_ready srcW (4 * idx) (by omega) (by omega)
  have hlwD := bv32_lw_ready dstW (4 * idx) (by omega) (by omega)
  have hswOk :=
    bv32_sw_ready dstW (4 * idx) (by rw [core1_imageBytes_eq]; omega) (by omega) (by omega)
  -- Split `core1P2StepOps` into prefix (11 ops) + 3 `core1WmacPpOps`
  dsimp only [core1P2StepOps]
  simp only [opsReady_append, execOpsPure_append]
  let pref : List FastOp :=
    [.lw .x27 .x12 (BitVec.ofNat 32 (4 * idx)), .mul .x13 .x8 .x27, .mulhu .x1 .x8 .x27,
    .lw .x14 .x11 (BitVec.ofNat 32 (4 * idx)), .add .x13 .x13 .x14, .sltu .x15 .x13 .x14,
    .add .x13 .x13 w0, .sw .x13 .x11 (BitVec.ofNat 32 (4 * idx)), .sltu .x14 .x13 w0,
    .add .x1 .x1 .x15, .add .x1 .x1 .x14]
  obtain ⟨sp, hsp_eq⟩ : ∃ x, x = execOpsPure pref fs := ⟨_, rfl⟩
  rw [← hsp_eq]
  have hw0ne : w0 ≠ .x1 ∧ w0 ≠ .x13 ∧ w0 ≠ .x14 ∧ w0 ≠ .x15 ∧ w0 ≠ .x27 ∧ w0 ≠ .x8 ∧ w0 ≠ .x9 ∧
    w0 ≠ .x3 ∧ w0 ≠ .x4 := by
    rcases hwPerm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl,
      rfl, rfl, rfl⟩ <;> decide
  have hPref : opsReady ed25519_1core.imageBytes pref fs ∧
      (sp.mem (BitVec.ofNat 10 (dstW + idx))).toNat + 2 ^ 32 * (sp.getR .x1).toNat =
        (fs.mem (BitVec.ofNat 10 (dstW + idx))).toNat + (fs.getR w0).toNat +
        (fs.getR .x8).toNat * (fs.mem (BitVec.ofNat 10 (srcW + idx))).toNat ∧
      sp.getR .x27 = fs.mem (BitVec.ofNat 10 (srcW + idx)) ∧
      (∀ a, a ≠ BitVec.ofNat 10 (dstW + idx) → sp.mem a = fs.mem a) ∧
      (∀ r, r ≠ .x27 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x1 → sp.getR r = fs.getR r) ∧
      sp.f0 = fs.f0 ∧ sp.f1 = fs.f1 ∧ sp.f2 = fs.f2 ∧ sp.f3 = fs.f3 := by
    have hEx0 : ((fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
      fs.mem (BitVec.ofNat 10 (dstW + idx))) +
        fs.getR w0).toNat +
          2 ^ 32 * ((rvMulhu (fs.getR .x8) (fs.mem (BitVec.ofNat 10 (srcW + idx))) +
          (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) <
              fs.mem (BitVec.ofNat 10 (dstW + idx)) then 1#32 else 0#32)) +
          (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) + fs.getR w0 <
              fs.getR w0 then 1#32 else 0#32)).toNat =
        (fs.mem (BitVec.ofNat 10 (dstW + idx))).toNat + (fs.getR w0).toNat +
        (fs.getR .x8).toNat * (fs.mem (BitVec.ofNat 10 (srcW + idx))).toNat := by
      have hm := bv32_mul_mulhu (fs.getR .x8) (fs.mem (BitVec.ofNat 10 (srcW + idx)))
      have ha1' :=
        bv32_add_carry (fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW +
        idx))) (fs.mem (BitVec.ofNat 10 (dstW + idx)))
      have ha2' :=
        bv32_add_carry (fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
        fs.mem (BitVec.ofNat 10 (dstW + idx))) (fs.getR w0)
      have hprod : (fs.getR .x8).toNat * (fs.mem (BitVec.ofNat 10 (srcW + idx))).toNat ≤
          (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
        Nat.mul_le_mul (Nat.le_sub_one_of_lt (fs.getR .x8).isLt)
          (Nat.le_sub_one_of_lt (fs.mem (BitVec.ofNat 10 (srcW + idx))).isLt)
      have hc1 : (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
        fs.mem (BitVec.ofNat 10 (dstW + idx)) <
          fs.mem (BitVec.ofNat 10 (dstW + idx)) then 1#32 else 0#32).toNat =
          if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) <
            fs.mem (BitVec.ofNat 10 (dstW + idx)) then 1 else 0 := by split <;> rfl
      have hc2 : (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
        fs.mem (BitVec.ofNat 10 (dstW + idx)) + fs.getR w0 <
          fs.getR w0 then 1#32 else 0#32).toNat =
          if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) + fs.getR w0 <
            fs.getR w0 then 1 else 0 := by split <;> rfl
      have hsumLt : (rvMulhu (fs.getR .x8) (fs.mem (BitVec.ofNat 10 (srcW + idx)))).toNat +
          (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) <
            fs.mem (BitVec.ofNat 10 (dstW + idx)) then 1 else 0) +
          (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) + fs.getR w0 <
            fs.getR w0 then 1 else 0) < 2 ^ 32 := by
        have := (fs.mem (BitVec.ofNat 10 (dstW + idx))).isLt
        have := (fs.getR w0).isLt; omega
      have hs : ((rvMulhu (fs.getR .x8) (fs.mem (BitVec.ofNat 10 (srcW + idx))) +
          (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) <
              fs.mem (BitVec.ofNat 10 (dstW + idx)) then 1#32 else 0#32)) +
          (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) + fs.getR w0 <
              fs.getR w0 then 1#32 else 0#32)).toNat =
          (rvMulhu (fs.getR .x8) (fs.mem (BitVec.ofNat 10 (srcW + idx)))).toNat +
          (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) <
              fs.mem (BitVec.ofNat 10 (dstW + idx)) then 1#32 else 0#32).toNat +
          (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
            fs.mem (BitVec.ofNat 10 (dstW + idx)) + fs.getR w0 <
              fs.getR w0 then 1#32 else 0#32).toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_add, hc1, hc2,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hs, hc1, hc2]
      generalize (rvMulhu (fs.getR .x8) (fs.mem (BitVec.ofNat 10 (srcW + idx)))).toNat = H at hm ⊢
      generalize (fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx))).toNat = L at hm ha1' ⊢
      generalize (fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
        fs.mem (BitVec.ofNat 10 (dstW + idx))).toNat = A at ha1' ha2' ⊢
      generalize (fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
        fs.mem (BitVec.ofNat 10 (dstW + idx)) + fs.getR w0).toNat = W at ha2' ⊢
      generalize (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
        fs.mem (BitVec.ofNat 10 (dstW + idx)) <
          fs.mem (BitVec.ofNat 10 (dstW + idx)) then 1 else 0) = C1 at ha1' ⊢
      generalize (if fs.getR .x8 * fs.mem (BitVec.ofNat 10 (srcW + idx)) +
        fs.mem (BitVec.ofNat 10 (dstW + idx)) + fs.getR w0 <
          fs.getR w0 then 1 else 0) = C2 at ha2' ⊢
      omega
    rw [hsp_eq]; dsimp only [pref, opsReady, execOpsPure, execOpPure, fastOpReady]
    simp only [core1_getR_setR_ite, getR_writeMem, core1_mem_writeMem_ite, mem_setR,
      f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
      reduceCtorEq, ↓reduceIte, ha1, ha2, h1, h2, hlwS.1, hlwS.2, hlwD.1, hlwD.2,
      hswOk.1, hw0ne.1, hw0ne.2.1, hw0ne.2.2.1,
      hw0ne.2.2.2.1, hw0ne.2.2.2.2.1, true_and, and_true]
    refine ⟨hEx0, fun a hne => by simp [hne], fun r h27 h13 h14 h15 h1 => ?_⟩
    simp [h27, h13, h14, h15, h1]
  -- Apply `execOpsPure_core1WmacPp` 3 times!
  have hW1 := execOpsPure_core1WmacPp sp .x9 w1 .x1 .x14
    (by decide) (by decide)
      (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      decide) (by decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      decide) (by decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      decide) (by decide)
  obtain ⟨s1, hs1⟩ : ∃ x, x = execOpsPure (core1WmacPpOps .x9 w1 .x1 .x14) sp := ⟨_, rfl⟩
  rw [← hs1] at hW1 ⊢
  have hW2 := execOpsPure_core1WmacPp s1 .x3 w2 .x14 .x1
    (by decide) (by decide)
      (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      decide) (by decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      decide) (by decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      decide) (by decide)
  obtain ⟨s2, hs2⟩ : ∃ x, x = execOpsPure (core1WmacPpOps .x3 w2 .x14 .x1) s1 := ⟨_, rfl⟩
  rw [← hs2] at hW2 ⊢
  have hW3 := execOpsPure_core1WmacPp s2 .x4 w3 .x1 w0
    (by decide) (by decide)
      (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by decide) (by decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hwPerm with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
  obtain ⟨s3, hs3⟩ : ∃ x, x = execOpsPure (core1WmacPpOps .x4 w3 .x1 w0) s2 := ⟨_, rfl⟩
  rw [← hs3] at hW3 ⊢
  refine ⟨⟨⟨⟨hPref.1, hW1.1⟩, hW2.1⟩, hW3.1⟩, ?_,
    fun a hne => by rw [hW3.2.2.2.1, hW2.2.2.2.1, hW1.2.2.2.1]; exact hPref.2.2.2.1 a hne,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hwPerm with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact (hW3.2.2.1 _ (by decide) (by decide) (by decide) (by decide)).trans
          ((hW2.2.2.1 _ (by decide) (by decide) (by decide) (by decide)).trans
            ((hW1.2.2.1 _ (by decide) (by decide) (by decide) (by decide)).trans
              (hPref.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide)))),
    by rw [hW3.2.2.2.2.1, hW2.2.2.2.2.1, hW1.2.2.2.2.1, hPref.2.2.2.2.2.1],
    by rw [hW3.2.2.2.2.2.1, hW2.2.2.2.2.2.1, hW1.2.2.2.2.2.1, hPref.2.2.2.2.2.2.1],
    by rw [hW3.2.2.2.2.2.2.1, hW2.2.2.2.2.2.2.1, hW1.2.2.2.2.2.2.1, hPref.2.2.2.2.2.2.2.1],
    by rw [hW3.2.2.2.2.2.2.2, hW2.2.2.2.2.2.2.2, hW1.2.2.2.2.2.2.2, hPref.2.2.2.2.2.2.2.2]⟩
  -- Combine the 4 limb MAC equations into 128-bit MAC!
  have e0 := hPref.2.1
  have e1 := hW1.2.1
  have e2 := hW2.2.1
  have e3 := hW3.2.1
  have hregs :
      s3.mem (BitVec.ofNat 10 (dstW + idx)) = sp.mem (BitVec.ofNat 10 (dstW + idx)) ∧
      s3.getR w1 = s1.getR w1 ∧ s3.getR w2 = s2.getR w2 ∧
      sp.getR w1 = fs.getR w1 ∧ s1.getR w2 = fs.getR w2 ∧ s2.getR w3 = fs.getR w3 ∧
      sp.getR .x9 = fs.getR .x9 ∧ s1.getR .x3 = fs.getR .x3 ∧ s2.getR .x4 = fs.getR .x4 ∧
      sp.getR .x27 = fs.mem (BitVec.ofNat 10 (srcW + idx)) ∧
      s1.getR .x27 = fs.mem (BitVec.ofNat 10 (srcW + idx)) ∧
      s2.getR .x27 = fs.mem (BitVec.ofNat 10 (srcW + idx)) := by
    rcases hwPerm with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    exact ⟨by rw [hW3.2.2.2.1, hW2.2.2.2.1, hW1.2.2.2.1],
      (hW3.2.2.1 _ (by decide) (by decide) (by decide) (by decide)).trans (hW2.2.2.1 _ (by decide)
        (by decide) (by decide) (by decide)),
      hW3.2.2.1 _ (by decide) (by decide) (by decide) (by decide),
      hPref.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      (hW1.2.2.1 _ (by decide) (by decide) (by decide)
        (by decide)).trans (hPref.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide)
        (by decide)),
      (hW2.2.2.1 _ (by decide) (by decide) (by decide)
        (by decide)).trans ((hW1.2.2.1 _ (by decide) (by decide) (by decide)
        (by decide)).trans (hPref.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide)
        (by decide))),
      hPref.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      (hW1.2.2.1 _ (by decide) (by decide) (by decide)
        (by decide)).trans (hPref.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide)
        (by decide)),
      (hW2.2.2.1 _ (by decide) (by decide) (by decide)
        (by decide)).trans ((hW1.2.2.1 _ (by decide) (by decide) (by decide)
        (by decide)).trans (hPref.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide)
        (by decide))),
      hPref.2.2.1,
      (hW1.2.2.1 .x27 (by decide) (by decide) (by decide) (by decide)).trans hPref.2.2.1,
      (hW2.2.2.1 .x27 (by decide) (by decide) (by decide)
        (by decide)).trans ((hW1.2.2.1 .x27 (by decide) (by decide) (by decide)
        (by decide)).trans hPref.2.2.1)⟩
  rw [hregs.1, hregs.2.1, hregs.2.2.1]
  rw [hregs.2.2.2.1, hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2.1] at e1
  rw [hregs.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2.2.1] at e2
  rw [hregs.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2.2.2] at e3
  dsimp only [limbs32Val]
  generalize (sp.mem (BitVec.ofNat 10 (dstW + idx))).toNat = d0 at e0 ⊢
  generalize (s1.getR w1).toNat = o1 at e1 ⊢; generalize (s2.getR w2).toNat = o2 at e2 ⊢
  generalize (s3.getR w3).toNat = o3 at e3 ⊢; generalize (s3.getR w0).toNat = o4 at e3 ⊢
  generalize (sp.getR .x1).toNat = c0 at e0 e1; generalize (s1.getR .x14).toNat = c1 at e1 e2
  generalize (s2.getR .x1).toNat = c2 at e2 e3
  generalize (fs.mem (BitVec.ofNat 10 (dstW + idx))).toNat = m0 at e0 ⊢
  generalize (fs.getR w0).toNat = i0 at e0 ⊢; generalize (fs.getR w1).toNat = i1 at e1 ⊢
  generalize (fs.getR w2).toNat = i2 at e2 ⊢; generalize (fs.getR w3).toNat = i3 at e3 ⊢
  generalize (fs.getR .x8).toNat = a0 at e0 ⊢; generalize (fs.getR .x9).toNat = a1 at e1 ⊢
  generalize (fs.getR .x3).toNat = a2 at e2 ⊢; generalize (fs.getR .x4).toNat = a3 at e3 ⊢
  generalize (fs.mem (BitVec.ofNat 10 (srcW + idx))).toNat = y at e0 e1 e2 e3 ⊢
  have h1' := congrArg (2 ^ 32 * ·) e1
  have h2' := congrArg (2 ^ 64 * ·) e2
  have h3' := congrArg (2 ^ 96 * ·) e3
  have p64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by rw [← Nat.pow_add]
  have p96 : 2 ^ 64 * 2 ^ 32 = 2 ^ 96 := by rw [← Nat.pow_add]
  have p128 : 2 ^ 96 * 2 ^ 32 = 2 ^ 128 := by rw [← Nat.pow_add]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc, p64, p96,
    p128] at h1' h2' h3' ⊢
  omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
