/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1EdwardsOps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1SafeGcdRun

/-!
# Full `ed25519_1core.bin` Main Program Proof (`Ed25519_1Bio.Core1Comb`)

Verifies the complete instruction-by-instruction execution of `ed25519_1core.bin` (`0x000..0x708`):
1. Tail instruction certificates (`_start`, SafeGCD setup `0x614..0x658`, epilogue `0x6cc..0x708`).
2. Scalar preparation (`0x4ee..0x554`): odd-adjust `r ↦ edOddAdjust r`, 1-bit shift to `edCombKey
r`,
   and interleaved push `[k7, k5, k3, k1, k6, k4, k2, k0]` into FIFO0.
3. Direct `j = 31` comb initialization (`0x554..0x590`) and 32-round `2×4` comb loop
(`0x592..0x5f6`)
   computing a valid extended point equivalent to `edScalarmultBase (limbs32Val r)`.
4. Post-comb drain/freeze/stash (`0x5f6..0x614`), SafeGCD setup (`0x614..0x658`), 20-round SafeGCD
   (`core1_safegcd_spec`), affine point encoding `x_sign || y`, FIFO2/FIFO3 output, and final
   `core1_full_exec_spec` from `0x000` to `0x708` (`c.unimp`) with closed secret-independent PC
   trace.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
  (edZMul edZMul_valid extPointEquiv_trans extPointEquiv_refl extPointEquiv_symm
   edPointAdd_congr edPointAdd_valid edPointDouble_valid
   edScalarmult_valid edPointEncode_congr
   extPointEquiv_iff_aff aff_edPointDouble)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes SafeGcd590Assumptions inv2_590)

@[expose] public section

/-! ## 1. Tail Block & Control Certificates (`_start`, `0x614..0x658`, `0x6cc..0x708`) -/

noncomputable def core1TailBlockSpecs : List (Nat × Nat × Nat × List FastOp) :=
  -- 0: SafeGCD alloc + copy Z->g args (`0x614..0x61a`)
  [ (0x614, 3, 0x61a, [.addi .x2 .x2 0xffffffd0#32, .addi .x10 .x2 0x70#32, .add .x11 .x0 .x2])
  -- 1: g[8]=0 + init_p args (`0x61c..0x620`)
  , (0x61c, 2, 0x620, [.sw .x0 .x2 0x20#32, .addi .x10 .x2 0x48#32])
  -- 2: f[8]=0 + zero_w8 args (`0x622..0x626`)
  , (0x622, 2, 0x626, [.sw .x0 .x2 0x68#32, .addi .x10 .x2 0x70#32])
  -- 3: delta=-1 + s10=20 + align nop (`0x650..0x658`, 4 instrs, 3 non-nop ops)
  , (0x650, 4, 0x658, [.addi .x13 .x0 0xffffffff#32, .sw .x13 .x2 0x6c#32, .addi .x26 .x0 20#32])
  -- 4: pop_xy pre (`0x6cc..0x6d0`)
  , (0x6cc, 2, 0x6d0, [.add .x10 .x0 .x2, .addi .x9 .x0 8#32])
  -- 5: pop_xy body (`0x6d0..0x6dc`)
  , (0x6d0, 6, 0x6dc, [.fifoPop .x13 0, .sw .x13 .x10 0#32, .fifoPop .x14 1, .sw .x14 .x10 0x20#32,
                       .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32])
  -- 6: x = X * Zinv args (`0x6de..0x6e2`)
  , (0x6de, 2, 0x6e2, [.add .x10 .x0 .x2, .addi .x12 .x2 0x80#32])
  -- 7: pack sign bit of x into y[7] (`0x6ee..0x6f8`)
  , (0x6ee, 5, 0x6f8, [.lw .x13 .x2 0#32, .slli .x13 .x13 31, .lw .x14 .x2 0x3c#32,
                       .or_ .x14 .x14 .x13, .sw .x14 .x2 0x3c#32])
  -- 8: cycle count diff + mask30 + a0=sp+32 (`0x6fa..0x704`)
  , (0x6fa, 5, 0x704, [.fifoPop .x14 3, .sub .x13 .x13 .x14, .slli .x13 .x13 2,
                       .srli .x13 .x13 2, .addi .x10 .x2 0x20#32])
  ]

noncomputable def core1TailCtrlSpecs : List FastEntry :=
  [ (0x000, .lui .x2 1#32, 4)                 -- 0: _start lui sp, 1
  , (0x004, .jal .x0 0x4e4#32, 2)             -- 1: _start j main (0x4e8)
  , (0x61a, .jal .x1 0x212#32, 2)             -- 2: sg setup jal copy_w8 (Z -> g)
  , (0x620, .jal .x1 0x1f6#32, 2)             -- 3: sg setup jal init_p (f = p)
  , (0x626, .jal .x1 0xfffffe06#32, 2)        -- 4: sg setup jal zero_w8 (d = 0)
  , (0x628, .jal .x10 0x24#32, 4)             -- 5: sg setup jal a0, .Lafter_e0 (0x64c)
  , (0x64c, .addi .x11 .x2 0x90#32, 2)        -- 6: sg setup addi a1, sp, 144
  , (0x64e, .jal .x1 0x1de#32, 2)             -- 7: sg setup jal copy_w8 (e0 -> e)
  , (0x6dc, .bne .x9 .x0 0xfffffff4#32, 2)    -- 8: pop_xy bnez s1, 0x6d0
  , (0x6e2, .jal .x1 0xfffffa08#32, 2)        -- 9: epilogue jal fe_mul_ip (X * Zinv)
  , (0x6e4, .add .x10 .x0 .x2, 2)             -- 10: epilogue mv a0, sp
  , (0x6e6, .jal .x1 0x24#32, 2)              -- 11: epilogue jal fe_freeze (x)
  , (0x6e8, .addi .x12 .x2 0x80#32, 2)        -- 12: epilogue addi a2, sp, 128
  , (0x6ea, .jal .x1 0xfffffa00#32, 2)        -- 13: epilogue jal fe_mul_ip (Y * Zinv)
  , (0x6ec, .jal .x1 0x1e#32, 2)              -- 14: epilogue jal fe_freeze (y)
  , (0x6f8, .readClk .x13, 2)                 -- 15: epilogue mv a3, x31
  , (0x704, .jal .x1 0xfffff9d6#32, 2)        -- 16: epilogue jal push8_x18
  , (0x706, .fifoPush 3 .x13, 2)              -- 17: epilogue mv x19, a3
  ]

private noncomputable def checkCore1TailAll : Bool :=
  core1TailBlockSpecs.all (checkBlockSpec core1Tree) &&
  core1TailCtrlSpecs.all (fun e => checkFastBlockTree core1Tree ed25519_1core.imageBytes [e])

private theorem core1_tail_all_ok : checkCore1TailAll = true := by decide +kernel

theorem cert_tail_blk (k : Nat) (hk : k < core1TailBlockSpecs.length)
    (off n endOff : Nat) (ops : List FastOp) (he : core1TailBlockSpecs[k] = (off, n, endOff, ops)) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes (decodeRangeTree core1Tree off n) = true ∧
    checkStraightBlock (decodeRangeTree core1Tree off n) off endOff = true ∧
    stripNops ((decodeRangeTree core1Tree off n).map fun e => e.2.1) = ops :=
  checkBlockSpec_sound <| he ▸
    List.all_eq_true.mp ((Bool.and_eq_true _ _).mp core1_tail_all_ok).1 _ (List.getElem_mem hk)

theorem cert_tail_ctrl (k : Nat) (hk : k < core1TailCtrlSpecs.length)
    (e : FastEntry) (he : core1TailCtrlSpecs[k] = e) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [e] = true :=
  he ▸ List.all_eq_true.mp ((Bool.and_eq_true _ _).mp core1_tail_all_ok).2 _ (List.getElem_mem hk)

theorem tail_ctrl_step (cid : CoreId) (k : Nat) (hk : k < core1TailCtrlSpecs.length)
    (off : Nat) (op : FastOp) (sz : Nat) (fs : FastState)
    (he : core1TailCtrlSpecs[k] = (off, op, sz))
    (hcf : op.isClockFree = true) (hpc : fs.pc = BitVec.ofNat 32 off)
    (hReady : fastOpReady ed25519_1core.imageBytes op fs) :
    Core1Pure cid [BitVec.ofNat 32 off] fs (execFastOp cid {} op sz fs) :=
  Core1Pure.of_step cid off op sz fs (cert_tail_ctrl k hk (off, op, sz) he) hcf hpc hReady

/-! ## 2. Closed Secret-Independent PC Traces for `ed25519_1core.bin` -/

def core1StartPcs : List (BitVec 32) :=
  [0x00000000#32, 0x00000004#32, 0x000004e8#32, 0x000004ea#32]

def core1OddAdjStepPcs (i : Nat) : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x508 11) ++ [0x00000524#32] ++
  if i < 7 then [0x00000506#32] else []

def core1OddAdjPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x4ee 7) ++ [0x00000504#32] ++
  (List.range 8).flatMap core1OddAdjStepPcs

def core1KShrStepPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x52e 8) ++ [0x0000053e#32]

def core1KShrPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x526 4) ++
  (List.replicate 8 core1KShrStepPcs).flatten

def core1PushKStepPcs (wrap : Bool) : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x544 4) ++ [0x0000054c#32] ++
  if wrap then [0x00000550#32, 0x00000552#32] else [0x00000552#32]

def core1PushKPcs : List (BitVec 32) :=
  let half := core1PushKStepPcs false ++ core1PushKStepPcs false ++
    core1PushKStepPcs false ++ core1PushKStepPcs true
  fastBlockPcs (decodeRangeTree core1Tree 0x540 2) ++ half ++ half

def core1J31InitPcs : List (BitVec 32) :=
  [0x00000554#32] ++ popCombBitsPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x556 7) ++ [0x0000056c#32] ++ feSubPcs ++
  [0x0000056e#32, 0x00000570#32] ++ feAddPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x572 2) ++ [0x00000576#32] ++ feDblPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x578 2) ++ [0x0000057c#32] ++ feDblPcs ++
  [0x0000057e#32, 0x00000580#32] ++ zeroW8Pcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x582 4) ++ [0x0000058a#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x58c 2) ++ [0x00000590#32]

def core1CombTailPcs (isLast : Bool) : List (BitVec 32) :=
  [0x000005e8#32, 0x000005ea#32] ++ extMaddPcs false ++
  fastBlockPcs (decodeRangeTree core1Tree 0x5ec 2) ++ [0x000005f0#32] ++
  (if isLast then [] else [0x000005f2#32, 0x000005f4#32])

def core1CombRoundPcs (isLast : Bool) : List (BitVec 32) :=
  edDblPcs ++ [0x000005e2#32, 0x000005e6#32] ++ extMaddPcs true ++
  core1CombTailPcs isLast

def core1CombLoopPcs : List (BitVec 32) :=
  core1CombTailPcs false ++ (List.replicate 30 (core1CombRoundPcs false)).flatten ++
  core1CombRoundPcs true

def core1DrainStepPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x5f8 2) ++ [0x000005fc#32]

def core1StashStepPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x606 6) ++ [0x00000612#32]

def core1PostCombPcs : List (BitVec 32) :=
  [0x000005f6#32] ++ (List.replicate 8 core1DrainStepPcs).flatten ++
  [0x000005fe#32, 0x00000600#32] ++ feFreezePcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x602 2) ++
  (List.replicate 8 core1StashStepPcs).flatten

def core1SgSetupPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x614 3) ++ [0x0000061a#32] ++ copyW8Pcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x61c 2) ++ [0x00000620#32] ++ initPPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x622 2) ++ [0x00000626#32] ++ zeroW8Pcs ++
  [0x00000628#32, 0x0000064c#32, 0x0000064e#32] ++ copyW8Pcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x650 4)

def core1EncodePreClkPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x6cc 2) ++
  (List.replicate 8 (fastBlockPcs (decodeRangeTree core1Tree 0x6d0 6) ++
    [0x000006dc#32])).flatten ++
  fastBlockPcs (decodeRangeTree core1Tree 0x6de 2) ++ [0x000006e2#32] ++ feMulIpPcs ++
  [0x000006e4#32, 0x000006e6#32] ++ feFreezePcs ++
  [0x000006e8#32, 0x000006ea#32] ++ feMulIpPcs ++
  [0x000006ec#32] ++ feFreezePcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x6ee 5)

def core1EncodePostClkPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x6fa 5) ++ [0x00000704#32] ++ push8Pcs ++
  [0x00000706#32]

/-- Clock-free body PCs between `0x4ee` (`pushClk` at `0x4ec`) and `0x6f8` (`readClk`). -/
def core1BodyPcs : List (BitVec 32) :=
  core1OddAdjPcs ++ core1KShrPcs ++ core1PushKPcs ++ core1J31InitPcs ++
  core1CombLoopPcs ++ core1PostCombPcs ++ core1SgSetupPcs ++ safeGcdPcs ++
  core1EncodePreClkPcs

/-- Complete secret-independent PC trace of `ed25519_1core.bin` (excluding final trap at `0x708`).
-/
def core1PreTrapPcs : List (BitVec 32) :=
  core1StartPcs ++ [0x000004ec#32] ++ core1BodyPcs ++ [0x000006f8#32] ++ core1EncodePostClkPcs

/-- Complete secret-independent PC trace of `ed25519_1core.bin` including the `0x708` halt trap. -/
def core1FullPcs : List (BitVec 32) :=
  core1PreTrapPcs ++ [0x00000708#32]

/-- Index of the end-clock read (`mv a3, x31` at `0x6f8`) inside `core1FullPcs`. -/
def core1ClkEndIdx : Nat := 5 + core1BodyPcs.length

/-! ## 3. Scalar Preparation (`0x4ee..0x554`: `odd_adj`, `k_shr`, `push_k`) -/

private theorem bv32_add_carry_exact (x y c : BitVec 32) (hc : c.toNat ≤ 1) :
    let s1 := x + y
    let c1 : BitVec 32 := if s1.toNat < y.toNat then 1#32 else 0#32
    let s2 := s1 + c
    let c2 : BitVec 32 := if s2.toNat < c.toNat then 1#32 else 0#32
    (c1 + c2).toNat ≤ 1 ∧
    s2.toNat + (c1 + c2).toNat * 2 ^ 32 = x.toNat + y.toNat + c.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.toNat_add]
  split <;> split <;> simp only [BitVec.toNat_ofNat] <;> omega

private theorem limbs32Val_append_singleton (l : List (BitVec 32)) (v : BitVec 32) :
    limbs32Val (l ++ [v]) = limbs32Val l + v.toNat * 2 ^ (32 * l.length) := by
  induction l with
  | nil => simp [limbs32Val]
  | cons x xs ih =>
    simp only [List.cons_append, limbs32Val, ih, List.length_cons]
    rw [show 32 * (xs.length + 1) = 32 + 32 * xs.length by omega, Nat.pow_add]
    grind

private theorem limbs32Val_take_succ (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    limbs32Val (ws.take (i + 1)) = limbs32Val (ws.take i) + (ws.getD i 0#32).toNat * 2 ^ (32 * i) :=
  by
  have htake : ws.take (i + 1) = ws.take i ++ [ws.getD i 0#32] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [htake, limbs32Val_append_singleton, List.length_take, Nat.min_eq_left (by omega)]

private theorem limbs32Val_mod2_eq (ws : List (BitVec 32)) (h : 0 < ws.length) :
    limbs32Val ws % 2 = (ws.getD 0 0#32).toNat % 2 := by
  cases ws with
  | nil => simp at h
  | cons x xs =>
    simp only [limbs32Val, List.getD_cons_zero]
    rw [show (2 ^ 32 : Nat) = 2 * 2 ^ 31 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem oneCoreConstLWords_len : oneCoreConstLWords.length = 8 := by decide +kernel

private theorem core1_constL_word (i : Nat) (hi : i < 8) :
    core1Tree.get 10 (574 + i) = oneCoreConstLWords.getD i 0#32 := by
  have hall : (List.range 8).all
      (fun j => core1Tree.get 10 (574 + j) == oneCoreConstLWords.getD j 0#32) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp h

local syntax "fstep" : tactic
local macro_rules
  | `(tactic| fstep) =>
    `(tactic| (
      try dsimp only [execFastOp]
      simp only [execOpsPure, execOpPure, ↓getR_with_pc, ↓mem_with_pc,
        ↓f0_with_pc, ↓f1_with_pc, ↓f2_with_pc, ↓f3_with_pc, core1_getR_setR_ite,
        core1_getR_x0, getR_setFifo, getR_writeMem, mem_setR, mem_setFifo,
        f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
        f0_setFifo_0, f1_setFifo_0, f2_setFifo_0, f3_setFifo_0, getFifo_0,
        BitVec.zero_add, eq_self, reduceCtorEq, ↓reduceIte, ite_true, ite_false]))

theorem core1_odd_adj_spec (cid : CoreId) (fs : FastState) (r : List (BitVec 32))
    (hrL : r.length = 8) (hValid : ValidCombScalar (limbs32Val r))
    (him : Core1ImemOk fs) (hpc : fs.pc = 0x000004ee#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hx13 : fs.getR .x13 = r.getD 0 0#32)
    (hf0 : fs.f0.entries = r.drop 1) :
    ∃ fs', Core1Pure cid core1OddAdjPcs fs fs' ∧
      fs'.pc = 0x00000526#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 fs' 984 = edOddAdjust (limbs32Val r) ∧
      (∀ a : BitVec 10, a.toNat < 984 ∨ 992 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      Core1ImemOk fs' ∧ fs'.f0.entries = [] ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hC21 := cert_ed_blk 21 (by decide) _ _ _ _ rfl
  have hC22 := cert_ed_blk 22 (by decide) _ _ _ _ rfl
  let ops21a : List FastOp := [.andi .x14 .x13 1#32, .addi .x8 .x14 0xffffffff#32,
    .lui .x11 1#32, .addi .x11 .x11 0xfffff8f8#32]
  let ops21b : List FastOp := [.add .x10 .x0 .x2, .addi .x5 .x0 0#32, .addi .x12 .x0 8#32]
  let isOdd : Bool := decide (limbs32Val r % 2 = 1)
  let mask : BitVec 32 := if isOdd then 0#32 else 0xffffffff#32
  have hMaskEq : ((r.getD 0 0#32) &&& 1#32) + 0xffffffff#32 = mask := by
    have hm := limbs32Val_mod2_eq r (by omega)
    have hbit : ((r.getD 0 0#32) &&& 1#32).toNat = (r.getD 0 0#32).toNat % 2 := by
      simp [BitVec.toNat_and, Nat.and_one_is_mod]
    apply BitVec.eq_of_toNat_eq
    dsimp only [mask, isOdd]
    rw [BitVec.toNat_add, hbit, ← hm]
    by_cases ho : limbs32Val r % 2 = 1
    · simp only [ho, decide_true, ↓reduceIte]
      decide
    · simp only [show limbs32Val r % 2 = 0 by omega]
      decide
  have hPre := Core1Pure.of_straight cid _ 0x4ee 0x504 _ fs hC21.1 hC21.2.1 hC21.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s0a, hs0a⟩ : ∃ x, x = execOpsPure (ops21a ++ ops21b) fs := ⟨_, rfl⟩
  replace hPre : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x4ee 7)) fs
      { s0a with pc := 0x00000504#32 } := by
    rw [hs0a]
    exact hPre
  let s1 : FastState := { s0a with pc := 0x00000508#32 }
  have hJ := (core1_single_op_step cid 44 (by decide) 0x504 (.jal .x0 4#32) 2
    { s0a with pc := 0x00000504#32 } rfl rfl rfl trivial).castPost' (s₂ := s1)
    (by
      dsimp only [execFastOp, FastState.setR, s1]
      cases s0a
      rfl)
  have hs1R : s1.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ s1.getR .x8 = mask ∧
      s1.getR .x10 = BitVec.ofNat 32 (4 * 984) ∧ s1.getR .x11 = BitVec.ofNat 32 (4 * 574) ∧
      s1.getR .x12 = 8#32 ∧ s1.getR .x13 = r.getD 0 0#32 ∧ s1.getR .x5 = 0#32 ∧
      s1.mem = fs.mem ∧ FifosEq s1 fs := by
    obtain ⟨p1, hp1⟩ : ∃ x, x = execOpsPure ops21a fs := ⟨_, rfl⟩
    have hsplit : s0a = execOpsPure ops21b p1 := by rw [hs0a, execOpsPure_append, ← hp1]
    have hp1St : p1.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ p1.getR .x8 = mask ∧
        p1.getR .x11 = BitVec.ofNat 32 (4 * 574) ∧ p1.getR .x13 = r.getD 0 0#32 := by
      rw [hp1]
      dsimp only [ops21a]
      fstep
      simp only [hsp, hx13, hMaskEq, and_true, true_and]
      decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by
        dsimp only [s1]
        rw [mem_with_pc, hs0a]
        exact execOpsPure_mem_of_noMem _ fs rfl,
      by
        dsimp only [s1]
        rw [hs0a]
        exact (FifosEq.of_with_pc _ _).trans (execOpsPure_fifos_of_noFifo _ fs rfl)⟩
    all_goals
      dsimp only [s1]
      rw [hsplit]
      dsimp only [ops21b]
      fstep
      try simp only [hp1St.1, hp1St.2.1, hp1St.2.2.1, hp1St.2.2.2]
  let Inv (i : Nat) (s : FastState) : Prop :=
    s.pc = (if i < 8 then 0x00000508#32 else 0x00000526#32) ∧
    s.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ s.getR .x8 = mask ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (984 + i)) ∧ s.getR .x11 = BitVec.ofNat 32 (4 * (574 + i)) ∧
    s.getR .x12 = BitVec.ofNat 32 (8 - i) ∧ (i < 8 → s.getR .x13 = r.getD i 0#32) ∧
    (s.getR .x5).toNat ≤ 1 ∧
    limbs32Val ((List.range i).map fun j => s.mem (BitVec.ofNat 10 (984 + j))) +
      (s.getR .x5).toNat * 2 ^ (32 * i) =
      limbs32Val (r.take i) + (if isOdd then 0 else limbs32Val (oneCoreConstLWords.take i)) ∧
    (∀ a : BitVec 10, a.toNat < 984 ∨ 984 + i ≤ a.toNat → s.mem a = fs.mem a) ∧
    s.f0.entries = r.drop (min (i + 1) 8) ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3
  have hStep : ∀ i < 8, ∀ s, Inv i s →
      ∃ s', Core1Pure cid (core1OddAdjStepPcs i) s s' ∧ Inv (i + 1) s' := by
    intro i hi s
      ⟨hpcI, hspI, hx8I, hx10I, hx11I, hx12I, hx13I, hcLe, hSum, hFm, hf0I, hf1I, hf2I, hf3I⟩
    have hpc0 : s.pc = 0x00000508#32 := by simpa [hi] using hpcI
    have hLword : s.mem ((BitVec.ofNat 32 (4 * (574 + i)) + 0#32).extractLsb' 2 10) =
        oneCoreConstLWords.getD i 0#32 := by
      rw [extractWordIdx_add (574 + i) 0 (by omega), Nat.add_zero,
        hFm _ (Or.inl (by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 574 + i < 1024)]
            omega))]
      exact (him (574 + i) (by omega)).trans (core1_constL_word i hi)
    have hSwIdx : (BitVec.ofNat 32 (4 * (984 + i)) + 0#32).extractLsb' 2 10 =
        BitVec.ofNat 10 (984 + i) := by
      rw [extractWordIdx_add (984 + i) 0 (by omega), Nat.add_zero]
    let wL := oneCoreConstLWords.getD i 0#32
    let wLm : BitVec 32 := if isOdd then 0#32 else wL
    have hAndEq : oneCoreConstLWords.getD i 0#32 &&& mask = wLm := by
      dsimp only [mask, wLm, wL]
      cases isOdd
      · simp only [Bool.false_eq_true, ↓reduceIte,
          show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
      · simp only [↓reduceIte, BitVec.and_zero]
    let sum1 := r.getD i 0#32 + wLm
    let cy1 : BitVec 32 := if sum1.toNat < wLm.toNat then 1#32 else 0#32
    let sum2 := sum1 + s.getR .x5
    let cy2 : BitVec 32 := if sum2.toNat < (s.getR .x5).toNat then 1#32 else 0#32
    let cyOut := cy1 + cy2
    have hCarry := bv32_add_carry_exact (r.getD i 0#32) wLm (s.getR .x5) hcLe
    let opsA : List FastOp := [.lw .x14 .x11 0#32, .and_ .x14 .x14 .x8, .add .x13 .x13 .x14,
      .sltu .x9 .x13 .x14]
    let opsB : List FastOp := [.add .x13 .x13 .x5, .sltu .x14 .x13 .x5, .add .x5 .x9 .x14]
    let opsC : List FastOp := [.sw .x13 .x10 0#32, .addi .x10 .x10 4#32, .addi .x11 .x11 4#32,
      .addi .x12 .x12 0xffffffff#32]
    obtain ⟨q1, hq1⟩ : ∃ x, x = execOpsPure opsA s := ⟨_, rfl⟩
    obtain ⟨q2, hq2⟩ : ∃ x, x = execOpsPure opsB q1 := ⟨_, rfl⟩
    obtain ⟨q3, hq3⟩ : ∃ x, x = execOpsPure opsC q2 := ⟨_, rfl⟩
    have hq1F : RegsFrame [.x14, .x13, .x9] q1 s := hq1 ▸ execOpsPure_getR_frame _ s _ rfl
    have hq1St : q1.getR .x13 = sum1 ∧ q1.getR .x9 = cy1 := by
      rw [hq1]
      dsimp only [opsA]
      fstep
      simp only [hx8I, hx11I, hx13I hi, hLword, hAndEq, BitVec.lt_def]
      exact ⟨rfl, rfl⟩
    have hq2F : RegsFrame [.x13, .x14, .x5] q2 q1 := hq2 ▸ execOpsPure_getR_frame _ q1 _ rfl
    have hq2St : q2.getR .x13 = sum2 ∧ q2.getR .x5 = cyOut ∧ q2.mem = s.mem ∧ FifosEq q2 s := by
      refine ⟨?_, ?_,
        (hq2 ▸ execOpsPure_mem_of_noMem _ q1 rfl).trans (hq1 ▸ execOpsPure_mem_of_noMem _ s rfl),
        (hq2 ▸ execOpsPure_fifos_of_noFifo _ q1 rfl).trans
          (hq1 ▸ execOpsPure_fifos_of_noFifo _ s rfl)⟩
      all_goals
        rw [hq2]
        dsimp only [opsB]
        fstep
        simp only [hq1St.1, hq1St.2, hq1F .x5 (by decide), BitVec.lt_def]
        rfl
    have hq2x10 : q2.getR .x10 = BitVec.ofNat 32 (4 * (984 + i)) :=
      (hq2F .x10 (by decide)).trans ((hq1F .x10 (by decide)).trans hx10I)
    have hReady22 : opsReady ed25519_1core.imageBytes (opsA ++ (opsB ++ opsC)) s := by
      rw [opsReady_append, ← hq1, opsReady_append, ← hq2]
      refine ⟨?_, opsReady_of_alu _ _ _ rfl, ?_⟩
      · simp only [opsA, opsReady, fastOpReady, hx11I]
        exact ⟨bv32_lw_ready (574 + i) 0 (by omega) rfl, trivial, trivial, trivial, trivial⟩
      · simp only [opsC, opsReady, fastOpReady, hq2x10]
        exact ⟨bv32_sw_ready (984 + i) 0 (by
            rw [core1_imageBytes_eq]
            omega) (by omega) rfl,
          trivial, trivial, trivial, trivial⟩
    have hB22 :=
      (Core1Pure.of_straight cid _ 0x508 0x524 _ s hC22.1 hC22.2.1 hC22.2.2 hpc0
        hReady22).castPost' (by
      rw [show ([.lw .x14 .x11 0#32, .and_ .x14 .x14 .x8, .add .x13 .x13 .x14, .sltu .x9 .x13 .x14,
          .add .x13 .x13 .x5, .sltu .x14 .x13 .x5, .add .x5 .x9 .x14, .sw .x13 .x10 0#32,
          .addi .x10 .x10 4#32, .addi .x11 .x11 4#32,
            .addi .x12 .x12 0xffffffff#32] : List FastOp) =
          opsA ++ (opsB ++ opsC) from rfl, execOpsPure_append, ← hq1, execOpsPure_append, ← hq2,
            ← hq3])
    have hq3F : RegsFrame [.x10, .x11, .x12] q3 q2 := hq3 ▸ execOpsPure_getR_frame _ q2 _ rfl
    have hq3St : q3.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ q3.getR .x8 = mask ∧
        q3.getR .x10 = BitVec.ofNat 32 (4 * (984 + (i + 1))) ∧
        q3.getR .x11 = BitVec.ofNat 32 (4 * (574 + (i + 1))) ∧
        q3.getR .x12 = BitVec.ofNat 32 (8 - (i + 1)) ∧ q3.getR .x5 = cyOut ∧
        q3.mem = (s.writeMem (BitVec.ofNat 10 (984 + i)) sum2).mem ∧ FifosEq q3 s := by
      have hx2 :=
        (hq3F .x2 (by decide)).trans
          ((hq2F .x2 (by decide)).trans ((hq1F .x2 (by decide)).trans hspI))
      have hx8 :=
        (hq3F .x8 (by decide)).trans
          ((hq2F .x8 (by decide)).trans ((hq1F .x8 (by decide)).trans hx8I))
      have hx5 := (hq3F .x5 (by decide)).trans hq2St.2.1
      have hq2x11 := (hq2F .x11 (by decide)).trans ((hq1F .x11 (by decide)).trans hx11I)
      have hq2x12 := (hq2F .x12 (by decide)).trans ((hq1F .x12 (by decide)).trans hx12I)
      refine ⟨hx2, hx8, ?_, ?_, ?_, hx5, ?_,
        (hq3 ▸ execOpsPure_fifos_of_noFifo _ q2 rfl).trans hq2St.2.2.2⟩
      · rw [hq3]
        dsimp only [opsC]
        fstep
        rw [hq2x10, show 984 + (i + 1) = (984 + i) + 1 by omega]
        exact bv32_ptr_add (984 + i) 1 (by omega)
      · rw [hq3]
        dsimp only [opsC]
        fstep
        rw [hq2x11, show 574 + (i + 1) = (574 + i) + 1 by omega]
        exact bv32_ptr_add (574 + i) 1 (by omega)
      · rw [hq3]
        dsimp only [opsC]
        fstep
        rw [hq2x12, show 8 - (i + 1) = 8 - i - 1 by omega]
        exact bv32_dec_ofNat 8 i hi (by decide)
      · funext a
        rw [hq3]
        dsimp only [opsC]
        fstep
        simp only [core1_mem_writeMem_ite, hq2x10, hSwIdx, hq2St.1, hq2St.2.2.1]
    have hNewSum : limbs32Val ((List.range (i + 1)).map fun j =>
        q3.mem (BitVec.ofNat 10 (984 + j))) + cyOut.toNat * 2 ^ (32 * (i + 1)) =
        limbs32Val (r.take (i + 1)) +
          (if isOdd then 0 else limbs32Val (oneCoreConstLWords.take (i + 1))) := by
      have hmap : (List.range (i + 1)).map (fun j => q3.mem (BitVec.ofNat 10 (984 + j))) =
          ((List.range i).map fun j => s.mem (BitVec.ofNat 10 (984 + j))) ++ [sum2] := by
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun j hj => ?_
          have hj' := List.mem_range.mp hj
          rw [hq3St.2.2.2.2.2.2.1, core1_mem_writeMem_ite,
            ite_eq_right
              (fun h =>
                absurd h
                  (bv10_ne (by omega : 984 + j < 1024) (by omega : 984 + i < 1024) (by omega)))]
        · rw [hq3St.2.2.2.2.2.2.1, core1_mem_writeMem_ite]
          simp
      rw [hmap, limbs32Val_append_singleton, List.length_map, List.length_range,
        limbs32Val_take_succ r i (by omega),
        limbs32Val_take_succ oneCoreConstLWords i (by
            rw [oneCoreConstLWords_len]
            omega)]
      have hpow : (2 : Nat) ^ (32 * (i + 1)) = 2 ^ 32 * 2 ^ (32 * i) := by
        rw [show 32 * (i + 1) = 32 + 32 * i by omega, Nat.pow_add]
      have hLmVal : wLm.toNat = if isOdd then 0 else wL.toNat := by
        dsimp only [wLm]
        by_cases ho : isOdd = true <;> simp [ho]
      have hc2 := hCarry.2
      dsimp only [sum2, sum1, cyOut, cy1, cy2] at hc2 ⊢
      rw [hpow, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul, hc2, hLmVal]
      dsimp only [wL]
      by_cases ho : isOdd = true <;>
        simp only [ho, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hSum ⊢ <;>
        ( simp only [Nat.add_mul]
          omega )
    have hq3Fm : ∀ a : BitVec 10, a.toNat < 984 ∨ 984 + (i + 1) ≤ a.toNat → q3.mem a = fs.mem a :=
      fun a ha => by
        rw [hq3St.2.2.2.2.2.2.1, core1_mem_writeMem_ite, ite_eq_right (fun h => by
          rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
          omega)]
        exact hFm a (by omega)
    have hBr := core1_single_op_step cid 46 (by decide) 0x524 (.bne .x12 .x0 0xffffffe2#32) 2
      { q3 with pc := 0x00000524#32 } rfl rfl rfl trivial
    rw [execFastOp_bne_countdown cid .x12 0xffffffe2#32 0x524 0x526 0x506 8 i 2 q3
      hq3St.2.2.2.2.1 hi (by decide) rfl rfl] at hBr
    by_cases hlt7 : i < 7
    · have hne8 : i + 1 ≠ 8 := by omega
      simp only [hne8, ↓reduceIte] at hBr
      have hdrop : r.drop (min (i + 1) 8) = r.getD (i + 1) 0#32 :: r.drop (min (i + 2) 8) := by
        rw [show min (i + 1) 8 = i + 1 by omega, show min (i + 2) 8 = i + 2 by omega,
          List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hPop := core1_single_op_step cid 45 (by decide) 0x506 (.fifoPop .x13 0) 2
        { q3 with pc := 0x00000506#32 } rfl rfl rfl (by
          simp only [fastOpReady, getFifo_0, hq3St.2.2.2.2.2.2.2.1, BioFifo.readable, hf0I, hdrop]
          rfl)
      refine ⟨_, by
          simp only [core1OddAdjStepPcs, hlt7, ↓reduceIte]
          exact (hB22.trans hBr).trans hPop,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [execFastOp]
        simp only [show i + 1 < 8 by omega, ↓reduceIte]
        decide
      · fstep
        exact hq3St.1
      · fstep
        exact hq3St.2.1
      · fstep
        exact hq3St.2.2.1
      · fstep
        exact hq3St.2.2.2.1
      · fstep
        exact hq3St.2.2.2.2.1
      · intro _
        fstep
        simp only [hq3St.2.2.2.2.2.2.2.1, BioFifo.pop, hf0I, hdrop]
      · fstep
        rw [hq3St.2.2.2.2.2.1]
        exact hCarry.1
      · fstep
        rw [hq3St.2.2.2.2.2.1]
        exact hNewSum
      · intro a ha
        fstep
        exact hq3Fm a ha
      · fstep
        simp only [hq3St.2.2.2.2.2.2.2.1, BioFifo.pop, hf0I, hdrop]
      · fstep
        exact hq3St.2.2.2.2.2.2.2.2.1.trans hf1I
      · fstep
        exact hq3St.2.2.2.2.2.2.2.2.2.1.trans hf2I
      · fstep
        exact hq3St.2.2.2.2.2.2.2.2.2.2.trans hf3I
    · have hi8 : i + 1 = 8 := by omega
      simp only [hi8, ↓reduceIte] at hBr
      refine ⟨{ q3 with pc := 0x00000526#32 },
        by
          simp only [core1OddAdjStepPcs, hlt7, ↓reduceIte, List.append_nil]
          exact hB22.trans hBr,
        by simp only [show ¬(i + 1 < 8) by omega, ↓reduceIte],
        hq3St.1, hq3St.2.1, hq3St.2.2.1, hq3St.2.2.2.1, hq3St.2.2.2.2.1,
        fun h => absurd h (by omega), hq3St.2.2.2.2.2.1.symm ▸ hCarry.1,
        hq3St.2.2.2.2.2.1.symm ▸ hNewSum, hq3Fm,
        by rw [f0_with_pc, hq3St.2.2.2.2.2.2.2.1, hf0I, show min (i + 1) 8 = 8 by omega,
             show min (i + 2) 8 = 8 by omega],
        hq3St.2.2.2.2.2.2.2.2.1.trans hf1I, hq3St.2.2.2.2.2.2.2.2.2.1.trans hf2I,
        hq3St.2.2.2.2.2.2.2.2.2.2.trans hf3I⟩
  have hLoop : ∀ k ≤ 8,
      ∃ s', Core1Pure cid ((List.range k).flatMap core1OddAdjStepPcs) s1 s' ∧ Inv k s' := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨s1, Core1Pure.refl cid s1, rfl, hs1R.1, hs1R.2.1, hs1R.2.2.1, hs1R.2.2.2.1,
        hs1R.2.2.2.2.1,
        fun _ => hs1R.2.2.2.2.2.1,
        by
          rw [hs1R.2.2.2.2.2.2.1]
          decide,
        by simp [hs1R.2.2.2.2.2.2.1, limbs32Val], fun a _ => congrFun hs1R.2.2.2.2.2.2.2.1 a,
        by
          rw [hs1R.2.2.2.2.2.2.2.2.1, hf0]
          rfl,
        hs1R.2.2.2.2.2.2.2.2.2.1,
        hs1R.2.2.2.2.2.2.2.2.2.2.1, hs1R.2.2.2.2.2.2.2.2.2.2.2⟩
    | succ k ih =>
      intro hk
      have ⟨sA, hEA, hIA⟩ := ih (by omega)
      have ⟨sB, hEB, hIB⟩ := hStep k (by omega) sA hIA
      refine ⟨sB, ?_, hIB⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hEA.trans hEB
  have ⟨fs', hEx8, h'pc, h'sp, _, _, _, _, _, h'cLe, h'Sum, h'Fm, h'f0, h'f1, h'f2, h'f3⟩ :=
    hLoop 8 (Nat.le_refl 8)
  have hMem8 : memVal8 fs' 984 = edOddAdjust (limbs32Val r) := by
    have hSl : (List.range 8).map (fun j => fs'.mem (BitVec.ofNat 10 (984 + j))) =
      memSlice8 fs' 984 := rfl
    rw [hSl, List.take_of_length_le (by omega : r.length ≤ 8),
      List.take_of_length_le (by
          rw [oneCoreConstLWords_len]
          exact Nat.le_refl 8),
      oneCore_rodata_constL_eq] at h'Sum
    have hAdj : limbs32Val r + (if isOdd then 0 else edL) = edOddAdjust (limbs32Val r) := by
      dsimp only [isOdd, edOddAdjust]
      by_cases ho : limbs32Val r % 2 = 1 <;> simp [ho]
    rw [hAdj] at h'Sum
    have hLt := (edOddAdjust_props hValid).1
    have hMvLt : memVal8 fs' 984 < 2 ^ 256 := memVal8_lt fs' 984
    dsimp only [memVal8] at hMvLt ⊢
    omega
  exact ⟨fs', (hPre.trans hJ).trans hEx8, by simpa using h'pc, h'sp, hMem8,
    fun a ha => h'Fm a (by omega),
    core1ImemOk_of_slot (lo := 984) him (by decide) (fun a ha => h'Fm a (by omega)),
    by
      rw [h'f0]
      simp [List.drop_eq_nil_iff, hrL],
    h'f1,
    h'f2,
    h'f3⟩

private theorem memVal8_limb_eq (fs : FastState) (baseW : Nat) (j : Nat) (hj : j < 8) :
    fs.mem (BitVec.ofNat 10 (baseW + j)) = BitVec.ofNat 32 (memVal8 fs baseW / 2 ^ (32 * j)) := by
  have h1 : ∀ (ws : List (BitVec 32)) (i : Nat), i < ws.length →
      ws.getD i 0#32 = BitVec.ofNat 32 (limbs32Val ws / 2 ^ (32 * i)) := by
    intro ws
    induction ws with
    | nil =>
      intro i hi
      simp at hi
    | cons x xs ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one, limbs32Val]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
      | succ i =>
        simp only [List.getD_cons_succ, limbs32Val]
        have hpow : 2 ^ (32 * (i + 1)) = 2 ^ 32 * 2 ^ (32 * i) := by
          rw [show 32 * (i + 1) = 32 + 32 * i by omega, Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt x.isLt, Nat.zero_add]
        exact ih i (by simpa using hi)
  have h := h1 (memSlice8 fs baseW) j (by
    simp [memSlice8]
    omega)
  have hget : (memSlice8 fs baseW).getD j 0#32 = fs.mem (BitVec.ofNat 10 (baseW + j)) := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rwa [hget] at h

private theorem bv32_shr1_or_shl31 (A j : Nat) :
    ((BitVec.ofNat 32 (A / 2 ^ (32 * j)) >>> 1) ||| (BitVec.ofNat 32 (A / 2 ^ (32 * (j +
      1))) <<< 31)) =
      BitVec.ofNat 32 ((A / 2) / 2 ^ (32 * j)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hi, decide_true, Bool.true_and]
  by_cases hi31 : i < 31
  · have hdiv : A / 2 ^ (32 * j) / 2 ^ (1 + i) = A / 2 / 2 ^ (32 * j) / 2 ^ i := by
      simp only [Nat.div_div_eq_div_mul]
      rw [show 2 ^ (32 * j) * 2 ^ (1 + i) = 2 * 2 ^ (32 * j) * 2 ^ i by
        rw [Nat.pow_add, Nat.pow_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (32 * j)) 2]]
    simp only [hi31, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
      show 1 + i < 32 by omega, Bool.true_and, hdiv]
  · have hiEq : i = 31 := by omega
    subst hiEq
    have hdiv : A / 2 ^ (32 * (j + 1)) / 2 ^ 0 = A / 2 / 2 ^ (32 * j) / 2 ^ 31 := by
      simp only [Nat.div_div_eq_div_mul, Nat.pow_zero, Nat.mul_one]
      rw [show 2 ^ (32 * (j + 1)) = 2 * 2 ^ (32 * j) * 2 ^ 31 by
        rw [show 32 * (j + 1) = 32 * j + 32 by omega, Nat.pow_add,
          show (32 : Nat) = 1 + 31 from rfl, Nat.pow_add, Nat.pow_one,
          ← Nat.mul_assoc, Nat.mul_comm (2 ^ (32 * j)) 2]]
    have hlt31 : ¬ ((31 : Nat) < 31) := Nat.lt_irrefl 31
    have hlt32 : ¬ (1 + 31 < 32) := by omega
    simp only [hlt31, hlt32, decide_false, Bool.false_and, Bool.false_or, Bool.not_false,
      Bool.true_and, Nat.sub_self, show (0 : Nat) < 32 by decide, decide_true, hdiv]

theorem core1_k_shr_spec (cid : CoreId) (fs : FastState) (r : Nat)
    (hValid : ValidCombScalar r)
    (hpc : fs.pc = 0x00000526#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hAdj : memVal8 fs 984 = edOddAdjust r) :
    ∃ fs', Core1Pure cid core1KShrPcs fs fs' ∧
      fs'.pc = 0x00000540#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (∀ j < 8, fs'.mem (BitVec.ofNat 10 (984 + j)) =
        BitVec.ofNat 32 (edCombKey r / 2 ^ (32 * j))) ∧
      (∀ a : BitVec 10, a.toNat < 984 ∨ 993 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hC23 := cert_ed_blk 23 (by decide) _ _ _ _ rfl
  have hC24 := cert_ed_blk 24 (by decide) _ _ _ _ rfl
  have hPre := Core1Pure.of_straight cid _ 0x526 0x52e _ fs hC23.1 hC23.2.1 hC23.2.2 hpc (by
    simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hsp]
    exact ⟨trivial, bv32_sw_ready 984 32 (core1_imageBytes_eq ▸ by decide) (by decide) rfl,
      trivial, trivial, trivial⟩)
  obtain ⟨s0a, hs0a⟩ : ∃ x, x = execOpsPure [.addi .x13 .x0 1#32, .sw .x13 .x2 0x20#32,
      .add .x10 .x0 .x2, .addi .x9 .x0 8#32] fs := ⟨_, rfl⟩
  let s0 : FastState := { s0a with pc := 0x0000052e#32 }
  replace hPre : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x526 4)) fs s0 :=
    hPre.castPost' (by rw [← hs0a])
  let A : Nat := edOddAdjust r + 2 ^ 256
  have hAdiv2 : A / 2 = edCombKey r := by
    have := (edCombKey_props hValid).2.2
    dsimp only [A]
    omega
  have hIdx32 : (BitVec.ofNat 32 (4 * 984) + 0x20#32).extractLsb' 2 10 = BitVec.ofNat 10 992 :=
    extractWordIdx_add 984 8 (by decide)
  have hs0Mem : ∀ a, s0.mem a = if a = BitVec.ofNat 10 992 then 1#32 else fs.mem a := fun a => by
    dsimp only [s0]
    rw [hs0a]
    fstep
    simp only [core1_mem_writeMem_ite, mem_setR, hsp, hIdx32]
  have hs0Word : ∀ j < 9,
    s0.mem (BitVec.ofNat 10 (984 + j)) = BitVec.ofNat 32 (A / 2 ^ (32 * j)) := by
    intro j hj
    rw [hs0Mem]
    by_cases hj8 : j < 8
    · rw [ite_eq_right (fun h =>
        absurd h (bv10_ne (by omega : 984 + j < 1024) (by decide : 992 < 1024) (by omega))),
        memVal8_limb_eq fs 984 j hj8, hAdj]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, A]
      have hpow : 2 ^ 256 = 2 ^ (32 * (8 - j)) * 2 ^ (32 * j) := by
        rw [← Nat.pow_add, show 32 * (8 - j) + 32 * j = 256 by omega]
      have hmul : 2 ^ (32 * (8 - j)) = 2 ^ 32 * 2 ^ (32 * (7 - j)) := by
        rw [← Nat.pow_add, show 32 + 32 * (7 - j) = 32 * (8 - j) by omega]
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), hmul, Nat.add_mul_mod_self_left]
    · have hjEq : j = 8 := by omega
      subst hjEq
      simp only [eq_self, ↓reduceIte]
      have hLt := (edOddAdjust_props hValid).1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, A]
      rw [show 32 * 8 = 256 by decide, Nat.add_div_right _ (Nat.pow_pos (by omega)),
        Nat.div_eq_of_lt hLt, Nat.zero_add]
  let Inv (i : Nat) (s : FastState) : Prop :=
    s.pc = BitVec.ofNat 32 (if i = 8 then 0x540 else 0x52e) ∧
    s.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ s.getR .x10 = BitVec.ofNat 32 (4 * (984 + i)) ∧
    s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    (∀ j < i, s.mem (BitVec.ofNat 10 (984 + j)) = BitVec.ofNat 32 (edCombKey r / 2 ^ (32 * j))) ∧
    (∀ j, i ≤ j → j < 9 → s.mem (BitVec.ofNat 10 (984 + j)) = BitVec.ofNat 32 (A / 2 ^ (32 * j))) ∧
    (∀ a : BitVec 10, a.toNat < 984 ∨ 993 ≤ a.toNat → s.mem a = fs.mem a) ∧ FifosEq s fs
  have hStep : ∀ i < 8, ∀ s, Inv i s → ∃ s',
    Core1Pure cid core1KShrStepPcs s s' ∧ Inv (i + 1) s' := by
    intro i hi s ⟨hpcI, hspI, hx10I, hx9I, hDone, hRem, hFm, hfI⟩
    have hpc0 : s.pc = 0x0000052e#32 := by simpa [show i ≠ 8 by omega] using hpcI
    have hI0 : (BitVec.ofNat 32 (4 * (984 + i)) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (984 + i) := by
      rw [extractWordIdx_add (984 + i) 0 (by omega), Nat.add_zero]
    have hI4 : (BitVec.ofNat 32 (4 * (984 + i)) + 4#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (984 + (i + 1)) := by
      rw [extractWordIdx_add (984 + i) 1 (by omega), Nat.add_assoc]
    have hNewW : ((s.mem (BitVec.ofNat 10 (984 + i)) >>> 1) |||
        (s.mem (BitVec.ofNat 10 (984 + (i + 1))) <<< 31)) =
          BitVec.ofNat 32 (edCombKey r / 2 ^ (32 * i)) := by
      rw [hRem i (Nat.le_refl i) (by omega), hRem (i + 1) (by omega) (by omega),
        bv32_shr1_or_shl31, hAdiv2]
    let opsA : List FastOp :=
      [.lw .x13 .x10 0#32, .lw .x14 .x10 4#32, .srli .x13 .x13 1, .slli .x14 .x14 31]
    let opsB : List FastOp :=
      [.or_ .x13 .x13 .x14, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32]
    obtain ⟨q1, hq1⟩ : ∃ x, x = execOpsPure opsA s := ⟨_, rfl⟩
    obtain ⟨q2, hq2⟩ : ∃ x, x = execOpsPure opsB q1 := ⟨_, rfl⟩
    have hq1F : RegsFrame [.x13, .x14] q1 s := hq1 ▸ execOpsPure_getR_frame _ s _ rfl
    have hq1St : q1.getR .x13 = s.mem (BitVec.ofNat 10 (984 + i)) >>> 1 ∧
        q1.getR .x14 = s.mem (BitVec.ofNat 10 (984 + (i + 1))) <<< 31 ∧
        q1.mem = s.mem ∧ FifosEq q1 s := by
      refine ⟨?_, ?_, hq1 ▸ execOpsPure_mem_of_noMem _ s rfl,
        hq1 ▸ execOpsPure_fifos_of_noFifo _ s rfl⟩
      all_goals
        rw [hq1]
        dsimp only [opsA]
        fstep
      · simp only [hx10I, hI0]
      · simp only [hx10I, hI4]
    have hReady24 : opsReady ed25519_1core.imageBytes (opsA ++ opsB) s := by
      rw [opsReady_append, ← hq1]
      refine ⟨?_, ?_⟩
      · simp only [opsA, opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq,
          ↓reduceIte, hx10I]
        exact ⟨bv32_lw_ready (984 + i) 0 (by omega) rfl, bv32_lw_ready (984 + i) 4 (by omega) rfl,
          trivial, trivial, trivial⟩
      · simp only [opsB, opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq,
          ↓reduceIte,
          hq1F .x10 (by decide), hx10I]
        exact ⟨trivial, bv32_sw_ready (984 + i) 0 (by
            rw [core1_imageBytes_eq]
            omega) (by omega) rfl,
          trivial, trivial, trivial⟩
    have hB24 :=
      (Core1Pure.of_straight cid _ 0x52e 0x53e _ s hC24.1 hC24.2.1 hC24.2.2 hpc0
        hReady24).castPost' (by
      rw [show ([.lw .x13 .x10 0#32, .lw .x14 .x10 4#32, .srli .x13 .x13 1, .slli .x14 .x14 31,
          .or_ .x13 .x13 .x14, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32,
            .addi .x9 .x9 0xffffffff#32] : List FastOp) =
          opsA ++ opsB from rfl, execOpsPure_append, ← hq1, ← hq2])
    have hq2F : RegsFrame [.x13, .x10, .x9] q2 q1 := hq2 ▸ execOpsPure_getR_frame _ q1 _ rfl
    have hq2x10 : q2.getR .x10 = BitVec.ofNat 32 (4 * (984 + (i + 1))) := by
      rw [hq2]
      dsimp only [opsB]
      fstep
      rw [hq1F .x10 (by decide), hx10I, show 984 + (i + 1) = (984 + i) + 1 by omega]
      exact bv32_ptr_add (984 + i) 1 (by omega)
    have hq2x9 : q2.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := by
      rw [hq2]
      dsimp only [opsB]
      fstep
      rw [hq1F .x9 (by decide), hx9I, show 8 - (i + 1) = 8 - i - 1 by omega]
      exact bv32_dec_ofNat 8 i hi (by decide)
    have hq2Mem : ∀ a, q2.mem a =
        if a = BitVec.ofNat 10 (984 + i) then BitVec.ofNat 32
          (edCombKey r / 2 ^ (32 * i)) else s.mem a :=
      fun a => by
        rw [hq2]
        dsimp only [opsB]
        fstep
        simp only [core1_mem_writeMem_ite, mem_setR, hq1F .x10 (by decide), hx10I, hI0,
          hq1St.1, hq1St.2.1, hNewW, hq1St.2.2.1]
    have hBr := core1_single_op_step cid 47 (by decide) 0x53e (.bne .x9 .x0 0xfffffff0#32) 2
      { q2 with pc := 0x0000053e#32 } rfl rfl rfl trivial
    rw [execFastOp_bne_countdown cid .x9 0xfffffff0#32 0x53e 0x540 0x52e 8 i 2 q2
      hq2x9 hi (by decide) rfl rfl] at hBr
    refine ⟨_, hB24.trans hBr, rfl,
      (hq2F .x2 (by decide)).trans ((hq1F .x2 (by decide)).trans hspI),
      hq2x10, hq2x9, ?_, ?_, ?_,
      ((hq2 ▸ execOpsPure_fifos_of_noFifo _ q1 rfl).trans hq1St.2.2.2).trans hfI⟩
    · intro j hj
      rw [mem_with_pc, hq2Mem]
      by_cases hji : j = i
      · subst hji
        simp
      · rw [ite_eq_right (fun h =>
          absurd h (bv10_ne (by omega : 984 + j < 1024) (by omega : 984 + i < 1024) (by omega)))]
        exact hDone j (by omega)
    · intro j hj1 hj2
      rw [mem_with_pc, hq2Mem,
        ite_eq_right
          (fun h =>
            absurd h (bv10_ne (by omega : 984 + j < 1024) (by omega : 984 + i < 1024) (by omega)))]
      exact hRem j (by omega) hj2
    · intro a ha
      rw [mem_with_pc, hq2Mem, ite_eq_right (fun h => by
        rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega)]
      exact hFm a ha
  have hLoop : ∀ k ≤ 8, ∃ s',
      Core1Pure cid (List.replicate k core1KShrStepPcs).flatten s0 s' ∧ Inv k s' := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨s0, Core1Pure.refl cid s0, rfl, ?_, ?_, ?_, fun _ h => absurd h (by omega),
        fun j _ hj => hs0Word j hj, fun a ha => by
          rw [hs0Mem, ite_eq_right (fun h => by
              rw [h, BitVec.toNat_ofNat] at ha
              omega)],
        by
          dsimp only [s0]
          rw [hs0a]
          exact (FifosEq.of_with_pc _ _).trans (execOpsPure_fifos_of_noFifo _ fs rfl)⟩
      all_goals
        dsimp only [s0]
        rw [hs0a]
        fstep
        try exact hsp
    | succ k ih =>
      intro hk
      have ⟨sA, hEA, hIA⟩ := ih (by omega)
      have ⟨sB, hEB, hIB⟩ := hStep k (by omega) sA hIA
      refine ⟨sB, ?_, hIB⟩
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact hEA.trans hEB
  have ⟨fs', hEx, hInv⟩ := hLoop 8 (Nat.le_refl 8)
  exact ⟨fs', hPre.trans hEx, hInv.1, hInv.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.2.1,
    hInv.2.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.2.2.1,
    hInv.2.2.2.2.2.2.2.2.2.2⟩

private theorem push_k_step (cid : CoreId) (s : FastState) (wIdx rem : Nat)
    (hw : wIdx < 8) (hrem : 1 ≤ rem) (hremLe : rem ≤ 8)
    (hpc : s.pc = 0x00000544#32)
    (hsp : s.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (ha0 : s.getR .x10 = BitVec.ofNat 32 (4 * (984 + wIdx)))
    (hx8 : s.getR .x8 = BitVec.ofNat 32 rem)
    (hf0 : s.f0.entries.length ≤ 8) :
    ∃ s', Core1Pure cid (core1PushKStepPcs (decide (wIdx < 2))) s s' ∧
      s'.pc = (if 1 < rem then 0x00000544#32 else 0x00000554#32) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      s'.getR .x10 = BitVec.ofNat 32 (4 * (984 + if 2 ≤ wIdx then wIdx - 2 else 6)) ∧
      s'.getR .x8 = BitVec.ofNat 32 (rem - 1) ∧
      s'.f0.entries = s.f0.entries ++ [s.mem (BitVec.ofNat 10 (984 + wIdx))] ∧
      s'.mem = s.mem ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  have hC26 := cert_ed_blk 26 (by decide) _ _ _ _ rfl
  have hIdx : (BitVec.ofNat 32 (4 * (984 + wIdx)) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (984 + wIdx) := by
    rw [extractWordIdx_add (984 + wIdx) 0 (by omega), Nat.add_zero]
  have hB26 := Core1Pure.of_straight cid _ 0x544 0x54c _ s hC26.1 hC26.2.1 hC26.2.2 hpc (by
    simp only [opsReady, execOpPure, fastOpReady, f0_setR, getFifo_0, ha0]
    exact ⟨bv32_lw_ready (984 + wIdx) 0 (by omega) rfl, bioFifo_writable_of_lt hf0,
      trivial, trivial, trivial⟩)
  obtain ⟨t1a, ht1a⟩ : ∃ x, x = execOpsPure [.lw .x14 .x10 0#32, .fifoPush 0 .x14,
      .addi .x10 .x10 0xfffffff8#32, .addi .x8 .x8 0xffffffff#32] s := ⟨_, rfl⟩
  replace hB26 := hB26.castPost' (s₂ := { t1a with pc := 0x0000054c#32 }) (by rw [← ht1a])
  have ht1x2 : t1a.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [ht1a]
    fstep
    exact hsp
  have ht1x10 : t1a.getR .x10 = BitVec.ofNat 32 (4 * (984 + wIdx - 2)) := by
    rw [ht1a]
    fstep
    rw [ha0]
    exact bv32_ptr_sub (984 + wIdx) 2 (by omega) (by omega)
  have ht1x8 : t1a.getR .x8 = BitVec.ofNat 32 (rem - 1) := by
    rw [ht1a]
    fstep
    rw [hx8]
    simpa [show rem + 1 - 1 = rem by omega, show rem + 1 - (1 + 1) = rem - 1 by omega] using
      bv32_dec_ofNat (rem + 1) 1 (by omega) (by omega)
  have ht1f0 : t1a.f0.entries = s.f0.entries ++ [s.mem (BitVec.ofNat 10 (984 + wIdx))] := by
    rw [ht1a]
    fstep
    rw [ha0, hIdx]
    exact bioFifo_push_entries_ed (bioFifo_writable_of_lt hf0)
  have ht1mf : t1a.mem = s.mem ∧ t1a.f1 = s.f1 ∧ t1a.f2 = s.f2 ∧ t1a.f3 = s.f3 := by
    rw [ht1a]
    fstep
    exact ⟨trivial, trivial, trivial, trivial⟩
  have hBge := core1_single_op_step cid 48 (by decide) 0x54c (.bge .x10 .x2 6#32) 4
    { t1a with pc := 0x0000054c#32 } rfl rfl rfl trivial
  have hSlt : (t1a.getR .x10).slt (t1a.getR .x2) = decide (¬ 2 ≤ wIdx) := by
    rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, decide_eq_true_iff, ht1x2, ht1x10,
      BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat]
    split <;> split <;> omega
  have hMid : ∃ t3 : FastState, Core1Pure cid (if 2 ≤ wIdx then [] else [0x00000550#32])
      (execFastOp cid {} (.bge .x10 .x2 6#32) 4 { t1a with pc := 0x0000054c#32 })
      { t3 with pc := 0x00000552#32 } ∧
      t3.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      t3.getR .x10 = BitVec.ofNat 32 (4 * (984 + if 2 ≤ wIdx then wIdx - 2 else 6)) ∧
      t3.getR .x8 = BitVec.ofNat 32 (rem - 1) ∧
      t3.f0.entries = s.f0.entries ++ [s.mem (BitVec.ofNat 10 (984 + wIdx))] ∧
      t3.mem = s.mem ∧ t3.f1 = s.f1 ∧ t3.f2 = s.f2 ∧ t3.f3 = s.f3 := by
    by_cases h2 : 2 ≤ wIdx
    · have hBgeEq : execFastOp cid {} (.bge .x10 .x2 6#32) 4 { t1a with pc := 0x0000054c#32 } =
          { t1a with pc := 0x00000552#32 } := by
        dsimp only [execFastOp]
        simp only [getR_with_pc, hSlt, h2]
        rfl
      refine ⟨t1a, by
          simp only [h2, ↓reduceIte, hBgeEq]
          exact Core1Pure.refl cid _,
        ht1x2,
        by
          simp only [h2, ↓reduceIte, show 984 + (wIdx - 2) = 984 + wIdx - 2 by omega]
          exact ht1x10,
        ht1x8, ht1f0, ht1mf.1, ht1mf.2.1, ht1mf.2.2.1, ht1mf.2.2.2⟩
    · have hBgeEq : execFastOp cid {} (.bge .x10 .x2 6#32) 4 { t1a with pc := 0x0000054c#32 } =
          { t1a with pc := 0x00000550#32 } := by
        dsimp only [execFastOp]
        simp only [getR_with_pc, hSlt, h2]
        rfl
      have hAdd := core1_single_op_step cid 49 (by decide) 0x550 (.addi .x10 .x2 0x18#32) 2
        { t1a with pc := 0x00000550#32 } rfl rfl rfl trivial
      let t3 := t1a.setR .x10 (t1a.getR .x2 + 0x18#32)
      refine ⟨t3, by
          simp only [h2, ↓reduceIte, hBgeEq]
          exact hAdd.castPost' (s₂ := { t3 with pc := 0x00000552#32 })
            (by
              dsimp only [execFastOp, t3]
              rw [getR_with_pc]
              cases t1a
              rfl),
        by
          dsimp only [t3]
          fstep
          exact ht1x2,
        by
          dsimp only [t3]
          fstep
          simp only [h2, ↓reduceIte, ht1x2]
          decide,
        by
          dsimp only [t3]
          fstep
          exact ht1x8,
        by
          dsimp only [t3]
          fstep
          exact ht1f0,
        by
          dsimp only [t3]
          fstep
          exact ht1mf.1,
        by
          dsimp only [t3]
          fstep
          exact ht1mf.2.1,
        by
          dsimp only [t3]
          fstep
          exact ht1mf.2.2.1,
        by
          dsimp only [t3]
          fstep
          exact ht1mf.2.2.2⟩
  rcases hMid with ⟨t3, hM, h3x2, h3x10, h3x8, h3f0, h3m, h3f1, h3f2, h3f3⟩
  have hBne := core1_single_op_step cid 50 (by decide) 0x552 (.bne .x8 .x0 0xfffffff2#32) 2
    { t3 with pc := 0x00000552#32 } rfl rfl rfl trivial
  rw [execFastOp_bne_countdown cid .x8 0xfffffff2#32 0x552 0x554 0x544 rem 0 2 t3
    (by simpa using h3x8) (by omega) (by omega) rfl rfl] at hBne
  have hPcs : ((fastBlockPcs (decodeRangeTree core1Tree 0x544 4) ++ [0x0000054c#32]) ++
      (if 2 ≤ wIdx then [] else [0x00000550#32])) ++ [0x00000552#32] =
      core1PushKStepPcs (decide (wIdx < 2)) := by
    dsimp only [core1PushKStepPcs]
    by_cases h2 : 2 ≤ wIdx
    · simp only [h2, show ¬(wIdx < 2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
    · simp only [h2, show wIdx < 2 by omega, decide_true, ↓reduceIte, List.append_assoc,
        List.cons_append, List.nil_append]
  refine ⟨{ t3 with pc := BitVec.ofNat 32 (if 0 + 1 = rem then 0x554 else 0x544) },
    hPcs ▸ (((hB26.trans hBge).trans hM).trans hBne), ?_, h3x2, h3x10, h3x8, h3f0,
    h3m, h3f1, h3f2, h3f3⟩
  by_cases h1 : 1 < rem
  · simp only [h1, show 0 + 1 ≠ rem by omega, ↓reduceIte]
  · simp only [h1, show 0 + 1 = rem by omega, ↓reduceIte]

private theorem push_k_half (cid : CoreId) (s : FastState) (b rem : Nat)
    (hb : b = 7 ∨ b = 6) (hrem : rem = 8 ∨ rem = 4)
    (hpc : s.pc = 0x00000544#32)
    (hsp : s.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (ha0 : s.getR .x10 = BitVec.ofNat 32 (4 * (984 + b)))
    (hx8 : s.getR .x8 = BitVec.ofNat 32 rem)
    (hf0 : s.f0.entries.length ≤ 4) :
    let half := core1PushKStepPcs false ++ core1PushKStepPcs false ++
      core1PushKStepPcs false ++ core1PushKStepPcs true
    ∃ s', Core1Pure cid half s s' ∧
      s'.pc = (if rem = 8 then 0x00000544#32 else 0x00000554#32) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      s'.getR .x10 = BitVec.ofNat 32 (4 * (984 + 6)) ∧
      s'.getR .x8 = BitVec.ofNat 32 (rem - 4) ∧
      s'.f0.entries = s.f0.entries ++ [s.mem (BitVec.ofNat 10 (984 + b)),
        s.mem (BitVec.ofNat 10 (984 + (b - 2))), s.mem (BitVec.ofNat 10 (984 + (b - 4))),
        s.mem (BitVec.ofNat 10 (984 + (b - 6)))] ∧
      s'.mem = s.mem ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  have ⟨s1, h1, h1pc, h1sp, h1a0, h1x8, h1f0, h1m, h1f1, h1f2, h1f3⟩ :=
    push_k_step cid s b rem (by omega) (by omega) (by omega) hpc hsp ha0 hx8 (by omega)
  have ⟨s2, h2, h2pc, h2sp, h2a0, h2x8, h2f0, h2m, h2f1, h2f2, h2f3⟩ :=
    push_k_step cid s1 (b - 2) (rem - 1) (by omega) (by omega) (by omega)
      (by simpa [show 1 < rem by omega] using h1pc) h1sp
      (by simpa [show 2 ≤ b by omega] using h1a0) h1x8 (by
          simp [h1f0]
          omega)
  have ⟨s3, h3, h3pc, h3sp, h3a0, h3x8, h3f0, h3m, h3f1, h3f2, h3f3⟩ :=
    push_k_step cid s2 (b - 4) (rem - 2) (by omega) (by omega) (by omega)
      (by simpa [show 1 < rem - 1 by omega] using h2pc) h2sp
      (by simpa [show 2 ≤ b - 2 by omega, show b - 2 - 2 = b - 4 by omega] using h2a0)
      (by simpa [show rem - 1 - 1 = rem - 2 by omega] using h2x8) (by
          simp [h2f0, h1f0]
          omega)
  have ⟨s4, h4, h4pc, h4sp, h4a0, h4x8, h4f0, h4m, h4f1, h4f2, h4f3⟩ :=
    push_k_step cid s3 (b - 6) (rem - 3) (by omega) (by omega) (by omega)
      (by simpa [show 1 < rem - 2 by omega] using h3pc) h3sp
      (by simpa [show 2 ≤ b - 4 by omega, show b - 4 - 2 = b - 6 by omega] using h3a0)
      (by simpa [show rem - 2 - 1 = rem - 3 by omega] using h3x8) (by
          simp [h3f0, h2f0, h1f0]
          omega)
  rw [decide_eq_false (by omega : ¬b < 2)] at h1
  rw [decide_eq_false (by omega : ¬b - 2 < 2)] at h2
  rw [decide_eq_false (by omega : ¬b - 4 < 2)] at h3
  rw [decide_eq_true (by omega : b - 6 < 2)] at h4
  exact ⟨s4, ((h1.trans h2).trans h3).trans h4,
    by
      rw [h4pc]
      rcases hrem with rfl | rfl <;> rfl,
    h4sp,
    by simpa [show ¬2 ≤ b - 6 by omega] using h4a0,
    by rw [h4x8, show rem - 3 - 1 = rem - 4 by omega],
    by simp [h4f0, h3f0, h2f0, h1f0, h3m, h2m, h1m],
    h4m.trans (h3m.trans (h2m.trans h1m)), h4f1.trans (h3f1.trans (h2f1.trans h1f1)),
    h4f2.trans (h3f2.trans (h2f2.trans h1f2)), h4f3.trans (h3f3.trans (h2f3.trans h1f3))⟩

theorem core1_push_k_spec (cid : CoreId) (fs : FastState) (k : Nat)
    (hpc : fs.pc = 0x00000540#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hMem : ∀ j < 8, fs.mem (BitVec.ofNat 10 (984 + j)) = BitVec.ofNat 32 (k / 2 ^ (32 * j)))
    (hf0 : fs.f0.entries = []) :
    let kw (j : Nat) : BitVec 32 := BitVec.ofNat 32 (k / 2 ^ (32 * j))
    ∃ fs', Core1Pure cid core1PushKPcs fs fs' ∧
      fs'.pc = 0x00000554#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      fs'.f0.entries = [kw 7, kw 5, kw 3, kw 1, kw 6, kw 4, kw 2, kw 0] ∧
      fs'.mem = fs.mem ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hC25 := cert_ed_blk 25 (by decide) _ _ _ _ rfl
  have hPre := Core1Pure.of_straight cid _ 0x540 0x544 _ fs hC25.1 hC25.2.1 hC25.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s0a, hs0a⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x1c#32, .addi .x8 .x0 8#32] fs :=
    ⟨_, rfl⟩
  let s0 : FastState := { s0a with pc := 0x00000544#32 }
  replace hPre := hPre.castPost' (s₂ := s0) (by rw [← hs0a])
  have hs0m : s0.mem = fs.mem := by
    dsimp only [s0]
    rw [mem_with_pc, hs0a]
    exact execOpsPure_mem_of_noMem _ fs rfl
  have hs0f : FifosEq s0 fs := by
    dsimp only [s0]
    rw [hs0a]
    exact (FifosEq.of_with_pc _ _).trans (execOpsPure_fifos_of_noFifo _ fs rfl)
  have ⟨s4, hA, h4pc, h4sp, h4a0, h4x8, h4f0, h4m, h4f1, h4f2, h4f3⟩ :=
    push_k_half cid s0 7 8 (.inl rfl) (.inl rfl) rfl
      (by
        dsimp only [s0]
        rw [hs0a]
        fstep
        exact hsp)
      (by
        dsimp only [s0]
        rw [hs0a]
        fstep
        rw [hsp]
        decide)
      (by
        dsimp only [s0]
        rw [hs0a]
        fstep)
      (by
        rw [hs0f.1, hf0]
        decide)
  have ⟨s8, hB, h8pc, h8sp, _, _, h8f0, h8m, h8f1, h8f2, h8f3⟩ :=
    push_k_half cid s4 6 4 (.inr rfl) (.inr rfl) h4pc h4sp h4a0 h4x8
      (by
        rw [h4f0, hs0f.1, hf0]
        simp)
  refine ⟨s8, (hPre.trans hA).trans hB, h8pc, h8sp, ?_,
    h8m.trans (h4m.trans hs0m), h8f1.trans (h4f1.trans hs0f.2.1),
    h8f2.trans (h4f2.trans hs0f.2.2.1), h8f3.trans (h4f3.trans hs0f.2.2.2)⟩
  rw [h8f0, h4f0, hs0f.1, hf0, h4m, hs0m,
    hMem 7 (by decide), hMem 5 (by decide), hMem 3 (by decide), hMem 1 (by decide),
    hMem 6 (by decide), hMem 4 (by decide), hMem 2 (by decide), hMem 0 (by decide)]
  rfl

/-! ## 4. Direct `j = 31` Init (`0x554..0x590`) & 32-Round Comb Loop (`0x592..0x5f6`) -/


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
