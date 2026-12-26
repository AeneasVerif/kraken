/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1Mul

/-!
# Complete Assembly-Level `fe_mul` / `fe_mul_ip` / `fe_sqr` Proofs (`Ed25519_1Bio.Core1MulSpec`)

Verifies `fe_mul` (`0x0ec`), `fe_mul_ip` (`0x0ea`), and `fe_sqr` (`0x0e8`) of
`ImageDataEd25519.ed25519_1core` via `Core1Pure`:
- Unrestricted 256-bit 8-word inputs `A, B < 2^256`,
- Arbitrary aliasing among `dstW`, `src1W`, `src2W` (provided disjoint from the 48-byte
  `[spW - 12 .. spW)` stack frame),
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

/-! ## 1. Closed PC Traces & Unpacked Block Certificates -/

def mulJ0Pcs : List (BitVec 32) :=
  fastBlockPcs core1MulJ0Blk ++ [0x00000412#32]

def mulPassLoopPcs : List (BitVec 32) :=
  fastBlockPcs core1MulP4xBlk ++ [0x0000025a#32] ++
  fastBlockPcs core1MulP4TailBlk ++ [0x000002c8#32] ++
  fastBlockPcs core1MulP4xBlk ++ [0x0000025a#32]

def mulPass1Pcs : List (BitVec 32) :=
  fastBlockPcs core1MulProBlk ++ [0x0000011e#32] ++ mulJ0Pcs ++ mulPassLoopPcs

def mulPass2Pcs : List (BitVec 32) :=
  [0x000002ca#32, 0x000002cc#32] ++ fastBlockPcs core1MulPass2Blk ++ [0x00000300#32] ++
  mulJ0Pcs ++ [0x00000302#32] ++ mulPassLoopPcs ++ [0x000002ca#32, 0x000002cc#32]

def mulReducePcs : List (BitVec 32) :=
  fastBlockPcs core1MulRedPreBlk ++
  (List.range 2).flatMap (fun _ => fastBlockPcs core1MulRed2xBlk ++ [0x00000380#32]) ++
  fastBlockPcs core1MulRedTailBlk ++ [0x000003de#32]

def feMulPcs : List (BitVec 32) := mulPass1Pcs ++ mulPass2Pcs ++ mulReducePcs
def feMulIpPcs : List (BitVec 32) := [0x000000ea#32] ++ feMulPcs
def feSqrPcs : List (BitVec 32) := [0x000000e8#32] ++ feMulIpPcs

private def mulProOps1a : List FastOp :=
  [.addi .x2 .x2 0xffffffd0#32, .fifoPush 2 .x11, .fifoPush 2 .x10, .fifoPush 2 .x1]

private def mulProOps1b : List FastOp :=
  [1, 2, 3, 4, 5, 6, 7].map fun k => .sw .x0 .x2 (BitVec.ofNat 32 (4 * k))

private def mulProOps2a : List FastOp :=
  [.lw .x8 .x11 0#32, .lw .x3 .x11 8#32, .lw .x4 .x11 12#32, .lw .x9 .x11 4#32]

private def mulProOps2b : List FastOp :=
  [.add .x11 .x0 .x2, .lw .x27 .x12 0#32, .mul .x13 .x8 .x27, .mulhu .x5 .x8 .x27,
   .sw .x13 .x11 0#32]

private def mulJ0Ops : List FastOp :=
  [.mul .x6 .x9 .x27, .mulhu .x14 .x9 .x27, .add .x6 .x6 .x5, .addi .x10 .x0 2#32,
   .sltu .x15 .x6 .x5, .mul .x7 .x3 .x27, .mulhu .x5 .x3 .x27, .add .x14 .x14 .x15,
   .add .x7 .x7 .x14, .sltu .x15 .x7 .x14, .mul .x26 .x4 .x27, .add .x5 .x5 .x15,
   .add .x26 .x26 .x5, .sltu .x15 .x26 .x5, .mulhu .x5 .x4 .x27, .add .x5 .x5 .x15]

private def mulP4xOps : List FastOp :=
  core1P2StepOps 4#32 4#32 .x6 .x7 .x26 .x5 ++
  core1P2StepOps 8#32 8#32 .x7 .x26 .x5 .x6 ++
  core1P2StepOps 12#32 12#32 .x26 .x5 .x6 .x7 ++ [.addi .x10 .x10 0xffffffff#32]

private def mulP4TailOps : List FastOp :=
  core1P2StepOps 16#32 16#32 .x5 .x6 .x7 .x26 ++
  [.addi .x12 .x12 16#32, .addi .x11 .x11 16#32]

def mulPass2Ops1a : List FastOp :=
  [.sw .x5 .x2 32#32, .sw .x6 .x2 36#32, .sw .x7 .x2 40#32, .sw .x26 .x2 44#32]

def mulPass2Ops1b : List FastOp :=
  [.fifoPop .x10 2, .lw .x8 .x10 16#32, .lw .x3 .x10 24#32, .lw .x4 .x10 28#32,
   .lw .x9 .x10 20#32]

def mulPass2Ops2a : List FastOp :=
  [.addi .x12 .x12 0xfffffff0#32, .lw .x27 .x12 0#32, .mul .x13 .x8 .x27, .mulhu .x5 .x8 .x27]

def mulPass2Ops2b : List FastOp :=
  [.lw .x14 .x11 0#32, .add .x13 .x13 .x14, .sltu .x15 .x13 .x14, .sw .x13 .x11 0#32,
   .add .x5 .x5 .x15]

def mulRedPreOps1a : List FastOp :=
  [.add .x3 .x0 .x5, .add .x27 .x0 .x6, .add .x6 .x0 .x7, .fifoPop .x10 2, .addi .x7 .x0 38#32]

def mulRedPreOps1b : List FastOp :=
  [.mul .x15 .x26 .x7, .mulhu .x5 .x26 .x7, .lw .x14 .x2 28#32,
   .add .x14 .x14 .x15, .sltu .x8 .x14 .x15, .add .x5 .x5 .x8]

def mulRedPreOps2a : List FastOp :=
  [.fifoPop .x1 2, .srli .x13 .x14 31, .slli .x5 .x5 1, .slli .x14 .x14 1, .or_ .x5 .x5 .x13]

def mulRedPreOps2b : List FastOp :=
  [.addi .x15 .x0 19#32, .srli .x14 .x14 1, .mul .x5 .x5 .x15, .add .x11 .x0 .x2,
   .add .x12 .x0 .x14, .addi .x8 .x0 2#32]

def mulRed2xOps : List FastOp :=
  core1RedBOps 0 ++ core1RedAOps 1 ++
  [.addi .x11 .x11 8#32, .addi .x10 .x10 8#32, .addi .x8 .x8 0xffffffff#32]

def mulRedTailOps : List FastOp :=
  core1RedRegAOps 4 0 .x3 ++ core1RedRegAOps 5 1 .x27 ++ core1RedRegAOps 6 2 .x6 ++
  [.add .x12 .x12 .x5, .sw .x12 .x10 12#32, .addi .x10 .x10 0xfffffff0#32, .addi .x2 .x2 48#32]

private theorem cert_blk_of (k : Nat) (hk : k < core1MulBlockSpecs.length)
    (off n endOff : Nat) (ops : List FastOp) (he : core1MulBlockSpecs[k] = (off, n, endOff, ops)) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes (decodeRangeTree core1Tree off n) = true ∧
    checkStraightBlock (decodeRangeTree core1Tree off n) off endOff = true ∧
    stripNops ((decodeRangeTree core1Tree off n).map fun e => e.2.1) = ops := by
  have h := core1_mul_spec_at k hk
  rwa [he] at h

private theorem cert_ctrl_of (k : Nat) (hk : k < core1MulCtrlSpecs.length)
    (e : FastEntry) (he : core1MulCtrlSpecs[k] = e) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [e] = true := by
  have h := core1_mul_ctrl_at k hk
  rwa [he] at h

private theorem cert_pro :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1MulProBlk = true ∧
    checkStraightBlock core1MulProBlk 0x0ec 0x11e = true ∧
    stripNops (core1MulProBlk.map fun e => e.2.1) =
      ((mulProOps1a ++ mulProOps1b) ++ mulProOps2a) ++ mulProOps2b :=
  cert_blk_of 0 (by decide) _ _ _ _ rfl

private theorem cert_j0 :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1MulJ0Blk = true ∧
    checkStraightBlock core1MulJ0Blk 0x3e0 0x412 = true ∧
    stripNops (core1MulJ0Blk.map fun e => e.2.1) = mulJ0Ops :=
  cert_blk_of 1 (by decide) _ _ _ _ rfl

private theorem cert_p4x :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1MulP4xBlk = true ∧
    checkStraightBlock core1MulP4xBlk 0x120 0x25a = true ∧
    stripNops (core1MulP4xBlk.map fun e => e.2.1) = mulP4xOps :=
  cert_blk_of 2 (by decide) _ _ _ _ rfl

private theorem cert_p4tail :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1MulP4TailBlk = true ∧
    checkStraightBlock core1MulP4TailBlk 0x25c 0x2c8 = true ∧
    stripNops (core1MulP4TailBlk.map fun e => e.2.1) = mulP4TailOps :=
  cert_blk_of 3 (by decide) _ _ _ _ rfl

theorem cert_pass2 :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1MulPass2Blk = true ∧
    checkStraightBlock core1MulPass2Blk 0x2d0 0x300 = true ∧
    stripNops (core1MulPass2Blk.map fun e => e.2.1) =
      ((mulPass2Ops1a ++ mulPass2Ops1b) ++ mulPass2Ops2a) ++ mulPass2Ops2b :=
  cert_blk_of 4 (by decide) _ _ _ _ rfl

theorem cert_redpre :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1MulRedPreBlk = true ∧
    checkStraightBlock core1MulRedPreBlk 0x304 0x33e = true ∧
    stripNops (core1MulRedPreBlk.map fun e => e.2.1) =
      ((mulRedPreOps1a ++ mulRedPreOps1b) ++ mulRedPreOps2a) ++ mulRedPreOps2b :=
  cert_blk_of 5 (by decide) _ _ _ _ rfl

theorem cert_red2x :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1MulRed2xBlk = true ∧
    checkStraightBlock core1MulRed2xBlk 0x33e 0x380 = true ∧
    stripNops (core1MulRed2xBlk.map fun e => e.2.1) = mulRed2xOps :=
  cert_blk_of 6 (by decide) _ _ _ _ rfl

theorem cert_redtail :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1MulRedTailBlk = true ∧
    checkStraightBlock core1MulRedTailBlk 0x382 0x3de = true ∧
    stripNops (core1MulRedTailBlk.map fun e => e.2.1) = mulRedTailOps :=
  cert_blk_of 7 (by decide) _ _ _ _ rfl

theorem cert_c0 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0e8, .add .x12 .x0 .x10,
    2)] = true := cert_ctrl_of 0 (by decide) _ rfl
theorem cert_c1 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0ea, .add .x11 .x0 .x10,
    2)] = true := cert_ctrl_of 1 (by decide) _ rfl
private theorem cert_c2 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x11e,
    .jal .x1 0x000002c2#32, 2)] = true := cert_ctrl_of 2 (by decide) _ rfl
private theorem cert_c3 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x25a,
    .beq .x10 .x0 0x00000070#32, 2)] = true := cert_ctrl_of 3 (by decide) _ rfl
private theorem cert_c4 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x2c8,
    .jal .x0 0xfffffe58#32, 2)] = true := cert_ctrl_of 4 (by decide) _ rfl
theorem cert_c5 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x2ca,
    .addi .x13 .x2 16#32, 2)] = true := cert_ctrl_of 5 (by decide) _ rfl
theorem cert_c6 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x2cc,
    .bne .x11 .x13 0x00000038#32, 4)] = true := cert_ctrl_of 6 (by decide) _ rfl
theorem cert_c7 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x300,
    .jal .x1 0x000000e0#32, 2)] = true := cert_ctrl_of 7 (by decide) _ rfl
theorem cert_c8 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x302,
    .jal .x0 0xfffffe1e#32, 2)] = true := cert_ctrl_of 8 (by decide) _ rfl
theorem cert_c9 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x380,
    .bne .x8 .x0 0xffffffbe#32, 2)] = true := cert_ctrl_of 9 (by decide) _ rfl
theorem cert_c10 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x3de,
    .jalr .x0 .x1 0#32, 2)] = true := cert_ctrl_of 10 (by decide) _ rfl
private theorem cert_c11 : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x412,
    .jalr .x0 .x1 0#32, 2)] = true := cert_ctrl_of 11 (by decide) _ rfl

/-! ## 2. Pure & Block Helpers -/

theorem Core1Pure.castPost {cid pcs fs s₁ s₂}
    (h : Core1Pure cid pcs fs s₁) (heq : s₁ = s₂) : Core1Pure cid pcs fs s₂ :=
  heq ▸ h

theorem bv10_ne_of_ne {x y : Nat} (hx : x < 1024) (hy : y < 1024) (h : x ≠ y) :
    BitVec.ofNat 10 x ≠ BitVec.ofNat 10 y := fun he => by
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  omega

private theorem bv32_mul_add_carry_exact (a y cin : BitVec 32) :
    let lo := a * y
    let hi := rvMulhu a y
    let s := lo + cin
    let c := if s < cin then 1#32 else 0#32
    let hi' := hi + c
    s.toNat + 2 ^ 32 * hi'.toNat = a.toNat * y.toNat + cin.toNat := by
  dsimp only
  have hm := bv32_mul_mulhu a y
  have ha := bv32_add_carry (a * y) cin
  have hprod : a.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt a.isLt) (Nat.le_sub_one_of_lt y.isLt)
  have hc : (if a * y + cin < cin then 1#32 else 0#32).toNat =
      if a * y + cin < cin then 1 else 0 := by split <;> rfl
  have hhi : (rvMulhu a y).toNat ≤ 2 ^ 32 - 2 := by omega
  have hcLe : (if a * y + cin < cin then 1 else 0) ≤ 1 := by split <;> omega
  have hsum : (rvMulhu a y + (if a * y + cin < cin then 1#32 else 0#32)).toNat =
      (rvMulhu a y).toNat + (if a * y + cin < cin then 1 else 0) := by
    rw [BitVec.toNat_add, hc, Nat.mod_eq_of_lt (by omega)]
  rw [hsum]
  generalize (rvMulhu a y).toNat = H at hm ⊢
  generalize (a * y).toNat = L at hm ha ⊢
  generalize (a * y + cin).toNat = S at ha ⊢
  generalize (if a * y + cin < cin then 1 else 0) = C at ha ⊢
  omega

theorem core1_mul_j0_spec (cid : CoreId) (fs : FastState) (retPc : BitVec 32)
    (hpc : fs.pc = 0x000003e0#32)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid mulJ0Pcs fs fs' ∧
      fs'.pc = retPc ∧
      fs'.getR .x10 = 2#32 ∧
      limbs32Val [fs'.getR .x6, fs'.getR .x7, fs'.getR .x26, fs'.getR .x5] =
        (fs.getR .x5).toNat +
        limbs32Val [fs.getR .x9, fs.getR .x3, fs.getR .x4] * (fs.getR .x27).toNat ∧
      (∀ r, r ∈ [.x2, .x1, .x8, .x9, .x3, .x4, .x11, .x12, .x27] → fs'.getR r = fs.getR r) ∧
      fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hB := Core1Pure.of_straight cid core1MulJ0Blk 0x3e0 0x412 mulJ0Ops fs
    cert_j0.1 cert_j0.2.1 cert_j0.2.2 hpc (by simp [mulJ0Ops, opsReady, fastOpReady])
  obtain ⟨s1, hs1⟩ : ∃ x, x = execOpsPure mulJ0Ops fs := ⟨_, rfl⟩
  replace hB : Core1Pure cid (fastBlockPcs core1MulJ0Blk) fs
    { s1 with pc := BitVec.ofNat 32 0x412 } :=
    hB.castPost (by rw [← hs1])
  let y := fs.getR .x27
  let c0 := fs.getR .x5
  let s0 := fs.getR .x9 * y + c0
  let c1 := rvMulhu (fs.getR .x9) y + (if s0 < c0 then 1#32 else 0#32)
  let s1v := fs.getR .x3 * y + c1
  let c2 := rvMulhu (fs.getR .x3) y + (if s1v < c1 then 1#32 else 0#32)
  let s2v := fs.getR .x4 * y + c2
  let c3 := rvMulhu (fs.getR .x4) y + (if s2v < c2 then 1#32 else 0#32)
  have hs1R : ∀ r, s1.getR r =
      if r = .x5 then c3
      else if r = .x15 then if s2v < c2 then 1#32 else 0#32
      else if r = .x26 then s2v
      else if r = .x7 then s1v
      else if r = .x14 then c1
      else if r = .x10 then 2#32
      else if r = .x6 then s0
      else fs.getR r := fun r => by
    rw [hs1]; dsimp only [mulJ0Ops, execOpsPure, execOpPure, s0, c1, s1v, c2, s2v, c3, y, c0]
    simp only [core1_getR_setR_ite, core1_getR_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte]
    cases r <;> rfl
  have hs1MF : s1.mem = fs.mem ∧ s1.f0 = fs.f0 ∧ s1.f1 = fs.f1 ∧ s1.f2 = fs.f2 ∧ s1.f3 = fs.f3 := by
    rw [hs1]; dsimp only [mulJ0Ops, execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR, and_self]
  have hRet :=
    Core1Pure.of_step cid 0x412 (.jalr .x0 .x1 0#32) 2 { s1 with pc := BitVec.ofNat 32 0x412 }
    cert_c11 rfl rfl trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 { s1 with pc := BitVec.ofNat 32 0x412 } =
      { s1 with pc := retPc } := by
    dsimp only [execFastOp]; rw [getR_with_pc, hs1R .x1]; simp only [reduceCtorEq, ↓reduceIte]
    rw [hra, BitVec.add_zero, hretAl]; cases s1; rfl
  rw [hRetEq] at hRet
  have hMath : limbs32Val [s0, s1v, s2v, c3] =
      c0.toNat + limbs32Val [fs.getR .x9, fs.getR .x3, fs.getR .x4] * y.toNat := by
    have e0 := bv32_mul_add_carry_exact (fs.getR .x9) y c0
    have e1 := bv32_mul_add_carry_exact (fs.getR .x3) y c1
    have e2 := bv32_mul_add_carry_exact (fs.getR .x4) y c2
    dsimp only at e0 e1 e2
    change s0.toNat + 2 ^ 32 * c1.toNat = (fs.getR .x9).toNat * y.toNat + c0.toNat at e0
    change s1v.toNat + 2 ^ 32 * c2.toNat = (fs.getR .x3).toNat * y.toNat + c1.toNat at e1
    change s2v.toNat + 2 ^ 32 * c3.toNat = (fs.getR .x4).toNat * y.toNat + c2.toNat at e2
    dsimp only [limbs32Val]
    have h1' := congrArg (2 ^ 32 * ·) e1
    have h2' := congrArg (2 ^ 64 * ·) e2
    have p64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have p96 : 2 ^ 64 * 2 ^ 32 = 2 ^ 96 := by decide
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc, p64,
      p96] at h1' h2' ⊢
    omega
  refine ⟨{ s1 with pc := retPc }, hB.trans hRet, rfl,
    by rw [getR_with_pc, hs1R .x10]; rfl,
    by simp only [getR_with_pc, hs1R, reduceCtorEq, ↓reduceIte]; exact hMath,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [getR_with_pc, hs1R]; rfl),
    hs1MF.1, hs1MF.2.1, hs1MF.2.2.1, hs1MF.2.2.2.1, hs1MF.2.2.2.2⟩

private theorem execOpsPure_mulP4x (fs : FastState) (dstW srcW : Nat)
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * srcW))
    (hdLo : 966 ≤ dstW + 1) (hdHi : dstW + 4 ≤ 1024) (hsHi : srcW + 4 ≤ 1024)
    (hDisj : dstW + 4 ≤ srcW ∨ srcW + 4 ≤ dstW) :
    let s' := execOpsPure mulP4xOps fs
    opsReady ed25519_1core.imageBytes mulP4xOps fs ∧
    limbs32Val [s'.mem (BitVec.ofNat 10 (dstW + 1)), s'.mem (BitVec.ofNat 10 (dstW + 2)),
      s'.mem (BitVec.ofNat 10 (dstW + 3)), s'.getR .x5, s'.getR .x6, s'.getR .x7, s'.getR .x26] =
      limbs32Val [fs.mem (BitVec.ofNat 10 (dstW + 1)), fs.mem (BitVec.ofNat 10 (dstW + 2)),
        fs.mem (BitVec.ofNat 10 (dstW + 3))] +
      limbs32Val [fs.getR .x6, fs.getR .x7, fs.getR .x26, fs.getR .x5] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] *
      limbs32Val [fs.mem (BitVec.ofNat 10 (srcW + 1)), fs.mem (BitVec.ofNat 10 (srcW + 2)),
        fs.mem (BitVec.ofNat 10 (srcW + 3))] ∧
    s'.getR .x10 = fs.getR .x10 + 0xffffffff#32 ∧
    (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (dstW + 1) → a ≠ BitVec.ofNat 10 (dstW + 2) →
      a ≠ BitVec.ofNat 10 (dstW + 3) → s'.mem a = fs.mem a) ∧
    (∀ r, r ∈ [.x2, .x8, .x9, .x3, .x4, .x11, .x12] → s'.getR r = fs.getR r) ∧
    s'.f0 = fs.f0 ∧ s'.f1 = fs.f1 ∧ s'.f2 = fs.f2 ∧ s'.f3 = fs.f3 := by
  dsimp only [mulP4xOps]
  simp only [opsReady_append, execOpsPure_append]
  have h1 := execOpsPure_core1P2Step fs dstW srcW 1 4#32 4#32 .x6 .x7 .x26 .x5 rfl rfl
    ha1 ha2 (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨s1, hs1⟩ : ∃ x, x = execOpsPure (core1P2StepOps 4#32 4#32 .x6 .x7 .x26 .x5) fs := ⟨_, rfl⟩
  rw [← hs1] at h1 ⊢
  have h2 := execOpsPure_core1P2Step s1 dstW srcW 2 8#32 8#32 .x7 .x26 .x5 .x6 rfl rfl
    ((h1.2.2.2.1 .x11 (by simp)).trans ha1) ((h1.2.2.2.1 .x12 (by simp)).trans ha2)
    (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  obtain ⟨s2, hs2⟩ : ∃ x, x = execOpsPure (core1P2StepOps 8#32 8#32 .x7 .x26 .x5 .x6) s1 := ⟨_, rfl⟩
  rw [← hs2] at h2 ⊢
  have h3 := execOpsPure_core1P2Step s2 dstW srcW 3 12#32 12#32 .x26 .x5 .x6 .x7 rfl rfl
    ((h2.2.2.2.1 .x11 (by simp)).trans ((h1.2.2.2.1 .x11 (by simp)).trans ha1))
    ((h2.2.2.2.1 .x12 (by simp)).trans ((h1.2.2.2.1 .x12 (by simp)).trans ha2))
    (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
  obtain ⟨s3, hs3⟩ : ∃ x, x = execOpsPure (core1P2StepOps 12#32 12#32 .x26 .x5 .x6 .x7) s2 :=
    ⟨_, rfl⟩
  rw [← hs3] at h3 ⊢
  obtain ⟨s4, hs4⟩ : ∃ x, x = execOpsPure [.addi .x10 .x10 0xffffffff#32] s3 := ⟨_, rfl⟩
  rw [← hs4]
  have hs4R : ∀ r, s4.getR r = if r = .x10 then s3.getR .x10 + 0xffffffff#32 else s3.getR r :=
    fun r => by
    rw [hs4]
    dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
  have hs4MF : s4.mem = s3.mem ∧ s4.f0 = s3.f0 ∧ s4.f1 = s3.f1 ∧ s4.f2 = s3.f2 ∧ s4.f3 = s3.f3 := by
    rw [hs4]
    dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR, and_self]
  have hA1 : [s1.getR .x8, s1.getR .x9, s1.getR .x3, s1.getR .x4] =
      [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] := by
    simp [h1.2.2.2.1 .x8 (by simp), h1.2.2.2.1 .x9 (by simp),
      h1.2.2.2.1 .x3 (by simp), h1.2.2.2.1 .x4 (by simp)]
  have hA2 : [s2.getR .x8, s2.getR .x9, s2.getR .x3, s2.getR .x4] =
      [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] := by
    simp [h2.2.2.2.1 .x8 (by simp), h2.2.2.2.1 .x9 (by simp),
      h2.2.2.2.1 .x3 (by simp), h2.2.2.2.1 .x4 (by simp), hA1]
  have hm1_d2 : s1.mem (BitVec.ofNat 10 (dstW + 2)) = fs.mem (BitVec.ofNat 10 (dstW + 2)) :=
    h1.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))
  have hm1_s2 : s1.mem (BitVec.ofNat 10 (srcW + 2)) = fs.mem (BitVec.ofNat 10 (srcW + 2)) :=
    h1.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))
  have hm2_d3 : s2.mem (BitVec.ofNat 10 (dstW + 3)) = fs.mem (BitVec.ofNat 10 (dstW + 3)) :=
    (h2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))).trans
      (h1.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega)))
  have hm2_s3 : s2.mem (BitVec.ofNat 10 (srcW + 3)) = fs.mem (BitVec.ofNat 10 (srcW + 3)) :=
    (h2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))).trans
      (h1.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega)))
  have hm3_d1 : s3.mem (BitVec.ofNat 10 (dstW + 1)) = s1.mem (BitVec.ofNat 10 (dstW + 1)) :=
    (h3.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))).trans
      (h2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega)))
  have hm3_d2 : s3.mem (BitVec.ofNat 10 (dstW + 2)) = s2.mem (BitVec.ofNat 10 (dstW + 2)) :=
    h3.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))
  refine ⟨⟨⟨⟨h1.1, h2.1⟩, h3.1⟩, by simp [opsReady, fastOpReady]⟩, ?_,
    by rw [hs4R .x10]; simp only [↓reduceIte, h3.2.2.2.1 .x10 (by simp),
      h2.2.2.2.1 .x10 (by simp), h1.2.2.2.1 .x10 (by simp)],
    fun a hne1 hne2 hne3 => by rw [hs4MF.1, h3.2.2.1 a hne3, h2.2.2.1 a hne2, h1.2.2.1 a hne1],
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (rw [hs4R]; simp only [reduceCtorEq, ↓reduceIte]
         exact (h3.2.2.2.1 _ (by simp)).trans
           ((h2.2.2.2.1 _ (by simp)).trans (h1.2.2.2.1 _ (by simp)))),
    by rw [hs4MF.2.1, h3.2.2.2.2.1, h2.2.2.2.2.1, h1.2.2.2.2.1],
    by rw [hs4MF.2.2.1, h3.2.2.2.2.2.1, h2.2.2.2.2.2.1, h1.2.2.2.2.2.1],
    by rw [hs4MF.2.2.2.1, h3.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1],
    by rw [hs4MF.2.2.2.2, h3.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2, h1.2.2.2.2.2.2.2]⟩
  have e1 := h1.2.1
  have e2 := h2.2.1; rw [hA1, hm1_d2, hm1_s2] at e2
  have e3 := h3.2.1; rw [hA2, hm2_d3, hm2_s3] at e3
  rw [hs4MF.1, hm3_d1, hm3_d2, hs4R .x5, hs4R .x6, hs4R .x7, hs4R .x26]
  simp only [reduceCtorEq, ↓reduceIte]
  have hspL : limbs32Val [s1.mem (BitVec.ofNat 10 (dstW + 1)), s2.mem (BitVec.ofNat 10 (dstW + 2)),
      s3.mem (BitVec.ofNat 10 (dstW + 3)), s3.getR .x5, s3.getR .x6, s3.getR .x7, s3.getR .x26] =
      (s1.mem (BitVec.ofNat 10 (dstW + 1))).toNat +
      2 ^ 32 * ((s2.mem (BitVec.ofNat 10 (dstW + 2))).toNat +
      2 ^ 32 * ((s3.mem (BitVec.ofNat 10 (dstW + 3))).toNat +
      2 ^ 32 * limbs32Val [s3.getR .x5, s3.getR .x6, s3.getR .x7, s3.getR .x26])) := rfl
  have hspD : limbs32Val [fs.mem (BitVec.ofNat 10 (dstW + 1)), fs.mem (BitVec.ofNat 10 (dstW + 2)),
      fs.mem (BitVec.ofNat 10 (dstW + 3))] =
      (fs.mem (BitVec.ofNat 10 (dstW + 1))).toNat +
      2 ^ 32 * ((fs.mem (BitVec.ofNat 10 (dstW + 2))).toNat +
      2 ^ 32 * (fs.mem (BitVec.ofNat 10 (dstW + 3))).toNat) := by dsimp only [limbs32Val]; omega
  have hspS : limbs32Val [fs.mem (BitVec.ofNat 10 (srcW + 1)), fs.mem (BitVec.ofNat 10 (srcW + 2)),
      fs.mem (BitVec.ofNat 10 (srcW + 3))] =
      (fs.mem (BitVec.ofNat 10 (srcW + 1))).toNat +
      2 ^ 32 * ((fs.mem (BitVec.ofNat 10 (srcW + 2))).toNat +
      2 ^ 32 * (fs.mem (BitVec.ofNat 10 (srcW + 3))).toNat) := by dsimp only [limbs32Val]; omega
  have e2' := congrArg (2 ^ 32 * ·) e2
  have e3' := congrArg (2 ^ 64 * ·) e3
  have p64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have p96 : 2 ^ 64 * 2 ^ 32 = 2 ^ 96 := by decide
  have hmr : ∀ a b c : Nat, a * b * c = b * (a * c) := fun a b c => by ac_rfl
  rw [hspL, hspD, hspS]
  simp only [Nat.mul_add, ← Nat.mul_assoc, p64, p96] at e2' e3' ⊢
  rw [hmr (limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4]) (2 ^ 32),
    hmr (limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4]) (2 ^ 64)]
  omega

theorem core1_mul_4x_loop_spec (cid : CoreId) (fs : FastState) (dstW srcW : Nat)
    (hpc : fs.pc = 0x00000120#32)
    (ha0 : fs.getR .x10 = 2#32)
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * srcW))
    (hdLo : 966 ≤ dstW + 1) (hdHi : dstW + 8 ≤ 1024) (hsHi : srcW + 8 ≤ 1024)
    (hDisj : dstW + 8 ≤ srcW ∨ srcW + 8 ≤ dstW) :
    ∃ fs', Core1Pure cid mulPassLoopPcs fs fs' ∧
      fs'.pc = 0x000002ca#32 ∧
      fs'.getR .x11 = BitVec.ofNat 32 (4 * (dstW + 4)) ∧
      fs'.getR .x12 = BitVec.ofNat 32 (4 * (srcW + 4)) ∧
      limbs32Val ([fs'.mem (BitVec.ofNat 10 (dstW + 1)), fs'.mem (BitVec.ofNat 10 (dstW + 2)),
        fs'.mem (BitVec.ofNat 10 (dstW + 3)), fs'.mem (BitVec.ofNat 10 (dstW + 4)),
        fs'.mem (BitVec.ofNat 10 (dstW + 5)), fs'.mem (BitVec.ofNat 10 (dstW + 6)),
        fs'.mem (BitVec.ofNat 10 (dstW + 7)), fs'.getR .x5, fs'.getR .x6, fs'.getR .x7,
          fs'.getR .x26]) =
        limbs32Val [fs.mem (BitVec.ofNat 10 (dstW + 1)), fs.mem (BitVec.ofNat 10 (dstW + 2)),
          fs.mem (BitVec.ofNat 10 (dstW + 3)), fs.mem (BitVec.ofNat 10 (dstW + 4)),
          fs.mem (BitVec.ofNat 10 (dstW + 5)), fs.mem (BitVec.ofNat 10 (dstW + 6)),
          fs.mem (BitVec.ofNat 10 (dstW + 7))] +
        limbs32Val [fs.getR .x6, fs.getR .x7, fs.getR .x26, fs.getR .x5] +
        limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] *
        limbs32Val [fs.mem (BitVec.ofNat 10 (srcW + 1)), fs.mem (BitVec.ofNat 10 (srcW + 2)),
          fs.mem (BitVec.ofNat 10 (srcW + 3)), fs.mem (BitVec.ofNat 10 (srcW + 4)),
          fs.mem (BitVec.ofNat 10 (srcW + 5)), fs.mem (BitVec.ofNat 10 (srcW + 6)),
          fs.mem (BitVec.ofNat 10 (srcW + 7))] ∧
      (∀ a : BitVec 10, a.toNat < dstW + 1 ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hP1 := execOpsPure_mulP4x fs dstW srcW ha1 ha2 hdLo (by omega) (by omega) (by omega)
  have hB1 := Core1Pure.of_straight cid core1MulP4xBlk 0x120 0x25a mulP4xOps fs
    cert_p4x.1 cert_p4x.2.1 cert_p4x.2.2 hpc hP1.1
  obtain ⟨s1, hs1⟩ : ∃ x, x = execOpsPure mulP4xOps fs := ⟨_, rfl⟩
  rw [← hs1] at hP1
  replace hB1 : Core1Pure cid (fastBlockPcs core1MulP4xBlk) fs
    { s1 with pc := BitVec.ofNat 32 0x25a } :=
    hB1.castPost (by rw [← hs1])
  have h1x10 : s1.getR .x10 = 1#32 := by rw [hP1.2.2.1, ha0]; decide
  have hBr1 := Core1Pure.of_step cid 0x25a (.beq .x10 .x0 0x00000070#32) 2
    { s1 with pc := BitVec.ofNat 32 0x25a } cert_c3 rfl rfl trivial
  have hBr1Eq : execFastOp cid {} (.beq .x10 .x0 0x00000070#32) 2
    { s1 with pc := BitVec.ofNat 32 0x25a } =
      { s1 with pc := BitVec.ofNat 32 0x25c } := by
    dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, h1x10, core1_getR_x0]; cases s1; rfl
  rw [hBr1Eq] at hBr1
  have hT4 := execOpsPure_core1P2Step s1 dstW srcW 4 16#32 16#32 .x5 .x6 .x7 .x26 rfl rfl
    ((hP1.2.2.2.2.1 .x11 (by simp)).trans ha1) ((hP1.2.2.2.2.1 .x12 (by simp)).trans ha2)
    (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
  obtain ⟨s2a, hs2a⟩ : ∃ x, x = execOpsPure (core1P2StepOps 16#32 16#32 .x5 .x6 .x7 .x26) s1 :=
    ⟨_, rfl⟩
  rw [← hs2a] at hT4
  have hTailR : opsReady ed25519_1core.imageBytes mulP4TailOps
    { s1 with pc := BitVec.ofNat 32 0x25c } := by
    dsimp only [mulP4TailOps]; rw [opsReady_append, opsReady_with_pc]
    exact ⟨hT4.1, by simp [opsReady, fastOpReady]⟩
  have hBTail := Core1Pure.of_straight cid core1MulP4TailBlk 0x25c 0x2c8 mulP4TailOps
    { s1 with pc := BitVec.ofNat 32 0x25c } cert_p4tail.1 cert_p4tail.2.1 cert_p4tail.2.2 rfl hTailR
  obtain ⟨s2, hs2⟩ : ∃ x, x = execOpsPure [.addi .x12 .x12 16#32, .addi .x11 .x11 16#32]
      { s2a with pc := BitVec.ofNat 32 0x25c } := ⟨_, rfl⟩
  replace hBTail : Core1Pure cid (fastBlockPcs core1MulP4TailBlk)
    { s1 with pc := BitVec.ofNat 32 0x25c }
      { s2 with pc := BitVec.ofNat 32 0x2c8 } :=
    hBTail.castPost (by
      dsimp only [mulP4TailOps]
      rw [execOpsPure_append,
        execOpsPure_with_pc (core1P2StepOps 16#32 16#32 .x5 .x6 .x7 .x26) s1 _, ← hs2a, ← hs2])
  have hp11 : BitVec.ofNat 32 (4 * dstW) + 16#32 = BitVec.ofNat 32 (4 * (dstW + 4)) :=
    bv32_ptr_add dstW 4 (by omega)
  have hp12 : BitVec.ofNat 32 (4 * srcW) + 16#32 = BitVec.ofNat 32 (4 * (srcW + 4)) :=
    bv32_ptr_add srcW 4 (by omega)
  have hs2R : ∀ r, s2.getR r =
      if r = .x11 then BitVec.ofNat 32 (4 * (dstW + 4))
      else if r = .x12 then BitVec.ofNat 32 (4 * (srcW + 4))
      else s2a.getR r := fun r => by
    rw [hs2]; dsimp only [execOpsPure, execOpPure]
    have h11 := (hT4.2.2.2.1 .x11 (by simp)).trans ((hP1.2.2.2.2.1 .x11 (by simp)).trans ha1)
    have h12 := (hT4.2.2.2.1 .x12 (by simp)).trans ((hP1.2.2.2.2.1 .x12 (by simp)).trans ha2)
    simp only [core1_getR_setR_ite, getR_with_pc, reduceCtorEq, ↓reduceIte, h11, h12, hp11, hp12]
  have hs2MF : s2.mem = s2a.mem ∧ s2.f0 = fs.f0 ∧ s2.f1 = fs.f1 ∧ s2.f2 = fs.f2 ∧ s2.f3 = fs.f3 :=
    by
    rw [hs2]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR, hT4.2.2.2.2.1, hT4.2.2.2.2.2.1,
      hT4.2.2.2.2.2.2.1, hT4.2.2.2.2.2.2.2, hP1.2.2.2.2.2.1, hP1.2.2.2.2.2.2.1,
      hP1.2.2.2.2.2.2.2.1, hP1.2.2.2.2.2.2.2.2, and_self]
  have hJmp := Core1Pure.of_step cid 0x2c8 (.jal .x0 0xfffffe58#32) 2
    { s2 with pc := BitVec.ofNat 32 0x2c8 } cert_c4 rfl rfl trivial
  have hJmpEq : execFastOp cid {} (.jal .x0 0xfffffe58#32) 2
    { s2 with pc := BitVec.ofNat 32 0x2c8 } =
      { s2 with pc := BitVec.ofNat 32 0x120 } := by dsimp only [execFastOp]; cases s2; rfl
  rw [hJmpEq] at hJmp
  have hP2 := execOpsPure_mulP4x { s2 with pc := BitVec.ofNat 32 0x120 } (dstW + 4) (srcW + 4)
    (by rw [getR_with_pc, hs2R .x11]; rfl) (by rw [getR_with_pc, hs2R .x12]; rfl)
    (by omega) (by omega) (by omega) (by omega)
  have hB2 := Core1Pure.of_straight cid core1MulP4xBlk 0x120 0x25a mulP4xOps
    { s2 with pc := BitVec.ofNat 32 0x120 } cert_p4x.1 cert_p4x.2.1 cert_p4x.2.2 rfl hP2.1
  obtain ⟨s3, hs3⟩ : ∃ x, x = execOpsPure mulP4xOps { s2 with pc := BitVec.ofNat 32 0x120 } :=
    ⟨_, rfl⟩
  rw [← hs3] at hP2
  replace hB2 : Core1Pure cid (fastBlockPcs core1MulP4xBlk) { s2 with pc := BitVec.ofNat 32 0x120 }
      { s3 with pc := BitVec.ofNat 32 0x25a } :=
    hB2.castPost (by rw [← hs3])
  have h3x10 : s3.getR .x10 = 0#32 := by
    rw [hP2.2.2.1, getR_with_pc, hs2R .x10]; simp only [reduceCtorEq, ↓reduceIte]
    rw [hT4.2.2.2.1 .x10 (by simp), h1x10]; decide
  have hBr2 := Core1Pure.of_step cid 0x25a (.beq .x10 .x0 0x00000070#32) 2
    { s3 with pc := BitVec.ofNat 32 0x25a } cert_c3 rfl rfl trivial
  have hBr2Eq : execFastOp cid {} (.beq .x10 .x0 0x00000070#32) 2
    { s3 with pc := BitVec.ofNat 32 0x25a } =
      { s3 with pc := BitVec.ofNat 32 0x2ca } := by
    dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, h3x10, core1_getR_x0]; cases s3; rfl
  rw [hBr2Eq] at hBr2
  have hFrame : ∀ a : BitVec 10, a.toNat < dstW + 1 ∨ dstW + 8 ≤ a.toNat → s3.mem a = fs.mem a := by
    intro a ha
    have hne : ∀ k, 1 ≤ k → k ≤ 7 → a ≠ BitVec.ofNat 10 (dstW + k) := fun k hk1 hk7 he => by
      subst he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024)] at ha; omega
    have h567 := hP2.2.2.2.1 a
      (by rw [show dstW + 4 + 1 = dstW + 5 by omega]; exact hne 5 (by decide) (by decide))
      (by rw [show dstW + 4 + 2 = dstW + 6 by omega]; exact hne 6 (by decide) (by decide))
      (by rw [show dstW + 4 + 3 = dstW + 7 by omega]; exact hne 7 (by decide) (by decide))
    rw [h567, mem_with_pc, hs2MF.1, hT4.2.2.1 a (hne 4 (by decide) (by decide)),
      hP1.2.2.2.1 a (hne 1 (by decide) (by decide)) (hne 2 (by decide) (by decide))
        (hne 3 (by decide) (by decide))]
  have hMath : limbs32Val ([s3.mem (BitVec.ofNat 10 (dstW + 1)),
    s3.mem (BitVec.ofNat 10 (dstW + 2)),
      s3.mem (BitVec.ofNat 10 (dstW + 3)), s3.mem (BitVec.ofNat 10 (dstW + 4)),
      s3.mem (BitVec.ofNat 10 (dstW + 5)), s3.mem (BitVec.ofNat 10 (dstW + 6)),
      s3.mem (BitVec.ofNat 10 (dstW + 7)), s3.getR .x5, s3.getR .x6, s3.getR .x7, s3.getR .x26]) =
      limbs32Val [fs.mem (BitVec.ofNat 10 (dstW + 1)), fs.mem (BitVec.ofNat 10 (dstW + 2)),
        fs.mem (BitVec.ofNat 10 (dstW + 3)), fs.mem (BitVec.ofNat 10 (dstW + 4)),
        fs.mem (BitVec.ofNat 10 (dstW + 5)), fs.mem (BitVec.ofNat 10 (dstW + 6)),
        fs.mem (BitVec.ofNat 10 (dstW + 7))] +
      limbs32Val [fs.getR .x6, fs.getR .x7, fs.getR .x26, fs.getR .x5] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] *
      limbs32Val [fs.mem (BitVec.ofNat 10 (srcW + 1)), fs.mem (BitVec.ofNat 10 (srcW + 2)),
        fs.mem (BitVec.ofNat 10 (srcW + 3)), fs.mem (BitVec.ofNat 10 (srcW + 4)),
        fs.mem (BitVec.ofNat 10 (srcW + 5)), fs.mem (BitVec.ofNat 10 (srcW + 6)),
        fs.mem (BitVec.ofNat 10 (srcW + 7))] := by
    have hA1 : [s1.getR .x8, s1.getR .x9, s1.getR .x3, s1.getR .x4] =
        [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] := by
      simp [hP1.2.2.2.2.1 .x8 (by simp), hP1.2.2.2.2.1 .x9 (by simp),
        hP1.2.2.2.2.1 .x3 (by simp), hP1.2.2.2.2.1 .x4 (by simp)]
    have hA2 : [({ s2 with pc := BitVec.ofNat 32 0x120 } : FastState).getR .x8,
        ({ s2 with pc := BitVec.ofNat 32 0x120 } : FastState).getR .x9,
        ({ s2 with pc := BitVec.ofNat 32 0x120 } : FastState).getR .x3,
        ({ s2 with pc := BitVec.ofNat 32 0x120 } : FastState).getR .x4] =
        [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] := by
      simp only [getR_with_pc, hs2R, reduceCtorEq, ↓reduceIte,
        hT4.2.2.2.1 .x8 (by simp), hT4.2.2.2.1 .x9 (by simp),
        hT4.2.2.2.1 .x3 (by simp), hT4.2.2.2.1 .x4 (by simp), hA1]
    have hR2in : [({ s2 with pc := BitVec.ofNat 32 0x120 } : FastState).getR .x6,
        ({ s2 with pc := BitVec.ofNat 32 0x120 } : FastState).getR .x7,
        ({ s2 with pc := BitVec.ofNat 32 0x120 } : FastState).getR .x26,
        ({ s2 with pc := BitVec.ofNat 32 0x120 } : FastState).getR .x5] =
        [s2a.getR .x6, s2a.getR .x7, s2a.getR .x26, s2a.getR .x5] := by
      simp only [getR_with_pc, hs2R, reduceCtorEq, ↓reduceIte]
    have hm1_eq : ∀ k,
      k ∈ [4, 5, 6,
      7] → s1.mem (BitVec.ofNat 10 (dstW + k)) = fs.mem (BitVec.ofNat 10 (dstW + k)) := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl <;>
        exact hP1.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))
          (bv10_ne_of_ne (by omega) (by omega) (by omega))
            (bv10_ne_of_ne (by omega) (by omega) (by omega))
    have hms_eq : ∀ k,
      k ∈ [4, 5, 6,
      7] → s1.mem (BitVec.ofNat 10 (srcW + k)) = fs.mem (BitVec.ofNat 10 (srcW + k)) := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl <;>
        exact hP1.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))
          (bv10_ne_of_ne (by omega) (by omega) (by omega))
            (bv10_ne_of_ne (by omega) (by omega) (by omega))
    have hm2_d : ∀ k,
      k ∈ [5, 6, 7] → s2.mem (BitVec.ofNat 10 (dstW + k)) = fs.mem (BitVec.ofNat 10 (dstW + k)) :=
      by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl <;>
        exact hs2MF.1 ▸ (hT4.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega)
          (by omega))).trans (hm1_eq _ (by simp))
    have hm2_s : ∀ k,
      k ∈ [5, 6, 7] → s2.mem (BitVec.ofNat 10 (srcW + k)) = fs.mem (BitVec.ofNat 10 (srcW + k)) :=
      by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl <;>
        exact hs2MF.1 ▸ (hT4.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega)
          (by omega))).trans (hms_eq _ (by simp))
    have hm3_1234 :
        s3.mem (BitVec.ofNat 10 (dstW + 1)) = s1.mem (BitVec.ofNat 10 (dstW + 1)) ∧
        s3.mem (BitVec.ofNat 10 (dstW + 2)) = s1.mem (BitVec.ofNat 10 (dstW + 2)) ∧
        s3.mem (BitVec.ofNat 10 (dstW + 3)) = s1.mem (BitVec.ofNat 10 (dstW + 3)) ∧
        s3.mem (BitVec.ofNat 10 (dstW + 4)) = s2a.mem (BitVec.ofNat 10 (dstW + 4)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (hP2.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))
          (bv10_ne_of_ne (by omega) (by omega) (by omega))
            (bv10_ne_of_ne (by omega) (by omega) (by omega))).trans
          (by rw [mem_with_pc,
            hs2MF.1]; exact hT4.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega)))
      · exact (hP2.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))
          (bv10_ne_of_ne (by omega) (by omega) (by omega))
            (bv10_ne_of_ne (by omega) (by omega) (by omega))).trans
          (by rw [mem_with_pc,
            hs2MF.1]; exact hT4.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega)))
      · exact (hP2.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))
          (bv10_ne_of_ne (by omega) (by omega) (by omega))
            (bv10_ne_of_ne (by omega) (by omega) (by omega))).trans
          (by rw [mem_with_pc,
            hs2MF.1]; exact hT4.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega)))
      · exact (hP2.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))
          (bv10_ne_of_ne (by omega) (by omega) (by omega))
            (bv10_ne_of_ne (by omega) (by omega) (by omega))).trans
          (by rw [mem_with_pc, hs2MF.1])
    have e1 := hP1.2.1
    have e4 := hT4.2.1; rw [hA1, hm1_eq 4 (by simp), hms_eq 4 (by simp)] at e4
    have e2 := hP2.2.1
    rw [hA2, hR2in, mem_with_pc, mem_with_pc, mem_with_pc, mem_with_pc, mem_with_pc, mem_with_pc,
      show dstW + 4 + 1 = dstW + 5 by omega, show dstW + 4 + 2 = dstW + 6 by omega,
      show dstW + 4 + 3 = dstW + 7 by omega, show srcW + 4 + 1 = srcW + 5 by omega,
      show srcW + 4 + 2 = srcW + 6 by omega, show srcW + 4 + 3 = srcW + 7 by omega,
      hm2_d 5 (by simp), hm2_d 6 (by simp), hm2_d 7 (by simp),
      hm2_s 5 (by simp), hm2_s 6 (by simp), hm2_s 7 (by simp)] at e2
    rw [hm3_1234.1, hm3_1234.2.1, hm3_1234.2.2.1, hm3_1234.2.2.2]
    have hspL1 := limbs32Val_append
      [s1.mem (BitVec.ofNat 10 (dstW + 1)), s1.mem (BitVec.ofNat 10 (dstW + 2)),
        s1.mem (BitVec.ofNat 10 (dstW + 3))]
      [s2a.mem (BitVec.ofNat 10 (dstW + 4)), s3.mem (BitVec.ofNat 10 (dstW + 5)),
       s3.mem (BitVec.ofNat 10 (dstW + 6)), s3.mem (BitVec.ofNat 10 (dstW + 7)),
       s3.getR .x5, s3.getR .x6, s3.getR .x7, s3.getR .x26]
    have hspL2 := limbs32Val_append
      [s1.mem (BitVec.ofNat 10 (dstW + 1)), s1.mem (BitVec.ofNat 10 (dstW + 2)),
        s1.mem (BitVec.ofNat 10 (dstW + 3))]
      [s1.getR .x5, s1.getR .x6, s1.getR .x7, s1.getR .x26]
    have hspD := limbs32Val_append
      [fs.mem (BitVec.ofNat 10 (dstW + 1)), fs.mem (BitVec.ofNat 10 (dstW + 2)),
        fs.mem (BitVec.ofNat 10 (dstW + 3))]
      [fs.mem (BitVec.ofNat 10 (dstW + 4)), fs.mem (BitVec.ofNat 10 (dstW + 5)),
       fs.mem (BitVec.ofNat 10 (dstW + 6)), fs.mem (BitVec.ofNat 10 (dstW + 7))]
    have hspS := limbs32Val_append
      [fs.mem (BitVec.ofNat 10 (srcW + 1)), fs.mem (BitVec.ofNat 10 (srcW + 2)),
        fs.mem (BitVec.ofNat 10 (srcW + 3))]
      [fs.mem (BitVec.ofNat 10 (srcW + 4)), fs.mem (BitVec.ofNat 10 (srcW + 5)),
       fs.mem (BitVec.ofNat 10 (srcW + 6)), fs.mem (BitVec.ofNat 10 (srcW + 7))]
    simp only [List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at hspL1 hspL2 hspD hspS
    rw [hspL2] at e1
    rw [hspL1, hspD, hspS]
    have hLtail : limbs32Val [s2a.mem (BitVec.ofNat 10 (dstW + 4)),
      s3.mem (BitVec.ofNat 10 (dstW + 5)),
        s3.mem (BitVec.ofNat 10 (dstW + 6)), s3.mem (BitVec.ofNat 10 (dstW + 7)),
        s3.getR .x5, s3.getR .x6, s3.getR .x7, s3.getR .x26] =
        (s2a.mem (BitVec.ofNat 10 (dstW + 4))).toNat +
        2 ^ 32 * limbs32Val [s3.mem (BitVec.ofNat 10 (dstW + 5)),
          s3.mem (BitVec.ofNat 10 (dstW + 6)),
          s3.mem (BitVec.ofNat 10 (dstW + 7)), s3.getR .x5, s3.getR .x6, s3.getR .x7,
            s3.getR .x26] := rfl
    have hDtail : limbs32Val [fs.mem (BitVec.ofNat 10 (dstW + 4)),
      fs.mem (BitVec.ofNat 10 (dstW + 5)),
        fs.mem (BitVec.ofNat 10 (dstW + 6)), fs.mem (BitVec.ofNat 10 (dstW + 7))] =
        (fs.mem (BitVec.ofNat 10 (dstW + 4))).toNat +
        2 ^ 32 * limbs32Val [fs.mem (BitVec.ofNat 10 (dstW + 5)),
          fs.mem (BitVec.ofNat 10 (dstW + 6)),
          fs.mem (BitVec.ofNat 10 (dstW + 7))] := rfl
    have hStail : limbs32Val [fs.mem (BitVec.ofNat 10 (srcW + 4)),
      fs.mem (BitVec.ofNat 10 (srcW + 5)),
        fs.mem (BitVec.ofNat 10 (srcW + 6)), fs.mem (BitVec.ofNat 10 (srcW + 7))] =
        (fs.mem (BitVec.ofNat 10 (srcW + 4))).toNat +
        2 ^ 32 * limbs32Val [fs.mem (BitVec.ofNat 10 (srcW + 5)),
          fs.mem (BitVec.ofNat 10 (srcW + 6)),
          fs.mem (BitVec.ofNat 10 (srcW + 7))] := rfl
    rw [hLtail, e2, hDtail, hStail]
    have h4' := congrArg (2 ^ 96 * ·) e4
    have p128 : 2 ^ 96 * 2 ^ 32 = 2 ^ 128 := (Nat.pow_add 2 96 32).symm
    rw [show 32 * 3 = 96 by decide] at e1 ⊢
    simp only [Nat.mul_add, ← Nat.mul_assoc, p128] at h4' ⊢
    rw [Nat.mul_comm (limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4]) (2 ^ 96),
      Nat.mul_comm (limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4]) (2 ^ 128)]
    omega
  refine ⟨{ s3 with pc := BitVec.ofNat 32 0x2ca }, ?_, rfl,
    by rw [getR_with_pc, hP2.2.2.2.2.1 .x11 (by simp), getR_with_pc, hs2R .x11]; rfl,
    by rw [getR_with_pc, hP2.2.2.2.2.1 .x12 (by simp), getR_with_pc, hs2R .x12]; rfl,
    by simpa only [mem_with_pc, getR_with_pc] using hMath,
    by simpa only [mem_with_pc] using hFrame,
    by rw [getR_with_pc, hP2.2.2.2.2.1 .x2 (by simp), getR_with_pc, hs2R .x2]
       simp only [reduceCtorEq, ↓reduceIte]
       exact (hT4.2.2.2.1 .x2 (by simp)).trans (hP1.2.2.2.2.1 .x2 (by simp)),
    by rw [f0_with_pc, hP2.2.2.2.2.2.1, f0_with_pc, hs2MF.2.1],
    by rw [f1_with_pc, hP2.2.2.2.2.2.2.1, f1_with_pc, hs2MF.2.2.1],
    by rw [f2_with_pc, hP2.2.2.2.2.2.2.2.1, f2_with_pc, hs2MF.2.2.2.1],
    by rw [f3_with_pc, hP2.2.2.2.2.2.2.2.2, f3_with_pc, hs2MF.2.2.2.2]⟩
  exact (((((hB1.trans hBr1).trans hBTail).trans hJmp).trans hB2).trans hBr2)

/-! ## 3. Reduction Step Lemmas (`RED_B`, `RED_A`, `RED_STEP_REG_A`) -/

theorem execOpsPure_core1RedBA (fs : FastState) (dstW srcW idx : Nat) (isA : Bool)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * srcW))
    (ht2 : fs.getR .x7 = 38#32)
    (hcin : (fs.getR .x5).toNat ≤ 1463)
    (hdLo : 966 ≤ dstW + idx) (hdHi : dstW + idx < 1024) (hsHi : srcW + 8 + idx < 1024) :
    opsReady ed25519_1core.imageBytes (if isA then core1RedAOps idx else core1RedBOps idx) fs ∧
    ((execOpsPure (if isA then core1RedAOps idx else core1RedBOps idx) fs).getR .x5).toNat ≤ 39 ∧
    ((execOpsPure (if isA then core1RedAOps idx else core1RedBOps idx) fs).mem
      (BitVec.ofNat 10 (dstW + idx))).toNat +
      2 ^ 32 *
        ((execOpsPure (if isA then core1RedAOps idx else core1RedBOps idx) fs).getR .x5).toNat =
      (fs.mem (BitVec.ofNat 10 (srcW + idx))).toNat +
      38 * (fs.mem (BitVec.ofNat 10 (srcW + 8 + idx))).toNat + (fs.getR .x5).toNat ∧
    (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (dstW + idx) →
      (execOpsPure (if isA then core1RedAOps idx else core1RedBOps idx) fs).mem a = fs.mem a) ∧
    (∀ r, r ∈ [.x2, .x1, .x3, .x6, .x7, .x8, .x10, .x11, .x12, .x27] →
      (execOpsPure (if isA then core1RedAOps idx else core1RedBOps idx) fs).getR r = fs.getR r) ∧
    (execOpsPure (if isA then core1RedAOps idx else core1RedBOps idx) fs).f0 = fs.f0 ∧
    (execOpsPure (if isA then core1RedAOps idx else core1RedBOps idx) fs).f1 = fs.f1 ∧
    (execOpsPure (if isA then core1RedAOps idx else core1RedBOps idx) fs).f2 = fs.f2 ∧
    (execOpsPure (if isA then core1RedAOps idx else core1RedBOps idx) fs).f3 = fs.f3 := by
  have h1 : (BitVec.ofNat 32 (4 * srcW) + BitVec.ofNat 32 (32 + idx * 4)).extractLsb' 2 10 =
      BitVec.ofNat 10 (srcW + 8 + idx) := by
    simpa [show 32 + idx * 4 = 4 * (8 + idx) by omega, Nat.add_assoc] using
      extractWordIdx_add srcW (8 + idx) (by omega)
  have h2 : (BitVec.ofNat 32 (4 * srcW) + BitVec.ofNat 32 (idx * 4)).extractLsb' 2 10 =
      BitVec.ofNat 10 (srcW + idx) := by
    simpa [Nat.mul_comm] using extractWordIdx_add srcW idx (by omega)
  have hd : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (idx * 4)).extractLsb' 2 10 =
      BitVec.ofNat 10 (dstW + idx) := by
    simpa [Nat.mul_comm] using extractWordIdx_add dstW idx (by omega)
  have hlw1 := bv32_lw_ready srcW (32 + idx * 4) (by omega) (by omega)
  have hlw2 := bv32_lw_ready srcW (idx * 4) (by omega) (by omega)
  have hsw :=
    bv32_sw_ready dstW (idx * 4) (by rw [core1_imageBytes_eq]; omega) (by omega) (by omega)
  have hEx := feMul_red_step_exact (fs.mem (BitVec.ofNat 10 (srcW + idx)))
    (fs.mem (BitVec.ofNat 10 (srcW + 8 + idx))) (fs.getR .x5) hcin
  cases isA <;>
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [core1RedAOps, core1RedBOps, opsReady, execOpsPure, execOpPure, fastOpReady]
    simp only [core1_getR_setR_ite, getR_writeMem, core1_mem_writeMem_ite, mem_setR,
      f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
      reduceCtorEq, ↓reduceIte, ha0, ha1, ht2, h1, h2, hd, hlw1.1, hlw1.2, hlw2.1, hlw2.2,
      hsw.1, hsw.2.1, hsw.2.2, true_and, and_true]
    refine ⟨hEx.1, hEx.2, fun a hne => by simp [hne], fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem execOpsPure_core1RedRegA (fs : FastState) (spW dstW spIdx a0Idx : Nat) (reg : SReg)
    (hreg : reg ∈ [.x3, .x27, .x6])
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * spW))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ht2 : fs.getR .x7 = 38#32)
    (hcin : (fs.getR .x5).toNat ≤ 1463)
    (hdLo : 966 ≤ dstW + a0Idx) (hdHi : dstW + a0Idx < 1024) (hspHi : spW + spIdx < 1024) :
    let s' := execOpsPure (core1RedRegAOps spIdx a0Idx reg) fs
    opsReady ed25519_1core.imageBytes (core1RedRegAOps spIdx a0Idx reg) fs ∧
    (s'.getR .x5).toNat ≤ 39 ∧
    (s'.mem (BitVec.ofNat 10 (dstW + a0Idx))).toNat + 2 ^ 32 * (s'.getR .x5).toNat =
      (fs.mem (BitVec.ofNat 10 (spW + spIdx))).toNat +
      38 * (fs.getR reg).toNat + (fs.getR .x5).toNat ∧
    (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (dstW + a0Idx) → s'.mem a = fs.mem a) ∧
    (∀ r, r ∈ [.x2, .x1, .x3, .x6, .x7, .x10, .x12, .x27] → s'.getR r = fs.getR r) ∧
    s'.f0 = fs.f0 ∧ s'.f1 = fs.f1 ∧ s'.f2 = fs.f2 ∧ s'.f3 = fs.f3 := by
  have hspIdx : (BitVec.ofNat 32 (4 * spW) + BitVec.ofNat 32 (spIdx * 4)).extractLsb' 2 10 =
      BitVec.ofNat 10 (spW + spIdx) := by
    simpa [Nat.mul_comm] using extractWordIdx_add spW spIdx (by omega)
  have hdIdx : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (a0Idx * 4)).extractLsb' 2 10 =
      BitVec.ofNat 10 (dstW + a0Idx) := by
    simpa [Nat.mul_comm] using extractWordIdx_add dstW a0Idx (by omega)
  have hlw := bv32_lw_ready spW (spIdx * 4) (by omega) (by omega)
  have hsw :=
    bv32_sw_ready dstW (a0Idx * 4) (by rw [core1_imageBytes_eq]; omega) (by omega) (by omega)
  have hEx :=
    feMul_red_step_exact (fs.mem (BitVec.ofNat 10 (spW + spIdx))) (fs.getR reg) (fs.getR .x5) hcin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
  rcases hreg with rfl | rfl | rfl <;>
  · dsimp only [core1RedRegAOps, opsReady, execOpsPure, execOpPure, fastOpReady]
    simp only [core1_getR_setR_ite, getR_writeMem, core1_mem_writeMem_ite, mem_setR,
      f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
      reduceCtorEq, ↓reduceIte, hsp, ha0, ht2, hspIdx, hdIdx, hlw.1, hlw.2,
      hsw.1, hsw.2.1, hsw.2.2, true_and, and_true]
    refine ⟨hEx.1, hEx.2, fun a hne => by simp [hne], fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-! ## 4. Three Modular Phases of `fe_mul` (`Pass1`, `Pass2`, `Reduce`) -/

theorem mul_pass_val_eq (A0 A1 A2 A3 B0 B1 B2 B3 B4 B5 B6 B7 : BitVec 32)
    (P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : BitVec 32)
    (D0 D1 D2 D3 D4 D5 D6 D7 : BitVec 32) (C0 C1 C2 C3 : BitVec 32)
    (h0 : P0.toNat + 2 ^ 32 * limbs32Val [C0, C1, C2, C3] =
      D0.toNat + limbs32Val [A0, A1, A2, A3] * B0.toNat)
    (hRest : limbs32Val [P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11] =
      limbs32Val [D1, D2, D3, D4, D5, D6, D7] + limbs32Val [C0, C1, C2, C3] +
      limbs32Val [A0, A1, A2, A3] * limbs32Val [B1, B2, B3, B4, B5, B6, B7]) :
    limbs32Val [P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11] =
      limbs32Val [D0, D1, D2, D3, D4, D5, D6, D7] +
      limbs32Val [A0, A1, A2, A3] * limbs32Val [B0, B1, B2, B3, B4, B5, B6, B7] := by
  change P0.toNat + 2 ^ 32 * limbs32Val [P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11] =
    D0.toNat + 2 ^ 32 * limbs32Val [D1, D2, D3, D4, D5, D6, D7] +
    limbs32Val [A0, A1, A2, A3] * (B0.toNat + 2 ^ 32 * limbs32Val [B1, B2, B3, B4, B5, B6, B7])
  rw [hRest, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ (2 ^ 32)]
  omega

private theorem bioFifo_push_entries {f : BioFifo} {v : BitVec 32} (hw : f.writable = true) :
    (f.push v).entries = f.entries ++ [v] := by simp [BioFifo.push, hw]

private theorem execOpsPure_sw_zeros (offs : List Nat) (s : FastState) (spF : Nat)
    (hsp : s.getR .x2 = BitVec.ofNat 32 (4 * spF))
    (hspLo : 966 ≤ spF) (hAll : ∀ k ∈ offs, spF + k < 1024) :
    opsReady ed25519_1core.imageBytes (offs.map fun k =>
      FastOp.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s ∧
    (∀ r, (execOpsPure (offs.map fun k =>
      FastOp.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s).getR r = s.getR r) ∧
    (∀ k ∈ offs, (execOpsPure (offs.map fun k => FastOp.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s).mem
      (BitVec.ofNat 10 (spF + k)) = 0#32) ∧
    (∀ addr : BitVec 10, (∀ k ∈ offs, addr ≠ BitVec.ofNat 10 (spF + k)) →
      (execOpsPure (offs.map fun k =>
        FastOp.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s).mem addr = s.mem addr) ∧
    (execOpsPure (offs.map fun k => FastOp.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s).f0 = s.f0 ∧
    (execOpsPure (offs.map fun k => FastOp.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s).f1 = s.f1 ∧
    (execOpsPure (offs.map fun k => FastOp.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s).f2 = s.f2 ∧
    (execOpsPure (offs.map fun k => FastOp.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s).f3 = s.f3 := by
  induction offs generalizing s with
  | nil =>
    exact ⟨trivial, fun _ => rfl, (fun _ hk => by cases hk), fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons k ks ih =>
    have hk : spF + k < 1024 := hAll k (by simp)
    have hsw := bv32_sw_ready spF (4 * k) (by rw [core1_imageBytes_eq]; omega) (by omega) (by omega)
    have hidx : (BitVec.ofNat 32 (4 * spF) + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
        BitVec.ofNat 10 (spF + k) := extractWordIdx_add spF k hk
    have h0 : fastOpReady ed25519_1core.imageBytes (.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s := by
      dsimp only [fastOpReady]; rw [hsp]; exact ⟨hsw.1, hsw.2.1, hsw.2.2⟩
    let s1 := execOpPure (.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) s
    have h1r : ∀ r, s1.getR r = s.getR r := fun r => by
      dsimp only [s1, execOpPure]; rw [getR_writeMem]
    have h1m : ∀ addr,
      s1.mem addr = if addr = BitVec.ofNat 10 (spF + k) then 0#32 else s.mem addr := fun addr => by
      dsimp only [s1, execOpPure]; rw [core1_mem_writeMem_ite, hsp, hidx, core1_getR_x0]
    have hRec := ih s1 ((h1r .x2).trans hsp) (fun j hj => hAll j (by simp [hj]))
    dsimp only [List.map, execOpsPure]
    refine ⟨⟨h0, hRec.1⟩, fun r => (hRec.2.1 r).trans (h1r r), fun j hj => ?_,
      fun addr ha => ?_,
      by rw [hRec.2.2.2.2.1]; dsimp only [s1, execOpPure]; rw [f0_writeMem],
      by rw [hRec.2.2.2.2.2.1]; dsimp only [s1, execOpPure]; rw [f1_writeMem],
      by rw [hRec.2.2.2.2.2.2.1]; dsimp only [s1, execOpPure]; rw [f2_writeMem],
      by rw [hRec.2.2.2.2.2.2.2]; dsimp only [s1, execOpPure]; rw [f3_writeMem]⟩
    · simp only [List.mem_cons] at hj
      rcases hj with rfl | hmem
      · by_cases hdup : ∃ j' ∈ ks, BitVec.ofNat 10 (spF + j) = BitVec.ofNat 10 (spF + j')
        · rcases hdup with ⟨j', hj', heq⟩; rw [heq]; exact hRec.2.2.1 j' hj'
        · rw [hRec.2.2.2.1 _ (fun j' hj' heq => hdup ⟨j', hj', heq⟩), h1m]; simp
      · exact hRec.2.2.1 j hmem
    · rw [hRec.2.2.2.1 addr (fun j hj => ha j (by simp [hj])), h1m]
      have hnek : addr ≠ BitVec.ofNat 10 (spF + k) := ha k (by simp)
      simp only [hnek, ↓reduceIte]

/-- Phase 1 of `fe_mul` (`0x0ec -> 0x2ca`): allocates 48B frame, pushes `(a1, a0, ra)` to FIFO2,
and computes 384-bit partial product `A[0..3] * B[0..7]` in `spF[0..7]` + `(x5, x6, x7, x26)`. -/
theorem core1_fe_mul_pass1 (cid : CoreId) (fs : FastState)
    (spF dstW src1W src2W : Nat) (retPc : BitVec 32)
    (hspLo : 966 ≤ spF) (hspHi : spF + 12 ≤ 1024)
    (hs1Hi : src1W + 8 ≤ 1024) (hs1Disj : spF + 12 ≤ src1W ∨ src1W + 8 ≤ spF)
    (hs2Hi : src2W + 8 ≤ 1024) (hs2Disj : spF + 12 ≤ src2W ∨ src2W + 8 ≤ spF)
    (hpc : fs.pc = 0x000000ec#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * (spF + 12)))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * src1W))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * src2W))
    (hra : fs.getR .x1 = retPc) (hf2 : fs.f2.entries = []) :
    ∃ s1, Core1Pure cid mulPass1Pcs fs s1 ∧
      s1.pc = 0x000002ca#32 ∧
      s1.getR .x2 = BitVec.ofNat 32 (4 * spF) ∧
      s1.getR .x11 = BitVec.ofNat 32 (4 * (spF + 4)) ∧
      s1.getR .x12 = BitVec.ofNat 32 (4 * (src2W + 4)) ∧
      limbs32Val [s1.mem (BitVec.ofNat 10 (spF + 0)), s1.mem (BitVec.ofNat 10 (spF + 1)),
        s1.mem (BitVec.ofNat 10 (spF + 2)), s1.mem (BitVec.ofNat 10 (spF + 3)),
        s1.mem (BitVec.ofNat 10 (spF + 4)), s1.mem (BitVec.ofNat 10 (spF + 5)),
        s1.mem (BitVec.ofNat 10 (spF + 6)), s1.mem (BitVec.ofNat 10 (spF + 7)),
        s1.getR .x5, s1.getR .x6, s1.getR .x7, s1.getR .x26] =
        limbs32Val [fs.mem (BitVec.ofNat 10 (src1W + 0)), fs.mem (BitVec.ofNat 10 (src1W + 1)),
          fs.mem (BitVec.ofNat 10 (src1W + 2)), fs.mem (BitVec.ofNat 10 (src1W + 3))] *
        memVal8 fs src2W ∧
      (∀ addr : BitVec 10, addr.toNat < spF ∨ spF + 8 ≤ addr.toNat → s1.mem addr = fs.mem addr) ∧
      s1.f0 = fs.f0 ∧ s1.f1 = fs.f1 ∧
      s1.f2.entries = [BitVec.ofNat 32 (4 * src1W), BitVec.ofNat 32 (4 * dstW), retPc] ∧
      s1.f3 = fs.f3 := by
  let a (i : Nat) := fs.mem (BitVec.ofNat 10 (src1W + i))
  let b (i : Nat) := fs.mem (BitVec.ofNat 10 (src2W + i))
  have hspSub : BitVec.ofNat 32 (4 * (spF + 12)) + 0xffffffd0#32 = BitVec.ofNat 32 (4 * spF) := by
    simpa [Nat.add_sub_cancel] using bv32_ptr_sub (spF + 12) 12 (by omega) hspHi
  have hW2_0 : fs.f2.writable = true := by simp [BioFifo.writable, bioFifoDepth, hf2]
  have hW2_1 : (fs.f2.push (BitVec.ofNat 32 (4 * src1W))).writable = true := by
    simp [BioFifo.writable, bioFifoDepth, BioFifo.push, hf2]
  have hW2_2 : ((fs.f2.push (BitVec.ofNat 32 (4 * src1W))).push (BitVec.ofNat 32 (4 *
    dstW))).writable = true := by
    simp [BioFifo.writable, bioFifoDepth, BioFifo.push, hf2]
  have hPro1aR : opsReady ed25519_1core.imageBytes mulProOps1a fs := by
    refine ⟨trivial, ?_, ?_, ?_, trivial⟩
    · dsimp only [execOpPure, fastOpReady]; rw [getFifo_2, f2_setR]; exact hW2_0
    · dsimp only [execOpPure, fastOpReady]
      rw [getFifo_2, f2_setFifo_2, getFifo_2, f2_setR, getR_setR_ne _ .x2 .x11 _ (by decide), ha1]
      exact hW2_1
    · dsimp only [execOpPure, fastOpReady]
      rw [getFifo_2, f2_setFifo_2, getFifo_2, f2_setFifo_2, getFifo_2, f2_setR, getR_setFifo,
        getR_setR_ne _ .x2 .x10 _ (by decide), getR_setR_ne _ .x2 .x11 _ (by decide), ha0, ha1]
      exact hW2_2
  obtain ⟨spAa, hspAa⟩ : ∃ x, x = execOpsPure mulProOps1a fs := ⟨_, rfl⟩
  have hspAaR : ∀ r, spAa.getR r = if r = .x2 then BitVec.ofNat 32 (4 * spF) else fs.getR r :=
    fun r => by
    rw [hspAa]; dsimp only [mulProOps1a, execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hsp, hspSub]
  have hspAaM : spAa.mem = fs.mem := by
    rw [hspAa]; dsimp only [mulProOps1a, execOpsPure, execOpPure]; simp only [mem_setR, mem_setFifo]
  have hspAaF : spAa.f0 = fs.f0 ∧ spAa.f1 = fs.f1 ∧
      spAa.f2.entries = [BitVec.ofNat 32 (4 * src1W), BitVec.ofNat 32 (4 * dstW), retPc] ∧
      spAa.f3 = fs.f3 := by
    refine ⟨by rw [hspAa]; dsimp only [mulProOps1a, execOpsPure, execOpPure]; rw [f0_setFifo_2,
      f0_setFifo_2, f0_setFifo_2, f0_setR],
      by rw [hspAa]; dsimp only [mulProOps1a, execOpsPure, execOpPure]; rw [f1_setFifo_2,
        f1_setFifo_2, f1_setFifo_2, f1_setR],
      ?_,
      by rw [hspAa]; dsimp only [mulProOps1a, execOpsPure, execOpPure]; rw [f3_setFifo_2,
        f3_setFifo_2, f3_setFifo_2, f3_setR]⟩
    rw [hspAa]; dsimp only [mulProOps1a, execOpsPure, execOpPure]
    rw [f2_setFifo_2, getFifo_2, f2_setFifo_2, getFifo_2, f2_setFifo_2, getFifo_2, f2_setR,
      getR_setFifo, getR_setFifo, getR_setFifo, getR_setR_ne _ .x2 .x1 _ (by decide),
      getR_setR_ne _ .x2 .x10 _ (by decide), getR_setR_ne _ .x2 .x11 _ (by decide), ha1, ha0, hra]
    rw [bioFifo_push_entries hW2_2, bioFifo_push_entries hW2_1, bioFifo_push_entries hW2_0, hf2]
    rfl
  have hZ7 := execOpsPure_sw_zeros [1, 2, 3, 4, 5, 6, 7] spAa spF (by rw [hspAaR]; rfl) hspLo
    (fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
  obtain ⟨spA, hspA⟩ : ∃ x, x = execOpsPure mulProOps1b spAa := ⟨_, rfl⟩
  have hspA' : spA = execOpsPure ([1, 2, 3, 4, 5, 6, 7].map fun k =>
    FastOp.sw .x0 .x2 (BitVec.ofNat 32 (4 * k))) spAa := hspA
  rw [← hspA'] at hZ7
  have hspAR : ∀ r, spA.getR r = if r = .x2 then BitVec.ofNat 32 (4 * spF) else fs.getR r :=
    fun r =>
    (hZ7.2.1 r).trans (hspAaR r)
  have hspAM_zero : ∀ k, 1 ≤ k → k ≤ 7 → spA.mem (BitVec.ofNat 10 (spF + k)) = 0#32 := by
    intro k hk1 hk7; exact hZ7.2.2.1 k (by
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
  have hspAM_out : ∀ addr : BitVec 10,
    addr.toNat < spF + 1 ∨ spF + 8 ≤ addr.toNat → spA.mem addr = fs.mem addr := by
    intro addr ha
    rw [hZ7.2.2.2.1 addr (fun k hk he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      subst he
      have hkB : 1 ≤ k ∧ k ≤ 7 := by rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : spF + k < 1024)] at ha; omega), hspAaM]
  have hspAF : spA.f0 = fs.f0 ∧ spA.f1 = fs.f1 ∧
      spA.f2.entries = [BitVec.ofNat 32 (4 * src1W), BitVec.ofNat 32 (4 * dstW), retPc] ∧
      spA.f3 = fs.f3 :=
    ⟨hZ7.2.2.2.2.1.trans hspAaF.1, hZ7.2.2.2.2.2.1.trans hspAaF.2.1,
     by rw [hZ7.2.2.2.2.2.2.1]; exact hspAaF.2.2.1, hZ7.2.2.2.2.2.2.2.trans hspAaF.2.2.2⟩
  have hspAS1 : ∀ k, k < 8 → spA.mem (BitVec.ofNat 10 (src1W + k)) = a k := fun k hk =>
    hspAM_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hspAS2 : ∀ k, k < 8 → spA.mem (BitVec.ofNat 10 (src2W + k)) = b k := fun k hk =>
    hspAM_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hPro2aR : opsReady ed25519_1core.imageBytes mulProOps2a spA := by
    dsimp only [mulProOps2a, opsReady, execOpPure, fastOpReady]
    have hl0 := bv32_lw_ready src1W 0 (by omega) rfl
    have hl2 := bv32_lw_ready src1W 8 (by omega) rfl
    have hl3 := bv32_lw_ready src1W 12 (by omega) rfl
    have hl1 := bv32_lw_ready src1W 4 (by omega) rfl
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hspAR .x11, ha1,
      hl0.1, hl0.2, hl1.1, hl1.2, hl2.1, hl2.2, hl3.1, hl3.2, and_self]
  obtain ⟨spB, hspB⟩ : ∃ x, x = execOpsPure mulProOps2a spA := ⟨_, rfl⟩
  have hIdxS1_0 : (BitVec.ofNat 32 (4 * src1W) + 0#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src1W + 0) :=
    extractWordIdx_add src1W 0 (by omega)
  have hIdxS1_1 : (BitVec.ofNat 32 (4 * src1W) + 4#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src1W + 1) :=
    extractWordIdx_add src1W 1 (by omega)
  have hIdxS1_2 : (BitVec.ofNat 32 (4 * src1W) + 8#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src1W + 2) :=
    extractWordIdx_add src1W 2 (by omega)
  have hIdxS1_3 : (BitVec.ofNat 32 (4 * src1W) + 12#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src1W + 3) :=
    extractWordIdx_add src1W 3 (by omega)
  have hspBR : ∀ r, spB.getR r =
      if r = .x9 then a 1 else if r = .x4 then a 3 else if r = .x3 then a 2
      else if r = .x8 then a 0 else spA.getR r := fun r => by
    rw [hspB]; dsimp only [mulProOps2a, execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte, hspAR .x11, ha1,
      hIdxS1_0, hIdxS1_1, hIdxS1_2, hIdxS1_3,
      hspAS1 0 (by decide), hspAS1 1 (by decide), hspAS1 2 (by decide), hspAS1 3 (by decide)]
  have hspBMF : spB.mem = spA.mem ∧ spB.f0 = fs.f0 ∧ spB.f1 = fs.f1 ∧
      spB.f2.entries = [BitVec.ofNat 32 (4 * src1W), BitVec.ofNat 32 (4 * dstW), retPc] ∧
      spB.f3 = fs.f3 := by
    rw [hspB]; dsimp only [mulProOps2a, execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR,
      hspAF.1, hspAF.2.1, hspAF.2.2.1, hspAF.2.2.2, and_self]
  have hPro2bR : opsReady ed25519_1core.imageBytes mulProOps2b spB := by
    dsimp only [mulProOps2b, opsReady, execOpPure, fastOpReady]
    have hs0 := bv32_sw_ready spF 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    have hlb := bv32_lw_ready src2W 0 (by omega) rfl
    simp only [core1_getR_setR_ite, core1_getR_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte,
      hspBR .x2, hspBR .x12, hspAR .x2, hspAR .x12, ha2, hlb.1, hlb.2, hs0.1, hs0.2.1, hs0.2.2,
        and_self]
  have hPro := Core1Pure.of_straight cid core1MulProBlk 0x0ec 0x11e
    (((mulProOps1a ++ mulProOps1b) ++ mulProOps2a) ++ mulProOps2b) fs
    cert_pro.1 cert_pro.2.1 cert_pro.2.2 hpc
    (by simp only [opsReady_append, execOpsPure_append, ← hspAa, ← hspA, ← hspB]
        exact ⟨⟨⟨hPro1aR, hZ7.1⟩, hPro2aR⟩, hPro2bR⟩)
  obtain ⟨sp0, hsp0⟩ : ∃ x, x = execOpsPure mulProOps2b spB := ⟨_, rfl⟩
  replace hPro : Core1Pure cid (fastBlockPcs core1MulProBlk) fs
    { sp0 with pc := BitVec.ofNat 32 0x11e } :=
    hPro.castPost (by simp only [execOpsPure_append, ← hspAa, ← hspA, ← hspB, ← hsp0])
  have hIdxSp0 : (BitVec.ofNat 32 (4 * spF) + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (spF + 0) :=
    extractWordIdx_add spF 0 (by omega)
  have hIdxS2 : (BitVec.ofNat 32 (4 * src2W) + 0#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src2W + 0) :=
    extractWordIdx_add src2W 0 (by omega)
  have hsp0R : ∀ r, sp0.getR r =
      if r = .x5 then rvMulhu (a 0) (b 0)
      else if r = .x13 then a 0 * b 0
      else if r = .x27 then b 0
      else if r = .x11 then BitVec.ofNat 32 (4 * spF)
      else if r = .x9 then a 1
      else if r = .x4 then a 3
      else if r = .x3 then a 2
      else if r = .x8 then a 0
      else spA.getR r := fun r => by
    rw [hsp0]; dsimp only [mulProOps2b, execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, mem_setR, core1_getR_x0, BitVec.zero_add,
      reduceCtorEq, ↓reduceIte, hspBMF.1, hspBR .x2, hspBR .x12, hspBR .x8, hspAR .x2, hspAR .x12,
        ha2,
      hIdxS2, hspAS2 0 (by decide)]
    rw [hspBR r]
  have hsp0M : ∀ addr,
    sp0.mem addr = if addr = BitVec.ofNat 10 (spF + 0) then a 0 * b 0 else spA.mem addr :=
    fun addr => by
    rw [hsp0]; dsimp only [mulProOps2b, execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, core1_getR_x0,
      BitVec.zero_add,
      reduceCtorEq, ↓reduceIte, hspBMF.1, hspBR .x2, hspBR .x12, hspBR .x8, hspAR .x2, hspAR .x12,
        ha2,
      hIdxSp0, hIdxS2, hspAS2 0 (by decide)]
  have hsp0F : sp0.f0 = fs.f0 ∧ sp0.f1 = fs.f1 ∧
      sp0.f2.entries = [BitVec.ofNat 32 (4 * src1W), BitVec.ofNat 32 (4 * dstW), retPc] ∧
      sp0.f3 = fs.f3 := by
    rw [hsp0]; dsimp only [mulProOps2b, execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem,
      f3_writeMem,
      hspBMF.2.1, hspBMF.2.2.1, hspBMF.2.2.2.1, hspBMF.2.2.2.2, and_self]
  have hCall1 := Core1Pure.of_step cid 0x11e (.jal .x1 0x000002c2#32) 2
    { sp0 with pc := BitVec.ofNat 32 0x11e } cert_c2 rfl rfl trivial
  obtain ⟨sp0c, hsp0c⟩ : ∃ x, x = sp0.setR .x1 0x00000120#32 := ⟨_, rfl⟩
  have hCall1Eq : execFastOp cid {} (.jal .x1 0x000002c2#32) 2
    { sp0 with pc := BitVec.ofNat 32 0x11e } =
      { sp0c with pc := BitVec.ofNat 32 0x3e0 } := by
        dsimp only [execFastOp]; rw [hsp0c]; cases sp0; rfl
  rw [hCall1Eq] at hCall1
  have ⟨s1j, hJ1, h1jpc, h1jx10, h1jMath, h1jKeep, h1jm, h1jf0, h1jf1, h1jf2, h1jf3⟩ :=
    core1_mul_j0_spec cid { sp0c with pc := BitVec.ofNat 32 0x3e0 } 0x00000120#32 rfl
      (by rw [getR_with_pc, hsp0c, getR_setR_same _ .x1 _ (by decide)]) (by decide)
  have h1jRegs : s1j.getR .x8 = a 0 ∧ s1j.getR .x9 = a 1 ∧ s1j.getR .x3 = a 2 ∧ s1j.getR .x4 = a 3 ∧
      s1j.getR .x11 = BitVec.ofNat 32 (4 * spF) ∧ s1j.getR .x12 = BitVec.ofNat 32 (4 * src2W) ∧
      s1j.getR .x2 = BitVec.ofNat 32 (4 * spF) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [h1jKeep _ (by simp), getR_with_pc, hsp0c, getR_setR_ne _ .x1 _ _ (by decide), hsp0R]
      simp only [reduceCtorEq, ↓reduceIte, hspAR, ha2]
  have ⟨s1, hL1, h1pc, h1x11, h1x12, h1Math, h1Frame, h1x2, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_mul_4x_loop_spec cid s1j spF src2W h1jpc h1jx10 h1jRegs.2.2.2.2.1 h1jRegs.2.2.2.2.2.1
      (by omega) (by omega) hs2Hi (by omega)
  have hPass1Val : limbs32Val [s1.mem (BitVec.ofNat 10 (spF + 0)),
    s1.mem (BitVec.ofNat 10 (spF + 1)),
      s1.mem (BitVec.ofNat 10 (spF + 2)), s1.mem (BitVec.ofNat 10 (spF + 3)),
      s1.mem (BitVec.ofNat 10 (spF + 4)), s1.mem (BitVec.ofNat 10 (spF + 5)),
      s1.mem (BitVec.ofNat 10 (spF + 6)), s1.mem (BitVec.ofNat 10 (spF + 7)),
      s1.getR .x5, s1.getR .x6, s1.getR .x7, s1.getR .x26] =
      limbs32Val [a 0, a 1, a 2, a 3] * memVal8 fs src2W := by
    have hm10 : s1.mem (BitVec.ofNat 10 (spF + 0)) = a 0 * b 0 := by
      rw [h1Frame _ (by left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        h1jm, mem_with_pc, hsp0c, mem_setR, hsp0M]; simp
    have h0eq : (a 0 * b 0).toNat + 2 ^ 32 * limbs32Val [s1j.getR .x6, s1j.getR .x7, s1j.getR .x26,
      s1j.getR .x5] =
        (0#32 : BitVec 32).toNat + limbs32Val [a 0, a 1, a 2, a 3] * (b 0).toNat := by
      have hm := bv32_mul_mulhu (a 0) (b 0)
      have hj := h1jMath
      simp only [getR_with_pc, hsp0c, core1_getR_setR_ite, hsp0R, reduceCtorEq, ↓reduceIte] at hj
      rw [hj]; change (a 0 * b 0).toNat + 2 ^ 32 * ((rvMulhu (a 0) (b 0)).toNat +
        limbs32Val [a 1, a 2,
          a 3] * (b 0).toNat) = 0 + ((a 0).toNat + 2 ^ 32 * limbs32Val [a 1, a 2,
          a 3]) * (b 0).toNat
      have hrc : 2 ^ 32 * (limbs32Val [a 1, a 2, a 3] * (b 0).toNat) =
          2 ^ 32 * limbs32Val [a 1, a 2, a 3] * (b 0).toNat := (Nat.mul_assoc ..).symm
      rw [Nat.add_mul, Nat.mul_add, hrc]; omega
    have hmInit : ∀ k, 1 ≤ k → k ≤ 7 → s1j.mem (BitVec.ofNat 10 (spF + k)) = 0#32 :=
      fun k hk1 hk7 => by
      rw [h1jm, mem_with_pc, hsp0c, mem_setR, hsp0M]
      simp only [bv10_ne_of_ne (by omega) (by omega) (by omega : spF + k ≠ spF + 0), ↓reduceIte]
      exact hspAM_zero k hk1 hk7
    have hmSrc : ∀ k, k < 8 → s1j.mem (BitVec.ofNat 10 (src2W + k)) = b k := fun k hk => by
      rw [h1jm, mem_with_pc, hsp0c, mem_setR, hsp0M]
      simp only [bv10_ne_of_ne (by omega) (by omega) (by omega : src2W + k ≠ spF + 0), ↓reduceIte]
      exact hspAS2 k hk
    rw [hmInit 1 (by decide) (by decide), hmInit 2 (by decide) (by decide),
      hmInit 3 (by decide) (by decide), hmInit 4 (by decide) (by decide),
      hmInit 5 (by decide) (by decide), hmInit 6 (by decide) (by decide),
      hmInit 7 (by decide) (by decide),
      hmSrc 1 (by decide), hmSrc 2 (by decide), hmSrc 3 (by decide), hmSrc 4 (by decide),
      hmSrc 5 (by decide), hmSrc 6 (by decide), hmSrc 7 (by decide),
      h1jRegs.1, h1jRegs.2.1, h1jRegs.2.2.1, h1jRegs.2.2.2.1] at h1Math
    have hRes :=
      mul_pass_val_eq (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
      (s1.mem (BitVec.ofNat 10 (spF + 0))) (s1.mem (BitVec.ofNat 10 (spF + 1)))
      (s1.mem (BitVec.ofNat 10 (spF + 2))) (s1.mem (BitVec.ofNat 10 (spF + 3)))
      (s1.mem (BitVec.ofNat 10 (spF + 4))) (s1.mem (BitVec.ofNat 10 (spF + 5)))
      (s1.mem (BitVec.ofNat 10 (spF + 6))) (s1.mem (BitVec.ofNat 10 (spF + 7)))
      (s1.getR .x5) (s1.getR .x6) (s1.getR .x7) (s1.getR .x26)
      0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32
      (s1j.getR .x6) (s1j.getR .x7) (s1j.getR .x26) (s1j.getR .x5) (by rw [hm10]; exact h0eq) h1Math
    have hZ8 : limbs32Val [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] = 0 := by decide
    have hB8 : limbs32Val [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] = memVal8 fs src2W := by
      simp [memVal8, memSlice8, b]
    rw [hZ8, Nat.zero_add, hB8] at hRes; exact hRes
  refine ⟨s1, ?_, h1pc, h1x2.trans h1jRegs.2.2.2.2.2.2, h1x11, h1x12, hPass1Val,
    fun addr ha => by
      rw [h1Frame addr (by omega), h1jm, mem_with_pc, hsp0c, mem_setR, hsp0M]
      have hne0 : addr ≠ BitVec.ofNat 10 (spF + 0) := fun he => by
        subst he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : spF + 0 < 1024)] at ha; omega
      simp only [hne0, ↓reduceIte]
      exact hspAM_out addr (by omega),
    by rw [h1f0, h1jf0, f0_with_pc, hsp0c, f0_setR, hsp0F.1],
    by rw [h1f1, h1jf1, f1_with_pc, hsp0c, f1_setR, hsp0F.2.1],
    by rw [h1f2, h1jf2, f2_with_pc, hsp0c, f2_setR, hsp0F.2.2.1],
    by rw [h1f3, h1jf3, f3_with_pc, hsp0c, f3_setR, hsp0F.2.2.2]⟩
  exact ((hPro.trans hCall1).trans hJ1).trans hL1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
