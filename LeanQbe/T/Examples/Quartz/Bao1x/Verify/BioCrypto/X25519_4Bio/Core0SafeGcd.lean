/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core0Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Core 0 SafeGCD, Output & Full-Program `CoreIoExec 0` Driver (`X25519_4Bio.Core0SafeGcd`)

Completes `Core0Driver` with Core 0's final `cswap(x2, x3)`, `z2f` receive & freeze & broadcast,
all 20 SafeGCD `divsteps_n` rounds, `dFinal` receive/freeze/conditional-negate, final
`x2f * dInv` multiply & freeze, output `out[0..7] -> FIFO2`, cycle count `-> FIFO3`, hardware
halt at `pc = 0x0f0a`, and the top-level zero-Kraken-TCB `core0_full_exec` theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

/-! ## 1. Stack Helpers & Static Decode Certificates (`0x0df8..0x0f0a`) -/

private theorem c0s_stack_ok (ofs : Nat) (h : ofs ≤ 144) (ha : ofs % 4 = 0) :
    isCoreStackAddr 0 (c0Sp + BitVec.ofNat 32 ofs) := by
  have ht : (c0Sp + BitVec.ofNat 32 ofs).toNat = 3948 + ofs := by
    have hsp : c0Sp.toNat = 3948 := rfl
    rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat]; omega
  have hcb : coreStackBase 0 = 0x0f34 := rfl
  exact ⟨by rw [hcb]; omega, by omega, by omega⟩

private theorem c0s_local_ok (ofs : Nat) (h : ofs ≤ 144) (ha : ofs % 4 = 0) :
    isLocalWordAddr (c0Sp + BitVec.ofNat 32 ofs) :=
  let ⟨_, h1, h2⟩ := c0s_stack_ok ofs h ha; ⟨h1, h2⟩

private theorem c0s_idx_toNat (ofs : Nat) (h : ofs ≤ 144) (ha : ofs % 4 = 0) :
    ((c0Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10).toNat = 987 + ofs / 4 := by
  have ht : (c0Sp + BitVec.ofNat 32 ofs).toNat = 3948 + ofs := by
    have hsp : c0Sp.toNat = 3948 := rfl
    rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat]; omega
  rw [BitVec.extractLsb'_toNat, ht, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]; omega

private theorem c0s_bv32_add4 (ofs : Nat) (_ : ofs ≤ 144) :
    c0Sp + BitVec.ofNat 32 ofs + (4 : Int64).toBitVec.setWidth 32 =
      c0Sp + BitVec.ofNat 32 (ofs + 4) := by
  apply BitVec.eq_of_toNat_eq
  have hsp : c0Sp.toNat = 3948 := rfl
  have h4 : ((4 : Int64).toBitVec.setWidth 32).toNat = 4 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hsp, h4,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem c0s_bv32_dec1 (k : Nat) (_ : k < 2 ^ 31) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
  rw [hm1]; omega

private theorem c0s_bne_nz (k : Nat) (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 k != 0#32) = decide (0 < k) := by
  by_cases h0 : k = 0
  · subst h0; decide
  · have hpos : 0 < k := Nat.pos_of_ne_zero h0
    rw [decide_eq_true hpos, bne_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat] at this
    have : (0#32 : BitVec 32).toNat = 0 := rfl; omega

private noncomputable def c0sFinSwHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0df8, .lw .x12 .x2 32, 2), (0x0dfa, .bin .add .x10 .x0 .x2, 2),
   (0x0dfc, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c0sFinSwBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dfe, .lw .x13 .x10 0, 2), (0x0e00, .fifoPush 2 .x13, 2),
   (0x0e02, .fifoPop .x14 0, 2), (0x0e04, .bin .xor .x14 .x14 .x13, 2),
   (0x0e06, .bin .and .x14 .x14 .x12, 2), (0x0e08, .bin .xor .x13 .x13 .x14, 2),
   (0x0e0a, .sw .x13 .x10 0, 2), (0x0e0c, .imm .addi .x10 .x10 4, 2),
   (0x0e0e, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0sPopZ2fHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e12, .nop, 2), (0x0e14, .imm .addi .x13 .x0 128, 4),
   (0x0e18, .evClr .x13, 2), (0x0e1a, .imm .slli .x13 .x13 3, 2),
   (0x0e1c, .evSet .x13, 2), (0x0e1e, .imm .addi .x10 .x2 32, 2),
   (0x0e20, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c0sPopZ2fBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e22, .fifoPop .x14 0, 2), (0x0e24, .sw .x14 .x10 0, 2),
   (0x0e26, .imm .addi .x10 .x10 4, 2), (0x0e28, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0sPreFrzOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e2c, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c0sSendZ2frHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e30, .imm .addi .x10 .x2 32, 2), (0x0e32, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0sSendZ2frBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e34, .lw .x14 .x10 0, 2), (0x0e36, .fifoPush 1 .x14, 2),
   (0x0e38, .imm .addi .x10 .x10 4, 2), (0x0e3a, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0sSgInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e3e, .imm .addi .x10 .x0 (-1), 2), (0x0e40, .imm .addi .x11 .x0 (-19), 2),
   (0x0e42, .lw .x12 .x2 32, 2), (0x0e44, .imm .addi .x13 .x0 20, 2),
   (0x0e46, .sw .x13 .x2 96, 2)]

private noncomputable def c0sSgHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e48, .lw .x13 .x2 96, 2), (0x0e4a, .imm .addi .x13 .x13 (-1), 2),
   (0x0e4c, .sw .x13 .x2 96, 2), (0x0e4e, .imm .addi .x7 .x0 3, 2)]

private noncomputable def c0sSgSet2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0e52, .imm .addi .x7 .x0 2, 2)]

private noncomputable def c0sSgAfterDivOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e56, .lw .x13 .x2 96, 2)]

private noncomputable def c0sSgBodyA1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0e5a, .fifoPush 1 .x8, 2), (0x0e5c, .fifoPush 1 .x9, 2),
   (0x0e5e, .fifoPush 2 .x5, 2), (0x0e60, .fifoPush 2 .x6, 2),
   (0x0e62, .fifoPush 1 .x5, 2), (0x0e64, .fifoPush 1 .x6, 2)]

private noncomputable def c0sSgBodyA2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0e66, .fifoPush 2 .x8, 2), (0x0e68, .fifoPush 2 .x9, 2),
   (0x0e6a, .fifoPop .x11 0, 2), (0x0e6c, .imm .addi .x13 .x0 512, 4),
   (0x0e70, .bin .add .x27 .x0 .x13, 2)]

private noncomputable def c0sSgBodyBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e74, .evClr .x13, 2), (0x0e76, .fifoPop .x12 3, 2),
   (0x0e78, .imm .addi .x13 .x0 128, 4), (0x0e7c, .evSet .x13, 2)]

private noncomputable def c0sLastHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e80, .fifoPush 1 .x8, 2), (0x0e82, .fifoPush 1 .x9, 2),
   (0x0e84, .fifoPush 2 .x8, 2), (0x0e86, .fifoPush 2 .x9, 2),
   (0x0e88, .fifoPop .x15 0, 2), (0x0e8a, .sw .x15 .x2 104, 2),
   (0x0e8c, .imm .addi .x10 .x2 32, 2), (0x0e8e, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c0sPopDfBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e90, .fifoPop .x14 3, 2), (0x0e92, .sw .x14 .x10 0, 2),
   (0x0e94, .imm .addi .x10 .x10 4, 2), (0x0e96, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0sPreFrzDfOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e9a, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c0sCnegHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ea0, .lw .x8 .x2 104, 2), (0x0ea2, .imm .srai .x8 .x8 31, 2),
   (0x0ea4, .imm .addi .x5 .x0 0, 2), (0x0ea6, .imm .addi .x10 .x2 64, 2),
   (0x0ea8, .imm .addi .x11 .x2 32, 2), (0x0eaa, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0sCnegAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0eac, .lw .x13 .x10 0, 2), (0x0eae, .lw .x14 .x11 0, 2),
   (0x0eb0, .bin .sltu .x15 .x13 .x14, 4), (0x0eb4, .bin .sub .x13 .x13 .x14, 4),
   (0x0eb8, .bin .sltu .x9 .x13 .x5, 4), (0x0ebc, .bin .sub .x13 .x13 .x5, 4),
   (0x0ec0, .bin .add .x5 .x15 .x9, 4)]

private noncomputable def c0sCnegBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ec4, .bin .xor .x13 .x13 .x14, 2), (0x0ec6, .bin .and .x13 .x13 .x8, 2),
   (0x0ec8, .bin .xor .x14 .x14 .x13, 2), (0x0eca, .sw .x14 .x11 0, 2),
   (0x0ecc, .imm .addi .x10 .x10 4, 2), (0x0ece, .imm .addi .x11 .x11 4, 2),
   (0x0ed0, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0sPushDinvHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ed4, .imm .addi .x10 .x2 32, 2), (0x0ed6, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c0sPushDinvBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ed8, .lw .x14 .x10 0, 2), (0x0eda, .fifoPush 0 .x14, 2),
   (0x0edc, .imm .addi .x10 .x10 4, 2), (0x0ede, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0sFinMulPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ee2, .bin .add .x10 .x0 .x2, 2), (0x0ee4, .bin .add .x12 .x0 .x2, 2),
   (0x0ee6, .nop, 2)]

private noncomputable def c0sFinFrzPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0eec, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c0sOutHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ef2, .lw .x14 .x2 144, 2), (0x0ef4, .bin .sub .x13 .x13 .x14, 2),
   (0x0ef6, .imm .slli .x13 .x13 2, 2), (0x0ef8, .imm .srli .x13 .x13 2, 2),
   (0x0efa, .bin .add .x10 .x0 .x2, 2), (0x0efc, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0sOutBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0efe, .lw .x14 .x10 0, 2), (0x0f00, .fifoPush 2 .x14, 2),
   (0x0f02, .imm .addi .x10 .x10 4, 2), (0x0f04, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0sPushClkOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0f08, .fifoPush 3 .x13, 2)]

private theorem c0s_dec1 :
    decodeSLBlock4 0 0x0df8 3 = some c0sFinSwHeadOps ∧
    decodeSLBlock4 0 0x0dfe 9 = some c0sFinSwBodyOps ∧
    checkBranch4At 0 0x0e10 1 .x11 .x0 (-18) 2 = true ∧
    decodeSLBlock4 0 0x0e12 7 = some c0sPopZ2fHeadOps ∧
    decodeSLBlock4 0 0x0e22 4 = some c0sPopZ2fBodyOps ∧
    checkBranch4At 0 0x0e2a 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 0 0x0e2c 1 = some c0sPreFrzOps ∧
    checkJal4At 0 0x0e2e .x1 (-570) 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c0s_dec2 :
    decodeSLBlock4 0 0x0e30 2 = some c0sSendZ2frHeadOps ∧
    decodeSLBlock4 0 0x0e34 4 = some c0sSendZ2frBodyOps ∧
    checkBranch4At 0 0x0e3c 1 .x12 .x0 (-8) 2 = true ∧
    decodeSLBlock4 0 0x0e3e 5 = some c0sSgInitOps ∧
    decodeSLBlock4 0 0x0e48 4 = some c0sSgHeadOps ∧
    checkBranch4At 0 0x0e50 1 .x13 .x0 4 2 = true ∧
    decodeSLBlock4 0 0x0e52 1 = some c0sSgSet2Ops ∧
    checkJal4At 0 0x0e54 .x1 (-672) 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c0s_dec3 :
    decodeSLBlock4 0 0x0e56 1 = some c0sSgAfterDivOps ∧
    checkBranch4At 0 0x0e58 0 .x13 .x0 40 2 = true ∧
    (decodeSLBlock4 0 0x0e5a 6 = some c0sSgBodyA1Ops ∧
     decodeSLBlock4 0 0x0e66 5 = some c0sSgBodyA2Ops) ∧
    checkEvWait4At 0 0x0e72 .x12 2 = true ∧
    decodeSLBlock4 0 0x0e74 4 = some c0sSgBodyBOps ∧
    checkJal4At 0 0x0e7e .x0 (-54) 2 = true ∧
    decodeSLBlock4 0 0x0e80 8 = some c0sLastHeadOps ∧
    decodeSLBlock4 0 0x0e90 4 = some c0sPopDfBodyOps :=
  ⟨by decide, by decide, ⟨by decide, by decide⟩, by decide, by decide, by decide, by decide,
    by decide⟩

private theorem c0s_dec4 :
    checkBranch4At 0 0x0e98 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 0 0x0e9a 1 = some c0sPreFrzDfOps ∧
    checkJal4At 0 0x0e9c .x1 (-680) 2 = true ∧
    checkJal4At 0 0x0e9e .x1 (-558) 2 = true ∧
    decodeSLBlock4 0 0x0ea0 6 = some c0sCnegHeadOps ∧
    decodeSLBlock4 0 0x0eac 7 = some c0sCnegAOps ∧
    decodeSLBlock4 0 0x0ec4 7 = some c0sCnegBOps ∧
    checkBranch4At 0 0x0ed2 1 .x12 .x0 (-38) 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c0s_dec5 :
    decodeSLBlock4 0 0x0ed4 2 = some c0sPushDinvHeadOps ∧
    decodeSLBlock4 0 0x0ed8 4 = some c0sPushDinvBodyOps ∧
    checkBranch4At 0 0x0ee0 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 0 0x0ee2 3 = some c0sFinMulPreOps ∧
    checkJal4At 0 0x0ee8 .x1 (-3588) 4 = true ∧
    decodeSLBlock4 0 0x0eec 1 = some c0sFinFrzPreOps ∧
    checkJal4At 0 0x0eee .x1 (-762) 2 = true ∧
    checkReadClk4At 0 0x0ef0 .x13 2 = true ∧
    decodeSLBlock4 0 0x0ef2 6 = some c0sOutHeadOps ∧
    decodeSLBlock4 0 0x0efe 4 = some c0sOutBodyOps ∧
    checkBranch4At 0 0x0f06 1 .x12 .x0 (-8) 2 = true ∧
    decodeSLBlock4 0 0x0f08 1 = some c0sPushClkOps ∧
    checkHalt4At 0 0x0f0a = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 2. Parametric Loop Helpers (Final Cswap, FIFO Pop/Push, CondNeg) -/

private theorem c0s_fin_cswap_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (x2 x3 : List (BitVec 32)), x2.length = n → x3.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 32 → ofs % 4 = 0 →
    ∀ (mask : BitVec 32) (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 0 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0dfe#32 else 0x0e12#32) →
      c0.regs.X2 = c0Sp → c0.regs.X10 = c0Sp + BitVec.ofNat 32 ofs →
      c0.regs.X11 = BitVec.ofNat 32 n → c0.regs.X12 = mask →
      readWords im0 (c0Sp + BitVec.ofNat 32 ofs) n = x2 →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 0
          ((List.zipWith (fun w2 w3 =>
            [(0x0dfe#32, .pure), (0x0e00#32, .fifoPush 2 w2), (0x0e02#32, .fifoPop 0 w3),
             (0x0e04#32, .pure), (0x0e06#32, .pure), (0x0e08#32, .pure), (0x0e0a#32, .pure),
             (0x0e0c#32, .pure), (0x0e0e#32, .pure), (0x0e10#32, .pure)]) x2 x3).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 0 im1 ∧
        imemAgreeOutside im0 im1 (987 + ofs / 4) (987 + ofs / 4 + n) ∧
        readWords im1 (c0Sp + BitVec.ofNat 32 ofs) n = cswapWords x2 x3 mask ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0e12#32 ∧ c1.regs.X2 = c0Sp := by
  intro n
  induction n with
  | zero =>
    intro _ x2 x3 h2 h3 ofs _ _ mask c0 im0 hld hnt hnp hpc hsp _ _ _ _
    cases x2 <;> cases x3 <;> try (simp at h2 h3; done)
    exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, .refl _ _ _, rfl, hnt, hnp,
      by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle x2 x3 h2 h3 ofs hofs hal mask c0 im0 hld hnt hnp hpc hsp hx10 hx11 hx12 hrd0
    cases x2 with
    | nil => simp at h2
    | cons w2 r2 =>
      cases x3 with
      | nil => simp at h3
      | cons w3 r3 =>
        simp only [readWords, List.cons.injEq] at hrd0
        rcases hrd0 with ⟨hw2, hr2⟩
        rcases c0 with ⟨pc', ⟨x1, x2r, x3r, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
          gm, em, tr, pw⟩
        dsimp only at hnt hnp hpc hsp hx10 hx11 hx12 ⊢
        have hpc' : pc' = 0x0dfe#32 := by simpa using hpc
        subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx11; subst x12
        let c0' : BioCoreState :=
          ⟨0x0dfe#32, ⟨x1, c0Sp, x3r, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 ofs,
            BitVec.ofNat 32 (k + 1), mask, x13, x14, x15⟩, gm, em, false, none⟩
        have h0 : c0Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
            c0Sp + BitVec.ofNat 32 ofs := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have hB := coreIoExec_of_slBlock4 0 9 0x0dfe c0sFinSwBodyOps c0' im0 [w3]
          c0s_dec1.2.1 hld rfl rfl rfl (by
            dsimp only [SLBlock4Pre, c0sFinSwBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
              BioRegs.get, BioRegs.set, c0']
            rw [h0]
            exact ⟨c0s_local_ok ofs (by omega) hal, trivial, List.cons_ne_nil _ _, trivial, trivial,
              trivial, c0s_stack_ok ofs (by omega) hal, trivial, trivial, trivial⟩)
        dsimp only [evalSLBlock4, c0sFinSwBodyOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c0'] at hB
        rcases hB with ⟨hexB, hldB, _, _, _⟩
        have hx10' := c0s_bv32_add4 ofs (by omega)
        have hx11' := c0s_bv32_dec1 k (by omega)
        simp only [List.headD_cons, h0, hw2, hx10', hx11',
          show (0x0dfe#32 : BitVec 32) + 2#32 = 0x0e00#32 by decide,
          show (0x0e00#32 : BitVec 32) + 2#32 = 0x0e02#32 by decide,
          show (0x0e02#32 : BitVec 32) + 2#32 = 0x0e04#32 by decide,
          show (0x0e04#32 : BitVec 32) + 2#32 = 0x0e06#32 by decide,
          show (0x0e06#32 : BitVec 32) + 2#32 = 0x0e08#32 by decide,
          show (0x0e08#32 : BitVec 32) + 2#32 = 0x0e0a#32 by decide,
          show (0x0e0a#32 : BitVec 32) + 2#32 = 0x0e0c#32 by decide,
          show (0x0e0c#32 : BitVec 32) + 2#32 = 0x0e0e#32 by decide,
          show (0x0e0e#32 : BitVec 32) + 2#32 = 0x0e10#32 by decide] at hexB hldB
        let sw := w2 ^^^ ((w3 ^^^ w2) &&& mask)
        let imM := im0.writeWord ((c0Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) sw
        let cM : BioCoreState :=
          ⟨0x0e10#32, ⟨x1, c0Sp, x3r, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 (ofs + 4),
            BitVec.ofNat 32 k, mask, sw, (w3 ^^^ w2) &&& mask, x15⟩, gm, em, false, none⟩
        have hBr := coreIoExec_branch4_tgt 0 0x0e10 1 .x11 .x0 (-18) 2 0x0dfe#32 0x0e12#32
          cM imM c0s_dec1.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
        have hcond : (getSReg cM .x11 != getSReg cM .x0) = decide (0 < k) := c0s_bne_nz k (by omega)
        let cN : BioCoreState := { cM with pc := if 0 < k then 0x0dfe#32 else 0x0e12#32 }
        have hBr' : CoreIoExec 0 [(0x0e10#32, .pure)]
            (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
          hBr.conseq (fun _ _ h => h)
            (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
        have hidx := c0s_idx_toNat ofs (by omega) hal
        have hag1 : imemAgreeOutside im0 imM (987 + ofs / 4) (987 + ofs / 4 + 1) :=
          imemAgreeOutside_writeWord (by omega) (by omega) _
        have hr2M : readWords imM (c0Sp + BitVec.ofNat 32 (ofs + 4)) k = r2 := by
          have ht4 : (c0Sp + BitVec.ofNat 32 (ofs + 4)).toNat = 3948 + (ofs + 4) := by
            have hsp : c0Sp.toNat = 3948 := rfl
            rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat]; omega
          rw [drv_readWords_eq_of_agree (by omega) (by omega) hag1 (by right; omega),
            ← show c0Sp + BitVec.ofNat 32 ofs + 4#32 = c0Sp + BitVec.ofNat 32 (ofs + 4) from
              c0s_bv32_add4 ofs (by omega), hr2]
        rcases ih (by omega) r2 r3 (Nat.succ.inj h2) (Nat.succ.inj h3) (ofs + 4) (by omega)
          (by omega) mask cN imM hldB rfl rfl rfl rfl rfl rfl rfl hr2M with
          ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF, hspF⟩
        have hAll := (hexB.trans hBr').trans heRest
        simp only [List.zipWith_cons_cons, List.flatten_cons, List.cons_append,
          List.nil_append] at hAll ⊢
        refine ⟨cF, imF, hAll, hldF, fun idx hi =>
          by rw [hagRest idx (by omega), hag1 idx (by omega)],
          ?_, hntF, hnpF, hpcF, hspF⟩
        simp only [readWords, cswapWords, List.zipWith_cons_cons, List.cons.injEq]
        exact ⟨by rw [hagRest _ (by omega)]; exact drv_wr_eq _ _ _ _ rfl,
          by rw [show c0Sp + BitVec.ofNat 32 ofs + 4#32 = c0Sp + BitVec.ofNat 32 (ofs + 4) from
              c0s_bv32_add4 ofs (by omega)]; exact hrdRest⟩

private theorem c0s_pop_loop_exec (fid : FifoId) (pcB pcE : Nat)
    (ops : List (Nat × MiniOp4 × Nat))
    (hops : ops = [(pcB, .fifoPop .x14 fid, 2), (pcB + 2, .sw .x14 .x10 0, 2),
      (pcB + 4, .imm .addi .x10 .x10 4, 2), (pcB + 6, .imm .addi .x11 .x11 (-1), 2)])
    (hdec : decodeSLBlock4 0 pcB 4 = some ops)
    (hbr : checkBranch4At 0 (pcB + 8) 1 .x11 .x0 (-8) 2 = true)
    (hpcB2 : BitVec.ofNat 32 pcB + 2#32 = BitVec.ofNat 32 (pcB + 2))
    (hpcB4 : BitVec.ofNat 32 (pcB + 2) + 2#32 = BitVec.ofNat 32 (pcB + 4))
    (hpcB6 : BitVec.ofNat 32 (pcB + 4) + 2#32 = BitVec.ofNat 32 (pcB + 6))
    (hpcB8 : BitVec.ofNat 32 (pcB + 6) + 2#32 = BitVec.ofNat 32 (pcB + 8))
    (hbt : (BitVec.ofNat 32 (pcB + 8) + (-8 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 pcB)
    (hbf : BitVec.ofNat 32 (pcB + 8) + 2#32 = BitVec.ofNat 32 pcE) :
    ∀ (n : Nat), n ≤ 8 → ∀ (ws : List (BitVec 32)), ws.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 64 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 0 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then BitVec.ofNat 32 pcB else BitVec.ofNat 32 pcE) →
      c0.regs.X2 = c0Sp → c0.regs.X10 = c0Sp + BitVec.ofNat 32 ofs →
      c0.regs.X11 = BitVec.ofNat 32 n →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 0
          ((ws.map fun w =>
            [(BitVec.ofNat 32 pcB, .fifoPop fid w), (BitVec.ofNat 32 (pcB + 2), .pure),
             (BitVec.ofNat 32 (pcB + 4), .pure), (BitVec.ofNat 32 (pcB + 6), .pure),
             (BitVec.ofNat 32 (pcB + 8), .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 0 im1 ∧
        imemAgreeOutside im0 im1 (987 + ofs / 4) (987 + ofs / 4 + n) ∧
        readWords im1 (c0Sp + BitVec.ofNat 32 ofs) n = ws ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = BitVec.ofNat 32 pcE ∧ c1.regs.X2 = c0Sp := by
  subst hops
  intro n
  induction n with
  | zero =>
    intro _ ws hws ofs _ _ c0 im0 hld hnt hnp hpc hsp _ _
    cases ws with
    | cons _ _ => simp at hws
    | nil =>
      exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, .refl _ _ _, rfl, hnt, hnp,
        by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle ws hws ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx11
    cases ws with
    | nil => simp at hws
    | cons w rest =>
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hsp hx10 hx11 ⊢
      have hpc' : pc' = BitVec.ofNat 32 pcB := by simpa using hpc
      subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx11
      let c0' : BioCoreState :=
        ⟨BitVec.ofNat 32 pcB, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 ofs,
          BitVec.ofNat 32 (k + 1), x12, x13, x14, x15⟩, gm, em, false, none⟩
      have h0 : c0Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
          c0Sp + BitVec.ofNat 32 ofs := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have hB := coreIoExec_of_slBlock4 0 4 pcB _ c0' im0 [w] hdec hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set,
          c0']
        rw [h0]
        exact ⟨List.cons_ne_nil _ _, c0s_stack_ok ofs (by omega) hal, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
        c0'] at hB
      rcases hB with ⟨hexB, hldB, _, _, _⟩
      have hx10' := c0s_bv32_add4 ofs (by omega)
      have hx11' := c0s_bv32_dec1 k (by omega)
      simp only [List.headD_cons, h0, hx10', hx11', hpcB2, hpcB4, hpcB6, hpcB8] at hexB hldB
      let imM := im0.writeWord ((c0Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) w
      let cM : BioCoreState :=
        ⟨BitVec.ofNat 32 (pcB + 8), ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9,
          c0Sp + BitVec.ofNat 32 (ofs + 4), BitVec.ofNat 32 k, x12, x13, w, x15⟩, gm, em, false,
            none⟩
      have hBr := coreIoExec_branch4_tgt 0 (pcB + 8) 1 .x11 .x0 (-8) 2
        (BitVec.ofNat 32 pcB) (BitVec.ofNat 32 pcE) cM imM hbr hbt hbf hldB rfl rfl rfl
      have hcond : (getSReg cM .x11 != getSReg cM .x0) = decide (0 < k) := c0s_bne_nz k (by omega)
      let cN : BioCoreState :=
        { cM with pc := if 0 < k then BitVec.ofNat 32 pcB else BitVec.ofNat 32 pcE }
      have hBr' : CoreIoExec 0 [(BitVec.ofNat 32 (pcB + 8), .pure)]
          (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
        hBr.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
      have hidx := c0s_idx_toNat ofs (by omega) hal
      have hag1 : imemAgreeOutside im0 imM (987 + ofs / 4) (987 + ofs / 4 + 1) :=
        imemAgreeOutside_writeWord (by omega) (by omega) _
      rcases ih (by omega) rest (Nat.succ.inj hws) (ofs + 4) (by omega) (by omega) cN imM hldB
        rfl rfl rfl rfl rfl rfl with ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF,
          hspF⟩
      have hAll := (hexB.trans hBr').trans heRest
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
      refine ⟨cF, imF, hAll, hldF, fun idx hi =>
        by rw [hagRest idx (by omega), hag1 idx (by omega)],
        ?_, hntF, hnpF, hpcF, hspF⟩
      simp only [readWords, List.cons.injEq]
      exact ⟨by rw [hagRest _ (by omega)]; exact drv_wr_eq _ _ _ _ rfl,
        by rw [show c0Sp + BitVec.ofNat 32 ofs + 4#32 = c0Sp + BitVec.ofNat 32 (ofs + 4) from
            c0s_bv32_add4 ofs (by omega)]; exact hrdRest⟩

private theorem c0s_push_loop_x12_exec (fid : FifoId) (pcB pcE : Nat)
    (ops : List (Nat × MiniOp4 × Nat))
    (hops : ops = [(pcB, .lw .x14 .x10 0, 2), (pcB + 2, .fifoPush fid .x14, 2),
      (pcB + 4, .imm .addi .x10 .x10 4, 2), (pcB + 6, .imm .addi .x12 .x12 (-1), 2)])
    (hdec : decodeSLBlock4 0 pcB 4 = some ops)
    (hbr : checkBranch4At 0 (pcB + 8) 1 .x12 .x0 (-8) 2 = true)
    (hpcB2 : BitVec.ofNat 32 pcB + 2#32 = BitVec.ofNat 32 (pcB + 2))
    (hpcB4 : BitVec.ofNat 32 (pcB + 2) + 2#32 = BitVec.ofNat 32 (pcB + 4))
    (hpcB6 : BitVec.ofNat 32 (pcB + 4) + 2#32 = BitVec.ofNat 32 (pcB + 6))
    (hpcB8 : BitVec.ofNat 32 (pcB + 6) + 2#32 = BitVec.ofNat 32 (pcB + 8))
    (hbt : (BitVec.ofNat 32 (pcB + 8) + (-8 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 pcB)
    (hbf : BitVec.ofNat 32 (pcB + 8) + 2#32 = BitVec.ofNat 32 pcE) :
    ∀ (n : Nat), n ≤ 8 → ∀ (ws : List (BitVec 32)), ws.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 64 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 0 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then BitVec.ofNat 32 pcB else BitVec.ofNat 32 pcE) →
      c0.regs.X2 = c0Sp → c0.regs.X10 = c0Sp + BitVec.ofNat 32 ofs →
      c0.regs.X12 = BitVec.ofNat 32 n →
      readWords im0 (c0Sp + BitVec.ofNat 32 ofs) n = ws →
      ∃ c1 : BioCoreState,
        CoreIoExec 0
          ((ws.map fun w =>
            [(BitVec.ofNat 32 pcB, .pure), (BitVec.ofNat 32 (pcB + 2), .fifoPush fid w),
             (BitVec.ofNat 32 (pcB + 4), .pure), (BitVec.ofNat 32 (pcB + 6), .pure),
             (BitVec.ofNat 32 (pcB + 8), .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = BitVec.ofNat 32 pcE ∧ c1.regs.X2 = c0Sp ∧ c1.regs.X13 = c0.regs.X13 := by
  subst hops
  intro n
  induction n with
  | zero =>
    intro _ ws hws ofs _ _ c0 im0 _ hnt hnp hpc hsp _ _ _
    cases ws with
    | cons _ _ => simp at hws
    | nil =>
      exact ⟨c0, CoreIoExec.nil fun _ _ h => h, hnt, hnp, by simpa using hpc, hsp, rfl⟩
  | succ k ih =>
    intro hle ws hws ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx12 hrd
    cases ws with
    | nil => simp at hws
    | cons w rest =>
      simp only [readWords, List.cons.injEq] at hrd
      rcases hrd with ⟨hw, hrest⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hsp hx10 hx12 ⊢
      have hpc' : pc' = BitVec.ofNat 32 pcB := by simpa using hpc
      subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx12
      let c0' : BioCoreState :=
        ⟨BitVec.ofNat 32 pcB, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 ofs,
          x11, BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, gm, em, false, none⟩
      have h0 : c0Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
          c0Sp + BitVec.ofNat 32 ofs := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have hB := coreIoExec_of_slBlock4 0 4 pcB _ c0' im0 [] hdec hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
        rw [h0]; exact ⟨c0s_local_ok ofs (by omega) hal, trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
        c0'] at hB
      rcases hB with ⟨hexB, _, _, _, _⟩
      have hx10' := c0s_bv32_add4 ofs (by omega)
      have hx12' := c0s_bv32_dec1 k (by omega)
      simp only [h0, hw, hx10', hx12', hpcB2, hpcB4, hpcB6, hpcB8] at hexB
      let cM : BioCoreState :=
        ⟨BitVec.ofNat 32 (pcB + 8), ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9,
          c0Sp + BitVec.ofNat 32 (ofs + 4), x11, BitVec.ofNat 32 k, x13, w, x15⟩, gm, em, false,
            none⟩
      have hBr := coreIoExec_branch4_tgt 0 (pcB + 8) 1 .x12 .x0 (-8) 2
        (BitVec.ofNat 32 pcB) (BitVec.ofNat 32 pcE) cM im0 hbr hbt hbf hld rfl rfl rfl
      have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (0 < k) := c0s_bne_nz k (by omega)
      let cN : BioCoreState :=
        { cM with pc := if 0 < k then BitVec.ofNat 32 pcB else BitVec.ofNat 32 pcE }
      have hBr' : CoreIoExec 0 [(BitVec.ofNat 32 (pcB + 8), .pure)]
          (fun c im => c = cM ∧ im = im0) (fun c im => c = cN ∧ im = im0) :=
        hBr.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
      rw [show c0Sp + BitVec.ofNat 32 ofs + 4#32 = c0Sp + BitVec.ofNat 32 (ofs + 4) from
        c0s_bv32_add4 ofs (by omega)] at hrest
      rcases ih (by omega) rest (Nat.succ.inj hws) (ofs + 4) (by omega) (by omega) cN im0 hld
        rfl rfl rfl rfl rfl rfl hrest with ⟨cF, heRest, hntF, hnpF, hpcF, hspF, hx13F⟩
      have hAll := (hexB.trans hBr').trans heRest
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
      exact ⟨cF, hAll, hntF, hnpF, hpcF, hspF, hx13F⟩

private theorem c0s_push_dinv_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (ws : List (BitVec 32)), ws.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 64 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 0 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0ed8#32 else 0x0ee2#32) →
      c0.regs.X2 = c0Sp → c0.regs.X10 = c0Sp + BitVec.ofNat 32 ofs →
      c0.regs.X11 = BitVec.ofNat 32 n →
      readWords im0 (c0Sp + BitVec.ofNat 32 ofs) n = ws →
      ∃ c1 : BioCoreState,
        CoreIoExec 0
          ((ws.map fun w =>
            [(0x0ed8#32, .pure), (0x0eda#32, .fifoPush 0 w),
             (0x0edc#32, .pure), (0x0ede#32, .pure), (0x0ee0#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0ee2#32 ∧ c1.regs.X2 = c0Sp := by
  intro n
  induction n with
  | zero =>
    intro _ ws hws ofs _ _ c0 im0 _ hnt hnp hpc hsp _ _ _
    cases ws with
    | cons _ _ => simp at hws
    | nil => exact ⟨c0, CoreIoExec.nil fun _ _ h => h, hnt, hnp, by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle ws hws ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx11 hrd
    cases ws with
    | nil => simp at hws
    | cons w rest =>
      simp only [readWords, List.cons.injEq] at hrd
      rcases hrd with ⟨hw, hrest⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hsp hx10 hx11 ⊢
      have hpc' : pc' = 0x0ed8#32 := by simpa using hpc
      subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx11
      let c0' : BioCoreState :=
        ⟨0x0ed8#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 ofs,
          BitVec.ofNat 32 (k + 1), x12, x13, x14, x15⟩, gm, em, false, none⟩
      have h0 : c0Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
          c0Sp + BitVec.ofNat 32 ofs := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have hB := coreIoExec_of_slBlock4 0 4 0x0ed8 c0sPushDinvBodyOps c0' im0 []
        c0s_dec5.2.1 hld rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c0sPushDinvBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
            c0']
          rw [h0]; exact ⟨c0s_local_ok ofs (by omega) hal, trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c0sPushDinvBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at hB
      rcases hB with ⟨hexB, _, _, _, _⟩
      have hx10' := c0s_bv32_add4 ofs (by omega)
      have hx11' := c0s_bv32_dec1 k (by omega)
      simp only [h0, hw, hx10', hx11',
        show (0x0ed8#32 : BitVec 32) + 2#32 = 0x0eda#32 by decide,
        show (0x0eda#32 : BitVec 32) + 2#32 = 0x0edc#32 by decide,
        show (0x0edc#32 : BitVec 32) + 2#32 = 0x0ede#32 by decide,
        show (0x0ede#32 : BitVec 32) + 2#32 = 0x0ee0#32 by decide] at hexB
      let cM : BioCoreState :=
        ⟨0x0ee0#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 (ofs + 4),
          BitVec.ofNat 32 k, x12, x13, w, x15⟩, gm, em, false, none⟩
      have hBr := coreIoExec_branch4_tgt 0 0x0ee0 1 .x11 .x0 (-8) 2 0x0ed8#32 0x0ee2#32
        cM im0 c0s_dec5.2.2.1 (by decide) (by decide) hld rfl rfl rfl
      have hcond : (getSReg cM .x11 != getSReg cM .x0) = decide (0 < k) := c0s_bne_nz k (by omega)
      let cN : BioCoreState := { cM with pc := if 0 < k then 0x0ed8#32 else 0x0ee2#32 }
      have hBr' : CoreIoExec 0 [(0x0ee0#32, .pure)]
          (fun c im => c = cM ∧ im = im0) (fun c im => c = cN ∧ im = im0) :=
        hBr.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
      rw [show c0Sp + BitVec.ofNat 32 ofs + 4#32 = c0Sp + BitVec.ofNat 32 (ofs + 4) from
        c0s_bv32_add4 ofs (by omega)] at hrest
      rcases ih (by omega) rest (Nat.succ.inj hws) (ofs + 4) (by omega) (by omega) cN im0 hld
        rfl rfl rfl rfl rfl rfl hrest with ⟨cF, heRest, hntF, hnpF, hpcF, hspF⟩
      have hAll := (hexB.trans hBr').trans heRest
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
      exact ⟨cF, hAll, hntF, hnpF, hpcF, hspF⟩

private theorem c0s_condNeg_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (ps ds : List (BitVec 32)), ps.length = n → ds.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 32 → ofs % 4 = 0 →
    ∀ (negMask bor : BitVec 32) (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 0 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0eac#32 else 0x0ed4#32) →
      c0.regs.X2 = c0Sp →
      c0.regs.X8 = negMask → c0.regs.X5 = bor →
      c0.regs.X10 = c0Sp + BitVec.ofNat 32 (64 + ofs) →
      c0.regs.X11 = c0Sp + BitVec.ofNat 32 (32 + ofs) →
      c0.regs.X12 = BitVec.ofNat 32 n →
      readWords im0 (c0Sp + BitVec.ofNat 32 (64 + ofs)) n = ps →
      readWords im0 (c0Sp + BitVec.ofNat 32 (32 + ofs)) n = ds →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 0
          ((List.replicate n
            [(0x0eac#32, .pure), (0x0eae#32, .pure), (0x0eb0#32, .pure), (0x0eb4#32, .pure),
             (0x0eb8#32, .pure), (0x0ebc#32, .pure), (0x0ec0#32, .pure), (0x0ec4#32, .pure),
             (0x0ec6#32, .pure), (0x0ec8#32, .pure), (0x0eca#32, .pure), (0x0ecc#32, .pure),
             (0x0ece#32, .pure), (0x0ed0#32, .pure), (0x0ed2#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 0 im1 ∧
        imemAgreeOutside im0 im1 (995 + ofs / 4) (995 + ofs / 4 + n) ∧
        readWords im1 (c0Sp + BitVec.ofNat 32 (32 + ofs)) n = condNegLoop negMask ps ds bor ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0ed4#32 ∧ c1.regs.X2 = c0Sp := by
  intro n
  induction n with
  | zero =>
    intro _ ps ds hp hd ofs _ _ negMask bor c0 im0 hld hnt hnp hpc hsp _ _ _ _ _ _ _
    cases ps <;> cases ds <;> try (simp at hp hd; done)
    exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, .refl _ _ _, rfl, hnt, hnp,
      by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle ps ds hp hd ofs hofs hal negMask bor c0 im0 hld hnt hnp hpc hsp hx8 hx5 hx10 hx11 hx12
      hrp hrd
    cases ps with
    | nil => simp at hp
    | cons pi rp =>
      cases ds with
      | nil => simp at hd
      | cons di rd =>
        simp only [readWords, List.cons.injEq] at hrp hrd
        rcases hrp with ⟨hpi, hrp'⟩; rcases hrd with ⟨hdi, hrd'⟩
        rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
          gm, em, tr, pw⟩
        dsimp only at hnt hnp hpc hsp hx8 hx5 hx10 hx11 hx12 ⊢
        have hpc' : pc' = 0x0eac#32 := by simpa using hpc
        subst tr; subst pw; subst hpc'; subst hsp; subst x8; subst x5; subst hx10; subst hx11
        subst hx12
        let c0' : BioCoreState :=
          ⟨0x0eac#32, ⟨x1, c0Sp, x3, x4, bor, x6, x7, negMask, x9,
            c0Sp + BitVec.ofNat 32 (64 + ofs), c0Sp + BitVec.ofNat 32 (32 + ofs),
            BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, gm, em, false, none⟩
        have h0p : c0Sp + BitVec.ofNat 32 (64 + ofs) + (0 : Int64).toBitVec.setWidth 32 =
            c0Sp + BitVec.ofNat 32 (64 + ofs) := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have h0d : c0Sp + BitVec.ofNat 32 (32 + ofs) + (0 : Int64).toBitVec.setWidth 32 =
            c0Sp + BitVec.ofNat 32 (32 + ofs) := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have hA := coreIoExec_of_slBlock4 0 7 0x0eac c0sCnegAOps c0' im0 []
          c0s_dec4.2.2.2.2.2.1 hld rfl rfl rfl (by
            dsimp only [SLBlock4Pre, c0sCnegAOps, Mini4Pre, execMini4, getSReg, setSReg,
              BioRegs.get, BioRegs.set, c0']
            rw [h0p, h0d]
            exact ⟨c0s_local_ok (64 + ofs) (by omega) (by omega),
              c0s_local_ok (32 + ofs) (by omega) (by omega),
              trivial, trivial, trivial, trivial, trivial, trivial⟩)
        dsimp only [evalSLBlock4, c0sCnegAOps, execMini4, evalBinOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c0'] at hA
        let b1 : BitVec 32 := if pi.ult di then 1#32 else 0#32
        let d1 := pi - di
        let b2 : BitVec 32 := if d1.ult bor then 1#32 else 0#32
        let d2 := d1 - bor
        simp only [h0p, h0d, hpi, hdi,
          show (0x0eac#32 : BitVec 32) + 2#32 = 0x0eae#32 by decide,
          show (0x0eae#32 : BitVec 32) + 2#32 = 0x0eb0#32 by decide,
          show (0x0eb0#32 : BitVec 32) + 4#32 = 0x0eb4#32 by decide,
          show (0x0eb4#32 : BitVec 32) + 4#32 = 0x0eb8#32 by decide,
          show (0x0eb8#32 : BitVec 32) + 4#32 = 0x0ebc#32 by decide,
          show (0x0ebc#32 : BitVec 32) + 4#32 = 0x0ec0#32 by decide,
          show (0x0ec0#32 : BitVec 32) + 4#32 = 0x0ec4#32 by decide] at hA
        let cA : BioCoreState :=
          ⟨0x0ec4#32, ⟨x1, c0Sp, x3, x4, b1 + b2, x6, x7, negMask, b2,
            c0Sp + BitVec.ofNat 32 (64 + ofs), c0Sp + BitVec.ofNat 32 (32 + ofs),
            BitVec.ofNat 32 (k + 1), d2, di, b1⟩, gm, em, false, none⟩
        have hB := coreIoExec_of_slBlock4 0 7 0x0ec4 c0sCnegBOps cA im0 []
          c0s_dec4.2.2.2.2.2.2.1 hld rfl rfl rfl (by
            dsimp only [SLBlock4Pre, c0sCnegBOps, Mini4Pre, execMini4, getSReg, setSReg,
              BioRegs.get, BioRegs.set, cA]
            rw [h0d]
            exact ⟨trivial, trivial, trivial, c0s_stack_ok (32 + ofs) (by omega) (by omega),
              trivial, trivial, trivial, trivial⟩)
        dsimp only [evalSLBlock4, c0sCnegBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, cA] at hB
        have hx10' : c0Sp + BitVec.ofNat 32 (64 + ofs) + (4 : Int64).toBitVec.setWidth 32 =
            c0Sp + BitVec.ofNat 32 (64 + (ofs + 4)) := by
          rw [c0s_bv32_add4 (64 + ofs) (by omega), show 64 + ofs + 4 = 64 + (ofs + 4) by omega]
        have hx11' : c0Sp + BitVec.ofNat 32 (32 + ofs) + (4 : Int64).toBitVec.setWidth 32 =
            c0Sp + BitVec.ofNat 32 (32 + (ofs + 4)) := by
          rw [c0s_bv32_add4 (32 + ofs) (by omega), show 32 + ofs + 4 = 32 + (ofs + 4) by omega]
        have hx12' := c0s_bv32_dec1 k (by omega)
        simp only [h0d, hx10', hx11', hx12',
          show (0x0ec4#32 : BitVec 32) + 2#32 = 0x0ec6#32 by decide,
          show (0x0ec6#32 : BitVec 32) + 2#32 = 0x0ec8#32 by decide,
          show (0x0ec8#32 : BitVec 32) + 2#32 = 0x0eca#32 by decide,
          show (0x0eca#32 : BitVec 32) + 2#32 = 0x0ecc#32 by decide,
          show (0x0ecc#32 : BitVec 32) + 2#32 = 0x0ece#32 by decide,
          show (0x0ece#32 : BitVec 32) + 2#32 = 0x0ed0#32 by decide,
          show (0x0ed0#32 : BitVec 32) + 2#32 = 0x0ed2#32 by decide] at hB
        let outW := di ^^^ ((d2 ^^^ di) &&& negMask)
        let imM := im0.writeWord ((c0Sp + BitVec.ofNat 32 (32 + ofs)).extractLsb' 2 10) outW
        let cM : BioCoreState :=
          ⟨0x0ed2#32, ⟨x1, c0Sp, x3, x4, b1 + b2, x6, x7, negMask, b2,
            c0Sp + BitVec.ofNat 32 (64 + (ofs + 4)), c0Sp + BitVec.ofNat 32 (32 + (ofs + 4)),
            BitVec.ofNat 32 k, (d2 ^^^ di) &&& negMask, outW, b1⟩, gm, em, false, none⟩
        have hBr := coreIoExec_branch4_tgt 0 0x0ed2 1 .x12 .x0 (-38) 2 0x0eac#32 0x0ed4#32
          cM imM c0s_dec4.2.2.2.2.2.2.2 (by decide) (by decide) hB.2.1 rfl rfl rfl
        have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (0 < k) := c0s_bne_nz k (by omega)
        let cN : BioCoreState := { cM with pc := if 0 < k then 0x0eac#32 else 0x0ed4#32 }
        have hBr' : CoreIoExec 0 [(0x0ed2#32, .pure)]
            (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
          hBr.conseq (fun _ _ h => h)
            (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
        have hidx : ((c0Sp + BitVec.ofNat 32 (32 + ofs)).extractLsb' 2 10).toNat = 995 +
          ofs / 4 := by
          rw [c0s_idx_toNat (32 + ofs) (by omega) (by omega)]; omega
        have hag1 : imemAgreeOutside im0 imM (995 + ofs / 4) (995 + ofs / 4 + 1) :=
          imemAgreeOutside_writeWord (by omega) (by omega) _
        have hrpM : readWords imM (c0Sp + BitVec.ofNat 32 (64 + (ofs + 4))) k = rp := by
          have ht : (c0Sp + BitVec.ofNat 32 (64 + (ofs + 4))).toNat = 3948 + (64 + (ofs + 4)) := by
            have hsp : c0Sp.toNat = 3948 := rfl
            rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat]; omega
          rw [drv_readWords_eq_of_agree (by omega) (by omega) hag1 (by right; omega),
            ← show c0Sp + BitVec.ofNat 32 (64 + ofs) + 4#32 = c0Sp + BitVec.ofNat 32 (64 + (ofs +
              4)) by
              simpa [show 64 + ofs + 4 = 64 + (ofs + 4) by omega] using c0s_bv32_add4 (64 +
                ofs) (by omega),
            hrp']
        have hrdM : readWords imM (c0Sp + BitVec.ofNat 32 (32 + (ofs + 4))) k = rd := by
          have ht : (c0Sp + BitVec.ofNat 32 (32 + (ofs + 4))).toNat = 3948 + (32 + (ofs + 4)) := by
            have hsp : c0Sp.toNat = 3948 := rfl
            rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat]; omega
          rw [drv_readWords_eq_of_agree (by omega) (by omega) hag1 (by right; omega),
            ← show c0Sp + BitVec.ofNat 32 (32 + ofs) + 4#32 = c0Sp + BitVec.ofNat 32 (32 + (ofs +
              4)) by
              simpa [show 32 + ofs + 4 = 32 + (ofs + 4) by omega] using c0s_bv32_add4 (32 +
                ofs) (by omega),
            hrd']
        rcases ih (by omega) rp rd (Nat.succ.inj hp) (Nat.succ.inj hd) (ofs + 4) (by omega)
          (by omega) negMask (b1 +
            b2) cN imM hB.2.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl hrpM hrdM with
          ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF, hspF⟩
        have hAll := ((hA.1.trans hB.1).trans hBr').trans heRest
        simp only [List.replicate_succ, List.flatten_cons, List.cons_append,
          List.nil_append] at hAll ⊢
        refine ⟨cF, imF, hAll, hldF, fun idx hi =>
          by rw [hagRest idx (by omega), hag1 idx (by omega)],
          ?_, hntF, hnpF, hpcF, hspF⟩
        simp only [readWords, condNegLoop, List.cons.injEq]
        exact ⟨by rw [hagRest _ (by omega)]; exact drv_wr_eq _ _ _ _ rfl,
          by rw [show c0Sp + BitVec.ofNat 32 (32 + ofs) + 4#32 = c0Sp + BitVec.ofNat 32 (32 + (ofs +
            4)) by
              simpa [show 32 + ofs + 4 = 32 + (ofs + 4) by omega] using c0s_bv32_add4 (32 +
                ofs) (by omega)]
             exact hrdRest⟩

/-! ## 3. Final Cswap + `z2f` Freeze & Broadcast (`0x0df8 -> 0x0e48`) -/

private theorem c0_fin_freeze_exec (x2 x3 z2f : List (BitVec 32))
    (hx2 : x2.length = 8) (hx3 : x3.length = 8) (hz2f : z2f.length = 8)
    (swap : BitVec 32) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0df8#32) (hsp : c0.regs.X2 = c0Sp)
    (hx2M : readWords im0 c0Sp 8 = x2)
    (hswM : im0.readWord ((c0Sp + 32#32).extractLsb' 2 10) = swap) :
    let x2f := cswapWords x2 x3 swap
    let z2fr := feFreeze8 z2f
    CoreIoExec 0 (c0FinAndFreezeTr x2 x3 z2f z2fr)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        let st0 := sg4Init z2fr
        coreImemLoaded 0 im ∧
        readWords im c0Sp 8 = x2f ∧
        im.readWord ((c0Sp + 96#32).extractLsb' 2 10) = 20#32 ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
        c.regs.X10 = st0.m ∧
        c.regs.X11 = st0.f.getD 0 0#32 ∧
        c.regs.X12 = st0.g.getD 0 0#32) := by
  let x2f := cswapWords x2 x3 swap
  let z2fr := feFreeze8 z2f
  have hz2fr : z2fr.length = 8 := (feFreeze8_exact hz2f).1
  have hH := coreIoExec_of_slBlock4 0 3 0x0df8 c0sFinSwHeadOps c0 im0 [] c0s_dec1.1
    hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c0sFinSwHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp]; exact ⟨c0s_local_ok 32 (by decide) (by decide), trivial, trivial, trivial⟩)
  let cH := (evalSLBlock4 c0sFinSwHeadOps c0 im0 []).1
  have hH' : CoreIoExec 0 [(0x0df8#32, .pure), (0x0dfa#32, .pure), (0x0dfc#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cH ∧ im = im0) := hH.1
  rcases c0s_fin_cswap_loop_exec 8 (Nat.le_refl 8) x2 x3 hx2 hx3 0 (by decide) (by decide) swap
    cH im0 hH.2.1 hH.2.2.2.1 hH.2.2.2.2
    (by dsimp only [cH, evalSLBlock4, c0sFinSwHeadOps, execMini4]; rw [hpc]; decide)
    (by dsimp only [cH, evalSLBlock4, c0sFinSwHeadOps, execMini4, setSReg, BioRegs.set]; exact hsp)
    (by
      dsimp only [cH, evalSLBlock4, c0sFinSwHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hsp, BitVec.zero_add, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero])
    (by
      dsimp only [cH, evalSLBlock4, c0sFinSwHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      decide)
    (by
      dsimp only [cH, evalSLBlock4, c0sFinSwHeadOps, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hsp, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl, hswM])
    (by simpa [BitVec.add_zero] using hx2M) with
    ⟨c1, im1, heSw, hld1, _, hx2f1, hnt1, hnp1, hpc1, hsp1⟩
  have hPH := coreIoExec_of_slBlock4 0 7 0x0e12 c0sPopZ2fHeadOps c1 im1 []
    c0s_dec1.2.2.2.1 hld1 hnt1 hnp1 hpc1
    (by dsimp [SLBlock4Pre, c0sPopZ2fHeadOps, Mini4Pre]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      trivial)
  dsimp only [evalSLBlock4, c0sPopZ2fHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hPH
  rcases hPH with ⟨hPH', hldPH, _, hntPH, hnpPH⟩
  simp only [hpc1, hsp1,
    show (0x0e12#32 : BitVec 32) + 2#32 = 0x0e14#32 by decide,
    show (0x0e14#32 : BitVec 32) + 4#32 = 0x0e18#32 by decide,
    show (0x0e18#32 : BitVec 32) + 2#32 = 0x0e1a#32 by decide,
    show (0x0e1a#32 : BitVec 32) + 2#32 = 0x0e1c#32 by decide,
    show (0x0e1c#32 : BitVec 32) + 2#32 = 0x0e1e#32 by decide,
    show (0x0e1e#32 : BitVec 32) + 2#32 = 0x0e20#32 by decide,
    show (0x0e20#32 : BitVec 32) + 2#32 = 0x0e22#32 by decide,
    show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
    show (3 : Int64).toBitVec.toNat = 3 from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, BitVec.zero_add,
    show (128#32 : BitVec 32) <<< 3 = 1024#32 by decide,
    show (128#32 : BitVec 32).extractLsb' 0 24 = 128#24 by decide,
    show (1024#32 : BitVec 32).extractLsb' 0 24 = 1024#24 by decide] at hPH' hldPH hntPH hnpPH
  let cPH : BioCoreState :=
    { c1 with pc := 0x0e22#32, regs :=
      { c1.regs with X2 := c0Sp, X10 := c0Sp + 32#32, X11 := 8#32, X13 := 1024#32 } }
  rcases c0s_pop_loop_exec 0 0x0e22 0x0e2c c0sPopZ2fBodyOps rfl c0s_dec1.2.2.2.2.1
    c0s_dec1.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    8 (Nat.le_refl 8) z2f hz2f 32 (by decide) (by decide) cPH im1
    hldPH hntPH hnpPH rfl rfl rfl rfl with
    ⟨c2, im2, hePopZ, hld2, hag12, hz2f2, hnt2, hnp2, hpc2, hsp2⟩
  have hx2f2 : readWords im2 c0Sp 8 = x2f := by
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hag12 (by decide)]
    simpa [BitVec.add_zero] using hx2f1
  have hPF := coreIoExec_of_slBlock4 0 1 0x0e2c c0sPreFrzOps c2 im2 []
    c0s_dec1.2.2.2.2.2.2.1 hld2 hnt2 hnp2 hpc2
    (by dsimp [SLBlock4Pre, c0sPreFrzOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
  let cPF := (evalSLBlock4 c0sPreFrzOps c2 im2 []).1
  have hPF' : CoreIoExec 0 [(0x0e2c#32, .pure)]
      (fun c im => c = c2 ∧ im = im2) (fun c im => c = cPF ∧ im = im2) := hPF.1
  have hJF := coreIoExec_jal4_tgt 0 0x0e2e .x1 (-570) 2 0x0e30#32 0x0bf4#32
    cPF im2 c0s_dec1.2.2.2.2.2.2.2 (by decide) (by decide) hPF.2.1 hPF.2.2.2.1 hPF.2.2.2.2
    (by dsimp only [cPF, evalSLBlock4, c0sPreFrzOps, execMini4]; rw [hpc2]; decide)
  let cJF : BioCoreState := { setSReg cPF .x1 0x0e30#32 with pc := 0x0bf4#32 }
  have hcJF_sp : cJF.regs.X2 = c0Sp := by
    dsimp only [cJF, cPF, evalSLBlock4, c0sPreFrzOps, execMini4, setSReg, BioRegs.set]; exact hsp2
  have hcJF_x10 : cJF.regs.X10 = c0Sp + 32#32 := by
    dsimp only [cJF, cPF, evalSLBlock4, c0sPreFrzOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp2]; rfl
  rcases fe_freeze_c0_exec cJF im2 hPF.2.1 hPF.2.2.2.1 hPF.2.2.2.2 rfl
    (by rw [hcJF_sp]; decide) (by rw [hcJF_sp]; decide) (by rw [hcJF_sp]; decide)
    (by rw [hcJF_x10]; decide) (by rw [hcJF_x10]; decide) (by rw [hcJF_x10]; decide)
    (by right; rw [hcJF_sp, hcJF_x10]; decide) with
    ⟨c3, im3, heFrz, hld3, hag23, hz2fr3, hnt3, hnp3, hpc3, _, hsp3, _⟩
  rw [hcJF_sp] at hsp3 hag23; rw [hcJF_x10] at hz2fr3 hag23
  rw [hz2f2] at hz2fr3
  have hpc3' : c3.pc = 0x0e30#32 := by
    rw [hpc3]; dsimp only [cJF, setSReg, BioRegs.set]; decide
  have hx2f3 : readWords im3 c0Sp 8 = x2f := by
    have hag' : ∀ idx : BitVec 10, 987 ≤ idx.toNat → idx.toNat < 995 →
        im3.readWord idx = im2.readWord idx := fun idx h1 h2 => by
      have hspN : c0Sp.toNat = 3948 := rfl
      have h32N : (c0Sp + 32#32).toNat = 3980 := by decide
      exact hag23 idx (by omega) (by omega)
    have hsub : ∀ (n : Nat) (b : BitVec 32), b.toNat + 4 * n ≤ 0x1000 → b.toNat % 4 = 0 →
        987 ≤ b.toNat / 4 → b.toNat / 4 + n ≤ 995 → readWords im3 b n = readWords im2 b n := by
      intro n; induction n with
      | zero => intros; rfl
      | succ k ih =>
        intro b hhi hal hlo hup
        have hidx : (b.extractLsb' 2 10).toNat = b.toNat / 4 := by
          rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
          exact Nat.mod_eq_of_lt (by omega)
        have hb4 : (b + 4#32).toNat = b.toNat + 4 := by
          rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
        simp only [readWords, List.cons.injEq]
        exact ⟨hag' _ (by omega) (by omega), ih (b +
          4#32) (by omega) (by omega) (by omega) (by omega)⟩
    rw [hsub 8 c0Sp (by decide) (by decide) (by decide) (by decide), hx2f2]
  have hSH := coreIoExec_of_slBlock4 0 2 0x0e30 c0sSendZ2frHeadOps c3 im3 []
    c0s_dec2.1 hld3 hnt3 hnp3 hpc3'
    (by dsimp [SLBlock4Pre, c0sSendZ2frHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
  let cSH := (evalSLBlock4 c0sSendZ2frHeadOps c3 im3 []).1
  have hSH' : CoreIoExec 0 [(0x0e30#32, .pure), (0x0e32#32, .pure)]
      (fun c im => c = c3 ∧ im = im3) (fun c im => c = cSH ∧ im = im3) := hSH.1
  rcases c0s_push_loop_x12_exec 1 0x0e34 0x0e3e c0sSendZ2frBodyOps rfl c0s_dec2.2.1
    c0s_dec2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    8 (Nat.le_refl 8) z2fr hz2fr 32 (by decide) (by decide) cSH im3
    hSH.2.1 hSH.2.2.2.1 hSH.2.2.2.2
    (by dsimp only [cSH, evalSLBlock4, c0sSendZ2frHeadOps, execMini4]; rw [hpc3']; decide)
    (by dsimp only [cSH, evalSLBlock4, c0sSendZ2frHeadOps, execMini4, setSReg,
      BioRegs.set]; exact hsp3)
    (by dsimp only [cSH, evalSLBlock4, c0sSendZ2frHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp3]; rfl)
    (by dsimp only [cSH, evalSLBlock4, c0sSendZ2frHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; decide)
    hz2fr3 with ⟨c4, heSend, hnt4, hnp4, hpc4, hsp4, _⟩
  have hz0 : im3.readWord ((c0Sp + 32#32).extractLsb' 2 10) = (sg4Init z2fr).g.getD 0 0#32 := by
    have h := congrArg (fun l => l.getD 0 0#32) hz2fr3
    cases hz : feFreeze8 z2f with
    | nil =>
      have : (feFreeze8 z2f).length = 8 := hz2fr
      rw [hz] at this; simp at this
    | cons w _ => simpa [readWords, sg4Init, z2fr, hz] using h
  have hSI := coreIoExec_of_slBlock4 0 5 0x0e3e c0sSgInitOps c4 im3 []
    c0s_dec2.2.2.2.1 hld3 hnt4 hnp4 hpc4 (by
      dsimp only [SLBlock4Pre, c0sSgInitOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hsp4]
      exact ⟨trivial, trivial, c0s_local_ok 32 (by decide) (by decide), trivial,
        c0s_stack_ok 96 (by decide) (by decide), trivial⟩)
  dsimp only [evalSLBlock4, c0sSgInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hSI
  rcases hSI with ⟨hSI', hldSI, _, hntSI, hnpSI⟩
  simp only [hpc4, hsp4,
    show (0x0e3e#32 : BitVec 32) + 2#32 = 0x0e40#32 by decide,
    show (0x0e40#32 : BitVec 32) + 2#32 = 0x0e42#32 by decide,
    show (0x0e42#32 : BitVec 32) + 2#32 = 0x0e44#32 by decide,
    show (0x0e44#32 : BitVec 32) + 2#32 = 0x0e46#32 by decide,
    show (0x0e46#32 : BitVec 32) + 2#32 = 0x0e48#32 by decide,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    show (-19 : Int64).toBitVec.setWidth 32 = 0xffffffed#32 from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl,
    BitVec.zero_add, hz0] at hSI' hldSI hntSI hnpSI
  let im4 := im3.writeWord ((c0Sp + 96#32).extractLsb' 2 10) 20#32
  have hag34 : imemAgreeOutside im3 im4 1011 1012 :=
    imemAgreeOutside_writeWord (by decide) (by decide) _
  have hAll := ((((((hH'.trans heSw).trans hPH').trans hePopZ).trans hPF').trans hJF).trans
    (heFrz.trans (hSH'.trans (heSend.trans hSI'))))
  simp only [c0FinAndFreezeTr,
    show BitVec.ofNat 32 (0x0e22 + 2) = 0x0e24#32 by decide,
    show BitVec.ofNat 32 (0x0e22 + 4) = 0x0e26#32 by decide,
    show BitVec.ofNat 32 (0x0e22 + 6) = 0x0e28#32 by decide,
    show BitVec.ofNat 32 (0x0e22 + 8) = 0x0e2a#32 by decide,
    show BitVec.ofNat 32 (0x0e34 + 2) = 0x0e36#32 by decide,
    show BitVec.ofNat 32 (0x0e34 + 4) = 0x0e38#32 by decide,
    show BitVec.ofNat 32 (0x0e34 + 6) = 0x0e3a#32 by decide,
    show BitVec.ofNat 32 (0x0e34 + 8) = 0x0e3c#32 by decide,
    List.append_assoc, List.cons_append, List.nil_append] at hAll ⊢
  refine hAll.conseq (fun _ _ h => h) fun c im ⟨hc, hi⟩ => ?_
  subst hc; subst hi
  exact ⟨hldSI,
    by rw [drv_readWords_eq_of_agree (by decide) (by decide) hag34 (by decide), hx2f3],
    drv_wr_eq _ _ _ _ rfl, hntSI, hnpSI, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Core 0 SafeGCD Rounds `r = 0..18` (`0x0e48 -> 0x0e48`) -/

private theorem c0_sg_fNew0_eq (r : Nat) (hr : r < 19) (st : Sg4State)
    (hf : 3 ≤ st.f.length) (hg : 3 ≤ st.g.length) (hEq : st.f.length = st.g.length) :
    (sg4Step r st).fNew0 = (sg4Step r st).next.f.getD 0 0#32 ∧
    (sg4Step r st).gNew0 = (sg4Step r st).next.g.getD 0 0#32 := by
  have hnu : 2 ≤ sgNu r := by
    simp only [sgNu, show r ≠ 19 by omega, ↓reduceIte, Nat.min_def]; split <;> omega
  rcases hf' : st.f with _ | ⟨f0, _ | ⟨f1, fs⟩⟩ <;> try (rw [hf'] at hf; simp at hf; done)
  rcases hg' : st.g with _ | ⟨g0, _ | ⟨g1, gs⟩⟩ <;> try (rw [hg'] at hg; simp at hg; done)
  have htf : (f0 :: f1 :: fs).take (sgNu r + 1) = f0 :: f1 :: fs.take (sgNu r - 1) := by
    have : sgNu r + 1 = (sgNu r - 1) + 2 := by omega
    rw [this]; rfl
  have htg : (g0 :: g1 :: gs).take (sgNu r + 1) = g0 :: g1 :: gs.take (sgNu r - 1) := by
    have : sgNu r + 1 = (sgNu r - 1) + 2 := by omega
    rw [this]; rfl
  have hlenTk : (fs.take (sgNu r - 1)).length = (gs.take (sgNu r - 1)).length := by
    rw [List.length_take, List.length_take]
    rw [hf', hg'] at hEq; simp only [List.length_cons] at hEq; omega
  unfold sg4Step
  dsimp only
  rw [hf', hg', htf, htg]
  generalize divstepsN_bv32 3 st.m ((f0 :: f1 :: fs).getD 0 0#32) ((g0 :: g1 :: gs).getD 0 0#32) =
    ds
  rcases ds with ⟨m', u, v, q, rr⟩
  exact ⟨sgLimb0_eq_sgUpdateFg_head u v f0 f1 g0 g1 _ _ hlenTk,
         sgLimb0_eq_sgUpdateFg_head q rr f0 f1 g0 g1 _ _ hlenTk⟩

private theorem c0s_sg_tail_exec (u v q rr m' fNew0 gNew0 : BitVec 32)
    (cB : BioCoreState) (im2 : Imem)
    (hld2 : coreImemLoaded 0 im2) (hnt : cB.trapped = false) (hnp : cB.pendingWb = none)
    (hpc : cB.pc = 0x0e5a#32) (hsp : cB.regs.X2 = c0Sp) (hm : cB.regs.X10 = m')
    (hu : cB.regs.X8 = u) (hv : cB.regs.X9 = v) (hq : cB.regs.X5 = q) (hrr : cB.regs.X6 = rr) :
    CoreIoExec 0
      [(0x0e5a#32, .fifoPush 1 u), (0x0e5c#32, .fifoPush 1 v),
       (0x0e5e#32, .fifoPush 2 q), (0x0e60#32, .fifoPush 2 rr),
       (0x0e62#32, .fifoPush 1 q), (0x0e64#32, .fifoPush 1 rr),
       (0x0e66#32, .fifoPush 2 u), (0x0e68#32, .fifoPush 2 v),
       (0x0e6a#32, .fifoPop 0 fNew0),
       (0x0e6c#32, .pure), (0x0e70#32, .pure), (0x0e72#32, .evWait 512#32),
       (0x0e74#32, .evClr 512#24), (0x0e76#32, .fifoPop 3 gNew0),
       (0x0e78#32, .pure), (0x0e7c#32, .evSet 128#24), (0x0e7e#32, .pure)]
      (fun c im => c = cB ∧ im = im2)
      (fun c im =>
        im = im2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
        c.regs.X10 = m' ∧ c.regs.X11 = fNew0 ∧ c.regs.X12 = gNew0) := by
  rcases cB with ⟨pcB, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
    gmB, emB, trB, pwB⟩
  dsimp only at hnt hnp hpc hsp hm hu hv hq hrr ⊢
  subst trB; subst pwB; subst pcB; subst hsp; subst b10; subst b8; subst b9; subst b5; subst b6
  let cB' : BioCoreState :=
    ⟨0x0e5a#32, ⟨b1, c0Sp, b3, b4, q, rr, b7, u, v, m', b11, b12, b13, b14, b15⟩,
     gmB, emB, false, none⟩
  have hBA1 := coreIoExec_of_slBlock4 0 6 0x0e5a c0sSgBodyA1Ops cB' im2 []
    c0s_dec3.2.2.1.1 hld2 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0sSgBodyA1Ops, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0sSgBodyA1Ops, execMini4, getSReg, BioRegs.get, cB'] at hBA1
  rcases hBA1 with ⟨hBA1', hldA1, _, _, _⟩
  simp only [show (0x0e5a#32 : BitVec 32) + 2#32 = 0x0e5c#32 by decide,
    show (0x0e5c#32 : BitVec 32) + 2#32 = 0x0e5e#32 by decide,
    show (0x0e5e#32 : BitVec 32) + 2#32 = 0x0e60#32 by decide,
    show (0x0e60#32 : BitVec 32) + 2#32 = 0x0e62#32 by decide,
    show (0x0e62#32 : BitVec 32) + 2#32 = 0x0e64#32 by decide,
    show (0x0e64#32 : BitVec 32) + 2#32 = 0x0e66#32 by decide] at hBA1' hldA1
  let cA1 : BioCoreState :=
    ⟨0x0e66#32, ⟨b1, c0Sp, b3, b4, q, rr, b7, u, v, m', b11, b12, b13, b14, b15⟩,
     gmB, emB, false, none⟩
  have hBA2 := coreIoExec_of_slBlock4 0 5 0x0e66 c0sSgBodyA2Ops cA1 im2 [fNew0]
    c0s_dec3.2.2.1.2 hldA1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0sSgBodyA2Ops, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0sSgBodyA2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA1, List.headD_cons] at hBA2
  rcases hBA2 with ⟨hBA2', hldBA, _, _, _⟩
  simp only [show (512 : Int64).toBitVec.setWidth 32 = 512#32 from rfl, BitVec.zero_add,
    show (0x0e66#32 : BitVec 32) + 2#32 = 0x0e68#32 by decide,
    show (0x0e68#32 : BitVec 32) + 2#32 = 0x0e6a#32 by decide,
    show (0x0e6a#32 : BitVec 32) + 2#32 = 0x0e6c#32 by decide,
    show (0x0e6c#32 : BitVec 32) + 4#32 = 0x0e70#32 by decide,
    show (0x0e70#32 : BitVec 32) + 2#32 = 0x0e72#32 by decide] at hBA2' hldBA
  let cBA : BioCoreState :=
    ⟨0x0e72#32, ⟨b1, c0Sp, b3, b4, q, rr, b7, u, v, m', fNew0, b12, 512#32, b14, b15⟩,
     gmB, 512#32, false, none⟩
  have hEW := coreIoExec_evWait4 0 0x0e72 .x12 2 0x0e74#32 cBA im2 c0s_dec3.2.2.2.1 (by decide)
    (by dsimp only [cBA]; decide) hldBA rfl rfl rfl
  have hEW' : CoreIoExec 0 [(0x0e72#32, .evWait 512#32)]
      (fun c im => c = cBA ∧ im = im2)
      (fun c im => ∃ v, c = { setSReg cBA .x12 v with pc := 0x0e74#32 } ∧ im = im2) :=
    hEW.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  have hAfterW : ∀ evVal : BitVec 32,
      let cW : BioCoreState := { setSReg cBA .x12 evVal with pc := 0x0e74#32 }
      CoreIoExec 0
        [(0x0e74#32, .evClr 512#24), (0x0e76#32, .fifoPop 3 gNew0),
         (0x0e78#32, .pure), (0x0e7c#32, .evSet 128#24), (0x0e7e#32, .pure)]
        (fun c im => c = cW ∧ im = im2)
        (fun c im =>
          im = im2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
          c.regs.X10 = m' ∧ c.regs.X11 = fNew0 ∧ c.regs.X12 = gNew0) := by
    intro evVal
    let cW : BioCoreState := { setSReg cBA .x12 evVal with pc := 0x0e74#32 }
    have hBB := coreIoExec_of_slBlock4 0 4 0x0e74 c0sSgBodyBOps cW im2 [gNew0]
      c0s_dec3.2.2.2.2.1 hld2 rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c0sSgBodyBOps, Mini4Pre, execMini4]
        exact ⟨trivial, List.cons_ne_nil _ _, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0sSgBodyBOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cW, cBA, List.headD_cons] at hBB
    rcases hBB with ⟨hBB', hldBB, _, _, _⟩
    simp only [show (512#32 : BitVec 32).extractLsb' 0 24 = 512#24 by decide,
      show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl, BitVec.zero_add,
      show (128#32 : BitVec 32).extractLsb' 0 24 = 128#24 by decide,
      show (0x0e74#32 : BitVec 32) + 2#32 = 0x0e76#32 by decide,
      show (0x0e76#32 : BitVec 32) + 2#32 = 0x0e78#32 by decide,
      show (0x0e78#32 : BitVec 32) + 4#32 = 0x0e7c#32 by decide,
      show (0x0e7c#32 : BitVec 32) + 2#32 = 0x0e7e#32 by decide] at hBB' hldBB
    let cBB : BioCoreState :=
      ⟨0x0e7e#32, ⟨b1, c0Sp, b3, b4, q, rr, b7, u, v, m', fNew0, gNew0, 128#32, b14, b15⟩,
       gmB, 512#32, false, none⟩
    have hJB := coreIoExec_jal4_tgt 0 0x0e7e .x0 (-54) 2 0x0e80#32 0x0e48#32
      cBB im2 c0s_dec3.2.2.2.2.2.1 (by decide) (by decide) hldBB rfl rfl rfl
    refine (hBB'.trans hJB).conseq (fun _ _ h => h) fun c im ⟨hc, hi⟩ => ?_
    subst hc; subst hi
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAllB := ((hBA1'.trans hBA2').trans hEW').trans (coreIoExec_exists_left hAfterW)
  simpa only [cB', List.append_assoc, List.cons_append, List.nil_append] using hAllB

private theorem c0_sg_round_exec (r : Nat) (hr : r < 19) (st : Sg4State)
    (hf : 3 ≤ st.f.length) (hg : 3 ≤ st.g.length) (hEq : st.f.length = st.g.length)
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e48#32) (hsp : c0.regs.X2 = c0Sp)
    (hrem : im0.readWord ((c0Sp + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - r))
    (hm : c0.regs.X10 = st.m) (hf0 : c0.regs.X11 = st.f.getD 0 0#32)
    (hg0 : c0.regs.X12 = st.g.getD 0 0#32) :
    let rd := sg4Step r st
    CoreIoExec 0 (c0SgRoundTr rd)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 0 im ∧ imemAgreeOutside im0 im 1011 1013 ∧
        im.readWord ((c0Sp + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - r) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
        c.regs.X10 = rd.next.m ∧
        c.regs.X11 = rd.next.f.getD 0 0#32 ∧
        c.regs.X12 = rd.next.g.getD 0 0#32) := by
  dsimp only
  generalize hrd : sg4Step r st = rd
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp hm hf0 hg0 ⊢
  subst tr; subst pw; subst pc'; subst hsp; subst x10; subst x11; subst x12
  let c0' : BioCoreState :=
    ⟨0x0e48#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, st.m,
      st.f.getD 0 0#32, st.g.getD 0 0#32, x13, x14, x15⟩, gm, em, false, none⟩
  have hH := coreIoExec_of_slBlock4 0 4 0x0e48 c0sSgHeadOps c0' im0 []
    c0s_dec2.2.2.2.2.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0sSgHeadOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨c0s_local_ok 96 (by decide) (by decide), trivial,
        c0s_stack_ok 96 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0sSgHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hH
  rcases hH with ⟨hH', hld1, _, _, _⟩
  have hremDec : BitVec.ofNat 32 (20 - r) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (19 - r) := by
    have := c0s_bv32_dec1 (19 - r) (by omega)
    simpa [show 19 - r + 1 = 20 - r by omega] using this
  simp only [show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl, hrem, hremDec,
    show (3 : Int64).toBitVec.setWidth 32 = 3#32 from rfl, BitVec.zero_add,
    show (0x0e48#32 : BitVec 32) + 2#32 = 0x0e4a#32 by decide,
    show (0x0e4a#32 : BitVec 32) + 2#32 = 0x0e4c#32 by decide,
    show (0x0e4c#32 : BitVec 32) + 2#32 = 0x0e4e#32 by decide,
    show (0x0e4e#32 : BitVec 32) + 2#32 = 0x0e50#32 by decide] at hH' hld1
  let cH : BioCoreState :=
    ⟨0x0e50#32, ⟨x1, c0Sp, x3, x4, x5, x6, 3#32, x8, x9, st.m,
      st.f.getD 0 0#32, st.g.getD 0 0#32, BitVec.ofNat 32 (19 - r), x14, x15⟩, gm, em, false, none⟩
  let im1 : Imem := im0.writeWord ((c0Sp + 96#32).extractLsb' 2 10) (BitVec.ofNat 32 (19 - r))
  have hag01 : imemAgreeOutside im0 im1 1011 1013 :=
    imemAgreeOutside_writeWord (by decide) (by decide) _
  have hBr1 := coreIoExec_branch4_tgt 0 0x0e50 1 .x13 .x0 4 2 0x0e54#32 0x0e52#32
    cH im1 c0s_dec2.2.2.2.2.2.1 (by decide) (by decide) hld1 rfl rfl rfl
  have hnz19 : (getSReg cH .x13 != getSReg cH .x0) = true := by
    change (BitVec.ofNat 32 (19 - r) != 0#32) = true
    rw [c0s_bne_nz (19 - r) (by omega)]; simp [show 0 < 19 - r by omega]
  let cJ0 : BioCoreState := { cH with pc := 0x0e54#32 }
  have hBr1' : CoreIoExec 0 [(0x0e50#32, .pure)]
      (fun c im => c = cH ∧ im = im1) (fun c im => c = cJ0 ∧ im = im1) :=
    hBr1.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by rw [hnz19] at hc; exact ⟨hc, hi⟩)
  have hJD := coreIoExec_jal4_tgt 0 0x0e54 .x1 (-672) 2 0x0e56#32 0x0bb4#32
    cJ0 im1 c0s_dec2.2.2.2.2.2.2.2 (by decide) (by decide) hld1 rfl rfl rfl
  let cJD : BioCoreState := { setSReg cJ0 .x1 0x0e56#32 with pc := 0x0bb4#32 }
  have hcJD_sp : cJD.regs.X2 = c0Sp := rfl
  have hcJD_x1 : cJD.regs.X1 = 0x0e56#32 := rfl
  have hDiv := divsteps_n_c0_exec 3 (Or.inr rfl) cJD im1 hld1 rfl rfl rfl rfl
    (by rw [hcJD_sp]; decide) (by rw [hcJD_sp]; decide) (by rw [hcJD_sp]; decide)
  refine Exists.elim hDiv fun c1 hDiv => Exists.elim hDiv fun im2 hDiv => ?_
  have heDiv := hDiv.1
  have him2Eq := hDiv.2.1
  have hld2 := hDiv.2.2.1
  have hag12 := hDiv.2.2.2.1
  have hnt1 := hDiv.2.2.2.2.1
  have hnp1 := hDiv.2.2.2.2.2.1
  have hpc1 := hDiv.2.2.2.2.2.2.1
  have hsp1 := hDiv.2.2.2.2.2.2.2.2.1
  have hm1 := hDiv.2.2.2.2.2.2.2.2.2.2.1
  have hu1 := hDiv.2.2.2.2.2.2.2.2.2.2.2.1
  have hv1 := hDiv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq1 := hDiv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrr1 := hDiv.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hcJD_sp] at him2Eq hag12 hsp1
  rw [hcJD_x1] at hpc1
  have hpc1' : c1.pc = 0x0e56#32 := by rw [hpc1]; decide
  have hdsEq : divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32) =
      (rd.m', rd.u, rd.v, rd.q, rd.rr) := by
    rw [← hrd]; unfold sg4Step
    generalize divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32) = ds
    rcases ds with ⟨_, _, _, _, _⟩
    rfl
  change c1.regs.X10 = (divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)).1 at hm1
  change c1.regs.X8 = (divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)).2.1 at hu1
  change c1.regs.X9 = (divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)).2.2.1 at hv1
  change c1.regs.X5 = (divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)).2.2.2.1 at hq1
  change c1.regs.X6 = (divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)).2.2.2.2 at hrr1
  rw [hdsEq] at hm1 hu1 hv1 hq1 hrr1
  have hag02 : imemAgreeOutside im0 im2 1011 1013 := by
    have h12 : imemAgreeOutside im1 im2 1011 1013 := fun idx hi => by
      have hspN : c0Sp.toNat = 3948 := rfl
      exact hag12 idx (by omega)
    exact hag01.trans h12
  have hrem2 : im2.readWord ((c0Sp + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - r) := by
    rw [him2Eq, drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]
  have hAD := coreIoExec_of_slBlock4 0 1 0x0e56 c0sSgAfterDivOps c1 im2 []
    c0s_dec3.1 hld2 hnt1 hnp1 hpc1' (by
      dsimp only [SLBlock4Pre, c0sSgAfterDivOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp1]; exact ⟨c0s_local_ok 96 (by decide) (by decide), trivial⟩)
  let cAD := (evalSLBlock4 c0sSgAfterDivOps c1 im2 []).1
  have hBr2 := coreIoExec_branch4_tgt 0 0x0e58 0 .x13 .x0 40 2 0x0e80#32 0x0e5a#32
    cAD im2 c0s_dec3.2.1 (by decide) (by decide) hAD.2.1 hAD.2.2.2.1 hAD.2.2.2.2
    (by dsimp only [cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4]; rw [hpc1']; decide)
  have hnz2 : (getSReg cAD .x13 == getSReg cAD .x0) = false := by
    dsimp only [cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, getSReg, setSReg, BioRegs.get,
      BioRegs.set]
    rw [hsp1, show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl, hrem2]
    cases h : (BitVec.ofNat 32 (19 - r) == 0#32)
    · rfl
    · exfalso
      have heq := congrArg BitVec.toNat (beq_iff_eq.mp h)
      rw [BitVec.toNat_ofNat] at heq
      have : (0#32 : BitVec 32).toNat = 0 := rfl; omega
  let cB0 : BioCoreState := { cAD with pc := 0x0e5a#32 }
  have hBr2' : CoreIoExec 0 [(0x0e58#32, .pure)]
      (fun c im => c = cAD ∧ im = im2) (fun c im => c = cB0 ∧ im = im2) :=
    hBr2.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by rw [hnz2] at hc; exact ⟨hc, hi⟩)
  have hfgEq : rd.fNew0 = rd.next.f.getD 0 0#32 ∧ rd.gNew0 = rd.next.g.getD 0 0#32 :=
    hrd ▸ c0_sg_fNew0_eq r hr st hf hg hEq
  have hmEq : rd.m' = rd.next.m := by
    rw [← hrd]; unfold sg4Step
    generalize divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32) = ds
    rcases ds with ⟨_, _, _, _, _⟩
    rfl
  have hTailBody : CoreIoExec 0
      [(0x0e5a#32, .fifoPush 1 rd.u), (0x0e5c#32, .fifoPush 1 rd.v),
       (0x0e5e#32, .fifoPush 2 rd.q), (0x0e60#32, .fifoPush 2 rd.rr),
       (0x0e62#32, .fifoPush 1 rd.q), (0x0e64#32, .fifoPush 1 rd.rr),
       (0x0e66#32, .fifoPush 2 rd.u), (0x0e68#32, .fifoPush 2 rd.v),
       (0x0e6a#32, .fifoPop 0 rd.fNew0),
       (0x0e6c#32, .pure), (0x0e70#32, .pure), (0x0e72#32, .evWait 512#32),
       (0x0e74#32, .evClr 512#24), (0x0e76#32, .fifoPop 3 rd.gNew0),
       (0x0e78#32, .pure), (0x0e7c#32, .evSet 128#24), (0x0e7e#32, .pure)]
      (fun c im => c = cB0 ∧ im = im2)
      (fun c im =>
        coreImemLoaded 0 im ∧ imemAgreeOutside im0 im 1011 1013 ∧
        im.readWord ((c0Sp + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - r) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
        c.regs.X10 = rd.next.m ∧
        c.regs.X11 = rd.next.f.getD 0 0#32 ∧
        c.regs.X12 = rd.next.g.getD 0 0#32) :=
    (c0s_sg_tail_exec rd.u rd.v rd.q rd.rr rd.m' rd.fNew0 rd.gNew0 cB0 im2
    hld2 hAD.2.2.2.1 hAD.2.2.2.2 rfl
    (by dsimp only [cB0, cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, setSReg,
      BioRegs.set]; exact hsp1)
    (by dsimp only [cB0, cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, setSReg,
      BioRegs.set]; exact hm1)
    (by dsimp only [cB0, cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, setSReg,
      BioRegs.set]; exact hu1)
    (by dsimp only [cB0, cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, setSReg,
      BioRegs.set]; exact hv1)
    (by dsimp only [cB0, cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, setSReg,
      BioRegs.set]; exact hq1)
    (by dsimp only [cB0, cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, setSReg,
      BioRegs.set]; exact hrr1)).conseq
    (fun _ _ h => h) fun c im ⟨him, h1, h2, h3, h4, h5, h6, h7⟩ => by
      subst him
      exact ⟨hld2, hag02, hrem2, h1, h2, h3, h4, h5.trans hmEq, h6.trans hfgEq.1, h7.trans hfgEq.2⟩
  have hAD' : CoreIoExec 0 [(0x0e56#32, .pure)]
      (fun c im => c = c1 ∧ im = im2) (fun c im => c = cAD ∧ im = im2) := hAD.1
  have hFull :=
    (((((hH'.trans hBr1').trans hJD).trans heDiv).trans hAD').trans hBr2').trans hTailBody
  simpa only [c0SgRoundTr, c0', List.append_assoc, List.cons_append, List.nil_append] using hFull

private theorem c0_sg_loop_exec (x2f z2fr : List (BitVec 32)) (hz : z2fr.length = 8) :
    ∀ (n : Nat), n ≤ 19 →
      CoreIoExec 0 (c0SgLoopTr z2fr n)
        (fun c im =>
          let st0 := sg4Init z2fr
          coreImemLoaded 0 im ∧
          readWords im c0Sp 8 = x2f ∧
          im.readWord ((c0Sp + 96#32).extractLsb' 2 10) = 20#32 ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
          c.regs.X10 = st0.m ∧
          c.regs.X11 = st0.f.getD 0 0#32 ∧
          c.regs.X12 = st0.g.getD 0 0#32)
        (fun c im =>
          let st := sg4Run z2fr n
          coreImemLoaded 0 im ∧
          readWords im c0Sp 8 = x2f ∧
          im.readWord ((c0Sp + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - n) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
          c.regs.X10 = st.m ∧
          c.regs.X11 = st.f.getD 0 0#32 ∧
          c.regs.X12 = st.g.getD 0 0#32) := by
  intro n
  induction n with
  | zero =>
    intro _; exact CoreIoExec.nil fun _ _ h => h
  | succ k ih =>
    intro hk
    have hPrev := ih (by omega)
    have hlk := drv_sg4Run_lens hz k (by omega)
    have hfk : 3 ≤ (sg4Run z2fr k).f.length := by
      rw [hlk.1]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte, sgNu, show k - 1 ≠ 19 by omega, Nat.min_def]
        split <;> omega
    have heqk : (sg4Run z2fr k).f.length = (sg4Run z2fr k).g.length := hlk.1.trans hlk.2.1.symm
    have hStep := coreIoExec_of_forall
      (P := fun c im =>
        let st := sg4Run z2fr k
        coreImemLoaded 0 im ∧ readWords im c0Sp 8 = x2f ∧
        im.readWord ((c0Sp + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - k) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
        c.regs.X10 = st.m ∧ c.regs.X11 = st.f.getD 0 0#32 ∧ c.regs.X12 = st.g.getD 0 0#32)
      (Q := fun c im =>
        let st := sg4Run z2fr (k + 1)
        coreImemLoaded 0 im ∧ readWords im c0Sp 8 = x2f ∧
        im.readWord ((c0Sp + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - (k + 1)) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
        c.regs.X10 = st.m ∧ c.regs.X11 = st.f.getD 0 0#32 ∧ c.regs.X12 = st.g.getD 0 0#32)
      fun c0 im0 ⟨hld, hx2fM, hrem, hnt, hnp, hpc, hsp, hm, hf0, hg0⟩ =>
        (c0_sg_round_exec k (by omega) (sg4Run z2fr k) hfk (heqk ▸ hfk) heqk c0 im0
          hld hnt hnp hpc hsp hrem hm hf0 hg0).conseq (fun _ _ h => h)
          (fun c im ⟨h1, hag, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
            ⟨h1, by rw [drv_readWords_eq_of_agree (by decide) (by decide) hag (by decide), hx2fM],
             by simpa [show 20 - (k + 1) = 19 - k by omega] using h3,
             h4, h5, h6, h7, h8, h9, h10⟩)
    exact hPrev.trans hStep

/-! ## 5. Final SafeGCD Round (`r = 19`), Final Mul/Freeze, Output & Halt (`0x0e48 -> 0x0f0a`) -/

private theorem c0_sg_last_tail_exec (u19 v19 fSign : BitVec 32)
    (x2f dFinal : List (BitVec 32)) (hx2f : x2f.length = 8) (hdf : dFinal.length = 8)
    (cL : BioCoreState) (im2 : Imem)
    (hld2 : coreImemLoaded 0 im2) (hnt : cL.trapped = false) (hnp : cL.pendingWb = none)
    (hpc : cL.pc = 0x0e80#32) (hsp : cL.regs.X2 = c0Sp)
    (hu : cL.regs.X8 = u19) (hv : cL.regs.X9 = v19)
    (hx2f2 : readWords im2 c0Sp 8 = x2f) :
    let dInv := condNeg8 (feFreeze8 dFinal) (fSign.sshiftRight 31)
    let out := feFreeze8 (reduce512_8 (win4Mul16 x2f dInv))
    CoreIoExec 0
      ([(0x0e80#32, .fifoPush 1 u19), (0x0e82#32, .fifoPush 1 v19),
        (0x0e84#32, .fifoPush 2 u19), (0x0e86#32, .fifoPush 2 v19),
        (0x0e88#32, .fifoPop 0 fSign), (0x0e8a#32, .pure),
        (0x0e8c#32, .pure), (0x0e8e#32, .pure)] ++
       (dFinal.map fun w =>
         [(0x0e90#32, .fifoPop 3 w), (0x0e92#32, .pure), (0x0e94#32, .pure),
          (0x0e96#32, .pure), (0x0e98#32, .pure)]).flatten ++
       [(0x0e9a#32, .pure), (0x0e9c#32, .pure)] ++ c0FeFreezeTr ++
       [(0x0e9e#32, .pure)] ++ c0InitPTr ++
       [(0x0ea0#32, .pure), (0x0ea2#32, .pure), (0x0ea4#32, .pure),
        (0x0ea6#32, .pure), (0x0ea8#32, .pure), (0x0eaa#32, .pure)] ++
       (List.replicate 8
         [(0x0eac#32, .pure), (0x0eae#32, .pure), (0x0eb0#32, .pure), (0x0eb4#32, .pure),
          (0x0eb8#32, .pure), (0x0ebc#32, .pure), (0x0ec0#32, .pure), (0x0ec4#32, .pure),
          (0x0ec6#32, .pure), (0x0ec8#32, .pure), (0x0eca#32, .pure), (0x0ecc#32, .pure),
          (0x0ece#32, .pure), (0x0ed0#32, .pure), (0x0ed2#32, .pure)]).flatten ++
       [(0x0ed4#32, .pure), (0x0ed6#32, .pure)] ++
       (dInv.map fun w =>
         [(0x0ed8#32, .pure), (0x0eda#32, .fifoPush 0 w), (0x0edc#32, .pure),
          (0x0ede#32, .pure), (0x0ee0#32, .pure)]).flatten ++
       [(0x0ee2#32, .pure), (0x0ee4#32, .pure), (0x0ee6#32, .pure), (0x0ee8#32, .pure)] ++
       c0FeMulTr dInv ++ [(0x0eec#32, .pure), (0x0eee#32, .pure)] ++ c0FeFreezeTr ++
       [(0x0ef0#32, .readClk), (0x0ef2#32, .pure), (0x0ef4#32, .pure),
        (0x0ef6#32, .pure), (0x0ef8#32, .pure), (0x0efa#32, .pure), (0x0efc#32, .pure)] ++
       (out.map fun w =>
         [(0x0efe#32, .pure), (0x0f00#32, .fifoPush 2 w), (0x0f02#32, .pure),
          (0x0f04#32, .pure), (0x0f06#32, .pure)]).flatten ++
       [(0x0f08#32, .fifoPushAny 3), (0x0f0a#32, .halt)])
      (fun c im => c = cL ∧ im = im2)
      (fun c im => CoreEndState 0 c im ∧ c.pc = 0x0f0a#32) := by
  let dFrz := feFreeze8 dFinal
  have hdFrz : dFrz.length = 8 := (feFreeze8_exact hdf).1
  let dInv := condNeg8 dFrz (fSign.sshiftRight 31)
  have hdInv : dInv.length = 8 := by
    dsimp only [dInv, condNeg8, p25519Limbs]
    match dFrz, hdFrz with
    | [_, _, _, _, _, _, _, _], _ => rfl
  let out := feFreeze8 (reduce512_8 (win4Mul16 x2f dInv))
  have hout : out.length = 8 :=
    (feFreeze8_exact (reduce512_8_mod (win4Mul16_exact hx2f hdInv).1).1).1
  rcases cL with ⟨pcL, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩,
    gmL, emL, trL, pwL⟩
  dsimp only at hnt hnp hpc hsp hu hv ⊢
  subst trL; subst pwL; subst pcL; subst hsp; subst l8; subst l9
  let cL' : BioCoreState :=
    ⟨0x0e80#32, ⟨l1, c0Sp, l3, l4, l5, l6, l7, u19, v19, l10, l11, l12, l13, l14, l15⟩,
     gmL, emL, false, none⟩
  have hLH := coreIoExec_of_slBlock4 0 8 0x0e80 c0sLastHeadOps cL' im2 [fSign]
    c0s_dec3.2.2.2.2.2.2.1 hld2 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0sLastHeadOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cL']
      exact ⟨trivial, trivial, trivial, trivial, List.cons_ne_nil _ _,
        c0s_stack_ok 104 (by decide) (by decide), trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0sLastHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cL', List.headD_cons] at hLH
  rcases hLH with ⟨hLH', hld3, _, _, _⟩
  simp only [show (104 : Int64).toBitVec.setWidth 32 = 104#32 from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, BitVec.zero_add,
    show (0x0e80#32 : BitVec 32) + 2#32 = 0x0e82#32 by decide,
    show (0x0e82#32 : BitVec 32) + 2#32 = 0x0e84#32 by decide,
    show (0x0e84#32 : BitVec 32) + 2#32 = 0x0e86#32 by decide,
    show (0x0e86#32 : BitVec 32) + 2#32 = 0x0e88#32 by decide,
    show (0x0e88#32 : BitVec 32) + 2#32 = 0x0e8a#32 by decide,
    show (0x0e8a#32 : BitVec 32) + 2#32 = 0x0e8c#32 by decide,
    show (0x0e8c#32 : BitVec 32) + 2#32 = 0x0e8e#32 by decide,
    show (0x0e8e#32 : BitVec 32) + 2#32 = 0x0e90#32 by decide] at hLH' hld3
  let cLH : BioCoreState :=
    ⟨0x0e90#32, ⟨l1, c0Sp, l3, l4, l5, l6, l7, u19, v19, c0Sp + 32#32, 8#32,
      l12, l13, l14, fSign⟩, gmL, emL, false, none⟩
  let im3 : Imem := im2.writeWord ((c0Sp + 104#32).extractLsb' 2 10) fSign
  rcases c0s_pop_loop_exec 3 0x0e90 0x0e9a c0sPopDfBodyOps rfl c0s_dec3.2.2.2.2.2.2.2
    c0s_dec4.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    8 (Nat.le_refl 8) dFinal hdf 32 (by decide) (by decide) cLH im3
    hld3 rfl rfl rfl rfl rfl rfl with
    ⟨c2, im4, hePopDf, hld4, hag34, hdf4, hnt2, hnp2, hpc2, hsp2⟩
  have hPF := coreIoExec_of_slBlock4 0 1 0x0e9a c0sPreFrzDfOps c2 im4 []
    c0s_dec4.2.1 hld4 hnt2 hnp2 hpc2
    (by dsimp [SLBlock4Pre, c0sPreFrzDfOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
  let cPF := (evalSLBlock4 c0sPreFrzDfOps c2 im4 []).1
  have hPF' : CoreIoExec 0 [(0x0e9a#32, .pure)]
      (fun c im => c = c2 ∧ im = im4) (fun c im => c = cPF ∧ im = im4) := hPF.1
  have hJF := coreIoExec_jal4_tgt 0 0x0e9c .x1 (-680) 2 0x0e9e#32 0x0bf4#32
    cPF im4 c0s_dec4.2.2.1 (by decide) (by decide) hPF.2.1 hPF.2.2.2.1 hPF.2.2.2.2
    (by dsimp only [cPF, evalSLBlock4, c0sPreFrzDfOps, execMini4]; rw [hpc2]; decide)
  let cJF : BioCoreState := { setSReg cPF .x1 0x0e9e#32 with pc := 0x0bf4#32 }
  have hcJF_sp : cJF.regs.X2 = c0Sp := by
    dsimp only [cJF, cPF, evalSLBlock4, c0sPreFrzDfOps, execMini4, setSReg, BioRegs.set]; exact hsp2
  have hcJF_x10 : cJF.regs.X10 = c0Sp + 32#32 := by
    dsimp only [cJF, cPF, evalSLBlock4, c0sPreFrzDfOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp2]; rfl
  rcases fe_freeze_c0_exec cJF im4 hPF.2.1 hPF.2.2.2.1 hPF.2.2.2.2 rfl
    (by rw [hcJF_sp]; decide) (by rw [hcJF_sp]; decide) (by rw [hcJF_sp]; decide)
    (by rw [hcJF_x10]; decide) (by rw [hcJF_x10]; decide) (by rw [hcJF_x10]; decide)
    (by right; rw [hcJF_sp, hcJF_x10]; decide) with
    ⟨c3, im5, heFrz1, hld5, hag45, hdFrz5, hnt3, hnp3, hpc3, _, hsp3, _⟩
  rw [hcJF_sp] at hsp3 hag45; rw [hcJF_x10] at hdFrz5 hag45; rw [hdf4] at hdFrz5
  have hpc3' : c3.pc = 0x0e9e#32 := by
    rw [hpc3]; dsimp only [cJF, setSReg, BioRegs.set]; decide
  have hJP := coreIoExec_jal4_tgt 0 0x0e9e .x1 (-558) 2 0x0ea0#32 0x0c70#32
    c3 im5 c0s_dec4.2.2.2.1 (by decide) (by decide) hld5 hnt3 hnp3 hpc3'
  let cJP : BioCoreState := { setSReg c3 .x1 0x0ea0#32 with pc := 0x0c70#32 }
  have hcJP_sp : cJP.regs.X2 = c0Sp := by
    dsimp only [cJP, setSReg, BioRegs.set]; exact hsp3
  rcases init_p_c0_exec cJP im5 hld5 hnt3 hnp3 rfl
    (by rw [hcJP_sp]; decide) (by rw [hcJP_sp]; decide) (by rw [hcJP_sp]; decide) with
    ⟨c4, im6, heInitP, hld6, hag56, hp6, hnt4, hnp4, hpc4, _, hsp4⟩
  rw [hcJP_sp] at hsp4 hag56 hp6
  have hpc4' : c4.pc = 0x0ea0#32 := by
    rw [hpc4]; dsimp only [cJP, setSReg, BioRegs.set]; decide
  have hspN : c0Sp.toNat = 3948 := rfl
  have h32N : (c0Sp + 32#32).toNat = 3980 := by decide
  have h1013 : ((c0Sp + 104#32).extractLsb' 2 10).toNat = 1013 := by decide
  have hag26_x2 : ∀ idx : BitVec 10, 987 ≤ idx.toNat → idx.toNat < 995 →
      im6.readWord idx = im2.readWord idx := fun idx h1 h2 => by
    rw [hag56 idx (by omega), hag45 idx (by omega) (by omega), hag34 idx (by omega)]
    exact drv_wr_ne _ _ _ _ (by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; rw [← h] at h1013; omega)
  have hfSign6 : im6.readWord ((c0Sp + 104#32).extractLsb' 2 10) = fSign := by
    rw [hag56 _ (by omega), hag45 _ (by omega) (by omega), hag34 _ (by omega)]
    exact drv_wr_eq _ _ _ _ rfl
  have hdFrz6 : readWords im6 (c0Sp + 32#32) 8 = dFrz := by
    have hag56' : imemAgreeOutside im5 im6 1003 1011 := fun idx hi => hag56 idx (by omega)
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hag56' (by decide), hdFrz5]
  have hCNH := coreIoExec_of_slBlock4 0 6 0x0ea0 c0sCnegHeadOps c4 im6 []
    c0s_dec4.2.2.2.2.1 hld6 hnt4 hnp4 hpc4' (by
      dsimp only [SLBlock4Pre, c0sCnegHeadOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hsp4]; exact ⟨c0s_local_ok 104 (by decide) (by decide), trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0sCnegHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hCNH
  rcases hCNH with ⟨hCNH', hldCNH, _, hntCNH, hnpCNH⟩
  simp only [hpc4', hsp4,
    show (0x0ea0#32 : BitVec 32) + 2#32 = 0x0ea2#32 by decide,
    show (0x0ea2#32 : BitVec 32) + 2#32 = 0x0ea4#32 by decide,
    show (0x0ea4#32 : BitVec 32) + 2#32 = 0x0ea6#32 by decide,
    show (0x0ea6#32 : BitVec 32) + 2#32 = 0x0ea8#32 by decide,
    show (0x0ea8#32 : BitVec 32) + 2#32 = 0x0eaa#32 by decide,
    show (0x0eaa#32 : BitVec 32) + 2#32 = 0x0eac#32 by decide,
    show (104 : Int64).toBitVec.setWidth 32 = 104#32 from rfl, hfSign6,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    BitVec.zero_add] at hCNH' hldCNH hntCNH hnpCNH
  let cCNHRegs : BioRegs :=
    { c4.regs with
      X2 := c0Sp, X5 := 0#32, X8 := fSign.sshiftRight 31,
      X10 := c0Sp + 64#32, X11 := c0Sp + 32#32, X12 := 8#32 }
  let cCNH : BioCoreState := { c4 with pc := 0x0eac#32, regs := cCNHRegs }
  rcases c0s_condNeg_loop_exec 8 (Nat.le_refl 8) p25519Limbs dFrz rfl hdFrz 0 (by decide)
    (by decide) (fSign.sshiftRight 31) 0#32 cCNH im6 hldCNH hntCNH hnpCNH
    rfl rfl rfl rfl rfl rfl rfl
    hp6 hdFrz6 with ⟨c5, im7, heCN, hld7, hag67, hdInv7, hnt5, hnp5, hpc5, hsp5⟩
  have hx2f7 : readWords im7 c0Sp 8 = x2f := by
    have hag27 : ∀ idx : BitVec 10, 987 ≤ idx.toNat → idx.toNat < 995 →
        im7.readWord idx = im2.readWord idx := fun idx h1 h2 => by
      rw [hag67 idx (by omega), hag26_x2 idx h1 h2]
    have hsub : ∀ (n : Nat) (b : BitVec 32), b.toNat + 4 * n ≤ 0x1000 → b.toNat % 4 = 0 →
        987 ≤ b.toNat / 4 → b.toNat / 4 + n ≤ 995 → readWords im7 b n = readWords im2 b n := by
      intro n; induction n with
      | zero => intros; rfl
      | succ k ih =>
        intro b hhi hal hlo hup
        have hidx : (b.extractLsb' 2 10).toNat = b.toNat / 4 := by
          rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
          exact Nat.mod_eq_of_lt (by omega)
        have hb4 : (b + 4#32).toNat = b.toNat + 4 := by
          rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
        simp only [readWords, List.cons.injEq]
        exact ⟨hag27 _ (by omega) (by omega), ih (b +
          4#32) (by omega) (by omega) (by omega) (by omega)⟩
    rw [hsub 8 c0Sp (by decide) (by decide) (by decide) (by decide), hx2f2]
  have hPDH := coreIoExec_of_slBlock4 0 2 0x0ed4 c0sPushDinvHeadOps c5 im7 []
    c0s_dec5.1 hld7 hnt5 hnp5 hpc5
    (by dsimp [SLBlock4Pre, c0sPushDinvHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
  let cPDH := (evalSLBlock4 c0sPushDinvHeadOps c5 im7 []).1
  have hPDH' : CoreIoExec 0 [(0x0ed4#32, .pure), (0x0ed6#32, .pure)]
      (fun c im => c = c5 ∧ im = im7) (fun c im => c = cPDH ∧ im = im7) := hPDH.1
  rcases c0s_push_dinv_loop_exec 8 (Nat.le_refl 8) dInv hdInv 32 (by decide) (by decide) cPDH im7
    hPDH.2.1 hPDH.2.2.2.1 hPDH.2.2.2.2
    (by dsimp only [cPDH, evalSLBlock4, c0sPushDinvHeadOps, execMini4]; rw [hpc5]; decide)
    (by dsimp only [cPDH, evalSLBlock4, c0sPushDinvHeadOps, execMini4, setSReg,
      BioRegs.set]; exact hsp5)
    (by dsimp only [cPDH, evalSLBlock4, c0sPushDinvHeadOps, execMini4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set]; rw [hsp5]; rfl)
    (by dsimp only [cPDH, evalSLBlock4, c0sPushDinvHeadOps, execMini4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set]; decide)
    hdInv7 with ⟨c6, hePD, hnt6, hnp6, hpc6, hsp6⟩
  have hFM := coreIoExec_of_slBlock4 0 3 0x0ee2 c0sFinMulPreOps c6 im7 []
    c0s_dec5.2.2.2.1 hld7 hnt6 hnp6 hpc6
    (by dsimp [SLBlock4Pre, c0sFinMulPreOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
  let cFM := (evalSLBlock4 c0sFinMulPreOps c6 im7 []).1
  have hFM' : CoreIoExec 0 [(0x0ee2#32, .pure), (0x0ee4#32, .pure), (0x0ee6#32, .pure)]
      (fun c im => c = c6 ∧ im = im7) (fun c im => c = cFM ∧ im = im7) := hFM.1
  have hJM := coreIoExec_jal4_tgt 0 0x0ee8 .x1 (-3588) 4 0x0eec#32 0x00e4#32
    cFM im7 c0s_dec5.2.2.2.2.1 (by decide) (by decide) hFM.2.1 hFM.2.2.2.1 hFM.2.2.2.2
    (by dsimp only [cFM, evalSLBlock4, c0sFinMulPreOps, execMini4]; rw [hpc6]; decide)
  let cJM : BioCoreState := { setSReg cFM .x1 0x0eec#32 with pc := 0x00e4#32 }
  have hcJM_sp : cJM.regs.X2 = c0Sp := by
    dsimp only [cJM, cFM, evalSLBlock4, c0sFinMulPreOps, execMini4, setSReg, BioRegs.set]
    exact hsp6
  have hcJM_x10 : cJM.regs.X10 = c0Sp := by
    dsimp only [cJM, cFM, evalSLBlock4, c0sFinMulPreOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp6, BitVec.zero_add]
  have hcJM_x12 : cJM.regs.X12 = c0Sp := by
    dsimp only [cJM, cFM, evalSLBlock4, c0sFinMulPreOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp6, BitVec.zero_add]
  rcases fe_mul_c0_exec cJM im7 dInv hdInv hFM.2.1 hFM.2.2.2.1 hFM.2.2.2.2 rfl
    (by rw [hcJM_sp]; decide) (by rw [hcJM_sp]; decide) (by rw [hcJM_sp]; decide)
    (by rw [hcJM_x10]; decide) (by rw [hcJM_x10]; decide) (by rw [hcJM_x10]; decide)
    (by rw [hcJM_x12]; decide) (by rw [hcJM_x12]; decide)
    (by right; rw [hcJM_sp, hcJM_x10]; decide) (by right; rw [hcJM_sp, hcJM_x12]; decide) with
    ⟨c7, im8, heMul, hld8, _, hmul8, hnt7, hnp7, hpc7, _, hsp7, _⟩
  rw [hcJM_x10, hcJM_x12, hx2f7, drv_win4Mul16_comm hdInv hx2f] at hmul8
  rw [hcJM_sp] at hsp7
  have hpc7' : c7.pc = 0x0eec#32 := by
    rw [hpc7]; dsimp only [cJM, setSReg, BioRegs.set]; decide
  have hFF := coreIoExec_of_slBlock4 0 1 0x0eec c0sFinFrzPreOps c7 im8 []
    c0s_dec5.2.2.2.2.2.1 hld8 hnt7 hnp7 hpc7'
    (by dsimp [SLBlock4Pre, c0sFinFrzPreOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
  let cFF := (evalSLBlock4 c0sFinFrzPreOps c7 im8 []).1
  have hFF' : CoreIoExec 0 [(0x0eec#32, .pure)]
      (fun c im => c = c7 ∧ im = im8) (fun c im => c = cFF ∧ im = im8) := hFF.1
  have hJF2 := coreIoExec_jal4_tgt 0 0x0eee .x1 (-762) 2 0x0ef0#32 0x0bf4#32
    cFF im8 c0s_dec5.2.2.2.2.2.2.1 (by decide) (by decide) hFF.2.1 hFF.2.2.2.1 hFF.2.2.2.2
    (by dsimp only [cFF, evalSLBlock4, c0sFinFrzPreOps, execMini4]; rw [hpc7']; decide)
  let cJF2 : BioCoreState := { setSReg cFF .x1 0x0ef0#32 with pc := 0x0bf4#32 }
  have hcJF2_sp : cJF2.regs.X2 = c0Sp := by
    dsimp only [cJF2, cFF, evalSLBlock4, c0sFinFrzPreOps, execMini4, setSReg, BioRegs.set]
    exact hsp7
  have hcJF2_x10 : cJF2.regs.X10 = c0Sp := by
    dsimp only [cJF2, cFF, evalSLBlock4, c0sFinFrzPreOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp7, BitVec.zero_add]
  rcases fe_freeze_c0_exec cJF2 im8 hFF.2.1 hFF.2.2.2.1 hFF.2.2.2.2 rfl
    (by rw [hcJF2_sp]; decide) (by rw [hcJF2_sp]; decide) (by rw [hcJF2_sp]; decide)
    (by rw [hcJF2_x10]; decide) (by rw [hcJF2_x10]; decide) (by rw [hcJF2_x10]; decide)
    (by right; rw [hcJF2_sp, hcJF2_x10]; decide) with
    ⟨c8, im9, heFrz2, hld9, _, hout9, hnt8, hnp8, hpc8, _, hsp8, _⟩
  rw [hcJF2_x10, hmul8] at hout9; rw [hcJF2_sp] at hsp8
  have hpc8' : c8.pc = 0x0ef0#32 := by
    rw [hpc8]; dsimp only [cJF2, setSReg, BioRegs.set]; decide
  have hClk := coreIoExec_readClk4 0 0x0ef0 .x13 2 0x0ef2#32 c8 im9
    c0s_dec5.2.2.2.2.2.2.2.1 (by decide) hld9 hnt8 hnp8 hpc8'
  have hClk' : CoreIoExec 0 [(0x0ef0#32, .readClk)]
      (fun c im => c = c8 ∧ im = im9)
      (fun c im => ∃ v, c = { setSReg c8 .x13 v with pc := 0x0ef2#32 } ∧ im = im9) :=
    hClk.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  have hAfterClk : ∀ clkVal : BitVec 32,
      let cC : BioCoreState := { setSReg c8 .x13 clkVal with pc := 0x0ef2#32 }
      CoreIoExec 0
        ([(0x0ef2#32, .pure), (0x0ef4#32, .pure), (0x0ef6#32, .pure),
          (0x0ef8#32, .pure), (0x0efa#32, .pure), (0x0efc#32, .pure)] ++
         (out.map fun w =>
           [(0x0efe#32, .pure), (0x0f00#32, .fifoPush 2 w), (0x0f02#32, .pure),
            (0x0f04#32, .pure), (0x0f06#32, .pure)]).flatten ++
         [(0x0f08#32, .fifoPushAny 3), (0x0f0a#32, .halt)])
        (fun c im => c = cC ∧ im = im9)
        (fun c im => CoreEndState 0 c im ∧ c.pc = 0x0f0a#32) := by
    intro clkVal
    let cC : BioCoreState := { setSReg c8 .x13 clkVal with pc := 0x0ef2#32 }
    have hcC_sp : cC.regs.X2 = c0Sp := by dsimp only [cC, setSReg, BioRegs.set]; exact hsp8
    have hOH := coreIoExec_of_slBlock4 0 6 0x0ef2 c0sOutHeadOps cC im9 []
      c0s_dec5.2.2.2.2.2.2.2.2.1 hld9 hnt8 hnp8 rfl (by
        dsimp only [SLBlock4Pre, c0sOutHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [hcC_sp]
        exact ⟨c0s_local_ok 144 (by decide) (by decide), trivial, trivial, trivial, trivial,
          trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0sOutHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hOH
    rcases hOH with ⟨hOH', hldOH, _, hntOH, hnpOH⟩
    simp only [hcC_sp,
      show cC.pc = 0x0ef2#32 from rfl,
      show (0x0ef2#32 : BitVec 32) + 2#32 = 0x0ef4#32 by decide,
      show (0x0ef4#32 : BitVec 32) + 2#32 = 0x0ef6#32 by decide,
      show (0x0ef6#32 : BitVec 32) + 2#32 = 0x0ef8#32 by decide,
      show (0x0ef8#32 : BitVec 32) + 2#32 = 0x0efa#32 by decide,
      show (0x0efa#32 : BitVec 32) + 2#32 = 0x0efc#32 by decide,
      show (0x0efc#32 : BitVec 32) + 2#32 = 0x0efe#32 by decide,
      show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
      BitVec.zero_add] at hOH' hldOH hntOH hnpOH
    let cOHRegs : BioRegs :=
      { cC.regs with
        X2 := c0Sp, X10 := c0Sp, X12 := 8#32,
        X13 := ((cC.regs.X13 -
          im9.readWord ((c0Sp + (144 : Int64).toBitVec.setWidth 32).extractLsb' 2 10))
          <<< (2 : Int64).toBitVec.toNat).ushiftRight (2 : Int64).toBitVec.toNat,
        X14 := im9.readWord ((c0Sp + (144 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) }
    let cOH : BioCoreState := { cC with pc := 0x0efe#32, regs := cOHRegs }
    rcases c0s_push_loop_x12_exec 2 0x0efe 0x0f08 c0sOutBodyOps rfl
      c0s_dec5.2.2.2.2.2.2.2.2.2.1 c0s_dec5.2.2.2.2.2.2.2.2.2.2.1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      8 (Nat.le_refl 8) out hout 0 (by decide) (by decide) cOH im9
      hldOH hntOH hnpOH rfl rfl (by simp [cOH, cOHRegs]) rfl
      (by simpa [BitVec.add_zero] using hout9) with ⟨c9, heOut, hnt9, hnp9, hpc9, _, _⟩
    have hPC := coreIoExec_of_slBlock4 0 1 0x0f08 c0sPushClkOps c9 im9 []
      c0s_dec5.2.2.2.2.2.2.2.2.2.2.2.1 hld9 hnt9 hnp9 hpc9
      (by dsimp [SLBlock4Pre, c0sPushClkOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
    let cH0 := (evalSLBlock4 c0sPushClkOps c9 im9 []).1
    have hPCAny : CoreIoExec 0 [(0x0f08#32, .fifoPushAny 3)]
        (fun c im => c = c9 ∧ im = im9) (fun c im => c = cH0 ∧ im = im9) :=
      coreIoExec_fifoPush_to_any hPC.1
    have hHalt := coreIoExec_halt4 0 0x0f0a cH0 im9 c0s_dec5.2.2.2.2.2.2.2.2.2.2.2.2
      hPC.2.1 hPC.2.2.2.1 hPC.2.2.2.2
      (by dsimp only [cH0, evalSLBlock4, c0sPushClkOps, execMini4]; rw [hpc9]; decide)
    have hEnd : CoreIoExec 0 [(0x0f0a#32, .halt)]
        (fun c im => c = cH0 ∧ im = im9) (fun c im => CoreEndState 0 c im ∧ c.pc = 0x0f0a#32) :=
      hHalt.conseq (fun _ _ h => h) fun c im ⟨hc, hi⟩ => by
        subst hc; subst hi
        exact ⟨by unfold CoreEndState; rfl,
          by dsimp only [cH0, evalSLBlock4, c0sPushClkOps, execMini4]; rw [hpc9]; decide⟩
    have hCAll := ((hOH'.trans heOut).trans hPCAny).trans hEnd
    simpa only [show BitVec.ofNat 32 (0x0efe + 2) = 0x0f00#32 by decide,
      show BitVec.ofNat 32 (0x0efe + 4) = 0x0f02#32 by decide,
      show BitVec.ofNat 32 (0x0efe + 6) = 0x0f04#32 by decide,
      show BitVec.ofNat 32 (0x0efe + 8) = 0x0f06#32 by decide,
      List.append_assoc, List.cons_append, List.nil_append] using hCAll
  have hRAll := (((((((((((((hLH'.trans hePopDf).trans hPF').trans hJF).trans heFrz1).trans
    hJP).trans heInitP).trans hCNH').trans heCN).trans hPDH').trans hePD).trans hFM').trans
    hJM).trans heMul).trans (((hFF'.trans hJF2).trans heFrz2).trans
      (hClk'.trans (coreIoExec_exists_left hAfterClk)))
  simpa only [dFrz, dInv, out, cL',
    show BitVec.ofNat 32 (0x0e90 + 2) = 0x0e92#32 by decide,
    show BitVec.ofNat 32 (0x0e90 + 4) = 0x0e94#32 by decide,
    show BitVec.ofNat 32 (0x0e90 + 6) = 0x0e96#32 by decide,
    show BitVec.ofNat 32 (0x0e90 + 8) = 0x0e98#32 by decide,
    List.append_assoc, List.cons_append, List.nil_append] using hRAll

private theorem c0_sg_last_out_exec_aux (st : Sg4State) (fSign : BitVec 32)
    (x2f dFinal : List (BitVec 32)) (hx2f : x2f.length = 8) (hdf : dFinal.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e48#32) (hsp : c0.regs.X2 = c0Sp)
    (hx2fM : readWords im0 c0Sp 8 = x2f)
    (hrem : im0.readWord ((c0Sp + 96#32).extractLsb' 2 10) = 1#32)
    (hm : c0.regs.X10 = st.m) (hf0 : c0.regs.X11 = st.f.getD 0 0#32)
    (hg0 : c0.regs.X12 = st.g.getD 0 0#32) :
    let ds := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
    let dInv := condNeg8 (feFreeze8 dFinal) (fSign.sshiftRight 31)
    let out := feFreeze8 (reduce512_8 (win4Mul16 x2f dInv))
    CoreIoExec 0 (c0SgLastAndOutTrOf ds.2.1 ds.2.2.1 fSign dFinal dInv out)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => CoreEndState 0 c im ∧ c.pc = 0x0f0a#32) := by
  generalize hds : divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32) = ds
  rcases ds with ⟨m', u19, v19, q19, rr19⟩
  dsimp only
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp hm hf0 hg0 ⊢
  subst tr; subst pw; subst pc'; subst hsp; subst x10; subst x11; subst x12
  let c0' : BioCoreState :=
    ⟨0x0e48#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, st.m,
      st.f.getD 0 0#32, st.g.getD 0 0#32, x13, x14, x15⟩, gm, em, false, none⟩
  have hH := coreIoExec_of_slBlock4 0 4 0x0e48 c0sSgHeadOps c0' im0 []
    c0s_dec2.2.2.2.2.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0sSgHeadOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨c0s_local_ok 96 (by decide) (by decide), trivial,
        c0s_stack_ok 96 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0sSgHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hH
  rcases hH with ⟨hH', hld1, _, _, _⟩
  simp only [show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl, hrem,
    show (1#32 : BitVec 32) + (-1 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
    show (3 : Int64).toBitVec.setWidth 32 = 3#32 from rfl, BitVec.zero_add,
    show (0x0e48#32 : BitVec 32) + 2#32 = 0x0e4a#32 by decide,
    show (0x0e4a#32 : BitVec 32) + 2#32 = 0x0e4c#32 by decide,
    show (0x0e4c#32 : BitVec 32) + 2#32 = 0x0e4e#32 by decide,
    show (0x0e4e#32 : BitVec 32) + 2#32 = 0x0e50#32 by decide] at hH' hld1
  let cH : BioCoreState :=
    ⟨0x0e50#32, ⟨x1, c0Sp, x3, x4, x5, x6, 3#32, x8, x9, st.m,
      st.f.getD 0 0#32, st.g.getD 0 0#32, 0#32, x14, x15⟩, gm, em, false, none⟩
  let im1 : Imem := im0.writeWord ((c0Sp + 96#32).extractLsb' 2 10) 0#32
  have hBr1 := coreIoExec_branch4_tgt 0 0x0e50 1 .x13 .x0 4 2 0x0e54#32 0x0e52#32
    cH im1 c0s_dec2.2.2.2.2.2.1 (by decide) (by decide) hld1 rfl rfl rfl
  let cS20 : BioCoreState := { cH with pc := 0x0e52#32 }
  have hBr1' : CoreIoExec 0 [(0x0e50#32, .pure)]
      (fun c im => c = cH ∧ im = im1) (fun c im => c = cS20 ∧ im = im1) :=
    hBr1.conseq (fun _ _ h => h) fun c im ⟨hc, hi⟩ => by
      have hz1 : (getSReg cH .x13 != getSReg cH .x0) = false := by
        change (0#32 != 0#32) = false; decide
      rw [hz1] at hc; exact ⟨hc, hi⟩
  have hS2 := coreIoExec_of_slBlock4 0 1 0x0e52 c0sSgSet2Ops cS20 im1 []
    c0s_dec2.2.2.2.2.2.2.1 hld1 rfl rfl rfl
    (by dsimp [SLBlock4Pre, c0sSgSet2Ops, Mini4Pre]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0sSgSet2Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cS20, cH] at hS2
  rcases hS2 with ⟨hS2', hldS2, _, _, _⟩
  simp only [show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl, BitVec.zero_add,
    show (0x0e52#32 : BitVec 32) + 2#32 = 0x0e54#32 by decide] at hS2' hldS2
  let cS2 : BioCoreState :=
    ⟨0x0e54#32, ⟨x1, c0Sp, x3, x4, x5, x6, 2#32, x8, x9, st.m,
      st.f.getD 0 0#32, st.g.getD 0 0#32, 0#32, x14, x15⟩, gm, em, false, none⟩
  have hJD := coreIoExec_jal4_tgt 0 0x0e54 .x1 (-672) 2 0x0e56#32 0x0bb4#32
    cS2 im1 c0s_dec2.2.2.2.2.2.2.2 (by decide) (by decide) hldS2 rfl rfl rfl
  let cJD : BioCoreState := { setSReg cS2 .x1 0x0e56#32 with pc := 0x0bb4#32 }
  have hcJD_sp : cJD.regs.X2 = c0Sp := rfl
  have hcJD_x1 : cJD.regs.X1 = 0x0e56#32 := rfl
  have hDiv := divsteps_n_c0_exec 2 (Or.inl rfl) cJD im1 hldS2 rfl rfl rfl rfl
    (by rw [hcJD_sp]; decide) (by rw [hcJD_sp]; decide) (by rw [hcJD_sp]; decide)
  refine Exists.elim hDiv fun c1 hDiv => Exists.elim hDiv fun im2 hDiv => ?_
  have heDiv := hDiv.1
  have him2Eq := hDiv.2.1
  have hld2 := hDiv.2.2.1
  have hag12 := hDiv.2.2.2.1
  have hnt1 := hDiv.2.2.2.2.1
  have hnp1 := hDiv.2.2.2.2.2.1
  have hpc1 := hDiv.2.2.2.2.2.2.1
  have hsp1 := hDiv.2.2.2.2.2.2.2.2.1
  have hu1 := hDiv.2.2.2.2.2.2.2.2.2.2.2.1
  have hv1 := hDiv.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hcJD_sp] at him2Eq hag12 hsp1
  rw [hcJD_x1] at hpc1
  change c1.regs.X8 = (divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)).2.1 at hu1
  change c1.regs.X9 = (divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)).2.2.1 at hv1
  rw [hds] at hu1 hv1
  have hpc1' : c1.pc = 0x0e56#32 := by rw [hpc1]; decide
  have hrem2 : im2.readWord ((c0Sp + 96#32).extractLsb' 2 10) = 0#32 := by
    rw [him2Eq, drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]
  have hx2f2 : readWords im2 c0Sp 8 = x2f := by
    have hag01 : imemAgreeOutside im0 im1 1011 1013 :=
      imemAgreeOutside_writeWord (by decide) (by decide) _
    have hag12' : imemAgreeOutside im1 im2 1011 1013 := fun idx hi => by
      have hspN : c0Sp.toNat = 3948 := rfl; exact hag12 idx (by omega)
    rw [drv_readWords_eq_of_agree (by decide) (by decide) (hag01.trans hag12') (by decide), hx2fM]
  have hAD := coreIoExec_of_slBlock4 0 1 0x0e56 c0sSgAfterDivOps c1 im2 []
    c0s_dec3.1 hld2 hnt1 hnp1 hpc1' (by
      dsimp only [SLBlock4Pre, c0sSgAfterDivOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp1]; exact ⟨c0s_local_ok 96 (by decide) (by decide), trivial⟩)
  let cAD := (evalSLBlock4 c0sSgAfterDivOps c1 im2 []).1
  have hAD' : CoreIoExec 0 [(0x0e56#32, .pure)]
      (fun c im => c = c1 ∧ im = im2) (fun c im => c = cAD ∧ im = im2) := hAD.1
  have hBr2 := coreIoExec_branch4_tgt 0 0x0e58 0 .x13 .x0 40 2 0x0e80#32 0x0e5a#32
    cAD im2 c0s_dec3.2.1 (by decide) (by decide) hAD.2.1 hAD.2.2.2.1 hAD.2.2.2.2
    (by dsimp only [cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4]; rw [hpc1']; decide)
  have hz2 : (getSReg cAD .x13 == getSReg cAD .x0) = true := by
    dsimp only [cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, getSReg, setSReg, BioRegs.get,
      BioRegs.set]
    rw [hsp1, show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl, hrem2]; decide
  let cL0 : BioCoreState := { cAD with pc := 0x0e80#32 }
  have hBr2' : CoreIoExec 0 [(0x0e58#32, .pure)]
      (fun c im => c = cAD ∧ im = im2) (fun c im => c = cL0 ∧ im = im2) :=
    hBr2.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by rw [hz2] at hc; exact ⟨hc, hi⟩)
  have hRest := c0_sg_last_tail_exec u19 v19 fSign x2f dFinal hx2f hdf cL0 im2 hld2
    hAD.2.2.2.1 hAD.2.2.2.2 rfl
    (by dsimp only [cL0, cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, setSReg,
      BioRegs.set]; exact hsp1)
    (by dsimp only [cL0, cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, setSReg,
      BioRegs.set]; exact hu1)
    (by dsimp only [cL0, cAD, evalSLBlock4, c0sSgAfterDivOps, execMini4, setSReg,
      BioRegs.set]; exact hv1)
    hx2f2
  have hAll := ((((((hH'.trans hBr1').trans hS2').trans hJD).trans heDiv).trans hAD').trans
    hBr2').trans hRest
  simpa only [c0SgLastAndOutTrOf, c0', List.append_assoc, List.cons_append,
    List.nil_append] using hAll

private theorem c0_sg_last_out_exec (k u : List (BitVec 32)) (hu : u.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e48#32) (hsp : c0.regs.X2 = c0Sp)
    (hx2fM : readWords im0 c0Sp 8 = ladder4FinalX2 (clampK4 k) (clearU4 u))
    (hrem : im0.readWord ((c0Sp + 96#32).extractLsb' 2 10) = 1#32)
    (hm : c0.regs.X10 = (sg4Run (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))) 19).m)
    (hf0 : c0.regs.X11 =
      (sg4Run (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))) 19).f.getD 0 0#32)
    (hg0 : c0.regs.X12 =
      (sg4Run (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))) 19).g.getD 0 0#32) :
    CoreIoExec 0 (c0SgLastAndOutTr k u)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => CoreEndState 0 c im ∧ c.pc = 0x0f0a#32) := by
  let k' := clampK4 k
  let u' := clearU4 u
  have hu' := drv_clearU4_len hu
  have hl255 := drv_ladder4Loop_lens 255 (k' := k') hu' (st := ladder4Init u') rfl rfl hu' rfl
  let x2f := ladder4FinalX2 k' u'
  have hx2f : x2f.length = 8 := by
    dsimp only [x2f, ladder4FinalX2, ladder4After255]
    rw [cswapWords_length _ _ _ (hl255.1.trans hl255.2.2.1.symm), hl255.1]
  have hz2f : (ladder4FinalZ2 k' u').length = 8 := by
    dsimp only [ladder4FinalZ2, ladder4After255]
    rw [cswapWords_length _ _ _ (hl255.2.1.trans hl255.2.2.2.symm), hl255.2.1]
  let z2fr := feFreeze8 (ladder4FinalZ2 k' u')
  have hz2fr : z2fr.length = 8 := (feFreeze8_exact hz2f).1
  have h19 := drv_sg4Run_lens hz2fr 19 (Nat.le_refl 19)
  have hdf : (sg4Final z2fr).2.length = 8 := by
    dsimp only [sg4Final]
    generalize sg4Run z2fr 19 = st at h19 ⊢
    exact drv_sgUpdateDeBv_len _ _ _ _ h19.2.2.1 h19.2.2.2
  have hAux := c0_sg_last_out_exec_aux (sg4Run z2fr 19) (sg4Final z2fr).1 x2f (sg4Final z2fr).2
    hx2f hdf c0 im0 hld hnt hnp hpc hsp hx2fM hrem hm hf0 hg0
  have hOutEq : protocol4Out k u =
      feFreeze8 (reduce512_8 (win4Mul16 x2f
        (condNeg8 (feFreeze8 (sg4Final z2fr).2) ((sg4Final z2fr).1.sshiftRight 31)))) := by
    unfold protocol4Out
    dsimp only [k', u', x2f, z2fr]
  unfold c0SgLastAndOutTr
  dsimp only [k', u', x2f, z2fr] at hAux hOutEq ⊢
  rw [hOutEq]
  exact hAux

public section

/-- **Full-program Core 0 `CoreIoExec 0` theorem (Zero-Kraken-TCB).** -/
theorem core0_full_exec (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0#32) :
    CoreIoExec 0 (c0FullTr k u)
      (fun c im => c = c0 ∧ im = im0) (fun c im => CoreEndState 0 c im ∧ c.pc = 0x0f0a#32) := by
  let k' := clampK4 k
  let u' := clearU4 u
  have hk' := drv_clampK4_len hk
  have hu' := drv_clearU4_len hu
  have hl255 := drv_ladder4Loop_lens 255 (k' := k') hu' (st := ladder4Init u') rfl rfl hu' rfl
  let st255 := ladder4After255 k' u'
  let z2f := ladder4FinalZ2 k' u'
  let z2fr := feFreeze8 z2f
  have hz2f : z2f.length = 8 := by
    dsimp only [z2f, ladder4FinalZ2, ladder4After255]
    rw [cswapWords_length _ _ _ (hl255.2.1.trans hl255.2.2.2.symm), hl255.2.1]
  have hz2fr : z2fr.length = 8 := (feFreeze8_exact hz2f).1
  have h1 := c0_init_exec k u hk hu c0 im0 hload hnt hnp hpc
  have h2 := (c0_ladder_loop_exec k' u' hk' hu' 255 (Nat.le_refl 255) (ladder4Init u')
    rfl rfl hu' rfl).conseq
    (P' := fun c im =>
      coreImemLoaded 0 im ∧ readWords im c0Sp 8 = (ladder4Init u').x2 ∧
      readWords im (c0Sp + 80#32) 8 = u' ∧ readWords im (c0Sp + 112#32) 8 = k' ∧
      im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = 30#32 ∧
      im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 254 ∧
      im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = 7#32 ∧
      im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' 254 ∧
      c.regs.X6 = c0X3WaitMask 254 ∧
      c.gpioMask = ((ladder4Init u').swap ^^^ scalarBitMask k' 254) ∧
      c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0d18#32 ∧ c.regs.X2 = c0Sp)
    (fun c im ⟨hld, hx, huM, hkM, hbi, hsw, hwi, hkw, hx6, hgm, hnt', hnp', hpc', hsp'⟩ =>
      ⟨hld, hx, huM, hkM, fun _ => ⟨hbi, hsw, hwi, hkw, hx6, hgm⟩,
       fun h => absurd h (by decide), hnt', hnp', hpc', hsp'⟩)
    (fun _ _ h => h)
  have h3 := coreIoExec_of_forall (P := fun c im =>
      coreImemLoaded 0 im ∧ readWords im c0Sp 8 = st255.x2 ∧
      im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = st255.swap ∧
      c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0df8#32 ∧ c.regs.X2 = c0Sp)
    fun c1 im1 ⟨hld1, hx21, hsw1, hnt1, hnp1, hpc1, hsp1⟩ =>
      c0_fin_freeze_exec st255.x2 st255.x3 z2f hl255.1 hl255.2.2.1 hz2f st255.swap
        c1 im1 hld1 hnt1 hnp1 hpc1 hsp1 hx21 hsw1
  have h4 := c0_sg_loop_exec (ladder4FinalX2 k' u') z2fr hz2fr 19 (Nat.le_refl 19)
  have h5 := coreIoExec_of_forall (P := fun c im =>
      let st := sg4Run z2fr 19
      coreImemLoaded 0 im ∧ readWords im c0Sp 8 = ladder4FinalX2 k' u' ∧
      im.readWord ((c0Sp + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - 19) ∧
      c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0e48#32 ∧ c.regs.X2 = c0Sp ∧
      c.regs.X10 = st.m ∧ c.regs.X11 = st.f.getD 0 0#32 ∧ c.regs.X12 = st.g.getD 0 0#32)
    fun c2 im2 ⟨hld2, hx2f2, hrem2, hnt2, hnp2, hpc2, hsp2, hm2, hf02, hg02⟩ =>
      c0_sg_last_out_exec k u hu c2 im2 hld2 hnt2 hnp2 hpc2 hsp2 hx2f2 hrem2 hm2 hf02 hg02
  exact (((h1.trans h2).trans h3).trans h4).trans h5

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
