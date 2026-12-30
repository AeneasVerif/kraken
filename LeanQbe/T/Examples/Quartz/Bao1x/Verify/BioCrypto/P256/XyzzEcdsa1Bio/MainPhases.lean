/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.CombLoop
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SafeGcdRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.ModNMac

/-!
# Verified Driver Phases for 1-BIO P-256 XYZZ ECDSA (`P256.XyzzEcdsa1Bio.MainPhases`)

Exact constant-time `XyzzRun` specifications for all non-comb phases of `p256_1core_xyzz_ecdsa`:
1. **Stage 0 (`0x0000..0x0004` + `0x0614..0x0626`, `53` steps)**: `_start` stack setup (`sp =
0x0eec`)
   and 8-word `k` ingress from `FIFO0` into `955..962` + `FIFO3` (keeping `FIFO0` depth `≤ 8`).
2. **Phase 0b (`0x0628..0x064a`, `102` steps)**: 8-word `z` ingress (`FIFO0 → FIFO2`), 8-word `d`
   cycle (`FIFO1 → 963..970 → FIFO1`), and `start_cycle` capture at `1015`.
3. **Phase 2A (`0x06bc..0x0728`, `1,856 + sgRunSteps false` steps)**: save `X_mont` (`1007..1014`),
   freeze `ZZ_mont`, load `const_P` + inline sparse `constE0SgPZz`, `run_safegcd(0)`, freeze +
   conditional negate + `fe_mul_ip` + freeze + `csub_n` -> canonical `r = xyzzExpectedRNat k`
   at `1007..1014`.
4. **Phase 2B (`0x072a..0x0764`, `481 + sgRunSteps true` steps)**: pop `k` from `FIFO3`, load
   `const_N` + `const_e0_n_r2`, `run_safegcd(1)`, `csub_n` + `cneg_n` -> canonical `k_inv_R2`
   at `998..1005`.
5. **Phase 3a (`0x0766..0x07aa` iters `0..7`, `5,821` steps)**: stash `start_cycle → FIFO3`,
   `sp := 0x0f58`, pop `(d, z)` from `(FIFO1, FIFO2)`, 2× `fe_mac_mod_n` -> canonical
   `s = xyzzExpectedSNat k z d` at `1015..1022`, compute 30-bit cycle delta, push `r[0..7]`
   to `FIFO2` (keeping `FIFO2` depth `≤ 8`).
6. **Stage 2 (`0x07a2..0x07ae` iters `8..15` + epilogue, `42` steps)**: push `s[0..7]` to `FIFO2`,
   push 30-bit `cycles` to `FIFO3`, `sp += 0xa8` (`0x1000`), reaching halt trap PC `0x07b2#32`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. Pure Arithmetic & Memory Helpers -/

private theorem memReadWords_congr_mp {m₁ m₂ : BitVec 10 → BitVec 32} {b n : Nat}
    (h : ∀ j, j < n → m₁ (BitVec.ofNat 10 (b + j)) = m₂ (BitVec.ofNat 10 (b + j))) :
    memReadWords m₁ b n = memReadWords m₂ b n := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [memReadWords]
    congr 1
    · simpa using h 0 (Nat.zero_lt_succ k)
    · exact ih fun j hj => by
        rw [Nat.add_right_comm]
        exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem memReadWords_succ_last (m : BitVec 10 → BitVec 32) (b l : Nat) :
    memReadWords m b (l + 1) = memReadWords m b l ++ [m (BitVec.ofNat 10 (b + l))] := by
  induction l generalizing b with
  | zero => simp [memReadWords]
  | succ k ih =>
    show m (BitVec.ofNat 10 b) :: memReadWords m (b + 1) (k + 1) =
      m (BitVec.ofNat 10 b) :: (memReadWords m (b + 1) k ++ [m (BitVec.ofNat 10 (b + (k + 1)))])
    rw [ih (b + 1), show b + 1 + k = b + (k + 1) by omega]

private theorem e0SgPZz_words_val :
    xyzzWordsVal
      [ 0x000001ff#32, 0x00000500#32, 0xfffffb00#32, 0x00000400#32
      , 0x00000100#32, 0xfffffc00#32, 0x00000500#32, 0xfffffdff#32 ] = constE0SgPZz := by
  decide +kernel

private theorem p256_cneg_mod_eq (M : Nat) (x : Nat) (_hx : x < M) (neg : Bool) :
    ((if neg then (if x = 0 then 0 else M - x) else x) : Int) % (M : Int) =
      ((if neg then (-1 : Int) else 1) * (x : Int)) % (M : Int) := by
  cases neg
  · simp
  · simp only [↓reduceIte, Int.neg_mul, Int.one_mul]
    by_cases hx0 : x = 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte]
      have : (M : Int) - (x : Int) = -(x : Int) + 1 * (M : Int) := by omega
      rw [this, Int.add_mul_emod_self_right]

private theorem mod_pos_eq_toNat_emod {M : Nat} (hM : 0 < M) {a : Nat} {b : Int}
    (ha : a < M) (hmod : (a : Int) % (M : Int) = b % (M : Int)) :
    a = (b.emod (M : Int)).toNat := by
  have h1 : (a : Int) % (M : Int) = (a : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg a) (by exact_mod_cast ha)
  rw [h1] at hmod
  exact Int.ofNat.inj (hmod.trans (Int.toNat_of_nonneg (Int.emod_nonneg b (by omega))).symm)

private theorem ordInvChain_mul_eq {k kInv : Nat} (hk : 1 ≤ k) (hkLt : k < n256)
    (hinv : (k * kInv) % n256 = 1) (x : Nat) :
    (kInv * x) % n256 = (ordInvChain k * x) % n256 := by
  have hEq : kInv % n256 = ordInvChain k :=
    eq_ordInvChain_of_mul_one hk hkLt (Nat.mod_lt kInv n256_pos)
      (by rw [Nat.mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact hinv)
  rw [Nat.mul_mod, hEq, Nat.mul_mod_mod]

/-! ## 2. Instruction Chunks, Static Certificates & Constant-Time PC/Obs Traces -/

noncomputable def mainStartSteps : List (Nat × XyzzFastOp) :=
  [(4, .lui .x2 1#32), (2, .jal .x0 0x610#32)]

noncomputable def mainP0InitSteps : List (Nat × XyzzFastOp) :=
  [(4, .addi .x2 .x2 0xfffffeec#32), (2, .add .x10 .x0 .x2), (2, .addi .x11 .x0 8#32)]

noncomputable def mainP0KBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPop .x13 ⟨0, by decide⟩), (2, .sw .x13 .x10 0#32)
  , (2, .fifoPush ⟨3, by decide⟩ .x13), (2, .addi .x10 .x10 4#32)
  , (2, .addi .x11 .x11 0xffffffff#32) ]

noncomputable def mainP0ZDPreSteps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x10 .x2 0x20#32), (2, .addi .x11 .x0 8#32)]

noncomputable def mainP0ZDBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPop .x13 ⟨0, by decide⟩), (2, .fifoPush ⟨2, by decide⟩ .x13)
  , (2, .fifoPop .x14 ⟨1, by decide⟩), (2, .sw .x14 .x10 0#32)
  , (2, .addi .x10 .x10 4#32), (2, .addi .x11 .x11 0xffffffff#32) ]

noncomputable def mainP0DPreSteps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x10 .x2 0x20#32), (2, .addi .x11 .x0 8#32)]

noncomputable def mainP0DBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x14 .x10 0#32), (2, .fifoPush ⟨1, by decide⟩ .x14)
  , (2, .addi .x10 .x10 4#32), (2, .addi .x11 .x11 0xffffffff#32) ]

noncomputable def mainP0ClkSteps : List (Nat × XyzzFastOp) :=
  [(2, .readClk .x13), (2, .sw .x13 .x2 0xf0#32)]

noncomputable def mainP2A1Steps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x10 .x2 0xd0#32), (2, .add .x11 .x0 .x2)]

noncomputable def mainP2A2Steps : List (Nat × XyzzFastOp) :=
  [(2, .add .x10 .x0 .x2), (2, .addi .x11 .x2 0x40#32)]

noncomputable def mainP2A3Steps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x10 .x2 0x24#32), (4, .lui .x11 1#32), (4, .addi .x11 .x11 0xfffffa6c#32)]

noncomputable def mainP2AE0aSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x11 .x2 0x8c#32), (4, .addi .x13 .x0 0x100#32), (4, .slli .x14 .x13 2)
  , (2, .sw .x14 .x11 0xc#32), (2, .sw .x13 .x11 0x10#32), (4, .sub .x15 .x0 .x14)
  , (2, .sw .x15 .x11 0x14#32), (4, .add .x15 .x13 .x14), (2, .sw .x15 .x11 4#32) ]

noncomputable def mainP2AE0bSteps : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x15 .x11 0x18#32), (4, .sub .x15 .x0 .x15), (2, .sw .x15 .x11 8#32)
  , (2, .slli .x13 .x13 1), (4, .addi .x14 .x13 0xffffffff#32), (2, .sw .x14 .x11 0#32)
  , (4, .sub .x14 .x0 .x13), (2, .addi .x14 .x14 0xffffffff#32), (2, .sw .x14 .x11 0x1c#32)
  , (2, .addi .x10 .x0 0#32) ]

noncomputable def mainP2A4Steps : List (Nat × XyzzFastOp) :=
  [(2, .sw .x15 .x2 0xf4#32), (2, .addi .x10 .x2 0xac#32), (2, .add .x11 .x0 .x10)]

noncomputable def mainP2A5Steps : List (Nat × XyzzFastOp) :=
  [(2, .lw .x12 .x2 0xf4#32), (2, .srli .x12 .x12 31), (2, .add .x11 .x0 .x10)]

noncomputable def mainP2A6Steps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x10 .x2 0xd0#32), (2, .addi .x12 .x2 0xac#32)]

noncomputable def mainP2A7Steps : List (Nat × XyzzFastOp) :=
  [(2, .add .x11 .x0 .x10)]

noncomputable def mainP2A8Steps : List (Nat × XyzzFastOp) :=
  [(2, .add .x11 .x0 .x10), (2, .addi .x14 .x0 0#32)]

noncomputable def mainP2BKPreSteps : List (Nat × XyzzFastOp) :=
  [(2, .add .x10 .x0 .x2), (2, .addi .x11 .x0 8#32)]

noncomputable def mainP2BKBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPop .x13 ⟨3, by decide⟩), (2, .sw .x13 .x10 0#32)
  , (2, .addi .x10 .x10 4#32), (2, .addi .x11 .x11 0xffffffff#32) ]

noncomputable def mainP2B1Steps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x10 .x2 0x24#32), (4, .lui .x11 1#32), (4, .addi .x11 .x11 0xfffffa8c#32)]

noncomputable def mainP2B2Steps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x10 .x2 0x8c#32), (4, .lui .x11 1#32), (4, .addi .x11 .x11 0xfffffabc#32)]

noncomputable def mainP2B3Steps : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x15 .x2 0xf4#32), (2, .addi .x10 .x2 0xac#32)
  , (2, .add .x11 .x0 .x10), (2, .addi .x14 .x0 0#32) ]

noncomputable def mainP2B4Steps : List (Nat × XyzzFastOp) :=
  [(2, .lw .x9 .x2 0xf4#32), (2, .srai .x9 .x9 31), (2, .add .x11 .x0 .x10)]

noncomputable def mainP3PreSteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x2 0xf0#32), (2, .fifoPush ⟨3, by decide⟩ .x13)
  , (4, .addi .x2 .x2 0x6c#32), (2, .add .x10 .x0 .x2), (2, .addi .x11 .x0 8#32) ]

noncomputable def mainP3DZBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPop .x13 ⟨1, by decide⟩), (2, .sw .x13 .x10 0#32)
  , (2, .fifoPop .x13 ⟨2, by decide⟩), (2, .sw .x13 .x10 0x20#32)
  , (2, .addi .x10 .x10 4#32), (2, .addi .x11 .x11 0xffffffff#32) ]

noncomputable def mainP3Mac1Steps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x10 .x2 0x20#32), (2, .addi .x11 .x2 0x64#32)
  , (2, .add .x12 .x0 .x2), (2, .addi .x13 .x2 0x20#32) ]

noncomputable def mainP3Mac2Steps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x10 .x2 0x84#32), (2, .addi .x11 .x2 0x40#32)
  , (2, .addi .x12 .x2 0x20#32), (2, .addi .x13 .x0 0#32) ]

noncomputable def mainP3ClkOutSteps : List (Nat × XyzzFastOp) :=
  [ (2, .readClk .x13), (2, .fifoPop .x14 ⟨3, by decide⟩), (2, .sub .x13 .x13 .x14)
  , (2, .slli .x13 .x13 2), (2, .srli .x13 .x13 2)
  , (2, .addi .x10 .x2 0x64#32), (2, .addi .x11 .x0 0x10#32) ]

noncomputable def mainP3OutBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x14 .x10 0#32), (2, .fifoPush ⟨2, by decide⟩ .x14)
  , (2, .addi .x10 .x10 4#32), (2, .addi .x11 .x11 0xffffffff#32) ]

noncomputable def mainP3EpilSteps : List (Nat × XyzzFastOp) :=
  [(2, .fifoPush ⟨3, by decide⟩ .x13), (4, .addi .x2 .x2 0xa8#32)]

noncomputable def mainP0Seq : List (Nat × XyzzFastOp) :=
  mainP0InitSteps ++ mainP0KBodySteps ++ [(2, .bne .x11 .x0 0xfffffff6#32)] ++
  mainP0ZDPreSteps ++ mainP0ZDBodySteps ++ [(2, .bne .x11 .x0 0xfffffff4#32)] ++
  mainP0DPreSteps ++ mainP0DBodySteps ++ [(2, .bne .x11 .x0 0xfffffff8#32)] ++ mainP0ClkSteps

noncomputable def mainP2ASeq : List (Nat × XyzzFastOp) :=
  mainP2A1Steps ++ [(2, .jal .x1 0xfffffa96#32)] ++
  mainP2A2Steps ++ [(2, .jal .x1 0xfffffe72#32)] ++
  mainP2A3Steps ++ [(2, .jal .x1 0xfffffa84#32)] ++
  mainP2AE0aSteps ++ mainP2AE0bSteps ++ [(2, .jal .x1 0xfffffe94#32)] ++
  mainP2A4Steps ++ [(2, .jal .x1 0xfffffe28#32)] ++
  mainP2A5Steps ++ [(2, .jal .x1 0xfffffddc#32)] ++
  mainP2A6Steps ++ [(2, .jal .x1 0xfffffab8#32)] ++
  mainP2A7Steps ++ [(2, .jal .x1 0xfffffe16#32)] ++
  mainP2A8Steps ++ [(2, .jal .x1 0xfffffe1c#32)]

noncomputable def mainP2BSeq : List (Nat × XyzzFastOp) :=
  mainP2BKPreSteps ++ mainP2BKBodySteps ++ [(2, .bne .x11 .x0 0xfffffff8#32)] ++
  mainP2B1Steps ++ [(2, .jal .x1 0xfffffa14#32)] ++
  mainP2B2Steps ++ [(2, .jal .x1 0xfffffa08#32)] ++
  [(2, .addi .x10 .x0 1#32), (2, .jal .x1 0xfffffe4a#32)] ++
  mainP2B3Steps ++ [(2, .jal .x1 0xfffffde8#32)] ++
  mainP2B4Steps ++ [(2, .jal .x1 0xfffffd9e#32)]

noncomputable def mainP3Seq : List (Nat × XyzzFastOp) :=
  mainP3PreSteps ++ mainP3DZBodySteps ++ [(2, .bne .x11 .x0 0xfffffff4#32)] ++
  mainP3Mac1Steps ++ [(2, .jal .x1 0x264#32)] ++
  mainP3Mac2Steps ++ [(2, .jal .x1 0x25a#32)] ++
  mainP3ClkOutSteps ++ mainP3OutBodySteps ++ [(2, .bne .x11 .x0 0xfffffff8#32)] ++
  mainP3EpilSteps

private theorem mainStart_chk : checkXyzzSeq 0x0000 mainStartSteps = true := by decide +kernel
private theorem mainP0_chk : checkXyzzSeq 0x0614 mainP0Seq = true := by decide +kernel
private theorem mainP2A_chk : checkXyzzSeq 0x06bc mainP2ASeq = true := by decide +kernel
private theorem mainP2B_chk : checkXyzzSeq 0x072a mainP2BSeq = true := by decide +kernel
private theorem mainP3_chk : checkXyzzSeq 0x0766 mainP3Seq = true := by decide +kernel

theorem mainRetPcs_ok :
    checkValidRetPcs
      [ 0x06c2, 0x06c8, 0x06d4, 0x070a, 0x0712, 0x071a, 0x0720, 0x0724, 0x072a
      , 0x0744, 0x0750, 0x0754, 0x075e, 0x0766, 0x078a, 0x0794 ] = true := by
  decide +kernel

private theorem mainP0_certs :
    checkXyzzStep 0x0000 4 (.lui .x2 1#32) = true ∧
    checkXyzzStep 0x0004 2 (.jal .x0 0x610#32) = true ∧
    checkXyzzBlock 0x0614 mainP0InitSteps = true ∧
    checkXyzzBlock 0x061c mainP0KBodySteps = true ∧
    checkXyzzStep 0x0626 2 (.bne .x11 .x0 0xfffffff6#32) = true ∧
    checkXyzzBlock 0x0628 mainP0ZDPreSteps = true ∧
    checkXyzzBlock 0x062c mainP0ZDBodySteps = true ∧
    checkXyzzStep 0x0638 2 (.bne .x11 .x0 0xfffffff4#32) = true ∧
    checkXyzzBlock 0x063a mainP0DPreSteps = true ∧
    checkXyzzBlock 0x063e mainP0DBodySteps = true ∧
    checkXyzzStep 0x0646 2 (.bne .x11 .x0 0xfffffff8#32) = true ∧
    checkXyzzBlock 0x0648 mainP0ClkSteps = true := by
  have hS : checkXyzzSeq 0x0000 (mainStartSteps.drop 0) = true := mainStart_chk
  have ⟨sLui, rS⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .lui .x2 1#32) (pc' :=
    0x0004) hS rfl rfl
  have ⟨sJ, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x0 0x610#32) (pc' :=
    0x0006) rS rfl rfl
  have h0 : checkXyzzSeq 0x0614 (mainP0Seq.drop 0) = true := mainP0_chk
  have ⟨bIn, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x061c) h0 rfl
  have ⟨bKB, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x0626) r rfl
  have ⟨sKB, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x11 .x0 0xfffffff6#32) (pc' :=
    0x0628) r rfl rfl
  have ⟨bZP, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x062c) r rfl
  have ⟨bZB, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x0638) r rfl
  have ⟨sZB, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x11 .x0 0xfffffff4#32) (pc' :=
    0x063a) r rfl rfl
  have ⟨bDP, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x063e) r rfl
  have ⟨bDB, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x0646) r rfl
  have ⟨sDB, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x11 .x0 0xfffffff8#32) (pc' :=
    0x0648) r rfl rfl
  have ⟨bCk, _⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x064c) r rfl
  exact ⟨sLui, sJ, checkXyzzBlock_of_seq bIn (by decide), checkXyzzBlock_of_seq bKB (by decide),
    sKB, checkXyzzBlock_of_seq bZP (by decide), checkXyzzBlock_of_seq bZB (by decide), sZB,
    checkXyzzBlock_of_seq bDP (by decide), checkXyzzBlock_of_seq bDB (by decide), sDB,
    checkXyzzBlock_of_seq bCk (by decide)⟩

theorem mainP2A_certs :
    checkXyzzBlock 0x06bc mainP2A1Steps = true ∧
      checkXyzzStep 0x06c0 2 (.jal .x1 0xfffffa96#32) = true ∧
    checkXyzzBlock 0x06c2 mainP2A2Steps = true ∧
      checkXyzzStep 0x06c6 2 (.jal .x1 0xfffffe72#32) = true ∧
    checkXyzzBlock 0x06c8 mainP2A3Steps = true ∧
      checkXyzzStep 0x06d2 2 (.jal .x1 0xfffffa84#32) = true ∧
    checkXyzzBlock 0x06d4 mainP2AE0aSteps = true ∧ checkXyzzBlock 0x06ee mainP2AE0bSteps = true ∧
    checkXyzzStep 0x0708 2 (.jal .x1 0xfffffe94#32) = true ∧
    checkXyzzBlock 0x070a mainP2A4Steps = true ∧
      checkXyzzStep 0x0710 2 (.jal .x1 0xfffffe28#32) = true ∧
    checkXyzzBlock 0x0712 mainP2A5Steps = true ∧
      checkXyzzStep 0x0718 2 (.jal .x1 0xfffffddc#32) = true ∧
    checkXyzzBlock 0x071a mainP2A6Steps = true ∧
      checkXyzzStep 0x071e 2 (.jal .x1 0xfffffab8#32) = true ∧
    checkXyzzBlock 0x0720 mainP2A7Steps = true ∧
      checkXyzzStep 0x0722 2 (.jal .x1 0xfffffe16#32) = true ∧
    checkXyzzBlock 0x0724 mainP2A8Steps = true ∧
      checkXyzzStep 0x0728 2 (.jal .x1 0xfffffe1c#32) = true := by
  have h0 : checkXyzzSeq 0x06bc (mainP2ASeq.drop 0) = true := mainP2A_chk
  have ⟨b1, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x06c0) h0 rfl
  have ⟨j1, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffa96#32) (pc' :=
    0x06c2) r rfl rfl
  have ⟨b2, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x06c6) r rfl
  have ⟨j2, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffe72#32) (pc' :=
    0x06c8) r rfl rfl
  have ⟨b3, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x06d2) r rfl
  have ⟨j3, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffa84#32) (pc' :=
    0x06d4) r rfl rfl
  have ⟨be1, r⟩ := checkXyzzSeq_split_drop (n := 9) (pc' := 0x06ee) r rfl
  have ⟨be2, r⟩ := checkXyzzSeq_split_drop (n := 10) (pc' := 0x0708) r rfl
  have ⟨jsg, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffe94#32) (pc' :=
    0x070a) r rfl rfl
  have ⟨b4, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0710) r rfl
  have ⟨j4, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffe28#32) (pc' :=
    0x0712) r rfl rfl
  have ⟨b5, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0718) r rfl
  have ⟨j5, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffddc#32) (pc' :=
    0x071a) r rfl rfl
  have ⟨b6, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x071e) r rfl
  have ⟨j6, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffab8#32) (pc' :=
    0x0720) r rfl rfl
  have ⟨b7, r⟩ := checkXyzzSeq_split_drop (n := 1) (pc' := 0x0722) r rfl
  have ⟨j7, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffe16#32) (pc' :=
    0x0724) r rfl rfl
  have ⟨b8, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0728) r rfl
  have ⟨j8, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffe1c#32) (pc' :=
    0x072a) r rfl rfl
  exact ⟨checkXyzzBlock_of_seq b1 (by decide), j1, checkXyzzBlock_of_seq b2 (by decide), j2,
    checkXyzzBlock_of_seq b3 (by decide), j3, checkXyzzBlock_of_seq be1 (by decide),
    checkXyzzBlock_of_seq be2 (by decide), jsg, checkXyzzBlock_of_seq b4 (by decide), j4,
    checkXyzzBlock_of_seq b5 (by decide), j5, checkXyzzBlock_of_seq b6 (by decide), j6,
    checkXyzzBlock_of_seq b7 (by decide), j7, checkXyzzBlock_of_seq b8 (by decide), j8⟩

theorem mainP2B_certs :
    checkXyzzBlock 0x072a mainP2BKPreSteps = true ∧
    checkXyzzBlock 0x072e mainP2BKBodySteps = true ∧
    checkXyzzStep 0x0736 2 (.bne .x11 .x0 0xfffffff8#32) = true ∧
    checkXyzzBlock 0x0738 mainP2B1Steps = true ∧
      checkXyzzStep 0x0742 2 (.jal .x1 0xfffffa14#32) = true ∧
    checkXyzzBlock 0x0744 mainP2B2Steps = true ∧
      checkXyzzStep 0x074e 2 (.jal .x1 0xfffffa08#32) = true ∧
    checkXyzzStep 0x0750 2 (.addi .x10 .x0 1#32) = true ∧
    checkXyzzStep 0x0752 2 (.jal .x1 0xfffffe4a#32) = true ∧
    checkXyzzBlock 0x0754 mainP2B3Steps = true ∧
      checkXyzzStep 0x075c 2 (.jal .x1 0xfffffde8#32) = true ∧
    checkXyzzBlock 0x075e mainP2B4Steps = true ∧
      checkXyzzStep 0x0764 2 (.jal .x1 0xfffffd9e#32) = true := by
  have h0 : checkXyzzSeq 0x072a (mainP2BSeq.drop 0) = true := mainP2B_chk
  have ⟨bKP, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x072e) h0 rfl
  have ⟨bKB, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x0736) r rfl
  have ⟨sKB, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x11 .x0 0xfffffff8#32) (pc' :=
    0x0738) r rfl rfl
  have ⟨b1, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0742) r rfl
  have ⟨j1, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffa14#32) (pc' :=
    0x0744) r rfl rfl
  have ⟨b2, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x074e) r rfl
  have ⟨j2, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffa08#32) (pc' :=
    0x0750) r rfl rfl
  have ⟨s1, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .addi .x10 .x0 1#32) (pc' :=
    0x0752) r rfl rfl
  have ⟨jsg, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffe4a#32) (pc' :=
    0x0754) r rfl rfl
  have ⟨b3, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x075c) r rfl
  have ⟨j3, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffde8#32) (pc' :=
    0x075e) r rfl rfl
  have ⟨b4, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0764) r rfl
  have ⟨j4, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffd9e#32) (pc' :=
    0x0766) r rfl rfl
  exact ⟨checkXyzzBlock_of_seq bKP (by decide), checkXyzzBlock_of_seq bKB (by decide), sKB,
    checkXyzzBlock_of_seq b1 (by decide), j1, checkXyzzBlock_of_seq b2 (by decide), j2,
    s1, jsg, checkXyzzBlock_of_seq b3 (by decide), j3, checkXyzzBlock_of_seq b4 (by decide), j4⟩

private theorem mainP3_certs :
    checkXyzzBlock 0x0766 mainP3PreSteps = true ∧
    checkXyzzBlock 0x0772 mainP3DZBodySteps = true ∧
    checkXyzzStep 0x077e 2 (.bne .x11 .x0 0xfffffff4#32) = true ∧
    checkXyzzBlock 0x0780 mainP3Mac1Steps = true ∧
      checkXyzzStep 0x0788 2 (.jal .x1 0x264#32) = true ∧
    checkXyzzBlock 0x078a mainP3Mac2Steps = true ∧
      checkXyzzStep 0x0792 2 (.jal .x1 0x25a#32) = true ∧
    checkXyzzBlock 0x0794 mainP3ClkOutSteps = true ∧
    checkXyzzBlock 0x07a2 mainP3OutBodySteps = true ∧
    checkXyzzStep 0x07aa 2 (.bne .x11 .x0 0xfffffff8#32) = true ∧
    checkXyzzBlock 0x07ac mainP3EpilSteps = true := by
  have h0 : checkXyzzSeq 0x0766 (mainP3Seq.drop 0) = true := mainP3_chk
  have ⟨bPr, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x0772) h0 rfl
  have ⟨bDZ, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x077e) r rfl
  have ⟨sDZ, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x11 .x0 0xfffffff4#32) (pc' :=
    0x0780) r rfl rfl
  have ⟨bM1, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x0788) r rfl
  have ⟨jM1, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x264#32) (pc' :=
    0x078a) r rfl rfl
  have ⟨bM2, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x0792) r rfl
  have ⟨jM2, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x25a#32) (pc' :=
    0x0794) r rfl rfl
  have ⟨bCO, r⟩ := checkXyzzSeq_split_drop (n := 7) (pc' := 0x07a2) r rfl
  have ⟨bOB, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x07aa) r rfl
  have ⟨sOB, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x11 .x0 0xfffffff8#32) (pc' :=
    0x07ac) r rfl rfl
  have ⟨bEp, _⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x07b2) r rfl
  exact ⟨checkXyzzBlock_of_seq bPr (by decide), checkXyzzBlock_of_seq bDZ (by decide), sDZ,
    checkXyzzBlock_of_seq bM1 (by decide), jM1, checkXyzzBlock_of_seq bM2 (by decide), jM2,
    checkXyzzBlock_of_seq bCO (by decide), checkXyzzBlock_of_seq bOB (by decide), sOB,
    checkXyzzBlock_of_seq bEp (by decide)⟩

noncomputable def mNs (pc : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := .none, status := some .stepped }

noncomputable def mLd (pc addr : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }

noncomputable def mSt (pc addr : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := .exact true addr 4, status := some .stepped }

/-- Exact Stage-0 PC trace (`_start` + `0x0614..0x0626`, `53` steps). -/
noncomputable def mainStage0Pcs : List (BitVec 32) :=
  [0x0000#32, 0x0004#32] ++ blockPcs 0x0614 mainP0InitSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x061c mainP0KBodySteps ++ [0x0626#32])

/-- Exact Stage-0 observation trace (`53` steps, 0 secret dependence). -/
noncomputable def mainStage0Obs : List XyzzObsStepClass :=
  [mNs 0x0000#32, mNs 0x0004#32, mNs 0x0614#32, mNs 0x0618#32, mNs 0x061a#32] ++
  (List.range 8).flatMap (fun i =>
    [ mNs 0x061c#32, mSt 0x061e#32 (BitVec.ofNat 32 (4 * (955 + i)))
    , mNs 0x0620#32, mNs 0x0622#32, mNs 0x0624#32, mNs 0x0626#32 ])

/-- Exact Phase-0b PC trace (`0x0628..0x064a`, `102` steps). -/
noncomputable def mainP0bPcs : List (BitVec 32) :=
  blockPcs 0x0628 mainP0ZDPreSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x062c mainP0ZDBodySteps ++ [0x0638#32]) ++
  blockPcs 0x063a mainP0DPreSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x063e mainP0DBodySteps ++ [0x0646#32]) ++
  blockPcs 0x0648 mainP0ClkSteps

/-- Exact Phase-0b observation trace (`102` steps, 0 secret dependence). -/
noncomputable def mainP0bObs : List XyzzObsStepClass :=
  [mNs 0x0628#32, mNs 0x062a#32] ++
  (List.range 8).flatMap (fun i =>
    [ mNs 0x062c#32, mNs 0x062e#32, mNs 0x0630#32
    , mSt 0x0632#32 (BitVec.ofNat 32 (4 * (963 + i)))
    , mNs 0x0634#32, mNs 0x0636#32, mNs 0x0638#32 ]) ++
  [mNs 0x063a#32, mNs 0x063c#32] ++
  (List.range 8).flatMap (fun i =>
    [ mLd 0x063e#32 (BitVec.ofNat 32 (4 * (963 + i)))
    , mNs 0x0640#32, mNs 0x0642#32, mNs 0x0644#32, mNs 0x0646#32 ]) ++
  [mNs 0x0648#32, mSt 0x064a#32 (0x0eec#32 + 0xf0#32)]

noncomputable def mainP2ASteps : Nat := 1856 + sgRunSteps false

/-- Exact Phase-2A PC trace (`0x06bc..0x0728`). -/
noncomputable def mainP2APcs : List (BitVec 32) :=
  blockPcs 0x06bc mainP2A1Steps ++ [0x06c0#32] ++ copyW8Pcs ++
  blockPcs 0x06c2 mainP2A2Steps ++ [0x06c6#32] ++ feFreezePcs ++
  blockPcs 0x06c8 mainP2A3Steps ++ [0x06d2#32] ++ copyW8Pcs ++
  blockPcs 0x06d4 mainP2AE0aSteps ++ blockPcs 0x06ee mainP2AE0bSteps ++ [0x0708#32] ++
  sgRunPcs false ++
  blockPcs 0x070a mainP2A4Steps ++ [0x0710#32] ++ feFreezePcs ++
  blockPcs 0x0712 mainP2A5Steps ++ [0x0718#32] ++ feCnegPPcs ++
  blockPcs 0x071a mainP2A6Steps ++ [0x071e#32] ++ feMulIpPcs ++
  blockPcs 0x0720 mainP2A7Steps ++ [0x0722#32] ++ feFreezePcs ++
  blockPcs 0x0724 mainP2A8Steps ++ [0x0728#32] ++ csubNPcs

/-- Exact Phase-2A observation trace (`0x06bc..0x0728`, 0 secret dependence). -/
noncomputable def mainP2AObs : List XyzzObsStepClass :=
  [mNs 0x06bc#32, mNs 0x06be#32, mNs 0x06c0#32] ++ copyW8Obs (0x0eec#32 + 0xd0#32) 0x0eec#32 ++
  [mNs 0x06c2#32, mNs 0x06c4#32, mNs 0x06c6#32] ++ feFreezeObs 0x0eec#32 (0x0eec#32 + 0x40#32) ++
  [mNs 0x06c8#32, mNs 0x06ca#32, mNs 0x06ce#32, mNs 0x06d2#32] ++
  copyW8Obs (0x0eec#32 + 0x24#32) 0x0a6c#32 ++
  [ mNs 0x06d4#32, mNs 0x06d6#32, mNs 0x06da#32
  , mSt 0x06de#32 (0x0eec#32 + 0x8c#32 + 0xc#32), mSt 0x06e0#32 (0x0eec#32 + 0x8c#32 + 0x10#32)
  , mNs 0x06e2#32, mSt 0x06e6#32 (0x0eec#32 + 0x8c#32 + 0x14#32), mNs 0x06e8#32
  , mSt 0x06ec#32 (0x0eec#32 + 0x8c#32 + 4#32)
  , mSt 0x06ee#32 (0x0eec#32 + 0x8c#32 + 0x18#32), mNs 0x06f0#32
  , mSt 0x06f4#32 (0x0eec#32 + 0x8c#32 + 8#32), mNs 0x06f6#32, mNs 0x06f8#32
  , mSt 0x06fc#32 (0x0eec#32 + 0x8c#32), mNs 0x06fe#32, mNs 0x0702#32
  , mSt 0x0704#32 (0x0eec#32 + 0x8c#32 + 0x1c#32), mNs 0x0706#32, mNs 0x0708#32 ] ++
  sgRunObs false ++
  [mSt 0x070a#32 (0x0eec#32 + 0xf4#32), mNs 0x070c#32, mNs 0x070e#32, mNs 0x0710#32] ++
  feFreezeObs (0x0eec#32 + 0xac#32) (0x0eec#32 + 0xac#32) ++
  [mLd 0x0712#32 (0x0eec#32 + 0xf4#32), mNs 0x0714#32, mNs 0x0716#32, mNs 0x0718#32] ++
  feCnegPObs (0x0eec#32 + 0xac#32) (0x0eec#32 + 0xac#32) ++
  [mNs 0x071a#32, mNs 0x071c#32, mNs 0x071e#32] ++
  feMulIpObs 0x0eec#32 (0x0eec#32 + 0xd0#32) (0x0eec#32 + 0xac#32) ++
  [mNs 0x0720#32, mNs 0x0722#32] ++ feFreezeObs (0x0eec#32 + 0xd0#32) (0x0eec#32 + 0xd0#32) ++
  [mNs 0x0724#32, mNs 0x0726#32, mNs 0x0728#32] ++
  csubNObs (0x0eec#32 + 0xd0#32) (0x0eec#32 + 0xd0#32)

noncomputable def mainP2BSteps : Nat := 483 + sgRunSteps true

/-- Exact Phase-2B PC trace (`0x072a..0x0764`). -/
noncomputable def mainP2BPcs : List (BitVec 32) :=
  blockPcs 0x072a mainP2BKPreSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x072e mainP2BKBodySteps ++ [0x0736#32]) ++
  blockPcs 0x0738 mainP2B1Steps ++ [0x0742#32] ++ copyW8Pcs ++
  blockPcs 0x0744 mainP2B2Steps ++ [0x074e#32] ++ copyW8Pcs ++
  [0x0750#32, 0x0752#32] ++ sgRunPcs true ++
  blockPcs 0x0754 mainP2B3Steps ++ [0x075c#32] ++ csubNPcs ++
  blockPcs 0x075e mainP2B4Steps ++ [0x0764#32] ++ cnegNPcs

/-- Exact Phase-2B observation trace (`0x072a..0x0764`, 0 secret dependence). -/
noncomputable def mainP2BObs : List XyzzObsStepClass :=
  [mNs 0x072a#32, mNs 0x072c#32] ++
  (List.range 8).flatMap (fun i =>
    [ mNs 0x072e#32, mSt 0x0730#32 (BitVec.ofNat 32 (4 * (955 + i)))
    , mNs 0x0732#32, mNs 0x0734#32, mNs 0x0736#32 ]) ++
  [mNs 0x0738#32, mNs 0x073a#32, mNs 0x073e#32, mNs 0x0742#32] ++
  copyW8Obs (0x0eec#32 + 0x24#32) 0x0a8c#32 ++
  [mNs 0x0744#32, mNs 0x0746#32, mNs 0x074a#32, mNs 0x074e#32] ++
  copyW8Obs (0x0eec#32 + 0x8c#32) 0x0abc#32 ++
  [mNs 0x0750#32, mNs 0x0752#32] ++ sgRunObs true ++
  [ mSt 0x0754#32 (0x0eec#32 + 0xf4#32), mNs 0x0756#32, mNs 0x0758#32
  , mNs 0x075a#32, mNs 0x075c#32 ] ++
  csubNObs (0x0eec#32 + 0xac#32) (0x0eec#32 + 0xac#32) ++
  [mLd 0x075e#32 (0x0eec#32 + 0xf4#32), mNs 0x0760#32, mNs 0x0762#32, mNs 0x0764#32] ++
  cnegNObs (0x0eec#32 + 0xac#32) (0x0eec#32 + 0xac#32)

/-- Exact Phase-3a PC trace (`0x0766..0x07aa` iters `0..7`, `5,821` steps). -/
noncomputable def mainP3aPcs : List (BitVec 32) :=
  blockPcs 0x0766 mainP3PreSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x0772 mainP3DZBodySteps ++ [0x077e#32]) ++
  blockPcs 0x0780 mainP3Mac1Steps ++ [0x0788#32] ++ feMacModNPcs true ++
  blockPcs 0x078a mainP3Mac2Steps ++ [0x0792#32] ++ feMacModNPcs false ++
  blockPcs 0x0794 mainP3ClkOutSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x07a2 mainP3OutBodySteps ++ [0x07aa#32])

/-- Exact Phase-3a observation trace (`5,821` steps, 0 secret dependence). -/
noncomputable def mainP3aObs : List XyzzObsStepClass :=
  [ mLd 0x0766#32 (0x0eec#32 + 0xf0#32), mNs 0x0768#32, mNs 0x076a#32
  , mNs 0x076e#32, mNs 0x0770#32 ] ++
  (List.range 8).flatMap (fun i =>
    [ mNs 0x0772#32, mSt 0x0774#32 (BitVec.ofNat 32 (4 * (982 + i)))
    , mNs 0x0776#32, mSt 0x0778#32 (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32)
    , mNs 0x077a#32, mNs 0x077c#32, mNs 0x077e#32 ]) ++
  [mNs 0x0780#32, mNs 0x0782#32, mNs 0x0784#32, mNs 0x0786#32, mNs 0x0788#32] ++
  feMacModNObs 0x0f58#32 (0x0f58#32 + 0x20#32) (0x0f58#32 + 0x64#32) 0x0f58#32
    (0x0f58#32 + 0x20#32) true ++
  [mNs 0x078a#32, mNs 0x078c#32, mNs 0x078e#32, mNs 0x0790#32, mNs 0x0792#32] ++
  feMacModNObs 0x0f58#32 (0x0f58#32 + 0x84#32) (0x0f58#32 + 0x40#32) (0x0f58#32 + 0x20#32)
    0#32 false ++
  [ mNs 0x0794#32, mNs 0x0796#32, mNs 0x0798#32, mNs 0x079a#32
  , mNs 0x079c#32, mNs 0x079e#32, mNs 0x07a0#32 ] ++
  (List.range 8).flatMap (fun i =>
    [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (1007 + i)))
    , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32, mNs 0x07aa#32 ])

/-- Exact Stage-2 PC trace (`0x07a2..0x07ae` iters `8..15` + epilogue, `42` steps before halt). -/
noncomputable def mainStage2Pcs : List (BitVec 32) :=
  (List.range 8).flatMap (fun _ => blockPcs 0x07a2 mainP3OutBodySteps ++ [0x07aa#32]) ++
  blockPcs 0x07ac mainP3EpilSteps

/-- Exact Stage-2 observation trace (`42` steps before halt, 0 secret dependence). -/
noncomputable def mainStage2Obs : List XyzzObsStepClass :=
  (List.range 8).flatMap (fun i =>
    [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (1015 + i)))
    , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32, mNs 0x07aa#32 ]) ++
  [mNs 0x07ac#32, mNs 0x07ae#32]

/-! ## 3. Verified Stage 0 (`_start` + `k` Ingress, `53` Steps) & Phase 0b (`102` Steps) -/

private theorem mp_slots :
    (0x0edc ≤ (0x0eec#32 + 0xf0#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0xf0#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0xf0#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0xf0#32 : BitVec 32).extractLsb' 2 10 = 1015#10) ∧
    (0x0eec#32 + 0x20#32 = BitVec.ofNat 32 (4 * 963)) ∧
    (0x0eec#32 + 0x6c#32 = 0x0f58#32) ∧
    (0x0f58#32 + 0x64#32 = BitVec.ofNat 32 (4 * 1007)) ∧
    (0x0f58#32 + 0xa8#32 = 0x1000#32) := by
  decide +kernel

private theorem mp_memReadWords_getElem {m : BitVec 10 → BitVec 32} {b l k : Nat} (hk : k < l) :
    (memReadWords m b l)[k]? = some (m (BitVec.ofNat 10 (b + k))) := by
  induction l generalizing b k with
  | zero => omega
  | succ l' ih =>
    cases k with
    | zero => simp [memReadWords]
    | succ k' =>
      simp only [memReadWords, List.getElem?_cons_succ]
      rw [ih (b := b + 1) (k := k') (by omega), show b + 1 + k' = b + (k' + 1) by omega]

private theorem mp_inc4 {base i : Nat} (_h : 4 * (base + i) + 4 < 2 ^ 32) :
    BitVec.ofNat 32 (4 * (base + i)) + 4#32 = BitVec.ofNat 32 (4 * (base + (i + 1))) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem mp_dec1 {n i : Nat} (h : i < n) (_hn : n < 2 ^ 32) :
    BitVec.ofNat 32 (n - i) + 0xffffffff#32 = BitVec.ofNat 32 (n - (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
  rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem mp_bne_loop_eq {clk : BitVec 30} {off : BitVec 32} {fs : XyzzFastState}
    {pc rem : Nat} (tPc fPc : BitVec 32)
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hx11 : fs.getR .x11 = BitVec.ofNat 32 rem)
    (hrem : rem < 2 ^ 32)
    (ht : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = tPc)
    (hf : (BitVec.ofNat 32 pc + 2#32) &&& ~~~1#32 = fPc) :
    execXyzzOp clk (.bne .x11 .x0 off) 2 fs =
      { fs with pc := if rem = 0 then fPc else tPc } := by
  change { fs with pc := if (fs.getR .x11 != 0#32) = true
    then (fs.pc + off) &&& ~~~1#32 else (fs.pc + 2#32) &&& ~~~1#32 } = _
  rw [hpc, hx11, ht, hf]
  by_cases h0 : rem = 0
  · subst h0; simp
  · have hne : BitVec.ofNat 32 rem ≠ 0#32 := fun h => by
      have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    rw [bne_iff_ne.mpr hne]; simp [h0]

private theorem mp_jal_x1 {fs : XyzzFastState} {pc : Nat} {off tgt ret : BitVec 32}
    {clk : BitVec 30}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 pc + 2#32) &&& ~~~1#32 = ret) :
    ∃ fs' : XyzzFastState,
      XyzzRun [BitVec.ofNat 32 pc] [mNs (BitVec.ofNat 32 pc)] fs [clk] fs' ∧
      fs'.pc = tgt ∧ fs'.getR .x1 = ret ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x11 = fs.getR .x11 ∧
      fs'.getR .x12 = fs.getR .x12 ∧ fs'.getR .x13 = fs.getR .x13 ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  have r := xyzzRun_step1 pc 2 (.jal .x1 off) clk fs hpc hchk (fun _ _ _ h => by cases h) trivial
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = BitVec.ofNat 32 pc at hpc; subst pc0
  refine ⟨execXyzzOp clk (.jal .x1 off) 2 _, r, htgt, hret, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem main_stage0_spec {fs : XyzzFastState} {kWs dWs : List (BitVec 32)}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0#32)
    (hf0 : fs.f0.entries = kWs) (hf1 : fs.f1.entries = dWs)
    (hf2 : fs.f2.entries = []) (hf3 : fs.f3.entries = [])
    (hkL : kWs.length = 8) (hclks : clks.length = 53) :
    ∃ fs' : XyzzFastState,
      XyzzRun mainStage0Pcs mainStage0Obs fs clks fs' ∧
      fs'.pc = 0x0628#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧
      fs'.f0.entries = [] ∧ fs'.f1.entries = dWs ∧
      fs'.f2.entries = [] ∧ fs'.f3.entries = kWs ∧
      memReadWords fs'.mem 955 8 = kWs ∧
      MemPresOutside 955 963 fs'.mem fs.mem := by
  let c0 := clks[0]'(by omega); let c1 := clks[1]'(by omega)
  let cIn := (clks.drop 2).take 3; let cLp := clks.drop 5
  have hSp : clks = [c0] ++ [c1] ++ cIn ++ cLp := by
    calc clks = [c0] ++ clks.drop 1 := by
          have h := xyzz_drop_split1 clks 0 (by omega); simpa [c0] using h
      _ = [c0] ++ [c1] ++ clks.drop 2 := by rw [xyzz_drop_split1 clks 1 (by omega)]; simp [c1]
      _ = _ := by rw [xyzz_drop_cut clks 2 3]; simp [cIn, cLp]
  have hC := mainP0_certs
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, ⟨f1e, f1l⟩, ⟨f2e, f2l⟩, ⟨f3e, f3l⟩⟩
  change pc0 = 0#32 at hpc; change f0e = kWs at hf0; change f1e = dWs at hf1
  change f2e = [] at hf2; change f3e = [] at hf3; subst pc0 f0e f1e f2e f3e
  let fs0 : XyzzFastState :=
    ⟨0#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, ⟨kWs, f0l⟩, ⟨dWs, f1l⟩, ⟨[], f2l⟩, ⟨[], f3l⟩⟩
  have r0 :=
    xyzzRun_step1 0x0000 4 (.lui .x2 1#32) c0 fs0 rfl hC.1 (fun _ _ _ h => by cases h) trivial
  let f0s := execXyzzOp c0 (.lui .x2 1#32) 4 fs0
  have pc0s : f0s.pc = 4#32 := by change (0#32 + 4#32) &&& ~~~1#32 = 4#32; decide
  have r1 := xyzzRun_step1 0x0004 2 (.jal .x0 0x610#32) c1 f0s pc0s hC.2.1
    (fun _ _ _ h => by cases h) trivial
  have h1Eq : execXyzzOp c1 (.jal .x0 0x610#32) 2 f0s = { f0s with pc := 0x0614#32 } := by
    change { f0s with pc := (f0s.pc + 0x610#32) &&& ~~~1#32 } = _; rw [pc0s]; congr 1
  rw [h1Eq] at r1
  have rIn := xyzzRun_block_anyClks 0x0614 mainP0InitSteps cIn { f0s with pc := 0x0614#32 } rfl
    (by simp [cIn, mainP0InitSteps, hclks]) rfl hC.2.2.1 ⟨trivial, trivial, trivial, trivial⟩
  let f2 := execXyzzBlock0 mainP0InitSteps { f0s with pc := 0x0614#32 }
  have pc2 : f2.pc = 0x061c#32 :=
    execXyzzBlock0_pc mainP0InitSteps 0x0614 _ rfl (by decide) (by decide)
  have hObsIn : blockObs0 0x0614 mainP0InitSteps { f0s with pc := 0x0614#32 } =
      [mNs 0x0614#32, mNs 0x0618#32, mNs 0x061a#32] := rfl
  have x2_2 : f2.getR .x2 = 0x0eec#32 := by
    change ((1#32 <<< 12) + 0xfffffeec#32 : BitVec 32) = 0x0eec#32; decide
  have x10_2 : f2.getR .x10 = BitVec.ofNat 32 (4 * 955) := by
    change 0#32 + ((1#32 <<< 12) + 0xfffffeec#32) = BitVec.ofNat 32 (4 * 955); decide
  have x11_2 : f2.getR .x11 = 8#32 := rfl
  -- 8-iter k-ingress loop
  have hKLp : ∀ n : Nat, n ≤ 8 →
      ∀ {cs : List (BitVec 30)}, cs.length = 6 * n →
      ∃ fn : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => blockPcs 0x061c mainP0KBodySteps ++ [0x0626#32])
          ((List.range n).flatMap fun i =>
            [ mNs 0x061c#32, mSt 0x061e#32 (BitVec.ofNat 32 (4 * (955 + i)))
            , mNs 0x0620#32, mNs 0x0622#32, mNs 0x0624#32, mNs 0x0626#32 ]) f2 cs fn ∧
        fn.pc = (if n = 8 then 0x0628#32 else 0x061c#32) ∧
        fn.getR .x2 = 0x0eec#32 ∧ fn.getR .x10 = BitVec.ofNat 32 (4 * (955 + n)) ∧
        fn.getR .x11 = BitVec.ofNat 32 (8 - n) ∧
        fn.f0.entries = kWs.drop n ∧ fn.f1.entries = dWs ∧
        fn.f2.entries = [] ∧ fn.f3.entries = kWs.take n ∧
        memReadWords fn.mem 955 n = kWs.take n ∧
        MemPresOutside 955 (955 + n) fn.mem m0 := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨f2, XyzzRun.refl f2, by simpa using pc2, x2_2, x10_2, x11_2,
          (rfl : f2.f0.entries = kWs), (rfl : f2.f1.entries = dWs),
          (rfl : f2.f2.entries = []), (rfl : f2.f3.entries = []), rfl, fun _ _ => rfl⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (6 * i); let cb := (cs.drop (6 * i)).take 5
      let cbr := cs[6 * i + 5]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (6 * i) := (List.take_append_drop (6 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (6 * i + 5) := by rw [xyzz_drop_cut cs (6 * i) 5]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (6 * i + 5) (by omega),
                show cs.drop (6 * i + 5 + 1) = [] from List.drop_eq_nil_of_le (by omega),
                List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, f0i, f1i, f2i, f3i, hMi, hpri⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have hi8 : i ≠ 8 := by omega
      simp only [hi8, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (955 + i))).toNat = 4 * (955 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (955 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      have hLoEx : 0x0edc ≤ (BitVec.ofNat 32 (4 * (955 + i)) + 0#32).toNat := by
        rw [BitVec.add_zero, haN]; omega
      have eA : (BitVec.ofNat 32 (4 * (955 + i)) + 0#32).extractLsb' 2 10 =
          BitVec.ofNat 10 (955 + i) := by
        rw [hEx.2.2, Nat.zero_div, Nat.add_zero, show (BitVec.ofNat 32 (4 * (955 + i))).toNat / 4 =
          955 + i by rw [haN]; omega]
      have hDropEq : kWs.drop i = kWs[i]'(by omega) :: kWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hF3Len : (kWs.take i).length < bioFifoDepth := by
        rw [List.length_take, hkL]; unfold bioFifoDepth; omega
      rcases fi with ⟨pci_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
        q26, q27, mq, ⟨qf0e, qf0l⟩, ⟨qf1e, qf1l⟩, ⟨qf2e, qf2l⟩, ⟨qf3e, qf3l⟩⟩
      change pci_ = 0x061c#32 at pci; change q2 = 0x0eec#32 at x2i
      change q10 = BitVec.ofNat 32 (4 * (955 + i)) at x10i
      change q11 = BitVec.ofNat 32 (8 - i) at x11i
      change qf0e = kWs.drop i at f0i; change qf1e = dWs at f1i
      change qf2e = [] at f2i; change qf3e = kWs.take i at f3i
      rw [hDropEq] at f0i
      subst pci_ q2 q10 q11 qf0e qf1e qf2e qf3e
      let fi' : XyzzFastState :=
        ⟨0x061c#32, ⟨q1, 0x0eec#32, q3, q4, q5, q6, q7, q8, q9, BitVec.ofNat 32 (4 * (955 + i)),
          BitVec.ofNat 32 (8 - i), q12, q13, q14, q15⟩, q26, q27, mq,
          ⟨kWs[i]'(by omega) :: kWs.drop (i + 1), qf0l⟩, ⟨dWs, qf1l⟩, ⟨[], qf2l⟩, ⟨kWs.take i,
                      qf3l⟩⟩
      have rB := xyzzRun_block_anyClks 0x061c mainP0KBodySteps cb fi' rfl
        (by dsimp only [cb]; rw [List.length_take, List.length_drop,
            hL]; simp [mainP0KBodySteps]; omega)
        rfl hC.2.2.2.1
        ⟨rfl, ⟨hLoEx, hEx.1, hEx.2.1⟩, decide_eq_true hF3Len, trivial, trivial, trivial⟩
      let fb := execXyzzBlock0 mainP0KBodySteps fi'
      have pcb : fb.pc = 0x0626#32 :=
        execXyzzBlock0_pc mainP0KBodySteps 0x061c fi' rfl (by decide) (by decide)
      have hObsB : blockObs0 0x061c mainP0KBodySteps fi' =
          [ mNs 0x061c#32, mSt 0x061e#32 (BitVec.ofNat 32 (4 * (955 + i)))
          , mNs 0x0620#32, mNs 0x0622#32, mNs 0x0624#32 ] := by
        have hraw : blockObs0 0x061c mainP0KBodySteps fi' =
            [ mNs 0x061c#32, mSt 0x061e#32 (BitVec.ofNat 32 (4 * (955 + i)) + 0#32)
            , mNs 0x0620#32, mNs 0x0622#32, mNs 0x0624#32 ] := rfl
        rw [hraw, BitVec.add_zero]
      have x10b : fb.getR .x10 = BitVec.ofNat 32 (4 * (955 + (i + 1))) := mp_inc4 (by omega)
      have x11b : fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) := mp_dec1 (by omega) (by decide)
      have f3b : fb.f3.entries = kWs.take (i + 1) := by
        change (BioFifo.push ⟨kWs.take i, qf3l⟩ (kWs[i]'(by omega))).entries = _
        simp only [BioFifo.push, BioFifo.writable, hF3Len, decide_true, ↓reduceIte]
        rw [List.take_succ_eq_append_getElem (by omega)]
      have mb : fb.mem = fun a =>
        if a == BitVec.ofNat 10 (955 + i) then kWs[i]'(by omega) else mq a := by
        have hraw : fb.mem = fun a =>
            if a == (BitVec.ofNat 32 (4 * (955 + i)) + 0#32).extractLsb' 2 10
            then kWs[i]'(by omega) else mq a := rfl
        rw [hraw, eA]
      have rBr := xyzzRun_step1 0x0626 2 (.bne .x11 .x0 0xfffffff6#32) cbr fb pcb
        hC.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff6#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x0628#32 else 0x061c#32 } := by
        rw [mp_bne_loop_eq 0x061c#32 0x0628#32 pcb x11b (by omega) (by decide) (by decide)]
        simp only [show 8 - (i + 1) = 0 ↔ i + 1 = 8 by omega]
      rw [hBrEq] at rBr
      have hBrObs : fastOpObs 0x0626#32 (.bne .x11 .x0 0xfffffff6#32) fb = mNs 0x0626#32 := rfl
      rw [hObsB] at rB; rw [hBrObs] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x061c mainP0KBodySteps ++ [0x0626#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mNs 0x061c#32, mSt 0x061e#32 (BitVec.ofNat 32 (4 * (955 + j)))
            , mNs 0x0620#32, mNs 0x0622#32, mNs 0x0624#32, mNs 0x0626#32 ]) f2 cs
          { fb with pc := if i + 1 = 8 then 0x0628#32 else 0x061c#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc]; rfl)
          hSc.symm
      have hMemS : memReadWords fb.mem 955 (i + 1) = kWs.take (i + 1) := by
        rw [memReadWords_succ_last, List.take_succ_eq_append_getElem (by omega), mb]
        congr 1
        · rw [← hMi]
          exact memReadWords_congr_mp fun j hj => by
            have hne : BitVec.ofNat 10 (955 + j) ≠ BitVec.ofNat 10 (955 + i) := fun h => by
              have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
            simp [beq_false_of_ne hne]
        · simp
      refine ⟨{ fb with pc := if i + 1 = 8 then 0x0628#32 else 0x061c#32 }, hrun, rfl,
        (rfl : fb.getR .x2 = 0x0eec#32), x10b, x11b,
        (rfl : fb.f0.entries = kWs.drop (i + 1)), (rfl : fb.f1.entries = dWs),
        (rfl : fb.f2.entries = []), f3b, hMemS, fun a ha => ?_⟩
      change fb.mem a = m0 a
      have hne : a ≠ BitVec.ofNat 10 (955 + i) := fun h => by
        subst h; rw [BitVec.toNat_ofNat] at ha; omega
      rw [mb]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hpri a (by omega)
  obtain ⟨fEnd, rLp, pcEnd, x2End, _, _, f0End, f1End, f2End, f3End, hMEnd, hprEnd⟩ :=
    hKLp 8 (Nat.le_refl _) (cs := cLp) (by dsimp only [cLp]; rw [List.length_drop, hclks])
  simp only [↓reduceIte, List.drop_of_length_le (by omega : kWs.length ≤ 8),
    List.take_of_length_le (by omega : kWs.length ≤ 8)] at pcEnd f0End f3End hMEnd
  rw [hObsIn] at rIn
  have hfull : XyzzRun mainStage0Pcs mainStage0Obs fs0 clks fEnd :=
    xyzzRun_cast (((r0.trans r1).trans rIn).trans rLp)
      (by simp only [mainStage0Pcs, List.cons_append, List.nil_append])
      (by simp only [mainStage0Obs, fastOpObs, mNs, List.cons_append, List.nil_append])
      hSp.symm
  exact ⟨fEnd, hfull, pcEnd, x2End, f0End, f1End, f2End, f3End, hMEnd, hprEnd⟩

/-- **Exact Phase-0b (`0x0628..0x064a`, `102` steps) Contract:**
Streams 8 words `z` from `FIFO0` into `FIFO2`, cycles 8 words `d` from `FIFO1` through
`963..970` back into `FIFO1`, and captures `start_cycle = clk[100]` at `1015`. -/
theorem main_p0b_spec {fs : XyzzFastState} {zWs dWs kWs : List (BitVec 32)}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0628#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = zWs) (hf1 : fs.f1.entries = dWs)
    (hf2 : fs.f2.entries = []) (hf3 : fs.f3.entries = kWs)
    (hzL : zWs.length = 8) (hdL : dWs.length = 8) (hclks : clks.length = 102) :
    ∃ fs' : XyzzFastState,
      XyzzRun mainP0bPcs mainP0bObs fs clks fs' ∧
      fs'.pc = 0x064c#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧
      fs'.f0.entries = [] ∧ fs'.f1.entries = dWs ∧
      fs'.f2.entries = zWs ∧ fs'.f3.entries = kWs ∧
      fs'.mem 1015#10 = (0#2 : BitVec 2) ++ clks[100]'(by omega) ∧
      (∀ a : BitVec 10, (a.toNat < 963 ∨ 971 ≤ a.toNat) ∧ a ≠ 1015#10 → fs'.mem a = fs.mem a) := by
  let cZP := clks.take 2; let cZB := (clks.drop 2).take 56
  let cDP := (clks.drop 58).take 2; let cDB := (clks.drop 60).take 40; let cCk := clks.drop 100
  have hSp : clks = cZP ++ cZB ++ cDP ++ cDB ++ cCk := by
    calc clks = cZP ++ clks.drop 2 := (List.take_append_drop 2 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 2 56, xyzz_drop_cut clks 58 2, xyzz_drop_cut clks 60 40]
        simp [cZB, cDP, cDB, cCk]
  have hC := mainP0_certs; have hS := mp_slots
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, ⟨f1e, f1l⟩, ⟨f2e, f2l⟩, ⟨f3e, f3l⟩⟩
  change pc0 = 0x0628#32 at hpc; change r2 = 0x0eec#32 at hsp
  change f0e = zWs at hf0; change f1e = dWs at hf1; change f2e = [] at hf2; change f3e = kWs at hf3
  subst pc0 r2 f0e f1e f2e f3e
  let fs0 : XyzzFastState :=
    ⟨0x0628#32, ⟨r1, 0x0eec#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, ⟨zWs, f0l⟩, ⟨dWs, f1l⟩, ⟨[], f2l⟩, ⟨kWs, f3l⟩⟩
  -- 1. ZDPre + 8-iter ZD loop
  have rZP := xyzzRun_block_anyClks 0x0628 mainP0ZDPreSteps cZP fs0 rfl
    (by simp [cZP, mainP0ZDPreSteps, hclks]) rfl hC.2.2.2.2.2.1 ⟨trivial, trivial, trivial⟩
  let f1 := execXyzzBlock0 mainP0ZDPreSteps fs0
  have pc1 : f1.pc = 0x062c#32 :=
    execXyzzBlock0_pc mainP0ZDPreSteps 0x0628 fs0 rfl (by decide) (by decide)
  have hObsZP : blockObs0 0x0628 mainP0ZDPreSteps fs0 = [mNs 0x0628#32, mNs 0x062a#32] := rfl
  have hZDLp : ∀ n : Nat, n ≤ 8 →
      ∀ {cs : List (BitVec 30)}, cs.length = 7 * n →
      ∃ fn : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => blockPcs 0x062c mainP0ZDBodySteps ++ [0x0638#32])
          ((List.range n).flatMap fun i =>
            [ mNs 0x062c#32, mNs 0x062e#32, mNs 0x0630#32
            , mSt 0x0632#32 (BitVec.ofNat 32 (4 * (963 + i)))
            , mNs 0x0634#32, mNs 0x0636#32, mNs 0x0638#32 ]) f1 cs fn ∧
        fn.pc = (if n = 8 then 0x063a#32 else 0x062c#32) ∧
        fn.getR .x2 = 0x0eec#32 ∧ fn.getR .x10 = BitVec.ofNat 32 (4 * (963 + n)) ∧
        fn.getR .x11 = BitVec.ofNat 32 (8 - n) ∧
        fn.f0.entries = zWs.drop n ∧ fn.f1.entries = dWs.drop n ∧
        fn.f2.entries = zWs.take n ∧ fn.f3.entries = kWs ∧
        memReadWords fn.mem 963 n = dWs.take n ∧
        MemPresOutside 963 (963 + n) fn.mem m0 := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨f1, XyzzRun.refl f1, by simpa using pc1, (rfl : f1.getR .x2 = 0x0eec#32),
          hS.2.1, (rfl : f1.getR .x11 = 8#32), (rfl : f1.f0.entries = zWs),
          (rfl : f1.f1.entries = dWs), (rfl : f1.f2.entries = []), (rfl : f1.f3.entries = kWs),
          rfl, fun _ _ => rfl⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (7 * i); let cb := (cs.drop (7 * i)).take 6
      let cbr := cs[7 * i + 6]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (7 * i) := (List.take_append_drop (7 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (7 * i + 6) := by rw [xyzz_drop_cut cs (7 * i) 6]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (7 * i + 6) (by omega),
                show cs.drop (7 * i + 6 + 1) = [] from List.drop_eq_nil_of_le (by omega),
                List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, f0i, f1i, f2i, f3i, hMi, hpri⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have hi8 : i ≠ 8 := by omega
      simp only [hi8, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (963 + i))).toNat = 4 * (963 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (963 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      have hLoEx : 0x0edc ≤ (BitVec.ofNat 32 (4 * (963 + i)) + 0#32).toNat := by
        rw [BitVec.add_zero, haN]; omega
      have eA : (BitVec.ofNat 32 (4 * (963 + i)) + 0#32).extractLsb' 2 10 =
          BitVec.ofNat 10 (963 + i) := by
        rw [hEx.2.2, Nat.zero_div, Nat.add_zero, show (BitVec.ofNat 32 (4 * (963 + i))).toNat / 4 =
          963 + i by rw [haN]; omega]
      have hDropZ : zWs.drop i = zWs[i]'(by omega) :: zWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hDropD : dWs.drop i = dWs[i]'(by omega) :: dWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hF2Len : (zWs.take i).length < bioFifoDepth := by
        rw [List.length_take, hzL]; unfold bioFifoDepth; omega
      rcases fi with ⟨pci_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
        q26, q27, mq, ⟨qf0e, qf0l⟩, ⟨qf1e, qf1l⟩, ⟨qf2e, qf2l⟩, ⟨qf3e, qf3l⟩⟩
      change pci_ = 0x062c#32 at pci; change q2 = 0x0eec#32 at x2i
      change q10 = BitVec.ofNat 32 (4 * (963 + i)) at x10i
      change q11 = BitVec.ofNat 32 (8 - i) at x11i
      change qf0e = zWs.drop i at f0i; change qf1e = dWs.drop i at f1i
      change qf2e = zWs.take i at f2i; change qf3e = kWs at f3i
      rw [hDropZ] at f0i; rw [hDropD] at f1i
      subst pci_ q2 q10 q11 qf0e qf1e qf2e qf3e
      let fi' : XyzzFastState :=
        ⟨0x062c#32, ⟨q1, 0x0eec#32, q3, q4, q5, q6, q7, q8, q9, BitVec.ofNat 32 (4 * (963 + i)),
          BitVec.ofNat 32 (8 - i), q12, q13, q14, q15⟩, q26, q27, mq,
          ⟨zWs[i]'(by omega) :: zWs.drop (i + 1), qf0l⟩,
          ⟨dWs[i]'(by omega) :: dWs.drop (i + 1), qf1l⟩, ⟨zWs.take i, qf2l⟩, ⟨kWs, qf3l⟩⟩
      have rB := xyzzRun_block_anyClks 0x062c mainP0ZDBodySteps cb fi' rfl
        (by dsimp only [cb]; rw [List.length_take, List.length_drop,
            hL]; simp [mainP0ZDBodySteps]; omega)
        rfl hC.2.2.2.2.2.2.1
        ⟨rfl, decide_eq_true hF2Len, rfl, ⟨hLoEx, hEx.1, hEx.2.1⟩, trivial, trivial, trivial⟩
      let fb := execXyzzBlock0 mainP0ZDBodySteps fi'
      have pcb : fb.pc = 0x0638#32 :=
        execXyzzBlock0_pc mainP0ZDBodySteps 0x062c fi' rfl (by decide) (by decide)
      have hObsB : blockObs0 0x062c mainP0ZDBodySteps fi' =
          [ mNs 0x062c#32, mNs 0x062e#32, mNs 0x0630#32
          , mSt 0x0632#32 (BitVec.ofNat 32 (4 * (963 + i)))
          , mNs 0x0634#32, mNs 0x0636#32 ] := by
        have hraw : blockObs0 0x062c mainP0ZDBodySteps fi' =
            [ mNs 0x062c#32, mNs 0x062e#32, mNs 0x0630#32
            , mSt 0x0632#32 (BitVec.ofNat 32 (4 * (963 + i)) + 0#32)
            , mNs 0x0634#32, mNs 0x0636#32 ] := rfl
        rw [hraw, BitVec.add_zero]
      have x10b : fb.getR .x10 = BitVec.ofNat 32 (4 * (963 + (i + 1))) := mp_inc4 (by omega)
      have x11b : fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) := mp_dec1 (by omega) (by decide)
      have f2b : fb.f2.entries = zWs.take (i + 1) := by
        change (BioFifo.push ⟨zWs.take i, qf2l⟩ (zWs[i]'(by omega))).entries = _
        simp only [BioFifo.push, BioFifo.writable, hF2Len, decide_true, ↓reduceIte]
        rw [List.take_succ_eq_append_getElem (by omega)]
      have mb : fb.mem = fun a =>
        if a == BitVec.ofNat 10 (963 + i) then dWs[i]'(by omega) else mq a := by
        have hraw : fb.mem = fun a =>
            if a == (BitVec.ofNat 32 (4 * (963 + i)) + 0#32).extractLsb' 2 10
            then dWs[i]'(by omega) else mq a := rfl
        rw [hraw, eA]
      have rBr := xyzzRun_step1 0x0638 2 (.bne .x11 .x0 0xfffffff4#32) cbr fb pcb
        hC.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff4#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x063a#32 else 0x062c#32 } := by
        rw [mp_bne_loop_eq 0x062c#32 0x063a#32 pcb x11b (by omega) (by decide) (by decide)]
        simp only [show 8 - (i + 1) = 0 ↔ i + 1 = 8 by omega]
      rw [hBrEq] at rBr
      have hBrObs : fastOpObs 0x0638#32 (.bne .x11 .x0 0xfffffff4#32) fb = mNs 0x0638#32 := rfl
      rw [hObsB] at rB; rw [hBrObs] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x062c mainP0ZDBodySteps ++ [0x0638#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mNs 0x062c#32, mNs 0x062e#32, mNs 0x0630#32
            , mSt 0x0632#32 (BitVec.ofNat 32 (4 * (963 + j)))
            , mNs 0x0634#32, mNs 0x0636#32, mNs 0x0638#32 ]) f1 cs
          { fb with pc := if i + 1 = 8 then 0x063a#32 else 0x062c#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc]; rfl)
          hSc.symm
      have hMemS : memReadWords fb.mem 963 (i + 1) = dWs.take (i + 1) := by
        rw [memReadWords_succ_last, List.take_succ_eq_append_getElem (by omega), mb]
        congr 1
        · rw [← hMi]
          exact memReadWords_congr_mp fun j hj => by
            have hne : BitVec.ofNat 10 (963 + j) ≠ BitVec.ofNat 10 (963 + i) := fun h => by
              have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
            simp [beq_false_of_ne hne]
        · simp
      refine ⟨{ fb with pc := if i + 1 = 8 then 0x063a#32 else 0x062c#32 }, hrun, rfl,
        (rfl : fb.getR .x2 = 0x0eec#32), x10b, x11b,
        (rfl : fb.f0.entries = zWs.drop (i + 1)), (rfl : fb.f1.entries = dWs.drop (i + 1)),
        f2b, (rfl : fb.f3.entries = kWs), hMemS, fun a ha => ?_⟩
      change fb.mem a = m0 a
      have hne : a ≠ BitVec.ofNat 10 (963 + i) := fun h => by
        subst h; rw [BitVec.toNat_ofNat] at ha; omega
      rw [mb]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hpri a (by omega)
  obtain ⟨f2, rZB, pc2, x2_2, _, _, f0_2, f1_2, f2_2, f3_2, hD2, hpr2⟩ :=
    hZDLp 8 (Nat.le_refl _) (cs := cZB)
      (by dsimp only [cZB]; rw [List.length_take, List.length_drop, hclks]; decide)
  simp only [↓reduceIte, List.drop_of_length_le (by omega : zWs.length ≤ 8),
    List.drop_of_length_le (by omega : dWs.length ≤ 8),
    List.take_of_length_le (by omega : zWs.length ≤ 8),
    List.take_of_length_le (by omega : dWs.length ≤ 8)] at pc2 f0_2 f1_2 f2_2 hD2
  -- 2. DPre + 8-iter D-push loop
  have rDP := xyzzRun_block_anyClks 0x063a mainP0DPreSteps cDP f2 pc2
    (by dsimp only [cDP]; rw [List.length_take, List.length_drop, hclks]; simp [mainP0DPreSteps])
    rfl hC.2.2.2.2.2.2.2.2.1 ⟨trivial, trivial, trivial⟩
  let f3 := execXyzzBlock0 mainP0DPreSteps f2
  have pc3 : f3.pc = 0x063e#32 :=
    execXyzzBlock0_pc mainP0DPreSteps 0x063a f2 pc2 (by decide) (by decide)
  have hObsDP : blockObs0 0x063a mainP0DPreSteps f2 = [mNs 0x063a#32, mNs 0x063c#32] := rfl
  have hf3s : f3.getR .x2 = 0x0eec#32 ∧ f3.getR .x10 = BitVec.ofNat 32 (4 * 963) ∧
      f3.getR .x11 = 8#32 ∧ FifosEq f3 f2 ∧ f3.mem = f2.mem := by
    rcases f2 with ⟨_, ⟨_, r2_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    change r2_ = 0x0eec#32 at x2_2; subst r2_
    exact ⟨rfl, hS.2.1, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  rcases hf3s with ⟨x2_3, x10_3, x11_3, ff3, m3⟩
  have hElemD : ∀ (i : Nat) (hi : i < 8), f2.mem (BitVec.ofNat 10 (963 + i)) =
      dWs[i]'(by rw [hdL]; exact hi) := fun i hi => by
    have hGet := congrArg (fun l => l[i]?) hD2
    rw [mp_memReadWords_getElem hi, List.getElem?_eq_getElem (by rw [hdL]; exact hi)] at hGet
    exact Option.some.inj hGet
  have hDLp : ∀ n : Nat, n ≤ 8 →
      ∀ {cs : List (BitVec 30)}, cs.length = 5 * n →
      ∃ fn : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => blockPcs 0x063e mainP0DBodySteps ++ [0x0646#32])
          ((List.range n).flatMap fun i =>
            [ mLd 0x063e#32 (BitVec.ofNat 32 (4 * (963 + i)))
            , mNs 0x0640#32, mNs 0x0642#32, mNs 0x0644#32, mNs 0x0646#32 ]) f3 cs fn ∧
        fn.pc = (if n = 8 then 0x0648#32 else 0x063e#32) ∧
        fn.getR .x2 = 0x0eec#32 ∧ fn.getR .x10 = BitVec.ofNat 32 (4 * (963 + n)) ∧
        fn.getR .x11 = BitVec.ofNat 32 (8 - n) ∧
        fn.f0.entries = [] ∧ fn.f1.entries = dWs.take n ∧
        fn.f2.entries = zWs ∧ fn.f3.entries = kWs ∧ fn.mem = f2.mem := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨f3, XyzzRun.refl f3, by simpa using pc3, x2_3, x10_3, x11_3,
          by rw [ff3.1, f0_2], by rw [ff3.2.1, f1_2]; simp, by rw [ff3.2.2.1, f2_2],
          by rw [ff3.2.2.2, f3_2], m3⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (5 * i); let cb := (cs.drop (5 * i)).take 4
      let cbr := cs[5 * i + 4]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (5 * i) := (List.take_append_drop (5 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (5 * i + 4) := by rw [xyzz_drop_cut cs (5 * i) 4]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (5 * i + 4) (by omega),
                show cs.drop (5 * i + 4 + 1) = [] from List.drop_eq_nil_of_le (by omega),
                List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, f0i, f1i, f2i, f3i, mi⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have hi8 : i ≠ 8 := by omega
      simp only [hi8, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (963 + i))).toNat = 4 * (963 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (963 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      have eA : (BitVec.ofNat 32 (4 * (963 + i)) + 0#32).extractLsb' 2 10 =
          BitVec.ofNat 10 (963 + i) := by
        rw [hEx.2.2, Nat.zero_div, Nat.add_zero, show (BitVec.ofNat 32 (4 * (963 + i))).toNat / 4 =
          963 + i by rw [haN]; omega]
      have hF1Len : (dWs.take i).length < bioFifoDepth := by
        rw [List.length_take, hdL]; unfold bioFifoDepth; omega
      rcases fi with ⟨pci_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
        q26, q27, mq, ⟨qf0e, qf0l⟩, ⟨qf1e, qf1l⟩, ⟨qf2e, qf2l⟩, ⟨qf3e, qf3l⟩⟩
      change pci_ = 0x063e#32 at pci; change q2 = 0x0eec#32 at x2i
      change q10 = BitVec.ofNat 32 (4 * (963 + i)) at x10i
      change q11 = BitVec.ofNat 32 (8 - i) at x11i
      change qf0e = [] at f0i; change qf1e = dWs.take i at f1i
      change qf2e = zWs at f2i; change qf3e = kWs at f3i; change mq = f2.mem at mi
      subst pci_ q2 q10 q11 qf0e qf1e qf2e qf3e mq
      let fi' : XyzzFastState :=
        ⟨0x063e#32, ⟨q1, 0x0eec#32, q3, q4, q5, q6, q7, q8, q9, BitVec.ofNat 32 (4 * (963 + i)),
          BitVec.ofNat 32 (8 - i), q12, q13, q14, q15⟩, q26, q27, f2.mem,
          ⟨[], qf0l⟩, ⟨dWs.take i, qf1l⟩, ⟨zWs, qf2l⟩, ⟨kWs, qf3l⟩⟩
      have rB := xyzzRun_block_anyClks 0x063e mainP0DBodySteps cb fi' rfl
        (by dsimp only [cb]; rw [List.length_take, List.length_drop,
            hL]; simp [mainP0DBodySteps]; omega)
        rfl hC.2.2.2.2.2.2.2.2.2.1 ⟨⟨hEx.1, hEx.2.1⟩, decide_eq_true hF1Len, trivial, trivial,
          trivial⟩
      let fb := execXyzzBlock0 mainP0DBodySteps fi'
      have pcb : fb.pc = 0x0646#32 :=
        execXyzzBlock0_pc mainP0DBodySteps 0x063e fi' rfl (by decide) (by decide)
      have hObsB : blockObs0 0x063e mainP0DBodySteps fi' =
          [ mLd 0x063e#32 (BitVec.ofNat 32 (4 * (963 + i)))
          , mNs 0x0640#32, mNs 0x0642#32, mNs 0x0644#32 ] := by
        have hraw : blockObs0 0x063e mainP0DBodySteps fi' =
            [ mLd 0x063e#32 (BitVec.ofNat 32 (4 * (963 + i)) + 0#32)
            , mNs 0x0640#32, mNs 0x0642#32, mNs 0x0644#32 ] := rfl
        rw [hraw, BitVec.add_zero]
      have x10b : fb.getR .x10 = BitVec.ofNat 32 (4 * (963 + (i + 1))) := mp_inc4 (by omega)
      have x11b : fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) := mp_dec1 (by omega) (by decide)
      have f1b : fb.f1.entries = dWs.take (i + 1) := by
        change (BioFifo.push ⟨dWs.take i, qf1l⟩
          (f2.mem ((BitVec.ofNat 32 (4 * (963 + i)) + 0#32).extractLsb' 2 10))).entries = _
        rw [eA, hElemD i (by omega)]
        simp only [BioFifo.push, BioFifo.writable, hF1Len, decide_true, ↓reduceIte]
        rw [List.take_succ_eq_append_getElem (by omega)]
      have rBr := xyzzRun_step1 0x0646 2 (.bne .x11 .x0 0xfffffff8#32) cbr fb pcb
        hC.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff8#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x0648#32 else 0x063e#32 } := by
        rw [mp_bne_loop_eq 0x063e#32 0x0648#32 pcb x11b (by omega) (by decide) (by decide)]
        simp only [show 8 - (i + 1) = 0 ↔ i + 1 = 8 by omega]
      rw [hBrEq] at rBr
      have hBrObs : fastOpObs 0x0646#32 (.bne .x11 .x0 0xfffffff8#32) fb = mNs 0x0646#32 := rfl
      rw [hObsB] at rB; rw [hBrObs] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x063e mainP0DBodySteps ++ [0x0646#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mLd 0x063e#32 (BitVec.ofNat 32 (4 * (963 + j)))
            , mNs 0x0640#32, mNs 0x0642#32, mNs 0x0644#32, mNs 0x0646#32 ]) f3 cs
          { fb with pc := if i + 1 = 8 then 0x0648#32 else 0x063e#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc]; rfl)
          hSc.symm
      exact ⟨{ fb with pc := if i + 1 = 8 then 0x0648#32 else 0x063e#32 }, hrun, rfl,
        (rfl : fb.getR .x2 = 0x0eec#32), x10b, x11b, (rfl : fb.f0.entries = []), f1b,
        (rfl : fb.f2.entries = zWs), (rfl : fb.f3.entries = kWs), (rfl : fb.mem = f2.mem)⟩
  obtain ⟨f4, rDB, pc4, x2_4, _, _, f0_4, f1_4, f2_4, f3_4, m4⟩ :=
    hDLp 8 (Nat.le_refl _) (cs := cDB)
      (by dsimp only [cDB]; rw [List.length_take, List.length_drop, hclks]; decide)
  simp only [↓reduceIte, List.take_of_length_le (by omega : dWs.length ≤ 8)] at pc4 f1_4
  -- 3. Clock capture: readClk x13; swsp x13, 0xf0(x2)
  have hcCkEq : cCk = [clks[100]'(by omega), clks[101]'(by omega)] := by
    have h0 := xyzz_drop_split1 clks 100 (by omega)
    have h1 := xyzz_drop_split1 clks 101 (by omega)
    have h102 : clks.drop 102 = [] := List.drop_eq_nil_of_le (by omega)
    rw [show 101 + 1 = 102 from rfl, h102, List.append_nil] at h1
    simpa [cCk, h1] using h0
  rcases f4 with ⟨pc4_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq4, ⟨qf0e, qf0l⟩, ⟨qf1e, qf1l⟩, ⟨qf2e, qf2l⟩, ⟨qf3e, qf3l⟩⟩
  change pc4_ = 0x0648#32 at pc4; change q2 = 0x0eec#32 at x2_4; change mq4 = f2.mem at m4
  change qf0e = [] at f0_4; change qf1e = dWs at f1_4; change qf2e = zWs at f2_4
  change qf3e = kWs at f3_4; subst pc4_ q2 mq4 qf0e qf1e qf2e qf3e
  let f4' : XyzzFastState :=
    ⟨0x0648#32, ⟨q1, 0x0eec#32, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
      q26, q27, f2.mem, ⟨[], qf0l⟩, ⟨dWs, qf1l⟩, ⟨zWs, qf2l⟩, ⟨kWs, qf3l⟩⟩
  have rCk := xyzzRun_block 0x0648 mainP0ClkSteps cCk f4' rfl (by rw [hcCkEq]; rfl)
    hC.2.2.2.2.2.2.2.2.2.2.2 (by rw [hcCkEq]; exact ⟨trivial, ⟨hS.1.1, hS.1.2.1, hS.1.2.2.1⟩,
                                 trivial⟩)
  let f5 := execXyzzBlock cCk mainP0ClkSteps f4'
  have hObsCk : blockObs 0x0648 cCk mainP0ClkSteps f4' =
      [mNs 0x0648#32, mSt 0x064a#32 (0x0eec#32 + 0xf0#32)] := by rw [hcCkEq]; rfl
  have hf5 : f5.pc = 0x064c#32 ∧ f5.getR .x2 = 0x0eec#32 ∧ f5.f0.entries = [] ∧
      f5.f1.entries = dWs ∧ f5.f2.entries = zWs ∧ f5.f3.entries = kWs ∧
      f5.mem = fun a => if a == 1015#10 then (0#2 : BitVec 2) ++
        clks[100]'(by omega) else f2.mem a := by
    dsimp only [f5]; rw [hcCkEq]
    refine ⟨by simp only [execXyzzBlock, mainP0ClkSteps, execXyzzOp, f4']; decide,
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    have hraw : (execXyzzBlock [clks[100]'(by omega),
                                              clks[101]'(by omega)] mainP0ClkSteps f4').mem =
        fun a => if a == (0x0eec#32 + 0xf0#32).extractLsb' 2 10
        then (0#2 : BitVec 2) ++ clks[100]'(by omega) else f2.mem a := rfl
    rw [hraw, hS.1.2.2.2]
  rcases hf5 with ⟨pc5, x2_5, f0_5, f1_5, f2_5, f3_5, m5⟩
  rw [hObsZP] at rZP; rw [hObsDP] at rDP; rw [hObsCk] at rCk
  have hfull : XyzzRun mainP0bPcs mainP0bObs fs0 clks f5 :=
    xyzzRun_cast ((((rZP.trans rZB).trans rDP).trans rDB).trans rCk)
      (by simp only [mainP0bPcs, List.append_assoc])
      (by simp only [mainP0bObs, List.append_assoc, List.cons_append, List.nil_append])
      hSp.symm
  exact ⟨f5, hfull, pc5, x2_5, f0_5, f1_5, f2_5, f3_5, by rw [m5]; simp,
    fun a ⟨ha, hne⟩ =>
      by rw [m5]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hpr2 a ha⟩

private theorem main_p3_out_loop {fs : XyzzFastState} {base initCnt : Nat} {ws : List (BitVec 32)}
    {cyc : BitVec 32} {clks : List (BitVec 30)}
    (hbase : base + 8 ≤ 1024) (hcnt : 8 ≤ initCnt) (hcntLt : initCnt < 2 ^ 32)
    (hpc : fs.pc = 0x07a2#32) (hsp : fs.getR .x2 = 0x0f58#32)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * base))
    (hx11 : fs.getR .x11 = BitVec.ofNat 32 initCnt) (hx13 : fs.getR .x13 = cyc)
    (hf0 : fs.f0.entries = []) (hf1 : fs.f1.entries = [])
    (hf2 : fs.f2.entries = []) (hf3 : fs.f3.entries = [])
    (hMem : memReadWords fs.mem base 8 = ws) (hL : ws.length = 8)
    (hclks : clks.length = 40) :
    ∃ fn : XyzzFastState,
      XyzzRun ((List.range 8).flatMap fun _ => blockPcs 0x07a2 mainP3OutBodySteps ++ [0x07aa#32])
        ((List.range 8).flatMap fun i =>
          [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (base + i)))
          , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32, mNs 0x07aa#32 ]) fs clks fn ∧
      fn.pc = (if initCnt = 8 then 0x07ac#32 else 0x07a2#32) ∧
      fn.getR .x2 = 0x0f58#32 ∧ fn.getR .x10 = BitVec.ofNat 32 (4 * (base + 8)) ∧
      fn.getR .x11 = BitVec.ofNat 32 (initCnt - 8) ∧ fn.getR .x13 = cyc ∧
      fn.f0.entries = [] ∧ fn.f1.entries = [] ∧
      fn.f2.entries = ws ∧ fn.f3.entries = [] ∧ fn.mem = fs.mem := by
  have hC := mainP3_certs
  have hElem : ∀ (i : Nat) (hi : i < 8), fs.mem (BitVec.ofNat 10 (base + i)) =
      ws[i]'(by rw [hL]; exact hi) := fun i hi => by
    have hGet := congrArg (fun l => l[i]?) hMem
    rw [mp_memReadWords_getElem hi, List.getElem?_eq_getElem (by rw [hL]; exact hi)] at hGet
    exact Option.some.inj hGet
  have hLp : ∀ n : Nat, n ≤ 8 →
      ∀ {cs : List (BitVec 30)}, cs.length = 5 * n →
      ∃ fn : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => blockPcs 0x07a2 mainP3OutBodySteps ++ [0x07aa#32])
          ((List.range n).flatMap fun i =>
            [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (base + i)))
            , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32, mNs 0x07aa#32 ]) fs cs fn ∧
        fn.pc = (if n = initCnt then 0x07ac#32 else 0x07a2#32) ∧
        fn.getR .x2 = 0x0f58#32 ∧ fn.getR .x10 = BitVec.ofNat 32 (4 * (base + n)) ∧
        fn.getR .x11 = BitVec.ofNat 32 (initCnt - n) ∧ fn.getR .x13 = cyc ∧
        fn.f0.entries = [] ∧ fn.f1.entries = [] ∧
        fn.f2.entries = ws.take n ∧ fn.f3.entries = [] ∧ fn.mem = fs.mem := by
    intro n hn
    induction n with
    | zero =>
      intro cs hLc
      cases cs with
      | cons _ _ => simp at hLc
      | nil =>
        have h0ne : (0 : Nat) ≠ initCnt := by omega
        exact ⟨fs, XyzzRun.refl fs, by simp [h0ne, hpc], hsp, hx10, hx11, hx13, hf0, hf1,
          by rw [hf2]; simp, hf3, rfl⟩
    | succ i ih =>
      intro cs hLc
      let ca := cs.take (5 * i); let cb := (cs.drop (5 * i)).take 4
      let cbr := cs[5 * i + 4]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (5 * i) := (List.take_append_drop (5 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (5 * i + 4) := by rw [xyzz_drop_cut cs (5 * i) 4]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (5 * i + 4) (by omega),
                show cs.drop (5 * i + 4 + 1) = [] from List.drop_eq_nil_of_le (by omega),
                List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, x13i, f0i, f1i, f2i, f3i, mi⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hLc]; omega)
      have hine : i ≠ initCnt := by omega
      simp only [hine, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (base + i))).toNat = 4 * (base + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (base + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      have eA : (BitVec.ofNat 32 (4 * (base + i)) + 0#32).extractLsb' 2 10 =
          BitVec.ofNat 10 (base + i) := by
        rw [hEx.2.2, Nat.zero_div, Nat.add_zero, show (BitVec.ofNat 32 (4 * (base + i))).toNat / 4 =
          base + i by rw [haN]; omega]
      have hF2Len : (ws.take i).length < bioFifoDepth := by
        rw [List.length_take, hL]; unfold bioFifoDepth; omega
      rcases fi with ⟨pci_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
        q26, q27, mq, ⟨qf0e, qf0l⟩, ⟨qf1e, qf1l⟩, ⟨qf2e, qf2l⟩, ⟨qf3e, qf3l⟩⟩
      change pci_ = 0x07a2#32 at pci; change q2 = 0x0f58#32 at x2i
      change q10 = BitVec.ofNat 32 (4 * (base + i)) at x10i
      change q11 = BitVec.ofNat 32 (initCnt - i) at x11i; change q13 = cyc at x13i
      change qf0e = [] at f0i; change qf1e = [] at f1i
      change qf2e = ws.take i at f2i; change qf3e = [] at f3i; change mq = fs.mem at mi
      subst pci_ q2 q10 q11 q13 qf0e qf1e qf2e qf3e mq
      let fi' : XyzzFastState :=
        ⟨0x07a2#32, ⟨q1, 0x0f58#32, q3, q4, q5, q6, q7, q8, q9, BitVec.ofNat 32 (4 * (base + i)),
          BitVec.ofNat 32 (initCnt - i), q12, cyc, q14, q15⟩, q26, q27, fs.mem,
          ⟨[], qf0l⟩, ⟨[], qf1l⟩, ⟨ws.take i, qf2l⟩, ⟨[], qf3l⟩⟩
      have rB := xyzzRun_block_anyClks 0x07a2 mainP3OutBodySteps cb fi' rfl
        (by dsimp only [cb]; rw [List.length_take, List.length_drop,
            hLc]; simp [mainP3OutBodySteps]; omega)
        rfl hC.2.2.2.2.2.2.2.2.1 ⟨⟨hEx.1, hEx.2.1⟩, decide_eq_true hF2Len, trivial, trivial,
          trivial⟩
      let fb := execXyzzBlock0 mainP3OutBodySteps fi'
      have pcb : fb.pc = 0x07aa#32 :=
        execXyzzBlock0_pc mainP3OutBodySteps 0x07a2 fi' rfl (by decide) (by decide)
      have hObsB : blockObs0 0x07a2 mainP3OutBodySteps fi' =
          [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (base + i)))
          , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32 ] := by
        have hraw : blockObs0 0x07a2 mainP3OutBodySteps fi' =
            [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (base + i)) + 0#32)
            , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32 ] := rfl
        rw [hraw, BitVec.add_zero]
      have x10b : fb.getR .x10 = BitVec.ofNat 32 (4 * (base + (i + 1))) := mp_inc4 (by omega)
      have x11b : fb.getR .x11 = BitVec.ofNat 32 (initCnt - (i + 1)) := mp_dec1 (by omega) hcntLt
      have f2b : fb.f2.entries = ws.take (i + 1) := by
        change (BioFifo.push ⟨ws.take i, qf2l⟩
          (fs.mem ((BitVec.ofNat 32 (4 * (base + i)) + 0#32).extractLsb' 2 10))).entries = _
        rw [eA, hElem i (by omega)]
        simp only [BioFifo.push, BioFifo.writable, hF2Len, decide_true, ↓reduceIte]
        rw [List.take_succ_eq_append_getElem (by omega)]
      have rBr := xyzzRun_step1 0x07aa 2 (.bne .x11 .x0 0xfffffff8#32) cbr fb pcb
        hC.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff8#32) 2 fb =
          { fb with pc := if i + 1 = initCnt then 0x07ac#32 else 0x07a2#32 } := by
        rw [mp_bne_loop_eq 0x07a2#32 0x07ac#32 pcb x11b (by omega) (by decide) (by decide)]
        simp only [show initCnt - (i + 1) = 0 ↔ i + 1 = initCnt by omega]
      rw [hBrEq] at rBr
      have hBrObs : fastOpObs 0x07aa#32 (.bne .x11 .x0 0xfffffff8#32) fb = mNs 0x07aa#32 := rfl
      rw [hObsB] at rB; rw [hBrObs] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x07a2 mainP3OutBodySteps ++ [0x07aa#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (base + j)))
            , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32, mNs 0x07aa#32 ]) fs cs
          { fb with pc := if i + 1 = initCnt then 0x07ac#32 else 0x07a2#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc]; rfl)
          hSc.symm
      exact ⟨{ fb with pc := if i + 1 = initCnt then 0x07ac#32 else 0x07a2#32 }, hrun, rfl,
        (rfl : fb.getR .x2 = 0x0f58#32), x10b, x11b, (rfl : fb.getR .x13 = cyc),
        (rfl : fb.f0.entries = []), (rfl : fb.f1.entries = []), f2b,
        (rfl : fb.f3.entries = []), (rfl : fb.mem = fs.mem)⟩
  obtain ⟨fn, r, pc, x2, x10, x11, x13, f0, f1, f2, f3, fm⟩ := hLp 8 (Nat.le_refl _) (cs :=
    clks) hclks
  rw [List.take_of_length_le (by omega : ws.length ≤ 8)] at f2
  exact ⟨fn, r, by simpa [eq_comm] using pc, x2, x10, x11, x13, f0, f1, f2, f3, fm⟩

/-- **Exact Stage-2 (`0x07a2..0x07ae`, `42` steps before halt trap at `0x07b2`) Contract:**
Pushes the second 8 words `s[0..7]` (`1015..1022`) into `FIFO2`, pushes 30-bit cycle delta `x13`
into `FIFO3`, restores `sp = 0x1000#32`, and stops at halt-trap PC `0x07b2#32`. -/
theorem main_stage2_spec {fs : XyzzFastState} {sWs : List (BitVec 32)} {cyc : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x07a2#32) (hsp : fs.getR .x2 = 0x0f58#32)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * 1015))
    (hx11 : fs.getR .x11 = 8#32) (hx13 : fs.getR .x13 = cyc)
    (hf0 : fs.f0.entries = []) (hf1 : fs.f1.entries = [])
    (hf2 : fs.f2.entries = []) (hf3 : fs.f3.entries = [])
    (hsMem : memReadWords fs.mem 1015 8 = sWs) (hsL : sWs.length = 8)
    (hclks : clks.length = 42) :
    ∃ fs' : XyzzFastState,
      XyzzRun mainStage2Pcs mainStage2Obs fs clks fs' ∧
      fs'.pc = 0x07b2#32 ∧ fs'.getR .x2 = 0x1000#32 ∧
      fs'.f0.entries = [] ∧ fs'.f1.entries = [] ∧
      fs'.f2.entries = sWs ∧ fs'.f3.entries = [cyc] ∧
      fs'.mem = fs.mem := by
  let cLp := clks.take 40; let cEp := clks.drop 40
  have hSp : clks = cLp ++ cEp := (List.take_append_drop 40 clks).symm
  have hC := mainP3_certs; have hS := mp_slots
  obtain ⟨f1, rLp, pc1, x2_1, _, _, x13_1, f0_1, f1_1, f2_1, f3_1, m1⟩ :=
    main_p3_out_loop (base := 1015) (initCnt := 8) (clks := cLp) (by decide) (by decide)
      (by decide) hpc hsp hx10 hx11 hx13 hf0 hf1 hf2 hf3 hsMem hsL
      (by dsimp only [cLp]; rw [List.length_take, hclks]; decide)
  simp only [↓reduceIte] at pc1
  rcases f1 with ⟨pc1_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq1, ⟨qf0e, qf0l⟩, ⟨qf1e, qf1l⟩, ⟨qf2e, qf2l⟩, ⟨qf3e, qf3l⟩⟩
  change pc1_ = 0x07ac#32 at pc1; change q2 = 0x0f58#32 at x2_1; change q13 = cyc at x13_1
  change qf0e = [] at f0_1; change qf1e = [] at f1_1; change qf2e = sWs at f2_1
  change qf3e = [] at f3_1; change mq1 = fs.mem at m1
  subst pc1_ q2 q13 qf0e qf1e qf2e qf3e mq1
  let f1' : XyzzFastState :=
    ⟨0x07ac#32, ⟨q1, 0x0f58#32, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, cyc, q14, q15⟩,
      q26, q27, fs.mem, ⟨[], qf0l⟩, ⟨[], qf1l⟩, ⟨sWs, qf2l⟩, ⟨[], qf3l⟩⟩
  have rEp := xyzzRun_block_anyClks 0x07ac mainP3EpilSteps cEp f1' rfl
    (by dsimp only [cEp]; rw [List.length_drop, hclks]; simp [mainP3EpilSteps]) rfl
    hC.2.2.2.2.2.2.2.2.2.2 ⟨rfl, trivial, trivial⟩
  let f2 := execXyzzBlock0 mainP3EpilSteps f1'
  have pc2 : f2.pc = 0x07b2#32 :=
    execXyzzBlock0_pc mainP3EpilSteps 0x07ac f1' rfl (by decide) (by decide)
  have hObsEp : blockObs0 0x07ac mainP3EpilSteps f1' = [mNs 0x07ac#32, mNs 0x07ae#32] := rfl
  rw [hObsEp] at rEp
  exact ⟨f2, xyzzRun_cast (rLp.trans rEp) rfl rfl hSp.symm, pc2, hS.2.2.2.2,
    (rfl : f2.f0.entries = []), (rfl : f2.f1.entries = []), (rfl : f2.f2.entries = sWs),
    (rfl : f2.f3.entries = [cyc]), (rfl : f2.mem = fs.mem)⟩

private theorem main_p3a_pop_dz {fs : XyzzFastState} {dWs zWs : List (BitVec 32)}
    {startClk : BitVec 30} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0766#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = []) (hf1 : fs.f1.entries = dWs)
    (hf2 : fs.f2.entries = zWs) (hf3 : fs.f3.entries = [])
    (hdL : dWs.length = 8) (hzL : zWs.length = 8)
    (hClkMem : fs.mem 1015#10 = (0#2 : BitVec 2) ++ startClk)
    (hclks : clks.length = 61) :
    ∃ f2 : XyzzFastState,
      XyzzRun (blockPcs 0x0766 mainP3PreSteps ++
          (List.range 8).flatMap (fun _ => blockPcs 0x0772 mainP3DZBodySteps ++ [0x077e#32]))
        ([ mLd 0x0766#32 (0x0eec#32 + 0xf0#32), mNs 0x0768#32, mNs 0x076a#32
         , mNs 0x076e#32, mNs 0x0770#32 ] ++
          (List.range 8).flatMap (fun i =>
            [ mNs 0x0772#32, mSt 0x0774#32 (BitVec.ofNat 32 (4 * (982 + i)))
            , mNs 0x0776#32, mSt 0x0778#32 (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32)
            , mNs 0x077a#32, mNs 0x077c#32, mNs 0x077e#32 ])) fs clks f2 ∧
      f2.pc = 0x0780#32 ∧ f2.getR .x2 = 0x0f58#32 ∧
      f2.f0.entries = [] ∧ f2.f1.entries = [] ∧ f2.f2.entries = [] ∧
      f2.f3.entries = [(0#2 : BitVec 2) ++ startClk] ∧
      memReadWords f2.mem 982 8 = dWs ∧ memReadWords f2.mem 990 8 = zWs ∧
      MemPresOutside 982 998 f2.mem fs.mem := by
  let cPr := clks.take 5; let cDZ := clks.drop 5
  have hSp : clks = cPr ++ cDZ := (List.take_append_drop 5 clks).symm
  have hC := mainP3_certs; have hS := mp_slots
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, ⟨f1e, f1l⟩, ⟨f2e, f2l⟩, ⟨f3e, f3l⟩⟩
  change pc0 = 0x0766#32 at hpc; change r2 = 0x0eec#32 at hsp
  change f0e = [] at hf0; change f1e = dWs at hf1; change f2e = zWs at hf2; change f3e = [] at hf3
  subst pc0 r2 f0e f1e f2e f3e
  let fs0 : XyzzFastState :=
    ⟨0x0766#32, ⟨r1, 0x0eec#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, ⟨[], f0l⟩, ⟨dWs, f1l⟩, ⟨zWs, f2l⟩, ⟨[], f3l⟩⟩
  have rPr := xyzzRun_block_anyClks 0x0766 mainP3PreSteps cPr fs0 rfl
    (by simp [cPr, mainP3PreSteps, hclks]) rfl hC.1
    ⟨⟨hS.1.2.1, hS.1.2.2.1⟩, rfl, trivial, trivial, trivial, trivial⟩
  let f1 := execXyzzBlock0 mainP3PreSteps fs0
  have pc1 : f1.pc = 0x0772#32 :=
    execXyzzBlock0_pc mainP3PreSteps 0x0766 fs0 rfl (by decide) (by decide)
  have hObsPr : blockObs0 0x0766 mainP3PreSteps fs0 =
      [ mLd 0x0766#32 (0x0eec#32 + 0xf0#32), mNs 0x0768#32, mNs 0x076a#32
      , mNs 0x076e#32, mNs 0x0770#32 ] := rfl
  have x10_1 : f1.getR .x10 = BitVec.ofNat 32 (4 * 982) := by
    change 0#32 + (0x0eec#32 + 0x6c#32) = BitVec.ofNat 32 (4 * 982); decide
  have f3_1 : f1.f3.entries = [(0#2 : BitVec 2) ++ startClk] := by
    have hClk0 : m0 1015#10 = (0#2 : BitVec 2) ++ startClk := hClkMem
    change [m0 ((0x0eec#32 + 0xf0#32).extractLsb' 2 10)] = _
    rw [hS.1.2.2.2, hClk0]
  have hDZLp : ∀ n : Nat, n ≤ 8 →
      ∀ {cs : List (BitVec 30)}, cs.length = 7 * n →
      ∃ fn : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => blockPcs 0x0772 mainP3DZBodySteps ++ [0x077e#32])
          ((List.range n).flatMap fun i =>
            [ mNs 0x0772#32, mSt 0x0774#32 (BitVec.ofNat 32 (4 * (982 + i)))
            , mNs 0x0776#32, mSt 0x0778#32 (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32)
            , mNs 0x077a#32, mNs 0x077c#32, mNs 0x077e#32 ]) f1 cs fn ∧
        fn.pc = (if n = 8 then 0x0780#32 else 0x0772#32) ∧
        fn.getR .x2 = 0x0f58#32 ∧ fn.getR .x10 = BitVec.ofNat 32 (4 * (982 + n)) ∧
        fn.getR .x11 = BitVec.ofNat 32 (8 - n) ∧
        fn.f0.entries = [] ∧ fn.f1.entries = dWs.drop n ∧ fn.f2.entries = zWs.drop n ∧
        fn.f3.entries = [(0#2 : BitVec 2) ++ startClk] ∧
        memReadWords fn.mem 982 n = dWs.take n ∧ memReadWords fn.mem 990 n = zWs.take n ∧
        MemPresOutside 982 998 fn.mem m0 := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨f1, XyzzRun.refl f1, by simpa using pc1, hS.2.2.1, x10_1,
          (rfl : f1.getR .x11 = 8#32), (rfl : f1.f0.entries = []),
          (rfl : f1.f1.entries = dWs), (rfl : f1.f2.entries = zWs), f3_1, rfl, rfl,
          fun _ _ => rfl⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (7 * i); let cb := (cs.drop (7 * i)).take 6
      let cbr := cs[7 * i + 6]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (7 * i) := (List.take_append_drop (7 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (7 * i + 6) := by rw [xyzz_drop_cut cs (7 * i) 6]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (7 * i + 6) (by omega),
                show cs.drop (7 * i + 6 + 1) = [] from List.drop_eq_nil_of_le (by omega),
                List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, f0i, f1i, f2i, f3i, hDi, hZi, hpri⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have hi8 : i ≠ 8 := by omega
      simp only [hi8, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (982 + i))).toNat = 4 * (982 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx1 := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (982 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      have hEx2 := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (982 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0x20) (by decide) (by rw [haN]; omega)
      have hLo1 : 0x0edc ≤ (BitVec.ofNat 32 (4 * (982 + i)) + 0#32).toNat := by
        rw [BitVec.add_zero, haN]; omega
      have hLo2 : 0x0edc ≤ (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32).toNat := by
        simp only [BitVec.toNat_add, haN, BitVec.toNat_ofNat]; omega
      have eA1 : (BitVec.ofNat 32 (4 * (982 + i)) + 0#32).extractLsb' 2 10 =
          BitVec.ofNat 10 (982 + i) := by
        rw [hEx1.2.2, Nat.zero_div, Nat.add_zero, show (BitVec.ofNat 32 (4 * (982 + i))).toNat / 4 =
          982 + i by rw [haN]; omega]
      have eA2 : (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32).extractLsb' 2 10 =
          BitVec.ofNat 10 (990 + i) := by
        rw [hEx2.2.2, show (BitVec.ofNat 32 (4 * (982 + i))).toNat / 4 + 0x20 / 4 =
          990 + i by rw [haN]; omega]
      have hDropD : dWs.drop i = dWs[i]'(by omega) :: dWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hDropZ : zWs.drop i = zWs[i]'(by omega) :: zWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rcases fi with ⟨pci_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
        q26, q27, mq, ⟨qf0e, qf0l⟩, ⟨qf1e, qf1l⟩, ⟨qf2e, qf2l⟩, ⟨qf3e, qf3l⟩⟩
      change pci_ = 0x0772#32 at pci; change q2 = 0x0f58#32 at x2i
      change q10 = BitVec.ofNat 32 (4 * (982 + i)) at x10i
      change q11 = BitVec.ofNat 32 (8 - i) at x11i
      change qf0e = [] at f0i; change qf1e = dWs.drop i at f1i
      change qf2e = zWs.drop i at f2i; change qf3e = [(0#2 : BitVec 2) ++ startClk] at f3i
      rw [hDropD] at f1i; rw [hDropZ] at f2i
      subst pci_ q2 q10 q11 qf0e qf1e qf2e qf3e
      let fi' : XyzzFastState :=
        ⟨0x0772#32, ⟨q1, 0x0f58#32, q3, q4, q5, q6, q7, q8, q9, BitVec.ofNat 32 (4 * (982 + i)),
          BitVec.ofNat 32 (8 - i), q12, q13, q14, q15⟩, q26, q27, mq,
          ⟨[], qf0l⟩, ⟨dWs[i]'(by omega) :: dWs.drop (i + 1), qf1l⟩,
          ⟨zWs[i]'(by omega) :: zWs.drop (i + 1), qf2l⟩, ⟨[(0#2 : BitVec 2) ++ startClk], qf3l⟩⟩
      have rB := xyzzRun_block_anyClks 0x0772 mainP3DZBodySteps cb fi' rfl
        (by dsimp only [cb]; rw [List.length_take, List.length_drop,
            hL]; simp [mainP3DZBodySteps]; omega)
        rfl hC.2.1 ⟨rfl, ⟨hLo1, hEx1.1, hEx1.2.1⟩, rfl, ⟨hLo2, hEx2.1, hEx2.2.1⟩,
          trivial, trivial, trivial⟩
      let fb := execXyzzBlock0 mainP3DZBodySteps fi'
      have pcb : fb.pc = 0x077e#32 :=
        execXyzzBlock0_pc mainP3DZBodySteps 0x0772 fi' rfl (by decide) (by decide)
      have hObsB : blockObs0 0x0772 mainP3DZBodySteps fi' =
          [ mNs 0x0772#32, mSt 0x0774#32 (BitVec.ofNat 32 (4 * (982 + i)))
          , mNs 0x0776#32, mSt 0x0778#32 (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32)
          , mNs 0x077a#32, mNs 0x077c#32 ] := by
        have hraw : blockObs0 0x0772 mainP3DZBodySteps fi' =
            [ mNs 0x0772#32, mSt 0x0774#32 (BitVec.ofNat 32 (4 * (982 + i)) + 0#32)
            , mNs 0x0776#32, mSt 0x0778#32 (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32)
            , mNs 0x077a#32, mNs 0x077c#32 ] := rfl
        rw [hraw, BitVec.add_zero]
      have x10b : fb.getR .x10 = BitVec.ofNat 32 (4 * (982 + (i + 1))) := mp_inc4 (by omega)
      have x11b : fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) := mp_dec1 (by omega) (by decide)
      have mb : fb.mem = fun a => if a == BitVec.ofNat 10 (990 + i) then zWs[i]'(by omega) else
          if a == BitVec.ofNat 10 (982 + i) then dWs[i]'(by omega) else mq a := by
        have hraw : fb.mem = fun a =>
            if a == (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32).extractLsb' 2 10
            then zWs[i]'(by omega)
            else if a == (BitVec.ofNat 32 (4 * (982 + i)) + 0#32).extractLsb' 2 10
            then dWs[i]'(by omega) else mq a := rfl
        rw [hraw, eA1, eA2]
      have rBr := xyzzRun_step1 0x077e 2 (.bne .x11 .x0 0xfffffff4#32) cbr fb pcb
        hC.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff4#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x0780#32 else 0x0772#32 } := by
        rw [mp_bne_loop_eq 0x0772#32 0x0780#32 pcb x11b (by omega) (by decide) (by decide)]
        simp only [show 8 - (i + 1) = 0 ↔ i + 1 = 8 by omega]
      rw [hBrEq] at rBr
      have hBrObs : fastOpObs 0x077e#32 (.bne .x11 .x0 0xfffffff4#32) fb = mNs 0x077e#32 := rfl
      rw [hObsB] at rB; rw [hBrObs] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x0772 mainP3DZBodySteps ++ [0x077e#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mNs 0x0772#32, mSt 0x0774#32 (BitVec.ofNat 32 (4 * (982 + j)))
            , mNs 0x0776#32, mSt 0x0778#32 (BitVec.ofNat 32 (4 * (982 + j)) + 0x20#32)
            , mNs 0x077a#32, mNs 0x077c#32, mNs 0x077e#32 ]) f1 cs
          { fb with pc := if i + 1 = 8 then 0x0780#32 else 0x0772#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc]; rfl)
          hSc.symm
      have hDM : memReadWords fb.mem 982 (i + 1) = dWs.take (i + 1) := by
        rw [memReadWords_succ_last, List.take_succ_eq_append_getElem (by omega), mb]
        refine congr (congrArg List.append ?_) (congrArg (fun x => [x]) ?_)
        · rw [← hDi]
          exact memReadWords_congr_mp fun j hj => by
            have h1 : BitVec.ofNat 10 (982 + j) ≠ BitVec.ofNat 10 (990 + i) := fun h => by
              have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
            have h2 : BitVec.ofNat 10 (982 + j) ≠ BitVec.ofNat 10 (982 + i) := fun h => by
              have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
            simp [beq_false_of_ne h1, beq_false_of_ne h2]
        · have hne : BitVec.ofNat 10 (982 + i) ≠ BitVec.ofNat 10 (990 + i) := fun h => by
            have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [beq_false_of_ne hne]
      have hZM : memReadWords fb.mem 990 (i + 1) = zWs.take (i + 1) := by
        rw [memReadWords_succ_last, List.take_succ_eq_append_getElem (by omega), mb]
        refine congr (congrArg List.append ?_) (congrArg (fun x => [x]) ?_)
        · rw [← hZi]
          exact memReadWords_congr_mp fun j hj => by
            have h1 : BitVec.ofNat 10 (990 + j) ≠ BitVec.ofNat 10 (990 + i) := fun h => by
              have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
            have h2 : BitVec.ofNat 10 (990 + j) ≠ BitVec.ofNat 10 (982 + i) := fun h => by
              have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
            simp [beq_false_of_ne h1, beq_false_of_ne h2]
        · simp
      refine ⟨{ fb with pc := if i + 1 = 8 then 0x0780#32 else 0x0772#32 }, hrun, rfl,
        (rfl : fb.getR .x2 = 0x0f58#32), x10b, x11b, (rfl : fb.f0.entries = []),
        (rfl : fb.f1.entries = dWs.drop (i + 1)), (rfl : fb.f2.entries = zWs.drop (i + 1)),
        (rfl : fb.f3.entries = [(0#2 : BitVec 2) ++ startClk]), hDM, hZM, fun a ha => ?_⟩
      change fb.mem a = m0 a
      have h1 : a ≠ BitVec.ofNat 10 (990 + i) := fun h => by
        subst h
        rw [BitVec.toNat_ofNat] at ha
        omega
      have h2 : a ≠ BitVec.ofNat 10 (982 + i) := fun h => by
        subst h
        rw [BitVec.toNat_ofNat] at ha
        omega
      rw [mb]; simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
      exact hpri a ha
  obtain ⟨f2, rDZ, pc2, x2_2, _, _, f0_2, f1_2, f2_2, f3_2, hD2, hZ2, hpr2⟩ :=
    hDZLp 8 (Nat.le_refl _) (cs := cDZ) (by dsimp only [cDZ]; rw [List.length_drop, hclks])
  simp only [↓reduceIte, List.drop_of_length_le (by omega : dWs.length ≤ 8),
    List.drop_of_length_le (by omega : zWs.length ≤ 8),
    List.take_of_length_le (by omega : dWs.length ≤ 8),
    List.take_of_length_le (by omega : zWs.length ≤ 8)] at pc2 f1_2 f2_2 hD2 hZ2
  rw [hObsPr] at rPr
  exact ⟨f2, xyzzRun_cast (rPr.trans rDZ) rfl rfl hSp.symm,
    pc2, x2_2, f0_2, f1_2, f2_2, f3_2, hD2, hZ2, hpr2⟩

private theorem main_p3a_mac {fs : XyzzFastState} {k : Nat} {dWs zWs : List (BitVec 32)}
    {startClk : BitVec 30} {d600 f600 g600 : Int} {mat600 : DivstepMat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0766#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = []) (hf1 : fs.f1.entries = dWs)
    (hf2 : fs.f2.entries = zWs) (hf3 : fs.f3.entries = [])
    (hro : FsRodataLoaded fs.mem)
    (hdL : dWs.length = 8) (hzL : zWs.length = 8)
    (hk1 : 1 ≤ k) (hkLt : k < n256) (hdLt : xyzzWordsVal dWs < n256)
    (h600 : divstep2Iter 600 1 (n256 : Int) (k : Int) = (d600, f600, g600, mat600))
    (hkInvMem : xyzzWordsVal (memReadWords fs.mem 998 8) =
      ((f600 * mat600.v * (constE0NR2 : Int)).emod (n256 : Int)).toNat)
    (hrMem : xyzzWordsVal (memReadWords fs.mem 1007 8) = xyzzExpectedRNat k)
    (hClkMem : fs.mem 1015#10 = (0#2 : BitVec 2) ++ startClk)
    (hclks : clks.length = 5774) :
    ∃ fM2 : XyzzFastState,
      XyzzRun (blockPcs 0x0766 mainP3PreSteps ++
          (List.range 8).flatMap (fun _ => blockPcs 0x0772 mainP3DZBodySteps ++ [0x077e#32]) ++
          blockPcs 0x0780 mainP3Mac1Steps ++ [0x0788#32] ++ feMacModNPcs true ++
          blockPcs 0x078a mainP3Mac2Steps ++ [0x0792#32] ++ feMacModNPcs false)
        ([ mLd 0x0766#32 (0x0eec#32 + 0xf0#32), mNs 0x0768#32, mNs 0x076a#32
         , mNs 0x076e#32, mNs 0x0770#32 ] ++
          (List.range 8).flatMap (fun i =>
            [ mNs 0x0772#32, mSt 0x0774#32 (BitVec.ofNat 32 (4 * (982 + i)))
            , mNs 0x0776#32, mSt 0x0778#32 (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32)
            , mNs 0x077a#32, mNs 0x077c#32, mNs 0x077e#32 ]) ++
          [mNs 0x0780#32, mNs 0x0782#32, mNs 0x0784#32, mNs 0x0786#32, mNs 0x0788#32] ++
          feMacModNObs 0x0f58#32 (0x0f58#32 + 0x20#32) (0x0f58#32 + 0x64#32) 0x0f58#32
            (0x0f58#32 + 0x20#32) true ++
          [mNs 0x078a#32, mNs 0x078c#32, mNs 0x078e#32, mNs 0x0790#32, mNs 0x0792#32] ++
          feMacModNObs 0x0f58#32 (0x0f58#32 + 0x84#32) (0x0f58#32 + 0x40#32)
            (0x0f58#32 + 0x20#32) 0#32 false) fs clks fM2 ∧
      fM2.pc = 0x0794#32 ∧ fM2.getR .x2 = 0x0f58#32 ∧
      fM2.f0.entries = [] ∧ fM2.f1.entries = [] ∧ fM2.f2.entries = [] ∧
      fM2.f3.entries = [(0#2 : BitVec 2) ++ startClk] ∧
      memReadWords fM2.mem 1007 8 = xyzzNatToWords32 8 (xyzzExpectedRNat k) ∧
      memReadWords fM2.mem 1015 8 =
        xyzzNatToWords32 8 (xyzzExpectedSNat k (xyzzWordsVal zWs) (xyzzWordsVal dWs)) := by
  let cPop := clks.take 61
  let cM1p := (clks.drop 61).take 4; let cJM1 := clks[65]'(by omega)
  let cM1 := (clks.drop 66).take 2860
  let cM2p := (clks.drop 2926).take 4; let cJM2 := clks[2930]'(by omega)
  let cM2 := clks.drop 2931
  have hSp : clks = cPop ++ cM1p ++ [cJM1] ++ cM1 ++ cM2p ++ [cJM2] ++ cM2 := by
    calc clks = cPop ++ clks.drop 61 := (List.take_append_drop 61 clks).symm
      _ = cPop ++ cM1p ++ clks.drop 65 := by rw [xyzz_drop_cut clks 61 4]; simp [cM1p]
      _ = cPop ++ cM1p ++ [cJM1] ++ clks.drop 66 := by
          rw [xyzz_drop_split1 clks 65 (by omega)]; simp [cJM1]
      _ = cPop ++ cM1p ++ [cJM1] ++ cM1 ++ clks.drop 2926 := by
          rw [xyzz_drop_cut clks 66 2860]; simp [cM1]
      _ = cPop ++ cM1p ++ [cJM1] ++ cM1 ++ cM2p ++ clks.drop 2930 := by
          rw [xyzz_drop_cut clks 2926 4]; simp [cM2p]
      _ = _ := by rw [xyzz_drop_split1 clks 2930 (by omega)]; simp [cJM2, cM2]
  have hC := mainP3_certs
  obtain ⟨f2, rPop, pc2, x2_2, f0_2, f1_2, f2_2, f3_2, hD2, hZ2, hpr2⟩ :=
    main_p3a_pop_dz (clks := cPop) hpc hsp hf0 hf1 hf2 hf3 hdL hzL hClkMem
      (by dsimp only [cPop]; rw [List.length_take, hclks]; decide)
  -- 3. fe_mac_mod_n #1: t = (z + r * d) * R_n^-1 mod n256 at 990..997
  have rM1p := xyzzRun_block_anyClks 0x0780 mainP3Mac1Steps cM1p f2 pc2
    (by dsimp only [cM1p]; rw [List.length_take, List.length_drop, hclks]; simp [mainP3Mac1Steps])
    rfl hC.2.2.2.1 ⟨trivial, trivial, trivial, trivial, trivial⟩
  let fM1p := execXyzzBlock0 mainP3Mac1Steps f2
  have pcM1p : fM1p.pc = 0x0788#32 :=
    execXyzzBlock0_pc mainP3Mac1Steps 0x0780 f2 pc2 (by decide) (by decide)
  have hObsM1p : blockObs0 0x0780 mainP3Mac1Steps f2 =
      [mNs 0x0780#32, mNs 0x0782#32, mNs 0x0784#32, mNs 0x0786#32] := rfl
  have hfM1p : fM1p.getR .x2 = 0x0f58#32 ∧ fM1p.getR .x10 = 0x0f58#32 + 0x20#32 ∧
      fM1p.getR .x11 = 0x0f58#32 + 0x64#32 ∧ fM1p.getR .x12 = 0x0f58#32 ∧
      fM1p.getR .x13 = 0x0f58#32 + 0x20#32 ∧ FifosEq fM1p f2 ∧ fM1p.mem = f2.mem := by
    rcases f2 with ⟨_, ⟨_, r2_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    change r2_ = 0x0f58#32 at x2_2; subst r2_
    exact ⟨rfl, rfl, rfl, BitVec.zero_add 0x0f58#32, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨fJM1, rJM1, pcJM1, x1_JM1, x2_JM1, x10_JM1, x11_JM1, x12_JM1, x13_JM1, ffJM1, mJM1⟩ :=
    mp_jal_x1 (fs := fM1p) (pc := 0x0788) (tgt := 0x09ec#32) (ret := 0x078a#32) (clk := cJM1)
      pcM1p hC.2.2.2.2.1 (by decide) (by decide)
  have mJM1' : fJM1.mem = f2.mem := mJM1.trans hfM1p.2.2.2.2.2.2
  have ffJM1' : FifosEq fJM1 f2 :=
    ⟨ffJM1.1.trans hfM1p.2.2.2.2.2.1.1, ffJM1.2.1.trans hfM1p.2.2.2.2.2.1.2.1,
     ffJM1.2.2.1.trans hfM1p.2.2.2.2.2.1.2.2.1, ffJM1.2.2.2.trans hfM1p.2.2.2.2.2.1.2.2.2⟩
  have hRo2 : FsRodataLoaded f2.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hpr2 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]; exact hro i hi
  have hR2 : memReadWords f2.mem 1007 8 = memReadWords fs.mem 1007 8 :=
    memReadWords_congr_mp fun j hj => hpr2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))
  obtain ⟨fM1, rM1, pcM1, _, x2M1, hTM1Lt, hTM1Mod, hf0M1, f123M1, hprM1⟩ :=
    xyzz_fe_mac_mod_n_spec (fs := fJM1) (useC := true) (clks := cM1) pcJM1
      (x2_JM1.trans hfM1p.1) x1_JM1 (x10_JM1.trans hfM1p.2.1) (x11_JM1.trans hfM1p.2.2.1)
      (x12_JM1.trans hfM1p.2.2.2.1) (x13_JM1.trans hfM1p.2.2.2.2.1)
      (by decide) (by rw [ffJM1'.1]; exact f0_2)
      (fsReadWords_rodata_slice (mJM1' ▸ hRo2) 8 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun _ => ⟨by decide, by decide, by decide⟩)
      (by rw [show (0x0f58#32 + 0x64#32 : BitVec 32).toNat / 4 = 1007 by decide, mJM1', hR2, hrMem]
          exact Nat.mod_lt _ n256_pos)
      (by rw [show (0x0f58#32 : BitVec 32).toNat / 4 = 982 by decide, mJM1', hD2]; exact hdLt)
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cM1]; rw [List.length_take, List.length_drop, hclks]; decide)
  -- 4. fe_mac_mod_n #2: s = kInvR2 * t * R_n^-1 mod n256 at 1015..1022
  have rM2p := xyzzRun_block_anyClks 0x078a mainP3Mac2Steps cM2p fM1 pcM1
    (by dsimp only [cM2p]; rw [List.length_take, List.length_drop, hclks]; simp [mainP3Mac2Steps])
    rfl hC.2.2.2.2.2.1 ⟨trivial, trivial, trivial, trivial, trivial⟩
  let fM2p := execXyzzBlock0 mainP3Mac2Steps fM1
  have pcM2p : fM2p.pc = 0x0792#32 :=
    execXyzzBlock0_pc mainP3Mac2Steps 0x078a fM1 pcM1 (by decide) (by decide)
  have hObsM2p : blockObs0 0x078a mainP3Mac2Steps fM1 =
      [mNs 0x078a#32, mNs 0x078c#32, mNs 0x078e#32, mNs 0x0790#32] := rfl
  have hfM2p : fM2p.getR .x2 = 0x0f58#32 ∧ fM2p.getR .x10 = 0x0f58#32 + 0x84#32 ∧
      fM2p.getR .x11 = 0x0f58#32 + 0x40#32 ∧ fM2p.getR .x12 = 0x0f58#32 + 0x20#32 ∧
      fM2p.getR .x13 = 0#32 ∧ FifosEq fM2p fM1 ∧ fM2p.mem = fM1.mem := by
    rcases fM1 with ⟨_, ⟨_, r2_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    change r2_ = 0x0f58#32 at x2M1; subst r2_
    exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨fJM2, rJM2, pcJM2, x1_JM2, x2_JM2, x10_JM2, x11_JM2, x12_JM2, x13_JM2, ffJM2, mJM2⟩ :=
    mp_jal_x1 (fs := fM2p) (pc := 0x0792) (tgt := 0x09ec#32) (ret := 0x0794#32) (clk := cJM2)
      pcM2p hC.2.2.2.2.2.2.1 (by decide) (by decide)
  have mJM2' : fJM2.mem = fM1.mem := mJM2.trans hfM2p.2.2.2.2.2.2
  have ffJM2' : FifosEq fJM2 fM1 :=
    ⟨ffJM2.1.trans hfM2p.2.2.2.2.2.1.1, ffJM2.2.1.trans hfM2p.2.2.2.2.2.1.2.1,
     ffJM2.2.2.1.trans hfM2p.2.2.2.2.2.1.2.2.1, ffJM2.2.2.2.trans hfM2p.2.2.2.2.2.1.2.2.2⟩
  have hRoM1 : FsRodataLoaded fM1.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hprM1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))
          (Or.inl (by
            rw [BitVec.toNat_ofNat,
              show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide]; omega)), mJM1']
    exact hRo2 i hi
  have hkInvM1 : memReadWords fM1.mem 998 8 = memReadWords fs.mem 998 8 :=
    memReadWords_congr_mp fun j hj => by
      rw [hprM1 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))
            (Or.inr (by
              rw [BitVec.toNat_ofNat,
                show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide]; omega)), mJM1',
        hpr2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))]
  have hkInvLt : ((f600 * mat600.v * (constE0NR2 : Int)).emod (n256 : Int)).toNat < n256 := by
    have hPosI : (0 : Int) < (n256 : Int) := by exact_mod_cast n256_pos
    have hNeI : (n256 : Int) ≠ 0 := by omega
    have hlt := Int.emod_lt_of_pos (f600 * mat600.v * (constE0NR2 : Int)) hPosI
    have hnn := Int.emod_nonneg (f600 * mat600.v * (constE0NR2 : Int)) hNeI
    exact Int.ofNat_lt.mp (by
      rw [show Int.emod _ _ = _ % _ from rfl, Int.toNat_of_nonneg hnn]; exact hlt)
  obtain ⟨fM2, rM2, pcM2, _, x2M2, hSM2Lt, hSM2Mod, hf0M2, f123M2, hprM2⟩ :=
    xyzz_fe_mac_mod_n_spec (fs := fJM2) (useC := false) (clks := cM2) pcJM2
      (x2_JM2.trans hfM2p.1) x1_JM2 (x10_JM2.trans hfM2p.2.1) (x11_JM2.trans hfM2p.2.2.1)
      (x12_JM2.trans hfM2p.2.2.2.1) (x13_JM2.trans hfM2p.2.2.2.2.1)
      rfl (by rw [ffJM2'.1]; exact hf0M1)
      (fsReadWords_rodata_slice (mJM2' ▸ hRoM1) 8 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun h => by cases h)
      (by rw [show (0x0f58#32 + 0x40#32 : BitVec 32).toNat / 4 = 998 by decide, mJM2', hkInvM1,
            hkInvMem]; exact hkInvLt)
      (by rw [show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide, mJM2']
          simpa [show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide] using hTM1Lt)
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cM2]; rw [List.length_drop, hclks]; decide)
  -- Connect s to safegcd_600_ecdsa_s_1core!
  have hsEq : xyzzWordsVal (memReadWords fM2.mem 1015 8) =
      xyzzExpectedSNat k (xyzzWordsVal zWs) (xyzzWordsVal dWs) := by
    let kInvR2 := ((f600 * mat600.v * (constE0NR2 : Int)).emod (n256 : Int)).toNat
    let t := xyzzWordsVal (memReadWords fM1.mem 990 8)
    let s := xyzzWordsVal (memReadWords fM2.mem 1015 8)
    have htLt : t < n256 := by
      simpa [t, show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide] using hTM1Lt
    have hsLt : s < n256 := by
      simpa [s, show (0x0f58#32 + 0x84#32 : BitVec 32).toNat / 4 = 1015 by decide] using hSM2Lt
    have htEq : t = ((xyzzWordsVal zWs + xyzzExpectedRNat k * xyzzWordsVal dWs) *
      n256RInv) % n256 := by
      have hm1 : (2 ^ 256 * t) % n256 =
          (xyzzWordsVal zWs + xyzzExpectedRNat k * xyzzWordsVal dWs) % n256 := by
        simpa [t, show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide,
          show (0x0f58#32 + 0x64#32 : BitVec 32).toNat / 4 = 1007 by decide,
          show (0x0f58#32 : BitVec 32).toNat / 4 = 982 by decide, mJM1', hZ2, hR2, hrMem, hD2]
          using hTM1Mod
      have h1 : (n256RInv * (2 ^ 256 * t)) % n256 =
          ((xyzzWordsVal zWs + xyzzExpectedRNat k * xyzzWordsVal dWs) * n256RInv) % n256 := by
        rw [Nat.mul_mod, hm1, ← Nat.mul_mod, Nat.mul_comm]
      have h2 : (n256RInv * (2 ^ 256 * t)) % n256 = t := by
        rw [← Nat.mul_assoc, Nat.mul_comm n256RInv (2 ^ 256), Nat.mul_mod, n256R_mul_RInv_mod,
          Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt htLt]
      exact h2.symm.trans h1
    have hsEqOrd : s = ordMontMul kInvR2 t := by
      have hm2 : (2 ^ 256 * s) % n256 = (kInvR2 * t) % n256 := by
        simpa [s, t, kInvR2, show (0x0f58#32 + 0x84#32 : BitVec 32).toNat / 4 = 1015 by decide,
          show (0x0f58#32 + 0x40#32 : BitVec 32).toNat / 4 = 998 by decide,
          show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide, mJM2', hkInvM1,
            hkInvMem]
          using hSM2Mod
      have h1 : (n256RInv * (2 ^ 256 * s)) % n256 = ordMontMul kInvR2 t := by
        unfold ordMontMul
        rw [Nat.mul_mod, hm2, ← Nat.mul_mod, Nat.mul_comm]
      have h2 : (n256RInv * (2 ^ 256 * s)) % n256 = s := by
        rw [← Nat.mul_assoc, Nat.mul_comm n256RInv (2 ^ 256), Nat.mul_mod, n256R_mul_RInv_mod,
          Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hsLt]
      exact h2.symm.trans h1
    have hDir := safegcd_600_ecdsa_s_1core k (xyzzWordsVal zWs) (xyzzExpectedRNat k)
      (xyzzWordsVal dWs) hk1 hkLt d600 f600 g600 mat600 h600
    dsimp only at hDir
    change s = xyzzExpectedSNat k (xyzzWordsVal zWs) (xyzzWordsVal dWs)
    rw [hsEqOrd, htEq]
    dsimp only [kInvR2]
    rw [hDir.2.2.2, Nat.mul_comm]
    unfold xyzzExpectedSNat
    exact ordInvChain_mul_eq hk1 hkLt hDir.2.2.1 _
  have hrWsEq : memReadWords fM2.mem 1007 8 = xyzzNatToWords32 8 (xyzzExpectedRNat k) := by
    apply xyzzWords8_eq_natToWords32 (memReadWords_length ..) (Nat.mod_lt _ n256_pos)
    have hRd : memReadWords fM2.mem 1007 8 = memReadWords fs.mem 1007 8 :=
      memReadWords_congr_mp fun j hj => by
        rw [hprM2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))
              (Or.inl (by
                rw [BitVec.toNat_ofNat,
                  show (0x0f58#32 + 0x84#32 : BitVec 32).toNat / 4 = 1015 by decide]; omega)),
                    mJM2',
          hprM1 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))
              (Or.inr (by
                rw [BitVec.toNat_ofNat,
                  show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide]; omega)), mJM1',
          hpr2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))]
    rw [hRd]; exact hrMem
  have hsWsEq : memReadWords fM2.mem 1015 8 =
      xyzzNatToWords32 8 (xyzzExpectedSNat k (xyzzWordsVal zWs) (xyzzWordsVal dWs)) :=
    xyzzWords8_eq_natToWords32 (memReadWords_length ..) (Nat.mod_lt _ n256_pos) hsEq
  have hfull : XyzzRun (blockPcs 0x0766 mainP3PreSteps ++
        (List.range 8).flatMap (fun _ => blockPcs 0x0772 mainP3DZBodySteps ++ [0x077e#32]) ++
        blockPcs 0x0780 mainP3Mac1Steps ++ [0x0788#32] ++ feMacModNPcs true ++
        blockPcs 0x078a mainP3Mac2Steps ++ [0x0792#32] ++ feMacModNPcs false)
      ([ mLd 0x0766#32 (0x0eec#32 + 0xf0#32), mNs 0x0768#32, mNs 0x076a#32
       , mNs 0x076e#32, mNs 0x0770#32 ] ++
        (List.range 8).flatMap (fun i =>
          [ mNs 0x0772#32, mSt 0x0774#32 (BitVec.ofNat 32 (4 * (982 + i)))
          , mNs 0x0776#32, mSt 0x0778#32 (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32)
          , mNs 0x077a#32, mNs 0x077c#32, mNs 0x077e#32 ]) ++
        [mNs 0x0780#32, mNs 0x0782#32, mNs 0x0784#32, mNs 0x0786#32, mNs 0x0788#32] ++
        feMacModNObs 0x0f58#32 (0x0f58#32 + 0x20#32) (0x0f58#32 + 0x64#32) 0x0f58#32
          (0x0f58#32 + 0x20#32) true ++
        [mNs 0x078a#32, mNs 0x078c#32, mNs 0x078e#32, mNs 0x0790#32, mNs 0x0792#32] ++
        feMacModNObs 0x0f58#32 (0x0f58#32 + 0x84#32) (0x0f58#32 + 0x40#32)
          (0x0f58#32 + 0x20#32) 0#32 false) fs clks fM2 :=
    xyzzRun_cast ((((((rPop.trans rM1p).trans rJM1).trans rM1).trans rM2p).trans
      rJM2).trans rM2)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsM1p, hObsM2p]
          simp only [List.append_assoc, List.cons_append, List.nil_append])
      hSp.symm
  exact ⟨fM2, hfull, pcM2, x2M2, hf0M2,
    by rw [f123M2.1, ffJM2'.2.1, f123M1.1, ffJM1'.2.1]; exact f1_2,
    by rw [f123M2.2.1, ffJM2'.2.2.1, f123M1.2.1, ffJM1'.2.2.1]; exact f2_2,
    by rw [f123M2.2.2, ffJM2'.2.2.2, f123M1.2.2, ffJM1'.2.2.2]; exact f3_2,
    hrWsEq, hsWsEq⟩

/-- **Exact Phase-3a (`0x0766..0x07aa` iters `0..7`, `5,821` steps) Contract:**
Stashes `start_cycle` to `FIFO3`, adjusts `sp := 0x0f58#32`, pops `d` (`982..989`) and `z`
(`990..997`) from `FIFO1`/`FIFO2`, runs two `fe_mac_mod_n` calls computing canonical
`s = xyzzExpectedSNat k z d < n256` at `1015..1022`, computes exact 30-bit hardware cycle delta
in `x13`, and pushes `r[0..7]` (`1007..1014`) into `FIFO2` (keeping `FIFO2` depth `≤ 8`). -/
theorem main_p3a_spec {fs : XyzzFastState} {k : Nat} {dWs zWs : List (BitVec 32)}
    {startClk : BitVec 30} {d600 f600 g600 : Int} {mat600 : DivstepMat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0766#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = []) (hf1 : fs.f1.entries = dWs)
    (hf2 : fs.f2.entries = zWs) (hf3 : fs.f3.entries = [])
    (hro : FsRodataLoaded fs.mem)
    (hdL : dWs.length = 8) (hzL : zWs.length = 8)
    (hk1 : 1 ≤ k) (hkLt : k < n256) (hdLt : xyzzWordsVal dWs < n256)
    (h600 : divstep2Iter 600 1 (n256 : Int) (k : Int) = (d600, f600, g600, mat600))
    (hkInvMem : xyzzWordsVal (memReadWords fs.mem 998 8) =
      ((f600 * mat600.v * (constE0NR2 : Int)).emod (n256 : Int)).toNat)
    (hrMem : xyzzWordsVal (memReadWords fs.mem 1007 8) = xyzzExpectedRNat k)
    (hClkMem : fs.mem 1015#10 = (0#2 : BitVec 2) ++ startClk)
    (hclks : clks.length = 5821) :
    let endClk := clks[5774]'(by omega)
    ∃ fs' : XyzzFastState,
      XyzzRun mainP3aPcs mainP3aObs fs clks fs' ∧
      fs'.pc = 0x07a2#32 ∧ fs'.getR .x2 = 0x0f58#32 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * 1015) ∧ fs'.getR .x11 = 8#32 ∧
      fs'.getR .x13 = (((((0#2 : BitVec 2) ++ endClk) - ((0#2 : BitVec 2) ++
        startClk)) <<< 2) >>> 2) ∧
      fs'.f0.entries = [] ∧ fs'.f1.entries = [] ∧
      fs'.f2.entries = xyzzNatToWords32 8 (xyzzExpectedRNat k) ∧ fs'.f3.entries = [] ∧
      memReadWords fs'.mem 1015 8 =
        xyzzNatToWords32 8 (xyzzExpectedSNat k (xyzzWordsVal zWs) (xyzzWordsVal dWs)) := by
  let cMac := clks.take 5774; let cCO := (clks.drop 5774).take 7; let cRO := clks.drop 5781
  have hSp : clks = cMac ++ cCO ++ cRO := by
    calc clks = cMac ++ clks.drop 5774 := (List.take_append_drop 5774 clks).symm
      _ = _ := by rw [xyzz_drop_cut clks 5774 7]; simp [cCO, cRO]
  have hC := mainP3_certs; have hS := mp_slots
  obtain ⟨fM2, rMac, pcM2, x2M2, hf0M2, hf1M2, hf2M2, hf3M2, hrWsEq, hsWsEq⟩ :=
    main_p3a_mac (clks := cMac) hpc hsp hf0 hf1 hf2 hf3 hro hdL hzL hk1 hkLt hdLt h600
      hkInvMem hrMem hClkMem (by simp [cMac, hclks])
  have hcCOL : cCO.length = 7 := by
    dsimp only [cCO]; rw [List.length_take, List.length_drop, hclks]; decide
  have h0eq : cCO[0]'(by omega) = clks[5774]'(by omega) := by simp [cCO]
  rcases fM2 with ⟨pcM2_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq2, ⟨qf0e, qf0l⟩, ⟨qf1e, qf1l⟩, ⟨qf2e, qf2l⟩, ⟨qf3e, qf3l⟩⟩
  change pcM2_ = 0x0794#32 at pcM2; change q2 = 0x0f58#32 at x2M2
  change qf0e = [] at hf0M2; change qf1e = [] at hf1M2; change qf2e = [] at hf2M2
  change qf3e = [(0#2 : BitVec 2) ++ startClk] at hf3M2
  subst pcM2_ q2 qf0e qf1e qf2e qf3e
  let fM2' : XyzzFastState :=
    ⟨0x0794#32, ⟨q1, 0x0f58#32, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
      q26, q27, mq2, ⟨[], qf0l⟩, ⟨[], qf1l⟩, ⟨[], qf2l⟩, ⟨[(0#2 : BitVec 2) ++ startClk], qf3l⟩⟩
  have rCO := xyzzRun_block 0x0794 mainP3ClkOutSteps cCO fM2' rfl
    (by simp [hcCOL, mainP3ClkOutSteps]) hC.2.2.2.2.2.2.2.1 (by
      match cCO, hcCOL with
      | [a0, a1, a2, a3, a4, a5, a6], _ =>
        exact ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  let fCO := execXyzzBlock cCO mainP3ClkOutSteps fM2'
  have hObsCO : blockObs 0x0794 cCO mainP3ClkOutSteps fM2' =
      [ mNs 0x0794#32, mNs 0x0796#32, mNs 0x0798#32, mNs 0x079a#32
      , mNs 0x079c#32, mNs 0x079e#32, mNs 0x07a0#32 ] := by
    match cCO, hcCOL with | [a0, a1, a2, a3, a4, a5, a6], _ => rfl
  let cycVal : BitVec 32 :=
    ((((0#2 : BitVec 2) ++ clks[5774]'(by omega)) - ((0#2 : BitVec 2) ++ startClk)) <<< 2) >>> 2
  have hfCO : fCO.pc = 0x07a2#32 ∧ fCO.getR .x2 = 0x0f58#32 ∧
      fCO.getR .x10 = BitVec.ofNat 32 (4 * 1007) ∧ fCO.getR .x11 = 16#32 ∧
      fCO.getR .x13 = cycVal ∧ fCO.f0.entries = [] ∧ fCO.f1.entries = [] ∧
      fCO.f2.entries = [] ∧ fCO.f3.entries = [] ∧ fCO.mem = mq2 := by
    dsimp only [fCO]
    match hco : cCO, hcCOL with
    | [a0, a1, a2, a3, a4, a5, a6], _ =>
      have ha0 : a0 = clks[5774]'(by omega) := by simpa [hco] using h0eq
      rw [ha0]
      exact ⟨by simp only [execXyzzBlock, mainP3ClkOutSteps, execXyzzOp, fM2']; decide,
        rfl, hS.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hfCO with ⟨pcCO, x2CO, x10CO, x11CO, x13CO, f0CO, f1CO, f2CO, f3CO, mCO⟩
  obtain ⟨fEnd, rRO, pcEnd, x2End, x10End, x11End, x13End, f0End, f1End, f2End, f3End, mEnd⟩ :=
    main_p3_out_loop (fs := fCO) (base := 1007) (initCnt := 16)
      (ws := xyzzNatToWords32 8 (xyzzExpectedRNat k)) (cyc := cycVal) (clks := cRO)
      (by decide) (by decide) (by decide) pcCO x2CO x10CO x11CO x13CO f0CO f1CO f2CO f3CO
      (mCO ▸ hrWsEq) (xyzzNatToWords32_length ..) (by dsimp only [cRO]; rw [List.length_drop,
                                                      hclks])
  simp only [show (16 : Nat) ≠ 8 by decide, ↓reduceIte] at pcEnd
  rw [hObsCO] at rCO
  have hfull : XyzzRun mainP3aPcs mainP3aObs fs clks fEnd :=
    xyzzRun_cast ((rMac.trans rCO).trans rRO)
      (by simp only [mainP3aPcs, List.append_assoc])
      (by simp only [mainP3aObs, List.append_assoc])
      hSp.symm
  exact ⟨fEnd, hfull, pcEnd, x2End, x10End, x11End, x13End, f0End, f1End, f2End, f3End,
    by rw [mEnd, mCO]; exact hsWsEq⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
