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
  let c0 := clks[0]'(by omega)
  let c1 := clks[1]'(by omega)
  let cIn := (clks.drop 2).take 3
  let cLp := clks.drop 5
  have hSp : clks = [c0] ++ [c1] ++ cIn ++ cLp := by
    calc clks = [c0] ++ clks.drop 1 := by
          have h := xyzz_drop_split1 clks 0 (by omega); simpa [c0] using h
      _ = [c0] ++ [c1] ++ clks.drop 2 := by rw [xyzz_drop_split1 clks 1 (by omega)]; simp [c1]
      _ = _ := by rw [xyzz_drop_cut clks 2 3]; simp [cIn, cLp]
  have hC := mainP0_certs
  have r0 :=
    xyzzRun_step1 0x0000 4 (.lui .x2 1#32) c0 fs hpc hC.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f0s, hf0Eq⟩ : ∃ s, execXyzzOp c0 (.lui .x2 1#32) 4 fs = s := ⟨_, rfl⟩
  rw [hf0Eq] at r0
  have hf0s : f0s.pc = 4#32 ∧ f0s.getR .x2 = 0x1000#32 ∧ FifosEq f0s fs ∧ f0s.mem = fs.mem := by
    rw [← hf0Eq]
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hpc; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, FifosEq]
    exact ⟨by decide, by decide, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf0Eq
  have r1 := xyzzRun_step1 0x0004 2 (.jal .x0 0x610#32) c1 f0s hf0s.1 hC.2.1
    (fun _ _ _ h => by cases h) trivial
  have h1Eq : execXyzzOp c1 (.jal .x0 0x610#32) 2 f0s = { f0s with pc := 0x0614#32 } := by
    simp [execXyzzOp, XyzzFastState.setR, hf0s.1]
  rw [h1Eq] at r1
  have rIn := xyzzRun_block_anyClks 0x0614 mainP0InitSteps cIn { f0s with pc := 0x0614#32 } rfl
    (by simp [cIn, mainP0InitSteps, hclks]) rfl hC.2.2.1
    (by simp [blockReady0, blockReady, mainP0InitSteps, fastOpReady])
  obtain ⟨f2, hf2Eq⟩ : ∃ s, execXyzzBlock0 mainP0InitSteps { f0s with pc := 0x0614#32 } = s :=
    ⟨_, rfl⟩
  rw [hf2Eq] at rIn
  have pc2 : f2.pc = 0x061c#32 := by
    rw [← hf2Eq]; exact execXyzzBlock0_pc mainP0InitSteps 0x0614 _ rfl (by decide) (by decide)
  have hObsIn : blockObs0 0x0614 mainP0InitSteps { f0s with pc := 0x0614#32 } =
      [mNs 0x0614#32, mNs 0x0618#32, mNs 0x061a#32] := by
    simp only [blockObs0, blockObs, mainP0InitSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have hf2s : f2.getR .x2 = 0x0eec#32 ∧ f2.getR .x10 = BitVec.ofNat 32 (4 * 955) ∧
      f2.getR .x11 = 8#32 ∧ FifosEq f2 fs ∧ f2.mem = fs.mem := by
    rw [← hf2Eq]
    have hx2 := hf0s.2.1
    rcases f0s with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx2
    simp only [execXyzzBlock0, execXyzzBlock, mainP0InitSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx2, BitVec.zero_add, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, by decide, hf0s.2.2.1, hf0s.2.2.2⟩
  clear hf2Eq
  rcases hf2s with ⟨x2_2, x10_2, x11_2, ff2, m2⟩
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
        MemPresOutside 955 (955 + n) fn.mem fs.mem := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨f2, XyzzRun.refl f2, by simpa using pc2, x2_2, x10_2, x11_2,
          by rw [ff2.1, hf0]; simp, by rw [ff2.2.1, hf1], by rw [ff2.2.2.1, hf2],
          by rw [ff2.2.2.2, hf3]; simp, rfl, fun a _ => congrFun m2 a⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (6 * i); let cb := (cs.drop (6 * i)).take 5
      let cbr := cs[6 * i + 5]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (6 * i) := (List.take_append_drop (6 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (6 * i + 5) := by rw [xyzz_drop_cut cs (6 * i) 5]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (6 * i + 5) (by omega),
                List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, f0i, f1i, f2i, f3i, hMi, hpri⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have hi8 : i ≠ 8 := by omega
      simp only [hi8, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (955 + i))).toNat = 4 * (955 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (955 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      simp only [BitVec.add_zero] at hEx
      have hLoEx : 0x0edc ≤ (BitVec.ofNat 32 (4 * (955 + i))).toNat := by rw [haN]; omega
      have hDropEq : kWs.drop i = kWs[i]'(by omega) :: kWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hF3Len : (kWs.take i).length < bioFifoDepth := by
        rw [List.length_take, hkL]; unfold bioFifoDepth; omega
      have rB := xyzzRun_block_anyClks 0x061c mainP0KBodySteps cb fi pci
        (by
          dsimp only [cb]; rw [List.length_take, List.length_drop, hL]; simp [mainP0KBodySteps]
          omega)
        rfl hC.2.2.2.1 (by
          rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
            ⟨f0_, _⟩, _, _, ⟨f3_, _⟩⟩
          dsimp only at f0i f3i; subst f0_ f3_
          simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
          simp only [blockReady0, blockReady, mainP0KBodySteps, List.length_cons, List.length_nil,
            List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
            XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.readable,
            BioFifo.writable, BioFifo.pop, SReg.toReg, BioRegs.get, BioRegs.set, x10i, hDropEq,
            BitVec.add_zero]
          exact ⟨by simp [hkL]; omega, ⟨hLoEx, hEx.1, hEx.2.1⟩, decide_eq_true hF3Len,
            trivial, trivial, trivial⟩)
      obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzBlock0 mainP0KBodySteps fi = s := ⟨_, rfl⟩
      rw [hfbEq] at rB
      have pcb : fb.pc = 0x0626#32 := by
        rw [← hfbEq]; exact execXyzzBlock0_pc mainP0KBodySteps 0x061c fi pci (by decide) (by decide)
      have hObsB : blockObs0 0x061c mainP0KBodySteps fi =
          [ mNs 0x061c#32, mSt 0x061e#32 (BitVec.ofNat 32 (4 * (955 + i)))
          , mNs 0x0620#32, mNs 0x0622#32, mNs 0x0624#32 ] := by
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
        simp only [blockObs0, blockObs, mainP0KBodySteps, List.length_cons, List.length_nil,
          List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.getFifo, XyzzFastState.setFifo, SReg.toReg, BioRegs.get, BioRegs.set,
          x10i, BitVec.add_zero, mNs, mSt]
      have hinc10 : BitVec.ofNat 32 (4 * (955 + i)) + 4#32 =
          BitVec.ofNat 32 (4 * (955 + (i + 1))) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, haN, BitVec.toNat_ofNat]; omega
      have hdec11 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
        apply BitVec.eq_of_toNat_eq
        have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
        rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hidx : (BitVec.ofNat 32 (4 * (955 + i))).toNat / 4 = 955 + i := by rw [haN]; omega
      have hfb : fb.getR .x2 = 0x0eec#32 ∧ fb.getR .x10 = BitVec.ofNat 32 (4 * (955 + (i + 1))) ∧
          fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) ∧
          fb.f0.entries = kWs.drop (i + 1) ∧ fb.f1.entries = dWs ∧ fb.f2.entries = [] ∧
          fb.f3.entries = kWs.take (i + 1) ∧
          fb.mem = fun a => if a == BitVec.ofNat 10 (955 +
            i) then kWs[i]'(by omega) else fi.mem a := by
        rw [← hfbEq]
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
          ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
        dsimp only at f0i f1i f2i f3i; subst f0_ f1_ f2_ f3_
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2i x10i x11i
        simp only [execXyzzBlock0, execXyzzBlock, mainP0KBodySteps, List.length_cons,
          List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable,
          BioFifo.push, BioFifo.pop, SReg.toReg, BioRegs.get, BioRegs.set,
          x2i, x10i, x11i, hDropEq, BitVec.add_zero, hEx.2.2, hidx, Nat.zero_div, Nat.add_zero,
          hinc10, hdec11]
        refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_, trivial⟩
        simp only [hF3Len, decide_true, ↓reduceIte]
        rw [List.take_succ_eq_append_getElem (by omega)]
      clear hfbEq
      rcases hfb with ⟨x2b, x10b, x11b, f0b, f1b, f2b, f3b, mb⟩
      have rBr := xyzzRun_step1 0x0626 2 (.bne .x11 .x0 0xfffffff6#32) cbr fb pcb
        hC.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff6#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x0628#32 else 0x061c#32 } := by
        have hx11' : fb.regs.X11 = BitVec.ofNat 32 (8 - (i + 1)) := x11b
        simp only [execXyzzOp, pcb, hx11', XyzzFastState.getR, SReg.toReg, BioRegs.get]
        by_cases h8 : i + 1 = 8
        · simp [h8]
        · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
            intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [h8, hne]
      rw [hBrEq] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x061c mainP0KBodySteps ++ [0x0626#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mNs 0x061c#32, mSt 0x061e#32 (BitVec.ofNat 32 (4 * (955 + j)))
            , mNs 0x0620#32, mNs 0x0622#32, mNs 0x0624#32, mNs 0x0626#32 ]) f2 cs
          { fb with pc := if i + 1 = 8 then 0x0628#32 else 0x061c#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [hObsB, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]; simp [fastOpObs, mNs, mSt, List.append_assoc])
          hSc.symm
      have hMemS : memReadWords fb.mem 955 (i + 1) = kWs.take (i + 1) := by
        rw [memReadWords_succ_last, List.take_succ_eq_append_getElem (by omega), mb]
        congr 1
        · rw [← hMi]
          exact memReadWords_congr_mp fun j hj => by
            have hne : BitVec.ofNat 10 (955 + j) ≠ BitVec.ofNat 10 (955 + i) := by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega
            simp [beq_false_of_ne hne]
        · simp
      refine ⟨{ fb with pc := if i + 1 = 8 then 0x0628#32 else 0x061c#32 }, hrun, rfl, x2b, x10b,
        x11b, f0b, f1b, f2b, f3b, hMemS, fun a ha => ?_⟩
      change fb.mem a = fs.mem a
      have hne : a ≠ BitVec.ofNat 10 (955 + i) := by
        intro h; subst h; rw [BitVec.toNat_ofNat] at ha; omega
      rw [mb]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hpri a (by omega)
  obtain ⟨fEnd, rLp, pcEnd, x2End, _, _, f0End, f1End, f2End, f3End, hMEnd, hprEnd⟩ :=
    hKLp 8 (Nat.le_refl _) (cs := cLp) (by dsimp only [cLp]; rw [List.length_drop, hclks])
  simp only [↓reduceIte, List.drop_of_length_le (by omega : kWs.length ≤ 8),
    List.take_of_length_le (by omega : kWs.length ≤ 8)] at pcEnd f0End f3End hMEnd
  have hfull : XyzzRun mainStage0Pcs mainStage0Obs fs clks fEnd :=
    xyzzRun_cast (((r0.trans r1).trans rIn).trans rLp)
      (by simp only [mainStage0Pcs, List.cons_append, List.nil_append])
      (by rw [hObsIn]; simp only [mainStage0Obs, fastOpObs, mNs, List.cons_append,
            List.nil_append])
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
  let cDP := (clks.drop 58).take 2; let cDB := (clks.drop 60).take 40
  let cCk := clks.drop 100
  have hSp : clks = cZP ++ cZB ++ cDP ++ cDB ++ cCk := by
    calc clks = cZP ++ clks.drop 2 := (List.take_append_drop 2 clks).symm
      _ = cZP ++ cZB ++ clks.drop 58 := by rw [xyzz_drop_cut clks 2 56]; simp [cZB]
      _ = cZP ++ cZB ++ cDP ++ clks.drop 60 := by rw [xyzz_drop_cut clks 58 2]; simp [cDP]
      _ = _ := by rw [xyzz_drop_cut clks 60 40]; simp [cDB, cCk]
  have hC := mainP0_certs
  -- 1. ZDPre + 8-iter ZD loop
  have rZP := xyzzRun_block_anyClks 0x0628 mainP0ZDPreSteps cZP fs hpc
    (by simp [cZP, mainP0ZDPreSteps, hclks]) rfl hC.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, mainP0ZDPreSteps, fastOpReady])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 mainP0ZDPreSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rZP
  have pc1 : f1.pc = 0x062c#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc mainP0ZDPreSteps 0x0628 fs hpc (by decide) (by decide)
  have hObsZP : blockObs0 0x0628 mainP0ZDPreSteps fs = [mNs 0x0628#32, mNs 0x062a#32] := by
    simp only [blockObs0, blockObs, mainP0ZDPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have hf1s : f1.getR .x2 = 0x0eec#32 ∧ f1.getR .x10 = BitVec.ofNat 32 (4 * 963) ∧
      f1.getR .x11 = 8#32 ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [execXyzzBlock0, execXyzzBlock, mainP0ZDPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, FifosEq]
    exact ⟨trivial, by decide, by decide, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1s with ⟨x2_1, x10_1, x11_1, ff1, m1⟩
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
        MemPresOutside 963 (963 + n) fn.mem fs.mem := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨f1, XyzzRun.refl f1, by simpa using pc1, x2_1, x10_1, x11_1,
          by rw [ff1.1, hf0]; simp, by rw [ff1.2.1, hf1]; simp,
          by rw [ff1.2.2.1, hf2]; simp, by rw [ff1.2.2.2, hf3], rfl, fun a _ => congrFun m1 a⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (7 * i); let cb := (cs.drop (7 * i)).take 6
      let cbr := cs[7 * i + 6]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (7 * i) := (List.take_append_drop (7 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (7 * i + 6) := by rw [xyzz_drop_cut cs (7 * i) 6]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (7 * i + 6) (by omega),
                List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, f0i, f1i, f2i, f3i, hMi, hpri⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have hi8 : i ≠ 8 := by omega
      simp only [hi8, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (963 + i))).toNat = 4 * (963 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (963 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      simp only [BitVec.add_zero] at hEx
      have hLoEx : 0x0edc ≤ (BitVec.ofNat 32 (4 * (963 + i))).toNat := by rw [haN]; omega
      have hDropZ : zWs.drop i = zWs[i]'(by omega) :: zWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hDropD : dWs.drop i = dWs[i]'(by omega) :: dWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hF2Len : (zWs.take i).length < bioFifoDepth := by
        rw [List.length_take, hzL]; unfold bioFifoDepth; omega
      have rB := xyzzRun_block_anyClks 0x062c mainP0ZDBodySteps cb fi pci
        (by
          dsimp only [cb]; rw [List.length_take, List.length_drop, hL]; simp [mainP0ZDBodySteps]
          omega)
        rfl hC.2.2.2.2.2.2.1 (by
          rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
            ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, _⟩
          dsimp only at f0i f1i f2i; subst f0_ f1_ f2_
          simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
          simp only [blockReady0, blockReady, mainP0ZDBodySteps, List.length_cons, List.length_nil,
            List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
            XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.readable,
            BioFifo.writable, BioFifo.pop, SReg.toReg, BioRegs.get, BioRegs.set,
            x10i, hDropZ, hDropD, BitVec.add_zero]
          exact ⟨by simp [hzL]; omega, decide_eq_true hF2Len, by simp [hdL]; omega,
            ⟨hLoEx, hEx.1, hEx.2.1⟩, trivial, trivial, trivial⟩)
      obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzBlock0 mainP0ZDBodySteps fi = s := ⟨_, rfl⟩
      rw [hfbEq] at rB
      have pcb : fb.pc = 0x0638#32 := by
        rw [← hfbEq]; exact execXyzzBlock0_pc mainP0ZDBodySteps 0x062c fi pci (by decide)
          (by decide)
      have hObsB : blockObs0 0x062c mainP0ZDBodySteps fi =
          [ mNs 0x062c#32, mNs 0x062e#32, mNs 0x0630#32
          , mSt 0x0632#32 (BitVec.ofNat 32 (4 * (963 + i)))
          , mNs 0x0634#32, mNs 0x0636#32 ] := by
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
        simp only [blockObs0, blockObs, mainP0ZDBodySteps, List.length_cons, List.length_nil,
          List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.getFifo, XyzzFastState.setFifo, SReg.toReg, BioRegs.get, BioRegs.set,
          x10i, BitVec.add_zero, mNs, mSt]
      have hinc10 : BitVec.ofNat 32 (4 * (963 + i)) + 4#32 =
          BitVec.ofNat 32 (4 * (963 + (i + 1))) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, haN, BitVec.toNat_ofNat]; omega
      have hdec11 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
        apply BitVec.eq_of_toNat_eq
        have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
        rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hidx : (BitVec.ofNat 32 (4 * (963 + i))).toNat / 4 = 963 + i := by rw [haN]; omega
      have hfb : fb.getR .x2 = 0x0eec#32 ∧ fb.getR .x10 = BitVec.ofNat 32 (4 * (963 + (i + 1))) ∧
          fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) ∧
          fb.f0.entries = zWs.drop (i + 1) ∧ fb.f1.entries = dWs.drop (i + 1) ∧
          fb.f2.entries = zWs.take (i + 1) ∧ fb.f3.entries = kWs ∧
          fb.mem = fun a => if a == BitVec.ofNat 10 (963 +
            i) then dWs[i]'(by omega) else fi.mem a := by
        rw [← hfbEq]
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
          ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
        dsimp only at f0i f1i f2i f3i; subst f0_ f1_ f2_ f3_
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2i x10i x11i
        simp only [execXyzzBlock0, execXyzzBlock, mainP0ZDBodySteps, List.length_cons,
          List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable,
          BioFifo.push, BioFifo.pop, SReg.toReg, BioRegs.get, BioRegs.set,
          x2i, x10i, x11i, hDropZ, hDropD, BitVec.add_zero, hEx.2.2, hidx, Nat.zero_div,
          Nat.add_zero, hinc10, hdec11]
        refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, trivial, trivial⟩
        simp only [hF2Len, decide_true, ↓reduceIte]
        rw [List.take_succ_eq_append_getElem (by omega)]
      clear hfbEq
      rcases hfb with ⟨x2b, x10b, x11b, f0b, f1b, f2b, f3b, mb⟩
      have rBr := xyzzRun_step1 0x0638 2 (.bne .x11 .x0 0xfffffff4#32) cbr fb pcb
        hC.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff4#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x063a#32 else 0x062c#32 } := by
        have hx11' : fb.regs.X11 = BitVec.ofNat 32 (8 - (i + 1)) := x11b
        simp only [execXyzzOp, pcb, hx11', XyzzFastState.getR, SReg.toReg, BioRegs.get]
        by_cases h8 : i + 1 = 8
        · simp [h8]
        · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
            intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [h8, hne]
      rw [hBrEq] at rBr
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
          (by rw [hObsB, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]; simp [fastOpObs, mNs, mSt, List.append_assoc])
          hSc.symm
      have hMemS : memReadWords fb.mem 963 (i + 1) = dWs.take (i + 1) := by
        rw [memReadWords_succ_last, List.take_succ_eq_append_getElem (by omega), mb]
        congr 1
        · rw [← hMi]
          exact memReadWords_congr_mp fun j hj => by
            have hne : BitVec.ofNat 10 (963 + j) ≠ BitVec.ofNat 10 (963 + i) := by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega
            simp [beq_false_of_ne hne]
        · simp
      refine ⟨{ fb with pc := if i + 1 = 8 then 0x063a#32 else 0x062c#32 }, hrun, rfl, x2b, x10b,
        x11b, f0b, f1b, f2b, f3b, hMemS, fun a ha => ?_⟩
      change fb.mem a = fs.mem a
      have hne : a ≠ BitVec.ofNat 10 (963 + i) := by
        intro h; subst h; rw [BitVec.toNat_ofNat] at ha; omega
      rw [mb]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hpri a (by omega)
  obtain ⟨f2, rZB, pc2, x2_2, _, _, f0_2, f1_2, f2_2, f3_2, hD2, hpr2⟩ :=
    hZDLp 8 (Nat.le_refl _) (cs :=
      cZB) (by dsimp only [cZB]; rw [List.length_take, List.length_drop, hclks]; decide)
  simp only [↓reduceIte, List.drop_of_length_le (by omega : zWs.length ≤ 8),
    List.drop_of_length_le (by omega : dWs.length ≤ 8),
    List.take_of_length_le (by omega : zWs.length ≤ 8),
    List.take_of_length_le (by omega : dWs.length ≤ 8)] at pc2 f0_2 f1_2 f2_2 hD2
  -- 2. DPre + 8-iter D-push loop
  have rDP := xyzzRun_block_anyClks 0x063a mainP0DPreSteps cDP f2 pc2
    (by dsimp only [cDP]; rw [List.length_take, List.length_drop, hclks]; simp [mainP0DPreSteps])
    rfl hC.2.2.2.2.2.2.2.2.1 (by simp [blockReady0, blockReady, mainP0DPreSteps, fastOpReady])
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzBlock0 mainP0DPreSteps f2 = s := ⟨_, rfl⟩
  rw [hf3Eq] at rDP
  have pc3 : f3.pc = 0x063e#32 := by
    rw [← hf3Eq]; exact execXyzzBlock0_pc mainP0DPreSteps 0x063a f2 pc2 (by decide) (by decide)
  have hObsDP : blockObs0 0x063a mainP0DPreSteps f2 = [mNs 0x063a#32, mNs 0x063c#32] := by
    simp only [blockObs0, blockObs, mainP0DPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have hf3s : f3.getR .x2 = 0x0eec#32 ∧ f3.getR .x10 = BitVec.ofNat 32 (4 * 963) ∧
      f3.getR .x11 = 8#32 ∧ FifosEq f3 f2 ∧ f3.mem = f2.mem := by
    rw [← hf3Eq]
    rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_2
    simp only [execXyzzBlock0, execXyzzBlock, mainP0DPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_2, FifosEq]
    exact ⟨trivial, by decide, by decide, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf3Eq
  rcases hf3s with ⟨x2_3, x10_3, x11_3, ff3, m3⟩
  have hElemD : ∀ (i : Nat) (hi : i < 8), f2.mem (BitVec.ofNat 10 (963 + i)) =
      dWs[i]'(by rw [hdL]; exact hi) := fun i hi => by
    have hGet := congrArg (fun l => l[i]?) hD2
    have hG : (memReadWords f2.mem 963 8)[i]? = some (f2.mem (BitVec.ofNat 10 (963 + i))) := by
      have : ∀ (m : BitVec 10 → BitVec 32) (b l k : Nat), k < l →
          (memReadWords m b l)[k]? = some (m (BitVec.ofNat 10 (b + k))) := by
        intro m b l; induction l generalizing b with
        | zero => intro k hk; omega
        | succ l' ih =>
          intro k hk; cases k with
          | zero => simp [memReadWords]
          | succ k' =>
            simp only [memReadWords, List.getElem?_cons_succ]
            rw [ih (b + 1) k' (by omega), show b + 1 + k' = b + (k' + 1) by omega]
      exact this f2.mem 963 8 i hi
    rw [hG, List.getElem?_eq_getElem (by rw [hdL]; exact hi)] at hGet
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
                List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, f0i, f1i, f2i, f3i, mi⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have hi8 : i ≠ 8 := by omega
      simp only [hi8, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (963 + i))).toNat = 4 * (963 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (963 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      simp only [BitVec.add_zero] at hEx
      have hF1Len : (dWs.take i).length < bioFifoDepth := by
        rw [List.length_take, hdL]; unfold bioFifoDepth; omega
      have rB := xyzzRun_block_anyClks 0x063e mainP0DBodySteps cb fi pci
        (by
          dsimp only [cb]; rw [List.length_take, List.length_drop, hL]; simp [mainP0DBodySteps]
          omega)
        rfl hC.2.2.2.2.2.2.2.2.2.1 (by
          rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
            _, ⟨f1_, _⟩, _, _⟩
          dsimp only at f1i; subst f1_
          simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
          simp only [blockReady0, blockReady, mainP0DBodySteps, List.length_cons, List.length_nil,
            List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
            XyzzFastState.getFifo, BioFifo.writable, SReg.toReg, BioRegs.get, BioRegs.set,
            x10i, BitVec.add_zero]
          exact ⟨⟨hEx.1, hEx.2.1⟩, decide_eq_true hF1Len, trivial, trivial, trivial⟩)
      obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzBlock0 mainP0DBodySteps fi = s := ⟨_, rfl⟩
      rw [hfbEq] at rB
      have pcb : fb.pc = 0x0646#32 := by
        rw [← hfbEq]; exact execXyzzBlock0_pc mainP0DBodySteps 0x063e fi pci (by decide) (by decide)
      have hObsB : blockObs0 0x063e mainP0DBodySteps fi =
          [ mLd 0x063e#32 (BitVec.ofNat 32 (4 * (963 + i)))
          , mNs 0x0640#32, mNs 0x0642#32, mNs 0x0644#32 ] := by
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
        simp only [blockObs0, blockObs, mainP0DBodySteps, List.length_cons, List.length_nil,
          List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get,
          x10i, BitVec.add_zero, mLd, mNs]
      have hinc10 : BitVec.ofNat 32 (4 * (963 + i)) + 4#32 =
          BitVec.ofNat 32 (4 * (963 + (i + 1))) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, haN, BitVec.toNat_ofNat]; omega
      have hdec11 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
        apply BitVec.eq_of_toNat_eq
        have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
        rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hidx : (BitVec.ofNat 32 (4 * (963 + i))).toNat / 4 = 963 + i := by rw [haN]; omega
      have hfb : fb.getR .x2 = 0x0eec#32 ∧ fb.getR .x10 = BitVec.ofNat 32 (4 * (963 + (i + 1))) ∧
          fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) ∧
          fb.f0.entries = [] ∧ fb.f1.entries = dWs.take (i + 1) ∧
          fb.f2.entries = zWs ∧ fb.f3.entries = kWs ∧ fb.mem = f2.mem := by
        rw [← hfbEq]
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
          ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
        dsimp only at f0i f1i f2i f3i mi; subst f0_ f1_ f2_ f3_
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2i x10i x11i
        simp only [execXyzzBlock0, execXyzzBlock, mainP0DBodySteps, List.length_cons,
          List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable, BioFifo.push,
          SReg.toReg, BioRegs.get, BioRegs.set, x2i, x10i, x11i, BitVec.add_zero, hEx.2.2, hidx,
          Nat.zero_div, Nat.add_zero, hinc10, hdec11, mi, hElemD i (by omega)]
        refine ⟨trivial, trivial, trivial, trivial, ?_, trivial, trivial, trivial⟩
        simp only [hF1Len, decide_true, ↓reduceIte]
        rw [List.take_succ_eq_append_getElem (by omega)]
      clear hfbEq
      rcases hfb with ⟨x2b, x10b, x11b, f0b, f1b, f2b, f3b, mb⟩
      have rBr := xyzzRun_step1 0x0646 2 (.bne .x11 .x0 0xfffffff8#32) cbr fb pcb
        hC.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff8#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x0648#32 else 0x063e#32 } := by
        have hx11' : fb.regs.X11 = BitVec.ofNat 32 (8 - (i + 1)) := x11b
        simp only [execXyzzOp, pcb, hx11', XyzzFastState.getR, SReg.toReg, BioRegs.get]
        by_cases h8 : i + 1 = 8
        · simp [h8]
        · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
            intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [h8, hne]
      rw [hBrEq] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x063e mainP0DBodySteps ++ [0x0646#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mLd 0x063e#32 (BitVec.ofNat 32 (4 * (963 + j)))
            , mNs 0x0640#32, mNs 0x0642#32, mNs 0x0644#32, mNs 0x0646#32 ]) f3 cs
          { fb with pc := if i + 1 = 8 then 0x0648#32 else 0x063e#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [hObsB, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]; simp [fastOpObs, mLd, mNs, List.append_assoc])
          hSc.symm
      exact ⟨{ fb with pc := if i + 1 = 8 then 0x0648#32 else 0x063e#32 }, hrun, rfl, x2b, x10b,
        x11b, f0b, f1b, f2b, f3b, mb⟩
  obtain ⟨f4, rDB, pc4, x2_4, _, _, f0_4, f1_4, f2_4, f3_4, m4⟩ :=
    hDLp 8 (Nat.le_refl _) (cs :=
      cDB) (by dsimp only [cDB]; rw [List.length_take, List.length_drop, hclks]; decide)
  simp only [↓reduceIte, List.take_of_length_le (by omega : dWs.length ≤ 8)] at pc4 f1_4
  -- 3. Clock capture: readClk x13; swsp x13, 0xf0(x2)
  have hcCkL : cCk.length = 2 := by dsimp only [cCk]; rw [List.length_drop, hclks]
  have hcCkEq : cCk = [clks[100]'(by omega), clks[101]'(by omega)] := by
    have h0 := xyzz_drop_split1 clks 100 (by omega)
    have h1 := xyzz_drop_split1 clks 101 (by omega)
    have h102 : clks.drop 102 = [] := List.drop_eq_nil_of_le (by omega)
    rw [show 101 + 1 = 102 from rfl, h102, List.append_nil] at h1
    simpa [cCk, h1] using h0
  have rCk := xyzzRun_block 0x0648 mainP0ClkSteps cCk f4 pc4 (by simp [hcCkL, mainP0ClkSteps])
    hC.2.2.2.2.2.2.2.2.2.2.2 (by
      rw [hcCkEq]
      rcases f4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_4
      simp only [blockReady, mainP0ClkSteps, execXyzzOp, fastOpReady, XyzzFastState.getR,
        XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set, x2_4]
      exact ⟨trivial, by decide, trivial⟩)
  obtain ⟨f5, hf5Eq⟩ : ∃ s, execXyzzBlock cCk mainP0ClkSteps f4 = s := ⟨_, rfl⟩
  rw [hf5Eq] at rCk
  have hObsCk : blockObs 0x0648 cCk mainP0ClkSteps f4 =
      [mNs 0x0648#32, mSt 0x064a#32 (0x0eec#32 + 0xf0#32)] := by
    rw [hcCkEq]
    rcases f4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_4
    simp only [blockObs, mainP0ClkSteps, execXyzzOp, fastOpObs, XyzzFastState.getR,
      XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set, x2_4, mNs, mSt]
  have hf5 : f5.pc = 0x064c#32 ∧ f5.getR .x2 = 0x0eec#32 ∧ FifosEq f5 f4 ∧
      f5.mem = fun a => if a == 1015#10 then (0#2 : BitVec 2) ++
        clks[100]'(by omega) else f2.mem a := by
    rw [← hf5Eq, hcCkEq]
    rcases f4 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at pc4 m4; subst pc_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_4
    simp only [execXyzzBlock, mainP0ClkSteps, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, x2_4, m4,
      show (0x0eec#32 + 0xf0#32 : BitVec 32).extractLsb' 2 10 = 1015#10 by decide, FifosEq]
    exact ⟨by decide, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf5Eq
  rcases hf5 with ⟨pc5, x2_5, ff5, m5⟩
  have hfull : XyzzRun mainP0bPcs mainP0bObs fs clks f5 :=
    xyzzRun_cast ((((rZP.trans rZB).trans rDP).trans rDB).trans rCk)
      (by simp only [mainP0bPcs, List.append_assoc])
      (by rw [hObsZP, hObsDP, hObsCk]; simp only [mainP0bObs, List.append_assoc, List.cons_append,
            List.nil_append])
      hSp.symm
  exact ⟨f5, hfull, pc5, x2_5, by rw [ff5.1, f0_4], by rw [ff5.2.1, f1_4],
    by rw [ff5.2.2.1, f2_4], by rw [ff5.2.2.2, f3_4], by rw [m5]; simp,
    fun a ⟨ha, hne⟩ => by
      rw [m5]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hpr2 a ha⟩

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
  have hC := mainP3_certs
  have hElemS : ∀ (i : Nat) (hi : i < 8), fs.mem (BitVec.ofNat 10 (1015 + i)) =
      sWs[i]'(by rw [hsL]; exact hi) := fun i hi => by
    have hGet := congrArg (fun l => l[i]?) hsMem
    have hG : (memReadWords fs.mem 1015 8)[i]? = some (fs.mem (BitVec.ofNat 10 (1015 + i))) := by
      have : ∀ (m : BitVec 10 → BitVec 32) (b l k : Nat), k < l →
          (memReadWords m b l)[k]? = some (m (BitVec.ofNat 10 (b + k))) := by
        intro m b l; induction l generalizing b with
        | zero => intro k hk; omega
        | succ l' ih =>
          intro k hk; cases k with
          | zero => simp [memReadWords]
          | succ k' =>
            simp only [memReadWords, List.getElem?_cons_succ]
            rw [ih (b + 1) k' (by omega), show b + 1 + k' = b + (k' + 1) by omega]
      exact this fs.mem 1015 8 i hi
    rw [hG, List.getElem?_eq_getElem (by rw [hsL]; exact hi)] at hGet
    exact Option.some.inj hGet
  have hOutLp : ∀ n : Nat, n ≤ 8 →
      ∀ {cs : List (BitVec 30)}, cs.length = 5 * n →
      ∃ fn : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => blockPcs 0x07a2 mainP3OutBodySteps ++ [0x07aa#32])
          ((List.range n).flatMap fun i =>
            [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (1015 + i)))
            , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32, mNs 0x07aa#32 ]) fs cs fn ∧
        fn.pc = (if n = 8 then 0x07ac#32 else 0x07a2#32) ∧
        fn.getR .x2 = 0x0f58#32 ∧ fn.getR .x10 = BitVec.ofNat 32 (4 * (1015 + n)) ∧
        fn.getR .x11 = BitVec.ofNat 32 (8 - n) ∧ fn.getR .x13 = cyc ∧
        fn.f0.entries = [] ∧ fn.f1.entries = [] ∧
        fn.f2.entries = sWs.take n ∧ fn.f3.entries = [] ∧ fn.mem = fs.mem := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨fs, XyzzRun.refl fs, by simpa using hpc, hsp, hx10, hx11, hx13, hf0, hf1,
          by rw [hf2]; simp, hf3, rfl⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (5 * i); let cb := (cs.drop (5 * i)).take 4
      let cbr := cs[5 * i + 4]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (5 * i) := (List.take_append_drop (5 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (5 * i + 4) := by rw [xyzz_drop_cut cs (5 * i) 4]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (5 * i + 4) (by omega),
                List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, x13i, f0i, f1i, f2i, f3i, mi⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have hi8 : i ≠ 8 := by omega
      simp only [hi8, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (1015 + i))).toNat = 4 * (1015 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (1015 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      simp only [BitVec.add_zero] at hEx
      have hF2Len : (sWs.take i).length < bioFifoDepth := by
        rw [List.length_take, hsL]; unfold bioFifoDepth; omega
      have rB := xyzzRun_block_anyClks 0x07a2 mainP3OutBodySteps cb fi pci
        (by
          dsimp only [cb]; rw [List.length_take, List.length_drop, hL]; simp [mainP3OutBodySteps]
          omega)
        rfl hC.2.2.2.2.2.2.2.2.1 (by
          rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
            _, _, ⟨f2_, _⟩, _⟩
          dsimp only at f2i; subst f2_
          simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
          simp only [blockReady0, blockReady, mainP3OutBodySteps, List.length_cons, List.length_nil,
            List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
            XyzzFastState.getFifo, BioFifo.writable, SReg.toReg, BioRegs.get, BioRegs.set,
            x10i, BitVec.add_zero]
          exact ⟨⟨hEx.1, hEx.2.1⟩, decide_eq_true hF2Len, trivial, trivial, trivial⟩)
      obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzBlock0 mainP3OutBodySteps fi = s := ⟨_, rfl⟩
      rw [hfbEq] at rB
      have pcb : fb.pc = 0x07aa#32 := by
        rw [← hfbEq]; exact execXyzzBlock0_pc mainP3OutBodySteps 0x07a2 fi pci (by decide)
          (by decide)
      have hObsB : blockObs0 0x07a2 mainP3OutBodySteps fi =
          [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (1015 + i)))
          , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32 ] := by
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
        simp only [blockObs0, blockObs, mainP3OutBodySteps, List.length_cons, List.length_nil,
          List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get,
          x10i, BitVec.add_zero, mLd, mNs]
      have hinc10 : BitVec.ofNat 32 (4 * (1015 + i)) + 4#32 =
          BitVec.ofNat 32 (4 * (1015 + (i + 1))) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, haN, BitVec.toNat_ofNat]; omega
      have hdec11 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
        apply BitVec.eq_of_toNat_eq
        have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
        rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hidx : (BitVec.ofNat 32 (4 * (1015 + i))).toNat / 4 = 1015 + i := by rw [haN]; omega
      have hfb : fb.getR .x2 = 0x0f58#32 ∧ fb.getR .x10 = BitVec.ofNat 32 (4 * (1015 + (i + 1))) ∧
          fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) ∧ fb.getR .x13 = cyc ∧
          fb.f0.entries = [] ∧ fb.f1.entries = [] ∧ fb.f2.entries = sWs.take (i + 1) ∧
          fb.f3.entries = [] ∧ fb.mem = fs.mem := by
        rw [← hfbEq]
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
          ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
        dsimp only at f0i f1i f2i f3i mi; subst f0_ f1_ f2_ f3_
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2i x10i x11i x13i
        simp only [execXyzzBlock0, execXyzzBlock, mainP3OutBodySteps, List.length_cons,
          List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable, BioFifo.push,
          SReg.toReg, BioRegs.get, BioRegs.set, x2i, x10i, x11i, x13i, BitVec.add_zero, hEx.2.2,
          hidx, Nat.zero_div, Nat.add_zero, hinc10, hdec11, mi, hElemS i (by omega)]
        refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_, trivial, trivial⟩
        simp only [hF2Len, decide_true, ↓reduceIte]
        rw [List.take_succ_eq_append_getElem (by omega)]
      clear hfbEq
      rcases hfb with ⟨x2b, x10b, x11b, x13b, f0b, f1b, f2b, f3b, mb⟩
      have rBr := xyzzRun_step1 0x07aa 2 (.bne .x11 .x0 0xfffffff8#32) cbr fb pcb
        hC.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff8#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x07ac#32 else 0x07a2#32 } := by
        have hx11' : fb.regs.X11 = BitVec.ofNat 32 (8 - (i + 1)) := x11b
        simp only [execXyzzOp, pcb, hx11', XyzzFastState.getR, SReg.toReg, BioRegs.get]
        by_cases h8 : i + 1 = 8
        · simp [h8]
        · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
            intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [h8, hne]
      rw [hBrEq] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x07a2 mainP3OutBodySteps ++ [0x07aa#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (1015 + j)))
            , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32, mNs 0x07aa#32 ]) fs cs
          { fb with pc := if i + 1 = 8 then 0x07ac#32 else 0x07a2#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [hObsB, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]; simp [fastOpObs, mLd, mNs, List.append_assoc])
          hSc.symm
      exact ⟨{ fb with pc := if i + 1 = 8 then 0x07ac#32 else 0x07a2#32 }, hrun, rfl, x2b, x10b,
        x11b, x13b, f0b, f1b, f2b, f3b, mb⟩
  obtain ⟨f1, rLp, pc1, x2_1, _, _, x13_1, f0_1, f1_1, f2_1, f3_1, m1⟩ :=
    hOutLp 8 (Nat.le_refl _) (cs := cLp) (by dsimp only [cLp]; rw [List.length_take, hclks]; decide)
  simp only [↓reduceIte, List.take_of_length_le (by omega : sWs.length ≤ 8)] at pc1 f2_1
  have rEp := xyzzRun_block_anyClks 0x07ac mainP3EpilSteps cEp f1 pc1
    (by dsimp only [cEp]; rw [List.length_drop, hclks]; simp [mainP3EpilSteps]) rfl
    hC.2.2.2.2.2.2.2.2.2.2 (by
      rcases f1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
        _, _, _, ⟨f3_, _⟩⟩
      dsimp only at f3_1; subst f3_
      simp only [blockReady0, blockReady, mainP3EpilSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getFifo, BioFifo.writable]
      exact ⟨by decide, trivial, trivial⟩)
  obtain ⟨f2, hf2Eq⟩ : ∃ s, execXyzzBlock0 mainP3EpilSteps f1 = s := ⟨_, rfl⟩
  rw [hf2Eq] at rEp
  have pc2 : f2.pc = 0x07b2#32 := by
    rw [← hf2Eq]; exact execXyzzBlock0_pc mainP3EpilSteps 0x07ac f1 pc1 (by decide) (by decide)
  have hObsEp : blockObs0 0x07ac mainP3EpilSteps f1 = [mNs 0x07ac#32, mNs 0x07ae#32] := by
    simp only [blockObs0, blockObs, mainP3EpilSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have hf2s : f2.getR .x2 = 0x1000#32 ∧ f2.f0.entries = [] ∧ f2.f1.entries = [] ∧
      f2.f2.entries = sWs ∧ f2.f3.entries = [cyc] ∧ f2.mem = fs.mem := by
    rw [← hf2Eq]
    rcases f1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
      ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
    dsimp only at f0_1 f1_1 f2_1 f3_1 m1; subst f0_ f1_ f2_ f3_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1 x13_1
    simp only [execXyzzBlock0, execXyzzBlock, mainP3EpilSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.getFifo,
      XyzzFastState.setFifo, BioFifo.writable, BioFifo.push, SReg.toReg, BioRegs.get, BioRegs.set,
      x2_1, x13_1, m1]
    exact ⟨by decide, trivial, trivial, trivial, by simp [bioFifoDepth], trivial⟩
  clear hf2Eq
  rcases hf2s with ⟨x2_2, f0_2, f1_2, f2_2, f3_2, m2⟩
  have hfull : XyzzRun mainStage2Pcs mainStage2Obs fs clks f2 :=
    xyzzRun_cast (rLp.trans rEp) (by simp only [mainStage2Pcs])
      (by rw [hObsEp]; simp only [mainStage2Obs])
      hSp.symm
  exact ⟨f2, hfull, pc2, x2_2, f0_2, f1_2, f2_2, f3_2, m2⟩

/-- **Exact Phase-3a (`0x0766..0x07aa` iters `0..7`, `5,821` steps) Contract:**
Stashes `start_cycle` to `FIFO3`, adjusts `sp := 0x0f58#32`, pops `d` (`982..989`) and `z`
(`990..997`) from `FIFO1`/`FIFO2`, runs two `fe_mac_mod_n` calls computing canonical
`s = xyzzExpectedSNat k z d < n256` at `1015..1022`, computes exact 30-bit hardware cycle delta
in `x13`, and pushes `r[0..7]` (`1007..1014`) into `FIFO2` (keeping `FIFO2` depth `≤ 8`). -/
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
  let cPr := clks.take 5
  let cDZ := clks.drop 5
  have hSp : clks = cPr ++ cDZ := (List.take_append_drop 5 clks).symm
  have hC := mainP3_certs
  -- 1. Pre: stash start_cycle -> FIFO3, sp := 0x0f58, a0 := sp, a1 := 8
  have rPr := xyzzRun_block_anyClks 0x0766 mainP3PreSteps cPr fs hpc
    (by simp [cPr, mainP3PreSteps, hclks]) rfl hC.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, ⟨f3_, _⟩⟩
      dsimp only at hf3; subst f3_
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, mainP3PreSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.getFifo, BioFifo.writable, SReg.toReg, BioRegs.get,
        BioRegs.set, hsp]
      exact ⟨by decide, by decide, trivial, trivial, trivial, trivial⟩)
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 mainP3PreSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rPr
  have pc1 : f1.pc = 0x0772#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc mainP3PreSteps 0x0766 fs hpc (by decide) (by decide)
  have hObsPr : blockObs0 0x0766 mainP3PreSteps fs =
      [ mLd 0x0766#32 (0x0eec#32 + 0xf0#32), mNs 0x0768#32, mNs 0x076a#32
      , mNs 0x076e#32, mNs 0x0770#32 ] := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [blockObs0, blockObs, mainP3PreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp, mLd, mNs]
  have hf1s : f1.getR .x2 = 0x0f58#32 ∧ f1.getR .x10 = BitVec.ofNat 32 (4 * 982) ∧
      f1.getR .x11 = 8#32 ∧ f1.f0.entries = [] ∧ f1.f1.entries = dWs ∧ f1.f2.entries = zWs ∧
      f1.f3.entries = [(0#2 : BitVec 2) ++ startClk] ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
      ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
    dsimp only at hf0 hf1 hf2 hf3 hClkMem; subst f0_ f1_ f2_ f3_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [execXyzzBlock0, execXyzzBlock, mainP3PreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.getFifo,
      XyzzFastState.setFifo, BioFifo.writable, BioFifo.push, SReg.toReg, BioRegs.get, BioRegs.set,
      hsp, BitVec.zero_add,
      show (0x0eec#32 + 0xf0#32 : BitVec 32).extractLsb' 2 10 = 1015#10 by decide, hClkMem]
    exact ⟨by decide, by decide, by decide, trivial, trivial, trivial, by simp [bioFifoDepth],
      trivial⟩
  clear hf1Eq
  rcases hf1s with ⟨x2_1, x10_1, x11_1, f0_1, f1_1, f2_1, f3_1, m1⟩
  -- 2. Pop d (982..989) & z (990..997) from FIFO1 & FIFO2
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
        MemPresOutside 982 998 fn.mem fs.mem := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨f1, XyzzRun.refl f1, by simpa using pc1, x2_1, x10_1, x11_1, f0_1,
          by simpa using f1_1, by simpa using f2_1, f3_1, rfl, rfl, fun a _ => congrFun m1 a⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (7 * i); let cb := (cs.drop (7 * i)).take 6
      let cbr := cs[7 * i + 6]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (7 * i) := (List.take_append_drop (7 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (7 * i + 6) := by rw [xyzz_drop_cut cs (7 * i) 6]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (7 * i + 6) (by omega),
                List.drop_eq_nil_of_le (by omega), List.append_nil]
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
      simp only [BitVec.add_zero] at hEx1
      have hLo1 : 0x0edc ≤ (BitVec.ofNat 32 (4 * (982 + i))).toNat := by rw [haN]; omega
      have hLo2 : 0x0edc ≤ (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32).toNat := by
        simp only [BitVec.toNat_add, haN, BitVec.toNat_ofNat]; omega
      have hDropD : dWs.drop i = dWs[i]'(by omega) :: dWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hDropZ : zWs.drop i = zWs[i]'(by omega) :: zWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have rB := xyzzRun_block_anyClks 0x0772 mainP3DZBodySteps cb fi pci
        (by
          dsimp only [cb]; rw [List.length_take, List.length_drop, hL]; simp [mainP3DZBodySteps]
          omega)
        rfl hC.2.1 (by
          rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
            _, ⟨f1_, _⟩, ⟨f2_, _⟩, _⟩
          dsimp only at f1i f2i; subst f1_ f2_
          simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
          simp only [blockReady0, blockReady, mainP3DZBodySteps, List.length_cons, List.length_nil,
            List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
            XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.readable,
            BioFifo.pop, SReg.toReg, BioRegs.get, BioRegs.set, x10i, hDropD, hDropZ,
              BitVec.add_zero]
          exact ⟨by simp [hdL]; omega, ⟨hLo1, hEx1.1, hEx1.2.1⟩, by simp [hzL]; omega,
            ⟨hLo2, hEx2.1, hEx2.2.1⟩, trivial, trivial, trivial⟩)
      obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzBlock0 mainP3DZBodySteps fi = s := ⟨_, rfl⟩
      rw [hfbEq] at rB
      have pcb : fb.pc = 0x077e#32 := by
        rw [← hfbEq]; exact execXyzzBlock0_pc mainP3DZBodySteps 0x0772 fi pci (by decide)
          (by decide)
      have hObsB : blockObs0 0x0772 mainP3DZBodySteps fi =
          [ mNs 0x0772#32, mSt 0x0774#32 (BitVec.ofNat 32 (4 * (982 + i)))
          , mNs 0x0776#32, mSt 0x0778#32 (BitVec.ofNat 32 (4 * (982 + i)) + 0x20#32)
          , mNs 0x077a#32, mNs 0x077c#32 ] := by
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
        simp only [blockObs0, blockObs, mainP3DZBodySteps, List.length_cons, List.length_nil,
          List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, SReg.toReg,
          BioRegs.get, BioRegs.set, x10i, BitVec.add_zero, mNs, mSt]
      have hinc10 : BitVec.ofNat 32 (4 * (982 + i)) + 4#32 =
          BitVec.ofNat 32 (4 * (982 + (i + 1))) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, haN, BitVec.toNat_ofNat]; omega
      have hdec11 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
        apply BitVec.eq_of_toNat_eq
        have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
        rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hidx1 : (BitVec.ofNat 32 (4 * (982 + i))).toNat / 4 = 982 + i := by rw [haN]; omega
      have hfb : fb.getR .x2 = 0x0f58#32 ∧ fb.getR .x10 = BitVec.ofNat 32 (4 * (982 + (i + 1))) ∧
          fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) ∧ fb.f0.entries = [] ∧
          fb.f1.entries = dWs.drop (i + 1) ∧ fb.f2.entries = zWs.drop (i + 1) ∧
          fb.f3.entries = [(0#2 : BitVec 2) ++ startClk] ∧
          fb.mem = fun a => if a == BitVec.ofNat 10 (990 + i) then zWs[i]'(by omega) else
            if a == BitVec.ofNat 10 (982 + i) then dWs[i]'(by omega) else fi.mem a := by
        rw [← hfbEq]
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
          ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
        dsimp only at f0i f1i f2i f3i; subst f0_ f1_ f2_ f3_
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2i x10i x11i
        simp only [execXyzzBlock0, execXyzzBlock, mainP3DZBodySteps, List.length_cons,
          List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.pop,
          SReg.toReg, BioRegs.get, BioRegs.set, x2i, x10i, x11i, hDropD, hDropZ,
          BitVec.add_zero, hEx1.2.2, hEx2.2.2, hidx1, Nat.zero_div, Nat.add_zero,
          show 982 + i + 32 / 4 = 990 + i by omega, hinc10, hdec11]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      clear hfbEq
      rcases hfb with ⟨x2b, x10b, x11b, f0b, f1b, f2b, f3b, mb⟩
      have rBr := xyzzRun_step1 0x077e 2 (.bne .x11 .x0 0xfffffff4#32) cbr fb pcb
        hC.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff4#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x0780#32 else 0x0772#32 } := by
        have hx11' : fb.regs.X11 = BitVec.ofNat 32 (8 - (i + 1)) := x11b
        simp only [execXyzzOp, pcb, hx11', XyzzFastState.getR, SReg.toReg, BioRegs.get]
        by_cases h8 : i + 1 = 8
        · simp [h8]
        · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
            intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [h8, hne]
      rw [hBrEq] at rBr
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
          (by rw [hObsB, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]; simp [fastOpObs, mNs, mSt, List.append_assoc])
          hSc.symm
      have hDM : memReadWords fb.mem 982 (i + 1) = dWs.take (i + 1) := by
        rw [memReadWords_succ_last, List.take_succ_eq_append_getElem (by omega), mb]
        refine congr (congrArg List.append ?_) (congrArg (fun x => [x]) ?_)
        · rw [← hDi]
          exact memReadWords_congr_mp fun j hj => by
            have h1 : BitVec.ofNat 10 (982 + j) ≠ BitVec.ofNat 10 (990 + i) := by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega
            have h2 : BitVec.ofNat 10 (982 + j) ≠ BitVec.ofNat 10 (982 + i) := by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega
            simp [beq_false_of_ne h1, beq_false_of_ne h2]
        · have hne : BitVec.ofNat 10 (982 + i) ≠ BitVec.ofNat 10 (990 + i) := by
            intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [beq_false_of_ne hne]
      have hZM : memReadWords fb.mem 990 (i + 1) = zWs.take (i + 1) := by
        rw [memReadWords_succ_last, List.take_succ_eq_append_getElem (by omega), mb]
        refine congr (congrArg List.append ?_) (congrArg (fun x => [x]) ?_)
        · rw [← hZi]
          exact memReadWords_congr_mp fun j hj => by
            have h1 : BitVec.ofNat 10 (990 + j) ≠ BitVec.ofNat 10 (990 + i) := by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega
            have h2 : BitVec.ofNat 10 (990 + j) ≠ BitVec.ofNat 10 (982 + i) := by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega
            simp [beq_false_of_ne h1, beq_false_of_ne h2]
        · simp
      refine ⟨{ fb with pc := if i + 1 = 8 then 0x0780#32 else 0x0772#32 }, hrun, rfl, x2b, x10b,
        x11b, f0b, f1b, f2b, f3b, hDM, hZM, fun a ha => ?_⟩
      change fb.mem a = fs.mem a
      have h1 : a ≠ BitVec.ofNat 10 (990 + i) := by
        intro h; subst h; rw [BitVec.toNat_ofNat] at ha; omega
      have h2 : a ≠ BitVec.ofNat 10 (982 + i) := by
        intro h; subst h; rw [BitVec.toNat_ofNat] at ha; omega
      rw [mb]; simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
      exact hpri a ha
  obtain ⟨f2, rDZ, pc2, x2_2, _, _, f0_2, f1_2, f2_2, f3_2, hD2, hZ2, hpr2⟩ :=
    hDZLp 8 (Nat.le_refl _) (cs := cDZ) (by dsimp only [cDZ]; rw [List.length_drop, hclks])
  simp only [↓reduceIte, List.drop_of_length_le (by omega : dWs.length ≤ 8),
    List.drop_of_length_le (by omega : zWs.length ≤ 8),
    List.take_of_length_le (by omega : dWs.length ≤ 8),
    List.take_of_length_le (by omega : zWs.length ≤ 8)] at pc2 f1_2 f2_2 hD2 hZ2
  exact ⟨f2, xyzzRun_cast (rPr.trans rDZ) rfl (by rw [hObsPr]) hSp.symm,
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
    rfl hC.2.2.2.1 (by simp [blockReady0, blockReady, mainP3Mac1Steps, fastOpReady])
  obtain ⟨fM1p, hfM1pEq⟩ : ∃ s, execXyzzBlock0 mainP3Mac1Steps f2 = s := ⟨_, rfl⟩
  rw [hfM1pEq] at rM1p
  have pcM1p : fM1p.pc = 0x0788#32 := by
    rw [← hfM1pEq]; exact execXyzzBlock0_pc mainP3Mac1Steps 0x0780 f2 pc2 (by decide) (by decide)
  have hObsM1p : blockObs0 0x0780 mainP3Mac1Steps f2 =
      [mNs 0x0780#32, mNs 0x0782#32, mNs 0x0784#32, mNs 0x0786#32] := by
    simp only [blockObs0, blockObs, mainP3Mac1Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJM1 := xyzzRun_step1 0x0788 2 (.jal .x1 0x264#32) cJM1 fM1p pcM1p
    hC.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJM1, hfJM1Eq⟩ : ∃ s, execXyzzOp cJM1 (.jal .x1 0x264#32) 2 fM1p = s := ⟨_, rfl⟩
  rw [hfJM1Eq] at rJM1
  have hfJM1 : fJM1.pc = 0x09ec#32 ∧ fJM1.getR .x1 = 0x078a#32 ∧ fJM1.getR .x2 = 0x0f58#32 ∧
      fJM1.getR .x10 = 0x0f58#32 + 0x20#32 ∧ fJM1.getR .x11 = 0x0f58#32 + 0x64#32 ∧
      fJM1.getR .x12 = 0x0f58#32 ∧ fJM1.getR .x13 = 0x0f58#32 + 0x20#32 ∧
      FifosEq fJM1 f2 ∧ fJM1.mem = f2.mem := by
    rw [← hfJM1Eq, ← hfM1pEq]
    rcases f2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_2
    dsimp only at pc2; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP3Mac1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_2, BitVec.zero_add, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfM1pEq hfJM1Eq
  rcases hfJM1 with ⟨pcJM1, x1_JM1, x2_JM1, x10_JM1, x11_JM1, x12_JM1, x13_JM1, ffJM1, mJM1⟩
  have hRo2 : FsRodataLoaded f2.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hpr2 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]; exact hro i hi
  have hR2 : memReadWords f2.mem 1007 8 = memReadWords fs.mem 1007 8 :=
    memReadWords_congr_mp fun j hj => hpr2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))
  obtain ⟨fM1, rM1, pcM1, _, x2M1, hTM1Lt, hTM1Mod, hf0M1, f123M1, hprM1⟩ :=
    xyzz_fe_mac_mod_n_spec (fs := fJM1) (useC := true) (clks := cM1) pcJM1 x2_JM1 x1_JM1
      x10_JM1 x11_JM1 x12_JM1 x13_JM1 (by decide) (by rw [ffJM1.1]; exact f0_2)
      (fsReadWords_rodata_slice (mJM1 ▸ hRo2) 8 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun _ => ⟨by decide, by decide, by decide⟩)
      (by rw [show (0x0f58#32 + 0x64#32 : BitVec 32).toNat / 4 = 1007 by decide, mJM1, hR2, hrMem]
          exact Nat.mod_lt _ n256_pos)
      (by rw [show (0x0f58#32 : BitVec 32).toNat / 4 = 982 by decide, mJM1, hD2]; exact hdLt)
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cM1]; rw [List.length_take, List.length_drop, hclks]; decide)
  -- 4. fe_mac_mod_n #2: s = kInvR2 * t * R_n^-1 mod n256 at 1015..1022
  have rM2p := xyzzRun_block_anyClks 0x078a mainP3Mac2Steps cM2p fM1 pcM1
    (by dsimp only [cM2p]; rw [List.length_take, List.length_drop, hclks]; simp [mainP3Mac2Steps])
    rfl hC.2.2.2.2.2.1 (by simp [blockReady0, blockReady, mainP3Mac2Steps, fastOpReady])
  obtain ⟨fM2p, hfM2pEq⟩ : ∃ s, execXyzzBlock0 mainP3Mac2Steps fM1 = s := ⟨_, rfl⟩
  rw [hfM2pEq] at rM2p
  have pcM2p : fM2p.pc = 0x0792#32 := by
    rw [← hfM2pEq]; exact execXyzzBlock0_pc mainP3Mac2Steps 0x078a fM1 pcM1 (by decide) (by decide)
  have hObsM2p : blockObs0 0x078a mainP3Mac2Steps fM1 =
      [mNs 0x078a#32, mNs 0x078c#32, mNs 0x078e#32, mNs 0x0790#32] := by
    simp only [blockObs0, blockObs, mainP3Mac2Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJM2 := xyzzRun_step1 0x0792 2 (.jal .x1 0x25a#32) cJM2 fM2p pcM2p
    hC.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJM2, hfJM2Eq⟩ : ∃ s, execXyzzOp cJM2 (.jal .x1 0x25a#32) 2 fM2p = s := ⟨_, rfl⟩
  rw [hfJM2Eq] at rJM2
  have hfJM2 : fJM2.pc = 0x09ec#32 ∧ fJM2.getR .x1 = 0x0794#32 ∧ fJM2.getR .x2 = 0x0f58#32 ∧
      fJM2.getR .x10 = 0x0f58#32 + 0x84#32 ∧ fJM2.getR .x11 = 0x0f58#32 + 0x40#32 ∧
      fJM2.getR .x12 = 0x0f58#32 + 0x20#32 ∧ fJM2.getR .x13 = 0#32 ∧
      FifosEq fJM2 fM1 ∧ fJM2.mem = fM1.mem := by
    rw [← hfJM2Eq, ← hfM2pEq]
    rcases fM1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2M1
    dsimp only at pcM1; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP3Mac2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2M1, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, by decide,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfM2pEq hfJM2Eq
  rcases hfJM2 with ⟨pcJM2, x1_JM2, x2_JM2, x10_JM2, x11_JM2, x12_JM2, x13_JM2, ffJM2, mJM2⟩
  have hRoM1 : FsRodataLoaded fM1.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hprM1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))
          (Or.inl (by
            rw [BitVec.toNat_ofNat,
              show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide]; omega)), mJM1]
    exact hRo2 i hi
  have hkInvM1 : memReadWords fM1.mem 998 8 = memReadWords fs.mem 998 8 :=
    memReadWords_congr_mp fun j hj => by
      rw [hprM1 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))
            (Or.inr (by
              rw [BitVec.toNat_ofNat,
                show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide]; omega)), mJM1,
        hpr2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))]
  have hkInvLt : ((f600 * mat600.v * (constE0NR2 : Int)).emod (n256 : Int)).toNat < n256 := by
    have hPosI : (0 : Int) < (n256 : Int) := by exact_mod_cast n256_pos
    have hNeI : (n256 : Int) ≠ 0 := by omega
    have hlt := Int.emod_lt_of_pos (f600 * mat600.v * (constE0NR2 : Int)) hPosI
    have hnn := Int.emod_nonneg (f600 * mat600.v * (constE0NR2 : Int)) hNeI
    exact Int.ofNat_lt.mp (by
      rw [show Int.emod _ _ = _ % _ from rfl, Int.toNat_of_nonneg hnn]; exact hlt)
  obtain ⟨fM2, rM2, pcM2, _, x2M2, hSM2Lt, hSM2Mod, hf0M2, f123M2, hprM2⟩ :=
    xyzz_fe_mac_mod_n_spec (fs := fJM2) (useC := false) (clks := cM2) pcJM2 x2_JM2 x1_JM2
      x10_JM2 x11_JM2 x12_JM2 x13_JM2 rfl (by rw [ffJM2.1]; exact hf0M1)
      (fsReadWords_rodata_slice (mJM2 ▸ hRoM1) 8 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun h => by cases h)
      (by rw [show (0x0f58#32 + 0x40#32 : BitVec 32).toNat / 4 = 998 by decide, mJM2, hkInvM1,
            hkInvMem]; exact hkInvLt)
      (by rw [show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide, mJM2]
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
          show (0x0f58#32 : BitVec 32).toNat / 4 = 982 by decide, mJM1, hZ2, hR2, hrMem, hD2]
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
          show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide, mJM2, hkInvM1, hkInvMem]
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
                  show (0x0f58#32 + 0x84#32 : BitVec 32).toNat / 4 = 1015 by decide]; omega)), mJM2,
          hprM1 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))
              (Or.inr (by
                rw [BitVec.toNat_ofNat,
                  show (0x0f58#32 + 0x20#32 : BitVec 32).toNat / 4 = 990 by decide]; omega)), mJM1,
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
      (by rw [hObsM1p, hObsM2p,
            show fastOpObs 0x0788#32 (.jal .x1 0x264#32) fM1p = mNs 0x0788#32 from rfl,
            show fastOpObs 0x0792#32 (.jal .x1 0x25a#32) fM2p = mNs 0x0792#32 from rfl]
          simp only [List.append_assoc, List.cons_append, List.nil_append])
      hSp.symm
  exact ⟨fM2, hfull, pcM2, x2M2, hf0M2,
    by rw [f123M2.1, ffJM2.2.1, f123M1.1, ffJM1.2.1]; exact f1_2,
    by rw [f123M2.2.1, ffJM2.2.2.1, f123M1.2.1, ffJM1.2.2.1]; exact f2_2,
    by rw [f123M2.2.2, ffJM2.2.2.2, f123M1.2.2, ffJM1.2.2.2]; exact f3_2,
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
  have hC := mainP3_certs
  obtain ⟨fM2, rMac, pcM2, x2M2, hf0M2, hf1M2, hf2M2, hf3M2, hrWsEq, hsWsEq⟩ :=
    main_p3a_mac (clks := cMac) hpc hsp hf0 hf1 hf2 hf3 hro hdL hzL hk1 hkLt hdLt h600
      hkInvMem hrMem hClkMem (by simp [cMac, hclks])
  have hcCOL : cCO.length = 7 := by
    dsimp only [cCO]; rw [List.length_take, List.length_drop, hclks]; decide
  have rCO := xyzzRun_block 0x0794 mainP3ClkOutSteps cCO fM2 pcM2
    (by simp [hcCOL, mainP3ClkOutSteps]) hC.2.2.2.2.2.2.2.1 (by
      match cCO, hcCOL with
      | [a0, a1, a2, a3, a4, a5, a6], _ =>
        rcases fM2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, ⟨f3_,
          _⟩⟩
        dsimp only at hf3M2; subst f3_
        simp only [blockReady, mainP3ClkOutSteps, execXyzzOp, fastOpReady, XyzzFastState.setR,
          XyzzFastState.getFifo, BioFifo.readable]
        exact ⟨trivial, by simp, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  obtain ⟨fCO, hfCOEq⟩ : ∃ s, execXyzzBlock cCO mainP3ClkOutSteps fM2 = s := ⟨_, rfl⟩
  rw [hfCOEq] at rCO
  have hObsCO : blockObs 0x0794 cCO mainP3ClkOutSteps fM2 =
      [ mNs 0x0794#32, mNs 0x0796#32, mNs 0x0798#32, mNs 0x079a#32
      , mNs 0x079c#32, mNs 0x079e#32, mNs 0x07a0#32 ] := by
    match cCO, hcCOL with
    | [a0, a1, a2, a3, a4, a5, a6], _ =>
      simp only [blockObs, mainP3ClkOutSteps, fastOpObs, mNs]
  let cycVal : BitVec 32 :=
    ((((0#2 : BitVec 2) ++ clks[5774]'(by omega)) - ((0#2 : BitVec 2) ++ startClk)) <<< 2) >>> 2
  have hfCO : fCO.pc = 0x07a2#32 ∧ fCO.getR .x2 = 0x0f58#32 ∧
      fCO.getR .x10 = BitVec.ofNat 32 (4 * 1007) ∧ fCO.getR .x11 = 16#32 ∧
      fCO.getR .x13 = cycVal ∧ fCO.f0.entries = [] ∧ fCO.f1.entries = [] ∧
      fCO.f2.entries = [] ∧ fCO.f3.entries = [] ∧ fCO.mem = fM2.mem := by
    rw [← hfCOEq]
    have h0eq : cCO[0]'(by omega) = clks[5774]'(by omega) := by simp [cCO]
    match hco : cCO, hcCOL with
    | [a0, a1, a2, a3, a4, a5, a6], _ =>
      have ha0 : a0 = clks[5774]'(by omega) := by simpa [hco] using h0eq
      rcases fM2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
        ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
      dsimp only at pcM2 hf0M2 hf1M2 hf2M2 hf3M2; subst pc_ f0_ f1_ f2_ f3_
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2M2
      simp only [execXyzzBlock, mainP3ClkOutSteps, execXyzzOp, XyzzFastState.getR,
        XyzzFastState.setR, XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.pop,
        SReg.toReg, BioRegs.get, BioRegs.set, x2M2, ha0, cycVal]
      exact ⟨by decide, trivial, by decide, by decide, trivial, trivial, trivial, trivial, trivial,
        trivial⟩
  clear hfCOEq
  rcases hfCO with ⟨pcCO, x2CO, x10CO, x11CO, x13CO, f0CO, f1CO, f2CO, f3CO, mCO⟩
  let rOutWs := xyzzNatToWords32 8 (xyzzExpectedRNat k)
  have hElemR : ∀ (i : Nat) (hi : i < 8), fM2.mem (BitVec.ofNat 10 (1007 + i)) =
      rOutWs[i]'(by rw [xyzzNatToWords32_length]; exact hi) := fun i hi => by
    have hGet := congrArg (fun l => l[i]?) hrWsEq
    have hG : (memReadWords fM2.mem 1007 8)[i]? = some (fM2.mem (BitVec.ofNat 10 (1007 + i))) := by
      have : ∀ (m : BitVec 10 → BitVec 32) (b l k : Nat), k < l →
          (memReadWords m b l)[k]? = some (m (BitVec.ofNat 10 (b + k))) := by
        intro m b l; induction l generalizing b with
        | zero => intro k hk; omega
        | succ l' ih =>
          intro k hk; cases k with
          | zero => simp [memReadWords]
          | succ k' =>
            simp only [memReadWords, List.getElem?_cons_succ]
            rw [ih (b + 1) k' (by omega), show b + 1 + k' = b + (k' + 1) by omega]
      exact this fM2.mem 1007 8 i hi
    rw [hG, List.getElem?_eq_getElem (by rw [xyzzNatToWords32_length]; exact hi)] at hGet
    exact Option.some.inj hGet
  have hROutLp : ∀ n : Nat, n ≤ 8 →
      ∀ {cs : List (BitVec 30)}, cs.length = 5 * n →
      ∃ fn : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => blockPcs 0x07a2 mainP3OutBodySteps ++ [0x07aa#32])
          ((List.range n).flatMap fun i =>
            [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (1007 + i)))
            , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32, mNs 0x07aa#32 ]) fCO cs fn ∧
        fn.pc = 0x07a2#32 ∧ fn.getR .x2 = 0x0f58#32 ∧
        fn.getR .x10 = BitVec.ofNat 32 (4 * (1007 + n)) ∧
        fn.getR .x11 = BitVec.ofNat 32 (16 - n) ∧ fn.getR .x13 = cycVal ∧
        fn.f0.entries = [] ∧ fn.f1.entries = [] ∧
        fn.f2.entries = rOutWs.take n ∧ fn.f3.entries = [] ∧ fn.mem = fM2.mem := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨fCO, XyzzRun.refl fCO, pcCO, x2CO, x10CO, x11CO, x13CO, f0CO, f1CO,
          by rw [f2CO]; simp, f3CO, mCO⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (5 * i); let cb := (cs.drop (5 * i)).take 4
      let cbr := cs[5 * i + 4]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (5 * i) := (List.take_append_drop (5 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (5 * i + 4) := by rw [xyzz_drop_cut cs (5 * i) 4]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (5 * i + 4) (by omega),
                List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, x13i, f0i, f1i, f2i, f3i, mi⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have haN : (BitVec.ofNat 32 (4 * (1007 + i))).toNat = 4 * (1007 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (1007 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      simp only [BitVec.add_zero] at hEx
      have hF2Len : (rOutWs.take i).length < bioFifoDepth := by
        rw [List.length_take, xyzzNatToWords32_length]; unfold bioFifoDepth; omega
      have rB := xyzzRun_block_anyClks 0x07a2 mainP3OutBodySteps cb fi pci
        (by
          dsimp only [cb]; rw [List.length_take, List.length_drop, hL]; simp [mainP3OutBodySteps]
          omega)
        rfl hC.2.2.2.2.2.2.2.2.1 (by
          rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
            _, _, ⟨f2_, _⟩, _⟩
          dsimp only at f2i; subst f2_
          simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
          simp only [blockReady0, blockReady, mainP3OutBodySteps, List.length_cons, List.length_nil,
            List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
            XyzzFastState.getFifo, BioFifo.writable, SReg.toReg, BioRegs.get, BioRegs.set,
            x10i, BitVec.add_zero]
          exact ⟨⟨hEx.1, hEx.2.1⟩, decide_eq_true hF2Len, trivial, trivial, trivial⟩)
      obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzBlock0 mainP3OutBodySteps fi = s := ⟨_, rfl⟩
      rw [hfbEq] at rB
      have pcb : fb.pc = 0x07aa#32 := by
        rw [← hfbEq]; exact execXyzzBlock0_pc mainP3OutBodySteps 0x07a2 fi pci (by decide)
          (by decide)
      have hObsB : blockObs0 0x07a2 mainP3OutBodySteps fi =
          [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (1007 + i)))
          , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32 ] := by
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
        simp only [blockObs0, blockObs, mainP3OutBodySteps, List.length_cons, List.length_nil,
          List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get,
          x10i, BitVec.add_zero, mLd, mNs]
      have hinc10 : BitVec.ofNat 32 (4 * (1007 + i)) + 4#32 =
          BitVec.ofNat 32 (4 * (1007 + (i + 1))) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, haN, BitVec.toNat_ofNat]; omega
      have hdec11 : BitVec.ofNat 32 (16 - i) + 0xffffffff#32 = BitVec.ofNat 32 (16 - (i + 1)) := by
        apply BitVec.eq_of_toNat_eq
        have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
        rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hidx : (BitVec.ofNat 32 (4 * (1007 + i))).toNat / 4 = 1007 + i := by rw [haN]; omega
      have hfb : fb.getR .x2 = 0x0f58#32 ∧ fb.getR .x10 = BitVec.ofNat 32 (4 * (1007 + (i + 1))) ∧
          fb.getR .x11 = BitVec.ofNat 32 (16 - (i + 1)) ∧ fb.getR .x13 = cycVal ∧
          fb.f0.entries = [] ∧ fb.f1.entries = [] ∧ fb.f2.entries = rOutWs.take (i + 1) ∧
          fb.f3.entries = [] ∧ fb.mem = fM2.mem := by
        rw [← hfbEq]
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
          ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
        dsimp only at f0i f1i f2i f3i mi; subst f0_ f1_ f2_ f3_
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2i x10i x11i x13i
        simp only [execXyzzBlock0, execXyzzBlock, mainP3OutBodySteps, List.length_cons,
          List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable, BioFifo.push,
          SReg.toReg, BioRegs.get, BioRegs.set, x2i, x10i, x11i, x13i, BitVec.add_zero, hEx.2.2,
          hidx, Nat.zero_div, Nat.add_zero, hinc10, hdec11, mi, hElemR i (by omega)]
        refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_, trivial, trivial⟩
        simp only [hF2Len, decide_true, ↓reduceIte]
        rw [List.take_succ_eq_append_getElem (by rw [xyzzNatToWords32_length]; omega)]
      clear hfbEq
      rcases hfb with ⟨x2b, x10b, x11b, x13b, f0b, f1b, f2b, f3b, mb⟩
      have rBr := xyzzRun_step1 0x07aa 2 (.bne .x11 .x0 0xfffffff8#32) cbr fb pcb
        hC.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff8#32) 2 fb =
          { fb with pc := 0x07a2#32 } := by
        have hx11' : fb.regs.X11 = BitVec.ofNat 32 (16 - (i + 1)) := x11b
        have hne : BitVec.ofNat 32 (15 - i) ≠ 0#32 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this; omega
        simp [execXyzzOp, pcb, hx11', XyzzFastState.getR, SReg.toReg, BioRegs.get, hne]
      rw [hBrEq] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x07a2 mainP3OutBodySteps ++ [0x07aa#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mLd 0x07a2#32 (BitVec.ofNat 32 (4 * (1007 + j)))
            , mNs 0x07a4#32, mNs 0x07a6#32, mNs 0x07a8#32, mNs 0x07aa#32 ]) fCO cs
          { fb with pc := 0x07a2#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [hObsB, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]; simp [fastOpObs, mLd, mNs, List.append_assoc])
          hSc.symm
      exact ⟨{ fb with pc := 0x07a2#32 }, hrun, rfl, x2b, x10b, x11b, x13b, f0b, f1b, f2b, f3b, mb⟩
  obtain ⟨fEnd, rRO, pcEnd, x2End, x10End, x11End, x13End, f0End, f1End, f2End, f3End, mEnd⟩ :=
    hROutLp 8 (Nat.le_refl _) (cs := cRO) (by dsimp only [cRO]; rw [List.length_drop, hclks])
  simp only [List.take_of_length_le
    (by rw [xyzzNatToWords32_length]; exact Nat.le_refl 8 : rOutWs.length ≤ 8)] at f2End
  have hfull : XyzzRun mainP3aPcs mainP3aObs fs clks fEnd :=
    xyzzRun_cast ((rMac.trans rCO).trans rRO)
      (by simp only [mainP3aPcs, List.append_assoc])
      (by rw [hObsCO]; simp only [mainP3aObs, List.append_assoc])
      hSp.symm
  exact ⟨fEnd, hfull, pcEnd, x2End, x10End, x11End, x13End, f0End, f1End, f2End, f3End,
    by rw [mEnd]; exact hsWsEq⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
