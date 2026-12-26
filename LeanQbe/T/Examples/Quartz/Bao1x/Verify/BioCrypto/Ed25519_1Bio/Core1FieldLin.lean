/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1Util

/-!
# Linear Prime-Field Subroutines of `ed25519_1core` (`Ed25519_1Bio.Core1FieldLin`)

Assembly-level `Core1Pure` verification on `ImageDataEd25519.ed25519_1core` for:
1. `fe_add` & `fe_dbl` (`0x006..0x070`, 0-mis32 Duff's-2x pre-fold, preserving `a0, a1, a2`),
2. `fe_sub` (`0x074..0x0d8` + `.Laddsub_ret`, 0-mis32 Duff's-2x pre-fold, preserving `a0, a1, a2`),
3. `.Lfrz_cmov_call` (`0x75c..0x772`) & `fe_freeze` (`0x70a..0x75a`, canonical `< p25519`).

All three work for **unrestricted 256-bit 8-word inputs** (`< 2^256`) and arbitrary in-place
or disjoint slot aliasing (`SlotCompat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-- Two 8-word slots are either identical (in-place) or completely disjoint. -/
def SlotCompat (a b : Nat) : Prop := a = b ∨ a + 8 ≤ b ∨ b + 8 ≤ a

theorem slotCompat_ne_lt {a b j k : Nat} (h : SlotCompat a b) (hj : j < k) (hk : k < 8) :
    a + j ≠ b + k := by
  rcases h with rfl | h1 | h2 <;> omega

/-! ## 1. `fe_add` & `fe_dbl` -/

/-- Closed PC trace of `fe_add` (`0x008..0x070`, 107 instructions) and `fe_dbl`. -/
def feAddPcs : List (BitVec 32) :=
  fastBlockPcs core1AddPreBlk ++ [0x00000032#32] ++
  fastBlockPcs core1AddStep1Blk ++ [0x00000064#32] ++
  (List.range 3).flatMap (fun _ => fastBlockPcs core1AddFullBlk ++ [0x00000064#32]) ++
  fastBlockPcs core1AddPostBlk ++ [0x00000070#32]

def feDblPcs : List (BitVec 32) := [0x00000006#32] ++ feAddPcs

private def addStepOps (off : BitVec 32) : List FastOp :=
  [.lw .x13 .x11 off, .lw .x14 .x12 off, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
   .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 off, .add .x5 .x5 .x9]

theorem setR_with_pc (fs : FastState) (p : BitVec 32) (rd : SReg) (v : BitVec 32) :
    ({ fs with pc := p } : FastState).setR rd v = { fs.setR rd v with pc := p } := by
  cases rd <;> rfl

theorem writeMem_with_pc (fs : FastState) (p : BitVec 32) (a : BitVec 10) (v : BitVec 32) :
    ({ fs with pc := p } : FastState).writeMem a v = { fs.writeMem a v with pc := p } := rfl

theorem getFifo_with_pc (fs : FastState) (p : BitVec 32) (fid : FifoId) :
    ({ fs with pc := p } : FastState).getFifo fid = fs.getFifo fid := by
  rcases fid with ⟨v, hv⟩
  match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem setFifo_with_pc (fs : FastState) (p : BitVec 32) (fid : FifoId) (f : BioFifo) :
    ({ fs with pc := p } : FastState).setFifo fid f = { fs.setFifo fid f with pc := p } := by
  rcases fid with ⟨v, hv⟩
  match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem execOpPure_with_pc (op : FastOp) (fs : FastState) (p : BitVec 32) :
    execOpPure op { fs with pc := p } = { execOpPure op fs with pc := p } := by
  cases op <;> dsimp only [execOpPure] <;>
    simp only [setR_with_pc, writeMem_with_pc, setFifo_with_pc,
      getR_with_pc, getFifo_with_pc] <;> rfl

theorem execOpsPure_with_pc (ops : List FastOp) (fs : FastState) (p : BitVec 32) :
    execOpsPure ops { fs with pc := p } = { execOpsPure ops fs with pc := p } := by
  induction ops generalizing fs with
  | nil => rfl
  | cons op rest ih => simp only [execOpsPure, execOpPure_with_pc, ih]

theorem opsReady_with_pc (img : Nat) (ops : List FastOp) (fs : FastState) (p : BitVec 32) :
    opsReady img ops { fs with pc := p } ↔ opsReady img ops fs := by
  induction ops generalizing fs with
  | nil => rfl
  | cons op rest ih =>
    simp only [opsReady, execOpPure_with_pc, ih]
    have hop : fastOpReady img op { fs with pc := p } ↔ fastOpReady img op fs := by
      cases op <;> dsimp only [fastOpReady] <;> simp only [getR_with_pc, getFifo_with_pc]
    rw [hop]

private theorem execOpsPure_addStep (s : FastState) (dW s1W s2W idx : Nat) (off : BitVec 32)
    (hoff : off = BitVec.ofNat 32 (4 * idx))
    (ha0 : s.getR .x10 = BitVec.ofNat 32 (4 * dW))
    (ha1 : s.getR .x11 = BitVec.ofNat 32 (4 * s1W))
    (ha2 : s.getR .x12 = BitVec.ofNat 32 (4 * s2W))
    (hdLo : 966 ≤ dW + idx) (hdHi : dW + idx < 1024)
    (hs1Hi : s1W + idx < 1024) (hs2Hi : s2W + idx < 1024)
    (hcin : (s.getR .x5).toNat ≤ 57) :
    let s' := execOpsPure (addStepOps off) s
    opsReady ed25519_1core.imageBytes (addStepOps off) s ∧
    (s'.getR .x5).toNat ≤ 2 ∧
    (s'.mem (BitVec.ofNat 10 (dW + idx))).toNat + 2 ^ 32 * (s'.getR .x5).toNat =
      (s.mem (BitVec.ofNat 10 (s1W + idx))).toNat +
      (s.mem (BitVec.ofNat 10 (s2W + idx))).toNat + (s.getR .x5).toNat ∧
    (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (dW + idx) → s'.mem a = s.mem a) ∧
    (∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x5 → r ≠ .x9 → s'.getR r = s.getR r) ∧
    s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  subst hoff
  have h1 := extractWordIdx_add s1W idx hs1Hi
  have h2 := extractWordIdx_add s2W idx hs2Hi
  have hd := extractWordIdx_add dW idx hdHi
  have hlw1 := bv32_lw_ready s1W (4 * idx) (by omega) (by omega)
  have hlw2 := bv32_lw_ready s2W (4 * idx) (by omega) (by omega)
  have hswOk :=
    bv32_sw_ready dW (4 * idx) (by rw [core1_imageBytes_eq]; omega) (by omega) (by omega)
  have hExact := feAdd_step_exact (s.mem (BitVec.ofNat 10 (s1W + idx)))
    (s.mem (BitVec.ofNat 10 (s2W + idx))) (s.getR .x5) hcin
  dsimp only [addStepOps, opsReady, execOpsPure, execOpPure, fastOpReady]
  simp only [core1_getR_setR_ite, getR_writeMem, core1_mem_writeMem_ite, mem_setR,
    f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
    reduceCtorEq, ↓reduceIte, ha0, ha1, ha2, h1, h2, hd, hlw1.1, hlw1.2, hlw2.1, hlw2.2,
    hswOk.1, hswOk.2.1, hswOk.2.2, true_and, and_true]
  refine ⟨hExact.1, hExact.2, fun a hne => by simp [hne], fun r h13 h14 h5 h9 => ?_⟩
  simp [h13, h14, h5, h9]

private noncomputable def feAddPrefix (m : BitVec 10 → BitVec 32) (w k : Nat) : Nat :=
  limbs32Val ((List.range k).map fun i => m (BitVec.ofNat 10 (w + i)))

private def FeAddInv (fs : FastState) (dstW src1W src2W : Nat) (lo7 fold : BitVec 32)
    (j : Nat) (s : FastState) : Prop :=
  j ≤ 3 ∧
  s.pc = BitVec.ofNat 32 (if j = 3 then 0x066 else 0x034) ∧
  s.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 2 * j + 1)) ∧
  s.getR .x11 = BitVec.ofNat 32 (4 * (src1W + 2 * j + 1)) ∧
  s.getR .x12 = BitVec.ofNat 32 (4 * (src2W + 2 * j + 1)) ∧
  s.getR .x8 = BitVec.ofNat 32 (3 - j) ∧
  s.getR .x15 = lo7 ∧
  (s.getR .x5).toNat ≤ 2 ∧
  feAddPrefix s.mem dstW (2 * j + 1) + 2 ^ (32 * (2 * j + 1)) * (s.getR .x5).toNat =
    feAddPrefix fs.mem src1W (2 * j + 1) + feAddPrefix fs.mem src2W (2 * j + 1) + 19 * fold.toNat ∧
  (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + (2 * j + 1) ≤ a.toNat → s.mem a = fs.mem a) ∧
  s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
  s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = fs.getR .x27 ∧
  s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3

private theorem core1_fe_add_loop_step (cid : CoreId) (fs : FastState)
    (dstW src1W src2W : Nat) (lo7 fold : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs1Hi : src1W + 8 ≤ 1024) (hs2Hi : src2W + 8 ≤ 1024)
    (hc1 : SlotCompat dstW src1W) (hc2 : SlotCompat dstW src2W)
    (j : Nat) (s : FastState) (hjLt : j < 3)
    (hInv : FeAddInv fs dstW src1W src2W lo7 fold j s) :
    ∃ s', Core1Pure cid (fastBlockPcs core1AddFullBlk ++ [0x00000064#32]) s s' ∧
      FeAddInv fs dstW src1W src2W lo7 fold (j + 1) s' := by
  rcases hInv with ⟨_, hspc, hs10, hs11, hs12, hs8, hs15, hs5le, hpsum, hfm, hs2, hs1, hs26,
    hs27, hsf0, hsf1, hsf2, hsf3⟩
  have hpc0 : s.pc = BitVec.ofNat 32 0x034 := by simp [show j ≠ 3 by omega] at hspc; exact hspc
  have hOpsFull : stripNops (core1AddFullBlk.map fun e => e.2.1) =
      addStepOps 0#32 ++ (addStepOps 4#32 ++
        [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
          .addi .x8 .x8 0xffffffff#32]) :=
    core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.1
  have hA :=
    execOpsPure_addStep s (dstW + 2 * j + 1) (src1W + 2 * j + 1) (src2W + 2 * j + 1) 0 0#32 rfl
    hs10 hs11 hs12 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨sa, hsa⟩ : ∃ x, x = execOpsPure (addStepOps 0#32) s := ⟨_, rfl⟩
  rw [← hsa] at hA
  have hB :=
    execOpsPure_addStep sa (dstW + 2 * j + 1) (src1W + 2 * j + 1) (src2W + 2 * j + 1) 1 4#32 rfl
    ((hA.2.2.2.2.1 .x10 (by decide) (by decide) (by decide) (by decide)).trans hs10)
    ((hA.2.2.2.2.1 .x11 (by decide) (by decide) (by decide) (by decide)).trans hs11)
    ((hA.2.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide)).trans hs12)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨sb, hsb⟩ : ∃ x, x = execOpsPure (addStepOps 4#32) sa := ⟨_, rfl⟩
  rw [← hsb] at hB
  have hRfull : opsReady ed25519_1core.imageBytes
      (addStepOps 0#32 ++ (addStepOps 4#32 ++
        [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
          .addi .x8 .x8 0xffffffff#32])) s := by
    rw [opsReady_append, ← hsa, opsReady_append, ← hsb]
    exact ⟨hA.1, hB.1, by simp [opsReady, fastOpReady]⟩
  have hExecB := Core1Pure.of_straight cid core1AddFullBlk 0x034 0x064 _ s
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.1 hOpsFull hpc0 hRfull
  rw [execOpsPure_append, ← hsa, execOpsPure_append, ← hsb] at hExecB
  obtain ⟨sc, hsc⟩ : ∃ x, x = execOpsPure [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
      .addi .x12 .x12 8#32, .addi .x8 .x8 0xffffffff#32] sb := ⟨_, rfl⟩
  rw [← hsc] at hExecB
  have hp10 : BitVec.ofNat 32 (4 * (dstW + 2 * j + 1)) + 8#32 =
    BitVec.ofNat 32 (4 * (dstW + 2 * (j + 1) + 1)) := by
    simpa [show dstW + 2 * j + 1 + 2 =
      dstW + 2 * (j + 1) + 1 by omega] using bv32_ptr_add (dstW + 2 * j + 1) 2 (by omega)
  have hp11 : BitVec.ofNat 32 (4 * (src1W + 2 * j + 1)) + 8#32 =
    BitVec.ofNat 32 (4 * (src1W + 2 * (j + 1) + 1)) := by
    simpa [show src1W + 2 * j + 1 + 2 =
      src1W + 2 * (j + 1) + 1 by omega] using bv32_ptr_add (src1W + 2 * j + 1) 2 (by omega)
  have hp12 : BitVec.ofNat 32 (4 * (src2W + 2 * j + 1)) + 8#32 =
    BitVec.ofNat 32 (4 * (src2W + 2 * (j + 1) + 1)) := by
    simpa [show src2W + 2 * j + 1 + 2 =
      src2W + 2 * (j + 1) + 1 by omega] using bv32_ptr_add (src2W + 2 * j + 1) 2 (by omega)
  have h8' : BitVec.ofNat 32 (3 - j) + 0xffffffff#32 = BitVec.ofNat 32 (3 - (j + 1)) := by
    exact bv32_dec_ofNat _ _ (by omega) (by omega)
  have hscR : ∀ r, sc.getR r =
      if r = .x8 then BitVec.ofNat 32 (3 - (j + 1))
      else if r = .x12 then BitVec.ofNat 32 (4 * (src2W + 2 * (j + 1) + 1))
      else if r = .x11 then BitVec.ofNat 32 (4 * (src1W + 2 * (j + 1) + 1))
      else if r = .x10 then BitVec.ofNat 32 (4 * (dstW + 2 * (j + 1) + 1))
      else sb.getR r := fun r => by
    rw [hsc]; dsimp only [execOpsPure, execOpPure]
    have hb10 := (hB.2.2.2.2.1 .x10 (by decide) (by decide) (by decide) (by decide)).trans
      ((hA.2.2.2.2.1 .x10 (by decide) (by decide) (by decide) (by decide)).trans hs10)
    have hb11 := (hB.2.2.2.2.1 .x11 (by decide) (by decide) (by decide) (by decide)).trans
      ((hA.2.2.2.2.1 .x11 (by decide) (by decide) (by decide) (by decide)).trans hs11)
    have hb12 := (hB.2.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide)).trans
      ((hA.2.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide)).trans hs12)
    have hb8 := (hB.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide)).trans
      ((hA.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide)).trans hs8)
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hb10, hb11, hb12, hb8, hp10, hp11,
      hp12, h8']
  have hscM : sc.mem = sb.mem := by
    rw [hsc]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have hBr :=
    Core1Pure.of_step cid 0x064 (.bne .x8 .x0 0xffffffd0#32) 2
      { sc with pc := BitVec.ofNat 32 0x064 }
    core1_util_ctrl_cert.2.2.1
    rfl rfl trivial
  have hBrEq : execFastOp cid {} (.bne .x8 .x0 0xffffffd0#32) 2
    { sc with pc := BitVec.ofNat 32 0x064 } =
      { sc with pc := BitVec.ofNat 32 (if j + 1 = 3 then 0x066 else 0x034) } := by
    dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, hscR .x8, core1_getR_x0]
    by_cases hlast : j + 1 = 3
    · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases sc; rfl
    · have hne : BitVec.ofNat 32 (3 - (j + 1)) ≠ 0#32 := fun he => by
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
      cases sc; rfl
  rw [hBrEq] at hBr
  -- Combine limbs `(2j+1)` and `(2j+2)` into `feAddPrefix`!
  have hKeep : ∀ r,
    r ≠ .x13 → r ≠ .x14 → r ≠ .x5 → r ≠ .x9 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      sc.getR r = s.getR r := fun r h13 h14 h5 h9 h8 h10 h11 h12 => by
    rw [hscR r]; simp only [h8, h10, h11, h12, ↓reduceIte]
    exact (hB.2.2.2.2.1 r h13 h14 h5 h9).trans (hA.2.2.2.2.1 r h13 h14 h5 h9)
  have hneAt : ∀ x y, x < 1024 → y < 1024 → x ≠ y → BitVec.ofNat 10 x ≠ BitVec.ofNat 10 y :=
    fun x y hx hy hne he => by
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this; omega
  have hStepSum : feAddPrefix sc.mem dstW (2 * (j + 1) + 1) +
    2 ^ (32 * (2 * (j + 1) + 1)) * (sc.getR .x5).toNat =
      feAddPrefix fs.mem src1W (2 * (j + 1) + 1) + feAddPrefix fs.mem src2W (2 * (j + 1) + 1) +
        19 * fold.toNat := by
    have hps : ∀ m w k,
      feAddPrefix m w (k + 1) =
      feAddPrefix m w k + 2 ^ (32 * k) * (m (BitVec.ofNat 10 (w + k))).toNat := by
      intro m w k
      dsimp only [feAddPrefix]
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, limbs32Val_append,
        List.length_map, List.length_range]
      dsimp only [limbs32Val]; simp
    have hsc_lo : feAddPrefix sc.mem dstW (2 * j + 1) = feAddPrefix s.mem dstW (2 * j + 1) := by
      dsimp only [feAddPrefix]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [hscM, hB.2.2.2.1 _ (hneAt _ _ (by omega) (by omega) (by omega)),
        hA.2.2.2.1 _ (hneAt _ _ (by omega) (by omega) (by omega))]
    have hsc_k1 : sc.mem (BitVec.ofNat 10 (dstW + (2 * j + 1))) =
      sa.mem (BitVec.ofNat 10 (dstW + 2 * j + 1 + 0)) := by
      rw [hscM, hB.2.2.2.1 _ (hneAt _ _ (by omega) (by omega) (by omega))]
      rw [show dstW + (2 * j + 1) = dstW + 2 * j + 1 + 0 by omega]
    have hsc_k2 : sc.mem (BitVec.ofNat 10 (dstW + (2 * j + 2))) =
      sb.mem (BitVec.ofNat 10 (dstW + 2 * j + 1 + 1)) := by
      rw [hscM, show dstW + (2 * j + 2) = dstW + 2 * j + 1 + 1 by omega]
    have hs1_k1 : s.mem (BitVec.ofNat 10 (src1W + 2 * j + 1 + 0)) =
      fs.mem (BitVec.ofNat 10 (src1W + (2 * j + 1))) := by
      rw [show src1W + 2 * j + 1 + 0 = src1W + (2 * j + 1) by omega]
      refine hfm _ ?_
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src1W + (2 * j + 1) < 1024)]
      rcases hc1 with rfl | h1 | h2 <;> omega
    have hs2_k1 : s.mem (BitVec.ofNat 10 (src2W + 2 * j + 1 + 0)) =
      fs.mem (BitVec.ofNat 10 (src2W + (2 * j + 1))) := by
      rw [show src2W + 2 * j + 1 + 0 = src2W + (2 * j + 1) by omega]
      refine hfm _ ?_
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src2W + (2 * j + 1) < 1024)]
      rcases hc2 with rfl | h1 | h2 <;> omega
    have hs1_k2 : sa.mem (BitVec.ofNat 10 (src1W + 2 * j + 1 + 1)) =
      fs.mem (BitVec.ofNat 10 (src1W + (2 * j + 2))) := by
      rw [hA.2.2.2.1 _ (hneAt _ _ (by omega) (by omega) (by rcases hc1 with rfl | h1 | h2 <;>
        omega)),
        show src1W + 2 * j + 1 + 1 = src1W + (2 * j + 2) by omega]
      refine hfm _ ?_
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src1W + (2 * j + 2) < 1024)]
      rcases hc1 with rfl | h1 | h2 <;> omega
    have hs2_k2 : sa.mem (BitVec.ofNat 10 (src2W + 2 * j + 1 + 1)) =
      fs.mem (BitVec.ofNat 10 (src2W + (2 * j + 2))) := by
      rw [hA.2.2.2.1 _ (hneAt _ _ (by omega) (by omega) (by rcases hc2 with rfl | h1 | h2 <;>
        omega)),
        show src2W + 2 * j + 1 + 1 = src2W + (2 * j + 2) by omega]
      refine hfm _ ?_
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src2W + (2 * j + 2) < 1024)]
      rcases hc2 with rfl | h1 | h2 <;> omega
    have hAeq := hA.2.2.1; rw [hs1_k1, hs2_k1] at hAeq
    have hBeq := hB.2.2.1; rw [hs1_k2, hs2_k2] at hBeq
    have hsc5 : sc.getR .x5 = sb.getR .x5 := by rw [hscR .x5]; rfl
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, hps sc.mem dstW (2 * j + 2),
      hps fs.mem src1W (2 * j + 2), hps fs.mem src2W (2 * j + 2),
      show 2 * j + 2 = (2 * j + 1) + 1 by omega, hps sc.mem dstW (2 * j + 1),
      hps fs.mem src1W (2 * j + 1), hps fs.mem src2W (2 * j + 1), hsc_lo, hsc_k1, hsc_k2, hsc5]
    have hpA : 2 ^ (32 * (2 * j + 1)) * 2 ^ 32 = 2 ^ (32 * (2 * j + 1 + 1)) := by
      rw [← Nat.pow_add]; congr 1
    have hpB : 2 ^ (32 * (2 * j + 1 + 1)) * 2 ^ 32 = 2 ^ (32 * (2 * j + 1 + 1 + 1)) := by
      rw [← Nat.pow_add]; congr 1
    have hA' := congrArg (2 ^ (32 * (2 * j + 1)) * ·) hAeq
    have hB' := congrArg (2 ^ (32 * (2 * j + 1 + 1)) * ·) hBeq
    rw [Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _), ← Nat.mul_assoc,
      hpA] at hA'
    rw [Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _), ← Nat.mul_assoc,
      hpB] at hB'
    rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega] at hB'
    omega
  refine ⟨{ sc with pc := BitVec.ofNat 32 (if j + 1 = 3 then 0x066 else 0x034) },
    hExecB.trans hBr, by omega, rfl,
    by rw [getR_with_pc, hscR .x10]; rfl,
    by rw [getR_with_pc, hscR .x11]; rfl,
    by rw [getR_with_pc, hscR .x12]; rfl,
    by rw [getR_with_pc, hscR .x8]; rfl,
    by rw [getR_with_pc,
      hKeep .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hs15,
    by rw [getR_with_pc, hscR .x5]; exact hB.2.1,
    by rw [mem_with_pc, getR_with_pc]; exact hStepSum,
    fun a ha => by
      rw [mem_with_pc, hscM, hB.2.2.2.1 a (fun he => by
        subst he
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : dstW + 2 * j + 1 + 1 < 1024)] at ha
        omega),
        hA.2.2.2.1 a (fun he => by
          subst he
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : dstW + 2 * j + 1 + 0 < 1024)] at ha
          omega)]
      exact hfm a (by omega),
    by rw [getR_with_pc,
      hKeep .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hs2,
    by rw [getR_with_pc,
      hKeep .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hs1,
    by rw [getR_with_pc,
      hKeep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hs26,
    by rw [getR_with_pc,
      hKeep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hs27,
    by rw [f0_with_pc, hsc]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR,
      hB.2.2.2.2.2.1, hA.2.2.2.2.2.1, hsf0],
    by rw [f1_with_pc, hsc]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
      hB.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hsf1],
    by rw [f2_with_pc, hsc]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
      hB.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hsf2],
    by rw [f3_with_pc, hsc]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR,
      hB.2.2.2.2.2.2.2.2, hA.2.2.2.2.2.2.2.2, hsf3]⟩

theorem core1_fe_add_spec (cid : CoreId) (fs : FastState) (dstW src1W src2W : Nat)
    (retPc : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs1Lo : 1 ≤ src1W) (hs1Hi : src1W + 8 ≤ 1024)
    (hs2Lo : 1 ≤ src2W) (hs2Hi : src2W + 8 ≤ 1024)
    (hc1 : SlotCompat dstW src1W) (hc2 : SlotCompat dstW src2W)
    (hpc : fs.pc = 0x00000008#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * src1W))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * src2W))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid feAddPcs fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feAdd (memVal8 fs src1W) (memVal8 fs src2W) ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  -- 1. Prologue (`0x008 -> 0x032`) + jump (`0x032 -> 0x048`)
  have hPreOps := core1_util_ops_cert.2.2.2.2.2.2.2.2.1
  have hPreR : opsReady ed25519_1core.imageBytes
      (stripNops (core1AddPreBlk.map fun e => e.2.1)) fs := by
    rw [hPreOps]; dsimp only [opsReady, execOpPure, fastOpReady]
    have hlw1 := bv32_lw_ready src1W 28 (by omega) rfl
    have hlw2 := bv32_lw_ready src2W 28 (by omega) rfl
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, ha1, ha2,
      hlw1.1, hlw1.2, hlw2.1, hlw2.2, and_self]
  have hPre := Core1Pure.of_straight cid core1AddPreBlk 0x008 0x032 _ fs
    core1_util_tree_cert.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.1 hPreOps hpc (by rw [← hPreOps]; exact hPreR)
  obtain ⟨sp0, hsp0⟩ : ∃ x, x = execOpsPure
      [.lw .x13 .x11 28#32, .lw .x14 .x12 28#32, .add .x15 .x13 .x14,
       .sltu .x5 .x15 .x14, .srli .x13 .x15 31, .slli .x5 .x5 1, .or_ .x5 .x5 .x13,
       .slli .x15 .x15 1, .addi .x9 .x0 19#32, .mul .x5 .x5 .x9, .srli .x15 .x15 1,
       .addi .x10 .x10 0xfffffffc#32, .addi .x11 .x11 0xfffffffc#32,
       .addi .x12 .x12 0xfffffffc#32, .addi .x8 .x0 4#32] fs := ⟨_, rfl⟩
  rw [← hsp0] at hPre
  let a7 := fs.mem (BitVec.ofNat 10 (src1W + 7))
  let b7 := fs.mem (BitVec.ofNat 10 (src2W + 7))
  let fold := ((if a7 + b7 < b7 then 1#32 else 0#32) <<< 1) ||| ((a7 + b7) >>> 31)
  let lo7 := ((a7 + b7) <<< 1) >>> 1
  have hPF : fold.toNat ≤ 3 ∧ lo7.toNat < 2 ^ 31 ∧ (fold * 19#32).toNat = 19 * fold.toNat ∧
      a7.toNat + b7.toNat = lo7.toNat + 2 ^ 31 * fold.toNat := feAdd_prefold_exact a7 b7
  have hi17 : (BitVec.ofNat 32 (4 * src1W) + 28#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src1W + 7) :=
    extractWordIdx_add src1W 7 (by omega)
  have hi27 : (BitVec.ofNat 32 (4 * src2W) + 28#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src2W + 7) :=
    extractWordIdx_add src2W 7 (by omega)
  have hsub1 : ∀ w,
    1 ≤ w → w ≤ 1024 → BitVec.ofNat 32 (4 * w) + 0xfffffffc#32 = BitVec.ofNat 32 (4 * (w - 1)) :=
    fun w h1 h2 => bv32_ptr_sub w 1 h1 h2
  have hsp0R : ∀ r, sp0.getR r =
      if r = .x8 then 4#32
      else if r = .x12 then BitVec.ofNat 32 (4 * (src2W - 1))
      else if r = .x11 then BitVec.ofNat 32 (4 * (src1W - 1))
      else if r = .x10 then BitVec.ofNat 32 (4 * (dstW - 1))
      else if r = .x15 then lo7
      else if r = .x5 then fold * 19#32
      else if r = .x9 then 19#32
      else if r = .x13 then (a7 + b7) >>> 31
      else if r = .x14 then b7
      else fs.getR r := fun r => by
    rw [hsp0]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, core1_getR_x0, reduceCtorEq, ↓reduceIte,
      ha0, ha1, ha2, hi17, hi27, hsub1 dstW (by omega) (by omega),
      hsub1 src1W hs1Lo (by omega), hsub1 src2W hs2Lo (by omega)]
    cases r <;> rfl
  have hsp0M : sp0.mem = fs.mem := by
    rw [hsp0]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have hsp0F : sp0.f0 = fs.f0 ∧ sp0.f1 = fs.f1 ∧ sp0.f2 = fs.f2 ∧ sp0.f3 = fs.f3 := by
    rw [hsp0]
    dsimp only [execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, and_self]
  have hJmp :=
    Core1Pure.of_step cid 0x032 (.jal .x0 0x00000016#32) 2 { sp0 with pc := BitVec.ofNat 32 0x032 }
    core1_util_ctrl_cert.2.1
    rfl rfl trivial
  have hJmpEq : execFastOp cid {} (.jal .x0 0x00000016#32) 2
    { sp0 with pc := BitVec.ofNat 32 0x032 } =
      { sp0 with pc := BitVec.ofNat 32 0x048 } := by
    dsimp only [execFastOp]; cases sp0; rfl
  rw [hJmpEq] at hJmp
  -- 2. First Duff's iteration (`0x048 -> 0x064 -> 0x034`, computes limb 0)
  have hS1ops : stripNops (core1AddStep1Blk.map fun e => e.2.1) =
      addStepOps 4#32 ++ [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
        .addi .x12 .x12 8#32, .addi .x8 .x8 0xffffffff#32] :=
          core1_util_ops_cert.2.2.2.2.2.2.2.2.2.1
  have hStep0 := execOpsPure_addStep sp0 (dstW - 1) (src1W - 1) (src2W - 1) 1 4#32 rfl
    (by rw [hsp0R .x10]; rfl) (by rw [hsp0R .x11]; rfl) (by rw [hsp0R .x12]; rfl)
    (by omega) (by omega) (by omega) (by omega)
    (by simp only [hsp0R .x5, reduceCtorEq, ↓reduceIte, hPF.2.2.1]; have := hPF.1; omega)
  obtain ⟨st0, hst0⟩ : ∃ x, x = execOpsPure (addStepOps 4#32) sp0 := ⟨_, rfl⟩
  rw [← hst0] at hStep0
  have hS1ready : opsReady ed25519_1core.imageBytes
      (addStepOps 4#32 ++ [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
        .addi .x12 .x12 8#32, .addi .x8 .x8 0xffffffff#32])
          { sp0 with pc := BitVec.ofNat 32 0x048 } := by
    rw [opsReady_append, opsReady_with_pc]
    exact ⟨hStep0.1, by simp [opsReady, fastOpReady]⟩
  have hB1 :=
    Core1Pure.of_straight cid core1AddStep1Blk 0x048 0x064 _
      { sp0 with pc := BitVec.ofNat 32 0x048 }
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.1 hS1ops rfl hS1ready
  have hS1eq : execOpsPure (addStepOps 4#32 ++ [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
      .addi .x12 .x12 8#32, .addi .x8 .x8 0xffffffff#32]) { sp0 with pc := BitVec.ofNat 32 0x048 } =
      execOpsPure [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
        .addi .x12 .x12 8#32, .addi .x8 .x8 0xffffffff#32]
          { st0 with pc := BitVec.ofNat 32 0x048 } := by
    rw [execOpsPure_append, execOpsPure_with_pc (addStepOps 4#32) sp0 _, ← hst0]
  rw [hS1eq] at hB1
  obtain ⟨s1, hs1⟩ : ∃ x, x = execOpsPure [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
      .addi .x12 .x12 8#32, .addi .x8 .x8 0xffffffff#32] { st0 with pc := BitVec.ofNat 32 0x048 } :=
        ⟨_, rfl⟩
  rw [← hs1] at hB1
  have h1x8 : s1.getR .x8 = 3#32 := by
    rw [hs1]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_with_pc,
      hStep0.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide), hsp0R .x8]; decide
  have hBr1 :=
    Core1Pure.of_step cid 0x064 (.bne .x8 .x0 0xffffffd0#32) 2
      { s1 with pc := BitVec.ofNat 32 0x064 }
    core1_util_ctrl_cert.2.2.1
    rfl rfl trivial
  have hBr1Eq : execFastOp cid {} (.bne .x8 .x0 0xffffffd0#32) 2
    { s1 with pc := BitVec.ofNat 32 0x064 } =
      { s1 with pc := BitVec.ofNat 32 0x034 } := by
    dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, h1x8, core1_getR_x0]; cases s1; rfl
  rw [hBr1Eq] at hBr1
  -- 3. Remaining 3 iterations (`0x034 -> 0x064 -> 0x034/0x066`, limbs 1..6 in pairs)
  let Inv := FeAddInv fs dstW src1W src2W lo7 fold
  have hInv0 : Inv 0 { s1 with pc := BitVec.ofNat 32 0x034 } := by
    have hs1R : ∀ r, s1.getR r =
        if r = .x8 then 3#32
        else if r = .x12 then BitVec.ofNat 32 (4 * (src2W + 1))
        else if r = .x11 then BitVec.ofNat 32 (4 * (src1W + 1))
        else if r = .x10 then BitVec.ofNat 32 (4 * (dstW + 1))
        else st0.getR r := fun r => by
      rw [hs1]; dsimp only [execOpsPure, execOpPure]
      have ha10 := hStep0.2.2.2.2.1 .x10 (by decide) (by decide) (by decide) (by decide)
      have ha11 := hStep0.2.2.2.2.1 .x11 (by decide) (by decide) (by decide) (by decide)
      have ha12 := hStep0.2.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide)
      have ha8 := hStep0.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide)
      have hp10 : BitVec.ofNat 32 (4 * (dstW - 1)) + 8#32 = BitVec.ofNat 32 (4 * (dstW + 1)) := by
        simpa [show dstW - 1 + 2 = dstW + 1 by omega] using bv32_ptr_add (dstW - 1) 2 (by omega)
      have hp11 : BitVec.ofNat 32 (4 * (src1W - 1)) + 8#32 = BitVec.ofNat 32 (4 * (src1W + 1)) := by
        simpa [show src1W - 1 + 2 = src1W + 1 by omega] using bv32_ptr_add (src1W - 1) 2 (by omega)
      have hp12 : BitVec.ofNat 32 (4 * (src2W - 1)) + 8#32 = BitVec.ofNat 32 (4 * (src2W + 1)) := by
        simpa [show src2W - 1 + 2 = src2W + 1 by omega] using bv32_ptr_add (src2W - 1) 2 (by omega)
      simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_with_pc, ha10, ha11, ha12, ha8,
        hsp0R .x10, hsp0R .x11, hsp0R .x12, hsp0R .x8, hp10, hp11, hp12]
      cases r <;> rfl
    have hs1M : s1.mem = st0.mem := by
      rw [hs1]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
    have hs1F : s1.f0 = fs.f0 ∧ s1.f1 = fs.f1 ∧ s1.f2 = fs.f2 ∧ s1.f3 = fs.f3 := by
      rw [hs1]; dsimp only [execOpsPure, execOpPure]
      simp only [f0_setR, f1_setR, f2_setR, f3_setR,
        hStep0.2.2.2.2.2.1, hStep0.2.2.2.2.2.2.1, hStep0.2.2.2.2.2.2.2.1, hStep0.2.2.2.2.2.2.2.2,
        hsp0F.1, hsp0F.2.1, hsp0F.2.2.1, hsp0F.2.2.2, and_self]
    have h0eq := hStep0.2.2.1
    simp only [show dstW - 1 + 1 = dstW by omega, show src1W - 1 + 1 = src1W by omega,
      show src2W - 1 + 1 = src2W by omega, hsp0M, hsp0R .x5, reduceCtorEq, ↓reduceIte,
        hPF.2.2.1] at h0eq
    refine ⟨by decide, rfl, by rw [getR_with_pc, hs1R .x10]; rfl,
      by rw [getR_with_pc, hs1R .x11]; rfl, by rw [getR_with_pc, hs1R .x12]; rfl,
      by rw [getR_with_pc, hs1R .x8]; rfl,
      by simp only [getR_with_pc, hs1R .x15, reduceCtorEq,
        ↓reduceIte]; rw [hStep0.2.2.2.2.1 .x15 (by decide) (by decide) (by decide) (by decide),
        hsp0R .x15]; rfl,
      by rw [getR_with_pc, hs1R .x5]; exact hStep0.2.1,
      ?_, ?_,
      by simp only [getR_with_pc, hs1R .x2, reduceCtorEq,
        ↓reduceIte]; rw [hStep0.2.2.2.2.1 .x2 (by decide) (by decide) (by decide) (by decide),
        hsp0R .x2]; rfl,
      by simp only [getR_with_pc, hs1R .x1, reduceCtorEq,
        ↓reduceIte]; rw [hStep0.2.2.2.2.1 .x1 (by decide) (by decide) (by decide) (by decide),
        hsp0R .x1]; rfl,
      by simp only [getR_with_pc, hs1R .x26, reduceCtorEq,
        ↓reduceIte]; rw [hStep0.2.2.2.2.1 .x26 (by decide) (by decide) (by decide) (by decide),
        hsp0R .x26]; rfl,
      by simp only [getR_with_pc, hs1R .x27, reduceCtorEq,
        ↓reduceIte]; rw [hStep0.2.2.2.2.1 .x27 (by decide) (by decide) (by decide) (by decide),
        hsp0R .x27]; rfl,
      hs1F.1, hs1F.2.1, hs1F.2.2.1, hs1F.2.2.2⟩
    · dsimp only [feAddPrefix, List.range, List.range.loop, List.map, limbs32Val]
      rw [getR_with_pc, hs1R .x5, mem_with_pc, hs1M]
      simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero, Nat.mul_zero]
      omega
    · intro a ha; rw [mem_with_pc, hs1M]
      have hne : a ≠ BitVec.ofNat 10 (dstW - 1 + 1) := fun he => by
        subst he; simp only [show dstW - 1 + 1 = dstW by omega, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : dstW < 1024)] at ha; omega
      rw [hStep0.2.2.2.1 a hne, hsp0M]
  have hIter : ∀ k, k ≤ 3 → ∃ s',
      Core1Pure cid ((List.range k).flatMap (fun _ =>
        fastBlockPcs core1AddFullBlk ++ [0x00000064#32]))
        { s1 with pc := BitVec.ofNat 32 0x034 } s' ∧ Inv k s' := by
    intro k hk; induction k with
    | zero => exact ⟨_, Core1Pure.refl _ _, hInv0⟩
    | succ m ih =>
      have ⟨sm, hexm, him⟩ := ih (by omega)
      have ⟨sm1, hexm1, him1⟩ := core1_fe_add_loop_step cid fs dstW src1W src2W
        lo7 fold hdLo hdHi hs1Hi hs2Hi hc1 hc2 m sm (by omega) him
      refine ⟨sm1, ?_, him1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexm.trans hexm1
  have ⟨s2, hLoop, _, h2pc, h2x10, h2x11, h2x12, _, h2x15, h2x5le, h2sum, h2fm, h2x2, h2x1, h2x26,
    h2x27, h2f0, h2f1, h2f2, h2f3⟩ :=
    hIter 3 (Nat.le_refl 3)
  -- 4. Epilogue (`0x066 -> 0x070`) + `ret` (`0x070 -> retPc`)
  have hPostR : opsReady ed25519_1core.imageBytes
      [.add .x15 .x15 .x5, .sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
       .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32] s2 := by
    dsimp only [opsReady, execOpPure, fastOpReady]
    refine ⟨trivial, ?_, trivial, trivial, trivial, trivial⟩
    rw [core1_getR_setR_ite]; simp only [reduceCtorEq, ↓reduceIte, h2x10]
    exact bv32_sw_ready (dstW + 2 * 3 + 1) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hPost := Core1Pure.of_straight cid core1AddPostBlk 0x066 0x070 _ s2
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.1 core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.1
    (by simpa using h2pc) hPostR
  obtain ⟨s3, hs3⟩ : ∃ x, x = execOpsPure
      [.add .x15 .x15 .x5, .sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
       .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32] s2 := ⟨_, rfl⟩
  rw [← hs3] at hPost
  have hidx7 : (BitVec.ofNat 32 (4 * (dstW + 2 * 3 + 1)) + 0#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (dstW + 7) := by
    simpa [Nat.add_zero,
      show dstW + 2 * 3 + 1 = dstW + 7 by omega] using extractWordIdx_add (dstW + 7) 0 (by omega)
  have hsub28 : ∀ w,
    w + 7 ≤ 1024 →
    BitVec.ofNat 32 (4 * (w + 2 * 3 + 1)) + 0xffffffe4#32 = BitVec.ofNat 32 (4 * w) :=
    fun w hw => by
    simpa [show w + 2 * 3 + 1 = w + 7 by omega,
      show w + 7 - 7 = w by omega] using bv32_ptr_sub (w + 7) 7 (by omega) hw
  have hs3R : ∀ r, s3.getR r =
      if r = .x12 then BitVec.ofNat 32 (4 * src2W)
      else if r = .x11 then BitVec.ofNat 32 (4 * src1W)
      else if r = .x10 then BitVec.ofNat 32 (4 * dstW)
      else if r = .x15 then lo7 + s2.getR .x5
      else s2.getR r := fun r => by
    rw [hs3]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte,
      h2x10, h2x11, h2x12, h2x15, hsub28 dstW (by omega), hsub28 src1W (by omega),
        hsub28 src2W (by omega)]
  have hs3M : ∀ a,
    s3.mem a = if a = BitVec.ofNat 10 (dstW + 7) then lo7 + s2.getR .x5 else s2.mem a := fun a => by
    rw [hs3]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      h2x10, h2x15, hidx7]
  have hRet :=
    Core1Pure.of_step cid 0x070 (.jalr .x0 .x1 0#32) 2 { s3 with pc := BitVec.ofNat 32 0x070 }
    core1_util_ctrl_cert.2.2.2.1
    rfl rfl trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 { s3 with pc := BitVec.ofNat 32 0x070 } =
      { s3 with pc := retPc } := by
    dsimp only [execFastOp]
    simp only [getR_with_pc, hs3R .x1, reduceCtorEq, ↓reduceIte]
    rw [h2x1, hra, BitVec.add_zero, hretAl]; cases s3; rfl
  rw [hRetEq] at hRet
  -- Assemble exact `memVal8 s3 dstW % p25519 = (memVal8 fs src1W + memVal8 fs src2W) % p25519`!
  have hValMod : memVal8 s3 dstW % p25519 = feAdd (memVal8 fs src1W) (memVal8 fs src2W) := by
    have hsplit8 : ∀ m w, memVal8 { s3 with mem := m } w =
        feAddPrefix m w 7 + 2 ^ 224 * (m (BitVec.ofNat 10 (w + 7))).toNat := by
      intro m w
      have h := limbs32Val_append ((List.range 7).map fun i => m (BitVec.ofNat 10 (w + i)))
        [m (BitVec.ofNat 10 (w + 7))]
      have hmap : memSlice8 { s3 with mem := m } w =
          ((List.range 7).map fun i =>
            m (BitVec.ofNat 10 (w + i))) ++ [m (BitVec.ofNat 10 (w + 7))] := by
        dsimp only [memSlice8, List.range, List.range.loop, List.map, List.cons_append,
          List.nil_append]
        simp only [Nat.add_zero]
      rw [memVal8, hmap, h]
      simp only [List.length_map, List.length_range, limbs32Val, Nat.mul_zero, Nat.add_zero]
      rfl
    have hs3_7 : feAddPrefix s3.mem dstW 7 = feAddPrefix s2.mem dstW 7 := by
      dsimp only [feAddPrefix]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [hs3M]
      have hne : BitVec.ofNat 10 (dstW + i) ≠ BitVec.ofNat 10 (dstW + 7) := fun he => by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + i < 1024),
          Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at this; omega
      simp [hne]
    have hlo7add : (lo7 + s2.getR .x5).toNat = lo7.toNat + (s2.getR .x5).toNat := by
      have hloLt : lo7.toNat < 2 ^ 31 := hPF.2.1
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hTot : memVal8 s3 dstW + fold.toNat * p25519 = memVal8 fs src1W + memVal8 fs src2W := by
      have h1 := hsplit8 s3.mem dstW
      have h2 := hsplit8 fs.mem src1W
      have h3 := hsplit8 fs.mem src2W
      have h1' : memVal8 s3 dstW =
        feAddPrefix s2.mem dstW 7 + 2 ^ 224 * (lo7.toNat + (s2.getR .x5).toNat) := by
        simpa [hs3_7, hs3M, hlo7add] using h1
      have h2' : memVal8 fs src1W = feAddPrefix fs.mem src1W 7 + 2 ^ 224 * a7.toNat := h2
      have h3' : memVal8 fs src2W = feAddPrefix fs.mem src2W 7 + 2 ^ 224 * b7.toNat := h3
      have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
      have hpDef : p25519 = 2 ^ 255 - 19 := rfl
      have hfp : fold.toNat * p25519 + 19 * fold.toNat = 2 ^ 224 * (2 ^ 31 * fold.toNat) := by
        have h19 : 19 ≤ 2 ^ 255 := by decide +kernel
        rw [hpDef, Nat.mul_sub, Nat.mul_comm 19 fold.toNat,
          Nat.sub_add_cancel (Nat.mul_le_mul_left _ h19),
          ← h255]; ac_rfl
      have hpfEq := congrArg (2 ^ 224 * ·) hPF.2.2.2
      simp only [Nat.mul_add] at hpfEq
      rw [h1', h2', h3']; simp only [Nat.mul_add]
      have h2sum' : feAddPrefix s2.mem dstW 7 + 2 ^ 224 * (s2.getR .x5).toNat =
          feAddPrefix fs.mem src1W 7 + feAddPrefix fs.mem src2W 7 + 19 * fold.toNat := by
        simpa only [show 2 * 3 + 1 = 7 by decide, show 32 * 7 = 224 by decide] using h2sum
      omega
    unfold feAdd
    rw [← hTot, Nat.add_mul_mod_self_right]
  refine ⟨{ s3 with pc := retPc }, ?_, rfl, hValMod,
    fun a ha => by
      rw [mem_with_pc, hs3M]
      have hne : a ≠ BitVec.ofNat 10 (dstW + 7) := fun he => by
        subst he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at ha
        omega
      simp only [hne, ↓reduceIte]; exact h2fm a (by omega),
    by rw [getR_with_pc, hs3R .x2]; exact h2x2,
    by rw [getR_with_pc, hs3R .x1]; exact h2x1,
    by simp only [getR_with_pc, hs3R .x10, reduceCtorEq, ↓reduceIte, ha0],
    by simp only [getR_with_pc, hs3R .x11, reduceCtorEq, ↓reduceIte, ha1],
    by simp only [getR_with_pc, hs3R .x12, ↓reduceIte, ha2],
    by rw [getR_with_pc, hs3R .x26]; exact h2x26,
    by rw [getR_with_pc, hs3R .x27]; exact h2x27,
    by rw [f0_with_pc, hs3]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR, f0_writeMem,
      h2f0],
    by rw [f1_with_pc, hs3]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR, f1_writeMem,
      h2f1],
    by rw [f2_with_pc, hs3]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR, f2_writeMem,
      h2f2],
    by rw [f3_with_pc, hs3]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR, f3_writeMem,
      h2f3]⟩
  have hchain := (((((hPre.trans hJmp).trans hB1).trans hBr1).trans hLoop).trans hPost).trans hRet
  simpa only [feAddPcs, List.append_assoc] using hchain

theorem core1_fe_dbl_spec (cid : CoreId) (fs : FastState) (dstW srcW : Nat) (retPc : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hsLo : 1 ≤ srcW) (hsHi : srcW + 8 ≤ 1024)
    (hc : SlotCompat dstW srcW)
    (hpc : fs.pc = 0x00000006#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * srcW))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid feDblPcs fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feAdd (memVal8 fs srcW) (memVal8 fs srcW) ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x11 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have h0 := Core1Pure.of_step cid 0x006 (.add .x12 .x0 .x11) 2 fs
    core1_util_ctrl_cert.1
    rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.add .x12 .x0 .x11) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h0
  have h1R : ∀ r, fs1.getR r = if r = .x12 then fs.getR .x11 else fs.getR r := fun r => by
    rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, core1_getR_setR_ite]; simp [core1_getR_x0]
  have h1pc : fs1.pc = 0x00000008#32 := by rw [hfs1]; dsimp only [execFastOp]; rw [hpc]; rfl
  have h1m : fs1.mem = fs.mem := by rw [hfs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have ⟨fs', hA, hpc', hval, hfm, hx2, hx1, hx10, hx11, hx12, hx26, hx27, hf0, hf1, hf2, hf3⟩ :=
    core1_fe_add_spec cid fs1 dstW srcW srcW retPc hdLo hdHi hsLo hsHi hsLo hsHi hc hc h1pc
      (by rw [h1R .x10]; exact ha0) (by rw [h1R .x11]; exact ha1) (by rw [h1R .x12]; exact ha1)
      (by rw [h1R .x1]; exact hra) hretAl
  refine ⟨fs', h0.trans hA, hpc', by simpa [memVal8, memSlice8, h1m] using hval,
    fun a ha => (hfm a ha).trans (congrFun h1m a),
    hx2.trans (by rw [h1R .x2]; rfl), hx1.trans (by rw [h1R .x1]; rfl),
    hx10.trans (by rw [h1R .x10]; rfl), hx11.trans (by rw [h1R .x11]; rfl),
    hx12.trans (by rw [h1R .x12]; rfl), hx26.trans (by rw [h1R .x26]; rfl),
    hx27.trans (by rw [h1R .x27]; rfl),
    hf0.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR]),
    hf1.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR]),
    hf2.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR]),
    hf3.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR])⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
