/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1FieldLin

/-!
# `fe_sub` & `fe_freeze` Subroutines of `ed25519_1core` (`Ed25519_1Bio.Core1SubFreeze`)

Assembly-level `Core1Pure` verification on `ImageDataEd25519.ed25519_1core` for:
1. `fe_sub` (`0x074..0x0d8` + `.Laddsub_ret`, unrestricted 256-bit inputs, arbitrary `SlotCompat`
   aliasing, preserving `a0, a1, a2`).
2. `.Lfrz_cmov_call` (`0x75c..0x772`, CT masked 8-word select from FIFO2).
3. `fe_freeze` (`0x70a..0x75a`, canonical reduction `< p25519` for any 256-bit input).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. `fe_sub` (`0x074..0x0d8` + `.Laddsub_ret`) -/

/-- Closed PC trace of `fe_sub` (`0x074..0x0d8` -> `0x068..0x070`). -/
def feSubPcs : List (BitVec 32) :=
  fastBlockPcs core1SubPreBlk ++ [0x000000a0#32] ++
  fastBlockPcs core1SubStep1Blk ++ [0x000000d2#32] ++
  (List.range 3).flatMap (fun _ => fastBlockPcs core1SubFullBlk ++ [0x000000d2#32]) ++
  [0x000000d4#32, 0x000000d8#32] ++ fastBlockPcs core1AddSubRetBlk ++ [0x00000070#32]

private def subStepOps (off : BitVec 32) : List FastOp :=
  [.lw .x13 .x11 off, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 off,
   .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 off, .add .x8 .x8 .x9]

private theorem execOpsPure_subStep (s : FastState) (dW s1W s2W idx : Nat) (off : BitVec 32)
    (hoff : off = BitVec.ofNat 32 (4 * idx))
    (ha0 : s.getR .x10 = BitVec.ofNat 32 (4 * dW))
    (ha1 : s.getR .x11 = BitVec.ofNat 32 (4 * s1W))
    (ha2 : s.getR .x12 = BitVec.ofNat 32 (4 * s2W))
    (hdLo : 966 ≤ dW + idx) (hdHi : dW + idx < 1024)
    (hs1Hi : s1W + idx < 1024) (hs2Hi : s2W + idx < 1024)
    (hbin : (s.getR .x8).toNat ≤ 57) :
    let s' := execOpsPure (subStepOps off) s
    opsReady ed25519_1core.imageBytes (subStepOps off) s ∧
    (s'.getR .x8).toNat ≤ 2 ∧
    ((s'.mem (BitVec.ofNat 10 (dW + idx))).toNat : Int) - 2 ^ 32 * ((s'.getR .x8).toNat : Int) =
      ((s.mem (BitVec.ofNat 10 (s1W + idx))).toNat : Int) -
      ((s.mem (BitVec.ofNat 10 (s2W + idx))).toNat : Int) - ((s.getR .x8).toNat : Int) ∧
    (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (dW + idx) → s'.mem a = s.mem a) ∧
    (∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x8 → r ≠ .x9 → s'.getR r = s.getR r) ∧
    s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  subst hoff
  have h1 := extractWordIdx_add s1W idx hs1Hi
  have h2 := extractWordIdx_add s2W idx hs2Hi
  have hd := extractWordIdx_add dW idx hdHi
  have hlw1 := bv32_lw_ready s1W (4 * idx) (by omega) (by omega)
  have hlw2 := bv32_lw_ready s2W (4 * idx) (by omega) (by omega)
  have hswOk :=
    bv32_sw_ready dW (4 * idx) (by rw [core1_imageBytes_eq]; omega) (by omega) (by omega)
  have hExact := feSub_step_exact (s.mem (BitVec.ofNat 10 (s1W + idx)))
    (s.mem (BitVec.ofNat 10 (s2W + idx))) (s.getR .x8) hbin
  dsimp only [subStepOps, opsReady, execOpsPure, execOpPure, fastOpReady]
  simp only [core1_getR_setR_ite, getR_writeMem, core1_mem_writeMem_ite, mem_setR,
    f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
    reduceCtorEq, ↓reduceIte, ha0, ha1, ha2, h1, h2, hd, hlw1.1, hlw1.2, hlw2.1, hlw2.2,
    hswOk.1, hswOk.2.1, hswOk.2.2, true_and, and_true]
  refine ⟨hExact.1, hExact.2, fun a hne => by simp [hne], fun r h13 h14 h8 h9 => ?_⟩
  simp [h13, h14, h8, h9]

private noncomputable def feSubPrefix (m : BitVec 10 → BitVec 32) (w k : Nat) : Nat :=
  limbs32Val ((List.range k).map fun i => m (BitVec.ofNat 10 (w + i)))

private def FeSubInv (fs : FastState) (dstW src1W src2W : Nat) (t0v k : BitVec 32)
    (j : Nat) (s : FastState) : Prop :=
  j ≤ 3 ∧
  s.pc = BitVec.ofNat 32 (if j = 3 then 0x0d4 else 0x0a2) ∧
  s.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 2 * j + 1)) ∧
  s.getR .x11 = BitVec.ofNat 32 (4 * (src1W + 2 * j + 1)) ∧
  s.getR .x12 = BitVec.ofNat 32 (4 * (src2W + 2 * j + 1)) ∧
  s.getR .x15 = BitVec.ofNat 32 (3 - j) ∧
  s.getR .x5 = t0v ∧
  (s.getR .x8).toNat ≤ 2 ∧
  (feSubPrefix s.mem dstW (2 * j + 1) : Int) -
      ((2 ^ (32 * (2 * j + 1)) : Nat) : Int) * ((s.getR .x8).toNat : Int) =
    (feSubPrefix fs.mem src1W (2 * j + 1) : Int) - (feSubPrefix fs.mem src2W (2 * j + 1) : Int) -
    19 * (k.toNat : Int) ∧
  (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + (2 * j + 1) ≤ a.toNat → s.mem a = fs.mem a) ∧
  s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
  s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = fs.getR .x27 ∧
  s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3

private theorem core1_fe_sub_loop_step (cid : CoreId) (fs : FastState)
    (dstW src1W src2W : Nat) (t0v k : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs1Hi : src1W + 8 ≤ 1024) (hs2Hi : src2W + 8 ≤ 1024)
    (hc1 : SlotCompat dstW src1W) (hc2 : SlotCompat dstW src2W)
    (j : Nat) (s : FastState) (hjLt : j < 3)
    (hInv : FeSubInv fs dstW src1W src2W t0v k j s) :
    ∃ s', Core1Pure cid (fastBlockPcs core1SubFullBlk ++ [0x000000d2#32]) s s' ∧
      FeSubInv fs dstW src1W src2W t0v k (j + 1) s' := by
  rcases hInv with ⟨_, hspc, hs10, hs11, hs12, hs15, hs5, hs8le, hpsum, hfm, hs2, hs1, hs26,
    hs27, hsf0, hsf1, hsf2, hsf3⟩
  have hpc0 : s.pc = BitVec.ofNat 32 0x0a2 := by simp [show j ≠ 3 by omega] at hspc; exact hspc
  have hOpsFull : stripNops (core1SubFullBlk.map fun e => e.2.1) =
      subStepOps 0#32 ++ (subStepOps 4#32 ++
        [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
          .addi .x15 .x15 0xffffffff#32]) :=
    core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hA :=
    execOpsPure_subStep s (dstW + 2 * j + 1) (src1W + 2 * j + 1) (src2W + 2 * j + 1) 0 0#32 rfl
    hs10 hs11 hs12 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨sa, hsa⟩ : ∃ x, x = execOpsPure (subStepOps 0#32) s := ⟨_, rfl⟩
  rw [← hsa] at hA
  have hB :=
    execOpsPure_subStep sa (dstW + 2 * j + 1) (src1W + 2 * j + 1) (src2W + 2 * j + 1) 1 4#32 rfl
    ((hA.2.2.2.2.1 .x10 (by decide) (by decide) (by decide) (by decide)).trans hs10)
    ((hA.2.2.2.2.1 .x11 (by decide) (by decide) (by decide) (by decide)).trans hs11)
    ((hA.2.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide)).trans hs12)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨sb, hsb⟩ : ∃ x, x = execOpsPure (subStepOps 4#32) sa := ⟨_, rfl⟩
  rw [← hsb] at hB
  have hRfull : opsReady ed25519_1core.imageBytes
      (subStepOps 0#32 ++ (subStepOps 4#32 ++
        [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
          .addi .x15 .x15 0xffffffff#32])) s := by
    rw [opsReady_append, ← hsa, opsReady_append, ← hsb]
    exact ⟨hA.1, hB.1, by simp [opsReady, fastOpReady]⟩
  have hExecB := Core1Pure.of_straight cid core1SubFullBlk 0x0a2 0x0d2 _ s
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hOpsFull hpc0 hRfull
  rw [execOpsPure_append, ← hsa, execOpsPure_append, ← hsb] at hExecB
  obtain ⟨sc, hsc⟩ : ∃ x, x = execOpsPure [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
      .addi .x12 .x12 8#32, .addi .x15 .x15 0xffffffff#32] sb := ⟨_, rfl⟩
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
  have h15' : BitVec.ofNat 32 (3 - j) + 0xffffffff#32 = BitVec.ofNat 32 (3 - (j + 1)) := by
    exact bv32_dec_ofNat _ _ (by omega) (by omega)
  have hscR : ∀ r, sc.getR r =
      if r = .x15 then BitVec.ofNat 32 (3 - (j + 1))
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
    have hb15 := (hB.2.2.2.2.1 .x15 (by decide) (by decide) (by decide) (by decide)).trans
      ((hA.2.2.2.2.1 .x15 (by decide) (by decide) (by decide) (by decide)).trans hs15)
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hb10, hb11, hb12, hb15, hp10, hp11,
      hp12, h15']
  have hscM : sc.mem = sb.mem := by
    rw [hsc]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have hBr :=
    Core1Pure.of_step cid 0x0d2 (.bne .x15 .x0 0xffffffd0#32) 2
      { sc with pc := BitVec.ofNat 32 0x0d2 }
    core1_util_ctrl_cert.2.2.2.2.2.1
    rfl rfl trivial
  have hBrEq : execFastOp cid {} (.bne .x15 .x0 0xffffffd0#32) 2
    { sc with pc := BitVec.ofNat 32 0x0d2 } =
      { sc with pc := BitVec.ofNat 32 (if j + 1 = 3 then 0x0d4 else 0x0a2) } := by
    dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, hscR .x15, core1_getR_x0]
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
  have hKeep : ∀ r,
    r ≠ .x13 → r ≠ .x14 → r ≠ .x8 → r ≠ .x9 → r ≠ .x15 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      sc.getR r = s.getR r := fun r h13 h14 h8 h9 h15 h10 h11 h12 => by
    rw [hscR r]; simp only [h15, h10, h11, h12, ↓reduceIte]
    exact (hB.2.2.2.2.1 r h13 h14 h8 h9).trans (hA.2.2.2.2.1 r h13 h14 h8 h9)
  have hneAt : ∀ x y, x < 1024 → y < 1024 → x ≠ y → BitVec.ofNat 10 x ≠ BitVec.ofNat 10 y :=
    fun x y hx hy hne he => by
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this; omega
  have hStepSum : (feSubPrefix sc.mem dstW (2 * (j + 1) + 1) : Int) -
        ((2 ^ (32 * (2 * (j + 1) + 1)) : Nat) : Int) * ((sc.getR .x8).toNat : Int) =
      (feSubPrefix fs.mem src1W (2 * (j + 1) + 1) : Int) -
      (feSubPrefix fs.mem src2W (2 * (j + 1) + 1) : Int) - 19 * (k.toNat : Int) := by
    have hps : ∀ m w n,
      feSubPrefix m w (n + 1) =
      feSubPrefix m w n + 2 ^ (32 * n) * (m (BitVec.ofNat 10 (w + n))).toNat := by
      intro m w n; dsimp only [feSubPrefix]
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, limbs32Val_append,
        List.length_map, List.length_range]; dsimp only [limbs32Val]; simp
    have hsc_lo : feSubPrefix sc.mem dstW (2 * j + 1) = feSubPrefix s.mem dstW (2 * j + 1) := by
      dsimp only [feSubPrefix]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [hscM, hB.2.2.2.1 _ (hneAt _ _ (by omega) (by omega) (by omega)),
        hA.2.2.2.1 _ (hneAt _ _ (by omega) (by omega) (by omega))]
    have hsc_k1 : sc.mem (BitVec.ofNat 10 (dstW + (2 * j + 1))) =
      sa.mem (BitVec.ofNat 10 (dstW + 2 * j + 1 + 0)) := by
      rw [hscM, hB.2.2.2.1 _ (hneAt _ _ (by omega) (by omega) (by omega)),
        show dstW + (2 * j + 1) = dstW + 2 * j + 1 + 0 by omega]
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
    have hsc8 : sc.getR .x8 = sb.getR .x8 := by rw [hscR .x8]; rfl
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, hps sc.mem dstW (2 * j + 2),
      hps fs.mem src1W (2 * j + 2), hps fs.mem src2W (2 * j + 2),
      show 2 * j + 2 = (2 * j + 1) + 1 by omega, hps sc.mem dstW (2 * j + 1),
      hps fs.mem src1W (2 * j + 1), hps fs.mem src2W (2 * j + 1), hsc_lo, hsc_k1, hsc_k2, hsc8]
    simp only [Int.natCast_add, Int.natCast_mul]
    have hpA : ((2 ^ (32 * (2 * j + 1)) : Nat) : Int) * 2 ^ 32 =
      ((2 ^ (32 * (2 * j + 1 + 1)) : Nat) : Int) := by
      have : 2 ^ (32 * (2 * j + 1)) * 2 ^ 32 = 2 ^ (32 * (2 * j + 1 + 1)) := by
        rw [← Nat.pow_add]; congr 1
      rw [← this, Int.natCast_mul]; rfl
    have hpB : ((2 ^ (32 * (2 * j + 1 + 1)) : Nat) : Int) * 2 ^ 32 =
      ((2 ^ (32 * (2 * j + 1 + 1 + 1)) : Nat) : Int) := by
      have : 2 ^ (32 * (2 * j + 1 + 1)) * 2 ^ 32 = 2 ^ (32 * (2 * j + 1 + 1 + 1)) := by
        rw [← Nat.pow_add]; congr 1
      rw [← this, Int.natCast_mul]; rfl
    have hA' := congrArg (((2 ^ (32 * (2 * j + 1)) : Nat) : Int) * ·) hAeq
    have hB' := congrArg (((2 ^ (32 * (2 * j + 1 + 1)) : Nat) : Int) * ·) hBeq
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, hpA] at hA'
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, hpB,
      show 2 * j + 2 = 2 * j + 1 + 1 by omega] at hB'
    omega
  refine ⟨{ sc with pc := BitVec.ofNat 32 (if j + 1 = 3 then 0x0d4 else 0x0a2) },
    hExecB.trans hBr, by omega, rfl,
    by rw [getR_with_pc, hscR .x10]; rfl,
    by rw [getR_with_pc, hscR .x11]; rfl,
    by rw [getR_with_pc, hscR .x12]; rfl,
    by rw [getR_with_pc, hscR .x15]; rfl,
    by rw [getR_with_pc,
      hKeep .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hs5,
    by rw [getR_with_pc, hscR .x8]; exact hB.2.1,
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

theorem core1_fe_sub_spec (cid : CoreId) (fs : FastState) (dstW src1W src2W : Nat)
    (retPc : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs1Lo : 1 ≤ src1W) (hs1Hi : src1W + 8 ≤ 1024)
    (hs2Lo : 1 ≤ src2W) (hs2Hi : src2W + 8 ≤ 1024)
    (hc1 : SlotCompat dstW src1W) (hc2 : SlotCompat dstW src2W)
    (hpc : fs.pc = 0x00000074#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * src1W))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * src2W))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid feSubPcs fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feSub (memVal8 fs src1W) (memVal8 fs src2W) ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hPreOps := core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPreR : opsReady ed25519_1core.imageBytes
      (stripNops (core1SubPreBlk.map fun e => e.2.1)) fs := by
    rw [hPreOps]; dsimp only [opsReady, execOpPure, fastOpReady]
    have hlw1 := bv32_lw_ready src1W 28 (by omega) rfl
    have hlw2 := bv32_lw_ready src2W 28 (by omega) rfl
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, ha1, ha2,
      hlw1.1, hlw1.2, hlw2.1, hlw2.2, and_self]
  have hPre := Core1Pure.of_straight cid core1SubPreBlk 0x074 0x0a0 _ fs
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPreOps hpc
      (by rw [← hPreOps]; exact hPreR)
  obtain ⟨sp0, hsp0⟩ : ∃ x, x = execOpsPure
      [.lw .x13 .x11 28#32, .lw .x14 .x12 28#32, .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14,
       .slli .x8 .x8 1, .srli .x9 .x13 31, .sub .x8 .x8 .x9, .addi .x9 .x0 19#32,
       .addi .x8 .x8 1#32, .mul .x8 .x8 .x9, .lui .x5 0x00080000#32, .or_ .x5 .x5 .x13,
       .addi .x10 .x10 0xfffffffc#32, .addi .x11 .x11 0xfffffffc#32,
       .addi .x12 .x12 0xfffffffc#32, .addi .x15 .x0 4#32] fs := ⟨_, rfl⟩
  rw [← hsp0] at hPre
  let a7 := fs.mem (BitVec.ofNat 10 (src1W + 7))
  let b7 := fs.mem (BitVec.ofNat 10 (src2W + 7))
  let br := if a7 < b7 then 1#32 else 0#32
  let k := ((br <<< 1) - ((a7 - b7) >>> 31)) + 1#32
  let t0v := (0x00080000#32 <<< 12) ||| (a7 - b7)
  have hPF : k.toNat ≤ 3 ∧ 2 ^ 31 ≤ t0v.toNat ∧ (k * 19#32).toNat = 19 * k.toNat ∧
      (t0v.toNat : Int) = (a7.toNat : Int) - (b7.toNat : Int) + (k.toNat : Int) * 2 ^ 31 :=
    feSub_prefold_exact a7 b7
  have hi17 := extractWordIdx_add src1W 7 (by omega)
  have hi27 := extractWordIdx_add src2W 7 (by omega)
  have hsub1 : ∀ w,
    1 ≤ w → w ≤ 1024 → BitVec.ofNat 32 (4 * w) + 0xfffffffc#32 = BitVec.ofNat 32 (4 * (w - 1)) :=
    fun w h1 h2 => bv32_ptr_sub w 1 h1 h2
  have hsp0R : ∀ r, sp0.getR r =
      if r = .x15 then 4#32
      else if r = .x12 then BitVec.ofNat 32 (4 * (src2W - 1))
      else if r = .x11 then BitVec.ofNat 32 (4 * (src1W - 1))
      else if r = .x10 then BitVec.ofNat 32 (4 * (dstW - 1))
      else if r = .x5 then t0v
      else if r = .x8 then k * 19#32
      else if r = .x9 then 19#32
      else if r = .x13 then a7 - b7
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
    Core1Pure.of_step cid 0x0a0 (.jal .x0 0x00000016#32) 2 { sp0 with pc := BitVec.ofNat 32 0x0a0 }
    core1_util_ctrl_cert.2.2.2.2.1
    rfl rfl trivial
  have hJmpEq : execFastOp cid {} (.jal .x0 0x00000016#32) 2
    { sp0 with pc := BitVec.ofNat 32 0x0a0 } =
      { sp0 with pc := BitVec.ofNat 32 0x0b6 } := by dsimp only [execFastOp]; cases sp0; rfl
  rw [hJmpEq] at hJmp
  -- First Duff's iteration (`0x0b6 -> 0x0d2 -> 0x0a2`)
  have hS1ops : stripNops (core1SubStep1Blk.map fun e => e.2.1) =
      subStepOps 4#32 ++ [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
        .addi .x12 .x12 8#32, .addi .x15 .x15 0xffffffff#32] :=
    core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStep0 := execOpsPure_subStep sp0 (dstW - 1) (src1W - 1) (src2W - 1) 1 4#32 rfl
    (by rw [hsp0R .x10]; rfl) (by rw [hsp0R .x11]; rfl) (by rw [hsp0R .x12]; rfl)
    (by omega) (by omega) (by omega) (by omega)
    (by simp only [hsp0R .x8, reduceCtorEq, ↓reduceIte, hPF.2.2.1]; have := hPF.1; omega)
  obtain ⟨st0, hst0⟩ : ∃ x, x = execOpsPure (subStepOps 4#32) sp0 := ⟨_, rfl⟩
  rw [← hst0] at hStep0
  have hS1ready : opsReady ed25519_1core.imageBytes
      (subStepOps 4#32 ++ [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
        .addi .x12 .x12 8#32, .addi .x15 .x15 0xffffffff#32])
          { sp0 with pc := BitVec.ofNat 32 0x0b6 } := by
    rw [opsReady_append, opsReady_with_pc]
    exact ⟨hStep0.1, by simp [opsReady, fastOpReady]⟩
  have hB1 :=
    Core1Pure.of_straight cid core1SubStep1Blk 0x0b6 0x0d2 _
      { sp0 with pc := BitVec.ofNat 32 0x0b6 }
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS1ops rfl hS1ready
  rw [execOpsPure_append, execOpsPure_with_pc (subStepOps 4#32) sp0 _, ← hst0] at hB1
  obtain ⟨s1, hs1⟩ : ∃ x, x = execOpsPure [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
      .addi .x12 .x12 8#32, .addi .x15 .x15 0xffffffff#32]
        { st0 with pc := BitVec.ofNat 32 0x0b6 } := ⟨_, rfl⟩
  rw [← hs1] at hB1
  have h1x15 : s1.getR .x15 = 3#32 := by
    rw [hs1]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_with_pc,
      hStep0.2.2.2.2.1 .x15 (by decide) (by decide) (by decide) (by decide), hsp0R .x15]; decide
  have hBr1 :=
    Core1Pure.of_step cid 0x0d2 (.bne .x15 .x0 0xffffffd0#32) 2
      { s1 with pc := BitVec.ofNat 32 0x0d2 }
    core1_util_ctrl_cert.2.2.2.2.2.1
    rfl rfl trivial
  have hBr1Eq : execFastOp cid {} (.bne .x15 .x0 0xffffffd0#32) 2
    { s1 with pc := BitVec.ofNat 32 0x0d2 } =
      { s1 with pc := BitVec.ofNat 32 0x0a2 } := by
    dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, h1x15, core1_getR_x0]; cases s1; rfl
  rw [hBr1Eq] at hBr1
  -- Remaining 3 iterations (`0x0a2 -> 0x0d2 -> 0x0a2/0x0d4`)
  let Inv := FeSubInv fs dstW src1W src2W t0v k
  have hInv0 : Inv 0 { s1 with pc := BitVec.ofNat 32 0x0a2 } := by
    have hs1R : ∀ r, s1.getR r =
        if r = .x15 then 3#32
        else if r = .x12 then BitVec.ofNat 32 (4 * (src2W + 1))
        else if r = .x11 then BitVec.ofNat 32 (4 * (src1W + 1))
        else if r = .x10 then BitVec.ofNat 32 (4 * (dstW + 1))
        else st0.getR r := fun r => by
      rw [hs1]; dsimp only [execOpsPure, execOpPure]
      have ha10 := hStep0.2.2.2.2.1 .x10 (by decide) (by decide) (by decide) (by decide)
      have ha11 := hStep0.2.2.2.2.1 .x11 (by decide) (by decide) (by decide) (by decide)
      have ha12 := hStep0.2.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide)
      have ha15 := hStep0.2.2.2.2.1 .x15 (by decide) (by decide) (by decide) (by decide)
      have hp10 : BitVec.ofNat 32 (4 * (dstW - 1)) + 8#32 = BitVec.ofNat 32 (4 * (dstW + 1)) := by
        simpa [show dstW - 1 + 2 = dstW + 1 by omega] using bv32_ptr_add (dstW - 1) 2 (by omega)
      have hp11 : BitVec.ofNat 32 (4 * (src1W - 1)) + 8#32 = BitVec.ofNat 32 (4 * (src1W + 1)) := by
        simpa [show src1W - 1 + 2 = src1W + 1 by omega] using bv32_ptr_add (src1W - 1) 2 (by omega)
      have hp12 : BitVec.ofNat 32 (4 * (src2W - 1)) + 8#32 = BitVec.ofNat 32 (4 * (src2W + 1)) := by
        simpa [show src2W - 1 + 2 = src2W + 1 by omega] using bv32_ptr_add (src2W - 1) 2 (by omega)
      simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_with_pc, ha10, ha11, ha12,
        ha15,
        hsp0R .x10, hsp0R .x11, hsp0R .x12, hsp0R .x15, hp10, hp11, hp12]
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
      show src2W - 1 + 1 = src2W by omega, hsp0M, hsp0R .x8, reduceCtorEq, ↓reduceIte,
        hPF.2.2.1] at h0eq
    refine ⟨by decide, rfl, by rw [getR_with_pc, hs1R .x10]; rfl,
      by rw [getR_with_pc, hs1R .x11]; rfl, by rw [getR_with_pc, hs1R .x12]; rfl,
      by rw [getR_with_pc, hs1R .x15]; rfl,
      by simp only [getR_with_pc, hs1R .x5, reduceCtorEq,
        ↓reduceIte]; rw [hStep0.2.2.2.2.1 .x5 (by decide) (by decide) (by decide) (by decide),
        hsp0R .x5]; rfl,
      by rw [getR_with_pc, hs1R .x8]; exact hStep0.2.1,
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
    · dsimp only [feSubPrefix, List.range, List.range.loop, List.map, limbs32Val]
      rw [getR_with_pc, hs1R .x8, mem_with_pc, hs1M]
      simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero, Nat.mul_zero, Int.natCast_mul] at h0eq ⊢
      omega
    · intro a ha; rw [mem_with_pc, hs1M]
      have hne : a ≠ BitVec.ofNat 10 (dstW - 1 + 1) := fun he => by
        subst he; simp only [show dstW - 1 + 1 = dstW by omega, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : dstW < 1024)] at ha; omega
      rw [hStep0.2.2.2.1 a hne, hsp0M]
  have hIter : ∀ n, n ≤ 3 → ∃ s',
      Core1Pure cid ((List.range n).flatMap (fun _ =>
        fastBlockPcs core1SubFullBlk ++ [0x000000d2#32]))
        { s1 with pc := BitVec.ofNat 32 0x0a2 } s' ∧ Inv n s' := by
    intro n hn; induction n with
    | zero => exact ⟨_, Core1Pure.refl _ _, hInv0⟩
    | succ m ih =>
      have ⟨sm, hexm, him⟩ := ih (by omega)
      have ⟨sm1, hexm1, him1⟩ := core1_fe_sub_loop_step cid fs dstW src1W src2W
        t0v k hdLo hdHi hs1Hi hs2Hi hc1 hc2 m sm (by omega) him
      refine ⟨sm1, ?_, him1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexm.trans hexm1
  have ⟨s2, hLoop, _, h2pc, h2x10, h2x11, h2x12, _, h2x5, h2x8le, h2sum, h2fm, h2x2, h2x1, h2x26,
    h2x27, h2f0, h2f1, h2f2, h2f3⟩ :=
    hIter 3 (Nat.le_refl 3)
  -- `0x0d4`: `sub x15 x5 x8`, `0x0d8`: `jal x0 0x068`, `.Laddsub_ret` (`0x068..0x070`) + `ret`
  have hSubF := Core1Pure.of_step cid 0x0d4 (.sub .x15 .x5 .x8) 4 s2
    core1_util_ctrl_cert.2.2.2.2.2.2.1
    rfl (by simpa using h2pc) trivial
  obtain ⟨s2a, hs2a⟩ : ∃ x, x = s2.setR .x15 (t0v - s2.getR .x8) := ⟨_, rfl⟩
  have hSubFEq : execFastOp cid {} (.sub .x15 .x5 .x8) 4 s2 =
    { s2a with pc := BitVec.ofNat 32 0x0d8 } := by
    dsimp only [execFastOp]
    rw [h2x5, show s2.pc = BitVec.ofNat 32 0x0d4 by simpa using h2pc, hs2a]
    rfl
  rw [hSubFEq] at hSubF
  have hJRet :=
    Core1Pure.of_step cid 0x0d8 (.jal .x0 0xffffff90#32) 2 { s2a with pc := BitVec.ofNat 32 0x0d8 }
    core1_util_ctrl_cert.2.2.2.2.2.2.2.1
    rfl rfl trivial
  have hJRetEq : execFastOp cid {} (.jal .x0 0xffffff90#32) 2
    { s2a with pc := BitVec.ofNat 32 0x0d8 } =
      { s2a with pc := BitVec.ofNat 32 0x068 } := by dsimp only [execFastOp]; cases s2a; rfl
  rw [hJRetEq] at hJRet
  have hRetOps := core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPostR : opsReady ed25519_1core.imageBytes
      [.sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
       .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32]
         { s2a with pc := BitVec.ofNat 32 0x068 } := by
    dsimp only [opsReady, execOpPure, fastOpReady]
    refine ⟨?_, trivial, trivial, trivial, trivial⟩
    rw [getR_with_pc, hs2a, getR_setR_ne _ .x15 .x10 _ (by decide), h2x10]
    exact bv32_sw_ready (dstW + 2 * 3 + 1) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hPost :=
    Core1Pure.of_straight cid core1AddSubRetBlk 0x068 0x070 _
      { s2a with pc := BitVec.ofNat 32 0x068 }
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.1 hRetOps rfl hPostR
  obtain ⟨s3, hs3⟩ : ∃ x, x = execOpsPure
      [.sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
       .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32]
         { s2a with pc := BitVec.ofNat 32 0x068 } := ⟨_, rfl⟩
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
      else s2a.getR r := fun r => by
    rw [hs3]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, getR_with_pc, hs2a, reduceCtorEq, ↓reduceIte,
      h2x10, h2x11, h2x12, hsub28 dstW (by omega), hsub28 src1W (by omega), hsub28 src2W (by omega)]
  have hs3M : ∀ a,
    s3.mem a = if a = BitVec.ofNat 10 (dstW + 7) then t0v - s2.getR .x8 else s2.mem a := fun a => by
    rw [hs3]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, getR_with_pc]
    rw [hs2a]
    simp only [core1_getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte, h2x10, hidx7]
  have hRet :=
    Core1Pure.of_step cid 0x070 (.jalr .x0 .x1 0#32) 2 { s3 with pc := BitVec.ofNat 32 0x070 }
    core1_util_ctrl_cert.2.2.2.1
    rfl rfl trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 { s3 with pc := BitVec.ofNat 32 0x070 } =
      { s3 with pc := retPc } := by
    dsimp only [execFastOp]
    simp only [getR_with_pc, hs3R .x1, reduceCtorEq, ↓reduceIte]
    rw [hs2a, getR_setR_ne _ .x15 .x1 _ (by decide), h2x1, hra, BitVec.add_zero, hretAl]
    cases s3
    rfl
  rw [hRetEq] at hRet
  have hValMod : memVal8 s3 dstW % p25519 = feSub (memVal8 fs src1W) (memVal8 fs src2W) := by
    have hsplit8 : ∀ (st : FastState) w, memVal8 st w =
        feSubPrefix st.mem w 7 + 2 ^ 224 * (st.mem (BitVec.ofNat 10 (w + 7))).toNat := by
      intro st w
      have h := limbs32Val_append ((List.range 7).map fun i => st.mem (BitVec.ofNat 10 (w + i)))
        [st.mem (BitVec.ofNat 10 (w + 7))]
      have hmap : memSlice8 st w =
          ((List.range 7).map fun i =>
            st.mem (BitVec.ofNat 10 (w + i))) ++ [st.mem (BitVec.ofNat 10 (w + 7))] := by
        dsimp only [memSlice8, List.range, List.range.loop, List.map, List.cons_append,
          List.nil_append]
        simp only [Nat.add_zero]
      rw [memVal8, hmap, h]
      simp only [List.length_map, List.length_range, limbs32Val, Nat.mul_zero, Nat.add_zero]
      rfl
    have hs3_7 : feSubPrefix s3.mem dstW 7 = feSubPrefix s2.mem dstW 7 := by
      dsimp only [feSubPrefix]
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
    have ht0sub : ((t0v - s2.getR .x8).toNat : Int) =
      (t0v.toNat : Int) - ((s2.getR .x8).toNat : Int) := by
      have ht0ge : 2 ^ 31 ≤ t0v.toNat := hPF.2.1
      have ht0lt := t0v.isLt
      rw [BitVec.toNat_sub]; omega
    have hTot : (memVal8 s3 dstW : Int) =
        (memVal8 fs src1W : Int) - (memVal8 fs src2W : Int) + (k.toNat : Int) * (p25519 : Int) := by
      have h1 : (memVal8 s3 dstW : Int) = (feSubPrefix s2.mem dstW 7 : Int) +
          ((2 ^ 224 : Nat) : Int) * ((t0v.toNat : Int) - ((s2.getR .x8).toNat : Int)) := by
        have := congrArg (Nat.cast (R := Int)) (hsplit8 s3 dstW)
        rw [hs3_7, hs3M] at this
        simp only [↓reduceIte, Int.natCast_add, Int.natCast_mul] at this
        rw [ht0sub] at this; exact this
      have h2 : (memVal8 fs src1W : Int) =
        (feSubPrefix fs.mem src1W 7 : Int) + ((2 ^ 224 : Nat) : Int) * (a7.toNat : Int) := by
        have := congrArg (Nat.cast (R := Int)) (hsplit8 fs src1W)
        simpa [Int.natCast_add, Int.natCast_mul] using this
      have h3 : (memVal8 fs src2W : Int) =
        (feSubPrefix fs.mem src2W 7 : Int) + ((2 ^ 224 : Nat) : Int) * (b7.toNat : Int) := by
        have := congrArg (Nat.cast (R := Int)) (hsplit8 fs src2W)
        simpa [Int.natCast_add, Int.natCast_mul] using this
      have h255 : ((2 ^ 224 : Nat) : Int) * (2 ^ 31 : Int) = ((2 ^ 255 : Nat) : Int) := by decide
      have hkp : (k.toNat : Int) * (p25519 : Int) + 19 * (k.toNat : Int) =
          ((2 ^ 224 : Nat) : Int) * ((k.toNat : Int) * 2 ^ 31) := by
        have hpI : (p25519 : Int) = ((2 ^ 255 : Nat) : Int) - 19 := by decide
        rw [hpI, Int.mul_sub, ← h255]
        have : (k.toNat : Int) * (((2 ^ 224 : Nat) : Int) * 2 ^ 31) =
            ((2 ^ 224 : Nat) : Int) * ((k.toNat : Int) * 2 ^ 31) := by ac_rfl
        rw [this]; omega
      have hpfEq := congrArg (((2 ^ 224 : Nat) : Int) * ·) hPF.2.2.2
      simp only [Int.mul_add, Int.mul_sub] at hpfEq
      rw [h1, h2, h3, Int.mul_sub]
      have h2sum' : (feSubPrefix s2.mem dstW 7 : Int) -
        ((2 ^ 224 : Nat) : Int) * ((s2.getR .x8).toNat : Int) =
          (feSubPrefix fs.mem src1W 7 : Int) - (feSubPrefix fs.mem src2W 7 : Int) -
            19 * (k.toNat : Int) := by
        simpa only [show 2 * 3 + 1 = 7 by decide, show 32 * 7 = 224 by decide] using h2sum
      omega
    have hModInt : ((memVal8 s3 dstW % p25519 : Nat) : Int) =
        ((feSub (memVal8 fs src1W) (memVal8 fs src2W) : Nat) : Int) := by
      rw [Int.natCast_emod, hTot, Int.add_mul_emod_self_right]
      unfold feSub
      have hbp : memVal8 fs src2W % p25519 < p25519 := Nat.mod_lt _ p25519_pos
      have hdiv := Nat.div_add_mod (memVal8 fs src2W) p25519
      have heq : ((memVal8 fs src1W + p25519 - memVal8 fs src2W % p25519 : Nat) : Int) =
          (memVal8 fs src1W : Int) - (memVal8 fs src2W : Int) +
          ((memVal8 fs src2W / p25519 + 1 : Nat) : Int) * (p25519 : Int) := by
        have hsub : memVal8 fs src2W % p25519 ≤ memVal8 fs src1W + p25519 := by omega
        have hI : (memVal8 fs src2W : Int) =
          (p25519 : Int) * (memVal8 fs src2W / p25519 : Int) + (memVal8 fs src2W % p25519 : Int) :=
          by
          exact_mod_cast hdiv.symm
        rw [Int.natCast_sub hsub, Int.natCast_add, Int.natCast_add, Int.add_mul,
          Int.natCast_one, Int.one_mul, Int.mul_comm _ (p25519 : Int)]
        omega
      rw [Int.natCast_emod, heq, Int.add_mul_emod_self_right]
    exact Int.natCast_inj.mp hModInt
  refine ⟨{ s3 with pc := retPc }, ?_, rfl, hValMod,
    fun a ha => by
      rw [mem_with_pc, hs3M]
      have hne : a ≠ BitVec.ofNat 10 (dstW + 7) := fun he => by
        subst he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at ha
        omega
      simp only [hne, ↓reduceIte]; exact h2fm a (by omega),
    by simp only [getR_with_pc, hs3R .x2, reduceCtorEq, ↓reduceIte]; rw [hs2a,
      getR_setR_ne _ .x15 .x2 _ (by decide)]; exact h2x2,
    by simp only [getR_with_pc, hs3R .x1, reduceCtorEq, ↓reduceIte]; rw [hs2a,
      getR_setR_ne _ .x15 .x1 _ (by decide)]; exact h2x1,
    by simp only [getR_with_pc, hs3R .x10, reduceCtorEq, ↓reduceIte, ha0],
    by simp only [getR_with_pc, hs3R .x11, reduceCtorEq, ↓reduceIte, ha1],
    by simp only [getR_with_pc, hs3R .x12, ↓reduceIte, ha2],
    by simp only [getR_with_pc, hs3R .x26, reduceCtorEq, ↓reduceIte]; rw [hs2a,
      getR_setR_ne _ .x15 .x26 _ (by decide)]; exact h2x26,
    by simp only [getR_with_pc, hs3R .x27, reduceCtorEq, ↓reduceIte]; rw [hs2a,
      getR_setR_ne _ .x15 .x27 _ (by decide)]; exact h2x27,
    by rw [f0_with_pc, hs3]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR, f0_writeMem,
      hs2a, h2f0],
    by rw [f1_with_pc, hs3]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR, f1_writeMem,
      hs2a, h2f1],
    by rw [f2_with_pc, hs3]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR, f2_writeMem,
      hs2a, h2f2],
    by rw [f3_with_pc, hs3]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR, f3_writeMem,
      hs2a, h2f3]⟩
  have hchain :=
    (((((((hPre.trans hJmp).trans hB1).trans hBr1).trans hLoop).trans hSubF).trans hJRet).trans
    hPost).trans hRet
  simpa only [feSubPcs, List.append_assoc, List.cons_append, List.nil_append] using hchain

/-! ## 2. `.Lfrz_cmov_call` & `fe_freeze` (`0x70a..0x772`) -/

/-- Closed PC trace of `.Lfrz_cmov_call` (`0x75c..0x772`) and `fe_freeze` (`0x70a..0x75a`). -/
def frzCmovPcs : List (BitVec 32) :=
  [0x0000075c#32] ++
  (List.range 8).flatMap (fun _ => fastBlockPcs core1FrzCmovBlk ++ [0x00000770#32]) ++
  [0x00000772#32]

def feFreezePcs : List (BitVec 32) :=
  fastBlockPcs core1FrzPreBlk ++
  (List.range 8).flatMap (fun _ => fastBlockPcs core1FrzPropBlk ++ [0x0000072e#32]) ++
  fastBlockPcs core1FrzMidBlk ++
  (List.range 8).flatMap (fun _ => fastBlockPcs core1FrzP2Blk ++ [0x00000746#32]) ++
  fastBlockPcs core1FrzPreCmovBlk ++ [0x0000074e#32] ++ frzCmovPcs ++
  fastBlockPcs core1FrzPostBlk ++ [0x0000075a#32]

theorem core1_frz_cmov_spec (cid : CoreId) (fs : FastState) (dstW : Nat)
    (alt : List (BitVec 32)) (mask retPc : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024) (haltLen : alt.length = 8)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hpc : fs.pc = 0x0000075c#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hs0 : fs.getR .x8 = mask)
    (hf2 : fs.f2.entries = alt)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid frzCmovPcs fs fs' ∧
      fs'.pc = retPc ∧
      memSlice8 fs' dstW = (if mask = 0#32 then memSlice8 fs dstW else alt) ∧
      fs'.getR .x13 =
        (if mask = 0#32 then fs.mem (BitVec.ofNat 10 (dstW + 7)) else alt.getD 7 0#32) ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 8)) ∧
      fs'.f2.entries = [] ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f3 = fs.f3 := by
  have h1 := Core1Pure.of_step cid 0x75c (.addi .x9 .x0 8#32) 2 fs
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x9 .x0 8#32) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h1
  have h1R : ∀ r, fs1.getR r = if r = .x9 then 8#32 else fs.getR r := fun r => by
    rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, core1_getR_setR_ite]; simp [core1_getR_x0]
  have h1pc : fs1.pc = 0x0000075e#32 := by rw [hfs1]; dsimp only [execFastOp]; rw [hpc]; rfl
  have h1m : fs1.mem = fs.mem := by rw [hfs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h1f2 : fs1.f2 = fs.f2 := by rw [hfs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR]
  let sel (i : Nat) : BitVec 32 :=
    if mask = 0#32 then fs.mem (BitVec.ofNat 10 (dstW + i)) else alt.getD i 0#32
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ 8 ∧
    s.pc = BitVec.ofNat 32 (if i = 8 then 0x772 else 0x75e) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (dstW + i)) ∧
    s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    s.getR .x8 = mask ∧
    s.f2.entries = alt.drop i ∧
    (0 < i → s.getR .x13 = sel (i - 1)) ∧
    (∀ k, k < i → s.mem (BitVec.ofNat 10 (dstW + k)) = sel k) ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + i ≤ a.toNat → s.mem a = fs.mem a) ∧
    s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
    s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = fs.getR .x27 ∧
    s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f3 = fs.f3
  have hStep : ∀ i s, i < 8 → Inv i s →
      ∃ s', Core1Pure cid (fastBlockPcs core1FrzCmovBlk ++ [0x00000770#32]) s s' ∧ Inv (i + 1) s' :=
        by
    intro i s hiLt ⟨_, hspc, hs10, hs9, hs8, hsf2, _, hcm, hfm, hs2, hs1, hs26, hs27, hsf0, hsf1,
      hsf3⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x75e := by simp [show i ≠ 8 by omega] at hspc; exact hspc
    have hDrop : alt.drop i = alt.getD i 0#32 :: alt.drop (i + 1) := by
      have hi' : i < alt.length := by omega
      rw [List.drop_eq_getElem_cons hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        Option.getD_some]
    have hf2c : s.f2.entries = alt.getD i 0#32 :: alt.drop (i + 1) := hsf2.trans hDrop
    have hPop : s.f2.pop = (alt.getD i 0#32, BioFifo.mk (alt.drop (i + 1)) (alt.getD i 0#32)) := by
      simp [BioFifo.pop, hf2c]
    have hR2 : s.f2.readable = true := by simp [BioFifo.readable, hf2c]
    have hReady : opsReady ed25519_1core.imageBytes
        [.lw .x13 .x10 0#32, .fifoPop .x14 2, .xor_ .x15 .x13 .x14, .and_ .x15 .x15 .x8,
         .xor_ .x13 .x13 .x15, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32,
           .addi .x9 .x9 0xffffffff#32] s := by
      dsimp only [opsReady, execOpPure, fastOpReady]
      have hlw := bv32_lw_ready (dstW + i) 0 (by omega) rfl
      have hsw := bv32_sw_ready (dstW + i) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
      simp only [getFifo_2, f2_setR, hR2, core1_getR_setR_ite, getR_setFifo, reduceCtorEq,
        ↓reduceIte,
        hs10, hlw.1, hlw.2, hsw.1, and_self]
    have hB := Core1Pure.of_straight cid core1FrzCmovBlk 0x75e 0x770 _ s
      core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hpc0 hReady
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.lw .x13 .x10 0#32, .fifoPop .x14 2, .xor_ .x15 .x13 .x14, .and_ .x15 .x15 .x8,
         .xor_ .x13 .x13 .x15, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32,
           .addi .x9 .x9 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hidx : (BitVec.ofNat 32 (4 * (dstW + i)) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (dstW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (dstW + i) 0 (by omega)
    have h10' : BitVec.ofNat 32 (4 * (dstW + i)) + 4#32 = BitVec.ofNat 32 (4 * (dstW + (i + 1))) :=
      by
      simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
    have h9' : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
      exact bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsrc : s.mem (BitVec.ofNat 10 (dstW + i)) = fs.mem (BitVec.ofNat 10 (dstW + i)) :=
      hfm _ (by right; simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : dstW + i < 1024)]; omega)
    have hsel : fs.mem (BitVec.ofNat 10 (dstW + i)) ^^^
        ((fs.mem (BitVec.ofNat 10 (dstW + i)) ^^^ alt.getD i 0#32) &&& mask) = sel i :=
      bv32_cmov_ite _ _ mask hmask
    have hsmR : ∀ r, sm.getR r =
        if r = .x9 then BitVec.ofNat 32 (8 - (i + 1))
        else if r = .x10 then BitVec.ofNat 32 (4 * (dstW + (i + 1)))
        else if r = .x13 then sel i
        else if r = .x15 then (fs.mem (BitVec.ofNat 10 (dstW + i)) ^^^ alt.getD i 0#32) &&& mask
        else if r = .x14 then alt.getD i 0#32
        else s.getR r := fun r => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [getFifo_2, f2_setR, hPop, core1_getR_setR_ite, getR_writeMem, getR_setFifo,
        reduceCtorEq, ↓reduceIte,
        hs10, hs9, hs8, hidx, hsrc, hsel, h10', h9']
      cases r <;> rfl
    have hsmM : ∀ a, sm.mem a = if a = BitVec.ofNat 10 (dstW + i) then sel i else s.mem a :=
      fun a => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [getFifo_2, f2_setR, hPop, mem_setR, core1_mem_writeMem_ite, mem_setFifo,
        core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hs10, hs8, hidx, hsrc, hsel]
    have hsmf2 : sm.f2.entries = alt.drop (i + 1) := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [getFifo_2, f2_setR, hPop, f2_writeMem, f2_setFifo_2]
    have hBr :=
      Core1Pure.of_step cid 0x770 (.bne .x9 .x0 0xffffffee#32) 2
        { sm with pc := BitVec.ofNat 32 0x770 }
      core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rfl rfl trivial
    have hBrEq : execFastOp cid {} (.bne .x9 .x0 0xffffffee#32) 2
      { sm with pc := BitVec.ofNat 32 0x770 } =
        { sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0x772 else 0x75e) } := by
      dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, hsmR .x9, core1_getR_x0]
      by_cases hlast : i + 1 = 8
      · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases sm; rfl
      · have hne : BitVec.ofNat 32 (8 - (i + 1)) ≠ 0#32 := fun he => by
          have := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          omega
        simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]; cases sm; rfl
    rw [hBrEq] at hBr
    refine ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0x772 else 0x75e) },
      hB.trans hBr, by omega, rfl,
      by rw [getR_with_pc, hsmR .x10]; rfl,
      by rw [getR_with_pc, hsmR .x9]; rfl,
      by rw [getR_with_pc, hsmR .x8]; exact hs8,
      by rw [f2_with_pc]; exact hsmf2,
      fun _ => by rw [getR_with_pc, hsmR .x13]; simp,
      fun k hk => by
        rw [mem_with_pc, hsmM]
        by_cases hki : k = i
        · subst hki; simp
        · have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + i) := fun he => by
            have := congrArg BitVec.toNat he
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
              Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at this; omega
          simp only [hne, ↓reduceIte]; exact hcm k (by omega),
      fun a ha => by
        rw [mem_with_pc, hsmM]
        have hne : a ≠ BitVec.ofNat 10 (dstW + i) := fun he => by
          subst he
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at ha
          omega
        simp only [hne, ↓reduceIte]; exact hfm a (by omega),
      by rw [getR_with_pc, hsmR .x2]; exact hs2,
      by rw [getR_with_pc, hsmR .x1]; exact hs1,
      by rw [getR_with_pc, hsmR .x26]; exact hs26,
      by rw [getR_with_pc, hsmR .x27]; exact hs27,
      by rw [f0_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR,
        f0_writeMem, f0_setFifo_2, hsf0],
      by rw [f1_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
        f1_writeMem, f1_setFifo_2, hsf1],
      by rw [f3_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR,
        f3_writeMem, f3_setFifo_2, hsf3]⟩
  have hInv0 : Inv 0 fs1 :=
    ⟨by decide, h1pc, by rw [h1R .x10]; simpa using ha0, by rw [h1R .x9]; rfl,
     by rw [h1R .x8]; exact hs0, by rw [h1f2, hf2]; rfl, fun h => by omega,
     fun _ hk => by omega, fun a _ => congrFun h1m a,
     by rw [h1R .x2]; rfl, by rw [h1R .x1]; rfl, by rw [h1R .x26]; rfl, by rw [h1R .x27]; rfl,
     by rw [hfs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR],
     by rw [hfs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR],
     by rw [hfs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR]⟩
  have hIter : ∀ n, n ≤ 8 → ∃ s',
      Core1Pure cid ((List.range n).flatMap (fun _ =>
        fastBlockPcs core1FrzCmovBlk ++ [0x00000770#32])) fs1 s' ∧
      Inv n s' := by
    intro n hn; induction n with
    | zero => exact ⟨fs1, Core1Pure.refl _ _, hInv0⟩
    | succ k ih =>
      have ⟨sk, hexk, hik⟩ := ih (by omega)
      have ⟨sk1, hexk1, hik1⟩ := hStep k sk (by omega) hik
      refine ⟨sk1, ?_, hik1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexk.trans hexk1
  have ⟨s2, hLoop, _, h2pc, h2x10, _, _, h2f2, h2x13, h2cm, h2fm, h2x2, h2x1, h2x26, h2x27, h2f0,
    h2f1, h2f3⟩ :=
    hIter 8 (Nat.le_refl 8)
  have hRet := Core1Pure.of_step cid 0x772 (.jalr .x0 .x1 0#32) 2 s2
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl (by simpa using h2pc) trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 s2 = { s2 with pc := retPc } := by
    dsimp only [execFastOp]; rw [h2x1, hra, BitVec.add_zero, hretAl]; cases s2; rfl
  rw [hRetEq] at hRet
  have hSlice : memSlice8
    { s2 with pc := retPc } dstW = (if mask = 0#32 then memSlice8 fs dstW else alt) := by
    have h0 := h2cm 0 (by decide); simp only [Nat.add_zero] at h0
    rcases alt with _ | ⟨y0,
      _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at haltLen
    rcases hmask with rfl | rfl <;>
      simp [memSlice8, sel, h0, h2cm 1 (by decide), h2cm 2 (by decide),
        h2cm 3 (by decide), h2cm 4 (by decide), h2cm 5 (by decide), h2cm 6 (by decide),
          h2cm 7 (by decide)]
  exact ⟨{ s2 with pc := retPc }, (h1.trans hLoop).trans hRet, rfl, hSlice,
    by rw [getR_with_pc]; exact h2x13 (by decide), h2x10,
    by rw [f2_with_pc, h2f2, List.drop_eq_nil_iff.mpr (by omega)],
    h2fm, h2x2, h2x1, h2x26, h2x27, h2f0, h2f1, h2f3⟩

private noncomputable def feFrzPsum (dstW : Nat) (m : BitVec 10 → BitVec 32) (k : Nat) : Nat :=
  limbs32Val ((List.range k).map fun i => m (BitVec.ofNat 10 (dstW + i)))

private def FeFrzInv1 (fs s0 : FastState) (dstW : Nat) (retPc x7 : BitVec 32)
    (i : Nat) (s : FastState) : Prop :=
  i ≤ 8 ∧
  s.pc = BitVec.ofNat 32 (if i = 8 then 0x730 else 0x720) ∧
  s.getR .x15 = BitVec.ofNat 32 (4 * (dstW + i)) ∧
  s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
  (0 < i → (s.getR .x5).toNat ≤ 1) ∧
  feFrzPsum dstW s.mem i + 2 ^ (32 * i) * (s.getR .x5).toNat =
    feFrzPsum dstW s0.mem i + 19 * (x7.toNat / 2 ^ 31) ∧
  (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + i ≤ a.toNat → s.mem a = s0.mem a) ∧
  s.getR .x2 = fs.getR .x2 ∧ s.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
  s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = retPc ∧
  s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3

private theorem core1_fe_freeze_step1 (cid : CoreId) (fs s0 : FastState) (dstW : Nat)
    (retPc x7 : BitVec 32) (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (i : Nat) (s : FastState) (hiLt : i < 8)
    (hInv : FeFrzInv1 fs s0 dstW retPc x7 i s) :
    ∃ s', Core1Pure cid (fastBlockPcs core1FrzPropBlk ++ [0x0000072e#32]) s s' ∧
      FeFrzInv1 fs s0 dstW retPc x7 (i + 1) s' := by
  rcases hInv with ⟨_, hspc, hs15, hs9, _, hps, hfm, hs2, hs10, hs26, hs27,
    hsf0, hsf1, hsf2, hsf3⟩
  have hpc0 : s.pc = BitVec.ofNat 32 0x720 := by simp [show i ≠ 8 by omega] at hspc; exact hspc
  have hReady : opsReady ed25519_1core.imageBytes
      [.lw .x13 .x15 0#32, .add .x13 .x13 .x5, .sltu .x5 .x13 .x5,
       .sw .x13 .x15 0#32, .addi .x15 .x15 4#32, .addi .x9 .x9 0xffffffff#32] s := by
    dsimp only [opsReady, execOpPure, fastOpReady]
    have hlw := bv32_lw_ready (dstW + i) 0 (by omega) rfl
    have hsw := bv32_sw_ready (dstW + i) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hs15,
      hlw.1, hlw.2, hsw.1, and_self]
  have hB := Core1Pure.of_straight cid core1FrzPropBlk 0x720 0x72e _ s
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpc0 hReady
  obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
      [.lw .x13 .x15 0#32, .add .x13 .x13 .x5, .sltu .x5 .x13 .x5,
       .sw .x13 .x15 0#32, .addi .x15 .x15 4#32, .addi .x9 .x9 0xffffffff#32] s := ⟨_, rfl⟩
  rw [← hsm_eq] at hB
  have hidx : (BitVec.ofNat 32 (4 * (dstW + i)) + 0#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (dstW + i) := by
    simpa [Nat.add_zero] using extractWordIdx_add (dstW + i) 0 (by omega)
  have h15' : BitVec.ofNat 32 (4 * (dstW + i)) + 4#32 = BitVec.ofNat 32 (4 * (dstW + (i + 1))) :=
    by
    simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
  have h9' : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    exact bv32_dec_ofNat _ _ (by omega) (by omega)
  have hcur : s.mem (BitVec.ofNat 10 (dstW + i)) = s0.mem (BitVec.ofNat 10 (dstW + i)) :=
    hfm _ (by right; simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : dstW + i < 1024)]; omega)
  have haddC := bv32_add_carry (s0.mem (BitVec.ofNat 10 (dstW + i))) (s.getR .x5)
  have hcLe : (if s0.mem (BitVec.ofNat 10 (dstW + i)) + s.getR .x5 <
    s.getR .x5 then 1#32 else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hsmR : ∀ r, sm.getR r =
      if r = .x9 then BitVec.ofNat 32 (8 - (i + 1))
      else if r = .x15 then BitVec.ofNat 32 (4 * (dstW + (i + 1)))
      else if r =
        .x5 then if s0.mem (BitVec.ofNat 10 (dstW + i)) + s.getR .x5 <
        s.getR .x5 then 1#32 else 0#32
      else if r = .x13 then s0.mem (BitVec.ofNat 10 (dstW + i)) + s.getR .x5
      else s.getR r := fun r => by
    rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte, hs15, hs9, hidx,
      hcur, h15', h9']
    cases r <;> rfl
  have hsmM : ∀ a,
    sm.mem a = if a =
    BitVec.ofNat 10 (dstW + i) then s0.mem (BitVec.ofNat 10 (dstW + i)) +
    s.getR .x5 else s.mem a := fun a => by
    rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hs15, hidx, hcur]
  have hBr :=
    Core1Pure.of_step cid 0x72e (.bne .x9 .x0 0xfffffff2#32) 2
      { sm with pc := BitVec.ofNat 32 0x72e }
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl rfl trivial
  have hBrEq : execFastOp cid {} (.bne .x9 .x0 0xfffffff2#32) 2
    { sm with pc := BitVec.ofNat 32 0x72e } =
      { sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0x730 else 0x720) } := by
    dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, hsmR .x9, core1_getR_x0]
    by_cases hlast : i + 1 = 8
    · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases sm
      rfl
    · have hne : BitVec.ofNat 32 (8 - (i + 1)) ≠ 0#32 := fun he => by
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]; cases sm; rfl
  rw [hBrEq] at hBr
  have hpsNext : feFrzPsum dstW sm.mem (i + 1) + 2 ^ (32 * (i + 1)) * (sm.getR .x5).toNat =
      feFrzPsum dstW s0.mem (i + 1) + 19 * (x7.toNat / 2 ^ 31) := by
    have hrec : ∀ m k,
      feFrzPsum dstW m (k + 1) =
        feFrzPsum dstW m k + 2 ^ (32 * k) * (m (BitVec.ofNat 10 (dstW + k))).toNat := by
      intro m k; dsimp only [feFrzPsum]
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, limbs32Val_append,
        List.length_map, List.length_range]; dsimp only [limbs32Val]; simp
    have hlo : feFrzPsum dstW sm.mem i = feFrzPsum dstW s.mem i := by
      dsimp only [feFrzPsum]
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [hsmM]
      have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + i) := fun he => by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
          Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at this; omega
      simp [hne]
    have hpow : 2 ^ (32 * i) * 2 ^ 32 = 2 ^ (32 * (i + 1)) := by rw [← Nat.pow_add]; congr 1
    have hmul32 : ∀ x, 2 ^ (32 * i) * (x * 2 ^ 32) = 2 ^ (32 * (i + 1)) * x := fun x => by
      rw [Nat.mul_left_comm, hpow, Nat.mul_comm]
    have hcEq : (if s0.mem (BitVec.ofNat 10 (dstW + i)) + s.getR .x5 <
      s.getR .x5 then 1#32 else 0#32).toNat =
        if s0.mem (BitVec.ofNat 10 (dstW + i)) + s.getR .x5 < s.getR .x5 then 1 else 0 := by
      split <;> rfl
    have hc' := congrArg (2 ^ (32 * i) * ·) haddC
    rw [Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _), hmul32] at hc'
    rw [hrec sm.mem i, hrec s0.mem i, hlo, hsmM, hsmR .x5]
    simp only [reduceCtorEq, ↓reduceIte, hcEq]; omega
  refine ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0x730 else 0x720) },
    hB.trans hBr, by omega, rfl,
    by rw [getR_with_pc, hsmR .x15]; rfl, by rw [getR_with_pc, hsmR .x9]; rfl,
    fun _ => by rw [getR_with_pc, hsmR .x5]; exact hcLe,
    by rw [mem_with_pc, getR_with_pc]; exact hpsNext,
    fun a ha => by
      rw [mem_with_pc, hsmM]
      have hne : a ≠ BitVec.ofNat 10 (dstW + i) := fun he => by
        subst he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at ha
        omega
      simp only [hne, ↓reduceIte]; exact hfm a (by omega),
    by rw [getR_with_pc, hsmR .x2]; exact hs2, by rw [getR_with_pc, hsmR .x10]; exact hs10,
    by rw [getR_with_pc, hsmR .x26]; exact hs26, by rw [getR_with_pc, hsmR .x27]; exact hs27,
    by rw [f0_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR,
      f0_writeMem, hsf0],
    by rw [f1_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
      f1_writeMem, hsf1],
    by rw [f2_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
      f2_writeMem, hsf2],
    by rw [f3_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR,
      f3_writeMem, hsf3]⟩

private def FeFrzInv2 (fs s1 : FastState) (dstW : Nat) (retPc : BitVec 32)
    (i : Nat) (s : FastState) : Prop :=
  i ≤ 8 ∧
  s.pc = BitVec.ofNat 32 (if i = 8 then 0x748 else 0x736) ∧
  s.getR .x10 = BitVec.ofNat 32 (4 * (dstW + i)) ∧
  s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
  s.f2.entries.length = i ∧
  (0 < i → s.getR .x14 = s.f2.entries.getD (i - 1) 0#32) ∧
  limbs32Val s.f2.entries + 2 ^ (32 * i) * (s.getR .x5).toNat = feFrzPsum dstW s1.mem i + 19 ∧
  s.mem = s1.mem ∧ s.getR .x15 = BitVec.ofNat 32 (4 * dstW) ∧
  s.getR .x2 = fs.getR .x2 ∧ s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = retPc ∧
  s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f3 = fs.f3

private theorem core1_fe_freeze_step2 (cid : CoreId) (fs s1 : FastState) (dstW : Nat)
    (retPc : BitVec 32) (hdHi : dstW + 8 ≤ 1024)
    (i : Nat) (s : FastState) (hiLt : i < 8)
    (hInv : FeFrzInv2 fs s1 dstW retPc i s) :
    ∃ s', Core1Pure cid (fastBlockPcs core1FrzP2Blk ++ [0x00000746#32]) s s' ∧
      FeFrzInv2 fs s1 dstW retPc (i + 1) s' := by
  rcases hInv with ⟨_, hspc, hs10, hs9, hf2L, _, hps, hsm, hs15, hs2, hs26, hs27,
    hsf0, hsf1, hsf3⟩
  have hpc0 : s.pc = BitVec.ofNat 32 0x736 := by simp [show i ≠ 8 by omega] at hspc; exact hspc
  have hwr : s.f2.writable = true := by simp [BioFifo.writable, bioFifoDepth, hf2L]; omega
  have hReady : opsReady ed25519_1core.imageBytes
      [.lw .x13 .x10 0#32, .add .x14 .x13 .x5, .sltu .x5 .x14 .x5,
       .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] s := by
    dsimp only [opsReady, execOpPure, fastOpReady]
    have hlw := bv32_lw_ready (dstW + i) 0 (by omega) rfl
    simp only [getFifo_2, f2_setR, hwr, hs10, hlw.1, hlw.2, and_self]
  have hB := Core1Pure.of_straight cid core1FrzP2Blk 0x736 0x746 _ s
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpc0 hReady
  obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
      [.lw .x13 .x10 0#32, .add .x14 .x13 .x5, .sltu .x5 .x14 .x5,
       .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] s := ⟨_, rfl⟩
  rw [← hsm_eq] at hB
  have hidx : (BitVec.ofNat 32 (4 * (dstW + i)) + 0#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (dstW + i) := by
    simpa [Nat.add_zero] using extractWordIdx_add (dstW + i) 0 (by omega)
  have h10' : BitVec.ofNat 32 (4 * (dstW + i)) + 4#32 = BitVec.ofNat 32 (4 * (dstW + (i + 1))) :=
    by
    simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
  have h9' : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    exact bv32_dec_ofNat _ _ (by omega) (by omega)
  let wi := s1.mem (BitVec.ofNat 10 (dstW + i)) + s.getR .x5
  have haddC := bv32_add_carry (s1.mem (BitVec.ofNat 10 (dstW + i))) (s.getR .x5)
  have hsmR : ∀ r, sm.getR r =
      if r = .x9 then BitVec.ofNat 32 (8 - (i + 1))
      else if r = .x10 then BitVec.ofNat 32 (4 * (dstW + (i + 1)))
      else if r = .x5 then if wi < s.getR .x5 then 1#32 else 0#32
      else if r = .x14 then wi
      else if r = .x13 then s1.mem (BitVec.ofNat 10 (dstW + i))
      else s.getR r := fun r => by
    rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hs10, hs9, hidx, hsm,
      h10', h9']
    cases r <;> rfl
  have hsmf2 : sm.f2.entries = s.f2.entries ++ [wi] := by
    rw [hsm_eq]; dsimp only [execOpsPure, execOpPure, wi]
    simp only [f2_setR, f2_setFifo_2, getFifo_2, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hs10, hidx, hsm, BioFifo.push, hwr]
  have hsmm : sm.mem = s1.mem := by
    rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR, mem_setFifo, hsm]
  have hBr :=
    Core1Pure.of_step cid 0x746 (.bne .x9 .x0 0xfffffff0#32) 2
      { sm with pc := BitVec.ofNat 32 0x746 }
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl rfl trivial
  have hBrEq : execFastOp cid {} (.bne .x9 .x0 0xfffffff0#32) 2
    { sm with pc := BitVec.ofNat 32 0x746 } =
      { sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0x748 else 0x736) } := by
    dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, hsmR .x9, core1_getR_x0]
    by_cases hlast : i + 1 = 8
    · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases sm
      rfl
    · have hne : BitVec.ofNat 32 (8 - (i + 1)) ≠ 0#32 := fun he => by
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]; cases sm; rfl
  rw [hBrEq] at hBr
  have hpsNext : limbs32Val sm.f2.entries + 2 ^ (32 * (i + 1)) * (sm.getR .x5).toNat =
    feFrzPsum dstW s1.mem (i + 1) + 19 := by
    have hrec : feFrzPsum dstW s1.mem (i + 1) =
      feFrzPsum dstW s1.mem i + 2 ^ (32 * i) * (s1.mem (BitVec.ofNat 10 (dstW + i))).toNat := by
      dsimp only [feFrzPsum]
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, limbs32Val_append,
        List.length_map, List.length_range]; dsimp only [limbs32Val]; simp
    have hpow : 2 ^ (32 * i) * 2 ^ 32 = 2 ^ (32 * (i + 1)) := by rw [← Nat.pow_add]; congr 1
    have hmul32 : ∀ x, 2 ^ (32 * i) * (x * 2 ^ 32) = 2 ^ (32 * (i + 1)) * x := fun x => by
      rw [Nat.mul_left_comm, hpow, Nat.mul_comm]
    have hcEq : (if wi < s.getR .x5 then 1#32 else 0#32).toNat =
        if s1.mem (BitVec.ofNat 10 (dstW + i)) + s.getR .x5 < s.getR .x5 then 1 else 0 := by
      dsimp only [wi]; split <;> rfl
    have hc' := congrArg (2 ^ (32 * i) * ·) haddC
    rw [Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _), hmul32] at hc'
    rw [hsmf2, limbs32Val_append, hf2L, hrec, hsmR .x5]
    simp only [reduceCtorEq, ↓reduceIte, limbs32Val, Nat.mul_zero, Nat.add_zero, hcEq]
    dsimp only [wi]
    omega
  refine ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0x748 else 0x736) },
    hB.trans hBr, by omega, rfl,
    by rw [getR_with_pc, hsmR .x10]; rfl, by rw [getR_with_pc, hsmR .x9]; rfl,
    by rw [f2_with_pc, hsmf2]; simp [hf2L],
    fun _ => by
      simp only [getR_with_pc, hsmR .x14, reduceCtorEq, ↓reduceIte, hsmf2]
      rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        hf2L, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some],
    by rw [f2_with_pc, getR_with_pc]; exact hpsNext,
    by rw [mem_with_pc]; exact hsmm,
    by rw [getR_with_pc, hsmR .x15]; exact hs15,
    by rw [getR_with_pc, hsmR .x2]; exact hs2,
    by rw [getR_with_pc, hsmR .x26]; exact hs26,
    by rw [getR_with_pc, hsmR .x27]; exact hs27,
    by rw [f0_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR,
      f0_setFifo_2, hsf0],
    by rw [f1_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
      f1_setFifo_2, hsf1],
    by rw [f3_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR,
      f3_setFifo_2, hsf3]⟩

private theorem feFreeze_final_mod_eq (fs s0 s1 s4 s5 : FastState) (dstW : Nat)
    (x7 mask : BitVec 32) (Zlist : List (BitVec 32))
    (hdHi : dstW + 8 ≤ 1024)
    (hXsplit : memVal8 fs dstW = memVal8 s0 dstW + 2 ^ 255 * (x7.toNat / 2 ^ 31))
    (hYval : memVal8 s1 dstW = memVal8 s0 dstW + 19 * (x7.toNat / 2 ^ 31) ∧
      memVal8 s1 dstW < 2 ^ 255 + 19)
    (h2f2L : Zlist.length = 8)
    (hZval : limbs32Val Zlist = memVal8 s1 dstW + 19)
    (hMaskEq : mask = if (Zlist.getD 7 0#32).toNat < 2 ^ 31 then 0#32 else 0xffffffff#32)
    (h4sl' : memSlice8 s4 dstW = if mask = 0#32 then memSlice8 s1 dstW else Zlist)
    (h4x13' : s4.getR .x13 =
      if mask = 0#32 then s1.mem (BitVec.ofNat 10 (dstW + 7)) else Zlist.getD 7 0#32)
    (hs5M : ∀ a, s5.mem a = if a = BitVec.ofNat 10 (dstW + 7)
      then ((s4.getR .x13 <<< 1) >>> 1) else s4.mem a) :
    memVal8 s5 dstW = memVal8 fs dstW % p25519 := by
  have hYmod : memVal8 s1 dstW % p25519 = memVal8 fs dstW % p25519 := by
    have hpDef : p25519 = 2 ^ 255 - 19 := rfl
    have h19 : 19 ≤ 2 ^ 255 := by decide +kernel
    have hEq : memVal8 fs dstW = memVal8 s1 dstW + (x7.toNat / 2 ^ 31) * p25519 := by
      rw [hXsplit, hYval.1, hpDef, Nat.mul_sub, Nat.mul_comm _ (2 ^ 255)]
      have hle : (x7.toNat / 2 ^ 31) * 19 ≤ (x7.toNat / 2 ^ 31) * 2 ^ 255 :=
        Nat.mul_le_mul_left _ h19
      omega
    rw [hEq, Nat.add_mul_mod_self_right]
  have hClear : ∀ (w : BitVec 32), ((w <<< 1) >>> 1).toNat = w.toNat % 2 ^ 31 :=
    fun w => (feFreeze_top_exact w).2
  have h7Z : limbs32Val Zlist / 2 ^ 224 = (Zlist.getD 7 0#32).toNat := by
    have hlen : Zlist.length = 8 := h2f2L
    generalize Zlist = zl at hlen ⊢
    match zl, hlen with
    | [z0, z1, z2, z3, z4, z5, z6, z7], _ =>
      have hsp := limbs32Val_append [z0, z1, z2, z3, z4, z5, z6] [z7]
      have hlt := limbs32Val_lt [z0, z1, z2, z3, z4, z5, z6]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp hlt
      have h7e : limbs32Val [z7] = z7.toNat := by dsimp only [limbs32Val]; omega
      rw [hsp, h7e, show 32 * 7 = 224 by decide,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt (by simpa using hlt), Nat.zero_add]; rfl
  have h7Y : memVal8 s1 dstW / 2 ^ 224 = (s1.mem (BitVec.ofNat 10 (dstW + 7))).toNat := by
    have hsp :=
      limbs32Val_append [s1.mem (BitVec.ofNat 10 dstW), s1.mem (BitVec.ofNat 10 (dstW + 1)),
      s1.mem (BitVec.ofNat 10 (dstW + 2)), s1.mem (BitVec.ofNat 10 (dstW + 3)),
      s1.mem (BitVec.ofNat 10 (dstW + 4)), s1.mem (BitVec.ofNat 10 (dstW + 5)),
      s1.mem (BitVec.ofNat 10 (dstW + 6))] [s1.mem (BitVec.ofNat 10 (dstW + 7))]
    have hlt := limbs32Val_lt [s1.mem (BitVec.ofNat 10 dstW), s1.mem (BitVec.ofNat 10 (dstW + 1)),
      s1.mem (BitVec.ofNat 10 (dstW + 2)), s1.mem (BitVec.ofNat 10 (dstW + 3)),
      s1.mem (BitVec.ofNat 10 (dstW + 4)), s1.mem (BitVec.ofNat 10 (dstW + 5)),
      s1.mem (BitVec.ofNat 10 (dstW + 6))]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp hlt
    have h7e : limbs32Val [s1.mem (BitVec.ofNat 10 (dstW + 7))] =
      (s1.mem (BitVec.ofNat 10 (dstW + 7))).toNat := by
      dsimp only [limbs32Val]; omega
    rw [memVal8, memSlice8, hsp, h7e, show 32 * 7 = 224 by decide,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt (by simpa using hlt), Nat.zero_add]
  have hs5Val : memVal8 s5 dstW = memVal8 s4 dstW - 2 ^ 255 * ((s4.getR .x13).toNat / 2 ^ 31) :=
    by
    have hlo : ∀ k,
      k < 7 → s5.mem (BitVec.ofNat 10 (dstW + k)) = s4.mem (BitVec.ofNat 10 (dstW + k)) :=
      fun k hk => by
      rw [hs5M]
      have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + 7) := fun he => by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
          Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at this; omega
      simp [hne]
    have h4_7 : s4.mem (BitVec.ofNat 10 (dstW + 7)) = s4.getR .x13 := by
      have hget : (memSlice8 s4 dstW).getD 7 0#32 = s4.mem (BitVec.ofNat 10 (dstW + 7)) := rfl
      rw [← hget, h4sl', h4x13']; split <;> rfl
    have hsp := fun (m : BitVec 10 → BitVec 32) =>
      limbs32Val_append [m (BitVec.ofNat 10 dstW), m (BitVec.ofNat 10 (dstW + 1)),
        m (BitVec.ofNat 10 (dstW + 2)), m (BitVec.ofNat 10 (dstW + 3)),
        m (BitVec.ofNat 10 (dstW + 4)), m (BitVec.ofNat 10 (dstW + 5)),
        m (BitVec.ofNat 10 (dstW + 6))] [m (BitVec.ofNat 10 (dstW + 7))]
    have h0 := hlo 0 (by decide); simp only [Nat.add_zero] at h0
    have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
    have hdiv := Nat.div_add_mod (s4.getR .x13).toNat (2 ^ 31)
    have hsp5 := hsp s5.mem
    have hsp4 := hsp s4.mem
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp5 hsp4
    rw [memVal8, memVal8, memSlice8, memSlice8, hsp5, hsp4]
    simp only [h0, hlo 1 (by decide), hlo 2 (by decide), hlo 3 (by decide), hlo 4 (by decide),
      hlo 5 (by decide), hlo 6 (by decide), hs5M, ↓reduceIte, hClear, h4_7,
      show ∀ w : BitVec 32, limbs32Val [w] = w.toNat from fun w => by
        dsimp only [limbs32Val]; omega]
    have : 2 ^ 224 * (s4.getR .x13).toNat = 2 ^ 224 * ((s4.getR .x13).toNat % 2 ^ 31) +
        2 ^ 255 * ((s4.getR .x13).toNat / 2 ^ 31) := by
      calc 2 ^ 224 * (s4.getR .x13).toNat
          = 2 ^ 224 * (2 ^ 31 * ((s4.getR .x13).toNat / 2 ^ 31) +
            (s4.getR .x13).toNat % 2 ^ 31) := by rw [hdiv]
        _ = 2 ^ 224 * (2 ^ 31 * ((s4.getR .x13).toNat / 2 ^ 31)) +
          2 ^ 224 * ((s4.getR .x13).toNat % 2 ^ 31) := Nat.mul_add ..
        _ = 2 ^ 255 * ((s4.getR .x13).toNat / 2 ^ 31) +
          2 ^ 224 * ((s4.getR .x13).toNat % 2 ^ 31) := by rw [← Nat.mul_assoc, h255]
        _ = _ := Nat.add_comm ..
    omega
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
  have hpDef : p25519 = 2 ^ 255 - 19 := rfl
  rw [← hYmod, hs5Val, memVal8, h4sl', h4x13']
  by_cases hm0 : (Zlist.getD 7 0#32).toNat < 2 ^ 31
  · have hmk : mask = 0#32 := by rw [hMaskEq]; simp only [hm0, ↓reduceIte]
    simp only [hmk, ↓reduceIte]
    have hZlt : limbs32Val Zlist < 2 ^ 255 := by
      have hd := Nat.div_add_mod (limbs32Val Zlist) (2 ^ 224)
      have hml : limbs32Val Zlist % 2 ^ 224 < 2 ^ 224 := Nat.mod_lt _ (by decide)
      rw [h7Z] at hd
      have : 2 ^ 224 * (Zlist.getD 7 0#32).toNat ≤ 2 ^ 224 * (2 ^ 31 - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hsub : 2 ^ 224 * (2 ^ 31 - 1) + 2 ^ 224 = 2 ^ 255 := by decide
      omega
    have hYltP : memVal8 s1 dstW < p25519 := by rw [hZval] at hZlt; omega
    have hY7 : (s1.mem (BitVec.ofNat 10 (dstW + 7))).toNat < 2 ^ 31 := by
      rw [← h7Y]; exact Nat.div_lt_of_lt_mul (by rw [h255]; omega)
    rw [show (s1.mem (BitVec.ofNat 10 (dstW + 7))).toNat / 2 ^ 31 = 0 by omega,
      Nat.mul_zero, Nat.sub_zero, ← memVal8, Nat.mod_eq_of_lt hYltP]
  · have hmk : mask = 0xffffffff#32 := by rw [hMaskEq]; simp only [hm0, ↓reduceIte]
    have hne0 : (0xffffffff#32 : BitVec 32) ≠ 0#32 := by decide
    simp only [hmk, hne0, ↓reduceIte]
    have hZge : 2 ^ 255 ≤ limbs32Val Zlist := by
      have hd := Nat.div_add_mod (limbs32Val Zlist) (2 ^ 224)
      rw [h7Z] at hd
      have : 2 ^ 255 ≤ 2 ^ 224 * (Zlist.getD 7 0#32).toNat := by
        rw [← h255]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hZ7 : (Zlist.getD 7 0#32).toNat / 2 ^ 31 = 1 := by
      have := (Zlist.getD 7 0#32).isLt; omega
    rw [hZ7, Nat.mul_one, hZval]
    have hYgeP : p25519 ≤ memVal8 s1 dstW := by rw [hZval] at hZge; omega
    have hYlt2P : memVal8 s1 dstW - p25519 < p25519 := by
      have : 38 < p25519 := by decide +kernel
      have := hYval.2; omega
    have hEqSub : memVal8 s1 dstW + 19 - 2 ^ 255 = memVal8 s1 dstW - p25519 := by omega
    rw [hEqSub, ← Nat.mod_eq_of_lt hYlt2P, ← Nat.add_mod_right (memVal8 s1 dstW - p25519) p25519,
      Nat.sub_add_cancel hYgeP]

theorem core1_fe_freeze_spec (cid : CoreId) (fs : FastState) (dstW : Nat) (retPc : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hpc : fs.pc = 0x0000070a#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hf2 : fs.f2.entries = [])
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid feFreezePcs fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW = memVal8 fs dstW % p25519 ∧
      memVal8 fs' dstW < p25519 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 8)) ∧
      fs'.f2.entries = [] ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f3 = fs.f3 := by
  -- 1. Prologue (`0x70a -> 0x720`): save `ra` in `x27`, clear bit 255, `x5 = 19 * topBit`, `x9 = 8`
  have hPreOps := core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPreR : opsReady ed25519_1core.imageBytes
      [.add .x27 .x0 .x1, .lw .x13 .x10 28#32, .add .x15 .x0 .x10, .srai .x8 .x13 31,
       .slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 28#32,
       .addi .x9 .x0 8#32, .andi .x5 .x8 19#32] fs := by
    dsimp only [opsReady, execOpPure, fastOpReady]
    have hlw := bv32_lw_ready dstW 28 (by omega) rfl
    have hsw := bv32_sw_ready dstW 28 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, ha0,
      hlw.1, hlw.2, hsw.1, and_self]
  have hPre := Core1Pure.of_straight cid core1FrzPreBlk 0x70a 0x720 _ fs
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPreOps hpc hPreR
  obtain ⟨s0, hs0⟩ : ∃ x, x = execOpsPure
      [.add .x27 .x0 .x1, .lw .x13 .x10 28#32, .add .x15 .x0 .x10, .srai .x8 .x13 31,
       .slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 28#32,
       .addi .x9 .x0 8#32, .andi .x5 .x8 19#32] fs := ⟨_, rfl⟩
  rw [← hs0] at hPre
  let x7 := fs.mem (BitVec.ofNat 10 (dstW + 7))
  have hTop := feFreeze_top_exact x7
  have hi7 : (BitVec.ofNat 32 (4 * dstW) + 28#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + 7) :=
    extractWordIdx_add dstW 7 (by omega)
  have hs0R : ∀ r, s0.getR r =
      if r = .x5 then BitVec.sshiftRight x7 31 &&& 19#32
      else if r = .x9 then 8#32
      else if r = .x13 then (x7 <<< 1) >>> 1
      else if r = .x8 then BitVec.sshiftRight x7 31
      else if r = .x15 then BitVec.ofNat 32 (4 * dstW)
      else if r = .x27 then retPc
      else fs.getR r := fun r => by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, mem_setR, core1_getR_x0, BitVec.zero_add,
      reduceCtorEq, ↓reduceIte, ha0, hi7, hra]
    cases r <;> rfl
  have hs0M : ∀ a,
    s0.mem a = if a = BitVec.ofNat 10 (dstW + 7) then (x7 <<< 1) >>> 1 else fs.mem a := fun a => by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, ha0,
      hi7]
    rfl
  have hs0F : s0.f0 = fs.f0 ∧ s0.f1 = fs.f1 ∧ s0.f2 = fs.f2 ∧ s0.f3 = fs.f3 := by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem,
      f3_writeMem, and_self]
  -- Exact value of `s0` at `dstW`: `X % 2^255`, with `X = X % 2^255 + 2^255 * (x7 / 2^31)`
  have hXsplit : memVal8 fs dstW = memVal8 s0 dstW + 2 ^ 255 * (x7.toNat / 2 ^ 31) ∧
      memVal8 s0 dstW < 2 ^ 255 := by
    have hlo : ∀ k,
      k < 7 → s0.mem (BitVec.ofNat 10 (dstW + k)) = fs.mem (BitVec.ofNat 10 (dstW + k)) :=
      fun k hk => by
      rw [hs0M]
      have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + 7) := fun he => by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
          Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at this; omega
      simp [hne]
    have hsp := fun (m : BitVec 10 → BitVec 32) =>
      limbs32Val_append ((List.range 7).map fun i => m (BitVec.ofNat 10 (dstW + i)))
        [m (BitVec.ofNat 10 (dstW + 7))]
    have hmap : ∀ (st : FastState), memSlice8 st dstW =
        ((List.range 7).map fun i =>
          st.mem (BitVec.ofNat 10 (dstW + i))) ++ [st.mem (BitVec.ofNat 10 (dstW + 7))] := by
      intro st
      dsimp only [memSlice8, List.range, List.range.loop, List.map, List.cons_append,
        List.nil_append]
      simp only [Nat.add_zero]
    have h7eq : ((List.range 7).map fun i => s0.mem (BitVec.ofNat 10 (dstW + i))) =
        ((List.range 7).map fun i => fs.mem (BitVec.ofNat 10 (dstW + i))) := by
      apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; exact hlo i hi
    have h7lt : limbs32Val ((List.range 7).map fun i =>
      fs.mem (BitVec.ofNat 10 (dstW + i))) < 2 ^ 224 := by
      simpa [List.length_map, List.length_range] using
        limbs32Val_lt ((List.range 7).map fun i => fs.mem (BitVec.ofNat 10 (dstW + i)))
    have hfsVal : memVal8 fs dstW = limbs32Val ((List.range 7).map fun i =>
      fs.mem (BitVec.ofNat 10 (dstW + i))) +
        2 ^ 224 * x7.toNat := by
      rw [memVal8, hmap fs, hsp fs.mem]; simp [List.length_map, List.length_range, limbs32Val, x7]
    have hs0Val : memVal8 s0 dstW = limbs32Val ((List.range 7).map fun i =>
      fs.mem (BitVec.ofNat 10 (dstW + i))) +
        2 ^ 224 * (x7.toNat % 2 ^ 31) := by
      rw [memVal8, hmap s0, hsp s0.mem, h7eq, hs0M]
      simp [List.length_map, List.length_range, limbs32Val, hTop.2]
    have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
    have hdiv := Nat.div_add_mod x7.toNat (2 ^ 31)
    rw [hfsVal, hs0Val]
    refine ⟨?_, ?_⟩
    · have : 2 ^ 224 * x7.toNat = 2 ^ 224 * (x7.toNat % 2 ^ 31) + 2 ^ 255 * (x7.toNat / 2 ^ 31) :=
        by
        calc 2 ^ 224 * x7.toNat
            = 2 ^ 224 * (2 ^ 31 * (x7.toNat / 2 ^ 31) + x7.toNat % 2 ^ 31) := by rw [hdiv]
          _ = 2 ^ 224 * (2 ^ 31 * (x7.toNat / 2 ^ 31)) + 2 ^ 224 * (x7.toNat % 2 ^ 31) :=
            Nat.mul_add ..
          _ = 2 ^ 255 * (x7.toNat / 2 ^ 31) + 2 ^ 224 * (x7.toNat % 2 ^ 31) := by
            rw [← Nat.mul_assoc, h255]
          _ = _ := Nat.add_comm ..
      omega
    · have hmodLt : x7.toNat % 2 ^ 31 ≤ 2 ^ 31 - 1 := by omega
      have h1 : 2 ^ 224 * (x7.toNat % 2 ^ 31) ≤ 2 ^ 224 * (2 ^ 31 - 1) :=
        Nat.mul_le_mul_left _ hmodLt
      have h2 : 2 ^ 224 * (2 ^ 31 - 1) + 2 ^ 224 = 2 ^ 255 := by decide
      omega
  -- 2. Loop 1 (`.Ladd_prop`, 8 iters): adds `19 * topBit` in-place -> `Y = X % 2^255 + 19 * topBit
  -- < 2^255 + 19`
  let Inv1 := FeFrzInv1 fs s0 dstW retPc x7
  have hInv1_0 : Inv1 0 { s0 with pc := BitVec.ofNat 32 0x720 } :=
    ⟨by decide, rfl, by rw [getR_with_pc, hs0R .x15]; simp, by rw [getR_with_pc, hs0R .x9]; rfl,
     fun h => by
       omega,
       by dsimp only [feFrzPsum, List.range, List.range.loop, List.map,
         limbs32Val]; rw [getR_with_pc,
       hs0R .x5]; simpa using hTop.1,
     fun _ _ =>
       rfl, by rw [getR_with_pc, hs0R .x2]; rfl, by rw [getR_with_pc, hs0R .x10]; exact ha0,
     by rw [getR_with_pc, hs0R .x26]; rfl, by rw [getR_with_pc, hs0R .x27]; rfl,
     hs0F.1, hs0F.2.1, hs0F.2.2.1, hs0F.2.2.2⟩
  have hIter1 : ∀ n, n ≤ 8 → ∃ s',
      Core1Pure cid ((List.range n).flatMap (fun _ =>
        fastBlockPcs core1FrzPropBlk ++ [0x0000072e#32]))
        { s0 with pc := BitVec.ofNat 32 0x720 } s' ∧ Inv1 n s' := by
    intro n hn; induction n with
    | zero => exact ⟨_, Core1Pure.refl _ _, hInv1_0⟩
    | succ k ih =>
      have ⟨sk, hexk, hik⟩ := ih (by omega)
      have ⟨sk1, hexk1, hik1⟩ := core1_fe_freeze_step1 cid fs s0 dstW
        retPc x7 hdLo hdHi k sk (by omega) hik
      refine ⟨sk1, ?_, hik1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexk.trans hexk1
  have ⟨s1, hLoop1, _, h1pc, _, _, _, h1ps, h1fm, h1x2, h1x10, h1x26, h1x27, h1f0, h1f1, h1f2,
    h1f3⟩ :=
    hIter1 8 (Nat.le_refl 8)
  have hPsum8 : ∀ m,
    feFrzPsum dstW m 8 = limbs32Val [m (BitVec.ofNat 10 dstW), m (BitVec.ofNat 10 (dstW + 1)),
      m (BitVec.ofNat 10 (dstW + 2)), m (BitVec.ofNat 10 (dstW + 3)),
        m (BitVec.ofNat 10 (dstW + 4)),
      m (BitVec.ofNat 10 (dstW + 5)), m (BitVec.ofNat 10 (dstW + 6)),
        m (BitVec.ofNat 10 (dstW + 7))] := fun m => by
    dsimp only [feFrzPsum, List.range, List.range.loop, List.map]; simp only [Nat.add_zero]
  have hYval : memVal8 s1 dstW = memVal8 s0 dstW + 19 * (x7.toNat / 2 ^ 31) ∧
    memVal8 s1 dstW < 2 ^ 255 + 19 := by
    have hps8 : memVal8 s1 dstW + 2 ^ 256 * (s1.getR .x5).toNat =
      memVal8 s0 dstW + 19 * (x7.toNat / 2 ^ 31) := by
      simpa [memVal8, memSlice8, hPsum8] using h1ps
    have htopLe : x7.toNat / 2 ^ 31 ≤ 1 := by have := x7.isLt; omega
    have hlt256 : memVal8 s0 dstW + 19 * (x7.toNat / 2 ^ 31) < 2 ^ 256 := by
      have h255 : 2 ^ 255 + 19 < 2 ^ 256 := by decide +kernel
      omega
    have hc0 : (s1.getR .x5).toNat = 0 := by
      cases h : (s1.getR .x5).toNat with
      | zero => rfl
      | succ k =>
        have : 2 ^ 256 ≤ 2 ^ 256 * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        omega
    rw [hc0, Nat.mul_zero, Nat.add_zero] at hps8
    exact ⟨hps8, by omega⟩
  -- 3. Mid (`0x730 -> 0x736`) + Loop 2 (`.Lfrz_p2`, 8 iters): pushes `Y + 19` onto FIFO2
  have hMid := Core1Pure.of_straight cid core1FrzMidBlk 0x730 0x736 _ s1
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simpa using h1pc)
      (by simp [opsReady, fastOpReady])
  obtain ⟨s1m, hs1m⟩ : ∃ x,
    x = execOpsPure [.addi .x5 .x0 19#32, .add .x15 .x0 .x10, .addi .x9 .x0 8#32] s1 := ⟨_, rfl⟩
  rw [← hs1m] at hMid
  have hs1mR : ∀ r,
    s1m.getR r = if r = .x9 then 8#32 else if r = .x15 then BitVec.ofNat 32 (4 * dstW)
      else if r = .x5 then 19#32 else s1.getR r := fun r => by
    rw [hs1m]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, core1_getR_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte, h1x10]
  have hs1mM : s1m.mem = s1.mem := by
    rw [hs1m]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have hs1mF : s1m.f0 = fs.f0 ∧ s1m.f1 = fs.f1 ∧ s1m.f2 = fs.f2 ∧ s1m.f3 = fs.f3 := by
    rw [hs1m]
    dsimp only [execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, h1f0, h1f1, h1f2, h1f3, and_self]
  let Inv2 := FeFrzInv2 fs s1 dstW retPc
  have hInv2_0 : Inv2 0 { s1m with pc := BitVec.ofNat 32 0x736 } :=
    ⟨by decide, rfl, by rw [getR_with_pc, hs1mR .x10]; simpa using h1x10,
     by rw [getR_with_pc, hs1mR .x9]; rfl, by rw [f2_with_pc, hs1mF.2.2.1, hf2]; rfl,
     fun h => by omega,
     by rw [getR_with_pc, hs1mR .x5, f2_with_pc, hs1mF.2.2.1, hf2]; simp only [reduceCtorEq,
       ↓reduceIte]; rfl,
     by rw [mem_with_pc]; exact hs1mM, by rw [getR_with_pc, hs1mR .x15]; rfl,
     by rw [getR_with_pc, hs1mR .x2]; exact h1x2, by rw [getR_with_pc, hs1mR .x26]; exact h1x26,
     by rw [getR_with_pc, hs1mR .x27]; exact h1x27, hs1mF.1, hs1mF.2.1, hs1mF.2.2.2⟩
  have hIter2 : ∀ n, n ≤ 8 → ∃ s',
      Core1Pure cid ((List.range n).flatMap (fun _ =>
        fastBlockPcs core1FrzP2Blk ++ [0x00000746#32]))
        { s1m with pc := BitVec.ofNat 32 0x736 } s' ∧ Inv2 n s' := by
    intro n hn; induction n with
    | zero => exact ⟨_, Core1Pure.refl _ _, hInv2_0⟩
    | succ k ih =>
      have ⟨sk, hexk, hik⟩ := ih (by omega)
      have ⟨sk1, hexk1, hik1⟩ := core1_fe_freeze_step2 cid fs s1 dstW
        retPc hdHi k sk (by omega) hik
      refine ⟨sk1, ?_, hik1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexk.trans hexk1
  have ⟨s2, hLoop2, _, h2pc, _, _, h2f2L, h2x14, h2ps, h2m, h2x15, h2x2, h2x26, h2x27, h2f0, h2f1,
    h2f3⟩ :=
    hIter2 8 (Nat.le_refl 8)
  -- `Z = Y + 19 < 2^255 + 38 < 2^256`, `mask = srai Z[7] 31`
  let Zlist := s2.f2.entries
  have hZval : limbs32Val Zlist = memVal8 s1 dstW + 19 := by
    have hps8 : limbs32Val Zlist + 2 ^ 256 * (s2.getR .x5).toNat = memVal8 s1 dstW + 19 := by
      simpa [memVal8, memSlice8, hPsum8, Zlist] using h2ps
    have hlt256 : memVal8 s1 dstW + 19 < 2 ^ 256 := by
      have h255 : 2 ^ 255 + 38 < 2 ^ 256 := by decide +kernel
      omega
    have hc0 : (s2.getR .x5).toNat = 0 := by
      cases h : (s2.getR .x5).toNat with
      | zero => rfl
      | succ k =>
        have : 2 ^ 256 ≤ 2 ^ 256 * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        omega
    rw [hc0, Nat.mul_zero, Nat.add_zero] at hps8; exact hps8
  -- 4. PreCmov (`0x748 -> 0x74e`) + `jal .Lfrz_cmov_call` (`0x74e -> 0x75c -> 0x750`) + Post
  -- (`0x750 -> 0x75a`) + `ret`
  have hPreC := Core1Pure.of_straight cid core1FrzPreCmovBlk 0x748 0x74e _ s2
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simpa using h2pc)
      (by simp [opsReady, fastOpReady])
  obtain ⟨s3, hs3⟩ : ∃ x, x = execOpsPure [.srai .x8 .x14 31, .add .x10 .x0 .x15] s2 := ⟨_, rfl⟩
  rw [← hs3] at hPreC
  let mask := BitVec.sshiftRight (Zlist.getD 7 0#32) 31
  have hMaskEq : mask = if (Zlist.getD 7 0#32).toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 :=
    bv32_sshiftRight31_eq _
  have hMaskOr : mask = 0#32 ∨ mask = 0xffffffff#32 := by rw [hMaskEq]; split <;> simp
  have hs3R : ∀ r, s3.getR r = if r = .x10 then BitVec.ofNat 32 (4 * dstW)
      else if r = .x8 then mask else s2.getR r := fun r => by
    rw [hs3]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, core1_getR_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte, h2x15,
      h2x14 (by decide)]
    cases r <;> rfl
  have hs3M : s3.mem = s1.mem := by
    rw [hs3]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR, h2m]
  have hs3F : s3.f0 = fs.f0 ∧ s3.f1 = fs.f1 ∧ s3.f2 = s2.f2 ∧ s3.f3 = fs.f3 := by
    rw [hs3]
    dsimp only [execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, h2f0, h2f1, h2f3, and_self]
  have hCall :=
    Core1Pure.of_step cid 0x74e (.jal .x1 0x0000000e#32) 2 { s3 with pc := BitVec.ofNat 32 0x74e }
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl rfl trivial
  obtain ⟨s3c, hs3c⟩ : ∃ x, x = s3.setR .x1 0x00000750#32 := ⟨_, rfl⟩
  have hCallEq : execFastOp cid {} (.jal .x1 0x0000000e#32) 2
    { s3 with pc := BitVec.ofNat 32 0x74e } =
      { s3c with pc := BitVec.ofNat 32 0x75c } := by
        dsimp only [execFastOp]; rw [hs3c]; cases s3; rfl
  rw [hCallEq] at hCall
  have ⟨s4, hCmov, h4pc, h4sl, h4x13, h4x10, h4f2, h4fm, h4x2, _, h4x26, h4x27, h4f0, h4f1, h4f3⟩ :=
    core1_frz_cmov_spec cid { s3c with pc := BitVec.ofNat 32 0x75c } dstW Zlist mask 0x00000750#32
      hdLo hdHi h2f2L hMaskOr rfl
      (by rw [getR_with_pc, hs3c, getR_setR_ne _ .x1 .x10 _ (by decide), hs3R .x10]; rfl)
      (by rw [getR_with_pc, hs3c, getR_setR_ne _ .x1 .x8 _ (by decide), hs3R .x8]; rfl)
      (by rw [f2_with_pc, hs3c, f2_setR, hs3F.2.2.1])
      (by rw [getR_with_pc, hs3c, getR_setR_same _ .x1 _ (by decide)]) (by decide)
  have hPostR : opsReady ed25519_1core.imageBytes
      [.slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 0xfffffffc#32, .add .x1 .x0 .x27] s4 :=
        by
    dsimp only [opsReady, execOpPure, fastOpReady]
    refine ⟨trivial, trivial, ?_, trivial, trivial⟩
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h4x10]
    rw [bv32_ptr_sub (dstW + 8) 1 (by omega) hdHi, show dstW + 8 - 1 = dstW + 7 by omega]
    simpa [BitVec.add_zero] using bv32_sw_ready (dstW +
      7) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hPost := Core1Pure.of_straight cid core1FrzPostBlk 0x750 0x75a _ s4
    core1_util_tree_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    core1_util_ops_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h4pc hPostR
  obtain ⟨s5, hs5⟩ : ∃ x, x = execOpsPure
      [.slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 0xfffffffc#32, .add .x1 .x0 .x27] s4 :=
        ⟨_, rfl⟩
  rw [← hs5] at hPost
  have hidx7' : (BitVec.ofNat 32 (4 * (dstW + 8)) + 0xfffffffc#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (dstW + 7) := by
    rw [bv32_ptr_sub (dstW + 8) 1 (by omega) hdHi]
    simpa [Nat.add_zero,
      show dstW + 8 - 1 = dstW + 7 by omega] using extractWordIdx_add (dstW + 7) 0 (by omega)
  have h4x27' : s4.getR .x27 = retPc :=
    h4x27.trans (by
      rw [getR_with_pc, hs3c, getR_setR_ne _ .x1 .x27 _ (by decide), hs3R .x27]
      exact h2x27)
  have hs5R : ∀ r, s5.getR r = if r = .x1 then retPc
      else if r = .x13 then (s4.getR .x13 <<< 1) >>> 1 else s4.getR r := fun r => by
    rw [hs5]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, core1_getR_x0, BitVec.zero_add, reduceCtorEq,
      ↓reduceIte, h4x27']
    cases r <;> rfl
  have hs5M : ∀ a,
    s5.mem a = if a = BitVec.ofNat 10 (dstW + 7) then (s4.getR .x13 <<< 1) >>> 1 else s4.mem a :=
    fun a => by
    rw [hs5]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      h4x10, hidx7']
  have hRet :=
    Core1Pure.of_step cid 0x75a (.jalr .x0 .x1 0#32) 2 { s5 with pc := BitVec.ofNat 32 0x75a }
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl rfl trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 { s5 with pc := BitVec.ofNat 32 0x75a } =
      { s5 with pc := retPc } := by
    dsimp only [execFastOp]; simp only [getR_with_pc, hs5R .x1, ↓reduceIte]
    rw [BitVec.add_zero, hretAl]; cases s5; rfl
  rw [hRetEq] at hRet
  -- Prove exact `memVal8 s5 dstW = memVal8 fs dstW % p25519`!
  have h4sl' : memSlice8 s4 dstW = if mask = 0#32 then memSlice8 s1 dstW else Zlist := by
    simpa [memSlice8, mem_with_pc, hs3c, mem_setR, hs3M] using h4sl
  have h4x13' : s4.getR .x13 =
      if mask = 0#32 then s1.mem (BitVec.ofNat 10 (dstW + 7)) else Zlist.getD 7 0#32 := by
    simpa [mem_with_pc, hs3c, mem_setR, hs3M] using h4x13
  have hFinalVal : memVal8 s5 dstW = memVal8 fs dstW % p25519 :=
    feFreeze_final_mod_eq fs s0 s1 s4 s5 dstW x7 mask Zlist hdHi hXsplit.1 hYval h2f2L hZval
      hMaskEq h4sl' h4x13' hs5M
  refine ⟨{ s5 with pc := retPc }, ?_, rfl, hFinalVal,
    by rw [memVal8_with_pc, hFinalVal]; exact Nat.mod_lt _ p25519_pos,
    by rw [getR_with_pc, hs5R .x10]; exact h4x10,
    by rw [f2_with_pc, hs5]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR, f2_writeMem,
      h4f2],
    fun a ha => by
      rw [mem_with_pc, hs5M]
      have hne : a ≠ BitVec.ofNat 10 (dstW + 7) := fun he => by
        subst he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at ha
        omega
      simp only [hne, ↓reduceIte]
      rw [h4fm a ha, mem_with_pc, hs3c, mem_setR, hs3M, h1fm a ha, hs0M]; simp [hne],
    by simp only [getR_with_pc, hs5R .x2, reduceCtorEq, ↓reduceIte]; rw [h4x2, getR_with_pc, hs3c,
      getR_setR_ne _ .x1 .x2 _ (by decide), hs3R .x2]; exact h2x2,
    by simp only [getR_with_pc, hs5R .x1, ↓reduceIte, hra],
    by simp only [getR_with_pc, hs5R .x26, reduceCtorEq, ↓reduceIte]; rw [h4x26, getR_with_pc, hs3c,
      getR_setR_ne _ .x1 .x26 _ (by decide), hs3R .x26]; exact h2x26,
    by rw [f0_with_pc, hs5]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR, f0_writeMem,
      h4f0, hs3c, hs3F.1],
    by rw [f1_with_pc, hs5]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR, f1_writeMem,
      h4f1, hs3c, hs3F.2.1],
    by rw [f3_with_pc, hs5]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR, f3_writeMem,
      h4f3, hs3c, hs3F.2.2.2]⟩
  have hchain :=
    (((((((hPre.trans hLoop1).trans hMid).trans hLoop2).trans hPreC).trans hCall).trans hCmov).trans
    hPost).trans hRet
  simpa only [feFreezePcs, List.append_assoc] using hchain

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
