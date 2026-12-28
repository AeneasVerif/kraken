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

local syntax "fstep" : tactic
local macro_rules
  | `(tactic| fstep) =>
    `(tactic| (
      try dsimp only [execFastOp]
      simp only [execOpsPure, execOpPure, ↓getR_with_pc, ↓mem_with_pc,
        ↓f0_with_pc, ↓f1_with_pc, ↓f2_with_pc, ↓f3_with_pc, core1_getR_setR_ite,
        core1_getR_x0, getR_setFifo, getR_writeMem, mem_setR, mem_setFifo,
        f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
        f0_setFifo_2, f1_setFifo_2, f2_setFifo_2, f3_setFifo_2, getFifo_2,
        BitVec.zero_add, eq_self, reduceCtorEq, ↓reduceIte, ite_true, ite_false]))

private noncomputable def memPrefix (m : BitVec 10 → BitVec 32) (w k : Nat) : Nat :=
  limbs32Val ((List.range k).map fun i => m (a10 (w + i)))

private theorem memPrefix_succ (m : BitVec 10 → BitVec 32) (w n : Nat) :
    memPrefix m w (n + 1) = memPrefix m w n + 2 ^ (32 * n) * (m (a10 (w + n))).toNat := by
  dsimp only [memPrefix]
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, limbs32Val_append,
    List.length_map, List.length_range]
  simp [limbs32Val]

private theorem memVal8_split7 (st : FastState) (w : Nat) :
    memVal8 st w = memPrefix st.mem w 7 + 2 ^ 224 * (st.mem (a10 (w + 7))).toNat := by
  have hmap : memSlice8 st w =
      ((List.range 7).map fun i => st.mem (a10 (w + i))) ++ [st.mem (a10 (w + 7))] := by
    dsimp only [memSlice8, List.range, List.range.loop, List.map, List.cons_append, List.nil_append]
    simp only [Nat.add_zero]
  rw [memVal8, hmap, limbs32Val_append]
  simp [memPrefix, limbs32Val]

private theorem memPrefix_8 (m : BitVec 10 → BitVec 32) (w : Nat) :
    memPrefix m w 8 = limbs32Val [m (a10 w), m (a10 (w + 1)), m (a10 (w + 2)), m (a10 (w + 3)),
      m (a10 (w + 4)), m (a10 (w + 5)), m (a10 (w + 6)), m (a10 (w + 7))] := by
  dsimp only [memPrefix, List.range, List.range.loop, List.map]
  simp only [Nat.add_zero]

private theorem limbs32Val_div_224 (xs : List (BitVec 32)) (hlen : xs.length = 8) :
    limbs32Val xs / 2 ^ 224 = (xs.getD 7 0#32).toNat := by
  match xs, hlen with
  | [z0, z1, z2, z3, z4, z5, z6, z7], _ =>
    have hsp := limbs32Val_append [z0, z1, z2, z3, z4, z5, z6] [z7]
    have hlt := limbs32Val_lt [z0, z1, z2, z3, z4, z5, z6]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp hlt
    rw [hsp, show limbs32Val [z7] = z7.toNat by simp [limbs32Val], show 32 * 7 = 224 by decide,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by simpa using hlt), Nat.zero_add]
    rfl

private theorem carry_pow_mul (i : Nat) (x y : BitVec 32) :
    2 ^ (32 * i) * (x + y).toNat + 2 ^ (32 * (i + 1)) * (if x + y < y then 1#32 else 0#32).toNat =
      2 ^ (32 * i) * x.toNat + 2 ^ (32 * i) * y.toNat := by
  have hc := bv32_add_carry x y
  have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
    rw [← Nat.pow_add]
    congr 1
  have hite : (if x + y < y then 1#32 else 0#32).toNat = if x + y < y then 1 else 0 := by
    split <;> rfl
  rw [hpow, hite]
  grind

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
    (hoff : off = w32 idx) (ha0 : s.getR .x10 = w32 dW)
    (ha1 : s.getR .x11 = w32 s1W) (ha2 : s.getR .x12 = w32 s2W)
    (hdLo : 966 ≤ dW + idx) (hdHi : dW + idx < 1024)
    (hs1Hi : s1W + idx < 1024) (hs2Hi : s2W + idx < 1024)
    (hbin : (s.getR .x8).toNat ≤ 57) :
    let s' := execOpsPure (subStepOps off) s
    opsReady ed25519_1core.imageBytes (subStepOps off) s ∧
    (s'.getR .x8).toNat ≤ 2 ∧
    ((s'.mem (a10 (dW + idx))).toNat : Int) - 2 ^ 32 * ((s'.getR .x8).toNat : Int) =
      ((s.mem (a10 (s1W + idx))).toNat : Int) -
      ((s.mem (a10 (s2W + idx))).toNat : Int) - ((s.getR .x8).toNat : Int) ∧
    (∀ a : BitVec 10, a ≠ a10 (dW + idx) → s'.mem a = s.mem a) ∧
    RegsFrame [.x13, .x14, .x8, .x9] s' s ∧ FifosEq s' s := by
  subst hoff
  have h1 := extractWordIdx_add s1W idx hs1Hi
  have h2 := extractWordIdx_add s2W idx hs2Hi
  have hd := extractWordIdx_add dW idx hdHi
  have hlw1 := bv32_lw_ready s1W (4 * idx) (by omega) (by omega)
  have hlw2 := bv32_lw_ready s2W (4 * idx) (by omega) (by omega)
  have hswOk := bv32_sw_ready dW (4 * idx) (core1_imageBytes_eq ▸ by omega) (by omega) (by omega)
  have hExact := feSub_step_exact (s.mem (a10 (s1W + idx)))
    (s.mem (a10 (s2W + idx))) (s.getR .x8) hbin
  refine ⟨?_, ?_, ?_, ?_, execOpsPure_getR_frame _ s _ rfl, execOpsPure_fifos_of_noFifo _ s rfl⟩
  all_goals
    dsimp only [subStepOps, opsReady, execOpsPure, execOpPure, fastOpReady]
    simp only [core1_getR_setR_ite, getR_writeMem, core1_mem_writeMem_ite, mem_setR,
      reduceCtorEq, ↓reduceIte, ha0, ha1, ha2, h1, h2, hd, hlw1.1, hlw1.2, hlw2.1, hlw2.2,
      hswOk.1, hswOk.2.1, hswOk.2.2, and_true]
  · exact hExact.1
  · exact hExact.2
  · intro a hne
    simp [hne]

private def FeSubInv (fs : FastState) (dstW src1W src2W : Nat) (t0v k : BitVec 32)
    (j : Nat) (s : FastState) : Prop :=
  j ≤ 3 ∧ s.pc = BitVec.ofNat 32 (if j = 3 then 0x0d4 else 0x0a2) ∧
  s.getR .x10 = w32 (dstW + 2 * j + 1) ∧ s.getR .x11 = w32 (src1W + 2 * j + 1) ∧
  s.getR .x12 = w32 (src2W + 2 * j + 1) ∧ s.getR .x15 = BitVec.ofNat 32 (3 - j) ∧
  s.getR .x5 = t0v ∧ (s.getR .x8).toNat ≤ 2 ∧
  (memPrefix s.mem dstW (2 * j + 1) : Int) -
      ((2 ^ (32 * (2 * j + 1)) : Nat) : Int) * ((s.getR .x8).toNat : Int) =
    (memPrefix fs.mem src1W (2 * j + 1) : Int) - (memPrefix fs.mem src2W (2 * j + 1) : Int) -
    19 * (k.toNat : Int) ∧
  MemFrameRange dstW (dstW + (2 * j + 1)) s fs ∧
  s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
  s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = fs.getR .x27 ∧ FifosEq s fs

private theorem core1_fe_sub_loop_step (cid : CoreId) (fs : FastState)
    (dstW src1W src2W : Nat) (t0v k : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs1Hi : src1W + 8 ≤ 1024) (hs2Hi : src2W + 8 ≤ 1024)
    (hc1 : SlotCompat dstW src1W) (hc2 : SlotCompat dstW src2W)
    (j : Nat) (s : FastState) (hjLt : j < 3)
    (hInv : FeSubInv fs dstW src1W src2W t0v k j s) :
    ∃ s', Core1Pure cid (fastBlockPcs core1SubFullBlk ++ [0x000000d2#32]) s s' ∧
      FeSubInv fs dstW src1W src2W t0v k (j + 1) s' := by
  rcases hInv with ⟨_, hspc, hs10, hs11, hs12, hs15, hs5, hs8le, hpsum, hfm, hs2, hs1, hs26, hs27,
    hsf⟩
  have hA := execOpsPure_subStep s (dstW + 2 * j + 1) (src1W + 2 * j + 1) (src2W + 2 * j + 1) 0 0#32
    rfl hs10 hs11 hs12 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨sa, hsa⟩ : ∃ x, x = execOpsPure (subStepOps 0#32) s := ⟨_, rfl⟩
  rw [← hsa] at hA
  have hB :=
    execOpsPure_subStep sa (dstW + 2 * j + 1) (src1W + 2 * j + 1) (src2W + 2 * j + 1) 1 4#32
    rfl ((hA.2.2.2.2.1 .x10 (by decide)).trans hs10) ((hA.2.2.2.2.1 .x11 (by decide)).trans hs11)
    ((hA.2.2.2.2.1 .x12 (by decide)).trans hs12) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  obtain ⟨sb, hsb⟩ : ∃ x, x = execOpsPure (subStepOps 4#32) sa := ⟨_, rfl⟩
  rw [← hsb] at hB
  let stepTail : List FastOp := [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
    .addi .x12 .x12 8#32, .addi .x15 .x15 0xffffffff#32]
  have hExecB := core1_util_straight cid 15 (by decide) 0x0a2 20 0x0d2
    (subStepOps 0#32 ++ (subStepOps 4#32 ++ stepTail)) rfl s
      (by simpa [show j ≠ 3 by omega] using hspc)
    (by
      rw [opsReady_append, ← hsa, opsReady_append, ← hsb]
      exact ⟨hA.1, hB.1, opsReady_of_alu _ _ _ rfl⟩)
  rw [execOpsPure_append, ← hsa, execOpsPure_append, ← hsb] at hExecB
  obtain ⟨sc, hsc⟩ : ∃ x, x = execOpsPure stepTail sb := ⟨_, rfl⟩
  rw [← hsc] at hExecB
  have hptr (w : Nat) (hw : w + 8 ≤ 1024) :
      w32 (w + 2 * j + 1) + 8#32 = w32 (w + 2 * (j + 1) + 1) := by
    simpa [show w + 2 * j + 1 + 2 = w + 2 * (j + 1) + 1 by omega] using bv32_ptr_add
      (w + 2 * j + 1) 2 (by omega)
  have h15' : BitVec.ofNat 32 (3 - j) + 0xffffffff#32 = BitVec.ofNat 32 (3 - (j + 1)) :=
    bv32_dec_ofNat _ _ (by omega) (by omega)
  have hbK : RegsFrame [.x13, .x14, .x8, .x9] sb s := fun r hr =>
    (hB.2.2.2.2.1 r hr).trans (hA.2.2.2.2.1 r hr)
  have hscR (r : SReg) : sc.getR r =
      if r = .x15 then BitVec.ofNat 32 (3 - (j + 1))
      else if r = .x12 then w32 (src2W + 2 * (j + 1) + 1)
      else if r = .x11 then w32 (src1W + 2 * (j + 1) + 1)
      else if r = .x10 then w32 (dstW + 2 * (j + 1) + 1) else sb.getR r := by
    rw [hsc]
    dsimp only [stepTail]
    fstep
    simp only [(hbK .x10 (by decide)).trans hs10, (hbK .x11 (by decide)).trans hs11,
      (hbK .x12 (by decide)).trans hs12, (hbK .x15 (by decide)).trans hs15,
      hptr dstW hdHi, hptr src1W hs1Hi, hptr src2W hs2Hi, h15']
  have hscM : sc.mem = sb.mem := hsc ▸ execOpsPure_mem_of_noMem _ sb rfl
  have hscF : FifosEq sc sb := hsc ▸ execOpsPure_fifos_of_noFifo _ sb rfl
  have hBr := core1_util_ctrl cid 5 (by decide) 0x0d2 (.bne .x15 .x0 0xffffffd0#32) 2 rfl
    { sc with pc := BitVec.ofNat 32 0x0d2 } rfl rfl trivial
  rw [execFastOp_bne_countdown _ _ _ _ 0x0d4 0x0a2 3 j 2 sc (hscR .x15) hjLt (by decide) rfl
    rfl] at hBr
  have hStepSum : (memPrefix sc.mem dstW (2 * (j + 1) + 1) : Int) -
        ((2 ^ (32 * (2 * (j + 1) + 1)) : Nat) : Int) * ((sc.getR .x8).toNat : Int) =
      (memPrefix fs.mem src1W (2 * (j + 1) + 1) : Int) -
      (memPrefix fs.mem src2W (2 * (j + 1) + 1) : Int) - 19 * (k.toNat : Int) := by
    have hsc_lo : memPrefix sc.mem dstW (2 * j + 1) = memPrefix s.mem dstW (2 * j + 1) := by
      dsimp only [memPrefix]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [hscM, hB.2.2.2.1 _ (bv10_ne (by omega) (by omega) (by omega)),
        hA.2.2.2.1 _ (bv10_ne (by omega) (by omega) (by omega))]
    have hsc_k1 : sc.mem (a10 (dstW + (2 * j + 1))) = sa.mem (a10 (dstW + 2 * j + 1 + 0)) := by
      rw [hscM, hB.2.2.2.1 _ (bv10_ne (by omega) (by omega) (by omega)),
        show dstW + (2 * j + 1) = dstW + 2 * j + 1 + 0 by omega]
    have hsc_k2 : sc.mem (a10 (dstW + (2 * j + 2))) = sb.mem (a10 (dstW + 2 * j + 1 + 1)) := by
      rw [hscM, show dstW + (2 * j + 2) = dstW + 2 * j + 1 + 1 by omega]
    have hSrc (w : Nat) (hw : w + 8 ≤ 1024) (hc : SlotCompat dstW w) :
        s.mem (a10 (w + 2 * j + 1 + 0)) = fs.mem (a10 (w + (2 * j + 1))) ∧
        sa.mem (a10 (w + 2 * j + 1 + 1)) = fs.mem (a10 (w + (2 * j + 2))) :=
      ⟨by
          rw [show w + 2 * j + 1 + 0 = w + (2 * j + 1) by omega]
          exact hfm _
            (by
              simp only [a10, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : w + (2 * j + 1) < 1024)]
              rcases hc with rfl | h1 | h2 <;> omega),
       by
          rw [hA.2.2.2.1 _
            (bv10_ne (by omega) (by omega) (by rcases hc with rfl | h1 | h2 <;> omega)),
            show w + 2 * j + 1 + 1 = w + (2 * j + 2) by omega]
          exact hfm _
            (by
              simp only [a10, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : w + (2 * j + 2) < 1024)]
              rcases hc with rfl | h1 | h2 <;> omega)⟩
    have ⟨hs1_1, hs1_2⟩ := hSrc src1W hs1Hi hc1
    have ⟨hs2_1, hs2_2⟩ := hSrc src2W hs2Hi hc2
    have hAeq := hA.2.2.1
    rw [hs1_1, hs2_1] at hAeq
    have hBeq := hB.2.2.1
    rw [hs1_2, hs2_2] at hBeq
    have hpA : ((2 ^ (32 * (2 * j + 1 + 1)) : Nat) : Int) =
      ((2 ^ (32 * (2 * j + 1)) : Nat) : Int) * 2 ^ 32 := by
      have : 2 ^ (32 * (2 * j + 1 + 1)) = 2 ^ (32 * (2 * j + 1)) * 2 ^ 32 := by
        rw [← Nat.pow_add]
        congr 1
      rw [this, Int.natCast_mul]
      rfl
    have hpB : ((2 ^ (32 * (2 * j + 1 + 1 + 1)) : Nat) : Int) =
      ((2 ^ (32 * (2 * j + 1 + 1)) : Nat) : Int) * 2 ^ 32 := by
      have : 2 ^ (32 * (2 * j + 1 + 1 + 1)) = 2 ^ (32 * (2 * j + 1 + 1)) * 2 ^ 32 := by
        rw [← Nat.pow_add]
        congr 1
      rw [this, Int.natCast_mul]
      rfl
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, memPrefix_succ sc.mem dstW (2 * j + 2),
      memPrefix_succ fs.mem src1W (2 * j + 2), memPrefix_succ fs.mem src2W (2 * j + 2),
      show 2 * j + 2 = (2 * j + 1) + 1 by omega, memPrefix_succ sc.mem dstW (2 * j + 1),
      memPrefix_succ fs.mem src1W (2 * j + 1), memPrefix_succ fs.mem src2W (2 * j + 1),
      hsc_lo, hsc_k1, hsc_k2, show sc.getR .x8 = sb.getR .x8 from hscR .x8]
    simp only [Int.natCast_add, Int.natCast_mul, hpB, hpA] at *
    have : 2 * j + 2 = 2 * j + 1 + 1 := by omega
    rw [this] at hBeq
    grind
  exact ⟨{ sc with pc := BitVec.ofNat 32 (if j + 1 = 3 then 0x0d4 else 0x0a2) },
    hExecB.trans hBr, by omega, rfl, hscR .x10, hscR .x11, hscR .x12, hscR .x15,
    (hscR .x5).trans ((hbK .x5 (by decide)).trans hs5), (hscR .x8).symm ▸ hB.2.1, hStepSum,
    fun a ha => by
      rw [mem_with_pc, hscM,
        hB.2.2.2.1 a (fun he => by
            subst he
            simp only [a10, BitVec.toNat_ofNat] at ha
            omega),
        hA.2.2.2.1 a (fun he => by
            subst he
            simp only [a10, BitVec.toNat_ofNat] at ha
            omega)]
      exact hfm a (by omega),
    (hscR .x2).trans ((hbK .x2 (by decide)).trans hs2),
    (hscR .x1).trans ((hbK .x1 (by decide)).trans hs1),
    (hscR .x26).trans ((hbK .x26 (by decide)).trans hs26),
    (hscR .x27).trans ((hbK .x27 (by decide)).trans hs27),
    hscF.trans (hB.2.2.2.2.2.trans (hA.2.2.2.2.2.trans hsf))⟩

theorem core1_fe_sub_spec (cid : CoreId) (fs : FastState) (dstW src1W src2W : Nat)
    (retPc : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs1Lo : 1 ≤ src1W) (hs1Hi : src1W + 8 ≤ 1024)
    (hs2Lo : 1 ≤ src2W) (hs2Hi : src2W + 8 ≤ 1024)
    (hc1 : SlotCompat dstW src1W) (hc2 : SlotCompat dstW src2W)
    (hpc : fs.pc = 0x00000074#32)
    (ha0 : fs.getR .x10 = w32 dstW) (ha1 : fs.getR .x11 = w32 src1W)
    (ha2 : fs.getR .x12 = w32 src2W)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid feSubPcs fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feSub (memVal8 fs src1W) (memVal8 fs src2W) ∧
      MemFrameRange dstW (dstW + 8) fs' fs ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧ FifosEq fs' fs := by
  let preOps : List FastOp :=
    [.lw .x13 .x11 28#32, .lw .x14 .x12 28#32, .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14,
     .slli .x8 .x8 1, .srli .x9 .x13 31, .sub .x8 .x8 .x9, .addi .x9 .x0 19#32,
     .addi .x8 .x8 1#32, .mul .x8 .x8 .x9, .lui .x5 0x00080000#32, .or_ .x5 .x5 .x13,
     .addi .x10 .x10 0xfffffffc#32, .addi .x11 .x11 0xfffffffc#32,
     .addi .x12 .x12 0xfffffffc#32, .addi .x15 .x0 4#32]
  have hPre := core1_util_straight cid 13 (by decide) 0x074 16 0x0a0 preOps rfl fs hpc (by
    have hlw1 := bv32_lw_ready src1W 28 (by omega) rfl
    have hlw2 := bv32_lw_ready src2W 28 (by omega) rfl
    dsimp only [preOps, opsReady, execOpPure, fastOpReady]
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, ha1, ha2, hlw1.1, hlw1.2, hlw2.1,
      hlw2.2, and_self])
  obtain ⟨sp0, hsp0⟩ : ∃ x, x = execOpsPure preOps fs := ⟨_, rfl⟩
  rw [← hsp0] at hPre
  let a7 := fs.mem (a10 (src1W + 7))
  let b7 := fs.mem (a10 (src2W + 7))
  let br := if a7 < b7 then 1#32 else 0#32
  let k := ((br <<< 1) - ((a7 - b7) >>> 31)) + 1#32
  let t0v := (0x00080000#32 <<< 12) ||| (a7 - b7)
  have hPF : k.toNat ≤ 3 ∧ 2 ^ 31 ≤ t0v.toNat ∧ (k * 19#32).toNat = 19 * k.toNat ∧
      (t0v.toNat : Int) = (a7.toNat : Int) - (b7.toNat : Int) + (k.toNat : Int) * 2 ^ 31 :=
    feSub_prefold_exact a7 b7
  have hsp0R (r : SReg) : sp0.getR r =
      if r = .x15 then 4#32 else if r = .x12 then w32 (src2W - 1)
      else if r = .x11 then w32 (src1W - 1) else if r = .x10 then w32 (dstW - 1)
      else if r = .x5 then t0v else if r = .x8 then k * 19#32
      else if r = .x9 then 19#32 else if r = .x13 then a7 - b7
      else if r = .x14 then b7 else fs.getR r := by
    rw [hsp0]
    dsimp only [preOps]
    fstep
    simp only [ha0, ha1, ha2, extractWordIdx_add src1W 7 (by omega),
      extractWordIdx_add src2W 7 (by omega),
      bv32_ptr_sub dstW 1 (by omega) (by omega), bv32_ptr_sub src1W 1 hs1Lo (by omega),
      bv32_ptr_sub src2W 1 hs2Lo (by omega)]
    cases r <;> rfl
  have hsp0M : sp0.mem = fs.mem := hsp0 ▸ execOpsPure_mem_of_noMem _ fs rfl
  have hsp0F : FifosEq sp0 fs := hsp0 ▸ execOpsPure_fifos_of_noFifo _ fs rfl
  have hJmp := core1_util_ctrl cid 4 (by decide) 0x0a0 (.jal .x0 0x00000016#32) 2 rfl
    { sp0 with pc := BitVec.ofNat 32 0x0a0 } rfl rfl trivial
  rw [show execFastOp cid {} (.jal .x0 0x00000016#32) 2 { sp0 with pc := BitVec.ofNat 32 0x0a0 } =
    { sp0 with pc := BitVec.ofNat 32 0x0b6 } by
      dsimp only [execFastOp]
      cases sp0
      rfl] at hJmp
  have hStep0 := execOpsPure_subStep sp0 (dstW - 1) (src1W - 1) (src2W - 1) 1 4#32 rfl
    (hsp0R .x10) (hsp0R .x11) (hsp0R .x12) (by omega) (by omega) (by omega) (by omega)
    (by
      simp only [hsp0R .x8, reduceCtorEq, ↓reduceIte, hPF.2.2.1]
      have := hPF.1
      omega)
  obtain ⟨st0, hst0⟩ : ∃ x, x = execOpsPure (subStepOps 4#32) sp0 := ⟨_, rfl⟩
  rw [← hst0] at hStep0
  let stepTail : List FastOp := [.addi .x10 .x10 8#32, .addi .x11 .x11 8#32,
    .addi .x12 .x12 8#32, .addi .x15 .x15 0xffffffff#32]
  have hB1 := core1_util_straight cid 14 (by decide) 0x0b6 12 0x0d2
    (subStepOps 4#32 ++ stepTail) rfl { sp0 with pc := BitVec.ofNat 32 0x0b6 } rfl
    (by
      rw [opsReady_append, opsReady_with_pc]
      exact ⟨hStep0.1, opsReady_of_alu _ _ _ rfl⟩)
  rw [execOpsPure_append, execOpsPure_with_pc (subStepOps 4#32) sp0 _, ← hst0] at hB1
  obtain ⟨s1, hs1⟩ : ∃ x, x = execOpsPure stepTail { st0 with pc := BitVec.ofNat 32 0x0b6 } :=
    ⟨_, rfl⟩
  rw [← hs1] at hB1
  have hs1R (r : SReg) : s1.getR r =
      if r = .x15 then 3#32 else if r = .x12 then w32 (src2W + 1)
      else if r = .x11 then w32 (src1W + 1) else if r =
        .x10 then w32 (dstW + 1) else st0.getR r := by
    have hptr1 (w : Nat) (h1 : 1 ≤ w) (h2 : w + 8 ≤ 1024) : w32 (w - 1) + 8#32 = w32 (w + 1) := by
      simpa [show w - 1 + 2 = w + 1 by omega] using bv32_ptr_add (w - 1) 2 (by omega)
    rw [hs1]
    dsimp only [stepTail]
    fstep
    simp only [hStep0.2.2.2.2.1 .x10 (by decide), hStep0.2.2.2.2.1 .x11 (by decide),
      hStep0.2.2.2.2.1 .x12 (by decide), hStep0.2.2.2.2.1 .x15 (by decide),
      hsp0R .x10, hsp0R .x11, hsp0R .x12, hsp0R .x15, reduceCtorEq, ↓reduceIte,
      hptr1 dstW (by omega) hdHi, hptr1 src1W hs1Lo hs1Hi, hptr1 src2W hs2Lo hs2Hi]
    cases r <;> rfl
  have hBr1 := core1_util_ctrl cid 5 (by decide) 0x0d2 (.bne .x15 .x0 0xffffffd0#32) 2 rfl
    { s1 with pc := BitVec.ofNat 32 0x0d2 } rfl rfl trivial
  rw [show execFastOp cid {} (.bne .x15 .x0 0xffffffd0#32) 2
      { s1 with pc := BitVec.ofNat 32 0x0d2 } =
      { s1 with pc := BitVec.ofNat 32 0x0a2 } by
      dsimp only [execFastOp]
      rw [getR_with_pc, getR_with_pc, hs1R .x15, core1_getR_x0]
      cases s1
      rfl] at hBr1
  let Inv := FeSubInv fs dstW src1W src2W t0v k
  have hInv0 : Inv 0 { s1 with pc := BitVec.ofNat 32 0x0a2 } := by
    have hs1M : s1.mem = st0.mem := hs1 ▸ execOpsPure_mem_of_noMem _ _ rfl
    have hs1F : FifosEq s1 fs :=
      (hs1 ▸ execOpsPure_fifos_of_noFifo _ _ rfl).trans (hStep0.2.2.2.2.2.trans hsp0F)
    have h0eq := hStep0.2.2.1
    simp only [show dstW - 1 + 1 = dstW by omega, show src1W - 1 + 1 = src1W by omega,
      show src2W - 1 + 1 = src2W by
        omega, hsp0M, hsp0R .x8, reduceCtorEq, ↓reduceIte, hPF.2.2.1] at h0eq
    refine ⟨by decide, rfl, hs1R .x10, hs1R .x11, hs1R .x12, hs1R .x15,
      (hs1R .x5).trans ((hStep0.2.2.2.2.1 .x5 (by decide)).trans (hsp0R .x5)),
      (hs1R .x8).symm ▸ hStep0.2.1, ?_, ?_,
      (hs1R .x2).trans ((hStep0.2.2.2.2.1 .x2 (by decide)).trans (hsp0R .x2)),
      (hs1R .x1).trans ((hStep0.2.2.2.2.1 .x1 (by decide)).trans (hsp0R .x1)),
      (hs1R .x26).trans ((hStep0.2.2.2.2.1 .x26 (by decide)).trans (hsp0R .x26)),
      (hs1R .x27).trans ((hStep0.2.2.2.2.1 .x27 (by decide)).trans (hsp0R .x27)), hs1F⟩
    · dsimp only [memPrefix, List.range, List.range.loop, List.map, limbs32Val]
      rw [getR_with_pc, hs1R .x8, mem_with_pc, hs1M]
      simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero, Nat.mul_zero, Int.natCast_mul] at h0eq ⊢
      omega
    · intro a ha
      rw [mem_with_pc, hs1M,
        hStep0.2.2.2.1 a (fun he => by
          subst he
          simp only [show dstW - 1 + 1 = dstW by omega, a10, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : dstW < 1024)] at ha
          omega),
          hsp0M]
  have ⟨s2, hLoop, _, h2pc, h2x10, h2x11, h2x12, _, h2x5, h2x8le, h2sum, h2fm, h2x2, h2x1, h2x26,
    h2x27, h2f⟩ :=
    core1_range_loop cid (fastBlockPcs core1SubFullBlk ++ [0x000000d2#32]) Inv 3
      { s1 with pc := BitVec.ofNat 32 0x0a2 } hInv0
      (core1_fe_sub_loop_step cid fs dstW src1W src2W t0v k hdLo hdHi hs1Hi hs2Hi hc1 hc2)
  have hSubF := core1_util_ctrl cid 6 (by decide) 0x0d4 (.sub .x15 .x5 .x8) 4 rfl s2 rfl
    (by simpa using h2pc) trivial
  obtain ⟨s2a, hs2a⟩ : ∃ x, x = s2.setR .x15 (t0v - s2.getR .x8) := ⟨_, rfl⟩
  rw [show execFastOp cid {} (.sub .x15 .x5 .x8) 4 s2 = { s2a with pc := BitVec.ofNat 32 0x0d8 } by
    dsimp only [execFastOp]
    rw [h2x5, show s2.pc = BitVec.ofNat 32 0x0d4 by simpa using h2pc, hs2a]
    rfl] at hSubF
  have hJRet := core1_util_ctrl cid 7 (by decide) 0x0d8 (.jal .x0 0xffffff90#32) 2 rfl
    { s2a with pc := BitVec.ofNat 32 0x0d8 } rfl rfl trivial
  rw [show execFastOp cid {} (.jal .x0 0xffffff90#32) 2 { s2a with pc := BitVec.ofNat 32 0x0d8 } =
    { s2a with pc := BitVec.ofNat 32 0x068 } by
      dsimp only [execFastOp]
      cases s2a
      rfl] at hJRet
  let postOps : List FastOp := [.sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
    .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32]
  have hPost := core1_util_straight cid 12 (by decide) 0x068 4 0x070 postOps rfl
    { s2a with pc := BitVec.ofNat 32 0x068 } rfl (by
    dsimp only [postOps, opsReady, execOpPure, fastOpReady]
    refine ⟨?_, trivial, trivial, trivial, trivial⟩
    rw [getR_with_pc, hs2a, getR_setR_ne _ .x15 .x10 _ (by decide), h2x10]
    exact bv32_sw_ready (dstW + 2 * 3 + 1) 0 (core1_imageBytes_eq ▸ by omega) (by omega) rfl)
  obtain ⟨s3, hs3⟩ : ∃ x, x = execOpsPure postOps { s2a with pc := BitVec.ofNat 32 0x068 } :=
    ⟨_, rfl⟩
  rw [← hs3] at hPost
  have hidx7 : (w32 (dstW + 2 * 3 + 1) + 0#32).extractLsb' 2 10 = a10 (dstW + 7) := by
    simpa [Nat.add_zero, show dstW + 2 * 3 + 1 = dstW + 7 by omega] using extractWordIdx_add
      (dstW + 7) 0 (by omega)
  have hsub28 (w : Nat) (hw : w + 7 ≤ 1024) : w32 (w + 2 * 3 + 1) + 0xffffffe4#32 = w32 w := by
    simpa [show w + 2 * 3 + 1 = w + 7 by omega, show w + 7 - 7 = w by omega] using bv32_ptr_sub
      (w + 7) 7 (by omega) hw
  have hs3R (r : SReg) : s3.getR r =
      if r = .x12 then w32 src2W else if r = .x11 then w32 src1W
      else if r = .x10 then w32 dstW else s2a.getR r := by
    rw [hs3]
    dsimp only [postOps]
    fstep
    rw [hs2a]
    fstep
    simp only [h2x10, h2x11, h2x12, hsub28 dstW (by omega), hsub28 src1W (by omega),
      hsub28 src2W (by omega)]
  have hs3M (a : BitVec 10) :
      s3.mem a = if a = a10 (dstW + 7) then t0v - s2.getR .x8 else s2.mem a := by
    rw [hs3]
    dsimp only [postOps, execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, getR_with_pc]
    rw [hs2a]
    simp only [core1_getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte, h2x10, hidx7]
  have hs3F : FifosEq s3 s2 :=
    (hs3 ▸ execOpsPure_fifos_of_noFifo _ _ rfl).trans (hs2a ▸ FifosEq.of_setR _ _ _)
  have hRet := core1_util_ctrl cid 3 (by decide) 0x070 (.jalr .x0 .x1 0#32) 2 rfl
    { s3 with pc := BitVec.ofNat 32 0x070 } rfl rfl trivial
  rw [execFastOp_jalr_ret _ _ { s3 with pc := BitVec.ofNat 32 0x070 } retPc
    (by
      rw [getR_with_pc, hs3R .x1]
      simp only [reduceCtorEq, ↓reduceIte]
      rw [hs2a]
      fstep
      exact h2x1.trans hra)
    hretAl] at hRet
  have hValMod : memVal8 s3 dstW % p25519 = feSub (memVal8 fs src1W) (memVal8 fs src2W) := by
    have hs3_7 : memPrefix s3.mem dstW 7 = memPrefix s2.mem dstW 7 := by
      dsimp only [memPrefix]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [hs3M]
      simp [bv10_ne (by omega : dstW + i < 1024) (by omega : dstW + 7 < 1024) (by omega)]
    have ht0sub : ((t0v - s2.getR .x8).toNat : Int) =
      (t0v.toNat : Int) - ((s2.getR .x8).toNat : Int) := by
      have := hPF.2.1
      have := t0v.isLt
      rw [BitVec.toNat_sub]
      omega
    have hTot : (memVal8 s3 dstW : Int) =
        (memVal8 fs src1W : Int) - (memVal8 fs src2W : Int) + (k.toNat : Int) * (p25519 : Int) := by
      have h1 := congrArg (Nat.cast (R := Int)) (memVal8_split7 s3 dstW)
      have h2 := congrArg (Nat.cast (R := Int)) (memVal8_split7 fs src1W)
      have h3 := congrArg (Nat.cast (R := Int)) (memVal8_split7 fs src2W)
      have h255 : (p25519 : Int) + 19 = ((2 ^ 224 : Nat) : Int) * 2 ^ 31 := by decide
      have h2sum' : (memPrefix s2.mem dstW 7 : Int) -
          ((2 ^ 224 : Nat) : Int) * ((s2.getR .x8).toNat : Int) =
          (memPrefix fs.mem src1W 7 : Int) - (memPrefix fs.mem src2W 7 : Int) - 19 *
            (k.toNat : Int) := by
        simpa only [show 2 * 3 + 1 = 7 by decide, show 32 * 7 = 224 by decide] using h2sum
      rw [hs3_7, hs3M] at h1
      simp only [eq_self, ↓reduceIte] at h1
      simp only [Int.natCast_add, Int.natCast_mul, ht0sub] at h1 h2 h3
      have hpf := hPF.2.2.2
      dsimp only [a7, b7] at hpf
      grind
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod, hTot, Int.add_mul_emod_self_right]
    unfold feSub
    have hbp := Nat.mod_lt (memVal8 fs src2W) p25519_pos
    have hdiv : (memVal8 fs src2W : Int) = (p25519 : Int) * (memVal8 fs src2W / p25519 : Int) +
        (memVal8 fs src2W % p25519 : Int) := by
          exact_mod_cast (Nat.div_add_mod (memVal8 fs src2W) p25519).symm
    have heq : ((memVal8 fs src1W + p25519 - memVal8 fs src2W % p25519 : Nat) : Int) =
        (memVal8 fs src1W : Int) - (memVal8 fs src2W : Int) +
        ((memVal8 fs src2W / p25519 + 1 : Nat) : Int) * (p25519 : Int) := by
      rw [Int.natCast_sub (by omega), Int.natCast_add, Int.natCast_add, Int.natCast_one]
      grind
    rw [Int.natCast_emod, heq, Int.add_mul_emod_self_right]
  refine ⟨{ s3 with pc := retPc }, ?_, rfl, hValMod,
    fun a ha => by
      have hne : a ≠ a10 (dstW + 7) := fun he => by
        subst he
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at ha
        omega
      rw [mem_with_pc, hs3M]
      simp only [hne, ↓reduceIte]
      exact h2fm a (by omega),
    (hs3R .x2).trans ((hs2a ▸ getR_setR_ne _ .x15 .x2 _ (by decide)).trans h2x2),
    (hs3R .x1).trans ((hs2a ▸ getR_setR_ne _ .x15 .x1 _ (by decide)).trans h2x1),
    (hs3R .x10).trans ha0.symm, (hs3R .x11).trans ha1.symm, (hs3R .x12).trans ha2.symm,
    (hs3R .x26).trans ((hs2a ▸ getR_setR_ne _ .x15 .x26 _ (by decide)).trans h2x26),
    (hs3R .x27).trans ((hs2a ▸ getR_setR_ne _ .x15 .x27 _ (by decide)).trans h2x27),
    hs3F.trans h2f⟩
  have hchain :=
    (((((((hPre.trans hJmp).trans hB1).trans hBr1).trans hLoop).trans hSubF).trans hJRet).trans
      hPost).trans hRet
  simpa only [feSubPcs, core1SubPreBlk, core1SubStep1Blk, core1AddSubRetBlk,
    List.append_assoc, List.cons_append, List.nil_append] using hchain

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
    (hpc : fs.pc = 0x0000075c#32) (ha0 : fs.getR .x10 = w32 dstW)
    (hs0 : fs.getR .x8 = mask) (hf2 : fs.f2.entries = alt)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid frzCmovPcs fs fs' ∧
      fs'.pc = retPc ∧
      memSlice8 fs' dstW = (if mask = 0#32 then memSlice8 fs dstW else alt) ∧
      fs'.getR .x13 = (if mask = 0#32 then fs.mem (a10 (dstW + 7)) else alt.getD 7 0#32) ∧
      fs'.getR .x10 = w32 (dstW + 8) ∧ fs'.f2.entries = [] ∧
      MemFrameRange dstW (dstW + 8) fs' fs ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧ F013Eq fs' fs := by
  have h1 := core1_util_ctrl cid 20 (by decide) 0x75c (.addi .x9 .x0 8#32) 2 rfl fs rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x9 .x0 8#32) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h1
  have h1R (r : SReg) : fs1.getR r = if r = .x9 then 8#32 else fs.getR r := by
    rw [hfs1]
    fstep
  have h1pc : fs1.pc = 0x0000075e#32 := by
    rw [hfs1]
    dsimp only [execFastOp]
    rw [hpc]
    rfl
  have h1m : fs1.mem = fs.mem := hfs1 ▸ execFastOp_mem_of_noMem _ _ _ _ fs rfl
  have h1f : FifosEq fs1 fs := hfs1 ▸ execFastOp_fifos_of_noFifo _ _ _ _ fs rfl
  let sel (i : Nat) : BitVec 32 := if mask = 0#32 then fs.mem (a10 (dstW + i)) else alt.getD i 0#32
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ 8 ∧ s.pc = BitVec.ofNat 32 (if i = 8 then 0x772 else 0x75e) ∧
    s.getR .x10 = w32 (dstW + i) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧ s.getR .x8 = mask ∧
    s.f2.entries = alt.drop i ∧ (0 < i → s.getR .x13 = sel (i - 1)) ∧
    (∀ k, k < i → s.mem (a10 (dstW + k)) = sel k) ∧ MemFrameRange dstW (dstW + i) s fs ∧
    s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
    s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = fs.getR .x27 ∧ F013Eq s fs
  have hInv0 : Inv 0 fs1 :=
    ⟨by decide, h1pc,
     by
       rw [h1R .x10]
       simpa using ha0,
     h1R .x9, (h1R .x8).trans hs0,
     by
       rw [h1f.2.2.1, hf2]
       rfl,
     fun h => by omega,
     fun _ hk => by omega,
     fun a _ => congrFun h1m a, h1R .x2, h1R .x1, h1R .x26, h1R .x27, h1f.f013⟩
  have ⟨s2, hLoop, _, h2pc, h2x10, _, _, h2f2, h2x13, h2cm, h2fm, h2x2, h2x1, h2x26, h2x27,
    h2f⟩ := core1_range_loop cid (fastBlockPcs core1FrzCmovBlk ++ [0x00000770#32]) Inv 8 fs1 hInv0
    fun i s hiLt hI => by
    rcases hI with ⟨_, hspc, hs10, hs9, hs8, hsf2, _, hcm, hfm, hs2, hs1, hs26, hs27, hsf⟩
    have hf2c : s.f2.entries = alt.getD i 0#32 :: alt.drop (i + 1) := by
      have hi' : i < alt.length := by omega
      rw [hsf2, List.drop_eq_getElem_cons hi', List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi', Option.getD_some]
    have hPop : s.f2.pop = (alt.getD i 0#32, BioFifo.mk (alt.drop (i + 1)) (alt.getD i 0#32)) := by
      simp [BioFifo.pop, hf2c]
    have hR2 : s.f2.readable = true := by simp [BioFifo.readable, hf2c]
    let cmovOps : List FastOp := [.lw .x13 .x10 0#32, .fifoPop .x14 2, .xor_ .x15 .x13 .x14,
      .and_ .x15 .x15 .x8, .xor_ .x13 .x13 .x15, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32,
      .addi .x9 .x9 0xffffffff#32]
    have hB := core1_util_straight cid 22 (by decide) 0x75e 8 0x770 cmovOps rfl s
      (by simpa [show i ≠ 8 by omega] using hspc) (by
        have hlw := bv32_lw_ready (dstW + i) 0 (by omega) rfl
        have hsw := bv32_sw_ready (dstW + i) 0 (core1_imageBytes_eq ▸ by omega) (by omega) rfl
        dsimp only [cmovOps, opsReady, execOpPure, fastOpReady]
        simp only [getFifo_2, f2_setR, hR2, core1_getR_setR_ite, getR_setFifo, reduceCtorEq,
          ↓reduceIte, hs10, hlw.1, hlw.2, hsw.1, and_self])
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure cmovOps s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hidx : (w32 (dstW + i) + 0#32).extractLsb' 2 10 = a10 (dstW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (dstW + i) 0 (by omega)
    have h10' : w32 (dstW + i) + 4#32 = w32 (dstW + (i + 1)) := by
      simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
    have h9' : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) :=
      bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsrc : s.mem (a10 (dstW + i)) = fs.mem (a10 (dstW + i)) :=
      hfm _ (Or.inr (by
          simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + i < 1024)]
          omega))
    have hsel : fs.mem (a10 (dstW + i)) ^^^
      ((fs.mem (a10 (dstW + i)) ^^^ alt.getD i 0#32) &&& mask) = sel i :=
      bv32_cmov_ite _ _ mask hmask
    have hsmR (r : SReg) : sm.getR r =
        if r = .x9 then BitVec.ofNat 32 (8 - (i + 1)) else if r = .x10 then w32 (dstW + (i + 1))
        else if r = .x13 then sel i else if r =
          .x15 then (fs.mem (a10 (dstW + i)) ^^^ alt.getD i 0#32) &&& mask
        else if r = .x14 then alt.getD i 0#32 else s.getR r := by
      rw [hsm_eq]
      dsimp only [cmovOps]
      fstep
      simp only [hPop, hs10, hs9, hs8, hidx, hsrc, hsel, h10', h9']
      cases r <;> rfl
    have hsmM (a : BitVec 10) : sm.mem a = if a = a10 (dstW + i) then sel i else s.mem a := by
      rw [hsm_eq]
      dsimp only [cmovOps, execOpsPure, execOpPure]
      simp only [getFifo_2, f2_setR, hPop, mem_setR, core1_mem_writeMem_ite, mem_setFifo,
        core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hs10, hs8, hidx, hsrc, hsel]
    have hsmf2 : sm.f2.entries = alt.drop (i + 1) := by
      rw [hsm_eq]
      dsimp only [cmovOps]
      fstep
      rw [hPop]
    have hsmF : F013Eq sm s := hsm_eq ▸ execOpsPure_f013_of_noFifo013 _ s rfl
    have hBr := core1_util_ctrl cid 21 (by decide) 0x770 (.bne .x9 .x0 0xffffffee#32) 2 rfl
      { sm with pc := BitVec.ofNat 32 0x770 } rfl rfl trivial
    rw [execFastOp_bne_countdown _ _ _ _ 0x772 0x75e 8 i 2 sm (hsmR .x9) hiLt (by decide) rfl
      rfl] at hBr
    exact ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0x772 else 0x75e) }, hB.trans hBr,
      by omega, rfl, hsmR .x10, hsmR .x9, (hsmR .x8).trans hs8, hsmf2,
      fun _ => by
        rw [getR_with_pc, hsmR .x13]
        simp,
      fun k hk => by
        rw [mem_with_pc, hsmM]
        by_cases hki : k = i
        · subst hki
          simp
        · simp only [bv10_ne (by omega : dstW + k < 1024) (by omega : dstW + i < 1024) (by omega),
            ↓reduceIte]
          exact hcm k (by omega),
      fun a ha => by
        have hne : a ≠ a10 (dstW + i) := fun he => by
          subst he
          simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at ha
          omega
        rw [mem_with_pc, hsmM]
        simp only [hne, ↓reduceIte]
        exact hfm a (by omega),
      (hsmR .x2).trans hs2, (hsmR .x1).trans hs1, (hsmR .x26).trans hs26, (hsmR .x27).trans hs27,
        hsmF.trans hsf⟩
  have hRet := core1_util_ctrl cid 22 (by decide) 0x772 (.jalr .x0 .x1 0#32) 2 rfl s2 rfl
    (by simpa using h2pc) trivial
  rw [execFastOp_jalr_ret _ _ _ _ (h2x1.trans hra) hretAl] at hRet
  have hSlice : memSlice8 { s2 with pc := retPc } dstW =
      (if mask = 0#32 then memSlice8 fs dstW else alt) := by
    have h0 := h2cm 0 (by decide)
    simp only [Nat.add_zero] at h0
    rcases alt with _ |
      ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at haltLen
    rcases hmask with rfl | rfl <;>
      simp [memSlice8, sel, h0, h2cm 1 (by decide), h2cm 2 (by decide), h2cm 3 (by decide),
        h2cm 4 (by decide), h2cm 5 (by decide), h2cm 6 (by decide), h2cm 7 (by decide)]
  exact ⟨{ s2 with pc := retPc }, (h1.trans hLoop).trans hRet, rfl, hSlice, h2x13 (by decide),
    h2x10, by rw [f2_with_pc, h2f2, List.drop_eq_nil_iff.mpr (by omega)],
    h2fm, h2x2, h2x1, h2x26, h2x27, h2f⟩

private def FeFrzInv1 (fs s0 : FastState) (dstW : Nat) (retPc x7 : BitVec 32)
    (i : Nat) (s : FastState) : Prop :=
  i ≤ 8 ∧ s.pc = BitVec.ofNat 32 (if i = 8 then 0x730 else 0x720) ∧
  s.getR .x15 = w32 (dstW + i) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
  (0 < i → (s.getR .x5).toNat ≤ 1) ∧
  memPrefix s.mem dstW i + 2 ^ (32 * i) * (s.getR .x5).toNat =
    memPrefix s0.mem dstW i + 19 * (x7.toNat / 2 ^ 31) ∧
  MemFrameRange dstW (dstW + i) s s0 ∧
  s.getR .x2 = fs.getR .x2 ∧ s.getR .x10 = w32 dstW ∧
  s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = retPc ∧ FifosEq s fs

private theorem core1_fe_freeze_step1 (cid : CoreId) (fs s0 : FastState) (dstW : Nat)
    (retPc x7 : BitVec 32) (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (i : Nat) (s : FastState) (hiLt : i < 8)
    (hInv : FeFrzInv1 fs s0 dstW retPc x7 i s) :
    ∃ s', Core1Pure cid (fastBlockPcs core1FrzPropBlk ++ [0x0000072e#32]) s s' ∧
      FeFrzInv1 fs s0 dstW retPc x7 (i + 1) s' := by
  rcases hInv with ⟨_, hspc, hs15, hs9, _, hps, hfm, hs2, hs10, hs26, hs27, hsf⟩
  let propOps : List FastOp := [.lw .x13 .x15 0#32, .add .x13 .x13 .x5, .sltu .x5 .x13 .x5,
    .sw .x13 .x15 0#32, .addi .x15 .x15 4#32, .addi .x9 .x9 0xffffffff#32]
  have hB := core1_util_straight cid 17 (by decide) 0x720 6 0x72e propOps rfl s
    (by simpa [show i ≠ 8 by omega] using hspc) (by
      have hlw := bv32_lw_ready (dstW + i) 0 (by omega) rfl
      have hsw := bv32_sw_ready (dstW + i) 0 (core1_imageBytes_eq ▸ by omega) (by omega) rfl
      dsimp only [propOps, opsReady, execOpPure, fastOpReady]
      simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hs15, hlw.1, hlw.2, hsw.1,
        and_self])
  obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure propOps s := ⟨_, rfl⟩
  rw [← hsm_eq] at hB
  have hidx : (w32 (dstW + i) + 0#32).extractLsb' 2 10 = a10 (dstW + i) := by
    simpa [Nat.add_zero] using extractWordIdx_add (dstW + i) 0 (by omega)
  have h15' : w32 (dstW + i) + 4#32 = w32 (dstW + (i + 1)) := by
    simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
  have h9' : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) :=
    bv32_dec_ofNat _ _ (by omega) (by omega)
  have hcur : s.mem (a10 (dstW + i)) = s0.mem (a10 (dstW + i)) :=
    hfm _ (Or.inr (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + i < 1024)]
        omega))
  have hsmR (r : SReg) : sm.getR r =
      if r = .x9 then BitVec.ofNat 32 (8 - (i + 1)) else if r = .x15 then w32 (dstW + (i + 1))
      else if r = .x5 then if s0.mem (a10 (dstW + i)) + s.getR .x5 < s.getR .x5 then 1#32 else 0#32
      else if r = .x13 then s0.mem (a10 (dstW + i)) + s.getR .x5 else s.getR r := by
    rw [hsm_eq]
    dsimp only [propOps]
    fstep
    simp only [hs15, hs9, hidx, hcur, h15', h9']
    cases r <;> rfl
  have hsmM (a : BitVec 10) :
      sm.mem a = if a = a10 (dstW + i) then s0.mem (a10 (dstW + i)) + s.getR .x5 else s.mem a := by
    rw [hsm_eq]
    dsimp only [propOps, execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hs15, hidx, hcur]
  have hsmF : FifosEq sm s := hsm_eq ▸ execOpsPure_fifos_of_noFifo _ s rfl
  have hBr := core1_util_ctrl cid 16 (by decide) 0x72e (.bne .x9 .x0 0xfffffff2#32) 2 rfl
    { sm with pc := BitVec.ofNat 32 0x72e } rfl rfl trivial
  rw [execFastOp_bne_countdown _ _ _ _ 0x730 0x720 8 i 2 sm (hsmR .x9) hiLt (by decide) rfl
    rfl] at hBr
  have hpsNext : memPrefix sm.mem dstW (i + 1) + 2 ^ (32 * (i + 1)) * (sm.getR .x5).toNat =
      memPrefix s0.mem dstW (i + 1) + 19 * (x7.toNat / 2 ^ 31) := by
    have hlo : memPrefix sm.mem dstW i = memPrefix s.mem dstW i := by
      dsimp only [memPrefix]
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [hsmM]
      simp [bv10_ne (by omega : dstW + k < 1024) (by omega : dstW + i < 1024) (by omega)]
    have hc := carry_pow_mul i (s0.mem (a10 (dstW + i))) (s.getR .x5)
    rw [memPrefix_succ sm.mem dstW i, memPrefix_succ s0.mem dstW i, hlo, hsmM, hsmR .x5]
    simp only [eq_self, reduceCtorEq, ↓reduceIte]
    omega
  exact ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0x730 else 0x720) }, hB.trans hBr,
    by omega, rfl, hsmR .x15, hsmR .x9,
    fun _ => by
      rw [getR_with_pc, hsmR .x5]
      simp only [reduceCtorEq, ↓reduceIte]
      split <;> decide,
    hpsNext,
    fun a ha => by
      have hne : a ≠ a10 (dstW + i) := fun he => by
        subst he
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at ha
        omega
      rw [mem_with_pc, hsmM]
      simp only [hne, ↓reduceIte]
      exact hfm a (by omega),
    (hsmR .x2).trans hs2, (hsmR .x10).trans hs10, (hsmR .x26).trans hs26, (hsmR .x27).trans hs27,
    hsmF.trans hsf⟩

private def FeFrzInv2 (fs s1 : FastState) (dstW : Nat) (retPc : BitVec 32)
    (i : Nat) (s : FastState) : Prop :=
  i ≤ 8 ∧ s.pc = BitVec.ofNat 32 (if i = 8 then 0x748 else 0x736) ∧
  s.getR .x10 = w32 (dstW + i) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
  s.f2.entries.length = i ∧ (0 < i → s.getR .x14 = s.f2.entries.getD (i - 1) 0#32) ∧
  limbs32Val s.f2.entries + 2 ^ (32 * i) * (s.getR .x5).toNat = memPrefix s1.mem dstW i + 19 ∧
  s.mem = s1.mem ∧ s.getR .x15 = w32 dstW ∧
  s.getR .x2 = fs.getR .x2 ∧ s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = retPc ∧ F013Eq s fs

private theorem core1_fe_freeze_step2 (cid : CoreId) (fs s1 : FastState) (dstW : Nat)
    (retPc : BitVec 32) (hdHi : dstW + 8 ≤ 1024)
    (i : Nat) (s : FastState) (hiLt : i < 8)
    (hInv : FeFrzInv2 fs s1 dstW retPc i s) :
    ∃ s', Core1Pure cid (fastBlockPcs core1FrzP2Blk ++ [0x00000746#32]) s s' ∧
      FeFrzInv2 fs s1 dstW retPc (i + 1) s' := by
  rcases hInv with ⟨_, hspc, hs10, hs9, hf2L, _, hps, hsm, hs15, hs2, hs26, hs27, hsf⟩
  have hwr : s.f2.writable = true := by
    simp [BioFifo.writable, bioFifoDepth, hf2L]
    omega
  let p2Ops : List FastOp := [.lw .x13 .x10 0#32, .add .x14 .x13 .x5, .sltu .x5 .x14 .x5,
    .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32]
  have hB := core1_util_straight cid 19 (by decide) 0x736 6 0x746 p2Ops rfl s
    (by simpa [show i ≠ 8 by omega] using hspc) (by
      have hlw := bv32_lw_ready (dstW + i) 0 (by omega) rfl
      dsimp only [p2Ops, opsReady, execOpPure, fastOpReady]
      simp only [getFifo_2, f2_setR, hwr, hs10, hlw.1, hlw.2, and_self])
  obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure p2Ops s := ⟨_, rfl⟩
  rw [← hsm_eq] at hB
  have hidx : (w32 (dstW + i) + 0#32).extractLsb' 2 10 = a10 (dstW + i) := by
    simpa [Nat.add_zero] using extractWordIdx_add (dstW + i) 0 (by omega)
  have h10' : w32 (dstW + i) + 4#32 = w32 (dstW + (i + 1)) := by
    simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
  have h9' : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) :=
    bv32_dec_ofNat _ _ (by omega) (by omega)
  let wi := s1.mem (a10 (dstW + i)) + s.getR .x5
  have hsmR (r : SReg) : sm.getR r =
      if r = .x9 then BitVec.ofNat 32 (8 - (i + 1)) else if r = .x10 then w32 (dstW + (i + 1))
      else if r = .x5 then if wi < s.getR .x5 then 1#32 else 0#32
      else if r = .x14 then wi else if r = .x13 then s1.mem (a10 (dstW + i)) else s.getR r := by
    rw [hsm_eq]
    dsimp only [p2Ops]
    fstep
    simp only [hs10, hs9, hidx, hsm, h10', h9']
    cases r <;> rfl
  have hsmf2 : sm.f2.entries = s.f2.entries ++ [wi] := by
    rw [hsm_eq]
    dsimp only [p2Ops, wi]
    fstep
    simp only [hs10, hidx, hsm, BioFifo.push, hwr, ↓reduceIte]
  have hsmm : sm.mem = s1.mem := (hsm_eq ▸ execOpsPure_mem_of_noMem _ s rfl).trans hsm
  have hsmF : F013Eq sm s := hsm_eq ▸ execOpsPure_f013_of_noFifo013 _ s rfl
  have hBr := core1_util_ctrl cid 17 (by decide) 0x746 (.bne .x9 .x0 0xfffffff0#32) 2 rfl
    { sm with pc := BitVec.ofNat 32 0x746 } rfl rfl trivial
  rw [execFastOp_bne_countdown _ _ _ _ 0x748 0x736 8 i 2 sm (hsmR .x9) hiLt (by decide) rfl
    rfl] at hBr
  have hpsNext : limbs32Val sm.f2.entries + 2 ^ (32 * (i + 1)) * (sm.getR .x5).toNat =
      memPrefix s1.mem dstW (i + 1) + 19 := by
    have hc := carry_pow_mul i (s1.mem (a10 (dstW + i))) (s.getR .x5)
    rw [hsmf2, limbs32Val_append, hf2L, memPrefix_succ s1.mem dstW i, hsmR .x5]
    simp only [reduceCtorEq, ↓reduceIte, limbs32Val, Nat.mul_zero, Nat.add_zero, wi]
    omega
  exact ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0x748 else 0x736) }, hB.trans hBr,
    by omega,
    rfl,
    hsmR .x10,
    hsmR .x9,
    by
      rw [f2_with_pc, hsmf2]
      simp [hf2L],
    fun _ => by
      simp only [getR_with_pc, hsmR .x14, reduceCtorEq, ↓reduceIte, hsmf2]
      rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        hf2L, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some],
    hpsNext, hsmm, (hsmR .x15).trans hs15, (hsmR .x2).trans hs2, (hsmR .x26).trans hs26,
    (hsmR .x27).trans hs27, hsmF.trans hsf⟩

private theorem mul_pow224_split (n : Nat) :
    2 ^ 224 * n = 2 ^ 224 * (n % 2 ^ 31) + 2 ^ 255 * (n / 2 ^ 31) := by
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
  have hdiv := Nat.div_add_mod n (2 ^ 31)
  grind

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
      if mask = 0#32 then s1.mem (a10 (dstW + 7)) else Zlist.getD 7 0#32)
    (hs5M : ∀ a, s5.mem a = if a = a10 (dstW + 7)
      then ((s4.getR .x13 <<< 1) >>> 1) else s4.mem a) :
    memVal8 s5 dstW = memVal8 fs dstW % p25519 := by
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by decide
  have hpDef : p25519 + 19 = 2 ^ 255 := by decide
  have hYmod : memVal8 s1 dstW % p25519 = memVal8 fs dstW % p25519 := by
    have hEq : memVal8 fs dstW = memVal8 s1 dstW + (x7.toNat / 2 ^ 31) * p25519 := by grind
    rw [hEq, Nat.add_mul_mod_self_right]
  have h7Z : limbs32Val Zlist / 2 ^ 224 = (Zlist.getD 7 0#32).toNat :=
    limbs32Val_div_224 Zlist h2f2L
  have h7Y : memVal8 s1 dstW / 2 ^ 224 = (s1.mem (a10 (dstW + 7))).toNat :=
    limbs32Val_div_224 (memSlice8 s1 dstW) rfl
  have hs5Val : memVal8 s5 dstW = memVal8 s4 dstW - 2 ^ 255 * ((s4.getR .x13).toNat / 2 ^ 31) := by
    have h4_7 : s4.mem (a10 (dstW + 7)) = s4.getR .x13 := by
      have hget : (memSlice8 s4 dstW).getD 7 0#32 = s4.mem (a10 (dstW + 7)) := rfl
      rw [← hget, h4sl', h4x13']
      split <;> rfl
    have hpre : memPrefix s5.mem dstW 7 = memPrefix s4.mem dstW 7 := by
      dsimp only [memPrefix]
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [hs5M]
      simp [bv10_ne (by omega : dstW + k < 1024) (by omega : dstW + 7 < 1024) (by omega)]
    rw [memVal8_split7 s5 dstW, memVal8_split7 s4 dstW, hpre, hs5M]
    simp only [eq_self, ↓reduceIte, (feFreeze_top_exact _).2, h4_7]
    have := mul_pow224_split (s4.getR .x13).toNat
    omega
  rw [← hYmod, hs5Val, memVal8, h4sl', h4x13']
  by_cases hm0 : (Zlist.getD 7 0#32).toNat < 2 ^ 31
  · have hmk : mask = 0#32 := by
      rw [hMaskEq]
      simp only [hm0, ↓reduceIte]
    simp only [hmk, ↓reduceIte]
    have hZlt : limbs32Val Zlist < 2 ^ 255 := by
      have hd := Nat.div_add_mod (limbs32Val Zlist) (2 ^ 224)
      have hml := Nat.mod_lt (limbs32Val Zlist) (by decide : 0 < 2 ^ 224)
      rw [h7Z] at hd
      omega
    have hYltP : memVal8 s1 dstW < p25519 := by omega
    have hY7 : (s1.mem (a10 (dstW + 7))).toNat < 2 ^ 31 := by
      rw [← h7Y]
      exact Nat.div_lt_of_lt_mul (by
          rw [h255]
          omega)
    rw [show (s1.mem (a10 (dstW + 7))).toNat / 2 ^ 31 = 0 by omega,
      Nat.mul_zero, Nat.sub_zero, ← memVal8, Nat.mod_eq_of_lt hYltP]
  · have hmk : mask = 0xffffffff#32 := by
      rw [hMaskEq]
      simp only [hm0, ↓reduceIte]
    simp only [hmk, show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    have hZge : 2 ^ 255 ≤ limbs32Val Zlist := by
      have hd := Nat.div_add_mod (limbs32Val Zlist) (2 ^ 224)
      rw [h7Z] at hd
      have : 2 ^ 255 ≤ 2 ^ 224 * (Zlist.getD 7 0#32).toNat := by
        rw [← h255]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hZ7 : (Zlist.getD 7 0#32).toNat / 2 ^ 31 = 1 := by
      have := (Zlist.getD 7 0#32).isLt
      omega
    have hYgeP : p25519 ≤ memVal8 s1 dstW := by omega
    have hYlt2P : memVal8 s1 dstW - p25519 < p25519 := by
      have : 38 < p25519 := by decide +kernel
      have := hYval.2
      omega
    rw [hZ7, Nat.mul_one, hZval,
      show memVal8 s1 dstW + 19 - 2 ^ 255 = memVal8 s1 dstW - p25519 by omega,
      ← Nat.mod_eq_of_lt hYlt2P, ← Nat.add_mod_right (memVal8 s1 dstW - p25519) p25519,
      Nat.sub_add_cancel hYgeP]

theorem core1_fe_freeze_spec (cid : CoreId) (fs : FastState) (dstW : Nat) (retPc : BitVec 32)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hpc : fs.pc = 0x0000070a#32) (ha0 : fs.getR .x10 = w32 dstW)
    (hf2 : fs.f2.entries = [])
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid feFreezePcs fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW = memVal8 fs dstW % p25519 ∧
      memVal8 fs' dstW < p25519 ∧
      fs'.getR .x10 = w32 (dstW + 8) ∧ fs'.f2.entries = [] ∧
      MemFrameRange dstW (dstW + 8) fs' fs ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ F013Eq fs' fs := by
  let preOps : List FastOp := [.add .x27 .x0 .x1, .lw .x13 .x10 28#32, .add .x15 .x0 .x10,
    .srai .x8 .x13 31, .slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 28#32,
    .addi .x9 .x0 8#32, .andi .x5 .x8 19#32]
  have hPre := core1_util_straight cid 16 (by decide) 0x70a 9 0x720 preOps rfl fs hpc (by
    have hlw := bv32_lw_ready dstW 28 (by omega) rfl
    have hsw := bv32_sw_ready dstW 28 (core1_imageBytes_eq ▸ by omega) (by omega) rfl
    dsimp only [preOps, opsReady, execOpPure, fastOpReady]
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, ha0, hlw.1, hlw.2, hsw.1, and_self])
  obtain ⟨s0, hs0⟩ : ∃ x, x = execOpsPure preOps fs := ⟨_, rfl⟩
  rw [← hs0] at hPre
  let x7 := fs.mem (a10 (dstW + 7))
  have hTop := feFreeze_top_exact x7
  have hi7 : (w32 dstW + 28#32).extractLsb' 2 10 = a10 (dstW + 7) :=
    extractWordIdx_add dstW 7 (by omega)
  have hs0R (r : SReg) : s0.getR r =
      if r = .x5 then BitVec.sshiftRight x7 31 &&& 19#32 else if r = .x9 then 8#32
      else if r = .x13 then (x7 <<< 1) >>> 1 else if r = .x8 then BitVec.sshiftRight x7 31
      else if r = .x15 then w32 dstW else if r = .x27 then retPc else fs.getR r := by
    rw [hs0]
    dsimp only [preOps]
    fstep
    simp only [ha0, hi7, hra]
    cases r <;> rfl
  have hs0M (a : BitVec 10) :
      s0.mem a = if a = a10 (dstW + 7) then (x7 <<< 1) >>> 1 else fs.mem a := by
    rw [hs0]
    dsimp only [preOps, execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      ha0, hi7]
    rfl
  have hs0F : FifosEq s0 fs := hs0 ▸ execOpsPure_fifos_of_noFifo _ fs rfl
  have hXsplit : memVal8 fs dstW = memVal8 s0 dstW + 2 ^ 255 * (x7.toNat / 2 ^ 31) ∧
      memVal8 s0 dstW < 2 ^ 255 := by
    have h7eq : memPrefix s0.mem dstW 7 = memPrefix fs.mem dstW 7 := by
      dsimp only [memPrefix]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [hs0M]
      simp [bv10_ne (by omega : dstW + i < 1024) (by omega : dstW + 7 < 1024) (by omega)]
    have h7lt : memPrefix fs.mem dstW 7 < 2 ^ 224 := by
      simpa [memPrefix, List.length_map, List.length_range] using
        limbs32Val_lt ((List.range 7).map fun i => fs.mem (a10 (dstW + i)))
    have hfsVal := memVal8_split7 fs dstW
    have hs0Val := memVal8_split7 s0 dstW
    rw [h7eq, hs0M] at hs0Val
    simp only [eq_self, ↓reduceIte, hTop.2] at hs0Val
    have hsp := mul_pow224_split x7.toNat
    have h1 : 2 ^ 224 * (x7.toNat % 2 ^ 31) ≤ 2 ^ 224 * (2 ^ 31 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ 224 * (2 ^ 31 - 1) + 2 ^ 224 = 2 ^ 255 := by decide
    rw [hfsVal, hs0Val]
    dsimp only [x7] at hsp h1 ⊢
    omega
  let Inv1 := FeFrzInv1 fs s0 dstW retPc x7
  have hInv1_0 : Inv1 0 { s0 with pc := BitVec.ofNat 32 0x720 } :=
    ⟨by decide, rfl,
     by
       rw [getR_with_pc, hs0R .x15]
       simp,
     hs0R .x9, fun h => by omega,
     by dsimp only [memPrefix, List.range, List.range.loop, List.map, limbs32Val]
        rw [getR_with_pc, hs0R .x5]
        simpa using hTop.1,
     fun _ _ => rfl, hs0R .x2, (hs0R .x10).trans ha0, hs0R .x26, hs0R .x27, hs0F⟩
  have ⟨s1, hLoop1, _, h1pc, _, _, _, h1ps, h1fm, h1x2, h1x10, h1x26, h1x27, h1f⟩ :=
    core1_range_loop cid (fastBlockPcs core1FrzPropBlk ++ [0x0000072e#32]) Inv1 8
      { s0 with pc := BitVec.ofNat 32 0x720 } hInv1_0
      (core1_fe_freeze_step1 cid fs s0 dstW retPc x7 hdLo hdHi)
  have hYval : memVal8 s1 dstW = memVal8 s0 dstW + 19 * (x7.toNat / 2 ^ 31) ∧
      memVal8 s1 dstW < 2 ^ 255 + 19 := by
    have hps8 : memVal8 s1 dstW + 2 ^ 256 * (s1.getR .x5).toNat =
        memVal8 s0 dstW + 19 * (x7.toNat / 2 ^ 31) := by
          simpa [memVal8, memSlice8, memPrefix_8] using h1ps
    have : x7.toNat / 2 ^ 31 ≤ 1 := by
      have := x7.isLt
      omega
    have : (s1.getR .x5).toNat = 0 := by
      cases h : (s1.getR .x5).toNat with
      | zero => rfl
      | succ k =>
        have : 2 ^ 256 ≤ 2 ^ 256 * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        have : 2 ^ 255 + 19 < 2 ^ 256 := by decide +kernel
        omega
    omega
  let midOps : List FastOp := [.addi .x5 .x0 19#32, .add .x15 .x0 .x10, .addi .x9 .x0 8#32]
  have hMid := core1_util_straight cid 18 (by decide) 0x730 3 0x736 midOps rfl s1
    (by simpa using h1pc) (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s1m, hs1m⟩ : ∃ x, x = execOpsPure midOps s1 := ⟨_, rfl⟩
  rw [← hs1m] at hMid
  have hs1mR (r : SReg) : s1m.getR r = if r = .x9 then 8#32 else if r = .x15 then w32 dstW
      else if r = .x5 then 19#32 else s1.getR r := by
        rw [hs1m]
        dsimp only [midOps]
        fstep
        simp only [h1x10]
  have hs1mM : s1m.mem = s1.mem := hs1m ▸ execOpsPure_mem_of_noMem _ s1 rfl
  have hs1mF : FifosEq s1m fs := (hs1m ▸ execOpsPure_fifos_of_noFifo _ s1 rfl).trans h1f
  let Inv2 := FeFrzInv2 fs s1 dstW retPc
  have hInv2_0 : Inv2 0 { s1m with pc := BitVec.ofNat 32 0x736 } :=
    ⟨by decide, rfl,
     by
       rw [getR_with_pc, hs1mR .x10]
       simpa using h1x10,
     hs1mR .x9,
     by
       rw [f2_with_pc, hs1mF.2.2.1, hf2]
       rfl,
     fun h => by omega,
     by
       rw [getR_with_pc, hs1mR .x5, f2_with_pc, hs1mF.2.2.1, hf2]
       simp only [reduceCtorEq, ↓reduceIte]
       rfl,
     hs1mM, hs1mR .x15, (hs1mR .x2).trans h1x2, (hs1mR .x26).trans h1x26,
     (hs1mR .x27).trans h1x27, hs1mF.f013⟩
  have ⟨s2, hLoop2, _, h2pc, _, _, h2f2L, h2x14, h2ps, h2m, h2x15, h2x2, h2x26, h2x27, h2f⟩ :=
    core1_range_loop cid (fastBlockPcs core1FrzP2Blk ++ [0x00000746#32]) Inv2 8
      { s1m with pc := BitVec.ofNat 32 0x736 } hInv2_0
      (core1_fe_freeze_step2 cid fs s1 dstW retPc hdHi)
  let Zlist := s2.f2.entries
  have hZval : limbs32Val Zlist = memVal8 s1 dstW + 19 := by
    have hps8 : limbs32Val Zlist + 2 ^ 256 * (s2.getR .x5).toNat = memVal8 s1 dstW + 19 := by
      simpa [memVal8, memSlice8, memPrefix_8, Zlist] using h2ps
    have : (s2.getR .x5).toNat = 0 := by
      cases h : (s2.getR .x5).toNat with
      | zero => rfl
      | succ k =>
        have : 2 ^ 256 ≤ 2 ^ 256 * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        have : 2 ^ 255 + 38 < 2 ^ 256 := by decide +kernel
        omega
    omega
  let preCOps : List FastOp := [.srai .x8 .x14 31, .add .x10 .x0 .x15]
  have hPreC := core1_util_straight cid 20 (by decide) 0x748 2 0x74e preCOps rfl s2
    (by simpa using h2pc) (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s3, hs3⟩ : ∃ x, x = execOpsPure preCOps s2 := ⟨_, rfl⟩
  rw [← hs3] at hPreC
  let mask := BitVec.sshiftRight (Zlist.getD 7 0#32) 31
  have hMaskEq : mask = if (Zlist.getD 7 0#32).toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 :=
    bv32_sshiftRight31_eq _
  have hMaskOr : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    rw [hMaskEq]
    split <;> simp
  have hs3R (r : SReg) : s3.getR r = if r = .x10 then w32 dstW else if r =
    .x8 then mask else s2.getR r := by
    rw [hs3]
    dsimp only [preCOps]
    fstep
    simp only [h2x15, h2x14 (by decide)]
    cases r <;> rfl
  have hs3M : s3.mem = s1.mem := (hs3 ▸ execOpsPure_mem_of_noMem _ s2 rfl).trans h2m
  have hs3F : FifosEq s3 s2 := hs3 ▸ execOpsPure_fifos_of_noFifo _ s2 rfl
  have hCall := core1_util_ctrl cid 18 (by decide) 0x74e (.jal .x1 0x0000000e#32) 2 rfl
    { s3 with pc := BitVec.ofNat 32 0x74e } rfl rfl trivial
  obtain ⟨s3c, hs3c⟩ : ∃ x, x = s3.setR .x1 0x00000750#32 := ⟨_, rfl⟩
  rw [show execFastOp cid {} (.jal .x1 0x0000000e#32) 2 { s3 with pc := BitVec.ofNat 32 0x74e } =
    { s3c with pc := BitVec.ofNat 32 0x75c } by
      dsimp only [execFastOp]
      rw [hs3c]
      cases s3
      rfl] at hCall
  have ⟨s4, hCmov, h4pc, h4sl, h4x13, h4x10, h4f2, h4fm, h4x2, _, h4x26, h4x27, h4f⟩ :=
    core1_frz_cmov_spec cid { s3c with pc := BitVec.ofNat 32 0x75c } dstW Zlist mask 0x00000750#32
      hdLo hdHi h2f2L hMaskOr rfl
      ((getR_with_pc ..).trans ((hs3c ▸ getR_setR_ne _ .x1 .x10 _ (by decide)).trans (hs3R .x10)))
      ((getR_with_pc ..).trans ((hs3c ▸ getR_setR_ne _ .x1 .x8 _ (by decide)).trans (hs3R .x8)))
      (by rw [f2_with_pc, hs3c, f2_setR, hs3F.2.2.1])
      (by rw [getR_with_pc, hs3c, getR_setR_same _ .x1 _ (by decide)]) (by decide)
  let postOps : List FastOp := [.slli .x13 .x13 1, .srli .x13 .x13 1,
    .sw .x13 .x10 0xfffffffc#32, .add .x1 .x0 .x27]
  have hPost := core1_util_straight cid 21 (by decide) 0x750 4 0x75a postOps rfl s4 h4pc (by
    dsimp only [postOps, opsReady, execOpPure, fastOpReady]
    refine ⟨trivial, trivial, ?_, trivial, trivial⟩
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h4x10]
    rw [bv32_ptr_sub (dstW + 8) 1 (by omega) hdHi, show dstW + 8 - 1 = dstW + 7 by omega]
    simpa [BitVec.add_zero] using bv32_sw_ready (dstW + 7) 0 (core1_imageBytes_eq ▸ by omega)
      (by omega) rfl)
  obtain ⟨s5, hs5⟩ : ∃ x, x = execOpsPure postOps s4 := ⟨_, rfl⟩
  rw [← hs5] at hPost
  have hidx7' : (w32 (dstW + 8) + 0xfffffffc#32).extractLsb' 2 10 = a10 (dstW + 7) := by
    rw [bv32_ptr_sub (dstW + 8) 1 (by omega) hdHi]
    simpa [Nat.add_zero, show dstW + 8 - 1 = dstW + 7 by omega] using extractWordIdx_add
      (dstW + 7) 0 (by omega)
  have h4x27' : s4.getR .x27 = retPc :=
    h4x27.trans ((getR_with_pc ..).trans ((hs3c ▸ getR_setR_ne _ .x1 .x27 _ (by decide)).trans
      ((hs3R .x27).trans h2x27)))
  have hs5R (r : SReg) : s5.getR r = if r = .x1 then retPc
      else if r = .x13 then (s4.getR .x13 <<< 1) >>> 1 else s4.getR r := by
    rw [hs5]
    dsimp only [postOps]
    fstep
    simp only [h4x27']
    cases r <;> rfl
  have hs5M (a : BitVec 10) :
      s5.mem a = if a = a10 (dstW + 7) then (s4.getR .x13 <<< 1) >>> 1 else s4.mem a := by
    rw [hs5]
    dsimp only [postOps, execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      h4x10, hidx7']
  have hs5F : FifosEq s5 s4 := hs5 ▸ execOpsPure_fifos_of_noFifo _ s4 rfl
  have hRet := core1_util_ctrl cid 19 (by decide) 0x75a (.jalr .x0 .x1 0#32) 2 rfl
    { s5 with pc := BitVec.ofNat 32 0x75a } rfl rfl trivial
  rw [execFastOp_jalr_ret _ _ { s5 with pc := BitVec.ofNat 32 0x75a } retPc
    ((getR_with_pc ..).trans (hs5R .x1)) hretAl] at hRet
  have hFinalVal : memVal8 s5 dstW = memVal8 fs dstW % p25519 :=
    feFreeze_final_mod_eq fs s0 s1 s4 s5 dstW x7 mask Zlist hdHi hXsplit.1 hYval h2f2L hZval hMaskEq
      (by simpa [memSlice8, mem_with_pc, hs3c, mem_setR, hs3M] using h4sl)
      (by simpa [mem_with_pc, hs3c, mem_setR, hs3M] using h4x13) hs5M
  refine ⟨{ s5 with pc := retPc }, ?_, rfl, hFinalVal,
    by
      rw [memVal8_with_pc, hFinalVal]
      exact Nat.mod_lt _ p25519_pos,
    (hs5R .x10).trans h4x10, by rw [f2_with_pc, hs5F.2.2.1, h4f2],
    fun a ha => by
      have hne : a ≠ a10 (dstW + 7) := fun he => by
        subst he
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at ha
        omega
      rw [mem_with_pc, hs5M]
      simp only [hne, ↓reduceIte]
      rw [h4fm a ha, mem_with_pc, hs3c, mem_setR, hs3M, h1fm a ha, hs0M]
      simp [hne],
    (hs5R .x2).trans (h4x2.trans ((getR_with_pc ..).trans
      ((hs3c ▸ getR_setR_ne _ .x1 .x2 _ (by decide)).trans ((hs3R .x2).trans h2x2)))),
    (hs5R .x1).trans hra.symm,
    (hs5R .x26).trans (h4x26.trans ((getR_with_pc ..).trans
      ((hs3c ▸ getR_setR_ne _ .x1 .x26 _ (by decide)).trans ((hs3R .x26).trans h2x26)))),
    hs5F.f013.trans (h4f.trans ((F013Eq.of_with_pc _ _).trans
      ((hs3c ▸ F013Eq.of_setR _ _ _).trans (hs3F.f013.trans h2f))))⟩
  have hchain :=
    (((((((hPre.trans hLoop1).trans hMid).trans hLoop2).trans hPreC).trans hCall).trans
      hCmov).trans hPost).trans hRet
  simpa only [feFreezePcs, core1FrzPreBlk, core1FrzMidBlk, core1FrzPreCmovBlk, core1FrzPostBlk,
    List.append_assoc] using hchain

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
