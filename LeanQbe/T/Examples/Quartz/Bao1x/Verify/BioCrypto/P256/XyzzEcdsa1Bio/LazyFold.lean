/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.UtilOps

/-!
# Shared Lazy P-256 Fold Subroutines (`P256.XyzzEcdsa1Bio.LazyFold`)

Exact `XyzzRun` contracts and radix-`2^32` algebraic identities for the two shared lazy-fold
tails of `p256_1core_xyzz_ecdsa`:
1. `.Llazy_fold_add_reg` (`0x0174`..`0x01cc`, `27` steps): folds 8 register limbs
   `(s0, s1, gp, tp, x26, x27, a1, a2)` + carry `a5` by `+a5 * p256Delta (mod 2^256)` into
   `0..28(a0)` (shared tail of `fe_add` and `fe_mul`).
2. `.Llazy_fold_sub_fifo` (`0x045e`..`0x04a0`, `60` steps): pops 8 limbs from `FIFO0` (`x16`)
   and folds borrow `a5` by `-a5 * p256Delta (mod 2^256)` into `0..28(a0)` (shared tail of
   `fe_sub` and `fe_sub_2u`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem getFifo_0 (fs : XyzzFastState) : fs.getFifo 0 = fs.f0 := rfl
theorem getFifo_1 (fs : XyzzFastState) : fs.getFifo 1 = fs.f1 := rfl
theorem getFifo_2 (fs : XyzzFastState) : fs.getFifo 2 = fs.f2 := rfl
theorem getFifo_3 (fs : XyzzFastState) : fs.getFifo 3 = fs.f3 := rfl
theorem setFifo_0 (fs : XyzzFastState) (f : BioFifo) : fs.setFifo 0 f = { fs with f0 := f } := rfl
theorem setFifo_1 (fs : XyzzFastState) (f : BioFifo) : fs.setFifo 1 f = { fs with f1 := f } := rfl
theorem setFifo_2 (fs : XyzzFastState) (f : BioFifo) : fs.setFifo 2 f = { fs with f2 := f } := rfl
theorem setFifo_3 (fs : XyzzFastState) (f : BioFifo) : fs.setFifo 3 f = { fs with f3 := f } := rfl

private theorem xyzzWordsVal8_int (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    (xyzzWordsVal [a0, a1, a2, a3, a4, a5, a6, a7] : Int) =
      (a0.toNat : Int) + 2 ^ 32 * ((a1.toNat : Int) + 2 ^ 32 * ((a2.toNat : Int) +
      2 ^ 32 * ((a3.toNat : Int) + 2 ^ 32 * ((a4.toNat : Int) + 2 ^ 32 * ((a5.toNat : Int) +
      2 ^ 32 * ((a6.toNat : Int) + 2 ^ 32 * (a7.toNat : Int))))))) := by
  simp only [xyzzWordsVal, Int.natCast_add, Int.natCast_mul, Int.natCast_zero, Int.mul_zero,
    Int.add_zero]
  rfl

private theorem bv32_add_step_int (a b : BitVec 32) :
    ((a + b).toNat : Int) + ((if a + b < b then (1#32 : BitVec 32) else 0#32).toNat : Int) *
      2 ^ 32 = (a.toNat : Int) + (b.toNat : Int) ∧
    (if a + b < b then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 ∧
    (b = 0#32 → (if a + b < b then (1#32 : BitVec 32) else 0#32) = 0#32) := by
  have h := bv32_add_carry b a
  rw [BitVec.add_comm] at h
  have hc : (if a + b < b then (1#32 : BitVec 32) else 0#32).toNat = if a + b < b then 1 else 0 :=
    by
    split <;> rfl
  refine ⟨by rw [hc]; omega, by rw [hc]; split <;> omega, ?_⟩
  rintro rfl; simp

private theorem bv32_sub_step_int (a b : BitVec 32) :
    ((a - b).toNat : Int) + (b.toNat : Int) =
      (a.toNat : Int) + ((if a < b then (1#32 : BitVec 32) else 0#32).toNat : Int) * 2 ^ 32 ∧
    (if a < b then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 ∧
    (b = 0#32 → (if a < b then (1#32 : BitVec 32) else 0#32) = 0#32) := by
  have h := bv32_sub_borrow a b
  have hb : (if a < b then (1#32 : BitVec 32) else 0#32).toNat = if a < b then 1 else 0 := by
    split <;> rfl
  refine ⟨by rw [hb]; omega, by rw [hb]; split <;> omega, ?_⟩
  rintro rfl; simp

private theorem dst_off_ready {dst : BitVec 32} (hdAl : dst.toNat % 4 = 0)
    (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000) {k : Nat} (hk : k < 8) :
    0x0edc ≤ (dst + BitVec.ofNat 32 (4 * k)).toNat ∧
    (dst + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 ∧
    (dst + BitVec.ofNat 32 (4 * k)).extractLsb' 0 2 = 0#2 ∧
    (dst + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + k) := by
  have h := bv32_aligned_extract hdAl (off := 4 * k) (by omega) (by omega)
  have hlo : 0x0edc ≤ (dst + BitVec.ofNat 32 (4 * k)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hlo, h.1, h.2.1, by rw [h.2.2, show 4 * k / 4 = k by omega]⟩

private theorem dst_off_add0_ready {dst : BitVec 32} (hdAl : dst.toNat % 4 = 0)
    (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000) {k : Nat} (hk : k < 8) :
    0x0edc ≤ (dst + BitVec.ofNat 32 (4 * k) + 0#32).toNat ∧
    (dst + BitVec.ofNat 32 (4 * k) + 0#32).toNat < 0x1000 ∧
    (dst + BitVec.ofNat 32 (4 * k) + 0#32).extractLsb' 0 2 = 0#2 ∧
    (dst + BitVec.ofNat 32 (4 * k) + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + k) :=
      by
  rw [BitVec.add_zero]
  exact dst_off_ready hdAl hdLo hdHi hk

private theorem clks_split_end {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    xs = xs.take n ++ [xs[n]'(by omega)] := by
  have h1 := (List.take_append_drop n xs).symm
  have hd : xs.drop n = [xs[n]'(by omega)] := by
    apply List.ext_getElem (by simp [h])
    intro k hk _
    simp only [List.length_drop, h] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  rwa [hd] at h1

private theorem list_drop_cut {α : Type} (xs : List α) (a b : Nat) :
    xs.drop a = (xs.drop a).take b ++ xs.drop (a + b) := by
  have h := (List.take_append_drop b (xs.drop a)).symm
  rwa [List.drop_drop] at h

private theorem execBlk_pc :
    ∀ (steps : List (Nat × XyzzFastOp)) (pc : Nat) (fs : XyzzFastState),
      fs.pc = BitVec.ofNat 32 pc → pc % 2 = 0 →
      steps.all (fun p => isStraightXyzzOp p.2 && (p.1 == 2 || p.1 == 4)) = true →
      (execXyzzBlock0 steps fs).pc = BitVec.ofNat 32 (pc + (steps.map Prod.fst).sum)
  | [], _, _, hpc, _, _ => hpc
  | (sz, fop) :: rest, pc, fs, hpc, hev, hall => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ⟨⟨hstr, hsz⟩, hrest⟩
    have hmask : (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 (pc + sz) := by
      rw [← BitVec.ofNat_add]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases i with
      | zero =>
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero]
        have hm : (pc + sz) % 2 ^ 32 % 2 = 0 := by rcases hsz with rfl | rfl <;> omega
        rw [hm]; rfl
      | succ k =>
        have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
            Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
            (Nat.le_self_pow (Nat.succ_ne_zero k) 2))]
          rfl
        simp [h1]
    have hpc1 : (execXyzzOp 0#30 fop sz fs).pc = BitVec.ofNat 32 (pc + sz) := by
      cases fop <;> (try exact absurd hstr Bool.false_ne_true) <;> exact (by
        change (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = _
        rw [hpc, hmask])
    have hrec := execBlk_pc rest (pc + sz) (execXyzzOp 0#30 fop sz fs) hpc1
      (by rcases hsz with rfl | rfl <;> omega) hrest
    change (execXyzzBlock0 rest (execXyzzOp 0#30 fop sz fs)).pc = _
    rw [hrec, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem exec_bne_pc {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    (execXyzzOp clk (.bne r1 r2 off) sz fs).pc =
      if fs.getR r1 != fs.getR r2 then (fs.pc + off) &&& ~~~1#32
      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := rfl

private theorem bne3_pc {tgt fall : BitVec 32} {i : Nat} (hi : i < 3) :
    (if (BitVec.ofNat 32 (3 - i) + 0xffffffff#32 != 0#32) = true then tgt else fall) =
      if i + 1 = 3 then fall else tgt := by
  rw [show 3 - i = (3 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  by_cases hlast : i + 1 = 3
  · simp [hlast]
  · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]
    simp [hlast]

/-! ## 1. `.Llazy_fold_add_reg` (`0x0174`..`0x01cc`) -/

noncomputable def lazyFoldAddSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x8 .x8 .x15), (2, .sw .x8 .x10 0#32), (4, .sltu .x14 .x8 .x15)
  , (2, .add .x9 .x9 .x14), (2, .sw .x9 .x10 4#32), (4, .sltu .x14 .x9 .x14)
  , (4, .add .x3 .x3 .x14), (4, .sltu .x14 .x3 .x14), (4, .sub .x14 .x15 .x14)
  , (4, .sw .x3 .x10 8#32), (4, .sub .x13 .x4 .x14), (4, .sltu .x14 .x4 .x14)
  , (4, .sw .x13 .x10 12#32), (4, .sub .x13 .x26 .x14), (4, .sltu .x14 .x26 .x14)
  , (4, .sw .x13 .x10 0x10#32), (4, .sub .x13 .x27 .x14), (4, .sltu .x14 .x27 .x14)
  , (2, .sw .x13 .x10 0x14#32), (2, .add .x14 .x14 .x15), (4, .sub .x13 .x11 .x14)
  , (4, .sltu .x14 .x11 .x14), (4, .sw .x13 .x10 0x18#32), (4, .sub .x15 .x15 .x14)
  , (2, .add .x12 .x12 .x15), (2, .sw .x12 .x10 0x1c#32) ]

private theorem lazyFoldAdd_chk : checkXyzzBlock 0x0174 lazyFoldAddSteps = true := by decide +kernel
private theorem lazyFoldAdd_ret_chk :
    checkXyzzStep 0x01cc 4 (.jalr .x0 .x1 0#32) = true := by decide +kernel

/-- Pure algebraic model of `.Llazy_fold_add_reg` on 8 limbs `w0..w7` and carry `k`. -/
noncomputable def lazyFoldAddWords (w0 w1 w2 w3 w4 w5 w6 w7 k : BitVec 32) : List (BitVec 32) :=
  let o0 := w0 + k
  let c0 : BitVec 32 := if o0 < k then 1#32 else 0#32
  let o1 := w1 + c0
  let c1 : BitVec 32 := if o1 < c0 then 1#32 else 0#32
  let o2 := w2 + c1
  let c2 : BitVec 32 := if o2 < c1 then 1#32 else 0#32
  let b3 := k - c2
  let o3 := w3 - b3
  let b4 : BitVec 32 := if w3 < b3 then 1#32 else 0#32
  let o4 := w4 - b4
  let b5 : BitVec 32 := if w4 < b4 then 1#32 else 0#32
  let o5 := w5 - b5
  let b6 : BitVec 32 := if w5 < b5 then 1#32 else 0#32
  let b7in := b6 + k
  let o6 := w6 - b7in
  let b7 : BitVec 32 := if w6 < b7in then 1#32 else 0#32
  let c7in := k - b7
  let o7 := w7 + c7in
  [o0, o1, o2, o3, o4, o5, o6, o7]

/-- Exact radix-`2^32` telescoping theorem for `.Llazy_fold_add_reg`: for ANY `k < 2^31`,
`xyzzWordsVal (lazyFoldAddWords w0..w7 k) = (xyzzWordsVal [w0..w7] + k * p256Delta) % 2^256`. -/
theorem lazyFoldAddWords_val (w0 w1 w2 w3 w4 w5 w6 w7 k : BitVec 32) (hk : k.toNat < 2 ^ 31) :
    xyzzWordsVal (lazyFoldAddWords w0 w1 w2 w3 w4 w5 w6 w7 k) =
      (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + k.toNat * p256Delta) % 2 ^ 256 := by
  unfold lazyFoldAddWords; dsimp only
  obtain ⟨h0, _, hc0z⟩ := bv32_add_step_int w0 k
  generalize w0 + k = o0 at h0 hc0z ⊢
  generalize (if o0 < k then (1#32 : BitVec 32) else 0#32) = c0 at h0 hc0z ⊢
  obtain ⟨h1, _, hc1z⟩ := bv32_add_step_int w1 c0
  generalize w1 + c0 = o1 at h1 hc1z ⊢
  generalize (if o1 < c0 then (1#32 : BitVec 32) else 0#32) = c1 at h1 hc1z ⊢
  obtain ⟨h2, hc2Le1, hc2z⟩ := bv32_add_step_int w2 c1
  generalize w2 + c1 = o2 at h2 hc2Le1 hc2z ⊢
  generalize (if o2 < c1 then (1#32 : BitVec 32) else 0#32) = c2 at h2 hc2Le1 hc2z ⊢
  have hc2LeK : c2.toNat ≤ k.toNat := by
    by_cases hk0 : k.toNat = 0
    · rw [hc2z (hc1z (hc0z (BitVec.eq_of_toNat_eq hk0)))]; simp
    · omega
  have hb3z : ((k - c2).toNat : Int) = (k.toNat : Int) - (c2.toNat : Int) := by
    rw [BitVec.toNat_sub]; have := k.isLt; omega
  generalize k - c2 = b3 at hb3z ⊢
  obtain ⟨h3, _, hb4z⟩ := bv32_sub_step_int w3 b3
  generalize w3 - b3 = o3 at h3 hb4z ⊢
  generalize (if w3 < b3 then (1#32 : BitVec 32) else 0#32) = b4 at h3 hb4z ⊢
  obtain ⟨h4, _, hb5z⟩ := bv32_sub_step_int w4 b4
  generalize w4 - b4 = o4 at h4 hb5z ⊢
  generalize (if w4 < b4 then (1#32 : BitVec 32) else 0#32) = b5 at h4 hb5z ⊢
  obtain ⟨h5, hb6Le1, hb6z⟩ := bv32_sub_step_int w5 b5
  generalize w5 - b5 = o5 at h5 hb6Le1 hb6z ⊢
  generalize (if w5 < b5 then (1#32 : BitVec 32) else 0#32) = b6 at h5 hb6Le1 hb6z ⊢
  have hb7inz : ((b6 + k).toNat : Int) = (b6.toNat : Int) + (k.toNat : Int) := by
    rw [BitVec.toNat_add]; omega
  generalize b6 + k = b7in at hb7inz ⊢
  obtain ⟨h6, hb7Le1, hb7z⟩ := bv32_sub_step_int w6 b7in
  generalize w6 - b7in = o6 at h6 hb7Le1 hb7z ⊢
  generalize (if w6 < b7in then (1#32 : BitVec 32) else 0#32) = b7 at h6 hb7Le1 hb7z ⊢
  have hb7LeK : b7.toNat ≤ k.toNat := by
    by_cases hk0 : k.toNat = 0
    · have hb3Z : b3 = 0#32 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
      have hb6Z : b6 = 0#32 := hb6z (hb5z (hb4z hb3Z))
      have hb7inZ : b7in = 0#32 := BitVec.eq_of_toNat_eq (by
        rw [hb6Z, BitVec.toNat_ofNat] at hb7inz; rw [BitVec.toNat_ofNat]; omega)
      rw [hb7z hb7inZ]; simp
    · omega
  have hc7inz : ((k - b7).toNat : Int) = (k.toNat : Int) - (b7.toNat : Int) := by
    rw [BitVec.toNat_sub]; have := k.isLt; omega
  generalize k - b7 = c7in at hc7inz ⊢
  have h7 := bv32_add_carry w7 c7in
  generalize w7 + c7in = o7 at h7 ⊢
  have hsumZ :
      ((xyzzWordsVal [o0, o1, o2, o3, o4, o5, o6, o7] +
        (if o7 < w7 then 1 else 0) * 2 ^ 256 : Nat) : Int) =
      ((xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + k.toNat * p256Delta : Nat) : Int) := by
    have h7z : (o7.toNat : Int) + ((if o7 < w7 then 1 else 0 : Nat) : Int) * 2 ^ 32 =
        (w7.toNat : Int) + (c7in.toNat : Int) := by exact_mod_cast h7
    have hpdz : (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
      xyzzWordsVal8_int, xyzzWordsVal8_int, hpdz]
    change _ + _ * (2 ^ 256 : Int) = _
    grind
  have hsum :
      xyzzWordsVal [o0, o1, o2, o3, o4, o5, o6, o7] +
        (if o7 < w7 then 1 else 0) * 2 ^ 256 =
      xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + k.toNat * p256Delta := by
    exact_mod_cast hsumZ
  rw [← hsum, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by simpa using xyzzWordsVal_lt [o0, o1, o2, o3, o4, o5, o6, o7])]

/-- Exact PC trace of `.Llazy_fold_add_reg` (`0x0174`..`0x01cc`, `27` steps). -/
noncomputable def lazyFoldAddPcs : List (BitVec 32) :=
  blockPcs 0x0174 lazyFoldAddSteps ++ [0x01cc#32]

/-- Exact classified CT observation trace of `.Llazy_fold_add_reg` (`0x0174`..`0x01cc`). -/
noncomputable def lazyFoldAddObs (dst : BitVec 32) : List XyzzObsStepClass :=
  let noneStep (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let swStep (pc : BitVec 32) (off : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .exact true (dst + off) 4, status := some .stepped }
  [ noneStep 0x0174#32, swStep 0x0176#32 0#32, noneStep 0x0178#32
  , noneStep 0x017c#32, swStep 0x017e#32 4#32, noneStep 0x0180#32
  , noneStep 0x0184#32, noneStep 0x0188#32, noneStep 0x018c#32
  , swStep 0x0190#32 8#32, noneStep 0x0194#32, noneStep 0x0198#32
  , swStep 0x019c#32 12#32, noneStep 0x01a0#32, noneStep 0x01a4#32
  , swStep 0x01a8#32 0x10#32, noneStep 0x01ac#32, noneStep 0x01b0#32
  , swStep 0x01b4#32 0x14#32, noneStep 0x01b6#32, noneStep 0x01b8#32
  , noneStep 0x01bc#32, swStep 0x01c0#32 0x18#32, noneStep 0x01c4#32
  , noneStep 0x01c8#32, swStep 0x01ca#32 0x1c#32, noneStep 0x01cc#32 ]

/-- Exact `.Llazy_fold_add_reg` (`0x0174`..`0x01cc`) contract (`27` steps). -/
theorem xyzz_lazy_fold_add_reg_spec {fs : XyzzFastState} {dst ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0174#32) (hdst : fs.getR .x10 = dst) (hra : fs.getR .x1 = ra)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hret : ValidRetPc ra) (hclks : clks.length = 27) :
    let outWs := lazyFoldAddWords (fs.getR .x8) (fs.getR .x9) (fs.getR .x3) (fs.getR .x4)
      (fs.getR .x26) (fs.getR .x27) (fs.getR .x11) (fs.getR .x12) (fs.getR .x15)
    ∃ fs' : XyzzFastState,
      XyzzRun lazyFoldAddPcs (lazyFoldAddObs dst) fs clks fs' ∧
      fs'.pc = ra ∧
      fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = dst ∧
      FifosEq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs := by
  intro outWs
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x0174#32 at hpc; change r10 = dst at hdst; change r1 = ra at hra
  subst pc0 r10 r1
  have hEx := fun k hk => dst_off_ready hdAl hdLo hdHi (k := k) hk
  have h0 := hEx 0 (by decide); have h1 := hEx 1 (by decide)
  have h2 := hEx 2 (by decide); have h3 := hEx 3 (by decide)
  have h4 := hEx 4 (by decide); have h5 := hEx 5 (by decide)
  have h6 := hEx 6 (by decide); have h7 := hEx 7 (by decide)
  have hblk := xyzzRun_block_anyClks 0x0174 lazyFoldAddSteps (clks.take 26)
    ⟨0x0174#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩ rfl
    (by simp [lazyFoldAddSteps, hclks]) rfl lazyFoldAdd_chk
    ⟨trivial, ⟨h0.1, h0.2.1, h0.2.2.1⟩, trivial, trivial, ⟨h1.1, h1.2.1, h1.2.2.1⟩, trivial,
      trivial, trivial, trivial, ⟨h2.1, h2.2.1, h2.2.2.1⟩, trivial, trivial,
      ⟨h3.1, h3.2.1, h3.2.2.1⟩, trivial, trivial, ⟨h4.1, h4.2.1, h4.2.2.1⟩, trivial, trivial,
      ⟨h5.1, h5.2.1, h5.2.2.1⟩, trivial, trivial, trivial, ⟨h6.1, h6.2.1, h6.2.2.1⟩, trivial,
      trivial, ⟨h7.1, h7.2.1, h7.2.2.1⟩, trivial⟩
  have hfull := hblk.trans (xyzzRun_ret_eq (clk := clks[26]'(by omega))
    (execBlk_pc lazyFoldAddSteps 0x0174 _ rfl (by decide) (by decide))
    rfl hret.1 hret.2.1 hret.2.2 lazyFoldAdd_ret_chk)
  rw [← clks_split_end hclks] at hfull
  refine ⟨_, hfull, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  have e0 : (dst + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4) := by
    simpa using h0.2.2.2
  have e1 : (dst + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 1) := h1.2.2.2
  have e2 : (dst + 8#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 2) := h2.2.2.2
  have e3 : (dst + 12#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 3) := h3.2.2.2
  have e4 : (dst + 0x10#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 4) := h4.2.2.2
  have e5 : (dst + 0x14#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 5) := h5.2.2.2
  have e6 : (dst + 0x18#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 6) := h6.2.2.2
  have e7 : (dst + 0x1c#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 7) := h7.2.2.2
  funext a
  change (if a == (dst + 0x1c#32).extractLsb' 2 10 then _ else
    if a == (dst + 0x18#32).extractLsb' 2 10 then _ else
    if a == (dst + 0x14#32).extractLsb' 2 10 then _ else
    if a == (dst + 0x10#32).extractLsb' 2 10 then _ else
    if a == (dst + 12#32).extractLsb' 2 10 then _ else
    if a == (dst + 8#32).extractLsb' 2 10 then _ else
    if a == (dst + 4#32).extractLsb' 2 10 then _ else
    if a == (dst + 0#32).extractLsb' 2 10 then _ else m0 a) = _
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  rfl

/-! ## 2. `.Llazy_fold_sub_fifo` (`0x045e`..`0x04a0`) -/

noncomputable def lazyFoldSubHeadSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x11 .x0 .x10), (2, .add .x8 .x0 .x15), (2, .addi .x9 .x0 3#32) ]

noncomputable def lazyFoldSubL1Steps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPop .x13 0), (4, .sltu .x14 .x13 .x8), (2, .sub .x13 .x13 .x8)
  , (2, .add .x8 .x0 .x14), (2, .sw .x13 .x11 0#32), (2, .addi .x11 .x11 4#32)
  , (2, .addi .x9 .x9 0xffffffff#32) ]

noncomputable def lazyFoldSubMidSteps : List (Nat × XyzzFastOp) :=
  [ (4, .sub .x8 .x15 .x8), (2, .addi .x9 .x0 3#32) ]

noncomputable def lazyFoldSubL2Steps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPop .x13 0), (2, .add .x13 .x13 .x8), (4, .sltu .x8 .x13 .x8)
  , (2, .sw .x13 .x11 0#32), (2, .addi .x11 .x11 4#32), (2, .addi .x9 .x9 0xffffffff#32) ]

noncomputable def lazyFoldSubTailSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x8 .x8 .x15), (2, .fifoPop .x13 0), (2, .add .x13 .x13 .x8)
  , (4, .sltu .x8 .x13 .x8), (2, .sw .x13 .x11 0#32), (2, .fifoPop .x13 0)
  , (2, .add .x13 .x13 .x8), (2, .sub .x13 .x13 .x15), (2, .sw .x13 .x11 4#32) ]

private theorem lazyFoldSubHead_chk : checkXyzzBlock 0x045e lazyFoldSubHeadSteps = true := by
  decide +kernel
private theorem lazyFoldSubL1_chk : checkXyzzBlock 0x0464 lazyFoldSubL1Steps = true := by
  decide +kernel
private theorem lazyFoldSubL1_bne_chk :
    checkXyzzStep 0x0474 2 (.bne .x9 .x0 0xfffffff0#32) = true := by decide +kernel
private theorem lazyFoldSubMid_chk : checkXyzzBlock 0x0476 lazyFoldSubMidSteps = true := by
  decide +kernel
private theorem lazyFoldSubL2_chk : checkXyzzBlock 0x047c lazyFoldSubL2Steps = true := by
  decide +kernel
private theorem lazyFoldSubL2_bne_chk :
    checkXyzzStep 0x048a 2 (.bne .x9 .x0 0xfffffff2#32) = true := by decide +kernel
private theorem lazyFoldSubTail_chk : checkXyzzBlock 0x048c lazyFoldSubTailSteps = true := by
  decide +kernel
private theorem lazyFoldSub_ret_chk :
    checkXyzzStep 0x04a0 2 (.jalr .x0 .x1 0#32) = true := by decide +kernel

/-- Pure algebraic model of `.Llazy_fold_sub_fifo` on 8 limbs `w0..w7` and borrow `k`. -/
noncomputable def lazyFoldSubWords (w0 w1 w2 w3 w4 w5 w6 w7 k : BitVec 32) : List (BitVec 32) :=
  let b0 : BitVec 32 := if w0 < k then 1#32 else 0#32
  let o0 := w0 - k
  let b1 : BitVec 32 := if w1 < b0 then 1#32 else 0#32
  let o1 := w1 - b0
  let b2 : BitVec 32 := if w2 < b1 then 1#32 else 0#32
  let o2 := w2 - b1
  let c3in := k - b2
  let o3 := w3 + c3in
  let c3 : BitVec 32 := if o3 < c3in then 1#32 else 0#32
  let o4 := w4 + c3
  let c4 : BitVec 32 := if o4 < c3 then 1#32 else 0#32
  let o5 := w5 + c4
  let c5 : BitVec 32 := if o5 < c4 then 1#32 else 0#32
  let c6in := c5 + k
  let o6 := w6 + c6in
  let c6 : BitVec 32 := if o6 < c6in then 1#32 else 0#32
  let o7 := (w7 + c6) - k
  [o0, o1, o2, o3, o4, o5, o6, o7]

/-- Exact radix-`2^32` telescoping theorem for `.Llazy_fold_sub_fifo`: for ANY `k < 2^31`,
`xyzzWordsVal (lazyFoldSubWords w0..w7 k) + k * p256Delta ≡ xyzzWordsVal [w0..w7] [MOD 2^256]`. -/
theorem lazyFoldSubWords_val (w0 w1 w2 w3 w4 w5 w6 w7 k : BitVec 32) (hk : k.toNat < 2 ^ 31) :
    ∃ q : Int,
      (xyzzWordsVal (lazyFoldSubWords w0 w1 w2 w3 w4 w5 w6 w7 k) : Int) +
        (k.toNat : Int) * (p256Delta : Int) =
      (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] : Int) + q * (2 ^ 256 : Int) := by
  unfold lazyFoldSubWords; dsimp only
  obtain ⟨h0, _, hb0z⟩ := bv32_sub_step_int w0 k
  generalize w0 - k = o0 at h0 hb0z ⊢
  generalize (if w0 < k then (1#32 : BitVec 32) else 0#32) = b0 at h0 hb0z ⊢
  obtain ⟨h1, _, hb1z⟩ := bv32_sub_step_int w1 b0
  generalize w1 - b0 = o1 at h1 hb1z ⊢
  generalize (if w1 < b0 then (1#32 : BitVec 32) else 0#32) = b1 at h1 hb1z ⊢
  obtain ⟨h2, hb2Le1, hb2z⟩ := bv32_sub_step_int w2 b1
  generalize w2 - b1 = o2 at h2 hb2Le1 hb2z ⊢
  generalize (if w2 < b1 then (1#32 : BitVec 32) else 0#32) = b2 at h2 hb2Le1 hb2z ⊢
  have hb2LeK : b2.toNat ≤ k.toNat := by
    by_cases hk0 : k.toNat = 0
    · rw [hb2z (hb1z (hb0z (BitVec.eq_of_toNat_eq hk0)))]; simp
    · omega
  have hc3inz : ((k - b2).toNat : Int) = (k.toNat : Int) - (b2.toNat : Int) := by
    rw [BitVec.toNat_sub]; have := k.isLt; omega
  generalize k - b2 = c3in at hc3inz ⊢
  obtain ⟨h3, _, _⟩ := bv32_add_step_int w3 c3in
  generalize w3 + c3in = o3 at h3 ⊢
  generalize (if o3 < c3in then (1#32 : BitVec 32) else 0#32) = c3 at h3 ⊢
  obtain ⟨h4, _, _⟩ := bv32_add_step_int w4 c3
  generalize w4 + c3 = o4 at h4 ⊢
  generalize (if o4 < c3 then (1#32 : BitVec 32) else 0#32) = c4 at h4 ⊢
  obtain ⟨h5, hc5Le1, _⟩ := bv32_add_step_int w5 c4
  generalize w5 + c4 = o5 at h5 hc5Le1 ⊢
  generalize (if o5 < c4 then (1#32 : BitVec 32) else 0#32) = c5 at h5 hc5Le1 ⊢
  have hc6inz : ((c5 + k).toNat : Int) = (c5.toNat : Int) + (k.toNat : Int) := by
    rw [BitVec.toNat_add]; omega
  generalize c5 + k = c6in at hc6inz ⊢
  obtain ⟨h6, _, _⟩ := bv32_add_step_int w6 c6in
  generalize w6 + c6in = o6 at h6 ⊢
  generalize (if o6 < c6in then (1#32 : BitVec 32) else 0#32) = c6 at h6 ⊢
  have h7a := bv32_add_carry w7 c6
  have h7b := bv32_sub_borrow (w7 + c6) k
  generalize w7 + c6 = w7c at h7a h7b ⊢
  generalize w7c - k = o7 at h7b ⊢
  refine ⟨((if w7c < k then 1 else 0 : Nat) : Int) - ((if w7c < w7 then 1 else 0 : Nat) : Int), ?_⟩
  have h7az : (w7c.toNat : Int) + ((if w7c < w7 then 1 else 0 : Nat) : Int) * 2 ^ 32 =
      (w7.toNat : Int) + (c6.toNat : Int) := by exact_mod_cast h7a
  have h7bz : (o7.toNat : Int) + (k.toNat : Int) =
      (w7c.toNat : Int) + ((if w7c < k then 1 else 0 : Nat) : Int) * 2 ^ 32 := by exact_mod_cast h7b
  have hpdz : (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
  rw [xyzzWordsVal8_int, xyzzWordsVal8_int, hpdz]
  grind

/-- Exact PC trace of `.Llazy_fold_sub_fifo` (`0x045e`..`0x04a0`, `60` steps). -/
noncomputable def lazyFoldSubPcs : List (BitVec 32) :=
  blockPcs 0x045e lazyFoldSubHeadSteps ++
  (List.range 3).flatMap (fun _ => blockPcs 0x0464 lazyFoldSubL1Steps ++ [0x0474#32]) ++
  blockPcs 0x0476 lazyFoldSubMidSteps ++
  (List.range 3).flatMap (fun _ => blockPcs 0x047c lazyFoldSubL2Steps ++ [0x048a#32]) ++
  blockPcs 0x048c lazyFoldSubTailSteps ++ [0x04a0#32]

/-- Exact classified CT observation trace of `.Llazy_fold_sub_fifo` (`0x045e`..`0x04a0`). -/
noncomputable def lazyFoldSubObs (dst : BitVec 32) : List XyzzObsStepClass :=
  let noneStep (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let swStep (pc : BitVec 32) (off : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .exact true (dst + off) 4, status := some .stepped }
  [ noneStep 0x045e#32, noneStep 0x0460#32, noneStep 0x0462#32 ] ++
  (List.range 3).flatMap (fun i =>
    [ noneStep 0x0464#32, noneStep 0x0466#32, noneStep 0x046a#32, noneStep 0x046c#32
    , swStep 0x046e#32 (BitVec.ofNat 32 (4 * i)), noneStep 0x0470#32, noneStep 0x0472#32
    , noneStep 0x0474#32 ]) ++
  [ noneStep 0x0476#32, noneStep 0x047a#32 ] ++
  (List.range 3).flatMap (fun i =>
    [ noneStep 0x047c#32, noneStep 0x047e#32, noneStep 0x0480#32
    , swStep 0x0484#32 (BitVec.ofNat 32 (4 * (3 + i))), noneStep 0x0486#32, noneStep 0x0488#32
    , noneStep 0x048a#32 ]) ++
  [ noneStep 0x048c#32, noneStep 0x048e#32, noneStep 0x0490#32, noneStep 0x0492#32
  , swStep 0x0496#32 0x18#32, noneStep 0x0498#32, noneStep 0x049a#32, noneStep 0x049c#32
  , swStep 0x049e#32 0x1c#32, noneStep 0x04a0#32 ]

private theorem lazyFoldSub_l1_iter {fs : XyzzFastState} {dst w b k : BitVec 32}
    {rem : List (BitVec 32)} {i : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0464#32) (hx11 : fs.getR .x11 = dst + BitVec.ofNat 32 (4 * i))
    (hx8 : fs.getR .x8 = b) (hx9 : fs.getR .x9 = BitVec.ofNat 32 (3 - i))
    (hx15 : fs.getR .x15 = k) (hf0 : fs.f0.entries = w :: rem)
    (hi : i < 3) (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat)
    (hdHi : dst.toNat + 32 ≤ 0x1000) (hclks : clks.length = 8) :
    let br : BitVec 32 := if w < b then 1#32 else 0#32
    let o := w - b
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x0464 lazyFoldSubL1Steps ++ [0x0474#32])
        [ { pc := 0x0464#32, memClass := .none, status := some .stepped }
        , { pc := 0x0466#32, memClass := .none, status := some .stepped }
        , { pc := 0x046a#32, memClass := .none, status := some .stepped }
        , { pc := 0x046c#32, memClass := .none, status := some .stepped }
        , { pc := 0x046e#32, memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4,
            status := some .stepped }
        , { pc := 0x0470#32, memClass := .none, status := some .stepped }
        , { pc := 0x0472#32, memClass := .none, status := some .stepped }
        , { pc := 0x0474#32, memClass := .none, status := some .stepped } ]
        fs clks fs' ∧
      fs'.pc = (if i + 1 = 3 then 0x0476#32 else 0x0464#32) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x15 = k ∧
      fs'.getR .x8 = br ∧
      fs'.getR .x9 = BitVec.ofNat 32 (3 - (i + 1)) ∧
      fs'.getR .x11 = dst + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.f0.entries = rem ∧ F123Eq fs' fs ∧
      fs'.mem = (fun a => if a == BitVec.ofNat 10 (dst.toNat / 4 + i) then o else fs.mem a) := by
  have hd := dst_off_add0_ready hdAl hdLo hdHi (by omega : i < 8)
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x0464#32 at hpc; change r11 = dst + BitVec.ofNat 32 (4 * i) at hx11
  change r8 = b at hx8; change r9 = BitVec.ofNat 32 (3 - i) at hx9; change r15 = k at hx15
  change f0e = w :: rem at hf0
  subst pc0 r11 r8 r9 r15 f0e
  let fs0 : XyzzFastState :=
    ⟨0x0464#32, ⟨r1, r2, r3, r4, r5, r6, r7, b, BitVec.ofNat 32 (3 - i), r10,
      dst + BitVec.ofNat 32 (4 * i), r12, r13, r14, k⟩, r26, r27, m0, ⟨w :: rem, f0l⟩, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x0464 lazyFoldSubL1Steps (clks.take 7) fs0 rfl
    (by simp [lazyFoldSubL1Steps, hclks]) rfl lazyFoldSubL1_chk
    ⟨rfl, trivial, trivial, trivial, ⟨hd.1, hd.2.1, hd.2.2.1⟩, trivial, trivial, trivial⟩
  have hpc7 : (execXyzzBlock0 lazyFoldSubL1Steps fs0).pc = 0x0474#32 :=
    execBlk_pc lazyFoldSubL1Steps 0x0464 fs0 rfl (by decide) (by decide)
  have hstep := hblk.trans (xyzzRun_step1 0x0474 2 (.bne .x9 .x0 0xfffffff0#32)
    (clks[7]'(by omega)) _ hpc7 lazyFoldSubL1_bne_chk (fun _ _ _ h => by cases h) trivial)
  rw [← clks_split_end hclks] at hstep
  have hobs : blockObs0 0x0464 lazyFoldSubL1Steps fs0 ++
      [fastOpObs 0x0474#32 (.bne .x9 .x0 0xfffffff0#32) (execXyzzBlock0 lazyFoldSubL1Steps fs0)] =
      [ { pc := 0x0464#32, memClass := .none, status := some .stepped }
      , { pc := 0x0466#32, memClass := .none, status := some .stepped }
      , { pc := 0x046a#32, memClass := .none, status := some .stepped }
      , { pc := 0x046c#32, memClass := .none, status := some .stepped }
      , { pc := 0x046e#32, memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4,
          status := some .stepped }
      , { pc := 0x0470#32, memClass := .none, status := some .stepped }
      , { pc := 0x0472#32, memClass := .none, status := some .stepped }
      , { pc := 0x0474#32, memClass := .none, status := some .stepped } ] := by
    change [_, _, _, _, XyzzObsStepClass.mk 0x046e#32
      (.exact true (dst + BitVec.ofNat 32 (4 * i) + 0#32) 4) _, _, _, _] = _
    rw [BitVec.add_zero]
    rfl
  rw [hobs] at hstep
  refine ⟨_, hstep, ?_, (rfl : r1 = r1), (rfl : r2 = r2), (rfl : r10 = r10), rfl,
    ?_, ?_, ?_, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  · rw [exec_bne_pc, hpc7, show (0x0474#32 + 0xfffffff0#32) &&& ~~~1#32 = 0x0464#32 by decide,
      show (0x0474#32 + 2#32) &&& ~~~1#32 = 0x0476#32 by decide]
    exact bne3_pc hi
  · change 0#32 + (if w < b then 1#32 else 0#32) = _
    exact BitVec.zero_add _
  · change BitVec.ofNat 32 (3 - i) + 0xffffffff#32 = _
    rw [show 3 - i = (3 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  · change dst + BitVec.ofNat 32 (4 * i) + 4#32 = _
    exact bv32_add4_ofNat dst i
  · funext a
    change (if a == (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 then _ else _) = _
    rw [hd.2.2.2]
    rfl

private theorem lazyFoldSub_l2_iter {fs : XyzzFastState} {dst w c k : BitVec 32}
    {rem : List (BitVec 32)} {i : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x047c#32) (hx11 : fs.getR .x11 = dst + BitVec.ofNat 32 (4 * (3 + i)))
    (hx8 : fs.getR .x8 = c) (hx9 : fs.getR .x9 = BitVec.ofNat 32 (3 - i))
    (hx15 : fs.getR .x15 = k) (hf0 : fs.f0.entries = w :: rem)
    (hi : i < 3) (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat)
    (hdHi : dst.toNat + 32 ≤ 0x1000) (hclks : clks.length = 7) :
    let o := w + c
    let c' : BitVec 32 := if o < c then 1#32 else 0#32
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x047c lazyFoldSubL2Steps ++ [0x048a#32])
        [ { pc := 0x047c#32, memClass := .none, status := some .stepped }
        , { pc := 0x047e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0480#32, memClass := .none, status := some .stepped }
        , { pc := 0x0484#32, memClass := .exact true (dst + BitVec.ofNat 32 (4 * (3 + i))) 4,
            status := some .stepped }
        , { pc := 0x0486#32, memClass := .none, status := some .stepped }
        , { pc := 0x0488#32, memClass := .none, status := some .stepped }
        , { pc := 0x048a#32, memClass := .none, status := some .stepped } ]
        fs clks fs' ∧
      fs'.pc = (if i + 1 = 3 then 0x048c#32 else 0x047c#32) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x15 = k ∧
      fs'.getR .x8 = c' ∧
      fs'.getR .x9 = BitVec.ofNat 32 (3 - (i + 1)) ∧
      fs'.getR .x11 = dst + BitVec.ofNat 32 (4 * (3 + (i + 1))) ∧
      fs'.f0.entries = rem ∧ F123Eq fs' fs ∧
      fs'.mem = (fun a => if a == BitVec.ofNat 10 (dst.toNat / 4 + (3 +
        i)) then o else fs.mem a) := by
  have hd := dst_off_add0_ready hdAl hdLo hdHi (by omega : 3 + i < 8)
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x047c#32 at hpc; change r11 = dst + BitVec.ofNat 32 (4 * (3 + i)) at hx11
  change r8 = c at hx8; change r9 = BitVec.ofNat 32 (3 - i) at hx9; change r15 = k at hx15
  change f0e = w :: rem at hf0
  subst pc0 r11 r8 r9 r15 f0e
  let fs0 : XyzzFastState :=
    ⟨0x047c#32, ⟨r1, r2, r3, r4, r5, r6, r7, c, BitVec.ofNat 32 (3 - i), r10,
      dst + BitVec.ofNat 32 (4 * (3 + i)), r12, r13, r14, k⟩, r26, r27, m0, ⟨w :: rem, f0l⟩,
      f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x047c lazyFoldSubL2Steps (clks.take 6) fs0 rfl
    (by simp [lazyFoldSubL2Steps, hclks]) rfl lazyFoldSubL2_chk
    ⟨rfl, trivial, trivial, ⟨hd.1, hd.2.1, hd.2.2.1⟩, trivial, trivial, trivial⟩
  have hpc6 : (execXyzzBlock0 lazyFoldSubL2Steps fs0).pc = 0x048a#32 :=
    execBlk_pc lazyFoldSubL2Steps 0x047c fs0 rfl (by decide) (by decide)
  have hstep := hblk.trans (xyzzRun_step1 0x048a 2 (.bne .x9 .x0 0xfffffff2#32)
    (clks[6]'(by omega)) _ hpc6 lazyFoldSubL2_bne_chk (fun _ _ _ h => by cases h) trivial)
  rw [← clks_split_end hclks] at hstep
  have hobs : blockObs0 0x047c lazyFoldSubL2Steps fs0 ++
      [fastOpObs 0x048a#32 (.bne .x9 .x0 0xfffffff2#32) (execXyzzBlock0 lazyFoldSubL2Steps fs0)] =
      [ { pc := 0x047c#32, memClass := .none, status := some .stepped }
      , { pc := 0x047e#32, memClass := .none, status := some .stepped }
      , { pc := 0x0480#32, memClass := .none, status := some .stepped }
      , { pc := 0x0484#32, memClass := .exact true (dst + BitVec.ofNat 32 (4 * (3 + i))) 4,
          status := some .stepped }
      , { pc := 0x0486#32, memClass := .none, status := some .stepped }
      , { pc := 0x0488#32, memClass := .none, status := some .stepped }
      , { pc := 0x048a#32, memClass := .none, status := some .stepped } ] := by
    change [_, _, _, XyzzObsStepClass.mk 0x0484#32
      (.exact true (dst + BitVec.ofNat 32 (4 * (3 + i)) + 0#32) 4) _, _, _, _] = _
    rw [BitVec.add_zero]
    rfl
  rw [hobs] at hstep
  refine ⟨_, hstep, ?_, (rfl : r1 = r1), (rfl : r2 = r2), (rfl : r10 = r10), rfl, rfl,
    ?_, ?_, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  · rw [exec_bne_pc, hpc6, show (0x048a#32 + 0xfffffff2#32) &&& ~~~1#32 = 0x047c#32 by decide,
      show (0x048a#32 + 2#32) &&& ~~~1#32 = 0x048c#32 by decide]
    exact bne3_pc hi
  · change BitVec.ofNat 32 (3 - i) + 0xffffffff#32 = _
    rw [show 3 - i = (3 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  · change dst + BitVec.ofNat 32 (4 * (3 + i)) + 4#32 = _
    rw [show 3 + (i + 1) = (3 + i) + 1 by omega]
    exact bv32_add4_ofNat dst (3 + i)
  · funext a
    change (if a == (dst + BitVec.ofNat 32 (4 * (3 + i)) + 0#32).extractLsb' 2 10 then _ else _) = _
    rw [hd.2.2.2]
    rfl

/-- Exact `.Llazy_fold_sub_fifo` (`0x045e`..`0x04a0`) contract (`60` steps). -/
theorem xyzz_lazy_fold_sub_fifo_spec
    {fs : XyzzFastState} {dst ra w0 w1 w2 w3 w4 w5 w6 w7 k : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x045e#32) (hdst : fs.getR .x10 = dst) (hk : fs.getR .x15 = k)
    (hra : fs.getR .x1 = ra)
    (hf0 : fs.f0.entries = [w0, w1, w2, w3, w4, w5, w6, w7])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hret : ValidRetPc ra) (hclks : clks.length = 60) :
    let outWs := lazyFoldSubWords w0 w1 w2 w3 w4 w5 w6 w7 k
    ∃ fs' : XyzzFastState,
      XyzzRun lazyFoldSubPcs (lazyFoldSubObs dst) fs clks fs' ∧
      fs'.pc = ra ∧
      fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs := by
  intro outWs
  let cH := clks.take 3
  let c10 := (clks.drop 3).take 8; let c11 := (clks.drop 11).take 8
  let c12 := (clks.drop 19).take 8; let cM := (clks.drop 27).take 2
  let c20 := (clks.drop 29).take 7; let c21 := (clks.drop 36).take 7
  let c22 := (clks.drop 43).take 7; let cT := (clks.drop 50).take 9
  let cR := clks[59]'(by omega)
  have hSplit : clks = cH ++ c10 ++ c11 ++ c12 ++ cM ++ c20 ++ c21 ++ c22 ++ cT ++ [cR] := by
    have h59 : clks.drop 59 = [cR] := by
      have h := (List.take_append_drop 59 clks).trans (clks_split_end (n := 59) hclks)
      exact List.append_cancel_left h
    calc clks = cH ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = _ := by
        rw [list_drop_cut clks 3 8, list_drop_cut clks 11 8, list_drop_cut clks 19 8,
          list_drop_cut clks 27 2, list_drop_cut clks 29 7, list_drop_cut clks 36 7,
          list_drop_cut clks 43 7, list_drop_cut clks 50 9, h59]
        simp only [List.append_assoc, cH, c10, c11, c12, cM, c20, c21, c22, cT]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  change pc0 = 0x045e#32 at hpc; change r10 = dst at hdst; change r15 = k at hk
  change r1 = ra at hra; change f0e = [w0, w1, w2, w3, w4, w5, w6, w7] at hf0
  subst pc0 r10 r15 r1 f0e
  let fs0 : XyzzFastState :=
    ⟨0x045e#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, r11, r12, r13, r14, k⟩,
      r26, r27, m0, ⟨[w0, w1, w2, w3, w4, w5, w6, w7], f0l⟩, f1, f2, f3⟩
  have hH := xyzzRun_block_anyClks 0x045e lazyFoldSubHeadSteps cH fs0 rfl
    (by simp [cH, lazyFoldSubHeadSteps, hclks]) rfl lazyFoldSubHead_chk
    ⟨trivial, trivial, trivial, trivial⟩
  let fsH := execXyzzBlock0 lazyFoldSubHeadSteps fs0
  obtain ⟨fs1, h10, h1pc, h1r1, h1r2, h1r10, h1r15, h1r8, h1r9, h1r11, h1f0, h1f123, h1m⟩ :=
    lazyFoldSub_l1_iter (fs := fsH) (i := 0) (clks := c10)
      (execBlk_pc lazyFoldSubHeadSteps 0x045e _ rfl (by decide) (by decide))
      (by change 0#32 + dst = dst + 0#32; rw [BitVec.zero_add, BitVec.add_zero])
      (BitVec.zero_add k) rfl rfl rfl (by decide) hdAl hdLo hdHi (by simp [c10, hclks])
  obtain ⟨fs2, h11, h2pc, h2r1, h2r2, h2r10, h2r15, h2r8, h2r9, h2r11, h2f0, h2f123, h2m⟩ :=
    lazyFoldSub_l1_iter (i := 1) (clks := c11) (by simpa using h1pc) h1r11 h1r8 h1r9 h1r15 h1f0
      (by decide) hdAl hdLo hdHi (by simp [c11, hclks])
  obtain ⟨fs3, h12, h3pc, h3r1, h3r2, h3r10, h3r15, h3r8, _, h3r11, h3f0, h3f123, h3m⟩ :=
    lazyFoldSub_l1_iter (i := 2) (clks := c12) (by simpa using h2pc) h2r11 h2r8 h2r9 h2r15 h2f0
      (by decide) hdAl hdLo hdHi (by simp [c12, hclks])
  rcases fs3 with ⟨pc3, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    p26, p27, mp, pf0, pf1, pf2, pf3⟩
  have hpc3 : pc3 = 0x0476#32 := by simpa using h3pc
  change p11 = _ at h3r11; change p15 = k at h3r15
  subst pc3 p11 p15
  let fs3' : XyzzFastState :=
    ⟨0x0476#32, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, dst + BitVec.ofNat 32 (4 * (2 + 1)),
      p12, p13, p14, k⟩, p26, p27, mp, pf0, pf1, pf2, pf3⟩
  have hM := xyzzRun_block_anyClks 0x0476 lazyFoldSubMidSteps cM fs3' rfl
    (by simp [cM, lazyFoldSubMidSteps, hclks]) rfl lazyFoldSubMid_chk ⟨trivial, trivial, trivial⟩
  let fsM := execXyzzBlock0 lazyFoldSubMidSteps fs3'
  have hMr8 : fsM.getR .x8 =
      k - (if w2 < if w1 < if w0 < k then 1#32 else 0#32 then 1#32 else 0#32 then 1#32 else 0#32) :=
        by
    change k - p8 = _
    exact congrArg (k - ·) h3r8
  obtain ⟨fs4, h20, h4pc, h4r1, h4r2, h4r10, h4r15, h4r8, h4r9, h4r11, h4f0, h4f123, h4m⟩ :=
    lazyFoldSub_l2_iter (fs := fsM) (i := 0) (clks := c20)
      (execBlk_pc lazyFoldSubMidSteps 0x0476 _ rfl (by decide) (by decide))
      rfl hMr8 rfl rfl h3f0 (by decide) hdAl hdLo hdHi (by simp [c20, hclks])
  obtain ⟨fs5, h21, h5pc, h5r1, h5r2, h5r10, h5r15, h5r8, h5r9, h5r11, h5f0, h5f123, h5m⟩ :=
    lazyFoldSub_l2_iter (i := 1) (clks := c21) (by simpa using h4pc) h4r11 h4r8 h4r9 h4r15 h4f0
      (by decide) hdAl hdLo hdHi (by simp [c21, hclks])
  obtain ⟨fs6, h22, h6pc, h6r1, h6r2, h6r10, h6r15, h6r8, _, h6r11, h6f0, h6f123, h6m⟩ :=
    lazyFoldSub_l2_iter (i := 2) (clks := c22) (by simpa using h5pc) h5r11 h5r8 h5r9 h5r15 h5f0
      (by decide) hdAl hdLo hdHi (by simp [c22, hclks])
  have hd6 := dst_off_ready hdAl hdLo hdHi (k := 6) (by decide)
  have hd7 := dst_off_ready hdAl hdLo hdHi (k := 7) (by decide)
  have hadd60 : dst + 24#32 + 0#32 = dst + 24#32 := BitVec.add_zero _
  have hadd64 : dst + 24#32 + 4#32 = dst + 28#32 := by rw [BitVec.add_assoc]; rfl
  rcases fs6 with ⟨pc6, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq, ⟨qf0, qfl⟩, qf1, qf2, qf3⟩
  have hpc6 : pc6 = 0x048c#32 := by simpa using h6pc
  change q11 = dst + 24#32 at h6r11; change q15 = k at h6r15; change qf0 = [w6, w7] at h6f0
  subst pc6 q11 q15 qf0
  let fs6' : XyzzFastState :=
    ⟨0x048c#32, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, dst + 24#32, q12, q13, q14, k⟩,
      q26, q27, mq, ⟨[w6, w7], qfl⟩, qf1, qf2, qf3⟩
  have hT := xyzzRun_block_anyClks 0x048c lazyFoldSubTailSteps cT fs6' rfl
    (by simp [cT, lazyFoldSubTailSteps, hclks]) rfl lazyFoldSubTail_chk
    ⟨trivial, rfl, trivial, trivial,
      by change 0x0edc ≤ (dst + 24#32 + 0#32).toNat ∧ (dst + 24#32 + 0#32).toNat < 0x1000 ∧
          (dst + 24#32 + 0#32).extractLsb' 0 2 = 0#2
         rw [hadd60]; exact ⟨hd6.1, hd6.2.1, hd6.2.2.1⟩,
      rfl, trivial, trivial,
      by change 0x0edc ≤ (dst + 24#32 + 4#32).toNat ∧ (dst + 24#32 + 4#32).toNat < 0x1000 ∧
          (dst + 24#32 + 4#32).extractLsb' 0 2 = 0#2
         rw [hadd64]; exact ⟨hd7.1, hd7.2.1, hd7.2.2.1⟩,
      trivial⟩
  have h6r1' : q1 = ra := h6r1.trans (h5r1.trans (h4r1.trans (h3r1.trans (h2r1.trans h1r1))))
  have h6r2' : q2 = r2 := h6r2.trans (h5r2.trans (h4r2.trans (h3r2.trans (h2r2.trans h1r2))))
  have h6r10' : q10 = dst :=
    h6r10.trans (h5r10.trans (h4r10.trans (h3r10.trans (h2r10.trans h1r10))))
  have h6f123' : F123Eq fs6' fs0 :=
    ⟨h6f123.1.trans (h5f123.1.trans (h4f123.1.trans (h3f123.1.trans (h2f123.1.trans h1f123.1)))),
     h6f123.2.1.trans (h5f123.2.1.trans (h4f123.2.1.trans (h3f123.2.1.trans (h2f123.2.1.trans
       h1f123.2.1)))),
     h6f123.2.2.trans (h5f123.2.2.trans (h4f123.2.2.trans (h3f123.2.2.trans (h2f123.2.2.trans
       h1f123.2.2))))⟩
  have hTpc : (execXyzzBlock0 lazyFoldSubTailSteps fs6').pc = 0x04a0#32 :=
    execBlk_pc lazyFoldSubTailSteps 0x048c fs6' rfl (by decide) (by decide)
  have hR := xyzzRun_ret_eq (fs := execXyzzBlock0 lazyFoldSubTailSteps fs6') (clk := cR)
    hTpc h6r1' hret.1 hret.2.1 hret.2.2 lazyFoldSub_ret_chk
  have hfull := (((((((((hH.trans h10).trans h11).trans h12).trans hM).trans h20).trans h21).trans
    h22).trans hT).trans hR)
  rw [← hSplit] at hfull
  refine ⟨{ execXyzzBlock0 lazyFoldSubTailSteps fs6' with pc := ra },
    ?_, rfl, h6r1', h6r2', h6r10', rfl, h6f123', ?_⟩
  · have hobsT : blockObs0 0x048c lazyFoldSubTailSteps fs6' =
        [ { pc := 0x048c#32, memClass := .none, status := some .stepped }
        , { pc := 0x048e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0490#32, memClass := .none, status := some .stepped }
        , { pc := 0x0492#32, memClass := .none, status := some .stepped }
        , { pc := 0x0496#32, memClass := .exact true (dst + 0x18#32) 4, status := some .stepped }
        , { pc := 0x0498#32, memClass := .none, status := some .stepped }
        , { pc := 0x049a#32, memClass := .none, status := some .stepped }
        , { pc := 0x049c#32, memClass := .none, status := some .stepped }
        , { pc := 0x049e#32, memClass := .exact true (dst + 0x1c#32) 4,
            status := some .stepped } ] := by
      change [_, _, _, _,
        XyzzObsStepClass.mk 0x0496#32 (.exact true (dst + 24#32 + 0#32) 4) _,
        _, _, _,
        XyzzObsStepClass.mk 0x049e#32 (.exact true (dst + 24#32 + 4#32) 4) _] = _
      rw [hadd60, hadd64]
      rfl
    have hobsH : blockObs0 0x045e lazyFoldSubHeadSteps fs0 =
        [ { pc := 0x045e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0460#32, memClass := .none, status := some .stepped }
        , { pc := 0x0462#32, memClass := .none, status := some .stepped } ] := rfl
    have hobsM : blockObs0 0x0476 lazyFoldSubMidSteps fs3' =
        [ { pc := 0x0476#32, memClass := .none, status := some .stepped }
        , { pc := 0x047a#32, memClass := .none, status := some .stepped } ] := rfl
    rw [hobsH, hobsM, hobsT] at hfull
    simpa [lazyFoldSubPcs, lazyFoldSubObs, blockPcs, List.range_succ, List.range_zero] using hfull
  · have hfs6m : mq = memWriteWords m0 (dst.toNat / 4) (outWs.take 6) := by
      funext a
      change fs6'.mem a = _
      rw [h6m, h5m, h4m]
      change (if a == BitVec.ofNat 10 (dst.toNat / 4 + 5) then _ else
        if a == BitVec.ofNat 10 (dst.toNat / 4 + 4) then _ else
        if a == BitVec.ofNat 10 (dst.toNat / 4 + 3) then _ else fs3'.mem a) = _
      have hm3 : fs3'.mem = _ := h3m
      rw [hm3, h2m, h1m]
      simp only [outWs, lazyFoldSubWords, List.take_succ_cons, List.take_zero, memWriteWords,
        Nat.add_zero, Nat.add_assoc]
      rfl
    change q8 = _ at h6r8
    funext a
    change (if a == (dst + 24#32 + 4#32).extractLsb' 2 10 then
        w7 + (if w6 + (q8 + k) < q8 + k then 1#32 else 0#32) - k
      else if a == (dst + 24#32 + 0#32).extractLsb' 2 10 then
        w6 + (q8 + k)
      else mq a) = _
    rw [hadd60, hadd64, hd6.2.2.2, hd7.2.2.2, hfs6m, h6r8]
    rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
