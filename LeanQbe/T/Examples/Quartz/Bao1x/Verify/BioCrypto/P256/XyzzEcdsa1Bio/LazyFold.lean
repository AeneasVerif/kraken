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

private theorem bv32_add_step (a b : BitVec 32) :
    (a + b).toNat + (if a + b < b then (1#32 : BitVec 32) else 0#32).toNat * 2 ^ 32 =
      a.toNat + b.toNat ∧
    (if a + b < b then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 ∧
    (b = 0#32 → (if a + b < b then (1#32 : BitVec 32) else 0#32) = 0#32) := by
  have h := bv32_add_carry b a
  rw [BitVec.add_comm] at h
  have hc : (if a + b < b then (1#32 : BitVec 32) else 0#32).toNat = if a + b < b then 1 else 0 :=
    by
    split <;> rfl
  refine ⟨by rw [hc]; omega, by rw [hc]; split <;> omega, ?_⟩
  intro hb; subst hb; simp

private theorem bv32_sub_step (a b : BitVec 32) :
    (a - b).toNat + b.toNat =
      a.toNat + (if a < b then (1#32 : BitVec 32) else 0#32).toNat * 2 ^ 32 ∧
    (if a < b then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 ∧
    (b = 0#32 → (if a < b then (1#32 : BitVec 32) else 0#32) = 0#32) := by
  have h := bv32_sub_borrow a b
  have hb : (if a < b then (1#32 : BitVec 32) else 0#32).toNat = if a < b then 1 else 0 := by
    split <;> rfl
  refine ⟨by rw [hb]; omega, by rw [hb]; split <;> omega, ?_⟩
  intro hb0; subst hb0; simp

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
  unfold lazyFoldAddWords
  dsimp only
  obtain ⟨h0, _, hc0z⟩ := bv32_add_step w0 k
  generalize ho0 : w0 + k = o0 at h0 hc0z ⊢
  generalize hc0 : (if o0 < k then (1#32 : BitVec 32) else 0#32) = c0 at h0 hc0z ⊢
  obtain ⟨h1, _, hc1z⟩ := bv32_add_step w1 c0
  generalize ho1 : w1 + c0 = o1 at h1 hc1z ⊢
  generalize hc1 : (if o1 < c0 then (1#32 : BitVec 32) else 0#32) = c1 at h1 hc1z ⊢
  obtain ⟨h2, hc2Le1, hc2z⟩ := bv32_add_step w2 c1
  generalize ho2 : w2 + c1 = o2 at h2 hc2Le1 hc2z ⊢
  generalize hc2 : (if o2 < c1 then (1#32 : BitVec 32) else 0#32) = c2 at h2 hc2Le1 hc2z ⊢
  have hc2LeK : c2.toNat ≤ k.toNat := by
    by_cases hk0 : k.toNat = 0
    · have hkZ : k = 0#32 := BitVec.eq_of_toNat_eq hk0
      rw [hc2z (hc1z (hc0z hkZ))]; simp
    · omega
  have hb3Eq : (k - c2).toNat = k.toNat - c2.toNat := by
    rw [BitVec.toNat_sub]; have := k.isLt; omega
  generalize hb3 : k - c2 = b3 at hb3Eq ⊢
  obtain ⟨h3, _, hb4z⟩ := bv32_sub_step w3 b3
  generalize ho3 : w3 - b3 = o3 at h3 hb4z ⊢
  generalize hb4 : (if w3 < b3 then (1#32 : BitVec 32) else 0#32) = b4 at h3 hb4z ⊢
  obtain ⟨h4, _, hb5z⟩ := bv32_sub_step w4 b4
  generalize ho4 : w4 - b4 = o4 at h4 hb5z ⊢
  generalize hb5 : (if w4 < b4 then (1#32 : BitVec 32) else 0#32) = b5 at h4 hb5z ⊢
  obtain ⟨h5, hb6Le1, hb6z⟩ := bv32_sub_step w5 b5
  generalize ho5 : w5 - b5 = o5 at h5 hb6Le1 hb6z ⊢
  generalize hb6 : (if w5 < b5 then (1#32 : BitVec 32) else 0#32) = b6 at h5 hb6Le1 hb6z ⊢
  have hb7inEq : (b6 + k).toNat = b6.toNat + k.toNat := by
    rw [BitVec.toNat_add]; omega
  generalize hb7in : b6 + k = b7in at hb7inEq ⊢
  obtain ⟨h6, hb7Le1, hb7z⟩ := bv32_sub_step w6 b7in
  generalize ho6 : w6 - b7in = o6 at h6 hb7Le1 hb7z ⊢
  generalize hb7 : (if w6 < b7in then (1#32 : BitVec 32) else 0#32) = b7 at h6 hb7Le1 hb7z ⊢
  have hb7LeK : b7.toNat ≤ k.toNat := by
    by_cases hk0 : k.toNat = 0
    · have hkZ : k = 0#32 := BitVec.eq_of_toNat_eq hk0
      have hb3Z : b3 = 0#32 := BitVec.eq_of_toNat_eq (by simp [hb3Eq, hk0])
      have hb6Z : b6 = 0#32 := hb6z (hb5z (hb4z hb3Z))
      have hb7inZ : b7in = 0#32 := BitVec.eq_of_toNat_eq (by rw [hb7inEq, hb6Z]; simp [hk0])
      rw [hb7z hb7inZ]; simp
    · omega
  have hc7inEq : (k - b7).toNat = k.toNat - b7.toNat := by
    rw [BitVec.toNat_sub]; have := k.isLt; omega
  generalize hc7in : k - b7 = c7in at hc7inEq ⊢
  have h7 := bv32_add_carry w7 c7in
  generalize ho7 : w7 + c7in = o7 at h7 ⊢
  have hoLt : xyzzWordsVal [o0, o1, o2, o3, o4, o5, o6, o7] < 2 ^ 256 := by
    simpa using xyzzWordsVal_lt [o0, o1, o2, o3, o4, o5, o6, o7]
  have hsumZ :
      ((xyzzWordsVal [o0, o1, o2, o3, o4, o5, o6, o7] +
        (if o7 < w7 then 1 else 0) * 2 ^ 256 : Nat) : Int) =
      ((xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + k.toNat * p256Delta : Nat) : Int) := by
    have h0z : (o0.toNat : Int) + (c0.toNat : Int) * 2 ^ 32 = (w0.toNat : Int) + (k.toNat : Int) :=
      by
      exact_mod_cast h0
    have h1z : (o1.toNat : Int) + (c1.toNat : Int) * 2 ^ 32 = (w1.toNat : Int) +
      (c0.toNat : Int) := by
      exact_mod_cast h1
    have h2z : (o2.toNat : Int) + (c2.toNat : Int) * 2 ^ 32 = (w2.toNat : Int) +
      (c1.toNat : Int) := by
      exact_mod_cast h2
    have hb3z : (b3.toNat : Int) = (k.toNat : Int) - (c2.toNat : Int) := by omega
    have h3z : (o3.toNat : Int) + (b3.toNat : Int) = (w3.toNat : Int) + (b4.toNat : Int) *
      2 ^ 32 := by
      exact_mod_cast h3
    have h4z : (o4.toNat : Int) + (b4.toNat : Int) = (w4.toNat : Int) + (b5.toNat : Int) *
      2 ^ 32 := by
      exact_mod_cast h4
    have h5z : (o5.toNat : Int) + (b5.toNat : Int) = (w5.toNat : Int) + (b6.toNat : Int) *
      2 ^ 32 := by
      exact_mod_cast h5
    have hb7inz : (b7in.toNat : Int) = (b6.toNat : Int) + (k.toNat : Int) := by
      exact_mod_cast hb7inEq
    have h6z : (o6.toNat : Int) + (b7in.toNat : Int) = (w6.toNat : Int) + (b7.toNat : Int) *
      2 ^ 32 := by
      exact_mod_cast h6
    have hc7inz : (c7in.toNat : Int) = (k.toNat : Int) - (b7.toNat : Int) := by omega
    have h7z : (o7.toNat : Int) + (if o7 < w7 then (1 : Int) else 0) * 2 ^ 32 =
        (w7.toNat : Int) + (c7in.toNat : Int) := by
      have h7i : (o7.toNat : Int) + ((if o7 < w7 then 1 else 0 : Nat) : Int) * 2 ^ 32 =
          (w7.toNat : Int) + (c7in.toNat : Int) := by exact_mod_cast h7
      by_cases hlt : o7 < w7 <;> simpa [hlt] using h7i
    have hpdz : (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
    have hite : ((if o7 < w7 then 1 else 0 : Nat) : Int) = if o7 < w7 then 1 else 0 := by
      split <;> rfl
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
      xyzzWordsVal8_int, xyzzWordsVal8_int, hite, hpdz]
    change _ + _ * (2 ^ 256 : Int) = _
    grind
  have hsum :
      xyzzWordsVal [o0, o1, o2, o3, o4, o5, o6, o7] +
        (if o7 < w7 then 1 else 0) * 2 ^ 256 =
      xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + k.toNat * p256Delta := by
    exact_mod_cast hsumZ
  rw [← hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoLt]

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
  let c26 := clks.take 26
  let cRet := clks[26]'(by omega)
  have hclksSplit : clks = c26 ++ [cRet] := by
    have h := (List.take_append_drop 26 clks).symm
    have hd : clks.drop 26 = [cRet] := by
      apply List.ext_getElem (by simp [hclks])
      intro k hk _
      simp only [List.length_drop, hclks] at hk
      have hk0 : k = 0 := by omega
      subst hk0; simp [cRet]
    rwa [hd] at h
  have hEx : ∀ k < 8,
      0x0edc ≤ (dst + BitVec.ofNat 32 (4 * k)).toNat ∧
      (dst + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 ∧
      (dst + BitVec.ofNat 32 (4 * k)).extractLsb' 0 2 = 0#2 ∧
      (dst + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + k) := by
    intro k hk
    have h := bv32_aligned_extract hdAl (off := 4 * k) (by omega) (by omega)
    have hloK : 0x0edc ≤ (dst + BitVec.ofNat 32 (4 * k)).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    have h4k : 4 * k / 4 = k := by omega
    exact ⟨hloK, h.1, h.2.1, by rw [h.2.2, h4k]⟩
  have hblk := xyzzRun_block_anyClks 0x0174 lazyFoldAddSteps c26 fs hpc
    (by simp [c26, lazyFoldAddSteps, hclks]) rfl lazyFoldAdd_chk (by
      rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, m0, f0, f1, f2, f3⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst
      subst r10
      have h0 := hEx 0 (by decide); have h1 := hEx 1 (by decide)
      have h2 := hEx 2 (by decide); have h3 := hEx 3 (by decide)
      have h4 := hEx 4 (by decide); have h5 := hEx 5 (by decide)
      have h6 := hEx 6 (by decide); have h7 := hEx 7 (by decide)
      simp only [blockReady0, blockReady, lazyFoldAddSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set]
      exact ⟨trivial, ⟨h0.1, h0.2.1, h0.2.2.1⟩, trivial,
        trivial, ⟨h1.1, h1.2.1, h1.2.2.1⟩, trivial,
        trivial, trivial, trivial,
        ⟨h2.1, h2.2.1, h2.2.2.1⟩, trivial, trivial,
        ⟨h3.1, h3.2.1, h3.2.2.1⟩, trivial, trivial,
        ⟨h4.1, h4.2.1, h4.2.2.1⟩, trivial, trivial,
        ⟨h5.1, h5.2.1, h5.2.2.1⟩, trivial, trivial,
        trivial, ⟨h6.1, h6.2.1, h6.2.2.1⟩, trivial,
        trivial, ⟨h7.1, h7.2.1, h7.2.2.1⟩, trivial⟩)
  let fs1 := execXyzzBlock0 lazyFoldAddSteps fs
  have hpc1 : fs1.pc = 0x01cc#32 := by
    simp [fs1, execXyzzBlock0, execXyzzBlock, lazyFoldAddSteps, execXyzzOp, hpc]
  have hra1 : fs1.getR .x1 = ra := by
    rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
    simpa [fs1, execXyzzBlock0, execXyzzBlock, lazyFoldAddSteps, execXyzzOp,
      XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem, SReg.toReg,
      BioRegs.get, BioRegs.set] using hra
  have hretStep := xyzzRun_ret_eq (clk := cRet) hpc1 hra1 hret.1 hret.2.1 hret.2.2
    lazyFoldAdd_ret_chk
  have hfull := hblk.trans hretStep
  rw [← hclksSplit] at hfull
  have hobsEq : blockObs0 0x0174 lazyFoldAddSteps fs ++
      [{ pc := 0x01cc#32, memClass := .none, status := some .stepped }] = lazyFoldAddObs dst := by
    rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst
    subst r10
    rfl
  rw [hobsEq] at hfull
  refine ⟨{ fs1 with pc := ra }, hfull, rfl, hra1, ?_, ?_, ?_, ?_⟩
  · rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩; rfl
  · rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simpa [fs1, execXyzzBlock0, execXyzzBlock, lazyFoldAddSteps, execXyzzOp,
      XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem, SReg.toReg,
      BioRegs.get, BioRegs.set] using hdst
  · rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst
    subst r10
    have h0 : (dst + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4) := by
      simpa using (hEx 0 (by decide)).2.2.2
    have h1 : (dst + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 1) :=
      (hEx 1 (by decide)).2.2.2
    have h2 : (dst + 8#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 2) :=
      (hEx 2 (by decide)).2.2.2
    have h3 : (dst + 12#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 3) :=
      (hEx 3 (by decide)).2.2.2
    have h4 : (dst + 0x10#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 4) :=
      (hEx 4 (by decide)).2.2.2
    have h5 : (dst + 0x14#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 5) :=
      (hEx 5 (by decide)).2.2.2
    have h6 : (dst + 0x18#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 6) :=
      (hEx 6 (by decide)).2.2.2
    have h7 : (dst + 0x1c#32).extractLsb' 2 10 = BitVec.ofNat 10 (dst.toNat / 4 + 7) :=
      (hEx 7 (by decide)).2.2.2
    funext a
    simp only [outWs, lazyFoldAddWords, memWriteWords, fs1, execXyzzBlock0, execXyzzBlock,
      lazyFoldAddSteps, List.length_cons, List.length_nil, List.replicate, execXyzzOp,
      XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem, SReg.toReg,
      BioRegs.get, BioRegs.set, h0, h1, h2, h3, h4, h5, h6, h7]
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
  unfold lazyFoldSubWords
  dsimp only
  obtain ⟨h0, _, hb0z⟩ := bv32_sub_step w0 k
  generalize ho0 : w0 - k = o0 at h0 hb0z ⊢
  generalize hb0 : (if w0 < k then (1#32 : BitVec 32) else 0#32) = b0 at h0 hb0z ⊢
  obtain ⟨h1, _, hb1z⟩ := bv32_sub_step w1 b0
  generalize ho1 : w1 - b0 = o1 at h1 hb1z ⊢
  generalize hb1 : (if w1 < b0 then (1#32 : BitVec 32) else 0#32) = b1 at h1 hb1z ⊢
  obtain ⟨h2, hb2Le1, hb2z⟩ := bv32_sub_step w2 b1
  generalize ho2 : w2 - b1 = o2 at h2 hb2Le1 hb2z ⊢
  generalize hb2 : (if w2 < b1 then (1#32 : BitVec 32) else 0#32) = b2 at h2 hb2Le1 hb2z ⊢
  have hb2LeK : b2.toNat ≤ k.toNat := by
    by_cases hk0 : k.toNat = 0
    · have hkZ : k = 0#32 := BitVec.eq_of_toNat_eq hk0
      rw [hb2z (hb1z (hb0z hkZ))]; simp
    · omega
  have hc3inEq : (k - b2).toNat = k.toNat - b2.toNat := by
    rw [BitVec.toNat_sub]; have := k.isLt; omega
  generalize hc3in : k - b2 = c3in at hc3inEq ⊢
  obtain ⟨h3, _, _⟩ := bv32_add_step w3 c3in
  generalize ho3 : w3 + c3in = o3 at h3 ⊢
  generalize hc3 : (if o3 < c3in then (1#32 : BitVec 32) else 0#32) = c3 at h3 ⊢
  obtain ⟨h4, _, _⟩ := bv32_add_step w4 c3
  generalize ho4 : w4 + c3 = o4 at h4 ⊢
  generalize hc4 : (if o4 < c3 then (1#32 : BitVec 32) else 0#32) = c4 at h4 ⊢
  obtain ⟨h5, hc5Le1, _⟩ := bv32_add_step w5 c4
  generalize ho5 : w5 + c4 = o5 at h5 hc5Le1 ⊢
  generalize hc5 : (if o5 < c4 then (1#32 : BitVec 32) else 0#32) = c5 at h5 hc5Le1 ⊢
  have hc6inEq : (c5 + k).toNat = c5.toNat + k.toNat := by rw [BitVec.toNat_add]; omega
  generalize hc6in : c5 + k = c6in at hc6inEq ⊢
  obtain ⟨h6, _, _⟩ := bv32_add_step w6 c6in
  generalize ho6 : w6 + c6in = o6 at h6 ⊢
  generalize hc6 : (if o6 < c6in then (1#32 : BitVec 32) else 0#32) = c6 at h6 ⊢
  have h7a := bv32_add_carry w7 c6
  have h7b := bv32_sub_borrow (w7 + c6) k
  generalize hw7c : w7 + c6 = w7c at h7a h7b ⊢
  generalize ho7 : w7c - k = o7 at h7b ⊢
  refine ⟨(if w7c < k then (1 : Int) else 0) - (if w7c < w7 then 1 else 0), ?_⟩
  have h0z : (o0.toNat : Int) + (k.toNat : Int) = (w0.toNat : Int) + (b0.toNat : Int) * 2 ^ 32 := by
    exact_mod_cast h0
  have h1z : (o1.toNat : Int) + (b0.toNat : Int) = (w1.toNat : Int) + (b1.toNat : Int) * 2 ^ 32 :=
    by
    exact_mod_cast h1
  have h2z : (o2.toNat : Int) + (b1.toNat : Int) = (w2.toNat : Int) + (b2.toNat : Int) * 2 ^ 32 :=
    by
    exact_mod_cast h2
  have hc3inz : (c3in.toNat : Int) = (k.toNat : Int) - (b2.toNat : Int) := by omega
  have h3z : (o3.toNat : Int) + (c3.toNat : Int) * 2 ^ 32 = (w3.toNat : Int) +
    (c3in.toNat : Int) := by
    exact_mod_cast h3
  have h4z : (o4.toNat : Int) + (c4.toNat : Int) * 2 ^ 32 = (w4.toNat : Int) + (c3.toNat : Int) :=
    by
    exact_mod_cast h4
  have h5z : (o5.toNat : Int) + (c5.toNat : Int) * 2 ^ 32 = (w5.toNat : Int) + (c4.toNat : Int) :=
    by
    exact_mod_cast h5
  have hc6inz : (c6in.toNat : Int) = (c5.toNat : Int) + (k.toNat : Int) := by exact_mod_cast hc6inEq
  have h6z : (o6.toNat : Int) + (c6.toNat : Int) * 2 ^ 32 = (w6.toNat : Int) +
    (c6in.toNat : Int) := by
    exact_mod_cast h6
  have h7az : (w7c.toNat : Int) + (if w7c < w7 then (1 : Int) else 0) * 2 ^ 32 =
      (w7.toNat : Int) + (c6.toNat : Int) := by
    have h7i : (w7c.toNat : Int) + ((if w7c < w7 then 1 else 0 : Nat) : Int) * 2 ^ 32 =
        (w7.toNat : Int) + (c6.toNat : Int) := by exact_mod_cast h7a
    by_cases hlt : w7c < w7 <;> simpa [hlt] using h7i
  have h7bz : (o7.toNat : Int) + (k.toNat : Int) =
      (w7c.toNat : Int) + (if w7c < k then (1 : Int) else 0) * 2 ^ 32 := by
    have h7i : (o7.toNat : Int) + (k.toNat : Int) =
        (w7c.toNat : Int) + ((if w7c < k then 1 else 0 : Nat) : Int) * 2 ^ 32 := by
          exact_mod_cast h7b
    by_cases hlt : w7c < k <;> simpa [hlt] using h7i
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

private theorem list_drop_split1 {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.drop i = [xs[i]'hi] ++ xs.drop (i + 1) := by
  apply List.ext_getElem
  · simp
  · intro k hk _
    cases k with
    | zero => simp
    | succ j => simp

private theorem list_drop_cut {α : Type} (xs : List α) (a b : Nat) :
    xs.drop a = (xs.drop a).take b ++ xs.drop (a + b) := by
  calc xs.drop a
      = (xs.drop a).take b ++ (xs.drop a).drop b := (List.take_append_drop b (xs.drop a)).symm
    _ = (xs.drop a).take b ++ xs.drop (a + b) := by rw [List.drop_drop, Nat.add_comm]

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
  let c7 := clks.take 7
  let cb := clks[7]'(by omega)
  have hsp : clks = c7 ++ [cb] := by
    have h := (List.take_append_drop 7 clks).symm
    rw [list_drop_split1 clks 7 (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil] at h
    exact h
  have hdEx := bv32_aligned_extract hdAl (off := 4 * i) (by omega) (by omega)
  have hloI : 0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx11 hx8 hx9 hx15
  dsimp only at hpc hf0
  subst pc0 r11 r8 r9 r15 f0e
  let fs0 : XyzzFastState :=
    ⟨0x0464#32, ⟨r1, r2, r3, r4, r5, r6, r7, b, BitVec.ofNat 32 (3 - i), r10,
      dst + BitVec.ofNat 32 (4 * i), r12, r13, r14, k⟩, r26, r27, m0, ⟨w :: rem, f0l⟩, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x0464 lazyFoldSubL1Steps c7 fs0 rfl
    (by simp [c7, lazyFoldSubL1Steps, hclks]) rfl lazyFoldSubL1_chk (by
      simp only [fs0, blockReady0, blockReady, lazyFoldSubL1Steps, List.length_cons,
        List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, setFifo_0, SReg.toReg,
        BioRegs.get, BioRegs.set, BioFifo.readable, BioFifo.pop, List.isEmpty, BitVec.add_zero]
      exact ⟨rfl, trivial, trivial, trivial, ⟨hloI, hdEx.1, hdEx.2.1⟩, trivial, trivial, trivial⟩)
  have hpc7 : (execXyzzBlock0 lazyFoldSubL1Steps fs0).pc = 0x0474#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL1Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop]
    decide
  have hbne := xyzzRun_step1 0x0474 2 (.bne .x9 .x0 0xfffffff0#32) cb
    (execXyzzBlock0 lazyFoldSubL1Steps fs0) hpc7 lazyFoldSubL1_bne_chk (fun _ _ _ h => by cases h)
    trivial
  have hstep := hblk.trans hbne
  rw [← hsp] at hstep
  have hsub : 3 - i = (3 - (i + 1)) + 1 := by omega
  have hbnePc : (if (BitVec.ofNat 32 (3 - (i + 1)) != 0#32) = true
      then (0x0474#32 + 0xfffffff0#32) &&& ~~~1#32 else (0x0474#32 + 2#32) &&& ~~~1#32) =
      if i + 1 = 3 then 0x0476#32 else 0x0464#32 := by
    rw [show (0x0474#32 + 0xfffffff0#32) &&& ~~~1#32 = 0x0464#32 by decide,
      show (0x0474#32 + 2#32) &&& ~~~1#32 = 0x0476#32 by decide]
    by_cases hlast : i + 1 = 3
    · simp [hlast]
    · have hne : (BitVec.ofNat 32 (3 - (i + 1)) != 0#32) = true :=
        bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))
      rw [hne]; simp [hlast]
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
    simp only [fs0, blockObs0, blockObs, lazyFoldSubL1Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop,
      BitVec.add_zero, List.cons_append, List.nil_append]
  rw [hobs] at hstep
  have hpres :
      let fs1 :=
        execXyzzOp cb (.bne .x9 .x0 0xfffffff0#32) 2 (execXyzzBlock0 lazyFoldSubL1Steps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x10 = r10 ∧ fs1.getR .x15 = k ∧
      fs1.f0.entries = rem ∧ F123Eq fs1 fs0 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL1Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  refine ⟨_, hstep, ?_, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, ?_, ?_, ?_,
    hpres.2.2.2.2.1, hpres.2.2.2.2.2, ?_⟩
  · dsimp only [execXyzzOp]
    rw [hpc7]
    simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL1Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg,
      BioRegs.get, BioRegs.set, BioFifo.pop, hsub, bv32_sub1_ofNat, hbnePc]
  · simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL1Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, BitVec.zero_add]
    split <;> simp [*]
  · simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL1Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, hsub, bv32_sub1_ofNat]
  · simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL1Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, bv32_add4_ofNat]
  · funext a
    simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL1Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg,
      BioRegs.get, BioRegs.set, BioFifo.pop, BitVec.add_zero, hdEx.2.2, h4i]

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
  let c6 := clks.take 6
  let cb := clks[6]'(by omega)
  have hsp : clks = c6 ++ [cb] := by
    have h := (List.take_append_drop 6 clks).symm
    rw [list_drop_split1 clks 6 (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil] at h
    exact h
  have hdEx := bv32_aligned_extract hdAl (off := 4 * (3 + i)) (by omega) (by omega)
  have hloI : 0x0edc ≤ (dst + BitVec.ofNat 32 (4 * (3 + i))).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have h4i : 4 * (3 + i) / 4 = 3 + i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx11 hx8 hx9 hx15
  dsimp only at hpc hf0
  subst pc0 r11 r8 r9 r15 f0e
  let fs0 : XyzzFastState :=
    ⟨0x047c#32, ⟨r1, r2, r3, r4, r5, r6, r7, c, BitVec.ofNat 32 (3 - i), r10,
      dst + BitVec.ofNat 32 (4 * (3 + i)), r12, r13, r14, k⟩, r26, r27, m0, ⟨w :: rem, f0l⟩,
      f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x047c lazyFoldSubL2Steps c6 fs0 rfl
    (by simp [c6, lazyFoldSubL2Steps, hclks]) rfl lazyFoldSubL2_chk (by
      simp only [fs0, blockReady0, blockReady, lazyFoldSubL2Steps, List.length_cons,
        List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, setFifo_0, SReg.toReg,
        BioRegs.get, BioRegs.set, BioFifo.readable, BioFifo.pop, List.isEmpty, BitVec.add_zero]
      exact ⟨rfl, trivial, trivial, ⟨hloI, hdEx.1, hdEx.2.1⟩, trivial, trivial, trivial⟩)
  have hpc6 : (execXyzzBlock0 lazyFoldSubL2Steps fs0).pc = 0x048a#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop]
    decide
  have hbne := xyzzRun_step1 0x048a 2 (.bne .x9 .x0 0xfffffff2#32) cb
    (execXyzzBlock0 lazyFoldSubL2Steps fs0) hpc6 lazyFoldSubL2_bne_chk (fun _ _ _ h => by cases h)
    trivial
  have hstep := hblk.trans hbne
  rw [← hsp] at hstep
  have hsub : 3 - i = (3 - (i + 1)) + 1 := by omega
  have hbnePc : (if (BitVec.ofNat 32 (3 - (i + 1)) != 0#32) = true
      then (0x048a#32 + 0xfffffff2#32) &&& ~~~1#32 else (0x048a#32 + 2#32) &&& ~~~1#32) =
      if i + 1 = 3 then 0x048c#32 else 0x047c#32 := by
    rw [show (0x048a#32 + 0xfffffff2#32) &&& ~~~1#32 = 0x047c#32 by decide,
      show (0x048a#32 + 2#32) &&& ~~~1#32 = 0x048c#32 by decide]
    by_cases hlast : i + 1 = 3
    · simp [hlast]
    · have hne : (BitVec.ofNat 32 (3 - (i + 1)) != 0#32) = true :=
        bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))
      rw [hne]; simp [hlast]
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
    simp only [fs0, blockObs0, blockObs, lazyFoldSubL2Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop,
      BitVec.add_zero, List.cons_append, List.nil_append]
  rw [hobs] at hstep
  have hpres :
      let fs1 :=
        execXyzzOp cb (.bne .x9 .x0 0xfffffff2#32) 2 (execXyzzBlock0 lazyFoldSubL2Steps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x10 = r10 ∧ fs1.getR .x15 = k ∧
      fs1.f0.entries = rem ∧ F123Eq fs1 fs0 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  refine ⟨_, hstep, ?_, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, ?_, ?_, ?_,
    hpres.2.2.2.2.1, hpres.2.2.2.2.2, ?_⟩
  · dsimp only [execXyzzOp]
    rw [hpc6]
    simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg,
      BioRegs.get, BioRegs.set, BioFifo.pop, hsub, bv32_sub1_ofNat, hbnePc]
  · simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop]
    split <;> simp [*]
  · simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, hsub, bv32_sub1_ofNat]
  · simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.pop, show 3 + (i + 1) = (3 + i) + 1 by omega, bv32_add4_ofNat]
  · funext a
    simp only [fs0, execXyzzBlock0, execXyzzBlock, lazyFoldSubL2Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg,
      BioRegs.get, BioRegs.set, BioFifo.pop, BitVec.add_zero, hdEx.2.2, h4i]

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
  let c10 := (clks.drop 3).take 8; let c11 := (clks.drop 11).take 8; let c12 :=
    (clks.drop 19).take 8
  let cM := (clks.drop 27).take 2
  let c20 := (clks.drop 29).take 7; let c21 := (clks.drop 36).take 7; let c22 :=
    (clks.drop 43).take 7
  let cT := (clks.drop 50).take 9; let cR := clks[59]'(by omega)
  have hSplit : clks = cH ++ c10 ++ c11 ++ c12 ++ cM ++ c20 ++ c21 ++ c22 ++ cT ++ [cR] := by
    have h60 : clks.drop 60 = [] := List.drop_eq_nil_of_le (by omega)
    calc clks
        = cH ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = cH ++ c10 ++ clks.drop 11 := by
          rw [list_drop_cut clks 3 8]; simp only [List.append_assoc]; rfl
      _ = cH ++ c10 ++ c11 ++ clks.drop 19 := by
          rw [list_drop_cut clks 11 8]; simp only [List.append_assoc]; rfl
      _ = cH ++ c10 ++ c11 ++ c12 ++ clks.drop 27 := by
          rw [list_drop_cut clks 19 8]; simp only [List.append_assoc]; rfl
      _ = cH ++ c10 ++ c11 ++ c12 ++ cM ++ clks.drop 29 := by
          rw [list_drop_cut clks 27 2]; simp only [List.append_assoc]; rfl
      _ = cH ++ c10 ++ c11 ++ c12 ++ cM ++ c20 ++ clks.drop 36 := by
          rw [list_drop_cut clks 29 7]; simp only [List.append_assoc]; rfl
      _ = cH ++ c10 ++ c11 ++ c12 ++ cM ++ c20 ++ c21 ++ clks.drop 43 := by
          rw [list_drop_cut clks 36 7]; simp only [List.append_assoc]; rfl
      _ = cH ++ c10 ++ c11 ++ c12 ++ cM ++ c20 ++ c21 ++ c22 ++ clks.drop 50 := by
          rw [list_drop_cut clks 43 7]; simp only [List.append_assoc]; rfl
      _ = cH ++ c10 ++ c11 ++ c12 ++ cM ++ c20 ++ c21 ++ c22 ++ cT ++ clks.drop 59 := by
          rw [list_drop_cut clks 50 9]; simp only [List.append_assoc]; rfl
      _ = _ := by rw [list_drop_split1 clks 59 (by omega), h60, List.append_nil]
  have hH := xyzzRun_block_anyClks 0x045e lazyFoldSubHeadSteps cH fs hpc
    (by simp [cH, lazyFoldSubHeadSteps, hclks]) rfl lazyFoldSubHead_chk
    (by simp [blockReady0, blockReady, lazyFoldSubHeadSteps, fastOpReady])
  let fsH := execXyzzBlock0 lazyFoldSubHeadSteps fs
  have hHreg : fsH.pc = 0x0464#32 ∧ fsH.getR .x11 = dst + BitVec.ofNat 32 (4 * 0) ∧
      fsH.getR .x8 = k ∧ fsH.getR .x9 = BitVec.ofNat 32 (3 - 0) ∧ fsH.getR .x15 = k ∧
      fsH.getR .x1 = ra ∧ fsH.getR .x2 = fs.getR .x2 ∧ fsH.getR .x10 = dst := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst hk hra
    dsimp only at hpc
    subst pc0
    simp only [fsH, execXyzzBlock0, execXyzzBlock, lazyFoldSubHeadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, hk, hra, BitVec.zero_add]
    exact ⟨by decide, (BitVec.add_zero dst).symm, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
  obtain ⟨hHpc, hHx11, hHx8, hHx9, hHx15, hHx1, hHx2, hHx10⟩ := hHreg
  have hHf0 : fsH.f0.entries = [w0, w1, w2, w3, w4, w5, w6, w7] := hf0
  have hHf123 : F123Eq fsH fs := ⟨rfl, rfl, rfl⟩
  have hHmem : fsH.mem = fs.mem := rfl
  obtain ⟨fs1, h10, h1pc, h1r1, h1r2, h1r10, h1r15, h1r8, h1r9, h1r11, h1f0, h1f123, h1m⟩ :=
    lazyFoldSub_l1_iter (i := 0) (clks := c10) hHpc hHx11 hHx8 hHx9 hHx15 hHf0 (by decide)
      hdAl hdLo hdHi (by simp [c10, hclks])
  obtain ⟨fs2, h11, h2pc, h2r1, h2r2, h2r10, h2r15, h2r8, h2r9, h2r11, h2f0, h2f123, h2m⟩ :=
    lazyFoldSub_l1_iter (i := 1) (clks := c11) (by simpa using h1pc) h1r11 h1r8 h1r9 h1r15 h1f0
      (by decide) hdAl hdLo hdHi (by simp [c11, hclks])
  obtain ⟨fs3, h12, h3pc, h3r1, h3r2, h3r10, h3r15, h3r8, _, h3r11, h3f0, h3f123, h3m⟩ :=
    lazyFoldSub_l1_iter (i := 2) (clks := c12) (by simpa using h2pc) h2r11 h2r8 h2r9 h2r15 h2f0
      (by decide) hdAl hdLo hdHi (by simp [c12, hclks])
  have hM := xyzzRun_block_anyClks 0x0476 lazyFoldSubMidSteps cM fs3 (by simpa using h3pc)
    (by simp [cM, lazyFoldSubMidSteps, hclks]) rfl lazyFoldSubMid_chk
    (by simp [blockReady0, blockReady, lazyFoldSubMidSteps, fastOpReady])
  let fsM := execXyzzBlock0 lazyFoldSubMidSteps fs3
  have hMreg : fsM.pc = 0x047c#32 ∧ fsM.getR .x11 = dst + BitVec.ofNat 32 (4 * (3 + 0)) ∧
      fsM.getR .x8 = k - fs3.getR .x8 ∧ fsM.getR .x9 = BitVec.ofNat 32 (3 - 0) ∧
      fsM.getR .x15 = k := by
    rcases fs3 with ⟨pc3, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at h3r11 h3r15
    dsimp only at h3pc
    have hpc3 : pc3 = 0x0476#32 := by simpa using h3pc
    subst pc3
    simp only [fsM, execXyzzBlock0, execXyzzBlock, lazyFoldSubMidSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, h3r11, h3r15, BitVec.zero_add]
    exact ⟨by decide, trivial, trivial, trivial, trivial⟩
  obtain ⟨hMpc, hMr11, hMr8, hMr9, hMr15⟩ := hMreg
  obtain ⟨fs4, h20, h4pc, h4r1, h4r2, h4r10, h4r15, h4r8, h4r9, h4r11, h4f0, h4f123, h4m⟩ :=
    lazyFoldSub_l2_iter (i := 0) (clks := c20) hMpc hMr11 hMr8 hMr9 hMr15 h3f0 (by decide)
      hdAl hdLo hdHi (by simp [c20, hclks])
  obtain ⟨fs5, h21, h5pc, h5r1, h5r2, h5r10, h5r15, h5r8, h5r9, h5r11, h5f0, h5f123, h5m⟩ :=
    lazyFoldSub_l2_iter (i := 1) (clks := c21) (by simpa using h4pc) h4r11 h4r8 h4r9 h4r15 h4f0
      (by decide) hdAl hdLo hdHi (by simp [c21, hclks])
  obtain ⟨fs6, h22, h6pc, h6r1, h6r2, h6r10, h6r15, h6r8, _, h6r11, h6f0, h6f123, h6m⟩ :=
    lazyFoldSub_l2_iter (i := 2) (clks := c22) (by simpa using h5pc) h5r11 h5r8 h5r9 h5r15 h5f0
      (by decide) hdAl hdLo hdHi (by simp [c22, hclks])
  have hd6 := bv32_aligned_extract hdAl (off := 24) (by decide) (by omega)
  have hd7 := bv32_aligned_extract hdAl (off := 28) (by decide) (by omega)
  have hlo6 : 0x0edc ≤ (dst + 24#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hlo7 : 0x0edc ≤ (dst + 28#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hadd64 : dst + 24#32 + 4#32 = dst + 28#32 := by
    rw [BitVec.add_assoc]; rfl
  have hT := xyzzRun_block_anyClks 0x048c lazyFoldSubTailSteps cT fs6 (by simpa using h6pc)
    (by simp [cT, lazyFoldSubTailSteps, hclks]) rfl lazyFoldSubTail_chk (by
      rcases fs6 with ⟨pc6, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
        q26, q27, mq, ⟨qf0, qfl⟩, qf1, qf2, qf3⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at h6r11
      dsimp only at h6f0
      rw [h6r11, h6f0]
      simp only [blockReady0, blockReady, lazyFoldSubTailSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg,
        BioRegs.get, BioRegs.set, BioFifo.readable, BioFifo.pop, List.isEmpty, BitVec.add_zero]
      rw [show dst + BitVec.ofNat 32 (4 * (3 + (2 + 1))) = dst + 24#32 from rfl, hadd64]
      exact ⟨trivial, rfl, trivial, trivial, ⟨hlo6, hd6.1, hd6.2.1⟩, rfl, trivial, trivial,
        ⟨hlo7, hd7.1, hd7.2.1⟩, trivial⟩)
  let fsT := execXyzzBlock0 lazyFoldSubTailSteps fs6
  have hTpc : fsT.pc = 0x04a0#32 := by
    simp [fsT, execXyzzBlock0, execXyzzBlock, lazyFoldSubTailSteps, execXyzzOp, h6pc]
  have h6pres : fs6.getR .x1 = ra ∧ fs6.getR .x2 = fs.getR .x2 ∧ fs6.getR .x10 = dst ∧
      F123Eq fs6 fs := by
    have hMpres : fsM.getR .x1 = ra ∧ fsM.getR .x2 = fs.getR .x2 ∧ fsM.getR .x10 = dst := by
      simpa [fsM, execXyzzBlock0, execXyzzBlock, lazyFoldSubMidSteps, execXyzzOp,
        XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set] using
        (⟨h3r1.trans (h2r1.trans (h1r1.trans hHx1)), h3r2.trans (h2r2.trans (h1r2.trans hHx2)),
          h3r10.trans (h2r10.trans (h1r10.trans hHx10))⟩ :
          fs3.getR .x1 = ra ∧ fs3.getR .x2 = fs.getR .x2 ∧ fs3.getR .x10 = dst)
    exact ⟨h6r1.trans (h5r1.trans (h4r1.trans hMpres.1)),
      h6r2.trans (h5r2.trans (h4r2.trans hMpres.2.1)),
      h6r10.trans (h5r10.trans (h4r10.trans hMpres.2.2)),
      ⟨h6f123.1.trans (h5f123.1.trans (h4f123.1.trans (h3f123.1.trans (h2f123.1.trans
        (h1f123.1.trans hHf123.1))))),
       h6f123.2.1.trans (h5f123.2.1.trans (h4f123.2.1.trans (h3f123.2.1.trans (h2f123.2.1.trans
        (h1f123.2.1.trans hHf123.2.1))))),
       h6f123.2.2.trans (h5f123.2.2.trans (h4f123.2.2.trans (h3f123.2.2.trans (h2f123.2.2.trans
        (h1f123.2.2.trans hHf123.2.2)))))⟩⟩
  have hTpres : fsT.getR .x1 = ra ∧ fsT.getR .x2 = fs.getR .x2 ∧ fsT.getR .x10 = dst ∧
      fsT.f0.entries = [] ∧ F123Eq fsT fs := by
    rcases fs6 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨qf0, qfl⟩, _, _, _⟩
    dsimp only at h6f0
    simpa [fsT, execXyzzBlock0, execXyzzBlock, lazyFoldSubTailSteps, execXyzzOp,
      XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop, F123Eq, h6f0] using h6pres
  have hR := xyzzRun_ret_eq (clk := cR) hTpc hTpres.1 hret.1 hret.2.1 hret.2.2 lazyFoldSub_ret_chk
  have hfull := (((((((((hH.trans h10).trans h11).trans h12).trans hM).trans h20).trans h21).trans
    h22).trans hT).trans hR)
  rw [← hSplit] at hfull
  refine ⟨{ fsT with pc := ra }, ?_, rfl, hTpres.1, hTpres.2.1, hTpres.2.2.1, hTpres.2.2.2.1,
    hTpres.2.2.2.2, ?_⟩
  · have hobsT : blockObs0 0x048c lazyFoldSubTailSteps fs6 =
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
      rcases fs6 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at h6r11
      simp only [blockObs0, blockObs, lazyFoldSubTailSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg,
        BioRegs.get, BioRegs.set, h6r11, BitVec.add_zero]
      rw [show dst + BitVec.ofNat 32 (4 * (3 + (2 + 1))) = dst + 0x18#32 from rfl, hadd64]
    rw [hobsT] at hfull
    simpa [lazyFoldSubPcs, lazyFoldSubObs, blockPcs, blockObs0, blockObs,
      lazyFoldSubHeadSteps, lazyFoldSubL1Steps, lazyFoldSubMidSteps, lazyFoldSubL2Steps,
      lazyFoldSubTailSteps, fastOpObs, List.range_succ, List.range_zero] using hfull
  · have hfs6m : fs6.mem = memWriteWords fs.mem (dst.toNat / 4) (outWs.take 6) := by
      funext a
      rw [h6m, h5m, h4m]
      change (if a == BitVec.ofNat 10 (dst.toNat / 4 + 5) then _ else
        if a == BitVec.ofNat 10 (dst.toNat / 4 + 4) then _ else
        if a == BitVec.ofNat 10 (dst.toNat / 4 + 3) then _ else fs3.mem a) = _
      rw [h3m, h2m, h1m, hHmem]
      simp only [outWs, lazyFoldSubWords, List.take_succ_cons, List.take_zero, memWriteWords,
        h3r8, Nat.add_zero, Nat.add_assoc]
    have h6r8' : fs6.getR .x8 =
        (let b0 : BitVec 32 := if w0 < k then 1#32 else 0#32
         let b1 : BitVec 32 := if w1 < b0 then 1#32 else 0#32
         let b2 : BitVec 32 := if w2 < b1 then 1#32 else 0#32
         let c3in := k - b2
         let c3 : BitVec 32 := if w3 + c3in < c3in then 1#32 else 0#32
         let c4 : BitVec 32 := if w4 + c3 < c3 then 1#32 else 0#32
         if w5 + c4 < c4 then 1#32 else 0#32) := by
      rw [h6r8, h3r8]
    rcases fs6 with ⟨pc6, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
      q26, q27, mq, ⟨qf0, qfl⟩, qf1, qf2, qf3⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at h6r11 h6r15 h6r8'
    dsimp only at h6f0 hfs6m
    funext a
    simp only [fsT, execXyzzBlock0, execXyzzBlock, lazyFoldSubTailSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, XyzzFastState.writeMem, SReg.toReg,
      BioRegs.get, BioRegs.set, BioFifo.pop, h6r11, h6r15, h6f0, h6r8', BitVec.add_zero]
    rw [show dst + BitVec.ofNat 32 (4 * (3 + (2 + 1))) = dst + 24#32 from rfl, hadd64,
      hd6.2.2, hd7.2.2, hfs6m]
    simp only [outWs, lazyFoldSubWords, List.take_succ_cons, List.take_zero, memWriteWords]
    rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
