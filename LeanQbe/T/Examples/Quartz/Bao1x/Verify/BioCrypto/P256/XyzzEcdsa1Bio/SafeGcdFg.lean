/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SafeGcdMac

/-!
# Verified SafeGCD `(f, g)` Update `sg_update_fg` (`0x0894..0x08ea`)

Exact `XyzzRun` specification for `sg_update_fg(a0 = dst, s0 = u, s1 = v, t1 = n)`
(`30 * n + 29` steps, `1 ≤ n ≤ 8`, 0 FIFO I/O, 100% pure CT):
computes exact `memSignedVal fs'.mem (dst.toNat / 4) n = (u.toInt * f + v.toInt * g) / 2^30`
for both `dst = sp + 72` (`f_new`, word `973`) and in-place `dst = sp` (`g`, word `955`),
returning the top signed word in `x15`, while preserving `ra`, `sp`, all FIFOs, and all memory
outside `[dst.toNat / 4, dst.toNat / 4 + n + 1)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Bit-Shift Word-Combine Arithmetic (`(prev >>> 30) ||| (cur <<< 2)`) -/

private theorem bv32_shift_combine_unsigned (a b : BitVec 32) :
    (((a >>> 16) >>> 14) ||| (b <<< 2)).toNat = a.toNat / 2 ^ 30 + 4 * (b.toNat % 2 ^ 30) := by
  have ha := a.isLt; have hb := b.isLt
  have h1 : ((a >>> 16) >>> 14).toNat = a.toNat / 2 ^ 30 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have h2 : (b <<< 2).toNat = 4 * (b.toNat % 2 ^ 30) := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, h1, h2]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or]
  by_cases hk : k < 2
  · have hb0 : (4 * (b.toNat % 2 ^ 30)).testBit k = false := by
      cases k with
      | zero => simp [Nat.testBit_zero]; omega
      | succ m =>
        cases m with
        | zero => simp [Nat.testBit_succ, Nat.testBit_zero]; omega
        | succ _ => omega
    have hadd : (a.toNat / 2 ^ 30 + 4 * (b.toNat % 2 ^ 30)).testBit k =
        (a.toNat / 2 ^ 30).testBit k := by
      cases k with
      | zero => simp [Nat.testBit_zero]; omega
      | succ m =>
        cases m with | zero => simp [Nat.testBit_succ, Nat.testBit_zero]; omega | succ _ => omega
    rw [hb0, Bool.or_false, hadd]
  · have ha0 : (a.toNat / 2 ^ 30).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a.toNat / 2 ^ 30 < 2 ^ 2 by omega)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have hdiv : (a.toNat / 2 ^ 30 + 4 * (b.toNat % 2 ^ 30)) / 2 ^ k =
        (4 * (b.toNat % 2 ^ 30)) / 2 ^ k := by
      have h4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
        rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
      rw [h4, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
    rw [ha0, Bool.false_or, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, hdiv]

private theorem bv32_shift_combine_signed (a c : BitVec 32)
    (hlo : -(2 ^ 31 : Int) ≤ (a.toNat / 2 ^ 30 : Int) + 4 * c.toInt)
    (hhi : (a.toNat / 2 ^ 30 : Int) + 4 * c.toInt < (2 ^ 31 : Int)) :
    (((a >>> 16) >>> 14) ||| (c <<< 2)).toInt = (a.toNat / 2 ^ 30 : Int) + 4 * c.toInt := by
  have hu := bv32_shift_combine_unsigned a c
  have := c.toInt_eq_toNat_cond; have := c.isLt; have := a.isLt
  have hti := (((a >>> 16) >>> 14) ||| (c <<< 2)).toInt_eq_toNat_cond
  rw [hu] at hti; omega

private theorem mem_memReadWords_succ (m : BitVec 10 → BitVec 32) (base n : Nat) :
    xyzzWordsVal (memReadWords m base (n + 1)) =
      xyzzWordsVal (memReadWords m base n) + 2 ^ (32 * n) * (m (BitVec.ofNat 10 (base +
        n))).toNat := by
  induction n generalizing base with
  | zero => simp [memReadWords, xyzzWordsVal]
  | succ k ih =>
    have h1 : xyzzWordsVal (memReadWords m base (k + 2)) =
        (m (BitVec.ofNat 10 base)).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords m (base + 1) (k +
          1)) := rfl
    have h2 : xyzzWordsVal (memReadWords m base (k + 1)) =
        (m (BitVec.ofNat 10 base)).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords m (base + 1) k) :=
          rfl
    rw [h1, h2, ih (base + 1), Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_add,
      show 32 + 32 * k = 32 * (k + 1) by omega, show base + 1 + k = base + (k + 1) by omega]

private theorem memReadWords_congr_fg {m₁ m₂ : BitVec 10 → BitVec 32} {b l : Nat}
    (h : ∀ k < l, m₁ (BitVec.ofNat 10 (b + k)) = m₂ (BitVec.ofNat 10 (b + k))) :
    memReadWords m₁ b l = memReadWords m₂ b l := by
  induction l generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [memReadWords]
    congr 1
    · exact h 0 (by omega)
    · exact ih fun j hj => by rw [show b + 1 + j = b + (j + 1) by omega]; exact h (j + 1) (by omega)

private theorem bv10_ofNat_ne_of_lt {a b : Nat} (ha : a < 1024) (hb : b < 1024) (hne : a ≠ b) :
    BitVec.ofNat 10 a ≠ BitVec.ofNat 10 b := fun h => by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hne this

/-! ## 2. Instruction Sequence (`0x0894..0x08ea`), Certificate & Traces -/

noncomputable def sgFgPreSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x11 .x2 0x24#32), (2, .add .x12 .x0 .x2), (2, .addi .x5 .x0 0#32) ]

noncomputable def sgFgAfter0Steps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x7 .x0 .x15), (2, .addi .x6 .x6 0xffffffff#32) ]

noncomputable def sgFgTopLoadSteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x11 0#32), (2, .lw .x14 .x12 0#32)
  , (4, .mul .x15 .x8 .x13), (4, .mulh .x3 .x8 .x13)
  , (4, .mul .x13 .x9 .x14), (4, .mulh .x4 .x9 .x14) ]

noncomputable def sgFgShiftSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x6 .x6 0xffffffff#32), (4, .srli .x13 .x7 16), (2, .srli .x13 .x13 14)
  , (4, .slli .x14 .x15 2), (2, .or_ .x13 .x13 .x14), (2, .sw .x13 .x10 0#32)
  , (2, .add .x7 .x0 .x15), (2, .addi .x10 .x10 4#32) ]

noncomputable def sgFgEpilSteps : List (Nat × XyzzFastOp) :=
  [ (4, .srli .x15 .x7 16), (2, .srli .x15 .x15 14), (4, .slli .x13 .x5 2)
  , (2, .or_ .x15 .x15 .x13), (2, .sw .x15 .x10 0#32) ]

noncomputable def sgFgAllSeq : List (Nat × XyzzFastOp) :=
  sgFgPreSteps ++ [(4, .jal .x26 0xffffffc8#32)] ++ sgFgAfter0Steps ++
  [(4, .beq .x6 .x0 0xa#32), (4, .jal .x26 0xffffffbc#32), (2, .jal .x0 0x1a#32)] ++
  sgFgTopLoadSteps ++ [(4, .jal .x26 0xffffffb6#32)] ++ sgFgShiftSteps ++
  [(4, .bge .x6 .x0 0xffffffca#32)] ++ sgFgEpilSteps ++ [(2, .jalr .x0 .x1 0#32)]

private theorem sgFgAllSeq_chk : checkXyzzSeq 0x0894 sgFgAllSeq = true := by decide +kernel

private theorem sgFg_certs :
    checkXyzzBlock 0x0894 sgFgPreSteps = true ∧
    checkXyzzStep 0x089a 4 (.jal .x26 0xffffffc8#32) = true ∧
    checkXyzzBlock 0x089e sgFgAfter0Steps = true ∧
    checkXyzzStep 0x08a2 4 (.beq .x6 .x0 0xa#32) = true ∧
    checkXyzzStep 0x08a6 4 (.jal .x26 0xffffffbc#32) = true ∧
    checkXyzzStep 0x08aa 2 (.jal .x0 0x1a#32) = true ∧
    checkXyzzBlock 0x08ac sgFgTopLoadSteps = true ∧
    checkXyzzStep 0x08c0 4 (.jal .x26 0xffffffb6#32) = true ∧
    checkXyzzBlock 0x08c4 sgFgShiftSteps = true ∧
    checkXyzzStep 0x08d8 4 (.bge .x6 .x0 0xffffffca#32) = true ∧
    checkXyzzBlock 0x08dc sgFgEpilSteps = true ∧
    checkXyzzStep 0x08ea 2 (.jalr .x0 .x1 0#32) = true := by
  have h0 : checkXyzzSeq 0x0894 (sgFgAllSeq.drop 0) = true := sgFgAllSeq_chk
  have ⟨bPre, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x089a) h0 rfl
  have ⟨j0, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x26 0xffffffc8#32) (pc' :=
    0x089e) r rfl rfl
  have ⟨bAf0, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x08a2) r rfl
  have ⟨sBeq, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .beq .x6 .x0 0xa#32) (pc' :=
    0x08a6) r rfl rfl
  have ⟨jM, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x26 0xffffffbc#32) (pc' :=
    0x08aa) r rfl rfl
  have ⟨jSk, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x0 0x1a#32) (pc' :=
    0x08ac) r rfl rfl
  have ⟨bTop, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x08c0) r rfl
  have ⟨jAcc, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x26 0xffffffb6#32) (pc' :=
    0x08c4) r rfl rfl
  have ⟨bSh, r⟩ := checkXyzzSeq_split_drop (n := 8) (pc' := 0x08d8) r rfl
  have ⟨sBge, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .bge .x6 .x0 0xffffffca#32) (pc' :=
    0x08dc) r rfl rfl
  have ⟨bEp, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x08ea) r rfl
  have ⟨sRet, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x08ec) r rfl rfl
  exact ⟨checkXyzzBlock_of_seq bPre (by decide), j0, checkXyzzBlock_of_seq bAf0 (by decide),
    sBeq, jM, jSk, checkXyzzBlock_of_seq bTop (by decide), jAcc,
    checkXyzzBlock_of_seq bSh (by decide), sBge, checkXyzzBlock_of_seq bEp (by decide), sRet⟩

private theorem sgFgRetPcs_ok : checkValidRetPcs [0x089e, 0x08aa, 0x08c4] = true := by
  decide +kernel

noncomputable def sgFgShiftPcs : List (BitVec 32) := blockPcs 0x08c4 sgFgShiftSteps ++ [0x08d8#32]

noncomputable def sgFgMidPcs : List (BitVec 32) :=
  [0x08a2#32, 0x08a6#32] ++ sgMacStepPcs ++ [0x08aa#32] ++ sgFgShiftPcs

noncomputable def sgFgLastPcs : List (BitVec 32) :=
  [0x08a2#32] ++ blockPcs 0x08ac sgFgTopLoadSteps ++ [0x08c0#32] ++ sgMacAccPcs ++ sgFgShiftPcs

/-- Exact constant-time PC trace of `sg_update_fg` (`30 * n + 29` steps). -/
noncomputable def sgUpdateFgPcs (n : Nat) : List (BitVec 32) :=
  blockPcs 0x0894 sgFgPreSteps ++ [0x089a#32] ++ sgMacStepPcs ++
  blockPcs 0x089e sgFgAfter0Steps ++
  (List.range (n - 1)).flatMap (fun _ => sgFgMidPcs) ++ sgFgLastPcs ++
  blockPcs 0x08dc sgFgEpilSteps ++ [0x08ea#32]

noncomputable def sgFgShiftObs (dstAddr : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ ns 0x08c4#32, ns 0x08c6#32, ns 0x08ca#32, ns 0x08cc#32, ns 0x08d0#32
  , { pc := 0x08d2#32, memClass := .exact true dstAddr 4, status := some .stepped }
  , ns 0x08d4#32, ns 0x08d6#32, ns 0x08d8#32 ]

noncomputable def sgFgMidObs (dst sp : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x08a2#32, ns 0x08a6#32] ++
  sgMacStepObs (sp + 36#32 + BitVec.ofNat 32 (4 * (i + 1))) (sp + BitVec.ofNat 32 (4 * (i + 1))) ++
  [ns 0x08aa#32] ++ sgFgShiftObs (dst + BitVec.ofNat 32 (4 * i))

noncomputable def sgFgLastObs (dst sp : BitVec 32) (n : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let ld (pc addr : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }
  [ ns 0x08a2#32
  , ld 0x08ac#32 (sp + 36#32 + BitVec.ofNat 32 (4 * n))
  , ld 0x08ae#32 (sp + BitVec.ofNat 32 (4 * n))
  , ns 0x08b0#32, ns 0x08b4#32, ns 0x08b8#32, ns 0x08bc#32, ns 0x08c0#32 ] ++
  sgMacAccObs ++ sgFgShiftObs (dst + BitVec.ofNat 32 (4 * (n - 1)))

/-- Exact constant-time observation trace of `sg_update_fg` (`30 * n + 29` steps). -/
noncomputable def sgUpdateFgObs (dst sp : BitVec 32) (n : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x0894#32, ns 0x0896#32, ns 0x0898#32, ns 0x089a#32] ++
  sgMacStepObs (sp + 36#32) sp ++ [ns 0x089e#32, ns 0x08a0#32] ++
  (List.range (n - 1)).flatMap (sgFgMidObs dst sp) ++ sgFgLastObs dst sp n ++
  [ ns 0x08dc#32, ns 0x08e0#32, ns 0x08e2#32, ns 0x08e6#32
  , { pc := 0x08e8#32, memClass := .exact true (dst + BitVec.ofNat 32 (4 * n)) 4
      status := some .stepped }
  , ns 0x08ea#32 ]

/-! ## 3. Shift-Store Step, Mid-Loop Induction & `sg_update_fg` Headline -/

private theorem exec_bge_pc {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    (execXyzzOp clk (.bge r1 r2 off) sz fs).pc =
      if !(fs.getR r1).slt (fs.getR r2) then (fs.pc + off) &&& ~~~1#32
      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := rfl

private theorem exec_bge_eq {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    execXyzzOp clk (.bge r1 r2 off) sz fs =
      { fs with pc := (execXyzzOp clk (.bge r1 r2 off) sz fs).pc } := rfl

private theorem sg_fg_shift_step {fs : XyzzFastState}
    {rem : Nat} {prev cur dstA : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x08c4#32)
    (hx6 : fs.getR .x6 = BitVec.ofNat 32 rem) (hx7 : fs.getR .x7 = prev)
    (hx15 : fs.getR .x15 = cur) (hx10 : fs.getR .x10 = dstA)
    (hrem : rem < 16)
    (hdAl : dstA.toNat % 4 = 0) (hdLo : 0x0edc ≤ dstA.toNat) (hdHi : dstA.toNat + 4 ≤ 0x1000)
    (hclks : clks.length = 9) :
    let w := ((prev >>> 16) >>> 14) ||| (cur <<< 2)
    ∃ fs' : XyzzFastState,
      XyzzRun sgFgShiftPcs (sgFgShiftObs dstA) fs clks fs' ∧
      fs'.pc = (if rem = 0 then 0x08dc#32 else 0x08a2#32) ∧
      fs'.getR .x6 = BitVec.ofInt 32 ((rem : Int) - 1) ∧
      fs'.getR .x7 = cur ∧ fs'.getR .x10 = dstA + 4#32 ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x5 = fs.getR .x5 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
      FifosEq fs' fs ∧
      fs'.mem = fun a => if a == BitVec.ofNat 10 (dstA.toNat / 4) then w else fs.mem a := by
  intro w
  have hSplit : clks = clks.take 8 ++ [clks[8]'(by omega)] := by
    have h := (List.take_append_drop 8 clks).symm
    rwa [xyzz_drop_split1 clks 8 (by omega),
      show clks.drop (8 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil] at h
  have hEx := bv32_aligned_extract hdAl (off := 0) (by decide) (by omega)
  have hlo0 : 0x0edc ≤ (dstA + 0#32).toNat := by rw [BitVec.add_zero]; exact hdLo
  have e0 : (dstA + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstA.toNat / 4) := by
    simpa using hEx.2.2
  have hdec : BitVec.ofNat 32 rem + 0xffffffff#32 = BitVec.ofInt 32 ((rem : Int) - 1) := by
    apply BitVec.eq_of_toInt_eq
    have hr : (BitVec.ofNat 32 rem).toInt = (rem : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toInt_add, show (0xffffffff#32 : BitVec 32).toInt = -1 by decide +kernel, hr,
      BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]; omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x08c4#32 at hpc; change r6 = BitVec.ofNat 32 rem at hx6; change r7 = prev at hx7
  change r15 = cur at hx15; change r10 = dstA at hx10; subst pc0 r6 r7 r15 r10
  let fs0 : XyzzFastState :=
    ⟨0x08c4#32, ⟨r1, r2, r3, r4, r5, BitVec.ofNat 32 rem, prev, r8, r9, dstA, r11, r12, r13, r14,
      cur⟩, r26, r27, m0, f0, f1, f2, f3⟩
  have rB := xyzzRun_block_anyClks 0x08c4 sgFgShiftSteps (clks.take 8) fs0 rfl
    (by simp [sgFgShiftSteps, hclks]) rfl sgFg_certs.2.2.2.2.2.2.2.2.1
    ⟨trivial, trivial, trivial, trivial, trivial, ⟨hlo0, hEx.1, hEx.2.1⟩, trivial, trivial, trivial⟩
  obtain ⟨fs1, hfs1⟩ : ∃ s, execXyzzBlock0 sgFgShiftSteps fs0 = s := ⟨_, rfl⟩
  rw [hfs1] at rB
  have pc1 : fs1.pc = 0x08d8#32 := by
    rw [← hfs1]; exact execXyzzBlock0_pc sgFgShiftSteps 0x08c4 fs0 rfl (by decide) (by decide)
  have hx6_1 : fs1.getR .x6 = BitVec.ofNat 32 rem + 0xffffffff#32 := by rw [← hfs1]; rfl
  have hx0_1 : fs1.getR .x0 = 0#32 := rfl
  have hx7_1 : fs1.getR .x7 = 0#32 + cur := by rw [← hfs1]; rfl
  have hx10_1 : fs1.getR .x10 = dstA + 4#32 := by rw [← hfs1]; rfl
  have hm1 : fs1.mem = fun a => if a == BitVec.ofNat 10 (dstA.toNat / 4) then w else m0 a := by
    have hraw : fs1.mem = fun a => if a == (dstA + 0#32).extractLsb' 2 10 then w else m0 a := by
      rw [← hfs1]; rfl
    rw [hraw, e0]
  have h1x1 : fs1.getR .x1 = r1 := by rw [← hfs1]; rfl
  have h1x2 : fs1.getR .x2 = r2 := by rw [← hfs1]; rfl
  have h1x5 : fs1.getR .x5 = r5 := by rw [← hfs1]; rfl
  have h1x8 : fs1.getR .x8 = r8 := by rw [← hfs1]; rfl
  have h1x9 : fs1.getR .x9 = r9 := by rw [← hfs1]; rfl
  have h1x11 : fs1.getR .x11 = r11 := by rw [← hfs1]; rfl
  have h1x12 : fs1.getR .x12 = r12 := by rw [← hfs1]; rfl
  have h1f0 : fs1.f0 = f0 := by rw [← hfs1]; rfl
  have h1f1 : fs1.f1 = f1 := by rw [← hfs1]; rfl
  have h1f2 : fs1.f2 = f2 := by rw [← hfs1]; rfl
  have h1f3 : fs1.f3 = f3 := by rw [← hfs1]; rfl
  clear hfs1
  have rBr := xyzzRun_step1 0x08d8 4 (.bge .x6 .x0 0xffffffca#32) (clks[8]'(by omega)) fs1 pc1
    sgFg_certs.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBrEq : execXyzzOp (clks[8]'(by omega)) (.bge .x6 .x0 0xffffffca#32) 4 fs1 =
      { fs1 with pc := if rem = 0 then 0x08dc#32 else 0x08a2#32 } := by
    have hpcEq : (execXyzzOp (clks[8]'(by omega)) (.bge .x6 .x0 0xffffffca#32) 4 fs1).pc =
        if rem = 0 then 0x08dc#32 else 0x08a2#32 := by
      rw [exec_bge_pc, pc1, hx6_1, hx0_1, hdec]
      have hslt : (BitVec.ofInt 32 ((rem : Int) - 1)).slt 0#32 = decide (rem = 0) := by
        have hti : (BitVec.ofInt 32 ((rem : Int) - 1)).toInt = (rem : Int) - 1 := by
          rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        simp only [BitVec.slt, BitVec.toInt_zero, hti]
        by_cases h0 : rem = 0 <;> simp [h0] <;> omega
      rw [hslt]
      rw [show (0x08d8#32 + 0xffffffca#32 : BitVec 32) &&& ~~~1#32 = 0x08a2#32 by decide,
        show (0x08d8#32 + 4#32 : BitVec 32) &&& ~~~1#32 = 0x08dc#32 by decide]
      by_cases h0 : rem = 0 <;> simp [h0]
    rw [exec_bge_eq, hpcEq]
  rw [hBrEq] at rBr
  have hObsB : blockObs0 0x08c4 sgFgShiftSteps fs0 ++
      [fastOpObs 0x08d8#32 (.bge .x6 .x0 0xffffffca#32) fs1] = sgFgShiftObs dstA := by
    have h1 : blockObs0 0x08c4 sgFgShiftSteps fs0 =
        [ { pc := 0x08c4#32, memClass := .none, status := some .stepped }
        , { pc := 0x08c6#32, memClass := .none, status := some .stepped }
        , { pc := 0x08ca#32, memClass := .none, status := some .stepped }
        , { pc := 0x08cc#32, memClass := .none, status := some .stepped }
        , { pc := 0x08d0#32, memClass := .none, status := some .stepped }
        , { pc := 0x08d2#32, memClass := .exact true (dstA + 0#32) 4, status := some .stepped }
        , { pc := 0x08d4#32, memClass := .none, status := some .stepped }
        , { pc := 0x08d6#32, memClass := .none, status := some .stepped } ] := rfl
    have h2 : fastOpObs 0x08d8#32 (.bge .x6 .x0 0xffffffca#32) fs1 =
        { pc := 0x08d8#32, memClass := .none, status := some .stepped } := rfl
    rw [h1, h2, BitVec.add_zero]; rfl
  have hfull := xyzzRun_cast (rB.trans rBr) rfl hObsB hSplit.symm
  exact ⟨{ fs1 with pc := if rem = 0 then 0x08dc#32 else 0x08a2#32 }, hfull, rfl,
    hx6_1.trans hdec, hx7_1.trans (BitVec.zero_add cur), hx10_1,
    h1x1, h1x2, h1x5, h1x8, h1x9, h1x11, h1x12, ⟨h1f0, h1f1, h1f2, h1f3⟩, hm1⟩

private theorem sg_fg_mid_step {fs : XyzzFastState}
    {u v c prev : BitVec 32} {dstW n i : Nat} {m0 : BitVec 10 → BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x08a2#32)
    (hsp : fs.getR .x2 = 0x0eec#32)
    (hx8 : fs.getR .x8 = u) (hx9 : fs.getR .x9 = v) (hx5 : fs.getR .x5 = c)
    (hx7 : fs.getR .x7 = prev) (hx6 : fs.getR .x6 = BitVec.ofNat 32 (n - 1 - i))
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * (dstW + i)))
    (hx11 : fs.getR .x11 = 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 1)))
    (hx12 : fs.getR .x12 = 0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1)))
    (hi : i + 1 < n) (hn : n ≤ 8) (hdst : dstW = 955 ∨ dstW = 973)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcLo : -(2 ^ 30 : Int) ≤ c.toInt) (hcHi : c.toInt < (2 ^ 30 : Int))
    (hreadF : fs.mem (BitVec.ofNat 10 (964 + (i + 1))) = m0 (BitVec.ofNat 10 (964 + (i + 1))))
    (hreadG : fs.mem (BitVec.ofNat 10 (955 + (i + 1))) = m0 (BitVec.ofNat 10 (955 + (i + 1))))
    (hInv : (xyzzWordsVal (memReadWords fs.mem dstW i) : Int) * (2 ^ 30 : Int) +
        (2 ^ (32 * i) : Int) * (((prev.toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) +
          (2 ^ 32 : Int) * c.toInt) =
      u.toInt * (xyzzWordsVal (memReadWords m0 964 (i + 1)) : Int) +
      v.toInt * (xyzzWordsVal (memReadWords m0 955 (i + 1)) : Int))
    (hclks : clks.length = 30) :
    ∃ (fs' : XyzzFastState) (cur' c' : BitVec 32),
      XyzzRun sgFgMidPcs (sgFgMidObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 i) fs clks fs' ∧
      fs'.pc = 0x08a2#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x8 = u ∧ fs'.getR .x9 = v ∧ fs'.getR .x5 = c' ∧ fs'.getR .x7 = cur' ∧
      fs'.getR .x6 = BitVec.ofNat 32 (n - 1 - (i + 1)) ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * (dstW + (i + 1))) ∧
      fs'.getR .x11 = 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 2)) ∧
      fs'.getR .x12 = 0x0eec#32 + BitVec.ofNat 32 (4 * (i + 2)) ∧
      -(2 ^ 30 : Int) ≤ c'.toInt ∧ c'.toInt < (2 ^ 30 : Int) ∧
      (xyzzWordsVal (memReadWords fs'.mem dstW (i + 1)) : Int) * (2 ^ 30 : Int) +
        (2 ^ (32 * (i + 1)) : Int) * (((cur'.toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) +
          (2 ^ 32 : Int) * c'.toInt) =
        u.toInt * (xyzzWordsVal (memReadWords m0 964 (i + 2)) : Int) +
        v.toInt * (xyzzWordsVal (memReadWords m0 955 (i + 2)) : Int) ∧
      FifosEq fs' fs ∧
      (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (dstW + i) → fs'.mem a = fs.mem a) := by
  let cBeq := clks[0]'(by omega); let cJal := clks[1]'(by omega)
  let cMac := (clks.drop 2).take 18; let cJ := clks[20]'(by omega); let cSh := clks.drop 21
  have hSplit : clks = [cBeq] ++ [cJal] ++ cMac ++ [cJ] ++ cSh := by
    calc clks = [cBeq] ++ clks.drop 1 := by simpa [cBeq] using xyzz_drop_split1 clks 0 (by omega)
      _ = _ := by
        rw [xyzz_drop_split1 clks 1 (by omega), xyzz_drop_cut clks 2 18,
          xyzz_drop_split1 clks 20 (by omega)]; simp [cJal, cMac, cJ, cSh]
  have hne6 : BitVec.ofNat 32 (n - 1 - i) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, mf, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x08a2#32 at hpc; change r2 = 0x0eec#32 at hsp; change r8 = u at hx8
  change r9 = v at hx9; change r5 = c at hx5; change r7 = prev at hx7
  change r6 = BitVec.ofNat 32 (n - 1 - i) at hx6
  change r10 = BitVec.ofNat 32 (4 * (dstW + i)) at hx10
  change r11 = 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 1)) at hx11
  change r12 = 0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1)) at hx12
  subst pc0 r2 r8 r9 r5 r7 r6 r10 r11 r12
  let fs0 : XyzzFastState :=
    ⟨0x08a2#32, ⟨r1, 0x0eec#32, r3, r4, c, BitVec.ofNat 32 (n - 1 - i), prev, u, v,
      BitVec.ofNat 32 (4 * (dstW + i)), 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 1)),
      0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1)), r13, r14, r15⟩, r26, r27, mf, bf0, bf1, bf2, bf3⟩
  have rBeq := xyzzRun_step1 0x08a2 4 (.beq .x6 .x0 0xa#32) cBeq fs0 rfl
    sgFg_certs.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f1, hf1⟩ : ∃ s, execXyzzOp cBeq (.beq .x6 .x0 0xa#32) 4 fs0 = s := ⟨_, rfl⟩
  rw [hf1] at rBeq
  have hf1pc : f1.pc = 0x08a6#32 := by
    rw [← hf1]
    change (if (BitVec.ofNat 32 (n - 1 - i) == 0#32) = true
      then (0x08a2#32 + 0xa#32) &&& ~~~1#32 else (0x08a2#32 + 4#32) &&& ~~~1#32) = 0x08a6#32
    rw [beq_false_of_ne hne6]; decide
  have rJal := xyzzRun_step1 0x08a6 4 (.jal .x26 0xffffffbc#32) cJal f1 hf1pc
    sgFg_certs.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f2, hf2⟩ : ∃ s, execXyzzOp cJal (.jal .x26 0xffffffbc#32) 4 f1 = s := ⟨_, rfl⟩
  rw [hf2] at rJal
  have h2pc : f2.pc = 0x0862#32 := by
    rw [← hf2]; change (f1.pc + 0xffffffbc#32) &&& ~~~1#32 = 0x0862#32; rw [hf1pc]; decide
  have h2x26 : f2.getR .x26 = 0x08aa#32 := by
    rw [← hf2]; change (f1.pc + 4#32) &&& ~~~1#32 = 0x08aa#32; rw [hf1pc]; decide
  have h2x8 : f2.getR .x8 = u := by rw [← hf2, ← hf1]; rfl
  have h2x9 : f2.getR .x9 = v := by rw [← hf2, ← hf1]; rfl
  have h2x5 : f2.getR .x5 = c := by rw [← hf2, ← hf1]; rfl
  have h2x11 : f2.getR .x11 = 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [← hf2, ← hf1]; rfl
  have h2x12 : f2.getR .x12 = 0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [← hf2, ← hf1]; rfl
  have h2x1 : f2.getR .x1 = r1 := by rw [← hf2, ← hf1]; rfl
  have h2x2 : f2.getR .x2 = 0x0eec#32 := by rw [← hf2, ← hf1]; rfl
  have h2x6 : f2.getR .x6 = BitVec.ofNat 32 (n - 1 - i) := by rw [← hf2, ← hf1]; rfl
  have h2x7 : f2.getR .x7 = prev := by rw [← hf2, ← hf1]; rfl
  have h2x10 : f2.getR .x10 = BitVec.ofNat 32 (4 * (dstW + i)) := by rw [← hf2, ← hf1]; rfl
  have h2m : f2.mem = mf := by rw [← hf2, ← hf1]; rfl
  have h2f0 : f2.f0 = bf0 := by rw [← hf2, ← hf1]; rfl
  have h2f1 : f2.f1 = bf1 := by rw [← hf2, ← hf1]; rfl
  have h2f2 : f2.f2 = bf2 := by rw [← hf2, ← hf1]; rfl
  have h2f3 : f2.f3 = bf3 := by rw [← hf2, ← hf1]; rfl
  clear hf1 hf2
  have hp1Nat : (0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 1)) : BitVec 32).toNat =
      4 * (964 + (i + 1)) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x0eec#32 + 36#32 : BitVec 32).toNat = 3856 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hp2Nat : (0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1)) : BitVec 32).toNat =
      4 * (955 + (i + 1)) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  obtain ⟨f3, rMac, pc3, hSum, hcLo', hcHi', hp1', hp2', r1_3, r2_3, r6_3, r7_3, r8_3, r9_3, r10_3,
    _, _, ff3, m3⟩ := xyzz_sg_mac_step_spec (fs := f2) (u := u) (v := v) (c := c)
      (p1 := 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 1)))
      (p2 := 0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1))) (tgt := 0x08aa#32) (clks := cMac)
      h2pc h2x8 h2x9 h2x5 h2x11 h2x12 h2x26
      (by rw [hp1Nat]; omega) (by rw [hp1Nat]; omega) (by rw [hp2Nat]; omega)
      (by rw [hp2Nat]; omega) huv hcLo hcHi (validRetPc_of_check sgFgRetPcs_ok (by simp))
      (by simp [cMac, hclks])
  have rJ := xyzzRun_step1 0x08aa 2 (.jal .x0 0x1a#32) cJ f3 pc3
    sgFg_certs.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f4, hf4⟩ : ∃ s, execXyzzOp cJ (.jal .x0 0x1a#32) 2 f3 = s := ⟨_, rfl⟩
  rw [hf4] at rJ
  have h4pc : f4.pc = 0x08c4#32 := by
    rw [← hf4]; change (f3.pc + 0x1a#32) &&& ~~~1#32 = 0x08c4#32; rw [pc3]; decide
  have h4x6 : f4.getR .x6 = BitVec.ofNat 32 (n - 1 - i) := by rw [← hf4]; exact r6_3.trans h2x6
  have h4x7 : f4.getR .x7 = prev := by rw [← hf4]; exact r7_3.trans h2x7
  have h4x15 : f4.getR .x15 = f3.getR .x15 := by rw [← hf4]; rfl
  have h4x10 : f4.getR .x10 = BitVec.ofNat 32 (4 * (dstW + i)) := by
    rw [← hf4]; exact r10_3.trans h2x10
  have h4x1 : f4.getR .x1 = r1 := by rw [← hf4]; exact r1_3.trans h2x1
  have h4x2 : f4.getR .x2 = 0x0eec#32 := by rw [← hf4]; exact r2_3.trans h2x2
  have h4x5 : f4.getR .x5 = f3.getR .x5 := by rw [← hf4]; rfl
  have h4x8 : f4.getR .x8 = u := by rw [← hf4]; exact r8_3
  have h4x9 : f4.getR .x9 = v := by rw [← hf4]; exact r9_3
  have h4x11 : f4.getR .x11 = f3.getR .x11 := by rw [← hf4]; rfl
  have h4x12 : f4.getR .x12 = f3.getR .x12 := by rw [← hf4]; rfl
  have h4m : f4.mem = mf := by rw [← hf4]; exact m3.trans h2m
  have h4ff : FifosEq f4 f3 := by rw [← hf4]; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hf4
  have hdNat : (BitVec.ofNat 32 (4 * (dstW + i))).toNat = 4 * (dstW + i) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdAdd : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) =
      BitVec.ofNat 32 (4 * (dstW + i)) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  obtain ⟨f5, rSh, pc5, r6_5, r7_5, r10_5, r1_5, r2_5, r5_5, r8_5, r9_5, r11_5, r12_5, ff5, m5⟩ :=
    sg_fg_shift_step (fs := f4) (rem := n - 1 - i) (prev := prev) (cur := f3.getR .x15)
      (dstA := BitVec.ofNat 32 (4 * (dstW + i))) (clks := cSh)
      h4pc h4x6 h4x7 h4x15 h4x10 (by omega)
      (by rw [hdNat]; omega) (by rw [hdNat]; omega) (by rw [hdNat]; omega)
      (by dsimp only [cSh]; rw [List.length_drop, hclks])
  simp only [show n - 1 - i ≠ 0 by omega, ↓reduceIte] at pc5
  have hdec6 : BitVec.ofInt 32 (((n - 1 - i : Nat) : Int) - 1) =
      BitVec.ofNat 32 (n - 1 - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Int.emod_eq_of_lt (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hdstNxt : BitVec.ofNat 32 (4 * (dstW + i)) + 4#32 = BitVec.ofNat 32 (4 * (dstW + (i + 1))) :=
    by
    rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]; congr 1
  have hm5' : f5.mem = fun a => if a == BitVec.ofNat 10 (dstW + i) then
      (((prev >>> 16) >>> 14) ||| (f3.getR .x15 <<< 2)) else mf a := by
    rw [m5, h4m,
      show (BitVec.ofNat 32 (4 * (dstW + i))).toNat / 4 = dstW + i by rw [hdNat]; omega]
  have hBeqO : fastOpObs 0x08a2#32 (.beq .x6 .x0 0xa#32) fs0 =
      { pc := 0x08a2#32, memClass := .none, status := some .stepped } := rfl
  have hJalO : fastOpObs 0x08a6#32 (.jal .x26 0xffffffbc#32) f1 =
      { pc := 0x08a6#32, memClass := .none, status := some .stepped } := rfl
  have hJO : fastOpObs 0x08aa#32 (.jal .x0 0x1a#32) f3 =
      { pc := 0x08aa#32, memClass := .none, status := some .stepped } := rfl
  rw [hBeqO] at rBeq; rw [hJalO] at rJal; rw [hJO] at rJ
  have hfull : XyzzRun sgFgMidPcs (sgFgMidObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 i) fs0 clks
    f5 :=
    xyzzRun_cast ((((rBeq.trans rJal).trans rMac).trans rJ).trans rSh)
      (by unfold sgFgMidPcs; simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by unfold sgFgMidObs; rw [hdAdd]; simp only [List.append_assoc, List.cons_append,
          List.nil_append])
      hSplit.symm
  have hRdSame : memReadWords f5.mem dstW i = memReadWords mf dstW i :=
    memReadWords_congr_fg fun k hk => by
      rw [hm5']
      have hne := bv10_ofNat_ne_of_lt (a := dstW + k) (b := dstW + i)
        (by rcases hdst with rfl | rfl <;> omega) (by rcases hdst with rfl | rfl <;> omega)
        (by omega)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hInvNext : (xyzzWordsVal (memReadWords f5.mem dstW (i + 1)) : Int) * (2 ^ 30 : Int) +
      (2 ^ (32 * (i + 1)) : Int) * ((((f3.getR .x15).toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) +
        (2 ^ 32 : Int) * (f3.getR .x5).toInt) =
      u.toInt * (xyzzWordsVal (memReadWords m0 964 (i + 2)) : Int) +
      v.toInt * (xyzzWordsVal (memReadWords m0 955 (i + 2)) : Int) := by
    rw [mem_memReadWords_succ, hRdSame, hm5']
    simp only [beq_self_eq_true, ↓reduceIte, bv32_shift_combine_unsigned]
    rw [mem_memReadWords_succ m0 964 (i + 1), mem_memReadWords_succ m0 955 (i + 1)]
    have hxEq : f2.mem (BitVec.ofNat 10 ((0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i +
      1))).toNat / 4)) =
        m0 (BitVec.ofNat 10 (964 + (i + 1))) := by
      rw [h2m, hp1Nat, show 4 * (964 + (i + 1)) / 4 = 964 + (i + 1) by omega]
      exact hreadF
    have hyEq : f2.mem (BitVec.ofNat 10 ((0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1))).toNat / 4)) =
        m0 (BitVec.ofNat 10 (955 + (i + 1))) := by
      rw [h2m, hp2Nat, show 4 * (955 + (i + 1)) / 4 = 955 + (i + 1) by omega]
      exact hreadG
    rw [hxEq, hyEq] at hSum
    have hpow : (2 ^ (32 * (i + 1)) : Int) = (2 ^ (32 * i) : Int) * (2 ^ 32 : Int) := by
      rw [show 32 * (i + 1) = 32 * i + 32 by omega, Int.pow_add]
    have hcurSplit : ((f3.getR .x15).toNat : Int) =
        (((f3.getR .x15).toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) +
        (((f3.getR .x15).toNat % 2 ^ 30 : Nat) : Int) := by omega
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_add, Int.natCast_mul,
      Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl,
      hpow]
    generalize (2 ^ (32 * i) : Int) = P at hInv ⊢
    grobner
  dsimp only [FifosEq] at ff3; rw [h2f0, h2f1, h2f2, h2f3] at ff3
  exact ⟨f5, f3.getR .x15, f3.getR .x5, hfull, pc5,
    r2_5.trans h4x2, r1_5.trans h4x1, r8_5.trans h4x8, r9_5.trans h4x9, r5_5.trans h4x5, r7_5,
    r6_5.trans hdec6, r10_5.trans hdstNxt,
    r11_5.trans (h4x11.trans (hp1'.trans (bv32_add4_ofNat (0x0eec#32 + 36#32) (i + 1)))),
    r12_5.trans (h4x12.trans (hp2'.trans (bv32_add4_ofNat 0x0eec#32 (i + 1)))),
    hcLo', hcHi', hInvNext,
    ⟨ff5.1.trans (h4ff.1.trans ff3.1), ff5.2.1.trans (h4ff.2.1.trans ff3.2.1),
     ff5.2.2.1.trans (h4ff.2.2.1.trans ff3.2.2.1), ff5.2.2.2.trans (h4ff.2.2.2.trans ff3.2.2.2)⟩,
    fun a ha => by rw [hm5']; simp [beq_false_of_ne ha]⟩

private theorem sg_fg_mid_loop {dstW n : Nat} (hn : 1 ≤ n) (hn8 : n ≤ 8)
    (hdst : dstW = 955 ∨ dstW = 973) (m0 : BitVec 10 → BitVec 32) :
    ∀ k : Nat, k < n →
    ∀ {fs : XyzzFastState} {u v c prev : BitVec 32} {clks : List (BitVec 30)},
      fs.pc = 0x08a2#32 → fs.getR .x2 = 0x0eec#32 →
      fs.getR .x8 = u → fs.getR .x9 = v → fs.getR .x5 = c → fs.getR .x7 = prev →
      fs.getR .x6 = BitVec.ofNat 32 (n - 1) →
      fs.getR .x10 = BitVec.ofNat 32 (4 * dstW) →
      fs.getR .x11 = 0x0eec#32 + 36#32 + 4#32 →
      fs.getR .x12 = 0x0eec#32 + 4#32 →
      u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30 →
      -(2 ^ 30 : Int) ≤ c.toInt → c.toInt < (2 ^ 30 : Int) →
      fs.mem = m0 →
      (((prev.toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) + (2 ^ 32 : Int) * c.toInt) =
        u.toInt * (xyzzWordsVal (memReadWords m0 964 1) : Int) +
        v.toInt * (xyzzWordsVal (memReadWords m0 955 1) : Int) →
      clks.length = 30 * k →
      ∃ (fs' : XyzzFastState) (cur' c' : BitVec 32),
        XyzzRun ((List.range k).flatMap fun _ => sgFgMidPcs)
          ((List.range k).flatMap (sgFgMidObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32)) fs clks fs' ∧
        fs'.pc = 0x08a2#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x1 = fs.getR .x1 ∧
        fs'.getR .x8 = u ∧ fs'.getR .x9 = v ∧ fs'.getR .x5 = c' ∧ fs'.getR .x7 = cur' ∧
        fs'.getR .x6 = BitVec.ofNat 32 (n - 1 - k) ∧
        fs'.getR .x10 = BitVec.ofNat 32 (4 * (dstW + k)) ∧
        fs'.getR .x11 = 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (k + 1)) ∧
        fs'.getR .x12 = 0x0eec#32 + BitVec.ofNat 32 (4 * (k + 1)) ∧
        -(2 ^ 30 : Int) ≤ c'.toInt ∧ c'.toInt < (2 ^ 30 : Int) ∧
        (xyzzWordsVal (memReadWords fs'.mem dstW k) : Int) * (2 ^ 30 : Int) +
          (2 ^ (32 * k) : Int) * (((cur'.toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) +
            (2 ^ 32 : Int) * c'.toInt) =
          u.toInt * (xyzzWordsVal (memReadWords m0 964 (k + 1)) : Int) +
          v.toInt * (xyzzWordsVal (memReadWords m0 955 (k + 1)) : Int) ∧
        FifosEq fs' fs ∧ MemPresOutside dstW (dstW + k) fs'.mem m0 := by
  intro k hk
  induction k with
  | zero =>
    intro fs u v c prev clks hpc hsp hx8 hx9 hx5 hx7 hx6 hx10 hx11 hx12 huv hcLo hcHi hm0 hInv hclks
    cases clks with
    | cons _ _ => simp at hclks
    | nil =>
      refine ⟨fs, prev, c, XyzzRun.refl fs, hpc, hsp, rfl, hx8, hx9, hx5, hx7,
        by simpa using hx6, by simpa using hx10, by simpa using hx11, by simpa using hx12,
        hcLo, hcHi, by simpa [memReadWords, xyzzWordsVal] using hInv,
        ⟨rfl, rfl, rfl, rfl⟩, hm0 ▸ MemPresOutside.refl _ _ _⟩
  | succ k ih =>
    intro fs u v c prev clks hpc hsp hx8 hx9 hx5 hx7 hx6 hx10 hx11 hx12 huv hcLo hcHi hm0 hInv hclks
    let c0 := clks.take (30 * k); let c1 := clks.drop (30 * k)
    have hSplit : clks = c0 ++ c1 := (List.take_append_drop (30 * k) clks).symm
    obtain ⟨f1, cur1, c1v, r0, pc1, sp1, r1_1, r8_1, r9_1, r5_1, r7_1, r6_1, r10_1, r11_1, r12_1,
      hcLo1, hcHi1, hInv1, ff1, hpres1⟩ :=
      ih (by omega) (clks := c0) hpc hsp hx8 hx9 hx5 hx7 hx6 hx10 hx11 hx12 huv hcLo hcHi hm0 hInv
        (by dsimp only [c0]; rw [List.length_take, hclks]; omega)
    have hreadF : f1.mem (BitVec.ofNat 10 (964 + (k + 1))) = m0 (BitVec.ofNat 10 (964 + (k + 1))) :=
      hpres1 _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hdst with rfl | rfl <;> omega)
    have hreadG : f1.mem (BitVec.ofNat 10 (955 + (k + 1))) = m0 (BitVec.ofNat 10 (955 + (k + 1))) :=
      hpres1 _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hdst with rfl | rfl <;> omega)
    obtain ⟨f2, cur2, c2v, r1, pc2, sp2, r1_2, r8_2, r9_2, r5_2, r7_2, r6_2, r10_2, r11_2, r12_2,
      hcLo2, hcHi2, hInv2, ff2, hpres2⟩ :=
      sg_fg_mid_step (fs := f1) (dstW := dstW) (n := n) (i := k) (m0 := m0) (clks := c1)
        pc1 sp1 r8_1 r9_1 r5_1 r7_1 r6_1 r10_1 r11_1 r12_1 (by omega) hn8 hdst huv hcLo1 hcHi1
        hreadF hreadG hInv1 (by dsimp only [c1]; rw [List.length_drop, hclks]; omega)
    have hfull : XyzzRun ((List.range (k + 1)).flatMap fun _ => sgFgMidPcs)
        ((List.range (k +
          1)).flatMap (sgFgMidObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32)) fs clks f2 :=
      xyzzRun_cast (r0.trans r1)
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton])
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]) hSplit.symm
    refine ⟨f2, cur2, c2v, hfull, pc2, sp2, r1_2.trans r1_1, r8_2, r9_2, r5_2, r7_2, r6_2,
      r10_2, r11_2, r12_2, hcLo2, hcHi2, hInv2,
      ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
       ff2.2.2.2.trans ff1.2.2.2⟩, fun a ha => ?_⟩
    have hne : a ≠ BitVec.ofNat 10 (dstW + k) := fun h => by
      subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    exact (hpres2 a hne).trans (hpres1 a (by omega))

private theorem sg_fg_last_and_epil {fs : XyzzFastState}
    {u v c prev ra : BitVec 32} {dstW n : Nat} {m0 : BitVec 10 → BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x08a2#32) (hsp : fs.getR .x2 = 0x0eec#32) (hra : fs.getR .x1 = ra)
    (hx8 : fs.getR .x8 = u) (hx9 : fs.getR .x9 = v) (hx5 : fs.getR .x5 = c)
    (hx7 : fs.getR .x7 = prev) (hx6 : fs.getR .x6 = 0#32)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * (dstW + (n - 1))))
    (hx11 : fs.getR .x11 = 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n))
    (hx12 : fs.getR .x12 = 0x0eec#32 + BitVec.ofNat 32 (4 * n))
    (hn : 1 ≤ n) (hn8 : n ≤ 8) (hdst : dstW = 955 ∨ dstW = 973)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcLo : -(2 ^ 30 : Int) ≤ c.toInt) (hcHi : c.toInt < (2 ^ 30 : Int))
    (hpres0 : MemPresOutside dstW (dstW + (n - 1)) fs.mem m0)
    (hInv : (xyzzWordsVal (memReadWords fs.mem dstW (n - 1)) : Int) * (2 ^ 30 : Int) +
        (2 ^ (32 * (n - 1)) : Int) * (((prev.toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) +
          (2 ^ 32 : Int) * c.toInt) =
      u.toInt * (xyzzWordsVal (memReadWords m0 964 n) : Int) +
      v.toInt * (xyzzWordsVal (memReadWords m0 955 n) : Int))
    (hOutLo : -(2 ^ (32 * (n + 1) - 1) : Int) * (2 ^ 30 : Int) ≤
      u.toInt * memSignedVal m0 964 n + v.toInt * memSignedVal m0 955 n)
    (hOutHi : u.toInt * memSignedVal m0 964 n + v.toInt * memSignedVal m0 955 n <
      (2 ^ (32 * (n + 1) - 1) : Int) * (2 ^ 30 : Int))
    (hret : ValidRetPc ra) (hclks : clks.length = 35) :
    ∃ fs' : XyzzFastState,
      XyzzRun (sgFgLastPcs ++ blockPcs 0x08dc sgFgEpilSteps ++ [0x08ea#32])
        (sgFgLastObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 n ++
         [ { pc := 0x08dc#32, memClass := .none, status := some .stepped }
         , { pc := 0x08e0#32, memClass := .none, status := some .stepped }
         , { pc := 0x08e2#32, memClass := .none, status := some .stepped }
         , { pc := 0x08e6#32, memClass := .none, status := some .stepped }
         , { pc := 0x08e8#32,
             memClass := .exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)) 4
             status := some .stepped }
         , { pc := 0x08ea#32, memClass := .none, status := some .stepped } ]) fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧
      fs'.getR .x8 = u ∧ fs'.getR .x9 = v ∧
      fs'.getR .x15 = fs'.mem (BitVec.ofNat 10 (dstW + n)) ∧
      memSignedVal fs'.mem dstW n * (2 ^ 30 : Int) =
        u.toInt * memSignedVal m0 964 n + v.toInt * memSignedVal m0 955 n ∧
      FifosEq fs' fs ∧ MemPresOutside dstW (dstW + n + 1) fs'.mem m0 := by
  let cBeq := clks[0]'(by omega); let cTop := (clks.drop 1).take 6
  let cJal := clks[7]'(by omega); let cAcc := (clks.drop 8).take 12
  let cSh := (clks.drop 20).take 9; let cEp := (clks.drop 29).take 5; let cRt := clks[34]'(by omega)
  have hSplit : clks = [cBeq] ++ cTop ++ [cJal] ++ cAcc ++ cSh ++ cEp ++ [cRt] := by
    calc clks = [cBeq] ++ clks.drop 1 := by simpa [cBeq] using xyzz_drop_split1 clks 0 (by omega)
      _ = _ := by
        rw [xyzz_drop_cut clks 1 6, xyzz_drop_split1 clks 7 (by omega), xyzz_drop_cut clks 8 12,
          xyzz_drop_cut clks 20 9, xyzz_drop_cut clks 29 5, xyzz_drop_split1 clks 34 (by omega),
          show clks.drop (34 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cTop, cJal, cAcc, cSh, cEp, cRt]
  have hp1Nat : (0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) : BitVec 32).toNat = 4 * (964 + n) :=
    by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x0eec#32 + 36#32 : BitVec 32).toNat = 3856 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hp2Nat : (0x0eec#32 + BitVec.ofNat 32 (4 * n) : BitVec 32).toNat = 4 * (955 + n) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hEx1 := bv32_aligned_extract
    (show (0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) : BitVec 32).toNat % 4 =
      0 by rw [hp1Nat]; omega)
    (off := 0) (by decide) (by rw [hp1Nat]; omega)
  have hEx2 := bv32_aligned_extract
    (show (0x0eec#32 + BitVec.ofNat 32 (4 * n) : BitVec 32).toNat % 4 = 0 by rw [hp2Nat]; omega)
    (off := 0) (by decide) (by rw [hp2Nat]; omega)
  have e1 : (0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (964 + n) := by
    rw [hEx1.2.2, hp1Nat, show 4 * (964 + n) / 4 + 0 / 4 = 964 + n by omega]
  have e2 : (0x0eec#32 + BitVec.ofNat 32 (4 * n) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (955 + n) := by
    rw [hEx2.2.2, hp2Nat, show 4 * (955 + n) / 4 + 0 / 4 = 955 + n by omega]
  have hreadF : fs.mem (BitVec.ofNat 10 (964 + n)) = m0 (BitVec.ofNat 10 (964 + n)) :=
    hpres0 _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hdst with rfl | rfl <;> omega)
  have hreadG : fs.mem (BitVec.ofNat 10 (955 + n)) = m0 (BitVec.ofNat 10 (955 + n)) :=
    hpres0 _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hdst with rfl | rfl <;> omega)
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, mf, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x08a2#32 at hpc; change r2 = 0x0eec#32 at hsp; change r1 = ra at hra
  change r8 = u at hx8; change r9 = v at hx9; change r5 = c at hx5; change r7 = prev at hx7
  change r6 = 0#32 at hx6; change r10 = BitVec.ofNat 32 (4 * (dstW + (n - 1))) at hx10
  change r11 = 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) at hx11
  change r12 = 0x0eec#32 + BitVec.ofNat 32 (4 * n) at hx12
  subst pc0 r2 r1 r8 r9 r5 r7 r6 r10 r11 r12
  let fs0 : XyzzFastState :=
    ⟨0x08a2#32, ⟨ra, 0x0eec#32, r3, r4, c, 0#32, prev, u, v, BitVec.ofNat 32 (4 * (dstW + (n - 1))),
      0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n), 0x0eec#32 + BitVec.ofNat 32 (4 * n),
      r13, r14, r15⟩, r26, r27, mf, bf0, bf1, bf2, bf3⟩
  have rBeq := xyzzRun_step1 0x08a2 4 (.beq .x6 .x0 0xa#32) cBeq fs0 rfl
    sgFg_certs.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let f1 := execXyzzOp cBeq (.beq .x6 .x0 0xa#32) 4 fs0
  have pc1 : f1.pc = 0x08ac#32 := by
    change (if (0#32 == 0#32) = true then (0x08a2#32 + 0xa#32) &&& ~~~1#32
      else (0x08a2#32 + 4#32) &&& ~~~1#32) = 0x08ac#32
    decide
  have rTop := xyzzRun_block_anyClks 0x08ac sgFgTopLoadSteps cTop f1 pc1
    (by simp [cTop, sgFgTopLoadSteps, hclks]) rfl sgFg_certs.2.2.2.2.2.2.1
    ⟨⟨hEx1.1, hEx1.2.1⟩, ⟨hEx2.1, hEx2.2.1⟩, trivial, trivial, trivial, trivial, trivial⟩
  let f2 := execXyzzBlock0 sgFgTopLoadSteps f1
  have pc2 : f2.pc = 0x08c0#32 :=
    execXyzzBlock0_pc sgFgTopLoadSteps 0x08ac f1 pc1 (by decide) (by decide)
  let xf := m0 (BitVec.ofNat 10 (964 + n)); let yg := m0 (BitVec.ofNat 10 (955 + n))
  have hObsTop : blockObs0 0x08ac sgFgTopLoadSteps f1 =
      [ { pc := 0x08ac#32, memClass :=
          classifyXyzzMemAccess (some (false, 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n), 4)),
          status := some .stepped }
      , { pc := 0x08ae#32, memClass :=
          classifyXyzzMemAccess (some (false, 0x0eec#32 + BitVec.ofNat 32 (4 * n), 4)),
          status := some .stepped }
      , { pc := 0x08b0#32, memClass := .none, status := some .stepped }
      , { pc := 0x08b4#32, memClass := .none, status := some .stepped }
      , { pc := 0x08b8#32, memClass := .none, status := some .stepped }
      , { pc := 0x08bc#32, memClass := .none, status := some .stepped } ] := by
    change [XyzzObsStepClass.mk 0x08ac#32
        (classifyXyzzMemAccess (some (false, 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) + 0#32,
          4))) _,
      XyzzObsStepClass.mk 0x08ae#32
        (classifyXyzzMemAccess (some (false, 0x0eec#32 + BitVec.ofNat 32 (4 * n) + 0#32, 4))) _,
      _, _, _, _] = _
    rw [BitVec.add_zero, BitVec.add_zero]; rfl
  have rJal := xyzzRun_step1 0x08c0 4 (.jal .x26 0xffffffb6#32) cJal f2 pc2
    sgFg_certs.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let f3 := execXyzzOp cJal (.jal .x26 0xffffffb6#32) 4 f2
  let S : Int := u.toInt * xf.toInt + v.toInt * yg.toInt + c.toInt
  have hS_eq : ((u * xf).toNat : Int) +
      (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (u.signExtend 64 * xf.signExtend 64)).toInt +
      (((v * yg).toNat : Int) +
        (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (v.signExtend 64 * yg.signExtend 64)).toInt) +
      c.toInt = S := by rw [mul_mulh_exact u xf, mul_mulh_exact v yg]
  have hS_bd : -(2 ^ 62 : Int) ≤ S ∧ S < (2 ^ 62 : Int) := by
    have hxf : xf.toInt.natAbs ≤ 2 ^ 31 := by have := xf.le_toInt; have := xf.toInt_lt; omega
    have hyg : yg.toInt.natAbs ≤ 2 ^ 31 := by have := yg.le_toInt; have := yg.toInt_lt; omega
    have := Nat.mul_le_mul_left u.toInt.natAbs hxf; have := Nat.mul_le_mul_left v.toInt.natAbs hyg
    have h3 := Nat.mul_le_mul_right (2 ^ 31) huv; rw [Nat.add_mul] at h3
    have : (u.toInt * xf.toInt).natAbs + (v.toInt * yg.toInt).natAbs ≤ 2 ^ 30 * 2 ^ 31 := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; omega
    dsimp only [S]; omega
  obtain ⟨f4, rAcc, pc4, hSum, hcLo', hcHi', _, _, r1_4, r2_4, r6_4, r7_4, r8_4, r9_4, r10_4, _, _,
    ff4, m4⟩ :=
    xyzz_sg_mac_acc_spec (fs := f3) (c := c) (p1 := 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n))
      (p2 := 0x0eec#32 + BitVec.ofNat 32 (4 * n)) (tgt := 0x08c4#32) (clks := cAcc)
      (by change (f2.pc + 0xffffffb6#32) &&& ~~~1#32 = 0x0876#32; rw [pc2]; decide)
      (by change u * mf ((0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) + 0#32).extractLsb' 2 10) =
            u * xf
          rw [e1]; exact congrArg (u * ·) hreadF)
      (by change Kraken.RISCV.rvMulh u
            (mf ((0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) + 0#32).extractLsb' 2 10)) = _
          rw [e1]; exact congrArg (Kraken.RISCV.rvMulh u) hreadF)
      (by change v * mf ((0x0eec#32 + BitVec.ofNat 32 (4 * n) + 0#32).extractLsb' 2 10) = v * yg
          rw [e2]; exact congrArg (v * ·) hreadG)
      (by change Kraken.RISCV.rvMulh v
            (mf ((0x0eec#32 + BitVec.ofNat 32 (4 * n) + 0#32).extractLsb' 2 10)) = _
          rw [e2]; exact congrArg (Kraken.RISCV.rvMulh v) hreadG)
      rfl rfl rfl (by change (f2.pc + 4#32) &&& ~~~1#32 = 0x08c4#32; rw [pc2]; decide)
      (validRetPc_of_check sgFgRetPcs_ok (by simp)) hS_eq hS_bd.1 hS_bd.2 (by simp [cAcc, hclks])
  have hdNat : (BitVec.ofNat 32 (4 * (dstW + (n - 1)))).toNat = 4 * (dstW + (n - 1)) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdAdd : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (n - 1)) =
      BitVec.ofNat 32 (4 * (dstW + (n - 1))) := by rw [← BitVec.ofNat_add]; congr 1; omega
  obtain ⟨f5, rSh, pc5, _, r7_5, r10_5, r1_5, r2_5, r5_5, r8_5, r9_5, _, _, ff5, m5⟩ :=
    sg_fg_shift_step (fs := f4) (rem := 0) (prev := prev) (cur := f4.getR .x15)
      (dstA := BitVec.ofNat 32 (4 * (dstW + (n - 1)))) (clks := cSh) pc4
      (r6_4.trans (rfl : f3.getR .x6 = 0#32)) (r7_4.trans (rfl : f3.getR .x7 = prev)) rfl
      (r10_4.trans (rfl : f3.getR .x10 = _)) (by decide)
      (by rw [hdNat]; omega) (by rw [hdNat]; omega) (by rw [hdNat]; omega) (by simp [cSh, hclks])
  simp only [↓reduceIte] at pc5
  have hdNxt : BitVec.ofNat 32 (4 * (dstW + (n - 1))) + 4#32 =
      BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n) := by
    rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]; congr 1; omega
  have hdNNat : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)).toNat = 4 * (dstW + n) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hExN := bv32_aligned_extract
    (show (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)).toNat % 4 =
      0 by rw [hdNNat]; omega)
    (off := 0) (by decide) (by rw [hdNNat]; omega)
  have hloN : 0x0edc ≤ (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n) + 0#32).toNat := by
    rw [BitVec.add_zero, hdNNat]; omega
  have eN : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (dstW + n) := by
    rw [hExN.2.2, hdNNat, show 4 * (dstW + n) / 4 + 0 / 4 = dstW + n by omega]
  rw [hdNxt] at r10_5
  have hr1_5' : f5.getR .x1 = ra := r1_5.trans (r1_4.trans (rfl : f3.getR .x1 = ra))
  have hr2_5' : f5.getR .x2 = 0x0eec#32 := r2_5.trans (r2_4.trans (rfl : f3.getR .x2 = 0x0eec#32))
  have hr8_5' : f5.getR .x8 = u := r8_5.trans (r8_4.trans (rfl : f3.getR .x8 = u))
  have hr9_5' : f5.getR .x9 = v := r9_5.trans (r9_4.trans (rfl : f3.getR .x9 = v))
  have hm5' : f5.mem = fun a => if a == BitVec.ofNat 10 (dstW + (n - 1)) then
      (((prev >>> 16) >>> 14) ||| ((f4.getR .x15) <<< 2)) else mf a := by
    rw [m5, m4, show f3.mem = mf from rfl,
      show (BitVec.ofNat 32 (4 * (dstW + (n - 1)))).toNat / 4 = dstW + (n - 1) by rw [hdNat]; omega]
  have h3f0 : f3.f0 = bf0 := rfl; have h3f1 : f3.f1 = bf1 := rfl
  have h3f2 : f3.f2 = bf2 := rfl; have h3f3 : f3.f3 = bf3 := rfl
  dsimp only [FifosEq] at ff4; rw [h3f0, h3f1, h3f2, h3f3] at ff4
  have ff5' : FifosEq f5 fs0 :=
    ⟨ff5.1.trans ff4.1, ff5.2.1.trans ff4.2.1, ff5.2.2.1.trans ff4.2.2.1, ff5.2.2.2.trans ff4.2.2.2⟩
  obtain ⟨cur4, hcur4⟩ : ∃ x, f4.getR .x15 = x := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ x, f4.getR .x5 = x := ⟨_, rfl⟩
  rw [hcur4] at r7_5 hSum hm5'; rw [hc4] at r5_5 hSum
  rcases f5 with ⟨pc5_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq, qf0, qf1, qf2, qf3⟩
  change pc5_ = 0x08dc#32 at pc5; change q1 = ra at hr1_5'; change q2 = 0x0eec#32 at hr2_5'
  change q8 = u at hr8_5'; change q9 = v at hr9_5'; change q5 = c4 at r5_5; change q7 = cur4 at r7_5
  change q10 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n) at r10_5
  subst pc5_ q1 q2 q8 q9 q5 q7 q10
  let f5' : XyzzFastState :=
    ⟨0x08dc#32, ⟨ra, 0x0eec#32, q3, q4, c4, q6, cur4, u, v,
      BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n), q11, q12, q13, q14, q15⟩,
      q26, q27, mq, qf0, qf1, qf2, qf3⟩
  have rEp := xyzzRun_block_anyClks 0x08dc sgFgEpilSteps cEp f5' rfl
    (by simp [cEp, sgFgEpilSteps, hclks]) rfl sgFg_certs.2.2.2.2.2.2.2.2.2.2.1
    ⟨trivial, trivial, trivial, trivial, ⟨hloN, hExN.1, hExN.2.1⟩, trivial⟩
  obtain ⟨f6, hf6⟩ : ∃ s, execXyzzBlock0 sgFgEpilSteps f5' = s := ⟨_, rfl⟩
  rw [hf6] at rEp
  have pc6 : f6.pc = 0x08ea#32 := by
    rw [← hf6]; exact execXyzzBlock0_pc sgFgEpilSteps 0x08dc f5' rfl (by decide) (by decide)
  have hObsEp : blockObs0 0x08dc sgFgEpilSteps f5' =
      [ { pc := 0x08dc#32, memClass := .none, status := some .stepped }
      , { pc := 0x08e0#32, memClass := .none, status := some .stepped }
      , { pc := 0x08e2#32, memClass := .none, status := some .stepped }
      , { pc := 0x08e6#32, memClass := .none, status := some .stepped }
      , { pc := 0x08e8#32,
          memClass := .exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)) 4
          status := some .stepped } ] := by
    change [_, _, _, _, XyzzObsStepClass.mk 0x08e8#32
      (.exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n) + 0#32) 4) _] = _
    rw [BitVec.add_zero]; rfl
  let wTop := ((cur4 >>> 16) >>> 14) ||| (c4 <<< 2)
  have hm6 : f6.mem = fun a => if a == BitVec.ofNat 10 (dstW + n) then wTop else mq a := by
    rw [← hf6]; funext a
    change (if a == (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n) + 0#32).extractLsb' 2 10
      then wTop else mq a) = _
    rw [eN]
  have h6x1 : f6.getR .x1 = ra := by rw [← hf6]; rfl
  have h6x2 : f6.getR .x2 = 0x0eec#32 := by rw [← hf6]; rfl
  have h6x8 : f6.getR .x8 = u := by rw [← hf6]; rfl
  have h6x9 : f6.getR .x9 = v := by rw [← hf6]; rfl
  have h6x15 : f6.getR .x15 = wTop := by rw [← hf6]; rfl
  have h6ff : FifosEq f6 f5' := by rw [← hf6]; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hf6
  have rRt := xyzzRun_jr_eq (fs := f6) (r := .x1) (tgt := ra) (clk := cRt) pc6 h6x1 hret
    sgFg_certs.2.2.2.2.2.2.2.2.2.2.2
  have hBeqO : fastOpObs 0x08a2#32 (.beq .x6 .x0 0xa#32) fs0 =
      { pc := 0x08a2#32, memClass := .none, status := some .stepped } := rfl
  have hJalO : fastOpObs 0x08c0#32 (.jal .x26 0xffffffb6#32) f2 =
      { pc := 0x08c0#32, memClass := .none, status := some .stepped } := rfl
  rw [hBeqO] at rBeq; rw [hJalO] at rJal
  have hfull : XyzzRun (sgFgLastPcs ++ blockPcs 0x08dc sgFgEpilSteps ++ [0x08ea#32])
      (sgFgLastObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 n ++
       [ { pc := 0x08dc#32, memClass := .none, status := some .stepped }
       , { pc := 0x08e0#32, memClass := .none, status := some .stepped }
       , { pc := 0x08e2#32, memClass := .none, status := some .stepped }
       , { pc := 0x08e6#32, memClass := .none, status := some .stepped }
       , { pc := 0x08e8#32,
           memClass := .exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)) 4
           status := some .stepped }
       , { pc := 0x08ea#32, memClass := .none, status := some .stepped } ]) fs0 clks
         { f6 with pc := ra } :=
    xyzzRun_cast ((((((rBeq.trans rTop).trans rJal).trans rAcc).trans rSh).trans rEp).trans rRt)
      (by simp only [sgFgLastPcs, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsTop, hObsEp]; simp only [sgFgLastObs, hdAdd, List.append_assoc,
            List.cons_append, List.nil_append]) hSplit.symm
  have hLoEq : xyzzWordsVal (memReadWords f6.mem dstW n) =
      xyzzWordsVal (memReadWords mf dstW (n - 1)) +
        2 ^ (32 * (n - 1)) * (((prev >>> 16) >>> 14) ||| (cur4 <<< 2)).toNat := by
    conv => lhs; rw [show n = (n - 1) + 1 by omega, mem_memReadWords_succ]
    have hpre : memReadWords f6.mem dstW (n - 1) = memReadWords mf dstW (n - 1) :=
      memReadWords_congr_fg fun k hk => by
        have h1 := bv10_ofNat_ne_of_lt (a := dstW + k) (b := dstW + n)
          (by rcases hdst with rfl | rfl <;> omega) (by rcases hdst with rfl | rfl <;> omega)
          (by omega)
        have h2 := bv10_ofNat_ne_of_lt (a := dstW + k) (b := dstW + (n - 1))
          (by rcases hdst with rfl | rfl <;> omega) (by rcases hdst with rfl | rfl <;> omega)
          (by omega)
        rw [hm6]; simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        rw [show mq (BitVec.ofNat 10 (dstW + k)) = _ from congrFun hm5' _]
        simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
    have hlast : f6.mem (BitVec.ofNat 10 (dstW + (n - 1))) =
      (((prev >>> 16) >>> 14) ||| (cur4 <<< 2)) := by
      have h1 := bv10_ofNat_ne_of_lt (a := dstW + (n - 1)) (b := dstW + n)
        (by rcases hdst with rfl | rfl <;> omega) (by rcases hdst with rfl | rfl <;> omega)
        (by omega)
      rw [hm6]; simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
      rw [show mq (BitVec.ofNat 10 (dstW + (n - 1))) = _ from congrFun hm5' _]; simp
    rw [hpre, hlast]
  have hTotEq : (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) * (2 ^ 30 : Int) +
      (2 ^ (32 * n) : Int) * (((cur4.toNat / 2 ^ 30 : Nat) : Int) + 4 * c4.toInt) * (2 ^ 30 : Int) =
      u.toInt * memSignedVal m0 964 n + v.toInt * memSignedVal m0 955 n := by
    rw [hLoEq, bv32_shift_combine_unsigned]; unfold memSignedVal
    have hpow : (2 ^ (32 * n) : Int) = (2 ^ (32 * (n - 1)) : Int) * (2 ^ 32 : Int) := by
      rw [← Int.pow_add]; congr 1; omega
    have hcurSplit : (cur4.toNat : Int) =
        ((cur4.toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) +
        ((cur4.toNat % 2 ^ 30 : Nat) : Int) := by omega
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl, hpow]
    change _ = u.toInt * ((xyzzWordsVal (memReadWords m0 964 n) : Int) +
      (2 ^ (32 * (n - 1)) : Int) * (2 ^ 32 : Int) * xf.toInt) +
      v.toInt * ((xyzzWordsVal (memReadWords m0 955 n) : Int) +
      (2 ^ (32 * (n - 1)) : Int) * (2 ^ 32 : Int) * yg.toInt)
    generalize (2 ^ (32 * (n - 1)) : Int) = P at hInv ⊢
    grobner
  have hTopFits : -(2 ^ 31 : Int) ≤ ((cur4.toNat / 2 ^ 30 : Nat) : Int) + 4 * c4.toInt ∧
      ((cur4.toNat / 2 ^ 30 : Nat) : Int) + 4 * c4.toInt < (2 ^ 31 : Int) := by
    have hloLt : (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) < (2 ^ (32 * n) : Int) := by
      have hlt := xyzzWordsVal_lt (memReadWords f6.mem dstW n)
      rw [memReadWords_length] at hlt; exact_mod_cast hlt
    have hloNn : (0 : Int) ≤ (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) :=
      Int.natCast_nonneg _
    have hpow : (2 ^ (32 * (n + 1) - 1) : Int) = (2 ^ (32 * n) : Int) * (2 ^ 31 : Int) := by
      rw [show 32 * (n + 1) - 1 = 32 * n + 31 by omega, Int.pow_add]
    have hpos : (0 : Int) < (2 ^ (32 * n) : Int) := Int.pow_pos (by decide)
    rw [← hTotEq, hpow] at hOutLo hOutHi
    let q : Int := ((cur4.toNat / 2 ^ 30 : Nat) : Int) + 4 * c4.toInt
    have hlo2 : -((2 ^ (32 * n) : Int) * (2 ^ 31 : Int)) ≤
        (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) + (2 ^ (32 * n) : Int) * q :=
      Int.le_of_mul_le_mul_right (by rw [Int.add_mul]; exact hOutLo) (by decide : (0 : Int) < 2 ^
                                                                         30)
    have hhi2 : (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) + (2 ^ (32 * n) : Int) * q <
        (2 ^ (32 * n) : Int) * (2 ^ 31 : Int) :=
      Int.lt_of_mul_lt_mul_right (by rw [Int.add_mul]; exact hOutHi) (by decide : (0 : Int) ≤ 2 ^
                                                                         30)
    exact ⟨Classical.byContradiction fun h => by
        have := Int.mul_le_mul_of_nonneg_left (show q ≤ -(2 ^ 31 : Int) - 1 by omega)
          (Int.le_of_lt hpos); grind,
      Classical.byContradiction fun h => by
        have := Int.mul_le_mul_of_nonneg_left (show (2 ^ 31 : Int) ≤ q by omega)
          (Int.le_of_lt hpos); omega⟩
  have hSigned : memSignedVal f6.mem dstW n * (2 ^ 30 : Int) =
      u.toInt * memSignedVal m0 964 n + v.toInt * memSignedVal m0 955 n := by
    unfold memSignedVal; rw [hm6]; simp only [beq_self_eq_true, ↓reduceIte]; rw [← hm6]
    rw [bv32_shift_combine_signed cur4 c4 hTopFits.1 hTopFits.2, Int.add_mul]; exact hTotEq
  refine ⟨{ f6 with pc := ra }, hfull, rfl, h6x1, h6x2, h6x8, h6x9,
    by change f6.getR .x15 = f6.mem _; rw [h6x15, hm6]; simp, hSigned,
    ⟨h6ff.1.trans ff5'.1, h6ff.2.1.trans ff5'.2.1, h6ff.2.2.1.trans ff5'.2.2.1,
     h6ff.2.2.2.trans ff5'.2.2.2⟩, fun a ha => ?_⟩
  have h1 : a ≠ BitVec.ofNat 10 (dstW + n) := fun h => by
    subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
  have h2 : a ≠ BitVec.ofNat 10 (dstW + (n - 1)) := fun h => by
    subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
  change f6.mem a = m0 a; rw [hm6]; simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
  rw [show mq a = _ from congrFun hm5' a]
  simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
  exact hpres0 a (by omega)

/-- **Exact `sg_update_fg` (`0x0894..0x08ea`, `30 * n + 29` steps) Contract:**
Computes exact signed `out = (u * f + v * g) / 2^30` in `n + 1` signed limbs (`1 ≤ n ≤ 8`) at
`dstW ∈ {955 (g), 973 (f_new)}`, returning the top signed word in `x15`, while preserving `ra`,
`sp`, all FIFOs, and all memory outside `[dstW, dstW + n + 1)`. -/
theorem xyzz_sg_update_fg_spec {fs : XyzzFastState}
    {u v ra : BitVec 32} {dstW n : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0894#32) (hsp : fs.getR .x2 = 0x0eec#32) (hra : fs.getR .x1 = ra)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx8 : fs.getR .x8 = u) (hx9 : fs.getR .x9 = v) (hx6 : fs.getR .x6 = BitVec.ofNat 32 n)
    (hn : 1 ≤ n) (hn8 : n ≤ 8) (hdst : dstW = 955 ∨ dstW = 973)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * memSignedVal fs.mem 964 n + v.toInt *
      memSignedVal fs.mem 955 n)
    (hOutLo : -(2 ^ (32 * (n + 1) - 1) : Int) * (2 ^ 30 : Int) ≤
      u.toInt * memSignedVal fs.mem 964 n + v.toInt * memSignedVal fs.mem 955 n)
    (hOutHi : u.toInt * memSignedVal fs.mem 964 n + v.toInt * memSignedVal fs.mem 955 n <
      (2 ^ (32 * (n + 1) - 1) : Int) * (2 ^ 30 : Int))
    (hret : ValidRetPc ra) (hclks : clks.length = 30 * n + 29) :
    ∃ fs' : XyzzFastState,
      XyzzRun (sgUpdateFgPcs n) (sgUpdateFgObs (BitVec.ofNat 32 (4 *
        dstW)) 0x0eec#32 n) fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧
      fs'.getR .x8 = u ∧ fs'.getR .x9 = v ∧
      fs'.getR .x15 = fs'.mem (BitVec.ofNat 10 (dstW + n)) ∧
      memSignedVal fs'.mem dstW n * (2 ^ 30 : Int) =
        u.toInt * memSignedVal fs.mem 964 n + v.toInt * memSignedVal fs.mem 955 n ∧
      FifosEq fs' fs ∧ MemPresOutside dstW (dstW + n + 1) fs'.mem fs.mem := by
  let cPre := clks.take 3; let cJ0 := clks[3]'(by omega)
  let cM0 := (clks.drop 4).take 18; let cAf0 := (clks.drop 22).take 2
  let cMid := (clks.drop 24).take (30 * (n - 1)); let cEnd := clks.drop (24 + 30 * (n - 1))
  have hSplit : clks = cPre ++ [cJ0] ++ cM0 ++ cAf0 ++ cMid ++ cEnd := by
    calc clks = cPre ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = _ := by
        rw [xyzz_drop_split1 clks 3 (by omega), xyzz_drop_cut clks 4 18, xyzz_drop_cut clks 22 2,
          xyzz_drop_cut clks 24 (30 * (n - 1))]; simp [cJ0, cM0, cAf0, cMid, cEnd]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x0894#32 at hpc; change r2 = 0x0eec#32 at hsp; change r1 = ra at hra
  change r10 = BitVec.ofNat 32 (4 * dstW) at hx10; change r8 = u at hx8; change r9 = v at hx9
  change r6 = BitVec.ofNat 32 n at hx6; subst pc0 r2 r1 r10 r8 r9 r6
  let fs0 : XyzzFastState :=
    ⟨0x0894#32, ⟨ra, 0x0eec#32, r3, r4, r5, BitVec.ofNat 32 n, r7, u, v,
      BitVec.ofNat 32 (4 * dstW), r11, r12, r13, r14, r15⟩, r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have rPre := xyzzRun_block_anyClks 0x0894 sgFgPreSteps cPre fs0 rfl
    (by simp [cPre, sgFgPreSteps, hclks]) rfl sgFg_certs.1 ⟨trivial, trivial, trivial, trivial⟩
  let f1 := execXyzzBlock0 sgFgPreSteps fs0
  have pc1 : f1.pc = 0x089a#32 :=
    execXyzzBlock0_pc sgFgPreSteps 0x0894 fs0 rfl (by decide) (by decide)
  have rJ0 := xyzzRun_step1 0x089a 4 (.jal .x26 0xffffffc8#32) cJ0 f1 pc1
    sgFg_certs.2.1 (fun _ _ _ h => by cases h) trivial
  let f2 := execXyzzOp cJ0 (.jal .x26 0xffffffc8#32) 4 f1
  obtain ⟨f3, rM0, pc3, hSum0, hcLo0, hcHi0, hp1_0, hp2_0, r1_3, r2_3, r6_3, _, r8_3, r9_3, r10_3,
    _, _, ff3, m3⟩ := xyzz_sg_mac_step_spec (fs := f2) (u := u) (v := v) (c := 0#32)
      (p1 := 0x0eec#32 + 36#32) (p2 := 0x0eec#32) (tgt := 0x089e#32) (clks := cM0)
      (by change (f1.pc + 0xffffffc8#32) &&& ~~~1#32 = 0x0862#32; rw [pc1]; decide)
      rfl rfl (BitVec.zero_add 0#32) rfl (BitVec.zero_add 0x0eec#32)
      (by change (f1.pc + 4#32) &&& ~~~1#32 = 0x089e#32; rw [pc1]; decide)
      (by decide) (by decide) (by decide) (by decide) huv (by decide) (by decide)
      (validRetPc_of_check sgFgRetPcs_ok (by simp))
      (by dsimp only [cM0]; rw [List.length_take, List.length_drop, hclks]; omega)
  have r1_3' : f3.getR .x1 = ra := r1_3.trans (rfl : f2.getR .x1 = ra)
  have r2_3' : f3.getR .x2 = 0x0eec#32 := r2_3.trans (rfl : f2.getR .x2 = 0x0eec#32)
  have r6_3' : f3.getR .x6 = BitVec.ofNat 32 n := r6_3.trans (rfl : f2.getR .x6 = _)
  have r10_3' : f3.getR .x10 = BitVec.ofNat 32 (4 * dstW) := r10_3.trans (rfl : f2.getR .x10 = _)
  have m3' : f3.mem = m0 := m3.trans (rfl : f2.mem = m0)
  have h2f0 : f2.f0 = bf0 := rfl; have h2f1 : f2.f1 = bf1 := rfl
  have h2f2 : f2.f2 = bf2 := rfl; have h2f3 : f2.f3 = bf3 := rfl
  dsimp only [FifosEq] at ff3; rw [h2f0, h2f1, h2f2, h2f3] at ff3
  obtain ⟨cur0, hcur0⟩ : ∃ x, f3.getR .x15 = x := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ x, f3.getR .x5 = x := ⟨_, rfl⟩
  rw [hcur0, hc0] at hSum0; rw [hc0] at hcLo0 hcHi0
  rcases f3 with ⟨pc3_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq, qf0, qf1, qf2, qf3⟩
  change pc3_ = 0x089e#32 at pc3; change q1 = ra at r1_3'; change q2 = 0x0eec#32 at r2_3'
  change q6 = BitVec.ofNat 32 n at r6_3'; change q8 = u at r8_3; change q9 = v at r9_3
  change q10 = BitVec.ofNat 32 (4 * dstW) at r10_3'
  change q11 = 0x0eec#32 + 36#32 + 4#32 at hp1_0; change q12 = 0x0eec#32 + 4#32 at hp2_0
  change q5 = c0 at hc0; change q15 = cur0 at hcur0; change mq = m0 at m3'
  subst pc3_ q1 q2 q6 q8 q9 q10 q11 q12 q5 q15 mq
  let f3' : XyzzFastState :=
    ⟨0x089e#32, ⟨ra, 0x0eec#32, q3, q4, c0, BitVec.ofNat 32 n, q7, u, v,
      BitVec.ofNat 32 (4 * dstW), 0x0eec#32 + 36#32 + 4#32, 0x0eec#32 + 4#32, q13, q14, cur0⟩,
      q26, q27, m0, qf0, qf1, qf2, qf3⟩
  have rAf0 := xyzzRun_block_anyClks 0x089e sgFgAfter0Steps cAf0 f3' rfl
    (by dsimp only [cAf0]; rw [List.length_take, List.length_drop, hclks]; simp [sgFgAfter0Steps])
    rfl sgFg_certs.2.2.1 ⟨trivial, trivial, trivial⟩
  let f4 := execXyzzBlock0 sgFgAfter0Steps f3'
  have hdecN : BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
    conv => lhs; rw [show n = (n - 1) + 1 by omega, bv32_sub1_ofNat]
  have hInv0 : (((cur0.toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) + (2 ^ 32 : Int) * c0.toInt) =
      u.toInt * (xyzzWordsVal (memReadWords m0 964 1) : Int) +
      v.toInt * (xyzzWordsVal (memReadWords m0 955 1) : Int) := by
    change (cur0.toNat : Int) + (2 ^ 32 : Int) * c0.toInt =
      u.toInt * ((m0 (BitVec.ofNat 10 ((0x0eec#32 + 36#32 : BitVec 32).toNat / 4))).toNat : Int) +
      v.toInt * ((m0 (BitVec.ofNat 10 ((0x0eec#32 : BitVec 32).toNat / 4))).toNat : Int) +
      (0#32 : BitVec 32).toInt at hSum0
    rw [show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
      show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide, BitVec.toInt_zero,
        Int.add_zero] at hSum0
    have hmod0 : (cur0.toNat : Int) % (2 ^ 30 : Int) = 0 := by
      have h1 : ((cur0.toNat : Int) + (2 ^ 32 : Int) * c0.toInt) % (2 ^ 30 : Int) =
          (cur0.toNat : Int) % (2 ^ 30 : Int) := by
        rw [show (2 ^ 32 : Int) * c0.toInt = (2 ^ 30 : Int) * (4 * c0.toInt) by omega,
          Int.add_mul_emod_self_left]
      rw [← h1, hSum0, Int.add_emod, Int.mul_emod, Int.mul_emod v.toInt,
        memSignedVal_mod_pow32 hn, memSignedVal_mod_pow32 hn, ← Int.mul_emod, ← Int.mul_emod,
        ← Int.add_emod]
      exact Int.emod_eq_zero_of_dvd hdvd
    rw [show ((cur0.toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) = (cur0.toNat : Int) by omega,
      hSum0]
    simp only [memReadWords, xyzzWordsVal, Nat.mul_zero, Nat.add_zero]
  obtain ⟨f5, cur5, c5v, rMid, pc5, sp5, r1_5, r8_5, r9_5, r5_5, r7_5, r6_5, r10_5, r11_5, r12_5,
    hcLo5, hcHi5, hInv5, ff5, hpres5⟩ :=
    sg_fg_mid_loop hn hn8 hdst m0 (n - 1) (by omega) (fs := f4) (u := u) (v := v) (c := c0)
      (prev := cur0) (clks := cMid)
      (execXyzzBlock0_pc sgFgAfter0Steps 0x089e f3' rfl (by decide) (by decide))
      rfl rfl rfl rfl (BitVec.zero_add cur0) hdecN
      rfl rfl rfl huv hcLo0 hcHi0 rfl hInv0
      (by dsimp only [cMid]; rw [List.length_take, List.length_drop, hclks]; omega)
  rw [show n - 1 - (n - 1) = 0 by omega] at r6_5
  have h1r := r1_5.trans (rfl : f4.getR .x1 = ra)
  rw [show n - 1 + 1 = n by omega] at r11_5 r12_5 hInv5
  obtain ⟨fEnd, rEnd, pcEnd, raEnd, spEnd, x8End, x9End, x15End, hSigned, ffEnd, hpresEnd⟩ :=
    sg_fg_last_and_epil (fs := f5) (ra := ra) (dstW := dstW) (n := n) (m0 := m0) (clks := cEnd)
      pc5 sp5 h1r r8_5 r9_5 r5_5 r7_5 r6_5 r10_5 r11_5 r12_5
      hn hn8 hdst huv hcLo5 hcHi5 hpres5 hInv5 hOutLo hOutHi hret
      (by dsimp only [cEnd]; rw [List.length_drop, hclks]; omega)
  have hObsPre : blockObs0 0x0894 sgFgPreSteps fs0 =
      [{ pc := 0x0894#32, memClass := .none, status := some .stepped },
       { pc := 0x0896#32, memClass := .none, status := some .stepped },
       { pc := 0x0898#32, memClass := .none, status := some .stepped }] := rfl
  have hObsAf0 : blockObs0 0x089e sgFgAfter0Steps f3' =
      [{ pc := 0x089e#32, memClass := .none, status := some .stepped },
       { pc := 0x08a0#32, memClass := .none, status := some .stepped }] := rfl
  have hJ0O : fastOpObs 0x089a#32 (.jal .x26 0xffffffc8#32) f1 =
      { pc := 0x089a#32, memClass := .none, status := some .stepped } := rfl
  rw [hJ0O] at rJ0
  have hfull : XyzzRun (sgUpdateFgPcs n)
      (sgUpdateFgObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 n) fs0 clks fEnd :=
    xyzzRun_cast (((((rPre.trans rJ0).trans rM0).trans rAf0).trans rMid).trans rEnd)
      (by simp only [sgUpdateFgPcs, List.append_assoc])
      (by rw [hObsPre, hObsAf0]; simp only [sgUpdateFgObs, List.append_assoc,
            List.cons_append, List.nil_append]) hSplit.symm
  have h4f0 : f4.f0 = qf0 := rfl; have h4f1 : f4.f1 = qf1 := rfl
  have h4f2 : f4.f2 = qf2 := rfl; have h4f3 : f4.f3 = qf3 := rfl
  dsimp only [FifosEq] at ff5; rw [h4f0, h4f1, h4f2, h4f3] at ff5
  exact ⟨fEnd, hfull, pcEnd, raEnd, spEnd, x8End, x9End, x15End, hSigned,
    ⟨ffEnd.1.trans (ff5.1.trans ff3.1), ffEnd.2.1.trans (ff5.2.1.trans ff3.2.1),
     ffEnd.2.2.1.trans (ff5.2.2.1.trans ff3.2.2.1), ffEnd.2.2.2.trans (ff5.2.2.2.trans ff3.2.2.2)⟩,
    hpresEnd⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
