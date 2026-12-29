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
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, h1, h2]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or]
  by_cases hk : k < 2
  · have hlt : a.toNat / 2 ^ 30 < 4 := by omega
    have hb0 : (4 * (b.toNat % 2 ^ 30)).testBit k = false := by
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
        cases m with
        | zero => simp [Nat.testBit_succ, Nat.testBit_zero]; omega
        | succ _ => omega
    rw [hb0, Bool.or_false, hadd]
  · have hlt4 : a.toNat / 2 ^ 30 < 2 ^ k :=
      Nat.lt_of_lt_of_le (show a.toNat / 2 ^ 30 < 2 ^ 2 by omega)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have ha0 : (a.toNat / 2 ^ 30).testBit k = false := Nat.testBit_lt_two_pow hlt4
    have hdiv : (a.toNat / 2 ^ 30 + 4 * (b.toNat % 2 ^ 30)) / 2 ^ k =
        (4 * (b.toNat % 2 ^ 30)) / 2 ^ k := by
      have h4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
        rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
      rw [h4, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    rw [ha0, Bool.false_or, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, hdiv]

private theorem bv32_shift_combine_signed (a c : BitVec 32)
    (hlo : -(2 ^ 31 : Int) ≤ (a.toNat / 2 ^ 30 : Int) + 4 * c.toInt)
    (hhi : (a.toNat / 2 ^ 30 : Int) + 4 * c.toInt < (2 ^ 31 : Int)) :
    (((a >>> 16) >>> 14) ||| (c <<< 2)).toInt = (a.toNat / 2 ^ 30 : Int) + 4 * c.toInt := by
  have hu := bv32_shift_combine_unsigned a c
  have hci := c.toInt_eq_toNat_cond
  have hclt := c.isLt; have halt := a.isLt
  have hti := (((a >>> 16) >>> 14) ||| (c <<< 2)).toInt_eq_toNat_cond
  rw [hu] at hti
  omega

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
  let cB := clks.take 8; let cBr := clks[8]'(by omega)
  have hSplit : clks = cB ++ [cBr] := by
    rw [← List.take_append_drop 8 clks, xyzz_drop_split1 clks 8 (by omega),
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hEx := bv32_aligned_extract hdAl (off := 0) (by decide) (by omega)
  simp only [BitVec.add_zero] at hEx
  have rB := xyzzRun_block_anyClks 0x08c4 sgFgShiftSteps cB fs hpc
    (by simp [cB, sgFgShiftSteps, hclks]) rfl sgFg_certs.2.2.2.2.2.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10
      simp only [blockReady0, blockReady, sgFgShiftSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hx10, BitVec.add_zero]
      exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨hdLo, hEx.1, hEx.2.1⟩,
        trivial, trivial, trivial⟩)
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 sgFgShiftSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rB
  have pc1 : f1.pc = 0x08d8#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc sgFgShiftSteps 0x08c4 fs hpc (by decide) (by decide)
  have hObsB : blockObs0 0x08c4 sgFgShiftSteps fs = (sgFgShiftObs dstA).take 8 := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10
    simp only [blockObs0, blockObs, sgFgShiftObs, sgFgShiftSteps, List.length_cons,
      List.length_nil, List.replicate, List.take_succ_cons, List.take_zero, execXyzzOp,
      fastOpObs, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      hx10, BitVec.add_zero]
  have hdec : BitVec.ofNat 32 rem + 0xffffffff#32 = BitVec.ofInt 32 ((rem : Int) - 1) := by
    apply BitVec.eq_of_toInt_eq
    have hff : (0xffffffff#32 : BitVec 32).toInt = -1 := by decide +kernel
    have hr : (BitVec.ofNat 32 rem).toInt = (rem : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toInt_add, hff, hr, BitVec.toInt_ofInt,
      Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]; omega
  have hf1 : f1.getR .x6 = BitVec.ofInt 32 ((rem : Int) - 1) ∧ f1.getR .x7 = cur ∧
      f1.getR .x10 = dstA + 4#32 ∧ f1.getR .x1 = fs.getR .x1 ∧ f1.getR .x2 = fs.getR .x2 ∧
      f1.getR .x5 = fs.getR .x5 ∧ f1.getR .x8 = fs.getR .x8 ∧ f1.getR .x9 = fs.getR .x9 ∧
      f1.getR .x11 = fs.getR .x11 ∧ f1.getR .x12 = fs.getR .x12 ∧ FifosEq f1 fs ∧
      f1.mem = fun a => if a == BitVec.ofNat 10 (dstA.toNat / 4) then w else fs.mem a := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx6 hx7 hx15 hx10
    simp only [execXyzzBlock0, execXyzzBlock, sgFgShiftSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hx6, hx7, hx15, hx10,
      BitVec.add_zero, BitVec.zero_add, hEx.2.2, Nat.zero_div, Nat.add_zero, hdec, FifosEq, w]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  have rBr := xyzzRun_step1 0x08d8 4 (.bge .x6 .x0 0xffffffca#32) cBr f1 pc1
    sgFg_certs.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let f2 := execXyzzOp cBr (.bge .x6 .x0 0xffffffca#32) 4 f1
  have pc2 : f2.pc = if rem = 0 then 0x08dc#32 else 0x08a2#32 := by
    have hx6' : f1.regs.X6 = BitVec.ofInt 32 ((rem : Int) - 1) := hf1.1
    simp only [f2, execXyzzOp, pc1, hx6', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    have hslt : (BitVec.ofInt 32 ((rem : Int) - 1)).slt 0#32 = decide (rem = 0) := by
      have hti : (BitVec.ofInt 32 ((rem : Int) - 1)).toInt = (rem : Int) - 1 := by
        rw [BitVec.toInt_ofInt]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      simp only [BitVec.slt, BitVec.toInt_zero, hti]
      by_cases h0 : rem = 0 <;> simp [h0] <;> omega
    rw [hslt]
    by_cases h0 : rem = 0 <;> simp [h0]
  have hfull : XyzzRun sgFgShiftPcs (sgFgShiftObs dstA) fs clks f2 :=
    xyzzRun_cast (rB.trans rBr) (by simp only [sgFgShiftPcs])
      (by rw [hObsB]; simp only [sgFgShiftObs, fastOpObs, List.take_succ_cons, List.take_zero,
            List.cons_append, List.nil_append]) hSplit.symm
  have h2R : ∀ r, f2.getR r = f1.getR r := fun r => by
    simp only [f2, execXyzzOp]; rfl
  have h2F : FifosEq f2 f1 := ⟨rfl, rfl, rfl, rfl⟩
  have h2M : f2.mem = f1.mem := rfl
  rcases hf1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  exact ⟨f2, hfull, pc2, (h2R _).trans a1, (h2R _).trans a2, (h2R _).trans a3, (h2R _).trans a4,
    (h2R _).trans a5, (h2R _).trans a6, (h2R _).trans a7, (h2R _).trans a8, (h2R _).trans a9,
    (h2R _).trans a10, ⟨h2F.1.trans a11.1, h2F.2.1.trans a11.2.1, h2F.2.2.1.trans a11.2.2.1,
      h2F.2.2.2.trans a11.2.2.2⟩, h2M.trans a12⟩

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
  let cMac := (clks.drop 2).take 18; let cJ := clks[20]'(by omega)
  let cSh := clks.drop 21
  have hSplit : clks = [cBeq] ++ [cJal] ++ cMac ++ [cJ] ++ cSh := by
    calc clks = [cBeq] ++ clks.drop 1 := by
          have h0 := xyzz_drop_split1 clks 0 (by omega); simpa [cBeq] using h0
      _ = [cBeq] ++ [cJal] ++ clks.drop 2 := by rw [xyzz_drop_split1 clks 1 (by omega)]; simp [cJal]
      _ = [cBeq] ++ [cJal] ++ cMac ++ clks.drop 20 := by rw [xyzz_drop_cut clks 2 18]; simp [cMac]
      _ = _ := by rw [xyzz_drop_split1 clks 20 (by omega)]; simp [cJ, cSh]
  -- beq x6, x0, +10 (not taken since n - 1 - i > 0)
  have hne6 : BitVec.ofNat 32 (n - 1 - i) ≠ 0#32 := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; omega
  have rBeq := xyzzRun_step1 0x08a2 4 (.beq .x6 .x0 0xa#32) cBeq fs hpc
    sgFg_certs.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let f1 := execXyzzOp cBeq (.beq .x6 .x0 0xa#32) 4 fs
  have hf1pc : f1.pc = 0x08a6#32 := by
    have hx6' : fs.regs.X6 = BitVec.ofNat 32 (n - 1 - i) := hx6
    simp only [f1, execXyzzOp, hpc, hx6', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    simp [hne6]
  -- jal x26, 0x0862
  have rJal := xyzzRun_step1 0x08a6 4 (.jal .x26 0xffffffbc#32) cJal f1 hf1pc
    sgFg_certs.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let f2 := execXyzzOp cJal (.jal .x26 0xffffffbc#32) 4 f1
  have hf2 : f2.pc = 0x0862#32 ∧ f2.getR .x26 = 0x08aa#32 ∧
      f2.getR .x8 = u ∧ f2.getR .x9 = v ∧ f2.getR .x5 = c ∧ f2.getR .x7 = prev ∧
      f2.getR .x6 = BitVec.ofNat 32 (n - 1 - i) ∧ f2.getR .x10 = BitVec.ofNat 32 (4 * (dstW + i)) ∧
      f2.getR .x11 = 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      f2.getR .x12 = 0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      f2.getR .x1 = fs.getR .x1 ∧ f2.getR .x2 = 0x0eec#32 ∧ FifosEq f2 fs ∧ f2.mem = fs.mem := by
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at hsp hx8 hx9 hx5 hx7 hx6 hx10 hx11 hx12
    dsimp only at hpc; subst pc_
    simp only [f2, f1, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      hsp, hx8, hx9, hx5, hx7, hx6, hx10, hx11, hx12, beq_false_of_ne hne6, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  have hp1Nat : (0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 1)) : BitVec 32).toNat =
      4 * (964 + (i + 1)) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x0eec#32 + 36#32 : BitVec 32).toNat =
      3856 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hp2Nat : (0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1)) : BitVec 32).toNat =
      4 * (955 + (i + 1)) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  obtain ⟨f3, rMac, pc3, hSum, hcLo', hcHi', hp1', hp2', r1_3, r2_3, r6_3, r7_3, r8_3, r9_3, r10_3,
    _, _, ff3, m3⟩ := xyzz_sg_mac_step_spec (fs := f2) (clks := cMac) hf2.1 hf2.2.2.1 hf2.2.2.2.1
      hf2.2.2.2.2.1 hf2.2.2.2.2.2.2.2.2.1 hf2.2.2.2.2.2.2.2.2.2.1 hf2.2.1
      (by rw [hp1Nat]; omega) (by rw [hp1Nat]; omega) (by rw [hp2Nat]; omega)
      (by rw [hp2Nat]; omega)
      huv hcLo hcHi (validRetPc_of_check sgFgRetPcs_ok (by simp)) (by simp [cMac, hclks])
  -- j +26 -> 0x08c4
  have rJ := xyzzRun_step1 0x08aa 2 (.jal .x0 0x1a#32) cJ f3 pc3
    sgFg_certs.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let f4 := execXyzzOp cJ (.jal .x0 0x1a#32) 2 f3
  have pc4 : f4.pc = 0x08c4#32 := by simp [f4, execXyzzOp, pc3]
  -- shift & store
  have hdNat : (BitVec.ofNat 32 (4 * (dstW + i))).toNat = 4 * (dstW + i) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdAdd : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) =
      BitVec.ofNat 32 (4 * (dstW + i)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨f5, rSh, pc5, r6_5, r7_5, r10_5, r1_5, r2_5, r5_5, r8_5, r9_5, r11_5, r12_5, ff5, m5⟩ :=
    sg_fg_shift_step (fs := f4) (rem := n - 1 - i) (prev := prev) (cur := f3.getR .x15)
      (dstA := BitVec.ofNat 32 (4 * (dstW + i))) (clks := cSh) pc4
      (r6_3.trans hf2.2.2.2.2.2.2.1) (r7_3.trans hf2.2.2.2.2.2.1) rfl
        (r10_3.trans hf2.2.2.2.2.2.2.2.1)
      (by omega) (by rw [hdNat]; omega) (by rw [hdNat]; omega) (by rw [hdNat]; omega)
      (by dsimp only [cSh]; rw [List.length_drop, hclks])
  have hneRem : n - 1 - i ≠ 0 := by omega
  simp only [hneRem, ↓reduceIte] at pc5
  have hdec6 : BitVec.ofInt 32 (((n - 1 - i : Nat) : Int) - 1) = BitVec.ofNat 32 (n - 1 - (i +
    1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Int.emod_eq_of_lt (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hdstNxt : BitVec.ofNat 32 (4 * (dstW + i)) + 4#32 = BitVec.ofNat 32 (4 * (dstW + (i +
    1))) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hdNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hp1Nxt : 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 1)) + 4#32 =
      0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * (i + 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hp1Nat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      show (0x0eec#32 + 36#32 : BitVec 32).toNat = 3856 by decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hp2Nxt : 0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1)) + 4#32 =
      0x0eec#32 + BitVec.ofNat 32 (4 * (i + 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hp2Nat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      show (0x0eec#32 : BitVec 32).toNat = 3820 by decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hm5' : f5.mem = fun a => if a == BitVec.ofNat 10 (dstW + i) then
      (((prev >>> 16) >>> 14) ||| (f3.getR .x15 <<< 2)) else fs.mem a := by
    rw [m5, show f4.mem = fs.mem from m3.trans hf2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      show (BitVec.ofNat 32 (4 * (dstW + i))).toNat / 4 = dstW + i by rw [hdNat]; omega]
  have hfull : XyzzRun sgFgMidPcs (sgFgMidObs (BitVec.ofNat 32 (4 *
    dstW)) 0x0eec#32 i) fs clks f5 :=
    xyzzRun_cast ((((rBeq.trans rJal).trans rMac).trans rJ).trans rSh)
      (by unfold sgFgMidPcs; simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by unfold sgFgMidObs; rw [hdAdd]
          simp only [fastOpObs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  -- Algebraic invariant advance!
  have hRdSame : memReadWords f5.mem dstW i = memReadWords fs.mem dstW i := by
    have hpt : ∀ k < i, f5.mem (BitVec.ofNat 10 (dstW + k)) = fs.mem (BitVec.ofNat 10 (dstW +
      k)) := by
      intro k hk; rw [hm5']
      have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + i) := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
          Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at this; omega
      simp [beq_false_of_ne hne]
    have hCongr : ∀ (m₁ m₂ : BitVec 10 → BitVec 32) (b l : Nat),
        (∀ k < l, m₁ (BitVec.ofNat 10 (b + k)) = m₂ (BitVec.ofNat 10 (b + k))) →
        memReadWords m₁ b l = memReadWords m₂ b l := by
      intro m₁ m₂ b l
      induction l generalizing b with
      | zero => intro _; rfl
      | succ k ih =>
        intro h; simp only [memReadWords]; congr 1
        · exact h 0 (by omega)
        · exact ih (b + 1) fun j hj => by
            rw [show b + 1 + j = b + (j + 1) by omega]; exact h (j + 1) (by omega)
    exact hCongr f5.mem fs.mem dstW i hpt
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
      rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2, hp1Nat, show 4 * (964 + (i + 1)) / 4 = 964 + (i +
        1) by omega]
      exact hreadF
    have hyEq : f2.mem (BitVec.ofNat 10 ((0x0eec#32 + BitVec.ofNat 32 (4 * (i + 1))).toNat / 4)) =
        m0 (BitVec.ofNat 10 (955 + (i + 1))) := by
      rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2, hp2Nat, show 4 * (955 + (i + 1)) / 4 = 955 + (i +
        1) by omega]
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
    generalize hP : (2 ^ (32 * i) : Int) = P at hInv ⊢
    grobner
  exact ⟨f5, f3.getR .x15, f3.getR .x5, hfull, pc5,
    r2_5.trans (r2_3.trans hf2.2.2.2.2.2.2.2.2.2.2.2.1),
    r1_5.trans (r1_3.trans hf2.2.2.2.2.2.2.2.2.2.2.1), r8_5.trans r8_3, r9_5.trans r9_3, r5_5, r7_5,
    r6_5.trans hdec6, r10_5.trans hdstNxt, r11_5.trans (hp1'.trans hp1Nxt),
    r12_5.trans (hp2'.trans hp2Nxt), hcLo', hcHi', hInvNext,
    ⟨ff5.1.trans (ff3.1.trans hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.1),
     ff5.2.1.trans (ff3.2.1.trans hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1),
     ff5.2.2.1.trans (ff3.2.2.1.trans hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1),
     ff5.2.2.2.trans (ff3.2.2.2.trans hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2)⟩,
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
        ((List.range (k + 1)).flatMap (sgFgMidObs (BitVec.ofNat 32 (4 *
          dstW)) 0x0eec#32)) fs clks f2 :=
      xyzzRun_cast (r0.trans r1)
        (by
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil])
        (by
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil])
        hSplit.symm
    refine ⟨f2, cur2, c2v, hfull, pc2, sp2, r1_2.trans r1_1, r8_2, r9_2, r5_2, r7_2, r6_2,
      r10_2, r11_2, r12_2, hcLo2, hcHi2, hInv2,
      ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
       ff2.2.2.2.trans ff1.2.2.2⟩, fun a ha => ?_⟩
    have hne : a ≠ BitVec.ofNat 10 (dstW + k) := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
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
  let cSh := (clks.drop 20).take 9; let cEp := (clks.drop 29).take 5
  let cRt := clks[34]'(by omega)
  have hSplit : clks = [cBeq] ++ cTop ++ [cJal] ++ cAcc ++ cSh ++ cEp ++ [cRt] := by
    calc clks = [cBeq] ++ clks.drop 1 := by
          have h0 := xyzz_drop_split1 clks 0 (by omega); simpa [cBeq] using h0
      _ = [cBeq] ++ cTop ++ clks.drop 7 := by rw [xyzz_drop_cut clks 1 6]; simp [cTop]
      _ = [cBeq] ++ cTop ++ [cJal] ++ clks.drop 8 := by
          rw [xyzz_drop_split1 clks 7 (by omega)]; simp [cJal]
      _ = [cBeq] ++ cTop ++ [cJal] ++ cAcc ++ clks.drop 20 := by
          rw [xyzz_drop_cut clks 8 12]; simp [cAcc]
      _ = [cBeq] ++ cTop ++ [cJal] ++ cAcc ++ cSh ++ clks.drop 29 := by
          rw [xyzz_drop_cut clks 20 9]; simp [cSh]
      _ = [cBeq] ++ cTop ++ [cJal] ++ cAcc ++ cSh ++ cEp ++ clks.drop 34 := by
          rw [xyzz_drop_cut clks 29 5]; simp [cEp]
      _ = _ := by
          rw [xyzz_drop_split1 clks 34 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  -- 1. beq taken -> 0x08ac
  have rBeq := xyzzRun_step1 0x08a2 4 (.beq .x6 .x0 0xa#32) cBeq fs hpc
    sgFg_certs.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let f1 := execXyzzOp cBeq (.beq .x6 .x0 0xa#32) 4 fs
  have pc1 : f1.pc = 0x08ac#32 := by
    have hx6' : fs.regs.X6 = 0#32 := hx6
    simp only [f1, execXyzzOp, hpc, hx6', XyzzFastState.getR, SReg.toReg, BioRegs.get]; decide
  -- 2. topLoad (signed mulh!)
  have hp1Nat : (0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) : BitVec 32).toNat = 4 * (964 + n) :=
    by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x0eec#32 + 36#32 : BitVec 32).toNat =
      3856 by decide,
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
  simp only [BitVec.add_zero] at hEx1 hEx2
  have hreadF : fs.mem (BitVec.ofNat 10 (964 + n)) = m0 (BitVec.ofNat 10 (964 + n)) :=
    hpres0 _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hdst with rfl | rfl <;> omega)
  have hreadG : fs.mem (BitVec.ofNat 10 (955 + n)) = m0 (BitVec.ofNat 10 (955 + n)) :=
    hpres0 _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hdst with rfl | rfl <;> omega)
  have rTop := xyzzRun_block_anyClks 0x08ac sgFgTopLoadSteps cTop f1 pc1
    (by simp [cTop, sgFgTopLoadSteps, hclks]) rfl sgFg_certs.2.2.2.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx11 hx12
      simp only [blockReady0, blockReady, sgFgTopLoadSteps, List.length_cons, List.length_nil,
        List.replicate, f1, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hx11, hx12, BitVec.add_zero]
      exact ⟨⟨hEx1.1, hEx1.2.1⟩, ⟨hEx2.1, hEx2.2.1⟩,
        trivial, trivial, trivial, trivial, trivial⟩)
  let f2 := execXyzzBlock0 sgFgTopLoadSteps f1
  have pc2 : f2.pc = 0x08c0#32 :=
    execXyzzBlock0_pc sgFgTopLoadSteps 0x08ac f1 pc1 (by decide) (by decide)
  let xf := m0 (BitVec.ofNat 10 (964 + n))
  let yg := m0 (BitVec.ofNat 10 (955 + n))
  have hObsTop : blockObs0 0x08ac sgFgTopLoadSteps f1 =
      [ { pc := 0x08ac#32, memClass :=
          classifyXyzzMemAccess (some (false, 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n), 4)),
          status := some .stepped }
      , { pc := 0x08ae#32, memClass :=
          classifyXyzzMemAccess (some (false, 0x0eec#32 + BitVec.ofNat 32 (4 * n), 4)), status :=
          some .stepped }
      , { pc := 0x08b0#32, memClass := .none, status := some .stepped }
      , { pc := 0x08b4#32, memClass := .none, status := some .stepped }
      , { pc := 0x08b8#32, memClass := .none, status := some .stepped }
      , { pc := 0x08bc#32, memClass := .none, status := some .stepped } ] := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx11 hx12
    simp only [blockObs0, blockObs, sgFgTopLoadSteps, List.length_cons, List.length_nil,
      List.replicate, f1, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hx11, hx12, BitVec.add_zero]
  -- 3. jal x26, 0x0876 (.Lsg_mac_acc)
  have rJal := xyzzRun_step1 0x08c0 4 (.jal .x26 0xffffffb6#32) cJal f2 pc2
    sgFg_certs.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let f3 := execXyzzOp cJal (.jal .x26 0xffffffb6#32) 4 f2
  have hf3 : f3.pc = 0x0876#32 ∧ f3.getR .x26 = 0x08c4#32 ∧
      f3.getR .x15 = u * xf ∧
      f3.getR .x3 = BitVec.extractLsb' 32 32 (u.signExtend 64 * xf.signExtend 64) ∧
      f3.getR .x13 = v * yg ∧
      f3.getR .x4 = BitVec.extractLsb' 32 32 (v.signExtend 64 * yg.signExtend 64) ∧
      f3.getR .x5 = c ∧ f3.getR .x6 = 0#32 ∧ f3.getR .x7 = prev ∧
      f3.getR .x10 = BitVec.ofNat 32 (4 * (dstW + (n - 1))) ∧
      f3.getR .x11 = 0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) ∧
      f3.getR .x12 = 0x0eec#32 + BitVec.ofNat 32 (4 * n) ∧
      f3.getR .x1 = ra ∧ f3.getR .x2 = 0x0eec#32 ∧ FifosEq f3 fs ∧ f3.mem = fs.mem := by
    have hidx1 : (0x0eec#32 + 36#32 + BitVec.ofNat 32 (4 * n) : BitVec 32).toNat / 4 = 964 + n := by
      rw [hp1Nat]; omega
    have hidx2 : (0x0eec#32 + BitVec.ofNat 32 (4 * n) : BitVec 32).toNat / 4 = 955 + n := by
      rw [hp2Nat]; omega
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at hsp hra hx8 hx9 hx5 hx7 hx6 hx10 hx11 hx12
    dsimp only at hpc hreadF hreadG; subst pc_
    simp only [f3, f2, f1, execXyzzBlock0, execXyzzBlock, sgFgTopLoadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp, hra, hx8, hx9, hx5, hx7, hx6, hx10, hx11, hx12,
      BitVec.add_zero, hEx1.2.2, hEx2.2.2, hidx1, hidx2, Nat.zero_div, Nat.add_zero, hreadF,
        hreadG, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  have hf3_89 : f3.getR .x8 = u ∧ f3.getR .x9 = v := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx8 hx9
    simp only [f3, f2, f1, execXyzzBlock0, execXyzzBlock, sgFgTopLoadSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hx8, hx9]
    exact ⟨trivial, trivial⟩
  let S : Int := u.toInt * xf.toInt + v.toInt * yg.toInt + c.toInt
  have hS_eq : ((u * xf).toNat : Int) +
      (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (u.signExtend 64 * xf.signExtend 64)).toInt +
      (((v * yg).toNat : Int) +
        (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (v.signExtend 64 * yg.signExtend 64)).toInt) +
      c.toInt = S := by rw [mul_mulh_exact u xf, mul_mulh_exact v yg]
  have hS_bd : -(2 ^ 62 : Int) ≤ S ∧ S < (2 ^ 62 : Int) := by
    have hxf : xf.toInt.natAbs ≤ 2 ^ 31 := by have := xf.le_toInt; have := xf.toInt_lt; omega
    have hyg : yg.toInt.natAbs ≤ 2 ^ 31 := by have := yg.le_toInt; have := yg.toInt_lt; omega
    have h1 := Nat.mul_le_mul_left u.toInt.natAbs hxf
    have h2 := Nat.mul_le_mul_left v.toInt.natAbs hyg
    have h3 := Nat.mul_le_mul_right (2 ^ 31) huv
    rw [Nat.add_mul] at h3
    have hab : (u.toInt * xf.toInt).natAbs + (v.toInt * yg.toInt).natAbs ≤ 2 ^ 30 * 2 ^ 31 := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; omega
    have hlo1 : -((u.toInt * xf.toInt).natAbs : Int) ≤ u.toInt * xf.toInt ∧
        u.toInt * xf.toInt ≤ ((u.toInt * xf.toInt).natAbs : Int) := by omega
    have hlo2 : -((v.toInt * yg.toInt).natAbs : Int) ≤ v.toInt * yg.toInt ∧
        v.toInt * yg.toInt ≤ ((v.toInt * yg.toInt).natAbs : Int) := by omega
    dsimp only [S]; omega
  obtain ⟨f4, rAcc, pc4, hSum, hcLo', hcHi', _, _, r1_4, r2_4, r6_4, r7_4, r8_4, r9_4, r10_4, _, _,
    ff4, m4⟩ :=
    xyzz_sg_mac_acc_spec (fs := f3) (clks := cAcc) hf3.1 hf3.2.2.1 hf3.2.2.2.1 hf3.2.2.2.2.1
      hf3.2.2.2.2.2.1 hf3.2.2.2.2.2.2.1 hf3.2.2.2.2.2.2.2.2.2.2.1 hf3.2.2.2.2.2.2.2.2.2.2.2.1
      hf3.2.1 (validRetPc_of_check sgFgRetPcs_ok (by simp)) hS_eq hS_bd.1 hS_bd.2 (by simp [cAcc,
        hclks])
  -- 4. shift-store word `dstW + (n - 1)` (bge not taken since rem = 0!)
  have hdNat : (BitVec.ofNat 32 (4 * (dstW + (n - 1)))).toNat = 4 * (dstW + (n - 1)) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdAdd : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (n - 1)) =
      BitVec.ofNat 32 (4 * (dstW + (n - 1))) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨f5, rSh, pc5, _, r7_5, r10_5, r1_5, r2_5, r5_5, r8_5, r9_5, _, _, ff5, m5⟩ :=
    sg_fg_shift_step (fs := f4) (rem := 0) (prev := prev) (cur := f4.getR .x15)
      (dstA := BitVec.ofNat 32 (4 * (dstW + (n - 1)))) (clks := cSh) pc4
      (r6_4.trans hf3.2.2.2.2.2.2.2.1) (r7_4.trans hf3.2.2.2.2.2.2.2.2.1) rfl
      (r10_4.trans hf3.2.2.2.2.2.2.2.2.2.1) (by decide)
      (by rw [hdNat]; omega) (by rw [hdNat]; omega) (by rw [hdNat]; omega) (by simp [cSh, hclks])
  simp only [↓reduceIte] at pc5
  -- 5. epilogue: shift-store signed top word at `dstW + n` and return
  have hdNxt : BitVec.ofNat 32 (4 * (dstW + (n - 1))) + 4#32 =
      BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hdNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hdNNat : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)).toNat = 4 * (dstW + n) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hExN := bv32_aligned_extract
    (show (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)).toNat % 4 =
      0 by rw [hdNNat]; omega)
    (off := 0) (by decide) (by rw [hdNNat]; omega)
  simp only [BitVec.add_zero] at hExN
  rw [hdNxt] at r10_5
  have rEp := xyzzRun_block_anyClks 0x08dc sgFgEpilSteps cEp f5 pc5
    (by simp [cEp, sgFgEpilSteps, hclks]) rfl sgFg_certs.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases f5 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at r10_5
      simp only [blockReady0, blockReady, sgFgEpilSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, r10_5, BitVec.add_zero]
      exact ⟨trivial, trivial, trivial, trivial,
        ⟨by rw [hdNNat]; omega, hExN.1, hExN.2.1⟩, trivial⟩)
  let f6 := execXyzzBlock0 sgFgEpilSteps f5
  have pc6 : f6.pc = 0x08ea#32 :=
    execXyzzBlock0_pc sgFgEpilSteps 0x08dc f5 pc5 (by decide) (by decide)
  have hObsEp : blockObs0 0x08dc sgFgEpilSteps f5 =
      [ { pc := 0x08dc#32, memClass := .none, status := some .stepped }
      , { pc := 0x08e0#32, memClass := .none, status := some .stepped }
      , { pc := 0x08e2#32, memClass := .none, status := some .stepped }
      , { pc := 0x08e6#32, memClass := .none, status := some .stepped }
      , { pc := 0x08e8#32,
          memClass := .exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)) 4
          status := some .stepped } ] := by
    rcases f5 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at r10_5
    simp only [blockObs0, blockObs, sgFgEpilSteps, List.length_cons, List.length_nil,
      List.replicate,
      execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, r10_5, BitVec.add_zero]
  let wTop := (((f4.getR .x15) >>> 16) >>> 14) ||| ((f4.getR .x5) <<< 2)
  have hf6 : f6.getR .x1 = ra ∧ f6.getR .x2 = 0x0eec#32 ∧ f6.getR .x8 = u ∧ f6.getR .x9 = v ∧
      f6.getR .x15 = wTop ∧ FifosEq f6 f5 ∧
      f6.mem = fun a => if a == BitVec.ofNat 10 (dstW + n) then wTop else f5.mem a := by
    have hidxN : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)).toNat / 4 = dstW + n := by
      rw [hdNNat]; omega
    have hr1_5' := r1_5.trans (r1_4.trans hf3.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hr2_5' := r2_5.trans (r2_4.trans hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hr8_5' := r8_5.trans (r8_4.trans hf3_89.1)
    have hr9_5' := r9_5.trans (r9_4.trans hf3_89.2)
    rcases f5 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at r10_5 r7_5 r5_5 hr1_5' hr2_5' hr8_5' hr9_5'
    simp only [f6, execXyzzBlock0, execXyzzBlock, sgFgEpilSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, r10_5, r7_5, r5_5, hr1_5', hr2_5', hr8_5', hr9_5',
      BitVec.add_zero, hExN.2.2, hidxN, Nat.zero_div, Nat.add_zero, FifosEq, wTop]
    exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩,
      trivial⟩
  have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc6 hf6.1 hret
    sgFg_certs.2.2.2.2.2.2.2.2.2.2.2
  have hfull : XyzzRun (sgFgLastPcs ++ blockPcs 0x08dc sgFgEpilSteps ++ [0x08ea#32])
      (sgFgLastObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 n ++
       [ { pc := 0x08dc#32, memClass := .none, status := some .stepped }
       , { pc := 0x08e0#32, memClass := .none, status := some .stepped }
       , { pc := 0x08e2#32, memClass := .none, status := some .stepped }
       , { pc := 0x08e6#32, memClass := .none, status := some .stepped }
       , { pc := 0x08e8#32,
           memClass := .exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * n)) 4
           status := some .stepped }
       , { pc := 0x08ea#32, memClass := .none, status := some .stepped } ]) fs clks
         { f6 with pc := ra } :=
    xyzzRun_cast ((((((rBeq.trans rTop).trans rJal).trans rAcc).trans rSh).trans rEp).trans rRt)
      (by simp only [sgFgLastPcs, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsTop, hObsEp]; simp only [sgFgLastObs, hdAdd, fastOpObs, List.append_assoc,
            List.cons_append, List.nil_append]) hSplit.symm
  -- Exact signed output proof!
  have hm5' : f5.mem = fun a => if a == BitVec.ofNat 10 (dstW + (n - 1)) then
      (((prev >>> 16) >>> 14) ||| ((f4.getR .x15) <<< 2)) else fs.mem a := by
    rw [m5, m4, hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      show (BitVec.ofNat 32 (4 * (dstW + (n - 1)))).toNat / 4 = dstW + (n - 1) by rw [hdNat]; omega]
  have hLoEq : xyzzWordsVal (memReadWords f6.mem dstW n) =
      xyzzWordsVal (memReadWords fs.mem dstW (n - 1)) +
        2 ^ (32 * (n - 1)) * ((((prev >>> 16) >>> 14) ||| ((f4.getR .x15) <<< 2)).toNat) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv => lhs; rw [hn1, mem_memReadWords_succ]
    have hpre : memReadWords f6.mem dstW (n - 1) = memReadWords fs.mem dstW (n - 1) := by
      have hpt : ∀ k < n - 1, f6.mem (BitVec.ofNat 10 (dstW + k)) = fs.mem (BitVec.ofNat 10 (dstW +
        k)) := by
        intro k hk; rw [hf6.2.2.2.2.2.2, hm5']
        have h1 : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + n) := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
            Nat.mod_eq_of_lt (by omega : dstW + n < 1024)] at this; omega
        have h2 : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + (n - 1)) := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
            Nat.mod_eq_of_lt (by omega : dstW + (n - 1) < 1024)] at this; omega
        simp [beq_false_of_ne h1, beq_false_of_ne h2]
      have hCongr : ∀ (m₁ m₂ : BitVec 10 → BitVec 32) (b l : Nat),
          (∀ k < l, m₁ (BitVec.ofNat 10 (b + k)) = m₂ (BitVec.ofNat 10 (b + k))) →
          memReadWords m₁ b l = memReadWords m₂ b l := by
        intro m₁ m₂ b l
        induction l generalizing b with
        | zero => intro _; rfl
        | succ k ih =>
          intro h; simp only [memReadWords]; congr 1
          · exact h 0 (by omega)
          · exact ih (b + 1) fun j hj => by
              rw [show b + 1 + j = b + (j + 1) by omega]; exact h (j + 1) (by omega)
      exact hCongr f6.mem fs.mem dstW (n - 1) hpt
    have hlast : f6.mem (BitVec.ofNat 10 (dstW + (n - 1))) =
        (((prev >>> 16) >>> 14) ||| ((f4.getR .x15) <<< 2)) := by
      rw [hf6.2.2.2.2.2.2, hm5']
      have h1 : BitVec.ofNat 10 (dstW + (n - 1)) ≠ BitVec.ofNat 10 (dstW + n) := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + (n - 1) < 1024),
          Nat.mod_eq_of_lt (by omega : dstW + n < 1024)] at this; omega
      simp [beq_false_of_ne h1]
    rw [hpre, hlast]
  have hTotEq : (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) * (2 ^ 30 : Int) +
      (2 ^ (32 * n) : Int) * ((((f4.getR .x15).toNat / 2 ^ 30 : Nat) : Int) + 4 *
        (f4.getR .x5).toInt) *
        (2 ^ 30 : Int) =
      u.toInt * memSignedVal m0 964 n + v.toInt * memSignedVal m0 955 n := by
    rw [hLoEq, bv32_shift_combine_unsigned]
    unfold memSignedVal
    have hpow : (2 ^ (32 * n) : Int) = (2 ^ (32 * (n - 1)) : Int) * (2 ^ 32 : Int) := by
      rw [← Int.pow_add]; congr 1; omega
    have hcurSplit : ((f4.getR .x15).toNat : Int) =
        (((f4.getR .x15).toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) +
        (((f4.getR .x15).toNat % 2 ^ 30 : Nat) : Int) := by omega
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl, hpow]
    change _ = u.toInt * ((xyzzWordsVal (memReadWords m0 964 n) : Int) +
      (2 ^ (32 * (n - 1)) : Int) * (2 ^ 32 : Int) * xf.toInt) +
      v.toInt * ((xyzzWordsVal (memReadWords m0 955 n) : Int) +
      (2 ^ (32 * (n - 1)) : Int) * (2 ^ 32 : Int) * yg.toInt)
    generalize hP : (2 ^ (32 * (n - 1)) : Int) = P at hInv ⊢
    grobner
  have hTopFits : -(2 ^ 31 : Int) ≤ (((f4.getR .x15).toNat / 2 ^ 30 : Nat) : Int) + 4 *
    (f4.getR .x5).toInt ∧
      (((f4.getR .x15).toNat / 2 ^ 30 : Nat) : Int) + 4 * (f4.getR .x5).toInt < (2 ^ 31 : Int) := by
    have hloLt : (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) < (2 ^ (32 * n) : Int) := by
      have hlt := xyzzWordsVal_lt (memReadWords f6.mem dstW n)
      rw [memReadWords_length] at hlt; exact_mod_cast hlt
    have hloNn : (0 : Int) ≤ (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) :=
      Int.natCast_nonneg _
    have hpow : (2 ^ (32 * (n + 1) - 1) : Int) = (2 ^ (32 * n) : Int) * (2 ^ 31 : Int) := by
      rw [show 32 * (n + 1) - 1 = 32 * n + 31 by omega, Int.pow_add]
    have hpos : (0 : Int) < (2 ^ (32 * n) : Int) := Int.pow_pos (by decide)
    rw [← hTotEq, hpow] at hOutLo hOutHi
    let q : Int := (((f4.getR .x15).toNat / 2 ^ 30 : Nat) : Int) + 4 * (f4.getR .x5).toInt
    change -(2 ^ 31 : Int) ≤ q ∧ q < (2 ^ 31 : Int)
    have hlo2 : -((2 ^ (32 * n) : Int) * (2 ^ 31 : Int)) ≤
        (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) + (2 ^ (32 * n) : Int) * q := by
      refine Int.le_of_mul_le_mul_right ?_ (by decide : (0 : Int) < 2 ^ 30)
      rw [Int.add_mul]; exact hOutLo
    have hhi2 : (xyzzWordsVal (memReadWords f6.mem dstW n) : Int) + (2 ^ (32 * n) : Int) * q <
        (2 ^ (32 * n) : Int) * (2 ^ 31 : Int) := by
      refine Int.lt_of_mul_lt_mul_right ?_ (by decide : (0 : Int) ≤ 2 ^ 30)
      rw [Int.add_mul]; exact hOutHi
    constructor
    · exact Classical.byContradiction fun h => by
        have hle : q ≤ -(2 ^ 31 : Int) - 1 := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hpos)
        grind
    · exact Classical.byContradiction fun h => by
        have hge : (2 ^ 31 : Int) ≤ q := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hpos)
        omega
  have hSigned : memSignedVal f6.mem dstW n * (2 ^ 30 : Int) =
      u.toInt * memSignedVal m0 964 n + v.toInt * memSignedVal m0 955 n := by
    unfold memSignedVal
    rw [hf6.2.2.2.2.2.2]; simp only [beq_self_eq_true, ↓reduceIte]
    have hti := bv32_shift_combine_signed (f4.getR .x15) (f4.getR .x5) hTopFits.1 hTopFits.2
    rw [← hf6.2.2.2.2.2.2]
    change ((xyzzWordsVal (memReadWords f6.mem dstW n) : Int) + (2 ^ (32 * n) : Int) * wTop.toInt) *
      (2 ^ 30 : Int) = _
    rw [hti, Int.add_mul]; exact hTotEq
  refine ⟨{ f6 with pc := ra }, hfull, rfl, hf6.1, hf6.2.1, hf6.2.2.1, hf6.2.2.2.1,
    by rw [hf6.2.2.2.2.2.2]; simp only [beq_self_eq_true, ↓reduceIte]; exact hf6.2.2.2.2.1, hSigned,
    ⟨hf6.2.2.2.2.2.1.1.trans (ff5.1.trans (ff4.1.trans hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)),
     hf6.2.2.2.2.2.1.2.1.trans (ff5.2.1.trans
       (ff4.2.1.trans hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)),
     hf6.2.2.2.2.2.1.2.2.1.trans (ff5.2.2.1.trans
       (ff4.2.2.1.trans hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)),
     hf6.2.2.2.2.2.1.2.2.2.trans (ff5.2.2.2.trans
       (ff4.2.2.2.trans hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2))⟩,
    fun a ha => ?_⟩
  have h1 : a ≠ BitVec.ofNat 10 (dstW + n) := by
    intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
  have h2 : a ≠ BitVec.ofNat 10 (dstW + (n - 1)) := by
    intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
  rw [hf6.2.2.2.2.2.2]; dsimp only; rw [beq_false_of_ne h1, hm5']; dsimp only
  rw [beq_false_of_ne h2]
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
      _ = cPre ++ [cJ0] ++ clks.drop 4 := by rw [xyzz_drop_split1 clks 3 (by omega)]; simp [cJ0]
      _ = cPre ++ [cJ0] ++ cM0 ++ clks.drop 22 := by rw [xyzz_drop_cut clks 4 18]; simp [cM0]
      _ = cPre ++ [cJ0] ++ cM0 ++ cAf0 ++ clks.drop 24 := by
          rw [xyzz_drop_cut clks 22 2]; simp [cAf0]
      _ = _ := by rw [xyzz_drop_cut clks 24 (30 * (n - 1))]; simp [cMid, cEnd]
  -- Pre + jal mac_step (limb 0)
  have rPre := xyzzRun_block_anyClks 0x0894 sgFgPreSteps cPre fs hpc
    (by simp [cPre, sgFgPreSteps, hclks]) rfl sgFg_certs.1
    (by simp [blockReady0, blockReady, sgFgPreSteps, fastOpReady])
  let f1 := execXyzzBlock0 sgFgPreSteps fs
  have pc1 : f1.pc = 0x089a#32 :=
    execXyzzBlock0_pc sgFgPreSteps 0x0894 fs hpc (by decide) (by decide)
  have rJ0 := xyzzRun_step1 0x089a 4 (.jal .x26 0xffffffc8#32) cJ0 f1 pc1
    sgFg_certs.2.1 (fun _ _ _ h => by cases h) trivial
  let f2 := execXyzzOp cJ0 (.jal .x26 0xffffffc8#32) 4 f1
  have hf2 : f2.pc = 0x0862#32 ∧ f2.getR .x26 = 0x089e#32 ∧ f2.getR .x1 = ra ∧
      f2.getR .x2 = 0x0eec#32 ∧ f2.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      f2.getR .x8 = u ∧ f2.getR .x9 = v ∧ f2.getR .x6 = BitVec.ofNat 32 n ∧
      f2.getR .x5 = 0#32 ∧ f2.getR .x11 = 0x0eec#32 + 36#32 ∧ f2.getR .x12 = 0x0eec#32 ∧
      FifosEq f2 fs ∧ f2.mem = fs.mem := by
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hra hx10 hx8 hx9 hx6
    dsimp only at hpc; subst pc_
    simp only [f2, f1, execXyzzBlock0, execXyzzBlock, sgFgPreSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp, hra, hx10, hx8, hx9, hx6, BitVec.zero_add, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      trivial,
      by decide, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  obtain ⟨f3, rM0, pc3, hSum0, hcLo0, hcHi0, hp1_0, hp2_0, r1_3, r2_3, r6_3, _, r8_3, r9_3, r10_3,
    _, _, ff3, m3⟩ := xyzz_sg_mac_step_spec (fs := f2) (clks := cM0) hf2.1 hf2.2.2.2.2.2.1
      hf2.2.2.2.2.2.2.1 hf2.2.2.2.2.2.2.2.2.1 hf2.2.2.2.2.2.2.2.2.2.1 hf2.2.2.2.2.2.2.2.2.2.2.1
      hf2.2.1 (by decide) (by decide) (by decide) (by decide) huv (by decide) (by decide)
      (validRetPc_of_check sgFgRetPcs_ok (by simp))
      (by dsimp only [cM0]; rw [List.length_take, List.length_drop, hclks]; omega)
  -- after0: mv x7, x15; addi x6, x6, -1
  have rAf0 := xyzzRun_block_anyClks 0x089e sgFgAfter0Steps cAf0 f3 pc3
    (by dsimp only [cAf0]; rw [List.length_take, List.length_drop, hclks]; simp [sgFgAfter0Steps])
    rfl sgFg_certs.2.2.1 (by simp [blockReady0, blockReady, sgFgAfter0Steps, fastOpReady])
  let f4 := execXyzzBlock0 sgFgAfter0Steps f3
  have pc4 : f4.pc = 0x08a2#32 :=
    execXyzzBlock0_pc sgFgAfter0Steps 0x089e f3 pc3 (by decide) (by decide)
  have hdecN : BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hf4 : f4.getR .x1 = ra ∧ f4.getR .x2 = 0x0eec#32 ∧ f4.getR .x8 = u ∧ f4.getR .x9 = v ∧
      f4.getR .x5 = f3.getR .x5 ∧ f4.getR .x7 = f3.getR .x15 ∧
      f4.getR .x6 = BitVec.ofNat 32 (n - 1) ∧ f4.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      f4.getR .x11 = 0x0eec#32 + 36#32 + 4#32 ∧ f4.getR .x12 = 0x0eec#32 + 4#32 ∧
      FifosEq f4 f3 ∧ f4.mem = fs.mem := by
    have hr1_3' := r1_3.trans hf2.2.2.1
    have hr2_3' := r2_3.trans hf2.2.2.2.1
    have hr10_3' := r10_3.trans hf2.2.2.2.2.1
    have hr6_3' := r6_3.trans hf2.2.2.2.2.2.2.2.1
    have hm3' := m3.trans hf2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases f3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at hr1_3' hr2_3' hr6_3' r8_3 r9_3 hr10_3' hp1_0 hp2_0
    simp only [f4, execXyzzBlock0, execXyzzBlock, sgFgAfter0Steps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hr1_3', hr2_3', hr6_3', r8_3, r9_3, hr10_3', hp1_0,
        hp2_0,
      BitVec.zero_add, hdecN, hm3', FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  -- Prove base invariant: prev0 % 2^30 = 0 from `2^30 ∣ u*f + v*g`!
  have hInv0 : ((((f3.getR .x15).toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) +
      (2 ^ 32 : Int) * (f3.getR .x5).toInt) =
      u.toInt * (xyzzWordsVal (memReadWords fs.mem 964 1) : Int) +
      v.toInt * (xyzzWordsVal (memReadWords fs.mem 955 1) : Int) := by
    have hm2 : f2.mem = fs.mem := hf2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hm2, show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
      show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide, BitVec.toInt_zero,
        Int.add_zero] at hSum0
    have hmod0 : ((f3.getR .x15).toNat : Int) % (2 ^ 30 : Int) = 0 := by
      have h1 : (((f3.getR .x15).toNat : Int) + (2 ^ 32 : Int) *
        (f3.getR .x5).toInt) % (2 ^ 30 : Int) =
          ((f3.getR .x15).toNat : Int) % (2 ^ 30 : Int) := by
        rw [show (2 ^ 32 : Int) * (f3.getR .x5).toInt = (2 ^ 30 : Int) * (4 *
          (f3.getR .x5).toInt) by omega,
          Int.add_mul_emod_self_left]
      rw [← h1, hSum0, Int.add_emod, Int.mul_emod, Int.mul_emod (v.toInt),
        memSignedVal_mod_pow32 hn, memSignedVal_mod_pow32 hn, ← Int.mul_emod, ← Int.mul_emod,
        ← Int.add_emod]
      exact Int.emod_eq_zero_of_dvd hdvd
    have hdiv0 : (((f3.getR .x15).toNat / 2 ^ 30 : Nat) : Int) * (2 ^ 30 : Int) =
      ((f3.getR .x15).toNat : Int) := by omega
    rw [hdiv0, hSum0]
    simp only [memReadWords, xyzzWordsVal, Nat.mul_zero, Nat.add_zero]
  -- Mid loop (n - 1 iters)
  obtain ⟨f5, cur5, c5v, rMid, pc5, sp5, r1_5, r8_5, r9_5, r5_5, r7_5, r6_5, r10_5, r11_5, r12_5,
    hcLo5, hcHi5, hInv5, ff5, hpres5⟩ :=
    sg_fg_mid_loop hn hn8 hdst fs.mem (n - 1) (by omega) (fs := f4) (clks := cMid)
      pc4 hf4.2.1 hf4.2.2.1 hf4.2.2.2.1 hf4.2.2.2.2.1 hf4.2.2.2.2.2.1 hf4.2.2.2.2.2.2.1
      hf4.2.2.2.2.2.2.2.1 hf4.2.2.2.2.2.2.2.2.1 hf4.2.2.2.2.2.2.2.2.2.1 huv hcLo0 hcHi0
      hf4.2.2.2.2.2.2.2.2.2.2.2 hInv0
      (by dsimp only [cMid]; rw [List.length_take, List.length_drop, hclks]; omega)
  have hsub0 : n - 1 - (n - 1) = 0 := by omega
  have haddN : (n - 1) + 1 = n := by omega
  rw [hsub0] at r6_5; rw [haddN] at r11_5 r12_5 hInv5
  -- Last iter + epilogue
  obtain ⟨fEnd, rEnd, pcEnd, raEnd, spEnd, x8End, x9End, x15End, hSigned, ffEnd, hpresEnd⟩ :=
    sg_fg_last_and_epil (fs := f5) (ra := ra) (dstW := dstW) (n := n) (m0 := fs.mem) (clks := cEnd)
      pc5 sp5 (r1_5.trans hf4.1) r8_5 r9_5 r5_5 r7_5 r6_5 r10_5 r11_5 r12_5 hn hn8 hdst huv
      hcLo5 hcHi5 hpres5 hInv5 hOutLo hOutHi hret
      (by dsimp only [cEnd]; rw [List.length_drop, hclks]; omega)
  have hObsPre : blockObs0 0x0894 sgFgPreSteps fs =
      [ { pc := 0x0894#32, memClass := .none, status := some .stepped }
      , { pc := 0x0896#32, memClass := .none, status := some .stepped }
      , { pc := 0x0898#32, memClass := .none, status := some .stepped } ] := by
    simp only [blockObs0, blockObs, sgFgPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs]
  have hObsAf0 : blockObs0 0x089e sgFgAfter0Steps f3 =
      [ { pc := 0x089e#32, memClass := .none, status := some .stepped }
      , { pc := 0x08a0#32, memClass := .none, status := some .stepped } ] := by
    simp only [blockObs0, blockObs, sgFgAfter0Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs]
  have hfull : XyzzRun (sgUpdateFgPcs n)
      (sgUpdateFgObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 n) fs clks fEnd :=
    xyzzRun_cast (((((rPre.trans rJ0).trans rM0).trans rAf0).trans rMid).trans rEnd)
      (by simp only [sgUpdateFgPcs, List.append_assoc])
      (by rw [hObsPre, hObsAf0]; simp only [sgUpdateFgObs, fastOpObs, List.append_assoc,
            List.cons_append, List.nil_append]) hSplit.symm
  exact ⟨fEnd, hfull, pcEnd, raEnd, spEnd, x8End, x9End, x15End, hSigned,
    ⟨ffEnd.1.trans (ff5.1.trans (hf4.2.2.2.2.2.2.2.2.2.2.1.1.trans
      (ff3.1.trans hf2.2.2.2.2.2.2.2.2.2.2.2.1.1))),
     ffEnd.2.1.trans (ff5.2.1.trans (hf4.2.2.2.2.2.2.2.2.2.2.1.2.1.trans
       (ff3.2.1.trans hf2.2.2.2.2.2.2.2.2.2.2.2.1.2.1))),
     ffEnd.2.2.1.trans (ff5.2.2.1.trans (hf4.2.2.2.2.2.2.2.2.2.2.1.2.2.1.trans
       (ff3.2.2.1.trans hf2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))),
     ffEnd.2.2.2.trans (ff5.2.2.2.trans (hf4.2.2.2.2.2.2.2.2.2.2.1.2.2.2.trans
       (ff3.2.2.2.trans hf2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2)))⟩,
    hpresEnd⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
