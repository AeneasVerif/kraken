/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core2Madd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 2 W0 Add, W1->W2 Fused DblAdd, Phase 4 Z-Fold, & Park (`Ed25519_3Bio.Core2Stages`)

Zero-Kraken-TCB `CoreIoExec` verification of Core 2's inline stage blocks (`ed25519_3core_c2.S`):
1. `c2_w0_add_exec` (`0x05e0..0x0608`): `S0 = pop(X0<-FIFO2) + pop(Y0<-FIFO3)` -> `0x0fb0`
2. `c2_w1w2_dbl_add_exec` (`0x0614..0x0672`): fused `F' = 2*Z2 + pop(G'<-FIFO3)` -> `FIFO0`,
  `0x0fb0`, `FIFO3`
3. `c2_phase4_prep_exec` (`0x06ca..0x070c`): bit-255 Z-fold -> `FIFO1`, `const_inv2_590` -> `FIFO0`
4. `c2_park_end` (`0x072a`): `.Lc2_done` self-loop park (`CoreEndState 2`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord)

private theorem bv32_add_const_c2s {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem readWords_writeWord_out_c2s (m : Imem) (wAddr base : BitVec 32) (n : Nat)
    (v : BitVec 32)
    (hdisj : ∀ j, j < n →
      wAddr.extractLsb' 2 10 ≠ (base + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) :
    readWords (m.writeWord (wAddr.extractLsb' 2 10) v) base n = readWords m base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : wAddr.extractLsb' 2 10 ≠ base.extractLsb' 2 10 := by
      have := hdisj 0 (Nat.zero_lt_succ k)
      simpa using this
    rw [WordMem.readWord_writeWord_ne m h0 v]
    congr 1
    apply ih
    intro j hj
    have h := hdisj (j + 1) (Nat.succ_lt_succ hj)
    have hadd : base + 4#32 + BitVec.ofNat 32 (4 * j) = base + BitVec.ofNat 32 (4 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rwa [hadd]

/-! ## 1. W0 `S0 = pop(X0<-x18) + pop(Y0<-x19)` (`0x05e0..0x0608`) -/

private theorem dec_w0Pop7 :
    decodeSLBlock 2 0x05e0 2 = some
      [(0x05e0, .fifoPop .x13 ⟨2, by decide⟩, 2),
       (0x05e2, .fifoPop .x14 ⟨3, by decide⟩, 2)] := by decide +kernel
private theorem chk_w0CallPre : checkJalAt 2 0x05e4 .x1 (-272) 2 = true := by decide +kernel
private theorem dec_w0Body :
    decodeSLBlock 2 0x05e6 10 = some
      [(0x05e6, .fifoPop .x13 ⟨2, by decide⟩, 2), (0x05e8, .fifoPop .x14 ⟨3, by decide⟩, 2),
       (0x05ea, .bin .add .x14 .x14 .x5, 2), (0x05ec, .bin .sltu .x9 .x14 .x5, 4),
       (0x05f0, .bin .add .x13 .x13 .x14, 2), (0x05f2, .sw .x13 .x10 0, 2),
       (0x05f4, .bin .sltu .x5 .x13 .x14, 4), (0x05f8, .bin .add .x5 .x5 .x9, 2),
       (0x05fa, .imm .addi .x10 .x10 4, 2), (0x05fc, .imm .addi .x8 .x8 (-1), 2)] := by
         decide +kernel
private theorem chk_w0Bne : checkBranchAt 2 0x05fe 1 .x8 .x0 (-24) 2 = true := by decide +kernel
private theorem dec_w0Epi :
    decodeSLBlock 2 0x0600 4 = some
      [(0x0600, .bin .add .x15 .x15 .x5, 2), (0x0602, .sw .x15 .x10 0, 2),
       (0x0604, .imm .addi .x10 .x10 (-28), 2), (0x0606, .bin .add .x11 .x0 .x10, 2)] := by
         decide +kernel

private theorem c2W0AddLoop_exec (n : Nat) :
    ∀ (xs ys : List (BitVec 32)) (st : BioCoreState) (im : Imem) (dst cin : BitVec 32),
      1 ≤ n → n ≤ 7 → xs.length = n → ys.length = n →
      isCoreStackRange 2 dst n →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x05e6#32 → st.regs.X5 = cin → st.regs.X8 = BitVec.ofNat 32 n →
      st.regs.X10 = dst →
      CoreIoExec (activeCoreId 2) (c2W0AddLoopTrace xs ys)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          let (ws, cout) := pfAddLoop xs ys cin
          readWords m dst n = ws ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x0600#32 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X5 = cout ∧ s.regs.X10 = dst + BitVec.ofNat 32 (4 * n) ∧
          s.regs.X15 = st.regs.X15) := by
  induction n with
  | zero =>
    intro _ _ _ _ _ _ hge
    omega
  | succ k ih =>
    intro xs ys st im dst cin _ hle hxLen hyLen hdst hld hnt hnp hpc hx5 hx8 hx10
    cases xs with
    | nil => simp at hxLen
    | cons x xRest =>
    cases ys with
    | nil => simp at hyLen
    | cons y yRest =>
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    have hdStk : isCoreStackAddr 2 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx5 hx8 hx10
    subst tr
    subst pwb
    subst hpc
    subst r5
    subst r8
    subst r10
    let st0 : BioCoreState :=
      ⟨0x05e6#32, ⟨r1, r2, r3, r4, cin, r6, r7, BitVec.ofNat 32 (k + 1), r9, dst, r11,
        r12, r13, r14, r15⟩, r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 2 0x05e6 10 _ st0 im [x, y] dec_w0Body
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set, List.tail]
        exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial,
          hdStk, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
      X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail] at hBody
    have hTr : c2W0AddLoopTrace (x :: xRest) (y :: yRest) =
        ([(0x05e6#32, .fifoPop ⟨2, by decide⟩ x), (0x05e8#32, .fifoPop ⟨3, by decide⟩ y)] ++
          pureOffsTrace 0 [0x05ea, 0x05ec, 0x05f0, 0x05f2, 0x05f4, 0x05f8, 0x05fa, 0x05fc]) ++
        ([(0x05fe#32, .pure)] ++ c2W0AddLoopTrace xRest yRest) := by
      simp only [c2W0AddLoopTrace, c2W0AddIterTrace, pureOffsTrace, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1V : s1.pc = 0x05fe#32 ∧ s1.regs.X2 = r2 ∧
        s1.regs.X5 = (pfAddStep x y cin).2 ∧ s1.regs.X8 = BitVec.ofNat 32 k ∧
        s1.regs.X10 = dst + 4#32 ∧ s1.regs.X15 = r15 ∧
        m1 = im.writeWord (dst.extractLsb' 2 10) (pfAddStep x y cin).1 := by
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
      have hpcFe : (0x05e6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
          2#32 + 2#32 + 2#32 = 0x05fe#32 := by decide
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1, hm1]
      dsimp only [pfAddStep]
      rw [h0i, h4i, hm1i, BitVec.add_zero, hpcFe, hkDec]
      exact ⟨rfl, rfl, BitVec.add_comm _ _, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 2 0x05fe 1 .x8 .x0 (-24) 2 0x05e6#32 0x0600#32 s1 m1
      chk_w0Bne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAgree1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1V.2.2.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      cases xRest with
      | cons _ _ => simp at hxLen
      | nil =>
      cases yRest with
      | cons _ _ => simp at hyLen
      | nil =>
      have hs2Pc : s2.pc = 0x0600#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        dsimp only [pfAddLoop]
        have hrd1 : readWords m1 dst 1 = [(pfAddStep x y cin).1] := by
          simp only [readWords, hs1V.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
        refine ⟨hrd1, hAgree1, hld2, hnt2, hnp2, hs2Pc, ?_, ?_, ?_, ?_⟩
        · rw [hs2]
          exact hs1V.2.1
        · rw [hs2]
          exact hs1V.2.2.1
        · rw [hs2]
          exact hs1V.2.2.2.2.1
        · rw [hs2]
          exact hs1V.2.2.2.2.2.1
    | succ k' =>
      have hs2Pc : s2.pc = 0x05e6#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 := bv32_add_const_c2s (by omega)
      have hRec := ih xRest yRest s2 m1 (dst + 4#32) (pfAddStep x y cin).2
        (by omega) (by omega) (by simpa using hxLen) (by simpa using hyLen)
        ⟨by omega, by omega, by omega⟩ hld2 hnt2 hnp2 hs2Pc
        (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2.1)
        (by rw [hs2]; exact hs1V.2.2.2.2.1)
      refine hRec.conseq (fun _ _ h => h) fun s m hmPost => ?_
      dsimp only [pfAddLoop] at hmPost ⊢
      rcases hl : pfAddLoop xRest yRest (pfAddStep x y cin).2 with ⟨ws, cout⟩
      rw [hl] at hmPost
      dsimp only at hmPost
      rcases hmPost with ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM, hx2M, hx5M, hx10M, hx15M⟩
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = (pfAddStep x y cin).1 := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1V.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        rw [hAgM idx (by rw [hd4ToNat]; omega)]
        exact hAgree1 idx hOut
      have hx10Eq : dst + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) = dst +
        BitVec.ofNat 32 (4 * (k' + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hx10Eq] at hx10M
      rw [hs2] at hx2M hx15M
      dsimp only at hx2M hx15M
      rw [hs1V.2.1] at hx2M
      rw [hs1V.2.2.2.2.2.1] at hx15M
      refine ⟨?_, hAgAll, hldM, hntM, hnpM, hpcM, hx2M, hx5M, hx10M, hx15M⟩
      show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
      rw [hrd0, hrdM]

@[expose] public section

/-- Full `CoreIoExec` specification for Core 2 W0 `S0 = pop(X0<-FIFO2) + pop(Y0<-FIFO3)`
(`0x05e0..0x0608`, `sp = 0x0f90`): writes `pfAdd8Words xs ys` to `0x0fb0`,
  sets `a0 = a1 = 0x0fb0`. -/
theorem c2_w0_add_exec (st : BioCoreState) (im : Imem)
    (xs ys : List (BitVec 32)) (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x05e0#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 2) (c2W0AddTrace xs ys)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0fb0#32 8 = pfAdd8Words xs ys ∧
        imemAgreeOutside im m (0x0fb0 / 4) (0x0fb0 / 4 + 8) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0608#32 ∧ s.regs.X2 = 0x0f90#32 ∧ s.regs.X10 = 0x0fb0#32 ∧
        s.regs.X11 = 0x0fb0#32) := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr
  subst pwb
  subst hpc
  subst r2
  let st0 : BioCoreState :=
    ⟨0x05e0#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPop7 :=
    coreIoExec_of_slBlock 2 0x05e0 2 _ st0 im [xs.getD 7 0#32, ys.getD 7 0#32] dec_w0Pop7
    hload rfl rfl rfl (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini, List.tail]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, X25519_1Bio.setSReg, BioRegs.set, List.headD,
    List.tail] at hPop7
  have hTr : c2W0AddTrace xs ys =
      [(0x05e0#32, .fifoPop ⟨2, by decide⟩ (xs.getD 7 0#32)),
       (0x05e2#32, .fifoPop ⟨3, by decide⟩ (ys.getD 7 0#32))] ++
      ([(0x05e4#32, .pure)] ++
       (c2AddPrefold7Trace ++
        (c2W0AddLoopTrace (xs.take 7) (ys.take 7) ++
         [(0x0600#32, .pure), (0x0602#32, .pure), (0x0604#32, .pure), (0x0606#32, .pure)]))) := by
    simp only [c2W0AddTrace, pureOffsTrace, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  refine hPop7.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1V : s1.pc = 0x05e4#32 ∧ s1.regs.X2 = 0x0f90#32 ∧
      s1.regs.X13 = xs.getD 7 0#32 ∧ s1.regs.X14 = ys.getD 7 0#32 := by
    rw [hs1]
    dsimp only
    exact ⟨by decide, rfl, rfl, rfl⟩
  have hCall := coreIoExec_jal 2 0x05e4 .x1 (-272) 2 0x05e6#32 0x04d4#32 s1 im
    chk_w0CallPre (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
  refine hCall.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPre := c2_add_prefold7_exec s2 im 0x05e6#32 0x0f90#32 (xs.getD 7 0#32) (ys.getD 7 0#32)
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2]; exact hs1V.2.1) (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2)
  refine hPre.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, hx5_3, _, hx8_3, _, hx10_3,
    _, hx15_3, _, _⟩ => ?_
  subst m3
  have hx10_3' : s3.regs.X10 = 0x0fb0#32 := by
    rw [hx10_3]
    decide
  have hLp := c2W0AddLoop_exec 7 (xs.take 7) (ys.take 7) s3 im 0x0fb0#32
    (pfAddPre (xs.getD 7 0#32) (ys.getD 7 0#32)).1 (by omega) (by omega)
    (by simp [hxLen]) (by simp [hyLen]) ⟨by decide, by decide, by decide⟩
    hld3 hnt3 hnp3 hpc3 hx5_3 hx8_3 hx10_3'
  refine hLp.bind fun s4 m4 hPost4 => ?_
  dsimp only [pfAdd8Words]
  rcases hl : pfAddLoop (xs.take 7) (ys.take 7) (pfAddPre (xs.getD 7 0#32) (ys.getD 7 0#32)).1
    with ⟨lo7, c7⟩
  rw [hl] at hPost4
  dsimp only at hPost4
  rcases hPost4 with ⟨hrd7, hAg7, hld4, hnt4, hnp4, hpc4, hx2_4, hx5_4, hx10_4, hx15_4⟩
  have hlo7Len : lo7.length = 7 := by
    have := congrArg List.length hrd7
    simpa [readWords_length] using this.symm
  rw [hx2_3] at hx2_4
  rw [hx15_3] at hx15_4
  have hx10_4' : s4.regs.X10 = 0x0fcc#32 := by
    rw [hx10_4]
    decide
  rcases s4 with ⟨pc4,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr4, pwb4⟩
  dsimp only at hnt4 hnp4 hpc4 hx2_4 hx5_4 hx10_4' hx15_4
  subst tr4
  subst pwb4
  subst hpc4
  subst r2'
  subst r5'
  subst r10'
  subst r15'
  let st4 : BioCoreState :=
    ⟨0x0600#32, ⟨r1', 0x0f90#32, r3', r4', c7, r6', r7', r8', r9', 0x0fcc#32, r11', r12', r13',
      r14', (pfAddPre (xs.getD 7 0#32) (ys.getD 7 0#32)).2⟩, r26', r27', false, none⟩
  have hEpi := coreIoExec_of_slBlock 2 0x0600 4 _ st4 m4 [] dec_w0Epi
    hld4 rfl rfl rfl (by
      dsimp only [st4, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial, trivial, trivial⟩)
  dsimp only [st4, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEpi
  refine hEpi.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have hm5Eq : m = m4.writeWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10)
      ((pfAddPre (xs.getD 7 0#32) (ys.getD 7 0#32)).2 + c7) := by
    rw [hm, h0i, BitVec.add_zero]
  have hAgAll : imemAgreeOutside im m (0x0fb0 / 4) (0x0fb0 / 4 + 8) := fun idx hOut => by
    have hAg8 : imemAgreeOutside m4 m (0x0fb0 / 4 + 7) (0x0fb0 / 4 + 8) := by
      rw [hm5Eq]
      exact imemAgreeOutside_writeWord (by decide) (by decide) _
    rw [hAg8 idx (by omega),
      hAg7 idx (by show idx.toNat < 0x0fb0 / 4 ∨ 0x0fb0 / 4 + 7 ≤ idx.toNat; omega)]
  have hrd8 : readWords m 0x0fb0#32 8 = lo7 ++
    [(pfAddPre (xs.getD 7 0#32) (ys.getD 7 0#32)).2 + c7] := by
    apply List.ext_getElem
    · simp [readWords_length, hlo7Len]
    · intro k hk1 _
      have hk : k < 8 := by
        rw [readWords_length] at hk1
        exact hk1
      rw [readWords_getElem m 0x0fb0#32 8 k hk (by decide)]
      by_cases h7 : k < 7
      · have hne : (0x0fcc#32 : BitVec 32).extractLsb' 2 10 ≠
          (0x0fb0#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := by
          intro h
          have h1 := congrArg BitVec.toNat h
          have h2 :=
            bv32_add_const_c2s (a := 0x0fb0#32) (k := 4 * k)
              (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2] at h1
          omega
        have hRd := readWords_getElem m4 0x0fb0#32 7 k h7 (by decide)
        have hEq : (readWords m4 0x0fb0#32 7)[k]'(by rw [readWords_length]; omega) =
          lo7[k]'(by omega) := by
          simp only [hrd7]
        rw [hm5Eq, WordMem.readWord_writeWord_ne _ hne, ← hRd, hEq,
          List.getElem_append_left (by omega)]
      · have hk7 : k = 7 := by omega
        subst hk7
        have hcc : (0x0fb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 7) = 0x0fcc#32 := by decide
        rw [hcc, hm5Eq, WordMem.readWord_writeWord_same, List.getElem_append_right (by omega)]
        simp [hlo7Len]
  rw [hs]
  dsimp only
  exact ⟨hrd8, hAgAll, hld, rfl, rfl, by decide, rfl, by decide, by decide⟩

end

/-! ## 2. W1->W2 Fused `F' = 2*Z2 + pop(G'<-x19)` -> `x16`, `0x0fb0`, `x19` (`0x0614..0x0672`) -/

private theorem dec_w1w2Pre :
    decodeSLBlock 2 0x0614 19 = some
      [(0x0614, .lw .x13 .x2 60, 2), (0x0616, .fifoPop .x14 ⟨3, by decide⟩, 2),
       (0x0618, .imm .srli .x5 .x13 30, 4), (0x061c, .imm .slli .x13 .x13 2, 2),
       (0x061e, .imm .srli .x13 .x13 1, 2), (0x0620, .imm .srli .x9 .x14 31, 4),
       (0x0624, .imm .slli .x14 .x14 1, 2), (0x0626, .imm .srli .x14 .x14 1, 2),
       (0x0628, .bin .add .x15 .x13 .x14, 4), (0x062c, .imm .srli .x13 .x15 31, 4),
       (0x0630, .bin .add .x5 .x5 .x9, 2), (0x0632, .bin .add .x5 .x5 .x13, 2),
       (0x0634, .imm .slli .x15 .x15 1, 2), (0x0636, .imm .addi .x9 .x0 19, 2),
       (0x0638, .bin .mul .x5 .x5 .x9, 4), (0x063c, .imm .srli .x15 .x15 1, 2),
       (0x063e, .imm .addi .x10 .x2 32, 2), (0x0640, .imm .addi .x8 .x0 7, 2),
       (0x0642, .nop, 2)] := by decide +kernel
private theorem dec_w1w2Body :
    decodeSLBlock 2 0x0644 14 = some
      [(0x0644, .lw .x13 .x10 0, 2), (0x0646, .fifoPop .x14 ⟨3, by decide⟩, 2),
       (0x0648, .imm .srli .x9 .x13 31, 4), (0x064c, .imm .slli .x13 .x13 1, 2),
       (0x064e, .bin .add .x13 .x13 .x5, 2), (0x0650, .bin .sltu .x5 .x13 .x5, 4),
       (0x0654, .bin .add .x13 .x13 .x14, 2), (0x0656, .fifoPush ⟨0, by decide⟩ .x13, 2),
       (0x0658, .bin .sltu .x14 .x13 .x14, 4), (0x065c, .sw .x13 .x10 0, 2),
       (0x065e, .bin .add .x5 .x5 .x9, 2), (0x0660, .bin .add .x5 .x5 .x14, 2),
       (0x0662, .imm .addi .x10 .x10 4, 2), (0x0664, .imm .addi .x8 .x8 (-1), 2)] := by
         decide +kernel
private theorem chk_w1w2Bne : checkBranchAt 2 0x0666 1 .x8 .x0 (-34) 2 = true := by decide +kernel
private theorem dec_w1w2Epi :
    decodeSLBlock 2 0x0668 4 = some
      [(0x0668, .bin .add .x15 .x15 .x5, 2), (0x066a, .sw .x15 .x10 0, 2),
       (0x066c, .fifoPush ⟨0, by decide⟩ .x15, 2), (0x066e, .imm .addi .x10 .x2 32, 2)] := by
         decide +kernel
private theorem chk_w1w2CallPush : checkJalAt 2 0x0670 .x1 (-448) 2 = true := by decide +kernel

private theorem c2W1W2Loop_exec (n : Nat) :
    ∀ (zs gs : List (BitVec 32)) (st : BioCoreState) (im : Imem) (dst cin : BitVec 32),
      1 ≤ n → n ≤ 7 → zs.length = n → gs.length = n →
      isCoreStackRange 2 dst n → readWords im dst n = zs →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x0644#32 → st.regs.X5 = cin → st.regs.X8 = BitVec.ofNat 32 n →
      st.regs.X10 = dst →
      let (fs, cout) := pfDblAddLoop zs gs cin
      CoreIoExec (activeCoreId 2) (c2W1W2LoopTrace gs fs)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          readWords m dst n = fs ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x0668#32 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X5 = cout ∧ s.regs.X10 = dst + BitVec.ofNat 32 (4 * n) ∧
          s.regs.X15 = st.regs.X15) := by
  induction n with
  | zero =>
    intro _ _ _ _ _ _ hge
    omega
  | succ k ih =>
    intro zs gs st im dst cin _ hle hzLen hgLen hdst hrdZ hld hnt hnp hpc hx5 hx8 hx10
    cases zs with
    | nil => simp at hzLen
    | cons z zRest =>
    cases gs with
    | nil => simp at hgLen
    | cons g gRest =>
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    have hz0 : im.readWord (dst.extractLsb' 2 10) = z := by
      have := congrArg List.head? hrdZ
      simpa [readWords] using this
    have hzRest : readWords im (dst + 4#32) k = zRest := by
      have := congrArg List.tail hrdZ
      simpa [readWords] using this
    have hdLoc : isLocalWordAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hdAl⟩
    have hdStk : isCoreStackAddr 2 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx5 hx8 hx10
    subst tr
    subst pwb
    subst hpc
    subst r5
    subst r8
    subst r10
    let st0 : BioCoreState :=
      ⟨0x0644#32, ⟨r1, r2, r3, r4, cin, r6, r7, BitVec.ofNat 32 (k + 1), r9, dst, r11,
        r12, r13, r14, r15⟩, r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 2 0x0644 14 _ st0 im [g] dec_w1w2Body
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hdLoc, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, hdStk, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
      X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail] at hBody
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
    have hs1' : (1 : Int64).toBitVec.toNat = 1 := rfl
    have hs31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    rw [h0i, BitVec.add_zero, hz0, hs1'] at hBody
    dsimp only [pfDblAddLoop]
    rcases hlp : pfDblAddLoop zRest gRest (pfDblAddStep z g cin).2 with ⟨fRest, cout⟩
    have hTr : c2W1W2LoopTrace (g :: gRest) ((pfDblAddStep z g cin).1 :: fRest) =
        ([(0x0644#32, .pure), (0x0646#32, .fifoPop ⟨3, by decide⟩ g)] ++
          pureOffsTrace 0 [0x0648, 0x064c, 0x064e, 0x0650, 0x0654] ++
          [(0x0656#32, .fifoPush ⟨0, by decide⟩ (pfDblAddStep z g cin).1)] ++
          pureOffsTrace 0 [0x0658, 0x065c, 0x065e, 0x0660, 0x0662, 0x0664]) ++
        ([(0x0666#32, .pure)] ++ c2W1W2LoopTrace gRest fRest) := by
      simp only [c2W1W2LoopTrace, c2W1W2IterTrace, pureOffsTrace, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1V : s1.pc = 0x0666#32 ∧ s1.regs.X2 = r2 ∧
        s1.regs.X5 = (pfDblAddStep z g cin).2 ∧ s1.regs.X8 = BitVec.ofNat 32 k ∧
        s1.regs.X10 = dst + 4#32 ∧ s1.regs.X15 = r15 ∧
        m1 = im.writeWord (dst.extractLsb' 2 10) (pfDblAddStep z g cin).1 := by
      have hpc66 : (0x0644#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 +
          2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0666#32 := by decide
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1, hm1]
      dsimp only [pfDblAddStep]
      rw [h4i, hm1i, hs31, hpc66, hkDec]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 2 0x0666 1 .x8 .x0 (-34) 2 0x0644#32 0x0668#32 s1 m1
      chk_w1w2Bne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAgree1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1V.2.2.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      cases zRest with
      | cons _ _ => simp at hzLen
      | nil =>
      cases gRest with
      | cons _ _ => simp at hgLen
      | nil =>
      dsimp only [pfDblAddLoop] at hlp
      injection hlp with hfR hco
      subst hfR
      subst hco
      have hs2Pc : s2.pc = 0x0668#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        have hrd1 : readWords m1 dst 1 = [(pfDblAddStep z g cin).1] := by
          simp only [readWords, hs1V.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
        refine ⟨hrd1, hAgree1, hld2, hnt2, hnp2, hs2Pc, ?_, ?_, ?_, ?_⟩
        · rw [hs2]
          exact hs1V.2.1
        · rw [hs2]
          exact hs1V.2.2.1
        · rw [hs2]
          exact hs1V.2.2.2.2.1
        · rw [hs2]
          exact hs1V.2.2.2.2.2.1
    | succ k' =>
      have hs2Pc : s2.pc = 0x0644#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 := bv32_add_const_c2s (by omega)
      have hrdNext : readWords m1 (dst + 4#32) (k' + 1) = zRest := by
        rw [hs1V.2.2.2.2.2.2, readWords_writeWord_out_c2s _ _ _ _ _ (fun j hj heq => by
          have h1 := congrArg BitVec.toNat heq
          have h2 := bv32_add_const_c2s (a := dst + 4#32) (k := 4 * j) (by omega)
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
            hd4ToNat] at h1
          omega), hzRest]
      have hRec := ih zRest gRest s2 m1 (dst + 4#32) (pfDblAddStep z g cin).2
        (by omega) (by omega) (by simpa using hzLen) (by simpa using hgLen)
        ⟨by omega, by omega, by omega⟩ hrdNext hld2 hnt2 hnp2 hs2Pc
        (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2.1)
        (by rw [hs2]; exact hs1V.2.2.2.2.1)
      rw [hlp] at hRec
      dsimp only at hRec
      refine hRec.conseq (fun _ _ h => h) fun s m ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM,
        hx2M, hx5M, hx10M, hx15M⟩ => ?_
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = (pfDblAddStep z g cin).1 := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1V.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        rw [hAgM idx (by rw [hd4ToNat]; omega)]
        exact hAgree1 idx hOut
      have hx10Eq : dst + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) = dst +
        BitVec.ofNat 32 (4 * (k' + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hx10Eq] at hx10M
      rw [hs2] at hx2M hx15M
      dsimp only at hx2M hx15M
      rw [hs1V.2.1] at hx2M
      rw [hs1V.2.2.2.2.2.1] at hx15M
      refine ⟨?_, hAgAll, hldM, hntM, hnpM, hpcM, hx2M, hx5M, hx10M, hx15M⟩
      show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
      rw [hrd0, hrdM]

@[expose] public section

/-- Full `CoreIoExec` specification for Core 2 W1->W2 fused `F' = 2*Z2 + pop(G'<-FIFO3)`
(`0x0614..0x0672`, `sp = 0x0f90`): writes `F'` to `0x0fb0` and pushes `F'` to `FIFO0` & `FIFO3`. -/
theorem c2_w1w2_dbl_add_exec (st : BioCoreState) (im : Imem)
    (zs gs : List (BitVec 32)) (hzLen : zs.length = 8) (hgLen : gs.length = 8)
    (hrdZ : readWords im 0x0fb0#32 8 = zs)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0614#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    let fs := pfDblAdd8Words zs gs
    CoreIoExec (activeCoreId 2) (c2W1W2DblAddTrace gs fs)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0fb0#32 8 = fs ∧
        imemAgreeOutside im m (0x0fb0 / 4) (0x0fb0 / 4 + 8) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0672#32 ∧ s.regs.X2 = 0x0f90#32) := by
  have hz7 : im.readWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10) = zs.getD 7 0#32 := by
    have h1 := readWords_getElem im 0x0fb0#32 8 7 (by omega) (by decide)
    have h2 : zs.getD 7 0#32 = zs[7]'(by omega) := by simp [List.getD, hzLen]
    have h3 : (readWords im 0x0fb0#32 8)[7]'(by rw [readWords_length]; omega) = zs[7]'(by omega) :=
      by
      simp only [hrdZ]
    rw [h2, ← h3, h1]
    rfl
  have hzLo7 : readWords im 0x0fb0#32 7 = zs.take 7 := by
    apply List.ext_getElem
    · simp [readWords_length, hzLen]
    · intro k hk1 _
      have hk : k < 7 := by
        rw [readWords_length] at hk1
        exact hk1
      have h1 := readWords_getElem im 0x0fb0#32 8 k (by omega) (by decide)
      have h2 : (readWords im 0x0fb0#32 8)[k]'(by rw [readWords_length]; omega) =
        zs[k]'(by omega) := by
        simp only [hrdZ]
      rw [readWords_getElem im 0x0fb0#32 7 k hk (by decide), ← h1, h2, List.getElem_take]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr
  subst pwb
  subst hpc
  subst r2
  let st0 : BioCoreState :=
    ⟨0x0614#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPre := coreIoExec_of_slBlock 2 0x0614 19 _ st0 im [gs.getD 7 0#32] dec_w1w2Pre
    hload rfl rfl rfl (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail] at hPre
  dsimp only
  have hfLen7 :
    (pfDblAddLoop (zs.take 7) (gs.take 7)
      (pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).1).1.length = 7 := by
    have h := (pfDblAdd8Words_spec zs gs hzLen hgLen).1
    dsimp only [pfDblAdd8Words] at h
    simp only [List.length_append, List.length_singleton] at h
    omega
  have hfTake : (pfDblAdd8Words zs gs).take 7 =
      (pfDblAddLoop (zs.take 7) (gs.take 7) (pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).1).1 :=
        by
    dsimp only [pfDblAdd8Words]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hf7 : (pfDblAdd8Words zs gs).getD 7 0#32 =
      (pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).2 +
        (pfDblAddLoop (zs.take 7) (gs.take 7)
          (pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).1).2 := by
    dsimp only [pfDblAdd8Words]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hfLen7]
    rfl
  have hTr : c2W1W2DblAddTrace gs (pfDblAdd8Words zs gs) =
      ([(0x0614#32, .pure), (0x0616#32, .fifoPop ⟨3, by decide⟩ (gs.getD 7 0#32))] ++
        pureOffsTrace 0 [0x0618, 0x061c, 0x061e, 0x0620, 0x0624, 0x0626, 0x0628, 0x062c, 0x0630,
          0x0632, 0x0634, 0x0636, 0x0638, 0x063c, 0x063e, 0x0640, 0x0642]) ++
      (c2W1W2LoopTrace (gs.take 7) ((pfDblAdd8Words zs gs).take 7) ++
       ([(0x0668#32, .pure), (0x066a#32, .pure),
         (0x066c#32, .fifoPush ⟨0, by decide⟩ ((pfDblAdd8Words zs gs).getD 7 0#32)),
         (0x066e#32, .pure)] ++
        ([(0x0670#32, .pure)] ++ fifoPushCTrace 0x04b0 ⟨3, by decide⟩ (pfDblAdd8Words zs gs)))) :=
          by
    simp only [c2W1W2DblAddTrace, pureOffsTrace, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  refine hPre.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1V : s1.pc = 0x0644#32 ∧ s1.regs.X2 = 0x0f90#32 ∧
      s1.regs.X5 = (pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).1 ∧
      s1.regs.X8 = 7#32 ∧ s1.regs.X10 = 0x0fb0#32 ∧
      s1.regs.X15 = (pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).2 := by
    have h60 : (0x0f90#32 : BitVec 32) + (60 : Int64).toBitVec.setWidth 32 = 0x0fcc#32 := by decide
    have h19 : (0#32 : BitVec 32) + (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
    have h7 : (0#32 : BitVec 32) + (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    have h32 : (0x0f90#32 : BitVec 32) + (32 : Int64).toBitVec.setWidth 32 = 0x0fb0#32 := by decide
    have hs30 : (30 : Int64).toBitVec.toNat = 30 := rfl
    have hs31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    have hs2' : (2 : Int64).toBitVec.toNat = 2 := rfl
    have hs1' : (1 : Int64).toBitVec.toNat = 1 := rfl
    have hpc44 : (0x0614#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 +
        2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 =
        0x0644#32 := by decide
    rw [hs1]
    dsimp only [pfDblAddPre]
    rw [h60, hz7, h19, h7, h32, hs30, hs31, hs2', hs1', hpc44]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hfTake]
  have hLp := c2W1W2Loop_exec 7 (zs.take 7) (gs.take 7) s1 im 0x0fb0#32
    (pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).1 (by omega) (by omega)
    (by simp [hzLen]) (by simp [hgLen]) ⟨by decide, by decide, by decide⟩ hzLo7
    hld1 hnt1 hnp1 hs1V.1 hs1V.2.2.1 hs1V.2.2.2.1 hs1V.2.2.2.2.1
  refine hLp.bind fun s2 m2 hPost2 => ?_
  rcases hl : pfDblAddLoop (zs.take 7) (gs.take 7) (pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).1
    with ⟨lo7, c7⟩
  rw [hl] at hPost2 hfLen7 hf7
  dsimp only at hPost2 hfLen7 hf7
  rcases hPost2 with ⟨hrd7, hAg7, hld2, hnt2, hnp2, hpc2, hx2_2, hx5_2, hx10_2, hx15_2⟩
  rw [hs1V.2.1] at hx2_2
  rw [hs1V.2.2.2.2.2] at hx15_2
  have hx10_2' : s2.regs.X10 = 0x0fcc#32 := by
    rw [hx10_2]
    decide
  rcases s2 with ⟨pc2,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr2, pwb2⟩
  dsimp only at hnt2 hnp2 hpc2 hx2_2 hx5_2 hx10_2' hx15_2
  subst tr2
  subst pwb2
  subst hpc2
  subst r2'
  subst r5'
  subst r10'
  subst r15'
  let st2 : BioCoreState :=
    ⟨0x0668#32, ⟨r1', 0x0f90#32, r3', r4', c7, r6', r7', r8', r9', 0x0fcc#32, r11', r12', r13',
      r14', (pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).2⟩, r26', r27', false, none⟩
  have hEpi := coreIoExec_of_slBlock 2 0x0668 4 _ st2 m2 [] dec_w1w2Epi
    hld2 rfl rfl rfl (by
      dsimp only [st2, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial, trivial, trivial⟩)
  dsimp only [st2, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEpi
  rw [hf7]
  refine hEpi.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have hm3Eq : m3 = m2.writeWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10)
      ((pfDblAddPre (zs.getD 7 0#32) (gs.getD 7 0#32)).2 + c7) := by
    rw [hm3, h0i, BitVec.add_zero]
  have hs3V : s3.pc = 0x0670#32 ∧ s3.regs.X2 = 0x0f90#32 ∧ s3.regs.X10 = 0x0fb0#32 := by
    rw [hs3]
    dsimp only
    exact ⟨by decide, rfl, by decide⟩
  have hAgAll : imemAgreeOutside im m3 (0x0fb0 / 4) (0x0fb0 / 4 + 8) := fun idx hOut => by
    have hAg8 : imemAgreeOutside m2 m3 (0x0fb0 / 4 + 7) (0x0fb0 / 4 + 8) := by
      rw [hm3Eq]
      exact imemAgreeOutside_writeWord (by decide) (by decide) _
    rw [hAg8 idx (by omega),
      hAg7 idx (by show idx.toNat < 0x0fb0 / 4 ∨ 0x0fb0 / 4 + 7 ≤ idx.toNat; omega)]
  have hrd8 : readWords m3 0x0fb0#32 8 = pfDblAdd8Words zs gs := by
    dsimp only [pfDblAdd8Words]
    rw [hl]
    dsimp only
    apply List.ext_getElem
    · simp [readWords_length, hfLen7]
    · intro k hk1 _
      have hk : k < 8 := by
        rw [readWords_length] at hk1
        exact hk1
      rw [readWords_getElem m3 0x0fb0#32 8 k hk (by decide)]
      by_cases h7 : k < 7
      · have hne : (0x0fcc#32 : BitVec 32).extractLsb' 2 10 ≠
          (0x0fb0#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := by
          intro h
          have h1 := congrArg BitVec.toNat h
          have h2 :=
            bv32_add_const_c2s (a := 0x0fb0#32) (k := 4 * k)
              (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2] at h1
          omega
        have hRd := readWords_getElem m2 0x0fb0#32 7 k h7 (by decide)
        have hEq : (readWords m2 0x0fb0#32 7)[k]'(by rw [readWords_length]; omega) =
          lo7[k]'(by omega) := by
          simp only [hrd7]
        rw [hm3Eq, WordMem.readWord_writeWord_ne _ hne, ← hRd, hEq,
          List.getElem_append_left (by omega)]
      · have hk7 : k = 7 := by omega
        subst hk7
        have hcc : (0x0fb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 7) = 0x0fcc#32 := by decide
        rw [hcc, hm3Eq, WordMem.readWord_writeWord_same, List.getElem_append_right (by omega)]
        simp [hfLen7]
  have hCallPush := coreIoExec_jal 2 0x0670 .x1 (-448) 2 0x0672#32 0x04b0#32 s3 m3
    chk_w1w2CallPush (by decide) (by decide) hld3 hnt3 hnp3 hs3V.1
  refine hCallPush.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hPush := c2_push_x19_exec s4 m3 0x0fb0#32 0x0672#32 (pfDblAdd8Words zs gs)
    ⟨by decide, by decide⟩ hrd8 (by decide)
    hld4 hnt4 hnp4 (by rw [hs4]) (by rw [hs4]; rfl) (by rw [hs4]; exact hs3V.2.2)
  refine hPush.conseq (fun _ _ h => h) fun s m ⟨hm, hld, hnt', hnp', hpc', hx2', _⟩ => ?_
  subst m
  rw [hs4] at hx2'
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2'
  rw [hs3V.2.1] at hx2'
  exact ⟨hrd8, hAgAll, hld, hnt', hnp', hpc', hx2'⟩

end

/-! ## 3. Phase 4 Z-Fold + `const_inv2_590` Push (`0x06ca..0x070c`) & `.Lc2_done` Park (`0x072a`) -/

private theorem dec_p4FoldPre :
    decodeSLBlock 2 0x06ca 9 = some
      [(0x06ca, .lw .x15 .x2 28, 2), (0x06cc, .imm .slli .x14 .x15 1, 4),
       (0x06d0, .imm .srli .x14 .x14 1, 2), (0x06d2, .sw .x14 .x2 28, 2),
       (0x06d4, .imm .srai .x15 .x15 31, 2), (0x06d6, .imm .andi .x15 .x15 19, 2),
       (0x06d8, .bin .add .x5 .x0 .x15, 2), (0x06da, .bin .add .x10 .x0 .x2, 2),
       (0x06dc, .imm .addi .x15 .x0 8, 2)] := by decide +kernel
private theorem dec_p4SgZBody :
    decodeSLBlock 2 0x06de 7 = some
      [(0x06de, .lw .x14 .x10 0, 2), (0x06e0, .bin .add .x14 .x14 .x5, 2),
       (0x06e2, .bin .sltu .x5 .x14 .x5, 4), (0x06e6, .sw .x14 .x10 0, 2),
       (0x06e8, .fifoPush ⟨1, by decide⟩ .x14, 2), (0x06ea, .imm .addi .x10 .x10 4, 2),
       (0x06ec, .imm .addi .x15 .x15 (-1), 2)] := by decide +kernel
private theorem chk_p4SgZBne : checkBranchAt 2 0x06ee 1 .x15 .x0 (-16) 2 = true := by decide +kernel
private theorem dec_p4Inv2Pre :
    decodeSLBlock 2 0x06f0 3 = some
      [(0x06f0, .imm .lui .x12 .x0 1, 4), (0x06f4, .imm .addi .x12 .x12 (-212), 4),
       (0x06f8, .imm .addi .x11 .x0 8, 2)] := by decide +kernel
private theorem dec_p4Inv2Body :
    decodeSLBlock 2 0x06fa 4 = some
      [(0x06fa, .lw .x14 .x12 0, 2), (0x06fc, .fifoPush ⟨0, by decide⟩ .x14, 2),
       (0x06fe, .imm .addi .x12 .x12 4, 2), (0x0700, .imm .addi .x11 .x11 (-1), 2)] := by
         decide +kernel
private theorem chk_p4Inv2Bne : checkBranchAt 2 0x0702 1 .x11 .x0 (-8) 2 = true := by decide +kernel
private theorem dec_p4InitRegs :
    decodeSLBlock 2 0x0704 4 = some
      [(0x0704, .imm .addi .x10 .x0 (-1), 2), (0x0706, .imm .addi .x11 .x0 (-19), 2),
       (0x0708, .lw .x12 .x2 0, 2), (0x070a, .imm .addi .x7 .x0 20, 2)] := by decide +kernel

private theorem c2SgZLoop_exec (n : Nat) :
    ∀ (zs : List (BitVec 32)) (st : BioCoreState) (im : Imem) (dst cin : BitVec 32),
      1 ≤ n → n ≤ 8 → zs.length = n →
      isCoreStackRange 2 dst n → readWords im dst n = zs →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x06de#32 → st.regs.X5 = cin → st.regs.X10 = dst →
      st.regs.X15 = BitVec.ofNat 32 n →
      let (ws, _) := addCarryLoop zs cin
      CoreIoExec (activeCoreId 2) (c2SgZLoopTrace ws)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          readWords m dst n = ws ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x06f0#32 ∧ s.regs.X2 = st.regs.X2) := by
  induction n with
  | zero =>
    intro _ _ _ _ _ hge
    omega
  | succ k ih =>
    intro zs st im dst cin _ hle hzLen hdst hrdZ hld hnt hnp hpc hx5 hx10 hx15
    cases zs with
    | nil => simp at hzLen
    | cons z zRest =>
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    have hz0 : im.readWord (dst.extractLsb' 2 10) = z := by
      have := congrArg List.head? hrdZ
      simpa [readWords] using this
    have hzRest : readWords im (dst + 4#32) k = zRest := by
      have := congrArg List.tail hrdZ
      simpa [readWords] using this
    have hdLoc : isLocalWordAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hdAl⟩
    have hdStk : isCoreStackAddr 2 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx5 hx10 hx15
    subst tr
    subst pwb
    subst hpc
    subst r5
    subst r10
    subst r15
    let st0 : BioCoreState :=
      ⟨0x06de#32,
        ⟨r1, r2, r3, r4, cin, r6, r7, r8, r9, dst, r11, r12, r13, r14, BitVec.ofNat 32 (k + 1)⟩,
       r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 2 0x06de 7 _ st0 im [] dec_p4SgZBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hdLoc, trivial, trivial, hdStk, trivial, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
      X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBody
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
    rw [h0i, BitVec.add_zero, hz0] at hBody
    dsimp only [addCarryLoop]
    rcases hlp : addCarryLoop zRest (if (z + cin).ult cin then 1#32 else 0#32) with ⟨wRest, cout⟩
    have hTr : c2SgZLoopTrace ((z + cin) :: wRest) =
        [(0x06de#32, .pure), (0x06e0#32, .pure), (0x06e2#32, .pure), (0x06e6#32, .pure),
         (0x06e8#32, .fifoPush ⟨1, by decide⟩ (z + cin)),
         (0x06ea#32, .pure), (0x06ec#32, .pure)] ++
        ([(0x06ee#32, .pure)] ++ c2SgZLoopTrace wRest) := by
      simp only [c2SgZLoopTrace, pureOffsTrace, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1V : s1.pc = 0x06ee#32 ∧ s1.regs.X2 = r2 ∧
        s1.regs.X5 = (if (z + cin).ult cin then 1#32 else 0#32) ∧
        s1.regs.X10 = dst + 4#32 ∧ s1.regs.X15 = BitVec.ofNat 32 k ∧
        m1 = im.writeWord (dst.extractLsb' 2 10) (z + cin) := by
      have hpcEe : (0x06de#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 =
          0x06ee#32 := by decide
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1, hm1]
      dsimp only
      rw [h4i, hm1i, hpcEe, hkDec]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 2 0x06ee 1 .x15 .x0 (-16) 2 0x06de#32 0x06f0#32 s1 m1
      chk_p4SgZBne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAgree1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1V.2.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      cases zRest with
      | cons _ _ => simp at hzLen
      | nil =>
      dsimp only [addCarryLoop] at hlp
      injection hlp with hwR _
      subst hwR
      have hs2Pc : s2.pc = 0x06f0#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        have hrd1 : readWords m1 dst 1 = [z + cin] := by
          simp only [readWords, hs1V.2.2.2.2.2, WordMem.readWord_writeWord_same]
        exact ⟨hrd1, hAgree1, hld2, hnt2, hnp2, hs2Pc, by rw [hs2]; exact hs1V.2.1⟩
    | succ k' =>
      have hs2Pc : s2.pc = 0x06de#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 := bv32_add_const_c2s (by omega)
      have hrdNext : readWords m1 (dst + 4#32) (k' + 1) = zRest := by
        rw [hs1V.2.2.2.2.2, readWords_writeWord_out_c2s _ _ _ _ _ (fun j hj heq => by
          have h1 := congrArg BitVec.toNat heq
          have h2 := bv32_add_const_c2s (a := dst + 4#32) (k := 4 * j) (by omega)
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
            hd4ToNat] at h1
          omega), hzRest]
      have hRec := ih zRest s2 m1 (dst + 4#32) (if (z + cin).ult cin then 1#32 else 0#32)
        (by omega) (by omega) (by simpa using hzLen) ⟨by omega, by omega, by omega⟩ hrdNext
        hld2 hnt2 hnp2 hs2Pc (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2.1)
        (by rw [hs2]; exact hs1V.2.2.2.2.1)
      rw [hlp] at hRec
      dsimp only at hRec
      refine hRec.conseq (fun _ _ h => h) fun s m ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM, hx2M⟩ => ?_
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = z + cin := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1V.2.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        rw [hAgM idx (by rw [hd4ToNat]; omega)]
        exact hAgree1 idx hOut
      rw [hs2] at hx2M
      dsimp only at hx2M
      rw [hs1V.2.1] at hx2M
      refine ⟨?_, hAgAll, hldM, hntM, hnpM, hpcM, hx2M⟩
      show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
      rw [hrd0, hrdM]

private theorem c2Inv2Loop_exec (n : Nat) :
    ∀ (ws : List (BitVec 32)) (st : BioCoreState) (im : Imem) (src : BitVec 32),
      1 ≤ n → n ≤ 8 → ws.length = n →
      isLocalWordRange src n → readWords im src n = ws →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x06fa#32 → st.regs.X11 = BitVec.ofNat 32 n → st.regs.X12 = src →
      CoreIoExec (activeCoreId 2) (c2Inv2LoopTrace ws)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = im ∧ coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x0704#32 ∧ s.regs.X2 = st.regs.X2) := by
  induction n with
  | zero =>
    intro _ _ _ _ hge
    omega
  | succ k ih =>
    intro ws st im src _ hle hwLen hsrc hrd hld hnt hnp hpc hx11 hx12
    cases ws with
    | nil => simp at hwLen
    | cons w wRest =>
    rcases hsrc with ⟨hsAl, hsLt⟩
    have hw0 : im.readWord (src.extractLsb' 2 10) = w := by
      have := congrArg List.head? hrd
      simpa [readWords] using this
    have hwRest : readWords im (src + 4#32) k = wRest := by
      have := congrArg List.tail hrd
      simpa [readWords] using this
    have hsLoc : isLocalWordAddr (src + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hsAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx11 hx12
    subst tr
    subst pwb
    subst hpc
    subst r11
    subst r12
    let st0 : BioCoreState :=
      ⟨0x06fa#32,
        ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, BitVec.ofNat 32 (k + 1), src, r13, r14, r15⟩,
       r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 2 0x06fa 4 _ st0 im [] dec_p4Inv2Body
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hsLoc, trivial, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
      X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBody
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
    rw [h0i, BitVec.add_zero, hw0] at hBody
    have hTr : c2Inv2LoopTrace (w :: wRest) =
        [(0x06fa#32, .pure), (0x06fc#32, .fifoPush ⟨0, by decide⟩ w),
         (0x06fe#32, .pure), (0x0700#32, .pure)] ++
        ([(0x0702#32, .pure)] ++ c2Inv2LoopTrace wRest) := by
      simp only [c2Inv2LoopTrace, List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    subst m1
    have hs1V : s1.pc = 0x0702#32 ∧ s1.regs.X2 = r2 ∧
        s1.regs.X11 = BitVec.ofNat 32 k ∧ s1.regs.X12 = src + 4#32 := by
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1]
      dsimp only
      rw [h4i, hm1i, hkDec]
      exact ⟨by decide, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 2 0x0702 1 .x11 .x0 (-8) 2 0x06fa#32 0x0704#32 s1 im
      chk_p4Inv2Bne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    cases k with
    | zero =>
      cases wRest with
      | cons _ _ => simp at hwLen
      | nil =>
      have hs2Pc : s2.pc = 0x0704#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        exact ⟨rfl, hld2, hnt2, hnp2, hs2Pc, by rw [hs2]; exact hs1V.2.1⟩
    | succ k' =>
      have hs2Pc : s2.pc = 0x06fa#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hs4ToNat : (src + 4#32).toNat = src.toNat + 4 := bv32_add_const_c2s (by omega)
      have hRec := ih wRest s2 im (src + 4#32) (by omega) (by omega) (by simpa using hwLen)
        ⟨by omega, by omega⟩ hwRest hld2 hnt2 hnp2 hs2Pc
        (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2)
      refine hRec.conseq (fun _ _ h => h) fun s m ⟨hm, hldM, hntM, hnpM, hpcM, hx2M⟩ => ?_
      rw [hs2] at hx2M
      dsimp only at hx2M
      rw [hs1V.2.1] at hx2M
      exact ⟨hm, hldM, hntM, hnpM, hpcM, hx2M⟩

@[expose] public section

/-- Full `CoreIoExec` spec for Core 2 Phase 4 preparation (`0x06ca..0x070c`, `sp = 0x0f90`):
folds bit 255 of `Z` at `0(sp)` into `Zf = c2FoldZWords zs`, writes `Zf` to `0(sp)`, pushes
`Zf` to `FIFO1`, pushes `c2ConstInv2Words` (`0x0f2c`) to `FIFO0`, and initializes
`(a0, a1, a2, t2) = (-1, -19, Zf[0], 20)` for the 20-round SafeGCD loop. -/
theorem c2_phase4_prep_exec (st : BioCoreState) (im : Imem)
    (zs : List (BitVec 32)) (hzLen : zs.length = 8) (hrdZ : readWords im 0x0f90#32 8 = zs)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x06ca#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    let zf := c2FoldZWords zs
    CoreIoExec (activeCoreId 2) (c2Phase4PrepTrace zf)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = zf ∧
        imemAgreeOutside im m (0x0f90 / 4) (0x0f90 / 4 + 8) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x070c#32 ∧ s.regs.X2 = 0x0f90#32 ∧
        s.regs.X10 = (-1#32 : BitVec 32) ∧ s.regs.X11 = (-19#32 : BitVec 32) ∧
        s.regs.X12 = zf.getD 0 0#32 ∧ s.regs.X7 = 20#32) := by
  have hz7 : im.readWord ((0x0fac#32 : BitVec 32).extractLsb' 2 10) = zs.getD 7 0#32 := by
    have h1 := readWords_getElem im 0x0f90#32 8 7 (by omega) (by decide)
    have h2 : zs.getD 7 0#32 = zs[7]'(by omega) := by simp [List.getD, hzLen]
    have h3 : (readWords im 0x0f90#32 8)[7]'(by rw [readWords_length]; omega) = zs[7]'(by omega) :=
      by
      simp only [hrdZ]
    rw [h2, ← h3, h1]
    rfl
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr
  subst pwb
  subst hpc
  subst r2
  let st0 : BioCoreState :=
    ⟨0x06ca#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPre := coreIoExec_of_slBlock 2 0x06ca 9 _ st0 im [] dec_p4FoldPre
    hload rfl rfl rfl (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, trivial, trivial, ⟨by decide, by decide, by decide⟩,
        trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  dsimp only
  have hTr : c2Phase4PrepTrace (c2FoldZWords zs) =
      pureOffsTrace 0 [0x06ca, 0x06cc, 0x06d0, 0x06d2, 0x06d4, 0x06d6, 0x06d8, 0x06da, 0x06dc] ++
      (c2SgZLoopTrace (c2FoldZWords zs) ++
       (pureOffsTrace 0 [0x06f0, 0x06f4, 0x06f8] ++
        (c2Inv2LoopTrace c2ConstInv2Words ++
         pureOffsTrace 0 [0x0704, 0x0706, 0x0708, 0x070a]))) := by
    simp only [c2Phase4PrepTrace, List.append_assoc]
  rw [hTr]
  refine hPre.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  let z7 := zs.getD 7 0#32
  let z7' := (z7 <<< 1).ushiftRight 1
  let c0 := (z7.sshiftRight 31) &&& 19#32
  have hs1V : s1.pc = 0x06de#32 ∧ s1.regs.X2 = 0x0f90#32 ∧ s1.regs.X5 = c0 ∧
      s1.regs.X10 = 0x0f90#32 ∧ s1.regs.X15 = 8#32 ∧
      m1 = im.writeWord ((0x0fac#32 : BitVec 32).extractLsb' 2 10) z7' := by
    have h28 : (0x0f90#32 : BitVec 32) + (28 : Int64).toBitVec.setWidth 32 = 0x0fac#32 := by decide
    have h19 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := rfl
    have h8 : (0#32 : BitVec 32) + (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    have hs1' : (1 : Int64).toBitVec.toNat = 1 := rfl
    have hs31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    have hpcDe : (0x06ca#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
        2#32 + 2#32 = 0x06de#32 := by decide
    rw [hs1, hm1]
    dsimp only [z7, z7', c0]
    rw [h28, hz7, h19, h8, hs1', hs31, BitVec.zero_add, BitVec.zero_add, hpcDe]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrdM1 : readWords m1 0x0f90#32 8 = zs.take 7 ++ [z7'] := by
    apply List.ext_getElem
    · simp [readWords_length, hzLen]
    · intro k hk1 _
      have hk : k < 8 := by
        rw [readWords_length] at hk1
        exact hk1
      rw [readWords_getElem m1 0x0f90#32 8 k hk (by decide)]
      by_cases h7 : k < 7
      · have hne : (0x0fac#32 : BitVec 32).extractLsb' 2 10 ≠
          (0x0f90#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := by
          intro h
          have h1 := congrArg BitVec.toNat h
          have h2 :=
            bv32_add_const_c2s (a := 0x0f90#32) (k := 4 * k)
              (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2] at h1
          omega
        have hRd := readWords_getElem im 0x0f90#32 8 k (by omega) (by decide)
        have hEq : (readWords im 0x0f90#32 8)[k]'(by rw [readWords_length]; omega) =
          zs[k]'(by omega) := by
          simp only [hrdZ]
        rw [hs1V.2.2.2.2.2, WordMem.readWord_writeWord_ne _ hne, ← hRd, hEq,
          List.getElem_append_left (by simp [hzLen]; omega), List.getElem_take]
      · have hk7 : k = 7 := by omega
        subst hk7
        have hac : (0x0f90#32 : BitVec 32) + BitVec.ofNat 32 (4 * 7) = 0x0fac#32 := by decide
        rw [hac, hs1V.2.2.2.2.2, WordMem.readWord_writeWord_same,
          List.getElem_append_right (by simp [hzLen])]
        simp [hzLen]
  have hSgZ := c2SgZLoop_exec 8 (zs.take 7 ++ [z7']) s1 m1 0x0f90#32 c0
    (by omega) (by omega) (by simp [hzLen]) ⟨by decide, by decide, by decide⟩ hrdM1
    hld1 hnt1 hnp1 hs1V.1 hs1V.2.2.1 hs1V.2.2.2.1 hs1V.2.2.2.2.1
  dsimp only [c2FoldZWords]
  rcases hlp : addCarryLoop (zs.take 7 ++ [z7']) c0 with ⟨zf, cout⟩
  rw [hlp] at hSgZ
  dsimp only at hSgZ
  refine hSgZ.bind fun s2 m2 ⟨hrdZf, hAg2, hld2, hnt2, hnp2, hpc2, hx2_2⟩ => ?_
  rw [hs1V.2.1] at hx2_2
  have hAgAll : imemAgreeOutside im m2 (0x0f90 / 4) (0x0f90 / 4 + 8) := fun idx hOut => by
    rw [hAg2 idx (by show idx.toNat < 0x0f90 / 4 ∨ 0x0f90 / 4 + 8 ≤ idx.toNat; omega),
      hs1V.2.2.2.2.2, WordMem.readWord_writeWord_ne im (fun heq => by
        rw [← heq] at hOut; revert hOut; decide)]
  rcases s2 with ⟨pc2,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr2, pwb2⟩
  dsimp only at hnt2 hnp2 hpc2 hx2_2
  subst tr2
  subst pwb2
  subst hpc2
  subst r2'
  let st2 : BioCoreState :=
    ⟨0x06f0#32,
      ⟨r1', 0x0f90#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hInvPre := coreIoExec_of_slBlock 2 0x06f0 3 _ st2 m2 [] dec_p4Inv2Pre
    hld2 rfl rfl rfl
      (by dsimp only [st2, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st2, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hInvPre
  refine hInvPre.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst m3
  have hs3V : s3.pc = 0x06fa#32 ∧ s3.regs.X2 = 0x0f90#32 ∧ s3.regs.X11 = 8#32 ∧
    s3.regs.X12 = 0x0f2c#32 := by
    rw [hs3]
    dsimp only
    exact ⟨by decide, rfl, by decide, by decide⟩
  have hInvRd : readWords m2 0x0f2c#32 8 = c2ConstInv2Words := by
    have h := readWords_rodata8 2 m2 512 hld2 (by decide)
    exact h
  have hInvLen : c2ConstInv2Words.length = 8 := by
    have h := congrArg List.length hInvRd
    simpa [readWords_length] using h.symm
  have hInvLp := c2Inv2Loop_exec 8 c2ConstInv2Words s3 m2 0x0f2c#32 (by omega) (by omega) hInvLen
    ⟨by decide, by decide⟩ hInvRd hld3 hnt3 hnp3 hs3V.1 hs3V.2.2.1 hs3V.2.2.2
  refine hInvLp.bind fun s4 m4 ⟨hm4, hld4, hnt4, hnp4, hpc4, hx2_4⟩ => ?_
  subst m4
  rw [hs3V.2.1] at hx2_4
  rcases s4 with ⟨pc4,
    ⟨r1'', r2'', r3'', r4'', r5'', r6'', r7'', r8'', r9'', r10'', r11'', r12'', r13'', r14'',
      r15''⟩,
    r26'', r27'', tr4, pwb4⟩
  dsimp only at hnt4 hnp4 hpc4 hx2_4
  subst tr4
  subst pwb4
  subst hpc4
  subst r2''
  let st4 : BioCoreState :=
    ⟨0x0704#32,
      ⟨r1'', 0x0f90#32, r3'', r4'', r5'', r6'', r7'', r8'', r9'', r10'', r11'', r12'', r13'', r14'',
        r15''⟩,
     r26'', r27'', false, none⟩
  have hInit := coreIoExec_of_slBlock 2 0x0704 4 _ st4 m2 [] dec_p4InitRegs
    hld4 rfl rfl rfl (by
      dsimp only [st4, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, ⟨by decide, by decide⟩, trivial, trivial⟩)
  dsimp only [st4, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hInit
  refine hInit.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hzf0 : m2.readWord ((0x0f90#32 : BitVec 32).extractLsb' 2 10) = zf.getD 0 0#32 := by
    have hzfLen : zf.length = 8 := by
      have := congrArg List.length hrdZf
      simpa [readWords_length] using this.symm
    have h1 := readWords_getElem m2 0x0f90#32 8 0 (by omega) (by decide)
    have h2 : zf.getD 0 0#32 = zf[0]'(by omega) := by simp [List.getD, hzfLen]
    have h3 : (readWords m2 0x0f90#32 8)[0]'(by rw [readWords_length]; omega) = zf[0]'(by omega) :=
      by
      simp only [hrdZf]
    rw [h2, ← h3, h1]
    rfl
  rw [hs]
  dsimp only
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  rw [h0i, BitVec.add_zero, hzf0]
  exact ⟨hrdZf, hAgAll, hld, rfl, rfl, by decide, rfl, by decide, by decide, rfl, by decide⟩

/-- Core 2 `.Lc2_done` self-loop (`j 0x072a`) establishes `CoreEndState 2` at `0x072a`. -/
theorem c2_park_end (st : BioCoreState) (im : Imem)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x072a#32) : CoreEndState 2 st im :=
  coreEndState_park 2 (by decide) 0x072a 2 st im (by decide +kernel) (by decide) hload hnt hnp hpc

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
