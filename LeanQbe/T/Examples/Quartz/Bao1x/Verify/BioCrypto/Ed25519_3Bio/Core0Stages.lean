/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulTop
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core0Tail
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 0 Init, Phase 4 Prep, & Phase 5 Mul/Pop Stages (`Ed25519_3Bio.Core0Stages`)

Zero-Kraken-TCB `CoreIoExec` verification of Core 0's non-addsub/non-SafeGCD/non-freeze stages
(`ed25519_3core_c0.S`):
1. `c0_start_pop_fwd_exec` (`0x0000` -> `0x05f4..0x0610`): `_start` -> pop scalar `r` ->
   start cycle timer (`x31`) -> push `r` -> C1 -> pop `cmd_hi21,
     cmd_lo21` -> ready for `fe_sub_ba_fifo`
2. `c0_init_tail_exec` (`0x0612..0x0620` -> `0x0672`): push `E_init` -> C2, wait `ev0`, pop `X2`,
   set `j = 21`, jump to `.Lc0_madd_lo`
3. `c0_phase4_prep_exec` (`0x068e..0x06ac`): zero `d = 0` at `0x0fb0`,
  pop `e = inv2_590` -> `0x0fd0`,
   set round counter `20` and `x26 = 96`
4. `c0_phase5_mid_exec` (`0x070e..0x071a`): push `z_inv` -> C1, compute `x = X * z_inv` -> `0x0f90`
5. `c0_phase5_pop_y_exec` (`0x071c..0x0720`): pop `y` from C1 -> `0x0fb0`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord)

@[expose] public section

/-! ## 1. Pure IO Traces & PC-Independence for Core 0 Stages -/

/-- Exact IO trace of Core 0 `_start` through scalar fwd & `cmd_21` pop (`0x0000` -> `0x0610`). -/
noncomputable def c0StartPopFwdTrace (rs : List (BitVec 32)) (cmdHi21 cmdLo21 : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(0x0000#32, .pure), (0x0004#32, .pure), (0x05f4#32, .pure), (0x05f6#32, .pure),
   (0x05f8#32, .pure)] ++
  fifoPop2xTrace 0x055e ⟨0, by decide⟩ rs ++
  [(0x05fa#32, .readClk), (0x05fc#32, .pure), (0x05fe#32, .pure)] ++
  fifoPush2xTrace 0x0572 ⟨1, by decide⟩ rs ++
  [(0x0600#32, .fifoPop ⟨0, by decide⟩ cmdHi21),
   (0x0602#32, .fifoPop ⟨0, by decide⟩ cmdLo21),
   (0x0604#32, .pure), (0x0606#32, .pure), (0x060a#32, .pure), (0x060e#32, .pure)]

/-- Exact IO trace of Core 0 init tail (`0x0612..0x0620` -> `0x0672`). -/
noncomputable def c0InitTailTrace (eInit x2 : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0612#32, .pure)] ++
  fifoPush2xTrace 0x0596 ⟨2, by decide⟩ eInit ++
  [(0x0614#32, .pure), (0x0616#32, .pure)] ++
  waitEvTrace 0x05be false 1#32 ++
  [(0x0618#32, .pure), (0x061a#32, .pure)] ++
  fifoPop2xTrace 0x05aa ⟨2, by decide⟩ x2 ++
  [(0x061c#32, .pure), (0x061e#32, .pure), (0x0620#32, .pure)]

/-- Exact IO trace of Core 0 Phase 4 prep (`0x068e..0x06ac`). -/
noncomputable def c0Phase4PrepTrace (inv2 : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 (
    [0x068e, 0x0690, 0x0692] ++
    (List.replicate 8 [0x0694, 0x0698, 0x069a, 0x069c]).flatten ++
    [0x069e, 0x06a0]) ++
  fifoPop2xTrace 0x055e ⟨0, by decide⟩ inv2 ++
  pureOffsTrace 0 [0x06a2, 0x06a4, 0x06a6, 0x06aa]

/-- Exact IO trace of Core 0 Phase 5 `z_inv` push + `x = X * z_inv` (`0x070e..0x071a`). -/
noncomputable def c0Phase5MidTrace (zInv : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x070e#32, .pure), (0x0710#32, .pure)] ++
  fifoPush2xTrace 0x0572 ⟨1, by decide⟩ zInv ++
  [(0x0712#32, .pure), (0x0714#32, .pure), (0x0716#32, .pure), (0x0718#32, .pure)] ++
  feMulMemTrace 0

/-- Exact IO trace of Core 0 Phase 5 `y` pop from `FIFO0` (`0x071c..0x0720`). -/
noncomputable def c0Phase5PopYTrace (yIn : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x071c#32, .pure), (0x071e#32, .pure)] ++ fifoPop2xTrace 0x055e ⟨0, by decide⟩ yIn

theorem c0StartPopFwdTrace_pcs_indep (r₁ r₂ : List (BitVec 32)) (h₁ l₁ h₂ l₂ : BitVec 32)
    (hr1 : r₁.length = 8) (hr2 : r₂.length = 8) :
    (c0StartPopFwdTrace r₁ h₁ l₁).map Prod.fst = (c0StartPopFwdTrace r₂ h₂ l₂).map Prod.fst := by
  match r₁, hr1, r₂, hr2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c0StartPopFwdTrace, List.map_append]
    rfl

theorem c0InitTailTrace_pcs_indep (e₁ x₁ e₂ x₂ : List (BitVec 32))
    (he1 : e₁.length = 8) (hx1 : x₁.length = 8) (he2 : e₂.length = 8) (hx2 : x₂.length = 8) :
    (c0InitTailTrace e₁ x₁).map Prod.fst = (c0InitTailTrace e₂ x₂).map Prod.fst := by
  match e₁, he1, x₁, hx1, e₂, he2, x₂, hx2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c0InitTailTrace, List.map_append]
    rfl

theorem c0Phase4PrepTrace_pcs_indep (a₁ a₂ : List (BitVec 32))
    (h1 : a₁.length = 8) (h2 : a₂.length = 8) :
    (c0Phase4PrepTrace a₁).map Prod.fst = (c0Phase4PrepTrace a₂).map Prod.fst := by
  match a₁, h1, a₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c0Phase4PrepTrace, List.map_append]
    rfl

theorem c0Phase5MidTrace_pcs_indep (z₁ z₂ : List (BitVec 32))
    (h1 : z₁.length = 8) (h2 : z₂.length = 8) :
    (c0Phase5MidTrace z₁).map Prod.fst = (c0Phase5MidTrace z₂).map Prod.fst := by
  match z₁, h1, z₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c0Phase5MidTrace, List.map_append]
    rfl

theorem c0Phase5PopYTrace_pcs_indep (y₁ y₂ : List (BitVec 32))
    (h1 : y₁.length = 8) (h2 : y₂.length = 8) :
    (c0Phase5PopYTrace y₁).map Prod.fst = (c0Phase5PopYTrace y₂).map Prod.fst := by
  match y₁, h1, y₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c0Phase5PopYTrace, List.map_append]
    rfl

end

private theorem bv32_add_const_c0s {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem readWords_agree_frame_c0s (im m : Imem) (base : BitVec 32) (n : Nat)
    (hbase : base.toNat + 4 * n ≤ 0x1000)
    (hfr : ∀ k, k < n → m.readWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      im.readWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10)) :
    readWords m base n = readWords im base n := by
  apply List.ext_getElem
  · simp [readWords_length]
  · intro k hk1 _
    have hk : k < n := by
      rw [readWords_length] at hk1
      exact hk1
    rw [readWords_getElem m base n k hk (by omega), readWords_getElem im base n k hk (by omega),
      hfr k hk]

/-! ## 2. Core 0 Init (`0x0000` -> `0x0610` & `0x0612` -> `0x0672`) -/

private theorem dec_c0Start :
    decodeSLBlock 0 0x0000 1 = some [(0x0000, .imm .lui .x2 .x0 1, 4)] := by decide +kernel
private theorem chk_c0StartJ : checkJalAt 0 0x0004 .x0 1520 2 = true := by decide +kernel
private theorem dec_c0MainPro :
    decodeSLBlock 0 0x05f4 2 = some
      [(0x05f4, .imm .addi .x2 .x2 (-112), 2), (0x05f6, .bin .add .x10 .x0 .x2, 2)] := by
        decide +kernel
private theorem chk_c0CallPopR : checkJalAt 0 0x05f8 .x1 (-154) 2 = true := by decide +kernel
private theorem chk_c0ClkRd : checkClkRdAt 0 0x05fa .x13 2 = true := by decide +kernel
private theorem dec_c0SwClk :
    decodeSLBlock 0 0x05fc 1 = some [(0x05fc, .sw .x13 .x2 108, 2)] := by decide +kernel
private theorem chk_c0CallPushR : checkJalAt 0 0x05fe .x1 (-140) 2 = true := by decide +kernel
private theorem dec_c0PopCmds21 :
    decodeSLBlock 0 0x0600 6 = some
      [(0x0600, .fifoPop .x14 ⟨0, by decide⟩, 2), (0x0602, .fifoPop .x13 ⟨0, by decide⟩, 2),
       (0x0604, .sw .x13 .x2 100, 2), (0x0606, .imm .andi .x13 .x14 2047, 4),
       (0x060a, .imm .addi .x11 .x13 1852, 4), (0x060e, .imm .addi .x10 .x2 32, 2)] := by
         decide +kernel
private theorem chk_c0InitPushE : checkJalAt 0 0x0612 .x1 (-124) 2 = true := by decide +kernel
private theorem dec_c0InitLi1 :
    decodeSLBlock 0 0x0614 1 = some [(0x0614, .imm .addi .x10 .x0 1, 2)] := by decide +kernel
private theorem chk_c0InitWait : checkJalAt 0 0x0616 .x1 (-88) 2 = true := by decide +kernel
private theorem dec_c0InitMvSp :
    decodeSLBlock 0 0x0618 1 = some [(0x0618, .bin .add .x10 .x0 .x2, 2)] := by decide +kernel
private theorem chk_c0InitPopX2 : checkJalAt 0 0x061a .x1 (-112) 2 = true := by decide +kernel
private theorem dec_c0InitJ21 :
    decodeSLBlock 0 0x061c 2 = some
      [(0x061c, .imm .addi .x10 .x0 21, 2), (0x061e, .sw .x10 .x2 96, 2)] := by decide +kernel
private theorem chk_c0InitJMl : checkJalAt 0 0x0620 .x0 82 2 = true := by decide +kernel

@[expose] public section

/-- Full `CoreIoExec` specification for Core 0 `_start` through scalar forward & `cmd_21` pop
(`0x0000` -> `0x0610`, `sp = 0x0f90`). -/
theorem c0_start_pop_fwd_exec (st : BioCoreState) (im : Imem)
    (rs : List (BitVec 32)) (cmdHi21 cmdLo21 : BitVec 32) (hrLen : rs.length = 8)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    CoreIoExec (activeCoreId 0) (c0StartPopFwdTrace rs cmdHi21 cmdLo21)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0610#32 ∧ s.regs.X2 = 0x0f90#32 ∧
        s.regs.X10 = 0x0fb0#32 ∧ s.regs.X11 = (cmdHi21 &&& 0x7ff#32) + 0x73c#32) := by
  have hTr : c0StartPopFwdTrace rs cmdHi21 cmdLo21 =
      [(0x0000#32, .pure)] ++
      ([(0x0004#32, .pure)] ++
       ([(0x05f4#32, .pure), (0x05f6#32, .pure)] ++
        ([(0x05f8#32, .pure)] ++
         (fifoPop2xTrace 0x055e ⟨0, by decide⟩ rs ++
          ([(0x05fa#32, .readClk)] ++
           ([(0x05fc#32, .pure)] ++
            ([(0x05fe#32, .pure)] ++
             (fifoPush2xTrace 0x0572 ⟨1, by decide⟩ rs ++
              [(0x0600#32, .fifoPop ⟨0, by decide⟩ cmdHi21),
               (0x0602#32, .fifoPop ⟨0, by decide⟩ cmdLo21),
               (0x0604#32, .pure), (0x0606#32, .pure), (0x060a#32, .pure),
                 (0x060e#32, .pure)])))))))) := by
    simp only [c0StartPopFwdTrace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hStart := coreIoExec_of_slBlock 0 0x0000 1 _ st im [] dec_c0Start
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hStart
  refine hStart.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hJ := coreIoExec_jal 0 0x0004 .x0 1520 2 0x0006#32 0x05f4#32 s1 im
    chk_c0StartJ (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hJ.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hs2V : s2.pc = 0x05f4#32 ∧ s2.regs.X2 = 0x1000#32 := by
    refine ⟨by rw [hs2], ?_⟩
    rw [hs2, hs1]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    decide
  rcases s2 with ⟨pc2, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr2, pwb2⟩
  dsimp only at hnt2 hnp2 hs2V
  rcases hs2V with ⟨rfl, rfl⟩
  subst tr2
  subst pwb2
  let st2 : BioCoreState :=
    ⟨0x05f4#32, ⟨r1, 0x1000#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPro := coreIoExec_of_slBlock 0 0x05f4 2 _ st2 im [] dec_c0MainPro
    hld2 rfl rfl rfl
      (by dsimp only [st2, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st2, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPro
  refine hPro.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst m3
  have hCallPop := coreIoExec_jal 0 0x05f8 .x1 (-154) 2 0x05fa#32 0x055e#32 s3 im
    chk_c0CallPopR (by decide) (by decide) hld3 hnt3 hnp3 (by rw [hs3]; dsimp only; decide)
  refine hCallPop.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hPop := c0_pop_x16_exec s4 im 0x0f90#32 0x05fa#32 rs hrLen ⟨by decide, by decide, by decide⟩
    (by decide) hld4 hnt4 hnp4 (by rw [hs4]) (by rw [hs4]; rfl)
    (by rw [hs4, hs3]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hPop.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx2_5, hx10_5⟩ => ?_
  have hx2_5' : s5.regs.X2 = 0x0f90#32 := by
    rw [hx2_5, hs4, hs3]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    decide
  have hrdR : readWords m5 0x0f90#32 8 = rs := by
    rw [hm5]
    have h := readWords_writeWords_same im 0x0f90#32 rs (by decide) (by rw [hrLen]; decide)
    rwa [hrLen] at h
  have hClk := coreIoExec_clkRd 0 0x05fa .x13 2 s5 m5 chk_c0ClkRd hld5 hnt5 hnp5 hpc5
  refine hClk.bind fun s6 m6 ⟨⟨clkVal, hs6⟩, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hSw := coreIoExec_of_slBlock 0 0x05fc 1 _ s6 m5 [] dec_c0SwClk
    hld6 hnt6 hnp6 (by rw [hs6]) (by
      dsimp only [SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      rw [hs6]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_5']
      exact ⟨⟨by decide, by decide, by decide⟩, trivial⟩)
  dsimp only [evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hSw
  refine hSw.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  have hm7Eq : m7 = m5.writeWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) clkVal := by
    rw [hm7, hs6]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    rw [hx2_5',
      show (0x0f90#32 : BitVec 32) + (108 : Int64).toBitVec.setWidth 32 = 0x0ffc#32 by decide]
  have hrdR7 : readWords m7 0x0f90#32 8 = rs := by
    rw [← hrdR]
    exact readWords_agree_frame_c0s m5 m7 0x0f90#32 8 (by decide) fun k hk => by
      rw [hm7Eq, WordMem.readWord_writeWord_ne m5 (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        have h2 :=
          bv32_add_const_c0s (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega)]
  have hCallPush := coreIoExec_jal 0 0x05fe .x1 (-140) 2 0x0600#32 0x0572#32 s7 m7
    chk_c0CallPushR (by decide) (by decide) hld7 hnt7 hnp7
    (by rw [hs7, hs6]; dsimp only; decide)
  refine hCallPush.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  have hPush := c0_push_x17_exec s8 m7 0x0f90#32 0x0600#32 rs ⟨by decide, by decide⟩ hrdR7
    (by decide) hld8 hnt8 hnp8 (by rw [hs8]) (by rw [hs8]; rfl)
    (by rw [hs8, hs7, hs6]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; exact hx10_5)
  refine hPush.bind fun s9 m9 ⟨hm9, hld9, hnt9, hnp9, hpc9, hx2_9, _⟩ => ?_
  subst m9
  have hx2_9' : s9.regs.X2 = 0x0f90#32 := by
    rw [hx2_9, hs8, hs7, hs6]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    exact hx2_5'
  rcases s9 with ⟨pc9,
    ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
    r26a, r27a, tr9, pwb9⟩
  dsimp only at hnt9 hnp9 hpc9 hx2_9'
  subst tr9
  subst pwb9
  subst hpc9
  subst r2a
  let st9 : BioCoreState :=
    ⟨0x0600#32,
      ⟨r1a, 0x0f90#32, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
     r26a, r27a, false, none⟩
  have hCmds := coreIoExec_of_slBlock 0 0x0600 6 _ st9 m7 [cmdHi21, cmdLo21] dec_c0PopCmds21
    hld9 rfl rfl rfl (by
      dsimp only [st9, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set, List.tail]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ⟨by decide, by decide, by decide⟩,
        trivial, trivial, trivial, trivial⟩)
  dsimp only [st9, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail] at hCmds
  refine hCmds.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  have h100 : (0x0f90#32 : BitVec 32) + (100 : Int64).toBitVec.setWidth 32 = 0x0ff4#32 := by decide
  have h2047 : (2047 : Int64).toBitVec.setWidth 32 = 0x7ff#32 := by decide
  have h1852 : (1852 : Int64).toBitVec.setWidth 32 = 0x73c#32 := by decide
  have hCmd : m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 := by
    rw [hm, h100, WordMem.readWord_writeWord_same]
  rw [hs]
  dsimp only
  rw [h2047, h1852]
  exact ⟨hCmd, hld, rfl, rfl, by decide, rfl, by decide, rfl⟩

/-- Full `CoreIoExec` spec for Core 0 init tail (`0x0612..0x0620` -> `0x0672`, `sp = 0x0f90`). -/
theorem c0_init_tail_exec (st : BioCoreState) (im : Imem)
    (eInit x2 : List (BitVec 32)) (hxLen : x2.length = 8)
    (hrdE : readWords im 0x0fb0#32 8 = eInit)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0612#32) (hx2 : st.regs.X2 = 0x0f90#32) (hx10 : st.regs.X10 = 0x0fb0#32) :
    CoreIoExec (activeCoreId 0) (c0InitTailTrace eInit x2)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = x2 ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = 21#32 ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0672#32 ∧ s.regs.X2 = 0x0f90#32) := by
  have hTr : c0InitTailTrace eInit x2 =
      [(0x0612#32, .pure)] ++
      (fifoPush2xTrace 0x0596 ⟨2, by decide⟩ eInit ++
       ([(0x0614#32, .pure)] ++
        ([(0x0616#32, .pure)] ++
         (waitEvTrace 0x05be false 1#32 ++
          ([(0x0618#32, .pure)] ++
           ([(0x061a#32, .pure)] ++
            (fifoPop2xTrace 0x05aa ⟨2, by decide⟩ x2 ++
             ([(0x061c#32, .pure), (0x061e#32, .pure)] ++ [(0x0620#32, .pure)])))))))) := by
    simp only [c0InitTailTrace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hCallP := coreIoExec_jal 0 0x0612 .x1 (-124) 2 0x0614#32 0x0596#32 st im
    chk_c0InitPushE (by decide) (by decide) hload hnt hnp hpc
  refine hCallP.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hPush := c0_push_x18_exec s1 im 0x0fb0#32 0x0614#32 eInit ⟨by decide, by decide⟩
    hrdE (by decide) hld1 hnt1 hnp1 (by rw [hs1]) (by rw [hs1]; rfl) (by rw [hs1]; exact hx10)
  refine hPush.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx2_2, _⟩ => ?_
  subst m2
  rw [hs1] at hx2_2
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_2
  rw [hx2] at hx2_2
  have hLi1 := coreIoExec_of_slBlock 0 0x0614 1 _ s2 im [] dec_c0InitLi1
    hld2 hnt2 hnp2 hpc2 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi1
  refine hLi1.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst m3
  have hCallW := coreIoExec_jal 0 0x0616 .x1 (-88) 2 0x0618#32 0x05be#32 s3 im
    chk_c0InitWait (by decide) (by decide) hld3 hnt3 hnp3
    (by rw [hs3]; dsimp only; rw [hpc2]; decide)
  refine hCallW.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hW := c0_wait_ev_exec s4 im 1#32 0x0618#32 (by decide) (by decide) hld4 hnt4 hnp4
    (by rw [hs4]) (by rw [hs4]; rfl)
      (by rw [hs4, hs3]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx2_5, _, _⟩ => ?_
  subst m5
  rw [hs4, hs3] at hx2_5
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_5
  rw [hx2_2] at hx2_5
  have hMv := coreIoExec_of_slBlock 0 0x0618 1 _ s5 im [] dec_c0InitMvSp
    hld5 hnt5 hnp5 hpc5 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hMv
  refine hMv.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hCallPop := coreIoExec_jal 0 0x061a .x1 (-112) 2 0x061c#32 0x05aa#32 s6 im
    chk_c0InitPopX2 (by decide) (by decide) hld6 hnt6 hnp6
    (by rw [hs6]; dsimp only; rw [hpc5]; decide)
  refine hCallPop.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hPop := c0_pop_x18_exec s7 im 0x0f90#32 0x061c#32 x2 hxLen ⟨by decide, by decide, by decide⟩
    (by decide) hld7 hnt7 hnp7 (by rw [hs7]) (by rw [hs7]; rfl)
    (by rw [hs7, hs6]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_5]; decide)
  refine hPop.bind fun s8 m8 ⟨hm8, hld8, hnt8, hnp8, hpc8, hx2_8, _⟩ => ?_
  rw [hs7, hs6] at hx2_8
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_8
  rw [hx2_5] at hx2_8
  rcases s8 with ⟨pc8, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr8, pwb8⟩
  dsimp only at hnt8 hnp8 hpc8 hx2_8
  subst tr8
  subst pwb8
  subst hpc8
  subst r2
  let st8 : BioCoreState :=
    ⟨0x061c#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hJ21 := coreIoExec_of_slBlock 0 0x061c 2 _ st8 m8 [] dec_c0InitJ21
    hld8 rfl rfl rfl (by
      dsimp only [st8, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial⟩)
  dsimp only [st8, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hJ21
  refine hJ21.bind fun s9 m9 ⟨hs9, hm9, hld9, hnt9, hnp9⟩ => ?_
  have hm9Eq : m9 = m8.writeWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) 21#32 := by
    rw [hm9, show (0x0f90#32 : BitVec 32) + (96 : Int64).toBitVec.setWidth 32 = 0x0ff0#32 by decide,
      show (0#32 : BitVec 32) + (21 : Int64).toBitVec.setWidth 32 = 21#32 by decide]
  have hJMl := coreIoExec_jal 0 0x0620 .x0 82 2 0x0622#32 0x0672#32 s9 m9
    chk_c0InitJMl (by decide) (by decide) hld9 hnt9 hnp9 (by rw [hs9]; dsimp only; decide)
  refine hJMl.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hrdX2 : readWords m9 0x0f90#32 8 = x2 := by
    have h8 : readWords m8 0x0f90#32 8 = x2 := by
      rw [hm8]
      have h := readWords_writeWords_same im 0x0f90#32 x2 (by decide) (by rw [hxLen]; decide)
      rwa [hxLen] at h
    rw [← h8]
    exact readWords_agree_frame_c0s m8 m9 0x0f90#32 8 (by decide) fun k hk => by
      rw [hm9Eq, WordMem.readWord_writeWord_ne m8 (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        have h2 :=
          bv32_add_const_c0s (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega)]
  have hAg8 := imemAgreeOutside_writeWords (im := im) (base := 0x0f90#32) (ws := x2)
    (lo := 0x0f90 / 4) (hi := 0x0f90 / 4 + 8)
    (by decide) (by decide) (by rw [hxLen]; decide) (by rw [hxLen]; decide)
  refine ⟨hrdX2, by rw [hm9Eq, WordMem.readWord_writeWord_same], ?_, hld, hnt', hnp',
    by rw [hs], by rw [hs, hs9]; rfl⟩
  rw [hm9Eq, WordMem.readWord_writeWord_ne m8 (by decide), hm8]
  exact hAg8 _ (Or.inr (by decide))

end

/-! ## 3. Core 0 Phase 4 Prep (`0x068e..0x06ac`) & Phase 5 Mid/PopY (`0x070e..0x0720`) -/

private theorem dec_c0P4Pre1 :
    decodeSLBlock 0 0x068e 3 = some
      [(0x068e, .imm .addi .x2 .x2 (-64), 2), (0x0690, .imm .addi .x10 .x2 96, 2),
       (0x0692, .imm .addi .x15 .x0 8, 2)] := by decide +kernel
private theorem dec_c0P4ZeroBody :
    decodeSLBlock 0 0x0694 3 = some
      [(0x0694, .sw .x0 .x10 0, 4), (0x0698, .imm .addi .x10 .x10 4, 2),
       (0x069a, .imm .addi .x15 .x15 (-1), 2)] := by decide +kernel
private theorem chk_c0P4ZeroBne : checkBranchAt 0 0x069c 1 .x15 .x0 (-8) 2 = true := by
  decide +kernel
private theorem dec_c0P4Add128 :
    decodeSLBlock 0 0x069e 1 = some [(0x069e, .imm .addi .x10 .x2 128, 2)] := by decide +kernel
private theorem chk_c0P4PopE : checkJalAt 0 0x06a0 .x1 (-322) 2 = true := by decide +kernel
private theorem dec_c0P4Post :
    decodeSLBlock 0 0x06a2 4 = some
      [(0x06a2, .imm .addi .x13 .x0 20, 2), (0x06a4, .sw .x13 .x2 168, 2),
       (0x06a6, .imm .addi .x26 .x0 96, 4), (0x06aa, .nop, 2)] := by decide +kernel
private theorem dec_c0P5Add32 :
    decodeSLBlock 0 0x070e 1 = some [(0x070e, .imm .addi .x10 .x2 32, 2)] := by decide +kernel
private theorem chk_c0P5PushZinv : checkJalAt 0 0x0710 .x1 (-414) 2 = true := by decide +kernel
private theorem dec_c0P5MulArgs :
    decodeSLBlock 0 0x0712 3 = some
      [(0x0712, .bin .add .x10 .x0 .x2, 2), (0x0714, .bin .add .x11 .x0 .x2, 2),
       (0x0716, .imm .addi .x12 .x2 32, 2)] := by decide +kernel
private theorem chk_c0P5Mul : checkJalAt 0 0x0718 .x1 (-1516) 2 = true := by decide +kernel
private theorem dec_c0P5PopYArg :
    decodeSLBlock 0 0x071c 1 = some [(0x071c, .imm .addi .x10 .x2 32, 2)] := by decide +kernel
private theorem chk_c0P5PopY : checkJalAt 0 0x071e .x1 (-448) 2 = true := by decide +kernel

private theorem c0P4ZeroLoop_exec (n : Nat) :
    ∀ (st : BioCoreState) (im : Imem) (dst : BitVec 32),
      1 ≤ n → n ≤ 8 → isCoreStackRange 0 dst n →
      coreImemLoaded 0 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x0694#32 → st.regs.X10 = dst → st.regs.X15 = BitVec.ofNat 32 n →
      CoreIoExec (activeCoreId 0)
        (pureOffsTrace 0 (List.replicate n [0x0694, 0x0698, 0x069a, 0x069c]).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          readWords m dst n = List.replicate n 0#32 ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x069e#32 ∧ s.regs.X2 = st.regs.X2) := by
  induction n with
  | zero =>
    intro _ _ _ hge
    omega
  | succ k ih =>
    intro st im dst _ hle hdst hld hnt hnp hpc hx10 hx15
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    have hdStk : isCoreStackAddr 0 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx10 hx15
    subst tr
    subst pwb
    subst hpc
    subst r10
    subst r15
    let st0 : BioCoreState :=
      ⟨0x0694#32,
        ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, r11, r12, r13, r14, BitVec.ofNat 32 (k + 1)⟩,
       r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 0 0x0694 3 _ st0 im [] dec_c0P4ZeroBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hdStk, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set] at hBody
    have hTr : pureOffsTrace 0 (List.replicate (k + 1) [0x0694, 0x0698, 0x069a, 0x069c]).flatten =
        [(0x0694#32, .pure), (0x0698#32, .pure), (0x069a#32, .pure)] ++
        ([(0x069c#32, .pure)] ++
          pureOffsTrace 0 (List.replicate k [0x0694, 0x0698, 0x069a, 0x069c]).flatten) := by
      simp only [List.replicate_succ, List.flatten_cons, pureOffsTrace, List.map_cons,
        List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1V : s1.pc = 0x069c#32 ∧ s1.regs.X2 = r2 ∧ s1.regs.X10 = dst + 4#32 ∧
        s1.regs.X15 = BitVec.ofNat 32 k ∧ m1 = im.writeWord (dst.extractLsb' 2 10) 0#32 := by
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1, hm1]
      dsimp only
      rw [h0i, h4i, hm1i, BitVec.add_zero, hkDec]
      exact ⟨by decide, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 0 0x069c 1 .x15 .x0 (-8) 2 0x0694#32 0x069e#32 s1 m1
      chk_c0P4ZeroBne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAg1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1V.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      have hs2Pc : s2.pc = 0x069e#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        have hrd1 : readWords m1 dst 1 = [0#32] := by
          simp only [readWords, hs1V.2.2.2.2, WordMem.readWord_writeWord_same]
        exact ⟨hrd1, hAg1, hld2, hnt2, hnp2, hs2Pc, by rw [hs2]; exact hs1V.2.1⟩
    | succ k' =>
      have hs2Pc : s2.pc = 0x0694#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 := bv32_add_const_c0s (by omega)
      have hRec := ih s2 m1 (dst + 4#32) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
        hld2 hnt2 hnp2 hs2Pc (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2.1)
      refine hRec.conseq (fun _ _ h => h) fun s m ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM, hx2M⟩ => ?_
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = 0#32 := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1V.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        rw [hAgM idx (by rw [hd4ToNat]; omega)]
        exact hAg1 idx hOut
      rw [hs2] at hx2M
      dsimp only at hx2M
      rw [hs1V.2.1] at hx2M
      refine ⟨?_, hAgAll, hldM, hntM, hnpM, hpcM, hx2M⟩
      show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
      rw [hrd0, hrdM]
      rfl

@[expose] public section

/-- Full `CoreIoExec` spec for Core 0 Phase 4 prep (`0x068e..0x06ac`, `sp: 0x0f90 -> 0x0f50`):
zeroes `d` at `0x0fb0..0x0fcc`, pops `e = inv2` at `0x0fd0..0x0fec`, sets `0x0ff8 = 20`,
`x26 = 96`, and preserves `X` at `0x0f90..0x0fac`. -/
theorem c0_phase4_prep_exec (st : BioCoreState) (im : Imem)
    (inv2 : List (BitVec 32)) (hiLen : inv2.length = 8)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x068e#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 0) (c0Phase4PrepTrace inv2)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0fb0#32 8 = List.replicate 8 0#32 ∧
        readWords m 0x0fd0#32 8 = inv2 ∧
        m.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = 20#32 ∧
        imemAgreeOutside im m (0x0fb0 / 4) (0x0ffc / 4) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x06ac#32 ∧ s.regs.X2 = 0x0f50#32 ∧ s.gpioMask = 96#32) := by
  have hTr : c0Phase4PrepTrace inv2 =
      [(0x068e#32, .pure), (0x0690#32, .pure), (0x0692#32, .pure)] ++
      (pureOffsTrace 0 (List.replicate 8 [0x0694, 0x0698, 0x069a, 0x069c]).flatten ++
       ([(0x069e#32, .pure)] ++
        ([(0x06a0#32, .pure)] ++
         (fifoPop2xTrace 0x055e ⟨0, by decide⟩ inv2 ++
          [(0x06a2#32, .pure), (0x06a4#32, .pure), (0x06a6#32, .pure), (0x06aa#32, .pure)])))) := by
    simp only [c0Phase4PrepTrace, pureOffsTrace, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr
  subst pwb
  subst hpc
  subst r2
  let st0 : BioCoreState :=
    ⟨0x068e#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPre := coreIoExec_of_slBlock 0 0x068e 3 _ st0 im [] dec_c0P4Pre1
    hload rfl rfl rfl
      (by dsimp only [st0, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPre
  refine hPre.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1V : s1.pc = 0x0694#32 ∧ s1.regs.X2 = 0x0f50#32 ∧ s1.regs.X10 = 0x0fb0#32 ∧
    s1.regs.X15 = 8#32 := by
    rw [hs1]
    dsimp only
    exact ⟨by decide, by decide, by decide, by decide⟩
  have hZero := c0P4ZeroLoop_exec 8 s1 im 0x0fb0#32 (by omega) (by omega)
    ⟨by decide, by decide, by decide⟩ hld1 hnt1 hnp1 hs1V.1 hs1V.2.2.1 hs1V.2.2.2
  refine hZero.bind fun s2 m2 ⟨hrdD, hAg2, hld2, hnt2, hnp2, hpc2, hx2_2⟩ => ?_
  rw [hs1V.2.1] at hx2_2
  have hAdd := coreIoExec_of_slBlock 0 0x069e 1 _ s2 m2 [] dec_c0P4Add128
    hld2 hnt2 hnp2 hpc2 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd
  refine hAdd.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst m3
  have hCallPop := coreIoExec_jal 0 0x06a0 .x1 (-322) 2 0x06a2#32 0x055e#32 s3 m2
    chk_c0P4PopE (by decide) (by decide) hld3 hnt3 hnp3
    (by rw [hs3]; dsimp only; rw [hpc2]; decide)
  refine hCallPop.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hPop :=
    c0_pop_x16_exec s4 m2 0x0fd0#32 0x06a2#32 inv2 hiLen ⟨by decide, by decide, by decide⟩
    (by decide) hld4 hnt4 hnp4 (by rw [hs4]) (by rw [hs4]; rfl)
    (by rw [hs4, hs3]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_2]; decide)
  refine hPop.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx2_5, _⟩ => ?_
  have hx2_5' : s5.regs.X2 = 0x0f50#32 := by
    rw [hx2_5, hs4, hs3]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    exact hx2_2
  have hAg5 : imemAgreeOutside m2 m5 (0x0fd0 / 4) (0x0fd0 / 4 + 8) := by
    rw [hm5]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hiLen]; decide)
      (by rw [hiLen]; decide)
  have hrdE5 : readWords m5 0x0fd0#32 8 = inv2 := by
    rw [hm5]
    have h := readWords_writeWords_same m2 0x0fd0#32 inv2 (by decide) (by rw [hiLen]; decide)
    rwa [hiLen] at h
  rcases s5 with ⟨pc5,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr5, pwb5⟩
  dsimp only at hnt5 hnp5 hpc5 hx2_5'
  subst tr5
  subst pwb5
  subst hpc5
  subst r2'
  let st5 : BioCoreState :=
    ⟨0x06a2#32,
      ⟨r1', 0x0f50#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hPost := coreIoExec_of_slBlock 0 0x06a2 4 _ st5 m5 [] dec_c0P4Post
    hld5 rfl rfl rfl (by
      dsimp only [st5, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial, trivial, trivial⟩)
  dsimp only [st5, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPost
  refine hPost.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  have hmEq : m = m5.writeWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) 20#32 := by
    rw [hm, show (0x0f50#32 : BitVec 32) + (168 : Int64).toBitVec.setWidth 32 = 0x0ff8#32 by decide,
      show (0#32 : BitVec 32) + (20 : Int64).toBitVec.setWidth 32 = 20#32 by decide]
  have hrdD' : readWords m 0x0fb0#32 8 = List.replicate 8 0#32 := by
    rw [← hrdD]
    exact readWords_agree_frame_c0s m2 m 0x0fb0#32 8 (by decide) fun k hk => by
      have h2 :=
        bv32_add_const_c0s (a := 0x0fb0#32) (k := 4 * k) (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
      rw [hmEq, WordMem.readWord_writeWord_ne m5 (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega),
        hAg5 _ (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            h2]; omega))]
  have hrdE' : readWords m 0x0fd0#32 8 = inv2 := by
    rw [← hrdE5]
    exact readWords_agree_frame_c0s m5 m 0x0fd0#32 8 (by decide) fun k hk => by
      have h2 :=
        bv32_add_const_c0s (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
      rw [hmEq, WordMem.readWord_writeWord_ne m5 (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega)]
  have hAgAll : imemAgreeOutside im m (0x0fb0 / 4) (0x0ffc / 4) := fun idx hOut => by
    rw [hmEq, WordMem.readWord_writeWord_ne m5 (fun heq => by
      rw [← heq] at hOut; revert hOut; decide),
      hAg5 idx (by show idx.toNat < 0x0fd0 / 4 ∨ 0x0fd0 / 4 + 8 ≤ idx.toNat; omega),
      hAg2 idx (by show idx.toNat < 0x0fb0 / 4 ∨ 0x0fb0 / 4 + 8 ≤ idx.toNat; omega)]
  rw [hs]
  dsimp only
  exact ⟨hrdD', hrdE', by rw [hmEq, WordMem.readWord_writeWord_same], hAgAll, hld, rfl, rfl,
    by decide, rfl, by decide⟩

/-- Full `CoreIoExec` spec for Core 0 Phase 5 `z_inv` push + `x = X*z_inv` (`0x070e..0x071a`). -/
theorem c0_phase5_mid_exec (st : BioCoreState) (im : Imem)
    (xIn zInv : List (BitVec 32)) (hxLen : xIn.length = 8) (hzLen : zInv.length = 8)
    (hrdX : readWords im 0x0f90#32 8 = xIn) (hrdZ : readWords im 0x0fb0#32 8 = zInv)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x070e#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 0) (c0Phase5MidTrace zInv)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = feMulWords xIn zInv ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x071a#32 ∧ s.regs.X2 = 0x0f90#32 ∧ s.regs.X10 = 0x0f90#32) := by
  have hTr : c0Phase5MidTrace zInv =
      [(0x070e#32, .pure)] ++
      ([(0x0710#32, .pure)] ++
       (fifoPush2xTrace 0x0572 ⟨1, by decide⟩ zInv ++
        ([(0x0712#32, .pure), (0x0714#32, .pure), (0x0716#32, .pure)] ++
         ([(0x0718#32, .pure)] ++ feMulMemTrace 0)))) := by
    simp only [c0Phase5MidTrace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hAdd := coreIoExec_of_slBlock 0 0x070e 1 _ st im [] dec_c0P5Add32
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd
  refine hAdd.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallP := coreIoExec_jal 0 0x0710 .x1 (-414) 2 0x0712#32 0x0572#32 s1 im
    chk_c0P5PushZinv (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallP.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPush := c0_push_x17_exec s2 im 0x0fb0#32 0x0712#32 zInv ⟨by decide, by decide⟩ hrdZ
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2]; decide)
  refine hPush.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, _⟩ => ?_
  subst m3
  rw [hs2, hs1] at hx2_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_3
  rw [hx2] at hx2_3
  rcases s3 with ⟨pc3, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hpc3 hx2_3
  subst tr3
  subst pwb3
  subst hpc3
  subst r2
  let st3 : BioCoreState :=
    ⟨0x0712#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hArgs := coreIoExec_of_slBlock 0 0x0712 3 _ st3 im [] dec_c0P5MulArgs
    hld3 rfl rfl rfl
      (by dsimp only [st3, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hArgs
  refine hArgs.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallMul := coreIoExec_jal 0 0x0718 .x1 (-1516) 2 0x071a#32 0x012c#32 s4 im
    chk_c0P5Mul (by decide) (by decide) hld4 hnt4 hnp4 (by rw [hs4]; dsimp only; decide)
  refine hCallMul.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hMul := feMul_exec 0 s5 im 0x0f90#32 0x0f90#32 0x0f90#32 0x0fb0#32 0x071a#32
    xIn zInv hxLen hzLen ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdX hrdZ (by decide)
    hld5 hnt5 hnp5 (by rw [hs5]; rfl) (by rw [hs5]; rfl) (by rw [hs5, hs4]; rfl)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMul.conseq (fun _ _ h => h) fun s m ⟨hrdOut, _, hld, hnt', hnp', hpc', hx2', hx10'⟩ =>
    ⟨hrdOut, hld, hnt', hnp', hpc', hx2', hx10'⟩

/-- Full `CoreIoExec` specification for Core 0 Phase 5 `y` pop from `FIFO0` (`0x071c..0x0720`). -/
theorem c0_phase5_pop_y_exec (st : BioCoreState) (im : Imem)
    (yIn : List (BitVec 32)) (hyLen : yIn.length = 8)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x071c#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 0) (c0Phase5PopYTrace yIn)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0fb0#32 8 = yIn ∧
        imemAgreeOutside im m (0x0fb0 / 4) (0x0fb0 / 4 + 8) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0720#32 ∧ s.regs.X2 = 0x0f90#32 ∧ s.regs.X10 = 0x0fb0#32) := by
  have hTr : c0Phase5PopYTrace yIn =
      [(0x071c#32, .pure)] ++ ([(0x071e#32, .pure)] ++ fifoPop2xTrace 0x055e ⟨0, by decide⟩ yIn) :=
        by
    simp only [c0Phase5PopYTrace, List.cons_append, List.nil_append]
  rw [hTr]
  have hAdd := coreIoExec_of_slBlock 0 0x071c 1 _ st im [] dec_c0P5PopYArg
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd
  refine hAdd.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallPop := coreIoExec_jal 0 0x071e .x1 (-448) 2 0x0720#32 0x055e#32 s1 im
    chk_c0P5PopY (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallPop.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPop := c0_pop_x16_exec s2 im 0x0fb0#32 0x0720#32 yIn hyLen ⟨by decide, by decide, by decide⟩
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2]; decide)
  refine hPop.conseq (fun _ _ h => h) fun s m ⟨hm, hld, hnt', hnp', hpc', hx2', hx10'⟩ => ?_
  rw [hs2, hs1] at hx2'
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2'
  rw [hx2] at hx2'
  have hrdY : readWords m 0x0fb0#32 8 = yIn := by
    rw [hm]
    have h := readWords_writeWords_same im 0x0fb0#32 yIn (by decide) (by rw [hyLen]; decide)
    rwa [hyLen] at h
  have hAg : imemAgreeOutside im m (0x0fb0 / 4) (0x0fb0 / 4 + 8) := by
    rw [hm]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hyLen]; decide)
      (by rw [hyLen]; decide)
  exact ⟨hrdY, hAg, hld, hnt', hnp', hpc', hx2', hx10'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
