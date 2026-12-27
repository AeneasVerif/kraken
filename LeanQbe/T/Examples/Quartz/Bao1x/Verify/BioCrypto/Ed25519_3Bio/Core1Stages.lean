/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulTop
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFifoUtil
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core1Comb
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 1 Init, Phase 4 Prep/Copy, Phase 5 Mul+Push, & Park (`Ed25519_3Bio.Core1Stages`)

Zero-Kraken-TCB `CoreIoExec` verification of Core 1's non-addsub/non-SafeGCD driver stages
(`ed25519_3core_c1.S`):
1. `c1_start_odd_cmds_exec` (`0x0000` -> `0x0580..0x05e4`): `_start` -> pop scalar `r` ->
   `c1_odd_adjust` -> `j = 21` `c1_get_both_cmds` -> push cmds to C0 & C2 -> ready for `fe_add_fifo`
2. `c1_init_tail_exec` (`0x05e6..0x064c`): push `H_init` -> C2, wait `ev1`, pop `Y2` -> `0(sp)`,
  `j .Lc1_madd_lo`
3. `c1_phase4_prep_exec` (`0x0668..0x068a`): pop `g = Zf` -> `0x0fb4`, init `f = p25519` at `0x0f90`
4. `c1_sg_cpy_exec` (`0x06c2..0x06d4` -> `0x068a`): 9-word copy `0x0f40 -> 0x0f90`
5. `c1_phase5_exec` (`0x06de..0x06fa`) & `c1_park_end` (`0x06fa`): pop `z_inv`,
  `y = Y * z_inv` -> `FIFO0`, park
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. Pure Traces & Constants for Core 1 Stages -/

/-- Exact 9-limb SafeGCD initial `f = p25519` word sequence written by Core 1 Phase 4 prep. -/
def c1Phase4FInitWords : List (BitVec 32) :=
  [(-19#32 : BitVec 32), (-1#32 : BitVec 32), (-1#32 : BitVec 32), (-1#32 : BitVec 32),
   (-1#32 : BitVec 32), (-1#32 : BitVec 32), (-1#32 : BitVec 32), 0x7fffffff#32, 0#32]

/-- Exact IO trace of Core 1 `_start` through `j = 21` `c1_get_both_cmds` (`0x0000` -> `0x05e4`). -/
noncomputable def c1StartOddCmdsTrace (rs : List (BitVec 32)) (cmdHi21 cmdLo21 : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(0x0000#32, .pure), (0x0004#32, .pure), (0x0580#32, .pure), (0x0582#32, .pure),
   (0x0584#32, .pure)] ++
  fifoPop2xTrace 0x04aa ⟨1, by decide⟩ rs ++
  c1OddAdjustTrace ++
  [(0x05d2#32, .pure), (0x05d4#32, .pure), (0x05d6#32, .pure)] ++
  c1GetBothCmdsTrace ++
  [(0x05d8#32, .fifoPush ⟨0, by decide⟩ cmdHi21),
   (0x05da#32, .fifoPush ⟨0, by decide⟩ cmdLo21),
   (0x05dc#32, .fifoPush ⟨3, by decide⟩ cmdLo21),
   (0x05de#32, .pure), (0x05e2#32, .pure)]

/-- Exact IO trace of Core 1 init tail (`0x05e6..0x05f0` -> `0x064c`). -/
noncomputable def c1InitTailTrace (hInit y2 : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x05e6#32, .pure)] ++
  fifoPush2xTrace 0x04ce ⟨3, by decide⟩ hInit ++
  [(0x05e8#32, .pure), (0x05ea#32, .pure)] ++
  waitEvTrace 0x04f6 true 2#32 ++
  [(0x05ec#32, .pure), (0x05ee#32, .pure)] ++
  fifoPop2xTrace 0x04e2 ⟨3, by decide⟩ y2 ++
  [(0x05f0#32, .pure)]

/-- Exact IO trace of Core 1 Phase 4 prep (`0x0668..0x068a`). -/
noncomputable def c1Phase4PrepTrace (zf : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0668#32, .pure), (0x066a#32, .pure), (0x066c#32, .pure)] ++
  fifoPop2xTrace 0x04aa ⟨1, by decide⟩ zf ++
  pureOffsTrace 0 (
    [0x066e, 0x0670, 0x0672, 0x0674, 0x0676, 0x0678] ++
    (List.replicate 6 [0x067a, 0x067c, 0x067e, 0x0680]).flatten ++
    [0x0682, 0x0684, 0x0686, 0x0688])

/-- Exact IO trace of Core 1 `.Lc1_sg_cpy` 9-word copy loop (`0x06c2..0x06d4` -> `0x068a`). -/
noncomputable def c1SgCpyTrace : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 (
    [0x06c2, 0x06c4, 0x06c6] ++
    (List.replicate 9 [0x06c8, 0x06ca, 0x06cc, 0x06ce, 0x06d0, 0x06d2]).flatten ++
    [0x06d4])

/-- Exact IO trace of Core 1 Phase 5 (`y = Y * z_inv`, push `y` -> `FIFO0`, `0x06de..0x06fa`). -/
noncomputable def c1Phase5Trace (zInv yOut : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x06de#32, .pure), (0x06e0#32, .pure), (0x06e2#32, .pure)] ++
  fifoPop2xTrace 0x04aa ⟨1, by decide⟩ zInv ++
  [(0x06e4#32, .pure), (0x06e6#32, .pure), (0x06e8#32, .pure), (0x06ea#32, .pure)] ++
  feMulMemTrace 1 ++
  [(0x06ec#32, .pure), (0x06ee#32, .pure)] ++
  fifoPushCLoopTrace 0x06f0 ⟨0, by decide⟩ yOut

theorem c1StartOddCmdsTrace_pcs_indep (r₁ r₂ : List (BitVec 32)) (h₁ l₁ h₂ l₂ : BitVec 32)
    (hr1 : r₁.length = 8) (hr2 : r₂.length = 8) :
    (c1StartOddCmdsTrace r₁ h₁ l₁).map Prod.fst = (c1StartOddCmdsTrace r₂ h₂ l₂).map Prod.fst := by
  match r₁, hr1, r₂, hr2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c1StartOddCmdsTrace, List.map_append]
    rfl

theorem c1InitTailTrace_pcs_indep (h₁ y₁ h₂ y₂ : List (BitVec 32))
    (hh1 : h₁.length = 8) (hy1 : y₁.length = 8) (hh2 : h₂.length = 8) (hy2 : y₂.length = 8) :
    (c1InitTailTrace h₁ y₁).map Prod.fst = (c1InitTailTrace h₂ y₂).map Prod.fst := by
  match h₁, hh1, y₁, hy1, h₂, hh2, y₂, hy2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c1InitTailTrace, List.map_append]
    rfl

theorem c1Phase4PrepTrace_pcs_indep (z₁ z₂ : List (BitVec 32))
    (h1 : z₁.length = 8) (h2 : z₂.length = 8) :
    (c1Phase4PrepTrace z₁).map Prod.fst = (c1Phase4PrepTrace z₂).map Prod.fst := by
  match z₁, h1, z₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c1Phase4PrepTrace, List.map_append]
    rfl

theorem c1Phase5Trace_pcs_indep (z₁ y₁ z₂ y₂ : List (BitVec 32))
    (hz1 : z₁.length = 8) (hy1 : y₁.length = 8) (hz2 : z₂.length = 8) (hy2 : y₂.length = 8) :
    (c1Phase5Trace z₁ y₁).map Prod.fst = (c1Phase5Trace z₂ y₂).map Prod.fst := by
  match z₁, hz1, y₁, hy1, z₂, hz2, y₂, hy2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c1Phase5Trace, List.map_append]
    rfl

end

private theorem bv32_add_const_c1s {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem readWords_agree_frame_c1s (im m : Imem) (base : BitVec 32) (n : Nat)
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

/-! ## 2. `c1_start_odd_cmds_exec` (`0x0000->0x05e4`) & `c1_init_tail_exec` (`0x05e6->0x064c`) -/

private theorem dec_c1Start :
    decodeSLBlock 1 0x0000 1 = some [(0x0000, .imm .lui .x2 .x0 1, 4)] := by decide +kernel
private theorem chk_c1StartJ : checkJalAt 1 0x0004 .x0 1404 2 = true := by decide +kernel
private theorem dec_c1MainPro :
    decodeSLBlock 1 0x0580 2 = some
      [(0x0580, .imm .addi .x2 .x2 (-144), 2), (0x0582, .imm .addi .x10 .x2 96, 2)] := by
        decide +kernel
private theorem chk_c1CallPopR : checkJalAt 1 0x0584 .x1 (-218) 2 = true := by decide +kernel
private theorem dec_c1SetJ21 :
    decodeSLBlock 1 0x05d2 2 = some
      [(0x05d2, .imm .addi .x10 .x0 21, 2), (0x05d4, .sw .x10 .x2 132, 2)] := by decide +kernel
private theorem chk_c1CallCmds21 : checkJalAt 1 0x05d6 .x1 (-172) 2 = true := by decide +kernel
private theorem dec_c1PushCmds21 :
    decodeSLBlock 1 0x05d8 5 = some
      [(0x05d8, .fifoPush ⟨0, by decide⟩ .x14, 2), (0x05da, .fifoPush ⟨0, by decide⟩ .x10, 2),
       (0x05dc, .fifoPush ⟨3, by decide⟩ .x10, 2), (0x05de, .imm .addi .x11 .x14 1792, 4),
       (0x05e2, .imm .addi .x10 .x2 32, 2)] := by decide +kernel
private theorem chk_c1InitPushH : checkJalAt 1 0x05e6 .x1 (-280) 2 = true := by decide +kernel
private theorem dec_c1InitLi2 :
    decodeSLBlock 1 0x05e8 1 = some [(0x05e8, .imm .addi .x10 .x0 2, 2)] := by decide +kernel
private theorem chk_c1InitWait : checkJalAt 1 0x05ea .x1 (-244) 2 = true := by decide +kernel
private theorem dec_c1InitMvSp :
    decodeSLBlock 1 0x05ec 1 = some [(0x05ec, .bin .add .x10 .x0 .x2, 2)] := by decide +kernel
private theorem chk_c1InitPopY2 : checkJalAt 1 0x05ee .x1 (-268) 2 = true := by decide +kernel
private theorem chk_c1InitJMl : checkJalAt 1 0x05f0 .x0 92 2 = true := by decide +kernel

@[expose] public section

/-- Full `CoreIoExec` specification for Core 1 `_start` through `j = 21` `c1_get_both_cmds`
(`0x0000` -> `0x05e4`, `sp = 0x0f70`). -/
theorem c1_start_odd_cmds_exec (st : BioCoreState) (im : Imem)
    (rs : List (BitVec 32)) (hrLen : rs.length = 8)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    let b := combBits 264 (oddAdjustL (limbs32Val rs))
    let cmdHi21 := combCmdWord ⟨1, by decide⟩ b 21
    let cmdLo21 := combCmdWord ⟨0, by decide⟩ b 21
    CoreIoExec (activeCoreId 1) (c1StartOddCmdsTrace rs cmdHi21 cmdLo21)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        limbs32Val (readWords m 0x0fd0#32 9) = b ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = 21#32 ∧
        m.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdHi21 ∧
        m.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x05e4#32 ∧ s.regs.X2 = 0x0f70#32 ∧
        s.regs.X10 = 0x0f90#32 ∧ s.regs.X11 = cmdHi21 + 0x700#32) := by
  dsimp only
  let b := combBits 264 (oddAdjustL (limbs32Val rs))
  let cmdHi21 := combCmdWord ⟨1, by decide⟩ b 21
  let cmdLo21 := combCmdWord ⟨0, by decide⟩ b 21
  have hTr : c1StartOddCmdsTrace rs cmdHi21 cmdLo21 =
      [(0x0000#32, .pure)] ++
      ([(0x0004#32, .pure)] ++
       ([(0x0580#32, .pure), (0x0582#32, .pure)] ++
        ([(0x0584#32, .pure)] ++
         (fifoPop2xTrace 0x04aa ⟨1, by decide⟩ rs ++
          (c1OddAdjustTrace ++
           ([(0x05d2#32, .pure), (0x05d4#32, .pure)] ++
            ([(0x05d6#32, .pure)] ++
             (c1GetBothCmdsTrace ++
              [(0x05d8#32, .fifoPush ⟨0, by decide⟩ cmdHi21),
               (0x05da#32, .fifoPush ⟨0, by decide⟩ cmdLo21),
               (0x05dc#32, .fifoPush ⟨3, by decide⟩ cmdLo21),
               (0x05de#32, .pure), (0x05e2#32, .pure)])))))))) := by
    simp only [c1StartOddCmdsTrace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hStart := coreIoExec_of_slBlock 1 0x0000 1 _ st im [] dec_c1Start
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hStart
  refine hStart.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hJ := coreIoExec_jal 1 0x0004 .x0 1404 2 0x0006#32 0x0580#32 s1 im
    chk_c1StartJ (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hJ.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hs2V : s2.pc = 0x0580#32 ∧ s2.regs.X2 = 0x1000#32 := by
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
    ⟨0x0580#32, ⟨r1, 0x1000#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPro := coreIoExec_of_slBlock 1 0x0580 2 _ st2 im [] dec_c1MainPro
    hld2 rfl rfl rfl
      (by dsimp only [st2, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st2, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPro
  refine hPro.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst m3
  have hCallPop := coreIoExec_jal 1 0x0584 .x1 (-218) 2 0x0586#32 0x04aa#32 s3 im
    chk_c1CallPopR (by decide) (by decide) hld3 hnt3 hnp3 (by rw [hs3]; dsimp only; decide)
  refine hCallPop.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hPop := c1_pop_x17_exec s4 im 0x0fd0#32 0x0586#32 rs hrLen ⟨by decide, by decide, by decide⟩
    (by decide) hld4 hnt4 hnp4 (by rw [hs4]) (by rw [hs4]; rfl)
    (by rw [hs4, hs3]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hPop.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx2_5, hx10_5⟩ => ?_
  have hx2_5' : s5.regs.X2 = 0x0f70#32 := by
    rw [hx2_5, hs4, hs3]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    decide
  have hrdR : readWords m5 0x0fd0#32 8 = rs := by
    rw [hm5]
    have h := readWords_writeWords_same im 0x0fd0#32 rs (by decide) (by rw [hrLen]; decide)
    rwa [hrLen] at h
  have hOdd := c1_odd_adjust_exec s5 m5 rs hx2_5' hx10_5 hrdR hld5 hnt5 hnp5 hpc5
  refine hOdd.bind fun s6 m6 ⟨hbVal, _, hld6, hnt6, hnp6, hpc6, hx2_6⟩ => ?_
  rcases s6 with ⟨pc6,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx2_6
  subst tr6
  subst pwb6
  subst hpc6
  subst r2'
  let st6 : BioCoreState :=
    ⟨0x05d2#32,
      ⟨r1', 0x0f70#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hSetJ := coreIoExec_of_slBlock 1 0x05d2 2 _ st6 m6 [] dec_c1SetJ21
    hld6 rfl rfl rfl (by
      dsimp only [st6, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hSetJ
  refine hSetJ.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  have hs7V : s7.pc = 0x05d6#32 ∧ s7.regs.X2 = 0x0f70#32 ∧
      m7 = m6.writeWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) 21#32 := by
    have h132 : (0x0f70#32 : BitVec 32) + (132 : Int64).toBitVec.setWidth 32 = 0x0ff4#32 := by
      decide
    have h21 : (0#32 : BitVec 32) + (21 : Int64).toBitVec.setWidth 32 = 21#32 := by decide
    rw [hs7, hm7]
    dsimp only
    rw [h132, h21]
    exact ⟨by decide, rfl, rfl⟩
  have hCallCmds := coreIoExec_jal 1 0x05d6 .x1 (-172) 2 0x05d8#32 0x052a#32 s7 m7
    chk_c1CallCmds21 (by decide) (by decide) hld7 hnt7 hnp7 hs7V.1
  refine hCallCmds.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  have hb9 : readWords m7 0x0fd0#32 9 = readWords m6 0x0fd0#32 9 :=
    readWords_agree_frame_c1s m6 m7 0x0fd0#32 9 (by decide) fun k hk => by
      rw [hs7V.2.2, WordMem.readWord_writeWord_ne m6 (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        have h2 :=
          bv32_add_const_c1s (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega)]
  have hJ7 : m7.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = 21#32 := by
    rw [hs7V.2.2, WordMem.readWord_writeWord_same]
  have hCmds := c1_get_both_cmds_exec s8 m7 0x0f70#32 0x05d8#32 (readWords m7 0x0fd0#32 9) 21
    ⟨by decide, by decide, by decide⟩ (by simp [readWords_length])
    (by rw [show (0x0f70#32 : BitVec 32) + 96#32 = 0x0fd0#32 by decide])
    (by rw [show (0x0f70#32 : BitVec 32) + 132#32 = 0x0ff4#32 by decide]; exact hJ7)
    (by omega) (by decide) hld8 hnt8 hnp8
    (by rw [hs8]) (by rw [hs8]; rfl) (by rw [hs8]; exact hs7V.2.1)
  dsimp only at hCmds
  rw [hb9, hbVal] at hCmds
  refine hCmds.bind fun s9 m9 ⟨hm9, hld9, hnt9, hnp9, hpc9, hx2_9, hx14_9, hx10_9⟩ => ?_
  have hm9Eq : m9 = (m7.writeWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) cmdHi21).writeWord
      ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) cmdLo21 := by
    rw [hm9, show (0x0f70#32 : BitVec 32) + 136#32 = 0x0ff8#32 by decide]
    dsimp only [writeWords, cmdHi21, cmdLo21, b]
    rw [show (0x0ff8#32 : BitVec 32) + 4#32 = 0x0ffc#32 by decide]
  rcases s9 with ⟨pc9,
    ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
    r26a, r27a, tr9, pwb9⟩
  dsimp only at hnt9 hnp9 hpc9 hx2_9 hx10_9 hx14_9
  subst tr9
  subst pwb9
  subst hpc9
  subst r2a
  subst r10a
  subst r14a
  let st9 : BioCoreState :=
    ⟨0x05d8#32,
      ⟨r1a, 0x0f70#32, r3a, r4a, r5a, r6a, r7a, r8a, r9a, cmdLo21, r11a, r12a, r13a, cmdHi21, r15a⟩,
     r26a, r27a, false, none⟩
  have hPush := coreIoExec_of_slBlock 1 0x05d8 5 _ st9 m9 [] dec_c1PushCmds21
    hld9 rfl rfl rfl
      (by dsimp only [st9, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  dsimp only [st9, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPush
  refine hPush.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hb9' : readWords m9 0x0fd0#32 9 = readWords m7 0x0fd0#32 9 :=
    readWords_agree_frame_c1s m7 m9 0x0fd0#32 9 (by decide) fun k hk => by
      have h2 :=
        bv32_add_const_c1s (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
      rw [hm9Eq, WordMem.readWord_writeWord_ne _ (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega),
        WordMem.readWord_writeWord_ne _ (fun heq => by
          have h1 := congrArg BitVec.toNat heq
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            h2] at h1; omega)]
  have h1792 : (1792 : Int64).toBitVec.setWidth 32 = 0x700#32 := by decide
  rw [hs]
  dsimp only
  rw [h1792]
  refine ⟨by rw [hb9', hb9, hbVal], ?_, ?_, ?_, hld, rfl, rfl, by decide, rfl, by decide, rfl⟩
  · rw [hm9Eq, WordMem.readWord_writeWord_ne _ (by decide),
      WordMem.readWord_writeWord_ne _ (by decide), hJ7]
  · rw [hm9Eq, WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same]
  · rw [hm9Eq, WordMem.readWord_writeWord_same]

/-- Full `CoreIoExec` spec for Core 1 init tail (`0x05e6..0x05f0` -> `0x064c`, `sp = 0x0f70`). -/
theorem c1_init_tail_exec (st : BioCoreState) (im : Imem)
    (hInit y2 : List (BitVec 32)) (hyLen : y2.length = 8)
    (hrdH : readWords im 0x0f90#32 8 = hInit)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x05e6#32) (hx2 : st.regs.X2 = 0x0f70#32) (hx10 : st.regs.X10 = 0x0f90#32) :
    CoreIoExec (activeCoreId 1) (c1InitTailTrace hInit y2)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f70#32 8 = y2 ∧
        imemAgreeOutside im m (0x0f70 / 4) (0x0f70 / 4 + 8) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x064c#32 ∧ s.regs.X2 = 0x0f70#32) := by
  have hTr : c1InitTailTrace hInit y2 =
      [(0x05e6#32, .pure)] ++
      (fifoPush2xTrace 0x04ce ⟨3, by decide⟩ hInit ++
       ([(0x05e8#32, .pure)] ++
        ([(0x05ea#32, .pure)] ++
         (waitEvTrace 0x04f6 true 2#32 ++
          ([(0x05ec#32, .pure)] ++
           ([(0x05ee#32, .pure)] ++
            (fifoPop2xTrace 0x04e2 ⟨3, by decide⟩ y2 ++ [(0x05f0#32, .pure)]))))))) := by
    simp only [c1InitTailTrace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hCallP := coreIoExec_jal 1 0x05e6 .x1 (-280) 2 0x05e8#32 0x04ce#32 st im
    chk_c1InitPushH (by decide) (by decide) hload hnt hnp hpc
  refine hCallP.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hPush := c1_push_x19_exec s1 im 0x0f90#32 0x05e8#32 hInit ⟨by decide, by decide⟩
    hrdH (by decide) hld1 hnt1 hnp1 (by rw [hs1]) (by rw [hs1]; rfl) (by rw [hs1]; exact hx10)
  refine hPush.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx2_2, _⟩ => ?_
  subst m2
  rw [hs1] at hx2_2
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_2
  rw [hx2] at hx2_2
  have hLi2 := coreIoExec_of_slBlock 1 0x05e8 1 _ s2 im [] dec_c1InitLi2
    hld2 hnt2 hnp2 hpc2 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi2
  refine hLi2.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst m3
  have hCallW := coreIoExec_jal 1 0x05ea .x1 (-244) 2 0x05ec#32 0x04f6#32 s3 im
    chk_c1InitWait (by decide) (by decide) hld3 hnt3 hnp3
    (by rw [hs3]; dsimp only; rw [hpc2]; decide)
  refine hCallW.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hW := c1_wait_ev_exec s4 im 2#32 0x05ec#32 (by decide) (by decide) hld4 hnt4 hnp4
    (by rw [hs4]) (by rw [hs4]; rfl)
      (by rw [hs4, hs3]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx2_5, _, _⟩ => ?_
  subst m5
  rw [hs4, hs3] at hx2_5
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_5
  rw [hx2_2] at hx2_5
  have hMv := coreIoExec_of_slBlock 1 0x05ec 1 _ s5 im [] dec_c1InitMvSp
    hld5 hnt5 hnp5 hpc5 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hMv
  refine hMv.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hCallPop := coreIoExec_jal 1 0x05ee .x1 (-268) 2 0x05f0#32 0x04e2#32 s6 im
    chk_c1InitPopY2 (by decide) (by decide) hld6 hnt6 hnp6
    (by rw [hs6]; dsimp only; rw [hpc5]; decide)
  refine hCallPop.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hPop := c1_pop_x19_exec s7 im 0x0f70#32 0x05f0#32 y2 hyLen ⟨by decide, by decide, by decide⟩
    (by decide) hld7 hnt7 hnp7 (by rw [hs7]) (by rw [hs7]; rfl)
    (by rw [hs7, hs6]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_5]; decide)
  refine hPop.bind fun s8 m8 ⟨hm8, hld8, hnt8, hnp8, hpc8, hx2_8, _⟩ => ?_
  rw [hs7, hs6] at hx2_8
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_8
  rw [hx2_5] at hx2_8
  have hJMl := coreIoExec_jal 1 0x05f0 .x0 92 2 0x05f2#32 0x064c#32 s8 m8
    chk_c1InitJMl (by decide) (by decide) hld8 hnt8 hnp8 hpc8
  refine hJMl.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hrdY2 : readWords m8 0x0f70#32 8 = y2 := by
    rw [hm8]
    have h := readWords_writeWords_same im 0x0f70#32 y2 (by decide) (by rw [hyLen]; decide)
    rwa [hyLen] at h
  have hAg : imemAgreeOutside im m8 (0x0f70 / 4) (0x0f70 / 4 + 8) := by
    rw [hm8]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hyLen]; decide)
      (by rw [hyLen]; decide)
  exact ⟨hrdY2, hAg, hld, hnt', hnp', by rw [hs], by rw [hs]; exact hx2_8⟩

end

/-! ## 3. Core 1 Phase 4 Prep (`0x0668..0x068a`), Copy (`0x06c2..0x06d4`), Phase 5 & Park -/

private theorem dec_c1P4Pre1 :
    decodeSLBlock 1 0x0668 2 = some
      [(0x0668, .imm .addi .x2 .x2 (-48), 2), (0x066a, .imm .addi .x10 .x2 116, 2)] := by
        decide +kernel
private theorem chk_c1P4PopG : checkJalAt 1 0x066c .x1 (-450) 2 = true := by decide +kernel
private theorem dec_c1P4Pre2 :
    decodeSLBlock 1 0x066e 6 = some
      [(0x066e, .sw .x0 .x2 148, 2), (0x0670, .imm .addi .x13 .x0 (-19), 2),
       (0x0672, .sw .x13 .x2 80, 2), (0x0674, .imm .addi .x13 .x0 (-1), 2),
       (0x0676, .imm .addi .x10 .x2 84, 2), (0x0678, .imm .addi .x11 .x0 6, 2)] := by decide +kernel
private theorem dec_c1P4FillBody :
    decodeSLBlock 1 0x067a 3 = some
      [(0x067a, .sw .x13 .x10 0, 2), (0x067c, .imm .addi .x10 .x10 4, 2),
       (0x067e, .imm .addi .x11 .x11 (-1), 2)] := by decide +kernel
private theorem chk_c1P4FillBne : checkBranchAt 1 0x0680 1 .x11 .x0 (-6) 2 = true := by
  decide +kernel
private theorem dec_c1P4Post :
    decodeSLBlock 1 0x0682 4 = some
      [(0x0682, .imm .srli .x13 .x13 1, 2), (0x0684, .sw .x13 .x2 108, 2),
       (0x0686, .sw .x0 .x2 112, 2), (0x0688, .imm .addi .x26 .x0 20, 2)] := by decide +kernel
private theorem dec_c1SgCpyPre :
    decodeSLBlock 1 0x06c2 3 = some
      [(0x06c2, .imm .addi .x13 .x0 9, 2), (0x06c4, .bin .add .x10 .x0 .x2, 2),
       (0x06c6, .imm .addi .x11 .x2 80, 2)] := by decide +kernel
private theorem dec_c1SgCpyBody :
    decodeSLBlock 1 0x06c8 5 = some
      [(0x06c8, .lw .x14 .x10 0, 2), (0x06ca, .sw .x14 .x11 0, 2),
       (0x06cc, .imm .addi .x10 .x10 4, 2), (0x06ce, .imm .addi .x11 .x11 4, 2),
       (0x06d0, .imm .addi .x13 .x13 (-1), 2)] := by decide +kernel
private theorem chk_c1SgCpyBne : checkBranchAt 1 0x06d2 1 .x13 .x0 (-10) 2 = true := by
  decide +kernel
private theorem chk_c1SgCpyJ : checkJalAt 1 0x06d4 .x0 (-74) 2 = true := by decide +kernel
private theorem dec_c1P5Pre1 :
    decodeSLBlock 1 0x06de 2 = some
      [(0x06de, .imm .addi .x2 .x2 48, 2), (0x06e0, .imm .addi .x10 .x2 32, 2)] := by decide +kernel
private theorem chk_c1P5PopZinv : checkJalAt 1 0x06e2 .x1 (-568) 2 = true := by decide +kernel
private theorem dec_c1P5MulArgs :
    decodeSLBlock 1 0x06e4 3 = some
      [(0x06e4, .bin .add .x10 .x0 .x2, 2), (0x06e6, .bin .add .x11 .x0 .x2, 2),
       (0x06e8, .imm .addi .x12 .x2 32, 2)] := by decide +kernel
private theorem chk_c1P5Mul : checkJalAt 1 0x06ea .x1 (-1542) 2 = true := by decide +kernel
private theorem dec_c1P5PushPre :
    decodeSLBlock 1 0x06ec 2 = some
      [(0x06ec, .bin .add .x12 .x0 .x10, 2), (0x06ee, .imm .addi .x11 .x0 8, 2)] := by
        decide +kernel
private theorem dec_c1P5PushBody :
    decodeSLBlock 1 0x06f0 4 = some
      [(0x06f0, .lw .x14 .x12 0, 2), (0x06f2, .fifoPush ⟨0, by decide⟩ .x14, 2),
       (0x06f4, .imm .addi .x12 .x12 4, 2), (0x06f6, .imm .addi .x11 .x11 (-1), 2)] := by
         decide +kernel
private theorem chk_c1P5PushBne : checkBranchAt 1 0x06f8 1 .x11 .x0 (-8) 2 = true := by
  decide +kernel

private theorem c1P4FillLoop_exec (n : Nat) :
    ∀ (st : BioCoreState) (im : Imem) (dst : BitVec 32),
      1 ≤ n → n ≤ 6 → isCoreStackRange 1 dst n →
      coreImemLoaded 1 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x067a#32 → st.regs.X10 = dst → st.regs.X11 = BitVec.ofNat 32 n →
      st.regs.X13 = (-1#32 : BitVec 32) →
      CoreIoExec (activeCoreId 1)
        (pureOffsTrace 0 (List.replicate n [0x067a, 0x067c, 0x067e, 0x0680]).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          readWords m dst n = List.replicate n (-1#32 : BitVec 32) ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x0682#32 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X13 = (-1#32 : BitVec 32)) := by
  induction n with
  | zero =>
    intro _ _ _ hge
    omega
  | succ k ih =>
    intro st im dst _ hle hdst hld hnt hnp hpc hx10 hx11 hx13
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    have hdStk : isCoreStackAddr 1 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx10 hx11 hx13
    subst tr
    subst pwb
    subst hpc
    subst r10
    subst r11
    subst r13
    let st0 : BioCoreState :=
      ⟨0x067a#32,
        ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, BitVec.ofNat 32 (k + 1), r12, (-1#32 : BitVec 32),
          r14, r15⟩,
       r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 1 0x067a 3 _ st0 im [] dec_c1P4FillBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hdStk, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set] at hBody
    have hTr : pureOffsTrace 0 (List.replicate (k + 1) [0x067a, 0x067c, 0x067e, 0x0680]).flatten =
        [(0x067a#32, .pure), (0x067c#32, .pure), (0x067e#32, .pure)] ++
        ([(0x0680#32, .pure)] ++
          pureOffsTrace 0 (List.replicate k [0x067a, 0x067c, 0x067e, 0x0680]).flatten) := by
      simp only [List.replicate_succ, List.flatten_cons, pureOffsTrace, List.map_cons,
        List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1V : s1.pc = 0x0680#32 ∧ s1.regs.X2 = r2 ∧ s1.regs.X10 = dst + 4#32 ∧
        s1.regs.X11 = BitVec.ofNat 32 k ∧ s1.regs.X13 = (-1#32 : BitVec 32) ∧
        m1 = im.writeWord (dst.extractLsb' 2 10) (-1#32 : BitVec 32) := by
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
      exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 1 0x0680 1 .x11 .x0 (-6) 2 0x067a#32 0x0682#32 s1 m1
      chk_c1P4FillBne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAg1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1V.2.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      have hs2Pc : s2.pc = 0x0682#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        have hrd1 : readWords m1 dst 1 = [(-1#32 : BitVec 32)] := by
          simp only [readWords, hs1V.2.2.2.2.2, WordMem.readWord_writeWord_same]
        exact ⟨hrd1, hAg1, hld2, hnt2, hnp2, hs2Pc, by rw [hs2]; exact hs1V.2.1,
          by rw [hs2]; exact hs1V.2.2.2.2.1⟩
    | succ k' =>
      have hs2Pc : s2.pc = 0x067a#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 := bv32_add_const_c1s (by omega)
      have hRec := ih s2 m1 (dst + 4#32) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
        hld2 hnt2 hnp2 hs2Pc (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2.1)
        (by rw [hs2]; exact hs1V.2.2.2.2.1)
      refine hRec.conseq
        (fun _ _ h => h) fun s m ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM, hx2M, hx13M⟩ => ?_
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = (-1#32 : BitVec 32) := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1V.2.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        rw [hAgM idx (by rw [hd4ToNat]; omega)]
        exact hAg1 idx hOut
      rw [hs2] at hx2M
      dsimp only at hx2M
      rw [hs1V.2.1] at hx2M
      refine ⟨?_, hAgAll, hldM, hntM, hnpM, hpcM, hx2M, hx13M⟩
      show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
      rw [hrd0, hrdM]
      rfl

private theorem c1SgCpyLoop_exec (n : Nat) :
    ∀ (ws : List (BitVec 32)) (st : BioCoreState) (im : Imem) (src dst : BitVec 32),
      1 ≤ n → n ≤ 9 → ws.length = n → isLocalWordRange src n → isCoreStackRange 1 dst n →
      rangesDisjoint src (4 * n) dst (4 * n) → readWords im src n = ws →
      coreImemLoaded 1 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x06c8#32 → st.regs.X10 = src → st.regs.X11 = dst → st.regs.X13 = BitVec.ofNat 32 n →
      CoreIoExec (activeCoreId 1)
        (pureOffsTrace 0
          (List.replicate n [0x06c8, 0x06ca, 0x06cc, 0x06ce, 0x06d0, 0x06d2]).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          readWords m dst n = ws ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x06d4#32 ∧ s.regs.X2 = st.regs.X2 ∧ s.gpioMask = st.gpioMask) := by
  induction n with
  | zero =>
    intro _ _ _ _ _ hge
    omega
  | succ k ih =>
    intro ws st im src dst _ hle hwLen hsrc hdst hdisj hrd hld hnt hnp hpc hx10 hx11 hx13
    cases ws with
    | nil => simp at hwLen
    | cons w wRest =>
    rcases hsrc with ⟨hsAl, hsLt⟩
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    have hw0 : im.readWord (src.extractLsb' 2 10) = w := by
      have := congrArg List.head? hrd
      simpa [readWords] using this
    have hwRest : readWords im (src + 4#32) k = wRest := by
      have := congrArg List.tail hrd
      simpa [readWords] using this
    have hsLoc : isLocalWordAddr (src + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hsAl⟩
    have hdStk : isCoreStackAddr 1 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx10 hx11 hx13
    subst tr
    subst pwb
    subst hpc
    subst r10
    subst r11
    subst r13
    let st0 : BioCoreState :=
      ⟨0x06c8#32,
        ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, src, dst, r12, BitVec.ofNat 32 (k + 1), r14, r15⟩,
       r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 1 0x06c8 5 _ st0 im [] dec_c1SgCpyBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hsLoc, hdStk, trivial, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set] at hBody
    have hTr : pureOffsTrace 0
      (List.replicate (k + 1) [0x06c8, 0x06ca, 0x06cc, 0x06ce, 0x06d0, 0x06d2]).flatten =
        [(0x06c8#32, .pure), (0x06ca#32, .pure), (0x06cc#32, .pure), (0x06ce#32, .pure),
          (0x06d0#32, .pure)] ++
        ([(0x06d2#32, .pure)] ++
          pureOffsTrace 0
            (List.replicate k [0x06c8, 0x06ca, 0x06cc, 0x06ce, 0x06d0, 0x06d2]).flatten) := by
      simp only [List.replicate_succ, List.flatten_cons, pureOffsTrace, List.map_cons,
        List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1V : s1.pc = 0x06d2#32 ∧ s1.regs.X2 = r2 ∧ s1.regs.X10 = src + 4#32 ∧
        s1.regs.X11 = dst + 4#32 ∧ s1.regs.X13 = BitVec.ofNat 32 k ∧ s1.gpioMask = r26 ∧
        m1 = im.writeWord (dst.extractLsb' 2 10) w := by
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1, hm1]
      dsimp only
      rw [h0i, h4i, hm1i, BitVec.add_zero, BitVec.add_zero, hw0, hkDec]
      exact ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 1 0x06d2 1 .x13 .x0 (-10) 2 0x06c8#32 0x06d4#32 s1 m1
      chk_c1SgCpyBne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAg1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1V.2.2.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      cases wRest with | cons _ _ => simp at hwLen | nil =>
      have hs2Pc : s2.pc = 0x06d4#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        have hrd1 : readWords m1 dst 1 = [w] := by
          simp only [readWords, hs1V.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
        exact ⟨hrd1, hAg1, hld2, hnt2, hnp2, hs2Pc, by rw [hs2]; exact hs1V.2.1,
          by rw [hs2]; exact hs1V.2.2.2.2.2.1⟩
    | succ k' =>
      have hs2Pc : s2.pc = 0x06c8#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hs4ToNat : (src + 4#32).toNat = src.toNat + 4 := bv32_add_const_c1s (by omega)
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 := bv32_add_const_c1s (by omega)
      have hdisjNext : rangesDisjoint (src + 4#32) (4 * (k' + 1)) (dst + 4#32) (4 * (k' + 1)) := by
        rcases hdisj with h1 | h2
        · left
          omega
        · right
          omega
      have hrdNext : readWords m1 (src + 4#32) (k' + 1) = wRest := by
        rw [← hwRest]
        exact readWords_agree_frame_c1s im m1 (src + 4#32) (k' + 1) (by omega) fun j hj => by
          rw [hs1V.2.2.2.2.2.2, WordMem.readWord_writeWord_ne im (fun heq => by
            have h1 := congrArg BitVec.toNat heq
            have h2 := bv32_add_const_c1s (a := src + 4#32) (k := 4 * j) (by omega)
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
              hs4ToNat] at h1
            rcases hdisj with h3 | h3 <;> omega)]
      have hRec := ih wRest s2 m1 (src + 4#32) (dst + 4#32) (by omega) (by omega)
        (by simpa using hwLen) ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hdisjNext hrdNext
        hld2 hnt2 hnp2 hs2Pc (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2.1)
        (by rw [hs2]; exact hs1V.2.2.2.2.1)
      refine hRec.conseq
        (fun _ _ h => h) fun s m ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM, hx2M, hx26M⟩ => ?_
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = w := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1V.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        rw [hAgM idx (by rw [hd4ToNat]; omega)]
        exact hAg1 idx hOut
      rw [hs2] at hx2M hx26M
      dsimp only at hx2M hx26M
      rw [hs1V.2.1] at hx2M
      rw [hs1V.2.2.2.2.2.1] at hx26M
      refine ⟨?_, hAgAll, hldM, hntM, hnpM, hpcM, hx2M, hx26M⟩
      show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
      rw [hrd0, hrdM]

private theorem c1P5PushLoop_exec (n : Nat) :
    ∀ (ws : List (BitVec 32)) (st : BioCoreState) (im : Imem) (src : BitVec 32),
      1 ≤ n → n ≤ 8 → ws.length = n → isLocalWordRange src n → readWords im src n = ws →
      coreImemLoaded 1 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x06f0#32 → st.regs.X11 = BitVec.ofNat 32 n → st.regs.X12 = src →
      CoreIoExec (activeCoreId 1) (fifoPushCLoopTrace 0x06f0 ⟨0, by decide⟩ ws)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = im ∧ coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x06fa#32) := by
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
      ⟨0x06f0#32,
        ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, BitVec.ofNat 32 (k + 1), src, r13, r14, r15⟩,
       r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 1 0x06f0 4 _ st0 im [] dec_c1P5PushBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hsLoc, trivial, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set] at hBody
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
    rw [h0i, BitVec.add_zero, hw0] at hBody
    have hTr : fifoPushCLoopTrace 0x06f0 ⟨0, by decide⟩ (w :: wRest) =
        [(0x06f0#32, .pure), (0x06f2#32, .fifoPush ⟨0, by decide⟩ w),
         (0x06f4#32, .pure), (0x06f6#32, .pure)] ++
        ([(0x06f8#32, .pure)] ++ fifoPushCLoopTrace 0x06f0 ⟨0, by decide⟩ wRest) := by
      simp only [fifoPushCLoopTrace, List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    subst m1
    have hs1V : s1.pc = 0x06f8#32 ∧ s1.regs.X11 = BitVec.ofNat 32 k ∧ s1.regs.X12 = src + 4#32 := by
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1]
      dsimp only
      rw [h4i, hm1i, hkDec]
      exact ⟨by decide, rfl, rfl⟩
    have hBne := coreIoExec_branch 1 0x06f8 1 .x11 .x0 (-8) 2 0x06f0#32 0x06fa#32 s1 im
      chk_c1P5PushBne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    cases k with
    | zero =>
      cases wRest with | cons _ _ => simp at hwLen | nil =>
      have hs2Pc : s2.pc = 0x06fa#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        exact ⟨rfl, hld2, hnt2, hnp2, hs2Pc⟩
    | succ k' =>
      have hs2Pc : s2.pc = 0x06f0#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hs4ToNat : (src + 4#32).toNat = src.toNat + 4 := bv32_add_const_c1s (by omega)
      exact ih wRest s2 im (src + 4#32) (by omega) (by omega) (by simpa using hwLen)
        ⟨by omega, by omega⟩ hwRest hld2 hnt2 hnp2 hs2Pc
        (by rw [hs2]; exact hs1V.2.1) (by rw [hs2]; exact hs1V.2.2)

@[expose] public section

/-- Full `CoreIoExec` spec for Core 1 Phase 4 prep (`0x0668..0x068a`, `sp: 0x0f70 -> 0x0f40`):
pops `g = Zf` -> `0x0fb4..0x0fd0`, sets `0x0fd4 = 0`, initializes `f = p25519` at `0x0f90..0x0fb0`,
sets `x26 = 20`, and preserves `Y` at `0x0f70..0x0f8c`. -/
theorem c1_phase4_prep_exec (st : BioCoreState) (im : Imem)
    (zf : List (BitVec 32)) (hzLen : zf.length = 8)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0668#32) (hx2 : st.regs.X2 = 0x0f70#32) :
    CoreIoExec (activeCoreId 1) (c1Phase4PrepTrace zf)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 9 = c1Phase4FInitWords ∧
        readWords m 0x0fb4#32 9 = zf ++ [0#32] ∧
        imemAgreeOutside im m (0x0f90 / 4) (0x0fd8 / 4) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x068a#32 ∧ s.regs.X2 = 0x0f40#32 ∧ s.gpioMask = 20#32) := by
  have hTr : c1Phase4PrepTrace zf =
      [(0x0668#32, .pure), (0x066a#32, .pure)] ++
      ([(0x066c#32, .pure)] ++
       (fifoPop2xTrace 0x04aa ⟨1, by decide⟩ zf ++
        ([(0x066e#32, .pure), (0x0670#32, .pure), (0x0672#32, .pure), (0x0674#32, .pure),
          (0x0676#32, .pure), (0x0678#32, .pure)] ++
         (pureOffsTrace 0 (List.replicate 6 [0x067a, 0x067c, 0x067e, 0x0680]).flatten ++
          [(0x0682#32, .pure), (0x0684#32, .pure), (0x0686#32, .pure), (0x0688#32, .pure)])))) := by
    simp only [c1Phase4PrepTrace, pureOffsTrace, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
  rw [hTr]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr
  subst pwb
  subst hpc
  subst r2
  let st0 : BioCoreState :=
    ⟨0x0668#32, ⟨r1, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPre1 := coreIoExec_of_slBlock 1 0x0668 2 _ st0 im [] dec_c1P4Pre1
    hload rfl rfl rfl
      (by dsimp only [st0, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPre1
  refine hPre1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallPop := coreIoExec_jal 1 0x066c .x1 (-450) 2 0x066e#32 0x04aa#32 s1 im
    chk_c1P4PopG (by decide) (by decide) hld1 hnt1 hnp1 (by rw [hs1]; dsimp only; decide)
  refine hCallPop.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPop := c1_pop_x17_exec s2 im 0x0fb4#32 0x066e#32 zf hzLen ⟨by decide, by decide, by decide⟩
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hPop.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, _⟩ => ?_
  have hx2_3' : s3.regs.X2 = 0x0f40#32 := by
    rw [hx2_3, hs2, hs1]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    decide
  have hrdG8 : readWords m3 0x0fb4#32 8 = zf := by
    rw [hm3]
    have h := readWords_writeWords_same im 0x0fb4#32 zf (by decide) (by rw [hzLen]; decide)
    rwa [hzLen] at h
  have hAg3 : imemAgreeOutside im m3 (0x0f90 / 4) (0x0fd8 / 4) := fun idx hOut => by
    have h := imemAgreeOutside_writeWords (im := im) (base := 0x0fb4#32) (ws := zf)
      (lo := 0x0f90 / 4) (hi := 0x0fd8 / 4)
      (by decide) (by decide) (by rw [hzLen]; decide) (by rw [hzLen]; decide) idx hOut
    rwa [hm3]
  rcases s3 with ⟨pc3,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hpc3 hx2_3'
  subst tr3
  subst pwb3
  subst hpc3
  subst r2'
  let st3 : BioCoreState :=
    ⟨0x066e#32,
      ⟨r1', 0x0f40#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hPre2 := coreIoExec_of_slBlock 1 0x066e 6 _ st3 m3 [] dec_c1P4Pre2
    hld3 rfl rfl rfl (by
      dsimp only [st3, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide, by decide⟩, trivial, ⟨by decide, by decide, by decide⟩,
        trivial, trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPre2
  refine hPre2.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  have hs4V : s4.pc = 0x067a#32 ∧ s4.regs.X2 = 0x0f40#32 ∧ s4.regs.X10 = 0x0f94#32 ∧
      s4.regs.X11 = 6#32 ∧ s4.regs.X13 = (-1#32 : BitVec 32) ∧
      m4 = (m3.writeWord ((0x0fd4#32 : BitVec 32).extractLsb' 2 10) 0#32).writeWord
        ((0x0f90#32 : BitVec 32).extractLsb' 2 10) (-19#32 : BitVec 32) := by
    have h148 : (0x0f40#32 : BitVec 32) + (148 : Int64).toBitVec.setWidth 32 = 0x0fd4#32 := by
      decide
    have h80 : (0x0f40#32 : BitVec 32) + (80 : Int64).toBitVec.setWidth 32 = 0x0f90#32 := by decide
    have hm19 : (0#32 : BitVec 32) + (-19 : Int64).toBitVec.setWidth 32 = (-19#32 : BitVec 32) := by
      decide
    rw [hs4, hm4]
    dsimp only
    rw [h148, h80, hm19]
    exact ⟨by decide, rfl, by decide, by decide, by decide, rfl⟩
  have hFill := c1P4FillLoop_exec 6 s4 m4 0x0f94#32 (by omega) (by omega)
    ⟨by decide, by decide, by decide⟩ hld4 hnt4 hnp4 hs4V.1 hs4V.2.2.1 hs4V.2.2.2.1 hs4V.2.2.2.2.1
  refine hFill.bind fun s5 m5 ⟨hrdF6, hAg5, hld5, hnt5, hnp5, hpc5, hx2_5, hx13_5⟩ => ?_
  rw [hs4V.2.1] at hx2_5
  rcases s5 with ⟨pc5,
    ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
    r26a, r27a, tr5, pwb5⟩
  dsimp only at hnt5 hnp5 hpc5 hx2_5 hx13_5
  subst tr5
  subst pwb5
  subst hpc5
  subst r2a
  subst r13a
  let st5 : BioCoreState :=
    ⟨0x0682#32,
      ⟨r1a, 0x0f40#32, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, (-1#32 : BitVec 32),
        r14a, r15a⟩,
     r26a, r27a, false, none⟩
  have hPost := coreIoExec_of_slBlock 1 0x0682 4 _ st5 m5 [] dec_c1P4Post
    hld5 rfl rfl rfl (by
      dsimp only [st5, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, trivial,
        trivial⟩)
  dsimp only [st5, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPost
  refine hPost.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  have hmEq : m = (m5.writeWord ((0x0fac#32 : BitVec 32).extractLsb' 2 10) 0x7fffffff#32).writeWord
      ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) 0#32 := by
    have h108 : (0x0f40#32 : BitVec 32) + (108 : Int64).toBitVec.setWidth 32 = 0x0fac#32 := by
      decide
    have h112 : (0x0f40#32 : BitVec 32) + (112 : Int64).toBitVec.setWidth 32 = 0x0fb0#32 := by
      decide
    have h7f : ((-1#32 : BitVec 32).ushiftRight (1 : Int64).toBitVec.toNat) = 0x7fffffff#32 := by
      decide
    rw [hm, h108, h112, h7f]
  have hAgAll : imemAgreeOutside im m (0x0f90 / 4) (0x0fd8 / 4) := fun idx hOut => by
    rw [hmEq, WordMem.readWord_writeWord_ne _ (fun heq => by
      rw [← heq] at hOut; revert hOut; decide),
      WordMem.readWord_writeWord_ne _ (fun heq => by rw [← heq] at hOut; revert hOut; decide),
      hAg5 idx (by show idx.toNat < 0x0f94 / 4 ∨ 0x0f94 / 4 + 6 ≤ idx.toNat; omega),
      hs4V.2.2.2.2.2, WordMem.readWord_writeWord_ne _ (fun heq => by
        rw [← heq] at hOut; revert hOut; decide),
      WordMem.readWord_writeWord_ne _ (fun heq => by rw [← heq] at hOut; revert hOut; decide),
      hAg3 idx hOut]
  have hrdF9 : readWords m 0x0f90#32 9 = c1Phase4FInitWords := by
    have hf0 : m.readWord ((0x0f90#32 : BitVec 32).extractLsb' 2 10) = (-19#32 : BitVec 32) := by
      rw [hmEq, WordMem.readWord_writeWord_ne _ (by decide),
        WordMem.readWord_writeWord_ne _ (by decide),
        hAg5 _ (Or.inl (by decide)), hs4V.2.2.2.2.2, WordMem.readWord_writeWord_same]
    have hf6 : readWords m 0x0f94#32 6 = List.replicate 6 (-1#32 : BitVec 32) := by
      rw [← hrdF6]
      exact readWords_agree_frame_c1s m5 m 0x0f94#32 6 (by decide) fun k hk => by
        have h2 :=
          bv32_add_const_c1s (a := 0x0f94#32) (k := 4 * k) (by show 0x0f94 + 4 * k < 2 ^ 32; omega)
        rw [hmEq, WordMem.readWord_writeWord_ne _ (fun heq => by
          have h1 := congrArg BitVec.toNat heq
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            h2] at h1; omega),
          WordMem.readWord_writeWord_ne _ (fun heq => by
            have h1 := congrArg BitVec.toNat heq
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              h2] at h1; omega)]
    have hf7 : m.readWord ((0x0fac#32 : BitVec 32).extractLsb' 2 10) = 0x7fffffff#32 := by
      rw [hmEq, WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same]
    have hf8 : m.readWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10) = 0#32 := by
      rw [hmEq, WordMem.readWord_writeWord_same]
    have hsplit : readWords m 0x0f90#32 9 =
        m.readWord ((0x0f90#32 : BitVec 32).extractLsb' 2 10) ::
        (readWords m 0x0f94#32 6 ++
         [m.readWord ((0x0fac#32 : BitVec 32).extractLsb' 2 10),
          m.readWord ((0x0fb0#32 : BitVec 32).extractLsb' 2 10)]) := by
      simp only [readWords]
      rfl
    rw [hsplit, hf0, hf6, hf7, hf8]
    rfl
  have hrdG9 : readWords m 0x0fb4#32 9 = zf ++ [0#32] := by
    apply List.ext_getElem
    · simp [readWords_length, hzLen]
    · intro k hk1 _
      have hk : k < 9 := by
        rw [readWords_length] at hk1
        exact hk1
      rw [readWords_getElem m 0x0fb4#32 9 k hk (by decide)]
      by_cases h8 : k < 8
      · have h2 :=
          bv32_add_const_c1s (a := 0x0fb4#32) (k := 4 * k) (by show 0x0fb4 + 4 * k < 2 ^ 32; omega)
        have hRd := readWords_getElem m3 0x0fb4#32 8 k h8 (by decide)
        have hEq : (readWords m3 0x0fb4#32 8)[k]'(by rw [readWords_length]; omega) =
          zf[k]'(by omega) := by
          simp only [hrdG8]
        rw [hmEq, WordMem.readWord_writeWord_ne _ (fun heq => by
          have h1 := congrArg BitVec.toNat heq
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            h2] at h1; omega),
          WordMem.readWord_writeWord_ne _ (fun heq => by
            have h1 := congrArg BitVec.toNat heq
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              h2] at h1; omega),
          hAg5 _ (Or.inr (by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              h2]; omega)),
          hs4V.2.2.2.2.2, WordMem.readWord_writeWord_ne _ (fun heq => by
            have h1 := congrArg BitVec.toNat heq
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              h2] at h1; omega),
          WordMem.readWord_writeWord_ne _ (fun heq => by
            have h1 := congrArg BitVec.toNat heq
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              h2] at h1; omega),
          ← hRd, hEq, List.getElem_append_left (by omega)]
      · have hk8 : k = 8 := by omega
        subst hk8
        have hd4 : (0x0fb4#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0fd4#32 := by decide
        rw [hd4, hmEq, WordMem.readWord_writeWord_ne _ (by decide),
          WordMem.readWord_writeWord_ne _ (by decide), hAg5 _ (Or.inr (by decide)),
          hs4V.2.2.2.2.2, WordMem.readWord_writeWord_ne _ (by decide),
          WordMem.readWord_writeWord_same, List.getElem_append_right (by omega)]
        simp [hzLen]
  rw [hs]
  dsimp only
  exact ⟨hrdF9, hrdG9, hAgAll, hld, rfl, rfl, by decide, rfl, by decide⟩

/-- Full `CoreIoExec` spec for Core 1 `.Lc1_sg_cpy` 9-word copy (`0x06c2..0x06d4` -> `0x068a`). -/
theorem c1_sg_cpy_exec (st : BioCoreState) (im : Imem)
    (ws : List (BitVec 32)) (hwLen : ws.length = 9) (hrd : readWords im 0x0f40#32 9 = ws)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x06c2#32) (hx2 : st.regs.X2 = 0x0f40#32) :
    CoreIoExec (activeCoreId 1) c1SgCpyTrace
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 9 = ws ∧
        imemAgreeOutside im m (0x0f90 / 4) (0x0f90 / 4 + 9) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x068a#32 ∧ s.regs.X2 = 0x0f40#32 ∧ s.gpioMask = st.gpioMask) := by
  have hTr : c1SgCpyTrace =
      [(0x06c2#32, .pure), (0x06c4#32, .pure), (0x06c6#32, .pure)] ++
      (pureOffsTrace 0
        (List.replicate 9 [0x06c8, 0x06ca, 0x06cc, 0x06ce, 0x06d0, 0x06d2]).flatten ++
       [(0x06d4#32, .pure)]) := by
    simp only [c1SgCpyTrace, pureOffsTrace, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
  rw [hTr]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr
  subst pwb
  subst hpc
  subst r2
  let st0 : BioCoreState :=
    ⟨0x06c2#32, ⟨r1, 0x0f40#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPre := coreIoExec_of_slBlock 1 0x06c2 3 _ st0 im [] dec_c1SgCpyPre
    hload rfl rfl rfl
      (by dsimp only [st0, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  refine hPre.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1V : s1.pc = 0x06c8#32 ∧ s1.regs.X2 = 0x0f40#32 ∧ s1.regs.X10 = 0x0f40#32 ∧
      s1.regs.X11 = 0x0f90#32 ∧ s1.regs.X13 = 9#32 ∧ s1.gpioMask = r26 := by
    rw [hs1]
    dsimp only
    exact ⟨by decide, rfl, by decide, by decide, by decide, rfl⟩
  have hLp := c1SgCpyLoop_exec 9 ws s1 im 0x0f40#32 0x0f90#32 (by omega) (by omega) hwLen
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (Or.inl (by decide)) hrd
    hld1 hnt1 hnp1 hs1V.1 hs1V.2.2.1 hs1V.2.2.2.1 hs1V.2.2.2.2.1
  refine hLp.bind fun s2 m2 ⟨hrdW, hAg2, hld2, hnt2, hnp2, hpc2, hx2_2, hx26_2⟩ => ?_
  rw [hs1V.2.1] at hx2_2
  rw [hs1V.2.2.2.2.2] at hx26_2
  have hJ := coreIoExec_jal 1 0x06d4 .x0 (-74) 2 0x06d6#32 0x068a#32 s2 m2
    chk_c1SgCpyJ (by decide) (by decide) hld2 hnt2 hnp2 hpc2
  refine hJ.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  exact ⟨hrdW, hAg2, hld, hnt', hnp', by rw [hs], by rw [hs]; exact hx2_2, by rw [hs]; exact hx26_2⟩

/-- Full `CoreIoExec` specification for Core 1 Phase 5 (`0x06de..0x06fa`, `sp: 0x0f40 -> 0x0f70`):
pops `z_inv` from `FIFO1`, computes `y = feMulWords yIn zInv`, pushes `y` to `FIFO0`,
  lands at `0x06fa`. -/
theorem c1_phase5_exec (st : BioCoreState) (im : Imem)
    (yIn zInv : List (BitVec 32)) (hyLen : yIn.length = 8) (hzLen : zInv.length = 8)
    (hrdY : readWords im 0x0f70#32 8 = yIn)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x06de#32) (hx2 : st.regs.X2 = 0x0f40#32) :
    CoreIoExec (activeCoreId 1) (c1Phase5Trace zInv (feMulWords yIn zInv))
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧ s.pc = 0x06fa#32) := by
  have hTr : c1Phase5Trace zInv (feMulWords yIn zInv) =
      [(0x06de#32, .pure), (0x06e0#32, .pure)] ++
      ([(0x06e2#32, .pure)] ++
       (fifoPop2xTrace 0x04aa ⟨1, by decide⟩ zInv ++
        ([(0x06e4#32, .pure), (0x06e6#32, .pure), (0x06e8#32, .pure)] ++
         ([(0x06ea#32, .pure)] ++
          (feMulMemTrace 1 ++
           ([(0x06ec#32, .pure), (0x06ee#32, .pure)] ++
            fifoPushCLoopTrace 0x06f0 ⟨0, by decide⟩ (feMulWords yIn zInv))))))) := by
    simp only [c1Phase5Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr
  subst pwb
  subst hpc
  subst r2
  let st0 : BioCoreState :=
    ⟨0x06de#32, ⟨r1, 0x0f40#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPre1 := coreIoExec_of_slBlock 1 0x06de 2 _ st0 im [] dec_c1P5Pre1
    hload rfl rfl rfl
      (by dsimp only [st0, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPre1
  refine hPre1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallPop := coreIoExec_jal 1 0x06e2 .x1 (-568) 2 0x06e4#32 0x04aa#32 s1 im
    chk_c1P5PopZinv (by decide) (by decide) hld1 hnt1 hnp1 (by rw [hs1]; dsimp only; decide)
  refine hCallPop.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPop :=
    c1_pop_x17_exec s2 im 0x0f90#32 0x06e4#32 zInv hzLen ⟨by decide, by decide, by decide⟩
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hPop.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, _⟩ => ?_
  have hx2_3' : s3.regs.X2 = 0x0f70#32 := by
    rw [hx2_3, hs2, hs1]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    decide
  have hrdZinv : readWords m3 0x0f90#32 8 = zInv := by
    rw [hm3]
    have h := readWords_writeWords_same im 0x0f90#32 zInv (by decide) (by rw [hzLen]; decide)
    rwa [hzLen] at h
  have hrdY3 : readWords m3 0x0f70#32 8 = yIn := by
    have hAg3 := imemAgreeOutside_writeWords (im := im) (base := 0x0f90#32) (ws := zInv)
      (lo := 0x0f90 / 4) (hi := 0x0f90 / 4 + 8)
      (by decide) (by decide) (by rw [hzLen]; decide) (by rw [hzLen]; decide)
    rw [← hrdY]
    exact readWords_agree_frame_c1s im m3 0x0f70#32 8 (by decide) fun k hk => by
      rw [hm3]; exact hAg3 _ (Or.inl (by
        have h2 :=
          bv32_add_const_c1s (a := 0x0f70#32) (k := 4 * k) (by show 0x0f70 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  rcases s3 with ⟨pc3,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hpc3 hx2_3'
  subst tr3
  subst pwb3
  subst hpc3
  subst r2'
  let st3 : BioCoreState :=
    ⟨0x06e4#32,
      ⟨r1', 0x0f70#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hArgs := coreIoExec_of_slBlock 1 0x06e4 3 _ st3 m3 [] dec_c1P5MulArgs
    hld3 rfl rfl rfl
      (by dsimp only [st3, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hArgs
  refine hArgs.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallMul := coreIoExec_jal 1 0x06ea .x1 (-1542) 2 0x06ec#32 0x00e4#32 s4 m3
    chk_c1P5Mul (by decide) (by decide) hld4 hnt4 hnp4 (by rw [hs4]; dsimp only; decide)
  refine hCallMul.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hMul := feMul_exec 1 s5 m3 0x0f70#32 0x0f70#32 0x0f70#32 0x0f90#32 0x06ec#32
    yIn zInv hyLen hzLen ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdY3 hrdZinv (by decide)
    hld5 hnt5 hnp5 (by rw [hs5]; rfl) (by rw [hs5]; rfl) (by rw [hs5, hs4]; rfl)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMul.bind fun s6 m6 ⟨hrdYOut, _, hld6, hnt6, hnp6, hpc6, _, hx10_6⟩ => ?_
  rcases s6 with ⟨pc6,
    ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
    r26a, r27a, tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx10_6
  subst tr6
  subst pwb6
  subst hpc6
  subst r10a
  let st6 : BioCoreState :=
    ⟨0x06ec#32,
      ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, 0x0f70#32, r11a, r12a, r13a, r14a, r15a⟩,
     r26a, r27a, false, none⟩
  have hPushPre := coreIoExec_of_slBlock 1 0x06ec 2 _ st6 m6 [] dec_c1P5PushPre
    hld6 rfl rfl rfl
      (by dsimp only [st6, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPushPre
  refine hPushPre.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hPush := c1P5PushLoop_exec 8 (feMulWords yIn zInv) s7 m6 0x0f70#32 (by omega) (by omega)
    (feMulWords_spec yIn zInv hyLen hzLen).1 ⟨by decide, by decide⟩ hrdYOut hld7 hnt7 hnp7
    (by rw [hs7]; dsimp only; decide) (by rw [hs7]; dsimp only; decide)
      (by rw [hs7]; dsimp only; decide)
  refine hPush.conseq (fun _ _ h => h) fun s m ⟨hm, hld, hnt', hnp', hpc'⟩ =>
    ⟨hld, hnt', hnp', hpc'⟩

/-- Core 1 `.Lc1_done` self-loop (`j 0x06fa`) establishes `CoreEndState 1` at `0x06fa`. -/
theorem c1_park_end (st : BioCoreState) (im : Imem)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x06fa#32) : CoreEndState 1 st im :=
  coreEndState_park 1 (by decide) 0x06fa 2 st im (by decide +kernel) (by decide) hload hnt hnp hpc

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
