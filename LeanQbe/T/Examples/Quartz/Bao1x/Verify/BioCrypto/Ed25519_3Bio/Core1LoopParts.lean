/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core1Stages
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 1 `.Lc1_loop` Non-AddSub Stage Blocks (`Ed25519_3Bio.Core1LoopParts`)

Zero-Kraken-TCB `CoreIoExec` verification of all non-`addsub`/non-`madd_core` blocks inside Core 1's
22-column Edwards comb loop (`ed25519_3core_c1.S`, `sp = 0x0f70`):
1. `c1_loop_w0_exec` (`0x05f4..0x0600`): push `Y0` (7-first) -> C2, `B = Y0^2` -> `0(sp)`
2. `c1_loop_w1_exec` (`0x0602..0x0618`): pop `H'` <- C0, push `G'` (7-first) -> C2,
   `Y1 = G'*H'` -> `0(sp)`, `c1_get_both_cmds`, push `(cmd_hi, cmd_lo)` -> C2
3. `c1_loop_w2_exec` (`0x0618..0x0632`): wait `ev2`, `Z1 = pop(F'<-C2)*G'`,
  push `(cmd_hi, cmd_lo)` -> C0,
   push `Z1` (7-first) -> C2, set `ev3`, load `cmd_hi`
4. `c1_loop_w4_exec` (`0x0634..0x064c`): wait `ev2`, pop `G_h` <- C2, push `H_h` -> C2, set `ev1`,
   `Y2 = G_h*H_h` -> `0(sp)`
5. `c1_madd_lo_tail_exec` (`0x0650..0x0668`): wait `ev2`, `Y3 = pop(G_l<-C2)*H_l` -> `0(sp)`,
   set `ev1`, decrement `j` at `132(sp)`, branch to `0x05f4` (`j > 0`) or `0x0668` (`j = 0`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. Pure IO Traces & PC-Independence -/

/-- Exact IO trace of Core 1 W0 (`0x05f4..0x0600`). -/
noncomputable def c1LoopW0Trace (y0 : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x05f4#32, .pure), (0x05f6#32, .pure)] ++
  fifoPush7f2xTrace 0x04be ⟨3, by decide⟩ y0 ++
  [(0x05f8#32, .pure), (0x05fa#32, .pure)] ++
  feSqrTrace 1 ++
  [(0x05fc#32, .pure), (0x05fe#32, .pure)]

/-- Exact IO trace of Core 1 W1 (`0x0602..0x0618`). -/
noncomputable def c1LoopW1Trace (h' g' : List (BitVec 32)) (cmdHi cmdLo : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(0x0602#32, .pure), (0x0604#32, .pure)] ++
  fifoPop2xTrace 0x04aa ⟨1, by decide⟩ h' ++
  [(0x0606#32, .pure), (0x0608#32, .pure)] ++
  fifoPush7f2xTrace 0x04be ⟨3, by decide⟩ g' ++
  [(0x060a#32, .pure), (0x060c#32, .pure), (0x060e#32, .pure), (0x0610#32, .pure)] ++
  feMulMemTrace 1 ++
  [(0x0612#32, .pure)] ++
  c1GetBothCmdsTrace ++
  [(0x0614#32, .fifoPush ⟨1, by decide⟩ cmdHi),
   (0x0616#32, .fifoPush ⟨1, by decide⟩ cmdLo)]

/-- Exact IO trace of Core 1 W2 (`0x0618..0x0632`). -/
noncomputable def c1LoopW2Trace (f' z1 : List (BitVec 32)) (cmdHi cmdLo : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(0x0618#32, .pure), (0x061a#32, .pure)] ++
  waitEvTrace 0x04f6 true 4#32 ++
  [(0x061c#32, .pure), (0x061e#32, .pure), (0x0620#32, .pure)] ++
  feMulFifoTrace 1 f' ++
  [(0x0622#32, .pure), (0x0624#32, .pure),
   (0x0626#32, .fifoPush ⟨0, by decide⟩ cmdHi),
   (0x0628#32, .fifoPush ⟨0, by decide⟩ cmdLo),
   (0x062a#32, .pure)] ++
  fifoPush7f2xTrace 0x04be ⟨3, by decide⟩ z1 ++
  [(0x062c#32, .pure), (0x062e#32, .evSet 8#24), (0x0630#32, .pure)]

/-- Exact IO trace of Core 1 W4 (`0x0634..0x064c`). -/
noncomputable def c1LoopW4Trace (gH hH : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0634#32, .pure), (0x0636#32, .pure)] ++
  waitEvTrace 0x04f6 true 4#32 ++
  [(0x0638#32, .pure), (0x063a#32, .pure)] ++
  fifoPop2xTrace 0x04e2 ⟨3, by decide⟩ gH ++
  [(0x063c#32, .pure), (0x063e#32, .pure)] ++
  fifoPush2xTrace 0x04ce ⟨3, by decide⟩ hH ++
  [(0x0640#32, .pure), (0x0642#32, .evSet 2#24),
   (0x0644#32, .pure), (0x0646#32, .pure), (0x0648#32, .pure), (0x064a#32, .pure)] ++
  feMulMemTrace 1

/-- Exact IO trace of Core 1 `.Lc1_madd_lo` tail (`0x0650..0x0668`). -/
noncomputable def c1MaddLoTailTrace (gL : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0650#32, .pure), (0x0652#32, .pure)] ++
  waitEvTrace 0x04f6 true 4#32 ++
  [(0x0654#32, .pure), (0x0656#32, .pure), (0x0658#32, .pure)] ++
  feMulFifoTrace 1 gL ++
  [(0x065a#32, .pure), (0x065c#32, .evSet 2#24),
   (0x065e#32, .pure), (0x0660#32, .pure), (0x0662#32, .pure), (0x0664#32, .pure)]

theorem c1LoopW0Trace_pcs_indep (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length = 8) :
    (c1LoopW0Trace a).map Prod.fst = (c1LoopW0Trace b).map Prod.fst := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c1LoopW0Trace, List.map_append]
    rfl

theorem c1LoopW1Trace_pcs_indep (h₁ g₁ h₂ g₂ : List (BitVec 32)) (ch₁ cl₁ ch₂ cl₂ : BitVec 32)
    (hh1 : h₁.length = 8) (hg1 : g₁.length = 8) (hh2 : h₂.length = 8) (hg2 : g₂.length = 8) :
    (c1LoopW1Trace h₁ g₁ ch₁ cl₁).map Prod.fst = (c1LoopW1Trace h₂ g₂ ch₂ cl₂).map Prod.fst := by
  match h₁, hh1, g₁, hg1, h₂, hh2, g₂, hg2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c1LoopW1Trace, List.map_append]
    rfl

theorem c1LoopW2Trace_pcs_indep (f₁ z₁ f₂ z₂ : List (BitVec 32)) (ch₁ cl₁ ch₂ cl₂ : BitVec 32)
    (hz1 : z₁.length = 8) (hz2 : z₂.length = 8) :
    (c1LoopW2Trace f₁ z₁ ch₁ cl₁).map Prod.fst = (c1LoopW2Trace f₂ z₂ ch₂ cl₂).map Prod.fst := by
  match z₁, hz1, z₂, hz2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c1LoopW2Trace, List.map_append, feMulFifoTrace_pcs_indep 1 f₁ f₂]
    rfl

theorem c1LoopW4Trace_pcs_indep (g₁ h₁ g₂ h₂ : List (BitVec 32))
    (hg1 : g₁.length = 8) (hh1 : h₁.length = 8) (hg2 : g₂.length = 8) (hh2 : h₂.length = 8) :
    (c1LoopW4Trace g₁ h₁).map Prod.fst = (c1LoopW4Trace g₂ h₂).map Prod.fst := by
  match g₁, hg1, h₁, hh1, g₂, hg2, h₂, hh2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c1LoopW4Trace, List.map_append]
    rfl

theorem c1MaddLoTailTrace_pcs_indep (g₁ g₂ : List (BitVec 32)) :
    (c1MaddLoTailTrace g₁).map Prod.fst = (c1MaddLoTailTrace g₂).map Prod.fst := by
  simp only [c1MaddLoTailTrace, List.map_append, feMulFifoTrace_pcs_indep 1 g₁ g₂]

end

private theorem bv32_add_const_c1l {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem readWords_agree_frame_c1l (im m : Imem) (base : BitVec 32) (n : Nat)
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

/-! ## 2. Decode Certificates & `CoreIoExec` Stage Theorems -/

private theorem dec_c1W0Mv :
    decodeSLBlock 1 0x05f4 1 = some [(0x05f4, .bin .add .x10 .x0 .x2, 2)] := by decide +kernel
private theorem chk_c1W0PushY : checkJalAt 1 0x05f6 .x1 (-312) 2 = true := by decide +kernel
private theorem dec_c1W0MvA1 :
    decodeSLBlock 1 0x05f8 1 = some [(0x05f8, .bin .add .x11 .x0 .x2, 2)] := by decide +kernel
private theorem chk_c1W0Sqr : checkJalAt 1 0x05fa .x1 (-1304) 2 = true := by decide +kernel
private theorem dec_c1W0Post :
    decodeSLBlock 1 0x05fc 2 = some
      [(0x05fc, .imm .addi .x10 .x2 64, 2), (0x05fe, .bin .add .x11 .x0 .x2, 2)] := by
        decide +kernel

private theorem dec_c1W1Add32 :
    decodeSLBlock 1 0x0602 1 = some [(0x0602, .imm .addi .x10 .x2 32, 2)] := by decide +kernel
private theorem chk_c1W1PopH : checkJalAt 1 0x0604 .x1 (-346) 2 = true := by decide +kernel
private theorem dec_c1W1Add64 :
    decodeSLBlock 1 0x0606 1 = some [(0x0606, .imm .addi .x10 .x2 64, 2)] := by decide +kernel
private theorem chk_c1W1PushG : checkJalAt 1 0x0608 .x1 (-330) 2 = true := by decide +kernel
private theorem dec_c1W1MulArgs :
    decodeSLBlock 1 0x060a 3 = some
      [(0x060a, .bin .add .x10 .x0 .x2, 2), (0x060c, .imm .addi .x11 .x2 64, 2),
       (0x060e, .imm .addi .x12 .x2 32, 2)] := by decide +kernel
private theorem chk_c1W1MulY1 : checkJalAt 1 0x0610 .x1 (-1324) 2 = true := by decide +kernel
private theorem chk_c1W1Cmds : checkJalAt 1 0x0612 .x1 (-232) 2 = true := by decide +kernel
private theorem dec_c1W1PushCmds :
    decodeSLBlock 1 0x0614 2 = some
      [(0x0614, .fifoPush ⟨1, by decide⟩ .x14, 2), (0x0616, .fifoPush ⟨1, by decide⟩ .x10, 2)] := by
        decide +kernel

private theorem dec_c1W2Li4 :
    decodeSLBlock 1 0x0618 1 = some [(0x0618, .imm .addi .x10 .x0 4, 2)] := by decide +kernel
private theorem chk_c1W2Wait : checkJalAt 1 0x061a .x1 (-292) 2 = true := by decide +kernel
private theorem dec_c1W2MulArgs :
    decodeSLBlock 1 0x061c 2 = some
      [(0x061c, .imm .addi .x10 .x2 32, 2), (0x061e, .imm .addi .x12 .x2 64, 2)] := by
        decide +kernel
private theorem chk_c1W2MulZ1 : checkJalAt 1 0x0620 .x1 (-542) 2 = true := by decide +kernel
private theorem dec_c1W2PushCmdsC0 :
    decodeSLBlock 1 0x0622 4 = some
      [(0x0622, .lw .x14 .x2 136, 2), (0x0624, .lw .x13 .x2 140, 2),
       (0x0626, .fifoPush ⟨0, by decide⟩ .x14, 2), (0x0628, .fifoPush ⟨0, by decide⟩ .x13, 2)] := by
         decide +kernel
private theorem chk_c1W2PushZ1 : checkJalAt 1 0x062a .x1 (-364) 2 = true := by decide +kernel
private theorem dec_c1W2Ev3LwHi :
    decodeSLBlock 1 0x062c 3 = some
      [(0x062c, .imm .addi .x10 .x0 8, 2), (0x062e, .evSet .x10, 2),
       (0x0630, .lw .x14 .x2 136, 2)] := by decide +kernel

private theorem dec_c1W4Li4 :
    decodeSLBlock 1 0x0634 1 = some [(0x0634, .imm .addi .x10 .x0 4, 2)] := by decide +kernel
private theorem chk_c1W4Wait : checkJalAt 1 0x0636 .x1 (-320) 2 = true := by decide +kernel
private theorem dec_c1W4Add64 :
    decodeSLBlock 1 0x0638 1 = some [(0x0638, .imm .addi .x10 .x2 64, 2)] := by decide +kernel
private theorem chk_c1W4PopGh : checkJalAt 1 0x063a .x1 (-344) 2 = true := by decide +kernel
private theorem dec_c1W4Add32 :
    decodeSLBlock 1 0x063c 1 = some [(0x063c, .imm .addi .x10 .x2 32, 2)] := by decide +kernel
private theorem chk_c1W4PushHh : checkJalAt 1 0x063e .x1 (-368) 2 = true := by decide +kernel
private theorem dec_c1W4Ev1Mul :
    decodeSLBlock 1 0x0640 5 = some
      [(0x0640, .imm .addi .x10 .x0 2, 2), (0x0642, .evSet .x10, 2),
       (0x0644, .bin .add .x10 .x0 .x2, 2), (0x0646, .imm .addi .x11 .x2 64, 2),
       (0x0648, .imm .addi .x12 .x2 32, 2)] := by decide +kernel
private theorem chk_c1W4MulY2 : checkJalAt 1 0x064a .x1 (-1382) 2 = true := by decide +kernel

private theorem dec_c1MlLi4 :
    decodeSLBlock 1 0x0650 1 = some [(0x0650, .imm .addi .x10 .x0 4, 2)] := by decide +kernel
private theorem chk_c1MlWait : checkJalAt 1 0x0652 .x1 (-348) 2 = true := by decide +kernel
private theorem dec_c1MlMulArgs :
    decodeSLBlock 1 0x0654 2 = some
      [(0x0654, .bin .add .x10 .x0 .x2, 2), (0x0656, .imm .addi .x12 .x2 32, 2)] := by
        decide +kernel
private theorem chk_c1MlMulY3 : checkJalAt 1 0x0658 .x1 (-598) 2 = true := by decide +kernel
private theorem dec_c1MlEv1DecJ :
    decodeSLBlock 1 0x065a 5 = some
      [(0x065a, .imm .addi .x10 .x0 2, 2), (0x065c, .evSet .x10, 2),
       (0x065e, .lw .x5 .x2 132, 2), (0x0660, .imm .addi .x5 .x5 (-1), 2),
       (0x0662, .sw .x5 .x2 132, 2)] := by decide +kernel
private theorem chk_c1MlBgez : checkBranchAt 1 0x0664 3 .x5 .x0 (-112) 4 = true := by decide +kernel

@[expose] public section

/-- Full `CoreIoExec` specification for Core 1 W0 (`0x05f4..0x0600`, `sp = 0x0f70`). -/
theorem c1_loop_w0_exec (st : BioCoreState) (im : Imem)
    (y0 : List (BitVec 32)) (hyLen : y0.length = 8) (hrdY : readWords im 0x0f70#32 8 = y0)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x05f4#32) (hx2 : st.regs.X2 = 0x0f70#32) :
    CoreIoExec (activeCoreId 1) (c1LoopW0Trace y0)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f70#32 8 = feMulWords y0 y0 ∧
        readWords m 0x0fd0#32 9 = readWords im 0x0fd0#32 9 ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0600#32 ∧ s.regs.X2 = 0x0f70#32 ∧
        s.regs.X10 = 0x0fb0#32 ∧ s.regs.X11 = 0x0f70#32) := by
  have hTr : c1LoopW0Trace y0 =
      [(0x05f4#32, .pure)] ++
      ([(0x05f6#32, .pure)] ++
       (fifoPush7f2xTrace 0x04be ⟨3, by decide⟩ y0 ++
        ([(0x05f8#32, .pure)] ++
         ([(0x05fa#32, .pure)] ++
          (feSqrTrace 1 ++ [(0x05fc#32, .pure), (0x05fe#32, .pure)]))))) := by
    simp only [c1LoopW0Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hMv := coreIoExec_of_slBlock 1 0x05f4 1 _ st im [] dec_c1W0Mv
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hMv
  refine hMv.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallP := coreIoExec_jal 1 0x05f6 .x1 (-312) 2 0x05f8#32 0x04be#32 s1 im
    chk_c1W0PushY (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallP.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPush := c1_push_x19_7f_exec s2 im 0x0f70#32 0x05f8#32 y0 ⟨by decide, by decide⟩ hrdY
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2]; decide)
  refine hPush.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, hx10_3⟩ => ?_
  subst m3
  rw [hs2, hs1] at hx2_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_3
  rw [hx2] at hx2_3
  have hMvA1 := coreIoExec_of_slBlock 1 0x05f8 1 _ s3 im [] dec_c1W0MvA1
    hld3 hnt3 hnp3 hpc3 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hMvA1
  refine hMvA1.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallSqr := coreIoExec_jal 1 0x05fa .x1 (-1304) 2 0x05fc#32 0x00e2#32 s4 im
    chk_c1W0Sqr (by decide) (by decide) hld4 hnt4 hnp4
    (by rw [hs4]; dsimp only; rw [hpc3]; decide)
  refine hCallSqr.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hSqr := feSqr_exec 1 s5 im 0x0f70#32 0x0f70#32 0x0f70#32 0x05fc#32 y0 hyLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (Or.inl (by decide))
    ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide)) hrdY (by decide)
    hld5 hnt5 hnp5 (by rw [hs5]; rfl) (by rw [hs5]; rfl)
    (by rw [hs5, hs4]; exact hx2_3) (by rw [hs5, hs4]; exact hx10_3)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_3]; decide)
  refine hSqr.bind fun s6 m6 ⟨hrdB, hFr6, hld6, hnt6, hnp6, hpc6, hx2_6, _⟩ => ?_
  have hb6 : readWords m6 0x0fd0#32 9 = readWords im 0x0fd0#32 9 :=
    readWords_agree_frame_c1l im m6 0x0fd0#32 9 (by decide) fun k hk =>
      hFr6 _ (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
          show (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f30 by decide]; omega)
        (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega)
  rcases s6 with ⟨pc6, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx2_6
  subst tr6
  subst pwb6
  subst hpc6
  subst r2
  let st6 : BioCoreState :=
    ⟨0x05fc#32, ⟨r1, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPost := coreIoExec_of_slBlock 1 0x05fc 2 _ st6 m6 [] dec_c1W0Post
    hld6 rfl rfl rfl
      (by dsimp only [st6, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPost
  refine hPost.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  rw [hs]
  dsimp only
  exact ⟨hrdB, hb6, hFr6 _ (by decide) (by decide), hld, rfl, rfl, by decide, rfl, by decide,
    by decide⟩

/-- Full `CoreIoExec` specification for Core 1 W1 (`0x0602..0x0618`, `sp = 0x0f70`). -/
theorem c1_loop_w1_exec (st : BioCoreState) (im : Imem)
    (h' g' bs : List (BitVec 32)) (j : Nat)
    (hhLen : h'.length = 8) (hgLen : g'.length = 8) (hbLen : bs.length = 9) (hjLt : j < 22)
    (hrdG : readWords im 0x0fb0#32 8 = g') (hrdB : readWords im 0x0fd0#32 9 = bs)
    (hrdJ : im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0602#32) (hx2 : st.regs.X2 = 0x0f70#32) :
    let cmdHi := combCmdWord ⟨1, by decide⟩ (limbs32Val bs) j
    let cmdLo := combCmdWord ⟨0, by decide⟩ (limbs32Val bs) j
    CoreIoExec (activeCoreId 1) (c1LoopW1Trace h' g' cmdHi cmdLo)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f70#32 8 = feMulWords g' h' ∧
        readWords m 0x0fb0#32 8 = g' ∧
        readWords m 0x0fd0#32 9 = bs ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
        m.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdHi ∧
        m.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) = cmdLo ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0618#32 ∧ s.regs.X2 = 0x0f70#32) := by
  dsimp only
  let cmdHi := combCmdWord ⟨1, by decide⟩ (limbs32Val bs) j
  let cmdLo := combCmdWord ⟨0, by decide⟩ (limbs32Val bs) j
  have hTr : c1LoopW1Trace h' g' cmdHi cmdLo =
      [(0x0602#32, .pure)] ++
      ([(0x0604#32, .pure)] ++
       (fifoPop2xTrace 0x04aa ⟨1, by decide⟩ h' ++
        ([(0x0606#32, .pure)] ++
         ([(0x0608#32, .pure)] ++
          (fifoPush7f2xTrace 0x04be ⟨3, by decide⟩ g' ++
           ([(0x060a#32, .pure), (0x060c#32, .pure), (0x060e#32, .pure)] ++
            ([(0x0610#32, .pure)] ++
             (feMulMemTrace 1 ++
              ([(0x0612#32, .pure)] ++
               (c1GetBothCmdsTrace ++
                [(0x0614#32, .fifoPush ⟨1, by decide⟩ cmdHi),
                 (0x0616#32, .fifoPush ⟨1, by decide⟩ cmdLo)])))))))))) := by
    simp only [c1LoopW1Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hAdd32 := coreIoExec_of_slBlock 1 0x0602 1 _ st im [] dec_c1W1Add32
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd32
  refine hAdd32.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallPop := coreIoExec_jal 1 0x0604 .x1 (-346) 2 0x0606#32 0x04aa#32 s1 im
    chk_c1W1PopH (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallPop.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPopH := c1_pop_x17_exec s2 im 0x0f90#32 0x0606#32 h' hhLen ⟨by decide, by decide, by decide⟩
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2]; decide)
  refine hPopH.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, _⟩ => ?_
  rw [hs2, hs1] at hx2_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_3
  rw [hx2] at hx2_3
  have hAg3 : imemAgreeOutside im m3 (0x0f90 / 4) (0x0f90 / 4 + 8) := by
    rw [hm3]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hhLen]; decide)
      (by rw [hhLen]; decide)
  have hrdH3 : readWords m3 0x0f90#32 8 = h' := by
    rw [hm3]
    have h := readWords_writeWords_same im 0x0f90#32 h' (by decide) (by rw [hhLen]; decide)
    rwa [hhLen] at h
  have hrdG3 : readWords m3 0x0fb0#32 8 = g' := by
    rw [← hrdG]
    exact readWords_agree_frame_c1l im m3 0x0fb0#32 8 (by decide) fun k hk =>
      hAg3 _ (Or.inr (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fb0#32) (k := 4 * k) (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hrdB3 : readWords m3 0x0fd0#32 9 = bs := by
    rw [← hrdB]
    exact readWords_agree_frame_c1l im m3 0x0fd0#32 9 (by decide) fun k hk =>
      hAg3 _ (Or.inr (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hJ3 : m3.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hAg3 _ (Or.inr (by decide)), hrdJ]
  have hAdd64 := coreIoExec_of_slBlock 1 0x0606 1 _ s3 m3 [] dec_c1W1Add64
    hld3 hnt3 hnp3 hpc3 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd64
  refine hAdd64.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallPG := coreIoExec_jal 1 0x0608 .x1 (-330) 2 0x060a#32 0x04be#32 s4 m3
    chk_c1W1PushG (by decide) (by decide) hld4 hnt4 hnp4
    (by rw [hs4]; dsimp only; rw [hpc3]; decide)
  refine hCallPG.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hPushG := c1_push_x19_7f_exec s5 m3 0x0fb0#32 0x060a#32 g' ⟨by decide, by decide⟩ hrdG3
    (by decide) hld5 hnt5 hnp5 (by rw [hs5]) (by rw [hs5]; rfl)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_3]; decide)
  refine hPushG.bind fun s6 m6 ⟨hm6, hld6, hnt6, hnp6, hpc6, hx2_6, _⟩ => ?_
  subst m6
  rw [hs5, hs4] at hx2_6
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_6
  rw [hx2_3] at hx2_6
  rcases s6 with ⟨pc6, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx2_6
  subst tr6
  subst pwb6
  subst hpc6
  subst r2
  let st6 : BioCoreState :=
    ⟨0x060a#32, ⟨r1, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hArgs := coreIoExec_of_slBlock 1 0x060a 3 _ st6 m3 [] dec_c1W1MulArgs
    hld6 rfl rfl rfl
      (by dsimp only [st6, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hArgs
  refine hArgs.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hCallM := coreIoExec_jal 1 0x0610 .x1 (-1324) 2 0x0612#32 0x00e4#32 s7 m3
    chk_c1W1MulY1 (by decide) (by decide) hld7 hnt7 hnp7 (by rw [hs7]; dsimp only; decide)
  refine hCallM.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  have hMul := feMul_exec 1 s8 m3 0x0f70#32 0x0f70#32 0x0fb0#32 0x0f90#32 0x0612#32
    g' h' hgLen hhLen ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdG3 hrdH3 (by decide)
    hld8 hnt8 hnp8 (by rw [hs8]; rfl) (by rw [hs8]; rfl) (by rw [hs8, hs7]; rfl)
    (by rw [hs8, hs7]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs8, hs7]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs8, hs7]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMul.bind fun s9 m9 ⟨hrdY1, hFr9, hld9, hnt9, hnp9, hpc9, hx2_9, _⟩ => ?_
  have hrdG9 : readWords m9 0x0fb0#32 8 = g' := by
    rw [← hrdG3]
    exact readWords_agree_frame_c1l m3 m9 0x0fb0#32 8 (by decide) fun k hk =>
      hFr9 _ (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fb0#32) (k := 4 * k) (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
          show (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f30 by decide]; omega)
        (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fb0#32) (k := 4 * k) (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega)
  have hrdB9 : readWords m9 0x0fd0#32 9 = bs := by
    rw [← hrdB3]
    exact readWords_agree_frame_c1l m3 m9 0x0fd0#32 9 (by decide) fun k hk =>
      hFr9 _ (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
          show (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f30 by decide]; omega)
        (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega)
  have hJ9 : m9.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hFr9 _ (by decide) (by decide), hJ3]
  have hCallCmds := coreIoExec_jal 1 0x0612 .x1 (-232) 2 0x0614#32 0x052a#32 s9 m9
    chk_c1W1Cmds (by decide) (by decide) hld9 hnt9 hnp9 hpc9
  refine hCallCmds.bind fun s10 m10 ⟨hs10, hm10, hld10, hnt10, hnp10⟩ => ?_
  subst m10
  have hCmds := c1_get_both_cmds_exec s10 m9 0x0f70#32 0x0614#32 bs j
    ⟨by decide, by decide, by decide⟩ hbLen
    (by rw [show (0x0f70#32 : BitVec 32) + 96#32 = 0x0fd0#32 by decide]; exact hrdB9)
    (by rw [show (0x0f70#32 : BitVec 32) + 132#32 = 0x0ff4#32 by decide]; exact hJ9)
    hjLt (by decide) hld10 hnt10 hnp10 (by rw [hs10]) (by rw [hs10]; rfl)
      (by rw [hs10]; exact hx2_9)
  refine hCmds.bind fun s11 m11 ⟨hm11, hld11, hnt11, hnp11, hpc11, hx2_11, hx14_11, hx10_11⟩ => ?_
  have hm11Eq : m11 = (m9.writeWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) cmdHi).writeWord
      ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) cmdLo := by
    rw [hm11, show (0x0f70#32 : BitVec 32) + 136#32 = 0x0ff8#32 by decide]
    dsimp only [writeWords, cmdHi, cmdLo]
    rw [show (0x0ff8#32 : BitVec 32) + 4#32 = 0x0ffc#32 by decide]
  rcases s11 with ⟨pc11,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr11, pwb11⟩
  dsimp only at hnt11 hnp11 hpc11 hx2_11 hx14_11 hx10_11
  subst tr11
  subst pwb11
  subst hpc11
  subst r2'
  subst r14'
  subst r10'
  let st11 : BioCoreState :=
    ⟨0x0614#32,
      ⟨r1', 0x0f70#32, r3', r4', r5', r6', r7', r8', r9', cmdLo, r11', r12', r13', cmdHi, r15'⟩,
     r26', r27', false, none⟩
  have hPushCmd := coreIoExec_of_slBlock 1 0x0614 2 _ st11 m11 [] dec_c1W1PushCmds
    hld11 rfl rfl rfl
      (by dsimp only [st11, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st11, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPushCmd
  refine hPushCmd.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hFr11 : ∀ addr : BitVec 32, addr.toNat < 0x0ff8 →
      m11.readWord (addr.extractLsb' 2 10) = m9.readWord (addr.extractLsb' 2 10) := fun addr ha =>
        by
    rw [hm11Eq, WordMem.readWord_writeWord_ne _ (fun heq => by
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h1; omega),
      WordMem.readWord_writeWord_ne _ (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h1; omega)]
  rw [hs]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hld, rfl, rfl, by decide, rfl⟩
  · rw [← hrdY1]
    exact readWords_agree_frame_c1l m9 m11 0x0f70#32 8 (by decide) fun k hk =>
      hFr11 _
        (by rw [bv32_add_const_c1l (by show 0x0f70 + 4 * k < 2 ^ 32; omega)]; show 0x0f70 +
          4 * k < 0x0ff8; omega)
  · rw [← hrdG9]
    exact readWords_agree_frame_c1l m9 m11 0x0fb0#32 8 (by decide) fun k hk =>
      hFr11 _
        (by rw [bv32_add_const_c1l (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)]; show 0x0fb0 +
          4 * k < 0x0ff8; omega)
  · rw [← hrdB9]
    exact readWords_agree_frame_c1l m9 m11 0x0fd0#32 9 (by decide) fun k hk =>
      hFr11 _
        (by rw [bv32_add_const_c1l (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)]; show 0x0fd0 +
          4 * k < 0x0ff8; omega)
  · rw [hFr11 0x0ff4#32 (by decide), hJ9]
  · rw [hm11Eq, WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same]
  · rw [hm11Eq, WordMem.readWord_writeWord_same]

/-- Full `CoreIoExec` specification for Core 1 W2 (`0x0618..0x0632`, `sp = 0x0f70`). -/
theorem c1_loop_w2_exec (st : BioCoreState) (im : Imem)
    (f' g' : List (BitVec 32)) (cmdHi cmdLo : BitVec 32)
    (hfLen : f'.length = 8) (hgLen : g'.length = 8)
    (hrdG : readWords im 0x0fb0#32 8 = g')
    (hrdHi : im.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdHi)
    (hrdLo : im.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) = cmdLo)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0618#32) (hx2 : st.regs.X2 = 0x0f70#32) :
    CoreIoExec (activeCoreId 1) (c1LoopW2Trace f' (feMulWords f' g') cmdHi cmdLo)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f70#32 8 = readWords im 0x0f70#32 8 ∧
        readWords m 0x0fd0#32 9 = readWords im 0x0fd0#32 9 ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) ∧
        m.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) = cmdLo ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0632#32 ∧ s.regs.X2 = 0x0f70#32 ∧ s.regs.X14 = cmdHi) := by
  have hTr : c1LoopW2Trace f' (feMulWords f' g') cmdHi cmdLo =
      [(0x0618#32, .pure)] ++
      ([(0x061a#32, .pure)] ++
       (waitEvTrace 0x04f6 true 4#32 ++
        ([(0x061c#32, .pure), (0x061e#32, .pure)] ++
         ([(0x0620#32, .pure)] ++
          (feMulFifoTrace 1 f' ++
           ([(0x0622#32, .pure), (0x0624#32, .pure),
             (0x0626#32, .fifoPush ⟨0, by decide⟩ cmdHi),
             (0x0628#32, .fifoPush ⟨0, by decide⟩ cmdLo)] ++
            ([(0x062a#32, .pure)] ++
             (fifoPush7f2xTrace 0x04be ⟨3, by decide⟩ (feMulWords f' g') ++
              [(0x062c#32, .pure), (0x062e#32, .evSet 8#24), (0x0630#32, .pure)])))))))) := by
    simp only [c1LoopW2Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hLi4 := coreIoExec_of_slBlock 1 0x0618 1 _ st im [] dec_c1W2Li4
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi4
  refine hLi4.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallW := coreIoExec_jal 1 0x061a .x1 (-292) 2 0x061c#32 0x04f6#32 s1 im
    chk_c1W2Wait (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallW.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hW := c1_wait_ev_exec s2 im 4#32 0x061c#32 (by decide) (by decide) hld2 hnt2 hnp2
    (by rw [hs2]) (by rw [hs2]; rfl)
      (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, _, _⟩ => ?_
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
    ⟨0x061c#32, ⟨r1, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hArgs := coreIoExec_of_slBlock 1 0x061c 2 _ st3 im [] dec_c1W2MulArgs
    hld3 rfl rfl rfl
      (by dsimp only [st3, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hArgs
  refine hArgs.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallM := coreIoExec_jal 1 0x0620 .x1 (-542) 2 0x0622#32 0x0402#32 s4 im
    chk_c1W2MulZ1 (by decide) (by decide) hld4 hnt4 hnp4 (by rw [hs4]; dsimp only; decide)
  refine hCallM.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hMul := feMulFifo_exec 1 s5 im 0x0f70#32 0x0f90#32 0x0fb0#32 0x0622#32 f' g' hfLen hgLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (Or.inl (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdG (by decide)
    hld5 hnt5 hnp5 (by rw [hs5]; rfl) (by rw [hs5]; rfl) (by rw [hs5, hs4]; rfl)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMul.bind fun s6 m6 ⟨hrdZ1, hFr6, hld6, hnt6, hnp6, hpc6, hx2_6, hx10_6⟩ => ?_
  have hHi6 : m6.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdHi := by
    rw [hFr6 _ (by decide) (by decide), hrdHi]
  have hLo6 : m6.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) = cmdLo := by
    rw [hFr6 _ (by decide) (by decide), hrdLo]
  rcases s6 with ⟨pc6,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx2_6 hx10_6
  subst tr6
  subst pwb6
  subst hpc6
  subst r2'
  subst r10'
  let st6 : BioCoreState :=
    ⟨0x0622#32,
      ⟨r1', 0x0f70#32, r3', r4', r5', r6', r7', r8', r9', 0x0f90#32, r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hPushC0 := coreIoExec_of_slBlock 1 0x0622 4 _ st6 m6 [] dec_c1W2PushCmdsC0
    hld6 rfl rfl rfl (by
      dsimp only [st6, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, trivial, trivial, trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hPushC0
  have h136 : (0x0f70#32 : BitVec 32) + (136 : Int64).toBitVec.setWidth 32 = 0x0ff8#32 := by decide
  have h140 : (0x0f70#32 : BitVec 32) + (140 : Int64).toBitVec.setWidth 32 = 0x0ffc#32 := by decide
  rw [h136, h140, hHi6, hLo6] at hPushC0
  refine hPushC0.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hCallPZ := coreIoExec_jal 1 0x062a .x1 (-364) 2 0x062c#32 0x04be#32 s7 m6
    chk_c1W2PushZ1 (by decide) (by decide) hld7 hnt7 hnp7 (by rw [hs7]; dsimp only; decide)
  refine hCallPZ.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  have hPushZ := c1_push_x19_7f_exec s8 m6 0x0f90#32 0x062c#32 (feMulWords f' g')
    ⟨by decide, by decide⟩ hrdZ1 (by decide) hld8 hnt8 hnp8 (by rw [hs8]) (by rw [hs8]; rfl)
    (by rw [hs8, hs7]; rfl)
  refine hPushZ.bind fun s9 m9 ⟨hm9, hld9, hnt9, hnp9, hpc9, hx2_9, _⟩ => ?_
  subst m9
  rw [hs8, hs7] at hx2_9
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_9
  rcases s9 with ⟨pc9,
    ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
    r26a, r27a, tr9, pwb9⟩
  dsimp only at hnt9 hnp9 hpc9 hx2_9
  subst tr9
  subst pwb9
  subst hpc9
  subst r2a
  let st9 : BioCoreState :=
    ⟨0x062c#32,
      ⟨r1a, 0x0f70#32, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
     r26a, r27a, false, none⟩
  have hEv3 := coreIoExec_of_slBlock 1 0x062c 3 _ st9 m6 [] dec_c1W2Ev3LwHi
    hld9 rfl rfl rfl (by
      dsimp only [st9, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, ⟨by decide, by decide⟩, trivial⟩)
  dsimp only [st9, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hEv3
  refine hEv3.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  rw [hs]
  dsimp only
  rw [h136, hHi6]
  refine ⟨?_, ?_, hFr6 _ (by decide) (by decide), hLo6, hld, rfl, rfl, by decide, rfl, rfl⟩
  · exact readWords_agree_frame_c1l im m6 0x0f70#32 8 (by decide) fun k hk =>
      hFr6 _ (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0f70#32) (k := 4 * k) (by show 0x0f70 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
          show (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f30 by decide]; omega)
        (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0f70#32) (k := 4 * k) (by show 0x0f70 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega)
  · exact readWords_agree_frame_c1l im m6 0x0fd0#32 9 (by decide) fun k hk =>
      hFr6 _ (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
          show (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f30 by decide]; omega)
        (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega)

/-- Full `CoreIoExec` specification for Core 1 W4 (`0x0634..0x064c`, `sp = 0x0f70`). -/
theorem c1_loop_w4_exec (st : BioCoreState) (im : Imem)
    (hH gH : List (BitVec 32)) (hhLen : hH.length = 8) (hgLen : gH.length = 8)
    (hrdHh : readWords im 0x0f90#32 8 = hH)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0634#32) (hx2 : st.regs.X2 = 0x0f70#32) :
    CoreIoExec (activeCoreId 1) (c1LoopW4Trace gH hH)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f70#32 8 = feMulWords gH hH ∧
        readWords m 0x0fd0#32 9 = readWords im 0x0fd0#32 9 ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) ∧
        m.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ffc#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x064c#32 ∧ s.regs.X2 = 0x0f70#32) := by
  have hTr : c1LoopW4Trace gH hH =
      [(0x0634#32, .pure)] ++
      ([(0x0636#32, .pure)] ++
       (waitEvTrace 0x04f6 true 4#32 ++
        ([(0x0638#32, .pure)] ++
         ([(0x063a#32, .pure)] ++
          (fifoPop2xTrace 0x04e2 ⟨3, by decide⟩ gH ++
           ([(0x063c#32, .pure)] ++
            ([(0x063e#32, .pure)] ++
             (fifoPush2xTrace 0x04ce ⟨3, by decide⟩ hH ++
              ([(0x0640#32, .pure), (0x0642#32, .evSet 2#24), (0x0644#32, .pure),
                (0x0646#32, .pure), (0x0648#32, .pure)] ++
               ([(0x064a#32, .pure)] ++ feMulMemTrace 1)))))))))) := by
    simp only [c1LoopW4Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hLi4 := coreIoExec_of_slBlock 1 0x0634 1 _ st im [] dec_c1W4Li4
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi4
  refine hLi4.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallW := coreIoExec_jal 1 0x0636 .x1 (-320) 2 0x0638#32 0x04f6#32 s1 im
    chk_c1W4Wait (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallW.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hW := c1_wait_ev_exec s2 im 4#32 0x0638#32 (by decide) (by decide) hld2 hnt2 hnp2
    (by rw [hs2]) (by rw [hs2]; rfl)
      (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, _, _⟩ => ?_
  subst m3
  rw [hs2, hs1] at hx2_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_3
  rw [hx2] at hx2_3
  have hAdd64 := coreIoExec_of_slBlock 1 0x0638 1 _ s3 im [] dec_c1W4Add64
    hld3 hnt3 hnp3 hpc3 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd64
  refine hAdd64.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallPop := coreIoExec_jal 1 0x063a .x1 (-344) 2 0x063c#32 0x04e2#32 s4 im
    chk_c1W4PopGh (by decide) (by decide) hld4 hnt4 hnp4
    (by rw [hs4]; dsimp only; rw [hpc3]; decide)
  refine hCallPop.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hPopGh :=
    c1_pop_x19_exec s5 im 0x0fb0#32 0x063c#32 gH hgLen ⟨by decide, by decide, by decide⟩
    (by decide) hld5 hnt5 hnp5 (by rw [hs5]) (by rw [hs5]; rfl)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_3]; decide)
  refine hPopGh.bind fun s6 m6 ⟨hm6, hld6, hnt6, hnp6, hpc6, hx2_6, _⟩ => ?_
  rw [hs5, hs4] at hx2_6
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_6
  rw [hx2_3] at hx2_6
  have hAg6 : imemAgreeOutside im m6 (0x0fb0 / 4) (0x0fb0 / 4 + 8) := by
    rw [hm6]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hgLen]; decide)
      (by rw [hgLen]; decide)
  have hrdGh6 : readWords m6 0x0fb0#32 8 = gH := by
    rw [hm6]
    have h := readWords_writeWords_same im 0x0fb0#32 gH (by decide) (by rw [hgLen]; decide)
    rwa [hgLen] at h
  have hrdHh6 : readWords m6 0x0f90#32 8 = hH := by
    rw [← hrdHh]
    exact readWords_agree_frame_c1l im m6 0x0f90#32 8 (by decide) fun k hk =>
      hAg6 _ (Or.inl (by
        have h2 :=
          bv32_add_const_c1l (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hAdd32 := coreIoExec_of_slBlock 1 0x063c 1 _ s6 m6 [] dec_c1W4Add32
    hld6 hnt6 hnp6 hpc6 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd32
  refine hAdd32.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hCallPH := coreIoExec_jal 1 0x063e .x1 (-368) 2 0x0640#32 0x04ce#32 s7 m6
    chk_c1W4PushHh (by decide) (by decide) hld7 hnt7 hnp7
    (by rw [hs7]; dsimp only; rw [hpc6]; decide)
  refine hCallPH.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  have hPushHh := c1_push_x19_exec s8 m6 0x0f90#32 0x0640#32 hH ⟨by decide, by decide⟩ hrdHh6
    (by decide) hld8 hnt8 hnp8 (by rw [hs8]) (by rw [hs8]; rfl)
    (by rw [hs8, hs7]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_6]; decide)
  refine hPushHh.bind fun s9 m9 ⟨hm9, hld9, hnt9, hnp9, hpc9, hx2_9, _⟩ => ?_
  subst m9
  rw [hs8, hs7] at hx2_9
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_9
  rw [hx2_6] at hx2_9
  rcases s9 with ⟨pc9, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr9, pwb9⟩
  dsimp only at hnt9 hnp9 hpc9 hx2_9
  subst tr9
  subst pwb9
  subst hpc9
  subst r2
  let st9 : BioCoreState :=
    ⟨0x0640#32, ⟨r1, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hEvMul := coreIoExec_of_slBlock 1 0x0640 5 _ st9 m6 [] dec_c1W4Ev1Mul
    hld9 rfl rfl rfl
      (by dsimp only [st9, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  dsimp only [st9, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEvMul
  refine hEvMul.bind fun s10 m10 ⟨hs10, hm10, hld10, hnt10, hnp10⟩ => ?_
  subst m10
  have hCallM := coreIoExec_jal 1 0x064a .x1 (-1382) 2 0x064c#32 0x00e4#32 s10 m6
    chk_c1W4MulY2 (by decide) (by decide) hld10 hnt10 hnp10 (by rw [hs10]; dsimp only; decide)
  refine hCallM.bind fun s11 m11 ⟨hs11, hm11, hld11, hnt11, hnp11⟩ => ?_
  subst m11
  have hMulY2 := feMul_exec 1 s11 m6 0x0f70#32 0x0f70#32 0x0fb0#32 0x0f90#32 0x064c#32
    gH hH hgLen hhLen ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdGh6 hrdHh6 (by decide)
    hld11 hnt11 hnp11 (by rw [hs11]; rfl) (by rw [hs11]; rfl) (by rw [hs11, hs10]; rfl)
    (by rw [hs11, hs10]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs11, hs10]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs11, hs10]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMulY2.conseq (fun _ _ h => h) fun s m ⟨hrdY2, hFr, hld, hnt', hnp', hpc', hx2', _⟩ => ?_
  refine ⟨hrdY2, ?_,
    by rw [hFr _ (by decide) (by decide), hAg6 _ (Or.inr (by decide))],
    by rw [hFr _ (by decide) (by decide), hAg6 _ (Or.inr (by decide))], hld, hnt', hnp', hpc', hx2'⟩
  exact readWords_agree_frame_c1l im m 0x0fd0#32 9 (by decide) fun k hk => by
    have h2 :=
      bv32_add_const_c1l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
    rw [hFr _ (by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
        show (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f30 by decide]; omega)
      (by simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega),
      hAg6 _ (Or.inr
        (by simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2]; omega))]

/-- Full `CoreIoExec` spec for Core 1 `.Lc1_madd_lo` tail (`0x0650..0x0668`, `sp = 0x0f70`). -/
theorem c1_madd_lo_tail_exec (st : BioCoreState) (im : Imem)
    (gL hL : List (BitVec 32)) (j : Nat)
    (hgLen : gL.length = 8) (hhLen : hL.length = 8) (hj : j ≤ 21)
    (hrdHl : readWords im 0x0f90#32 8 = hL)
    (hrdJ : im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0650#32) (hx2 : st.regs.X2 = 0x0f70#32) :
    CoreIoExec (activeCoreId 1) (c1MaddLoTailTrace gL)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f70#32 8 = feMulWords gL hL ∧
        readWords m 0x0fd0#32 9 = readWords im 0x0fd0#32 9 ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if j = 0 then 0x0668#32 else 0x05f4#32) ∧ s.regs.X2 = 0x0f70#32) := by
  have hTr : c1MaddLoTailTrace gL =
      [(0x0650#32, .pure)] ++
      ([(0x0652#32, .pure)] ++
       (waitEvTrace 0x04f6 true 4#32 ++
        ([(0x0654#32, .pure), (0x0656#32, .pure)] ++
         ([(0x0658#32, .pure)] ++
          (feMulFifoTrace 1 gL ++
           ([(0x065a#32, .pure), (0x065c#32, .evSet 2#24), (0x065e#32, .pure),
             (0x0660#32, .pure), (0x0662#32, .pure)] ++
            [(0x0664#32, .pure)])))))) := by
    simp only [c1MaddLoTailTrace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hLi4 := coreIoExec_of_slBlock 1 0x0650 1 _ st im [] dec_c1MlLi4
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi4
  refine hLi4.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallW := coreIoExec_jal 1 0x0652 .x1 (-348) 2 0x0654#32 0x04f6#32 s1 im
    chk_c1MlWait (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallW.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hW := c1_wait_ev_exec s2 im 4#32 0x0654#32 (by decide) (by decide) hld2 hnt2 hnp2
    (by rw [hs2]) (by rw [hs2]; rfl)
      (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, _, _⟩ => ?_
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
    ⟨0x0654#32, ⟨r1, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hArgs := coreIoExec_of_slBlock 1 0x0654 2 _ st3 im [] dec_c1MlMulArgs
    hld3 rfl rfl rfl
      (by dsimp only [st3, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hArgs
  refine hArgs.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallM := coreIoExec_jal 1 0x0658 .x1 (-598) 2 0x065a#32 0x0402#32 s4 im
    chk_c1MlMulY3 (by decide) (by decide) hld4 hnt4 hnp4 (by rw [hs4]; dsimp only; decide)
  refine hCallM.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hMul := feMulFifo_exec 1 s5 im 0x0f70#32 0x0f70#32 0x0f90#32 0x065a#32 gL hL hgLen hhLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (Or.inl (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdHl (by decide)
    hld5 hnt5 hnp5 (by rw [hs5]; rfl) (by rw [hs5]; rfl) (by rw [hs5, hs4]; rfl)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMul.bind fun s6 m6 ⟨hrdY3, hFr6, hld6, hnt6, hnp6, hpc6, hx2_6, _⟩ => ?_
  have hJ6 : m6.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hFr6 _ (by decide) (by decide), hrdJ]
  rcases s6 with ⟨pc6,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx2_6
  subst tr6
  subst pwb6
  subst hpc6
  subst r2'
  let st6 : BioCoreState :=
    ⟨0x065a#32,
      ⟨r1', 0x0f70#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hEvDec := coreIoExec_of_slBlock 1 0x065a 5 _ st6 m6 [] dec_c1MlEv1DecJ
    hld6 rfl rfl rfl (by
      dsimp only [st6, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, ⟨by decide, by decide⟩, trivial, ⟨by decide, by decide, by decide⟩,
        trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hEvDec
  refine hEvDec.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  have hjDec : BitVec.ofNat 32 j + (-1 : Int64).toBitVec.setWidth 32 =
      if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1) := by
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
    rw [hm1]
    cases j with
    | zero => decide
    | succ j' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
  have hs7V : s7.pc = 0x0664#32 ∧ s7.regs.X2 = 0x0f70#32 ∧
      s7.regs.X5 = (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
      m7 = m6.writeWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10)
        (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) := by
    have h132 : (0x0f70#32 : BitVec 32) + (132 : Int64).toBitVec.setWidth 32 = 0x0ff4#32 := by
      decide
    rw [hs7, hm7]
    dsimp only
    rw [h132, hJ6, hjDec]
    exact ⟨by decide, rfl, rfl, rfl⟩
  have hBgez := coreIoExec_branch 1 0x0664 3 .x5 .x0 (-112) 4 0x05f4#32 0x0668#32 s7 m7
    chk_c1MlBgez (by decide) (by decide) hld7 hnt7 hnp7 hs7V.1
  refine hBgez.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hpcFin : s.pc = if j = 0 then 0x0668#32 else 0x05f4#32 := by
    simp only [hs, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs7V.2.2.1]
    cases j with
    | zero => decide
    | succ j' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hnslt : (BitVec.ofNat 32 j').slt 0#32 = false := by
        simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        have hlt : 2 * (j' % 2 ^ 32) < 2 ^ 32 := by omega
        simp only [hlt, ↓reduceIte]
        omega
      simp [hnslt]
  have hrdY3' : readWords m7 0x0f70#32 8 = feMulWords gL hL := by
    rw [← hrdY3]
    exact readWords_agree_frame_c1l m6 m7 0x0f70#32 8 (by decide) fun k hk => by
      rw [hs7V.2.2.2, WordMem.readWord_writeWord_ne m6 (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        have h2 :=
          bv32_add_const_c1l (a := 0x0f70#32) (k := 4 * k) (by show 0x0f70 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega)]
  have hrdB7 : readWords m7 0x0fd0#32 9 = readWords im 0x0fd0#32 9 :=
    readWords_agree_frame_c1l im m7 0x0fd0#32 9 (by decide) fun k hk => by
      have h2 :=
        bv32_add_const_c1l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
      rw [hs7V.2.2.2, WordMem.readWord_writeWord_ne m6 (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega),
        hFr6 _ (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
            show (0x0f70#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f30 by decide]; omega)
          (by simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            h2]; omega)]
  exact ⟨hrdY3', hrdB7, by rw [hs7V.2.2.2, WordMem.readWord_writeWord_same], hld, hnt', hnp',
    hpcFin, by rw [hs]; exact hs7V.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
