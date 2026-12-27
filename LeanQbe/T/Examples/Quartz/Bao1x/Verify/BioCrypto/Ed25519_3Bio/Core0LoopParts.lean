/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core0Stages
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 0 `.Lc0_loop` Non-AddSub Stage Blocks (`Ed25519_3Bio.Core0LoopParts`)

Zero-Kraken-TCB `CoreIoExec` verification of all non-`addsub`/non-`madd_core` blocks inside Core 0's
22-column Edwards comb loop (`ed25519_3core_c0.S`, `sp = 0x0f90`):
1. `c0_loop_w0_exec` (`0x0624..0x0630`): push `X0` (7-first) -> C2, `A = X0^2` -> `0(sp)`
2. `c0_loop_w1w2_exec` (`0x063c..0x0658`): push `H'` -> C1, `T1 = E'*H'` -> C2, pop `F'` <- C2,
   `X1 = E'*F'` -> `0(sp)`, pop `(cmd_hi, cmd_lo)` <- C1
3. `c0_loop_w4_exec` (`0x065a..0x0672`): wait `ev0`, pop `F_h` <- C2, push `E_h` -> C2, set `ev4`,
   `X2 = E_h*F_h` -> `0(sp)`
4. `c0_madd_lo_tail_exec` (`0x0676..0x068e`): wait `ev0`, `X3 = pop(F_l<-C2)*E_l` -> `0(sp)`,
   set `ev4`, decrement `j` at `96(sp)`, branch to `0x0624` (`j > 0`) or `0x068e` (`j = 0`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside)

@[expose] public section

/-! ## 1. Pure IO Traces & PC-Independence -/

/-- Exact IO trace of Core 0 W0 (`0x0624..0x0630`). -/
noncomputable def c0LoopW0Trace (x0 : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0624#32, .pure), (0x0626#32, .pure)] ++
  fifoPush7f2xTrace 0x0586 ⟨2, by decide⟩ x0 ++
  [(0x0628#32, .pure), (0x062a#32, .pure)] ++
  feSqrTrace 0 ++
  [(0x062c#32, .pure), (0x062e#32, .pure)]

/-- Exact IO trace of Core 0 W1-W2 (`0x063c..0x0658`). -/
noncomputable def c0LoopW1W2Trace (h' t1 f' : List (BitVec 32)) (cmdHi cmdLo : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(0x063c#32, .pure), (0x063e#32, .pure)] ++
  fifoPush2xTrace 0x0572 ⟨1, by decide⟩ h' ++
  [(0x0640#32, .pure), (0x0642#32, .pure), (0x0644#32, .pure)] ++
  feMulMemTrace 0 ++
  [(0x0646#32, .pure)] ++
  fifoPush2xTrace 0x0596 ⟨2, by decide⟩ t1 ++
  [(0x0648#32, .pure)] ++
  fifoPop2xTrace 0x055e ⟨0, by decide⟩ f' ++
  [(0x064a#32, .pure), (0x064c#32, .pure), (0x064e#32, .pure), (0x0650#32, .pure)] ++
  feMulMemTrace 0 ++
  [(0x0652#32, .fifoPop ⟨0, by decide⟩ cmdHi),
   (0x0654#32, .fifoPop ⟨0, by decide⟩ cmdLo),
   (0x0656#32, .pure)]

/-- Exact IO trace of Core 0 W4 (`0x065a..0x0672`). -/
noncomputable def c0LoopW4Trace (fH eH : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x065a#32, .pure), (0x065c#32, .pure)] ++
  waitEvTrace 0x05be false 1#32 ++
  [(0x065e#32, .pure), (0x0660#32, .pure)] ++
  fifoPop2xTrace 0x05aa ⟨2, by decide⟩ fH ++
  [(0x0662#32, .pure), (0x0664#32, .pure)] ++
  fifoPush2xTrace 0x0596 ⟨2, by decide⟩ eH ++
  [(0x0666#32, .pure), (0x0668#32, .evSet 16#24),
   (0x066a#32, .pure), (0x066c#32, .pure), (0x066e#32, .pure), (0x0670#32, .pure)] ++
  feMulMemTrace 0

/-- Exact IO trace of Core 0 `.Lc0_madd_lo` tail (`0x0676..0x068e`). -/
noncomputable def c0MaddLoTailTrace (fL : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0676#32, .pure), (0x0678#32, .pure)] ++
  waitEvTrace 0x05be false 1#32 ++
  [(0x067a#32, .pure), (0x067c#32, .pure), (0x067e#32, .pure)] ++
  feMulFifoTrace 0 fL ++
  [(0x0680#32, .pure), (0x0682#32, .evSet 16#24),
   (0x0684#32, .pure), (0x0686#32, .pure), (0x0688#32, .pure), (0x068a#32, .pure)]

theorem c0LoopW0Trace_pcs_indep (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length = 8) :
    (c0LoopW0Trace a).map Prod.fst = (c0LoopW0Trace b).map Prod.fst := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c0LoopW0Trace, List.map_append]
    rfl

theorem c0LoopW1W2Trace_pcs_indep (h₁ t₁ f₁ h₂ t₂ f₂ : List (BitVec 32))
    (ch₁ cl₁ ch₂ cl₂ : BitVec 32)
    (hh1 : h₁.length = 8) (ht1 : t₁.length = 8) (hf1 : f₁.length = 8)
    (hh2 : h₂.length = 8) (ht2 : t₂.length = 8) (hf2 : f₂.length = 8) :
    (c0LoopW1W2Trace h₁ t₁ f₁ ch₁ cl₁).map Prod.fst =
    (c0LoopW1W2Trace h₂ t₂ f₂ ch₂ cl₂).map Prod.fst := by
  match h₁, hh1, t₁, ht1, f₁, hf1, h₂, hh2, t₂, ht2, f₂, hf2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c0LoopW1W2Trace, List.map_append]
    rfl

theorem c0LoopW4Trace_pcs_indep (f₁ e₁ f₂ e₂ : List (BitVec 32))
    (hf1 : f₁.length = 8) (he1 : e₁.length = 8) (hf2 : f₂.length = 8) (he2 : e₂.length = 8) :
    (c0LoopW4Trace f₁ e₁).map Prod.fst = (c0LoopW4Trace f₂ e₂).map Prod.fst := by
  match f₁, hf1, e₁, he1, f₂, hf2, e₂, he2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c0LoopW4Trace, List.map_append]
    rfl

theorem c0MaddLoTailTrace_pcs_indep (f₁ f₂ : List (BitVec 32)) :
    (c0MaddLoTailTrace f₁).map Prod.fst = (c0MaddLoTailTrace f₂).map Prod.fst := by
  simp only [c0MaddLoTailTrace, List.map_append, feMulFifoTrace_pcs_indep 0 f₁ f₂]

end

private theorem bv32_add_const_c0l {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem readWords_agree_frame_c0l (im m : Imem) (base : BitVec 32) (n : Nat)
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

private theorem dec_c0W0Mv :
    decodeSLBlock 0 0x0624 1 = some [(0x0624, .bin .add .x10 .x0 .x2, 2)] := by decide +kernel
private theorem chk_c0W0PushX : checkJalAt 0 0x0626 .x1 (-160) 2 = true := by decide +kernel
private theorem dec_c0W0MvA1 :
    decodeSLBlock 0 0x0628 1 = some [(0x0628, .bin .add .x11 .x0 .x2, 2)] := by decide +kernel
private theorem chk_c0W0Sqr : checkJalAt 0 0x062a .x1 (-1280) 2 = true := by decide +kernel
private theorem dec_c0W0Post :
    decodeSLBlock 0 0x062c 2 = some
      [(0x062c, .imm .addi .x10 .x2 32, 2), (0x062e, .bin .add .x11 .x0 .x2, 2)] := by
        decide +kernel

private theorem dec_c0W1Add32 :
    decodeSLBlock 0 0x063c 1 = some [(0x063c, .imm .addi .x10 .x2 32, 2)] := by decide +kernel
private theorem chk_c0W1PushH : checkJalAt 0 0x063e .x1 (-204) 2 = true := by decide +kernel
private theorem dec_c0W1MulArgs :
    decodeSLBlock 0 0x0640 2 = some
      [(0x0640, .imm .addi .x11 .x2 64, 2), (0x0642, .bin .add .x12 .x0 .x10, 2)] := by
        decide +kernel
private theorem chk_c0W1MulT1 : checkJalAt 0 0x0644 .x1 (-1304) 2 = true := by decide +kernel
private theorem chk_c0W1PushT1 : checkJalAt 0 0x0646 .x1 (-176) 2 = true := by decide +kernel
private theorem chk_c0W2PopF' : checkJalAt 0 0x0648 .x1 (-234) 2 = true := by decide +kernel
private theorem dec_c0W2MulArgs :
    decodeSLBlock 0 0x064a 3 = some
      [(0x064a, .bin .add .x12 .x0 .x10, 2), (0x064c, .bin .add .x10 .x0 .x2, 2),
       (0x064e, .imm .addi .x11 .x2 64, 2)] := by decide +kernel
private theorem chk_c0W2MulX1 : checkJalAt 0 0x0650 .x1 (-1316) 2 = true := by decide +kernel
private theorem dec_c0W2PopCmds :
    decodeSLBlock 0 0x0652 3 = some
      [(0x0652, .fifoPop .x14 ⟨0, by decide⟩, 2), (0x0654, .fifoPop .x13 ⟨0, by decide⟩, 2),
       (0x0656, .sw .x13 .x2 100, 2)] := by decide +kernel

private theorem dec_c0W4Li1 :
    decodeSLBlock 0 0x065a 1 = some [(0x065a, .imm .addi .x10 .x0 1, 2)] := by decide +kernel
private theorem chk_c0W4Wait : checkJalAt 0 0x065c .x1 (-158) 2 = true := by decide +kernel
private theorem dec_c0W4Add64 :
    decodeSLBlock 0 0x065e 1 = some [(0x065e, .imm .addi .x10 .x2 64, 2)] := by decide +kernel
private theorem chk_c0W4PopFh : checkJalAt 0 0x0660 .x1 (-182) 2 = true := by decide +kernel
private theorem dec_c0W4Add32 :
    decodeSLBlock 0 0x0662 1 = some [(0x0662, .imm .addi .x10 .x2 32, 2)] := by decide +kernel
private theorem chk_c0W4PushEh : checkJalAt 0 0x0664 .x1 (-206) 2 = true := by decide +kernel
private theorem dec_c0W4Ev4Mul :
    decodeSLBlock 0 0x0666 5 = some
      [(0x0666, .imm .addi .x10 .x0 16, 2), (0x0668, .evSet .x10, 2),
       (0x066a, .bin .add .x10 .x0 .x2, 2), (0x066c, .imm .addi .x11 .x2 32, 2),
       (0x066e, .imm .addi .x12 .x2 64, 2)] := by decide +kernel
private theorem chk_c0W4MulX2 : checkJalAt 0 0x0670 .x1 (-1348) 2 = true := by decide +kernel

private theorem dec_c0MlLi1 :
    decodeSLBlock 0 0x0676 1 = some [(0x0676, .imm .addi .x10 .x0 1, 2)] := by decide +kernel
private theorem chk_c0MlWait : checkJalAt 0 0x0678 .x1 (-186) 2 = true := by decide +kernel
private theorem dec_c0MlMulArgs :
    decodeSLBlock 0 0x067a 2 = some
      [(0x067a, .bin .add .x10 .x0 .x2, 2), (0x067c, .imm .addi .x12 .x2 32, 2)] := by
        decide +kernel
private theorem chk_c0MlMulX3 : checkJalAt 0 0x067e .x1 (-564) 2 = true := by decide +kernel
private theorem dec_c0MlEv4DecJ :
    decodeSLBlock 0 0x0680 5 = some
      [(0x0680, .imm .addi .x10 .x0 16, 2), (0x0682, .evSet .x10, 2),
       (0x0684, .lw .x5 .x2 96, 2), (0x0686, .imm .addi .x5 .x5 (-1), 2),
       (0x0688, .sw .x5 .x2 96, 2)] := by decide +kernel
private theorem chk_c0MlBgez : checkBranchAt 0 0x068a 3 .x5 .x0 (-102) 4 = true := by decide +kernel

@[expose] public section

/-- Full `CoreIoExec` specification for Core 0 W0 (`0x0624..0x0630`, `sp = 0x0f90`). -/
theorem c0_loop_w0_exec (st : BioCoreState) (im : Imem)
    (x0 : List (BitVec 32)) (hxLen : x0.length = 8) (hrdX : readWords im 0x0f90#32 8 = x0)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0624#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 0) (c0LoopW0Trace x0)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = feMulWords x0 x0 ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0630#32 ∧ s.regs.X2 = 0x0f90#32 ∧
        s.regs.X10 = 0x0fb0#32 ∧ s.regs.X11 = 0x0f90#32) := by
  have hTr : c0LoopW0Trace x0 =
      [(0x0624#32, .pure)] ++
      ([(0x0626#32, .pure)] ++
       (fifoPush7f2xTrace 0x0586 ⟨2, by decide⟩ x0 ++
        ([(0x0628#32, .pure)] ++
         ([(0x062a#32, .pure)] ++
          (feSqrTrace 0 ++ [(0x062c#32, .pure), (0x062e#32, .pure)]))))) := by
    simp only [c0LoopW0Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hMv := coreIoExec_of_slBlock 0 0x0624 1 _ st im [] dec_c0W0Mv
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hMv
  refine hMv.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallP := coreIoExec_jal 0 0x0626 .x1 (-160) 2 0x0628#32 0x0586#32 s1 im
    chk_c0W0PushX (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallP.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPush := c0_push_x18_7f_exec s2 im 0x0f90#32 0x0628#32 x0 ⟨by decide, by decide⟩ hrdX
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2]; decide)
  refine hPush.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, hx10_3⟩ => ?_
  subst m3
  rw [hs2, hs1] at hx2_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_3
  rw [hx2] at hx2_3
  have hMvA1 := coreIoExec_of_slBlock 0 0x0628 1 _ s3 im [] dec_c0W0MvA1
    hld3 hnt3 hnp3 hpc3 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hMvA1
  refine hMvA1.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallSqr := coreIoExec_jal 0 0x062a .x1 (-1280) 2 0x062c#32 0x012a#32 s4 im
    chk_c0W0Sqr (by decide) (by decide) hld4 hnt4 hnp4
    (by rw [hs4]; dsimp only; rw [hpc3]; decide)
  refine hCallSqr.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hSqr := feSqr_exec 0 s5 im 0x0f90#32 0x0f90#32 0x0f90#32 0x062c#32 x0 hxLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (Or.inl (by decide))
    ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide)) hrdX (by decide)
    hld5 hnt5 hnp5 (by rw [hs5]; rfl) (by rw [hs5]; rfl)
    (by rw [hs5, hs4]; exact hx2_3) (by rw [hs5, hs4]; exact hx10_3)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_3]; decide)
  refine hSqr.bind fun s6 m6 ⟨hrdA, hFr6, hld6, hnt6, hnp6, hpc6, hx2_6, _⟩ => ?_
  rcases s6 with ⟨pc6, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr6, pwb6⟩
  dsimp only at hnt6 hnp6 hpc6 hx2_6
  subst tr6
  subst pwb6
  subst hpc6
  subst r2
  let st6 : BioCoreState :=
    ⟨0x062c#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPost := coreIoExec_of_slBlock 0 0x062c 2 _ st6 m6 [] dec_c0W0Post
    hld6 rfl rfl rfl
      (by dsimp only [st6, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPost
  refine hPost.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  rw [hs]
  dsimp only
  exact ⟨hrdA, hFr6 _ (by decide) (by decide), hld, rfl, rfl, by decide, rfl, by decide, by decide⟩

/-- Full `CoreIoExec` specification for Core 0 W1-W2 (`0x063c..0x0658`, `sp = 0x0f90`). -/
theorem c0_loop_w1w2_exec (st : BioCoreState) (im : Imem)
    (h' e' f' : List (BitVec 32)) (cmdHi cmdLo : BitVec 32)
    (hhLen : h'.length = 8) (heLen : e'.length = 8) (hfLen : f'.length = 8)
    (hrdH : readWords im 0x0fb0#32 8 = h') (hrdE : readWords im 0x0fd0#32 8 = e')
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x063c#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 0) (c0LoopW1W2Trace h' (feMulWords e' h') f' cmdHi cmdLo)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = feMulWords e' f' ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = cmdLo ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0658#32 ∧ s.regs.X2 = 0x0f90#32 ∧ s.regs.X14 = cmdHi) := by
  have hTr : c0LoopW1W2Trace h' (feMulWords e' h') f' cmdHi cmdLo =
      [(0x063c#32, .pure)] ++
      ([(0x063e#32, .pure)] ++
       (fifoPush2xTrace 0x0572 ⟨1, by decide⟩ h' ++
        ([(0x0640#32, .pure), (0x0642#32, .pure)] ++
         ([(0x0644#32, .pure)] ++
          (feMulMemTrace 0 ++
           ([(0x0646#32, .pure)] ++
            (fifoPush2xTrace 0x0596 ⟨2, by decide⟩ (feMulWords e' h') ++
             ([(0x0648#32, .pure)] ++
              (fifoPop2xTrace 0x055e ⟨0, by decide⟩ f' ++
               ([(0x064a#32, .pure), (0x064c#32, .pure), (0x064e#32, .pure)] ++
                ([(0x0650#32, .pure)] ++
                 (feMulMemTrace 0 ++
                  [(0x0652#32, .fifoPop ⟨0, by decide⟩ cmdHi),
                   (0x0654#32, .fifoPop ⟨0, by decide⟩ cmdLo), (0x0656#32, .pure)])))))))))))) := by
    simp only [c0LoopW1W2Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hAdd := coreIoExec_of_slBlock 0 0x063c 1 _ st im [] dec_c0W1Add32
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd
  refine hAdd.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallPH := coreIoExec_jal 0 0x063e .x1 (-204) 2 0x0640#32 0x0572#32 s1 im
    chk_c0W1PushH (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallPH.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPushH := c0_push_x17_exec s2 im 0x0fb0#32 0x0640#32 h' ⟨by decide, by decide⟩ hrdH
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2]; decide)
  refine hPushH.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, hx10_3⟩ => ?_
  subst m3
  rw [hs2, hs1] at hx2_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_3
  rw [hx2] at hx2_3
  rcases s3 with ⟨pc3, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hpc3 hx2_3 hx10_3
  subst tr3
  subst pwb3
  subst hpc3
  subst r2
  subst r10
  let st3 : BioCoreState :=
    ⟨0x0640#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, 0x0fb0#32, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hArgs1 := coreIoExec_of_slBlock 0 0x0640 2 _ st3 im [] dec_c0W1MulArgs
    hld3 rfl rfl rfl
      (by dsimp only [st3, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hArgs1
  refine hArgs1.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallM1 := coreIoExec_jal 0 0x0644 .x1 (-1304) 2 0x0646#32 0x012c#32 s4 im
    chk_c0W1MulT1 (by decide) (by decide) hld4 hnt4 hnp4 (by rw [hs4]; dsimp only; decide)
  refine hCallM1.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hMulT1 := feMul_exec 0 s5 im 0x0f90#32 0x0fb0#32 0x0fd0#32 0x0fb0#32 0x0646#32
    e' h' heLen hhLen ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdE hrdH (by decide)
    hld5 hnt5 hnp5 (by rw [hs5]; rfl) (by rw [hs5]; rfl) (by rw [hs5, hs4]; rfl)
    (by rw [hs5, hs4]; rfl)
      (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMulT1.bind fun s6 m6 ⟨hrdT1, hFr6, hld6, hnt6, hnp6, hpc6, hx2_6, hx10_6⟩ => ?_
  have hrdE6 : readWords m6 0x0fd0#32 8 = e' := by
    rw [← hrdE]
    exact readWords_agree_frame_c0l im m6 0x0fd0#32 8 (by decide) fun k hk =>
      hFr6 _ (by
        have h2 :=
          bv32_add_const_c0l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
          show (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f50 by decide]; omega)
        (by
        have h2 :=
          bv32_add_const_c0l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega)
  have hJ6 : m6.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) := hFr6 _ (by decide) (by decide)
  have hCallPT1 := coreIoExec_jal 0 0x0646 .x1 (-176) 2 0x0648#32 0x0596#32 s6 m6
    chk_c0W1PushT1 (by decide) (by decide) hld6 hnt6 hnp6 hpc6
  refine hCallPT1.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hPushT1 := c0_push_x18_exec s7 m6 0x0fb0#32 0x0648#32 (feMulWords e' h')
    ⟨by decide, by decide⟩ hrdT1 (by decide) hld7 hnt7 hnp7
    (by rw [hs7]) (by rw [hs7]; rfl) (by rw [hs7]; exact hx10_6)
  refine hPushT1.bind fun s8 m8 ⟨hm8, hld8, hnt8, hnp8, hpc8, hx2_8, hx10_8⟩ => ?_
  subst m8
  rw [hs7] at hx2_8
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_8
  rw [hx2_6] at hx2_8
  have hCallPopF := coreIoExec_jal 0 0x0648 .x1 (-234) 2 0x064a#32 0x055e#32 s8 m6
    chk_c0W2PopF' (by decide) (by decide) hld8 hnt8 hnp8 hpc8
  refine hCallPopF.bind fun s9 m9 ⟨hs9, hm9, hld9, hnt9, hnp9⟩ => ?_
  subst m9
  have hPopF := c0_pop_x16_exec s9 m6 0x0fb0#32 0x064a#32 f' hfLen ⟨by decide, by decide, by decide⟩
    (by decide) hld9 hnt9 hnp9 (by rw [hs9]) (by rw [hs9]; rfl) (by rw [hs9]; exact hx10_8)
  refine hPopF.bind fun s10 m10 ⟨hm10, hld10, hnt10, hnp10, hpc10, hx2_10, hx10_10⟩ => ?_
  rw [hs9] at hx2_10
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_10
  rw [hx2_8] at hx2_10
  have hAg10 : imemAgreeOutside m6 m10 (0x0fb0 / 4) (0x0fb0 / 4 + 8) := by
    rw [hm10]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hfLen]; decide)
      (by rw [hfLen]; decide)
  have hrdF10 : readWords m10 0x0fb0#32 8 = f' := by
    rw [hm10]
    have h := readWords_writeWords_same m6 0x0fb0#32 f' (by decide) (by rw [hfLen]; decide)
    rwa [hfLen] at h
  have hrdE10 : readWords m10 0x0fd0#32 8 = e' := by
    rw [← hrdE6]
    exact readWords_agree_frame_c0l m6 m10 0x0fd0#32 8 (by decide) fun k hk =>
      hAg10 _ (Or.inr (by
        have h2 :=
          bv32_add_const_c0l (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hJ10 : m10.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hAg10 _ (Or.inr (by decide)), hJ6]
  rcases s10 with ⟨pc10,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr10, pwb10⟩
  dsimp only at hnt10 hnp10 hpc10 hx2_10 hx10_10
  subst tr10
  subst pwb10
  subst hpc10
  subst r2'
  subst r10'
  let st10 : BioCoreState :=
    ⟨0x064a#32,
      ⟨r1', 0x0f90#32, r3', r4', r5', r6', r7', r8', r9', 0x0fb0#32, r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hArgs2 := coreIoExec_of_slBlock 0 0x064a 3 _ st10 m10 [] dec_c0W2MulArgs
    hld10 rfl rfl rfl
      (by dsimp only [st10, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st10, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hArgs2
  refine hArgs2.bind fun s11 m11 ⟨hs11, hm11, hld11, hnt11, hnp11⟩ => ?_
  subst m11
  have hCallM2 := coreIoExec_jal 0 0x0650 .x1 (-1316) 2 0x0652#32 0x012c#32 s11 m10
    chk_c0W2MulX1 (by decide) (by decide) hld11 hnt11 hnp11 (by rw [hs11]; dsimp only; decide)
  refine hCallM2.bind fun s12 m12 ⟨hs12, hm12, hld12, hnt12, hnp12⟩ => ?_
  subst m12
  have hMulX1 := feMul_exec 0 s12 m10 0x0f90#32 0x0f90#32 0x0fd0#32 0x0fb0#32 0x0652#32
    e' f' heLen hfLen ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdE10 hrdF10 (by decide)
    hld12 hnt12 hnp12 (by rw [hs12]; rfl) (by rw [hs12]; rfl) (by rw [hs12, hs11]; rfl)
    (by rw [hs12, hs11]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs12, hs11]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs12, hs11]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMulX1.bind fun s13 m13 ⟨hrdX1, hFr13, hld13, hnt13, hnp13, hpc13, hx2_13, _⟩ => ?_
  rcases s13 with ⟨pc13,
    ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
    r26a, r27a, tr13, pwb13⟩
  dsimp only at hnt13 hnp13 hpc13 hx2_13
  subst tr13
  subst pwb13
  subst hpc13
  subst r2a
  let st13 : BioCoreState :=
    ⟨0x0652#32,
      ⟨r1a, 0x0f90#32, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
     r26a, r27a, false, none⟩
  have hCmds := coreIoExec_of_slBlock 0 0x0652 3 _ st13 m13 [cmdHi, cmdLo] dec_c0W2PopCmds
    hld13 rfl rfl rfl (by
      dsimp only [st13, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set, List.tail]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ⟨by decide, by decide, by decide⟩,
        trivial⟩)
  dsimp only [st13, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail] at hCmds
  refine hCmds.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  have hmEq : m = m13.writeWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) cmdLo := by
    rw [hm, show (0x0f90#32 : BitVec 32) + (100 : Int64).toBitVec.setWidth 32 = 0x0ff4#32 by decide]
  have hrdX1' : readWords m 0x0f90#32 8 = feMulWords e' f' := by
    rw [← hrdX1]
    exact readWords_agree_frame_c0l m13 m 0x0f90#32 8 (by decide) fun k hk => by
      rw [hmEq, WordMem.readWord_writeWord_ne m13 (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        have h2 :=
          bv32_add_const_c0l (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega)]
  have hJFin : m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hmEq, WordMem.readWord_writeWord_ne m13 (by decide), hFr13 _ (by decide) (by decide), hJ10]
  rw [hs]
  dsimp only
  exact ⟨hrdX1', hJFin, by rw [hmEq, WordMem.readWord_writeWord_same], hld, rfl, rfl,
    by decide, rfl, rfl⟩

/-- Full `CoreIoExec` specification for Core 0 W4 (`0x065a..0x0672`, `sp = 0x0f90`). -/
theorem c0_loop_w4_exec (st : BioCoreState) (im : Imem)
    (eH fH : List (BitVec 32)) (heLen : eH.length = 8) (hfLen : fH.length = 8)
    (hrdEh : readWords im 0x0fb0#32 8 = eH)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x065a#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 0) (c0LoopW4Trace fH eH)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = feMulWords eH fH ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0672#32 ∧ s.regs.X2 = 0x0f90#32) := by
  have hTr : c0LoopW4Trace fH eH =
      [(0x065a#32, .pure)] ++
      ([(0x065c#32, .pure)] ++
       (waitEvTrace 0x05be false 1#32 ++
        ([(0x065e#32, .pure)] ++
         ([(0x0660#32, .pure)] ++
          (fifoPop2xTrace 0x05aa ⟨2, by decide⟩ fH ++
           ([(0x0662#32, .pure)] ++
            ([(0x0664#32, .pure)] ++
             (fifoPush2xTrace 0x0596 ⟨2, by decide⟩ eH ++
              ([(0x0666#32, .pure), (0x0668#32, .evSet 16#24), (0x066a#32, .pure),
                (0x066c#32, .pure), (0x066e#32, .pure)] ++
               ([(0x0670#32, .pure)] ++ feMulMemTrace 0)))))))))) := by
    simp only [c0LoopW4Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hLi1 := coreIoExec_of_slBlock 0 0x065a 1 _ st im [] dec_c0W4Li1
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi1
  refine hLi1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallW := coreIoExec_jal 0 0x065c .x1 (-158) 2 0x065e#32 0x05be#32 s1 im
    chk_c0W4Wait (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallW.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hW := c0_wait_ev_exec s2 im 1#32 0x065e#32 (by decide) (by decide) hld2 hnt2 hnp2
    (by rw [hs2]) (by rw [hs2]; rfl)
      (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, _, _⟩ => ?_
  subst m3
  rw [hs2, hs1] at hx2_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_3
  rw [hx2] at hx2_3
  have hAdd64 := coreIoExec_of_slBlock 0 0x065e 1 _ s3 im [] dec_c0W4Add64
    hld3 hnt3 hnp3 hpc3 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd64
  refine hAdd64.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallPop := coreIoExec_jal 0 0x0660 .x1 (-182) 2 0x0662#32 0x05aa#32 s4 im
    chk_c0W4PopFh (by decide) (by decide) hld4 hnt4 hnp4
    (by rw [hs4]; dsimp only; rw [hpc3]; decide)
  refine hCallPop.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hPopFh :=
    c0_pop_x18_exec s5 im 0x0fd0#32 0x0662#32 fH hfLen ⟨by decide, by decide, by decide⟩
    (by decide) hld5 hnt5 hnp5 (by rw [hs5]) (by rw [hs5]; rfl)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_3]; decide)
  refine hPopFh.bind fun s6 m6 ⟨hm6, hld6, hnt6, hnp6, hpc6, hx2_6, _⟩ => ?_
  rw [hs5, hs4] at hx2_6
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_6
  rw [hx2_3] at hx2_6
  have hAg6 : imemAgreeOutside im m6 (0x0fd0 / 4) (0x0fd0 / 4 + 8) := by
    rw [hm6]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hfLen]; decide)
      (by rw [hfLen]; decide)
  have hrdFh6 : readWords m6 0x0fd0#32 8 = fH := by
    rw [hm6]
    have h := readWords_writeWords_same im 0x0fd0#32 fH (by decide) (by rw [hfLen]; decide)
    rwa [hfLen] at h
  have hrdEh6 : readWords m6 0x0fb0#32 8 = eH := by
    rw [← hrdEh]
    exact readWords_agree_frame_c0l im m6 0x0fb0#32 8 (by decide) fun k hk =>
      hAg6 _ (Or.inl (by
        have h2 :=
          bv32_add_const_c0l (a := 0x0fb0#32) (k := 4 * k) (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hAdd32 := coreIoExec_of_slBlock 0 0x0662 1 _ s6 m6 [] dec_c0W4Add32
    hld6 hnt6 hnp6 hpc6 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd32
  refine hAdd32.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hCallPE := coreIoExec_jal 0 0x0664 .x1 (-206) 2 0x0666#32 0x0596#32 s7 m6
    chk_c0W4PushEh (by decide) (by decide) hld7 hnt7 hnp7
    (by rw [hs7]; dsimp only; rw [hpc6]; decide)
  refine hCallPE.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  have hPushEh := c0_push_x18_exec s8 m6 0x0fb0#32 0x0666#32 eH ⟨by decide, by decide⟩ hrdEh6
    (by decide) hld8 hnt8 hnp8 (by rw [hs8]) (by rw [hs8]; rfl)
    (by rw [hs8, hs7]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_6]; decide)
  refine hPushEh.bind fun s9 m9 ⟨hm9, hld9, hnt9, hnp9, hpc9, hx2_9, _⟩ => ?_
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
    ⟨0x0666#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hEvMul := coreIoExec_of_slBlock 0 0x0666 5 _ st9 m6 [] dec_c0W4Ev4Mul
    hld9 rfl rfl rfl
      (by dsimp only [st9, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  dsimp only [st9, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEvMul
  refine hEvMul.bind fun s10 m10 ⟨hs10, hm10, hld10, hnt10, hnp10⟩ => ?_
  subst m10
  have hCallM := coreIoExec_jal 0 0x0670 .x1 (-1348) 2 0x0672#32 0x012c#32 s10 m6
    chk_c0W4MulX2 (by decide) (by decide) hld10 hnt10 hnp10 (by rw [hs10]; dsimp only; decide)
  refine hCallM.bind fun s11 m11 ⟨hs11, hm11, hld11, hnt11, hnp11⟩ => ?_
  subst m11
  have hMulX2 := feMul_exec 0 s11 m6 0x0f90#32 0x0f90#32 0x0fb0#32 0x0fd0#32 0x0672#32
    eH fH heLen hfLen ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdEh6 hrdFh6 (by decide)
    hld11 hnt11 hnp11 (by rw [hs11]; rfl) (by rw [hs11]; rfl) (by rw [hs11, hs10]; rfl)
    (by rw [hs11, hs10]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs11, hs10]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs11, hs10]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMulX2.conseq (fun _ _ h => h) fun s m ⟨hrdX2, hFr, hld, hnt', hnp', hpc', hx2', _⟩ =>
    ⟨hrdX2, by rw [hFr _ (by decide) (by decide), hAg6 _ (Or.inr (by decide))],
     by rw [hFr _ (by decide) (by decide), hAg6 _ (Or.inr (by decide))], hld, hnt', hnp', hpc',
       hx2'⟩

/-- Full `CoreIoExec` spec for Core 0 `.Lc0_madd_lo` tail (`0x0676..0x068e`, `sp = 0x0f90`). -/
theorem c0_madd_lo_tail_exec (st : BioCoreState) (im : Imem)
    (fL eL : List (BitVec 32)) (j : Nat)
    (hfLen : fL.length = 8) (heLen : eL.length = 8) (hj : j ≤ 21)
    (hrdEl : readWords im 0x0fb0#32 8 = eL)
    (hrdJ : im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hload : coreImemLoaded 0 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0676#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 0) (c0MaddLoTailTrace fL)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = feMulWords fL eL ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
        coreImemLoaded 0 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if j = 0 then 0x068e#32 else 0x0624#32) ∧ s.regs.X2 = 0x0f90#32) := by
  have hTr : c0MaddLoTailTrace fL =
      [(0x0676#32, .pure)] ++
      ([(0x0678#32, .pure)] ++
       (waitEvTrace 0x05be false 1#32 ++
        ([(0x067a#32, .pure), (0x067c#32, .pure)] ++
         ([(0x067e#32, .pure)] ++
          (feMulFifoTrace 0 fL ++
           ([(0x0680#32, .pure), (0x0682#32, .evSet 16#24), (0x0684#32, .pure),
             (0x0686#32, .pure), (0x0688#32, .pure)] ++
            [(0x068a#32, .pure)])))))) := by
    simp only [c0MaddLoTailTrace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hLi1 := coreIoExec_of_slBlock 0 0x0676 1 _ st im [] dec_c0MlLi1
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi1
  refine hLi1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallW := coreIoExec_jal 0 0x0678 .x1 (-186) 2 0x067a#32 0x05be#32 s1 im
    chk_c0MlWait (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallW.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hW := c0_wait_ev_exec s2 im 1#32 0x067a#32 (by decide) (by decide) hld2 hnt2 hnp2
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
    ⟨0x067a#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hArgs := coreIoExec_of_slBlock 0 0x067a 2 _ st3 im [] dec_c0MlMulArgs
    hld3 rfl rfl rfl
      (by dsimp only [st3, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hArgs
  refine hArgs.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallM := coreIoExec_jal 0 0x067e .x1 (-564) 2 0x0680#32 0x044a#32 s4 im
    chk_c0MlMulX3 (by decide) (by decide) hld4 hnt4 hnp4 (by rw [hs4]; dsimp only; decide)
  refine hCallM.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hMul := feMulFifo_exec 0 s5 im 0x0f90#32 0x0f90#32 0x0fb0#32 0x0680#32 fL eL hfLen heLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (Or.inl (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdEl (by decide)
    hld5 hnt5 hnp5 (by rw [hs5]; rfl) (by rw [hs5]; rfl) (by rw [hs5, hs4]; rfl)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMul.bind fun s6 m6 ⟨hrdX3, hFr6, hld6, hnt6, hnp6, hpc6, hx2_6, _⟩ => ?_
  have hJ6 : m6.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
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
    ⟨0x0680#32,
      ⟨r1', 0x0f90#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hEvDec := coreIoExec_of_slBlock 0 0x0680 5 _ st6 m6 [] dec_c0MlEv4DecJ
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
  have hs7V : s7.pc = 0x068a#32 ∧ s7.regs.X2 = 0x0f90#32 ∧
      s7.regs.X5 = (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
      m7 = m6.writeWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10)
        (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) := by
    have h96 : (0x0f90#32 : BitVec 32) + (96 : Int64).toBitVec.setWidth 32 = 0x0ff0#32 := by decide
    rw [hs7, hm7]
    dsimp only
    rw [h96, hJ6, hjDec]
    exact ⟨by decide, rfl, rfl, rfl⟩
  have hBgez := coreIoExec_branch 0 0x068a 3 .x5 .x0 (-102) 4 0x0624#32 0x068e#32 s7 m7
    chk_c0MlBgez (by decide) (by decide) hld7 hnt7 hnp7 hs7V.1
  refine hBgez.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hpcFin : s.pc = if j = 0 then 0x068e#32 else 0x0624#32 := by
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
  have hrdX3' : readWords m7 0x0f90#32 8 = feMulWords fL eL := by
    rw [← hrdX3]
    exact readWords_agree_frame_c0l m6 m7 0x0f90#32 8 (by decide) fun k hk => by
      rw [hs7V.2.2.2, WordMem.readWord_writeWord_ne m6 (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        have h2 :=
          bv32_add_const_c0l (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega)]
  exact ⟨hrdX3', by rw [hs7V.2.2.2, WordMem.readWord_writeWord_same], hld, hnt', hnp', hpcFin,
    by rw [hs]; exact hs7V.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
