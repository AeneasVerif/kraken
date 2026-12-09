import P384.MontSysV
import P384.MontEpilogue
import P384.MontRed
import P384.MontMulAccNohw
import P384.SepAc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon

namespace P384.FieldMulMontNohw

private def mulRow0StepProg (off_a : Int64) (t_lo t_hi : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.mul (.mem ⟨some (.reg .rsi), none, .int64 off_a⟩))),
  .instr (.regular .W64 .W64 (.add (.reg (.low t_lo .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low t_hi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))
]

private abbrev row0Prog : Program := AsmB.mul_montq.tail.take 30

private theorem sl_r0_1 : (row0Prog.drop 4).take 5 = mulRow0StepProg 8 .r8 .r9 := rfl
private theorem sl_r0_2 : (row0Prog.drop 9).take 5 = mulRow0StepProg 16 .r9 .r10 := rfl
private theorem sl_r0_3 : (row0Prog.drop 14).take 5 = mulRow0StepProg 24 .r10 .r11 := rfl
private theorem sl_r0_4 : (row0Prog.drop 19).take 5 = mulRow0StepProg 32 .r11 .r12 := rfl
private theorem sl_r0_5 : (row0Prog.drop 24).take 5 = mulRow0StepProg 40 .r12 .r14 := rfl

private theorem sl_len : AsmB.mul_montq.tail.length = 393 := rfl

private theorem sl_red0 : (AsmB.mul_montq.tail.drop 30).take 15 = montRedNohwProg .r15 .r8 .r9 .r10 .r13 := rfl
private theorem sl_st0 : AsmB.mul_montq.tail[45] = .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .add (.int64 8) (.int64 0)⟩) (.regOrMem (.reg (.low .r15 .W64))))) := rfl
private theorem sl_xr0 : AsmB.mul_montq.tail[46] = .instr (.regular .W64 .W64 (.xor (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r15 .W64))))) := rfl
private theorem sl_row1 : (AsmB.mul_montq.tail.drop 47).take 45 = mulAcc6NohwProg 8 .r8 .r9 .r10 .r11 .r12 .r14 .r15 := rfl
private theorem sl_red1 : (AsmB.mul_montq.tail.drop 92).take 15 = montRedNohwProg .r8 .r9 .r10 .r11 .r13 := rfl
private theorem sl_st1 : AsmB.mul_montq.tail[107] = .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .add (.int64 8) (.int64 8)⟩) (.regOrMem (.reg (.low .r8 .W64))))) := rfl
private theorem sl_xr1 : AsmB.mul_montq.tail[108] = .instr (.regular .W64 .W64 (.xor (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .r8 .W64))))) := rfl
private theorem sl_row2 : (AsmB.mul_montq.tail.drop 109).take 45 = mulAcc6NohwProg 16 .r9 .r10 .r11 .r12 .r14 .r15 .r8 := rfl
private theorem sl_red2 : (AsmB.mul_montq.tail.drop 154).take 15 = montRedNohwProg .r9 .r10 .r11 .r12 .r13 := rfl
private theorem sl_st2 : AsmB.mul_montq.tail[169] = .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .add (.int64 8) (.int64 16)⟩) (.regOrMem (.reg (.low .r9 .W64))))) := rfl
private theorem sl_xr2 : AsmB.mul_montq.tail[170] = .instr (.regular .W64 .W64 (.xor (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .r9 .W64))))) := rfl
private theorem sl_row3 : (AsmB.mul_montq.tail.drop 171).take 45 = mulAcc6NohwProg 24 .r10 .r11 .r12 .r14 .r15 .r8 .r9 := rfl
private theorem sl_red3 : (AsmB.mul_montq.tail.drop 216).take 15 = montRedNohwProg .r10 .r11 .r12 .r14 .r13 := rfl
private theorem sl_st3 : AsmB.mul_montq.tail[231] = .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .add (.int64 8) (.int64 24)⟩) (.regOrMem (.reg (.low .r10 .W64))))) := rfl
private theorem sl_xr3 : AsmB.mul_montq.tail[232] = .instr (.regular .W64 .W64 (.xor (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r10 .W64))))) := rfl
private theorem sl_row4 : (AsmB.mul_montq.tail.drop 233).take 45 = mulAcc6NohwProg 32 .r11 .r12 .r14 .r15 .r8 .r9 .r10 := rfl
private theorem sl_red4 : (AsmB.mul_montq.tail.drop 278).take 15 = montRedNohwProg .r11 .r12 .r14 .r15 .r13 := rfl
private theorem sl_st4 : AsmB.mul_montq.tail[293] = .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .add (.int64 8) (.int64 32)⟩) (.regOrMem (.reg (.low .r11 .W64))))) := rfl
private theorem sl_xr4 : AsmB.mul_montq.tail[294] = .instr (.regular .W64 .W64 (.xor (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r11 .W64))))) := rfl
private theorem sl_row5 : (AsmB.mul_montq.tail.drop 295).take 45 = mulAcc6NohwProg 40 .r12 .r14 .r15 .r8 .r9 .r10 .r11 := rfl
private theorem sl_red5 : (AsmB.mul_montq.tail.drop 340).take 15 = montRedNohwProg .r12 .r14 .r15 .r8 .r13 := rfl
private theorem sl_st5 : AsmB.mul_montq.tail[355] = .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .add (.int64 8) (.int64 40)⟩) (.regOrMem (.reg (.low .r12 .W64))))) := rfl

private theorem wrap_push6 : (AsmB.mul_mont_nohw.drop 1).take 6 = push6CalleeSavedProg := rfl
private theorem wrap_rest6 : AsmB.mul_mont_nohw.drop 13 = restore6AndRetProg ".Lmulq_epilogue" := rfl

private theorem step_mul_row0_step {prog : Program} [WellFormedLayout prog] {k : Nat} {off_a : Int64} {t_lo t_hi : Reg64}
    (hk : (mulRow0StepProg off_a t_lo t_hi).IsInfixAt prog k)
    (h_lo_rax : t_lo ≠ .rax) (h_lo_rdx : t_lo ≠ .rdx)
    (h_hi_lo : t_hi ≠ t_lo)
    {s : MachineData} {ai : BitVec 64} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 .rsi + off_a.toBitVec) ai ⋆ R)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (v_lo v_hi : BitVec 64),
      regs'.get64 t_lo = v_lo →
      regs'.get64 t_hi = v_hi →
      (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ t_lo → r ≠ t_hi → regs'.get64 r = s.regs.get64 r) →
      (v_lo.toNat : ℤ) + 2 ^ 64 * (v_hi.toNat : ℤ) =
        ((s.regs.get64 t_lo).toNat : ℤ) + (ai.toNat : ℤ) * ((s.regs.get64 .rcx).toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 5)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have h_rax_rdx : Reg64.rax ≠ .rdx := by decide
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by simp [mulRow0StepProg]) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulq_rm (List.IsInfixAt.getElem?_eq hk (by simp [mulRow0StepProg]) rfl)
    (by rw [get64_set64_ne _ (by decide)]; exact hmem) ?_
  intro plo phi st1 hmul
  rw [get64_set64_self] at hmul
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (List.IsInfixAt.getElem?_eq hk (by simp [mulRow0StepProg]) rfl) ?_
  intro v_lo c1 st2 hst2 hlo
  rw [get64_set64_ne _ h_rax_rdx.symm, get64_set64_self,
      get64_set64_ne _ h_lo_rdx.symm, get64_set64_ne _ h_lo_rax.symm,
      get64_set64_ne _ h_lo_rax.symm] at hlo
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (List.IsInfixAt.getElem?_eq hk (by simp [mulRow0StepProg]) rfl) ?_
  intro v_hi e1 st3 hst3 hhi
  rw [get64_set64_ne _ h_lo_rdx, get64_set64_self, hst2] at hhi
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by simp [mulRow0StepProg]) rfl) ?_
  rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hc1 := show (if c1 then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c1 then (1 : ℤ) else 0) by
    cases c1 <;> decide
  have he1_64 := show (if e1 then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if e1 then (1 : ℤ) else 0) by
    cases e1 <;> decide
  have he1 := show (if e1 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e1 then (1 : ℤ) else 0) by
    cases e1 <;> simp
  rw [hc1] at hlo; rw [he1_64] at hhi
  have hsum : (v_lo.toNat : ℤ) + 2 ^ 64 * (v_hi.toNat : ℤ) +
      (if false then (2 ^ 128 : ℤ) else 0) + (if e1 then (2 ^ 128 : ℤ) else 0) =
      (ai.toNat : ℤ) * ((s.regs.get64 .rcx).toNat : ℤ) +
        ((0#64).toNat : ℤ) + ((s.regs.get64 t_lo).toNat : ℤ) := by
    rw [he1]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero]
    linear_combination hlo + hmul + 2 ^ 64 * hhi
  have hclean := mul1_acc2_no_overflow hsum
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at hclean
  refine hcont _ st3 v_lo v_hi
    (by rw [get64_set64_ne _ h_hi_lo, get64_set64_ne _ h_lo_rdx.symm, get64_set64_self])
    (by rw [get64_set64_self])
    (by intro r h0 h1 h2 h3
        rw [get64_set64_ne _ h3.symm, get64_set64_ne _ h1.symm, get64_set64_ne _ h2.symm,
            get64_set64_ne _ h1.symm, get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm])
    (by linear_combination hclean)

private theorem step_mul_montq_row0 {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : row0Prog.IsInfixAt prog k)
    {s : MachineData} {a : Limbs6} {b0 : BitVec 64} {Ra : DataMem → Prop}
    {post : @Post MachineState}
    (hrcx : s.regs.rcx.toBitVec = b0)
    (ha_mem : s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (x0 y1 y2 y3 y4 y5 y6 : BitVec 64),
      regs'.get64 .r15 = x0 → regs'.get64 .r8 = y1 → regs'.get64 .r9 = y2 →
      regs'.get64 .r10 = y3 → regs'.get64 .r11 = y4 → regs'.get64 .r12 = y5 →
      regs'.get64 .r14 = y6 → regs'.get64 .r13 = 0#64 →
      regs'.get64 .rdi = s.regs.rdi.toBitVec →
      regs'.get64 .rsi = s.regs.rsi.toBitVec →
      regs'.get64 .rbp = s.regs.rbp.toBitVec →
      regs'.get64 .rsp = s.regs.rsp.toBitVec →
      (x0.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
          2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
          2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) =
        (a.toNat : ℤ) * (b0.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 30)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulq_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha_mem) ?_
  intro x0 c1 st0 hm0
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0; rw [hrcx] at hm0
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  refine step_mul_row0_step (isInfixAt_slice (m := 4) (len := 5) (by decide) sl_r0_1 hk)
    (by decide) (by decide) (by decide)
    (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha_mem) ?_
  intro r1 st1 y1 c2 hr1_8 hr1_9 hfr1 heq1
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at heq1; rw [hrcx] at heq1
  have hr1_si : r1.get64 .rsi = s.regs.rsi.toBitVec := hfr1 .rsi (by decide) (by decide) (by decide) (by decide)
  have hr1_cx : r1.get64 .rcx = b0 := by rw [hfr1 .rcx (by decide) (by decide) (by decide) (by decide)]; exact hrcx
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mul_row0_step (isInfixAt_slice (m := 9) (len := 5) (by decide) sl_r0_2 hk)
    (by decide) (by decide) (by decide)
    (by rw [hr1_si, norm_off16]; exact limbs6_p2 ha_mem) ?_
  intro r2 st2 y2 c3 hr2_9 hr2_10 hfr2 heq2
  rw [hr1_9, hr1_cx] at heq2
  have hr2_si : r2.get64 .rsi = s.regs.rsi.toBitVec := by rw [hfr2 .rsi (by decide) (by decide) (by decide) (by decide), hr1_si]
  have hr2_cx : r2.get64 .rcx = b0 := by rw [hfr2 .rcx (by decide) (by decide) (by decide) (by decide), hr1_cx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mul_row0_step (isInfixAt_slice (m := 14) (len := 5) (by decide) sl_r0_3 hk)
    (by decide) (by decide) (by decide)
    (by rw [hr2_si, norm_off24]; exact limbs6_p3 ha_mem) ?_
  intro r3 st3 y3 c4 hr3_10 hr3_11 hfr3 heq3
  rw [hr2_10, hr2_cx] at heq3
  have hr3_si : r3.get64 .rsi = s.regs.rsi.toBitVec := by rw [hfr3 .rsi (by decide) (by decide) (by decide) (by decide), hr2_si]
  have hr3_cx : r3.get64 .rcx = b0 := by rw [hfr3 .rcx (by decide) (by decide) (by decide) (by decide), hr2_cx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mul_row0_step (isInfixAt_slice (m := 19) (len := 5) (by decide) sl_r0_4 hk)
    (by decide) (by decide) (by decide)
    (by rw [hr3_si, norm_off32]; exact limbs6_p4 ha_mem) ?_
  intro r4 st4 y4 c5 hr4_11 hr4_12 hfr4 heq4
  rw [hr3_11, hr3_cx] at heq4
  have hr4_si : r4.get64 .rsi = s.regs.rsi.toBitVec := by rw [hfr4 .rsi (by decide) (by decide) (by decide) (by decide), hr3_si]
  have hr4_cx : r4.get64 .rcx = b0 := by rw [hfr4 .rcx (by decide) (by decide) (by decide) (by decide), hr3_cx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mul_row0_step (isInfixAt_slice (m := 24) (len := 5) (by decide) sl_r0_5 hk)
    (by decide) (by decide) (by decide)
    (by rw [hr4_si, norm_off40]; exact limbs6_p5 ha_mem) ?_
  intro r5 st5 y5 y6 hr5_12 hr5_14 hfr5 heq5
  rw [hr4_12, hr4_cx] at heq5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_xor_self (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro st6 _; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hcont _ st6 x0 y1 y2 y3 y4 y5 y6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [get64_set64_ne _ (by decide), hfr5 .r15 (by decide) (by decide) (by decide) (by decide),
        hfr4 .r15 (by decide) (by decide) (by decide) (by decide),
        hfr3 .r15 (by decide) (by decide) (by decide) (by decide),
        hfr2 .r15 (by decide) (by decide) (by decide) (by decide),
        hfr1 .r15 (by decide) (by decide) (by decide) (by decide)]; rfl
  · rw [get64_set64_ne _ (by decide), hfr5 .r8 (by decide) (by decide) (by decide) (by decide),
        hfr4 .r8 (by decide) (by decide) (by decide) (by decide),
        hfr3 .r8 (by decide) (by decide) (by decide) (by decide),
        hfr2 .r8 (by decide) (by decide) (by decide) (by decide), hr1_8]
  · rw [get64_set64_ne _ (by decide), hfr5 .r9 (by decide) (by decide) (by decide) (by decide),
        hfr4 .r9 (by decide) (by decide) (by decide) (by decide),
        hfr3 .r9 (by decide) (by decide) (by decide) (by decide), hr2_9]
  · rw [get64_set64_ne _ (by decide), hfr5 .r10 (by decide) (by decide) (by decide) (by decide),
        hfr4 .r10 (by decide) (by decide) (by decide) (by decide), hr3_10]
  · rw [get64_set64_ne _ (by decide), hfr5 .r11 (by decide) (by decide) (by decide) (by decide), hr4_11]
  · rw [get64_set64_ne _ (by decide), hr5_12]
  · rw [get64_set64_ne _ (by decide), hr5_14]
  · rw [get64_set64_self]
  · rw [get64_set64_ne _ (by decide), hfr5 .rdi (by decide) (by decide) (by decide) (by decide),
        hfr4 .rdi (by decide) (by decide) (by decide) (by decide),
        hfr3 .rdi (by decide) (by decide) (by decide) (by decide),
        hfr2 .rdi (by decide) (by decide) (by decide) (by decide),
        hfr1 .rdi (by decide) (by decide) (by decide) (by decide)]; rfl
  · rw [get64_set64_ne _ (by decide), hfr5 .rsi (by decide) (by decide) (by decide) (by decide), hr4_si]
  · rw [get64_set64_ne _ (by decide), hfr5 .rbp (by decide) (by decide) (by decide) (by decide),
        hfr4 .rbp (by decide) (by decide) (by decide) (by decide),
        hfr3 .rbp (by decide) (by decide) (by decide) (by decide),
        hfr2 .rbp (by decide) (by decide) (by decide) (by decide),
        hfr1 .rbp (by decide) (by decide) (by decide) (by decide)]; rfl
  · rw [get64_set64_ne _ (by decide), hfr5 .rsp (by decide) (by decide) (by decide) (by decide),
        hfr4 .rsp (by decide) (by decide) (by decide) (by decide),
        hfr3 .rsp (by decide) (by decide) (by decide) (by decide),
        hfr2 .rsp (by decide) (by decide) (by decide) (by decide),
        hfr1 .rsp (by decide) (by decide) (by decide) (by decide)]; rfl
  · dsimp only [Limbs6.toNat]; push_cast
    linear_combination hm0 + 2 ^ 64 * heq1 + 2 ^ 128 * heq2 + 2 ^ 192 * heq3 +
      2 ^ 256 * heq4 + 2 ^ 320 * heq5

private theorem step_mul_round_nohw {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx r1 r2 r3 r4 r5 r6 : Reg64} {m_off b_off : Int64}
    (hred_p : (montRedNohwProg rx r1 r2 r3 .r13).IsInfixAt prog k)
    (hst_p : prog[k + 15]? = some (.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg .rsp), none, .add (.int64 8) (.int64 m_off)⟩)
        (.regOrMem (.reg (.low rx .W64)))))))
    (hxr_p : prog[k + 16]? = some (.instr (.regular .W64 .W64
      (.xor (.reg (.low rx .W64)) (.regOrMem (.reg (.low rx .W64)))))))
    (hrow_p : (mulAcc6NohwProg b_off r1 r2 r3 r4 r5 r6 rx).IsInfixAt prog (k + 17))
    (hn_red : ([.rax, .rcx, .rdx, rx, r1, r2, r3, .r13] : List Reg64).Nodup)
    (hn_row : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, r1, r2, r3, r4, r5, r6, rx] : List Reg64).Nodup)
    (hn_all : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .rsp, .rdi, .r13,
      rx, r1, r2, r3, r4, r5, r6] : List Reg64).Nodup)
    {s : MachineData} {x y1 y2 y3 y4 y5 y6 : BitVec 64} {b_in : Bool}
    {a : Limbs6} {bj : BitVec 64} {sp a_ptr b_ptr r_ptr : BitVec 64}
    {S P R_a R_b : DataMem → Prop} {post : @Post MachineState}
    (hs_rx : s.regs.get64 rx = x) (hs_r1 : s.regs.get64 r1 = y1)
    (hs_r2 : s.regs.get64 r2 = y2) (hs_r3 : s.regs.get64 r3 = y3)
    (hs_r4 : s.regs.get64 r4 = y4) (hs_r5 : s.regs.get64 r5 = y5)
    (hs_r6 : s.regs.get64 r6 = y6) (hs_13 : s.regs.get64 .r13 = BitVec.ofNat 64 b_in.toNat)
    (hs_sp : s.regs.get64 .rsp = sp) (hs_si : s.regs.get64 .rsi = a_ptr)
    (hs_bp : s.regs.get64 .rbp = b_ptr) (hs_di : s.regs.get64 .rdi = r_ptr)
    (hmem : s.dmem =⋆ Owned 8 (sp + ((8 : Int64) + m_off).toBitVec) ⋆ S ⋆ P)
    (hp_a : ∀ m0, P m0 → m0 =⋆ Limbs6At a_ptr a ⋆ R_a)
    (hp_b : ∀ m0, P m0 → m0 =⋆ Word64At (b_ptr + b_off.toBitVec) bj ⋆ R_b)
    (hcont : ∀ (dm' : DataMem) (regs' : Reg64s) (st' : StatusFlags)
      (x' y1' y2' y3' y4' y5' y6' : BitVec 64) (d_out : Bool),
      regs'.get64 r1 = x' → regs'.get64 r2 = y1' → regs'.get64 r3 = y2' →
      regs'.get64 r4 = y3' → regs'.get64 r5 = y4' → regs'.get64 r6 = y5' →
      regs'.get64 rx = y6' → regs'.get64 .r13 = BitVec.ofNat 64 d_out.toNat →
      regs'.get64 .rsp = sp → regs'.get64 .rsi = a_ptr →
      regs'.get64 .rbp = b_ptr → regs'.get64 .rdi = r_ptr →
      (dm' =⋆ Word64At (sp + ((8 : Int64) + m_off).toBitVec) (x + (x <<< 32)) ⋆ S ⋆ P) →
      (x.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
          2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
          2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) -
          (if b_in then (2 ^ 192 : ℤ) else 0) +
          ((x + (x <<< 32)).toNat : ℤ) * (p : ℤ) +
          2 ^ 64 * ((a.toNat : ℤ) * (bj.toNat : ℤ)) =
        2 ^ 64 * ((x'.toNat : ℤ) + 2 ^ 64 * (y1'.toNat : ℤ) + 2 ^ 128 * (y2'.toNat : ℤ) +
          2 ^ 192 * (y3'.toNat : ℤ) + 2 ^ 256 * (y4'.toNat : ℤ) +
          2 ^ 320 * (y5'.toNat : ℤ) + 2 ^ 384 * (y6'.toNat : ℤ) -
          (if d_out then (2 ^ 192 : ℤ) else 0)) +
          ((x + (x <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs', status := st', dmem := dm' }, prog.toExecutable.addrOf (k + 62)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hne : ∀ {i j : Nat} (hi : i < 16) (hj : j < 16), i ≠ j →
      ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .rsp, .rdi, .r13,
        rx, r1, r2, r3, r4, r5, r6] : List Reg64)[i] ≠
      ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .rsp, .rdi, .r13,
        rx, r1, r2, r3, r4, r5, r6] : List Reg64)[j] :=
    fun hi hj hij => ne_of_nodup hn_all hi hj hij
  have hfr_sp_rx := hne (i := 6) (j := 9) (by decide) (by decide) (by decide)
  have hfr_sp_r1 := hne (i := 6) (j := 10) (by decide) (by decide) (by decide)
  have hfr_sp_r2 := hne (i := 6) (j := 11) (by decide) (by decide) (by decide)
  have hfr_sp_r3 := hne (i := 6) (j := 12) (by decide) (by decide) (by decide)
  have hfr_sp_r4 := hne (i := 6) (j := 13) (by decide) (by decide) (by decide)
  have hfr_sp_r5 := hne (i := 6) (j := 14) (by decide) (by decide) (by decide)
  have hfr_sp_r6 := hne (i := 6) (j := 15) (by decide) (by decide) (by decide)
  have hfr_si_rx := hne (i := 4) (j := 9) (by decide) (by decide) (by decide)
  have hfr_si_r1 := hne (i := 4) (j := 10) (by decide) (by decide) (by decide)
  have hfr_si_r2 := hne (i := 4) (j := 11) (by decide) (by decide) (by decide)
  have hfr_si_r3 := hne (i := 4) (j := 12) (by decide) (by decide) (by decide)
  have hfr_si_r4 := hne (i := 4) (j := 13) (by decide) (by decide) (by decide)
  have hfr_si_r5 := hne (i := 4) (j := 14) (by decide) (by decide) (by decide)
  have hfr_si_r6 := hne (i := 4) (j := 15) (by decide) (by decide) (by decide)
  have hfr_bp_rx := hne (i := 5) (j := 9) (by decide) (by decide) (by decide)
  have hfr_bp_r1 := hne (i := 5) (j := 10) (by decide) (by decide) (by decide)
  have hfr_bp_r2 := hne (i := 5) (j := 11) (by decide) (by decide) (by decide)
  have hfr_bp_r3 := hne (i := 5) (j := 12) (by decide) (by decide) (by decide)
  have hfr_bp_r4 := hne (i := 5) (j := 13) (by decide) (by decide) (by decide)
  have hfr_bp_r5 := hne (i := 5) (j := 14) (by decide) (by decide) (by decide)
  have hfr_bp_r6 := hne (i := 5) (j := 15) (by decide) (by decide) (by decide)
  have hfr_di_rx := hne (i := 7) (j := 9) (by decide) (by decide) (by decide)
  have hfr_di_r1 := hne (i := 7) (j := 10) (by decide) (by decide) (by decide)
  have hfr_di_r2 := hne (i := 7) (j := 11) (by decide) (by decide) (by decide)
  have hfr_di_r3 := hne (i := 7) (j := 12) (by decide) (by decide) (by decide)
  have hfr_di_r4 := hne (i := 7) (j := 13) (by decide) (by decide) (by decide)
  have hfr_di_r5 := hne (i := 7) (j := 14) (by decide) (by decide) (by decide)
  have hfr_di_r6 := hne (i := 7) (j := 15) (by decide) (by decide) (by decide)
  have hfr_13_rx := hne (i := 8) (j := 9) (by decide) (by decide) (by decide)
  have hfr_13_r1 := hne (i := 8) (j := 10) (by decide) (by decide) (by decide)
  have hfr_13_r2 := hne (i := 8) (j := 11) (by decide) (by decide) (by decide)
  have hfr_13_r3 := hne (i := 8) (j := 12) (by decide) (by decide) (by decide)
  have hfr_13_r4 := hne (i := 8) (j := 13) (by decide) (by decide) (by decide)
  have hfr_13_r5 := hne (i := 8) (j := 14) (by decide) (by decide) (by decide)
  have hfr_13_r6 := hne (i := 8) (j := 15) (by decide) (by decide) (by decide)
  have h4a := hne (i := 13) (j := 0) (by decide) (by decide) (by decide)
  have h4c := hne (i := 13) (j := 2) (by decide) (by decide) (by decide)
  have h4d := hne (i := 13) (j := 3) (by decide) (by decide) (by decide)
  have h4x := hne (i := 13) (j := 9) (by decide) (by decide) (by decide)
  have h41 := hne (i := 13) (j := 10) (by decide) (by decide) (by decide)
  have h42 := hne (i := 13) (j := 11) (by decide) (by decide) (by decide)
  have h43 := hne (i := 13) (j := 12) (by decide) (by decide) (by decide)
  have h5a := hne (i := 14) (j := 0) (by decide) (by decide) (by decide)
  have h5c := hne (i := 14) (j := 2) (by decide) (by decide) (by decide)
  have h5d := hne (i := 14) (j := 3) (by decide) (by decide) (by decide)
  have h5x := hne (i := 14) (j := 9) (by decide) (by decide) (by decide)
  have h51 := hne (i := 14) (j := 10) (by decide) (by decide) (by decide)
  have h52 := hne (i := 14) (j := 11) (by decide) (by decide) (by decide)
  have h53 := hne (i := 14) (j := 12) (by decide) (by decide) (by decide)
  have h6a := hne (i := 15) (j := 0) (by decide) (by decide) (by decide)
  have h6c := hne (i := 15) (j := 2) (by decide) (by decide) (by decide)
  have h6d := hne (i := 15) (j := 3) (by decide) (by decide) (by decide)
  have h6x := hne (i := 15) (j := 9) (by decide) (by decide) (by decide)
  have h61 := hne (i := 15) (j := 10) (by decide) (by decide) (by decide)
  have h62 := hne (i := 15) (j := 11) (by decide) (by decide) (by decide)
  have h63 := hne (i := 15) (j := 12) (by decide) (by decide) (by decide)
  have hrx1 := hne (i := 9) (j := 10) (by decide) (by decide) (by decide)
  have hrx2 := hne (i := 9) (j := 11) (by decide) (by decide) (by decide)
  have hrx3 := hne (i := 9) (j := 12) (by decide) (by decide) (by decide)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfr_sp_rx hfr_sp_r1 hfr_sp_r2 hfr_sp_r3 hfr_sp_r4 hfr_sp_r5 hfr_sp_r6 hfr_si_rx hfr_si_r1 hfr_si_r2 hfr_si_r3 hfr_si_r4 hfr_si_r5 hfr_si_r6 hfr_bp_rx hfr_bp_r1 hfr_bp_r2 hfr_bp_r3 hfr_bp_r4 hfr_bp_r5 hfr_bp_r6 hfr_di_rx hfr_di_r1 hfr_di_r2 hfr_di_r3 hfr_di_r4 hfr_di_r5 hfr_di_r6 hfr_13_rx hfr_13_r1 hfr_13_r2 hfr_13_r3 hfr_13_r4 hfr_13_r5 hfr_13_r6 h4a h4c h4d h4x h41 h42 h43 h5a h5c h5d h5x h51 h52 h53 h6a h6c h6d h6x h61 h62 h63 hrx1 hrx2 hrx3
  refine step_mont_red_nohw hred_p hn_red (b_in := b_in) hs_13 ?_
  intro q sq z1 z2 z3 d_out _ hq_rx hq_r1 hq_r2 hq_r3 hq_13 hfq hred
  rw [hs_rx] at hq_rx; rw [hs_rx, hs_r1, hs_r2, hs_r3] at hred
  have hq_sp : q.get64 .rsp = sp := by
    rw [hfq .rsp (by decide) (by decide) (by decide) hfr_sp_rx hfr_sp_r1 hfr_sp_r2 hfr_sp_r3 (by decide), hs_sp]
  have hq_si : q.get64 .rsi = a_ptr := by
    rw [hfq .rsi (by decide) (by decide) (by decide) hfr_si_rx hfr_si_r1 hfr_si_r2 hfr_si_r3 (by decide), hs_si]
  have hq_bp : q.get64 .rbp = b_ptr := by
    rw [hfq .rbp (by decide) (by decide) (by decide) hfr_bp_rx hfr_bp_r1 hfr_bp_r2 hfr_bp_r3 (by decide), hs_bp]
  have hq_di : q.get64 .rdi = r_ptr := by
    rw [hfq .rdi (by decide) (by decide) (by decide) hfr_di_rx hfr_di_r1 hfr_di_r2 hfr_di_r3 (by decide), hs_di]
  have hq_r4 : q.get64 r4 = y4 := by
    rw [hfq r4 h4a h4c h4d h4x h41 h42 h43 hfr_13_r4.symm, hs_r4]
  have hq_r5 : q.get64 r5 = y5 := by
    rw [hfq r5 h5a h5c h5d h5x h51 h52 h53 hfr_13_r5.symm, hs_r5]
  have hq_r6 : q.get64 r6 = y6 := by
    rw [hfq r6 h6a h6c h6d h6x h61 h62 h63 hfr_13_r6.symm, hs_r6]
  refine step_mov_mr_add_owned hst_p (R := S ⋆ P) (by rw [hq_sp]; exact sep_mp (by sep_ac) hmem) ?_
  intro dm' hdm'; rw [hq_sp, hq_rx] at hdm'
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_xor_self hxr_p ?_
  intro _ _; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hdm'_p : dm' =⋆ (Word64At (sp + ((8 : Int64) + m_off).toBitVec) (x + (x <<< 32)) ⋆ S) ⋆ P :=
    sep_mp (by sep_ac) hdm'
  refine step_mulacc6_nohw hrow_p hn_row (a := a) (bj := bj)
    (by rw [get64_set64_ne _ hfr_si_rx.symm, hq_si]; exact sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_a (sep_mp (sep_comm _ _) hdm'_p)))
    (by rw [get64_set64_ne _ hfr_bp_rx.symm, hq_bp]; exact sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_b (sep_mp (sep_comm _ _) hdm'_p))) ?_
  intro g sg x' y1' y2' y3' y4' y5' y6' hg_r1 hg_r2 hg_r3 hg_r4 hg_r5 hg_r6 hg_rx hfg hrow
  rw [get64_set64_ne _ hrx1, get64_set64_ne _ hrx2, get64_set64_ne _ hrx3,
      get64_set64_ne _ h4x.symm, get64_set64_ne _ h5x.symm, get64_set64_ne _ h6x.symm,
      hq_r1, hq_r2, hq_r3, hq_r4, hq_r5, hq_r6] at hrow
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hcont dm' g sg x' y1' y2' y3' y4' y5' y6' d_out
    hg_r1 hg_r2 hg_r3 hg_r4 hg_r5 hg_r6 hg_rx ?_ ?_ ?_ ?_ ?_ (sep_mp (by sep_ac) hdm') ?_
  · rw [hfg .r13 (by decide) (by decide) (by decide) (by decide)
        hfr_13_r1 hfr_13_r2 hfr_13_r3 hfr_13_r4 hfr_13_r5 hfr_13_r6 hfr_13_rx,
        get64_set64_ne _ hfr_13_rx.symm, hq_13]
  · rw [hfg .rsp (by decide) (by decide) (by decide) (by decide)
        hfr_sp_r1 hfr_sp_r2 hfr_sp_r3 hfr_sp_r4 hfr_sp_r5 hfr_sp_r6 hfr_sp_rx,
        get64_set64_ne _ hfr_sp_rx.symm, hq_sp]
  · rw [hfg .rsi (by decide) (by decide) (by decide) (by decide)
        hfr_si_r1 hfr_si_r2 hfr_si_r3 hfr_si_r4 hfr_si_r5 hfr_si_r6 hfr_si_rx,
        get64_set64_ne _ hfr_si_rx.symm, hq_si]
  · rw [hfg .rbp (by decide) (by decide) (by decide) (by decide)
        hfr_bp_r1 hfr_bp_r2 hfr_bp_r3 hfr_bp_r4 hfr_bp_r5 hfr_bp_r6 hfr_bp_rx,
        get64_set64_ne _ hfr_bp_rx.symm, hq_bp]
  · rw [hfg .rdi (by decide) (by decide) (by decide) (by decide)
        hfr_di_r1 hfr_di_r2 hfr_di_r3 hfr_di_r4 hfr_di_r5 hfr_di_r6 hfr_di_rx,
        get64_set64_ne _ hfr_di_rx.symm, hq_di]
  · generalize a.toNat = an at hrow ⊢
    dsimp only [Limbs6.toNat] at hrow; push_cast at hrow
    linear_combination hred - 2 ^ 64 * hrow

theorem mul_montq_body_core {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmB.mul_montq.tail.IsInfixAt prog k)
    {t : MachineData} {a b old : Limbs6} {lpoly ra : Int64}
    {P R_poly R_a R_b R_write : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hlt : a.toNat * b.toNat < p * 2 ^ 384)
    (hrcx : t.regs.rcx.toBitVec = b.l0)
    (hmem : t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ P)
    (hp_poly : ∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hp_a : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)
    (hp_b : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b)
    (hp_write : ∀ m0, P m0 → m0 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rdi = t.regs.rdi ∧
          st.data.regs.rbp = t.regs.rbp ∧
          st.data.df = t.df ∧
          st.data.zmms = t.zmms ∧
          st.data.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
            RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  have hsp16 : t.regs.rsp.toBitVec + 8#64 + 8#64 = t.regs.rsp.toBitVec + 16#64 := by bv_omega
  have hsp24 : t.regs.rsp.toBitVec + 8#64 + 16#64 = t.regs.rsp.toBitVec + 24#64 := by bv_omega
  have hsp32 : t.regs.rsp.toBitVec + 8#64 + 24#64 = t.regs.rsp.toBitVec + 32#64 := by bv_omega
  have hsp40 : t.regs.rsp.toBitVec + 8#64 + 32#64 = t.regs.rsp.toBitVec + 40#64 := by bv_omega
  have hsp48 : t.regs.rsp.toBitVec + 8#64 + 40#64 = t.regs.rsp.toBitVec + 48#64 := by bv_omega
  have hstk0 : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec + 8#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec + 16#64) ⋆ Owned 8 (t.regs.rsp.toBitVec + 24#64) ⋆
       Owned 8 (t.regs.rsp.toBitVec + 32#64) ⋆ Owned 8 (t.regs.rsp.toBitVec + 40#64) ⋆
       Owned 8 (t.regs.rsp.toBitVec + 48#64)) ⋆ P := by
    rw [owned48_eq, hsp16, hsp24, hsp32, hsp40, hsp48] at hmem
    exact sep_mp (by sep_ac) hmem

  refine step_mul_montq_row0 (isInfixAt_split_take hk) hrcx (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_a (sep_mp (sep_comm _ _) hmem))) ?_
  intro g0 s0 x0 y01 y02 y03 y04 y05 y06
    hg0_15 hg0_8 hg0_9 hg0_10 hg0_11 hg0_12 hg0_14 hg0_13 hg0_di hg0_si hg0_bp hg0_sp hrow0

  refine step_mul_round_nohw
    (isInfixAt_slice (m := 30) (len := 15) (by rw [sl_len]; omega) sl_red0 hk)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 45) (by rw [sl_len]; omega) sl_st0)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 46) (by rw [sl_len]; omega) sl_xr0)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 47) (len := 45) (by rw [sl_len]; omega) sl_row1 hk)
    (by decide) (by decide) (by decide) (b_in := false)
    hg0_15 hg0_8 hg0_9 hg0_10 hg0_11 hg0_12 hg0_14 hg0_13 hg0_sp hg0_si hg0_bp hg0_di
    (by rw [norm_add8_0]; exact hstk0) hp_a
    (fun m0 hm0 => by rw [norm_off8]; exact limbs6_p1 (hp_b m0 hm0)) ?_
  intro dm0 g1 s1 x1 y11 y12 y13 y14 y15 y16 d0
    hg1_8 hg1_9 hg1_10 hg1_11 hg1_12 hg1_14 hg1_15 hg1_13 hg1_sp hg1_si hg1_bp hg1_di hdm0 hr0
  rw [norm_add8_0] at hdm0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mul_round_nohw
    (isInfixAt_slice (m := 92) (len := 15) (by rw [sl_len]; omega) sl_red1 hk)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 107) (by rw [sl_len]; omega) sl_st1)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 108) (by rw [sl_len]; omega) sl_xr1)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 109) (len := 45) (by rw [sl_len]; omega) sl_row2 hk)
    (by decide) (by decide) (by decide) (b_in := d0)
    hg1_8 hg1_9 hg1_10 hg1_11 hg1_12 hg1_14 hg1_15 hg1_13 hg1_sp hg1_si hg1_bp hg1_di
    (S := Word64At (t.regs.rsp.toBitVec + 8#64) (x0 + (x0 <<< 32)) ⋆
          Owned 8 (t.regs.rsp.toBitVec + 24#64) ⋆ Owned 8 (t.regs.rsp.toBitVec + 32#64) ⋆
          Owned 8 (t.regs.rsp.toBitVec + 40#64) ⋆ Owned 8 (t.regs.rsp.toBitVec + 48#64))
    (by rw [norm_add8_8]; exact sep_mp (by sep_ac) hdm0) hp_a
    (fun m0 hm0 => by rw [norm_off16]; exact limbs6_p2 (hp_b m0 hm0)) ?_
  intro dm1 g2 s2 x2 y21 y22 y23 y24 y25 y26 d1
    hg2_9 hg2_10 hg2_11 hg2_12 hg2_14 hg2_15 hg2_8 hg2_13 hg2_sp hg2_si hg2_bp hg2_di hdm1 hr1
  rw [norm_add8_8] at hdm1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mul_round_nohw
    (isInfixAt_slice (m := 154) (len := 15) (by rw [sl_len]; omega) sl_red2 hk)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 169) (by rw [sl_len]; omega) sl_st2)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 170) (by rw [sl_len]; omega) sl_xr2)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 171) (len := 45) (by rw [sl_len]; omega) sl_row3 hk)
    (by decide) (by decide) (by decide) (b_in := d1)
    hg2_9 hg2_10 hg2_11 hg2_12 hg2_14 hg2_15 hg2_8 hg2_13 hg2_sp hg2_si hg2_bp hg2_di
    (S := Word64At (t.regs.rsp.toBitVec + 8#64) (x0 + (x0 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 16#64) (x1 + (x1 <<< 32)) ⋆
          Owned 8 (t.regs.rsp.toBitVec + 32#64) ⋆ Owned 8 (t.regs.rsp.toBitVec + 40#64) ⋆
          Owned 8 (t.regs.rsp.toBitVec + 48#64))
    (by rw [norm_add8_16]; exact sep_mp (by sep_ac) hdm1) hp_a
    (fun m0 hm0 => by rw [norm_off24]; exact limbs6_p3 (hp_b m0 hm0)) ?_
  intro dm2 g3 s3 x3 y31 y32 y33 y34 y35 y36 d2
    hg3_10 hg3_11 hg3_12 hg3_14 hg3_15 hg3_8 hg3_9 hg3_13 hg3_sp hg3_si hg3_bp hg3_di hdm2 hr2
  rw [norm_add8_16] at hdm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mul_round_nohw
    (isInfixAt_slice (m := 216) (len := 15) (by rw [sl_len]; omega) sl_red3 hk)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 231) (by rw [sl_len]; omega) sl_st3)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 232) (by rw [sl_len]; omega) sl_xr3)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 233) (len := 45) (by rw [sl_len]; omega) sl_row4 hk)
    (by decide) (by decide) (by decide) (b_in := d2)
    hg3_10 hg3_11 hg3_12 hg3_14 hg3_15 hg3_8 hg3_9 hg3_13 hg3_sp hg3_si hg3_bp hg3_di
    (S := Word64At (t.regs.rsp.toBitVec + 8#64) (x0 + (x0 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 16#64) (x1 + (x1 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 24#64) (x2 + (x2 <<< 32)) ⋆
          Owned 8 (t.regs.rsp.toBitVec + 40#64) ⋆ Owned 8 (t.regs.rsp.toBitVec + 48#64))
    (by rw [norm_add8_24]; exact sep_mp (by sep_ac) hdm2) hp_a
    (fun m0 hm0 => by rw [norm_off32]; exact limbs6_p4 (hp_b m0 hm0)) ?_
  intro dm3 g4 s4 x4 y41 y42 y43 y44 y45 y46 d3
    hg4_11 hg4_12 hg4_14 hg4_15 hg4_8 hg4_9 hg4_10 hg4_13 hg4_sp hg4_si hg4_bp hg4_di hdm3 hr3
  rw [norm_add8_24] at hdm3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mul_round_nohw
    (isInfixAt_slice (m := 278) (len := 15) (by rw [sl_len]; omega) sl_red4 hk)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 293) (by rw [sl_len]; omega) sl_st4)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 294) (by rw [sl_len]; omega) sl_xr4)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 295) (len := 45) (by rw [sl_len]; omega) sl_row5 hk)
    (by decide) (by decide) (by decide) (b_in := d3)
    hg4_11 hg4_12 hg4_14 hg4_15 hg4_8 hg4_9 hg4_10 hg4_13 hg4_sp hg4_si hg4_bp hg4_di
    (S := Word64At (t.regs.rsp.toBitVec + 8#64) (x0 + (x0 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 16#64) (x1 + (x1 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 24#64) (x2 + (x2 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 32#64) (x3 + (x3 <<< 32)) ⋆
          Owned 8 (t.regs.rsp.toBitVec + 48#64))
    (by rw [norm_add8_32]; exact sep_mp (by sep_ac) hdm3) hp_a
    (fun m0 hm0 => by rw [norm_off40]; exact limbs6_p5 (hp_b m0 hm0)) ?_
  intro dm4 g5 s5 x5 y51 y52 y53 y54 y55 y56 d4
    hg5_12 hg5_14 hg5_15 hg5_8 hg5_9 hg5_10 hg5_11 hg5_13 hg5_sp _ hg5_bp hg5_di hdm4 hr4
  rw [norm_add8_32] at hdm4
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mont_red_nohw (isInfixAt_slice (m := 340) (len := 15) (by rw [sl_len]; omega) sl_red5 hk)
    (by decide) (b_in := d4) hg5_13 ?_
  intro q5 sq5 z51 z52 z53 d5 hcf5 hq5_12 hq5_14 hq5_15 hq5_8 _ hfq5 hred5
  rw [hg5_12] at hq5_12; rw [hg5_12, hg5_14, hg5_15, hg5_8] at hred5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hq5_sp : q5.get64 .rsp = t.regs.rsp.toBitVec := by
    rw [hfq5 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg5_sp]
  have hq5_bp : q5.get64 .rbp = t.regs.rbp.toBitVec := by
    rw [hfq5 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg5_bp]
  have hq5_di : q5.get64 .rdi = t.regs.rdi.toBitVec := by
    rw [hfq5 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg5_di]
  have hq5_9  : q5.get64 .r9  = y54 := by
    rw [hfq5 .r9  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg5_9]
  have hq5_10 : q5.get64 .r10 = y55 := by
    rw [hfq5 .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg5_10]
  have hq5_11 : q5.get64 .r11 = y56 := by
    rw [hfq5 .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg5_11]
  refine step_mov_mr_add_owned (List.IsInfixAt.getElem?_eq hk (i := 355) (by rw [sl_len]; omega) sl_st5)
    (R := Word64At (t.regs.rsp.toBitVec + 8#64) (x0 + (x0 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 16#64) (x1 + (x1 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 24#64) (x2 + (x2 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 32#64) (x3 + (x3 <<< 32)) ⋆
          Word64At (t.regs.rsp.toBitVec + 40#64) (x4 + (x4 <<< 32)) ⋆ P)
    (by rw [hq5_sp, norm_add8_40]; exact sep_mp (by sep_ac) hdm4) ?_
  intro dm5 hdm5; rw [hq5_sp, norm_add8_40, hq5_12] at hdm5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  let mVec : Limbs6 := ⟨x0 + (x0 <<< 32), x1 + (x1 <<< 32), x2 + (x2 <<< 32),
                        x3 + (x3 <<< 32), x4 + (x4 <<< 32), x5 + (x5 <<< 32)⟩
  let uVec : Limbs6 := ⟨z51, z52, z53, y54, y55, y56⟩
  have hdm5_m : dm5 =⋆ Limbs6At (t.regs.rsp.toBitVec + 8#64) mVec ⋆ P := by
    dsimp only [Limbs6At, mVec]
    rw [hsp16, hsp24, hsp32, hsp40, hsp48]
    exact sep_mp (by sep_ac) hdm5
  have hmont : ((a.toNat * b.toNat : ℕ) : ℤ) + (mVec.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((mVec.toNat : ℤ) + (uVec.toNat : ℤ) - (if d5 then (2 ^ 192 : ℤ) else 0)) := by
    have hite192 : (if d5 then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if d5 then (1 : ℤ) else 0) := by
      cases d5 <;> simp
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hr0
    rw [hite192] at hred5 ⊢
    generalize a.toNat = an at hrow0 hr0 hr1 hr2 hr3 hr4 ⊢
    dsimp only [Limbs6.toNat, mVec, uVec]
    push_cast
    linear_combination
      -hrow0 + hr0 + 2 ^ 64 * hr1 + 2 ^ 128 * hr2 + 2 ^ 192 * hr3 + 2 ^ 256 * hr4 + 2 ^ 320 * hred5
  have hreg_u : RegLimbs q5 = uVec := by
    dsimp only [RegLimbs, uVec]
    change Limbs6.mk (q5.get64 .r14) (q5.get64 .r15) (q5.get64 .r8)
      (q5.get64 .r9) (q5.get64 .r10) (q5.get64 .r11) = _
    rw [hq5_14, hq5_15, hq5_8, hq5_9, hq5_10, hq5_11]
  have hq5_di_u64 : q5.rdi = t.regs.rdi := UInt64.eq_of_toBitVec_eq hq5_di
  have hq5_bp_u64 : q5.rbp = t.regs.rbp := UInt64.eq_of_toBitVec_eq hq5_bp
  have hepi : AsmB.mulMontEpilogue.IsInfixAt prog (k + 356) := by
    rw [← AsmB.mul_montq_epilogue_eq]
    exact isInfixAt_split_drop (m := 356) (by rw [sl_len]; omega) hk
  refine eventually_weaken _ _ _ _ ?_
    (mul_mont_epilogue_spec hepi
      (s := { regs := q5, zmms := t.zmms, status := sq5, df := t.df, dmem := dm5 })
      (T := a.toNat * b.toNat) (u := uVec) (m := mVec) (old := old) (b_in := d5)
      (lpoly := lpoly) (ra := ra)
      (R_poly := Limbs6At (t.regs.rsp.toBitVec + 8#64) mVec ⋆ R_poly)
      (R_m := P)
      (R_write := Limbs6At (t.regs.rsp.toBitVec + 8#64) mVec ⋆ R_write)
      hlpoly hlt hreg_u hcf5 hmont
      (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_poly (sep_mp (sep_comm _ _) hdm5_m)))
      (by change dm5 =⋆ Limbs6At (q5.get64 .rsp + 8#64) mVec ⋆ P; rw [hq5_sp]; exact hdm5_m)
      (by
        change dm5 =⋆ RetCell ra (q5.get64 .rsp) ⋆ Limbs6At (q5.get64 .rdi) old ⋆ _
        rw [hq5_sp, hq5_di]
        have hw := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right (fun m0 hm0 =>
          sep_mp (by sep_ac) (hp_write m0 hm0) :
            ∀ m0, P m0 → m0 =⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old) ⋆ R_write) (sep_mp (sep_comm _ _) hdm5_m))
        exact sep_mp (by sep_ac) hw))
  rintro st ⟨hpc, res, hcan, hfp, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  have hfp_m := mul_canonical_toFpMont hfp
  refine ⟨hpc, res, hcan, hfp_m.1, hfp_m.2, hrl, ?_, ?_, ?_, hdf, hzmms, ?_⟩
  · rw [hrsp]; exact congrArg (· + 8#64) hq5_sp
  · rw [hrdi, hq5_di_u64]
  · rw [hrbp, hq5_bp_u64]
  · change st.data.dmem =⋆ RetCell ra (q5.get64 .rsp) ⋆ Limbs6At (q5.get64 .rdi) res ⋆
      (Limbs6At (t.regs.rsp.toBitVec + 8#64) mVec ⋆ R_write) at hm
    rw [hq5_sp, hq5_di] at hm
    have hfold := limbs6_to_owned48 (a := t.regs.rsp.toBitVec + 8#64) (x := mVec)
      (R := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      (sep_mp (by sep_ac) hm)
    exact sep_mp (by sep_ac) hfold

theorem mul_montq_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmB.mul_montq.IsInfixAt prog k)
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "__ecp_nistz384_mul_montq" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rcx.toBitVec = b.l0 ∧
        t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rdi = t.regs.rdi ∧ st.regs.rbp = t.regs.rbp ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hrcx, hmem⟩
  refine step_label_infix (AsmB.mul_montq_head ▸ hk) ?_
  intro htail
  refine eventually_weaken _ _ _ _ ?_
    (mul_montq_body_core htail hlpoly (mul_lt_p_mul_R ha hb) hrcx (old := old) (ra := ra)
      (P := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
                 Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
                  Limbs6At t.regs.rbp.toBitVec b ⋆ R)
      (sep_mp (by sep_ac) hmem)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfp, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, sep_mp (by sep_ac) hm⟩

private theorem mul_mont_nohw_core {prog : Program} [WellFormedLayout prog] {k kc : Nat}
    (hk : AsmB.mul_mont_nohw.IsInfixAt prog k)
    (hkc : AsmB.mul_montq.IsInfixAt prog kc)
    {t : MachineData} {a b old : Limbs6} {lpoly ra : Int64}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    {P R_poly R_a R_b R_write : DataMem → Prop}
    (hlt : a.toNat * b.toNat < p * 2 ^ 384)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 112 t.regs.rsp.toBitVec ⋆ P))
    (hp_poly : ∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hp_a : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)
    (hp_b : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R_b)
    (hp_write : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t st.data ∧
          st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            (Reserve 112 t.regs.rsp.toBitVec ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  set sp := t.regs.rsp.toBitVec
  have hres_split : t.dmem =⋆ Owned 48 (sp - 48#64) ⋆
      (RetCell ra sp ⋆ Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P) := by
    rw [reserve112_eq] at hmem
    exact sep_mp (by sep_ac) hmem
  rw [show k = k + 0 from rfl]
  refine step_label (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push6_callee_saved (isInfixAt_slice (m := 1) (len := 6) (by decide) wrap_push6 hk)
    hres_split ?_
  intro m_p hm_p; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sub_ri_add (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_label (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  have hm_p_s : m_p =⋆ (Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
         t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ⋆
       RetCell ra sp ⋆ Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64)) ⋆ P :=
    sep_mp (by dsimp only [sp]; sep_ac) hm_p
  have hm_p_b : m_p =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
      (Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
         t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ⋆
       RetCell ra sp ⋆ Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ R_b) :=
    sep_mp (by sep_ac) (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_b (sep_mp (sep_comm _ _) hm_p_s)))
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (val := b.l0)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 hm_p_b) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  have hsp104 : sp - 48#64 - ((48 : Int64) + 8).toBitVec = sp - 104#64 := by rw [show ((48 : Int64) + 8).toBitVec = 56#64 from rfl]; bv_omega
  have hsp112 : sp - 104#64 - 8#64 = sp - 112#64 := by bv_omega
  have hsp_scr : sp - 112#64 + 8#64 = sp - 104#64 := by bv_omega
  have hsp_back : sp - 104#64 + (104 : Int64).toBitVec = sp := by rw [show (104 : Int64).toBitVec = 104#64 from rfl]; bv_omega
  rcases Owned.elim (n := 8) (a := sp - 112#64)
    (R := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
            t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ⋆
          RetCell ra sp ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P)
    (sep_mp (by sep_ac) hm_p_s) with ⟨bra, hlra, hbra⟩
  refine step_call_lbl (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (Kraken.label?_of_infix hkc (i := 0) (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [hsp104, hsp112]; exact hbra) hlra ?_
  dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  rw [hsp104, hsp112]
  have hm_c := storeInt_bytes hbra hlra (v := (prog.toExecutable.addrOf (k + 11 + 1)).toBitVec)
  generalize Mem.storeInt m_p (sp - 112#64) 8 (prog.toExecutable.addrOf (k + 11 + 1)).toBitVec.toInt = m_c at hm_c ⊢
  refine step_label_infix (AsmB.mul_montq_head ▸ hkc) ?_
  intro hctail
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  let P' := RetCell (prog.toExecutable.addrOf (k + 11 + 1)) (sp - 112#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ P
  refine eventually_trans _ _ _ _
    (mul_montq_body_core hctail hlpoly hlt (a := a) (b := b) (old := old)
      (ra := prog.toExecutable.addrOf (k + 11 + 1)) (P := P')
      (R_poly := RetCell (prog.toExecutable.addrOf (k + 11 + 1)) (sp - 112#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ R_poly)
      (R_a := RetCell (prog.toExecutable.addrOf (k + 11 + 1)) (sp - 112#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ R_a)
      (R_b := RetCell (prog.toExecutable.addrOf (k + 11 + 1)) (sp - 112#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ R_b)
      (R_write := sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ R_write)
      rfl
      (by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hsp_scr]; exact sep_mp (by dsimp only [P', sv, RetCell, Word64At]; sep_ac) hm_c)
      (fun _ h => sep_mp (by sep_ac) (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_poly (sep_mp (sep_comm (RetCell (prog.toExecutable.addrOf (k + 11 + 1)) (sp - 112#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) _) h))))
      (fun _ h => sep_mp (by sep_ac) (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_a (sep_mp (sep_comm (RetCell (prog.toExecutable.addrOf (k + 11 + 1)) (sp - 112#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) _) h))))
      (fun _ h => sep_mp (by sep_ac) (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_b (sep_mp (sep_comm (RetCell (prog.toExecutable.addrOf (k + 11 + 1)) (sp - 112#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) _) h))))
      (fun _ h => sep_mp (by sep_ac) (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_write (sep_mp (sep_comm (RetCell (prog.toExecutable.addrOf (k + 11 + 1)) (sp - 112#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) _) h))))) ?_
  rintro ⟨s_ret, pc_ret⟩ ⟨hpc, res, hcan, hfp, hfm, _, hrsp_r, _, _, hdf_r, _, hm_r⟩
  dsimp only [UInt64.toBitVec_ofBitVec] at hpc hrsp_r hdf_r hm_r
  rw [hpc, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hsp_scr] at hrsp_r hm_r
  refine step_lea_disp (List.IsInfixAt.getElem?_eq hk (i := 12) (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  have hrc_own := retcell_to_owned (ra := prog.toExecutable.addrOf (k + 11 + 1)) (a := sp - 112#64)
    (R := Owned 48 (sp - 104#64) ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ sv ⋆
          RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ R_write)
    (sep_mp (by sep_ac) hm_r)
  refine eventually_weaken _ _ _ _ ?_
    (step_restore6_and_ret (t0 := t) (ra := ra)
      (isInfixAt_split_drop (m := 13) (by decide) hk |> fun h => wrap_rest6 ▸ h)
      (R := Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      (by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hrsp_r, hsp_back])
      (hdf_r.trans hdf)
      (sep_mp (by dsimp only [sv]; sep_ac) hrc_own))
  rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  refine ⟨hpc', res, hcan, hfp, hfm, hrsp', hdf', hsaved', ?_⟩
  rw [reserve112_eq]
  exact sep_mp (by sep_ac) hm'

theorem ecp_nistz384_mul_mont_nohw_spec {prog : Program} [WellFormedLayout prog] {k kc : Nat}
    (hk : AsmB.mul_mont_nohw.IsInfixAt prog k)
    (hkc : AsmB.mul_montq.IsInfixAt prog kc)
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "ecp_nistz384_mul_mont_nohw" ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (mul_mont_nohw_core hk hkc hlpoly (mul_lt_p_mul_R ha hb) hdf hmem
      (R_poly := Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_mul_mont_nohw_inplace_a_spec {prog : Program} [WellFormedLayout prog] {k kc : Nat}
    (hk : AsmB.mul_mont_nohw.IsInfixAt prog k)
    (hkc : AsmB.mul_montq.IsInfixAt prog kc)
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "ecp_nistz384_mul_mont_nohw" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (mul_mont_nohw_core hk hkc hlpoly (mul_lt_p_mul_R ha hb) hdf hmem (old := a)
      (R_poly := Limbs6At t.regs.rdi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (R_a := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (R_b := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => by rw [← heq]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_mul_mont_nohw_inplace_b_spec {prog : Program} [WellFormedLayout prog] {k kc : Nat}
    (hk : AsmB.mul_mont_nohw.IsInfixAt prog k)
    (hkc : AsmB.mul_montq.IsInfixAt prog kc)
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "ecp_nistz384_mul_mont_nohw" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (mul_mont_nohw_core hk hkc hlpoly (mul_lt_p_mul_R ha hb) hdf hmem (old := b)
      (R_poly := Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_a := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_b := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => by rw [← heq]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_mul_mont_nohw_inplace_ab_spec {prog : Program} [WellFormedLayout prog] {k kc : Nat}
    (hk : AsmB.mul_mont_nohw.IsInfixAt prog k)
    (hkc : AsmB.mul_montq.IsInfixAt prog kc)
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "ecp_nistz384_mul_mont_nohw" ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, h1, h2, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (mul_mont_nohw_core hk hkc hlpoly (mul_lt_p_mul_R ha ha) hdf hmem (a := a) (b := a) (old := a)
      (R_poly := Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := LpolyAt lpoly.toBitVec ⋆ R)
      (R_b := LpolyAt lpoly.toBitVec ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => by rw [← h1]; exact sep_mp (by sep_ac) h)
      (fun _ h => by rw [← h2]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

end P384.FieldMulMontNohw
