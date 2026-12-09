import P384.SqrMontNohwP1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.SqrMontADXSq (get_len no_ov1)

namespace P384.SqrMontNohw

private def dblAdcProg (off : Int64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 off⟩)))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .int64 off⟩) (.regOrMem (.reg (.low .rax .W64)))))
]

private def sqrDiagNohwProg (reg : Reg64) (off_lo off_hi : Int64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low reg .W64))))),
  .instr (.regular .W64 .W64 (.mul (.reg (.low .rax .W64)))),
  .instr (.regular .W64 .W64 (.add (.mem ⟨some (.reg .rsp), none, .int64 off_lo⟩) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.adc (.mem ⟨some (.reg .rsp), none, .int64 off_hi⟩) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rdx .W64)))))
]

private abbrev dblHeadProg (base : Int64) : Program := ((sqrNohwProg base).drop 98).take 3
private theorem dblHeadProg_len (base : Int64) : (dblHeadProg base).length = 3 := rfl
private theorem sl_dbl24 (base : Int64) : ((sqrNohwProg base).drop 101).take 3 = dblAdcProg (16 + base) := rfl
private theorem sl_dbl32 (base : Int64) : ((sqrNohwProg base).drop 104).take 3 = dblAdcProg (24 + base) := rfl
private theorem sl_dbl40 (base : Int64) : ((sqrNohwProg base).drop 107).take 3 = dblAdcProg (32 + base) := rfl
private theorem sl_dbl48 (base : Int64) : ((sqrNohwProg base).drop 110).take 3 = dblAdcProg (40 + base) := rfl
private theorem sl_dbl56 (base : Int64) : ((sqrNohwProg base).drop 113).take 3 = dblAdcProg (48 + base) := rfl
private theorem sl_dbl64 (base : Int64) : ((sqrNohwProg base).drop 116).take 3 = dblAdcProg (56 + base) := rfl
private theorem sl_dbl72 (base : Int64) : ((sqrNohwProg base).drop 119).take 3 = dblAdcProg (64 + base) := rfl
private theorem sl_dbl80 (base : Int64) : ((sqrNohwProg base).drop 122).take 3 = dblAdcProg (72 + base) := rfl
private theorem sl_dbl88 (base : Int64) : ((sqrNohwProg base).drop 125).take 3 = dblAdcProg (80 + base) := rfl
private abbrev dblTailProg (base : Int64) : Program := ((sqrNohwProg base).drop 128).take 3
private theorem dblTailProg_len (base : Int64) : (dblTailProg base).length = 3 := rfl

private abbrev diagHeadProg (base : Int64) : Program := ((sqrNohwProg base).drop 131).take 4
private theorem diagHeadProg_len (base : Int64) : (diagHeadProg base).length = 4 := rfl
private theorem sl_dg1 (base : Int64) : ((sqrNohwProg base).drop 135).take 6 = sqrDiagNohwProg .r15 (8 + base) (16 + base) := rfl
private theorem sl_dg2 (base : Int64) : ((sqrNohwProg base).drop 141).take 6 = sqrDiagNohwProg .r8 (24 + base) (32 + base) := rfl
private theorem sl_dg3 (base : Int64) : ((sqrNohwProg base).drop 147).take 6 = sqrDiagNohwProg .r9 (40 + base) (48 + base) := rfl
private theorem sl_dg4 (base : Int64) : ((sqrNohwProg base).drop 153).take 6 = sqrDiagNohwProg .r10 (56 + base) (64 + base) := rfl
private theorem sl_dg5 (base : Int64) : ((sqrNohwProg base).drop 159).take 6 = sqrDiagNohwProg .r11 (72 + base) (80 + base) := rfl

private theorem step_dblAdc {prog : Program} [WellFormedLayout prog] {k : Nat} {off : Int64}
    (hk : (dblAdcProg off).IsInfixAt prog k)
    {s : MachineData} {v : BitVec 64} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + off.toBitVec) v ⋆ R)
    (hcont : ∀ (v' : BitVec 64) (cf' : Bool) (st' : StatusFlags) (m' : DataMem),
      st'.cf = cf' →
      (v'.toNat : ℤ) + 2 ^ 64 * (if cf' then (1 : ℤ) else 0) =
        2 * (v.toNat : ℤ) + (if s.status.cf then 1 else 0) →
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + off.toBitVec) v' ⋆ R) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 .rax v', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rw [show k = k + 0 from rfl]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by simp only [dblAdcProg, List.length_cons, List.length_nil]; decide) rfl)
    (val := v) (R := R) (by dsimp only [Reg64s.get64]; exact hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by simp only [dblAdcProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro v' cf' st' hcf' hv'
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hv'
  rw [ite_pow64 cf'] at hv'
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_mr (List.IsInfixAt.getElem?_eq hk (by simp only [dblAdcProg, List.length_cons, List.length_nil]; decide) rfl)
    (old := v) (R := R) (by dsimp only [Reg64s.get64]; exact hmem) ?_
  intro m' hm'
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm'
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  exact hcont v' cf' st' m' hcf' (by linarith) hm'

private theorem step_sqrDiagNohw {prog : Program} [WellFormedLayout prog] {k : Nat} {reg : Reg64} {off_lo off_hi : Int64}
    (hk : (sqrDiagNohwProg reg off_lo off_hi).IsInfixAt prog k)
    {s : MachineData} {d_lo d_hi : BitVec 64} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + off_lo.toBitVec) d_lo ⋆
                      Word64At (s.regs.rsp.toBitVec + off_hi.toBitVec) d_hi ⋆ R)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (m' : DataMem) (w_lo w_hi c' : BitVec 64),
      regs'.get64 .rcx = c' →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → regs'.get64 r = s.regs.get64 r) →
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + off_lo.toBitVec) w_lo ⋆
             Word64At (s.regs.rsp.toBitVec + off_hi.toBitVec) w_hi ⋆ R) →
      (w_lo.toNat : ℤ) + 2 ^ 64 * (w_hi.toNat : ℤ) + 2 ^ 128 * (c'.toNat : ℤ) =
        ((s.regs.get64 .rcx).toNat : ℤ) + (d_lo.toNat : ℤ) + 2 ^ 64 * (d_hi.toNat : ℤ) +
          2 ^ 64 * (((s.regs.get64 reg).toNat : ℤ) * ((s.regs.get64 reg).toNat : ℤ)) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  set sp := s.regs.rsp.toBitVec
  let ai := s.regs.get64 reg
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by simp only [sqrDiagNohwProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulq_rr (List.IsInfixAt.getElem?_eq hk (by simp only [sqrDiagNohwProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro plo phi st1 hmul; rw [get64_set64_self] at hmul
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_mr (List.IsInfixAt.getElem?_eq hk (by simp only [sqrDiagNohwProg, List.length_cons, List.length_nil]; decide) rfl) (old := d_lo)
    (R := Word64At (sp + off_hi.toBitVec) d_hi ⋆ R)
    (by change s.dmem =⋆ Word64At (sp + off_lo.toBitVec) d_lo ⋆ _; exact sep_mp (by sep_ac) hmem) ?_
  intro w_lo c1 st2 m1 hst2 hw0 hm1
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide)] at hw0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_mr (List.IsInfixAt.getElem?_eq hk (by simp only [sqrDiagNohwProg, List.length_cons, List.length_nil]; decide) rfl) (old := d_hi)
    (R := Word64At (sp + off_lo.toBitVec) w_lo ⋆ R)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1; change m1 =⋆ Word64At (sp + off_hi.toBitVec) d_hi ⋆ _; exact sep_mp (by sep_ac) hm1) ?_
  intro w_hi c2 st3 m2 hst3 hw1 hm2
  rw [get64_set64_ne _ (by decide), get64_set64_self, hst2] at hw1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (List.IsInfixAt.getElem?_eq hk (by simp only [sqrDiagNohwProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro c' e1 st4 _ hc'
  rw [get64_set64_self, hst3] at hc'
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by simp only [sqrDiagNohwProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  have hphi_lt : phi.toNat ≤ 2 ^ 64 - 2 := by
    have hai := ai.isLt
    have hsq_lt : ai.toNat * ai.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hai) (Nat.le_sub_one_of_lt hai)
    have hmul_n : plo.toNat + 2 ^ 64 * phi.toNat = ai.toNat * ai.toNat := by exact_mod_cast hmul
    omega
  have he1_false : e1 = false := by
    cases c2 <;> cases e1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc' ⊢ <;> omega
  rw [he1_false] at hc'; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc'
  rw [ite_pow64 c1] at hw0; rw [ite_pow64 c2] at hw1
  refine hcont _ st4 m2 w_lo w_hi c'
    (by rw [get64_set64_self])
    (by intro r h0 h1 h2
        rw [get64_set64_ne _ h1.symm, get64_set64_ne _ h2.symm,
            get64_set64_ne _ h2.symm, get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm])
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2; exact sep_mp (by sep_ac) hm2)
    (by linear_combination hw0 + 2 ^ 64 * hw1 + 2 ^ 64 * hmul + 2 ^ 128 * hc')

theorem sqr_nohw_double {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Int64}
    (hk : (sqrNohwProg base).IsInfixAt prog k)
    {s : MachineData} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : BitVec 64}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆
      Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) t1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) t2 ⋆
      Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) t3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) t4 ⋆
      Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) t5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) t6 ⋆
      Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) t7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) t8 ⋆
      Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) t9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) t10 ⋆
      Owned 8 (s.regs.rsp.toBitVec + (88 + base).toBitVec) ⋆ R)
    (hcont : ∀ (d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : BitVec 64) (st' : StatusFlags) (m' : DataMem),
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) d1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) d2 ⋆
             Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) d3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) d4 ⋆
             Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) d5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) d6 ⋆
             Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) d7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) d8 ⋆
             Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) d9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) d10 ⋆
             Word64At (s.regs.rsp.toBitVec + (88 + base).toBitVec) d11 ⋆ R) →
      (d1.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) + 2 ^ 128 * (d3.toNat : ℤ) +
          2 ^ 192 * (d4.toNat : ℤ) + 2 ^ 256 * (d5.toNat : ℤ) + 2 ^ 320 * (d6.toNat : ℤ) +
          2 ^ 384 * (d7.toNat : ℤ) + 2 ^ 448 * (d8.toNat : ℤ) + 2 ^ 512 * (d9.toNat : ℤ) +
          2 ^ 576 * (d10.toNat : ℤ) + 2 ^ 640 * (d11.toNat : ℤ) =
        2 * ((t1.toNat : ℤ) + 2 ^ 64 * (t2.toNat : ℤ) + 2 ^ 128 * (t3.toNat : ℤ) +
          2 ^ 192 * (t4.toNat : ℤ) + 2 ^ 256 * (t5.toNat : ℤ) + 2 ^ 320 * (t6.toNat : ℤ) +
          2 ^ 384 * (t7.toNat : ℤ) + 2 ^ 448 * (t8.toNat : ℤ) + 2 ^ 512 * (t9.toNat : ℤ) +
          2 ^ 576 * (t10.toNat : ℤ)) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 .rax d11, status := st', dmem := m' }, prog.toExecutable.addrOf (k + 131)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 98)⟩ := by
  set sp := s.regs.rsp.toBitVec
  have hkh : (dblHeadProg base).IsInfixAt prog (k + 98) :=
    isInfixAt_slice (m := 98) (len := 3) (by rw [sqrNohwProg_len]; decide) rfl hk
  rw [show k + 98 = (k + 98) + 0 from rfl]
  refine step_mov_rm (get_len (dblHeadProg_len base) hkh (by decide) rfl) (val := t1)
    (R := Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆ Word64At (sp + (32 + base).toBitVec) t4 ⋆
          Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆ Word64At (sp + (56 + base).toBitVec) t7 ⋆
          Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_add_rr (get_len (dblHeadProg_len base) hkh (by decide) rfl) ?_
  intro d1 c1 st1 hcf1 hd1
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hd1; rw [ite_pow64 c1] at hd1
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_mr (get_len (dblHeadProg_len base) hkh (by decide) rfl) (old := t1)
    (R := Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆ Word64At (sp + (32 + base).toBitVec) t4 ⋆
          Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆ Word64At (sp + (56 + base).toBitVec) t7 ⋆
          Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hmem) ?_
  intro m1 hm1; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_dblAdc (isInfixAt_slice (m := 101) (len := 3) (by rw [sqrNohwProg_len]; decide) (sl_dbl24 base) hk) (v := t2)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆ Word64At (sp + (32 + base).toBitVec) t4 ⋆
          Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆ Word64At (sp + (56 + base).toBitVec) t7 ⋆
          Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm1) ?_
  intro d2 c2 st2 m2 hcf2 hd2 hm2; rw [hcf1] at hd2
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Nat.reduceAdd]
  refine step_dblAdc (isInfixAt_slice (m := 104) (len := 3) (by rw [sqrNohwProg_len]; decide) (sl_dbl32 base) hk) (v := t3)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (32 + base).toBitVec) t4 ⋆
          Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆ Word64At (sp + (56 + base).toBitVec) t7 ⋆
          Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm2) ?_
  intro d3 c3 st3 m3 hcf3 hd3 hm3; rw [hcf2] at hd3
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Nat.reduceAdd]
  refine step_dblAdc (isInfixAt_slice (m := 107) (len := 3) (by rw [sqrNohwProg_len]; decide) (sl_dbl40 base) hk) (v := t4)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆
          Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆ Word64At (sp + (56 + base).toBitVec) t7 ⋆
          Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm3) ?_
  intro d4 c4 st4 m4 hcf4 hd4 hm4; rw [hcf3] at hd4
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Nat.reduceAdd]
  refine step_dblAdc (isInfixAt_slice (m := 110) (len := 3) (by rw [sqrNohwProg_len]; decide) (sl_dbl48 base) hk) (v := t5)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆
          Word64At (sp + (32 + base).toBitVec) d4 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆ Word64At (sp + (56 + base).toBitVec) t7 ⋆
          Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm4) ?_
  intro d5 c5 st5 m5 hcf5 hd5 hm5; rw [hcf4] at hd5
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Nat.reduceAdd]
  refine step_dblAdc (isInfixAt_slice (m := 113) (len := 3) (by rw [sqrNohwProg_len]; decide) (sl_dbl56 base) hk) (v := t6)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆
          Word64At (sp + (32 + base).toBitVec) d4 ⋆ Word64At (sp + (40 + base).toBitVec) d5 ⋆ Word64At (sp + (56 + base).toBitVec) t7 ⋆
          Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm5) ?_
  intro d6 c6 st6 m6 hcf6 hd6 hm6; rw [hcf5] at hd6
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Nat.reduceAdd]
  refine step_dblAdc (isInfixAt_slice (m := 116) (len := 3) (by rw [sqrNohwProg_len]; decide) (sl_dbl64 base) hk) (v := t7)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆
          Word64At (sp + (32 + base).toBitVec) d4 ⋆ Word64At (sp + (40 + base).toBitVec) d5 ⋆ Word64At (sp + (48 + base).toBitVec) d6 ⋆
          Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm6) ?_
  intro d7 c7 st7 m7 hcf7 hd7 hm7; rw [hcf6] at hd7
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Nat.reduceAdd]
  refine step_dblAdc (isInfixAt_slice (m := 119) (len := 3) (by rw [sqrNohwProg_len]; decide) (sl_dbl72 base) hk) (v := t8)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆
          Word64At (sp + (32 + base).toBitVec) d4 ⋆ Word64At (sp + (40 + base).toBitVec) d5 ⋆ Word64At (sp + (48 + base).toBitVec) d6 ⋆
          Word64At (sp + (56 + base).toBitVec) d7 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm7) ?_
  intro d8 c8 st8 m8 hcf8 hd8 hm8; rw [hcf7] at hd8
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Nat.reduceAdd]
  refine step_dblAdc (isInfixAt_slice (m := 122) (len := 3) (by rw [sqrNohwProg_len]; decide) (sl_dbl80 base) hk) (v := t9)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆
          Word64At (sp + (32 + base).toBitVec) d4 ⋆ Word64At (sp + (40 + base).toBitVec) d5 ⋆ Word64At (sp + (48 + base).toBitVec) d6 ⋆
          Word64At (sp + (56 + base).toBitVec) d7 ⋆ Word64At (sp + (64 + base).toBitVec) d8 ⋆ Word64At (sp + (80 + base).toBitVec) t10 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm8) ?_
  intro d9 c9 st9 m9 hcf9 hd9 hm9; rw [hcf8] at hd9
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Nat.reduceAdd]
  refine step_dblAdc (isInfixAt_slice (m := 125) (len := 3) (by rw [sqrNohwProg_len]; decide) (sl_dbl88 base) hk) (v := t10)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆
          Word64At (sp + (32 + base).toBitVec) d4 ⋆ Word64At (sp + (40 + base).toBitVec) d5 ⋆ Word64At (sp + (48 + base).toBitVec) d6 ⋆
          Word64At (sp + (56 + base).toBitVec) d7 ⋆ Word64At (sp + (64 + base).toBitVec) d8 ⋆ Word64At (sp + (72 + base).toBitVec) d9 ⋆
          Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm9) ?_
  intro d10 c10 st10 m10 hcf10 hd10 hm10; rw [hcf9] at hd10
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Nat.reduceAdd]

  have hkt : (dblTailProg base).IsInfixAt prog (k + 128) :=
    isInfixAt_slice (m := 128) (len := 3) (by rw [sqrNohwProg_len]; decide) rfl hk
  rw [show k + 128 = (k + 128) + 0 from rfl]
  refine step_movl_ri (get_len (dblTailProg_len base) hkt (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_ri0 (get_len (dblTailProg_len base) hkt (by decide) rfl) ?_
  intro d11 c11 st11 _ hd11
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hd11
  have hz0 : ((((0 : Int64).toBitVec.truncate 32).zeroExtend 64).toNat : ℤ) = 0 := by decide
  rw [hz0, zero_add, hcf10] at hd11
  have hc11_f : c11 = false := by cases c10 <;> cases c11 <;> simp_all <;> omega
  rw [hc11_f] at hd11; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hd11
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (dblTailProg_len base) hkt (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆
          Word64At (sp + (32 + base).toBitVec) d4 ⋆ Word64At (sp + (40 + base).toBitVec) d5 ⋆ Word64At (sp + (48 + base).toBitVec) d6 ⋆
          Word64At (sp + (56 + base).toBitVec) d7 ⋆ Word64At (sp + (64 + base).toBitVec) d8 ⋆ Word64At (sp + (72 + base).toBitVec) d9 ⋆
          Word64At (sp + (80 + base).toBitVec) d10 ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hm10) ?_
  intro m11 hm11; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm11
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hcont d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 st11 m11 (sep_mp (by sep_ac) hm11) ?_
  linear_combination hd1 + 2 ^ 64 * hd2 + 2 ^ 128 * hd3 + 2 ^ 192 * hd4 + 2 ^ 256 * hd5 +
    2 ^ 320 * hd6 + 2 ^ 384 * hd7 + 2 ^ 448 * hd8 + 2 ^ 512 * hd9 + 2 ^ 576 * hd10 + 2 ^ 640 * hd11

theorem sqr_nohw_diags {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Int64}
    (hk : (sqrNohwProg base).IsInfixAt prog k)
    {s : MachineData} {a : Limbs6}
    {d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : BitVec 64}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hreg : RegLimbs s.regs = a)
    (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (0 + base).toBitVec) ⋆
      Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) d1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) d2 ⋆
      Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) d3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) d4 ⋆
      Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) d5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) d6 ⋆
      Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) d7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) d8 ⋆
      Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) d9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) d10 ⋆
      Word64At (s.regs.rsp.toBitVec + (88 + base).toBitVec) d11 ⋆ R)
    (hdbl : 2 ^ 64 * ((d1.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) + 2 ^ 128 * (d3.toNat : ℤ) +
        2 ^ 192 * (d4.toNat : ℤ) + 2 ^ 256 * (d5.toNat : ℤ) + 2 ^ 320 * (d6.toNat : ℤ) +
        2 ^ 384 * (d7.toNat : ℤ) + 2 ^ 448 * (d8.toNat : ℤ) + 2 ^ 512 * (d9.toNat : ℤ) +
        2 ^ 576 * (d10.toNat : ℤ) + 2 ^ 640 * (d11.toNat : ℤ)) +
      (a.l0.toNat : ℤ) * (a.l0.toNat : ℤ) + 2 ^ 128 * ((a.l1.toNat : ℤ) * (a.l1.toNat : ℤ)) +
      2 ^ 256 * ((a.l2.toNat : ℤ) * (a.l2.toNat : ℤ)) + 2 ^ 384 * ((a.l3.toNat : ℤ) * (a.l3.toNat : ℤ)) +
      2 ^ 512 * ((a.l4.toNat : ℤ) * (a.l4.toNat : ℤ)) + 2 ^ 640 * ((a.l5.toNat : ℤ) * (a.l5.toNat : ℤ)) =
      ((a.toNat * a.toNat : ℕ) : ℤ))
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (m' : DataMem)
        (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64),
      regs'.rsp = s.regs.rsp → regs'.rdi = s.regs.rdi → regs'.rbp = s.regs.rbp →
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + (0 + base).toBitVec) w0 ⋆ Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) w1 ⋆
             Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) w2 ⋆ Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) w3 ⋆
             Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) w4 ⋆ Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) w5 ⋆
             Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) w6 ⋆ Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) w7 ⋆
             Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) w8 ⋆ Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) w9 ⋆
             Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) w10 ⋆ Word64At (s.regs.rsp.toBitVec + (88 + base).toBitVec) w11 ⋆ R) →
      (w0.toNat : ℤ) + 2 ^ 64 * (w1.toNat : ℤ) + 2 ^ 128 * (w2.toNat : ℤ) +
          2 ^ 192 * (w3.toNat : ℤ) + 2 ^ 256 * (w4.toNat : ℤ) + 2 ^ 320 * (w5.toNat : ℤ) +
          2 ^ 384 * (w6.toNat : ℤ) + 2 ^ 448 * (w7.toNat : ℤ) + 2 ^ 512 * (w8.toNat : ℤ) +
          2 ^ 576 * (w9.toNat : ℤ) + 2 ^ 640 * (w10.toNat : ℤ) + 2 ^ 704 * (w11.toNat : ℤ) =
        ((a.toNat * a.toNat : ℕ) : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 166)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 131)⟩ := by
  have ha0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  have hkh : (diagHeadProg base).IsInfixAt prog (k + 131) :=
    isInfixAt_slice (m := 131) (len := 4) (by rw [sqrNohwProg_len]; decide) rfl hk
  rw [show k + 131 = (k + 131) + 0 from rfl]
  refine step_mov_rr (get_len (diagHeadProg_len base) hkh (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulq_rr (get_len (diagHeadProg_len base) hkh (by decide) rfl) ?_
  intro w0 c0 _ hm0; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0; rw [ha0] at hm0
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (diagHeadProg_len base) hkh (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) d1 ⋆ Word64At (sp + (16 + base).toBitVec) d2 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆
          Word64At (sp + (32 + base).toBitVec) d4 ⋆ Word64At (sp + (40 + base).toBitVec) d5 ⋆ Word64At (sp + (48 + base).toBitVec) d6 ⋆
          Word64At (sp + (56 + base).toBitVec) d7 ⋆ Word64At (sp + (64 + base).toBitVec) d8 ⋆ Word64At (sp + (72 + base).toBitVec) d9 ⋆
          Word64At (sp + (80 + base).toBitVec) d10 ⋆ Word64At (sp + (88 + base).toBitVec) d11 ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hmem) ?_
  intro m0 hm0_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_len (diagHeadProg_len base) hkh (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  refine step_sqrDiagNohw (isInfixAt_slice (m := 135) (len := 6) (by rw [sqrNohwProg_len]; decide) (sl_dg1 base) hk) (d_lo := d1) (d_hi := d2)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (24 + base).toBitVec) d3 ⋆ Word64At (sp + (32 + base).toBitVec) d4 ⋆
          Word64At (sp + (40 + base).toBitVec) d5 ⋆ Word64At (sp + (48 + base).toBitVec) d6 ⋆ Word64At (sp + (56 + base).toBitVec) d7 ⋆
          Word64At (sp + (64 + base).toBitVec) d8 ⋆ Word64At (sp + (72 + base).toBitVec) d9 ⋆ Word64At (sp + (80 + base).toBitVec) d10 ⋆
          Word64At (sp + (88 + base).toBitVec) d11 ⋆ R)
    (by exact sep_mp (by sep_ac) hm0_) ?_
  intro g1 _ m1 w1 w2 c1 hg1_cx hfg1 hm1 hdg1
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hdg1; rw [ha1] at hdg1
  have hg1_sp : g1.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (hfg1 .rsp (by decide) (by decide) (by decide))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sqrDiagNohw (isInfixAt_slice (m := 141) (len := 6) (by rw [sqrNohwProg_len]; decide) (sl_dg2 base) hk) (d_lo := d3) (d_hi := d4)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (40 + base).toBitVec) d5 ⋆ Word64At (sp + (48 + base).toBitVec) d6 ⋆ Word64At (sp + (56 + base).toBitVec) d7 ⋆
          Word64At (sp + (64 + base).toBitVec) d8 ⋆ Word64At (sp + (72 + base).toBitVec) d9 ⋆ Word64At (sp + (80 + base).toBitVec) d10 ⋆
          Word64At (sp + (88 + base).toBitVec) d11 ⋆ R)
    (by rw [hg1_sp]; exact sep_mp (by sep_ac) hm1) ?_
  intro g2 _ m2 w3 w4 c2 hg2_cx hfg2 hm2 hdg2
  rw [hg1_cx, hfg1 .r8 (by decide) (by decide) (by decide)] at hdg2; dsimp only [Reg64s.get64] at hdg2; rw [ha2] at hdg2
  have hg2_sp : g2.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by change g2.get64 .rsp = s.regs.rsp.toBitVec; rw [hfg2 .rsp (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg1_sp)
  rw [hg1_sp] at hm2; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sqrDiagNohw (isInfixAt_slice (m := 147) (len := 6) (by rw [sqrNohwProg_len]; decide) (sl_dg3 base) hk) (d_lo := d5) (d_hi := d6)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (56 + base).toBitVec) d7 ⋆
          Word64At (sp + (64 + base).toBitVec) d8 ⋆ Word64At (sp + (72 + base).toBitVec) d9 ⋆ Word64At (sp + (80 + base).toBitVec) d10 ⋆
          Word64At (sp + (88 + base).toBitVec) d11 ⋆ R)
    (by rw [hg2_sp]; exact sep_mp (by sep_ac) hm2) ?_
  intro g3 _ m3 w5 w6 c3 hg3_cx hfg3 hm3 hdg3
  rw [hg2_cx, hfg2 .r9 (by decide) (by decide) (by decide), hfg1 .r9 (by decide) (by decide) (by decide)] at hdg3
  dsimp only [Reg64s.get64] at hdg3; rw [ha3] at hdg3
  have hg3_sp : g3.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by change g3.get64 .rsp = s.regs.rsp.toBitVec; rw [hfg3 .rsp (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg2_sp)
  rw [hg2_sp] at hm3; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sqrDiagNohw (isInfixAt_slice (m := 153) (len := 6) (by rw [sqrNohwProg_len]; decide) (sl_dg4 base) hk) (d_lo := d7) (d_hi := d8)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (72 + base).toBitVec) d9 ⋆ Word64At (sp + (80 + base).toBitVec) d10 ⋆
          Word64At (sp + (88 + base).toBitVec) d11 ⋆ R)
    (by rw [hg3_sp]; exact sep_mp (by sep_ac) hm3) ?_
  intro g4 _ m4 w7 w8 c4 hg4_cx hfg4 hm4 hdg4
  rw [hg3_cx, hfg3 .r10 (by decide) (by decide) (by decide), hfg2 .r10 (by decide) (by decide) (by decide),
      hfg1 .r10 (by decide) (by decide) (by decide)] at hdg4
  dsimp only [Reg64s.get64] at hdg4; rw [ha4] at hdg4
  have hg4_sp : g4.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by change g4.get64 .rsp = s.regs.rsp.toBitVec; rw [hfg4 .rsp (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg3_sp)
  rw [hg3_sp] at hm4; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sqrDiagNohw (isInfixAt_slice (m := 159) (len := 6) (by rw [sqrNohwProg_len]; decide) (sl_dg5 base) hk) (d_lo := d9) (d_hi := d10)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆ Word64At (sp + (64 + base).toBitVec) w8 ⋆
          Word64At (sp + (88 + base).toBitVec) d11 ⋆ R)
    (by rw [hg4_sp]; exact sep_mp (by sep_ac) hm4) ?_
  intro g5 _ m5 w9 w10 c5 hg5_cx hfg5 hm5 hdg5
  rw [hg4_cx, hfg4 .r11 (by decide) (by decide) (by decide), hfg3 .r11 (by decide) (by decide) (by decide),
      hfg2 .r11 (by decide) (by decide) (by decide), hfg1 .r11 (by decide) (by decide) (by decide)] at hdg5
  dsimp only [Reg64s.get64] at hdg5; rw [ha5] at hdg5
  have hg5_sp : g5.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by change g5.get64 .rsp = s.regs.rsp.toBitVec; rw [hfg5 .rsp (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg4_sp)
  have hg5_di : g5.rdi = s.regs.rdi := UInt64.eq_of_toBitVec_eq (by
    change g5.get64 .rdi = s.regs.rdi.toBitVec
    rw [hfg5 .rdi (by decide) (by decide) (by decide), hfg4 .rdi (by decide) (by decide) (by decide),
        hfg3 .rdi (by decide) (by decide) (by decide), hfg2 .rdi (by decide) (by decide) (by decide),
        hfg1 .rdi (by decide) (by decide) (by decide)]; rfl)
  have hg5_bp : g5.rbp = s.regs.rbp := UInt64.eq_of_toBitVec_eq (by
    change g5.get64 .rbp = s.regs.rbp.toBitVec
    rw [hfg5 .rbp (by decide) (by decide) (by decide), hfg4 .rbp (by decide) (by decide) (by decide),
        hfg3 .rbp (by decide) (by decide) (by decide), hfg2 .rbp (by decide) (by decide) (by decide),
        hfg1 .rbp (by decide) (by decide) (by decide)]; rfl)
  rw [hg4_sp] at hm5; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_add_mr (get_len (sqrNohwProg_len base) hk (i := 165) (by decide) rfl) (old := d11)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆ Word64At (sp + (64 + base).toBitVec) w8 ⋆
          Word64At (sp + (72 + base).toBitVec) w9 ⋆ Word64At (sp + (80 + base).toBitVec) w10 ⋆ R)
    (by change m5 =⋆ Word64At (g5.rsp.toBitVec + (88 + base).toBitVec) d11 ⋆ _
        rw [hg5_sp]; exact sep_mp (by sep_ac) hm5) ?_
  intro w11 cf_f stf m6 _ hw11 hm6
  rw [hg5_cx] at hw11
  change m6 =⋆ Word64At (g5.rsp.toBitVec + (88 + base).toBitVec) w11 ⋆ _ at hm6
  rw [hg5_sp] at hm6
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let outN := w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
    2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * w6.toNat + 2 ^ 448 * w7.toNat +
    2 ^ 512 * w8.toNat + 2 ^ 576 * w9.toNat + 2 ^ 640 * w10.toNat + 2 ^ 704 * w11.toNat
  have hlt : a.toNat * a.toNat < 2 ^ 768 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt a.toNat_lt a.toNat_lt) (by norm_num)
  rw [ite_pow64 cf_f] at hw11
  have hcf_z : (if cf_f then ((2 ^ 768 : ℕ) : ℤ) else 0) = 2 ^ 768 * (if cf_f then (1 : ℤ) else 0) := by
    cases cf_f <;> simp
  have heq : (outN : ℤ) + (if cf_f then ((2 ^ 768 : ℕ) : ℤ) else 0) = ((a.toNat * a.toNat : ℕ) : ℤ) := by
    rw [hcf_z]; dsimp only [outN]; push_cast at hdbl ⊢
    linear_combination hm0 + 2 ^ 64 * hdg1 + 2 ^ 192 * hdg2 + 2 ^ 320 * hdg3 +
      2 ^ 448 * hdg4 + 2 ^ 576 * hdg5 + 2 ^ 704 * hw11 + hdbl
  have hclean := no_ov1 heq hlt
  refine hcont g5 stf m6 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 hg5_sp hg5_di hg5_bp
    (sep_mp (by sep_ac) hm6) (by dsimp only [outN] at hclean; push_cast at hclean; exact hclean)

end P384.SqrMontNohw
