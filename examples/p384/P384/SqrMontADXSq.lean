import P384.AsmC
import P384.MontSep
import P384.SepAc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon

namespace P384.SqrMontADXSq

private def shiftRspAddr (d : Int64) (a : AddrExpr) : AddrExpr :=
  match a with
  | ⟨some (.reg .rsp), none, .int64 off⟩ => ⟨some (.reg .rsp), none, .int64 (off + d)⟩
  | _ => a

private def shiftRspRegOrMem {w : Width} (d : Int64) : RegOrMem w → RegOrMem w
  | .mem a => .mem (shiftRspAddr d a)
  | r => r

private def shiftRspOperand {w : Width} (d : Int64) : Operand w → Operand w
  | .regOrMem rm => .regOrMem (shiftRspRegOrMem d rm)
  | op => op

private def shiftRspDir (d : Int64) : Directive → Directive
  | .instr (.regular aw ow (.mov dst src)) =>
      .instr (.regular aw ow (.mov (shiftRspRegOrMem d dst) (shiftRspOperand d src)))
  | .instr (.regular aw ow (.add dst src)) =>
      .instr (.regular aw ow (.add (shiftRspRegOrMem d dst) (shiftRspOperand d src)))
  | .instr (.regular aw ow (.adc dst src)) =>
      .instr (.regular aw ow (.adc (shiftRspRegOrMem d dst) (shiftRspOperand d src)))
  | .instr (.regular aw ow (.adcx dst src)) =>
      .instr (.regular aw ow (.adcx dst (shiftRspRegOrMem d src)))
  | .instr (.regular aw ow (.adox dst src)) =>
      .instr (.regular aw ow (.adox dst (shiftRspRegOrMem d src)))
  | x => x

def shiftRsp (d : Int64) (p : Program) : Program :=
  p.map (shiftRspDir d)

theorem get_len {prog sub : Program} {k i n : Nat} {d : Directive}
    (hlen : sub.length = n) (hk : sub.IsInfixAt prog k) (hi : i < n)
    (hd : sub[i]'(hlen ▸ hi) = d) : prog[k + i]? = some d :=
  List.IsInfixAt.getElem?_eq hk (hlen ▸ hi) hd

def sqrAdxProg (base : Int64) : Program :=
  shiftRsp base ((AsmC.ord_sqr_mont_adx.drop 19).take 126)

theorem sqrAdxProg_field : sqrAdxProg 8 = AsmB.sqr_montx.tail.take 126 := rfl
theorem sqrAdxProg_ord : sqrAdxProg 0 = (AsmC.ord_sqr_mont_adx.drop 19).take 126 := rfl
theorem sqrAdxProg_len (base : Int64) : (sqrAdxProg base).length = 126 := rfl

private theorem mul_add_lt {k acc x y : ℕ} (ha : acc < 2 ^ k) (hx : x < 2 ^ 64) (hy : y < 2 ^ k) :
    acc + x * y < 2 ^ (k + 64) := by
  have h1 : x * y ≤ (2 ^ 64 - 1) * y := Nat.mul_le_mul_right y (Nat.le_sub_one_of_lt hx)
  have h2 : acc + (2 ^ 64 - 1) * y < 2 ^ k + (2 ^ 64 - 1) * 2 ^ k :=
    Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_left _ (Nat.le_of_lt hy))
  have h3 : 2 ^ k + (2 ^ 64 - 1) * 2 ^ k = 2 ^ (k + 64) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ 64)]
    calc 2 ^ k + (2 ^ 64 - 1) * 2 ^ k
        = 1 * 2 ^ k + (2 ^ 64 - 1) * 2 ^ k := by rw [Nat.one_mul]
      _ = (1 + (2 ^ 64 - 1)) * 2 ^ k := (Nat.add_mul _ _ _).symm
      _ = 2 ^ 64 * 2 ^ k := rfl
  omega

theorem no_ov1 {k : ℕ} {out bound : ℕ} {c : Bool}
    (h : (out : ℤ) + (if c then ((2 ^ k : ℕ) : ℤ) else 0) = (bound : ℤ))
    (hlt : bound < 2 ^ k) : (out : ℤ) = (bound : ℤ) := by
  have hlt_z : (bound : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hlt
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h ⊢ <;> linarith

private theorem no_ov2 {k : ℕ} {out bound : ℕ} {c1 c2 : Bool}
    (h : (out : ℤ) + (if c1 then ((2 ^ k : ℕ) : ℤ) else 0) +
        (if c2 then ((2 ^ k : ℕ) : ℤ) else 0) = (bound : ℤ))
    (hlt : bound < 2 ^ k) : (out : ℤ) = (bound : ℤ) := by
  have hlt_z : (bound : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hlt
  cases c1 <;> cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h ⊢ <;> linarith

abbrev p1r0Prog (base : Int64) : Program := (sqrAdxProg base).take 13
abbrev p1r1Prog (base : Int64) : Program := ((sqrAdxProg base).drop 13).take 19
abbrev p1r2Prog (base : Int64) : Program := ((sqrAdxProg base).drop 32).take 16
abbrev p1r3Prog (base : Int64) : Program := ((sqrAdxProg base).drop 48).take 13
abbrev p1r4Prog (base : Int64) : Program := ((sqrAdxProg base).drop 61).take 7
abbrev p2hProg  (base : Int64) : Program := ((sqrAdxProg base).drop 68).take 8
abbrev p2tProg  (base : Int64) : Program := ((sqrAdxProg base).drop 116).take 10

private theorem p1r0Prog_len (base : Int64) : (p1r0Prog base).length = 13 := rfl
private theorem p1r1Prog_len (base : Int64) : (p1r1Prog base).length = 19 := rfl
private theorem p1r2Prog_len (base : Int64) : (p1r2Prog base).length = 16 := rfl
private theorem p1r3Prog_len (base : Int64) : (p1r3Prog base).length = 13 := rfl
private theorem p1r4Prog_len (base : Int64) : (p1r4Prog base).length = 7 := rfl
private theorem p2hProg_len  (base : Int64) : (p2hProg base).length = 8 := rfl
private theorem p2tProg_len  (base : Int64) : (p2tProg base).length = 10 := rfl

private def sqrDiagAdxProg (reg : Reg64) (off_lo off_hi : Int64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low reg .W64))))),
  .instr (.regular .W64 .W64 (.mulx (.low .rcx .W64) (.low .rax .W64) (.reg (.low .rdx .W64)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 off_lo⟩)))),
  .instr (.regular .W64 .W64 (.adcx (.low .rbx .W64) (.reg (.low .rbx .W64)))),
  .instr (.regular .W64 .W64 (.adox (.low .rbx .W64) (.reg (.low .rax .W64)))),
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .int64 off_lo⟩) (.regOrMem (.reg (.low .rbx .W64))))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 off_hi⟩)))),
  .instr (.regular .W64 .W64 (.adcx (.low .rbx .W64) (.reg (.low .rbx .W64)))),
  .instr (.regular .W64 .W64 (.adox (.low .rbx .W64) (.reg (.low .rcx .W64)))),
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .int64 off_hi⟩) (.regOrMem (.reg (.low .rbx .W64)))))
]

private theorem sl_d1 (base : Int64) : ((sqrAdxProg base).drop 76).take 10 = sqrDiagAdxProg .r15 (16 + base) (24 + base) := rfl
private theorem sl_d2 (base : Int64) : ((sqrAdxProg base).drop 86).take 10 = sqrDiagAdxProg .r8 (32 + base) (40 + base) := rfl
private theorem sl_d3 (base : Int64) : ((sqrAdxProg base).drop 96).take 10 = sqrDiagAdxProg .r9 (48 + base) (56 + base) := rfl
private theorem sl_d4 (base : Int64) : ((sqrAdxProg base).drop 106).take 10 = sqrDiagAdxProg .r10 (64 + base) (72 + base) := rfl

private theorem step_sqr_diag_adx {prog : Program} [WellFormedLayout prog] {k : Nat} {reg : Reg64} {off_lo off_hi : Int64}
    (hk : (sqrDiagAdxProg reg off_lo off_hi).IsInfixAt prog k)
    {s : MachineData} {v_lo v_hi : BitVec 64} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + off_lo.toBitVec) v_lo ⋆
                      Word64At (s.regs.rsp.toBitVec + off_hi.toBitVec) v_hi ⋆ R)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (m' : DataMem)
        (w_lo w_hi : BitVec 64) (cf' of' : Bool),
      st'.cf = cf' → st'.of = of' →
      (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → regs'.get64 r = s.regs.get64 r) →
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + off_lo.toBitVec) w_lo ⋆
             Word64At (s.regs.rsp.toBitVec + off_hi.toBitVec) w_hi ⋆ R) →
      (w_lo.toNat : ℤ) + 2 ^ 64 * (w_hi.toNat : ℤ) +
          2 ^ 128 * (if cf' then (1 : ℤ) else 0) + 2 ^ 128 * (if of' then (1 : ℤ) else 0) =
        2 * ((v_lo.toNat : ℤ) + 2 ^ 64 * (v_hi.toNat : ℤ)) +
          ((s.regs.get64 reg).toNat : ℤ) * ((s.regs.get64 reg).toNat : ℤ) +
          (if s.status.cf then 1 else 0) + (if s.status.of then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 10)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  set sp := s.regs.rsp.toBitVec
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulxq_rr (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) ?_
  intro plo phi hmul; rw [get64_set64_self] at hmul
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hrsp1 : (((s.regs.set64 .rdx (s.regs.get64 reg)).set64 .rax plo).set64 .rcx phi).get64 .rsp = sp := rfl
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) (val := v_lo)
    (R := Word64At (sp + off_hi.toBitVec) v_hi ⋆ R)
    (by rw [hrsp1]; exact sep_mp (by sep_ac) hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adcxq_rr (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) ?_
  intro d0 cf1 st1 hcf1 hof1 hd0; rw [get64_set64_self] at hd0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adoxq_rr (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) ?_
  intro w_lo of1 st2 hcf2 hof2 hw0
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_self, get64_set64_self, hof1] at hw0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) (old := v_lo)
    (R := Word64At (sp + off_hi.toBitVec) v_hi ⋆ R)
    (by change s.dmem =⋆ Word64At (sp + off_lo.toBitVec) v_lo ⋆ _; exact sep_mp (by sep_ac) hmem) ?_
  intro m1 hm1
  have hm1' : m1 =⋆ Word64At (sp + off_lo.toBitVec) w_lo ⋆ Word64At (sp + off_hi.toBitVec) v_hi ⋆ R := by
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1
    exact sep_mp (by sep_ac) hm1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) (val := v_hi)
    (R := Word64At (sp + off_lo.toBitVec) w_lo ⋆ R)
    (by change m1 =⋆ Word64At (sp + off_hi.toBitVec) v_hi ⋆ _; exact sep_mp (by sep_ac) hm1') ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adcxq_rr (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) ?_
  intro d1 cf2 st3 hcf3 hof3 hd1
  rw [get64_set64_self, hcf2, hcf1] at hd1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adoxq_rr (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) ?_
  intro w_hi of2 st4 hcf4 hof4 hw1
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_self, get64_set64_self, hof3, hof2] at hw1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr (List.IsInfixAt.getElem?_eq hk (by simp [sqrDiagAdxProg]) rfl) (old := v_hi)
    (R := Word64At (sp + off_lo.toBitVec) w_lo ⋆ R)
    (by change m1 =⋆ Word64At (sp + off_hi.toBitVec) v_hi ⋆ _; exact sep_mp (by sep_ac) hm1') ?_
  intro m2 hm2
  have hm2' : m2 =⋆ Word64At (sp + off_lo.toBitVec) w_lo ⋆ Word64At (sp + off_hi.toBitVec) w_hi ⋆ R := by
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2
    exact sep_mp (by sep_ac) hm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [ite_pow64 cf1] at hd0; rw [ite_pow64 of1] at hw0
  rw [ite_pow64 cf2] at hd1; rw [ite_pow64 of2] at hw1
  refine hcont _ st4 m2 w_lo w_hi cf2 of2 (hcf4.trans hcf3) hof4 ?_ hm2' ?_
  · intro r h0 h1 h2 h3
    rw [get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm,
        get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm,
        get64_set64_ne _ h2.symm, get64_set64_ne _ h0.symm, get64_set64_ne _ h3.symm]
  · linear_combination hw0 + hd0 + 2 ^ 64 * (hw1 + hd1) + hmul

theorem sqr_adx_p1_r0 {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Int64}
    (hk : (p1r0Prog base).IsInfixAt prog k)
    {s : MachineData} {a : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (hreg : RegLimbs s.regs = a)
    (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (8 + base).toBitVec) ⋆
                      Owned 8 (s.regs.rsp.toBitVec + (16 + base).toBitVec) ⋆ R)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (m' : DataMem)
        (t1 t2 u2 u3 u4 u5 : BitVec 64),
      RegLimbs regs' = a →
      regs'.rsp = s.regs.rsp → regs'.rdi = s.regs.rdi → regs'.rbp = s.regs.rbp →
      regs'.r12.toBitVec = u2 → regs'.r13.toBitVec = u3 →
      regs'.rsi.toBitVec = u4 → regs'.rbx.toBitVec = u5 →
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) t1 ⋆
             Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) t2 ⋆ R) →
      (t1.toNat : ℤ) + 2 ^ 64 * (t2.toNat : ℤ) + 2 ^ 128 * (u2.toNat : ℤ) +
          2 ^ 192 * (u3.toNat : ℤ) + 2 ^ 256 * (u4.toNat : ℤ) + 2 ^ 320 * (u5.toNat : ℤ) =
        (a.l0.toNat : ℤ) * ((a.l1.toNat : ℤ) + 2 ^ 64 * (a.l2.toNat : ℤ) +
          2 ^ 128 * (a.l3.toNat : ℤ) + 2 ^ 192 * (a.l4.toNat : ℤ) + 2 ^ 256 * (a.l5.toNat : ℤ)) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 13)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have ha0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulxq_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro t1 p1h hm1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm1 ⊢
  refine step_mov_mr_owned (get_len (p1r0Prog_len base) hk (by decide) rfl)
    (R := Owned 8 (sp + (16 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hmem) ?_
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulxq_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro p2l p2h hm2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm2 ⊢
  refine step_add_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro t2 c1 st1 hst1 ht2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at ht2 ⊢
  refine step_mulxq_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro p3l p3h hm3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm3 ⊢
  refine step_adc_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro u2 c2 st2 hst2 hu2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hu2 ⊢
  refine step_mulxq_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro p4l p4h hm4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm4 ⊢
  refine step_adc_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro u3 c3 st3 hst3 hu3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hu3 ⊢
  refine step_mulxq_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro p5l p5h hm5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm5 ⊢
  refine step_adc_rr (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro u4 c4 st4 hst4 hu4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hu4 ⊢
  refine step_adc_ri0 (get_len (p1r0Prog_len base) hk (by decide) rfl) ?_
  intro u5 c5 st5 hst5 hu5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hu5 ⊢
  refine step_mov_mr_owned (get_len (p1r0Prog_len base) hk (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hm1_) ?_
  intro m2 hm2_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [ha0, ha1] at hm1; rw [ha0, ha2] at hm2; rw [ha0, ha3] at hm3; rw [ha0, ha4] at hm4; rw [ha0, ha5] at hm5
  rw [hst1] at hu2; rw [hst2] at hu3; rw [hst3] at hu4; rw [hst4] at hu5
  rw [ite_pow64 c1] at ht2; rw [ite_pow64 c2] at hu2; rw [ite_pow64 c3] at hu3; rw [ite_pow64 c4] at hu4
  let outN := t1.toNat + 2 ^ 64 * t2.toNat + 2 ^ 128 * u2.toNat + 2 ^ 192 * u3.toNat +
    2 ^ 256 * u4.toNat + 2 ^ 320 * u5.toNat
  let bndN := a.l0.toNat * (a.l1.toNat + 2 ^ 64 * a.l2.toNat + 2 ^ 128 * a.l3.toNat +
    2 ^ 192 * a.l4.toNat + 2 ^ 256 * a.l5.toNat)
  have hlt : bndN < 2 ^ 384 := by
    have hs : a.l1.toNat + 2 ^ 64 * a.l2.toNat + 2 ^ 128 * a.l3.toNat +
        2 ^ 192 * a.l4.toNat + 2 ^ 256 * a.l5.toNat < 2 ^ 320 := by
      have := a.l1.isLt; have := a.l2.isLt; have := a.l3.isLt; have := a.l4.isLt; have := a.l5.isLt; omega
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt a.l0.isLt hs) (by norm_num)
  rw [ite_pow64 c5] at hu5
  have hc5 : (if c5 then ((2 ^ 384 : ℕ) : ℤ) else 0) = 2 ^ 384 * (if c5 then (1 : ℤ) else 0) := by
    cases c5 <;> simp
  have heq : (outN : ℤ) + (if c5 then ((2 ^ 384 : ℕ) : ℤ) else 0) = (bndN : ℤ) := by
    rw [hc5]; dsimp only [outN, bndN]; push_cast
    linear_combination hm1 + 2 ^ 64 * hm2 + 2 ^ 128 * hm3 + 2 ^ 192 * hm4 + 2 ^ 256 * hm5 +
      2 ^ 64 * ht2 + 2 ^ 128 * hu2 + 2 ^ 192 * hu3 + 2 ^ 256 * hu4 + 2 ^ 320 * hu5
  have hclean := no_ov1 heq hlt
  refine hcont _ st5 m2 t1 t2 u2 u3 u4 u5 hreg rfl rfl rfl rfl rfl rfl rfl
    (sep_mp (by sep_ac) hm2_) (by dsimp only [outN, bndN] at hclean; push_cast at hclean; exact hclean)

theorem sqr_adx_p1_r1 {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Int64}
    (hk : (p1r1Prog base).IsInfixAt prog k)
    {s : MachineData} {a : Limbs6} {u2 u3 u4 u5 : BitVec 64}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hreg : RegLimbs s.regs = a)
    (hu2 : s.regs.r12.toBitVec = u2) (hu3 : s.regs.r13.toBitVec = u3)
    (hu4 : s.regs.rsi.toBitVec = u4) (hu5 : s.regs.rbx.toBitVec = u5)
    (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (24 + base).toBitVec) ⋆
                      Owned 8 (s.regs.rsp.toBitVec + (32 + base).toBitVec) ⋆ R)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (m' : DataMem)
        (t3 t4 v4 v5 v6 : BitVec 64),
      RegLimbs regs' = a →
      regs'.rsp = s.regs.rsp → regs'.rdi = s.regs.rdi → regs'.rbp = s.regs.rbp →
      regs'.rsi.toBitVec = v4 → regs'.rbx.toBitVec = v5 → regs'.r12.toBitVec = v6 →
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) t3 ⋆
             Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) t4 ⋆ R) →
      (t3.toNat : ℤ) + 2 ^ 64 * (t4.toNat : ℤ) + 2 ^ 128 * (v4.toNat : ℤ) +
          2 ^ 192 * (v5.toNat : ℤ) + 2 ^ 256 * (v6.toNat : ℤ) =
        (u2.toNat : ℤ) + 2 ^ 64 * (u3.toNat : ℤ) + 2 ^ 128 * (u4.toNat : ℤ) + 2 ^ 192 * (u5.toNat : ℤ) +
        (a.l1.toNat : ℤ) * ((a.l2.toNat : ℤ) + 2 ^ 64 * (a.l3.toNat : ℤ) +
          2 ^ 128 * (a.l4.toNat : ℤ) + 2 ^ 192 * (a.l5.toNat : ℤ)) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 19)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have ha1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_xorl_self (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro st0 hcf0 hof0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro p2l p2h hm2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm2 ⊢
  refine step_adcxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro t3 c1 st1 hcf1 hof1 ht3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at ht3 ⊢
  refine step_adoxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro w3 o1 st2 hcf2 hof2 hw3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw3 ⊢
  refine step_mulxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro p3l p3h hm3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm3 ⊢
  refine step_adcxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro t4 c2 st3 hcf3 hof3 ht4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at ht4 ⊢
  refine step_adoxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro w4 o2 st4 hcf4 hof4 hw4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw4 ⊢
  refine step_mulxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro p4l p4h hm4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm4 ⊢
  refine step_adcxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro v4 c3 st5 hcf5 hof5 hv4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hv4 ⊢
  refine step_adoxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro w5 o3 st6 hcf6 hof6 hw5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw5 ⊢
  refine step_mulxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro p5l p5h hm5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm5 ⊢
  refine step_adcxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro v5 c4 st7 hcf7 hof7 hv5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hv5 ⊢
  refine step_movl_ri (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adoxq_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro w6 o4 st8 hcf8 hof8 hw6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw6 ⊢
  refine step_adc_ri0 (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  intro v6 c5 st9 hcf9 hv6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hv6 ⊢
  refine step_mov_mr_owned (get_len (p1r1Prog_len base) hk (by decide) rfl)
    (R := Owned 8 (sp + (32 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hmem) ?_
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (p1r1Prog_len base) hk (by decide) rfl)
    (R := Word64At (sp + (24 + base).toBitVec) t3 ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hm1_) ?_
  intro m2 hm2_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_len (p1r1Prog_len base) hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  rw [ha1, ha2] at hm2; rw [ha1, ha3] at hm3; rw [ha1, ha4] at hm4; rw [ha1, ha5] at hm5
  rw [hu2, hcf0] at ht3; rw [hu3, hof1, hof0] at hw3
  rw [hcf2, hcf1] at ht4; rw [hu4, hof3, hof2] at hw4
  rw [hcf4, hcf3] at hv4; rw [hu5, hof5, hof4] at hw5
  rw [hcf6, hcf5] at hv5; rw [hof7, hof6] at hw6; rw [hcf8, hcf7] at hv6
  have hz0 : ((((0 : Int64).toBitVec.truncate 32).zeroExtend 64).toNat : ℤ) = 0 := by decide
  rw [hz0] at hw6
  rw [ite_pow64 c1] at ht3; rw [ite_pow64 o1] at hw3
  rw [ite_pow64 c2] at ht4; rw [ite_pow64 o2] at hw4
  rw [ite_pow64 c3] at hv4; rw [ite_pow64 o3] at hw5
  rw [ite_pow64 c4] at hv5
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at ht3 hw3 hw6
  let outN := t3.toNat + 2 ^ 64 * t4.toNat + 2 ^ 128 * v4.toNat + 2 ^ 192 * v5.toNat + 2 ^ 256 * v6.toNat
  let bndN := u2.toNat + 2 ^ 64 * u3.toNat + 2 ^ 128 * u4.toNat + 2 ^ 192 * u5.toNat +
    a.l1.toNat * (a.l2.toNat + 2 ^ 64 * a.l3.toNat + 2 ^ 128 * a.l4.toNat + 2 ^ 192 * a.l5.toNat)
  have hlt : bndN < 2 ^ 320 := by
    have ha : u2.toNat + 2 ^ 64 * u3.toNat + 2 ^ 128 * u4.toNat + 2 ^ 192 * u5.toNat < 2 ^ 256 := by
      have := u2.isLt; have := u3.isLt; have := u4.isLt; have := u5.isLt; omega
    have hy : a.l2.toNat + 2 ^ 64 * a.l3.toNat + 2 ^ 128 * a.l4.toNat + 2 ^ 192 * a.l5.toNat < 2 ^ 256 := by
      have := a.l2.isLt; have := a.l3.isLt; have := a.l4.isLt; have := a.l5.isLt; omega
    exact mul_add_lt (k := 256) ha a.l1.isLt hy
  rw [ite_pow64 o4] at hw6; rw [ite_pow64 c5] at hv6
  have ho4 : (if o4 then ((2 ^ 320 : ℕ) : ℤ) else 0) = 2 ^ 320 * (if o4 then (1 : ℤ) else 0) := by cases o4 <;> simp
  have hc5 : (if c5 then ((2 ^ 320 : ℕ) : ℤ) else 0) = 2 ^ 320 * (if c5 then (1 : ℤ) else 0) := by cases c5 <;> simp
  have heq : (outN : ℤ) + (if o4 then ((2 ^ 320 : ℕ) : ℤ) else 0) +
      (if c5 then ((2 ^ 320 : ℕ) : ℤ) else 0) = (bndN : ℤ) := by
    rw [ho4, hc5]; dsimp only [outN, bndN]; push_cast
    linear_combination hm2 + 2 ^ 64 * hm3 + 2 ^ 128 * hm4 + 2 ^ 192 * hm5 +
      ht3 + 2 ^ 64 * (hw3 + ht4) + 2 ^ 128 * (hw4 + hv4) + 2 ^ 192 * (hw5 + hv5) + 2 ^ 256 * (hw6 + hv6)
  have hclean := no_ov2 heq hlt
  refine hcont _ st9 m2 t3 t4 v4 v5 v6 hreg rfl rfl rfl rfl rfl rfl
    (sep_mp (by sep_ac) hm2_) (by dsimp only [outN, bndN] at hclean; push_cast at hclean; exact hclean)

theorem sqr_adx_p1_r2 {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Int64}
    (hk : (p1r2Prog base).IsInfixAt prog k)
    {s : MachineData} {a : Limbs6} {v4 v5 v6 : BitVec 64}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hreg : RegLimbs s.regs = a)
    (hv4 : s.regs.rsi.toBitVec = v4) (hv5 : s.regs.rbx.toBitVec = v5) (hv6 : s.regs.r12.toBitVec = v6)
    (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (40 + base).toBitVec) ⋆
                      Owned 8 (s.regs.rsp.toBitVec + (48 + base).toBitVec) ⋆ R)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (m' : DataMem)
        (t5 t6 q6 q7 : BitVec 64),
      RegLimbs regs' = a →
      regs'.rsp = s.regs.rsp → regs'.rdi = s.regs.rdi → regs'.rbp = s.regs.rbp →
      regs'.r12.toBitVec = q6 → regs'.rsi.toBitVec = q7 →
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) t5 ⋆
             Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) t6 ⋆ R) →
      (t5.toNat : ℤ) + 2 ^ 64 * (t6.toNat : ℤ) + 2 ^ 128 * (q6.toNat : ℤ) + 2 ^ 192 * (q7.toNat : ℤ) =
        (v4.toNat : ℤ) + 2 ^ 64 * (v5.toNat : ℤ) + 2 ^ 128 * (v6.toNat : ℤ) +
        (a.l2.toNat : ℤ) * ((a.l3.toNat : ℤ) + 2 ^ 64 * (a.l4.toNat : ℤ) + 2 ^ 128 * (a.l5.toNat : ℤ)) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 16)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_xorl_self (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro st0 hcf0 hof0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulxq_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro p3l p3h hm3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm3 ⊢
  refine step_adcxq_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro t5 c1 st1 hcf1 hof1 ht5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at ht5 ⊢
  refine step_adoxq_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro w5 o1 st2 hcf2 hof2 hw5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw5 ⊢
  refine step_mulxq_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro p4l p4h hm4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm4 ⊢
  refine step_adcxq_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro t6 c2 st3 hcf3 hof3 ht6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at ht6 ⊢
  refine step_adoxq_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro w6 o2 st4 hcf4 hof4 hw6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw6 ⊢
  refine step_mulxq_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro p5l p5h hm5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm5 ⊢
  refine step_adcxq_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro q6 c3 st5 hcf5 hof5 hq6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hq6 ⊢
  refine step_movl_ri (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adoxq_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro w7 o3 st6 hcf6 hof6 hw7; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw7 ⊢
  refine step_adc_ri0 (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  intro q7 c4 st7 hcf7 hq7; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hq7 ⊢
  refine step_mov_mr_owned (get_len (p1r2Prog_len base) hk (by decide) rfl)
    (R := Owned 8 (sp + (48 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hmem) ?_
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (p1r2Prog_len base) hk (by decide) rfl)
    (R := Word64At (sp + (40 + base).toBitVec) t5 ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hm1_) ?_
  intro m2 hm2_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_len (p1r2Prog_len base) hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  rw [ha2, ha3] at hm3; rw [ha2, ha4] at hm4; rw [ha2, ha5] at hm5
  rw [hv4, hcf0] at ht5; rw [hv5, hof1, hof0] at hw5
  rw [hcf2, hcf1] at ht6; rw [hv6, hof3, hof2] at hw6
  rw [hcf4, hcf3] at hq6; rw [hof5, hof4] at hw7; rw [hcf6, hcf5] at hq7
  have hz0 : ((((0 : Int64).toBitVec.truncate 32).zeroExtend 64).toNat : ℤ) = 0 := by decide
  rw [hz0] at hw7
  rw [ite_pow64 c1] at ht5; rw [ite_pow64 o1] at hw5
  rw [ite_pow64 c2] at ht6; rw [ite_pow64 o2] at hw6
  rw [ite_pow64 c3] at hq6
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at ht5 hw5 hw7
  let outN := t5.toNat + 2 ^ 64 * t6.toNat + 2 ^ 128 * q6.toNat + 2 ^ 192 * q7.toNat
  let bndN := v4.toNat + 2 ^ 64 * v5.toNat + 2 ^ 128 * v6.toNat +
    a.l2.toNat * (a.l3.toNat + 2 ^ 64 * a.l4.toNat + 2 ^ 128 * a.l5.toNat)
  have hlt : bndN < 2 ^ 256 := by
    have ha : v4.toNat + 2 ^ 64 * v5.toNat + 2 ^ 128 * v6.toNat < 2 ^ 192 := by
      have := v4.isLt; have := v5.isLt; have := v6.isLt; omega
    have hy : a.l3.toNat + 2 ^ 64 * a.l4.toNat + 2 ^ 128 * a.l5.toNat < 2 ^ 192 := by
      have := a.l3.isLt; have := a.l4.isLt; have := a.l5.isLt; omega
    exact mul_add_lt (k := 192) ha a.l2.isLt hy
  rw [ite_pow64 o3] at hw7; rw [ite_pow64 c4] at hq7
  have ho3 : (if o3 then ((2 ^ 256 : ℕ) : ℤ) else 0) = 2 ^ 256 * (if o3 then (1 : ℤ) else 0) := by cases o3 <;> simp
  have hc4 : (if c4 then ((2 ^ 256 : ℕ) : ℤ) else 0) = 2 ^ 256 * (if c4 then (1 : ℤ) else 0) := by cases c4 <;> simp
  have heq : (outN : ℤ) + (if o3 then ((2 ^ 256 : ℕ) : ℤ) else 0) +
      (if c4 then ((2 ^ 256 : ℕ) : ℤ) else 0) = (bndN : ℤ) := by
    rw [ho3, hc4]; dsimp only [outN, bndN]; push_cast
    linear_combination hm3 + 2 ^ 64 * hm4 + 2 ^ 128 * hm5 +
      ht5 + 2 ^ 64 * (hw5 + ht6) + 2 ^ 128 * (hw6 + hq6) + 2 ^ 192 * (hw7 + hq7)
  have hclean := no_ov2 heq hlt
  refine hcont _ st7 m2 t5 t6 q6 q7 hreg rfl rfl rfl rfl rfl
    (sep_mp (by sep_ac) hm2_) (by dsimp only [outN, bndN] at hclean; push_cast at hclean; exact hclean)

theorem sqr_adx_p1_r34 {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Int64}
    (hk3 : (p1r3Prog base).IsInfixAt prog k)
    (hk4 : (p1r4Prog base).IsInfixAt prog (k + 13))
    {s : MachineData} {a : Limbs6} {q6 q7 : BitVec 64}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hreg : RegLimbs s.regs = a)
    (hq6 : s.regs.r12.toBitVec = q6) (hq7 : s.regs.rsi.toBitVec = q7)
    (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (56 + base).toBitVec) ⋆
                      Owned 8 (s.regs.rsp.toBitVec + (64 + base).toBitVec) ⋆
                      Owned 8 (s.regs.rsp.toBitVec + (72 + base).toBitVec) ⋆
                      Owned 8 (s.regs.rsp.toBitVec + (80 + base).toBitVec) ⋆ R)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (m' : DataMem)
        (t7 t8 t9 t10 : BitVec 64),
      RegLimbs regs' = a →
      regs'.rsp = s.regs.rsp → regs'.rdi = s.regs.rdi → regs'.rbp = s.regs.rbp →
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) t7 ⋆
             Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) t8 ⋆
             Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) t9 ⋆
             Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) t10 ⋆ R) →
      (t7.toNat : ℤ) + 2 ^ 64 * (t8.toNat : ℤ) + 2 ^ 128 * (t9.toNat : ℤ) + 2 ^ 192 * (t10.toNat : ℤ) =
        (q6.toNat : ℤ) + 2 ^ 64 * (q7.toNat : ℤ) +
        (a.l3.toNat : ℤ) * ((a.l4.toNat : ℤ) + 2 ^ 64 * (a.l5.toNat : ℤ)) +
        2 ^ 128 * (a.l4.toNat : ℤ) * (a.l5.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 20)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  rw [show k = k + 0 from rfl]

  refine step_mov_rr (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_xorl_self (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  intro st0 hcf0 hof0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulxq_rr (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  intro p4l p4h hm4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm4 ⊢
  refine step_adcxq_rr (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  intro t7 c1 st1 hcf1 hof1 ht7; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at ht7 ⊢
  refine step_adoxq_rr (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  intro w7 o1 st2 hcf2 hof2 hw7; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw7 ⊢
  refine step_mulxq_rr (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  intro p5l p5h hm5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm5 ⊢
  refine step_adcxq_rr (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  intro t8 c2 st3 hcf3 hof3 ht8; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at ht8 ⊢
  refine step_movl_ri (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adoxq_rr (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  intro w8 o2 st4 hcf4 hof4 hw8; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw8 ⊢
  refine step_adc_ri0 (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  intro z8 c3 st5 hcf5 hz8; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hz8 ⊢
  refine step_mov_mr_owned (get_len (p1r3Prog_len base) hk3 (by decide) rfl)
    (R := Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hmem) ?_
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (p1r3Prog_len base) hk3 (by decide) rfl)
    (R := Word64At (sp + (56 + base).toBitVec) t7 ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hm1_) ?_
  intro m2 hm2_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_len (p1r3Prog_len base) hk3 (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  rw [show k + 13 = (k + 13) + 0 from rfl]
  refine step_mov_rr (get_len (p1r4Prog_len base) hk4 (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_xorl_self (get_len (p1r4Prog_len base) hk4 (by decide) rfl) ?_
  intro st6 hcf6 _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulxq_rr (get_len (p1r4Prog_len base) hk4 (by decide) rfl) ?_
  intro p9l p9h hm9; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm9 ⊢
  refine step_adcxq_rr (get_len (p1r4Prog_len base) hk4 (by decide) rfl) ?_
  intro t9 c4 st7 hcf7 _ ht9; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at ht9 ⊢
  refine step_adc_ri0 (get_len (p1r4Prog_len base) hk4 (by decide) rfl) ?_
  intro t10 c5 st8 _ ht10; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at ht10 ⊢
  refine step_mov_mr_owned (get_len (p1r4Prog_len base) hk4 (by decide) rfl)
    (R := Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hm2_) ?_
  intro m3 hm3_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm3_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (p1r4Prog_len base) hk4 (by decide) rfl)
    (R := Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hm3_) ?_
  intro m4 hm4_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm4_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [ha3, ha4] at hm4; rw [ha3, ha5] at hm5; rw [ha4, ha5] at hm9
  rw [hq6, hcf0] at ht7; rw [hq7, hof1, hof0] at hw7
  rw [hcf2, hcf1] at ht8; rw [hof3, hof2] at hw8; rw [hcf4, hcf3] at hz8
  rw [hcf6] at ht9; rw [hcf7] at ht10
  have hz0 : ((((0 : Int64).toBitVec.truncate 32).zeroExtend 64).toNat : ℤ) = 0 := by decide
  rw [hz0] at hw8
  rw [ite_pow64 c1] at ht7; rw [ite_pow64 o1] at hw7
  rw [ite_pow64 c2] at ht8; rw [ite_pow64 c4] at ht9
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at ht7 hw7 hw8 ht9

  have hr3 : (t7.toNat : ℤ) + 2 ^ 64 * (t8.toNat : ℤ) + 2 ^ 128 * (z8.toNat : ℤ) =
      (q6.toNat : ℤ) + 2 ^ 64 * (q7.toNat : ℤ) +
        (a.l3.toNat : ℤ) * ((a.l4.toNat : ℤ) + 2 ^ 64 * (a.l5.toNat : ℤ)) := by
    let oN := t7.toNat + 2 ^ 64 * t8.toNat + 2 ^ 128 * z8.toNat
    let bN := q6.toNat + 2 ^ 64 * q7.toNat + a.l3.toNat * (a.l4.toNat + 2 ^ 64 * a.l5.toNat)
    have hlt : bN < 2 ^ 192 := by
      have ha : q6.toNat + 2 ^ 64 * q7.toNat < 2 ^ 128 := by
        have := q6.isLt; have := q7.isLt; omega
      have hy : a.l4.toNat + 2 ^ 64 * a.l5.toNat < 2 ^ 128 := by
        have := a.l4.isLt; have := a.l5.isLt; omega
      exact mul_add_lt (k := 128) ha a.l3.isLt hy
    rw [ite_pow64 o2] at hw8; rw [ite_pow64 c3] at hz8
    have ho2 : (if o2 then ((2 ^ 192 : ℕ) : ℤ) else 0) = 2 ^ 192 * (if o2 then (1 : ℤ) else 0) := by cases o2 <;> simp
    have hc3 : (if c3 then ((2 ^ 192 : ℕ) : ℤ) else 0) = 2 ^ 192 * (if c3 then (1 : ℤ) else 0) := by cases c3 <;> simp
    have h0 := no_ov2 (k := 192) (out := oN) (bound := bN) (c1 := o2) (c2 := c3) (by
      rw [ho2, hc3]; dsimp only [oN, bN]; push_cast
      linear_combination hm4 + 2 ^ 64 * hm5 + ht7 + 2 ^ 64 * (hw7 + ht8) + 2 ^ 128 * (hw8 + hz8)) hlt
    dsimp only [oN, bN] at h0; push_cast at h0; exact h0

  have hr4 : (t9.toNat : ℤ) + 2 ^ 64 * (t10.toNat : ℤ) =
      (z8.toNat : ℤ) + (a.l4.toNat : ℤ) * (a.l5.toNat : ℤ) := by
    let oN := t9.toNat + 2 ^ 64 * t10.toNat
    let bN := z8.toNat + a.l4.toNat * a.l5.toNat
    have hlt : bN < 2 ^ 128 := mul_add_lt (k := 64) z8.isLt a.l4.isLt a.l5.isLt
    rw [ite_pow64 c5] at ht10
    have hc5 : (if c5 then ((2 ^ 128 : ℕ) : ℤ) else 0) = 2 ^ 128 * (if c5 then (1 : ℤ) else 0) := by cases c5 <;> simp
    have h0 := no_ov1 (k := 128) (out := oN) (bound := bN) (c := c5) (by
      rw [hc5]; dsimp only [oN, bN]; push_cast
      linear_combination hm9 + ht9 + 2 ^ 64 * ht10) hlt
    dsimp only [oN, bN] at h0; push_cast at h0; exact h0
  refine hcont _ st8 m4 t7 t8 t9 t10 hreg rfl rfl rfl (sep_mp (by sep_ac) hm4_) ?_
  linear_combination hr3 + 2 ^ 128 * hr4

theorem sqr_adx_phase2 {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Int64}
    (hk : (sqrAdxProg base).IsInfixAt prog k)
    {s : MachineData} {a : Limbs6}
    {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : BitVec 64}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hreg : RegLimbs s.regs = a)
    (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (0 + base).toBitVec) ⋆
      Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) t1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) t2 ⋆
      Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) t3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) t4 ⋆
      Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) t5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) t6 ⋆
      Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) t7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) t8 ⋆
      Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) t9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) t10 ⋆
      Owned 8 (s.regs.rsp.toBitVec + (88 + base).toBitVec) ⋆ R)
    (hupper : 2 ^ 64 * ((t1.toNat : ℤ) + 2 ^ 64 * (t2.toNat : ℤ) + 2 ^ 128 * (t3.toNat : ℤ) +
        2 ^ 192 * (t4.toNat : ℤ) + 2 ^ 256 * (t5.toNat : ℤ) + 2 ^ 320 * (t6.toNat : ℤ) +
        2 ^ 384 * (t7.toNat : ℤ) + 2 ^ 448 * (t8.toNat : ℤ) + 2 ^ 512 * (t9.toNat : ℤ) +
        2 ^ 576 * (t10.toNat : ℤ)) =
      (a.l0.toNat : ℤ) * (2 ^ 64 * (a.l1.toNat : ℤ) + 2 ^ 128 * (a.l2.toNat : ℤ) +
        2 ^ 192 * (a.l3.toNat : ℤ) + 2 ^ 256 * (a.l4.toNat : ℤ) + 2 ^ 320 * (a.l5.toNat : ℤ)) +
      2 ^ 64 * (a.l1.toNat : ℤ) * (2 ^ 128 * (a.l2.toNat : ℤ) + 2 ^ 192 * (a.l3.toNat : ℤ) +
        2 ^ 256 * (a.l4.toNat : ℤ) + 2 ^ 320 * (a.l5.toNat : ℤ)) +
      2 ^ 128 * (a.l2.toNat : ℤ) * (2 ^ 192 * (a.l3.toNat : ℤ) + 2 ^ 256 * (a.l4.toNat : ℤ) +
        2 ^ 320 * (a.l5.toNat : ℤ)) +
      2 ^ 192 * (a.l3.toNat : ℤ) * (2 ^ 256 * (a.l4.toNat : ℤ) + 2 ^ 320 * (a.l5.toNat : ℤ)) +
      2 ^ 256 * (a.l4.toNat : ℤ) * (2 ^ 320 * (a.l5.toNat : ℤ)))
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
        ⟨{ s with regs := regs', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 126)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 68)⟩ := by
  have ha0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  have hkh : (p2hProg base).IsInfixAt prog (k + 68) :=
    isInfixAt_slice (m := 68) (len := 8) (by rw [sqrAdxProg_len]; decide) rfl hk
  rw [show k + 68 = (k + 68) + 0 from rfl]

  refine step_xorl_self (get_len (p2hProg_len base) hkh (by decide) rfl) ?_
  intro st0 hcf0 hof0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_len (p2hProg_len base) hkh (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulxq_rr (get_len (p2hProg_len base) hkh (by decide) rfl) ?_
  intro w0 p0h hm0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm0 ⊢
  refine step_mov_mr_owned (get_len (p2hProg_len base) hkh (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hmem) ?_
  intro m0 hm0_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm (get_len (p2hProg_len base) hkh (by decide) rfl) (val := t1)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hm0_) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adcxq_rr (get_len (p2hProg_len base) hkh (by decide) rfl) ?_
  intro d0 c0 st1 hcf1 hof1 hd0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hd0 ⊢
  refine step_adoxq_rr (get_len (p2hProg_len base) hkh (by decide) rfl) ?_
  intro w1 o0 st2 hcf2 hof2 hw1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw1 ⊢
  refine step_mov_mr (get_len (p2hProg_len base) hkh (by decide) rfl) (old := t1)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hm0_) ?_
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_sqr_diag_adx (isInfixAt_slice (m := 76) (len := 10) (by rw [sqrAdxProg_len]; decide) (sl_d1 base) hk)
    (v_lo := t2) (v_hi := t3)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by exact sep_mp (by sep_ac) hm1_) ?_
  intro g1 sg1 m2 w2 w3 c1 o1 hcg1 hog1 hfg1 hm2 hdiag1
  have hg1_sp : g1.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (hfg1 .rsp (by decide) (by decide) (by decide) (by decide))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_sqr_diag_adx (isInfixAt_slice (m := 86) (len := 10) (by rw [sqrAdxProg_len]; decide) (sl_d2 base) hk)
    (v_lo := t4) (v_hi := t5)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by rw [hg1_sp]; exact sep_mp (by sep_ac) hm2) ?_
  intro g2 sg2 m3 w4 w5 c2 o2 hcg2 hog2 hfg2 hm3 hdiag2
  have hg2_sp : g2.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by
    change g2.get64 .rsp = s.regs.rsp.toBitVec
    rw [hfg2 .rsp (by decide) (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg1_sp)
  rw [hg1_sp] at hm3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_sqr_diag_adx (isInfixAt_slice (m := 96) (len := 10) (by rw [sqrAdxProg_len]; decide) (sl_d3 base) hk)
    (v_lo := t6) (v_hi := t7)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by rw [hg2_sp]; exact sep_mp (by sep_ac) hm3) ?_
  intro g3 sg3 m4 w6 w7 c3 o3 hcg3 hog3 hfg3 hm4 hdiag3
  have hg3_sp : g3.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by
    change g3.get64 .rsp = s.regs.rsp.toBitVec
    rw [hfg3 .rsp (by decide) (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg2_sp)
  rw [hg2_sp] at hm4
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_sqr_diag_adx (isInfixAt_slice (m := 106) (len := 10) (by rw [sqrAdxProg_len]; decide) (sl_d4 base) hk)
    (v_lo := t8) (v_hi := t9)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by rw [hg3_sp]; exact sep_mp (by sep_ac) hm4) ?_
  intro g4 sg4 m5 w8 w9 c4 o4 hcg4 hog4 hfg4 hm5 hdiag4
  have hg4_sp : g4.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by
    change g4.get64 .rsp = s.regs.rsp.toBitVec
    rw [hfg4 .rsp (by decide) (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg3_sp)
  have hg4_di : g4.rdi = s.regs.rdi := UInt64.eq_of_toBitVec_eq (by
    change g4.get64 .rdi = s.regs.rdi.toBitVec
    rw [hfg4 .rdi (by decide) (by decide) (by decide) (by decide),
        hfg3 .rdi (by decide) (by decide) (by decide) (by decide),
        hfg2 .rdi (by decide) (by decide) (by decide) (by decide),
        hfg1 .rdi (by decide) (by decide) (by decide) (by decide)]; rfl)
  have hg4_bp : g4.rbp = s.regs.rbp := UInt64.eq_of_toBitVec_eq (by
    change g4.get64 .rbp = s.regs.rbp.toBitVec
    rw [hfg4 .rbp (by decide) (by decide) (by decide) (by decide),
        hfg3 .rbp (by decide) (by decide) (by decide) (by decide),
        hfg2 .rbp (by decide) (by decide) (by decide) (by decide),
        hfg1 .rbp (by decide) (by decide) (by decide) (by decide)]; rfl)
  rw [hg3_sp] at hm5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  have hkt : (p2tProg base).IsInfixAt prog (k + 116) :=
    isInfixAt_slice (m := 116) (len := 10) (by rw [sqrAdxProg_len]; decide) rfl hk
  rw [show k + 116 = (k + 116) + 0 from rfl]
  refine step_mov_rr (get_len (p2tProg_len base) hkt (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulxq_rr (get_len (p2tProg_len base) hkt (by decide) rfl) ?_
  intro p5l p5h hm5_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm5_ ⊢
  refine step_mov_rm (get_len (p2tProg_len base) hkt (by decide) rfl) (val := t10)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆ Word64At (sp + (64 + base).toBitVec) w8 ⋆
          Word64At (sp + (72 + base).toBitVec) w9 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hg4_sp]; exact sep_mp (by sep_ac) hm5) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adcxq_rr (get_len (p2tProg_len base) hkt (by decide) rfl) ?_
  intro d10 c5 st3 hcf3 hof3 hd10; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hd10 ⊢
  refine step_adoxq_rr (get_len (p2tProg_len base) hkt (by decide) rfl) ?_
  intro w10 o5 st4 hcf4 hof4 hw10; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw10 ⊢
  refine step_mov_mr (get_len (p2tProg_len base) hkt (by decide) rfl) (old := t10)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆ Word64At (sp + (64 + base).toBitVec) w8 ⋆
          Word64At (sp + (72 + base).toBitVec) w9 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hg4_sp]; exact sep_mp (by sep_ac) hm5) ?_
  intro m6 hm6; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm6; rw [hg4_sp] at hm6
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_ri (get_len (p2tProg_len base) hkt (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adcxq_rr (get_len (p2tProg_len base) hkt (by decide) rfl) ?_
  intro d11 c6 st5 hcf5 hof5 hd11; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hd11 ⊢
  refine step_adoxq_rr (get_len (p2tProg_len base) hkt (by decide) rfl) ?_
  intro w11 o6 st6 _ _ hw11; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hw11 ⊢
  refine step_mov_mr_owned (get_len (p2tProg_len base) hkt (by decide) rfl)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆ Word64At (sp + (64 + base).toBitVec) w8 ⋆
          Word64At (sp + (72 + base).toBitVec) w9 ⋆ Word64At (sp + (80 + base).toBitVec) w10 ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hg4_sp]; exact sep_mp (by sep_ac) hm6) ?_
  intro m7 hm7; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm7; rw [hg4_sp] at hm7
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  have hg1_8  : g1.get64 .r8  = a.l2 := by rw [hfg1 .r8  (by decide) (by decide) (by decide) (by decide)]; exact ha2
  have hg2_9  : g2.get64 .r9  = a.l3 := by rw [hfg2 .r9  (by decide) (by decide) (by decide) (by decide), hfg1 .r9  (by decide) (by decide) (by decide) (by decide)]; exact ha3
  have hg3_10 : g3.get64 .r10 = a.l4 := by rw [hfg3 .r10 (by decide) (by decide) (by decide) (by decide), hfg2 .r10 (by decide) (by decide) (by decide) (by decide), hfg1 .r10 (by decide) (by decide) (by decide) (by decide)]; exact ha4
  have hg4_11 : g4.r11.toBitVec = a.l5 := by
    change g4.get64 .r11 = a.l5
    rw [hfg4 .r11 (by decide) (by decide) (by decide) (by decide),
        hfg3 .r11 (by decide) (by decide) (by decide) (by decide),
        hfg2 .r11 (by decide) (by decide) (by decide) (by decide),
        hfg1 .r11 (by decide) (by decide) (by decide) (by decide)]; exact ha5
  rw [ha0] at hm0; rw [hcf0] at hd0; rw [hof1, hof0] at hw1
  dsimp only [Reg64s.get64] at hdiag1; rw [ha1, hcf2, hcf1, hof2] at hdiag1
  rw [hg1_8, hcg1, hog1] at hdiag2
  rw [hg2_9, hcg2, hog2] at hdiag3
  rw [hg3_10, hcg3, hog3] at hdiag4
  rw [hg4_11] at hm5_; rw [hcg4] at hd10; rw [hof3, hog4] at hw10
  rw [hcf4, hcf3] at hd11; rw [hof5, hof4] at hw11
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_int64_toBitVec,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, zero_add] at hd0 hw1 hd11
  rw [ite_pow64 c0] at hd0; rw [ite_pow64 o0] at hw1
  rw [ite_pow64 c5] at hd10; rw [ite_pow64 o5] at hw10
  let outN := w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
    2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * w6.toNat + 2 ^ 448 * w7.toNat +
    2 ^ 512 * w8.toNat + 2 ^ 576 * w9.toNat + 2 ^ 640 * w10.toNat + 2 ^ 704 * w11.toNat
  have hlt : a.toNat * a.toNat < 2 ^ 768 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt a.toNat_lt a.toNat_lt) (by norm_num)
  rw [ite_pow64 c6] at hd11; rw [ite_pow64 o6] at hw11
  have hc6 : (if c6 then ((2 ^ 768 : ℕ) : ℤ) else 0) = 2 ^ 768 * (if c6 then (1 : ℤ) else 0) := by cases c6 <;> simp
  have ho6 : (if o6 then ((2 ^ 768 : ℕ) : ℤ) else 0) = 2 ^ 768 * (if o6 then (1 : ℤ) else 0) := by cases o6 <;> simp
  have heq : (outN : ℤ) + (if c6 then ((2 ^ 768 : ℕ) : ℤ) else 0) +
      (if o6 then ((2 ^ 768 : ℕ) : ℤ) else 0) = ((a.toNat * a.toNat : ℕ) : ℤ) := by
    rw [hc6, ho6]; dsimp only [outN, Limbs6.toNat]; push_cast
    linear_combination hm0 + 2 ^ 64 * (hd0 + hw1) +
      2 ^ 128 * hdiag1 + 2 ^ 256 * hdiag2 + 2 ^ 384 * hdiag3 + 2 ^ 512 * hdiag4 +
      2 ^ 640 * (hm5_ + hd10 + hw10) + 2 ^ 704 * (hd11 + hw11) + 2 * hupper
  have hclean := no_ov2 heq hlt
  refine hcont _ st6 m7 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 hg4_sp hg4_di hg4_bp
    (sep_mp (by sep_ac) hm7) (by dsimp only [outN] at hclean; push_cast at hclean; exact hclean)

end P384.SqrMontADXSq
