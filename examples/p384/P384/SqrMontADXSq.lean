import P384.AsmC
import P384.MontSep
import Kraken.SeparationTactics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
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

def sqrAdxProg (base : Int64) : Program :=
  shiftRsp base ((AsmC.ord_sqr_mont_adx.drop 19).take 126)

theorem sqrAdxProg_ord : sqrAdxProg 0 = (AsmC.ord_sqr_mont_adx.drop 19).take 126 := rfl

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

abbrev p1r0Prog  (base : Int64) : Program := (sqrAdxProg base).take 13
abbrev p1r1Prog  (base : Int64) : Program := ((sqrAdxProg base).drop 13).take 19
abbrev p1r2Prog  (base : Int64) : Program := ((sqrAdxProg base).drop 32).take 16
abbrev p1r34Prog (base : Int64) : Program := ((sqrAdxProg base).drop 48).take 20
abbrev p2Prog    (base : Int64) : Program := (sqrAdxProg base).drop 68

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

private theorem sqrDiagAdx_spec {L : Labels} {reg : Reg64} {off_lo off_hi : Int64}
    [WellFormedLayout (sqrDiagAdxProg reg off_lo off_hi)]
    (v_lo v_hi : BitVec 64) (R : DataMem → Prop) :
    FragmentSpec (sqrDiagAdxProg reg off_lo off_hi)
      (fun s =>
        s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + off_lo.toBitVec) v_lo ⋆
                  Word64At (s.regs.rsp.toBitVec + off_hi.toBitVec) v_hi ⋆ R)
      (fun s s' =>
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → s'.regs.get64 r = s.regs.get64 r) ∧
        ∃ w_lo w_hi : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + off_lo.toBitVec) w_lo ⋆
                      Word64At (s.regs.rsp.toBitVec + off_hi.toBitVec) w_hi ⋆ R) ∧
          (w_lo.toNat : ℤ) + 2 ^ 64 * (w_hi.toNat : ℤ) +
              2 ^ 128 * (if s'.status.cf then (1 : ℤ) else 0) +
              2 ^ 128 * (if s'.status.of then (1 : ℤ) else 0) =
            2 * ((v_lo.toNat : ℤ) + 2 ^ 64 * (v_hi.toNat : ℤ)) +
              ((s.regs.get64 reg).toNat : ℤ) * ((s.regs.get64 reg).toNat : ℤ) +
              (if s.status.cf then 1 else 0) + (if s.status.of then 1 else 0)) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
  set sp := s.regs.rsp.toBitVec
  refine step_mov_rr rfl ?_
  refine step_mulxq_rr rfl ?_
  intro plo phi hmul; dsimp only [] at hmul ⊢; rw [get64_set64_self] at hmul
  have hrsp1 : (((s.regs.set64 .rdx (s.regs.get64 reg)).set64 .rax plo).set64 .rcx phi).get64 .rsp = sp := rfl
  refine step_mov_rm rfl (val := v_lo)
    (R := Word64At (sp + off_hi.toBitVec) v_hi ⋆ R) ?_ ?_
  · rw [hrsp1]; ecancel using hmem
  dsimp only []
  refine step_adcxq_rr rfl ?_
  intro d0 cf1 st1 hcf1 hof1 hd0; dsimp only [] at hd0 ⊢; rw [get64_set64_self] at hd0
  refine step_adoxq_rr rfl ?_
  intro w_lo of1 st2 hcf2 hof2 hw0; dsimp only [] at hw0 ⊢
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_self, get64_set64_self, hof1] at hw0
  refine step_mov_mr rfl (old := v_lo)
    (R := Word64At (sp + off_hi.toBitVec) v_hi ⋆ R) ?_ ?_
  · change s.dmem =⋆ Word64At (sp + off_lo.toBitVec) v_lo ⋆ _; ecancel using hmem
  intro m1 hm1; dsimp only []
  have hm1' : m1 =⋆ Word64At (sp + off_lo.toBitVec) w_lo ⋆ Word64At (sp + off_hi.toBitVec) v_hi ⋆ R := by
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1
    ecancel using hm1
  refine step_mov_rm rfl (val := v_hi)
    (R := Word64At (sp + off_lo.toBitVec) w_lo ⋆ R) ?_ ?_
  · change m1 =⋆ Word64At (sp + off_hi.toBitVec) v_hi ⋆ _; ecancel using hm1'
  dsimp only []
  refine step_adcxq_rr rfl ?_
  intro d1 cf2 st3 hcf3 hof3 hd1; dsimp only [] at hd1 ⊢
  rw [get64_set64_self, hcf2, hcf1] at hd1
  refine step_adoxq_rr rfl ?_
  intro w_hi of2 st4 hcf4 hof4 hw1; dsimp only [] at hw1 ⊢
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_self, get64_set64_self, hof3, hof2] at hw1
  refine step_mov_mr rfl (old := v_hi)
    (R := Word64At (sp + off_lo.toBitVec) w_lo ⋆ R) ?_ ?_
  · change m1 =⋆ Word64At (sp + off_hi.toBitVec) v_hi ⋆ _; ecancel using hm1'
  intro m2 hm2; dsimp only []
  have hm2' : m2 =⋆ Word64At (sp + off_lo.toBitVec) w_lo ⋆ Word64At (sp + off_hi.toBitVec) w_hi ⋆ R := by
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2
    ecancel using hm2
  rw [ite_pow64 cf1] at hd0; rw [ite_pow64 of1] at hw0
  rw [ite_pow64 cf2] at hd1; rw [ite_pow64 of2] at hw1
  refine Eventually.done _ ⟨rfl, rfl, rfl, ?_, w_lo, w_hi, hm2', ?_⟩
  · intro r h0 h1 h2 h3
    rw [get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm,
        get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm,
        get64_set64_ne _ h2.symm, get64_set64_ne _ h0.symm, get64_set64_ne _ h3.symm]
  · rw [hcf4.trans hcf3, hof4]
    linear_combination hw0 + hd0 + 2 ^ 64 * (hw1 + hd1) + hmul

theorem sqr_adx_p1_r0_spec {L : Labels} {base : Int64} [WellFormedLayout (p1r0Prog base)]
    (a : Limbs6) (R : DataMem → Prop) :
    FragmentSpec (p1r0Prog base)
      (fun s =>
        RegLimbs s.regs = a ∧
        (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (8 + base).toBitVec) ⋆
                   Owned 8 (s.regs.rsp.toBitVec + (16 + base).toBitVec) ⋆ R))
      (fun s s' =>
        RegLimbs s'.regs = a ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ t1 t2 : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) t1 ⋆
                      Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) t2 ⋆ R) ∧
          (t1.toNat : ℤ) + 2 ^ 64 * (t2.toNat : ℤ) + 2 ^ 128 * (s'.regs.r12.toBitVec.toNat : ℤ) +
              2 ^ 192 * (s'.regs.r13.toBitVec.toNat : ℤ) + 2 ^ 256 * (s'.regs.rsi.toBitVec.toNat : ℤ) +
              2 ^ 320 * (s'.regs.rbx.toBitVec.toNat : ℤ) =
            (a.l0.toNat : ℤ) * ((a.l1.toNat : ℤ) + 2 ^ 64 * (a.l2.toNat : ℤ) +
              2 ^ 128 * (a.l3.toNat : ℤ) + 2 ^ 192 * (a.l4.toNat : ℤ) + 2 ^ 256 * (a.l5.toNat : ℤ))) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hreg, hmem⟩ => by
  have ha0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mulxq_rr rfl ?_
  intro t1 p1h hm1; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1 ⊢
  refine step_mov_mr_owned rfl
    (R := Owned 8 (sp + (16 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hmem
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  refine step_mulxq_rr rfl ?_
  intro p2l p2h hm2; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2 ⊢
  refine step_add_rr rfl ?_
  intro t2 c1 st1 hst1 ht2; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at ht2 ⊢
  refine step_mulxq_rr rfl ?_
  intro p3l p3h hm3; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm3 ⊢
  refine step_adc_rr rfl ?_
  intro u2 c2 st2 hst2 hu2; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hu2 ⊢
  refine step_mulxq_rr rfl ?_
  intro p4l p4h hm4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm4 ⊢
  refine step_adc_rr rfl ?_
  intro u3 c3 st3 hst3 hu3; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hu3 ⊢
  refine step_mulxq_rr rfl ?_
  intro p5l p5h hm5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm5 ⊢
  refine step_adc_rr rfl ?_
  intro u4 c4 st4 hst4 hu4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hu4 ⊢
  refine step_adc_ri0 rfl ?_
  intro u5 c5 st5 hst5 hu5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hu5 ⊢
  refine step_mov_mr_owned rfl
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hm1_
  intro m2 hm2_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2_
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
  refine Eventually.done _ ⟨rfl, hreg, rfl, rfl, rfl, rfl, rfl, t1, t2, by ecancel using hm2_, ?_⟩
  dsimp only [UInt64.toBitVec_ofBitVec]
  dsimp only [outN, bndN] at hclean; push_cast at hclean; exact hclean

theorem sqr_adx_p1_r1_spec {L : Labels} {base : Int64} [WellFormedLayout (p1r1Prog base)]
    (a : Limbs6) (R : DataMem → Prop) :
    FragmentSpec (p1r1Prog base)
      (fun s =>
        RegLimbs s.regs = a ∧
        (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (24 + base).toBitVec) ⋆
                   Owned 8 (s.regs.rsp.toBitVec + (32 + base).toBitVec) ⋆ R))
      (fun s s' =>
        RegLimbs s'.regs = a ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ t3 t4 : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) t3 ⋆
                      Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) t4 ⋆ R) ∧
          (t3.toNat : ℤ) + 2 ^ 64 * (t4.toNat : ℤ) + 2 ^ 128 * (s'.regs.rsi.toBitVec.toNat : ℤ) +
              2 ^ 192 * (s'.regs.rbx.toBitVec.toNat : ℤ) + 2 ^ 256 * (s'.regs.r12.toBitVec.toNat : ℤ) =
            (s.regs.r12.toBitVec.toNat : ℤ) + 2 ^ 64 * (s.regs.r13.toBitVec.toNat : ℤ) +
            2 ^ 128 * (s.regs.rsi.toBitVec.toNat : ℤ) + 2 ^ 192 * (s.regs.rbx.toBitVec.toNat : ℤ) +
            (a.l1.toNat : ℤ) * ((a.l2.toNat : ℤ) + 2 ^ 64 * (a.l3.toNat : ℤ) +
              2 ^ 128 * (a.l4.toNat : ℤ) + 2 ^ 192 * (a.l5.toNat : ℤ))) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hreg, hmem⟩ => by
  have ha1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  set u2 := s.regs.r12.toBitVec
  set u3 := s.regs.r13.toBitVec
  set u4 := s.regs.rsi.toBitVec
  set u5 := s.regs.rbx.toBitVec
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_xorl_self rfl ?_
  intro st0 hcf0 hof0; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mulxq_rr rfl ?_
  intro p2l p2h hm2; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2 ⊢
  refine step_adcxq_rr rfl ?_
  intro t3 c1 st1 hcf1 hof1 ht3; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at ht3 ⊢
  refine step_adoxq_rr rfl ?_
  intro w3 o1 st2 hcf2 hof2 hw3; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw3 ⊢
  refine step_mulxq_rr rfl ?_
  intro p3l p3h hm3; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm3 ⊢
  refine step_adcxq_rr rfl ?_
  intro t4 c2 st3 hcf3 hof3 ht4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at ht4 ⊢
  refine step_adoxq_rr rfl ?_
  intro w4 o2 st4 hcf4 hof4 hw4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw4 ⊢
  refine step_mulxq_rr rfl ?_
  intro p4l p4h hm4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm4 ⊢
  refine step_adcxq_rr rfl ?_
  intro v4 c3 st5 hcf5 hof5 hv4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hv4 ⊢
  refine step_adoxq_rr rfl ?_
  intro w5 o3 st6 hcf6 hof6 hw5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw5 ⊢
  refine step_mulxq_rr rfl ?_
  intro p5l p5h hm5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm5 ⊢
  refine step_adcxq_rr rfl ?_
  intro v5 c4 st7 hcf7 hof7 hv5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hv5 ⊢
  refine step_movl_ri rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_adoxq_rr rfl ?_
  intro w6 o4 st8 hcf8 hof8 hw6; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw6 ⊢
  refine step_adc_ri0 rfl ?_
  intro v6 c5 st9 hcf9 hv6; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hv6 ⊢
  refine step_mov_mr_owned rfl
    (R := Owned 8 (sp + (32 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hmem
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  refine step_mov_mr_owned rfl
    (R := Word64At (sp + (24 + base).toBitVec) t3 ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hm1_
  intro m2 hm2_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2_
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  rw [ha1, ha2] at hm2; rw [ha1, ha3] at hm3; rw [ha1, ha4] at hm4; rw [ha1, ha5] at hm5
  rw [hcf0] at ht3; rw [hof1, hof0] at hw3
  rw [hcf2, hcf1] at ht4; rw [hof3, hof2] at hw4
  rw [hcf4, hcf3] at hv4; rw [hof5, hof4] at hw5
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
  refine Eventually.done _ ⟨rfl, hreg, rfl, rfl, rfl, rfl, rfl, t3, t4, by ecancel using hm2_, ?_⟩
  dsimp only [UInt64.toBitVec_ofBitVec]
  dsimp only [outN, bndN] at hclean; push_cast at hclean; exact hclean

theorem sqr_adx_p1_r2_spec {L : Labels} {base : Int64} [WellFormedLayout (p1r2Prog base)]
    (a : Limbs6) (R : DataMem → Prop) :
    FragmentSpec (p1r2Prog base)
      (fun s =>
        RegLimbs s.regs = a ∧
        (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (40 + base).toBitVec) ⋆
                   Owned 8 (s.regs.rsp.toBitVec + (48 + base).toBitVec) ⋆ R))
      (fun s s' =>
        RegLimbs s'.regs = a ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ t5 t6 : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) t5 ⋆
                      Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) t6 ⋆ R) ∧
          (t5.toNat : ℤ) + 2 ^ 64 * (t6.toNat : ℤ) + 2 ^ 128 * (s'.regs.r12.toBitVec.toNat : ℤ) +
              2 ^ 192 * (s'.regs.rsi.toBitVec.toNat : ℤ) =
            (s.regs.rsi.toBitVec.toNat : ℤ) + 2 ^ 64 * (s.regs.rbx.toBitVec.toNat : ℤ) +
            2 ^ 128 * (s.regs.r12.toBitVec.toNat : ℤ) +
            (a.l2.toNat : ℤ) * ((a.l3.toNat : ℤ) + 2 ^ 64 * (a.l4.toNat : ℤ) + 2 ^ 128 * (a.l5.toNat : ℤ))) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hreg, hmem⟩ => by
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  set v4 := s.regs.rsi.toBitVec
  set v5 := s.regs.rbx.toBitVec
  set v6 := s.regs.r12.toBitVec
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_xorl_self rfl ?_
  intro st0 hcf0 hof0; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mulxq_rr rfl ?_
  intro p3l p3h hm3; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm3 ⊢
  refine step_adcxq_rr rfl ?_
  intro t5 c1 st1 hcf1 hof1 ht5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at ht5 ⊢
  refine step_adoxq_rr rfl ?_
  intro w5 o1 st2 hcf2 hof2 hw5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw5 ⊢
  refine step_mulxq_rr rfl ?_
  intro p4l p4h hm4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm4 ⊢
  refine step_adcxq_rr rfl ?_
  intro t6 c2 st3 hcf3 hof3 ht6; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at ht6 ⊢
  refine step_adoxq_rr rfl ?_
  intro w6 o2 st4 hcf4 hof4 hw6; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw6 ⊢
  refine step_mulxq_rr rfl ?_
  intro p5l p5h hm5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm5 ⊢
  refine step_adcxq_rr rfl ?_
  intro q6 c3 st5 hcf5 hof5 hq6; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hq6 ⊢
  refine step_movl_ri rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_adoxq_rr rfl ?_
  intro w7 o3 st6 hcf6 hof6 hw7; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw7 ⊢
  refine step_adc_ri0 rfl ?_
  intro q7 c4 st7 hcf7 hq7; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hq7 ⊢
  refine step_mov_mr_owned rfl
    (R := Owned 8 (sp + (48 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hmem
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  refine step_mov_mr_owned rfl
    (R := Word64At (sp + (40 + base).toBitVec) t5 ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hm1_
  intro m2 hm2_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2_
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  rw [ha2, ha3] at hm3; rw [ha2, ha4] at hm4; rw [ha2, ha5] at hm5
  rw [hcf0] at ht5; rw [hof1, hof0] at hw5
  rw [hcf2, hcf1] at ht6; rw [hof3, hof2] at hw6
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
  refine Eventually.done _ ⟨rfl, hreg, rfl, rfl, rfl, rfl, rfl, t5, t6, by ecancel using hm2_, ?_⟩
  dsimp only [UInt64.toBitVec_ofBitVec]
  dsimp only [outN, bndN] at hclean; push_cast at hclean; exact hclean

theorem sqr_adx_p1_r34_spec {L : Labels} {base : Int64} [WellFormedLayout (p1r34Prog base)]
    (a : Limbs6) (R : DataMem → Prop) :
    FragmentSpec (p1r34Prog base)
      (fun s =>
        RegLimbs s.regs = a ∧
        (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (56 + base).toBitVec) ⋆
                   Owned 8 (s.regs.rsp.toBitVec + (64 + base).toBitVec) ⋆
                   Owned 8 (s.regs.rsp.toBitVec + (72 + base).toBitVec) ⋆
                   Owned 8 (s.regs.rsp.toBitVec + (80 + base).toBitVec) ⋆ R))
      (fun s s' =>
        RegLimbs s'.regs = a ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ t7 t8 t9 t10 : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) t7 ⋆
                      Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) t8 ⋆
                      Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) t9 ⋆
                      Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) t10 ⋆ R) ∧
          (t7.toNat : ℤ) + 2 ^ 64 * (t8.toNat : ℤ) + 2 ^ 128 * (t9.toNat : ℤ) + 2 ^ 192 * (t10.toNat : ℤ) =
            (s.regs.r12.toBitVec.toNat : ℤ) + 2 ^ 64 * (s.regs.rsi.toBitVec.toNat : ℤ) +
            (a.l3.toNat : ℤ) * ((a.l4.toNat : ℤ) + 2 ^ 64 * (a.l5.toNat : ℤ)) +
            2 ^ 128 * (a.l4.toNat : ℤ) * (a.l5.toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hreg, hmem⟩ => by
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  set q6 := s.regs.r12.toBitVec
  set q7 := s.regs.rsi.toBitVec
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_xorl_self rfl ?_
  intro st0 hcf0 hof0; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mulxq_rr rfl ?_
  intro p4l p4h hm4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm4 ⊢
  refine step_adcxq_rr rfl ?_
  intro t7 c1 st1 hcf1 hof1 ht7; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at ht7 ⊢
  refine step_adoxq_rr rfl ?_
  intro w7 o1 st2 hcf2 hof2 hw7; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw7 ⊢
  refine step_mulxq_rr rfl ?_
  intro p5l p5h hm5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm5 ⊢
  refine step_adcxq_rr rfl ?_
  intro t8 c2 st3 hcf3 hof3 ht8; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at ht8 ⊢
  refine step_movl_ri rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_adoxq_rr rfl ?_
  intro w8 o2 st4 hcf4 hof4 hw8; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw8 ⊢
  refine step_adc_ri0 rfl ?_
  intro z8 c3 st5 hcf5 hz8; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hz8 ⊢
  refine step_mov_mr_owned rfl
    (R := Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hmem
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  refine step_mov_mr_owned rfl
    (R := Word64At (sp + (56 + base).toBitVec) t7 ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hm1_
  intro m2 hm2_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2_
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_xorl_self rfl ?_
  intro st6 hcf6 _; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mulxq_rr rfl ?_
  intro p9l p9h hm9; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm9 ⊢
  refine step_adcxq_rr rfl ?_
  intro t9 c4 st7 hcf7 _ ht9; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at ht9 ⊢
  refine step_adc_ri0 rfl ?_
  intro t10 c5 st8 _ ht10; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at ht10 ⊢
  refine step_mov_mr_owned rfl
    (R := Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hm2_
  intro m3 hm3_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm3_
  refine step_mov_mr_owned rfl
    (R := Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hm3_
  intro m4 hm4_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm4_
  rw [ha3, ha4] at hm4; rw [ha3, ha5] at hm5; rw [ha4, ha5] at hm9
  rw [hcf0] at ht7; rw [hof1, hof0] at hw7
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
  refine Eventually.done _ ⟨rfl, hreg, rfl, rfl, rfl, rfl, rfl, t7, t8, t9, t10, by ecancel using hm4_, ?_⟩
  linear_combination hr3 + 2 ^ 128 * hr4

theorem sqr_adx_phase2_spec {L : Labels} {base : Int64} [WellFormedLayout (p2Prog base)]
    (a : Limbs6) (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : BitVec 64) (R : DataMem → Prop)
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
      2 ^ 256 * (a.l4.toNat : ℤ) * (2 ^ 320 * (a.l5.toNat : ℤ))) :
    FragmentSpec (p2Prog base)
      (fun s =>
        RegLimbs s.regs = a ∧
        (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (0 + base).toBitVec) ⋆
          Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) t1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) t2 ⋆
          Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) t3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) t4 ⋆
          Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) t5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) t6 ⋆
          Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) t7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) t8 ⋆
          Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) t9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) t10 ⋆
          Owned 8 (s.regs.rsp.toBitVec + (88 + base).toBitVec) ⋆ R))
      (fun s s' =>
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (0 + base).toBitVec) w0 ⋆ Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) w1 ⋆
                      Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) w2 ⋆ Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) w3 ⋆
                      Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) w4 ⋆ Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) w5 ⋆
                      Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) w6 ⋆ Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) w7 ⋆
                      Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) w8 ⋆ Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) w9 ⋆
                      Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) w10 ⋆ Word64At (s.regs.rsp.toBitVec + (88 + base).toBitVec) w11 ⋆ R) ∧
          (w0.toNat : ℤ) + 2 ^ 64 * (w1.toNat : ℤ) + 2 ^ 128 * (w2.toNat : ℤ) +
              2 ^ 192 * (w3.toNat : ℤ) + 2 ^ 256 * (w4.toNat : ℤ) + 2 ^ 320 * (w5.toNat : ℤ) +
              2 ^ 384 * (w6.toNat : ℤ) + 2 ^ 448 * (w7.toNat : ℤ) + 2 ^ 512 * (w8.toNat : ℤ) +
              2 ^ 576 * (w9.toNat : ℤ) + 2 ^ 640 * (w10.toNat : ℤ) + 2 ^ 704 * (w11.toNat : ℤ) =
            ((a.toNat * a.toNat : ℕ) : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hreg, hmem⟩ => by
  have ha0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  refine step_xorl_self rfl ?_
  intro st0 hcf0 hof0; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mulxq_rr rfl ?_
  intro w0 p0h hm0; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0 ⊢
  refine step_mov_mr_owned rfl
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hmem
  intro m0 hm0_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0_
  refine step_mov_rm rfl (val := t1)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hm0_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_adcxq_rr rfl ?_
  intro d0 c0 st1 hcf1 hof1 hd0; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hd0 ⊢
  refine step_adoxq_rr rfl ?_
  intro w1 o0 st2 hcf2 hof2 hw1; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw1 ⊢
  refine step_mov_mr rfl (old := t1)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
          Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; ecancel using hm0_
  intro m1 hm1_; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1_
  rw [ha0] at hm0; rw [hcf0] at hd0; rw [hof1, hof0] at hw1
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hd0 hw1
  rw [ite_pow64 c0] at hd0; rw [ite_pow64 o0] at hw1
  have hhead : (w0.toNat : ℤ) + 2 ^ 64 * (w1.toNat : ℤ) +
      2 ^ 128 * (if st2.cf then (1 : ℤ) else 0) +
      2 ^ 128 * (if st2.of then (1 : ℤ) else 0) =
    (a.l0.toNat : ℤ) * (a.l0.toNat : ℤ) + 2 ^ 64 * (2 * (t1.toNat : ℤ)) := by
    rw [hcf2.trans hcf1, hof2]
    linear_combination hm0 + 2 ^ 64 * (hd0 + hw1)
  kfrag
    (sqrDiagAdx_spec (reg := .r15) (off_lo := 16 + base) (off_hi := 24 + base) t2 t3
      (Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆
       Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
       Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
       Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R))
    (by ecancel using hm1_)
  rintro s1 ⟨hdf1, hzm1, hfg1, w2, w3, hm1, hdiag1⟩
  have hg1_sp : s1.regs.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by
    change s1.regs.get64 .rsp = s.regs.rsp.toBitVec
    rw [hfg1 .rsp (by decide) (by decide) (by decide) (by decide)]; rfl)
  kfrag
    (sqrDiagAdx_spec (reg := .r8) (off_lo := 32 + base) (off_hi := 40 + base) t4 t5
      (Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
       Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
       Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
       Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R))
    (by rw [hg1_sp]; ecancel using hm1)
  rintro s2 ⟨hdf2, hzm2, hfg2, w4, w5, hm2, hdiag2⟩
  have hg2_sp : s2.regs.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by
    change s2.regs.get64 .rsp = s.regs.rsp.toBitVec
    rw [hfg2 .rsp (by decide) (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg1_sp)
  rw [hg1_sp] at hm2
  kfrag
    (sqrDiagAdx_spec (reg := .r9) (off_lo := 48 + base) (off_hi := 56 + base) t6 t7
      (Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
       Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
       Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆
       Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R))
    (by rw [hg2_sp]; ecancel using hm2)
  rintro s3 ⟨hdf3, hzm3, hfg3, w6, w7, hm3, hdiag3⟩
  have hg3_sp : s3.regs.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by
    change s3.regs.get64 .rsp = s.regs.rsp.toBitVec
    rw [hfg3 .rsp (by decide) (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg2_sp)
  rw [hg2_sp] at hm3
  kfrag
    (sqrDiagAdx_spec (reg := .r10) (off_lo := 64 + base) (off_hi := 72 + base) t8 t9
      (Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
       Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
       Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆
       Word64At (sp + (80 + base).toBitVec) t10 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R))
    (by rw [hg3_sp]; ecancel using hm3)
  rintro s4 ⟨hdf4, hzm4, hfg4, w8, w9, hm4, hdiag4⟩
  have hg4_sp : s4.regs.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (by
    change s4.regs.get64 .rsp = s.regs.rsp.toBitVec
    rw [hfg4 .rsp (by decide) (by decide) (by decide) (by decide)]; exact congrArg UInt64.toBitVec hg3_sp)
  have hg4_di : s4.regs.rdi = s.regs.rdi := UInt64.eq_of_toBitVec_eq (by
    change s4.regs.get64 .rdi = s.regs.rdi.toBitVec
    rw [hfg4 .rdi (by decide) (by decide) (by decide) (by decide),
        hfg3 .rdi (by decide) (by decide) (by decide) (by decide),
        hfg2 .rdi (by decide) (by decide) (by decide) (by decide),
        hfg1 .rdi (by decide) (by decide) (by decide) (by decide)]; rfl)
  have hg4_bp : s4.regs.rbp = s.regs.rbp := UInt64.eq_of_toBitVec_eq (by
    change s4.regs.get64 .rbp = s.regs.rbp.toBitVec
    rw [hfg4 .rbp (by decide) (by decide) (by decide) (by decide),
        hfg3 .rbp (by decide) (by decide) (by decide) (by decide),
        hfg2 .rbp (by decide) (by decide) (by decide) (by decide),
        hfg1 .rbp (by decide) (by decide) (by decide) (by decide)]; rfl)
  rw [hg3_sp] at hm4
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mulxq_rr rfl ?_
  intro p5l p5h hm5_; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm5_ ⊢
  refine step_mov_rm rfl (val := t10)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆ Word64At (sp + (64 + base).toBitVec) w8 ⋆
          Word64At (sp + (72 + base).toBitVec) w9 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; rw [hg4_sp]; ecancel using hm4
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_adcxq_rr rfl ?_
  intro d10 c5 st3 hcf3 hof3 hd10; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hd10 ⊢
  refine step_adoxq_rr rfl ?_
  intro w10 o5 st4 hcf4 hof4 hw10; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw10 ⊢
  refine step_mov_mr rfl (old := t10)
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆ Word64At (sp + (64 + base).toBitVec) w8 ⋆
          Word64At (sp + (72 + base).toBitVec) w9 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; rw [hg4_sp]; ecancel using hm4
  intro m6 hm6; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm6; rw [hg4_sp] at hm6
  refine step_mov_ri rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_adcxq_rr rfl ?_
  intro d11 c6 st5 hcf5 hof5 hd11; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hd11 ⊢
  refine step_adoxq_rr rfl ?_
  intro w11 o6 st6 _ _ hw11; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hw11 ⊢
  refine step_mov_mr_owned rfl
    (R := Word64At (sp + (0 + base).toBitVec) w0 ⋆ Word64At (sp + (8 + base).toBitVec) w1 ⋆ Word64At (sp + (16 + base).toBitVec) w2 ⋆
          Word64At (sp + (24 + base).toBitVec) w3 ⋆ Word64At (sp + (32 + base).toBitVec) w4 ⋆ Word64At (sp + (40 + base).toBitVec) w5 ⋆
          Word64At (sp + (48 + base).toBitVec) w6 ⋆ Word64At (sp + (56 + base).toBitVec) w7 ⋆ Word64At (sp + (64 + base).toBitVec) w8 ⋆
          Word64At (sp + (72 + base).toBitVec) w9 ⋆ Word64At (sp + (80 + base).toBitVec) w10 ⋆ R) ?_ ?_
  · dsimp only [Reg64s.get64]; rw [hg4_sp]; ecancel using hm6
  intro m7 hm7; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm7; rw [hg4_sp] at hm7
  have hg1_8  : s1.regs.get64 .r8  = a.l2 := by rw [hfg1 .r8  (by decide) (by decide) (by decide) (by decide)]; exact ha2
  have hg2_9  : s2.regs.get64 .r9  = a.l3 := by rw [hfg2 .r9  (by decide) (by decide) (by decide) (by decide), hfg1 .r9  (by decide) (by decide) (by decide) (by decide)]; exact ha3
  have hg3_10 : s3.regs.get64 .r10 = a.l4 := by rw [hfg3 .r10 (by decide) (by decide) (by decide) (by decide), hfg2 .r10 (by decide) (by decide) (by decide) (by decide), hfg1 .r10 (by decide) (by decide) (by decide) (by decide)]; exact ha4
  have hg4_11 : s4.regs.r11.toBitVec = a.l5 := by
    change s4.regs.get64 .r11 = a.l5
    rw [hfg4 .r11 (by decide) (by decide) (by decide) (by decide),
        hfg3 .r11 (by decide) (by decide) (by decide) (by decide),
        hfg2 .r11 (by decide) (by decide) (by decide) (by decide),
        hfg1 .r11 (by decide) (by decide) (by decide) (by decide)]; exact ha5
  dsimp only [Reg64s.get64] at hdiag1
  rw [ha1] at hdiag1
  rw [hg1_8] at hdiag2
  rw [hg2_9] at hdiag3
  rw [hg3_10] at hdiag4
  rw [hg4_11] at hm5_; rw [hof3] at hw10
  rw [hcf4, hcf3] at hd11; rw [hof5, hof4] at hw11
  simp only [zero_int64_toBitVec, BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, zero_add] at hd11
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
    linear_combination hhead +
      2 ^ 128 * hdiag1 + 2 ^ 256 * hdiag2 + 2 ^ 384 * hdiag3 + 2 ^ 512 * hdiag4 +
      2 ^ 640 * (hm5_ + hd10 + hw10) + 2 ^ 704 * (hd11 + hw11) + 2 * hupper
  have hclean := no_ov2 heq hlt
  refine Eventually.done _ ⟨rfl, hg4_sp, hg4_di, hg4_bp, ?_, ?_,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, by ecancel using hm7, ?_⟩
  · rw [hdf4, hdf3, hdf2, hdf1]
  · rw [hzm4, hzm3, hzm2, hzm1]
  · dsimp only [outN] at hclean; push_cast at hclean; exact hclean

theorem sqrAdx_spec {L : Labels} {base : Int64} [WellFormedLayout (sqrAdxProg base)]
    (a : Limbs6) (R : DataMem → Prop) :
    FragmentSpec (sqrAdxProg base)
      (fun s =>
        RegLimbs s.regs = a ∧
        (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (0 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (8 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (16 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (24 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (32 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (40 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (48 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (56 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (64 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (72 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (80 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (88 + base).toBitVec) ⋆ R))
      (fun s s' =>
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (0 + base).toBitVec) w0 ⋆ Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) w1 ⋆
                      Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) w2 ⋆ Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) w3 ⋆
                      Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) w4 ⋆ Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) w5 ⋆
                      Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) w6 ⋆ Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) w7 ⋆
                      Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) w8 ⋆ Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) w9 ⋆
                      Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) w10 ⋆ Word64At (s.regs.rsp.toBitVec + (88 + base).toBitVec) w11 ⋆ R) ∧
          (w0.toNat : ℤ) + 2 ^ 64 * (w1.toNat : ℤ) + 2 ^ 128 * (w2.toNat : ℤ) +
              2 ^ 192 * (w3.toNat : ℤ) + 2 ^ 256 * (w4.toNat : ℤ) + 2 ^ 320 * (w5.toNat : ℤ) +
              2 ^ 384 * (w6.toNat : ℤ) + 2 ^ 448 * (w7.toNat : ℤ) + 2 ^ 512 * (w8.toNat : ℤ) +
              2 ^ 576 * (w9.toNat : ℤ) + 2 ^ 640 * (w10.toNat : ℤ) + 2 ^ 704 * (w11.toNat : ℤ) =
            ((a.toNat * a.toNat : ℕ) : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hreg, hmem⟩ => by
  set sp := s.regs.rsp.toBitVec
  kfrag
    (sqr_adx_p1_r0_spec (base := base) a
      (Owned 8 (sp + (0 + base).toBitVec) ⋆ Owned 8 (sp + (24 + base).toBitVec) ⋆ Owned 8 (sp + (32 + base).toBitVec) ⋆
       Owned 8 (sp + (40 + base).toBitVec) ⋆ Owned 8 (sp + (48 + base).toBitVec) ⋆ Owned 8 (sp + (56 + base).toBitVec) ⋆
       Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆
       Owned 8 (sp + (88 + base).toBitVec) ⋆ R))
    ⟨hreg, by ecancel using hmem⟩
  rintro s0 ⟨hr0, hsp0, hdi0, hbp0, hdf0, hzm0, t1, t2, hm0, heq0⟩
  kfrag
    (sqr_adx_p1_r1_spec (base := base) a
      (Owned 8 (sp + (0 + base).toBitVec) ⋆ Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆
       Owned 8 (sp + (40 + base).toBitVec) ⋆ Owned 8 (sp + (48 + base).toBitVec) ⋆ Owned 8 (sp + (56 + base).toBitVec) ⋆
       Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆
       Owned 8 (sp + (88 + base).toBitVec) ⋆ R))
    ⟨hr0, by rw [hsp0]; ecancel using hm0⟩
  rintro s1 ⟨hr1, hsp1, hdi1, hbp1, hdf1, hzm1, t3, t4, hm1, heq1⟩
  rw [hsp0] at hsp1 hm1; rw [hdi0] at hdi1; rw [hbp0] at hbp1; rw [hdf0] at hdf1; rw [hzm0] at hzm1
  kfrag
    (sqr_adx_p1_r2_spec (base := base) a
      (Owned 8 (sp + (0 + base).toBitVec) ⋆ Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆
       Word64At (sp + (24 + base).toBitVec) t3 ⋆ Word64At (sp + (32 + base).toBitVec) t4 ⋆ Owned 8 (sp + (56 + base).toBitVec) ⋆
       Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆
       Owned 8 (sp + (88 + base).toBitVec) ⋆ R))
    ⟨hr1, by rw [hsp1]; ecancel using hm1⟩
  rintro s2 ⟨hr2, hsp2, hdi2, hbp2, hdf2, hzm2, t5, t6, hm2, heq2⟩
  rw [hsp1] at hsp2 hm2; rw [hdi1] at hdi2; rw [hbp1] at hbp2; rw [hdf1] at hdf2; rw [hzm1] at hzm2
  kfrag
    (sqr_adx_p1_r34_spec (base := base) a
      (Owned 8 (sp + (0 + base).toBitVec) ⋆ Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆
       Word64At (sp + (24 + base).toBitVec) t3 ⋆ Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆
       Word64At (sp + (48 + base).toBitVec) t6 ⋆ Owned 8 (sp + (88 + base).toBitVec) ⋆ R))
    ⟨hr2, by rw [hsp2]; ecancel using hm2⟩
  rintro s3 ⟨hr3, hsp3, hdi3, hbp3, hdf3, hzm3, t7, t8, t9, t10, hm3, heq34⟩
  rw [hsp2] at hsp3 hm3; rw [hdi2] at hdi3; rw [hbp2] at hbp3; rw [hdf2] at hdf3; rw [hzm2] at hzm3
  have hupper : 2 ^ 64 * ((t1.toNat : ℤ) + 2 ^ 64 * (t2.toNat : ℤ) + 2 ^ 128 * (t3.toNat : ℤ) +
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
    2 ^ 256 * (a.l4.toNat : ℤ) * (2 ^ 320 * (a.l5.toNat : ℤ)) := by
    linear_combination 2 ^ 64 * heq0 + 2 ^ 192 * heq1 + 2 ^ 320 * heq2 + 2 ^ 448 * heq34
  kfrag (sqr_adx_phase2_spec (base := base) a t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 R hupper)
    ⟨hr3, by rw [hsp3]; ecancel using hm3⟩
  rintro s4 ⟨hsp4, hdi4, hbp4, hdf4, hzm4, hrest⟩
  rw [hsp3] at hsp4 hrest; rw [hdi3] at hdi4; rw [hbp3] at hbp4; rw [hdf3] at hdf4; rw [hzm3] at hzm4
  exact Eventually.done _ ⟨rfl, hsp4, hdi4, hbp4, hdf4, hzm4, hrest⟩

end P384.SqrMontADXSq
