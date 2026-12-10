import Kraken.SeparationTactics
import P384.MontSysV
import P384.MontEpilogue
import P384.MontRed
import P384.MontMulAccNohw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon

namespace P384.FieldMulMontNohw

local macro "reg_frame " hs:ident,+ : tactic => do
  let steps ← hs.getElems.mapM fun h =>
    `(tactic| (first | exact $h | (refine Eq.trans (by apply $h <;> decide) ?_; (repeat rw [get64_set64_ne _ (by decide)]))))
  `(tactic| (
    (repeat rw [get64_set64_ne _ (by decide)])
    $[$steps]*
    try rfl))

local macro "rw_set64_ne " h:ident : tactic =>
  `(tactic| repeat rw [get64_set64_ne _ (by decide)] at $h:ident)

local macro "sep_lift " hp:term:max hm:term:max : term =>
  `(sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right $hp (sep_mp (sep_comm _ _) $hm)))

private def mulRow0StepProg (off_a : Int64) (t_lo t_hi : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.mul (.mem ⟨some (.reg .rsi), none, .int64 off_a⟩))),
  .instr (.regular .W64 .W64 (.add (.reg (.low t_lo .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low t_hi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))
]

private abbrev row0Prog : Program := AsmB.mul_montq.tail.take 30

private theorem mulRow0Step_spec {L : Labels} {off_a : Int64} {t_lo t_hi : Reg64}
    [WellFormedLayout (mulRow0StepProg off_a t_lo t_hi)]
    (h_lo_rax : t_lo ≠ .rax) (h_lo_rdx : t_lo ≠ .rdx) (h_hi_lo : t_hi ≠ t_lo)
    (ai : BitVec 64) (R : DataMem → Prop) :
    FragmentSpec (mulRow0StepProg off_a t_lo t_hi)
      (fun s => s.dmem =⋆ Word64At (s.regs.get64 .rsi + off_a.toBitVec) ai ⋆ R)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ t_lo → r ≠ t_hi → s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 t_lo).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 t_hi).toNat : ℤ) =
          ((s.regs.get64 t_lo).toNat : ℤ) + (ai.toNat : ℤ) * ((s.regs.get64 .rcx).toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
    have h_rax_rdx : Reg64.rax ≠ .rdx := by decide
    refine step_mov_rr rfl ?_
    refine step_mulq_rm rfl (by rw [get64_set64_ne _ (by decide)]; exact hmem) ?_
    intro plo phi st1 hmul
    rw [get64_set64_self] at hmul
    refine step_add_rr rfl ?_
    intro v_lo c1 st2 hst2 hlo
    rw [get64_set64_ne _ h_rax_rdx.symm, get64_set64_self,
        get64_set64_ne _ h_lo_rdx.symm, get64_set64_ne _ h_lo_rax.symm,
        get64_set64_ne _ h_lo_rax.symm] at hlo
    refine step_adc_ri0 rfl ?_
    intro v_hi e1 st3 hst3 hhi
    rw [get64_set64_ne _ h_lo_rdx, get64_set64_self, hst2] at hhi
    refine step_mov_rr rfl ?_
    rw [get64_set64_self]
    have he1 : (if e1 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e1 then (1 : ℤ) else 0) := by
      cases e1 <;> simp
    rw [ite_pow64 c1] at hlo; rw [ite_pow64 e1] at hhi
    have hsum : (v_lo.toNat : ℤ) + 2 ^ 64 * (v_hi.toNat : ℤ) +
        (if false then (2 ^ 128 : ℤ) else 0) + (if e1 then (2 ^ 128 : ℤ) else 0) =
        (ai.toNat : ℤ) * ((s.regs.get64 .rcx).toNat : ℤ) +
          ((0#64).toNat : ℤ) + ((s.regs.get64 t_lo).toNat : ℤ) := by
      rw [he1]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero]
      linear_combination hlo + hmul + 2 ^ 64 * hhi
    have hclean := mul1_acc2_no_overflow hsum
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at hclean
    refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro r h0 h1 h2 h3
      rw [get64_set64_ne _ h3.symm, get64_set64_ne _ h1.symm, get64_set64_ne _ h2.symm,
          get64_set64_ne _ h1.symm, get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm]
    · rw [get64_set64_ne _ h_hi_lo, get64_set64_ne _ h_lo_rdx.symm, get64_set64_self,
          get64_set64_self]
      linear_combination hclean

private theorem mul_montq_row0_spec {L : Labels} [WellFormedLayout row0Prog]
    (a : Limbs6) (b0 : BitVec 64) (Ra : DataMem → Prop) :
    FragmentSpec row0Prog
      (fun s => s.regs.rcx.toBitVec = b0 ∧ s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.regs.get64 .r13 = 0#64 ∧
        s'.regs.get64 .rdi = s.regs.rdi.toBitVec ∧
        s'.regs.get64 .rsi = s.regs.rsi.toBitVec ∧
        s'.regs.get64 .rbp = s.regs.rbp.toBitVec ∧
        s'.regs.get64 .rsp = s.regs.rsp.toBitVec ∧
        ((s'.regs.get64 .r15).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 .r8).toNat : ℤ) +
            2 ^ 128 * ((s'.regs.get64 .r9).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 .r10).toNat : ℤ) +
            2 ^ 256 * ((s'.regs.get64 .r11).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 .r12).toNat : ℤ) +
            2 ^ 384 * ((s'.regs.get64 .r14).toNat : ℤ) =
          (a.toNat : ℤ) * (b0.toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hrcx, ha_mem⟩ => by
    refine step_mov_rr rfl ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mulq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha_mem) ?_
    intro x0 c1 st0 hm0
    dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0; rw [hrcx] at hm0
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rr rfl ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rr rfl ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    kfrag (mulRow0Step_spec (off_a := 8) (t_lo := .r8) (t_hi := .r9) (by decide) (by decide) (by decide) a.l1 _)
      (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha_mem)
    intro s1 ⟨hm1, hdf1, hzm1, hfr1, heq1⟩
    dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at heq1; rw [hrcx] at heq1
    have hr1_si : s1.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfr1
    have hr1_cx : s1.regs.get64 .rcx = b0 := by reg_frame hfr1, hrcx
    kfrag (mulRow0Step_spec (off_a := 16) (t_lo := .r9) (t_hi := .r10) (by decide) (by decide) (by decide) a.l2 _)
      (by rw [hm1, hr1_si, norm_off16]; exact limbs6_p2 ha_mem)
    intro s2 ⟨hm2, hdf2, hzm2, hfr2, heq2⟩
    rw [hr1_cx] at heq2
    have hr2_si : s2.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfr2, hr1_si
    have hr2_cx : s2.regs.get64 .rcx = b0 := by reg_frame hfr2, hr1_cx
    kfrag (mulRow0Step_spec (off_a := 24) (t_lo := .r10) (t_hi := .r11) (by decide) (by decide) (by decide) a.l3 _)
      (by rw [hm2, hm1, hr2_si, norm_off24]; exact limbs6_p3 ha_mem)
    intro s3 ⟨hm3, hdf3, hzm3, hfr3, heq3⟩
    rw [hr2_cx] at heq3
    have hr3_si : s3.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfr3, hr2_si
    have hr3_cx : s3.regs.get64 .rcx = b0 := by reg_frame hfr3, hr2_cx
    kfrag (mulRow0Step_spec (off_a := 32) (t_lo := .r11) (t_hi := .r12) (by decide) (by decide) (by decide) a.l4 _)
      (by rw [hm3, hm2, hm1, hr3_si, norm_off32]; exact limbs6_p4 ha_mem)
    intro s4 ⟨hm4, hdf4, hzm4, hfr4, heq4⟩
    rw [hr3_cx] at heq4
    have hr4_si : s4.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfr4, hr3_si
    have hr4_cx : s4.regs.get64 .rcx = b0 := by reg_frame hfr4, hr3_cx
    kfrag (mulRow0Step_spec (off_a := 40) (t_lo := .r12) (t_hi := .r14) (by decide) (by decide) (by decide) a.l5 _)
      (by rw [hm4, hm3, hm2, hm1, hr4_si, norm_off40]; exact limbs6_p5 ha_mem)
    intro s5 ⟨hm5, hdf5, hzm5, hfr5, heq5⟩
    rw [hr4_cx] at heq5
    refine step_xor_self rfl ?_
    intro st6 _
    refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm5, hm4, hm3, hm2, hm1]
    · rw [hdf5, hdf4, hdf3, hdf2, hdf1]
    · rw [hzm5, hzm4, hzm3, hzm2, hzm1]
    · rfl
    · change s5.regs.get64 .rdi = _; reg_frame hfr5, hfr4, hfr3, hfr2, hfr1
    · change s5.regs.get64 .rsi = _; reg_frame hfr5, hr4_si
    · change s5.regs.get64 .rbp = _; reg_frame hfr5, hfr4, hfr3, hfr2, hfr1
    · change s5.regs.get64 .rsp = _; reg_frame hfr5, hfr4, hfr3, hfr2, hfr1
    · have hr15 : s5.regs.get64 .r15 = x0 := by reg_frame hfr5, hfr4, hfr3, hfr2, hfr1
      have hr8  : s5.regs.get64 .r8  = s1.regs.get64 .r8  := by reg_frame hfr5, hfr4, hfr3, hfr2
      have hr9  : s5.regs.get64 .r9  = s2.regs.get64 .r9  := by reg_frame hfr5, hfr4, hfr3
      have hr10 : s5.regs.get64 .r10 = s3.regs.get64 .r10 := by reg_frame hfr5, hfr4
      have hr11 : s5.regs.get64 .r11 = s4.regs.get64 .r11 := by reg_frame hfr5
      change ((s5.regs.get64 .r15).toNat : ℤ) + 2 ^ 64 * ((s5.regs.get64 .r8).toNat : ℤ) +
          2 ^ 128 * ((s5.regs.get64 .r9).toNat : ℤ) + 2 ^ 192 * ((s5.regs.get64 .r10).toNat : ℤ) +
          2 ^ 256 * ((s5.regs.get64 .r11).toNat : ℤ) + 2 ^ 320 * ((s5.regs.get64 .r12).toNat : ℤ) +
          2 ^ 384 * ((s5.regs.get64 .r14).toNat : ℤ) = _
      rw [hr15, hr8, hr9, hr10, hr11]
      dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec, Limbs6.toNat] at heq2 heq3 heq4 heq5 ⊢
      push_cast
      linear_combination hm0 + 2 ^ 64 * heq1 + 2 ^ 128 * heq2 + 2 ^ 192 * heq3 +
        2 ^ 256 * heq4 + 2 ^ 320 * heq5

theorem mul_montq_body_core (L : Labels) [WellFormedLayout AsmB.mul_montq.tail]
    (a b old : Limbs6) (lpoly ra : Int64)
    (P R_poly R_a R_b R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hlt : a.toNat * b.toNat < p * 2 ^ 384) :
    CallSpec AsmB.mul_montq.tail ra
      (fun t =>
        t.regs.rcx.toBitVec = b.l0 ∧
        (t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ P) ∧
        (∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
        (∀ m0, P m0 → m0 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s =>
        ∃ res : Limbs6,
          res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
            ra t s) (L := L) := by
  refine CallSpec.of_addrOf_zero ?_
  rintro t ⟨hrcx, hmem, hp_poly, hp_a, hp_b, hp_write⟩
  set sp := t.regs.rsp.toBitVec
  set a_ptr := t.regs.rsi.toBitVec
  set b_ptr := t.regs.rbp.toBitVec
  set r_ptr := t.regs.rdi.toBitVec
  have hsp16 : sp + 8#64 + 8#64 = sp + 16#64 := by bv_omega
  have hsp24 : sp + 8#64 + 16#64 = sp + 24#64 := by bv_omega
  have hsp32 : sp + 8#64 + 24#64 = sp + 32#64 := by bv_omega
  have hsp40 : sp + 8#64 + 32#64 = sp + 40#64 := by bv_omega
  have hsp48 : sp + 8#64 + 40#64 = sp + 48#64 := by bv_omega
  have hstk0 : t.dmem =⋆ Owned 8 (sp + 8#64) ⋆
      (Owned 8 (sp + 16#64) ⋆ Owned 8 (sp + 24#64) ⋆ Owned 8 (sp + 32#64) ⋆
       Owned 8 (sp + 40#64) ⋆ Owned 8 (sp + 48#64)) ⋆ P := by
    rw [owned48_eq, hsp16, hsp24, hsp32, hsp40, hsp48] at hmem
    ecancel using hmem

  kfrag (mul_montq_row0_spec a b.l0 _) ⟨hrcx, sep_lift hp_a hmem⟩
  intro g0 ⟨hm0, hdf0, hzm0, hg0_13, hg0_di, hg0_si, hg0_bp, hg0_sp, hrow0⟩
  set x0 := g0.regs.get64 .r15

  kfrag (mont_red_nohw_spec (rx := .r15) (r1 := .r8) (r2 := .r9) (r3 := .r10) (rb := .r13)
      (by decide) (b_in := false)) hg0_13
  rintro _ ⟨q0, sq0, z01, z02, z03, d0, rfl, _, hq0_15, hq0_8, hq0_9, hq0_10, hq0_13, hfq0, hred0⟩
  have hq0_sp : q0.get64 .rsp = sp := by reg_frame hfq0, hg0_sp
  have hq0_si : q0.get64 .rsi = a_ptr := by reg_frame hfq0, hg0_si
  have hq0_bp : q0.get64 .rbp = b_ptr := by reg_frame hfq0, hg0_bp
  have hq0_di : q0.get64 .rdi = r_ptr := by reg_frame hfq0, hg0_di
  have hq0_11 : q0.get64 .r11 = g0.regs.get64 .r11 := by reg_frame hfq0
  have hq0_12 : q0.get64 .r12 = g0.regs.get64 .r12 := by reg_frame hfq0
  have hq0_14 : q0.get64 .r14 = g0.regs.get64 .r14 := by reg_frame hfq0
  refine step_mov_mr_add_owned rfl
    (R := Owned 8 (sp + 16#64) ⋆ Owned 8 (sp + 24#64) ⋆ Owned 8 (sp + 32#64) ⋆
          Owned 8 (sp + 40#64) ⋆ Owned 8 (sp + 48#64) ⋆ P)
    (by rw [hm0, hq0_sp, norm_add8_0]; ecancel using hstk0) ?_
  intro dm0 hdm0; rw [hq0_sp, norm_add8_0, hq0_15] at hdm0
  refine step_xor_self rfl ?_
  intro _ _
  have hdm0_p : dm0 =⋆ (Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
      Owned 8 (sp + 16#64) ⋆ Owned 8 (sp + 24#64) ⋆ Owned 8 (sp + 32#64) ⋆
      Owned 8 (sp + 40#64) ⋆ Owned 8 (sp + 48#64)) ⋆ P := by ecancel using hdm0
  kfrag (mulAcc6Nohw_spec (off_b := 8) (t0 := .r8) (t1 := .r9) (t2 := .r10) (t3 := .r11)
      (t4 := .r12) (t5 := .r14) (t6 := .r15) (by decide) a b.l1 _ _)
    ⟨by rw [get64_set64_ne _ (by decide), hq0_si]; exact sep_lift hp_a hdm0_p,
     by rw [get64_set64_ne _ (by decide), hq0_bp, norm_off8]
        exact sep_lift (fun m0 hm0 => limbs6_p1 (hp_b m0 hm0)) hdm0_p⟩
  intro g1 ⟨hm1, hdf1, hzm1, hfg1, hrow1⟩
  rw_set64_ne hrow1
  rw [hq0_8, hq0_9, hq0_10, hq0_11, hq0_12, hq0_14] at hrow1
  have hg1_13 : g1.regs.get64 .r13 = BitVec.ofNat 64 d0.toNat := by reg_frame hfg1, hq0_13
  have hg1_sp : g1.regs.get64 .rsp = sp := by reg_frame hfg1, hq0_sp
  have hg1_si : g1.regs.get64 .rsi = a_ptr := by reg_frame hfg1, hq0_si
  have hg1_bp : g1.regs.get64 .rbp = b_ptr := by reg_frame hfg1, hq0_bp
  have hg1_di : g1.regs.get64 .rdi = r_ptr := by reg_frame hfg1, hq0_di
  set x1 := g1.regs.get64 .r8

  kfrag (mont_red_nohw_spec (rx := .r8) (r1 := .r9) (r2 := .r10) (r3 := .r11) (rb := .r13)
      (by decide) (b_in := d0)) hg1_13
  rintro _ ⟨q1, sq1, z11, z12, z13, d1, rfl, _, hq1_8, hq1_9, hq1_10, hq1_11, hq1_13, hfq1, hred1⟩
  have hq1_sp : q1.get64 .rsp = sp := by reg_frame hfq1, hg1_sp
  have hq1_si : q1.get64 .rsi = a_ptr := by reg_frame hfq1, hg1_si
  have hq1_bp : q1.get64 .rbp = b_ptr := by reg_frame hfq1, hg1_bp
  have hq1_di : q1.get64 .rdi = r_ptr := by reg_frame hfq1, hg1_di
  have hq1_12 : q1.get64 .r12 = g1.regs.get64 .r12 := by reg_frame hfq1
  have hq1_14 : q1.get64 .r14 = g1.regs.get64 .r14 := by reg_frame hfq1
  have hq1_15 : q1.get64 .r15 = g1.regs.get64 .r15 := by reg_frame hfq1
  refine step_mov_mr_add_owned rfl
    (R := Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
          Owned 8 (sp + 24#64) ⋆ Owned 8 (sp + 32#64) ⋆ Owned 8 (sp + 40#64) ⋆
          Owned 8 (sp + 48#64) ⋆ P)
    (by rw [hm1, hq1_sp, norm_add8_8]; ecancel using hdm0) ?_
  intro dm1 hdm1; rw [hq1_sp, norm_add8_8, hq1_8] at hdm1
  refine step_xor_self rfl ?_
  intro _ _
  have hdm1_p : dm1 =⋆ (Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
      Word64At (sp + 16#64) (x1 + (x1 <<< 32)) ⋆ Owned 8 (sp + 24#64) ⋆
      Owned 8 (sp + 32#64) ⋆ Owned 8 (sp + 40#64) ⋆ Owned 8 (sp + 48#64)) ⋆ P := by ecancel using hdm1
  kfrag (mulAcc6Nohw_spec (off_b := 16) (t0 := .r9) (t1 := .r10) (t2 := .r11) (t3 := .r12)
      (t4 := .r14) (t5 := .r15) (t6 := .r8) (by decide) a b.l2 _ _)
    ⟨by rw [get64_set64_ne _ (by decide), hq1_si]; exact sep_lift hp_a hdm1_p,
     by rw [get64_set64_ne _ (by decide), hq1_bp, norm_off16]
        exact sep_lift (fun m0 hm0 => limbs6_p2 (hp_b m0 hm0)) hdm1_p⟩
  intro g2 ⟨hm2, hdf2, hzm2, hfg2, hrow2⟩
  rw_set64_ne hrow2
  rw [hq1_9, hq1_10, hq1_11, hq1_12, hq1_14, hq1_15] at hrow2
  have hg2_13 : g2.regs.get64 .r13 = BitVec.ofNat 64 d1.toNat := by reg_frame hfg2, hq1_13
  have hg2_sp : g2.regs.get64 .rsp = sp := by reg_frame hfg2, hq1_sp
  have hg2_si : g2.regs.get64 .rsi = a_ptr := by reg_frame hfg2, hq1_si
  have hg2_bp : g2.regs.get64 .rbp = b_ptr := by reg_frame hfg2, hq1_bp
  have hg2_di : g2.regs.get64 .rdi = r_ptr := by reg_frame hfg2, hq1_di
  set x2 := g2.regs.get64 .r9

  kfrag (mont_red_nohw_spec (rx := .r9) (r1 := .r10) (r2 := .r11) (r3 := .r12) (rb := .r13)
      (by decide) (b_in := d1)) hg2_13
  rintro _ ⟨q2, sq2, z21, z22, z23, d2, rfl, _, hq2_9, hq2_10, hq2_11, hq2_12, hq2_13, hfq2, hred2⟩
  have hq2_sp : q2.get64 .rsp = sp := by reg_frame hfq2, hg2_sp
  have hq2_si : q2.get64 .rsi = a_ptr := by reg_frame hfq2, hg2_si
  have hq2_bp : q2.get64 .rbp = b_ptr := by reg_frame hfq2, hg2_bp
  have hq2_di : q2.get64 .rdi = r_ptr := by reg_frame hfq2, hg2_di
  have hq2_14 : q2.get64 .r14 = g2.regs.get64 .r14 := by reg_frame hfq2
  have hq2_15 : q2.get64 .r15 = g2.regs.get64 .r15 := by reg_frame hfq2
  have hq2_8  : q2.get64 .r8  = g2.regs.get64 .r8  := by reg_frame hfq2
  refine step_mov_mr_add_owned rfl
    (R := Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
          Word64At (sp + 16#64) (x1 + (x1 <<< 32)) ⋆
          Owned 8 (sp + 32#64) ⋆ Owned 8 (sp + 40#64) ⋆ Owned 8 (sp + 48#64) ⋆ P)
    (by rw [hm2, hq2_sp, norm_add8_16]; ecancel using hdm1) ?_
  intro dm2 hdm2; rw [hq2_sp, norm_add8_16, hq2_9] at hdm2
  refine step_xor_self rfl ?_
  intro _ _
  have hdm2_p : dm2 =⋆ (Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
      Word64At (sp + 16#64) (x1 + (x1 <<< 32)) ⋆ Word64At (sp + 24#64) (x2 + (x2 <<< 32)) ⋆
      Owned 8 (sp + 32#64) ⋆ Owned 8 (sp + 40#64) ⋆ Owned 8 (sp + 48#64)) ⋆ P := by ecancel using hdm2
  kfrag (mulAcc6Nohw_spec (off_b := 24) (t0 := .r10) (t1 := .r11) (t2 := .r12) (t3 := .r14)
      (t4 := .r15) (t5 := .r8) (t6 := .r9) (by decide) a b.l3 _ _)
    ⟨by rw [get64_set64_ne _ (by decide), hq2_si]; exact sep_lift hp_a hdm2_p,
     by rw [get64_set64_ne _ (by decide), hq2_bp, norm_off24]
        exact sep_lift (fun m0 hm0 => limbs6_p3 (hp_b m0 hm0)) hdm2_p⟩
  intro g3 ⟨hm3, hdf3, hzm3, hfg3, hrow3⟩
  rw_set64_ne hrow3
  rw [hq2_10, hq2_11, hq2_12, hq2_14, hq2_15, hq2_8] at hrow3
  have hg3_13 : g3.regs.get64 .r13 = BitVec.ofNat 64 d2.toNat := by reg_frame hfg3, hq2_13
  have hg3_sp : g3.regs.get64 .rsp = sp := by reg_frame hfg3, hq2_sp
  have hg3_si : g3.regs.get64 .rsi = a_ptr := by reg_frame hfg3, hq2_si
  have hg3_bp : g3.regs.get64 .rbp = b_ptr := by reg_frame hfg3, hq2_bp
  have hg3_di : g3.regs.get64 .rdi = r_ptr := by reg_frame hfg3, hq2_di
  set x3 := g3.regs.get64 .r10

  kfrag (mont_red_nohw_spec (rx := .r10) (r1 := .r11) (r2 := .r12) (r3 := .r14) (rb := .r13)
      (by decide) (b_in := d2)) hg3_13
  rintro _ ⟨q3, sq3, z31, z32, z33, d3, rfl, _, hq3_10, hq3_11, hq3_12, hq3_14, hq3_13, hfq3, hred3⟩
  have hq3_sp : q3.get64 .rsp = sp := by reg_frame hfq3, hg3_sp
  have hq3_si : q3.get64 .rsi = a_ptr := by reg_frame hfq3, hg3_si
  have hq3_bp : q3.get64 .rbp = b_ptr := by reg_frame hfq3, hg3_bp
  have hq3_di : q3.get64 .rdi = r_ptr := by reg_frame hfq3, hg3_di
  have hq3_15 : q3.get64 .r15 = g3.regs.get64 .r15 := by reg_frame hfq3
  have hq3_8  : q3.get64 .r8  = g3.regs.get64 .r8  := by reg_frame hfq3
  have hq3_9  : q3.get64 .r9  = g3.regs.get64 .r9  := by reg_frame hfq3
  refine step_mov_mr_add_owned rfl
    (R := Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
          Word64At (sp + 16#64) (x1 + (x1 <<< 32)) ⋆
          Word64At (sp + 24#64) (x2 + (x2 <<< 32)) ⋆
          Owned 8 (sp + 40#64) ⋆ Owned 8 (sp + 48#64) ⋆ P)
    (by rw [hm3, hq3_sp, norm_add8_24]; ecancel using hdm2) ?_
  intro dm3 hdm3; rw [hq3_sp, norm_add8_24, hq3_10] at hdm3
  refine step_xor_self rfl ?_
  intro _ _
  have hdm3_p : dm3 =⋆ (Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
      Word64At (sp + 16#64) (x1 + (x1 <<< 32)) ⋆ Word64At (sp + 24#64) (x2 + (x2 <<< 32)) ⋆
      Word64At (sp + 32#64) (x3 + (x3 <<< 32)) ⋆ Owned 8 (sp + 40#64) ⋆
      Owned 8 (sp + 48#64)) ⋆ P := by ecancel using hdm3
  kfrag (mulAcc6Nohw_spec (off_b := 32) (t0 := .r11) (t1 := .r12) (t2 := .r14) (t3 := .r15)
      (t4 := .r8) (t5 := .r9) (t6 := .r10) (by decide) a b.l4 _ _)
    ⟨by rw [get64_set64_ne _ (by decide), hq3_si]; exact sep_lift hp_a hdm3_p,
     by rw [get64_set64_ne _ (by decide), hq3_bp, norm_off32]
        exact sep_lift (fun m0 hm0 => limbs6_p4 (hp_b m0 hm0)) hdm3_p⟩
  intro g4 ⟨hm4, hdf4, hzm4, hfg4, hrow4⟩
  rw_set64_ne hrow4
  rw [hq3_11, hq3_12, hq3_14, hq3_15, hq3_8, hq3_9] at hrow4
  have hg4_13 : g4.regs.get64 .r13 = BitVec.ofNat 64 d3.toNat := by reg_frame hfg4, hq3_13
  have hg4_sp : g4.regs.get64 .rsp = sp := by reg_frame hfg4, hq3_sp
  have hg4_si : g4.regs.get64 .rsi = a_ptr := by reg_frame hfg4, hq3_si
  have hg4_bp : g4.regs.get64 .rbp = b_ptr := by reg_frame hfg4, hq3_bp
  have hg4_di : g4.regs.get64 .rdi = r_ptr := by reg_frame hfg4, hq3_di
  set x4 := g4.regs.get64 .r11

  kfrag (mont_red_nohw_spec (rx := .r11) (r1 := .r12) (r2 := .r14) (r3 := .r15) (rb := .r13)
      (by decide) (b_in := d3)) hg4_13
  rintro _ ⟨q4, sq4, z41, z42, z43, d4, rfl, _, hq4_11, hq4_12, hq4_14, hq4_15, hq4_13, hfq4, hred4⟩
  have hq4_sp : q4.get64 .rsp = sp := by reg_frame hfq4, hg4_sp
  have hq4_si : q4.get64 .rsi = a_ptr := by reg_frame hfq4, hg4_si
  have hq4_bp : q4.get64 .rbp = b_ptr := by reg_frame hfq4, hg4_bp
  have hq4_di : q4.get64 .rdi = r_ptr := by reg_frame hfq4, hg4_di
  have hq4_8  : q4.get64 .r8  = g4.regs.get64 .r8  := by reg_frame hfq4
  have hq4_9  : q4.get64 .r9  = g4.regs.get64 .r9  := by reg_frame hfq4
  have hq4_10 : q4.get64 .r10 = g4.regs.get64 .r10 := by reg_frame hfq4
  refine step_mov_mr_add_owned rfl
    (R := Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
          Word64At (sp + 16#64) (x1 + (x1 <<< 32)) ⋆
          Word64At (sp + 24#64) (x2 + (x2 <<< 32)) ⋆
          Word64At (sp + 32#64) (x3 + (x3 <<< 32)) ⋆
          Owned 8 (sp + 48#64) ⋆ P)
    (by rw [hm4, hq4_sp, norm_add8_32]; ecancel using hdm3) ?_
  intro dm4 hdm4; rw [hq4_sp, norm_add8_32, hq4_11] at hdm4
  refine step_xor_self rfl ?_
  intro _ _
  have hdm4_p : dm4 =⋆ (Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
      Word64At (sp + 16#64) (x1 + (x1 <<< 32)) ⋆ Word64At (sp + 24#64) (x2 + (x2 <<< 32)) ⋆
      Word64At (sp + 32#64) (x3 + (x3 <<< 32)) ⋆ Word64At (sp + 40#64) (x4 + (x4 <<< 32)) ⋆
      Owned 8 (sp + 48#64)) ⋆ P := by ecancel using hdm4
  kfrag (mulAcc6Nohw_spec (off_b := 40) (t0 := .r12) (t1 := .r14) (t2 := .r15) (t3 := .r8)
      (t4 := .r9) (t5 := .r10) (t6 := .r11) (by decide) a b.l5 _ _)
    ⟨by rw [get64_set64_ne _ (by decide), hq4_si]; exact sep_lift hp_a hdm4_p,
     by rw [get64_set64_ne _ (by decide), hq4_bp, norm_off40]
        exact sep_lift (fun m0 hm0 => limbs6_p5 (hp_b m0 hm0)) hdm4_p⟩
  intro g5 ⟨hm5, hdf5, hzm5, hfg5, hrow5⟩
  rw_set64_ne hrow5
  rw [hq4_12, hq4_14, hq4_15, hq4_8, hq4_9, hq4_10] at hrow5
  have hg5_13 : g5.regs.get64 .r13 = BitVec.ofNat 64 d4.toNat := by reg_frame hfg5, hq4_13
  have hg5_sp : g5.regs.get64 .rsp = sp := by reg_frame hfg5, hq4_sp
  have hg5_bp : g5.regs.get64 .rbp = b_ptr := by reg_frame hfg5, hq4_bp
  have hg5_di : g5.regs.get64 .rdi = r_ptr := by reg_frame hfg5, hq4_di
  set x5 := g5.regs.get64 .r12

  kfrag (mont_red_nohw_spec (rx := .r12) (r1 := .r14) (r2 := .r15) (r3 := .r8) (rb := .r13)
      (by decide) (b_in := d4)) hg5_13
  rintro _ ⟨q5, sq5, z51, z52, z53, d5, rfl, hcf5, hq5_12, hq5_14, hq5_15, hq5_8, _, hfq5, hred5⟩
  have hq5_sp : q5.get64 .rsp = sp := by reg_frame hfq5, hg5_sp
  have hq5_bp : q5.get64 .rbp = b_ptr := by reg_frame hfq5, hg5_bp
  have hq5_di : q5.get64 .rdi = r_ptr := by reg_frame hfq5, hg5_di
  have hq5_9  : q5.get64 .r9  = g5.regs.get64 .r9  := by reg_frame hfq5
  have hq5_10 : q5.get64 .r10 = g5.regs.get64 .r10 := by reg_frame hfq5
  have hq5_11 : q5.get64 .r11 = g5.regs.get64 .r11 := by reg_frame hfq5
  refine step_mov_mr_add_owned rfl
    (R := Word64At (sp + 8#64) (x0 + (x0 <<< 32)) ⋆
          Word64At (sp + 16#64) (x1 + (x1 <<< 32)) ⋆
          Word64At (sp + 24#64) (x2 + (x2 <<< 32)) ⋆
          Word64At (sp + 32#64) (x3 + (x3 <<< 32)) ⋆
          Word64At (sp + 40#64) (x4 + (x4 <<< 32)) ⋆ P)
    (by rw [hm5, hq5_sp, norm_add8_40]; ecancel using hdm4) ?_
  intro dm5 hdm5; rw [hq5_sp, norm_add8_40, hq5_12] at hdm5

  let mVec : Limbs6 := ⟨x0 + (x0 <<< 32), x1 + (x1 <<< 32), x2 + (x2 <<< 32),
                        x3 + (x3 <<< 32), x4 + (x4 <<< 32), x5 + (x5 <<< 32)⟩
  let uVec : Limbs6 := ⟨z51, z52, z53, g5.regs.get64 .r9, g5.regs.get64 .r10, g5.regs.get64 .r11⟩
  have hdm5_m : dm5 =⋆ Limbs6At (sp + 8#64) mVec ⋆ P := by
    dsimp only [Limbs6At, mVec]
    rw [hsp16, hsp24, hsp32, hsp40, hsp48]
    ecancel using hdm5
  have hmont : ((a.toNat * b.toNat : ℕ) : ℤ) + (mVec.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((mVec.toNat : ℤ) + (uVec.toNat : ℤ) - (if d5 then (2 ^ 192 : ℤ) else 0)) := by
    have hite192 : (if d5 then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if d5 then (1 : ℤ) else 0) := by
      cases d5 <;> simp
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hred0
    rw [hite192] at hred5 ⊢
    generalize a.toNat = an at hrow0 hrow1 hrow2 hrow3 hrow4 hrow5 ⊢
    dsimp only [Limbs6.toNat, mVec, uVec] at hrow1 hrow2 hrow3 hrow4 hrow5 ⊢
    push_cast at hrow1 hrow2 hrow3 hrow4 hrow5 ⊢
    linear_combination
      -hrow0 + (hred0 - 2 ^ 64 * hrow1) + 2 ^ 64 * (hred1 - 2 ^ 64 * hrow2) +
      2 ^ 128 * (hred2 - 2 ^ 64 * hrow3) + 2 ^ 192 * (hred3 - 2 ^ 64 * hrow4) +
      2 ^ 256 * (hred4 - 2 ^ 64 * hrow5) + 2 ^ 320 * hred5
  have hreg_u : RegLimbs q5 = uVec := by
    dsimp only [RegLimbs, uVec]
    change Limbs6.mk (q5.get64 .r14) (q5.get64 .r15) (q5.get64 .r8)
      (q5.get64 .r9) (q5.get64 .r10) (q5.get64 .r11) = _
    rw [hq5_14, hq5_15, hq5_8, hq5_9, hq5_10, hq5_11]
  have hq5_di_u64 : q5.rdi = t.regs.rdi := UInt64.eq_of_toBitVec_eq hq5_di
  have hq5_bp_u64 : q5.rbp = t.regs.rbp := UInt64.eq_of_toBitVec_eq hq5_bp
  kret (mul_mont_epilogue_spec (T := a.toNat * b.toNat) (u := uVec) (m := mVec) (old := old)
      (b_in := d5) (lpoly := lpoly) (ra := ra)
      (R_poly := Limbs6At (sp + 8#64) mVec ⋆ R_poly) (R_m := P)
      (R_write := Limbs6At (sp + 8#64) mVec ⋆ R_write) hlpoly hlt hmont)
    ⟨hreg_u, hcf5,
     sep_lift hp_poly hdm5_m,
     by change dm5 =⋆ Limbs6At (q5.get64 .rsp + 8#64) mVec ⋆ P; rw [hq5_sp]; exact hdm5_m,
     by change dm5 =⋆ RetCell ra (q5.get64 .rsp) ⋆ Limbs6At (q5.get64 .rdi) old ⋆ _
        rw [hq5_sp, hq5_di]
        have hw := sep_lift_right hp_write (sep_mp (sep_comm _ _) hdm5_m)
        ecancel using hw⟩
  rintro s' ⟨res, hcan, hfp, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  have hfp_m := mul_canonical_toFpMont hfp
  refine ⟨rfl, res, hfp_m.1, hfp_m.2, hcan, hrl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hrsp]; exact congrArg (· + 8#64) hq5_sp
  · rw [hrdi, hq5_di_u64]
  · rw [hrbp, hq5_bp_u64]
  · rw [hdf, hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  · rw [hzmms, hzm5, hzm4, hzm3, hzm2, hzm1, hzm0]
  · change s'.dmem =⋆ RetCell ra (q5.get64 .rsp) ⋆ Limbs6At (q5.get64 .rdi) res ⋆
      (Limbs6At (sp + 8#64) mVec ⋆ R_write) at hm
    rw [hq5_sp, hq5_di] at hm
    have hfold := limbs6_to_owned48 (a := sp + 8#64) (x := mVec)
      (R := RetCell ra sp ⋆ Limbs6At r_ptr res ⋆ R_write) (by ecancel using hm)
    dsimp only [sp, r_ptr] at hfold ⊢
    ecancel using hfold

private theorem mul_montq_call_spec {L : Labels} [WellFormedLayout AsmB.mul_montq]
    {a b old : Limbs6} {lpoly ra : Int64}
    {Pre : MachineData → Prop} {M_out : MachineData → Limbs6 → DataMem → Prop}
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hpre : ∀ t, Pre t →
      a.Canonical ∧ b.Canonical ∧
      ∃ M_in R_poly R_a R_b R_write,
        InternalCC.CallMul .rcx b.l0 M_in ra t ∧
        (∀ m0, M_in m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) ∧
        (∀ res m0, (m0 =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) →
          m0 =⋆ M_out t res)) :
    CallSpec AsmB.mul_montq ra Pre
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res (M_out t res) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine CallSpec.cast AsmB.mul_montq_head.symm (CallSpec.of_label_cons fun t ht => ?_)
  rcases hpre t ht with
    ⟨ha, hb, M_in, R_poly, R_a, R_b, R_write, ⟨hrcx, hmem⟩, hpoly, ha', hb', hwrite, hout⟩
  refine eventually_weaken _ _ _ _ ?_
    (mul_montq_body_core L a b old lpoly ra
      (RetCell ra t.regs.rsp.toBitVec ⋆ M_in)
      (RetCell ra t.regs.rsp.toBitVec ⋆ R_poly)
      (RetCell ra t.regs.rsp.toBitVec ⋆ R_a)
      (RetCell ra t.regs.rsp.toBitVec ⋆ R_b)
      R_write hlpoly (mul_lt_p_mul_R ha hb) t
      ⟨hrcx, by ecancel using hmem,
       fun _ h => by have h' := sep_lift_right hpoly (sep_mp (sep_comm _ _) h); ecancel using h',
       fun _ h => by have h' := sep_lift_right ha' (sep_mp (sep_comm _ _) h); ecancel using h',
       fun _ h => by have h' := sep_lift_right hb' (sep_mp (sep_comm _ _) h); ecancel using h',
       fun _ h => by have h' := sep_lift_right hwrite (sep_mp (sep_comm _ _) h); ecancel using h'⟩)
  rintro st ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, hm⟩
  refine ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, ?_⟩
  have h' := sep_lift_right (hout res) (sep_mp (sep_comm _ _) hm)
  ecancel using h'

theorem mul_montq_spec (L : Labels) [WellFormedLayout AsmB.mul_montq]
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montq ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        InternalCC.CallMul .rcx b.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
            Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_montq_call_spec (old := old) hlpoly fun _ ⟨ha, hb, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem mul_montq_inplace_a_spec (L : Labels) [WellFormedLayout AsmB.mul_montq]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montq ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        InternalCC.CallMul .rcx b.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆
            Limbs6At t.regs.rbp.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_montq_call_spec (old := a) hlpoly fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem mul_montq_inplace_b_spec (L : Labels) [WellFormedLayout AsmB.mul_montq]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montq ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧
        InternalCC.CallMul .rcx b.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
            Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_montq_call_spec (old := b) hlpoly fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem mul_montq_alias_ab_spec (L : Labels) [WellFormedLayout AsmB.mul_montq]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montq ra
      (fun t => a.Canonical ∧ t.regs.rsi = t.regs.rbp ∧
        InternalCC.CallMul .rcx a.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_montq_call_spec (old := old) hlpoly fun _ ⟨ha, heq, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem mul_montq_inplace_ab_spec (L : Labels) [WellFormedLayout AsmB.mul_montq]
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montq ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rbp ∧
        InternalCC.CallMul .rcx a.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_montq_call_spec (old := a) hlpoly fun _ ⟨ha, h1, h2, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← h1]; ecancel, fun _ _ => by rw [← h2]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

private theorem mul_mont_nohw_mem_labels (pre post : Program) :
    "ecp_nistz384_mul_mont_nohw" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_nohw) ++ post) := by
  simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
  exact Or.inl (Or.inr (Kraken.Program.mem_labels_of_getElem? (j := 0) rfl))

private theorem mul_mont_nohw_core {L : Labels} {pre post : Program}
    [layout : WellFormedLayout ((pre ++ AsmB.mul_mont_nohw) ++ post)]
    {t : MachineData} {a b : Limbs6} {ra : Int64}
    {P_in R_b : DataMem → Prop} {P_out : Limbs6 → DataMem → Prop}
    (hcallee_mem : "__ecp_nistz384_mul_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montq" =
      ((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra'
        (fun s => s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rbp = t.regs.rdx ∧
          InternalCC.CallMul .rcx b.l0 (P_in ⋆ R') ra' s)
        (fun s st => ∃ res : Limbs6,
          res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res (Owned 48 (s.regs.rsp.toBitVec + 8#64) ⋆ P_out res ⋆ R') ra' s st)
        "__ecp_nistz384_mul_montq" hcallee_mem L)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 112 t.regs.rsp.toBitVec ⋆ P_in))
    (hp_b : ∀ m0, P_in m0 → m0 =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R_b) :
    Eventually (step1 ((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable L)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          SysV.Ret 112 (P_out res) ra t st.data)
      ⟨t, (((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label?
        "ecp_nistz384_mul_mont_nohw").get (Kraken.label?_isSome_of_mem (mul_mont_nohw_mem_labels pre post))⟩ := by
  let l_pm : WellFormedLayout (pre ++ AsmB.mul_mont_nohw) := layout.take (pre ++ AsmB.mul_mont_nohw)
  let l_m : WellFormedLayout AsmB.mul_mont_nohw := l_pm.drop pre
  have hstart_m : AsmB.mul_mont_nohw.toExecutable.labels.label? "ecp_nistz384_mul_mont_nohw" =
      some (AsmB.mul_mont_nohw.toExecutable.addrOf 0) :=
    Kraken.label?_of_getElem? (p := AsmB.mul_mont_nohw) (j := 0) rfl
  have hstart_p : ((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label? "ecp_nistz384_mul_mont_nohw" =
      some (AsmB.mul_mont_nohw.toExecutable.addrOf 0) :=
    Kraken.labels_append_left_subset (pre ++ AsmB.mul_mont_nohw) post _ _
      (Kraken.labels_append_right_subset pre AsmB.mul_mont_nohw _ _ hstart_m)
  have hget_start : (((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label?
      "ecp_nistz384_mul_mont_nohw").get (Kraken.label?_isSome_of_mem (mul_mont_nohw_mem_labels pre post)) =
      AsmB.mul_mont_nohw.toExecutable.addrOf 0 := by
    simp [hstart_p]
  rw [hget_start]
  set sp := t.regs.rsp.toBitVec
  set ra_inner := AsmB.mul_mont_nohw.toExecutable.addrOf 12
  set callee := (((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label?
    "__ecp_nistz384_mul_montq").get (Kraken.label?_isSome_of_mem hcallee_mem)
  have hcallee_eq : L.label? "__ecp_nistz384_mul_montq" = some callee := by
    rw [hcallee_lbl]; exact Option.some_get (Kraken.label?_isSome_of_mem hcallee_mem) |>.symm
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  let R_inner := sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)
  have hres_split : t.dmem =⋆ Owned 48 (sp - 48#64) ⋆
      (RetCell ra sp ⋆ Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P_in) := by
    rw [reserve112_eq] at hmem
    ecancel using hmem
  have hsp104 : sp - 48#64 - ((48 : Int64) + 8).toBitVec = sp - 104#64 := by
    rw [show ((48 : Int64) + 8).toBitVec = 56#64 from rfl]; bv_omega
  have hsp112 : sp - 104#64 - 8#64 = sp - 112#64 := by bv_omega
  have hsp_scr : sp - 112#64 + 8#64 = sp - 104#64 := by bv_omega
  have hsp_back : sp - 104#64 + (104 : Int64).toBitVec = sp := by
    rw [show (104 : Int64).toBitVec = 104#64 from rfl]; bv_omega
  have hpre : Eventually (step1 AsmB.mul_mont_nohw.toExecutable L)
      (fun st => st.pc = callee ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rsi = t.regs.rsi ∧
        st.data.regs.rbp = t.regs.rdx ∧ st.data.regs.rsp.toBitVec = sp - 112#64 ∧
        st.data.df = false ∧
        InternalCC.CallMul .rcx b.l0 (P_in ⋆ R_inner) ra_inner st.data)
      ⟨t, AsmB.mul_mont_nohw.toExecutable.addrOf 0⟩ := by
    refine step_label rfl ?_
    kfrag (push6_callee_saved_spec (R := RetCell ra sp ⋆ Owned 8 (sp - 112#64) ⋆
        Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P_in)) hres_split
    rintro _ ⟨m_p, rfl, hm_p⟩
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_sub_ri_add rfl ?_
    intro _
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_label rfl ?_
    refine step_mov_rr rfl ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    have hm_p_s : m_p =⋆ (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 112#64) ⋆
        Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64)) ⋆ P_in := by
      dsimp only [sv, sp]; ecancel using hm_p
    have hm_p_b : m_p =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
        (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆
         Owned 8 (sp - 56#64) ⋆ R_b) := by
      have h := sep_lift_right hp_b (sep_mp (sep_comm _ _) hm_p_s)
      ecancel using h
    refine step_mov_rm rfl (val := b.l0)
      (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 hm_p_b) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    rcases Owned.elim (n := 8) (a := sp - 112#64)
      (R := sv ⋆ RetCell ra sp ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P_in)
      (by ecancel using hm_p_s) with ⟨bra, hlra, hbra⟩
    refine step_call_lbl rfl hcallee_eq
      (by dsimp only [Reg64s.get64]; rw [hsp104, hsp112]; exact hbra) hlra ?_
    dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    rw [hsp104, hsp112]
    have hm_c := storeInt_bytes hbra hlra (v := ra_inner.toBitVec)
    refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, hdf, rfl, ?_⟩
    dsimp only [UInt64.toBitVec_ofBitVec]
    rw [hsp_scr]
    dsimp only [R_inner, sv, RetCell, Word64At]
    ecancel using hm_c
  refine eventually_trans _ _ _ _
    (embed_slice pre AsmB.mul_mont_nohw post _ _ hpre) ?_
  rintro ⟨s_call, pc_call⟩ ⟨rfl, hdi_c, hsi_c, hbp_c, hsp_c, hdf_c, hcall_c⟩
  refine eventually_trans _ _ _ _
    (hcallee ra_inner R_inner s_call ⟨hdi_c, hsi_c, hbp_c, hcall_c⟩) ?_
  rintro ⟨s_ret, pc_ret⟩ ⟨rfl, res, hfp, hfm, hcan, _, hrsp_r, ⟨_, _, hdf_r, _⟩, hm_r⟩
  rw [hsp_c, hsp_scr] at hrsp_r hm_r
  refine embed_slice pre AsmB.mul_mont_nohw post _ _ ?_
  refine step_lea_disp rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  have hrc_own := retcell_to_owned (ra := ra_inner) (a := sp - 112#64)
    (R := Owned 48 (sp - 104#64) ⋆ P_out res ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64))
    (by dsimp only [R_inner] at hm_r; ecancel using hm_r)
  kret (restore6_and_ret_spec (lbl := ".Lmulq_epilogue") (t0 := t) (ra := ra)
      (R := Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P_out res))
    ⟨by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hrsp_r, hsp_back],
     hdf_r.trans hdf_c,
     by ecancel using hrc_own⟩
  rintro s_end ⟨hrsp', hdf', hsaved', hm'⟩
  refine ⟨rfl, res, hcan, hfp, hfm, hrsp', hdf', hsaved', ?_⟩
  rw [reserve112_eq]
  ecancel using hm'

theorem ecp_nistz384_mul_mont_nohw_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_nohw) ++ post)]
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montq" =
      ((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra'
        (fun t => a.Canonical ∧ b.Canonical ∧
          InternalCC.CallMul .rcx b.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
              Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montq" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, hb, -, hdf, hmem⟩
  exact mul_mont_nohw_core (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hsi, hbp] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, hb, hrcx, by rw [hdi, hsi, hbp]; ecancel⟩))
    hdf hmem (fun _ _ => by ecancel)

theorem ecp_nistz384_mul_mont_nohw_inplace_a_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_nohw) ++ post)]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montq" =
      ((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra'
        (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
          InternalCC.CallMul .rcx b.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆
              Limbs6At t.regs.rbp.toBitVec b ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montq" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  exact mul_mont_nohw_core (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hbp] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, hb, by rw [hdi, hsi, heq], hrcx, by rw [hdi, hbp]; ecancel⟩))
    hdf hmem (fun _ _ => by ecancel)

theorem ecp_nistz384_mul_mont_nohw_inplace_b_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_nohw) ++ post)]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montq" =
      ((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra'
        (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧
          InternalCC.CallMul .rcx b.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
              Limbs6At t.regs.rdi.toBitVec b ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montq" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  exact mul_mont_nohw_core (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hsi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, hb, by rw [hdi, hbp, heq], hrcx, by rw [hdi, hsi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← heq]; ecancel)

theorem ecp_nistz384_mul_mont_nohw_alias_ab_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_nohw) ++ post)]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montq" =
      ((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra'
        (fun t => a.Canonical ∧ t.regs.rsi = t.regs.rbp ∧
          InternalCC.CallMul .rcx a.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
              Limbs6At t.regs.rdi.toBitVec old ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montq" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra
      (fun t => a.Canonical ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  exact mul_mont_nohw_core (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hsi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, by rw [hsi, hbp, heq], hrcx, by rw [hdi, hsi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← heq]; ecancel)

theorem ecp_nistz384_mul_mont_nohw_inplace_ab_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_nohw) ++ post)]
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montq" =
      ((pre ++ AsmB.mul_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra'
        (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rbp ∧
          InternalCC.CallMul .rcx a.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montq" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_nohw) ++ post) ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, h1, h2, -, hdf, hmem⟩
  exact mul_mont_nohw_core (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, by rw [hdi, hsi, h1], by rw [hdi, hbp, h2], hrcx, by rw [hdi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← h2]; ecancel)

end P384.FieldMulMontNohw
