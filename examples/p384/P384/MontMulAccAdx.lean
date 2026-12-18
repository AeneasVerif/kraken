import P384.MontSep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontSep

namespace P384.MontCommon

def mulAcc1AdxProg (off_a : Int64) (t_lo t_hi : Reg64) : Program := ⸨prog|
  mulxq ❰off_a❱(%rsi), %rax, %rcx
  adcxq %rax, %❰.low t_lo .W64❱
  adoxq %rcx, %❰.low t_hi .W64❱
⸩

def mulAcc6AdxProg (off_b : Int64) (t0 t1 t2 t3 t4 t5 t6 : Reg64) : Program :=
  ⸨prog|
    movq ❰off_b❱(%rbp), %rdx
    xorl %ebx, %ebx
  ⸩ ++
  mulAcc1AdxProg 0 t0 t1 ++
  mulAcc1AdxProg 8 t1 t2 ++
  mulAcc1AdxProg 16 t2 t3 ++
  mulAcc1AdxProg 24 t3 t4 ++
  mulAcc1AdxProg 32 t4 t5 ++
  mulAcc1AdxProg 40 t5 t6 ++
  ⸨prog|
    adcxq %rbx, %❰.low t6 .W64❱
  ⸩

theorem mulAcc1Adx_spec {L : Labels} {off_a : Int64} {t_lo t_hi : Reg64}
    [WellFormedLayout (mulAcc1AdxProg off_a t_lo t_hi)]
    (h_lo_rax : t_lo ≠ .rax) (h_lo_rcx : t_lo ≠ .rcx)
    (h_hi_rax : t_hi ≠ .rax) (h_hi_rcx : t_hi ≠ .rcx) (h_lo_hi : t_lo ≠ t_hi)
    (ai : BitVec 64) (R : DataMem → Prop) :
    FragmentSpec (mulAcc1AdxProg off_a t_lo t_hi)
      (fun s => s.dmem =⋆ Word64At (s.regs.get64 .rsi + off_a.toBitVec) ai ⋆ R)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ t_lo → r ≠ t_hi → s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 t_lo).toNat : ℤ) + (if s'.status.cf then (2 ^ 64 : ℤ) else 0) +
            2 ^ 64 * (((s'.regs.get64 t_hi).toNat : ℤ) + (if s'.status.of then (2 ^ 64 : ℤ) else 0)) =
          ((s.regs.get64 t_lo).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 t_hi).toNat : ℤ) +
            (ai.toNat : ℤ) * ((s.regs.get64 .rdx).toNat : ℤ) +
            (if s.status.cf then 1 else 0) + 2 ^ 64 * (if s.status.of then 1 else 0)) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
  refine step_mulxq_rm rfl hmem ?_
  intro plo phi hmul
  refine step_adcxq_rr rfl ?_
  intro v_lo cf' st1 hcf1 hof1 hlo
  simp (disch := first | decide | assumption | (symm; assumption)) only [get64_set64_self, get64_set64_ne] at hlo
  refine step_adoxq_rr rfl ?_
  intro v_hi of' st2 hcf2 hof2 hhi
  simp (disch := first | decide | assumption | (symm; assumption)) only [get64_set64_self, get64_set64_ne] at hhi
  rw [hof1] at hhi
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, fun r h0 h1 h2 h3 => ?_, ?_⟩
  · simp (disch := first | assumption | (symm; assumption)) only [get64_set64_ne]
  · simp (disch := first | assumption | (symm; assumption)) only [get64_set64_self, get64_set64_ne]
    rw [hcf2.trans hcf1, hof2]
    linear_combination hlo + 2 ^ 64 * hhi + hmul

theorem mulAcc6Adx_spec {L : Labels} {off_b : Int64} {t0 t1 t2 t3 t4 t5 t6 : Reg64}
    [WellFormedLayout (mulAcc6AdxProg off_b t0 t1 t2 t3 t4 t5 t6)]
    (hnodup : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6] : List Reg64).Nodup)
    (a : Limbs6) (bj : BitVec 64) (Ra Rb : DataMem → Prop) :
    FragmentSpec (mulAcc6AdxProg off_b t0 t1 t2 t3 t4 t5 t6)
      (fun s =>
        s.regs.get64 t6 = 0#64 ∧
        (s.dmem =⋆ Limbs6At (s.regs.get64 .rsi) a ⋆ Ra) ∧
        (s.dmem =⋆ Word64At (s.regs.get64 .rbp + off_b.toBitVec) bj ⋆ Rb))
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
          r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
          s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 t1).toNat : ℤ) +
            2 ^ 128 * ((s'.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 t3).toNat : ℤ) +
            2 ^ 256 * ((s'.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 t5).toNat : ℤ) +
            2 ^ 384 * ((s'.regs.get64 t6).toNat : ℤ) =
          ((Limbs6.mk (s.regs.get64 t0) (s.regs.get64 t1) (s.regs.get64 t2)
              (s.regs.get64 t3) (s.regs.get64 t4) (s.regs.get64 t5)).toNat : ℤ) +
            (a.toNat : ℤ) * (bj.toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨ht6_zero, ha_mem, hb_mem⟩ => by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at hnodup
  refine step_mov_rm rfl hb_mem ?_
  refine step_xorl_self rfl ?_
  intro st0 hcf0 hof0
  let s0 : MachineData := { s with regs := (s.regs.set64 .rdx bj).set64 .rbx 0#64, status := st0 }
  have hm0 : s0.dmem = s.dmem := rfl
  have hdf0 : s0.df = s.df := rfl
  have hzm0 : s0.zmms = s.zmms := rfl
  have hr0_rsi : s0.regs.get64 .rsi = s.regs.get64 .rsi := rfl
  have hr0_rdx : s0.regs.get64 .rdx = bj := rfl
  have hr0_rbx : s0.regs.get64 .rbx = 0#64 := rfl
  kfrag (mulAcc1Adx_spec (off_a := 0) (t_lo := t0) (t_hi := t1) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) a.l0 _)
    (by rw [hm0, hr0_rsi, norm_off0]; exact limbs6_p0 ha_mem)
  intro s1 ⟨hm1, hdf1, hzm1, hfr1, heq0⟩
  have hr1_rsi : s1.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr1 .rsi (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr0_rsi]
  have hr1_rdx : s1.regs.get64 .rdx = bj := by
    rw [hfr1 .rdx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr0_rdx]
  kfrag (mulAcc1Adx_spec (off_a := 8) (t_lo := t1) (t_hi := t2) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) a.l1 _)
    (by rw [hm1, hm0, hr1_rsi, norm_off8]; exact limbs6_p1 ha_mem)
  intro s2 ⟨hm2, hdf2, hzm2, hfr2, heq1⟩
  have hr2_rsi : s2.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr2 .rsi (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr1_rsi]
  have hr2_rdx : s2.regs.get64 .rdx = bj := by
    rw [hfr2 .rdx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr1_rdx]
  kfrag (mulAcc1Adx_spec (off_a := 16) (t_lo := t2) (t_hi := t3) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) a.l2 _)
    (by rw [hm2, hm1, hm0, hr2_rsi, norm_off16]; exact limbs6_p2 ha_mem)
  intro s3 ⟨hm3, hdf3, hzm3, hfr3, heq2⟩
  have hr3_rsi : s3.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr3 .rsi (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr2_rsi]
  have hr3_rdx : s3.regs.get64 .rdx = bj := by
    rw [hfr3 .rdx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr2_rdx]
  kfrag (mulAcc1Adx_spec (off_a := 24) (t_lo := t3) (t_hi := t4) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) a.l3 _)
    (by rw [hm3, hm2, hm1, hm0, hr3_rsi, norm_off24]; exact limbs6_p3 ha_mem)
  intro s4 ⟨hm4, hdf4, hzm4, hfr4, heq3⟩
  have hr4_rsi : s4.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr4 .rsi (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr3_rsi]
  have hr4_rdx : s4.regs.get64 .rdx = bj := by
    rw [hfr4 .rdx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr3_rdx]
  kfrag (mulAcc1Adx_spec (off_a := 32) (t_lo := t4) (t_hi := t5) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) a.l4 _)
    (by rw [hm4, hm3, hm2, hm1, hm0, hr4_rsi, norm_off32]; exact limbs6_p4 ha_mem)
  intro s5 ⟨hm5, hdf5, hzm5, hfr5, heq4⟩
  have hr5_rsi : s5.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr5 .rsi (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr4_rsi]
  have hr5_rdx : s5.regs.get64 .rdx = bj := by
    rw [hfr5 .rdx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr4_rdx]
  kfrag (mulAcc1Adx_spec (off_a := 40) (t_lo := t5) (t_hi := t6) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) a.l5 _)
    (by rw [hm5, hm4, hm3, hm2, hm1, hm0, hr5_rsi, norm_off40]; exact limbs6_p5 ha_mem)
  intro s6 ⟨hm6, hdf6, hzm6, hfr6, heq5⟩
  refine step_adcxq_rr rfl ?_
  intro u6 cf7 st7 hcf7 hof7 heq6
  have hr6_rbx : s6.regs.get64 .rbx = 0#64 := by
    rw [hfr6 .rbx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr5 .rbx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr4 .rbx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr3 .rbx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr2 .rbx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr1 .rbx (by decide) (by decide) (by reg_ne hnodup) (by reg_ne hnodup), hr0_rbx]
  rw [hr6_rbx] at heq6
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, zero_add] at heq6
  have hs0_reg : ∀ r, r ≠ .rbx → r ≠ .rdx → s0.regs.get64 r = s.regs.get64 r := fun r h1 h2 => by
    dsimp only [s0]; rw [get64_set64_ne _ h1.symm, get64_set64_ne _ h2.symm]
  have h_r0_0 : s0.regs.get64 t0 = s.regs.get64 t0 := hs0_reg t0 (by reg_ne hnodup) (by reg_ne hnodup)
  have h_r0_1 : s0.regs.get64 t1 = s.regs.get64 t1 := hs0_reg t1 (by reg_ne hnodup) (by reg_ne hnodup)
  have h_r1_2 : s1.regs.get64 t2 = s.regs.get64 t2 := by
    rw [hfr1 t2 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup), hs0_reg t2 (by reg_ne hnodup) (by reg_ne hnodup)]
  have h_r2_3 : s2.regs.get64 t3 = s.regs.get64 t3 := by
    rw [hfr2 t3 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr1 t3 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup), hs0_reg t3 (by reg_ne hnodup) (by reg_ne hnodup)]
  have h_r3_4 : s3.regs.get64 t4 = s.regs.get64 t4 := by
    rw [hfr3 t4 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr2 t4 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr1 t4 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup), hs0_reg t4 (by reg_ne hnodup) (by reg_ne hnodup)]
  have h_r4_5 : s4.regs.get64 t5 = s.regs.get64 t5 := by
    rw [hfr4 t5 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr3 t5 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr2 t5 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr1 t5 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup), hs0_reg t5 (by reg_ne hnodup) (by reg_ne hnodup)]
  have h_r5_6 : s5.regs.get64 t6 = 0#64 := by
    rw [hfr5 t6 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr4 t6 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr3 t6 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr2 t6 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr1 t6 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup), hs0_reg t6 (by reg_ne hnodup) (by reg_ne hnodup), ht6_zero]
  rw [h_r0_0, h_r0_1, hr0_rdx, show s0.status.cf = false from hcf0,
      show s0.status.of = false from hof0] at heq0
  rw [h_r1_2, hr1_rdx] at heq1
  rw [h_r2_3, hr2_rdx] at heq2
  rw [h_r3_4, hr3_rdx] at heq3
  rw [h_r4_5, hr4_rdx] at heq4
  rw [h_r5_6, hr5_rdx] at heq5
  rw [ite_pow64 s1.status.cf, ite_pow64 s1.status.of] at heq0
  rw [ite_pow64 s2.status.cf, ite_pow64 s2.status.of] at heq1
  rw [ite_pow64 s3.status.cf, ite_pow64 s3.status.of] at heq2
  rw [ite_pow64 s4.status.cf, ite_pow64 s4.status.of] at heq3
  rw [ite_pow64 s5.status.cf, ite_pow64 s5.status.of] at heq4
  rw [ite_pow64 s6.status.cf, ite_pow64 s6.status.of] at heq5
  rw [ite_pow64 cf7] at heq6
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero] at heq0 heq5
  let outNat : ℕ :=
    (s1.regs.get64 t0).toNat + 2 ^ 64 * (s2.regs.get64 t1).toNat +
    2 ^ 128 * (s3.regs.get64 t2).toNat + 2 ^ 192 * (s4.regs.get64 t3).toNat +
    2 ^ 256 * (s5.regs.get64 t4).toNat + 2 ^ 320 * (s6.regs.get64 t5).toNat +
    2 ^ 384 * u6.toNat
  have htele : (outNat : ℤ) + (if s6.status.of then (2 ^ 448 : ℤ) else 0) +
      (if cf7 then (2 ^ 448 : ℤ) else 0) =
      ((Limbs6.mk (s.regs.get64 t0) (s.regs.get64 t1) (s.regs.get64 t2)
          (s.regs.get64 t3) (s.regs.get64 t4) (s.regs.get64 t5)).toNat : ℤ) +
        (a.toNat : ℤ) * (bj.toNat : ℤ) := by
    have hof6_448 : (if s6.status.of then (2 ^ 448 : ℤ) else 0) =
        2 ^ 448 * (if s6.status.of then 1 else 0) := by simp only [mul_ite, mul_one, mul_zero]
    have hcf7_448 : (if cf7 then (2 ^ 448 : ℤ) else 0) =
        2 ^ 448 * (if cf7 then 1 else 0) := by simp only [mul_ite, mul_one, mul_zero]
    rw [hof6_448, hcf7_448]
    dsimp only [outNat, Limbs6.toNat]; push_cast
    linear_combination
      heq0 + 2 ^ 64 * heq1 + 2 ^ 128 * heq2 + 2 ^ 192 * heq3 +
      2 ^ 256 * heq4 + 2 ^ 320 * heq5 + 2 ^ 384 * heq6
  have hnoov := (mulacc6_no_overflow htele).2.2
  refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0]
  · rw [hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  · rw [hzm6, hzm5, hzm4, hzm3, hzm2, hzm1, hzm0]
  · intro r ha hb hc hd h0 h1 h2 h3 h4 h5 h6
    rw [get64_set64_ne _ h6.symm, hfr6 r ha hc h5 h6, hfr5 r ha hc h4 h5,
        hfr4 r ha hc h3 h4, hfr3 r ha hc h2 h3, hfr2 r ha hc h1 h2, hfr1 r ha hc h0 h1]
    dsimp only [s0]; rw [get64_set64_ne _ hb.symm, get64_set64_ne _ hd.symm]
  · rw [get64_set64_ne _ (by reg_ne hnodup), hfr6 t0 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr5 t0 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr4 t0 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr3 t0 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr2 t0 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        get64_set64_ne _ (by reg_ne hnodup), hfr6 t1 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr5 t1 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr4 t1 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr3 t1 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        get64_set64_ne _ (by reg_ne hnodup), hfr6 t2 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr5 t2 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr4 t2 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        get64_set64_ne _ (by reg_ne hnodup), hfr6 t3 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        hfr5 t3 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        get64_set64_ne _ (by reg_ne hnodup), hfr6 t4 (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup) (by reg_ne hnodup),
        get64_set64_ne _ (by reg_ne hnodup), get64_set64_self]
    dsimp only [outNat] at hnoov; push_cast at hnoov; exact hnoov

end P384.MontCommon
