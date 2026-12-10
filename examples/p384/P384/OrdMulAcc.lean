import P384.MontMulAccAdx
import P384.MontMulAccNohw
import P384.OrdSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open P384.MontCommon
open P384.OrdSpec

namespace P384.OrdMulAcc

local macro "expand_nodup " h:ident : tactic =>
  `(tactic| (
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, and_assoc] at $h:ident
    repeat (rcases $h:ident with ⟨_, $h:ident⟩)))

local macro "ne_reg" : tactic =>
  `(tactic| first | decide | assumption | (symm; assumption))

local macro "step_acc_adx " r1:ident r2:ident ai:term:max off:ident proj:ident ha:ident s:ident hm:ident hdf:ident hzm:ident hfr:ident heq:ident hsi:ident hms:term,+ : tactic =>
  `(tactic| (
    kfrag (mulAcc1Adx_spec (t_lo := $r1) (t_hi := $r2) (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg) $ai _)
      (by rw [$[$hms:term],*]; rw [$hsi:ident, $off:ident]; exact $proj $ha:ident)
    intro $s ⟨$hm, $hdf, $hzm, $hfr, $heq⟩))

local macro "step_acc_nohw " r1:ident ai:term:max off:ident proj:ident ha:ident s:ident hm:ident hdf:ident hzm:ident hfr:ident heq:ident hsi:ident hms:term,+ : tactic =>
  `(tactic| (
    kfrag (mulAcc1Nohw_spec (ti := $r1) (by ne_reg) (by ne_reg) (by ne_reg) $ai _)
      (by rw [$[$hms:term],*]; rw [$hsi:ident, $off:ident]; exact $proj $ha:ident)
    intro $s ⟨$hm, $hdf, $hzm, $hfr, $heq⟩))

def ordMulAccAdxProg (off_b : Int64) (t0 t1 t2 t3 t4 t5 t6 t7 : Reg64) : Program :=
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
    adoxq %rbx, %❰.low t7 .W64❱
    adcq $0, %❰.low t7 .W64❱
  ⸩

theorem ordMulAccAdx_spec {L : Labels} {off_b : Int64} {t0 t1 t2 t3 t4 t5 t6 t7 : Reg64}
    [WellFormedLayout (ordMulAccAdxProg off_b t0 t1 t2 t3 t4 t5 t6 t7)]
    (hnodup : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6, t7] : List Reg64).Nodup)
    (a : Limbs6) (bj : BitVec 64) (Ra Rb : DataMem → Prop) :
    FragmentSpec (ordMulAccAdxProg off_b t0 t1 t2 t3 t4 t5 t6 t7)
      (fun s =>
        s.regs.get64 t7 = 0#64 ∧
        (s.regs.get64 t0).toNat + 2 ^ 64 * (s.regs.get64 t1).toNat +
          2 ^ 128 * (s.regs.get64 t2).toNat + 2 ^ 192 * (s.regs.get64 t3).toNat +
          2 ^ 256 * (s.regs.get64 t4).toNat + 2 ^ 320 * (s.regs.get64 t5).toNat +
          2 ^ 384 * (s.regs.get64 t6).toNat < 2 * 2 ^ 384 ∧
        (s.dmem =⋆ Limbs6At (s.regs.get64 .rsi) a ⋆ Ra) ∧
        (s.dmem =⋆ Word64At (s.regs.get64 .rbp + off_b.toBitVec) bj ⋆ Rb))
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
          r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → r ≠ t7 →
          s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 t1).toNat : ℤ) +
            2 ^ 128 * ((s'.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 t3).toNat : ℤ) +
            2 ^ 256 * ((s'.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 t5).toNat : ℤ) +
            2 ^ 384 * ((s'.regs.get64 t6).toNat : ℤ) + 2 ^ 448 * ((s'.regs.get64 t7).toNat : ℤ) =
          ((s.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 t1).toNat : ℤ) +
            2 ^ 128 * ((s.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 t3).toNat : ℤ) +
            2 ^ 256 * ((s.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 t5).toNat : ℤ) +
            2 ^ 384 * ((s.regs.get64 t6).toNat : ℤ) +
            (a.toNat : ℤ) * (bj.toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨ht7_zero, hS_bound, ha_mem, hb_mem⟩ => by
  expand_nodup hnodup
  refine step_mov_rm rfl hb_mem ?_
  refine step_xorl_self rfl ?_
  intro st0 hcf0 hof0
  let s0 : MachineData := { s with regs := (s.regs.set64 .rdx bj).set64 .rbx 0#64, status := st0 }
  have hm0 : s0.dmem = s.dmem := rfl
  have hdf0 : s0.df = s.df := rfl
  have hzm0 : s0.zmms = s.zmms := rfl
  have hr0_rsi : s0.regs.get64 .rsi = s.regs.get64 .rsi := rfl
  step_acc_adx t0 t1 a.l0 norm_off0 limbs6_p0 ha_mem s1 hm1 hdf1 hzm1 hfr1 heq0 hr0_rsi hm0
  have hr1_rsi : s1.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr1 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr0_rsi]
  step_acc_adx t1 t2 a.l1 norm_off8 limbs6_p1 ha_mem s2 hm2 hdf2 hzm2 hfr2 heq1 hr1_rsi hm1, hm0
  have hr2_rsi : s2.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr2 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr1_rsi]
  step_acc_adx t2 t3 a.l2 norm_off16 limbs6_p2 ha_mem s3 hm3 hdf3 hzm3 hfr3 heq2 hr2_rsi hm2, hm1, hm0
  have hr3_rsi : s3.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr3 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr2_rsi]
  step_acc_adx t3 t4 a.l3 norm_off24 limbs6_p3 ha_mem s4 hm4 hdf4 hzm4 hfr4 heq3 hr3_rsi hm3, hm2, hm1, hm0
  have hr4_rsi : s4.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr4 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr3_rsi]
  step_acc_adx t4 t5 a.l4 norm_off32 limbs6_p4 ha_mem s5 hm5 hdf5 hzm5 hfr5 heq4 hr4_rsi hm4, hm3, hm2, hm1, hm0
  have hr5_rsi : s5.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr5 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr4_rsi]
  step_acc_adx t5 t6 a.l5 norm_off40 limbs6_p5 ha_mem s6 hm6 hdf6 hzm6 hfr6 heq5 hr5_rsi hm5, hm4, hm3, hm2, hm1, hm0
  refine step_adcxq_rr rfl ?_; intro u6 cf7 st7 hcf7 hof7 heq6
  refine step_adoxq_rr rfl ?_; intro w7 of7 st8 hcf8 _ heq7
  refine step_adc_ri0 rfl ?_; intro u7 cf8 st9 _ heq8
  simp (discharger := ne_reg) only [hfr6, hfr5, hfr4, hfr3, hfr2, hfr1,
    get64_set64_self, get64_set64_ne, ht7_zero, hcf0, hof0, hof7, hcf8, hcf7,
    ite_pow64, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, mul_zero,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero] at heq0 heq1 heq2 heq3 heq4 heq5 heq6 heq7 heq8
  let outNat : ℕ :=
    (s1.regs.get64 t0).toNat + 2 ^ 64 * (s2.regs.get64 t1).toNat +
    2 ^ 128 * (s3.regs.get64 t2).toNat + 2 ^ 192 * (s4.regs.get64 t3).toNat +
    2 ^ 256 * (s5.regs.get64 t4).toNat + 2 ^ 320 * (s6.regs.get64 t5).toNat +
    2 ^ 384 * u6.toNat + 2 ^ 448 * u7.toNat
  let inNat : ℕ :=
    (s.regs.get64 t0).toNat + 2 ^ 64 * (s.regs.get64 t1).toNat +
    2 ^ 128 * (s.regs.get64 t2).toNat + 2 ^ 192 * (s.regs.get64 t3).toNat +
    2 ^ 256 * (s.regs.get64 t4).toNat + 2 ^ 320 * (s.regs.get64 t5).toNat +
    2 ^ 384 * (s.regs.get64 t6).toNat
  have h512 : ∀ b : Bool, (if b then ((2 ^ 512 : ℕ) : ℤ) else 0) =
      2 ^ 512 * (if b then (1 : ℤ) else 0) := fun b => by cases b <;> simp
  have htele : (outNat : ℤ) + (if of7 then ((2 ^ 512 : ℕ) : ℤ) else 0) +
      (if cf8 then ((2 ^ 512 : ℕ) : ℤ) else 0) =
      ((inNat + a.toNat * bj.toNat : ℕ) : ℤ) := by
    rw [h512 of7, h512 cf8]
    dsimp only [outNat, inNat, Limbs6.toNat]; push_cast
    linear_combination
      heq0 + 2 ^ 64 * heq1 + 2 ^ 128 * heq2 + 2 ^ 192 * heq3 +
      2 ^ 256 * heq4 + 2 ^ 320 * heq5 + 2 ^ 384 * heq6 + 2 ^ 448 * (heq7 + heq8)
  have hlt512 : inNat + a.toNat * bj.toNat < 2 ^ 512 := by
    have hb := ord_mulacc7_bound a bj hS_bound
    have : (2 ^ 448 + 2 ^ 384 : ℕ) < 2 ^ 512 := by norm_num
    omega
  have hclean := ord_no_ov2 htele hlt512
  refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0]
  · rw [hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  · rw [hzm6, hzm5, hzm4, hzm3, hzm2, hzm1, hzm0]
  · intro r ha hb hc hd h0 h1 h2 h3 h4 h5 h6 h7
    simp (discharger := ne_reg) only [get64_set64_ne, hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]
  · simp (discharger := ne_reg) only [get64_set64_self, get64_set64_ne, hfr6, hfr5, hfr4, hfr3, hfr2]
    dsimp only [outNat, inNat] at hclean; push_cast at hclean; exact hclean

def ordMulAccNohwProg (off_b : Int64) (t0 t1 t2 t3 t4 t5 t6 t7 : Reg64) : Program :=
  ⸨prog|
    movq ❰off_b❱(%rbp), %rcx
    xorl %ebx, %ebx
  ⸩ ++
  mulAcc1NohwProg 0 t0 ++
  mulAcc1NohwProg 8 t1 ++
  mulAcc1NohwProg 16 t2 ++
  mulAcc1NohwProg 24 t3 ++
  mulAcc1NohwProg 32 t4 ++
  mulAcc1NohwProg 40 t5 ++
  ⸨prog|
    addq %rbx, %❰.low t6 .W64❱
    adcq $0, %❰.low t7 .W64❱
  ⸩

theorem ordMulAccNohw_spec {L : Labels} {off_b : Int64} {t0 t1 t2 t3 t4 t5 t6 t7 : Reg64}
    [WellFormedLayout (ordMulAccNohwProg off_b t0 t1 t2 t3 t4 t5 t6 t7)]
    (hnodup : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6, t7] : List Reg64).Nodup)
    (a : Limbs6) (bj : BitVec 64) (Ra Rb : DataMem → Prop) :
    FragmentSpec (ordMulAccNohwProg off_b t0 t1 t2 t3 t4 t5 t6 t7)
      (fun s =>
        s.regs.get64 t7 = 0#64 ∧
        (s.dmem =⋆ Limbs6At (s.regs.get64 .rsi) a ⋆ Ra) ∧
        (s.dmem =⋆ Word64At (s.regs.get64 .rbp + off_b.toBitVec) bj ⋆ Rb))
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
          r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → r ≠ t7 →
          s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 t1).toNat : ℤ) +
            2 ^ 128 * ((s'.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 t3).toNat : ℤ) +
            2 ^ 256 * ((s'.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 t5).toNat : ℤ) +
            2 ^ 384 * ((s'.regs.get64 t6).toNat : ℤ) + 2 ^ 448 * ((s'.regs.get64 t7).toNat : ℤ) =
          ((s.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 t1).toNat : ℤ) +
            2 ^ 128 * ((s.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 t3).toNat : ℤ) +
            2 ^ 256 * ((s.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 t5).toNat : ℤ) +
            2 ^ 384 * ((s.regs.get64 t6).toNat : ℤ) +
            (a.toNat : ℤ) * (bj.toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨ht7_zero, ha_mem, hb_mem⟩ => by
  expand_nodup hnodup
  refine step_mov_rm rfl hb_mem ?_
  refine step_xorl_self rfl ?_
  intro st0 _ _
  let s0 : MachineData := { s with regs := (s.regs.set64 .rcx bj).set64 .rbx 0#64, status := st0 }
  have hm0 : s0.dmem = s.dmem := rfl
  have hdf0 : s0.df = s.df := rfl
  have hzm0 : s0.zmms = s.zmms := rfl
  have hr0_rsi : s0.regs.get64 .rsi = s.regs.get64 .rsi := rfl
  step_acc_nohw t0 a.l0 norm_off0 limbs6_p0 ha_mem s1 hm1 hdf1 hzm1 hfr1 heq0 hr0_rsi hm0
  have hr1_rsi : s1.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr1 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr0_rsi]
  step_acc_nohw t1 a.l1 norm_off8 limbs6_p1 ha_mem s2 hm2 hdf2 hzm2 hfr2 heq1 hr1_rsi hm1, hm0
  have hr2_rsi : s2.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr2 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr1_rsi]
  step_acc_nohw t2 a.l2 norm_off16 limbs6_p2 ha_mem s3 hm3 hdf3 hzm3 hfr3 heq2 hr2_rsi hm2, hm1, hm0
  have hr3_rsi : s3.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr3 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr2_rsi]
  step_acc_nohw t3 a.l3 norm_off24 limbs6_p3 ha_mem s4 hm4 hdf4 hzm4 hfr4 heq3 hr3_rsi hm3, hm2, hm1, hm0
  have hr4_rsi : s4.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr4 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr3_rsi]
  step_acc_nohw t4 a.l4 norm_off32 limbs6_p4 ha_mem s5 hm5 hdf5 hzm5 hfr5 heq4 hr4_rsi hm4, hm3, hm2, hm1, hm0
  have hr5_rsi : s5.regs.get64 .rsi = s.regs.get64 .rsi := by rw [hfr5 .rsi (by ne_reg) (by ne_reg) (by ne_reg) (by ne_reg), hr4_rsi]
  step_acc_nohw t5 a.l5 norm_off40 limbs6_p5 ha_mem s6 hm6 hdf6 hzm6 hfr6 heq5 hr5_rsi hm5, hm4, hm3, hm2, hm1, hm0
  refine step_add_rr rfl ?_; intro u6 cf6 st7 hst7 heq6
  refine step_adc_r_zero_of_zero rfl
    (by simp (discharger := ne_reg) only [get64_set64_ne, hfr6, hfr5, hfr4, hfr3, hfr2, hfr1, ht7_zero]) ?_
  intro st8
  simp (discharger := ne_reg) only [hfr6, hfr5, hfr4, hfr3, hfr2, hfr1,
    get64_set64_self, get64_set64_ne,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero, ite_pow64] at heq0 heq1 heq2 heq3 heq4 heq5 heq6
  have hu7_eq : 2 ^ 448 * ((BitVec.ofNat 64 st7.cf.toNat).toNat : ℤ) =
      2 ^ 384 * (if cf6 then (2 ^ 64 : ℤ) else 0) := by
    rw [hst7]; cases cf6 <;> simp
  refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0]
  · rw [hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  · rw [hzm6, hzm5, hzm4, hzm3, hzm2, hzm1, hzm0]
  · intro r ha hb hc hd h0 h1 h2 h3 h4 h5 h6 h7
    simp (discharger := ne_reg) only [get64_set64_ne, hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]
  · simp (discharger := ne_reg) only [get64_set64_self, get64_set64_ne, hfr6, hfr5, hfr4, hfr3, hfr2]
    rw [hu7_eq, ite_pow64 cf6]
    dsimp only [Limbs6.toNat]; push_cast
    linear_combination
      heq0 + 2 ^ 64 * heq1 + 2 ^ 128 * heq2 + 2 ^ 192 * heq3 +
      2 ^ 256 * heq4 + 2 ^ 320 * heq5 + 2 ^ 384 * heq6

end P384.OrdMulAcc
