import P384.MontSep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.MontCommon

def mulAcc1AdxProg (off_a : Int64) (t_lo t_hi : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.mulx (.low .rcx .W64) (.low .rax .W64)
    (.mem ⟨some (.reg .rsi), none, .int64 off_a⟩))),
  .instr (.regular .W64 .W64 (.adcx (.low t_lo .W64) (.reg (.low .rax .W64)))),
  .instr (.regular .W64 .W64 (.adox (.low t_hi .W64) (.reg (.low .rcx .W64))))
]

def mulAcc6AdxProg (off_b : Int64) (t0 t1 t2 t3 t4 t5 t6 : Reg64) : Program :=
  [ .instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64))
      (.regOrMem (.mem ⟨some (.reg .rbp), none, .int64 off_b⟩)))),
    .instr (.regular .W64 .W32 (.xor (.reg (.low .rbx .W32)) (.regOrMem (.reg (.low .rbx .W32))))) ] ++
  mulAcc1AdxProg 0 t0 t1 ++
  mulAcc1AdxProg 8 t1 t2 ++
  mulAcc1AdxProg 16 t2 t3 ++
  mulAcc1AdxProg 24 t3 t4 ++
  mulAcc1AdxProg 32 t4 t5 ++
  mulAcc1AdxProg 40 t5 t6 ++
  [ .instr (.regular .W64 .W64 (.adcx (.low t6 .W64) (.reg (.low .rbx .W64)))) ]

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
  have h_rax_rcx : Reg64.rax ≠ .rcx := by decide
  refine step_mulxq_rm rfl hmem ?_
  intro plo phi hmul
  refine step_adcxq_rr rfl ?_
  intro v_lo cf' st1 hcf1 hof1 hlo
  rw [get64_set64_ne _ h_rax_rcx.symm, get64_set64_self,
      get64_set64_ne _ h_lo_rcx.symm, get64_set64_ne _ h_lo_rax.symm] at hlo
  refine step_adoxq_rr rfl ?_
  intro v_hi of' st2 hcf2 hof2 hhi
  rw [get64_set64_ne _ h_lo_rcx, get64_set64_self,
      get64_set64_ne _ h_lo_hi, get64_set64_ne _ h_hi_rcx.symm,
      get64_set64_ne _ h_hi_rax.symm, hof1] at hhi
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro r h0 h1 h2 h3
    rw [get64_set64_ne _ h3.symm, get64_set64_ne _ h2.symm,
        get64_set64_ne _ h1.symm, get64_set64_ne _ h0.symm]
  · rw [get64_set64_ne _ h_lo_hi.symm, get64_set64_self, get64_set64_self,
        hcf2.trans hcf1, hof2]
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
  have hne : ∀ {i j : Nat} (hi : i < 13) (hj : j < 13), i ≠ j →
      ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6] : List Reg64)[i] ≠
      ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6] : List Reg64)[j] :=
    fun hi hj hij => ne_of_nodup hnodup hi hj hij
  have h0a := hne (i := 6) (j := 0) (by decide) (by decide) (by decide)
  have h0b := hne (i := 6) (j := 1) (by decide) (by decide) (by decide)
  have h0c := hne (i := 6) (j := 2) (by decide) (by decide) (by decide)
  have h0d := hne (i := 6) (j := 3) (by decide) (by decide) (by decide)
  have h0s := hne (i := 6) (j := 4) (by decide) (by decide) (by decide)
  have h1a := hne (i := 7) (j := 0) (by decide) (by decide) (by decide)
  have h1b := hne (i := 7) (j := 1) (by decide) (by decide) (by decide)
  have h1c := hne (i := 7) (j := 2) (by decide) (by decide) (by decide)
  have h1d := hne (i := 7) (j := 3) (by decide) (by decide) (by decide)
  have h1s := hne (i := 7) (j := 4) (by decide) (by decide) (by decide)
  have h2a := hne (i := 8) (j := 0) (by decide) (by decide) (by decide)
  have h2b := hne (i := 8) (j := 1) (by decide) (by decide) (by decide)
  have h2c := hne (i := 8) (j := 2) (by decide) (by decide) (by decide)
  have h2d := hne (i := 8) (j := 3) (by decide) (by decide) (by decide)
  have h2s := hne (i := 8) (j := 4) (by decide) (by decide) (by decide)
  have h3a := hne (i := 9) (j := 0) (by decide) (by decide) (by decide)
  have h3b := hne (i := 9) (j := 1) (by decide) (by decide) (by decide)
  have h3c := hne (i := 9) (j := 2) (by decide) (by decide) (by decide)
  have h3d := hne (i := 9) (j := 3) (by decide) (by decide) (by decide)
  have h3s := hne (i := 9) (j := 4) (by decide) (by decide) (by decide)
  have h4a := hne (i := 10) (j := 0) (by decide) (by decide) (by decide)
  have h4b := hne (i := 10) (j := 1) (by decide) (by decide) (by decide)
  have h4c := hne (i := 10) (j := 2) (by decide) (by decide) (by decide)
  have h4d := hne (i := 10) (j := 3) (by decide) (by decide) (by decide)
  have h4s := hne (i := 10) (j := 4) (by decide) (by decide) (by decide)
  have h5a := hne (i := 11) (j := 0) (by decide) (by decide) (by decide)
  have h5b := hne (i := 11) (j := 1) (by decide) (by decide) (by decide)
  have h5c := hne (i := 11) (j := 2) (by decide) (by decide) (by decide)
  have h5d := hne (i := 11) (j := 3) (by decide) (by decide) (by decide)
  have h5s := hne (i := 11) (j := 4) (by decide) (by decide) (by decide)
  have h6a := hne (i := 12) (j := 0) (by decide) (by decide) (by decide)
  have h6b := hne (i := 12) (j := 1) (by decide) (by decide) (by decide)
  have h6c := hne (i := 12) (j := 2) (by decide) (by decide) (by decide)
  have h6d := hne (i := 12) (j := 3) (by decide) (by decide) (by decide)
  have h6s := hne (i := 12) (j := 4) (by decide) (by decide) (by decide)
  have h01 := hne (i := 6) (j := 7) (by decide) (by decide) (by decide)
  have h02 := hne (i := 6) (j := 8) (by decide) (by decide) (by decide)
  have h03 := hne (i := 6) (j := 9) (by decide) (by decide) (by decide)
  have h04 := hne (i := 6) (j := 10) (by decide) (by decide) (by decide)
  have h05 := hne (i := 6) (j := 11) (by decide) (by decide) (by decide)
  have h06 := hne (i := 6) (j := 12) (by decide) (by decide) (by decide)
  have h12 := hne (i := 7) (j := 8) (by decide) (by decide) (by decide)
  have h13 := hne (i := 7) (j := 9) (by decide) (by decide) (by decide)
  have h14 := hne (i := 7) (j := 10) (by decide) (by decide) (by decide)
  have h15 := hne (i := 7) (j := 11) (by decide) (by decide) (by decide)
  have h16 := hne (i := 7) (j := 12) (by decide) (by decide) (by decide)
  have h23 := hne (i := 8) (j := 9) (by decide) (by decide) (by decide)
  have h24 := hne (i := 8) (j := 10) (by decide) (by decide) (by decide)
  have h25 := hne (i := 8) (j := 11) (by decide) (by decide) (by decide)
  have h26 := hne (i := 8) (j := 12) (by decide) (by decide) (by decide)
  have h34 := hne (i := 9) (j := 10) (by decide) (by decide) (by decide)
  have h35 := hne (i := 9) (j := 11) (by decide) (by decide) (by decide)
  have h36 := hne (i := 9) (j := 12) (by decide) (by decide) (by decide)
  have h45 := hne (i := 10) (j := 11) (by decide) (by decide) (by decide)
  have h46 := hne (i := 10) (j := 12) (by decide) (by decide) (by decide)
  have h56 := hne (i := 11) (j := 12) (by decide) (by decide) (by decide)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0a h0b h0c h0d h0s h1a h1b h1c h1d h1s h2a h2b h2c h2d h2s h3a h3b h3c h3d h3s h4a h4b h4c h4d h4s h5a h5b h5c h5d h5s h6a h6b h6c h6d h6s h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  refine step_mov_rm rfl hb_mem ?_
  refine step_xorl_self rfl ?_
  intro st0 hcf0 hof0
  let s0 : MachineData := { s with regs := (s.regs.set64 .rdx bj).set64 .rbx 0#64, status := st0 }
  have hm0 : s0.dmem = s.dmem := rfl
  have hdf0 : s0.df = s.df := rfl
  have hzm0 : s0.zmms = s.zmms := rfl
  have hregs0 : s0.regs = (s.regs.set64 .rdx bj).set64 .rbx 0#64 := rfl
  have hs0_cf : s0.status.cf = false := hcf0
  have hs0_of : s0.status.of = false := hof0
  have hr0_rsi : s0.regs.get64 .rsi = s.regs.get64 .rsi := rfl
  have hr0_rdx : s0.regs.get64 .rdx = bj := rfl
  have hr0_rbx : s0.regs.get64 .rbx = 0#64 := rfl
  kfrag (mulAcc1Adx_spec h0a h0c h1a h1c h01 a.l0 _)
    (by rw [hm0, hr0_rsi, norm_off0]; exact limbs6_p0 ha_mem)
  intro s1 ⟨hm1, hdf1, hzm1, hfr1, heq0⟩
  have hr1_rsi : s1.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr1 .rsi (by decide) (by decide) h0s.symm h1s.symm, hr0_rsi]
  have hr1_rdx : s1.regs.get64 .rdx = bj := by
    rw [hfr1 .rdx (by decide) (by decide) h0d.symm h1d.symm, hr0_rdx]
  kfrag (mulAcc1Adx_spec h1a h1c h2a h2c h12 a.l1 _)
    (by rw [hm1, hm0, hr1_rsi, norm_off8]; exact limbs6_p1 ha_mem)
  intro s2 ⟨hm2, hdf2, hzm2, hfr2, heq1⟩
  have hr2_rsi : s2.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr2 .rsi (by decide) (by decide) h1s.symm h2s.symm, hr1_rsi]
  have hr2_rdx : s2.regs.get64 .rdx = bj := by
    rw [hfr2 .rdx (by decide) (by decide) h1d.symm h2d.symm, hr1_rdx]
  kfrag (mulAcc1Adx_spec h2a h2c h3a h3c h23 a.l2 _)
    (by rw [hm2, hm1, hm0, hr2_rsi, norm_off16]; exact limbs6_p2 ha_mem)
  intro s3 ⟨hm3, hdf3, hzm3, hfr3, heq2⟩
  have hr3_rsi : s3.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr3 .rsi (by decide) (by decide) h2s.symm h3s.symm, hr2_rsi]
  have hr3_rdx : s3.regs.get64 .rdx = bj := by
    rw [hfr3 .rdx (by decide) (by decide) h2d.symm h3d.symm, hr2_rdx]
  kfrag (mulAcc1Adx_spec h3a h3c h4a h4c h34 a.l3 _)
    (by rw [hm3, hm2, hm1, hm0, hr3_rsi, norm_off24]; exact limbs6_p3 ha_mem)
  intro s4 ⟨hm4, hdf4, hzm4, hfr4, heq3⟩
  have hr4_rsi : s4.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr4 .rsi (by decide) (by decide) h3s.symm h4s.symm, hr3_rsi]
  have hr4_rdx : s4.regs.get64 .rdx = bj := by
    rw [hfr4 .rdx (by decide) (by decide) h3d.symm h4d.symm, hr3_rdx]
  kfrag (mulAcc1Adx_spec h4a h4c h5a h5c h45 a.l4 _)
    (by rw [hm4, hm3, hm2, hm1, hm0, hr4_rsi, norm_off32]; exact limbs6_p4 ha_mem)
  intro s5 ⟨hm5, hdf5, hzm5, hfr5, heq4⟩
  have hr5_rsi : s5.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr5 .rsi (by decide) (by decide) h4s.symm h5s.symm, hr4_rsi]
  have hr5_rdx : s5.regs.get64 .rdx = bj := by
    rw [hfr5 .rdx (by decide) (by decide) h4d.symm h5d.symm, hr4_rdx]
  kfrag (mulAcc1Adx_spec h5a h5c h6a h6c h56 a.l5 _)
    (by rw [hm5, hm4, hm3, hm2, hm1, hm0, hr5_rsi, norm_off40]; exact limbs6_p5 ha_mem)
  intro s6 ⟨hm6, hdf6, hzm6, hfr6, heq5⟩
  refine step_adcxq_rr rfl ?_
  intro u6 cf7 st7 hcf7 hof7 heq6
  have hr6_rbx : s6.regs.get64 .rbx = 0#64 := by
    rw [hfr6 .rbx (by decide) (by decide) h5b.symm h6b.symm,
        hfr5 .rbx (by decide) (by decide) h4b.symm h5b.symm,
        hfr4 .rbx (by decide) (by decide) h3b.symm h4b.symm,
        hfr3 .rbx (by decide) (by decide) h2b.symm h3b.symm,
        hfr2 .rbx (by decide) (by decide) h1b.symm h2b.symm,
        hfr1 .rbx (by decide) (by decide) h0b.symm h1b.symm, hr0_rbx]
  rw [hr6_rbx] at heq6
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, zero_add] at heq6
  have h_r0_0 : s0.regs.get64 t0 = s.regs.get64 t0 := by
    rw [hregs0, get64_set64_ne _ h0b.symm, get64_set64_ne _ h0d.symm]
  have h_r0_1 : s0.regs.get64 t1 = s.regs.get64 t1 := by
    rw [hregs0, get64_set64_ne _ h1b.symm, get64_set64_ne _ h1d.symm]
  have h_r1_2 : s1.regs.get64 t2 = s.regs.get64 t2 := by
    rw [hfr1 t2 h2a h2c h02.symm h12.symm, hregs0, get64_set64_ne _ h2b.symm, get64_set64_ne _ h2d.symm]
  have h_r2_3 : s2.regs.get64 t3 = s.regs.get64 t3 := by
    rw [hfr2 t3 h3a h3c h13.symm h23.symm, hfr1 t3 h3a h3c h03.symm h13.symm,
        hregs0, get64_set64_ne _ h3b.symm, get64_set64_ne _ h3d.symm]
  have h_r3_4 : s3.regs.get64 t4 = s.regs.get64 t4 := by
    rw [hfr3 t4 h4a h4c h24.symm h34.symm, hfr2 t4 h4a h4c h14.symm h24.symm,
        hfr1 t4 h4a h4c h04.symm h14.symm, hregs0, get64_set64_ne _ h4b.symm, get64_set64_ne _ h4d.symm]
  have h_r4_5 : s4.regs.get64 t5 = s.regs.get64 t5 := by
    rw [hfr4 t5 h5a h5c h35.symm h45.symm, hfr3 t5 h5a h5c h25.symm h35.symm,
        hfr2 t5 h5a h5c h15.symm h25.symm, hfr1 t5 h5a h5c h05.symm h15.symm,
        hregs0, get64_set64_ne _ h5b.symm, get64_set64_ne _ h5d.symm]
  have h_r5_6 : s5.regs.get64 t6 = 0#64 := by
    rw [hfr5 t6 h6a h6c h46.symm h56.symm, hfr4 t6 h6a h6c h36.symm h46.symm,
        hfr3 t6 h6a h6c h26.symm h36.symm, hfr2 t6 h6a h6c h16.symm h26.symm,
        hfr1 t6 h6a h6c h06.symm h16.symm, hregs0, get64_set64_ne _ h6b.symm,
        get64_set64_ne _ h6d.symm, ht6_zero]
  rw [h_r0_0, h_r0_1, hr0_rdx, hs0_cf, hs0_of] at heq0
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
  rw [ite_pow64 s6.status.cf] at heq5
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero] at heq0 heq5
  let outNat : ℕ :=
    (s1.regs.get64 t0).toNat + 2 ^ 64 * (s2.regs.get64 t1).toNat +
    2 ^ 128 * (s3.regs.get64 t2).toNat + 2 ^ 192 * (s4.regs.get64 t3).toNat +
    2 ^ 256 * (s5.regs.get64 t4).toNat + 2 ^ 320 * (s6.regs.get64 t5).toNat +
    2 ^ 384 * u6.toNat
  rw [ite_pow64 s6.status.of] at heq5; rw [ite_pow64 cf7] at heq6
  have hof6_448 : (if s6.status.of then (2 ^ 448 : ℤ) else 0) = 2 ^ 448 * (if s6.status.of then (1 : ℤ) else 0) := by
    cases s6.status.of <;> simp
  have hcf7_448 : (if cf7 then (2 ^ 448 : ℤ) else 0) = 2 ^ 448 * (if cf7 then (1 : ℤ) else 0) := by
    cases cf7 <;> simp
  have htele : (outNat : ℤ) + (if s6.status.of then (2 ^ 448 : ℤ) else 0) +
      (if cf7 then (2 ^ 448 : ℤ) else 0) =
      ((Limbs6.mk (s.regs.get64 t0) (s.regs.get64 t1) (s.regs.get64 t2)
          (s.regs.get64 t3) (s.regs.get64 t4) (s.regs.get64 t5)).toNat : ℤ) +
        (a.toNat : ℤ) * (bj.toNat : ℤ) := by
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
        hfr4 r ha hc h3 h4, hfr3 r ha hc h2 h3, hfr2 r ha hc h1 h2, hfr1 r ha hc h0 h1,
        hregs0, get64_set64_ne _ hb.symm, get64_set64_ne _ hd.symm]
  · rw [get64_set64_ne _ h06.symm, hfr6 t0 h0a h0c h05 h06,
        hfr5 t0 h0a h0c h04 h05, hfr4 t0 h0a h0c h03 h04,
        hfr3 t0 h0a h0c h02 h03, hfr2 t0 h0a h0c h01 h02,
        get64_set64_ne _ h16.symm, hfr6 t1 h1a h1c h15 h16,
        hfr5 t1 h1a h1c h14 h15, hfr4 t1 h1a h1c h13 h14,
        hfr3 t1 h1a h1c h12 h13,
        get64_set64_ne _ h26.symm, hfr6 t2 h2a h2c h25 h26,
        hfr5 t2 h2a h2c h24 h25, hfr4 t2 h2a h2c h23 h24,
        get64_set64_ne _ h36.symm, hfr6 t3 h3a h3c h35 h36,
        hfr5 t3 h3a h3c h34 h35,
        get64_set64_ne _ h46.symm, hfr6 t4 h4a h4c h45 h46,
        get64_set64_ne _ h56.symm, get64_set64_self]
    dsimp only [outNat] at hnoov; push_cast at hnoov; exact hnoov

end P384.MontCommon
