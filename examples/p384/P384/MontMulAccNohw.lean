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

def mulAcc1NohwProg (off_a : Int64) (ti : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.mul (.mem ⟨some (.reg .rsi), none, .int64 off_a⟩))),
  .instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.add (.reg (.low ti .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rdx .W64)))))
]

def mulAcc6NohwProg (off_b : Int64) (t0 t1 t2 t3 t4 t5 t6 : Reg64) : Program :=
  [ .instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64))
      (.regOrMem (.mem ⟨some (.reg .rbp), none, .int64 off_b⟩)))),
    .instr (.regular .W64 .W32 (.xor (.reg (.low .rbx .W32)) (.regOrMem (.reg (.low .rbx .W32))))) ] ++
  mulAcc1NohwProg 0 t0 ++
  mulAcc1NohwProg 8 t1 ++
  mulAcc1NohwProg 16 t2 ++
  mulAcc1NohwProg 24 t3 ++
  mulAcc1NohwProg 32 t4 ++
  mulAcc1NohwProg 40 t5 ++
  [ .instr (.regular .W64 .W64 (.mov (.reg (.low t6 .W64)) (.regOrMem (.reg (.low .rbx .W64))))) ]

theorem mul1_acc2_no_overflow {a b c d lo hi : BitVec 64} {c1 c2 : Bool}
    (h : (lo.toNat : ℤ) + 2 ^ 64 * (hi.toNat : ℤ) +
        (if c1 then (2 ^ 128 : ℤ) else 0) + (if c2 then (2 ^ 128 : ℤ) else 0) =
      (a.toNat : ℤ) * (b.toNat : ℤ) + (c.toNat : ℤ) + (d.toNat : ℤ)) :
    (lo.toNat : ℤ) + 2 ^ 64 * (hi.toNat : ℤ) =
      (a.toNat : ℤ) * (b.toNat : ℤ) + (c.toNat : ℤ) + (d.toNat : ℤ) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  have hbound : a.toNat * b.toNat + c.toNat + d.toNat < 2 ^ 128 := by nlinarith
  have hbound_z : (a.toNat : ℤ) * (b.toNat : ℤ) + (c.toNat : ℤ) + (d.toNat : ℤ) < 2 ^ 128 := by
    exact_mod_cast hbound
  cases c1 <;> cases c2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h ⊢ <;>
    linarith

theorem mulAcc1Nohw_spec {L : Labels} {off_a : Int64} {ti : Reg64}
    [WellFormedLayout (mulAcc1NohwProg off_a ti)]
    (h_ti_rax : ti ≠ .rax) (h_ti_rbx : ti ≠ .rbx) (h_ti_rdx : ti ≠ .rdx)
    (ai : BitVec 64) (R : DataMem → Prop) :
    FragmentSpec (mulAcc1NohwProg off_a ti)
      (fun s => s.dmem =⋆ Word64At (s.regs.get64 .rsi + off_a.toBitVec) ai ⋆ R)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rdx → r ≠ ti → s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 ti).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 .rbx).toNat : ℤ) =
          ((s.regs.get64 ti).toNat : ℤ) + ((s.regs.get64 .rbx).toNat : ℤ) +
            (ai.toNat : ℤ) * ((s.regs.get64 .rcx).toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
  have h_rax_rbx : Reg64.rax ≠ .rbx := by decide
  have h_rax_rdx : Reg64.rax ≠ .rdx := by decide
  have h_rbx_rdx : Reg64.rbx ≠ .rdx := by decide
  refine step_mov_rr rfl ?_
  refine step_mulq_rm rfl (by rw [get64_set64_ne _ (by decide)]; exact hmem) ?_
  intro plo phi st1 hmul
  rw [get64_set64_self] at hmul
  refine step_add_rr rfl ?_
  intro a1 c1 st2 hst2 ha1
  rw [get64_set64_ne _ h_rbx_rdx.symm, get64_set64_ne _ h_rax_rbx,
      get64_set64_ne _ h_rax_rbx, get64_set64_ne _ h_rax_rdx.symm, get64_set64_self] at ha1
  refine step_adc_ri0 rfl ?_
  intro d1 e1 st3 hst3 hd1
  rw [get64_set64_ne _ h_rax_rdx, get64_set64_self, hst2] at hd1
  refine step_add_rr rfl ?_
  intro ui c2 st4 hst4 hui
  rw [get64_set64_ne _ h_rax_rdx.symm, get64_set64_self,
      get64_set64_ne _ h_ti_rdx.symm, get64_set64_ne _ h_ti_rax.symm,
      get64_set64_ne _ h_ti_rdx.symm, get64_set64_ne _ h_ti_rax.symm,
      get64_set64_ne _ h_ti_rax.symm] at hui
  refine step_adc_ri0 rfl ?_
  intro d2 e2 st5 hst5 hd2
  rw [get64_set64_ne _ h_ti_rdx, get64_set64_self, hst4] at hd2
  refine step_mov_rr rfl ?_
  rw [get64_set64_self]
  have he1 : (if e1 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e1 then (1 : ℤ) else 0) := by
    cases e1 <;> simp
  have he2 : (if e2 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e2 then (1 : ℤ) else 0) := by
    cases e2 <;> simp
  rw [ite_pow64 c1] at ha1; rw [ite_pow64 c2] at hui
  rw [ite_pow64 e1] at hd1; rw [ite_pow64 e2] at hd2
  have hsum : (ui.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) +
      (if e1 then (2 ^ 128 : ℤ) else 0) + (if e2 then (2 ^ 128 : ℤ) else 0) =
      (ai.toNat : ℤ) * ((s.regs.get64 .rcx).toNat : ℤ) +
        ((s.regs.get64 .rbx).toNat : ℤ) + ((s.regs.get64 ti).toNat : ℤ) := by
    rw [he1, he2]
    linear_combination hui + ha1 + hmul + 2 ^ 64 * hd1 + 2 ^ 64 * hd2
  have hclean := mul1_acc2_no_overflow hsum
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro r h0 h1 h2 h3
    rw [get64_set64_ne _ h1.symm, get64_set64_ne _ h2.symm, get64_set64_ne _ h3.symm,
        get64_set64_ne _ h2.symm, get64_set64_ne _ h0.symm, get64_set64_ne _ h2.symm,
        get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm]
  · rw [get64_set64_ne _ h_ti_rbx.symm, get64_set64_ne _ h_ti_rdx.symm, get64_set64_self,
        get64_set64_self]
    linear_combination hclean

theorem mulAcc6Nohw_spec {L : Labels} {off_b : Int64} {t0 t1 t2 t3 t4 t5 t6 : Reg64}
    [WellFormedLayout (mulAcc6NohwProg off_b t0 t1 t2 t3 t4 t5 t6)]
    (hnodup : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6] : List Reg64).Nodup)
    (a : Limbs6) (bj : BitVec 64) (Ra Rb : DataMem → Prop) :
    FragmentSpec (mulAcc6NohwProg off_b t0 t1 t2 t3 t4 t5 t6)
      (fun s =>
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
  FragmentSpec.of_addrOf_zero fun s ⟨ha_mem, hb_mem⟩ => by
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
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0a h0b h0c h0d h0s h1a h1b h1c h1d h1s h2a h2b h2c h2d h2s h3a h3b h3c h3d h3s h4a h4b h4c h4d h4s h5a h5b h5c h5d h5s h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  refine step_mov_rm rfl hb_mem ?_
  refine step_xorl_self rfl ?_
  intro st0 _ _
  let s0 : MachineData := { s with regs := (s.regs.set64 .rcx bj).set64 .rbx 0#64, status := st0 }
  have hm0 : s0.dmem = s.dmem := rfl
  have hdf0 : s0.df = s.df := rfl
  have hzm0 : s0.zmms = s.zmms := rfl
  have hregs0 : s0.regs = (s.regs.set64 .rcx bj).set64 .rbx 0#64 := rfl
  have hr0_rsi : s0.regs.get64 .rsi = s.regs.get64 .rsi := rfl
  have hr0_rcx : s0.regs.get64 .rcx = bj := rfl
  have hr0_rbx : s0.regs.get64 .rbx = 0#64 := rfl
  kfrag (mulAcc1Nohw_spec h0a h0b h0d a.l0 _) (by rw [hm0, hr0_rsi, norm_off0]; exact limbs6_p0 ha_mem)
  intro s1 ⟨hm1, hdf1, hzm1, hfr1, heq0⟩
  have hr1_rsi : s1.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr1 .rsi (by decide) (by decide) (by decide) h0s.symm, hr0_rsi]
  have hr1_rcx : s1.regs.get64 .rcx = bj := by
    rw [hfr1 .rcx (by decide) (by decide) (by decide) h0c.symm, hr0_rcx]
  kfrag (mulAcc1Nohw_spec h1a h1b h1d a.l1 _) (by rw [hm1, hm0, hr1_rsi, norm_off8]; exact limbs6_p1 ha_mem)
  intro s2 ⟨hm2, hdf2, hzm2, hfr2, heq1⟩
  have hr2_rsi : s2.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr2 .rsi (by decide) (by decide) (by decide) h1s.symm, hr1_rsi]
  have hr2_rcx : s2.regs.get64 .rcx = bj := by
    rw [hfr2 .rcx (by decide) (by decide) (by decide) h1c.symm, hr1_rcx]
  kfrag (mulAcc1Nohw_spec h2a h2b h2d a.l2 _) (by rw [hm2, hm1, hm0, hr2_rsi, norm_off16]; exact limbs6_p2 ha_mem)
  intro s3 ⟨hm3, hdf3, hzm3, hfr3, heq2⟩
  have hr3_rsi : s3.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr3 .rsi (by decide) (by decide) (by decide) h2s.symm, hr2_rsi]
  have hr3_rcx : s3.regs.get64 .rcx = bj := by
    rw [hfr3 .rcx (by decide) (by decide) (by decide) h2c.symm, hr2_rcx]
  kfrag (mulAcc1Nohw_spec h3a h3b h3d a.l3 _) (by rw [hm3, hm2, hm1, hm0, hr3_rsi, norm_off24]; exact limbs6_p3 ha_mem)
  intro s4 ⟨hm4, hdf4, hzm4, hfr4, heq3⟩
  have hr4_rsi : s4.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr4 .rsi (by decide) (by decide) (by decide) h3s.symm, hr3_rsi]
  have hr4_rcx : s4.regs.get64 .rcx = bj := by
    rw [hfr4 .rcx (by decide) (by decide) (by decide) h3c.symm, hr3_rcx]
  kfrag (mulAcc1Nohw_spec h4a h4b h4d a.l4 _) (by rw [hm4, hm3, hm2, hm1, hm0, hr4_rsi, norm_off32]; exact limbs6_p4 ha_mem)
  intro s5 ⟨hm5, hdf5, hzm5, hfr5, heq4⟩
  have hr5_rsi : s5.regs.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr5 .rsi (by decide) (by decide) (by decide) h4s.symm, hr4_rsi]
  have hr5_rcx : s5.regs.get64 .rcx = bj := by
    rw [hfr5 .rcx (by decide) (by decide) (by decide) h4c.symm, hr4_rcx]
  kfrag (mulAcc1Nohw_spec h5a h5b h5d a.l5 _) (by rw [hm5, hm4, hm3, hm2, hm1, hm0, hr5_rsi, norm_off40]; exact limbs6_p5 ha_mem)
  intro s6 ⟨hm6, hdf6, hzm6, hfr6, heq5⟩
  refine step_mov_rr rfl ?_
  have h_r0_0 : s0.regs.get64 t0 = s.regs.get64 t0 := by
    rw [hregs0, get64_set64_ne _ h0b.symm, get64_set64_ne _ h0c.symm]
  have h_r1_1 : s1.regs.get64 t1 = s.regs.get64 t1 := by
    rw [hfr1 t1 h1a h1b h1d h01.symm, hregs0, get64_set64_ne _ h1b.symm, get64_set64_ne _ h1c.symm]
  have h_r2_2 : s2.regs.get64 t2 = s.regs.get64 t2 := by
    rw [hfr2 t2 h2a h2b h2d h12.symm, hfr1 t2 h2a h2b h2d h02.symm,
        hregs0, get64_set64_ne _ h2b.symm, get64_set64_ne _ h2c.symm]
  have h_r3_3 : s3.regs.get64 t3 = s.regs.get64 t3 := by
    rw [hfr3 t3 h3a h3b h3d h23.symm, hfr2 t3 h3a h3b h3d h13.symm,
        hfr1 t3 h3a h3b h3d h03.symm, hregs0, get64_set64_ne _ h3b.symm, get64_set64_ne _ h3c.symm]
  have h_r4_4 : s4.regs.get64 t4 = s.regs.get64 t4 := by
    rw [hfr4 t4 h4a h4b h4d h34.symm, hfr3 t4 h4a h4b h4d h24.symm,
        hfr2 t4 h4a h4b h4d h14.symm, hfr1 t4 h4a h4b h4d h04.symm,
        hregs0, get64_set64_ne _ h4b.symm, get64_set64_ne _ h4c.symm]
  have h_r5_5 : s5.regs.get64 t5 = s.regs.get64 t5 := by
    rw [hfr5 t5 h5a h5b h5d h45.symm, hfr4 t5 h5a h5b h5d h35.symm,
        hfr3 t5 h5a h5b h5d h25.symm, hfr2 t5 h5a h5b h5d h15.symm,
        hfr1 t5 h5a h5b h5d h05.symm, hregs0, get64_set64_ne _ h5b.symm, get64_set64_ne _ h5c.symm]
  rw [h_r0_0, hr0_rbx, hr0_rcx] at heq0
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at heq0
  rw [h_r1_1, hr1_rcx] at heq1
  rw [h_r2_2, hr2_rcx] at heq2
  rw [h_r3_3, hr3_rcx] at heq3
  rw [h_r4_4, hr4_rcx] at heq4
  rw [h_r5_5, hr5_rcx] at heq5
  refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0]
  · rw [hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  · rw [hzm6, hzm5, hzm4, hzm3, hzm2, hzm1, hzm0]
  · intro r ha hb hc hd h0 h1 h2 h3 h4 h5 h6
    rw [get64_set64_ne _ h6.symm, hfr6 r ha hb hd h5, hfr5 r ha hb hd h4,
        hfr4 r ha hb hd h3, hfr3 r ha hb hd h2, hfr2 r ha hb hd h1, hfr1 r ha hb hd h0,
        hregs0, get64_set64_ne _ hb.symm, get64_set64_ne _ hc.symm]
  · rw [get64_set64_ne _ h06.symm, hfr6 t0 h0a h0b h0d h05,
        hfr5 t0 h0a h0b h0d h04, hfr4 t0 h0a h0b h0d h03,
        hfr3 t0 h0a h0b h0d h02, hfr2 t0 h0a h0b h0d h01,
        get64_set64_ne _ h16.symm, hfr6 t1 h1a h1b h1d h15,
        hfr5 t1 h1a h1b h1d h14, hfr4 t1 h1a h1b h1d h13,
        hfr3 t1 h1a h1b h1d h12,
        get64_set64_ne _ h26.symm, hfr6 t2 h2a h2b h2d h25,
        hfr5 t2 h2a h2b h2d h24, hfr4 t2 h2a h2b h2d h23,
        get64_set64_ne _ h36.symm, hfr6 t3 h3a h3b h3d h35,
        hfr5 t3 h3a h3b h3d h34,
        get64_set64_ne _ h46.symm, hfr6 t4 h4a h4b h4d h45,
        get64_set64_ne _ h56.symm, get64_set64_self]
    dsimp only [Limbs6.toNat]; push_cast
    linear_combination
      heq0 + 2 ^ 64 * heq1 + 2 ^ 128 * heq2 + 2 ^ 192 * heq3 + 2 ^ 256 * heq4 + 2 ^ 320 * heq5

end P384.MontCommon
