import P384.MontMulAccAdx
import P384.MontMulAccNohw
import P384.OrdSpec
import P384.OrdInstrRules
import P384.SepAc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open P384.MontCommon
open P384.OrdSpec

namespace P384.OrdMulAcc

def ordMulAccAdxProg (off_b : Int64) (t0 t1 t2 t3 t4 t5 t6 t7 : Reg64) : Program :=
  [ .instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64))
      (.regOrMem (.mem ⟨some (.reg .rbp), none, .int64 off_b⟩)))),
    .instr (.regular .W64 .W32 (.xor (.reg (.low .rbx .W32)) (.regOrMem (.reg (.low .rbx .W32))))) ] ++
  mulAcc1AdxProg 0 t0 t1 ++
  mulAcc1AdxProg 8 t1 t2 ++
  mulAcc1AdxProg 16 t2 t3 ++
  mulAcc1AdxProg 24 t3 t4 ++
  mulAcc1AdxProg 32 t4 t5 ++
  mulAcc1AdxProg 40 t5 t6 ++
  [ .instr (.regular .W64 .W64 (.adcx (.low t6 .W64) (.reg (.low .rbx .W64)))),
    .instr (.regular .W64 .W64 (.adox (.low t7 .W64) (.reg (.low .rbx .W64)))),
    .instr (.regular .W64 .W64 (.adc  (.reg (.low t7 .W64)) (.imm (.int64 0)))) ]

theorem step_ord_mulacc_adx {prog : Program} [WellFormedLayout prog] {k : Nat}
    {off_b : Int64} {t0 t1 t2 t3 t4 t5 t6 t7 : Reg64}
    (hk : (ordMulAccAdxProg off_b t0 t1 t2 t3 t4 t5 t6 t7).IsInfixAt prog k)
    (hnodup : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6, t7] : List Reg64).Nodup)
    {s : MachineData} {a : Limbs6} {bj : BitVec 64} {Ra Rb : DataMem → Prop}
    {post : @Post MachineState}
    (ht7_zero : s.regs.get64 t7 = 0#64)
    (hS_bound :
      (s.regs.get64 t0).toNat + 2 ^ 64 * (s.regs.get64 t1).toNat +
      2 ^ 128 * (s.regs.get64 t2).toNat + 2 ^ 192 * (s.regs.get64 t3).toNat +
      2 ^ 256 * (s.regs.get64 t4).toNat + 2 ^ 320 * (s.regs.get64 t5).toNat +
      2 ^ 384 * (s.regs.get64 t6).toNat < 2 * 2 ^ 384)
    (ha_mem : s.dmem =⋆ Limbs6At (s.regs.get64 .rsi) a ⋆ Ra)
    (hb_mem : s.dmem =⋆ Word64At (s.regs.get64 .rbp + off_b.toBitVec) bj ⋆ Rb)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
      regs'.get64 t0 = u0 → regs'.get64 t1 = u1 → regs'.get64 t2 = u2 → regs'.get64 t3 = u3 →
      regs'.get64 t4 = u4 → regs'.get64 t5 = u5 → regs'.get64 t6 = u6 → regs'.get64 t7 = u7 →
      (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
        r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → r ≠ t7 →
        regs'.get64 r = s.regs.get64 r) →
      (u0.toNat : ℤ) + 2 ^ 64 * (u1.toNat : ℤ) + 2 ^ 128 * (u2.toNat : ℤ) +
          2 ^ 192 * (u3.toNat : ℤ) + 2 ^ 256 * (u4.toNat : ℤ) +
          2 ^ 320 * (u5.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) + 2 ^ 448 * (u7.toNat : ℤ) =
        ((s.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 t1).toNat : ℤ) +
          2 ^ 128 * ((s.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 t3).toNat : ℤ) +
          2 ^ 256 * ((s.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 t5).toNat : ℤ) +
          2 ^ 384 * ((s.regs.get64 t6).toNat : ℤ) +
          (a.toNat : ℤ) * (bj.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 23)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hne : ∀ {i j : Nat} (hi : i < 14) (hj : j < 14), i ≠ j →
      ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6, t7] : List Reg64)[i] ≠
      ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6, t7] : List Reg64)[j] :=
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
  have h7a := hne (i := 13) (j := 0) (by decide) (by decide) (by decide)
  have h7b := hne (i := 13) (j := 1) (by decide) (by decide) (by decide)
  have h7c := hne (i := 13) (j := 2) (by decide) (by decide) (by decide)
  have h7d := hne (i := 13) (j := 3) (by decide) (by decide) (by decide)
  have h01 := hne (i := 6) (j := 7) (by decide) (by decide) (by decide)
  have h02 := hne (i := 6) (j := 8) (by decide) (by decide) (by decide)
  have h03 := hne (i := 6) (j := 9) (by decide) (by decide) (by decide)
  have h04 := hne (i := 6) (j := 10) (by decide) (by decide) (by decide)
  have h05 := hne (i := 6) (j := 11) (by decide) (by decide) (by decide)
  have h06 := hne (i := 6) (j := 12) (by decide) (by decide) (by decide)
  have h07 := hne (i := 6) (j := 13) (by decide) (by decide) (by decide)
  have h12 := hne (i := 7) (j := 8) (by decide) (by decide) (by decide)
  have h13 := hne (i := 7) (j := 9) (by decide) (by decide) (by decide)
  have h14 := hne (i := 7) (j := 10) (by decide) (by decide) (by decide)
  have h15 := hne (i := 7) (j := 11) (by decide) (by decide) (by decide)
  have h16 := hne (i := 7) (j := 12) (by decide) (by decide) (by decide)
  have h17 := hne (i := 7) (j := 13) (by decide) (by decide) (by decide)
  have h23 := hne (i := 8) (j := 9) (by decide) (by decide) (by decide)
  have h24 := hne (i := 8) (j := 10) (by decide) (by decide) (by decide)
  have h25 := hne (i := 8) (j := 11) (by decide) (by decide) (by decide)
  have h26 := hne (i := 8) (j := 12) (by decide) (by decide) (by decide)
  have h27 := hne (i := 8) (j := 13) (by decide) (by decide) (by decide)
  have h34 := hne (i := 9) (j := 10) (by decide) (by decide) (by decide)
  have h35 := hne (i := 9) (j := 11) (by decide) (by decide) (by decide)
  have h36 := hne (i := 9) (j := 12) (by decide) (by decide) (by decide)
  have h37 := hne (i := 9) (j := 13) (by decide) (by decide) (by decide)
  have h45 := hne (i := 10) (j := 11) (by decide) (by decide) (by decide)
  have h46 := hne (i := 10) (j := 12) (by decide) (by decide) (by decide)
  have h47 := hne (i := 10) (j := 13) (by decide) (by decide) (by decide)
  have h56 := hne (i := 11) (j := 12) (by decide) (by decide) (by decide)
  have h57 := hne (i := 11) (j := 13) (by decide) (by decide) (by decide)
  have h67 := hne (i := 12) (j := 13) (by decide) (by decide) (by decide)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0a h0b h0c h0d h0s h1a h1b h1c h1d h1s h2a h2b h2c h2d h2s h3a h3b h3c h3d h3s h4a h4b h4c h4d h4s h5a h5b h5c h5d h5s h6a h6b h6c h6d h7a h7b h7c h7d h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  have hlen : (ordMulAccAdxProg off_b t0 t1 t2 t3 t4 t5 t6 t7).length = 23 := rfl
  rw [show k = k + 0 from rfl]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) hb_mem ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_xorl_self (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro st0 hcf0 hof0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set regs0 := (s.regs.set64 .rdx bj).set64 .rbx 0#64
  have hr0_rsi : regs0.get64 .rsi = s.regs.get64 .rsi := rfl
  have hr0_rdx : regs0.get64 .rdx = bj := rfl
  have hr0_rbx : regs0.get64 .rbx = 0#64 := rfl
  refine step_mulacc1_adx (isInfixAt_slice (m := 2) (len := 3) (by rw [hlen]; omega) rfl hk)
    h0a h0c h1a h1c h01 (by rw [hr0_rsi, norm_off0]; exact limbs6_p0 ha_mem) ?_
  intro r1 st1 u0 w1 cf1 of1 hcf1 hof1 hr1_0 hr1_1 hfr1 heq0
  have hr1_rsi : r1.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr1 .rsi (by decide) (by decide) h0s.symm h1s.symm, hr0_rsi]
  have hr1_rdx : r1.get64 .rdx = bj := by
    rw [hfr1 .rdx (by decide) (by decide) h0d.symm h1d.symm, hr0_rdx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_adx (isInfixAt_slice (m := 5) (len := 3) (by rw [hlen]; omega) rfl hk)
    h1a h1c h2a h2c h12 (by rw [hr1_rsi, norm_off8]; exact limbs6_p1 ha_mem) ?_
  intro r2 st2 u1 w2 cf2 of2 hcf2 hof2 hr2_1 hr2_2 hfr2 heq1
  have hr2_rsi : r2.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr2 .rsi (by decide) (by decide) h1s.symm h2s.symm, hr1_rsi]
  have hr2_rdx : r2.get64 .rdx = bj := by
    rw [hfr2 .rdx (by decide) (by decide) h1d.symm h2d.symm, hr1_rdx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_adx (isInfixAt_slice (m := 8) (len := 3) (by rw [hlen]; omega) rfl hk)
    h2a h2c h3a h3c h23 (by rw [hr2_rsi, norm_off16]; exact limbs6_p2 ha_mem) ?_
  intro r3 st3 u2 w3 cf3 of3 hcf3 hof3 hr3_2 hr3_3 hfr3 heq2
  have hr3_rsi : r3.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr3 .rsi (by decide) (by decide) h2s.symm h3s.symm, hr2_rsi]
  have hr3_rdx : r3.get64 .rdx = bj := by
    rw [hfr3 .rdx (by decide) (by decide) h2d.symm h3d.symm, hr2_rdx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_adx (isInfixAt_slice (m := 11) (len := 3) (by rw [hlen]; omega) rfl hk)
    h3a h3c h4a h4c h34 (by rw [hr3_rsi, norm_off24]; exact limbs6_p3 ha_mem) ?_
  intro r4 st4 u3 w4 cf4 of4 hcf4 hof4 hr4_3 hr4_4 hfr4 heq3
  have hr4_rsi : r4.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr4 .rsi (by decide) (by decide) h3s.symm h4s.symm, hr3_rsi]
  have hr4_rdx : r4.get64 .rdx = bj := by
    rw [hfr4 .rdx (by decide) (by decide) h3d.symm h4d.symm, hr3_rdx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_adx (isInfixAt_slice (m := 14) (len := 3) (by rw [hlen]; omega) rfl hk)
    h4a h4c h5a h5c h45 (by rw [hr4_rsi, norm_off32]; exact limbs6_p4 ha_mem) ?_
  intro r5 st5 u4 w5 cf5 of5 hcf5 hof5 hr5_4 hr5_5 hfr5 heq4
  have hr5_rsi : r5.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr5 .rsi (by decide) (by decide) h4s.symm h5s.symm, hr4_rsi]
  have hr5_rdx : r5.get64 .rdx = bj := by
    rw [hfr5 .rdx (by decide) (by decide) h4d.symm h5d.symm, hr4_rdx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_adx (isInfixAt_slice (m := 17) (len := 3) (by rw [hlen]; omega) rfl hk)
    h5a h5c h6a h6c h56 (by rw [hr5_rsi, norm_off40]; exact limbs6_p5 ha_mem) ?_
  intro r6 st6 u5 w6 cf6 of6 hcf6 hof6 hr6_5 hr6_6 hfr6 heq5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adcxq_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u6 cf7 st7 hcf7 hof7 heq6
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adoxq_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro w7 of7 st8 hcf8 hof8 heq7
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u7 cf8 st9 hcf9 heq8
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hr6_rbx : r6.get64 .rbx = 0#64 := by
    rw [hfr6 .rbx (by decide) (by decide) h5b.symm h6b.symm,
        hfr5 .rbx (by decide) (by decide) h4b.symm h5b.symm,
        hfr4 .rbx (by decide) (by decide) h3b.symm h4b.symm,
        hfr3 .rbx (by decide) (by decide) h2b.symm h3b.symm,
        hfr2 .rbx (by decide) (by decide) h1b.symm h2b.symm,
        hfr1 .rbx (by decide) (by decide) h0b.symm h1b.symm, hr0_rbx]
  have hr6_t7 : r6.get64 t7 = 0#64 := by
    rw [hfr6 t7 h7a h7c h57.symm h67.symm,
        hfr5 t7 h7a h7c h47.symm h57.symm,
        hfr4 t7 h7a h7c h37.symm h47.symm,
        hfr3 t7 h7a h7c h27.symm h37.symm,
        hfr2 t7 h7a h7c h17.symm h27.symm,
        hfr1 t7 h7a h7c h07.symm h17.symm,
        get64_set64_ne _ h7b.symm, get64_set64_ne _ h7d.symm, ht7_zero]
  rw [hr6_rbx, hr6_6, hcf6] at heq6
  rw [get64_set64_ne _ h6b, hr6_rbx, get64_set64_ne _ h67, hr6_t7, hof7, hof6] at heq7
  rw [get64_set64_self, hcf8, hcf7] at heq8
  have h_r0_0 : regs0.get64 t0 = s.regs.get64 t0 := by
    rw [get64_set64_ne _ h0b.symm, get64_set64_ne _ h0d.symm]
  have h_r0_1 : regs0.get64 t1 = s.regs.get64 t1 := by
    rw [get64_set64_ne _ h1b.symm, get64_set64_ne _ h1d.symm]
  have h_r1_2 : r1.get64 t2 = s.regs.get64 t2 := by
    rw [hfr1 t2 h2a h2c h02.symm h12.symm, get64_set64_ne _ h2b.symm, get64_set64_ne _ h2d.symm]
  have h_r2_3 : r2.get64 t3 = s.regs.get64 t3 := by
    rw [hfr2 t3 h3a h3c h13.symm h23.symm, hfr1 t3 h3a h3c h03.symm h13.symm,
        get64_set64_ne _ h3b.symm, get64_set64_ne _ h3d.symm]
  have h_r3_4 : r3.get64 t4 = s.regs.get64 t4 := by
    rw [hfr3 t4 h4a h4c h24.symm h34.symm, hfr2 t4 h4a h4c h14.symm h24.symm,
        hfr1 t4 h4a h4c h04.symm h14.symm, get64_set64_ne _ h4b.symm, get64_set64_ne _ h4d.symm]
  have h_r4_5 : r4.get64 t5 = s.regs.get64 t5 := by
    rw [hfr4 t5 h5a h5c h35.symm h45.symm, hfr3 t5 h5a h5c h25.symm h35.symm,
        hfr2 t5 h5a h5c h15.symm h25.symm, hfr1 t5 h5a h5c h05.symm h15.symm,
        get64_set64_ne _ h5b.symm, get64_set64_ne _ h5d.symm]
  have h_r5_6 : r5.get64 t6 = s.regs.get64 t6 := by
    rw [hfr5 t6 h6a h6c h46.symm h56.symm, hfr4 t6 h6a h6c h36.symm h46.symm,
        hfr3 t6 h6a h6c h26.symm h36.symm, hfr2 t6 h6a h6c h16.symm h26.symm,
        hfr1 t6 h6a h6c h06.symm h16.symm, get64_set64_ne _ h6b.symm, get64_set64_ne _ h6d.symm]
  rw [h_r0_0, h_r0_1, hr0_rdx, hcf0, hof0] at heq0
  rw [hr1_1, h_r1_2, hr1_rdx, hcf1, hof1] at heq1
  rw [hr2_2, h_r2_3, hr2_rdx, hcf2, hof2] at heq2
  rw [hr3_3, h_r3_4, hr3_rdx, hcf3, hof3] at heq3
  rw [hr4_4, h_r4_5, hr4_rdx, hcf4, hof4] at heq4
  rw [hr5_5, h_r5_6, hr5_rdx, hcf5, hof5] at heq5
  rw [ite_pow64 cf1, ite_pow64 of1] at heq0
  rw [ite_pow64 cf2, ite_pow64 of2] at heq1
  rw [ite_pow64 cf3, ite_pow64 of3] at heq2
  rw [ite_pow64 cf4, ite_pow64 of4] at heq3
  rw [ite_pow64 cf5, ite_pow64 of5] at heq4
  rw [ite_pow64 cf6, ite_pow64 of6] at heq5
  rw [ite_pow64 cf7] at heq6
  rw [ite_pow64 of7] at heq7
  rw [ite_pow64 cf8] at heq8
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, mul_zero,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero] at heq0 heq6 heq7
  let outNat : ℕ :=
    u0.toNat + 2 ^ 64 * u1.toNat + 2 ^ 128 * u2.toNat + 2 ^ 192 * u3.toNat +
    2 ^ 256 * u4.toNat + 2 ^ 320 * u5.toNat + 2 ^ 384 * u6.toNat + 2 ^ 448 * u7.toNat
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
  refine hcont _ st9 u0 u1 u2 u3 u4 u5 u6 u7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by
    dsimp only [outNat, inNat] at hclean; push_cast at hclean; exact hclean)
  · rw [get64_set64_ne _ h07.symm, get64_set64_ne _ h07.symm, get64_set64_ne _ h06.symm,
        hfr6 t0 h0a h0c h05 h06, hfr5 t0 h0a h0c h04 h05, hfr4 t0 h0a h0c h03 h04,
        hfr3 t0 h0a h0c h02 h03, hfr2 t0 h0a h0c h01 h02, hr1_0]
  · rw [get64_set64_ne _ h17.symm, get64_set64_ne _ h17.symm, get64_set64_ne _ h16.symm,
        hfr6 t1 h1a h1c h15 h16, hfr5 t1 h1a h1c h14 h15, hfr4 t1 h1a h1c h13 h14,
        hfr3 t1 h1a h1c h12 h13, hr2_1]
  · rw [get64_set64_ne _ h27.symm, get64_set64_ne _ h27.symm, get64_set64_ne _ h26.symm,
        hfr6 t2 h2a h2c h25 h26, hfr5 t2 h2a h2c h24 h25, hfr4 t2 h2a h2c h23 h24, hr3_2]
  · rw [get64_set64_ne _ h37.symm, get64_set64_ne _ h37.symm, get64_set64_ne _ h36.symm,
        hfr6 t3 h3a h3c h35 h36, hfr5 t3 h3a h3c h34 h35, hr4_3]
  · rw [get64_set64_ne _ h47.symm, get64_set64_ne _ h47.symm, get64_set64_ne _ h46.symm,
        hfr6 t4 h4a h4c h45 h46, hr5_4]
  · rw [get64_set64_ne _ h57.symm, get64_set64_ne _ h57.symm, get64_set64_ne _ h56.symm, hr6_5]
  · rw [get64_set64_ne _ h67.symm, get64_set64_ne _ h67.symm, get64_set64_self]
  · rw [get64_set64_self]
  · intro r ha hb hc hd h0 h1 h2 h3 h4 h5 h6 h7
    rw [get64_set64_ne _ h7.symm, get64_set64_ne _ h7.symm, get64_set64_ne _ h6.symm,
        hfr6 r ha hc h5 h6, hfr5 r ha hc h4 h5, hfr4 r ha hc h3 h4,
        hfr3 r ha hc h2 h3, hfr2 r ha hc h1 h2, hfr1 r ha hc h0 h1,
        get64_set64_ne _ hb.symm, get64_set64_ne _ hd.symm]

def ordMulAccNohwProg (off_b : Int64) (t0 t1 t2 t3 t4 t5 t6 t7 : Reg64) : Program :=
  [ .instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64))
      (.regOrMem (.mem ⟨some (.reg .rbp), none, .int64 off_b⟩)))),
    .instr (.regular .W64 .W32 (.xor (.reg (.low .rbx .W32)) (.regOrMem (.reg (.low .rbx .W32))))) ] ++
  mulAcc1NohwProg 0 t0 ++
  mulAcc1NohwProg 8 t1 ++
  mulAcc1NohwProg 16 t2 ++
  mulAcc1NohwProg 24 t3 ++
  mulAcc1NohwProg 32 t4 ++
  mulAcc1NohwProg 40 t5 ++
  [ .instr (.regular .W64 .W64 (.add (.reg (.low t6 .W64)) (.regOrMem (.reg (.low .rbx .W64))))),
    .instr (.regular .W64 .W64 (.adc (.reg (.low t7 .W64)) (.imm (.int64 0)))) ]

theorem step_ord_mulacc_nohw {prog : Program} [WellFormedLayout prog] {k : Nat}
    {off_b : Int64} {t0 t1 t2 t3 t4 t5 t6 t7 : Reg64}
    (hk : (ordMulAccNohwProg off_b t0 t1 t2 t3 t4 t5 t6 t7).IsInfixAt prog k)
    (hnodup : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6, t7] : List Reg64).Nodup)
    {s : MachineData} {a : Limbs6} {bj : BitVec 64} {Ra Rb : DataMem → Prop}
    {post : @Post MachineState}
    (ht7_zero : s.regs.get64 t7 = 0#64)
    (ha_mem : s.dmem =⋆ Limbs6At (s.regs.get64 .rsi) a ⋆ Ra)
    (hb_mem : s.dmem =⋆ Word64At (s.regs.get64 .rbp + off_b.toBitVec) bj ⋆ Rb)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
      regs'.get64 t0 = u0 → regs'.get64 t1 = u1 → regs'.get64 t2 = u2 → regs'.get64 t3 = u3 →
      regs'.get64 t4 = u4 → regs'.get64 t5 = u5 → regs'.get64 t6 = u6 → regs'.get64 t7 = u7 →
      (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
        r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → r ≠ t7 →
        regs'.get64 r = s.regs.get64 r) →
      (u0.toNat : ℤ) + 2 ^ 64 * (u1.toNat : ℤ) + 2 ^ 128 * (u2.toNat : ℤ) +
          2 ^ 192 * (u3.toNat : ℤ) + 2 ^ 256 * (u4.toNat : ℤ) +
          2 ^ 320 * (u5.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) + 2 ^ 448 * (u7.toNat : ℤ) =
        ((s.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 t1).toNat : ℤ) +
          2 ^ 128 * ((s.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 t3).toNat : ℤ) +
          2 ^ 256 * ((s.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 t5).toNat : ℤ) +
          2 ^ 384 * ((s.regs.get64 t6).toNat : ℤ) +
          (a.toNat : ℤ) * (bj.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 46)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hne : ∀ {i j : Nat} (hi : i < 14) (hj : j < 14), i ≠ j →
      ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6, t7] : List Reg64)[i] ≠
      ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6, t7] : List Reg64)[j] :=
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
  have h7a := hne (i := 13) (j := 0) (by decide) (by decide) (by decide)
  have h7b := hne (i := 13) (j := 1) (by decide) (by decide) (by decide)
  have h7c := hne (i := 13) (j := 2) (by decide) (by decide) (by decide)
  have h7d := hne (i := 13) (j := 3) (by decide) (by decide) (by decide)
  have h01 := hne (i := 6) (j := 7) (by decide) (by decide) (by decide)
  have h02 := hne (i := 6) (j := 8) (by decide) (by decide) (by decide)
  have h03 := hne (i := 6) (j := 9) (by decide) (by decide) (by decide)
  have h04 := hne (i := 6) (j := 10) (by decide) (by decide) (by decide)
  have h05 := hne (i := 6) (j := 11) (by decide) (by decide) (by decide)
  have h06 := hne (i := 6) (j := 12) (by decide) (by decide) (by decide)
  have h07 := hne (i := 6) (j := 13) (by decide) (by decide) (by decide)
  have h12 := hne (i := 7) (j := 8) (by decide) (by decide) (by decide)
  have h13 := hne (i := 7) (j := 9) (by decide) (by decide) (by decide)
  have h14 := hne (i := 7) (j := 10) (by decide) (by decide) (by decide)
  have h15 := hne (i := 7) (j := 11) (by decide) (by decide) (by decide)
  have h16 := hne (i := 7) (j := 12) (by decide) (by decide) (by decide)
  have h17 := hne (i := 7) (j := 13) (by decide) (by decide) (by decide)
  have h23 := hne (i := 8) (j := 9) (by decide) (by decide) (by decide)
  have h24 := hne (i := 8) (j := 10) (by decide) (by decide) (by decide)
  have h25 := hne (i := 8) (j := 11) (by decide) (by decide) (by decide)
  have h26 := hne (i := 8) (j := 12) (by decide) (by decide) (by decide)
  have h27 := hne (i := 8) (j := 13) (by decide) (by decide) (by decide)
  have h34 := hne (i := 9) (j := 10) (by decide) (by decide) (by decide)
  have h35 := hne (i := 9) (j := 11) (by decide) (by decide) (by decide)
  have h36 := hne (i := 9) (j := 12) (by decide) (by decide) (by decide)
  have h37 := hne (i := 9) (j := 13) (by decide) (by decide) (by decide)
  have h45 := hne (i := 10) (j := 11) (by decide) (by decide) (by decide)
  have h46 := hne (i := 10) (j := 12) (by decide) (by decide) (by decide)
  have h47 := hne (i := 10) (j := 13) (by decide) (by decide) (by decide)
  have h56 := hne (i := 11) (j := 12) (by decide) (by decide) (by decide)
  have h57 := hne (i := 11) (j := 13) (by decide) (by decide) (by decide)
  have h67 := hne (i := 12) (j := 13) (by decide) (by decide) (by decide)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0a h0b h0c h0d h0s h1a h1b h1c h1d h1s h2a h2b h2c h2d h2s h3a h3b h3c h3d h3s h4a h4b h4c h4d h4s h5a h5b h5c h5d h5s h6a h6b h6c h6d h7a h7b h7c h7d h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  have hlen : (ordMulAccNohwProg off_b t0 t1 t2 t3 t4 t5 t6 t7).length = 46 := rfl
  rw [show k = k + 0 from rfl]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) hb_mem ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_xorl_self (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro st0 _ _
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set regs0 := (s.regs.set64 .rcx bj).set64 .rbx 0#64
  have hr0_rsi : regs0.get64 .rsi = s.regs.get64 .rsi := rfl
  have hr0_rcx : regs0.get64 .rcx = bj := rfl
  have hr0_rbx : regs0.get64 .rbx = 0#64 := rfl
  refine step_mulacc1_nohw (isInfixAt_slice (m := 2) (len := 7) (by rw [hlen]; omega) rfl hk)
    h0a h0b h0d (by rw [hr0_rsi, norm_off0]; exact limbs6_p0 ha_mem) ?_
  intro r1 st1 u0 k1 hr1_0 hr1_b hfr1 heq0
  have hr1_rsi : r1.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr1 .rsi (by decide) (by decide) (by decide) h0s.symm, hr0_rsi]
  have hr1_rcx : r1.get64 .rcx = bj := by
    rw [hfr1 .rcx (by decide) (by decide) (by decide) h0c.symm, hr0_rcx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_nohw (isInfixAt_slice (m := 9) (len := 7) (by rw [hlen]; omega) rfl hk)
    h1a h1b h1d (by rw [hr1_rsi, norm_off8]; exact limbs6_p1 ha_mem) ?_
  intro r2 st2 u1 k2 hr2_1 hr2_b hfr2 heq1
  have hr2_rsi : r2.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr2 .rsi (by decide) (by decide) (by decide) h1s.symm, hr1_rsi]
  have hr2_rcx : r2.get64 .rcx = bj := by
    rw [hfr2 .rcx (by decide) (by decide) (by decide) h1c.symm, hr1_rcx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_nohw (isInfixAt_slice (m := 16) (len := 7) (by rw [hlen]; omega) rfl hk)
    h2a h2b h2d (by rw [hr2_rsi, norm_off16]; exact limbs6_p2 ha_mem) ?_
  intro r3 st3 u2 k3 hr3_2 hr3_b hfr3 heq2
  have hr3_rsi : r3.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr3 .rsi (by decide) (by decide) (by decide) h2s.symm, hr2_rsi]
  have hr3_rcx : r3.get64 .rcx = bj := by
    rw [hfr3 .rcx (by decide) (by decide) (by decide) h2c.symm, hr2_rcx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_nohw (isInfixAt_slice (m := 23) (len := 7) (by rw [hlen]; omega) rfl hk)
    h3a h3b h3d (by rw [hr3_rsi, norm_off24]; exact limbs6_p3 ha_mem) ?_
  intro r4 st4 u3 k4 hr4_3 hr4_b hfr4 heq3
  have hr4_rsi : r4.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr4 .rsi (by decide) (by decide) (by decide) h3s.symm, hr3_rsi]
  have hr4_rcx : r4.get64 .rcx = bj := by
    rw [hfr4 .rcx (by decide) (by decide) (by decide) h3c.symm, hr3_rcx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_nohw (isInfixAt_slice (m := 30) (len := 7) (by rw [hlen]; omega) rfl hk)
    h4a h4b h4d (by rw [hr4_rsi, norm_off32]; exact limbs6_p4 ha_mem) ?_
  intro r5 st5 u4 k5 hr5_4 hr5_b hfr5 heq4
  have hr5_rsi : r5.get64 .rsi = s.regs.get64 .rsi := by
    rw [hfr5 .rsi (by decide) (by decide) (by decide) h4s.symm, hr4_rsi]
  have hr5_rcx : r5.get64 .rcx = bj := by
    rw [hfr5 .rcx (by decide) (by decide) (by decide) h4c.symm, hr4_rcx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulacc1_nohw (isInfixAt_slice (m := 37) (len := 7) (by rw [hlen]; omega) rfl hk)
    h5a h5b h5d (by rw [hr5_rsi, norm_off40]; exact limbs6_p5 ha_mem) ?_
  intro r6 st6 u5 k6 hr6_5 hr6_b hfr6 heq5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u6 cf6 st7 hst7 heq6
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hr6_t6 : r6.get64 t6 = s.regs.get64 t6 := by
    rw [hfr6 t6 h6a h6b h6d h56.symm, hfr5 t6 h6a h6b h6d h46.symm,
        hfr4 t6 h6a h6b h6d h36.symm, hfr3 t6 h6a h6b h6d h26.symm,
        hfr2 t6 h6a h6b h6d h16.symm, hfr1 t6 h6a h6b h6d h06.symm,
        get64_set64_ne _ h6b.symm, get64_set64_ne _ h6c.symm]
  have hr6_t7 : r6.get64 t7 = 0#64 := by
    rw [hfr6 t7 h7a h7b h7d h57.symm, hfr5 t7 h7a h7b h7d h47.symm,
        hfr4 t7 h7a h7b h7d h37.symm, hfr3 t7 h7a h7b h7d h27.symm,
        hfr2 t7 h7a h7b h7d h17.symm, hfr1 t7 h7a h7b h7d h07.symm,
        get64_set64_ne _ h7b.symm, get64_set64_ne _ h7c.symm, ht7_zero]
  refine step_adc_r_zero_of_zero (get_step hk (by rw [hlen]; omega) rfl)
    (by rw [get64_set64_ne _ h67, hr6_t7]) ?_
  intro st8; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have h_r0_0 : regs0.get64 t0 = s.regs.get64 t0 := by
    rw [get64_set64_ne _ h0b.symm, get64_set64_ne _ h0c.symm]
  have h_r1_1 : r1.get64 t1 = s.regs.get64 t1 := by
    rw [hfr1 t1 h1a h1b h1d h01.symm, get64_set64_ne _ h1b.symm, get64_set64_ne _ h1c.symm]
  have h_r2_2 : r2.get64 t2 = s.regs.get64 t2 := by
    rw [hfr2 t2 h2a h2b h2d h12.symm, hfr1 t2 h2a h2b h2d h02.symm,
        get64_set64_ne _ h2b.symm, get64_set64_ne _ h2c.symm]
  have h_r3_3 : r3.get64 t3 = s.regs.get64 t3 := by
    rw [hfr3 t3 h3a h3b h3d h23.symm, hfr2 t3 h3a h3b h3d h13.symm,
        hfr1 t3 h3a h3b h3d h03.symm, get64_set64_ne _ h3b.symm, get64_set64_ne _ h3c.symm]
  have h_r4_4 : r4.get64 t4 = s.regs.get64 t4 := by
    rw [hfr4 t4 h4a h4b h4d h34.symm, hfr3 t4 h4a h4b h4d h24.symm,
        hfr2 t4 h4a h4b h4d h14.symm, hfr1 t4 h4a h4b h4d h04.symm,
        get64_set64_ne _ h4b.symm, get64_set64_ne _ h4c.symm]
  have h_r5_5 : r5.get64 t5 = s.regs.get64 t5 := by
    rw [hfr5 t5 h5a h5b h5d h45.symm, hfr4 t5 h5a h5b h5d h35.symm,
        hfr3 t5 h5a h5b h5d h25.symm, hfr2 t5 h5a h5b h5d h15.symm,
        hfr1 t5 h5a h5b h5d h05.symm, get64_set64_ne _ h5b.symm, get64_set64_ne _ h5c.symm]
  rw [h_r0_0, hr0_rbx, hr0_rcx] at heq0
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at heq0
  rw [h_r1_1, hr1_b, hr1_rcx] at heq1
  rw [h_r2_2, hr2_b, hr2_rcx] at heq2
  rw [h_r3_3, hr3_b, hr3_rcx] at heq3
  rw [h_r4_4, hr4_b, hr4_rcx] at heq4
  rw [h_r5_5, hr5_b, hr5_rcx] at heq5
  rw [hr6_b, hr6_t6] at heq6
  have hu7_eq : 2 ^ 448 * ((BitVec.ofNat 64 st7.cf.toNat).toNat : ℤ) =
      2 ^ 384 * (if cf6 then (2 ^ 64 : ℤ) else 0) := by
    rw [hst7]; cases cf6 <;> simp
  refine hcont _ st8 u0 u1 u2 u3 u4 u5 u6 (BitVec.ofNat 64 st7.cf.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [get64_set64_ne _ h07.symm, get64_set64_ne _ h06.symm,
        hfr6 t0 h0a h0b h0d h05, hfr5 t0 h0a h0b h0d h04, hfr4 t0 h0a h0b h0d h03,
        hfr3 t0 h0a h0b h0d h02, hfr2 t0 h0a h0b h0d h01, hr1_0]
  · rw [get64_set64_ne _ h17.symm, get64_set64_ne _ h16.symm,
        hfr6 t1 h1a h1b h1d h15, hfr5 t1 h1a h1b h1d h14, hfr4 t1 h1a h1b h1d h13,
        hfr3 t1 h1a h1b h1d h12, hr2_1]
  · rw [get64_set64_ne _ h27.symm, get64_set64_ne _ h26.symm,
        hfr6 t2 h2a h2b h2d h25, hfr5 t2 h2a h2b h2d h24, hfr4 t2 h2a h2b h2d h23, hr3_2]
  · rw [get64_set64_ne _ h37.symm, get64_set64_ne _ h36.symm,
        hfr6 t3 h3a h3b h3d h35, hfr5 t3 h3a h3b h3d h34, hr4_3]
  · rw [get64_set64_ne _ h47.symm, get64_set64_ne _ h46.symm,
        hfr6 t4 h4a h4b h4d h45, hr5_4]
  · rw [get64_set64_ne _ h57.symm, get64_set64_ne _ h56.symm, hr6_5]
  · rw [get64_set64_ne _ h67.symm, get64_set64_self]
  · rw [get64_set64_self]
  · intro r ha hb hc hd h0 h1 h2 h3 h4 h5 h6 h7
    rw [get64_set64_ne _ h7.symm, get64_set64_ne _ h6.symm,
        hfr6 r ha hb hd h5, hfr5 r ha hb hd h4, hfr4 r ha hb hd h3,
        hfr3 r ha hb hd h2, hfr2 r ha hb hd h1, hfr1 r ha hb hd h0,
        get64_set64_ne _ hb.symm, get64_set64_ne _ hc.symm]
  · rw [hu7_eq, ite_pow64 cf6]
    rw [ite_pow64 cf6] at heq6
    dsimp only [Limbs6.toNat]; push_cast
    linear_combination
      heq0 + 2 ^ 64 * heq1 + 2 ^ 128 * heq2 + 2 ^ 192 * heq3 +
      2 ^ 256 * heq4 + 2 ^ 320 * heq5 + 2 ^ 384 * heq6

end P384.OrdMulAcc
