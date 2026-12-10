import P384.AsmC
import P384.MontSep
import P384.MontMulAccNohw
import P384.SqrMontADXSq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.MontSep
open P384.SqrMontADXSq (shiftRsp)

namespace P384.SqrMontNohw

def sqrNohwProg (base : Int64) : Program :=
  shiftRsp base ((AsmC.ord_sqr_mont_nohw.drop 19).take 166)

abbrev sqrNohwP1Prog (base : Int64) : Program := (sqrNohwProg base).take 98

private def mulStep0Prog (ra rb t_lo t_hi : Reg64) : Program := ⸨prog|
  movq %❰.low ra .W64❱, %rax
  mulq %❰.low rb .W64❱
  addq %rax, %❰.low t_lo .W64❱
  adcq $0, %rdx
  movq %rdx, %❰.low t_hi .W64❱
⸩

private def mulAccRRProg (ra rb ti : Reg64) : Program := ⸨prog|
  movq %❰.low ra .W64❱, %rax
  mulq %❰.low rb .W64❱
  addq %rcx, %rax
  adcq $0, %rdx
  addq %rax, %❰.low ti .W64❱
  adcq $0, %rdx
  movq %rdx, %rcx
⸩

private def PreservedReg (r : Reg64) : Prop :=
  r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp

private theorem mulStep0_spec {L : Labels} (ra rb t_lo t_hi : Reg64)
    [WellFormedLayout (mulStep0Prog ra rb t_lo t_hi)]
    (h_rb_rax : rb ≠ .rax) (h_lo_rax : t_lo ≠ .rax) (h_lo_rdx : t_lo ≠ .rdx) (h_hi_lo : t_hi ≠ t_lo) :
    FragmentSpec (mulStep0Prog ra rb t_lo t_hi)
      (fun _ => True)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ t_lo → r ≠ t_hi → s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 t_lo).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 t_hi).toNat : ℤ) =
          ((s.regs.get64 t_lo).toNat : ℤ) + ((s.regs.get64 ra).toNat : ℤ) * ((s.regs.get64 rb).toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s _ => by
  refine step_mov_rr rfl ?_
  refine step_mulq_rr rfl ?_
  intro plo phi st1 hmul; simp_reg at hmul
  refine step_add_rr rfl ?_
  intro v_lo c1 st2 hst2 hlo; simp_reg at hlo
  refine step_adc_ri0 rfl ?_
  intro v_hi e1 st3 _ hhi; simp_reg at hhi; rw [hst2] at hhi
  refine step_mov_rr rfl ?_; simp_reg
  rw [ite_pow64 c1] at hlo; rw [ite_pow64 e1] at hhi
  have hsum : (v_lo.toNat : ℤ) + 2 ^ 64 * (v_hi.toNat : ℤ) +
      (if false then (2 ^ 128 : ℤ) else 0) + (if e1 then (2 ^ 128 : ℤ) else 0) =
      ((s.regs.get64 ra).toNat : ℤ) * ((s.regs.get64 rb).toNat : ℤ) +
        ((0#64).toNat : ℤ) + ((s.regs.get64 t_lo).toNat : ℤ) := by
    have he1 : (if e1 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e1 then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero]
    rw [he1]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero]
    linear_combination hlo + hmul + 2 ^ 64 * hhi
  have hclean := mul1_acc2_no_overflow hsum
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at hclean
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, fun r h0 h1 h2 h3 => by simp_reg, ?_⟩
  simp_reg; linear_combination hclean

private theorem mulAccRR_spec {L : Labels} (ra rb ti : Reg64)
    [WellFormedLayout (mulAccRRProg ra rb ti)]
    (h_rb_rax : rb ≠ .rax) (h_ti_rax : ti ≠ .rax) (h_ti_rcx : ti ≠ .rcx) (h_ti_rdx : ti ≠ .rdx) :
    FragmentSpec (mulAccRRProg ra rb ti)
      (fun _ => True)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ ti → s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 ti).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 .rcx).toNat : ℤ) =
          ((s.regs.get64 ti).toNat : ℤ) + ((s.regs.get64 .rcx).toNat : ℤ) +
            ((s.regs.get64 ra).toNat : ℤ) * ((s.regs.get64 rb).toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s _ => by
  refine step_mov_rr rfl ?_
  refine step_mulq_rr rfl ?_
  intro plo phi st1 hmul; simp_reg at hmul
  refine step_add_rr rfl ?_
  intro a1 c1 st2 hst2 ha1; simp_reg at ha1
  refine step_adc_ri0 rfl ?_
  intro d1 e1 st3 _ hd1; simp_reg at hd1; rw [hst2] at hd1
  refine step_add_rr rfl ?_
  intro ui c2 st4 hst4 hui; simp_reg at hui
  refine step_adc_ri0 rfl ?_
  intro d2 e2 st5 _ hd2; simp_reg at hd2; rw [hst4] at hd2
  refine step_mov_rr rfl ?_; simp_reg
  rw [ite_pow64 c1] at ha1; rw [ite_pow64 c2] at hui
  rw [ite_pow64 e1] at hd1; rw [ite_pow64 e2] at hd2
  have hsum : (ui.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) +
      (if e1 then (2 ^ 128 : ℤ) else 0) + (if e2 then (2 ^ 128 : ℤ) else 0) =
      ((s.regs.get64 ra).toNat : ℤ) * ((s.regs.get64 rb).toNat : ℤ) +
        ((s.regs.get64 .rcx).toNat : ℤ) + ((s.regs.get64 ti).toNat : ℤ) := by
    have he1 : (if e1 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e1 then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero]
    have he2 : (if e2 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e2 then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero]
    rw [he1, he2]; linear_combination hui + ha1 + hmul + 2 ^ 64 * hd1 + 2 ^ 64 * hd2
  have hclean := mul1_acc2_no_overflow hsum
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, fun r h0 h1 h2 h3 => by simp_reg, ?_⟩
  simp_reg; linear_combination hclean

private theorem pres_step {s s' s0 : MachineData} {r1 r2 r3 r4 : Reg64}
    (hprev : ∀ r, PreservedReg r → s.regs.get64 r = s0.regs.get64 r)
    (hfr : ∀ r, r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → s'.regs.get64 r = s.regs.get64 r)
    (h1 : ¬ PreservedReg r1 := by simp [PreservedReg])
    (h2 : ¬ PreservedReg r2 := by simp [PreservedReg])
    (h3 : ¬ PreservedReg r3 := by simp [PreservedReg])
    (h4 : ¬ PreservedReg r4 := by simp [PreservedReg]) :
    ∀ r, PreservedReg r → s'.regs.get64 r = s0.regs.get64 r :=
  fun r hr => by
    rw [hfr r (fun h => h1 (h ▸ hr)) (fun h => h2 (h ▸ hr))
      (fun h => h3 (h ▸ hr)) (fun h => h4 (h ▸ hr)), hprev r hr]

private theorem pres_step_mov {s s' s0 : MachineData} {r1 r2 r3 r4 rm : Reg64} {v : BitVec 64}
    (hprev : ∀ r, PreservedReg r → s.regs.get64 r = s0.regs.get64 r)
    (hfr : ∀ r, r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 →
      s'.regs.get64 r = (s.regs.set64 rm v).get64 r)
    (h1 : ¬ PreservedReg r1 := by simp [PreservedReg])
    (h2 : ¬ PreservedReg r2 := by simp [PreservedReg])
    (h3 : ¬ PreservedReg r3 := by simp [PreservedReg])
    (h4 : ¬ PreservedReg r4 := by simp [PreservedReg])
    (hm : ¬ PreservedReg rm := by simp [PreservedReg]) :
    ∀ r, PreservedReg r → s'.regs.get64 r = s0.regs.get64 r :=
  fun r hr => by
    rw [hfr r (fun h => h1 (h ▸ hr)) (fun h => h2 (h ▸ hr))
      (fun h => h3 (h ▸ hr)) (fun h => h4 (h ▸ hr)),
      get64_set64_ne _ (by rintro rfl; exact hm hr), hprev r hr]

theorem sqr_nohw_phase1_spec {L : Labels} {base : Int64} [WellFormedLayout (sqrNohwP1Prog base)]
    (a : Limbs6) (R : DataMem → Prop) :
    FragmentSpec (sqrNohwP1Prog base)
      (fun s =>
        RegLimbs s.regs = a ∧
        (s.dmem =⋆
          Owned 8 (s.regs.rsp.toBitVec + (8 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (16 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (24 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (32 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (40 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (48 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (56 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (64 + base).toBitVec) ⋆
          Owned 8 (s.regs.rsp.toBitVec + (72 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (80 + base).toBitVec) ⋆ R))
      (fun s s' =>
        RegLimbs s'.regs = a ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) t1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) t2 ⋆
                 Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) t3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) t4 ⋆
                 Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) t5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) t6 ⋆
                 Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) t7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) t8 ⋆
                 Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) t9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) t10 ⋆ R) ∧
          2 ^ 64 * ((t1.toNat : ℤ) + 2 ^ 64 * (t2.toNat : ℤ) + 2 ^ 128 * (t3.toNat : ℤ) +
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
            2 ^ 256 * (a.l4.toNat : ℤ) * (2 ^ 320 * (a.l5.toNat : ℤ))) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hreg, hmem⟩ => by
  subst hreg
  refine step_mov_rr rfl ?_; dsimp_regs
  refine step_mulq_rr rfl ?_
  intro t1 p01h _ hm01; dsimp_regs at hm01 ⊢
  apply step_mov_mr_owned rfl
  · dsimp only [Reg64s.get64]; ecancel using hmem
  intro m1 hm1; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1
  refine step_mov_rr rfl ?_; dsimp_regs
  kfrag (mulStep0_spec .r14 .r8 .rcx .r12 (by decide) (by decide) (by decide) (by decide)) trivial
  intro s1 ⟨hdm1, hdf1, hzm1, hfr1, h02⟩
  set t2 := s1.regs.get64 .rcx
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at h02
  have h1_rl : ∀ r, PreservedReg r → s1.regs.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hfr1 _ (by decide) (by decide) (by decide) (by decide)
  kfrag (mulStep0_spec .r14 .r9 .r12 .r13 (by decide) (by decide) (by decide) (by decide)) trivial
  intro s2 ⟨hdm2, hdf2, hzm2, hfr2, h03⟩
  rw [h1_rl .r14 (by simp [PreservedReg]), h1_rl .r9 (by simp [PreservedReg])] at h03
  have h2_rl := pres_step h1_rl hfr2
  kfrag (mulStep0_spec .r14 .r10 .r13 .rsi (by decide) (by decide) (by decide) (by decide)) trivial
  intro s3 ⟨hdm3, hdf3, hzm3, hfr3, h04⟩
  rw [h2_rl .r14 (by simp [PreservedReg]), h2_rl .r10 (by simp [PreservedReg])] at h04
  have h3_rl := pres_step h2_rl hfr3
  kfrag (mulStep0_spec .r14 .r11 .rsi .rbx (by decide) (by decide) (by decide) (by decide)) trivial
  intro s4 ⟨hdm4, hdf4, hzm4, hfr4, h05⟩
  rw [h3_rl .r14 (by simp [PreservedReg]), h3_rl .r11 (by simp [PreservedReg])] at h05
  have h4_rl := pres_step h3_rl hfr4
  have hs4_cx : s4.regs.get64 .rcx = t2 := by
    rw [hfr4 .rcx (by decide) (by decide) (by decide) (by decide),
        hfr3 .rcx (by decide) (by decide) (by decide) (by decide),
        hfr2 .rcx (by decide) (by decide) (by decide) (by decide)]
  have hs4_12 : s4.regs.get64 .r12 = s2.regs.get64 .r12 := by
    rw [hfr4 .r12 (by decide) (by decide) (by decide) (by decide),
        hfr3 .r12 (by decide) (by decide) (by decide) (by decide)]
  have hs4_13 : s4.regs.get64 .r13 = s3.regs.get64 .r13 :=
    hfr4 .r13 (by decide) (by decide) (by decide) (by decide)
  apply step_mov_mr_owned rfl
  · rw [hdm4, hdm3, hdm2, hdm1, h4_rl .rsp (by simp [PreservedReg])]; dsimp only [Reg64s.get64]; ecancel using hm1
  intro m2 hm2; rw [h4_rl .rsp (by simp [PreservedReg]), hs4_cx] at hm2
  kfrag (mulStep0_spec .r15 .r8 .r12 .rcx (by decide) (by decide) (by decide) (by decide)) trivial
  intro s5 ⟨hdm5, hdf5, hzm5, hfr5, h12⟩
  rw [hs4_12, h4_rl .r15 (by simp [PreservedReg]), h4_rl .r8 (by simp [PreservedReg])] at h12
  set t3 := s5.regs.get64 .r12
  have h5_rl := pres_step h4_rl hfr5
  kfrag (mulAccRR_spec .r15 .r9 .r13 (by decide) (by decide) (by decide) (by decide)) trivial
  intro s6 ⟨hdm6, hdf6, hzm6, hfr6, h13⟩
  rw [hfr5 .r13 (by decide) (by decide) (by decide) (by decide), hs4_13,
      h5_rl .r15 (by simp [PreservedReg]), h5_rl .r9 (by simp [PreservedReg])] at h13
  set t4 := s6.regs.get64 .r13
  have h6_rl := pres_step h5_rl hfr6
  kfrag (mulAccRR_spec .r15 .r10 .rsi (by decide) (by decide) (by decide) (by decide)) trivial
  intro s7 ⟨hdm7, hdf7, hzm7, hfr7, h14⟩
  rw [hfr6 .rsi (by decide) (by decide) (by decide) (by decide),
      hfr5 .rsi (by decide) (by decide) (by decide) (by decide),
      h6_rl .r15 (by simp [PreservedReg]), h6_rl .r10 (by simp [PreservedReg])] at h14
  have h7_rl := pres_step h6_rl hfr7
  kfrag (mulAccRR_spec .r15 .r11 .rbx (by decide) (by decide) (by decide) (by decide)) trivial
  intro s8 ⟨hdm8, hdf8, hzm8, hfr8, h15⟩
  rw [hfr7 .rbx (by decide) (by decide) (by decide) (by decide),
      hfr6 .rbx (by decide) (by decide) (by decide) (by decide),
      hfr5 .rbx (by decide) (by decide) (by decide) (by decide),
      h7_rl .r15 (by simp [PreservedReg]), h7_rl .r11 (by simp [PreservedReg])] at h15
  have h8_rl := pres_step h7_rl hfr8
  have hs8_12 : s8.regs.get64 .r12 = t3 := by
    rw [hfr8 .r12 (by decide) (by decide) (by decide) (by decide),
        hfr7 .r12 (by decide) (by decide) (by decide) (by decide),
        hfr6 .r12 (by decide) (by decide) (by decide) (by decide)]
  have hs8_13 : s8.regs.get64 .r13 = t4 := by
    rw [hfr8 .r13 (by decide) (by decide) (by decide) (by decide),
        hfr7 .r13 (by decide) (by decide) (by decide) (by decide)]
  have hs8_si : s8.regs.get64 .rsi = s7.regs.get64 .rsi :=
    hfr8 .rsi (by decide) (by decide) (by decide) (by decide)
  apply step_mov_mr_owned rfl
  · rw [hdm8, hdm7, hdm6, hdm5, h8_rl .rsp (by simp [PreservedReg])]; dsimp only [Reg64s.get64] at hm2 ⊢; ecancel using hm2
  intro m3 hm3; rw [h8_rl .rsp (by simp [PreservedReg]), hs8_12] at hm3
  apply step_mov_mr_owned rfl
  · rw [h8_rl .rsp (by simp [PreservedReg])]; dsimp only [Reg64s.get64] at hm3 ⊢; ecancel using hm3
  intro m4 hm4; rw [h8_rl .rsp (by simp [PreservedReg]), hs8_13] at hm4
  refine step_mov_rr rfl ?_
  kfrag (mulStep0_spec .r8 .r9 .rsi .rcx (by decide) (by decide) (by decide) (by decide)) trivial
  intro s9 ⟨hdm9, hdf9, hzm9, hfr9, h23⟩
  rw [get64_set64_ne _ (by decide), hs8_si, get64_set64_ne _ (by decide), h8_rl .r8 (by simp [PreservedReg]),
      get64_set64_ne _ (by decide), h8_rl .r9 (by simp [PreservedReg])] at h23
  set t5 := s9.regs.get64 .rsi
  have h9_rl := pres_step_mov h8_rl hfr9
  kfrag (mulAccRR_spec .r8 .r10 .rbx (by decide) (by decide) (by decide) (by decide)) trivial
  intro s10 ⟨hdm10, hdf10, hzm10, hfr10, h24⟩
  rw [hfr9 .rbx (by decide) (by decide) (by decide) (by decide), get64_set64_ne _ (by decide),
      h9_rl .r8 (by simp [PreservedReg]), h9_rl .r10 (by simp [PreservedReg])] at h24
  set t6 := s10.regs.get64 .rbx
  have h10_rl := pres_step h9_rl hfr10
  kfrag (mulAccRR_spec .r8 .r11 .r12 (by decide) (by decide) (by decide) (by decide)) trivial
  intro s11 ⟨hdm11, hdf11, hzm11, hfr11, h25⟩
  rw [hfr10 .r12 (by decide) (by decide) (by decide) (by decide),
      hfr9 .r12 (by decide) (by decide) (by decide) (by decide),
      get64_set64_self, h10_rl .r8 (by simp [PreservedReg]), h10_rl .r11 (by simp [PreservedReg])] at h25
  have h11_rl := pres_step h10_rl hfr11
  have hs11_si : s11.regs.get64 .rsi = t5 := by
    rw [hfr11 .rsi (by decide) (by decide) (by decide) (by decide),
        hfr10 .rsi (by decide) (by decide) (by decide) (by decide)]
  have hs11_bx : s11.regs.get64 .rbx = t6 :=
    hfr11 .rbx (by decide) (by decide) (by decide) (by decide)
  apply step_mov_mr_owned rfl
  · rw [hdm11, hdm10, hdm9, h11_rl .rsp (by simp [PreservedReg])]; dsimp only [Reg64s.get64] at hm4 ⊢; ecancel using hm4
  intro m5 hm5; rw [h11_rl .rsp (by simp [PreservedReg]), hs11_si] at hm5
  apply step_mov_mr_owned rfl
  · rw [h11_rl .rsp (by simp [PreservedReg])]; dsimp only [Reg64s.get64] at hm5 ⊢; ecancel using hm5
  intro m6 hm6; rw [h11_rl .rsp (by simp [PreservedReg]), hs11_bx] at hm6
  refine step_mov_rr rfl ?_
  kfrag (mulStep0_spec .r9 .r10 .r12 .rcx (by decide) (by decide) (by decide) (by decide)) trivial
  intro s12 ⟨hdm12, hdf12, hzm12, hfr12, h34⟩
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), h11_rl .r9 (by simp [PreservedReg]),
      get64_set64_ne _ (by decide), h11_rl .r10 (by simp [PreservedReg])] at h34
  set t7 := s12.regs.get64 .r12
  have h12_rl := pres_step_mov h11_rl hfr12
  kfrag (mulAccRR_spec .r9 .r11 .rsi (by decide) (by decide) (by decide) (by decide)) trivial
  intro s13 ⟨hdm13, hdf13, hzm13, hfr13, h35⟩
  rw [hfr12 .rsi (by decide) (by decide) (by decide) (by decide), get64_set64_self,
      h12_rl .r9 (by simp [PreservedReg]), h12_rl .r11 (by simp [PreservedReg])] at h35
  set t8 := s13.regs.get64 .rsi
  have h13_rl := pres_step h12_rl hfr13
  have hs13_12 : s13.regs.get64 .r12 = t7 :=
    hfr13 .r12 (by decide) (by decide) (by decide) (by decide)
  apply step_mov_mr_owned rfl
  · rw [hdm13, hdm12, h13_rl .rsp (by simp [PreservedReg])]; dsimp only [Reg64s.get64] at hm6 ⊢; ecancel using hm6
  intro m7 hm7; rw [h13_rl .rsp (by simp [PreservedReg]), hs13_12] at hm7
  apply step_mov_mr_owned rfl
  · rw [h13_rl .rsp (by simp [PreservedReg])]; dsimp only [Reg64s.get64] at hm7 ⊢; ecancel using hm7
  intro m8 hm8; rw [h13_rl .rsp (by simp [PreservedReg])] at hm8
  refine step_mov_rr rfl ?_
  kfrag (mulStep0_spec .r10 .r11 .r12 .rcx (by decide) (by decide) (by decide) (by decide)) trivial
  intro s14 ⟨hdm14, hdf14, hzm14, hfr14, h45⟩
  rw [get64_set64_self, get64_set64_ne _ (by decide), h13_rl .r10 (by simp [PreservedReg]),
      get64_set64_ne _ (by decide), h13_rl .r11 (by simp [PreservedReg])] at h45
  set t9 := s14.regs.get64 .r12
  set t10 := s14.regs.get64 .rcx
  have h14_rl := pres_step_mov h13_rl hfr14
  apply step_mov_mr_owned rfl
  · rw [hdm14, h14_rl .rsp (by simp [PreservedReg])]; dsimp only [Reg64s.get64] at hm8 ⊢; ecancel using hm8
  intro m9 hm9; rw [h14_rl .rsp (by simp [PreservedReg])] at hm9
  apply step_mov_mr_owned rfl
  · rw [h14_rl .rsp (by simp [PreservedReg])]; dsimp only [Reg64s.get64] at hm9 ⊢; ecancel using hm9
  intro m10 hm10; rw [h14_rl .rsp (by simp [PreservedReg])] at hm10
  refine Eventually.done _ ⟨rfl, ?_,
    UInt64.eq_of_toBitVec_eq (h14_rl .rsp (by simp [PreservedReg])),
    UInt64.eq_of_toBitVec_eq (h14_rl .rdi (by simp [PreservedReg])),
    UInt64.eq_of_toBitVec_eq (h14_rl .rbp (by simp [PreservedReg])),
    by rw [hdf14, hdf13, hdf12, hdf11, hdf10, hdf9, hdf8, hdf7, hdf6, hdf5, hdf4, hdf3, hdf2, hdf1],
    by rw [hzm14, hzm13, hzm12, hzm11, hzm10, hzm9, hzm8, hzm7, hzm6, hzm5, hzm4, hzm3, hzm2, hzm1],
    t1, t2, t3, t4, t5, t6, t7, t8, t9, t10,
    by dsimp only [t8, t9, t10, Reg64s.get64] at hm10 ⊢; ecancel using hm10, ?_⟩
  · dsimp only [RegLimbs]
    have := h14_rl .r14 (by simp [PreservedReg]); have := h14_rl .r15 (by simp [PreservedReg])
    have := h14_rl .r8 (by simp [PreservedReg]); have := h14_rl .r9 (by simp [PreservedReg])
    have := h14_rl .r10 (by simp [PreservedReg]); have := h14_rl .r11 (by simp [PreservedReg])
    simp_all only [Reg64s.get64]
  · dsimp only [RegLimbs, Reg64s.get64] at h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 ⊢
    linear_combination
      2 ^ 64 * (hm01 + 2 ^ 64 * h02 + 2 ^ 128 * h03 + 2 ^ 192 * h04 + 2 ^ 256 * h05) +
      2 ^ 192 * (h12 + 2 ^ 64 * h13 + 2 ^ 128 * h14 + 2 ^ 192 * h15) +
      2 ^ 320 * (h23 + 2 ^ 64 * h24 + 2 ^ 128 * h25) +
      2 ^ 448 * (h34 + 2 ^ 64 * h35) +
      2 ^ 576 * h45

end P384.SqrMontNohw
