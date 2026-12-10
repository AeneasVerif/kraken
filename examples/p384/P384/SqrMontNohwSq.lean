import Kraken.SeparationTactics
import P384.SqrMontNohwP1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.SqrMontADXSq (no_ov1)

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

private abbrev sqrNohwDoubleProg (base : Int64) : Program := ((sqrNohwProg base).drop 98).take 33
private abbrev sqrNohwDiagsProg (base : Int64) : Program := (sqrNohwProg base).drop 131

private theorem dblAdc_spec {L : Labels} {off : Int64} [WellFormedLayout (dblAdcProg off)]
    (v : BitVec 64) {R : DataMem → Prop} :
    FragmentSpec (dblAdcProg off)
      (fun s => s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + off.toBitVec) v ⋆ R)
      (fun s s' =>
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ v' : BitVec 64,
          s'.regs = s.regs.set64 .rax v' ∧
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + off.toBitVec) v' ⋆ R) ∧
          (v'.toNat : ℤ) + 2 ^ 64 * (if s'.status.cf then (1 : ℤ) else 0) =
            2 * (v.toNat : ℤ) + (if s.status.cf then 1 else 0)) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
  refine step_mov_rm rfl (val := v) (R := R) (by dsimp only [Reg64s.get64]; exact hmem) ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_adc_rr rfl ?_
  intro v' cf' st' hcf' hv'
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hv'
  rw [ite_pow64 cf'] at hv'
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mov_mr rfl (old := v) (R := R) (by dsimp only [Reg64s.get64]; exact hmem) ?_
  intro m' hm'
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm'
  refine Eventually.done _ ⟨rfl, rfl, rfl, v', rfl, hm', ?_⟩
  rw [hcf']
  linarith

private theorem sqrDiagNohw_spec {L : Labels} {reg : Reg64} {off_lo off_hi : Int64}
    [WellFormedLayout (sqrDiagNohwProg reg off_lo off_hi)]
    (d_lo d_hi : BitVec 64) {R : DataMem → Prop} :
    FragmentSpec (sqrDiagNohwProg reg off_lo off_hi)
      (fun s =>
        s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + off_lo.toBitVec) d_lo ⋆
                  Word64At (s.regs.rsp.toBitVec + off_hi.toBitVec) d_hi ⋆ R)
      (fun s s' =>
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → s'.regs.get64 r = s.regs.get64 r) ∧
        ∃ w_lo w_hi : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + off_lo.toBitVec) w_lo ⋆
                      Word64At (s.regs.rsp.toBitVec + off_hi.toBitVec) w_hi ⋆ R) ∧
          (w_lo.toNat : ℤ) + 2 ^ 64 * (w_hi.toNat : ℤ) + 2 ^ 128 * ((s'.regs.get64 .rcx).toNat : ℤ) =
            ((s.regs.get64 .rcx).toNat : ℤ) + (d_lo.toNat : ℤ) + 2 ^ 64 * (d_hi.toNat : ℤ) +
              2 ^ 64 * (((s.regs.get64 reg).toNat : ℤ) * ((s.regs.get64 reg).toNat : ℤ))) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
  set sp := s.regs.rsp.toBitVec
  let ai := s.regs.get64 reg
  refine step_mov_rr rfl ?_
  refine step_mulq_rr rfl ?_
  intro plo phi st1 hmul
  rw [get64_set64_self] at hmul
  refine step_add_mr rfl (old := d_lo) (R := Word64At (sp + off_hi.toBitVec) d_hi ⋆ R) ?_ ?_
  · dsimp only [Reg64s.set64, Reg64s.get64]; ecancel using hmem
  intro w_lo c1 st2 m1 hst2 hw0 hm1
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide)] at hw0
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1
  refine step_adc_mr rfl (old := d_hi) (R := Word64At (sp + off_lo.toBitVec) w_lo ⋆ R) ?_ ?_
  · dsimp only [Reg64s.set64, Reg64s.get64]; ecancel using hm1
  intro w_hi c2 st3 m2 hst3 hw1 hm2
  rw [get64_set64_ne _ (by decide), get64_set64_self, hst2] at hw1
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2
  refine step_adc_ri0 rfl ?_
  intro c' e1 st4 _ hc'
  rw [get64_set64_self, hst3] at hc'
  refine step_mov_rr rfl ?_
  rw [get64_set64_self]
  have hphi_lt : phi.toNat ≤ 2 ^ 64 - 2 := by
    have hai := ai.isLt
    have hsq_lt : ai.toNat * ai.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hai) (Nat.le_sub_one_of_lt hai)
    have hmul_n : plo.toNat + 2 ^ 64 * phi.toNat = ai.toNat * ai.toNat := by exact_mod_cast hmul
    omega
  have he1_false : e1 = false := by
    cases c2 <;> cases e1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc' ⊢ <;> omega
  rw [he1_false] at hc'
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc'
  rw [ite_pow64 c1] at hw0
  rw [ite_pow64 c2] at hw1
  refine Eventually.done _ ⟨rfl, rfl, rfl, ?_, w_lo, w_hi, by ecancel using hm2, ?_⟩
  · intro r h0 h1 h2
    rw [get64_set64_ne _ h1.symm, get64_set64_ne _ h2.symm,
        get64_set64_ne _ h2.symm, get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm]
  · rw [get64_set64_self]
    linear_combination hw0 + 2 ^ 64 * hw1 + 2 ^ 64 * hmul + 2 ^ 128 * hc'

private theorem sqr_nohw_double_spec {L : Labels} {base : Int64}
    [WellFormedLayout (sqrNohwDoubleProg base)]
    (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : BitVec 64) {R : DataMem → Prop} :
    FragmentSpec (sqrNohwDoubleProg base)
      (fun s =>
        s.dmem =⋆
          Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) t1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) t2 ⋆
          Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) t3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) t4 ⋆
          Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) t5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) t6 ⋆
          Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) t7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) t8 ⋆
          Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) t9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) t10 ⋆
          Owned 8 (s.regs.rsp.toBitVec + (88 + base).toBitVec) ⋆ R)
      (fun s s' =>
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : BitVec 64,
          s'.regs = s.regs.set64 .rax d11 ∧
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) d1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) d2 ⋆
                      Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) d3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) d4 ⋆
                      Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) d5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) d6 ⋆
                      Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) d7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) d8 ⋆
                      Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) d9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) d10 ⋆
                      Word64At (s.regs.rsp.toBitVec + (88 + base).toBitVec) d11 ⋆ R) ∧
          (d1.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) + 2 ^ 128 * (d3.toNat : ℤ) +
              2 ^ 192 * (d4.toNat : ℤ) + 2 ^ 256 * (d5.toNat : ℤ) + 2 ^ 320 * (d6.toNat : ℤ) +
              2 ^ 384 * (d7.toNat : ℤ) + 2 ^ 448 * (d8.toNat : ℤ) + 2 ^ 512 * (d9.toNat : ℤ) +
              2 ^ 576 * (d10.toNat : ℤ) + 2 ^ 640 * (d11.toNat : ℤ) =
            2 * ((t1.toNat : ℤ) + 2 ^ 64 * (t2.toNat : ℤ) + 2 ^ 128 * (t3.toNat : ℤ) +
              2 ^ 192 * (t4.toNat : ℤ) + 2 ^ 256 * (t5.toNat : ℤ) + 2 ^ 320 * (t6.toNat : ℤ) +
              2 ^ 384 * (t7.toNat : ℤ) + 2 ^ 448 * (t8.toNat : ℤ) + 2 ^ 512 * (t9.toNat : ℤ) +
              2 ^ 576 * (t10.toNat : ℤ))) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
  set sp := s.regs.rsp.toBitVec
  apply step_mov_rm rfl (val := t1)
  · dsimp only [Reg64s.get64]; ecancel using hmem
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_add_rr rfl ?_
  intro d1 c1 st1 hcf1 hd1
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hd1
  rw [ite_pow64 c1] at hd1
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  apply step_mov_mr rfl (old := t1)
  · dsimp only [Reg64s.get64]; ecancel using hmem
  intro m1 hm1
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1
  kfrag (dblAdc_spec (off := 16 + base) t2) (by ecancel using hm1)
  rintro s2 ⟨hdf2, hzm2, d2, hreg2, hm2, hd2⟩
  dsimp only [Reg64s.set64] at hreg2
  rw [hcf1] at hd2
  kfrag (dblAdc_spec (off := 24 + base) t3) (by rw [hreg2]; ecancel using hm2)
  rintro s3 ⟨hdf3, hzm3, d3, hreg3, hm3, hd3⟩
  rw [hreg2] at hreg3 hm3; dsimp only [Reg64s.set64] at hreg3 hm3
  kfrag (dblAdc_spec (off := 32 + base) t4) (by rw [hreg3]; ecancel using hm3)
  rintro s4 ⟨hdf4, hzm4, d4, hreg4, hm4, hd4⟩
  rw [hreg3] at hreg4 hm4; dsimp only [Reg64s.set64] at hreg4 hm4
  kfrag (dblAdc_spec (off := 40 + base) t5) (by rw [hreg4]; ecancel using hm4)
  rintro s5 ⟨hdf5, hzm5, d5, hreg5, hm5, hd5⟩
  rw [hreg4] at hreg5 hm5; dsimp only [Reg64s.set64] at hreg5 hm5
  kfrag (dblAdc_spec (off := 48 + base) t6) (by rw [hreg5]; ecancel using hm5)
  rintro s6 ⟨hdf6, hzm6, d6, hreg6, hm6, hd6⟩
  rw [hreg5] at hreg6 hm6; dsimp only [Reg64s.set64] at hreg6 hm6
  kfrag (dblAdc_spec (off := 56 + base) t7) (by rw [hreg6]; ecancel using hm6)
  rintro s7 ⟨hdf7, hzm7, d7, hreg7, hm7, hd7⟩
  rw [hreg6] at hreg7 hm7; dsimp only [Reg64s.set64] at hreg7 hm7
  kfrag (dblAdc_spec (off := 64 + base) t8) (by rw [hreg7]; ecancel using hm7)
  rintro s8 ⟨hdf8, hzm8, d8, hreg8, hm8, hd8⟩
  rw [hreg7] at hreg8 hm8; dsimp only [Reg64s.set64] at hreg8 hm8
  kfrag (dblAdc_spec (off := 72 + base) t9) (by rw [hreg8]; ecancel using hm8)
  rintro s9 ⟨hdf9, hzm9, d9, hreg9, hm9, hd9⟩
  rw [hreg8] at hreg9 hm9; dsimp only [Reg64s.set64] at hreg9 hm9
  kfrag (dblAdc_spec (off := 80 + base) t10) (by rw [hreg9]; ecancel using hm9)
  rintro s10 ⟨hdf10, hzm10, d10, hreg10, hm10, hd10⟩
  rw [hreg9] at hreg10 hm10; dsimp only [Reg64s.set64] at hreg10 hm10
  refine step_movl_ri rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_adc_ri0 rfl ?_
  intro d11 c11 st11 _ hd11
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hd11
  have hz0 : ((((0 : Int64).toBitVec.truncate 32).zeroExtend 64).toNat : ℤ) = 0 := by decide
  rw [hz0, zero_add] at hd11
  have hc11_f : c11 = false := by cases s10.status.cf <;> cases c11 <;> simp_all <;> omega
  rw [hc11_f] at hd11
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hd11
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  apply step_mov_mr_owned rfl
  · dsimp only [Reg64s.get64]; rw [hreg10]; ecancel using hm10
  intro m11 hm11
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm11
  rw [hreg10] at hm11
  refine Eventually.done _ ⟨rfl, ?_, ?_, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, ?_, by ecancel using hm11, ?_⟩
  · rw [hdf10, hdf9, hdf8, hdf7, hdf6, hdf5, hdf4, hdf3, hdf2]
  · rw [hzm10, hzm9, hzm8, hzm7, hzm6, hzm5, hzm4, hzm3, hzm2]
  · rw [hreg10]
  · linear_combination hd1 + 2 ^ 64 * hd2 + 2 ^ 128 * hd3 + 2 ^ 192 * hd4 + 2 ^ 256 * hd5 +
      2 ^ 320 * hd6 + 2 ^ 384 * hd7 + 2 ^ 448 * hd8 + 2 ^ 512 * hd9 + 2 ^ 576 * hd10 + 2 ^ 640 * hd11

private theorem sqr_nohw_diags_spec {L : Labels} {base : Int64}
    [WellFormedLayout (sqrNohwDiagsProg base)]
    (a : Limbs6) (d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : BitVec 64) {R : DataMem → Prop}
    (hdbl : 2 ^ 64 * ((d1.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) + 2 ^ 128 * (d3.toNat : ℤ) +
        2 ^ 192 * (d4.toNat : ℤ) + 2 ^ 256 * (d5.toNat : ℤ) + 2 ^ 320 * (d6.toNat : ℤ) +
        2 ^ 384 * (d7.toNat : ℤ) + 2 ^ 448 * (d8.toNat : ℤ) + 2 ^ 512 * (d9.toNat : ℤ) +
        2 ^ 576 * (d10.toNat : ℤ) + 2 ^ 640 * (d11.toNat : ℤ)) +
      (a.l0.toNat : ℤ) * (a.l0.toNat : ℤ) + 2 ^ 128 * ((a.l1.toNat : ℤ) * (a.l1.toNat : ℤ)) +
      2 ^ 256 * ((a.l2.toNat : ℤ) * (a.l2.toNat : ℤ)) + 2 ^ 384 * ((a.l3.toNat : ℤ) * (a.l3.toNat : ℤ)) +
      2 ^ 512 * ((a.l4.toNat : ℤ) * (a.l4.toNat : ℤ)) + 2 ^ 640 * ((a.l5.toNat : ℤ) * (a.l5.toNat : ℤ)) =
      ((a.toNat * a.toNat : ℕ) : ℤ)) :
    FragmentSpec (sqrNohwDiagsProg base)
      (fun s =>
        RegLimbs s.regs = a ∧
        (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (0 + base).toBitVec) ⋆
          Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) d1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) d2 ⋆
          Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) d3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) d4 ⋆
          Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) d5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) d6 ⋆
          Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) d7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) d8 ⋆
          Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) d9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) d10 ⋆
          Word64At (s.regs.rsp.toBitVec + (88 + base).toBitVec) d11 ⋆ R))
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
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mulq_rr rfl ?_
  intro w0 c0 _ hm0
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0
  rw [ha0] at hm0
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  apply step_mov_mr_owned rfl
  · dsimp only [Reg64s.get64]; ecancel using hmem
  intro m0 hm0_
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0_
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  kfrag (sqrDiagNohw_spec (reg := .r15) (off_lo := 8 + base) (off_hi := 16 + base) d1 d2)
    (by ecancel using hm0_)
  rintro s1 ⟨hdf1, hzm1, hfg1, w1, w2, hm1, hdg1⟩
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hdg1
  rw [ha1] at hdg1
  have hg1_sp : s1.regs.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq (hfg1 .rsp (by decide) (by decide) (by decide))
  kfrag (sqrDiagNohw_spec (reg := .r8) (off_lo := 24 + base) (off_hi := 32 + base) d3 d4)
    (by rw [hg1_sp]; ecancel using hm1)
  rintro s2 ⟨hdf2, hzm2, hfg2, w3, w4, hm2, hdg2⟩
  rw [hfg1 .r8 (by decide) (by decide) (by decide)] at hdg2
  dsimp only [Reg64s.get64] at hdg2
  rw [ha2] at hdg2
  have hg2_sp : s2.regs.rsp = s.regs.rsp :=
    UInt64.eq_of_toBitVec_eq ((hfg2 .rsp (by decide) (by decide) (by decide)).trans (congrArg UInt64.toBitVec hg1_sp))
  rw [hg1_sp] at hm2
  kfrag (sqrDiagNohw_spec (reg := .r9) (off_lo := 40 + base) (off_hi := 48 + base) d5 d6)
    (by rw [hg2_sp]; ecancel using hm2)
  rintro s3 ⟨hdf3, hzm3, hfg3, w5, w6, hm3, hdg3⟩
  rw [hfg2 .r9 (by decide) (by decide) (by decide), hfg1 .r9 (by decide) (by decide) (by decide)] at hdg3
  dsimp only [Reg64s.get64] at hdg3
  rw [ha3] at hdg3
  have hg3_sp : s3.regs.rsp = s.regs.rsp :=
    UInt64.eq_of_toBitVec_eq ((hfg3 .rsp (by decide) (by decide) (by decide)).trans (congrArg UInt64.toBitVec hg2_sp))
  rw [hg2_sp] at hm3
  kfrag (sqrDiagNohw_spec (reg := .r10) (off_lo := 56 + base) (off_hi := 64 + base) d7 d8)
    (by rw [hg3_sp]; ecancel using hm3)
  rintro s4 ⟨hdf4, hzm4, hfg4, w7, w8, hm4, hdg4⟩
  rw [hfg3 .r10 (by decide) (by decide) (by decide), hfg2 .r10 (by decide) (by decide) (by decide),
      hfg1 .r10 (by decide) (by decide) (by decide)] at hdg4
  dsimp only [Reg64s.get64] at hdg4
  rw [ha4] at hdg4
  have hg4_sp : s4.regs.rsp = s.regs.rsp :=
    UInt64.eq_of_toBitVec_eq ((hfg4 .rsp (by decide) (by decide) (by decide)).trans (congrArg UInt64.toBitVec hg3_sp))
  rw [hg3_sp] at hm4
  kfrag (sqrDiagNohw_spec (reg := .r11) (off_lo := 72 + base) (off_hi := 80 + base) d9 d10)
    (by rw [hg4_sp]; ecancel using hm4)
  rintro s5 ⟨hdf5, hzm5, hfg5, w9, w10, hm5, hdg5⟩
  rw [hfg4 .r11 (by decide) (by decide) (by decide), hfg3 .r11 (by decide) (by decide) (by decide),
      hfg2 .r11 (by decide) (by decide) (by decide), hfg1 .r11 (by decide) (by decide) (by decide)] at hdg5
  dsimp only [Reg64s.get64] at hdg5
  rw [ha5] at hdg5
  have hg5_sp : s5.regs.rsp = s.regs.rsp :=
    UInt64.eq_of_toBitVec_eq ((hfg5 .rsp (by decide) (by decide) (by decide)).trans (congrArg UInt64.toBitVec hg4_sp))
  have hg5_di : s5.regs.rdi = s.regs.rdi := UInt64.eq_of_toBitVec_eq <| by
    simpa only [Reg64s.get64] using
      (hfg5 .rdi (by decide) (by decide) (by decide)).trans <|
      (hfg4 .rdi (by decide) (by decide) (by decide)).trans <|
      (hfg3 .rdi (by decide) (by decide) (by decide)).trans <|
      (hfg2 .rdi (by decide) (by decide) (by decide)).trans <|
      hfg1 .rdi (by decide) (by decide) (by decide)
  have hg5_bp : s5.regs.rbp = s.regs.rbp := UInt64.eq_of_toBitVec_eq <| by
    simpa only [Reg64s.get64] using
      (hfg5 .rbp (by decide) (by decide) (by decide)).trans <|
      (hfg4 .rbp (by decide) (by decide) (by decide)).trans <|
      (hfg3 .rbp (by decide) (by decide) (by decide)).trans <|
      (hfg2 .rbp (by decide) (by decide) (by decide)).trans <|
      hfg1 .rbp (by decide) (by decide) (by decide)
  rw [hg4_sp] at hm5
  apply step_add_mr rfl (old := d11)
  · dsimp only [Reg64s.get64]; rw [hg5_sp]; ecancel using hm5
  intro w11 cf_f stf m6 _ hw11 hm6
  dsimp only [Reg64s.get64] at hw11 hm6
  rw [hg5_sp] at hm6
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
  refine Eventually.done _ ⟨rfl, hg5_sp, hg5_di, hg5_bp, ?_, ?_,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, by ecancel using hm6, ?_⟩
  · rw [hdf5, hdf4, hdf3, hdf2, hdf1]
  · rw [hzm5, hzm4, hzm3, hzm2, hzm1]
  · dsimp only [outN] at hclean; push_cast at hclean; exact hclean

theorem sqrNohw_spec {L : Labels} {base : Int64} [WellFormedLayout (sqrNohwProg base)]
    (a : Limbs6) (R : DataMem → Prop) :
    FragmentSpec (sqrNohwProg base)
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
  kfrag (sqr_nohw_phase1_spec (base := base) a _) ⟨hreg, by ecancel using hmem⟩
  rintro s1 ⟨hr1, hsp1, hdi1, hbp1, hdf1, hzm1, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, hm1, hupper⟩
  kfrag (sqr_nohw_double_spec (base := base) t1 t2 t3 t4 t5 t6 t7 t8 t9 t10)
    (by rw [hsp1]; ecancel using hm1)
  rintro s2 ⟨hdf2, hzm2, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, hreg2, hm2, hdbl0⟩
  rw [hsp1] at hm2
  have hr2 : RegLimbs s2.regs = a := by rw [hreg2]; exact hr1
  have hsp2 : s2.regs.rsp = s.regs.rsp := by rw [hreg2]; exact hsp1
  have hdi2 : s2.regs.rdi = s.regs.rdi := by rw [hreg2]; exact hdi1
  have hbp2 : s2.regs.rbp = s.regs.rbp := by rw [hreg2]; exact hbp1
  have hdbl : 2 ^ 64 * ((d1.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) + 2 ^ 128 * (d3.toNat : ℤ) +
      2 ^ 192 * (d4.toNat : ℤ) + 2 ^ 256 * (d5.toNat : ℤ) + 2 ^ 320 * (d6.toNat : ℤ) +
      2 ^ 384 * (d7.toNat : ℤ) + 2 ^ 448 * (d8.toNat : ℤ) + 2 ^ 512 * (d9.toNat : ℤ) +
      2 ^ 576 * (d10.toNat : ℤ) + 2 ^ 640 * (d11.toNat : ℤ)) +
    (a.l0.toNat : ℤ) * (a.l0.toNat : ℤ) + 2 ^ 128 * ((a.l1.toNat : ℤ) * (a.l1.toNat : ℤ)) +
    2 ^ 256 * ((a.l2.toNat : ℤ) * (a.l2.toNat : ℤ)) + 2 ^ 384 * ((a.l3.toNat : ℤ) * (a.l3.toNat : ℤ)) +
    2 ^ 512 * ((a.l4.toNat : ℤ) * (a.l4.toNat : ℤ)) + 2 ^ 640 * ((a.l5.toNat : ℤ) * (a.l5.toNat : ℤ)) =
    ((a.toNat * a.toNat : ℕ) : ℤ) := by
    dsimp only [Limbs6.toNat]; push_cast
    linear_combination 2 ^ 64 * hdbl0 + 2 * hupper
  kfrag (sqr_nohw_diags_spec (base := base) a d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hdbl)
    ⟨hr2, by rw [hsp2]; ecancel using hm2⟩
  rintro s3 ⟨hsp3, hdi3, hbp3, hdf3, hzm3, hrest⟩
  rw [hsp2] at hsp3 hrest
  rw [hdi2] at hdi3
  rw [hbp2] at hbp3
  rw [hdf2, hdf1] at hdf3
  rw [hzm2, hzm1] at hzm3
  exact Eventually.done _ ⟨rfl, hsp3, hdi3, hbp3, hdf3, hzm3, hrest⟩

end P384.SqrMontNohw
