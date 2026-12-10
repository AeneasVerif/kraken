import Kraken.SeparationTactics
import P384.MontRed
import P384.MontMulAccNohw
import P384.FieldMontCommon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.MontSep
open P384.FieldMontCommon

namespace P384.FieldMulMontNohw

private def mulRow0StepProg (off_a : Int64) (t_lo t_hi : Reg64) : Program := ⸨prog|
  movq %rcx, %rax
  mulq ❰off_a❱(%rsi)
  addq %rax, %❰.low t_lo .W64❱
  adcq $0, %rdx
  movq %rdx, %❰.low t_hi .W64❱
⸩

private abbrev row0Prog : Program := AsmB.mul_montq.tail.take 30

private theorem mulRow0Step_spec {L : Labels} {off_a : Int64} {t_lo t_hi : Reg64}
    [WellFormedLayout (mulRow0StepProg off_a t_lo t_hi)]
    (ai : BitVec 64) {R : DataMem → Prop}
    (h_lo_rax : t_lo ≠ .rax := by decide) (h_lo_rdx : t_lo ≠ .rdx := by decide)
    (h_hi_lo : t_hi ≠ t_lo := by decide) :
    FragmentSpec (mulRow0StepProg off_a t_lo t_hi)
      (fun s => s.dmem =⋆ Word64At (s.regs.get64 .rsi + off_a.toBitVec) ai ⋆ R)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ t_lo → r ≠ t_hi → s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 t_lo).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 t_hi).toNat : ℤ) =
          ((s.regs.get64 t_lo).toNat : ℤ) + (ai.toNat : ℤ) * ((s.regs.get64 .rcx).toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
    refine step_mov_rr rfl ?_
    refine step_mulq_rm rfl (by rw [get64_set64_ne _ (by decide)]; exact hmem) ?_
    intro plo phi st1 hmul
    refine step_add_rr rfl ?_; intro v_lo c1 st2 hst2 hlo
    refine step_adc_ri0 rfl ?_; intro v_hi e1 st3 hst3 hhi
    refine step_mov_rr rfl ?_
    simp (discharger := first | decide | assumption | (symm; assumption)) only
      [get64_set64_self, get64_set64_ne, hst2, ite_pow64] at hmul hlo hhi
    have hsum : (v_lo.toNat : ℤ) + 2 ^ 64 * (v_hi.toNat : ℤ) +
        (if false then (2 ^ 128 : ℤ) else 0) + (if e1 then (2 ^ 128 : ℤ) else 0) =
        (ai.toNat : ℤ) * ((s.regs.get64 .rcx).toNat : ℤ) +
          ((0#64).toNat : ℤ) + ((s.regs.get64 t_lo).toNat : ℤ) := by
      rw [show (if e1 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e1 then (1 : ℤ) else 0) by
            cases e1 <;> simp]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero]
      linear_combination hlo + hmul + 2 ^ 64 * hhi
    have hclean := mul1_acc2_no_overflow hsum
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at hclean
    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl,
      fun r h0 h1 h2 h3 => by
        simp (discharger := first | decide | assumption | (symm; assumption)) only [get64_set64_ne],
      by simp (discharger := first | decide | assumption | (symm; assumption)) only
           [get64_set64_self, get64_set64_ne]
         linear_combination hclean⟩

private theorem mul_montq_row0_spec {L : Labels} [WellFormedLayout row0Prog]
    (a : Limbs6) (b0 : BitVec 64) {Ra : DataMem → Prop} :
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
    refine step_mov_rr rfl ?_; dsimp_regs
    refine step_mulq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha_mem) ?_
    intro x0 c1 st0 hm0; dsimp_regs at hm0 ⊢; rw [hrcx] at hm0
    refine step_mov_rr rfl ?_; dsimp_regs
    refine step_mov_rr rfl ?_; dsimp_regs
    kfrag (mulRow0Step_spec (off_a := 8) (t_lo := .r8) (t_hi := .r9) a.l1)
      (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha_mem)
    intro s1 ⟨hm1, hdf1, hzm1, hfr1, heq1⟩
    dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at heq1; rw [hrcx] at heq1
    have hr1_si : s1.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfr1
    have hr1_cx : s1.regs.get64 .rcx = b0 := by reg_frame hfr1, hrcx
    kfrag (mulRow0Step_spec (off_a := 16) (t_lo := .r9) (t_hi := .r10) a.l2)
      (by rw [hm1, hr1_si, norm_off16]; exact limbs6_p2 ha_mem)
    intro s2 ⟨hm2, hdf2, hzm2, hfr2, heq2⟩
    rw [hr1_cx] at heq2
    have hr2_si : s2.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfr2, hr1_si
    have hr2_cx : s2.regs.get64 .rcx = b0 := by reg_frame hfr2, hr1_cx
    kfrag (mulRow0Step_spec (off_a := 24) (t_lo := .r10) (t_hi := .r11) a.l3)
      (by rw [hm2, hm1, hr2_si, norm_off24]; exact limbs6_p3 ha_mem)
    intro s3 ⟨hm3, hdf3, hzm3, hfr3, heq3⟩
    rw [hr2_cx] at heq3
    have hr3_si : s3.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfr3, hr2_si
    have hr3_cx : s3.regs.get64 .rcx = b0 := by reg_frame hfr3, hr2_cx
    kfrag (mulRow0Step_spec (off_a := 32) (t_lo := .r11) (t_hi := .r12) a.l4)
      (by rw [hm3, hm2, hm1, hr3_si, norm_off32]; exact limbs6_p4 ha_mem)
    intro s4 ⟨hm4, hdf4, hzm4, hfr4, heq4⟩
    rw [hr3_cx] at heq4
    have hr4_si : s4.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfr4, hr3_si
    have hr4_cx : s4.regs.get64 .rcx = b0 := by reg_frame hfr4, hr3_cx
    kfrag (mulRow0Step_spec (off_a := 40) (t_lo := .r12) (t_hi := .r14) a.l5)
      (by rw [hm4, hm3, hm2, hm1, hr4_si, norm_off40]; exact limbs6_p5 ha_mem)
    intro s5 ⟨hm5, hdf5, hzm5, hfr5, heq5⟩
    rw [hr4_cx] at heq5
    refine step_xor_self rfl ?_; intro _ _
    refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm5, hm4, hm3, hm2, hm1]
    · rw [hdf5, hdf4, hdf3, hdf2, hdf1]
    · rw [hzm5, hzm4, hzm3, hzm2, hzm1]
    · show s5.regs.get64 .rdi = _; reg_frame hfr5, hfr4, hfr3, hfr2, hfr1
    · show s5.regs.get64 .rsi = _; reg_frame hfr5, hr4_si
    · show s5.regs.get64 .rbp = _; reg_frame hfr5, hfr4, hfr3, hfr2, hfr1
    · show s5.regs.get64 .rsp = _; reg_frame hfr5, hfr4, hfr3, hfr2, hfr1
    · have hr15 : s5.regs.get64 .r15 = x0 := by reg_frame hfr5, hfr4, hfr3, hfr2, hfr1
      have hr8  : s5.regs.get64 .r8  = s1.regs.get64 .r8  := by reg_frame hfr5, hfr4, hfr3, hfr2
      have hr9  : s5.regs.get64 .r9  = s2.regs.get64 .r9  := by reg_frame hfr5, hfr4, hfr3
      have hr10 : s5.regs.get64 .r10 = s3.regs.get64 .r10 := by reg_frame hfr5, hfr4
      have hr11 : s5.regs.get64 .r11 = s4.regs.get64 .r11 := by reg_frame hfr5
      show ((s5.regs.get64 .r15).toNat : ℤ) + 2 ^ 64 * ((s5.regs.get64 .r8).toNat : ℤ) +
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
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
            ra t s) (L := L) :=
  mul_mont_body_core_of (prog := AsmB.mul_montq.tail) (row0Prog := row0Prog) (redProg := montRedNohwProg)
    (accProg := mulAcc6NohwProg) (bReg := .rcx) rfl
    a b old lpoly ra P R_poly R_a R_b R_write hlpoly hlt
    (fun {_} Ra' => mul_montq_row0_spec a b.l0 (Ra := Ra'))
    (fun {_ _ _ _ _ _} hnodup {_} => mont_red_nohw_spec hnodup)
    (fun {_ _ _ _ _ _ _ _ _} hnodup bj Ra' Rb' s ⟨_, ha_mem, hb_mem⟩ =>
      mulAcc6Nohw_spec hnodup a bj Ra' Rb' s ⟨ha_mem, hb_mem⟩)

theorem mul_montq_spec (L : Labels) [WellFormedLayout AsmB.mul_montq]
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montq ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        InternalCC.CallMul .rcx b.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
            Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rcx) AsmB.mul_montq_head (old := old)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montq_body_core L a b old lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, hb, hcall⟩ => ?_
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
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rcx) AsmB.mul_montq_head (old := a)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montq_body_core L a b a lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, hb, heq, hcall⟩ => ?_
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
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rcx) AsmB.mul_montq_head (old := b)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montq_body_core L a b b lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, hb, heq, hcall⟩ => ?_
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
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rcx) AsmB.mul_montq_head (old := old)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montq_body_core L a a old lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, heq, hcall⟩ => ?_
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
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montq" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rcx) AsmB.mul_montq_head (old := a)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montq_body_core L a a a lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, h1, h2, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← h1]; ecancel, fun _ _ => by rw [← h2]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

private theorem mul_mont_nohw_mem_labels (pre post : Program) :
    "ecp_nistz384_mul_mont_nohw" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_nohw) ++ post) :=
  mem_labels_of_head_slice rfl pre post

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
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, hb, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_nohw)
    (entryLbl := "ecp_nistz384_mul_mont_nohw") (bodyLbl := ".Lmulq_body")
    (calleeLbl := "__ecp_nistz384_mul_montq") (epilogueLbl := ".Lmulq_epilogue") (bReg := .rcx)
    rfl (mul_mont_nohw_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hsi, hbp] at hm'; ecancel⟩)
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
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_nohw)
    (entryLbl := "ecp_nistz384_mul_mont_nohw") (bodyLbl := ".Lmulq_body")
    (calleeLbl := "__ecp_nistz384_mul_montq") (epilogueLbl := ".Lmulq_epilogue") (bReg := .rcx)
    rfl (mul_mont_nohw_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hbp] at hm'; ecancel⟩)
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
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_nohw)
    (entryLbl := "ecp_nistz384_mul_mont_nohw") (bodyLbl := ".Lmulq_body")
    (calleeLbl := "__ecp_nistz384_mul_montq") (epilogueLbl := ".Lmulq_epilogue") (bReg := .rcx)
    rfl (mul_mont_nohw_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hsi] at hm'; ecancel⟩)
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
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_nohw)
    (entryLbl := "ecp_nistz384_mul_mont_nohw") (bodyLbl := ".Lmulq_body")
    (calleeLbl := "__ecp_nistz384_mul_montq") (epilogueLbl := ".Lmulq_epilogue") (bReg := .rcx)
    rfl (mul_mont_nohw_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hsi] at hm'; ecancel⟩)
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
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mul_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, h1, h2, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_nohw)
    (entryLbl := "ecp_nistz384_mul_mont_nohw") (bodyLbl := ".Lmulq_body")
    (calleeLbl := "__ecp_nistz384_mul_montq") (epilogueLbl := ".Lmulq_epilogue") (bReg := .rcx)
    rfl (mul_mont_nohw_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrcx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, by rw [hdi, hsi, h1], by rw [hdi, hbp, h2], hrcx, by rw [hdi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← h2]; ecancel)

end P384.FieldMulMontNohw
