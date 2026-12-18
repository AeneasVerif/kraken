import P384.AsmC
import P384.OrdRed
import P384.OrdMulAcc
import P384.OrdMontCommon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.MontSep
open P384.OrdSpec
open P384.OrdInstrRules
open P384.OrdRed
open P384.OrdMulAcc
open P384.OrdMontCommon

namespace P384.OrdMulMontNohw

private def mulRow0StepProg (off : Int64) (rlo rhi : Reg64) : Program := ⸨prog|
  movq %rcx, %rax
  mulq ❰off❱(%rsi)
  addq %rax, %❰.low rlo .W64❱
  adcq $0, %rdx
  movq %rdx, %❰.low rhi .W64❱
⸩

private def row0NohwProg : Program :=
  ⸨prog|
    movq %rcx, %rax
    mulq 0(%rsi)
    movq %rax, %r8
    movq %rdx, %r9
  ⸩ ++
  mulRow0StepProg 8  .r9  .r10 ++
  mulRow0StepProg 16 .r10 .r11 ++
  mulRow0StepProg 24 .r11 .r12 ++
  mulRow0StepProg 32 .r12 .r13 ++
  mulRow0StepProg 40 .r13 .r14 ++
  ⸨prog|
    xorq %r15, %r15
  ⸩

private theorem mulRow0Step_spec {L : Labels} {off : Int64} {rlo rhi : Reg64}
    [WellFormedLayout (mulRow0StepProg off rlo rhi)]
    (ai : BitVec 64) {R : DataMem → Prop}
    (hlo_a : rlo ≠ .rax := by decide) (hlo_d : rlo ≠ .rdx := by decide)
    (hlo_hi : rlo ≠ rhi := by decide) :
    FragmentSpec (mulRow0StepProg off rlo rhi)
      (fun s => s.dmem =⋆ Word64At (s.regs.get64 .rsi + off.toBitVec) ai ⋆ R)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ rlo → r ≠ rhi → s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 rlo).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 rhi).toNat : ℤ) =
          ((s.regs.get64 rlo).toNat : ℤ) + ((s.regs.get64 .rcx).toNat : ℤ) * (ai.toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
    refine step_mov_rr rfl ?_
    refine step_mulq_rm rfl (by rw [get64_set64_ne _ (by decide)]; exact hmem) ?_
    intro plo phi st1 hmul
    refine step_add_rr rfl ?_; intro vlo c1 st2 hst2 hlo
    refine step_adc_ri0 rfl ?_; intro vhi c2 st3 hst3 hhi
    refine step_mov_rr rfl ?_
    simp (discharger := first | decide | assumption | (symm; assumption)) only
      [get64_set64_self, get64_set64_ne, hst2, ite_pow64] at hmul hlo hhi
    have hov : ((vlo.toNat + 2 ^ 64 * vhi.toNat : ℕ) : ℤ) +
        (if c2 then ((2 ^ 128 : ℕ) : ℤ) else 0) =
        (((s.regs.get64 rlo).toNat + (s.regs.get64 .rcx).toNat * ai.toNat : ℕ) : ℤ) := by
      rw [show (if c2 then ((2 ^ 128 : ℕ) : ℤ) else 0) = 2 ^ 128 * (if c2 then (1 : ℤ) else 0) by
            cases c2 <;> simp]
      push_cast; linear_combination hlo + 2 ^ 64 * hhi + hmul
    have hclean := ord_no_ov1 hov (ord_mul_add_lt (s.regs.get64 rlo).isLt (s.regs.get64 .rcx).isLt ai.isLt)
    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl,
      fun r ha hd h1 h2 => by
        simp (discharger := first | decide | assumption | (symm; assumption)) only [get64_set64_ne],
      by simp (discharger := first | decide | assumption | (symm; assumption)) only
           [get64_set64_self, get64_set64_ne]
         push_cast at hclean; exact hclean⟩

private theorem row0Nohw_spec {L : Labels} [WellFormedLayout row0NohwProg]
    (a : Limbs6) (b0 : BitVec 64) {Ra : DataMem → Prop} :
    FragmentSpec row0NohwProg
      (fun s => s.regs.get64 .rcx = b0 ∧ s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.regs.get64 .r15 = 0#64 ∧
        s'.regs.get64 .rdi = s.regs.rdi.toBitVec ∧
        s'.regs.get64 .rsi = s.regs.rsi.toBitVec ∧
        s'.regs.get64 .rbp = s.regs.rbp.toBitVec ∧
        s'.regs.get64 .rsp = s.regs.rsp.toBitVec ∧
        ((s'.regs.get64 .r8).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 .r9).toNat : ℤ) +
            2 ^ 128 * ((s'.regs.get64 .r10).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 .r11).toNat : ℤ) +
            2 ^ 256 * ((s'.regs.get64 .r12).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 .r13).toNat : ℤ) +
            2 ^ 384 * ((s'.regs.get64 .r14).toNat : ℤ) + 2 ^ 448 * ((0#64 : BitVec 64).toNat : ℤ) =
          (a.toNat : ℤ) * (b0.toNat : ℤ) ∧
        (s'.regs.get64 .r8).toNat + 2 ^ 64 * (s'.regs.get64 .r9).toNat +
          2 ^ 128 * (s'.regs.get64 .r10).toNat + 2 ^ 192 * (s'.regs.get64 .r11).toNat +
          2 ^ 256 * (s'.regs.get64 .r12).toNat + 2 ^ 320 * (s'.regs.get64 .r13).toNat +
          2 ^ 384 * (s'.regs.get64 .r14).toNat + 2 ^ 448 * (0#64 : BitVec 64).toNat <
          2 ^ 448 + 2 ^ 384) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hrcx, ha_mem⟩ => by
    dsimp only [Reg64s.get64] at hrcx
    refine step_mov_rr rfl ?_; dsimp_regs
    refine step_mulq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha_mem) ?_
    intro x0 c0 st0 hm0; dsimp_regs at hm0 ⊢
    refine step_mov_rr rfl ?_; dsimp_regs
    refine step_mov_rr rfl ?_; dsimp_regs
    kfrag (mulRow0Step_spec (off := 8) (rlo := .r9) (rhi := .r10) a.l1)
      (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha_mem)
    intro s1 ⟨hm1, hdf1, hzm1, hfg1, heq1⟩
    have hg1_si : s1.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfg1
    have hg1_cx : s1.regs.get64 .rcx = b0 := by reg_frame hfg1, hrcx
    kfrag (mulRow0Step_spec (off := 16) (rlo := .r10) (rhi := .r11) a.l2)
      (by rw [hm1, hg1_si, norm_off16]; exact limbs6_p2 ha_mem)
    intro s2 ⟨hm2, hdf2, hzm2, hfg2, heq2⟩
    have hg2_si : s2.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfg2, hg1_si
    have hg2_cx : s2.regs.get64 .rcx = b0 := by reg_frame hfg2, hg1_cx
    kfrag (mulRow0Step_spec (off := 24) (rlo := .r11) (rhi := .r12) a.l3)
      (by rw [hm2, hm1, hg2_si, norm_off24]; exact limbs6_p3 ha_mem)
    intro s3 ⟨hm3, hdf3, hzm3, hfg3, heq3⟩
    have hg3_si : s3.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfg3, hg2_si
    have hg3_cx : s3.regs.get64 .rcx = b0 := by reg_frame hfg3, hg2_cx
    kfrag (mulRow0Step_spec (off := 32) (rlo := .r12) (rhi := .r13) a.l4)
      (by rw [hm3, hm2, hm1, hg3_si, norm_off32]; exact limbs6_p4 ha_mem)
    intro s4 ⟨hm4, hdf4, hzm4, hfg4, heq4⟩
    have hg4_si : s4.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfg4, hg3_si
    have hg4_cx : s4.regs.get64 .rcx = b0 := by reg_frame hfg4, hg3_cx
    kfrag (mulRow0Step_spec (off := 40) (rlo := .r13) (rhi := .r14) a.l5)
      (by rw [hm4, hm3, hm2, hm1, hg4_si, norm_off40]; exact limbs6_p5 ha_mem)
    intro s5 ⟨hm5, hdf5, hzm5, hfg5, heq5⟩
    refine step_xor_self rfl ?_; intro st6 _
    rw [hrcx] at hm0
    dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at heq1
    rw [hrcx] at heq1
    rw [hg1_cx] at heq2; rw [hg2_cx] at heq3; rw [hg3_cx] at heq4; rw [hg4_cx] at heq5
    have hr8  : s5.regs.get64 .r8  = x0 := by reg_frame hfg5, hfg4, hfg3, hfg2, hfg1
    have hr9  : s5.regs.get64 .r9  = s1.regs.get64 .r9  := by reg_frame hfg5, hfg4, hfg3, hfg2
    have hr10 : s5.regs.get64 .r10 = s2.regs.get64 .r10 := by reg_frame hfg5, hfg4, hfg3
    have hr11 : s5.regs.get64 .r11 = s3.regs.get64 .r11 := by reg_frame hfg5, hfg4
    have hr12 : s5.regs.get64 .r12 = s4.regs.get64 .r12 := by reg_frame hfg5
    have hsum : ((s5.regs.get64 .r8).toNat : ℤ) + 2 ^ 64 * ((s5.regs.get64 .r9).toNat : ℤ) +
        2 ^ 128 * ((s5.regs.get64 .r10).toNat : ℤ) + 2 ^ 192 * ((s5.regs.get64 .r11).toNat : ℤ) +
        2 ^ 256 * ((s5.regs.get64 .r12).toNat : ℤ) + 2 ^ 320 * ((s5.regs.get64 .r13).toNat : ℤ) +
        2 ^ 384 * ((s5.regs.get64 .r14).toNat : ℤ) =
        (a.toNat : ℤ) * (b0.toNat : ℤ) := by
      rw [hr8, hr9, hr10, hr11, hr12]
      dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec, Limbs6.toNat] at heq2 heq3 heq4 heq5 ⊢
      push_cast
      linear_combination hm0 + 2 ^ 64 * heq1 + 2 ^ 128 * heq2 + 2 ^ 192 * heq3 +
        2 ^ 256 * heq4 + 2 ^ 320 * heq5
    have hlt448 : a.toNat * b0.toNat < 2 ^ 448 := by
      have := ord_mul_add_lt (k := 384) (acc := 0) (by positivity) b0.isLt a.toNat_lt
      rw [Nat.zero_add, Nat.mul_comm] at this; exact this
    refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm5, hm4, hm3, hm2, hm1]
    · rw [hdf5, hdf4, hdf3, hdf2, hdf1]
    · rw [hzm5, hzm4, hzm3, hzm2, hzm1]
    · show s5.regs.get64 .rdi = s.regs.rdi.toBitVec; reg_frame hfg5, hfg4, hfg3, hfg2, hfg1
    · show s5.regs.get64 .rsi = s.regs.rsi.toBitVec; reg_frame hfg5, hg4_si
    · show s5.regs.get64 .rbp = s.regs.rbp.toBitVec; reg_frame hfg5, hfg4, hfg3, hfg2, hfg1
    · show s5.regs.get64 .rsp = s.regs.rsp.toBitVec; reg_frame hfg5, hfg4, hfg3, hfg2, hfg1
    · dsimp only [Reg64s.set64, Reg64s.get64] at hsum ⊢
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, mul_zero, add_zero]
      exact hsum
    · dsimp only [Reg64s.set64, Reg64s.get64] at hsum ⊢
      have hnat : s5.regs.r8.toBitVec.toNat + 2 ^ 64 * s5.regs.r9.toBitVec.toNat +
          2 ^ 128 * s5.regs.r10.toBitVec.toNat + 2 ^ 192 * s5.regs.r11.toBitVec.toNat +
          2 ^ 256 * s5.regs.r12.toBitVec.toNat + 2 ^ 320 * s5.regs.r13.toBitVec.toNat +
          2 ^ 384 * s5.regs.r14.toBitVec.toNat = a.toNat * b0.toNat := by
        exact_mod_cast hsum
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]
      omega

theorem ord_mul_mont_nohw_core (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw.tail]
    (a b old : Limbs6) (lord lordc lordk ra : Int64)
    (P R_ord R_c R_k R_a R_b R_write : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
    (hlt : a.toNat * b.toNat < n * 2 ^ 384) :
    CallSpec AsmC.ord_mul_mont_nohw.tail ra
      (fun t =>
        t.df = false ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 48 t.regs.rsp.toBitVec ⋆ P)) ∧
        (∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord) ∧
        (∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c) ∧
        (∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R_b) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s =>
        ∃ res : Limbs6,
          res.CanonicalOrd ∧
          res.toFqMont = a.toFqMont * b.toFqMont ∧
          s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          s.df = false ∧
          SysV.SavedRegs t s ∧
          s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            Reserve 48 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) (L := L) :=
  ord_mul_mont_core_of (prog := AsmC.ord_mul_mont_nohw.tail) (bodyLbl := ".Lord_mulq_body")
    (epilogueLbl := ".Lord_mulq_epilogue") (bReg := .rcx) (row0Prog := row0NohwProg)
    (redProg := ordRedNohwProg) (accProg := ordMulAccNohwProg) rfl (by decide)
    a b old lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlt
    (fun {_} Ra' => row0Nohw_spec a b.l0 (Ra := Ra'))
    (fun {_ _ _ _ _ _ _ _ _} hn {_ _} => ordRedNohwProg_spec hn hlordc hlordk)
    (fun {_ _ _ _ _ _ _ _ _ _} hn bj Ra Rb s ⟨ht7, _, ha_mem, hb_mem⟩ =>
      ordMulAccNohw_spec hn a bj Ra Rb s ⟨ht7, ha_mem, hb_mem⟩)

theorem ecp_nistz384_ord_mul_mont_nohw_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a b old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st) "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_nohw") rfl (old := old)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_nohw_core L a b old lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, hb, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_a_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_nohw") rfl (old := a)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_nohw_core L a b a lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_b_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_nohw") rfl (old := b)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_nohw_core L a b b lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_nohw_alias_ab_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
      (fun t => a.CanonicalOrd ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_nohw") rfl (old := old)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_nohw_core L a a old lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, heq, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_ab_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
      (fun t => a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st) "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_nohw") rfl (old := a)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_nohw_core L a a a lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, h1, h2, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← h1]; ecancel, fun _ _ => by rw [← h2]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

end P384.OrdMulMontNohw
