import P384.MontEpilogue
import P384.MontSysV
import P384.OrdSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.MontSep
open P384.OrdSpec

namespace P384.OrdEpilogue

def load6RsiProg : Program := ⸨prog|
  movq (%rsi), %r14
  movq 8(%rsi), %r15
  movq 16(%rsi), %r8
  movq 24(%rsi), %r9
  movq 32(%rsi), %r10
  movq 40(%rsi), %r11
⸩

theorem load6_rsi_spec {L : Kraken.Labels} [WellFormedLayout load6RsiProg]
    {a : Limbs6} {R : DataMem → Prop} :
    FragmentSpec load6RsiProg
      (fun s => s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R)
      (fun s s' =>
        ∃ regs' : Reg64s,
          s' = { s with regs := regs' } ∧
          RegLimbs regs' = a ∧
          regs'.rsp = s.regs.rsp ∧
          regs'.rdi = s.regs.rdi ∧
          regs'.rdx = s.regs.rdx) L :=
  FragmentSpec.of_addrOf_zero fun s ha => by
  step_ld_rm a.l0 (rw [norm_off0]; exact limbs6_p0 ha)
  step_ld_rm a.l1 (rw [norm_off8]; exact limbs6_p1 ha)
  step_ld_rm a.l2 (rw [norm_off16]; exact limbs6_p2 ha)
  step_ld_rm a.l3 (rw [norm_off24]; exact limbs6_p3 ha)
  step_ld_rm a.l4 (rw [norm_off32]; exact limbs6_p4 ha)
  step_ld_rm a.l5 (rw [norm_off40]; exact limbs6_p5 ha)
  exact Eventually.done _ ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩

def ordLoadLo6Prog : Program := ⸨prog|
  movq (%rsp), %r8
  movq 8(%rsp), %r9
  movq 16(%rsp), %r10
  movq 24(%rsp), %r11
  movq 32(%rsp), %r12
  movq 40(%rsp), %r13
  xorq %r14, %r14
  xorq %r15, %r15
⸩

theorem ord_load_lo6_spec {L : Kraken.Labels} [WellFormedLayout ordLoadLo6Prog]
    {lo : Limbs6} {R : DataMem → Prop} :
    FragmentSpec ordLoadLo6Prog
      (fun s => s.dmem =⋆ Limbs6At s.regs.rsp.toBitVec lo ⋆ R)
      (fun s s' =>
        ∃ st' : StatusFlags,
          s' = { s with
            regs := { s.regs with
              r8  := UInt64.ofBitVec lo.l0,
              r9  := UInt64.ofBitVec lo.l1,
              r10 := UInt64.ofBitVec lo.l2,
              r11 := UInt64.ofBitVec lo.l3,
              r12 := UInt64.ofBitVec lo.l4,
              r13 := UInt64.ofBitVec lo.l5,
              r14 := UInt64.ofBitVec 0#64,
              r15 := UInt64.ofBitVec 0#64 },
            status := st' }) L := by
  refine FragmentSpec.of_addrOf_zero fun s hlo => ?_
  step_ld_rm lo.l0 (rw [norm_off0]; exact limbs6_p0 hlo)
  step_ld_rm lo.l1 (rw [norm_off8]; exact limbs6_p1 hlo)
  step_ld_rm lo.l2 (rw [norm_off16]; exact limbs6_p2 hlo)
  step_ld_rm lo.l3 (rw [norm_off24]; exact limbs6_p3 hlo)
  step_ld_rm lo.l4 (rw [norm_off32]; exact limbs6_p4 hlo)
  step_ld_rm lo.l5 (rw [norm_off40]; exact limbs6_p5 hlo)
  refine step_xor_self rfl ?_; intro _ _; dsimp_regs
  refine step_xor_self rfl ?_; intro st' _; dsimp_regs
  exact Eventually.done _ ⟨rfl, st', rfl⟩

def ordAddHi6Prog : Program := ⸨prog|
  addq 48(%rsp), %r14
  adcq 56(%rsp), %r15
  adcq 64(%rsp), %r8
  adcq 72(%rsp), %r9
  adcq 80(%rsp), %r10
  adcq 88(%rsp), %r11
  adcq $0, %r12
⸩

theorem ord_add_hi6_spec {L : Kraken.Labels} [WellFormedLayout ordAddHi6Prog]
    {acc hi : Limbs6} {R : DataMem → Prop} :
    FragmentSpec ordAddHi6Prog
      (fun s =>
        RegLimbs s.regs = acc ∧
        s.regs.r12.toBitVec = 0#64 ∧
        s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + 48#64) hi ⋆ R)
      (fun s s' =>
        ∃ (sum : Limbs6) (u6 : BitVec 64) (st' : StatusFlags),
          (sum.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) = (acc.toNat : ℤ) + (hi.toNat : ℤ) ∧
          s' = { s with
            regs := { s.regs with
              r14 := UInt64.ofBitVec sum.l0,
              r15 := UInt64.ofBitVec sum.l1,
              r8  := UInt64.ofBitVec sum.l2,
              r9  := UInt64.ofBitVec sum.l3,
              r10 := UInt64.ofBitVec sum.l4,
              r11 := UInt64.ofBitVec sum.l5,
              r12 := UInt64.ofBitVec u6 },
            status := st' }) L := by
  refine FragmentSpec.of_addrOf_zero fun s ⟨hreg, hr12, hhi⟩ => ?_
  subst hreg
  refine step_add_rm rfl (val := hi.l0) (by dsimp only [Reg64s.get64]; rw [norm_off48]; exact limbs6_p0 hhi) ?_
  intro s0 c0 st0 hst0 hs0; dsimp_regs
  refine step_adc_rm rfl (val := hi.l1)
    (by dsimp only [Reg64s.get64]; rw [norm_off56, show s.regs.rsp.toBitVec + 56#64 = s.regs.rsp.toBitVec + 48#64 + 8#64 by bv_omega]; exact limbs6_p1 hhi) ?_
  intro s1 c1 st1 hst1 hs1; dsimp_regs
  refine step_adc_rm rfl (val := hi.l2)
    (by dsimp only [Reg64s.get64]; rw [norm_off64, show s.regs.rsp.toBitVec + 64#64 = s.regs.rsp.toBitVec + 48#64 + 16#64 by bv_omega]; exact limbs6_p2 hhi) ?_
  intro s2 c2 st2 hst2 hs2; dsimp_regs
  refine step_adc_rm rfl (val := hi.l3)
    (by dsimp only [Reg64s.get64]; rw [norm_off72, show s.regs.rsp.toBitVec + 72#64 = s.regs.rsp.toBitVec + 48#64 + 24#64 by bv_omega]; exact limbs6_p3 hhi) ?_
  intro s3 c3 st3 hst3 hs3; dsimp_regs
  refine step_adc_rm rfl (val := hi.l4)
    (by dsimp only [Reg64s.get64]; rw [norm_off80, show s.regs.rsp.toBitVec + 80#64 = s.regs.rsp.toBitVec + 48#64 + 32#64 by bv_omega]; exact limbs6_p4 hhi) ?_
  intro s4 c4 st4 hst4 hs4; dsimp_regs
  refine step_adc_rm rfl (val := hi.l5)
    (by dsimp only [Reg64s.get64]; rw [norm_off88, show s.regs.rsp.toBitVec + 88#64 = s.regs.rsp.toBitVec + 48#64 + 40#64 by bv_omega]; exact limbs6_p5 hhi) ?_
  intro s5 c5 st5 hst5 hs5; dsimp_regs
  refine step_adc_r_zero_of_zero rfl (by simpa only [Reg64s.get64] using hr12) ?_
  intro st6; dsimp_regs
  let sum : Limbs6 := ⟨s0, s1, s2, s3, s4, s5⟩
  have hadd : (sum.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) =
      ((RegLimbs s.regs).toNat : ℤ) + (hi.toNat : ℤ) :=
    add6_telescope hs0 (by simpa only [Reg64s.get64, RegLimbs, hst0, sum] using hs1)
      (by simpa only [Reg64s.get64, RegLimbs, hst1, sum] using hs2)
      (by simpa only [Reg64s.get64, RegLimbs, hst2, sum] using hs3)
      (by simpa only [Reg64s.get64, RegLimbs, hst3, sum] using hs4)
      (by simpa only [Reg64s.get64, RegLimbs, hst4, sum] using hs5)
  have hu6_eq : 2 ^ 384 * ((BitVec.ofNat 64 st5.cf.toNat).toNat : ℤ) =
      if c5 then (2 ^ 384 : ℤ) else 0 := by
    rw [hst5]; cases c5 <;> simp
  exact Eventually.done _ ⟨rfl, sum, BitVec.ofNat 64 st5.cf.toNat, st6, by rw [hu6_eq]; exact hadd, rfl⟩

def ordReduceProg : Program := ⸨prog|
  movq %r14, %rax
  subq .Lord+0(%rip), %r14
  movq %r15, %rcx
  sbbq .Lord+8(%rip), %r15
  movq %r8, %rdx
  sbbq .Lord+16(%rip), %r8
  movq %r9, %rbx
  sbbq $-1, %r9
  movq %r10, %rsi
  sbbq $-1, %r10
  movq %r11, %r13
  sbbq $-1, %r11
  sbbq $0, %r12
  cmovcq %rax, %r14
  cmovcq %rcx, %r15
  cmovcq %rdx, %r8
  cmovcq %rbx, %r9
  cmovcq %rsi, %r10
  cmovcq %r13, %r11
⸩

theorem ord_reduce_spec {L : Kraken.Labels} [WellFormedLayout ordReduceProg]
    {u : Limbs6} {u6 : BitVec 64} {lord : Int64} {R_ord : DataMem → Prop}
    (hlord : L.label? ".Lord" = some lord)
    (hlt : u.toNat + 2 ^ 384 * u6.toNat < 2 * n) :
    FragmentSpec ordReduceProg
      (fun s =>
        RegLimbs s.regs = u ∧
        s.regs.r12.toBitVec = u6 ∧
        s.dmem =⋆ LordAt lord.toBitVec ⋆ R_ord)
      (fun s s' =>
        ∃ (res : Limbs6) (borrow : Bool),
          res.CanonicalOrd ∧
          (res.toNat : ℤ) = (u.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) -
            (if borrow then 0 else (n : ℤ)) ∧
          RegLimbs s'.regs = res ∧
          s'.regs.rdi = s.regs.rdi ∧
          s'.regs.rbp = s.regs.rbp ∧
          s'.regs.rsp = s.regs.rsp ∧
          s'.df = s.df ∧
          s'.zmms = s.zmms ∧
          s'.dmem = s.dmem) L := by
  refine FragmentSpec.of_addrOf_zero fun s ⟨hreg, hr12, hord⟩ => ?_
  subst hreg
  refine step_mov_rr rfl ?_; dsimp_regs
  refine step_sub_r_rip rfl hlord (by rw [norm_off0]; exact limbs6_p0 hord) ?_
  intro d0 b0 st0 hst0 hd0; dsimp_regs
  refine step_mov_rr rfl ?_; dsimp_regs
  refine step_sbb_r_rip rfl hlord (by rw [norm_off8]; exact limbs6_p1 hord) ?_
  intro d1 b1 st1 hst1 hd1; dsimp_regs
  refine step_mov_rr rfl ?_; dsimp_regs
  refine step_sbb_r_rip rfl hlord (by rw [norm_off16]; exact limbs6_p2 hord) ?_
  intro d2 b2 st2 hst2 hd2; dsimp_regs
  refine step_mov_rr rfl ?_; dsimp_regs
  refine step_sbb_ri rfl ?_; intro d3 b3 st3 hst3 hd3; dsimp_regs
  refine step_mov_rr rfl ?_; dsimp_regs
  refine step_sbb_ri rfl ?_; intro d4 b4 st4 hst4 hd4; dsimp_regs
  refine step_mov_rr rfl ?_; dsimp_regs
  refine step_sbb_ri rfl ?_; intro d5 b5 st5 hst5 hd5; dsimp_regs
  refine step_sbb_ri rfl ?_; intro d6 b6 st6 hst6 hd6; dsimp_regs
  repeat (refine step_cmovc_rr rfl ?_; dsimp_regs)
  let d : Limbs6 := ⟨d0, d1, d2, d3, d4, d5⟩
  simp only [Reg64s.get64, hst0, hst1, hst2, hst3, hst4, hst5, hr12,
    neg_int64_toBitVec, zero_int64_toBitVec, BitVec.toNat_zero,
    Nat.cast_zero, sub_zero, ite_pow64] at hd0 hd1 hd2 hd3 hd4 hd5 hd6
  have hsub7 : (d.toNat : ℤ) + 2 ^ 384 * (d6.toNat : ℤ) - (if b6 then (2 ^ 448 : ℤ) else 0) =
      ((RegLimbs s.regs).toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) - (n : ℤ) := by
    rw [ite_pow448_ord b6]
    dsimp only [Limbs6.toNat, RegLimbs, d]; push_cast
    rw [← Lord_limbs_int]
    linear_combination
      hd0 + 2 ^ 64 * hd1 + 2 ^ 128 * hd2 + 2 ^ 192 * hd3 +
      2 ^ 256 * hd4 + 2 ^ 320 * hd5 + 2 ^ 384 * hd6
  have ⟨hcan, hnat⟩ := ord_cond_sub_n hlt hsub7
  refine Eventually.done _ ⟨rfl, if b6 then RegLimbs s.regs else d, b6, hcan, hnat, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [RegLimbs, d]
  simp only [hst6]
  cases b6 <;> rfl

abbrev ordStore6RdiProg : Program := MontCommon.store6RdiProg .r14 .r15 .r8 .r9 .r10 .r11

theorem ord_store6_rdi_spec {L : Kraken.Labels} [WellFormedLayout ordStore6RdiProg]
    {old : Limbs6} {F : DataMem → Prop} :
    FragmentSpec ordStore6RdiProg
      (fun s => s.dmem =⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ F)
      (fun s s' =>
        ∃ m' : DataMem,
          s' = { s with dmem := m' } ∧
          m' =⋆ Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ F) L :=
  MontCommon.store6_rdi_spec (r0 := .r14) (r1 := .r15) (r2 := .r8) (r3 := .r9) (r4 := .r10) (r5 := .r11)

def restore6RspAndRetProg (epilogueLabel : Label) : Program := ⸨prog|
  movq (%rsp), %r15
  movq 8(%rsp), %r14
  movq 16(%rsp), %r13
  movq 24(%rsp), %r12
  movq 32(%rsp), %rbx
  movq 40(%rsp), %rbp
  leaq 48(%rsp), %rsp
❰epilogueLabel❱:
  ret
⸩

theorem restore6_rsp_and_ret_spec {L : Kraken.Labels} {lbl : Label}
    [WellFormedLayout (restore6RspAndRetProg lbl)]
    {t0 : MachineData} {ra : Int64} {R : DataMem → Prop} :
    CallSpec (restore6RspAndRetProg lbl) ra
      (fun s =>
        s.regs.rsp.toBitVec = t0.regs.rsp.toBitVec - 48#64 ∧
        s.df = false ∧
        s.dmem =⋆ RetCell ra t0.regs.rsp.toBitVec ⋆
          Saved6At t0.regs.rsp.toBitVec
            t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
            t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆ R)
      (fun _ s' =>
        s'.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8#64 ∧
        s'.df = false ∧
        SysV.SavedRegs t0 s' ∧
        s'.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆
          Owned 48 (t0.regs.rsp.toBitVec - 48#64) ⋆ R) (L := L) := by
  refine CallSpec.of_addrOf_zero fun s ⟨hrsp, hdf, hmem⟩ => ?_
  let sp := t0.regs.rsp.toBitVec
  have h48 : sp - 48#64 + (48 : Int64).toBitVec = sp := by rw [norm_off48]; bv_omega
  have hf : s.dmem =⋆ RetCell ra sp ⋆
      (Word64At (sp - 48#64) t0.regs.r15.toBitVec ⋆
       Word64At (sp - 40#64) t0.regs.r14.toBitVec ⋆
       Word64At (sp - 32#64) t0.regs.r13.toBitVec ⋆
       Word64At (sp - 24#64) t0.regs.r12.toBitVec ⋆
       Word64At (sp - 16#64) t0.regs.rbx.toBitVec ⋆
       Word64At (sp - 8#64)  t0.regs.rbp.toBitVec) ⋆ R := hmem
  step_ld_rm t0.regs.r15.toBitVec (rw [hrsp, norm_off0]; ecancel using hf)
  step_ld_rm t0.regs.r14.toBitVec (rw [hrsp, norm_off8, show sp - 48#64 + 8#64 = sp - 40#64 by bv_omega]; ecancel using hf)
  step_ld_rm t0.regs.r13.toBitVec (rw [hrsp, norm_off16, show sp - 48#64 + 16#64 = sp - 32#64 by bv_omega]; ecancel using hf)
  step_ld_rm t0.regs.r12.toBitVec (rw [hrsp, norm_off24, show sp - 48#64 + 24#64 = sp - 24#64 by bv_omega]; ecancel using hf)
  step_ld_rm t0.regs.rbx.toBitVec (rw [hrsp, norm_off32, show sp - 48#64 + 32#64 = sp - 16#64 by bv_omega]; ecancel using hf)
  step_ld_rm t0.regs.rbp.toBitVec (rw [hrsp, norm_off40, show sp - 48#64 + 40#64 = sp - 8#64 by bv_omega]; ecancel using hf)
  refine step_lea_disp rfl ?_; dsimp_regs
  refine step_label rfl ?_
  refine step_ret rfl (ra := ra)
    (by dsimp only [Reg64s.get64]; rw [hrsp, h48]; dsimp only [RetCell, Word64At, sp] at hmem ⊢; ecancel using hmem) ?_
  refine ⟨rfl, ?_, hdf, ?_, ?_⟩
  · simp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hrsp]
    exact congrArg (· + 8#64) h48
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Reg64s.set64, UInt64.ofBitVec_toBitVec]
  · have hret := retcell_to_owned (ra := ra) (a := sp) (by dsimp only [sp] at hmem ⊢; ecancel using hmem)
    have h48' := saved6_to_owned48 (by ecancel using hret)
    dsimp only [sp] at h48' ⊢; ecancel using h48'

end P384.OrdEpilogue
