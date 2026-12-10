import Kraken.SeparationTactics
import P384.MontSep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontSep

namespace P384.MontCommon

local macro "step_regs5 " e:ident v:ident c:ident st:ident hst:ident hv:ident : tactic =>
  `(tactic| (refine $e rfl ?_; intro $v $c $st $hst $hv; dsimp_regs))

private abbrev storeRetProg : Program := Asm.mul_by_2q.tail.drop 27

def store6RdiProg (r0 r1 r2 r3 r4 r5 : Reg64) : Program := ⸨prog|
  movq %❰.low r0 .W64❱, 0(%rdi)
  movq %❰.low r1 .W64❱, 8(%rdi)
  movq %❰.low r2 .W64❱, 16(%rdi)
  movq %❰.low r3 .W64❱, 24(%rdi)
  movq %❰.low r4 .W64❱, 32(%rdi)
  movq %❰.low r5 .W64❱, 40(%rdi)
⸩

theorem store6_rdi_spec {L : Kraken.Labels} {r0 r1 r2 r3 r4 r5 : Reg64}
    [WellFormedLayout (store6RdiProg r0 r1 r2 r3 r4 r5)]
    {old : Limbs6} {F : DataMem → Prop} :
    FragmentSpec (store6RdiProg r0 r1 r2 r3 r4 r5)
      (fun s => s.dmem =⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ F)
      (fun s s' =>
        ∃ m' : DataMem,
          s' = { s with dmem := m' } ∧
          m' =⋆ Limbs6At s.regs.rdi.toBitVec
            ⟨s.regs.get64 r0, s.regs.get64 r1, s.regs.get64 r2,
             s.regs.get64 r3, s.regs.get64 r4, s.regs.get64 r5⟩ ⋆ F) L := by
  refine FragmentSpec.of_addrOf_zero fun s hmem => ?_
  dsimp only [Limbs6At] at hmem
  apply step_mov_mr rfl (old := old.l0)
  · dsimp only [Reg64s.get64]; rw [norm_off0]; ecancel using hmem
  intro m0 hm0; dsimp only [Reg64s.get64] at hm0; rw [norm_off0] at hm0
  apply step_mov_mr rfl (old := old.l1)
  · dsimp only [Reg64s.get64]; rw [norm_off8]; ecancel using hm0
  intro m1 hm1; dsimp only [Reg64s.get64] at hm1; rw [norm_off8] at hm1
  apply step_mov_mr rfl (old := old.l2)
  · dsimp only [Reg64s.get64]; rw [norm_off16]; ecancel using hm1
  intro m2 hm2; dsimp only [Reg64s.get64] at hm2; rw [norm_off16] at hm2
  apply step_mov_mr rfl (old := old.l3)
  · dsimp only [Reg64s.get64]; rw [norm_off24]; ecancel using hm2
  intro m3 hm3; dsimp only [Reg64s.get64] at hm3; rw [norm_off24] at hm3
  apply step_mov_mr rfl (old := old.l4)
  · dsimp only [Reg64s.get64]; rw [norm_off32]; ecancel using hm3
  intro m4 hm4; dsimp only [Reg64s.get64] at hm4; rw [norm_off32] at hm4
  apply step_mov_mr rfl (old := old.l5)
  · dsimp only [Reg64s.get64]; rw [norm_off40]; ecancel using hm4
  intro m5 hm5; dsimp only [Reg64s.get64] at hm5; rw [norm_off40] at hm5
  exact Eventually.done _ ⟨rfl, m5, rfl, by dsimp only [Limbs6At]; ecancel using hm5⟩

private theorem store_reglimbs_and_ret_spec {L : Kraken.Labels} [WellFormedLayout storeRetProg]
    {ra : Int64} {old : Limbs6} {R : DataMem → Prop} :
    CallSpec storeRetProg ra
      (fun s => s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
      (fun s s' =>
        s'.regs = s.regs.set64 .rsp (s.regs.rsp.toBitVec + 8#64) ∧
        s'.df = s.df ∧
        s'.zmms = s.zmms ∧
        s'.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
          Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ R) (L := L) := by
  refine CallSpec.of_addrOf_zero fun s hmem => ?_
  kfrag (store6_rdi_spec (r0 := .r14) (r1 := .r15) (r2 := .r8) (r3 := .r9) (r4 := .r10) (r5 := .r11)
    (old := old) (F := RetCell ra s.regs.rsp.toBitVec ⋆ R)) (by ecancel using hmem)
  rintro _ ⟨m5, rfl, hm5⟩
  apply step_ret rfl (ra := ra)
  · dsimp only [RetCell, Word64At, RegLimbs, Reg64s.get64] at hm5 ⊢; ecancel using hm5
  exact ⟨rfl, rfl, rfl, rfl, by dsimp only [RegLimbs, Reg64s.get64] at hm5 ⊢; ecancel using hm5⟩

private theorem reduce_sub_poly_spec {L : Kraken.Labels} [WellFormedLayout AsmB.reducePolyProg]
    {sum old : Limbs6} {c1 : Bool} {lpoly ra : Int64} {R_poly R_write : DataMem → Prop}
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hlt : (sum.toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ)) :
    CallSpec AsmB.reducePolyProg ra
      (fun s =>
        RegLimbs s.regs = sum ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat ∧
        (s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write))
      (fun s s' =>
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = ((sum.toNat + if c1 then 2 ^ 384 else 0 : ℕ) : Fp) ∧
          RegLimbs s'.regs = res ∧
          s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
          s'.regs.rdi = s.regs.rdi ∧
          s'.regs.rbp = s.regs.rbp ∧
          s'.df = s.df ∧
          s'.zmms = s.zmms ∧
          s'.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
            Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
  refine CallSpec.of_addrOf_zero ?_
  rintro s ⟨rfl, hr12, hpoly, hwrite⟩
  step_regs step_mov_rr
  refine step_sub_r_rip rfl hlpoly (by rw [norm_off0]; exact limbs6_p0 hpoly) ?_
  intro t0 b0 st0 hst0 ht0; dsimp_regs
  step_regs step_mov_rr
  refine step_sbb_r_rip rfl hlpoly (by rw [norm_off8]; exact limbs6_p1 hpoly) ?_
  intro t1 b1 st1 hst1 ht1; dsimp_regs
  step_regs step_mov_rr
  refine step_sbb_r_rip rfl hlpoly (by rw [norm_off16]; exact limbs6_p2 hpoly) ?_
  intro t2 b2 st2 hst2 ht2; dsimp_regs
  step_regs step_mov_rr; step_regs5 step_sbb_ri t3 b3 st3 hst3 ht3
  step_regs step_mov_rr; step_regs5 step_sbb_ri t4 b4 st4 hst4 ht4
  step_regs step_mov_rr; step_regs5 step_sbb_ri t5 b5 st5 hst5 ht5
  refine step_sbb_bit_zero rfl (c1 := c1) (by dsimp only [Reg64s.get64]; exact hr12) ?_
  intro r12' st6 hst6; dsimp_regs
  repeat step_regs step_cmovc_rr
  let t : Limbs6 := ⟨t0, t1, t2, t3, t4, t5⟩
  let c2 : Bool := !c1 && b5
  let res : Limbs6 := if c2 then RegLimbs s.regs else t
  have hsub6 : (t.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = ((RegLimbs s.regs).toNat : ℤ) - (p : ℤ) := by
    rw [← Limbs6.Lpoly_toNat]
    apply sub6_telescope
    · simpa only [Reg64s.get64, Reg64s.set64, RegLimbs] using ht0
    · simpa only [Reg64s.get64, Reg64s.set64, RegLimbs, hst0] using ht1
    · simpa only [Reg64s.get64, Reg64s.set64, RegLimbs, hst1] using ht2
    · simpa only [Reg64s.get64, Reg64s.set64, RegLimbs, hst2, neg_int64_toBitVec, Limbs6.Lpoly] using ht3
    · simpa only [Reg64s.get64, Reg64s.set64, RegLimbs, hst3, neg_int64_toBitVec, Limbs6.Lpoly] using ht4
    · simpa only [Reg64s.get64, Reg64s.set64, RegLimbs, hst4, neg_int64_toBitVec, Limbs6.Lpoly] using ht5
  have hspec := cond_sub_p_int t.toNat_lt c1 c2 hlt (sub7_of_sub6 hsub6 hlt)
  have hres_nat : res.toNat = if c2 then (RegLimbs s.regs).toNat else t.toNat := by
    dsimp only [res]; split_ifs <;> rfl
  have hcf' : st6.cf = c2 := by simpa only [hst5] using hst6
  have hreg_eq :
      RegLimbs { s.regs with
        rax := UInt64.ofBitVec s.regs.r14.toBitVec,
        rcx := UInt64.ofBitVec s.regs.r15.toBitVec,
        rdx := UInt64.ofBitVec s.regs.r8.toBitVec,
        rbx := UInt64.ofBitVec s.regs.r9.toBitVec,
        rsi := UInt64.ofBitVec s.regs.r10.toBitVec,
        r13 := UInt64.ofBitVec s.regs.r11.toBitVec,
        r12 := UInt64.ofBitVec r12',
        r14 := UInt64.ofBitVec (if st6.cf = true then s.regs.r14.toBitVec else t0),
        r15 := UInt64.ofBitVec (if st6.cf = true then s.regs.r15.toBitVec else t1),
        r8  := UInt64.ofBitVec (if st6.cf = true then s.regs.r8.toBitVec else t2),
        r9  := UInt64.ofBitVec (if st6.cf = true then s.regs.r9.toBitVec else t3),
        r10 := UInt64.ofBitVec (if st6.cf = true then s.regs.r10.toBitVec else t4),
        r11 := UInt64.ofBitVec (if st6.cf = true then s.regs.r11.toBitVec else t5) } = res := by
    dsimp only [RegLimbs, res, t]; simp only [hcf']; cases c2 <;> rfl
  kret (store_reglimbs_and_ret_spec (ra := ra) (old := old) (R := R_write)) hwrite
  rintro s' ⟨hregs, hdf', hzmms', hm⟩
  refine ⟨rfl, res, ?_, ?_, ?_, ?_, ?_, ?_, hdf', hzmms', ?_⟩
  · unfold Limbs6.Canonical; rw [hres_nat]; exact hspec.1
  · unfold Limbs6.toFp; rw [hres_nat]; exact hspec.2
  · rw [hregs]; simpa only [RegLimbs, Reg64s.set64] using hreg_eq
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · simpa only [hreg_eq] using hm

private theorem borrow_prop3 {u : Limbs6} {u3' u4' u5' : BitVec 64} {b_in b3' b4' b5' : Bool}
    (hu3' : (u3'.toNat : ℤ) - (if b3' then (2 ^ 64 : ℤ) else 0) =
      (u.l3.toNat : ℤ) - 0 - (if b_in then (1 : ℤ) else 0))
    (hu4' : (u4'.toNat : ℤ) - (if b4' then (2 ^ 64 : ℤ) else 0) =
      (u.l4.toNat : ℤ) - 0 - (if b3' then (1 : ℤ) else 0))
    (hu5' : (u5'.toNat : ℤ) - (if b5' then (2 ^ 64 : ℤ) else 0) =
      (u.l5.toNat : ℤ) - 0 - (if b4' then (1 : ℤ) else 0)) :
    ((Limbs6.mk u.l0 u.l1 u.l2 u3' u4' u5').toNat : ℤ) - (if b5' then (2 ^ 384 : ℤ) else 0) =
      (u.toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0) := by
  rw [ite_pow64 b3'] at hu3'
  rw [ite_pow64 b4'] at hu4'
  rw [ite_pow64 b5'] at hu5'
  have hbi : (if b_in then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if b_in then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero]
  have hb5 : (if b5' then (2 ^ 384 : ℤ) else 0) = 2 ^ 384 * (if b5' then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero]
  rw [hbi, hb5]
  dsimp only [Limbs6.toNat]; push_cast
  linear_combination 2 ^ 192 * hu3' + 2 ^ 256 * hu4' + 2 ^ 320 * hu5'

theorem mul_mont_epilogue_spec {L : Kraken.Labels} [WellFormedLayout AsmB.mulMontEpilogue]
    {T : ℕ} {u m old : Limbs6} {b_in : Bool}
    {lpoly ra : Int64} {R_poly R_m R_write : DataMem → Prop}
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hT : T < p * 2 ^ 384)
    (hmont : (T : ℤ) + (m.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((m.toNat : ℤ) + (u.toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0))) :
    CallSpec AsmB.mulMontEpilogue ra
      (fun s =>
        RegLimbs s.regs = u ∧
        s.status.cf = b_in ∧
        (s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + 8#64) m ⋆ R_m) ∧
        (s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write))
      (fun s s' =>
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = (T : Fp) * (R_inv_p : Fp) ∧
          RegLimbs s'.regs = res ∧
          s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
          s'.regs.rdi = s.regs.rdi ∧
          s'.regs.rbp = s.regs.rbp ∧
          s'.df = s.df ∧
          s'.zmms = s.zmms ∧
          s'.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
            Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
  refine CallSpec.of_addrOf_zero ?_
  rintro s ⟨hreg, hcf, hpoly, hm_mem, hwrite⟩
  have hu0 : s.regs.r14.toBitVec = u.l0 := by rw [← hreg]; rfl
  have hu1 : s.regs.r15.toBitVec = u.l1 := by rw [← hreg]; rfl
  have hu2 : s.regs.r8.toBitVec  = u.l2 := by rw [← hreg]; rfl
  have hu3 : s.regs.r9.toBitVec  = u.l3 := by rw [← hreg]; rfl
  have hu4 : s.regs.r10.toBitVec = u.l4 := by rw [← hreg]; rfl
  have hu5 : s.regs.r11.toBitVec = u.l5 := by rw [← hreg]; rfl
  have hsp16 : s.regs.rsp.toBitVec + 16#64 = s.regs.rsp.toBitVec + 8#64 + 8#64 := by bv_omega
  have hsp24 : s.regs.rsp.toBitVec + 24#64 = s.regs.rsp.toBitVec + 8#64 + 16#64 := by bv_omega
  have hsp32 : s.regs.rsp.toBitVec + 32#64 = s.regs.rsp.toBitVec + 8#64 + 24#64 := by bv_omega
  have hsp40 : s.regs.rsp.toBitVec + 40#64 = s.regs.rsp.toBitVec + 8#64 + 32#64 := by bv_omega
  have hsp48 : s.regs.rsp.toBitVec + 48#64 = s.regs.rsp.toBitVec + 8#64 + 40#64 := by bv_omega
  step_regs5 step_sbb_ri u3' b3' st0 hst0 hu3'
  step_regs5 step_sbb_ri u4' b4' st1 hst1 hu4'
  step_regs5 step_sbb_ri u5' b5' st2 hst2 hu5'
  refine step_sbb_self rfl ?_; intro st3; dsimp_regs
  refine step_add_rm_add rfl (by dsimp only [Reg64s.get64]; rw [norm_add8_0]; exact limbs6_p0 hm_mem) ?_
  intro s0 c0 st4 hst4 hs0; dsimp_regs
  refine step_adc_rm_add rfl (by dsimp only [Reg64s.get64]; rw [norm_add8_8, hsp16]; exact limbs6_p1 hm_mem) ?_
  intro s1 c1_ st5 hst5 hs1; dsimp_regs
  refine step_adc_rm_add rfl (by dsimp only [Reg64s.get64]; rw [norm_add8_16, hsp24]; exact limbs6_p2 hm_mem) ?_
  intro s2 c2 st6 hst6 hs2; dsimp_regs
  refine step_adc_rm_add rfl (by dsimp only [Reg64s.get64]; rw [norm_add8_24, hsp32]; exact limbs6_p3 hm_mem) ?_
  intro s3 c3 st7 hst7 hs3; dsimp_regs
  refine step_adc_rm_add rfl (by dsimp only [Reg64s.get64]; rw [norm_add8_32, hsp40]; exact limbs6_p4 hm_mem) ?_
  intro s4 c4 st8 hst8 hs4; dsimp_regs
  refine step_adc_rm_add rfl (by dsimp only [Reg64s.get64]; rw [norm_add8_40, hsp48]; exact limbs6_p5 hm_mem) ?_
  intro s5 c5 st9 hst9 hs5; dsimp_regs
  refine step_adc_ri0_bv rfl ?_; intro st10; dsimp_regs
  let acc : Limbs6 := ⟨u.l0, u.l1, u.l2, u3', u4', u5'⟩
  let sum : Limbs6 := ⟨s0, s1, s2, s3, s4, s5⟩
  have hprop : (acc.toNat : ℤ) - (if b5' then (2 ^ 384 : ℤ) else 0) =
      (u.toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0) :=
    borrow_prop3
      (by simpa only [Reg64s.get64, hu3, hcf, zero_int64_toBitVec, BitVec.toNat_ofNat,
            Nat.zero_mod, Nat.cast_zero] using hu3')
      (by simpa only [Reg64s.get64, hu4, hst0, zero_int64_toBitVec, BitVec.toNat_ofNat,
            Nat.zero_mod, Nat.cast_zero] using hu4')
      (by simpa only [Reg64s.get64, hu5, hst1, zero_int64_toBitVec, BitVec.toNat_ofNat,
            Nat.zero_mod, Nat.cast_zero] using hu5')
  have hmont' : (T : ℤ) + (m.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((m.toNat : ℤ) + (acc.toNat : ℤ) - (if b5' then (2 ^ 384 : ℤ) else 0)) := by
    linear_combination hmont - 2 ^ 384 * hprop
  have hadd : (sum.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (acc.toNat : ℤ) + (m.toNat : ℤ) := by
    apply add6_telescope
    · simpa only [Reg64s.get64, hu0] using hs0
    · simpa only [Reg64s.get64, hu1, hst4] using hs1
    · simpa only [Reg64s.get64, hu2, hst5] using hs2
    · simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec, hst6] using hs3
    · simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec, hst7] using hs4
    · simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec, hst8] using hs5
  have hacc := mont_final_accounting hT m.toNat_lt sum.toNat_lt b5' c5 hmont' hadd
  kret (reduce_sub_poly_spec (sum := sum) (old := old) (c1 := c5 && !b5') (lpoly := lpoly) (ra := ra)
    (R_poly := R_poly) (R_write := R_write) hlpoly hacc.2.1)
    ⟨rfl, by simp only [hst2, hst9]; exact hacc.1, hpoly, hwrite⟩
  rintro s' ⟨res, hcan, hfp, hrl', hrsp', hrdi', hrbp', hdf', hzmms', hm⟩
  exact ⟨rfl, res, hcan, hfp.trans hacc.2.2, hrl', hrsp', hrdi', hrbp', hdf', hzmms', hm⟩

theorem sqr_mont_epilogue_spec {L : Kraken.Labels} [WellFormedLayout AsmB.sqrMontEpilogue]
    {T : ℕ} {u m old : Limbs6} {b_in : Bool}
    {lpoly ra : Int64} {R_poly R_u4 R_u5 R_write : DataMem → Prop}
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hT : T < p * 2 ^ 384)
    (hmont : (T : ℤ) + (m.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((m.toNat : ℤ) + (u.toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0))) :
    CallSpec AsmB.sqrMontEpilogue ra
      (fun s =>
        RegLimbs s.regs = m ∧
        s.regs.r12.toBitVec = u.l0 ∧
        s.regs.r13.toBitVec = u.l1 ∧
        s.regs.rsi.toBitVec = u.l2 ∧
        s.regs.rax.toBitVec = u.l3 ∧
        s.status.cf = b_in ∧
        (s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + 88#64) u.l4 ⋆ R_u4) ∧
        (s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + 96#64) u.l5 ⋆ R_u5) ∧
        (s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write))
      (fun s s' =>
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = (T : Fp) * (R_inv_p : Fp) ∧
          RegLimbs s'.regs = res ∧
          s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
          s'.regs.rdi = s.regs.rdi ∧
          s'.regs.rbp = s.regs.rbp ∧
          s'.df = s.df ∧
          s'.zmms = s.zmms ∧
          s'.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
            Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
  refine CallSpec.of_addrOf_zero ?_
  rintro s ⟨rfl, hu0, hu1, hu2, hu3, hcf, hpoly, hu4_mem, hu5_mem, hwrite⟩
  step_regs5 step_sbb_ri u3' b3' st0 hst0 hu3'
  refine step_mov_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off88]; exact hu4_mem) ?_; dsimp_regs
  step_regs5 step_sbb_ri u4' b4' st1 hst1 hu4'
  refine step_mov_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off96]; exact hu5_mem) ?_; dsimp_regs
  step_regs5 step_sbb_ri u5' b5' st2 hst2 hu5'
  refine step_sbb_self rfl ?_; intro st3; dsimp_regs
  step_regs5 step_add_rr s0 c0 st4 hst4 hs0
  step_regs5 step_adc_rr s1 c1_ st5 hst5 hs1
  step_regs5 step_adc_rr s2 c2 st6 hst6 hs2
  step_regs5 step_adc_rr s3 c3 st7 hst7 hs3
  step_regs5 step_adc_rr s4 c4 st8 hst8 hs4
  step_regs5 step_adc_rr s5 c5 st9 hst9 hs5
  refine step_adc_ri0_bv rfl ?_; intro st10; dsimp_regs
  step_regs step_mov_rr
  let acc : Limbs6 := ⟨u.l0, u.l1, u.l2, u3', u4', u5'⟩
  let sum : Limbs6 := ⟨s0, s1, s2, s3, s4, s5⟩
  have hprop : (acc.toNat : ℤ) - (if b5' then (2 ^ 384 : ℤ) else 0) =
      (u.toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0) :=
    borrow_prop3
      (by simpa only [Reg64s.get64, hu3, hcf, zero_int64_toBitVec, BitVec.toNat_ofNat,
            Nat.zero_mod, Nat.cast_zero] using hu3')
      (by simpa only [Reg64s.get64, hst0, zero_int64_toBitVec, BitVec.toNat_ofNat,
            Nat.zero_mod, Nat.cast_zero] using hu4')
      (by simpa only [Reg64s.get64, hst1, zero_int64_toBitVec, BitVec.toNat_ofNat,
            Nat.zero_mod, Nat.cast_zero] using hu5')
  have hmont' : (T : ℤ) + ((RegLimbs s.regs).toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * (((RegLimbs s.regs).toNat : ℤ) + (acc.toNat : ℤ) - (if b5' then (2 ^ 384 : ℤ) else 0)) := by
    linear_combination hmont - 2 ^ 384 * hprop
  have hadd : (sum.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (acc.toNat : ℤ) + ((RegLimbs s.regs).toNat : ℤ) := by
    apply add6_telescope
    · simpa only [Reg64s.get64, RegLimbs, hu0] using hs0
    · simpa only [Reg64s.get64, RegLimbs, hu1, hst4] using hs1
    · simpa only [Reg64s.get64, RegLimbs, hu2, hst5] using hs2
    · simpa only [Reg64s.get64, RegLimbs, UInt64.toBitVec_ofBitVec, hst6] using hs3
    · simpa only [Reg64s.get64, RegLimbs, UInt64.toBitVec_ofBitVec, hst7] using hs4
    · simpa only [Reg64s.get64, RegLimbs, UInt64.toBitVec_ofBitVec, hst8] using hs5
  have hacc := mont_final_accounting hT (RegLimbs s.regs).toNat_lt sum.toNat_lt b5' c5 hmont' hadd
  kret (reduce_sub_poly_spec (sum := sum) (old := old) (c1 := c5 && !b5') (lpoly := lpoly) (ra := ra)
    (R_poly := R_poly) (R_write := R_write) hlpoly hacc.2.1)
    ⟨rfl, by simp only [hst2, hst9]; exact hacc.1, hpoly, hwrite⟩
  rintro s' ⟨res, hcan, hfp, hrl', hrsp', hrdi', hrbp', hdf', hzmms', hm⟩
  exact ⟨rfl, res, hcan, hfp.trans hacc.2.2, hrl', hrsp', hrdi', hrbp', hdf', hzmms', hm⟩

end P384.MontCommon
