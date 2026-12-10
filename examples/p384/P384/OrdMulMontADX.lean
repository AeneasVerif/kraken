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

namespace P384.OrdMulMontADX

private def row0AdxProg : Program := ⸨prog|
  mulxq 0(%rsi), %r8, %r9
  mulxq 8(%rsi), %rax, %r10
  addq %rax, %r9
  mulxq 16(%rsi), %rax, %r11
  adcq %rax, %r10
  mulxq 24(%rsi), %rax, %r12
  adcq %rax, %r11
  mulxq 32(%rsi), %rax, %r13
  adcq %rax, %r12
  mulxq 40(%rsi), %rax, %r14
  adcq %rax, %r13
  adcq $0, %r14
  xorq %r15, %r15
⸩

private theorem row0Adx_spec {L : Labels} [WellFormedLayout row0AdxProg]
    (a : Limbs6) (b0 : BitVec 64) {Ra : DataMem → Prop} :
    FragmentSpec row0AdxProg
      (fun s => s.regs.get64 .rdx = b0 ∧ s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra)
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
  FragmentSpec.of_addrOf_zero fun s ⟨hrdx, ha_mem⟩ => by
    dsimp only [Reg64s.get64] at hrdx
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha_mem) ?_
    intro p0l p0h hm0; dsimp_regs at hm0 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha_mem) ?_
    intro p1l p1h hm1; dsimp_regs at hm1 ⊢
    refine step_add_rr rfl ?_
    intro y1 c1 st1 hst1 hy1; dsimp_regs at hy1 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off16]; exact limbs6_p2 ha_mem) ?_
    intro p2l p2h hm2; dsimp_regs at hm2 ⊢
    refine step_adc_rr rfl ?_
    intro y2 c2 st2 hst2 hy2; dsimp_regs at hy2 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off24]; exact limbs6_p3 ha_mem) ?_
    intro p3l p3h hm3; dsimp_regs at hm3 ⊢
    refine step_adc_rr rfl ?_
    intro y3 c3 st3 hst3 hy3; dsimp_regs at hy3 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off32]; exact limbs6_p4 ha_mem) ?_
    intro p4l p4h hm4; dsimp_regs at hm4 ⊢
    refine step_adc_rr rfl ?_
    intro y4 c4 st4 hst4 hy4; dsimp_regs at hy4 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off40]; exact limbs6_p5 ha_mem) ?_
    intro p5l p5h hm5; dsimp_regs at hm5 ⊢
    refine step_adc_rr rfl ?_
    intro y5 c5 st5 hst5 hy5; dsimp_regs at hy5 ⊢
    refine step_adc_ri0 rfl ?_
    intro y6 c6 st6 hst6 hy6; dsimp_regs at hy6 ⊢
    refine step_xor_self rfl ?_
    intro st7 _; dsimp_regs
    simp only [hrdx, hst1, hst2, hst3, hst4, hst5, ite_pow64] at hm0 hm1 hm2 hm3 hm4 hm5 hy1 hy2 hy3 hy4 hy5 hy6
    let outNat : ℕ :=
      p0l.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
      2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat
    have htele : (outNat : ℤ) + (if c6 then ((2 ^ 448 : ℕ) : ℤ) else 0) =
        ((a.toNat * b0.toNat : ℕ) : ℤ) := by
      rw [show (if c6 then ((2 ^ 448 : ℕ) : ℤ) else 0) = 2 ^ 448 * (if c6 then (1 : ℤ) else 0) by
            cases c6 <;> simp]
      dsimp only [outNat, Limbs6.toNat]; push_cast
      linear_combination
        hm0 + 2 ^ 64 * hm1 + 2 ^ 128 * hm2 + 2 ^ 192 * hm3 + 2 ^ 256 * hm4 + 2 ^ 320 * hm5 +
        2 ^ 64 * hy1 + 2 ^ 128 * hy2 + 2 ^ 192 * hy3 + 2 ^ 256 * hy4 + 2 ^ 320 * hy5 + 2 ^ 384 * hy6
    have hlt448 : a.toNat * b0.toNat < 2 ^ 448 := by
      have := ord_mul_add_lt (k := 384) (acc := 0) (by positivity) b0.isLt a.toNat_lt
      rw [Nat.zero_add, Nat.mul_comm] at this; exact this
    have hclean := ord_no_ov1 htele hlt448
    refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only [outNat] at hclean; push_cast at hclean
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, mul_zero, add_zero]
      exact hclean
    · have hnat : outNat = a.toNat * b0.toNat := by exact_mod_cast hclean
      dsimp only [outNat] at hnat
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]
      omega

theorem ord_mul_mont_adx_core (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx.tail]
    (a b old : Limbs6) (lord lordc lordk ra : Int64)
    (P R_ord R_c R_k R_a R_b R_write : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
    (hlt : a.toNat * b.toNat < n * 2 ^ 384) :
    CallSpec AsmC.ord_mul_mont_adx.tail ra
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
  ord_mul_mont_core_of (prog := AsmC.ord_mul_mont_adx.tail) (bodyLbl := ".Lord_mulx_body")
    (epilogueLbl := ".Lord_mulx_epilogue") (bReg := .rdx) (row0Prog := row0AdxProg)
    (redProg := ordRedAdxProg) (accProg := ordMulAccAdxProg) rfl (by decide)
    a b old lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlt
    (fun {_} Ra' => row0Adx_spec a b.l0 (Ra := Ra'))
    (fun {_ _ _ _ _ _ _ _ _} hn {_ _} => ordRedAdxProg_spec hn hlordc hlordk)
    (fun {_ _ _ _ _ _ _ _ _ _} hn bj Ra Rb => ordMulAccAdx_spec hn a bj Ra Rb)

theorem ecp_nistz384_ord_mul_mont_adx_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a b old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st) "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_adx") rfl (old := old)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_adx_core L a b old lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, hb, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_adx_inplace_a_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_adx") rfl (old := a)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_adx_core L a b a lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_adx_inplace_b_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_adx") rfl (old := b)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_adx_core L a b b lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_adx_alias_ab_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
      (fun t => a.CanonicalOrd ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_adx") rfl (old := old)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_adx_core L a a old lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, heq, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_adx_inplace_ab_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
      (fun t => a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st) "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_call_spec_of (lbl := "ecp_nistz384_ord_mul_mont_adx") rfl (old := a)
    (fun {_} P R_ord R_c R_k R_a R_b R_write hlt =>
      ord_mul_mont_adx_core L a a a lord lordc lordk ra P R_ord R_c R_k R_a R_b R_write hlord hlordc hlordk hlt)
    fun _ ⟨ha, h1, h2, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← h1]; ecancel, fun _ _ => by rw [← h2]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

end P384.OrdMulMontADX
