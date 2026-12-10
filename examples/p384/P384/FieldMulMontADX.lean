import Kraken.SeparationTactics
import P384.MontRed
import P384.MontMulAccAdx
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

namespace P384.FieldMulMontADX

private abbrev row0Prog : Program := AsmB.mul_montx.tail.take 13

private theorem mul_montx_row0_spec {L : Labels} [WellFormedLayout row0Prog]
    (a : Limbs6) (b0 : BitVec 64) {Ra : DataMem → Prop} :
    FragmentSpec row0Prog
      (fun s => s.regs.rdx.toBitVec = b0 ∧ s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra)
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
  FragmentSpec.of_addrOf_zero fun s ⟨hrdx, ha_mem⟩ => by
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha_mem) ?_
    intro p0l p0h hm0; dsimp_regs at hm0 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha_mem) ?_
    intro p1l p1h hm1; dsimp_regs at hm1 ⊢
    refine step_add_rr rfl ?_; intro y1 c1 st1 hst1 hy1; dsimp_regs at hy1 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off16]; exact limbs6_p2 ha_mem) ?_
    intro p2l p2h hm2; dsimp_regs at hm2 ⊢
    refine step_adc_rr rfl ?_; intro y2 c2 st2 hst2 hy2; dsimp_regs at hy2 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off24]; exact limbs6_p3 ha_mem) ?_
    intro p3l p3h hm3; dsimp_regs at hm3 ⊢
    refine step_adc_rr rfl ?_; intro y3 c3 st3 hst3 hy3; dsimp_regs at hy3 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off32]; exact limbs6_p4 ha_mem) ?_
    intro p4l p4h hm4; dsimp_regs at hm4 ⊢
    refine step_adc_rr rfl ?_; intro y4 c4 st4 hst4 hy4; dsimp_regs at hy4 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off40]; exact limbs6_p5 ha_mem) ?_
    intro p5l p5h hm5; dsimp_regs at hm5 ⊢
    refine step_adc_rr rfl ?_; intro y5 c5 st5 hst5 hy5; dsimp_regs at hy5 ⊢
    refine step_adc_ri0 rfl ?_; intro y6 c6 st6 hst6 hy6; dsimp_regs at hy6 ⊢
    refine step_xor_self rfl ?_; intro _ _; dsimp_regs
    simp only [hrdx, hst1, hst2, hst3, hst4, hst5, ite_pow64] at hm0 hm1 hm2 hm3 hm4 hm5 hy1 hy2 hy3 hy4 hy5 hy6
    let outNat : ℕ :=
      p0l.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
      2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat
    have htele : (outNat : ℤ) + (if false then (2 ^ 448 : ℤ) else 0) +
        (if c6 then (2 ^ 448 : ℤ) else 0) =
        (Limbs6.zero.toNat : ℤ) + (a.toNat : ℤ) * (b0.toNat : ℤ) := by
      rw [show (if c6 then (2 ^ 448 : ℤ) else 0) = 2 ^ 448 * (if c6 then (1 : ℤ) else 0) by
            cases c6 <;> simp,
          Limbs6.zero_toNat]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_zero, zero_add]
      dsimp only [outNat, Limbs6.toNat]; push_cast
      linear_combination
        hm0 + 2 ^ 64 * hm1 + 2 ^ 128 * hm2 + 2 ^ 192 * hm3 + 2 ^ 256 * hm4 + 2 ^ 320 * hm5 +
        2 ^ 64 * hy1 + 2 ^ 128 * hy2 + 2 ^ 192 * hy3 + 2 ^ 256 * hy4 + 2 ^ 320 * hy5 + 2 ^ 384 * hy6
    have hclean := (mulacc6_no_overflow htele).2.2
    rw [Limbs6.zero_toNat, Nat.cast_zero, zero_add] at hclean
    refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec, outNat] at hclean ⊢
    push_cast at hclean
    exact hclean

theorem mul_montx_body_core (L : Labels) [WellFormedLayout AsmB.mul_montx.tail]
    (a b old : Limbs6) (lpoly ra : Int64)
    (P R_poly R_a R_b R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hlt : a.toNat * b.toNat < p * 2 ^ 384) :
    CallSpec AsmB.mul_montx.tail ra
      (fun t =>
        t.regs.rdx.toBitVec = b.l0 ∧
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
  mul_mont_body_core_of (prog := AsmB.mul_montx.tail) (row0Prog := row0Prog) (redProg := montRedAdxProg)
    (accProg := mulAcc6AdxProg) (bReg := .rdx) rfl
    a b old lpoly ra P R_poly R_a R_b R_write hlpoly hlt
    (fun {_} Ra' => mul_montx_row0_spec a b.l0 (Ra := Ra'))
    (fun {_ _ _ _ _ _} hnodup {_} => mont_red_adx_spec hnodup)
    (fun {_ _ _ _ _ _ _ _ _} hnodup bj Ra' Rb' => mulAcc6Adx_spec hnodup a bj Ra' Rb')

theorem mul_montx_spec (L : Labels) [WellFormedLayout AsmB.mul_montx]
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montx ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        InternalCC.CallMul .rdx b.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
            Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montx" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rdx) AsmB.mul_montx_head (old := old)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montx_body_core L a b old lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, hb, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem mul_montx_inplace_a_spec (L : Labels) [WellFormedLayout AsmB.mul_montx]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montx ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        InternalCC.CallMul .rdx b.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆
            Limbs6At t.regs.rbp.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R) ra t st)
      "__ecp_nistz384_mul_montx" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rdx) AsmB.mul_montx_head (old := a)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montx_body_core L a b a lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem mul_montx_inplace_b_spec (L : Labels) [WellFormedLayout AsmB.mul_montx]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montx ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧
        InternalCC.CallMul .rdx b.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
            Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montx" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rdx) AsmB.mul_montx_head (old := b)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montx_body_core L a b b lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem mul_montx_alias_ab_spec (L : Labels) [WellFormedLayout AsmB.mul_montx]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montx ra
      (fun t => a.Canonical ∧ t.regs.rsi = t.regs.rbp ∧
        InternalCC.CallMul .rdx a.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montx" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rdx) AsmB.mul_montx_head (old := old)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montx_body_core L a a old lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, heq, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem mul_montx_inplace_ab_spec (L : Labels) [WellFormedLayout AsmB.mul_montx]
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.mul_montx ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rbp ∧
        InternalCC.CallMul .rdx a.l0
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_montx" (L := L) := by
  refine mul_mont_call_spec_of (bReg := .rdx) AsmB.mul_montx_head (old := a)
    (fun {_} P R_poly R_a R_b R_write hlt =>
      mul_montx_body_core L a a a lpoly ra P R_poly R_a R_b R_write hlpoly hlt)
    fun _ ⟨ha, h1, h2, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← h1]; ecancel, fun _ _ => by rw [← h2]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

private theorem mul_mont_adx_mem_labels (pre post : Program) :
    "ecp_nistz384_mul_mont_adx" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_adx) ++ post) :=
  mem_labels_of_head_slice rfl pre post

theorem ecp_nistz384_mul_mont_adx_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_adx) ++ post)]
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montx" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_adx) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montx" =
      ((pre ++ AsmB.mul_mont_adx) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montx")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra'
        (fun t => a.Canonical ∧ b.Canonical ∧
          InternalCC.CallMul .rdx b.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
              Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montx" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mul_mont_adx_mem_labels pre post) L := by
  rintro t ⟨ha, hb, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_adx)
    (entryLbl := "ecp_nistz384_mul_mont_adx") (bodyLbl := ".Lmulx_body")
    (calleeLbl := "__ecp_nistz384_mul_montx") (epilogueLbl := ".Lmulx_epilogue") (bReg := .rdx)
    rfl (mul_mont_adx_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrdx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hsi, hbp] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, hb, hrdx, by rw [hdi, hsi, hbp]; ecancel⟩))
    hdf hmem (fun _ _ => by ecancel)

theorem ecp_nistz384_mul_mont_adx_inplace_a_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_adx) ++ post)]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montx" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_adx) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montx" =
      ((pre ++ AsmB.mul_mont_adx) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montx")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra'
        (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
          InternalCC.CallMul .rdx b.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆
              Limbs6At t.regs.rbp.toBitVec b ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montx" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mul_mont_adx_mem_labels pre post) L := by
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_adx)
    (entryLbl := "ecp_nistz384_mul_mont_adx") (bodyLbl := ".Lmulx_body")
    (calleeLbl := "__ecp_nistz384_mul_montx") (epilogueLbl := ".Lmulx_epilogue") (bReg := .rdx)
    rfl (mul_mont_adx_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrdx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hbp] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, hb, by rw [hdi, hsi, heq], hrdx, by rw [hdi, hbp]; ecancel⟩))
    hdf hmem (fun _ _ => by ecancel)

theorem ecp_nistz384_mul_mont_adx_inplace_b_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_adx) ++ post)]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montx" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_adx) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montx" =
      ((pre ++ AsmB.mul_mont_adx) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montx")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra'
        (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧
          InternalCC.CallMul .rdx b.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
              Limbs6At t.regs.rdi.toBitVec b ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montx" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mul_mont_adx_mem_labels pre post) L := by
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_adx)
    (entryLbl := "ecp_nistz384_mul_mont_adx") (bodyLbl := ".Lmulx_body")
    (calleeLbl := "__ecp_nistz384_mul_montx") (epilogueLbl := ".Lmulx_epilogue") (bReg := .rdx)
    rfl (mul_mont_adx_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrdx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hsi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, hb, by rw [hdi, hbp, heq], hrdx, by rw [hdi, hsi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← heq]; ecancel)

theorem ecp_nistz384_mul_mont_adx_alias_ab_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_adx) ++ post)]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montx" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_adx) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montx" =
      ((pre ++ AsmB.mul_mont_adx) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montx")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra'
        (fun t => a.Canonical ∧ t.regs.rsi = t.regs.rbp ∧
          InternalCC.CallMul .rdx a.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
              Limbs6At t.regs.rdi.toBitVec old ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montx" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra
      (fun t => a.Canonical ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mul_mont_adx_mem_labels pre post) L := by
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_adx)
    (entryLbl := "ecp_nistz384_mul_mont_adx") (bodyLbl := ".Lmulx_body")
    (calleeLbl := "__ecp_nistz384_mul_montx") (epilogueLbl := ".Lmulx_epilogue") (bReg := .rdx)
    rfl (mul_mont_adx_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrdx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi, hsi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, by rw [hsi, hbp, heq], hrdx, by rw [hdi, hsi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← heq]; ecancel)

theorem ecp_nistz384_mul_mont_adx_inplace_ab_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.mul_mont_adx) ++ post)]
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_mul_montx" ∈ Kraken.Program.labels ((pre ++ AsmB.mul_mont_adx) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_mul_montx" =
      ((pre ++ AsmB.mul_mont_adx) ++ post).toExecutable.labels.label? "__ecp_nistz384_mul_montx")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra'
        (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rbp ∧
          InternalCC.CallMul .rdx a.l0
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_mul_montx" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.mul_mont_adx) ++ post) ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mul_mont_adx_mem_labels pre post) L := by
  rintro t ⟨ha, h1, h2, -, hdf, hmem⟩
  exact mul_mont_sysv_core (fnProg := AsmB.mul_mont_adx)
    (entryLbl := "ecp_nistz384_mul_mont_adx") (bodyLbl := ".Lmulx_body")
    (calleeLbl := "__ecp_nistz384_mul_montx") (epilogueLbl := ".Lmulx_epilogue") (bReg := .rdx)
    rfl (mul_mont_adx_mem_labels pre post) (by decide) (R_b := _) hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, hsi, hbp, hrdx, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha, by rw [hdi, hsi, h1], by rw [hdi, hbp, h2], hrdx, by rw [hdi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← h2]; ecancel)

end P384.FieldMulMontADX
