import P384AArch64.OrdRed
import P384AArch64.FieldAddSub

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open P384.FragTactics
open P384.InstrRules
open P384.CommonFrags
open P384.OrdSpec
open P384.OrdRed

namespace P384.OrdMulMont

private theorem step_ord_mul_setup {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_mul_mont]
    {s : MachineData} {a b : Limbs6} {lordc : Int64} {R_a R_b R_c : DataMem → Prop}
    {post : @Post MachineState}
    (hlordc : L.label? ".LordC" = some lordc)
    (hm_b : s.dmem =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b)
    (hm_a : s.dmem =⋆ Limbs6At s.regs.X1.toBitVec a ⋆ R_a)
    (hm_c : s.dmem =⋆ Word64At lordc.toBitVec nC0 ⋆ Word64At (lordc.toBitVec + 8#64) nC1 ⋆
      Word64At (lordc.toBitVec + 16#64) nC2 ⋆ Word64At (lordc.toBitVec + 24#64) nK_bv ⋆ R_c)
    (hk : ∀ g : Reg64s,
      ArgLimbs g = a → g.X3.toBitVec = b.l0 →
      g.X25.toBitVec = nC0 → g.X26.toBitVec = nC1 →
      g.X27.toBitVec = nC2 → g.X28.toBitVec = nK_bv →
      g.X0 = s.regs.X0 → g.X2 = s.regs.X2 → g.X30 = s.regs.X30 → g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_mul_mont.toExecutable L) post
        ⟨{ s with regs := g }, Asm.ecp_nistz384_ord_mul_mont.toExecutable.addrOf 16⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_mul_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_mul_mont.toExecutable.addrOf 8⟩ := by
  refine step_adrp (k := 8) rfl hlordc ?_
  refine step_add_lo12 (k := 9) rfl hlordc ?_
  refine step_ldr_reg (k := 10) rfl (val := b.l0)
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne]
        dsimp only [Reg64s.getXReg, Limbs6At] at hm_b ⊢
        rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hm_b) ?_
  refine step_ldp6_reg (k := 11) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (x := a)
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne]
        dsimp only [Reg64s.getXReg]
        rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact hm_a) ?_
  refine step_ldp_reg (k := 14) rfl (v1 := nC0) (v2 := nC1)
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec]
        rw [adrp_add_lo12, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        ecancel using hm_c) ?_
  refine step_ldp_reg (k := 15) rfl (v1 := nC2) (v2 := nK_bv)
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec]
        rw [adrp_add_lo12, show (16 : Int64).toBitVec = 16#64 from rfl]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hm_c) ?_
  refine hk _
    (by dsimp only [ArgLimbs]
        simp (disch := decide) only [setRegOrZr64_reg, setXReg_X4_self, setXReg_X4_ne,
          setXReg_X5_self, setXReg_X5_ne, setXReg_X6_self, setXReg_X6_ne,
          setXReg_X7_self, setXReg_X7_ne, setXReg_X8_self, setXReg_X8_ne,
          setXReg_X9_self, setXReg_X9_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X3_self, setXReg_X3_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X25_self, setXReg_X25_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X26_self, setXReg_X26_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X27_self, setXReg_X27_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X28_self, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X0_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X2_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X30_ne])
    (by simp only [setRegOrZr64_reg, setXReg_SP])

private theorem step_ord_mul_r0_core {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_mul_mont]
    {s : MachineData} {a b : Limbs6} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a) (hb0 : s.regs.X3.toBitVec = b.l0)
    (hk : ∀ (p1 p2 p3 p4 p5 p6 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      ((a.l0 * b.l0).toNat : ℤ) + 2 ^ 64 * (((Limbs6.mk p1 p2 p3 p4 p5 p6).toNat + 2 ^ 384 * (0#64 : BitVec 64).toNat : ℕ) : ℤ) =
        (a.toNat : ℤ) * (b.l0.toNat : ℤ) →
      (g.getXReg .X16).toBitVec = a.l0 * b.l0 →
      (g.getXReg .X17).toBitVec = p1 → (g.getXReg .X19).toBitVec = p2 →
      (g.getXReg .X20).toBitVec = p3 → (g.getXReg .X21).toBitVec = p4 →
      (g.getXReg .X22).toBitVec = p5 → (g.getXReg .X23).toBitVec = p6 →
      (g.getXReg .X24).toBitVec = 0#64 →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [.X10, .X11, .X12, .X13, .X14, .X16, .X17, .X19, .X20, .X21, .X22, .X23, .X24] →
        g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 Asm.ecp_nistz384_ord_mul_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_mul_mont.toExecutable.addrOf 35⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_mul_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_mul_mont.toExecutable.addrOf 16⟩ := by
  have ha0 : s.regs.X4.toBitVec = a.l0 := by rw [← ha]; rfl
  have ha1 : s.regs.X5.toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 16) rfl ?_; refine step_umulh (k := 17) rfl ?_
  refine step_mul (k := 18) rfl ?_; refine step_umulh (k := 19) rfl ?_
  refine step_mul (k := 20) rfl ?_; refine step_umulh (k := 21) rfl ?_
  refine step_mul (k := 22) rfl ?_; refine step_umulh (k := 23) rfl ?_
  refine step_mul (k := 24) rfl ?_; refine step_umulh (k := 25) rfl ?_
  refine step_mul (k := 26) rfl ?_; refine step_umulh (k := 27) rfl ?_
  refine step_adds_rr (k := 28) rfl fun p1 c0 st0 _ hst0 hp1 => ?_
  refine step_adcs_rr (k := 29) rfl fun p2 c1 st1 hst1 hp2 => ?_
  refine step_adcs_rr (k := 30) rfl fun p3 c2 st2 hst2 hp3 => ?_
  refine step_adcs_rr (k := 31) rfl fun p4 c3 st3 hst3 hp4 => ?_
  refine step_adcs_rr (k := 32) rfl fun p5 c4 st4 hst4 hp5 => ?_
  refine step_adc_rr (k := 33) rfl fun p6 c5 _ hp6 => ?_
  refine step_orr_rr (k := 34) rfl ?_
  try dsimp only [Reg64s.getXReg] at hp1 hp2 hp3 hp4 hp5 hp6
  simp only [ha0, ha1, ha2, ha3, ha4, ha5, hb0] at hp1 hp2 hp3 hp4 hp5 hp6
  rw [hst0] at hp2; rw [hst1] at hp3; rw [hst2] at hp4; rw [hst3] at hp5; rw [hst4] at hp6
  have hmul0 : ((a.l0 * b.l0).toNat : ℤ) + 2 ^ 64 * (((Limbs6.mk p1 p2 p3 p4 p5 p6).toNat + 2 ^ 384 * (0#64 : BitVec 64).toNat : ℕ) : ℤ) =
      (a.toNat : ℤ) * (b.l0.toNat : ℤ) := by
    have htel := add6_telescope (a := ⟨a.l1 * b.l0, a.l2 * b.l0, a.l3 * b.l0, a.l4 * b.l0, a.l5 * b.l0,
        (BitVec.ofInt 128 (a.l5.unsigned * b.l0.unsigned)).extractLsb' 64 64⟩)
      (b := ⟨(BitVec.ofInt 128 (a.l0.unsigned * b.l0.unsigned)).extractLsb' 64 64,
        (BitVec.ofInt 128 (a.l1.unsigned * b.l0.unsigned)).extractLsb' 64 64,
        (BitVec.ofInt 128 (a.l2.unsigned * b.l0.unsigned)).extractLsb' 64 64,
        (BitVec.ofInt 128 (a.l3.unsigned * b.l0.unsigned)).extractLsb' 64 64,
        (BitVec.ofInt 128 (a.l4.unsigned * b.l0.unsigned)).extractLsb' 64 64, 0#64⟩)
      (s := ⟨p1, p2, p3, p4, p5, p6⟩) hp1 hp2 hp3 hp4 hp5 hp6
    have hm0 := mul64_umulh_eq a.l0 b.l0; have hm1 := mul64_umulh_eq a.l1 b.l0
    have hm2 := mul64_umulh_eq a.l2 b.l0; have hm3 := mul64_umulh_eq a.l3 b.l0
    have hm4 := mul64_umulh_eq a.l4 b.l0; have hm5 := mul64_umulh_eq a.l5 b.l0
    have hprod_lt : a.toNat * b.l0.toNat < 2 ^ 448 := by
      have := Nat.mul_lt_mul'' a.toNat_lt b.l0.isLt; omega
    have hsum : ((a.l0 * b.l0).toNat : ℤ) + 2 ^ 64 * (((Limbs6.mk p1 p2 p3 p4 p5 p6).toNat : ℤ) +
        (if c5 then (2 ^ 384 : ℤ) else 0)) = (a.toNat : ℤ) * (b.l0.toNat : ℤ) := by
      dsimp only [Limbs6.toNat] at htel ⊢
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at htel
      push_cast at htel ⊢
      linear_combination 2 ^ 64 * htel + hm0 + 2 ^ 64 * hm1 + 2 ^ 128 * hm2 +
        2 ^ 192 * hm3 + 2 ^ 256 * hm4 + 2 ^ 320 * hm5
    have hc5_false : c5 = false := by
      cases c5
      · rfl
      · simp only [↓reduceIte] at hsum
        have hltZ : (a.toNat : ℤ) * (b.l0.toNat : ℤ) < 2 ^ 448 := by exact_mod_cast hprod_lt
        linarith [Int.natCast_nonneg (a.l0 * b.l0).toNat,
          Int.natCast_nonneg (Limbs6.mk p1 p2 p3 p4 p5 p6).toNat]
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    simpa only [hc5_false, Bool.false_eq_true, ↓reduceIte, add_zero] using hsum
  refine hk p1 p2 p3 p4 p5 p6 _ st4 hmul0
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne,
          UInt64.toBitVec_ofBitVec]; dsimp only [Reg64s.getXReg]; rw [ha0, hb0])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp only [setRegOrZr64_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec]; rfl)
    (by simp only [setRegOrZr64_reg, setXReg_SP])
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨hx10, hx11, hx12, hx13, hx14, hx16, hx17, hx19, hx20, hx21, hx22, hx23, hx24⟩
        simp only [setRegOrZr64_reg,
          getXReg_setXReg_ne _ (Ne.symm hx24), getXReg_setXReg_ne _ (Ne.symm hx23),
          getXReg_setXReg_ne _ (Ne.symm hx22), getXReg_setXReg_ne _ (Ne.symm hx21),
          getXReg_setXReg_ne _ (Ne.symm hx20), getXReg_setXReg_ne _ (Ne.symm hx19),
          getXReg_setXReg_ne _ (Ne.symm hx17), getXReg_setXReg_ne _ (Ne.symm hx16),
          getXReg_setXReg_ne _ (Ne.symm hx14), getXReg_setXReg_ne _ (Ne.symm hx13),
          getXReg_setXReg_ne _ (Ne.symm hx12), getXReg_setXReg_ne _ (Ne.symm hx11),
          getXReg_setXReg_ne _ (Ne.symm hx10)])

private theorem ord_mont6_combine
    (A b0 b1 b2 b3 b4 b5 m0 m1 m2 m3 m4 m5
      S0 S1 S2 S3 S4 S5 U1 U2 U3 U4 U5 N : ℤ)
    (hS0 : 2 ^ 64 * S0 = A * b0 + m0 * N)
    (hma1 : U1 = S0 + A * b1) (hr1 : 2 ^ 64 * S1 = U1 + m1 * N)
    (hma2 : U2 = S1 + A * b2) (hr2 : 2 ^ 64 * S2 = U2 + m2 * N)
    (hma3 : U3 = S2 + A * b3) (hr3 : 2 ^ 64 * S3 = U3 + m3 * N)
    (hma4 : U4 = S3 + A * b4) (hr4 : 2 ^ 64 * S4 = U4 + m4 * N)
    (hma5 : U5 = S4 + A * b5) (hr5 : 2 ^ 64 * S5 = U5 + m5 * N) :
    2 ^ 384 * S5 =
      A * (b0 + 2 ^ 64 * b1 + 2 ^ 128 * b2 + 2 ^ 192 * b3 + 2 ^ 256 * b4 + 2 ^ 320 * b5) +
      (m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2 + 2 ^ 192 * m3 + 2 ^ 256 * m4 + 2 ^ 320 * m5) * N := by
  have hB2 : ((2 : ℤ) ^ 64) ^ 2 = 2 ^ 128 := by norm_num
  have hB3 : ((2 : ℤ) ^ 64) ^ 3 = 2 ^ 192 := by norm_num
  have hB4 : ((2 : ℤ) ^ 64) ^ 4 = 2 ^ 256 := by norm_num
  have hB5 : ((2 : ℤ) ^ 64) ^ 5 = 2 ^ 320 := by norm_num
  have hB6 : ((2 : ℤ) ^ 64) ^ 6 = 2 ^ 384 := by norm_num
  have hstep : ∀ B : ℤ,
      B * S0 = A * b0 + m0 * N →
      U1 = S0 + A * b1 → B * S1 = U1 + m1 * N →
      U2 = S1 + A * b2 → B * S2 = U2 + m2 * N →
      U3 = S2 + A * b3 → B * S3 = U3 + m3 * N →
      U4 = S3 + A * b4 → B * S4 = U4 + m4 * N →
      U5 = S4 + A * b5 → B * S5 = U5 + m5 * N →
      B ^ 6 * S5 =
        A * (b0 + B * b1 + B ^ 2 * b2 + B ^ 3 * b3 + B ^ 4 * b4 + B ^ 5 * b5) +
        (m0 + B * m1 + B ^ 2 * m2 + B ^ 3 * m3 + B ^ 4 * m4 + B ^ 5 * m5) * N := by
    intro B k0 ka1 kr1 ka2 kr2 ka3 kr3 ka4 kr4 ka5 kr5
    linear_combination k0 + B * (kr1 + ka1) + B ^ 2 * (kr2 + ka2) +
      B ^ 3 * (kr3 + ka3) + B ^ 4 * (kr4 + ka4) + B ^ 5 * (kr5 + ka5)
  have hres := hstep (2 ^ 64) hS0 hma1 hr1 hma2 hr2 hma3 hr3 hma4 hr4 hma5 hr5
  simp only [hB2, hB3, hB4, hB5, hB6] at hres
  exact hres

/-- Full specification of `ecp_nistz384_ord_mul_mont` (312 directives, 96B stack, all 5 aliasing modes). -/
theorem ecp_nistz384_ord_mul_mont_spec_general (L : Labels)
    [WellFormedLayout Asm.ecp_nistz384_ord_mul_mont]
    (a b old : Limbs6) (lordc ra : Int64) (P R_a R_b R_out : DataMem → Prop)
    (hlordc : L.label? ".LordC" = some lordc) :
    CallSpec Asm.ecp_nistz384_ord_mul_mont ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧
        AAPCS64.Call 96 (OrdConstsAt lordc.toBitVec ⋆ P) ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont * b.toFqMont ∧
        FullRet 96 (OrdConstsAt lordc.toBitVec ⋆ Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      "ecp_nistz384_ord_mul_mont" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨ha, hb, ⟨hsp, hlr, hmem⟩, hPa, hPb, hPout⟩
  refine step_label (k := 0) rfl ?_
  kfrag (save96Prologue_spec L (OrdConstsAt lordc.toBitVec ⋆ P)) ⟨hsp, hmem⟩
  rintro s1 ⟨hr1, hv1, hm1⟩
  let Ssave := Save96At (t.regs.SP.toBitVec - 96#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
      t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec t.regs.X26.toBitVec
      t.regs.X27.toBitVec t.regs.X28.toBitVec
  have hm1_b : s1.dmem =⋆ Limbs6At t.regs.X2.toBitVec b ⋆ (Ssave ⋆ OrdConstsAt lordc.toBitVec ⋆ R_b) := by
    have h1 := sep_lift (fun _ h => hPb _ h) (by ecancel using hm1)
    dsimp only [Ssave]; ecancel using h1
  have hm1_a : s1.dmem =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ (Ssave ⋆ OrdConstsAt lordc.toBitVec ⋆ R_a) := by
    have h1 := sep_lift (fun _ h => hPa _ h) (by ecancel using hm1)
    dsimp only [Ssave]; ecancel using h1
  have hm1_c : s1.dmem =⋆ Word64At lordc.toBitVec nC0 ⋆ Word64At (lordc.toBitVec + 8#64) nC1 ⋆
      Word64At (lordc.toBitVec + 16#64) nC2 ⋆ Word64At (lordc.toBitVec + 24#64) nK_bv ⋆ (Ssave ⋆ P) := by
    dsimp only [OrdConstsAt, LordCAt, LordKAt, Ssave] at hm1 ⊢; ecancel using hm1
  -- Load `.LordC`/`.LordK` into `x25..x28`, `b.l0` into `x3`, `a` into `x4..x9` (offsets 8..15)
  refine step_ord_mul_setup hlordc
    (by rw [hr1]; simp_xreg_fast; exact hm1_b)
    (by rw [hr1]; simp_xreg_fast; exact hm1_a)
    hm1_c
    fun gs hgs_arg hgs_b0 hgs_25 hgs_26 hgs_27 hgs_28 hgs_x0 hgs_x2 hgs_x30 hgs_sp => ?_
  -- Round 0 multiply `a * b.l0` into `x16..x23`, zero `x24` (offsets 16..34)
  refine step_ord_mul_r0_core hgs_arg hgs_b0
    fun p1 p2 p3 p4 p5 p6 gr0 _ hmul0 hgr0_16 hgr0_17 hgr0_19 hgr0_20 hgr0_21 hgr0_22 hgr0_23 hgr0_24 hgr0_sp hgr0_o => ?_
  try dsimp only at hgr0_sp hgr0_o
  have hmul0_lt : a.toNat * b.l0.toNat < 2 ^ 448 + 2 ^ 384 := by
    have := Nat.mul_lt_mul'' a.toNat_lt b.l0.isLt; omega
  -- Round 0 word red (offsets 35..53)
  refine step_ord_word_red (k := 35)
    (rx := .X16) (a1 := .X17) (a2 := .X19) (a3 := .X20) (a4 := .X21) (a5 := .X22) (a6 := .X23) (a7 := .X24)
    (t0 := .X10) (t1 := .X11) (t2 := .X12) (t3 := .X13) (t4 := .X14)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (gr0.getXReg .X25).toBitVec = nC0; rw [hgr0_o .X25 (by simp)]; exact hgs_25)
    (by change (gr0.getXReg .X26).toBitVec = nC1; rw [hgr0_o .X26 (by simp)]; exact hgs_26)
    (by change (gr0.getXReg .X27).toBitVec = nC2; rw [hgr0_o .X27 (by simp)]; exact hgs_27)
    (by change (gr0.getXReg .X28).toBitVec = nK_bv; rw [hgr0_o .X28 (by simp)]; exact hgs_28)
    (by dsimp only
        rw [hgr0_16, hgr0_17, hgr0_19, hgr0_20, hgr0_21, hgr0_22, hgr0_23, hgr0_24]
        have hnat : (a.l0 * b.l0).toNat + 2 ^ 64 * ((Limbs6.mk p1 p2 p3 p4 p5 p6).toNat + 2 ^ 384 * (0#64 : BitVec 64).toNat) = a.toNat * b.l0.toNat := by
          exact_mod_cast hmul0
        rw [hnat]; exact lt_trans (ord_red_bound_mul _ hmul0_lt) (by norm_num))
    fun r0_0 r0_1 r0_2 r0_3 r0_4 r0_5 r0_6 g0 _ hred0 hr0_0 hr0_1 hr0_2 hr0_3 hr0_4 hr0_5 hr0_6 hx16_0 hsp0 ho0 => ?_
  try dsimp only at hred0 hsp0 ho0
  rw [hgr0_16, hgr0_17, hgr0_19, hgr0_20, hgr0_21, hgr0_22, hgr0_23, hgr0_24] at hred0
  have hS0_eq : 2 ^ 64 * (((Limbs6.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5).toNat + 2 ^ 384 * r0_6.toNat : ℕ) : ℤ) =
      (a.toNat : ℤ) * (b.l0.toNat : ℤ) + (((a.l0 * b.l0) * nK_bv).toNat : ℤ) * (n : ℤ) := by
    linarith
  have hS0_lt : (Limbs6.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5).toNat + 2 ^ 384 * r0_6.toNat < 2 * 2 ^ 384 :=
    ord_red_out_lt_2R _ hmul0_lt (by rw [Nat.cast_mul]; exact hS0_eq)
  let m0 := (a.l0 * b.l0) * nK_bv
  -- Helper for extracting preserved `x2, x0, x4..x9, x25..x28, x30, sp`
  have hg0_arg : ArgLimbs g0 = a := by
    dsimp only [ArgLimbs]
    have h4 : g0.getXReg .X4 = gs.getXReg .X4 := by rw [ho0 .X4 (by simp), hgr0_o .X4 (by simp)]
    have h5 : g0.getXReg .X5 = gs.getXReg .X5 := by rw [ho0 .X5 (by simp), hgr0_o .X5 (by simp)]
    have h6 : g0.getXReg .X6 = gs.getXReg .X6 := by rw [ho0 .X6 (by simp), hgr0_o .X6 (by simp)]
    have h7 : g0.getXReg .X7 = gs.getXReg .X7 := by rw [ho0 .X7 (by simp), hgr0_o .X7 (by simp)]
    have h8 : g0.getXReg .X8 = gs.getXReg .X8 := by rw [ho0 .X8 (by simp), hgr0_o .X8 (by simp)]
    have h9 : g0.getXReg .X9 = gs.getXReg .X9 := by rw [ho0 .X9 (by simp), hgr0_o .X9 (by simp)]
    dsimp only [Reg64s.getXReg] at h4 h5 h6 h7 h8 h9
    rw [h4, h5, h6, h7, h8, h9]; exact hgs_arg
  have hg0_x2 : g0.X2 = t.regs.X2 := by
    change g0.getXReg .X2 = t.regs.X2
    rw [ho0 .X2 (by simp), hgr0_o .X2 (by simp)]; dsimp only [Reg64s.getXReg]; rw [hgs_x2, hr1]; simp_xreg_fast
  have hg0_25 : g0.X25.toBitVec = nC0 := by
    change (g0.getXReg .X25).toBitVec = nC0; rw [ho0 .X25 (by simp), hgr0_o .X25 (by simp)]; exact hgs_25
  have hg0_26 : g0.X26.toBitVec = nC1 := by
    change (g0.getXReg .X26).toBitVec = nC1; rw [ho0 .X26 (by simp), hgr0_o .X26 (by simp)]; exact hgs_26
  have hg0_27 : g0.X27.toBitVec = nC2 := by
    change (g0.getXReg .X27).toBitVec = nC2; rw [ho0 .X27 (by simp), hgr0_o .X27 (by simp)]; exact hgs_27
  have hg0_28 : g0.X28.toBitVec = nK_bv := by
    change (g0.getXReg .X28).toBitVec = nK_bv; rw [ho0 .X28 (by simp), hgr0_o .X28 (by simp)]; exact hgs_28
  -- Round 1: mulacc7 (54..81) + ord_word_red (82..100)
  refine step_ord_mulacc7 (k := 54) (a0 := .X17) (a1 := .X19) (a2 := .X20) (a3 := .X21)
    (a4 := .X22) (a5 := .X23) (a6 := .X24) (a7 := .X16) (bOff := 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    hg0_arg hx16_0 (by dsimp only; rw [hr0_0, hr0_1, hr0_2, hr0_3, hr0_4, hr0_5, hr0_6]; exact hS0_lt)
    (by dsimp only; rw [hg0_x2, show (8 : Int64).toBitVec = 8#64 from rfl]; dsimp only [Limbs6At] at hm1_b; ecancel using hm1_b)
    fun u1_0 u1_1 u1_2 u1_3 u1_4 u1_5 u1_6 u1_7 g1a _ hma1 hu1_0 hu1_1 hu1_2 hu1_3 hu1_4 hu1_5 hu1_6 hu1_7 hsp1a ho1a => ?_
  dsimp only at hma1
  rw [hr0_0, hr0_1, hr0_2, hr0_3, hr0_4, hr0_5, hr0_6] at hma1
  have hma1_lt : u1_0.toNat + 2 ^ 64 * ((Limbs6.mk u1_1 u1_2 u1_3 u1_4 u1_5 u1_6).toNat + 2 ^ 384 * u1_7.toNat) < 2 ^ 448 + 2 ^ 384 := by
    have hnat : u1_0.toNat + 2 ^ 64 * ((Limbs6.mk u1_1 u1_2 u1_3 u1_4 u1_5 u1_6).toNat + 2 ^ 384 * u1_7.toNat) =
        ((Limbs6.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5).toNat + 2 ^ 384 * r0_6.toNat) + a.toNat * b.l1.toNat := by exact_mod_cast hma1
    rw [hnat]; exact ord_mulacc7_bound a b.l1 hS0_lt
  refine step_ord_word_red (k := 82)
    (rx := .X17) (a1 := .X19) (a2 := .X20) (a3 := .X21) (a4 := .X22) (a5 := .X23) (a6 := .X24) (a7 := .X16)
    (t0 := .X10) (t1 := .X11) (t2 := .X12) (t3 := .X13) (t4 := .X14)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g1a.getXReg .X25).toBitVec = nC0; rw [ho1a .X25 (by simp)]; exact hg0_25)
    (by change (g1a.getXReg .X26).toBitVec = nC1; rw [ho1a .X26 (by simp)]; exact hg0_26)
    (by change (g1a.getXReg .X27).toBitVec = nC2; rw [ho1a .X27 (by simp)]; exact hg0_27)
    (by change (g1a.getXReg .X28).toBitVec = nK_bv; rw [ho1a .X28 (by simp)]; exact hg0_28)
    (by dsimp only; rw [hu1_0, hu1_1, hu1_2, hu1_3, hu1_4, hu1_5, hu1_6, hu1_7]
        exact lt_trans (ord_red_bound_mul _ hma1_lt) (by norm_num))
    fun r1_0 r1_1 r1_2 r1_3 r1_4 r1_5 r1_6 g1 _ hred1 hr1_0 hr1_1 hr1_2 hr1_3 hr1_4 hr1_5 hr1_6 hx17_1 hsp1 ho1 => ?_
  dsimp only at hred1
  rw [hu1_0, hu1_1, hu1_2, hu1_3, hu1_4, hu1_5, hu1_6, hu1_7] at hred1
  have hS1_lt : (Limbs6.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5).toNat + 2 ^ 384 * r1_6.toNat < 2 * 2 ^ 384 :=
    ord_red_out_lt_2R _ hma1_lt hred1
  let m1 := u1_0 * nK_bv
  -- Round 2: mulacc7 (101..128) + ord_word_red (129..147)
  have hg1_arg : ArgLimbs g1 = a := by
    dsimp only [ArgLimbs]
    have h4 : g1.getXReg .X4 = g0.getXReg .X4 := by rw [ho1 .X4 (by simp), ho1a .X4 (by simp)]
    have h5 : g1.getXReg .X5 = g0.getXReg .X5 := by rw [ho1 .X5 (by simp), ho1a .X5 (by simp)]
    have h6 : g1.getXReg .X6 = g0.getXReg .X6 := by rw [ho1 .X6 (by simp), ho1a .X6 (by simp)]
    have h7 : g1.getXReg .X7 = g0.getXReg .X7 := by rw [ho1 .X7 (by simp), ho1a .X7 (by simp)]
    have h8 : g1.getXReg .X8 = g0.getXReg .X8 := by rw [ho1 .X8 (by simp), ho1a .X8 (by simp)]
    have h9 : g1.getXReg .X9 = g0.getXReg .X9 := by rw [ho1 .X9 (by simp), ho1a .X9 (by simp)]
    dsimp only [Reg64s.getXReg] at h4 h5 h6 h7 h8 h9
    rw [h4, h5, h6, h7, h8, h9]; exact hg0_arg
  have hg1_x2 : g1.X2 = t.regs.X2 := by change g1.getXReg .X2 = t.regs.X2; rw [ho1 .X2 (by simp), ho1a .X2 (by simp)]; exact hg0_x2
  have hg1_25 : g1.X25.toBitVec = nC0 := by change (g1.getXReg .X25).toBitVec = nC0; rw [ho1 .X25 (by simp), ho1a .X25 (by simp)]; exact hg0_25
  have hg1_26 : g1.X26.toBitVec = nC1 := by change (g1.getXReg .X26).toBitVec = nC1; rw [ho1 .X26 (by simp), ho1a .X26 (by simp)]; exact hg0_26
  have hg1_27 : g1.X27.toBitVec = nC2 := by change (g1.getXReg .X27).toBitVec = nC2; rw [ho1 .X27 (by simp), ho1a .X27 (by simp)]; exact hg0_27
  have hg1_28 : g1.X28.toBitVec = nK_bv := by change (g1.getXReg .X28).toBitVec = nK_bv; rw [ho1 .X28 (by simp), ho1a .X28 (by simp)]; exact hg0_28
  refine step_ord_mulacc7 (k := 101) (a0 := .X19) (a1 := .X20) (a2 := .X21) (a3 := .X22)
    (a4 := .X23) (a5 := .X24) (a6 := .X16) (a7 := .X17) (bOff := 16)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    hg1_arg hx17_1 (by dsimp only; rw [hr1_0, hr1_1, hr1_2, hr1_3, hr1_4, hr1_5, hr1_6]; exact hS1_lt)
    (by dsimp only; rw [hg1_x2, show (16 : Int64).toBitVec = 16#64 from rfl]; dsimp only [Limbs6At] at hm1_b; ecancel using hm1_b)
    fun u2_0 u2_1 u2_2 u2_3 u2_4 u2_5 u2_6 u2_7 g2a _ hma2 hu2_0 hu2_1 hu2_2 hu2_3 hu2_4 hu2_5 hu2_6 hu2_7 hsp2a ho2a => ?_
  dsimp only at hma2
  rw [hr1_0, hr1_1, hr1_2, hr1_3, hr1_4, hr1_5, hr1_6] at hma2
  have hma2_lt : u2_0.toNat + 2 ^ 64 * ((Limbs6.mk u2_1 u2_2 u2_3 u2_4 u2_5 u2_6).toNat + 2 ^ 384 * u2_7.toNat) < 2 ^ 448 + 2 ^ 384 := by
    have hnat : u2_0.toNat + 2 ^ 64 * ((Limbs6.mk u2_1 u2_2 u2_3 u2_4 u2_5 u2_6).toNat + 2 ^ 384 * u2_7.toNat) =
        ((Limbs6.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5).toNat + 2 ^ 384 * r1_6.toNat) + a.toNat * b.l2.toNat := by exact_mod_cast hma2
    rw [hnat]; exact ord_mulacc7_bound a b.l2 hS1_lt
  refine step_ord_word_red (k := 129)
    (rx := .X19) (a1 := .X20) (a2 := .X21) (a3 := .X22) (a4 := .X23) (a5 := .X24) (a6 := .X16) (a7 := .X17)
    (t0 := .X10) (t1 := .X11) (t2 := .X12) (t3 := .X13) (t4 := .X14)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g2a.getXReg .X25).toBitVec = nC0; rw [ho2a .X25 (by simp)]; exact hg1_25)
    (by change (g2a.getXReg .X26).toBitVec = nC1; rw [ho2a .X26 (by simp)]; exact hg1_26)
    (by change (g2a.getXReg .X27).toBitVec = nC2; rw [ho2a .X27 (by simp)]; exact hg1_27)
    (by change (g2a.getXReg .X28).toBitVec = nK_bv; rw [ho2a .X28 (by simp)]; exact hg1_28)
    (by dsimp only; rw [hu2_0, hu2_1, hu2_2, hu2_3, hu2_4, hu2_5, hu2_6, hu2_7]
        exact lt_trans (ord_red_bound_mul _ hma2_lt) (by norm_num))
    fun r2_0 r2_1 r2_2 r2_3 r2_4 r2_5 r2_6 g2 _ hred2 hr2_0 hr2_1 hr2_2 hr2_3 hr2_4 hr2_5 hr2_6 hx19_2 hsp2 ho2 => ?_
  dsimp only at hred2
  rw [hu2_0, hu2_1, hu2_2, hu2_3, hu2_4, hu2_5, hu2_6, hu2_7] at hred2
  have hS2_lt : (Limbs6.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5).toNat + 2 ^ 384 * r2_6.toNat < 2 * 2 ^ 384 :=
    ord_red_out_lt_2R _ hma2_lt hred2
  let m2 := u2_0 * nK_bv
  -- Round 3: mulacc7 (148..175) + ord_word_red (176..194)
  have hg2_arg : ArgLimbs g2 = a := by
    dsimp only [ArgLimbs]
    have h4 : g2.getXReg .X4 = g1.getXReg .X4 := by rw [ho2 .X4 (by simp), ho2a .X4 (by simp)]
    have h5 : g2.getXReg .X5 = g1.getXReg .X5 := by rw [ho2 .X5 (by simp), ho2a .X5 (by simp)]
    have h6 : g2.getXReg .X6 = g1.getXReg .X6 := by rw [ho2 .X6 (by simp), ho2a .X6 (by simp)]
    have h7 : g2.getXReg .X7 = g1.getXReg .X7 := by rw [ho2 .X7 (by simp), ho2a .X7 (by simp)]
    have h8 : g2.getXReg .X8 = g1.getXReg .X8 := by rw [ho2 .X8 (by simp), ho2a .X8 (by simp)]
    have h9 : g2.getXReg .X9 = g1.getXReg .X9 := by rw [ho2 .X9 (by simp), ho2a .X9 (by simp)]
    dsimp only [Reg64s.getXReg] at h4 h5 h6 h7 h8 h9
    rw [h4, h5, h6, h7, h8, h9]; exact hg1_arg
  have hg2_x2 : g2.X2 = t.regs.X2 := by change g2.getXReg .X2 = t.regs.X2; rw [ho2 .X2 (by simp), ho2a .X2 (by simp)]; exact hg1_x2
  have hg2_25 : g2.X25.toBitVec = nC0 := by change (g2.getXReg .X25).toBitVec = nC0; rw [ho2 .X25 (by simp), ho2a .X25 (by simp)]; exact hg1_25
  have hg2_26 : g2.X26.toBitVec = nC1 := by change (g2.getXReg .X26).toBitVec = nC1; rw [ho2 .X26 (by simp), ho2a .X26 (by simp)]; exact hg1_26
  have hg2_27 : g2.X27.toBitVec = nC2 := by change (g2.getXReg .X27).toBitVec = nC2; rw [ho2 .X27 (by simp), ho2a .X27 (by simp)]; exact hg1_27
  have hg2_28 : g2.X28.toBitVec = nK_bv := by change (g2.getXReg .X28).toBitVec = nK_bv; rw [ho2 .X28 (by simp), ho2a .X28 (by simp)]; exact hg1_28
  refine step_ord_mulacc7 (k := 148) (a0 := .X20) (a1 := .X21) (a2 := .X22) (a3 := .X23)
    (a4 := .X24) (a5 := .X16) (a6 := .X17) (a7 := .X19) (bOff := 24)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    hg2_arg hx19_2 (by dsimp only; rw [hr2_0, hr2_1, hr2_2, hr2_3, hr2_4, hr2_5, hr2_6]; exact hS2_lt)
    (by dsimp only; rw [hg2_x2, show (24 : Int64).toBitVec = 24#64 from rfl]; dsimp only [Limbs6At] at hm1_b; ecancel using hm1_b)
    fun u3_0 u3_1 u3_2 u3_3 u3_4 u3_5 u3_6 u3_7 g3a _ hma3 hu3_0 hu3_1 hu3_2 hu3_3 hu3_4 hu3_5 hu3_6 hu3_7 hsp3a ho3a => ?_
  dsimp only at hma3
  rw [hr2_0, hr2_1, hr2_2, hr2_3, hr2_4, hr2_5, hr2_6] at hma3
  have hma3_lt : u3_0.toNat + 2 ^ 64 * ((Limbs6.mk u3_1 u3_2 u3_3 u3_4 u3_5 u3_6).toNat + 2 ^ 384 * u3_7.toNat) < 2 ^ 448 + 2 ^ 384 := by
    have hnat : u3_0.toNat + 2 ^ 64 * ((Limbs6.mk u3_1 u3_2 u3_3 u3_4 u3_5 u3_6).toNat + 2 ^ 384 * u3_7.toNat) =
        ((Limbs6.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5).toNat + 2 ^ 384 * r2_6.toNat) + a.toNat * b.l3.toNat := by exact_mod_cast hma3
    rw [hnat]; exact ord_mulacc7_bound a b.l3 hS2_lt
  refine step_ord_word_red (k := 176)
    (rx := .X20) (a1 := .X21) (a2 := .X22) (a3 := .X23) (a4 := .X24) (a5 := .X16) (a6 := .X17) (a7 := .X19)
    (t0 := .X10) (t1 := .X11) (t2 := .X12) (t3 := .X13) (t4 := .X14)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g3a.getXReg .X25).toBitVec = nC0; rw [ho3a .X25 (by simp)]; exact hg2_25)
    (by change (g3a.getXReg .X26).toBitVec = nC1; rw [ho3a .X26 (by simp)]; exact hg2_26)
    (by change (g3a.getXReg .X27).toBitVec = nC2; rw [ho3a .X27 (by simp)]; exact hg2_27)
    (by change (g3a.getXReg .X28).toBitVec = nK_bv; rw [ho3a .X28 (by simp)]; exact hg2_28)
    (by dsimp only; rw [hu3_0, hu3_1, hu3_2, hu3_3, hu3_4, hu3_5, hu3_6, hu3_7]
        exact lt_trans (ord_red_bound_mul _ hma3_lt) (by norm_num))
    fun r3_0 r3_1 r3_2 r3_3 r3_4 r3_5 r3_6 g3 _ hred3 hr3_0 hr3_1 hr3_2 hr3_3 hr3_4 hr3_5 hr3_6 hx20_3 hsp3 ho3 => ?_
  dsimp only at hred3
  rw [hu3_0, hu3_1, hu3_2, hu3_3, hu3_4, hu3_5, hu3_6, hu3_7] at hred3
  have hS3_lt : (Limbs6.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5).toNat + 2 ^ 384 * r3_6.toNat < 2 * 2 ^ 384 :=
    ord_red_out_lt_2R _ hma3_lt hred3
  let m3 := u3_0 * nK_bv
  -- Round 4: mulacc7 (195..222) + ord_word_red (223..241)
  have hg3_arg : ArgLimbs g3 = a := by
    dsimp only [ArgLimbs]
    have h4 : g3.getXReg .X4 = g2.getXReg .X4 := by rw [ho3 .X4 (by simp), ho3a .X4 (by simp)]
    have h5 : g3.getXReg .X5 = g2.getXReg .X5 := by rw [ho3 .X5 (by simp), ho3a .X5 (by simp)]
    have h6 : g3.getXReg .X6 = g2.getXReg .X6 := by rw [ho3 .X6 (by simp), ho3a .X6 (by simp)]
    have h7 : g3.getXReg .X7 = g2.getXReg .X7 := by rw [ho3 .X7 (by simp), ho3a .X7 (by simp)]
    have h8 : g3.getXReg .X8 = g2.getXReg .X8 := by rw [ho3 .X8 (by simp), ho3a .X8 (by simp)]
    have h9 : g3.getXReg .X9 = g2.getXReg .X9 := by rw [ho3 .X9 (by simp), ho3a .X9 (by simp)]
    dsimp only [Reg64s.getXReg] at h4 h5 h6 h7 h8 h9
    rw [h4, h5, h6, h7, h8, h9]; exact hg2_arg
  have hg3_x2 : g3.X2 = t.regs.X2 := by change g3.getXReg .X2 = t.regs.X2; rw [ho3 .X2 (by simp), ho3a .X2 (by simp)]; exact hg2_x2
  have hg3_25 : g3.X25.toBitVec = nC0 := by change (g3.getXReg .X25).toBitVec = nC0; rw [ho3 .X25 (by simp), ho3a .X25 (by simp)]; exact hg2_25
  have hg3_26 : g3.X26.toBitVec = nC1 := by change (g3.getXReg .X26).toBitVec = nC1; rw [ho3 .X26 (by simp), ho3a .X26 (by simp)]; exact hg2_26
  have hg3_27 : g3.X27.toBitVec = nC2 := by change (g3.getXReg .X27).toBitVec = nC2; rw [ho3 .X27 (by simp), ho3a .X27 (by simp)]; exact hg2_27
  have hg3_28 : g3.X28.toBitVec = nK_bv := by change (g3.getXReg .X28).toBitVec = nK_bv; rw [ho3 .X28 (by simp), ho3a .X28 (by simp)]; exact hg2_28
  refine step_ord_mulacc7 (k := 195) (a0 := .X21) (a1 := .X22) (a2 := .X23) (a3 := .X24)
    (a4 := .X16) (a5 := .X17) (a6 := .X19) (a7 := .X20) (bOff := 32)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    hg3_arg hx20_3 (by dsimp only; rw [hr3_0, hr3_1, hr3_2, hr3_3, hr3_4, hr3_5, hr3_6]; exact hS3_lt)
    (by dsimp only; rw [hg3_x2, show (32 : Int64).toBitVec = 32#64 from rfl]; dsimp only [Limbs6At] at hm1_b; ecancel using hm1_b)
    fun u4_0 u4_1 u4_2 u4_3 u4_4 u4_5 u4_6 u4_7 g4a _ hma4 hu4_0 hu4_1 hu4_2 hu4_3 hu4_4 hu4_5 hu4_6 hu4_7 hsp4a ho4a => ?_
  dsimp only at hma4
  rw [hr3_0, hr3_1, hr3_2, hr3_3, hr3_4, hr3_5, hr3_6] at hma4
  have hma4_lt : u4_0.toNat + 2 ^ 64 * ((Limbs6.mk u4_1 u4_2 u4_3 u4_4 u4_5 u4_6).toNat + 2 ^ 384 * u4_7.toNat) < 2 ^ 448 + 2 ^ 384 := by
    have hnat : u4_0.toNat + 2 ^ 64 * ((Limbs6.mk u4_1 u4_2 u4_3 u4_4 u4_5 u4_6).toNat + 2 ^ 384 * u4_7.toNat) =
        ((Limbs6.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5).toNat + 2 ^ 384 * r3_6.toNat) + a.toNat * b.l4.toNat := by exact_mod_cast hma4
    rw [hnat]; exact ord_mulacc7_bound a b.l4 hS3_lt
  refine step_ord_word_red (k := 223)
    (rx := .X21) (a1 := .X22) (a2 := .X23) (a3 := .X24) (a4 := .X16) (a5 := .X17) (a6 := .X19) (a7 := .X20)
    (t0 := .X10) (t1 := .X11) (t2 := .X12) (t3 := .X13) (t4 := .X14)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g4a.getXReg .X25).toBitVec = nC0; rw [ho4a .X25 (by simp)]; exact hg3_25)
    (by change (g4a.getXReg .X26).toBitVec = nC1; rw [ho4a .X26 (by simp)]; exact hg3_26)
    (by change (g4a.getXReg .X27).toBitVec = nC2; rw [ho4a .X27 (by simp)]; exact hg3_27)
    (by change (g4a.getXReg .X28).toBitVec = nK_bv; rw [ho4a .X28 (by simp)]; exact hg3_28)
    (by dsimp only; rw [hu4_0, hu4_1, hu4_2, hu4_3, hu4_4, hu4_5, hu4_6, hu4_7]
        exact lt_trans (ord_red_bound_mul _ hma4_lt) (by norm_num))
    fun r4_0 r4_1 r4_2 r4_3 r4_4 r4_5 r4_6 g4 _ hred4 hr4_0 hr4_1 hr4_2 hr4_3 hr4_4 hr4_5 hr4_6 hx21_4 hsp4 ho4 => ?_
  dsimp only at hred4
  rw [hu4_0, hu4_1, hu4_2, hu4_3, hu4_4, hu4_5, hu4_6, hu4_7] at hred4
  have hS4_lt : (Limbs6.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5).toNat + 2 ^ 384 * r4_6.toNat < 2 * 2 ^ 384 :=
    ord_red_out_lt_2R _ hma4_lt hred4
  let m4 := u4_0 * nK_bv
  -- Round 5: mulacc7 (242..269) + ord_word_red (270..288)
  have hg4_arg : ArgLimbs g4 = a := by
    dsimp only [ArgLimbs]
    have h4 : g4.getXReg .X4 = g3.getXReg .X4 := by rw [ho4 .X4 (by simp), ho4a .X4 (by simp)]
    have h5 : g4.getXReg .X5 = g3.getXReg .X5 := by rw [ho4 .X5 (by simp), ho4a .X5 (by simp)]
    have h6 : g4.getXReg .X6 = g3.getXReg .X6 := by rw [ho4 .X6 (by simp), ho4a .X6 (by simp)]
    have h7 : g4.getXReg .X7 = g3.getXReg .X7 := by rw [ho4 .X7 (by simp), ho4a .X7 (by simp)]
    have h8 : g4.getXReg .X8 = g3.getXReg .X8 := by rw [ho4 .X8 (by simp), ho4a .X8 (by simp)]
    have h9 : g4.getXReg .X9 = g3.getXReg .X9 := by rw [ho4 .X9 (by simp), ho4a .X9 (by simp)]
    dsimp only [Reg64s.getXReg] at h4 h5 h6 h7 h8 h9
    rw [h4, h5, h6, h7, h8, h9]; exact hg3_arg
  have hg4_x2 : g4.X2 = t.regs.X2 := by change g4.getXReg .X2 = t.regs.X2; rw [ho4 .X2 (by simp), ho4a .X2 (by simp)]; exact hg3_x2
  have hg4_25 : g4.X25.toBitVec = nC0 := by change (g4.getXReg .X25).toBitVec = nC0; rw [ho4 .X25 (by simp), ho4a .X25 (by simp)]; exact hg3_25
  have hg4_26 : g4.X26.toBitVec = nC1 := by change (g4.getXReg .X26).toBitVec = nC1; rw [ho4 .X26 (by simp), ho4a .X26 (by simp)]; exact hg3_26
  have hg4_27 : g4.X27.toBitVec = nC2 := by change (g4.getXReg .X27).toBitVec = nC2; rw [ho4 .X27 (by simp), ho4a .X27 (by simp)]; exact hg3_27
  have hg4_28 : g4.X28.toBitVec = nK_bv := by change (g4.getXReg .X28).toBitVec = nK_bv; rw [ho4 .X28 (by simp), ho4a .X28 (by simp)]; exact hg3_28
  refine step_ord_mulacc7 (k := 242) (a0 := .X22) (a1 := .X23) (a2 := .X24) (a3 := .X16)
    (a4 := .X17) (a5 := .X19) (a6 := .X20) (a7 := .X21) (bOff := 40)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    hg4_arg hx21_4 (by dsimp only; rw [hr4_0, hr4_1, hr4_2, hr4_3, hr4_4, hr4_5, hr4_6]; exact hS4_lt)
    (by dsimp only; rw [hg4_x2, show (40 : Int64).toBitVec = 40#64 from rfl]; dsimp only [Limbs6At] at hm1_b; ecancel using hm1_b)
    fun u5_0 u5_1 u5_2 u5_3 u5_4 u5_5 u5_6 u5_7 g5a _ hma5 hu5_0 hu5_1 hu5_2 hu5_3 hu5_4 hu5_5 hu5_6 hu5_7 hsp5a ho5a => ?_
  dsimp only at hma5
  rw [hr4_0, hr4_1, hr4_2, hr4_3, hr4_4, hr4_5, hr4_6] at hma5
  have hma5_lt : u5_0.toNat + 2 ^ 64 * ((Limbs6.mk u5_1 u5_2 u5_3 u5_4 u5_5 u5_6).toNat + 2 ^ 384 * u5_7.toNat) < 2 ^ 448 + 2 ^ 384 := by
    have hnat : u5_0.toNat + 2 ^ 64 * ((Limbs6.mk u5_1 u5_2 u5_3 u5_4 u5_5 u5_6).toNat + 2 ^ 384 * u5_7.toNat) =
        ((Limbs6.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5).toNat + 2 ^ 384 * r4_6.toNat) + a.toNat * b.l5.toNat := by exact_mod_cast hma5
    rw [hnat]; exact ord_mulacc7_bound a b.l5 hS4_lt
  refine step_ord_word_red (k := 270)
    (rx := .X22) (a1 := .X23) (a2 := .X24) (a3 := .X16) (a4 := .X17) (a5 := .X19) (a6 := .X20) (a7 := .X21)
    (t0 := .X10) (t1 := .X11) (t2 := .X12) (t3 := .X13) (t4 := .X14)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g5a.getXReg .X25).toBitVec = nC0; rw [ho5a .X25 (by simp)]; exact hg4_25)
    (by change (g5a.getXReg .X26).toBitVec = nC1; rw [ho5a .X26 (by simp)]; exact hg4_26)
    (by change (g5a.getXReg .X27).toBitVec = nC2; rw [ho5a .X27 (by simp)]; exact hg4_27)
    (by change (g5a.getXReg .X28).toBitVec = nK_bv; rw [ho5a .X28 (by simp)]; exact hg4_28)
    (by dsimp only; rw [hu5_0, hu5_1, hu5_2, hu5_3, hu5_4, hu5_5, hu5_6, hu5_7]
        exact lt_trans (ord_red_bound_mul _ hma5_lt) (by norm_num))
    fun r5_0 r5_1 r5_2 r5_3 r5_4 r5_5 r5_6 g5 _ hred5 hr5_0 hr5_1 hr5_2 hr5_3 hr5_4 hr5_5 hr5_6 _ hsp5 ho5 => ?_
  dsimp only at hred5
  rw [hu5_0, hu5_1, hu5_2, hu5_3, hu5_4, hu5_5, hu5_6, hu5_7] at hred5
  let m5 := u5_0 * nK_bv
  let M : Limbs6 := ⟨m0, m1, m2, m3, m4, m5⟩
  let S5 : ℕ := (Limbs6.mk r5_0 r5_1 r5_2 r5_3 r5_4 r5_5).toNat + 2 ^ 384 * r5_6.toNat
  have hmont_all : 2 ^ 384 * (S5 : ℤ) = ((a.toNat * b.toNat : ℕ) : ℤ) + (M.toNat : ℤ) * (n : ℤ) := by
    have hcomb := ord_mont6_combine (a.toNat : ℤ)
      b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat b.l4.toNat b.l5.toNat
      m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat m5.toNat
      (((Limbs6.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5).toNat + 2 ^ 384 * r0_6.toNat : ℕ) : ℤ)
      (((Limbs6.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5).toNat + 2 ^ 384 * r1_6.toNat : ℕ) : ℤ)
      (((Limbs6.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5).toNat + 2 ^ 384 * r2_6.toNat : ℕ) : ℤ)
      (((Limbs6.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5).toNat + 2 ^ 384 * r3_6.toNat : ℕ) : ℤ)
      (((Limbs6.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5).toNat + 2 ^ 384 * r4_6.toNat : ℕ) : ℤ)
      (S5 : ℤ)
      ((u1_0.toNat + 2 ^ 64 * ((Limbs6.mk u1_1 u1_2 u1_3 u1_4 u1_5 u1_6).toNat + 2 ^ 384 * u1_7.toNat) : ℕ) : ℤ)
      ((u2_0.toNat + 2 ^ 64 * ((Limbs6.mk u2_1 u2_2 u2_3 u2_4 u2_5 u2_6).toNat + 2 ^ 384 * u2_7.toNat) : ℕ) : ℤ)
      ((u3_0.toNat + 2 ^ 64 * ((Limbs6.mk u3_1 u3_2 u3_3 u3_4 u3_5 u3_6).toNat + 2 ^ 384 * u3_7.toNat) : ℕ) : ℤ)
      ((u4_0.toNat + 2 ^ 64 * ((Limbs6.mk u4_1 u4_2 u4_3 u4_4 u4_5 u4_6).toNat + 2 ^ 384 * u4_7.toNat) : ℕ) : ℤ)
      ((u5_0.toNat + 2 ^ 64 * ((Limbs6.mk u5_1 u5_2 u5_3 u5_4 u5_5 u5_6).toNat + 2 ^ 384 * u5_7.toNat) : ℕ) : ℤ)
      (n : ℤ)
      hS0_eq hma1 hred1 hma2 hred2 hma3 hred3 hma4 hred4 hma5 hred5
    simpa only [Nat.cast_mul, M, Limbs6.toNat, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hcomb
  have hS5_lt : S5 < 2 * n := ord_final_lt_two_n (ord_mul_lt_n_mul_R ha hb) M.toNat_lt hmont_all
  -- Conditional add `nC` (offsets 289..301)
  refine step_ord_cond_add_nC (k := 289)
    (u0 := .X23) (u1 := .X24) (u2 := .X16) (u3 := .X17) (u4 := .X19) (u5 := .X20) (u6 := .X21)
    (t0 := .X10) (t1 := .X11) (t2 := .X12) (t3 := .X13) (t4 := .X14) (t5 := .X15)
    (d0 := .X23) (d1 := .X24) (d2 := .X16) (d3 := .X17) (d4 := .X19) (d5 := .X20)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g5.getXReg .X25).toBitVec = nC0; rw [ho5 .X25 (by simp), ho5a .X25 (by simp)]; exact hg4_25)
    (by change (g5.getXReg .X26).toBitVec = nC1; rw [ho5 .X26 (by simp), ho5a .X26 (by simp)]; exact hg4_26)
    (by change (g5.getXReg .X27).toBitVec = nC2; rw [ho5 .X27 (by simp), ho5a .X27 (by simp)]; exact hg4_27)
    (by dsimp only; rw [hr5_0, hr5_1, hr5_2, hr5_3, hr5_4, hr5_5, hr5_6]; exact hS5_lt)
    fun res lo g6 _ hcan hres hd0 hd1 hd2 hd3 hd4 hd5 hsp6 ho6 => ?_
  dsimp only at hres
  rw [hr5_0, hr5_1, hr5_2, hr5_3, hr5_4, hr5_5, hr5_6] at hres
  have hx0_6 : g6.X0 = t.regs.X0 := by
    change g6.getXReg .X0 = t.regs.X0
    rw [ho6 .X0 (by simp), ho5 .X0 (by simp), ho5a .X0 (by simp),
        ho4 .X0 (by simp), ho4a .X0 (by simp), ho3 .X0 (by simp), ho3a .X0 (by simp),
        ho2 .X0 (by simp), ho2a .X0 (by simp), ho1 .X0 (by simp), ho1a .X0 (by simp),
        ho0 .X0 (by simp), hgr0_o .X0 (by simp)]
    dsimp only [Reg64s.getXReg]; rw [hgs_x0, hr1]; simp_xreg_fast
  have h30_6 : g6.X30 = t.regs.X30 := by
    change g6.getXReg .X30 = t.regs.X30
    rw [ho6 .X30 (by simp), ho5 .X30 (by simp), ho5a .X30 (by simp),
        ho4 .X30 (by simp), ho4a .X30 (by simp), ho3 .X30 (by simp), ho3a .X30 (by simp),
        ho2 .X30 (by simp), ho2a .X30 (by simp), ho1 .X30 (by simp), ho1a .X30 (by simp),
        ho0 .X30 (by simp), hgr0_o .X30 (by simp)]
    dsimp only [Reg64s.getXReg]; rw [hgs_x30, hr1]; simp_xreg_fast
  have hsp6_s : g6.SP.toBitVec = t.regs.SP.toBitVec - 96#64 := by
    have hsp_all : g6.SP = s1.regs.SP :=
      hsp6.trans (hsp5.trans (hsp5a.trans (hsp4.trans (hsp4a.trans (hsp3.trans (hsp3a.trans
        (hsp2.trans (hsp2a.trans (hsp1.trans (hsp1a.trans (hsp0.trans (hgr0_sp.trans hgs_sp))))))))))))
    rw [hsp_all, hr1]; simp_xreg_fast
  have hm1_out : s1.dmem =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ (Ssave ⋆ OrdConstsAt lordc.toBitVec ⋆ R_out) := by
    have h1 := sep_lift (fun _ h => hPout _ h) (by ecancel using hm1)
    dsimp only [Ssave]; ecancel using h1
  -- Store result to `[x0]` (offsets 302..304) and epilogue (offsets 305..311)
  refine step_stp6_reg (k := 302) rfl rfl rfl (old := old)
    (by dsimp only [Reg64s.getXReg]; rw [hx0_6, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact hm1_out)
    fun m_fin hm_fin => ?_
  rw [hd0, hd1, hd2, hd3, hd4, hd5] at hm_fin
  dsimp only [Reg64s.getXReg] at hm_fin
  rw [hx0_6, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm_fin
  kret (restore96EpilogueOrd_spec L ra t.regs.X29.toBitVec t.regs.X30.toBitVec
    t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
    t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec t.regs.X26.toBitVec
    t.regs.X27.toBitVec t.regs.X28.toBitVec
    (OrdConstsAt lordc.toBitVec ⋆ Limbs6At t.regs.X0.toBitVec res ⋆ R_out))
    (by refine ⟨by dsimp only [EntryAligned]; rw [hsp6_s]; exact aligned16_sub hsp (by decide),
          by rw [h30_6]; exact hlr, ?_⟩
        rw [hsp6_s]; dsimp only [Ssave] at hm_fin; ecancel using hm_fin)
  rintro s_end ⟨hsp_e, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hv_e, hm_e⟩
  refine ⟨rfl, res, hcan, ord_mont_toFqMont hmont_all hres,
    ⟨⟨by rw [hsp_e, hsp6_s]; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       UInt64.eq_of_toBitVec_eq h25, UInt64.eq_of_toBitVec_eq h26,
       UInt64.eq_of_toBitVec_eq h27, UInt64.eq_of_toBitVec_eq h28,
       UInt64.eq_of_toBitVec_eq h29⟩,
      by rw [hsp6_s] at hm_e; dsimp only [Reserve]; ecancel using hm_e⟩,
     by dsimp only [SavedVRegs]; rw [hv_e, hv1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

end P384.OrdMulMont
