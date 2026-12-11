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

namespace P384.OrdSqrMont

/-! ### Squaring body inside `.Loop_ord_sqr` (offsets `18..110`) -/

private theorem step_ord_sqr_row0 {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hk : ∀ (r1 r2 r3 r4 r5 r6 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      (r1.toNat : ℤ) + 2 ^ 64 * (r2.toNat : ℤ) + 2 ^ 128 * (r3.toNat : ℤ) +
        2 ^ 192 * (r4.toNat : ℤ) + 2 ^ 256 * (r5.toNat : ℤ) + 2 ^ 320 * (r6.toNat : ℤ) =
        (a.l0.toNat : ℤ) * ((a.l1.toNat : ℤ) + 2 ^ 64 * (a.l2.toNat : ℤ) +
          2 ^ 128 * (a.l3.toNat : ℤ) + 2 ^ 192 * (a.l4.toNat : ℤ) + 2 ^ 256 * (a.l5.toNat : ℤ)) →
      g.X11.toBitVec = r1 → g.X12.toBitVec = r2 → g.X13.toBitVec = r3 →
      g.X14.toBitVec = r4 → g.X15.toBitVec = r5 → g.X16.toBitVec = r6 →
      ArgLimbs g = a →
      (∀ r : XReg, r ∈ [.X0, .X2, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 33⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 18⟩ := by
  have ha0 : s.regs.X4.toBitVec = a.l0 := by rw [← ha]; rfl
  have ha1 : s.regs.X5.toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 18) rfl ?_; refine step_umulh (k := 19) rfl ?_
  refine step_mul (k := 20) rfl ?_; refine step_umulh (k := 21) rfl ?_
  refine step_adds_rr (k := 22) rfl fun r2 c0 st0 _ hst0 hr2 => ?_
  refine step_mul (k := 23) rfl ?_; refine step_umulh (k := 24) rfl ?_
  refine step_adcs_rr (k := 25) rfl fun r3 c1 st1 hst1 hr3 => ?_
  refine step_mul (k := 26) rfl ?_; refine step_umulh (k := 27) rfl ?_
  refine step_adcs_rr (k := 28) rfl fun r4 c2 st2 hst2 hr4 => ?_
  refine step_mul (k := 29) rfl ?_; refine step_umulh (k := 30) rfl ?_
  refine step_adcs_rr (k := 31) rfl fun r5 c3 st3 hst3 hr5 => ?_
  refine step_adc_rr (k := 32) rfl fun r6 c4 _ hr6 => ?_
  try dsimp only [Reg64s.getXReg] at hr2 hr3 hr4 hr5 hr6
  simp only [ha0, ha1, ha2, ha3, ha4, ha5] at hr2 hr3 hr4 hr5 hr6
  rw [hst0] at hr3; rw [hst1] at hr4; rw [hst2] at hr5; rw [hst3] at hr6
  have hm1 := mul64_umulh_eq a.l0 a.l1; have hm2 := mul64_umulh_eq a.l0 a.l2
  have hm3 := mul64_umulh_eq a.l0 a.l3; have hm4 := mul64_umulh_eq a.l0 a.l4
  have hm5 := mul64_umulh_eq a.l0 a.l5
  have hlt : a.l0.toNat * (a.l1.toNat + 2 ^ 64 * a.l2.toNat + 2 ^ 128 * a.l3.toNat +
      2 ^ 192 * a.l4.toNat + 2 ^ 256 * a.l5.toNat) < 2 ^ 384 := by
    have h2 : a.l1.toNat + 2 ^ 64 * a.l2.toNat + 2 ^ 128 * a.l3.toNat +
        2 ^ 192 * a.l4.toNat + 2 ^ 256 * a.l5.toNat < 2 ^ 320 := by
      have := a.l1.isLt; have := a.l2.isLt; have := a.l3.isLt; have := a.l4.isLt; have := a.l5.isLt; omega
    have hmul := Nat.mul_lt_mul'' a.l0.isLt h2
    omega
  have hrow0 : ((a.l0 * a.l1).toNat : ℤ) + 2 ^ 64 * (r2.toNat : ℤ) + 2 ^ 128 * (r3.toNat : ℤ) +
      2 ^ 192 * (r4.toNat : ℤ) + 2 ^ 256 * (r5.toNat : ℤ) + 2 ^ 320 * (r6.toNat : ℤ) =
      (a.l0.toNat : ℤ) * ((a.l1.toNat : ℤ) + 2 ^ 64 * (a.l2.toNat : ℤ) +
        2 ^ 128 * (a.l3.toNat : ℤ) + 2 ^ 192 * (a.l4.toNat : ℤ) + 2 ^ 256 * (a.l5.toNat : ℤ)) := by
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hr6
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [hcin c0] at hr2; rw [hcin c1] at hr3; rw [hcin c2] at hr4; rw [hcin c3] at hr5; rw [hcin c4] at hr6
    have hsum : ((a.l0 * a.l1).toNat : ℤ) + 2 ^ 64 * (r2.toNat : ℤ) + 2 ^ 128 * (r3.toNat : ℤ) +
        2 ^ 192 * (r4.toNat : ℤ) + 2 ^ 256 * (r5.toNat : ℤ) + 2 ^ 320 * (r6.toNat : ℤ) +
        2 ^ 384 * (if c4 then (1 : ℤ) else 0) =
        (a.l0.toNat : ℤ) * ((a.l1.toNat : ℤ) + 2 ^ 64 * (a.l2.toNat : ℤ) +
          2 ^ 128 * (a.l3.toNat : ℤ) + 2 ^ 192 * (a.l4.toNat : ℤ) + 2 ^ 256 * (a.l5.toNat : ℤ)) := by
      linear_combination hm1 + 2 ^ 64 * hm2 + 2 ^ 128 * hm3 + 2 ^ 192 * hm4 + 2 ^ 256 * hm5 +
        2 ^ 64 * hr2 + 2 ^ 128 * hr3 + 2 ^ 192 * hr4 + 2 ^ 256 * hr5 + 2 ^ 320 * hr6
    cases c4
    · simpa only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] using hsum
    · simp only [↓reduceIte, mul_one] at hsum
      have hltZ : (a.l0.toNat : ℤ) * ((a.l1.toNat : ℤ) + 2 ^ 64 * (a.l2.toNat : ℤ) +
          2 ^ 128 * (a.l3.toNat : ℤ) + 2 ^ 192 * (a.l4.toNat : ℤ) + 2 ^ 256 * (a.l5.toNat : ℤ)) < 2 ^ 384 := by
        exact_mod_cast hlt
      linarith [Int.natCast_nonneg (a.l0 * a.l1).toNat, Int.natCast_nonneg r2.toNat,
        Int.natCast_nonneg r3.toNat, Int.natCast_nonneg r4.toNat, Int.natCast_nonneg r5.toNat,
        Int.natCast_nonneg r6.toNat]
  refine hk (a.l0 * a.l1) r2 r3 r4 r5 r6 _ st3 hrow0
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X11_self, setXReg_X11_ne, UInt64.toBitVec_ofBitVec]
        dsimp only [Reg64s.getXReg]; rw [ha0, ha1])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X12_self, setXReg_X12_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X13_self, setXReg_X13_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X14_self, setXReg_X14_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X15_self, setXReg_X15_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X16_self, UInt64.toBitVec_ofBitVec])
    (by dsimp only [ArgLimbs]
        simp (disch := decide) only [setRegOrZr64_reg, setXReg_X4_ne, setXReg_X5_ne, setXReg_X6_ne,
          setXReg_X7_ne, setXReg_X8_ne, setXReg_X9_ne]; exact ha)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne])
    (by simp only [setRegOrZr64_reg, setXReg_SP])

private theorem step_ord_sqr_row1 {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {t3 t4 t5 t6 : BitVec 64} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (ht3 : s.regs.X13.toBitVec = t3) (ht4 : s.regs.X14.toBitVec = t4)
    (ht5 : s.regs.X15.toBitVec = t5) (ht6 : s.regs.X16.toBitVec = t6)
    (hk : ∀ (p3 q4 q5 q6 q7 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      (p3.toNat : ℤ) + 2 ^ 64 * (q4.toNat : ℤ) + 2 ^ 128 * (q5.toNat : ℤ) +
        2 ^ 192 * (q6.toNat : ℤ) + 2 ^ 256 * (q7.toNat : ℤ) =
        (t3.toNat : ℤ) + 2 ^ 64 * (t4.toNat : ℤ) + 2 ^ 128 * (t5.toNat : ℤ) + 2 ^ 192 * (t6.toNat : ℤ) +
        (a.l1.toNat : ℤ) * ((a.l2.toNat : ℤ) + 2 ^ 64 * (a.l3.toNat : ℤ) +
          2 ^ 128 * (a.l4.toNat : ℤ) + 2 ^ 192 * (a.l5.toNat : ℤ)) →
      g.X13.toBitVec = p3 → g.X14.toBitVec = q4 → g.X15.toBitVec = q5 →
      g.X16.toBitVec = q6 → g.X17.toBitVec = q7 →
      g.X11 = s.regs.X11 → g.X12 = s.regs.X12 →
      ArgLimbs g = a →
      (∀ r : XReg, r ∈ [.X0, .X2, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 50⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 33⟩ := by
  have ha1 : s.regs.X5.toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 33) rfl ?_
  refine step_adds_rr (k := 34) rfl fun p3 c10 st10 _ hst10 hp3 => ?_
  refine step_umulh (k := 35) rfl ?_; refine step_mul (k := 36) rfl ?_
  refine step_adcs_rr (k := 37) rfl fun p4 c11 st11 hst11 hp4 => ?_
  refine step_umulh (k := 38) rfl ?_; refine step_mul (k := 39) rfl ?_
  refine step_adcs_rr (k := 40) rfl fun p5 c12 st12 hst12 hp5 => ?_
  refine step_umulh (k := 41) rfl ?_; refine step_mul (k := 42) rfl ?_
  refine step_adcs_rr (k := 43) rfl fun p6 c13 st13 hst13 hp6 => ?_
  refine step_umulh (k := 44) rfl ?_
  refine step_adc_rr (k := 45) rfl fun p7 _ hp7 _ => ?_
  refine step_adds_rr (k := 46) rfl fun q4 d10 st14 _ hst14 hq4 => ?_
  refine step_adcs_rr (k := 47) rfl fun q5 d11 st15 hst15 hq5 => ?_
  refine step_adcs_rr (k := 48) rfl fun q6 d12 st16 hst16 hq6 => ?_
  refine step_adcs_rr (k := 49) rfl fun q7 d13 st17 hst17 hq7 => ?_
  try dsimp only [Reg64s.getXReg] at hp3 hp4 hp5 hp6 hp7 hq4 hq5 hq6 hq7
  simp only [ha1, ha2, ha3, ha4, ha5, ht3, ht4, ht5, ht6] at hp3 hp4 hp5 hp6 hp7 hq4 hq5 hq6 hq7
  rw [hst10] at hp4; rw [hst11] at hp5; rw [hst12] at hp6; rw [hst13] at hp7
  rw [hst14] at hq5; rw [hst15] at hq6; rw [hst16] at hq7
  have hrow1 :
      (p3.toNat : ℤ) + 2 ^ 64 * (q4.toNat : ℤ) + 2 ^ 128 * (q5.toNat : ℤ) +
        2 ^ 192 * (q6.toNat : ℤ) + 2 ^ 256 * (q7.toNat : ℤ) =
        (t3.toNat : ℤ) + 2 ^ 64 * (t4.toNat : ℤ) + 2 ^ 128 * (t5.toNat : ℤ) + 2 ^ 192 * (t6.toNat : ℤ) +
        (a.l1.toNat : ℤ) * ((a.l2.toNat : ℤ) + 2 ^ 64 * (a.l3.toNat : ℤ) +
          2 ^ 128 * (a.l4.toNat : ℤ) + 2 ^ 192 * (a.l5.toNat : ℤ)) := by
    have hm12 := mul64_umulh_eq a.l1 a.l2; have hm13 := mul64_umulh_eq a.l1 a.l3
    have hm14 := mul64_umulh_eq a.l1 a.l4; have hm15 := mul64_umulh_eq a.l1 a.l5
    have hp7n : (p7.toNat : ℤ) = if c13 then 1 else 0 := by rw [hp7]; cases c13 <;> decide
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [hcin c10] at hp3; rw [hcin c11] at hp4; rw [hcin c12] at hp5; rw [hcin c13] at hp6
    rw [hcin d10] at hq4; rw [hcin d11] at hq5; rw [hcin d12] at hq6; rw [hcin d13] at hq7
    have hsum :
        (p3.toNat : ℤ) + 2 ^ 64 * (q4.toNat : ℤ) + 2 ^ 128 * (q5.toNat : ℤ) +
          2 ^ 192 * (q6.toNat : ℤ) + 2 ^ 256 * (q7.toNat : ℤ) +
          2 ^ 320 * (if d13 then (1 : ℤ) else 0) =
        (t3.toNat : ℤ) + 2 ^ 64 * (t4.toNat : ℤ) + 2 ^ 128 * (t5.toNat : ℤ) + 2 ^ 192 * (t6.toNat : ℤ) +
          (a.l1.toNat : ℤ) * ((a.l2.toNat : ℤ) + 2 ^ 64 * (a.l3.toNat : ℤ) +
            2 ^ 128 * (a.l4.toNat : ℤ) + 2 ^ 192 * (a.l5.toNat : ℤ)) := by
      linear_combination hp3 + 2 ^ 64 * (hp4 + hq4) + 2 ^ 128 * (hp5 + hq5) +
        2 ^ 192 * (hp6 + hq6) + 2 ^ 256 * (hp7n + hq7) +
        hm12 + 2 ^ 64 * hm13 + 2 ^ 128 * hm14 + 2 ^ 192 * hm15
    have hlt : t3.toNat + 2 ^ 64 * t4.toNat + 2 ^ 128 * t5.toNat + 2 ^ 192 * t6.toNat +
        a.l1.toNat * (a.l2.toNat + 2 ^ 64 * a.l3.toNat + 2 ^ 128 * a.l4.toNat + 2 ^ 192 * a.l5.toNat) < 2 ^ 320 := by
      have h1 : t3.toNat + 2 ^ 64 * t4.toNat + 2 ^ 128 * t5.toNat + 2 ^ 192 * t6.toNat ≤ 2 ^ 256 - 1 := by
        have := t3.isLt; have := t4.isLt; have := t5.isLt; have := t6.isLt; omega
      have h2 : a.l2.toNat + 2 ^ 64 * a.l3.toNat + 2 ^ 128 * a.l4.toNat + 2 ^ 192 * a.l5.toNat ≤ 2 ^ 256 - 1 := by
        have := a.l2.isLt; have := a.l3.isLt; have := a.l4.isLt; have := a.l5.isLt; omega
      have h3 : a.l1.toNat ≤ 2 ^ 64 - 1 := by have := a.l1.isLt; omega
      have hmul := Nat.mul_le_mul h3 h2
      omega
    cases d13
    · simpa only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] using hsum
    · simp only [↓reduceIte, mul_one] at hsum
      have hltZ : (t3.toNat : ℤ) + 2 ^ 64 * (t4.toNat : ℤ) + 2 ^ 128 * (t5.toNat : ℤ) + 2 ^ 192 * (t6.toNat : ℤ) +
          (a.l1.toNat : ℤ) * ((a.l2.toNat : ℤ) + 2 ^ 64 * (a.l3.toNat : ℤ) +
            2 ^ 128 * (a.l4.toNat : ℤ) + 2 ^ 192 * (a.l5.toNat : ℤ)) < 2 ^ 320 := by exact_mod_cast hlt
      linarith [Int.natCast_nonneg p3.toNat, Int.natCast_nonneg q4.toNat,
        Int.natCast_nonneg q5.toNat, Int.natCast_nonneg q6.toNat, Int.natCast_nonneg q7.toNat]
  refine hk p3 q4 q5 q6 q7 _ st17 hrow1
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X13_self, setXReg_X13_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X14_self, setXReg_X14_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X15_self, setXReg_X15_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X16_self, setXReg_X16_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X17_self, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X11_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X12_ne])
    (by dsimp only [ArgLimbs]
        simp (disch := decide) only [setRegOrZr64_reg, setXReg_X4_ne, setXReg_X5_ne, setXReg_X6_ne,
          setXReg_X7_ne, setXReg_X8_ne, setXReg_X9_ne]; exact ha)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne])
    (by simp only [setRegOrZr64_reg, setXReg_SP])

private theorem step_ord_sqr_row2 {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {q5 q6 q7 : BitVec 64} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hq5 : s.regs.X15.toBitVec = q5) (hq6 : s.regs.X16.toBitVec = q6) (hq7 : s.regs.X17.toBitVec = q7)
    (hk : ∀ (r5 s6 s7 s8 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      (r5.toNat : ℤ) + 2 ^ 64 * (s6.toNat : ℤ) + 2 ^ 128 * (s7.toNat : ℤ) + 2 ^ 192 * (s8.toNat : ℤ) =
        (q5.toNat : ℤ) + 2 ^ 64 * (q6.toNat : ℤ) + 2 ^ 128 * (q7.toNat : ℤ) +
        (a.l2.toNat : ℤ) * ((a.l3.toNat : ℤ) + 2 ^ 64 * (a.l4.toNat : ℤ) + 2 ^ 128 * (a.l5.toNat : ℤ)) →
      g.X15.toBitVec = r5 → g.X16.toBitVec = s6 → g.X17.toBitVec = s7 → g.X19.toBitVec = s8 →
      g.X11 = s.regs.X11 → g.X12 = s.regs.X12 → g.X13 = s.regs.X13 → g.X14 = s.regs.X14 →
      ArgLimbs g = a →
      (∀ r : XReg, r ∈ [.X0, .X2, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 63⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 50⟩ := by
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 50) rfl ?_
  refine step_adds_rr (k := 51) rfl fun r5 c20 st20 _ hst20 hr5 => ?_
  refine step_umulh (k := 52) rfl ?_; refine step_mul (k := 53) rfl ?_
  refine step_adcs_rr (k := 54) rfl fun r6 c21 st21 hst21 hr6 => ?_
  refine step_umulh (k := 55) rfl ?_; refine step_mul (k := 56) rfl ?_
  refine step_adcs_rr (k := 57) rfl fun r7 c22 st22 hst22 hr7 => ?_
  refine step_umulh (k := 58) rfl ?_
  refine step_adc_rr (k := 59) rfl fun r8 _ hr8 _ => ?_
  refine step_adds_rr (k := 60) rfl fun s6 d20 st23 _ hst23 hs6 => ?_
  refine step_adcs_rr (k := 61) rfl fun s7 d21 st24 hst24 hs7 => ?_
  refine step_adcs_rr (k := 62) rfl fun s8 d22 st25 hst25 hs8 => ?_
  try dsimp only [Reg64s.getXReg] at hr5 hr6 hr7 hr8 hs6 hs7 hs8
  simp only [ha2, ha3, ha4, ha5, hq5, hq6, hq7] at hr5 hr6 hr7 hr8 hs6 hs7 hs8
  rw [hst20] at hr6; rw [hst21] at hr7; rw [hst22] at hr8
  rw [hst23] at hs7; rw [hst24] at hs8
  have hrow2 :
      (r5.toNat : ℤ) + 2 ^ 64 * (s6.toNat : ℤ) + 2 ^ 128 * (s7.toNat : ℤ) + 2 ^ 192 * (s8.toNat : ℤ) =
        (q5.toNat : ℤ) + 2 ^ 64 * (q6.toNat : ℤ) + 2 ^ 128 * (q7.toNat : ℤ) +
        (a.l2.toNat : ℤ) * ((a.l3.toNat : ℤ) + 2 ^ 64 * (a.l4.toNat : ℤ) + 2 ^ 128 * (a.l5.toNat : ℤ)) := by
    have hm23 := mul64_umulh_eq a.l2 a.l3; have hm24 := mul64_umulh_eq a.l2 a.l4
    have hm25 := mul64_umulh_eq a.l2 a.l5
    have hr8n : (r8.toNat : ℤ) = if c22 then 1 else 0 := by rw [hr8]; cases c22 <;> decide
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [hcin c20] at hr5; rw [hcin c21] at hr6; rw [hcin c22] at hr7
    rw [hcin d20] at hs6; rw [hcin d21] at hs7; rw [hcin d22] at hs8
    have hsum :
        (r5.toNat : ℤ) + 2 ^ 64 * (s6.toNat : ℤ) + 2 ^ 128 * (s7.toNat : ℤ) + 2 ^ 192 * (s8.toNat : ℤ) +
          2 ^ 256 * (if d22 then (1 : ℤ) else 0) =
        (q5.toNat : ℤ) + 2 ^ 64 * (q6.toNat : ℤ) + 2 ^ 128 * (q7.toNat : ℤ) +
          (a.l2.toNat : ℤ) * ((a.l3.toNat : ℤ) + 2 ^ 64 * (a.l4.toNat : ℤ) + 2 ^ 128 * (a.l5.toNat : ℤ)) := by
      linear_combination hr5 + 2 ^ 64 * (hr6 + hs6) + 2 ^ 128 * (hr7 + hs7) + 2 ^ 192 * (hr8n + hs8) +
        hm23 + 2 ^ 64 * hm24 + 2 ^ 128 * hm25
    have hlt : q5.toNat + 2 ^ 64 * q6.toNat + 2 ^ 128 * q7.toNat +
        a.l2.toNat * (a.l3.toNat + 2 ^ 64 * a.l4.toNat + 2 ^ 128 * a.l5.toNat) < 2 ^ 256 := by
      have h1 : q5.toNat + 2 ^ 64 * q6.toNat + 2 ^ 128 * q7.toNat ≤ 2 ^ 192 - 1 := by
        have := q5.isLt; have := q6.isLt; have := q7.isLt; omega
      have h2 : a.l3.toNat + 2 ^ 64 * a.l4.toNat + 2 ^ 128 * a.l5.toNat ≤ 2 ^ 192 - 1 := by
        have := a.l3.isLt; have := a.l4.isLt; have := a.l5.isLt; omega
      have h3 : a.l2.toNat ≤ 2 ^ 64 - 1 := by have := a.l2.isLt; omega
      have hmul := Nat.mul_le_mul h3 h2
      omega
    cases d22
    · simpa only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] using hsum
    · simp only [↓reduceIte, mul_one] at hsum
      have hltZ : (q5.toNat : ℤ) + 2 ^ 64 * (q6.toNat : ℤ) + 2 ^ 128 * (q7.toNat : ℤ) +
          (a.l2.toNat : ℤ) * ((a.l3.toNat : ℤ) + 2 ^ 64 * (a.l4.toNat : ℤ) + 2 ^ 128 * (a.l5.toNat : ℤ)) < 2 ^ 256 := by
        exact_mod_cast hlt
      linarith [Int.natCast_nonneg r5.toNat, Int.natCast_nonneg s6.toNat,
        Int.natCast_nonneg s7.toNat, Int.natCast_nonneg s8.toNat]
  refine hk r5 s6 s7 s8 _ st25 hrow2
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X15_self, setXReg_X15_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X16_self, setXReg_X16_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X17_self, setXReg_X17_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X19_self, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X11_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X12_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X13_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X14_ne])
    (by dsimp only [ArgLimbs]
        simp (disch := decide) only [setRegOrZr64_reg, setXReg_X4_ne, setXReg_X5_ne, setXReg_X6_ne,
          setXReg_X7_ne, setXReg_X8_ne, setXReg_X9_ne]; exact ha)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne])
    (by simp only [setRegOrZr64_reg, setXReg_SP])

private theorem step_ord_sqr_row3 {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {s7 s8 : BitVec 64} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hs7 : s.regs.X17.toBitVec = s7) (hs8 : s.regs.X19.toBitVec = s8)
    (hk : ∀ (u7 v8 v9 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      (u7.toNat : ℤ) + 2 ^ 64 * (v8.toNat : ℤ) + 2 ^ 128 * (v9.toNat : ℤ) =
        (s7.toNat : ℤ) + 2 ^ 64 * (s8.toNat : ℤ) +
        (a.l3.toNat : ℤ) * ((a.l4.toNat : ℤ) + 2 ^ 64 * (a.l5.toNat : ℤ)) →
      g.X17.toBitVec = u7 → g.X19.toBitVec = v8 → g.X20.toBitVec = v9 →
      g.X11 = s.regs.X11 → g.X12 = s.regs.X12 → g.X13 = s.regs.X13 →
      g.X14 = s.regs.X14 → g.X15 = s.regs.X15 → g.X16 = s.regs.X16 →
      ArgLimbs g = a →
      (∀ r : XReg, r ∈ [.X0, .X2, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 72⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 63⟩ := by
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 63) rfl ?_
  refine step_adds_rr (k := 64) rfl fun u7 c30 st30 _ hst30 hu7 => ?_
  refine step_umulh (k := 65) rfl ?_; refine step_mul (k := 66) rfl ?_
  refine step_adcs_rr (k := 67) rfl fun u8 c31 st31 hst31 hu8 => ?_
  refine step_umulh (k := 68) rfl ?_
  refine step_adc_rr (k := 69) rfl fun u9 _ hu9 _ => ?_
  refine step_adds_rr (k := 70) rfl fun v8 d30 st32 _ hst32 hv8 => ?_
  refine step_adcs_rr (k := 71) rfl fun v9 d31 st33 hst33 hv9 => ?_
  try dsimp only [Reg64s.getXReg] at hu7 hu8 hu9 hv8 hv9
  simp only [ha3, ha4, ha5, hs7, hs8] at hu7 hu8 hu9 hv8 hv9
  rw [hst30] at hu8; rw [hst31] at hu9; rw [hst32] at hv9
  have hrow3 :
      (u7.toNat : ℤ) + 2 ^ 64 * (v8.toNat : ℤ) + 2 ^ 128 * (v9.toNat : ℤ) =
        (s7.toNat : ℤ) + 2 ^ 64 * (s8.toNat : ℤ) +
        (a.l3.toNat : ℤ) * ((a.l4.toNat : ℤ) + 2 ^ 64 * (a.l5.toNat : ℤ)) := by
    have hm34 := mul64_umulh_eq a.l3 a.l4; have hm35 := mul64_umulh_eq a.l3 a.l5
    have hu9n : (u9.toNat : ℤ) = if c31 then 1 else 0 := by rw [hu9]; cases c31 <;> decide
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [hcin c30] at hu7; rw [hcin c31] at hu8; rw [hcin d30] at hv8; rw [hcin d31] at hv9
    have hsum :
        (u7.toNat : ℤ) + 2 ^ 64 * (v8.toNat : ℤ) + 2 ^ 128 * (v9.toNat : ℤ) +
          2 ^ 192 * (if d31 then (1 : ℤ) else 0) =
        (s7.toNat : ℤ) + 2 ^ 64 * (s8.toNat : ℤ) +
          (a.l3.toNat : ℤ) * ((a.l4.toNat : ℤ) + 2 ^ 64 * (a.l5.toNat : ℤ)) := by
      linear_combination hu7 + 2 ^ 64 * (hu8 + hv8) + 2 ^ 128 * (hu9n + hv9) + hm34 + 2 ^ 64 * hm35
    have hlt : s7.toNat + 2 ^ 64 * s8.toNat + a.l3.toNat * (a.l4.toNat + 2 ^ 64 * a.l5.toNat) < 2 ^ 192 := by
      have h1 : s7.toNat + 2 ^ 64 * s8.toNat ≤ 2 ^ 128 - 1 := by
        have := s7.isLt; have := s8.isLt; omega
      have h2 : a.l4.toNat + 2 ^ 64 * a.l5.toNat ≤ 2 ^ 128 - 1 := by
        have := a.l4.isLt; have := a.l5.isLt; omega
      have h3 : a.l3.toNat ≤ 2 ^ 64 - 1 := by have := a.l3.isLt; omega
      have hmul := Nat.mul_le_mul h3 h2
      omega
    cases d31
    · simpa only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] using hsum
    · simp only [↓reduceIte, mul_one] at hsum
      have hltZ : (s7.toNat : ℤ) + 2 ^ 64 * (s8.toNat : ℤ) +
          (a.l3.toNat : ℤ) * ((a.l4.toNat : ℤ) + 2 ^ 64 * (a.l5.toNat : ℤ)) < 2 ^ 192 := by exact_mod_cast hlt
      linarith [Int.natCast_nonneg u7.toNat, Int.natCast_nonneg v8.toNat, Int.natCast_nonneg v9.toNat]
  refine hk u7 v8 v9 _ st33 hrow3
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X17_self, setXReg_X17_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X19_self, setXReg_X19_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X20_self, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X11_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X12_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X13_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X14_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X15_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X16_ne])
    (by dsimp only [ArgLimbs]
        simp (disch := decide) only [setRegOrZr64_reg, setXReg_X4_ne, setXReg_X5_ne, setXReg_X6_ne,
          setXReg_X7_ne, setXReg_X8_ne, setXReg_X9_ne]; exact ha)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne])
    (by simp only [setRegOrZr64_reg, setXReg_SP])

private theorem step_ord_sqr_row4 {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {v9 : BitVec 64} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hv9 : s.regs.X20.toBitVec = v9)
    (hk : ∀ (w9 w10 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      (w9.toNat : ℤ) + 2 ^ 64 * (w10.toNat : ℤ) = (v9.toNat : ℤ) + (a.l4.toNat : ℤ) * (a.l5.toNat : ℤ) →
      g.X20.toBitVec = w9 → g.X21.toBitVec = w10 →
      g.X11 = s.regs.X11 → g.X12 = s.regs.X12 → g.X13 = s.regs.X13 → g.X14 = s.regs.X14 →
      g.X15 = s.regs.X15 → g.X16 = s.regs.X16 → g.X17 = s.regs.X17 → g.X19 = s.regs.X19 →
      ArgLimbs g = a →
      (∀ r : XReg, r ∈ [.X0, .X2, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 77⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 72⟩ := by
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 72) rfl ?_
  refine step_adds_rr (k := 73) rfl fun w9 c40 st40 _ hst40 hw9 => ?_
  refine step_umulh (k := 74) rfl ?_
  refine step_adc_rr (k := 75) rfl fun w10a _ hw10a _ => ?_
  refine step_adds_rr (k := 76) rfl fun w10 c41 st41 _ hst41 hw10 => ?_
  try dsimp only [Reg64s.getXReg] at hw9 hw10a hw10
  simp only [ha4, ha5, hv9] at hw9 hw10a hw10
  rw [hst40] at hw10a
  have hrow4 : (w9.toNat : ℤ) + 2 ^ 64 * (w10.toNat : ℤ) = (v9.toNat : ℤ) + (a.l4.toNat : ℤ) * (a.l5.toNat : ℤ) := by
    have hm45 := mul64_umulh_eq a.l4 a.l5
    have hw10an : (w10a.toNat : ℤ) = if c40 then 1 else 0 := by rw [hw10a]; cases c40 <;> decide
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [hcin c40] at hw9; rw [hcin c41] at hw10
    have hsum : (w9.toNat : ℤ) + 2 ^ 64 * (w10.toNat : ℤ) + 2 ^ 128 * (if c41 then (1 : ℤ) else 0) =
        (v9.toNat : ℤ) + (a.l4.toNat : ℤ) * (a.l5.toNat : ℤ) := by
      linear_combination hw9 + 2 ^ 64 * (hw10an + hw10) + hm45
    have hlt : v9.toNat + a.l4.toNat * a.l5.toNat < 2 ^ 128 := by
      have h1 : v9.toNat ≤ 2 ^ 64 - 1 := by have := v9.isLt; omega
      have h2 : a.l4.toNat ≤ 2 ^ 64 - 1 := by have := a.l4.isLt; omega
      have h3 : a.l5.toNat ≤ 2 ^ 64 - 1 := by have := a.l5.isLt; omega
      have hmul := Nat.mul_le_mul h2 h3
      omega
    cases c41
    · simpa only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] using hsum
    · simp only [↓reduceIte, mul_one] at hsum
      have hltZ : (v9.toNat : ℤ) + (a.l4.toNat : ℤ) * (a.l5.toNat : ℤ) < 2 ^ 128 := by exact_mod_cast hlt
      linarith [Int.natCast_nonneg w9.toNat, Int.natCast_nonneg w10.toNat]
  refine hk w9 w10 _ st41 hrow4
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X20_self, setXReg_X20_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X21_self, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X11_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X12_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X13_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X14_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X15_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X16_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X17_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X19_ne])
    (by dsimp only [ArgLimbs]
        simp (disch := decide) only [setRegOrZr64_reg, setXReg_X4_ne, setXReg_X5_ne, setXReg_X6_ne,
          setXReg_X7_ne, setXReg_X8_ne, setXReg_X9_ne]; exact ha)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne])
    (by simp only [setRegOrZr64_reg, setXReg_SP])

private theorem step_ord_sqr_double {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : BitVec 64}
    {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hw1 : s.regs.X11.toBitVec = w1) (hw2 : s.regs.X12.toBitVec = w2)
    (hw3 : s.regs.X13.toBitVec = w3) (hw4 : s.regs.X14.toBitVec = w4)
    (hw5 : s.regs.X15.toBitVec = w5) (hw6 : s.regs.X16.toBitVec = w6)
    (hw7 : s.regs.X17.toBitVec = w7) (hw8 : s.regs.X19.toBitVec = w8)
    (hw9 : s.regs.X20.toBitVec = w9) (hw10 : s.regs.X21.toBitVec = w10)
    (hk : ∀ (d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : BitVec 64) (c4 : Bool) (g : Reg64s) (st : StatusFlags),
      (d1.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) + 2 ^ 128 * (d3.toNat : ℤ) +
        2 ^ 192 * (d4.toNat : ℤ) + 2 ^ 256 * (d5.toNat : ℤ) + 2 ^ 320 * (if c4 then (1 : ℤ) else 0) =
        2 * ((w1.toNat : ℤ) + 2 ^ 64 * (w2.toNat : ℤ) + 2 ^ 128 * (w3.toNat : ℤ) +
          2 ^ 192 * (w4.toNat : ℤ) + 2 ^ 256 * (w5.toNat : ℤ)) →
      (d6.toNat : ℤ) + 2 ^ 64 * (d7.toNat : ℤ) + 2 ^ 128 * (d8.toNat : ℤ) +
        2 ^ 192 * (d9.toNat : ℤ) + 2 ^ 256 * (d10.toNat : ℤ) + 2 ^ 320 * (d11.toNat : ℤ) =
        2 * ((w6.toNat : ℤ) + 2 ^ 64 * (w7.toNat : ℤ) + 2 ^ 128 * (w8.toNat : ℤ) +
          2 ^ 192 * (w9.toNat : ℤ) + 2 ^ 256 * (w10.toNat : ℤ)) + (if c4 then (1 : ℤ) else 0) →
      g.X11.toBitVec = d1 → g.X12.toBitVec = d2 → g.X13.toBitVec = d3 →
      g.X14.toBitVec = d4 → g.X15.toBitVec = d5 → g.X16.toBitVec = d6 →
      g.X17.toBitVec = d7 → g.X19.toBitVec = d8 → g.X20.toBitVec = d9 →
      g.X21.toBitVec = d10 → g.X22.toBitVec = d11 →
      ArgLimbs g = a →
      (∀ r : XReg, r ∈ [.X0, .X2, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 88⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 77⟩ := by
  refine step_adds_rr (k := 77) rfl fun d1 c0 st0 _ hst0 hd1 => ?_
  refine step_adcs_rr (k := 78) rfl fun d2 c1 st1 hst1 hd2 => ?_
  refine step_adcs_rr (k := 79) rfl fun d3 c2 st2 hst2 hd3 => ?_
  refine step_adcs_rr (k := 80) rfl fun d4 c3 st3 hst3 hd4 => ?_
  refine step_adcs_rr (k := 81) rfl fun d5 c4 st4 hst4 hd5 => ?_
  refine step_adcs_rr (k := 82) rfl fun d6 c5 st5 hst5 hd6 => ?_
  refine step_adcs_rr (k := 83) rfl fun d7 c6 st6 hst6 hd7 => ?_
  refine step_adcs_rr (k := 84) rfl fun d8 c7 st7 hst7 hd8 => ?_
  refine step_adcs_rr (k := 85) rfl fun d9 c8 st8 hst8 hd9 => ?_
  refine step_adcs_rr (k := 86) rfl fun d10 c9 st9 hst9 hd10 => ?_
  refine step_adc_rr (k := 87) rfl fun d11 _ hd11 _ => ?_
  try dsimp only [Reg64s.getXReg] at hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11
  rw [hw1] at hd1; rw [hw2, hst0] at hd2; rw [hw3, hst1] at hd3; rw [hw4, hst2] at hd4
  rw [hw5, hst3] at hd5; rw [hw6, hst4] at hd6; rw [hw7, hst5] at hd7; rw [hw8, hst6] at hd8
  rw [hw9, hst7] at hd9; rw [hw10, hst8] at hd10; rw [hst9] at hd11
  have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
    fun c => by cases c <;> norm_num
  have hd11n : (d11.toNat : ℤ) = if c9 then 1 else 0 := by rw [hd11]; cases c9 <;> decide
  rw [hcin c0] at hd1; rw [hcin c1] at hd2; rw [hcin c2] at hd3; rw [hcin c3] at hd4; rw [hcin c4] at hd5
  rw [hcin c5] at hd6; rw [hcin c6] at hd7; rw [hcin c7] at hd8; rw [hcin c8] at hd9; rw [hcin c9] at hd10
  have hdbl_lo :
      (d1.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) + 2 ^ 128 * (d3.toNat : ℤ) +
        2 ^ 192 * (d4.toNat : ℤ) + 2 ^ 256 * (d5.toNat : ℤ) + 2 ^ 320 * (if c4 then (1 : ℤ) else 0) =
        2 * ((w1.toNat : ℤ) + 2 ^ 64 * (w2.toNat : ℤ) + 2 ^ 128 * (w3.toNat : ℤ) +
          2 ^ 192 * (w4.toNat : ℤ) + 2 ^ 256 * (w5.toNat : ℤ)) := by
    linear_combination hd1 + 2 ^ 64 * hd2 + 2 ^ 128 * hd3 + 2 ^ 192 * hd4 + 2 ^ 256 * hd5
  have hdbl_hi :
      (d6.toNat : ℤ) + 2 ^ 64 * (d7.toNat : ℤ) + 2 ^ 128 * (d8.toNat : ℤ) +
        2 ^ 192 * (d9.toNat : ℤ) + 2 ^ 256 * (d10.toNat : ℤ) + 2 ^ 320 * (d11.toNat : ℤ) =
        2 * ((w6.toNat : ℤ) + 2 ^ 64 * (w7.toNat : ℤ) + 2 ^ 128 * (w8.toNat : ℤ) +
          2 ^ 192 * (w9.toNat : ℤ) + 2 ^ 256 * (w10.toNat : ℤ)) + (if c4 then (1 : ℤ) else 0) := by
    linear_combination hd6 + 2 ^ 64 * hd7 + 2 ^ 128 * hd8 + 2 ^ 192 * hd9 + 2 ^ 256 * hd10 + 2 ^ 320 * hd11n
  refine hk d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c4 _ st9 hdbl_lo hdbl_hi
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X11_self, setXReg_X11_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X12_self, setXReg_X12_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X13_self, setXReg_X13_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X14_self, setXReg_X14_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X15_self, setXReg_X15_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X16_self, setXReg_X16_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X17_self, setXReg_X17_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X19_self, setXReg_X19_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X20_self, setXReg_X20_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X21_self, setXReg_X21_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X22_self, UInt64.toBitVec_ofBitVec])
    (by dsimp only [ArgLimbs]
        simp (disch := decide) only [setRegOrZr64_reg, setXReg_X4_ne, setXReg_X5_ne, setXReg_X6_ne,
          setXReg_X7_ne, setXReg_X8_ne, setXReg_X9_ne]; exact ha)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne])
    (by simp only [setRegOrZr64_reg, setXReg_SP])

private theorem step_ord_sqr_diag_lo {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {d1 d2 d3 d4 d5 : BitVec 64} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hd1 : s.regs.X11.toBitVec = d1) (hd2 : s.regs.X12.toBitVec = d2)
    (hd3 : s.regs.X13.toBitVec = d3) (hd4 : s.regs.X14.toBitVec = d4)
    (hd5 : s.regs.X15.toBitVec = d5)
    (hk : ∀ (s1 s2 s3 s4 s5 : BitVec 64) (e4 : Bool) (g : Reg64s) (st : StatusFlags),
      st.c = e4 →
      ((a.l0 * a.l0).toNat : ℤ) + 2 ^ 64 * (s1.toNat : ℤ) + 2 ^ 128 * (s2.toNat : ℤ) +
        2 ^ 192 * (s3.toNat : ℤ) + 2 ^ 256 * (s4.toNat : ℤ) + 2 ^ 320 * (s5.toNat : ℤ) +
        2 ^ 384 * (if e4 then (1 : ℤ) else 0) =
        2 ^ 64 * ((d1.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) + 2 ^ 128 * (d3.toNat : ℤ) +
          2 ^ 192 * (d4.toNat : ℤ) + 2 ^ 256 * (d5.toNat : ℤ)) +
        (a.l0.toNat : ℤ) ^ 2 + 2 ^ 128 * (a.l1.toNat : ℤ) ^ 2 + 2 ^ 256 * (a.l2.toNat : ℤ) ^ 2 →
      g.X10.toBitVec = a.l0 * a.l0 →
      g.X11.toBitVec = s1 → g.X12.toBitVec = s2 → g.X13.toBitVec = s3 →
      g.X14.toBitVec = s4 → g.X15.toBitVec = s5 →
      g.X16 = s.regs.X16 → g.X17 = s.regs.X17 → g.X19 = s.regs.X19 →
      g.X20 = s.regs.X20 → g.X21 = s.regs.X21 → g.X22 = s.regs.X22 →
      ArgLimbs g = a →
      (∀ r : XReg, r ∈ [.X0, .X2, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 99⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 88⟩ := by
  have ha0 : s.regs.X4.toBitVec = a.l0 := by rw [← ha]; rfl
  have ha1 : s.regs.X5.toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  refine step_mul (k := 88) rfl ?_; refine step_umulh (k := 89) rfl ?_
  refine step_adds_rr (k := 90) rfl fun s1 e0 ste0 _ hste0 hs1 => ?_
  refine step_mul (k := 91) rfl ?_; refine step_umulh (k := 92) rfl ?_
  refine step_adcs_rr (k := 93) rfl fun s2 e1 ste1 hste1 hs2 => ?_
  refine step_adcs_rr (k := 94) rfl fun s3 e2 ste2 hste2 hs3 => ?_
  refine step_mul (k := 95) rfl ?_; refine step_umulh (k := 96) rfl ?_
  refine step_adcs_rr (k := 97) rfl fun s4 e3 ste3 hste3 hs4 => ?_
  refine step_adcs_rr (k := 98) rfl fun s5 e4 ste4 hste4 hs5 => ?_
  try dsimp only [Reg64s.getXReg] at hs1 hs2 hs3 hs4 hs5
  simp only [ha0, ha1, ha2, hd1, hd2, hd3, hd4, hd5] at hs1 hs2 hs3 hs4 hs5
  rw [hste0] at hs2; rw [hste1] at hs3; rw [hste2] at hs4; rw [hste3] at hs5
  have hdiag_lo :
      ((a.l0 * a.l0).toNat : ℤ) + 2 ^ 64 * (s1.toNat : ℤ) + 2 ^ 128 * (s2.toNat : ℤ) +
        2 ^ 192 * (s3.toNat : ℤ) + 2 ^ 256 * (s4.toNat : ℤ) + 2 ^ 320 * (s5.toNat : ℤ) +
        2 ^ 384 * (if e4 then (1 : ℤ) else 0) =
        2 ^ 64 * ((d1.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) + 2 ^ 128 * (d3.toNat : ℤ) +
          2 ^ 192 * (d4.toNat : ℤ) + 2 ^ 256 * (d5.toNat : ℤ)) +
        (a.l0.toNat : ℤ) ^ 2 + 2 ^ 128 * (a.l1.toNat : ℤ) ^ 2 + 2 ^ 256 * (a.l2.toNat : ℤ) ^ 2 := by
    have h0 := mul64_umulh_eq a.l0 a.l0; have h1 := mul64_umulh_eq a.l1 a.l1
    have h2 := mul64_umulh_eq a.l2 a.l2
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [hcin e0] at hs1; rw [hcin e1] at hs2; rw [hcin e2] at hs3; rw [hcin e3] at hs4; rw [hcin e4] at hs5
    linear_combination h0 + 2 ^ 128 * h1 + 2 ^ 256 * h2 +
      2 ^ 64 * hs1 + 2 ^ 128 * hs2 + 2 ^ 192 * hs3 + 2 ^ 256 * hs4 + 2 ^ 320 * hs5
  refine hk s1 s2 s3 s4 s5 e4 _ ste4 hste4 hdiag_lo
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X10_self, setXReg_X10_ne, UInt64.toBitVec_ofBitVec]
        dsimp only [Reg64s.getXReg]; rw [ha0])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X11_self, setXReg_X11_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X12_self, setXReg_X12_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X13_self, setXReg_X13_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X14_self, setXReg_X14_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X15_self, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X16_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X17_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X19_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X20_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X21_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X22_ne])
    (by dsimp only [ArgLimbs]
        simp (disch := decide) only [setRegOrZr64_reg, setXReg_X4_ne, setXReg_X5_ne, setXReg_X6_ne,
          setXReg_X7_ne, setXReg_X8_ne, setXReg_X9_ne]; exact ha)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne])
    (by simp only [setRegOrZr64_reg, setXReg_SP])

private theorem step_ord_sqr_diag_hi {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {d6 d7 d8 d9 d10 d11 : BitVec 64} {e4 : Bool}
    {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hcf : s.status.c = e4)
    (hd6 : s.regs.X16.toBitVec = d6) (hd7 : s.regs.X17.toBitVec = d7)
    (hd8 : s.regs.X19.toBitVec = d8) (hd9 : s.regs.X20.toBitVec = d9)
    (hd10 : s.regs.X21.toBitVec = d10) (hd11 : s.regs.X22.toBitVec = d11)
    (hk : ∀ (s6 s7 s8 s9 s10 s11 : BitVec 64) (e10 : Bool) (g : Reg64s) (st : StatusFlags),
      (s6.toNat : ℤ) + 2 ^ 64 * (s7.toNat : ℤ) + 2 ^ 128 * (s8.toNat : ℤ) +
        2 ^ 192 * (s9.toNat : ℤ) + 2 ^ 256 * (s10.toNat : ℤ) + 2 ^ 320 * (s11.toNat : ℤ) +
        2 ^ 384 * (if e10 then (1 : ℤ) else 0) =
        ((d6.toNat : ℤ) + 2 ^ 64 * (d7.toNat : ℤ) + 2 ^ 128 * (d8.toNat : ℤ) +
          2 ^ 192 * (d9.toNat : ℤ) + 2 ^ 256 * (d10.toNat : ℤ) + 2 ^ 320 * (d11.toNat : ℤ)) +
        (if e4 then (1 : ℤ) else 0) +
        (a.l3.toNat : ℤ) ^ 2 + 2 ^ 128 * (a.l4.toNat : ℤ) ^ 2 + 2 ^ 256 * (a.l5.toNat : ℤ) ^ 2 →
      g.X10 = s.regs.X10 → g.X11 = s.regs.X11 → g.X12 = s.regs.X12 →
      g.X13 = s.regs.X13 → g.X14 = s.regs.X14 → g.X15 = s.regs.X15 →
      g.X16.toBitVec = s6 → g.X17.toBitVec = s7 → g.X19.toBitVec = s8 →
      g.X20.toBitVec = s9 → g.X21.toBitVec = s10 → g.X22.toBitVec = s11 →
      (∀ r : XReg, r ∈ [.X0, .X2, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 111⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 99⟩ := by
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 99) rfl ?_; refine step_umulh (k := 100) rfl ?_
  refine step_adcs_rr (k := 101) rfl fun s6 e5 ste5 hste5 hs6 => ?_
  refine step_adcs_rr (k := 102) rfl fun s7 e6 ste6 hste6 hs7 => ?_
  refine step_mul (k := 103) rfl ?_; refine step_umulh (k := 104) rfl ?_
  refine step_adcs_rr (k := 105) rfl fun s8 e7 ste7 hste7 hs8 => ?_
  refine step_adcs_rr (k := 106) rfl fun s9 e8 ste8 hste8 hs9 => ?_
  refine step_mul (k := 107) rfl ?_; refine step_umulh (k := 108) rfl ?_
  refine step_adcs_rr (k := 109) rfl fun s10 e9 ste9 hste9 hs10 => ?_
  refine step_adcs_rr (k := 110) rfl fun s11 e10 ste10 hste10 hs11 => ?_
  try dsimp only [Reg64s.getXReg] at hs6 hs7 hs8 hs9 hs10 hs11
  simp only [ha3, ha4, ha5, hd6, hd7, hd8, hd9, hd10, hd11] at hs6 hs7 hs8 hs9 hs10 hs11
  rw [hcf] at hs6; rw [hste5] at hs7; rw [hste6] at hs8; rw [hste7] at hs9; rw [hste8] at hs10; rw [hste9] at hs11
  have hdiag_hi :
      (s6.toNat : ℤ) + 2 ^ 64 * (s7.toNat : ℤ) + 2 ^ 128 * (s8.toNat : ℤ) +
        2 ^ 192 * (s9.toNat : ℤ) + 2 ^ 256 * (s10.toNat : ℤ) + 2 ^ 320 * (s11.toNat : ℤ) +
        2 ^ 384 * (if e10 then (1 : ℤ) else 0) =
        ((d6.toNat : ℤ) + 2 ^ 64 * (d7.toNat : ℤ) + 2 ^ 128 * (d8.toNat : ℤ) +
          2 ^ 192 * (d9.toNat : ℤ) + 2 ^ 256 * (d10.toNat : ℤ) + 2 ^ 320 * (d11.toNat : ℤ)) +
        (if e4 then (1 : ℤ) else 0) +
        (a.l3.toNat : ℤ) ^ 2 + 2 ^ 128 * (a.l4.toNat : ℤ) ^ 2 + 2 ^ 256 * (a.l5.toNat : ℤ) ^ 2 := by
    have h3 := mul64_umulh_eq a.l3 a.l3; have h4 := mul64_umulh_eq a.l4 a.l4
    have h5 := mul64_umulh_eq a.l5 a.l5
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [hcin e5] at hs6; rw [hcin e6] at hs7; rw [hcin e7] at hs8
    rw [hcin e8] at hs9; rw [hcin e9] at hs10; rw [hcin e10] at hs11
    linear_combination h3 + 2 ^ 128 * h4 + 2 ^ 256 * h5 +
      hs6 + 2 ^ 64 * hs7 + 2 ^ 128 * hs8 + 2 ^ 192 * hs9 + 2 ^ 256 * hs10 + 2 ^ 320 * hs11
  refine hk s6 s7 s8 s9 s10 s11 e10 _ ste10 hdiag_hi
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X10_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X11_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X12_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X13_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X14_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X15_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X16_self, setXReg_X16_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X17_self, setXReg_X17_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X19_self, setXReg_X19_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X20_self, setXReg_X20_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X21_self, setXReg_X21_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X22_self, UInt64.toBitVec_ofBitVec])
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne])
    (by simp only [setRegOrZr64_reg, setXReg_SP])

private theorem ord_sqr_schoolbook_combine
    (a0 a1 a2 a3 a4 a5 t1 t2 t3 t4 t5 t6 p3 q4 q5 q6 q7 r5 s6' s7' s8' u7 v8 v9 w9 w10
      d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : ℤ)
    (c4 e4 e10 : Bool)
    (hrow0 : t1 + 2 ^ 64 * t2 + 2 ^ 128 * t3 + 2 ^ 192 * t4 + 2 ^ 256 * t5 + 2 ^ 320 * t6 =
      a0 * (a1 + 2 ^ 64 * a2 + 2 ^ 128 * a3 + 2 ^ 192 * a4 + 2 ^ 256 * a5))
    (hrow1 : p3 + 2 ^ 64 * q4 + 2 ^ 128 * q5 + 2 ^ 192 * q6 + 2 ^ 256 * q7 =
      t3 + 2 ^ 64 * t4 + 2 ^ 128 * t5 + 2 ^ 192 * t6 + a1 * (a2 + 2 ^ 64 * a3 + 2 ^ 128 * a4 + 2 ^ 192 * a5))
    (hrow2 : r5 + 2 ^ 64 * s6' + 2 ^ 128 * s7' + 2 ^ 192 * s8' =
      q5 + 2 ^ 64 * q6 + 2 ^ 128 * q7 + a2 * (a3 + 2 ^ 64 * a4 + 2 ^ 128 * a5))
    (hrow3 : u7 + 2 ^ 64 * v8 + 2 ^ 128 * v9 = s7' + 2 ^ 64 * s8' + a3 * (a4 + 2 ^ 64 * a5))
    (hrow4 : w9 + 2 ^ 64 * w10 = v9 + a4 * a5)
    (hdbl_lo : d1 + 2 ^ 64 * d2 + 2 ^ 128 * d3 + 2 ^ 192 * d4 + 2 ^ 256 * d5 + 2 ^ 320 * (if c4 then 1 else 0) =
      2 * (t1 + 2 ^ 64 * t2 + 2 ^ 128 * p3 + 2 ^ 192 * q4 + 2 ^ 256 * r5))
    (hdbl_hi : d6 + 2 ^ 64 * d7 + 2 ^ 128 * d8 + 2 ^ 192 * d9 + 2 ^ 256 * d10 + 2 ^ 320 * d11 =
      2 * (s6' + 2 ^ 64 * u7 + 2 ^ 128 * v8 + 2 ^ 192 * w9 + 2 ^ 256 * w10) + (if c4 then 1 else 0))
    (hdiag_lo : s0 + 2 ^ 64 * s1 + 2 ^ 128 * s2 + 2 ^ 192 * s3 + 2 ^ 256 * s4 + 2 ^ 320 * s5 +
      2 ^ 384 * (if e4 then 1 else 0) =
      2 ^ 64 * (d1 + 2 ^ 64 * d2 + 2 ^ 128 * d3 + 2 ^ 192 * d4 + 2 ^ 256 * d5) +
      a0 ^ 2 + 2 ^ 128 * a1 ^ 2 + 2 ^ 256 * a2 ^ 2)
    (hdiag_hi : s6 + 2 ^ 64 * s7 + 2 ^ 128 * s8 + 2 ^ 192 * s9 + 2 ^ 256 * s10 + 2 ^ 320 * s11 +
      2 ^ 384 * (if e10 then 1 else 0) =
      (d6 + 2 ^ 64 * d7 + 2 ^ 128 * d8 + 2 ^ 192 * d9 + 2 ^ 256 * d10 + 2 ^ 320 * d11) +
      (if e4 then 1 else 0) + a3 ^ 2 + 2 ^ 128 * a4 ^ 2 + 2 ^ 256 * a5 ^ 2) :
    (s0 + 2 ^ 64 * s1 + 2 ^ 128 * s2 + 2 ^ 192 * s3 + 2 ^ 256 * s4 + 2 ^ 320 * s5) +
      2 ^ 384 * (s6 + 2 ^ 64 * s7 + 2 ^ 128 * s8 + 2 ^ 192 * s9 + 2 ^ 256 * s10 + 2 ^ 320 * s11) +
      2 ^ 384 * (2 ^ 384 * (if e10 then 1 else 0)) =
    (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 + 2 ^ 192 * a3 + 2 ^ 256 * a4 + 2 ^ 320 * a5) ^ 2 := by
  have hB2 : ((2 : ℤ) ^ 64) ^ 2 = 2 ^ 128 := by norm_num
  have hB3 : ((2 : ℤ) ^ 64) ^ 3 = 2 ^ 192 := by norm_num
  have hB4 : ((2 : ℤ) ^ 64) ^ 4 = 2 ^ 256 := by norm_num
  have hB5 : ((2 : ℤ) ^ 64) ^ 5 = 2 ^ 320 := by norm_num
  have hB6 : ((2 : ℤ) ^ 64) ^ 6 = 2 ^ 384 := by norm_num
  have hstep : ∀ B : ℤ,
      t1 + B * t2 + B ^ 2 * t3 + B ^ 3 * t4 + B ^ 4 * t5 + B ^ 5 * t6 =
        a0 * (a1 + B * a2 + B ^ 2 * a3 + B ^ 3 * a4 + B ^ 4 * a5) →
      p3 + B * q4 + B ^ 2 * q5 + B ^ 3 * q6 + B ^ 4 * q7 =
        t3 + B * t4 + B ^ 2 * t5 + B ^ 3 * t6 + a1 * (a2 + B * a3 + B ^ 2 * a4 + B ^ 3 * a5) →
      r5 + B * s6' + B ^ 2 * s7' + B ^ 3 * s8' =
        q5 + B * q6 + B ^ 2 * q7 + a2 * (a3 + B * a4 + B ^ 2 * a5) →
      u7 + B * v8 + B ^ 2 * v9 = s7' + B * s8' + a3 * (a4 + B * a5) →
      w9 + B * w10 = v9 + a4 * a5 →
      d1 + B * d2 + B ^ 2 * d3 + B ^ 3 * d4 + B ^ 4 * d5 + B ^ 5 * (if c4 then 1 else 0) =
        2 * (t1 + B * t2 + B ^ 2 * p3 + B ^ 3 * q4 + B ^ 4 * r5) →
      d6 + B * d7 + B ^ 2 * d8 + B ^ 3 * d9 + B ^ 4 * d10 + B ^ 5 * d11 =
        2 * (s6' + B * u7 + B ^ 2 * v8 + B ^ 3 * w9 + B ^ 4 * w10) + (if c4 then 1 else 0) →
      s0 + B * s1 + B ^ 2 * s2 + B ^ 3 * s3 + B ^ 4 * s4 + B ^ 5 * s5 + B ^ 6 * (if e4 then 1 else 0) =
        B * (d1 + B * d2 + B ^ 2 * d3 + B ^ 3 * d4 + B ^ 4 * d5) + a0 ^ 2 + B ^ 2 * a1 ^ 2 + B ^ 4 * a2 ^ 2 →
      s6 + B * s7 + B ^ 2 * s8 + B ^ 3 * s9 + B ^ 4 * s10 + B ^ 5 * s11 + B ^ 6 * (if e10 then 1 else 0) =
        (d6 + B * d7 + B ^ 2 * d8 + B ^ 3 * d9 + B ^ 4 * d10 + B ^ 5 * d11) +
        (if e4 then 1 else 0) + a3 ^ 2 + B ^ 2 * a4 ^ 2 + B ^ 4 * a5 ^ 2 →
      (s0 + B * s1 + B ^ 2 * s2 + B ^ 3 * s3 + B ^ 4 * s4 + B ^ 5 * s5) +
        B ^ 6 * (s6 + B * s7 + B ^ 2 * s8 + B ^ 3 * s9 + B ^ 4 * s10 + B ^ 5 * s11) +
        B ^ 6 * (B ^ 6 * (if e10 then 1 else 0)) =
      (a0 + B * a1 + B ^ 2 * a2 + B ^ 3 * a3 + B ^ 4 * a4 + B ^ 5 * a5) ^ 2 := by
    intro B k0 k1 k2 k3 k4 kdlo kdhi kglo kghi
    linear_combination kglo + B ^ 6 * kghi + B * kdlo + B ^ 6 * kdhi +
      2 * B * k0 + 2 * B ^ 3 * k1 + 2 * B ^ 5 * k2 + 2 * B ^ 7 * k3 + 2 * B ^ 9 * k4
  have hres := hstep (2 ^ 64)
    (by simpa only [hB2, hB3, hB4, hB5] using hrow0)
    (by simpa only [hB2, hB3, hB4] using hrow1)
    (by simpa only [hB2, hB3] using hrow2)
    (by simpa only [hB2] using hrow3)
    hrow4
    (by simpa only [hB2, hB3, hB4, hB5] using hdbl_lo)
    (by simpa only [hB2, hB3, hB4, hB5] using hdbl_hi)
    (by simpa only [hB2, hB3, hB4, hB5, hB6] using hdiag_lo)
    (by simpa only [hB2, hB3, hB4, hB5, hB6] using hdiag_hi)
  simp only [hB2, hB3, hB4, hB5, hB6] at hres
  exact hres

private theorem ord_sqr_drop_e10 {lo hi a : ℕ} {e10 : Bool} (ha : a < 2 ^ 384)
    (h : (lo : ℤ) + 2 ^ 384 * (hi : ℤ) + 2 ^ 384 * (2 ^ 384 * (if e10 then (1 : ℤ) else 0)) = (a : ℤ) ^ 2) :
    (lo : ℤ) + 2 ^ 384 * (hi : ℤ) = (a : ℤ) ^ 2 := by
  cases e10
  · simpa only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] using h
  · exfalso
    simp only [↓reduceIte, mul_one] at h
    have hsq_lt : a * a < 2 ^ 384 * 2 ^ 384 := Nat.mul_lt_mul'' ha ha
    have hsq_ltZ : (a : ℤ) ^ 2 < 2 ^ 384 * 2 ^ 384 := by
      rw [sq]; exact_mod_cast hsq_lt
    have hlo_nn : (0 : ℤ) ≤ lo := Int.natCast_nonneg lo
    have hhi_nn : (0 : ℤ) ≤ hi := Int.natCast_nonneg hi
    have hge : (2 : ℤ) ^ 384 * 2 ^ 384 ≤ (a : ℤ) ^ 2 := by
      have h0 : (0 : ℤ) ≤ (lo : ℤ) + 2 ^ 384 * (hi : ℤ) := by positivity
      linarith
    exact absurd hsq_ltZ (not_lt_of_ge hge)

private theorem step_ord_sqr_square {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hk : ∀ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      ((Limbs6.mk s0 s1 s2 s3 s4 s5).toNat : ℤ) +
        2 ^ 384 * ((Limbs6.mk s6 s7 s8 s9 s10 s11).toNat : ℤ) = (a.toNat : ℤ) ^ 2 →
      g.X10.toBitVec = s0 → g.X11.toBitVec = s1 → g.X12.toBitVec = s2 →
      g.X13.toBitVec = s3 → g.X14.toBitVec = s4 → g.X15.toBitVec = s5 →
      g.X16.toBitVec = s6 → g.X17.toBitVec = s7 → g.X19.toBitVec = s8 →
      g.X20.toBitVec = s9 → g.X21.toBitVec = s10 → g.X22.toBitVec = s11 →
      (∀ r : XReg, r ∈ [.X0, .X2, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 111⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 18⟩ := by
  refine step_ord_sqr_row0 ha
    fun t1 t2 t3 t4 t5 t6 g0 _ hrow0 ht1 ht2 ht3 ht4 ht5 ht6 harg0 hpres0 hsp0 => ?_
  refine step_ord_sqr_row1 harg0 ht3 ht4 ht5 ht6
    fun p3 q4 q5 q6 q7 g1 _ hrow1 hp3 hq4 hq5 hq6 hq7 hg1_11 hg1_12 harg1 hpres1 hsp1 => ?_
  try dsimp only at hg1_11 hg1_12 hpres1 hsp1
  refine step_ord_sqr_row2 harg1 hq5 hq6 hq7
    fun r5 s6' s7' s8' g2 _ hrow2 hr5 hs6' hs7' hs8' hg2_11 hg2_12 hg2_13 hg2_14 harg2 hpres2 hsp2 => ?_
  try dsimp only at hg2_11 hg2_12 hg2_13 hg2_14 hpres2 hsp2
  refine step_ord_sqr_row3 harg2 hs7' hs8'
    fun u7 v8 v9 g3 _ hrow3 hu7 hv8 hv9 hg3_11 hg3_12 hg3_13 hg3_14 hg3_15 hg3_16 harg3 hpres3 hsp3 => ?_
  try dsimp only at hg3_11 hg3_12 hg3_13 hg3_14 hg3_15 hg3_16 hpres3 hsp3
  refine step_ord_sqr_row4 harg3 hv9
    fun w9 w10 g4 _ hrow4 hw9 hw10 hg4_11 hg4_12 hg4_13 hg4_14 hg4_15 hg4_16 hg4_17 hg4_19 harg4 hpres4 hsp4 => ?_
  try dsimp only at hg4_11 hg4_12 hg4_13 hg4_14 hg4_15 hg4_16 hg4_17 hg4_19 hpres4 hsp4
  refine step_ord_sqr_double (w1 := t1) (w2 := t2) (w3 := p3) (w4 := q4) (w5 := r5) (w6 := s6') (w7 := u7) (w8 := v8) harg4
    (by rw [hg4_11, hg3_11, hg2_11, hg1_11]; exact ht1)
    (by rw [hg4_12, hg3_12, hg2_12, hg1_12]; exact ht2)
    (by rw [hg4_13, hg3_13, hg2_13]; exact hp3)
    (by rw [hg4_14, hg3_14, hg2_14]; exact hq4)
    (by rw [hg4_15, hg3_15]; exact hr5)
    (by rw [hg4_16, hg3_16]; exact hs6')
    (by rw [hg4_17]; exact hu7)
    (by rw [hg4_19]; exact hv8)
    hw9 hw10
    fun d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c4 g5 _ hdbl_lo hdbl_hi
      hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 harg5 hpres5 hsp5 => ?_
  try dsimp only at hpres5 hsp5
  refine step_ord_sqr_diag_lo harg5 hd1 hd2 hd3 hd4 hd5
    fun s1 s2 s3 s4 s5 e4 g6 _ hcf6 hdiag_lo hs0 hs1 hs2 hs3 hs4 hs5
      hg6_16 hg6_17 hg6_19 hg6_20 hg6_21 hg6_22 harg6 hpres6 hsp6 => ?_
  try dsimp only at hg6_16 hg6_17 hg6_19 hg6_20 hg6_21 hg6_22 hpres6 hsp6
  refine step_ord_sqr_diag_hi (d6 := d6) (d7 := d7) (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) harg6 hcf6
    (by rw [hg6_16]; exact hd6) (by rw [hg6_17]; exact hd7) (by rw [hg6_19]; exact hd8)
    (by rw [hg6_20]; exact hd9) (by rw [hg6_21]; exact hd10) (by rw [hg6_22]; exact hd11)
    fun s6 s7 s8 s9 s10 s11 e10 g7 st7 hdiag_hi
      hg7_10 hg7_11 hg7_12 hg7_13 hg7_14 hg7_15 hs6 hs7 hs8 hs9 hs10 hs11 hpres7 hsp7 => ?_
  try dsimp only at hg7_10 hg7_11 hg7_12 hg7_13 hg7_14 hg7_15 hpres7 hsp7
  have hsq : ((Limbs6.mk (a.l0 * a.l0) s1 s2 s3 s4 s5).toNat : ℤ) +
      2 ^ 384 * ((Limbs6.mk s6 s7 s8 s9 s10 s11).toNat : ℤ) = (a.toNat : ℤ) ^ 2 := by
    have hcomb := ord_sqr_schoolbook_combine
      a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat a.l5.toNat
      t1.toNat t2.toNat t3.toNat t4.toNat t5.toNat t6.toNat
      p3.toNat q4.toNat q5.toNat q6.toNat q7.toNat
      r5.toNat s6'.toNat s7'.toNat s8'.toNat u7.toNat v8.toNat v9.toNat w9.toNat w10.toNat
      d1.toNat d2.toNat d3.toNat d4.toNat d5.toNat d6.toNat d7.toNat d8.toNat d9.toNat d10.toNat d11.toNat
      (a.l0 * a.l0).toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat
      s6.toNat s7.toNat s8.toNat s9.toNat s10.toNat s11.toNat
      c4 e4 e10 hrow0 hrow1 hrow2 hrow3 hrow4 hdbl_lo hdbl_hi hdiag_lo hdiag_hi
    have hcomb' : ((Limbs6.mk (a.l0 * a.l0) s1 s2 s3 s4 s5).toNat : ℤ) +
        2 ^ 384 * ((Limbs6.mk s6 s7 s8 s9 s10 s11).toNat : ℤ) +
        2 ^ 384 * (2 ^ 384 * (if e10 then (1 : ℤ) else 0)) = (a.toNat : ℤ) ^ 2 := by
      simpa only [Limbs6.toNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcomb
    exact ord_sqr_drop_e10 a.toNat_lt hcomb'
  exact hk (a.l0 * a.l0) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 g7 st7 hsq
    (by rw [hg7_10]; exact hs0) (by rw [hg7_11]; exact hs1) (by rw [hg7_12]; exact hs2)
    (by rw [hg7_13]; exact hs3) (by rw [hg7_14]; exact hs4) (by rw [hg7_15]; exact hs5)
    hs6 hs7 hs8 hs9 hs10 hs11
    (fun r hr => (hpres7 r hr).trans ((hpres6 r hr).trans ((hpres5 r hr).trans
      ((hpres4 r hr).trans ((hpres3 r hr).trans ((hpres2 r hr).trans ((hpres1 r hr).trans (hpres0 r hr))))))))
    (hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans (hsp1.trans hsp0)))))))

private theorem ord_sqr_mont6_combine
    (T Lo Hi R0 R1 R2 R3 R4 R5 U m0 m1 m2 m3 m4 m5 N : ℤ) (ca5 : Bool)
    (hsq : Lo + 2 ^ 384 * Hi = T)
    (h0 : 2 ^ 64 * R0 = Lo + m0 * N)
    (h1 : 2 ^ 64 * R1 = R0 + m1 * N)
    (h2 : 2 ^ 64 * R2 = R1 + m2 * N)
    (h3 : 2 ^ 64 * R3 = R2 + m3 * N)
    (h4 : 2 ^ 64 * R4 = R3 + m4 * N)
    (h5 : 2 ^ 64 * R5 = R4 + m5 * N)
    (htel : U + 2 ^ 384 * (if ca5 then 1 else 0) = R5 + Hi) :
    2 ^ 384 * (U + 2 ^ 384 * (if ca5 then 1 else 0)) =
      T + (m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2 + 2 ^ 192 * m3 + 2 ^ 256 * m4 + 2 ^ 320 * m5) * N := by
  have hB2 : ((2 : ℤ) ^ 64) ^ 2 = 2 ^ 128 := by norm_num
  have hB3 : ((2 : ℤ) ^ 64) ^ 3 = 2 ^ 192 := by norm_num
  have hB4 : ((2 : ℤ) ^ 64) ^ 4 = 2 ^ 256 := by norm_num
  have hB5 : ((2 : ℤ) ^ 64) ^ 5 = 2 ^ 320 := by norm_num
  have hB6 : ((2 : ℤ) ^ 64) ^ 6 = 2 ^ 384 := by norm_num
  have hstep : ∀ B : ℤ,
      Lo + B ^ 6 * Hi = T →
      B * R0 = Lo + m0 * N →
      B * R1 = R0 + m1 * N →
      B * R2 = R1 + m2 * N →
      B * R3 = R2 + m3 * N →
      B * R4 = R3 + m4 * N →
      B * R5 = R4 + m5 * N →
      U + B ^ 6 * (if ca5 then 1 else 0) = R5 + Hi →
      B ^ 6 * (U + B ^ 6 * (if ca5 then 1 else 0)) =
        T + (m0 + B * m1 + B ^ 2 * m2 + B ^ 3 * m3 + B ^ 4 * m4 + B ^ 5 * m5) * N := by
    intro B ksq k0 k1 k2 k3 k4 k5 ktel
    linear_combination B ^ 6 * ktel + k0 + B * k1 + B ^ 2 * k2 + B ^ 3 * k3 + B ^ 4 * k4 + B ^ 5 * k5 + ksq
  have hres := hstep (2 ^ 64)
    (by simpa only [hB6] using hsq) h0 h1 h2 h3 h4 h5 (by simpa only [hB6] using htel)
  simp only [hB2, hB3, hB4, hB5, hB6] at hres
  exact hres

/-! ### Single iteration of `.Loop_ord_sqr` (offsets `17..246`) -/

private theorem ord_sqr_one_iter {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    {s : MachineData} {a : Limbs6} {post : @Post MachineState}
    (ha : a.CanonicalOrd) (harg : ArgLimbs s.regs = a)
    (h25 : s.regs.X25.toBitVec = nC0) (h26 : s.regs.X26.toBitVec = nC1)
    (h27 : s.regs.X27.toBitVec = nC2) (h28 : s.regs.X28.toBitVec = nK_bv)
    (hk : ∀ (res : Limbs6) (g : Reg64s) (st : StatusFlags),
      res.CanonicalOrd →
      res.toFqMont = a.toFqMont * a.toFqMont →
      ArgLimbs g = res →
      g.X2.toBitVec = s.regs.X2.toBitVec - 1#64 →
      g.X0 = s.regs.X0 → g.SP = s.regs.SP → g.X30 = s.regs.X30 →
      g.X25 = s.regs.X25 → g.X26 = s.regs.X26 → g.X27 = s.regs.X27 → g.X28 = s.regs.X28 →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 247⟩) :
    Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
      ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 17⟩ := by
  refine step_sub_imm (k := 17) rfl ?_
  refine step_ord_sqr_square (a := a)
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg)
    fun s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 g0 _ hsq
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hp0 hsp0 => ?_
  have hg0_25 : g0.X25.toBitVec = nC0 := by change (g0.getXReg .X25).toBitVec = nC0; rw [hp0 .X25 (by simp)]; simp_xreg_fast; exact h25
  have hg0_26 : g0.X26.toBitVec = nC1 := by change (g0.getXReg .X26).toBitVec = nC1; rw [hp0 .X26 (by simp)]; simp_xreg_fast; exact h26
  have hg0_27 : g0.X27.toBitVec = nC2 := by change (g0.getXReg .X27).toBitVec = nC2; rw [hp0 .X27 (by simp)]; simp_xreg_fast; exact h27
  have hg0_28 : g0.X28.toBitVec = nK_bv := by change (g0.getXReg .X28).toBitVec = nK_bv; rw [hp0 .X28 (by simp)]; simp_xreg_fast; exact h28
  refine step_orr_rr (k := 111) rfl ?_
  refine step_orr_rr (k := 112) rfl ?_
  have hlo_lt : (Limbs6.mk s0 s1 s2 s3 s4 s5).toNat < 2 ^ 384 := (Limbs6.mk s0 s1 s2 s3 s4 s5).toNat_lt
  -- 6 rounds of `step_ord_word_red` on lower half `s0..s5` (offsets 113..226)
  refine step_ord_word_red (k := 113)
    (rx := .X10) (a1 := .X11) (a2 := .X12) (a3 := .X13) (a4 := .X14) (a5 := .X15) (a6 := .X4) (a7 := .X5)
    (t0 := .X6) (t1 := .X7) (t2 := .X8) (t3 := .X9) (t4 := .X23)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by simp_xreg_fast; exact hg0_25)
    (by simp_xreg_fast; exact hg0_26)
    (by simp_xreg_fast; exact hg0_27)
    (by simp_xreg_fast; exact hg0_28)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [hs0, hs1, hs2, hs3, hs4, hs5]
        have heq0 : s0.toNat + 2 ^ 64 * ((Limbs6.mk s1 s2 s3 s4 s5 (0#64 ||| 0#64)).toNat + 2 ^ 384 * (0#64 ||| 0#64).toNat) =
            (Limbs6.mk s0 s1 s2 s3 s4 s5).toNat := by
          have : (0#64 ||| 0#64) = 0#64 := rfl
          rw [this]; dsimp only [Limbs6.toNat]; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; ring
        rw [heq0]; exact lt_trans (ord_red_bound_sqr _ hlo_lt) (by norm_num))
    fun r0_0 r0_1 r0_2 r0_3 r0_4 r0_5 r0_6 g1 _ hred0 hr0_0 hr0_1 hr0_2 hr0_3 hr0_4 hr0_5 hr0_6 hx10_1 hsp1 ho1 => ?_
  simp_xreg_fast at hred0 hsp1
  try dsimp only at ho1
  dsimp only [Reg64s.getXReg] at hred0
  rw [hs0, hs1, hs2, hs3, hs4, hs5] at hred0
  have hred0' : 2 ^ 64 * (((Limbs6.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5).toNat + 2 ^ 384 * r0_6.toNat : ℕ) : ℤ) =
      ((Limbs6.mk s0 s1 s2 s3 s4 s5).toNat : ℤ) + ((s0 * nK_bv).toNat : ℤ) * (n : ℤ) := by
    have : (0#64 ||| 0#64) = 0#64 := rfl; rw [this, show (0#64 : BitVec 64).toNat = 0 from rfl] at hred0
    dsimp only [Limbs6.toNat] at hred0 ⊢; push_cast at hred0 ⊢; linear_combination hred0
  have hS0_lt : (Limbs6.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5).toNat + 2 ^ 384 * r0_6.toNat < 2 ^ 384 :=
    ord_red_out_lt_R _ hlo_lt hred0'
  have hr0_6z : r0_6 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
  let m0 := s0 * nK_bv
  -- Round 1 (132..150)
  refine step_ord_word_red (k := 132)
    (rx := .X11) (a1 := .X12) (a2 := .X13) (a3 := .X14) (a4 := .X15) (a5 := .X4) (a6 := .X5) (a7 := .X10)
    (t0 := .X6) (t1 := .X7) (t2 := .X8) (t3 := .X9) (t4 := .X23)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g1.getXReg .X25).toBitVec = nC0; rw [ho1 .X25 (by simp)]; simp_xreg_fast; exact hg0_25)
    (by change (g1.getXReg .X26).toBitVec = nC1; rw [ho1 .X26 (by simp)]; simp_xreg_fast; exact hg0_26)
    (by change (g1.getXReg .X27).toBitVec = nC2; rw [ho1 .X27 (by simp)]; simp_xreg_fast; exact hg0_27)
    (by change (g1.getXReg .X28).toBitVec = nK_bv; rw [ho1 .X28 (by simp)]; simp_xreg_fast; exact hg0_28)
    (by dsimp only; rw [hr0_0, hr0_1, hr0_2, hr0_3, hr0_4, hr0_5, hr0_6, hx10_1]
        have heq1 : r0_0.toNat + 2 ^ 64 * ((Limbs6.mk r0_1 r0_2 r0_3 r0_4 r0_5 r0_6).toNat + 2 ^ 384 * (0#64 : BitVec 64).toNat) =
            (Limbs6.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5).toNat + 2 ^ 384 * r0_6.toNat := by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; dsimp only [Limbs6.toNat]; ring
        rw [heq1]; exact lt_trans (ord_red_bound_sqr _ hS0_lt) (by norm_num))
    fun r1_0 r1_1 r1_2 r1_3 r1_4 r1_5 r1_6 g2 _ hred1 hr1_0 hr1_1 hr1_2 hr1_3 hr1_4 hr1_5 hr1_6 hx11_2 hsp2 ho2 => ?_
  dsimp only at hred1
  rw [hr0_0, hr0_1, hr0_2, hr0_3, hr0_4, hr0_5, hr0_6, hx10_1] at hred1
  have hred1' : 2 ^ 64 * (((Limbs6.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5).toNat + 2 ^ 384 * r1_6.toNat : ℕ) : ℤ) =
      (((Limbs6.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5).toNat + 2 ^ 384 * r0_6.toNat : ℕ) : ℤ) + ((r0_0 * nK_bv).toNat : ℤ) * (n : ℤ) := by
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hred1
    dsimp only [Limbs6.toNat] at hred1 ⊢; push_cast at hred1 ⊢; linear_combination hred1
  have hS1_lt : (Limbs6.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5).toNat + 2 ^ 384 * r1_6.toNat < 2 ^ 384 :=
    ord_red_out_lt_R _ hS0_lt hred1'
  let m1 := r0_0 * nK_bv
  -- Round 2 (151..169)
  refine step_ord_word_red (k := 151)
    (rx := .X12) (a1 := .X13) (a2 := .X14) (a3 := .X15) (a4 := .X4) (a5 := .X5) (a6 := .X10) (a7 := .X11)
    (t0 := .X6) (t1 := .X7) (t2 := .X8) (t3 := .X9) (t4 := .X23)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g2.getXReg .X25).toBitVec = nC0; rw [ho2 .X25 (by simp), ho1 .X25 (by simp)]; simp_xreg_fast; exact hg0_25)
    (by change (g2.getXReg .X26).toBitVec = nC1; rw [ho2 .X26 (by simp), ho1 .X26 (by simp)]; simp_xreg_fast; exact hg0_26)
    (by change (g2.getXReg .X27).toBitVec = nC2; rw [ho2 .X27 (by simp), ho1 .X27 (by simp)]; simp_xreg_fast; exact hg0_27)
    (by change (g2.getXReg .X28).toBitVec = nK_bv; rw [ho2 .X28 (by simp), ho1 .X28 (by simp)]; simp_xreg_fast; exact hg0_28)
    (by dsimp only; rw [hr1_0, hr1_1, hr1_2, hr1_3, hr1_4, hr1_5, hr1_6, hx11_2]
        have heq2 : r1_0.toNat + 2 ^ 64 * ((Limbs6.mk r1_1 r1_2 r1_3 r1_4 r1_5 r1_6).toNat + 2 ^ 384 * (0#64 : BitVec 64).toNat) =
            (Limbs6.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5).toNat + 2 ^ 384 * r1_6.toNat := by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; dsimp only [Limbs6.toNat]; ring
        rw [heq2]; exact lt_trans (ord_red_bound_sqr _ hS1_lt) (by norm_num))
    fun r2_0 r2_1 r2_2 r2_3 r2_4 r2_5 r2_6 g3 _ hred2 hr2_0 hr2_1 hr2_2 hr2_3 hr2_4 hr2_5 hr2_6 hx12_3 hsp3 ho3 => ?_
  dsimp only at hred2
  rw [hr1_0, hr1_1, hr1_2, hr1_3, hr1_4, hr1_5, hr1_6, hx11_2] at hred2
  have hred2' : 2 ^ 64 * (((Limbs6.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5).toNat + 2 ^ 384 * r2_6.toNat : ℕ) : ℤ) =
      (((Limbs6.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5).toNat + 2 ^ 384 * r1_6.toNat : ℕ) : ℤ) + ((r1_0 * nK_bv).toNat : ℤ) * (n : ℤ) := by
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hred2
    dsimp only [Limbs6.toNat] at hred2 ⊢; push_cast at hred2 ⊢; linear_combination hred2
  have hS2_lt : (Limbs6.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5).toNat + 2 ^ 384 * r2_6.toNat < 2 ^ 384 :=
    ord_red_out_lt_R _ hS1_lt hred2'
  let m2 := r1_0 * nK_bv
  -- Round 3 (170..188)
  refine step_ord_word_red (k := 170)
    (rx := .X13) (a1 := .X14) (a2 := .X15) (a3 := .X4) (a4 := .X5) (a5 := .X10) (a6 := .X11) (a7 := .X12)
    (t0 := .X6) (t1 := .X7) (t2 := .X8) (t3 := .X9) (t4 := .X23)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g3.getXReg .X25).toBitVec = nC0; rw [ho3 .X25 (by simp), ho2 .X25 (by simp), ho1 .X25 (by simp)]; simp_xreg_fast; exact hg0_25)
    (by change (g3.getXReg .X26).toBitVec = nC1; rw [ho3 .X26 (by simp), ho2 .X26 (by simp), ho1 .X26 (by simp)]; simp_xreg_fast; exact hg0_26)
    (by change (g3.getXReg .X27).toBitVec = nC2; rw [ho3 .X27 (by simp), ho2 .X27 (by simp), ho1 .X27 (by simp)]; simp_xreg_fast; exact hg0_27)
    (by change (g3.getXReg .X28).toBitVec = nK_bv; rw [ho3 .X28 (by simp), ho2 .X28 (by simp), ho1 .X28 (by simp)]; simp_xreg_fast; exact hg0_28)
    (by dsimp only; rw [hr2_0, hr2_1, hr2_2, hr2_3, hr2_4, hr2_5, hr2_6, hx12_3]
        have heq3 : r2_0.toNat + 2 ^ 64 * ((Limbs6.mk r2_1 r2_2 r2_3 r2_4 r2_5 r2_6).toNat + 2 ^ 384 * (0#64 : BitVec 64).toNat) =
            (Limbs6.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5).toNat + 2 ^ 384 * r2_6.toNat := by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; dsimp only [Limbs6.toNat]; ring
        rw [heq3]; exact lt_trans (ord_red_bound_sqr _ hS2_lt) (by norm_num))
    fun r3_0 r3_1 r3_2 r3_3 r3_4 r3_5 r3_6 g4 _ hred3 hr3_0 hr3_1 hr3_2 hr3_3 hr3_4 hr3_5 hr3_6 hx13_4 hsp4 ho4 => ?_
  dsimp only at hred3
  rw [hr2_0, hr2_1, hr2_2, hr2_3, hr2_4, hr2_5, hr2_6, hx12_3] at hred3
  have hred3' : 2 ^ 64 * (((Limbs6.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5).toNat + 2 ^ 384 * r3_6.toNat : ℕ) : ℤ) =
      (((Limbs6.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5).toNat + 2 ^ 384 * r2_6.toNat : ℕ) : ℤ) + ((r2_0 * nK_bv).toNat : ℤ) * (n : ℤ) := by
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hred3
    dsimp only [Limbs6.toNat] at hred3 ⊢; push_cast at hred3 ⊢; linear_combination hred3
  have hS3_lt : (Limbs6.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5).toNat + 2 ^ 384 * r3_6.toNat < 2 ^ 384 :=
    ord_red_out_lt_R _ hS2_lt hred3'
  let m3 := r2_0 * nK_bv
  -- Round 4 (189..207)
  refine step_ord_word_red (k := 189)
    (rx := .X14) (a1 := .X15) (a2 := .X4) (a3 := .X5) (a4 := .X10) (a5 := .X11) (a6 := .X12) (a7 := .X13)
    (t0 := .X6) (t1 := .X7) (t2 := .X8) (t3 := .X9) (t4 := .X23)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g4.getXReg .X25).toBitVec = nC0; rw [ho4 .X25 (by simp), ho3 .X25 (by simp), ho2 .X25 (by simp), ho1 .X25 (by simp)]; simp_xreg_fast; exact hg0_25)
    (by change (g4.getXReg .X26).toBitVec = nC1; rw [ho4 .X26 (by simp), ho3 .X26 (by simp), ho2 .X26 (by simp), ho1 .X26 (by simp)]; simp_xreg_fast; exact hg0_26)
    (by change (g4.getXReg .X27).toBitVec = nC2; rw [ho4 .X27 (by simp), ho3 .X27 (by simp), ho2 .X27 (by simp), ho1 .X27 (by simp)]; simp_xreg_fast; exact hg0_27)
    (by change (g4.getXReg .X28).toBitVec = nK_bv; rw [ho4 .X28 (by simp), ho3 .X28 (by simp), ho2 .X28 (by simp), ho1 .X28 (by simp)]; simp_xreg_fast; exact hg0_28)
    (by dsimp only; rw [hr3_0, hr3_1, hr3_2, hr3_3, hr3_4, hr3_5, hr3_6, hx13_4]
        have heq4 : r3_0.toNat + 2 ^ 64 * ((Limbs6.mk r3_1 r3_2 r3_3 r3_4 r3_5 r3_6).toNat + 2 ^ 384 * (0#64 : BitVec 64).toNat) =
            (Limbs6.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5).toNat + 2 ^ 384 * r3_6.toNat := by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; dsimp only [Limbs6.toNat]; ring
        rw [heq4]; exact lt_trans (ord_red_bound_sqr _ hS3_lt) (by norm_num))
    fun r4_0 r4_1 r4_2 r4_3 r4_4 r4_5 r4_6 g5 _ hred4 hr4_0 hr4_1 hr4_2 hr4_3 hr4_4 hr4_5 hr4_6 hx14_5 hsp5 ho5 => ?_
  dsimp only at hred4
  rw [hr3_0, hr3_1, hr3_2, hr3_3, hr3_4, hr3_5, hr3_6, hx13_4] at hred4
  have hred4' : 2 ^ 64 * (((Limbs6.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5).toNat + 2 ^ 384 * r4_6.toNat : ℕ) : ℤ) =
      (((Limbs6.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5).toNat + 2 ^ 384 * r3_6.toNat : ℕ) : ℤ) + ((r3_0 * nK_bv).toNat : ℤ) * (n : ℤ) := by
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hred4
    dsimp only [Limbs6.toNat] at hred4 ⊢; push_cast at hred4 ⊢; linear_combination hred4
  have hS4_lt : (Limbs6.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5).toNat + 2 ^ 384 * r4_6.toNat < 2 ^ 384 :=
    ord_red_out_lt_R _ hS3_lt hred4'
  let m4 := r3_0 * nK_bv
  -- Round 5 (208..226)
  refine step_ord_word_red (k := 208)
    (rx := .X15) (a1 := .X4) (a2 := .X5) (a3 := .X10) (a4 := .X11) (a5 := .X12) (a6 := .X13) (a7 := .X14)
    (t0 := .X6) (t1 := .X7) (t2 := .X8) (t3 := .X9) (t4 := .X23)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by change (g5.getXReg .X25).toBitVec = nC0; rw [ho5 .X25 (by simp), ho4 .X25 (by simp), ho3 .X25 (by simp), ho2 .X25 (by simp), ho1 .X25 (by simp)]; simp_xreg_fast; exact hg0_25)
    (by change (g5.getXReg .X26).toBitVec = nC1; rw [ho5 .X26 (by simp), ho4 .X26 (by simp), ho3 .X26 (by simp), ho2 .X26 (by simp), ho1 .X26 (by simp)]; simp_xreg_fast; exact hg0_26)
    (by change (g5.getXReg .X27).toBitVec = nC2; rw [ho5 .X27 (by simp), ho4 .X27 (by simp), ho3 .X27 (by simp), ho2 .X27 (by simp), ho1 .X27 (by simp)]; simp_xreg_fast; exact hg0_27)
    (by change (g5.getXReg .X28).toBitVec = nK_bv; rw [ho5 .X28 (by simp), ho4 .X28 (by simp), ho3 .X28 (by simp), ho2 .X28 (by simp), ho1 .X28 (by simp)]; simp_xreg_fast; exact hg0_28)
    (by dsimp only; rw [hr4_0, hr4_1, hr4_2, hr4_3, hr4_4, hr4_5, hr4_6, hx14_5]
        have heq5 : r4_0.toNat + 2 ^ 64 * ((Limbs6.mk r4_1 r4_2 r4_3 r4_4 r4_5 r4_6).toNat + 2 ^ 384 * (0#64 : BitVec 64).toNat) =
            (Limbs6.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5).toNat + 2 ^ 384 * r4_6.toNat := by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; dsimp only [Limbs6.toNat]; ring
        rw [heq5]; exact lt_trans (ord_red_bound_sqr _ hS4_lt) (by norm_num))
    fun r5_0 r5_1 r5_2 r5_3 r5_4 r5_5 r5_6 g6 _ hred5 hr5_0 hr5_1 hr5_2 hr5_3 hr5_4 hr5_5 hr5_6 _ hsp6 ho6 => ?_
  dsimp only at hred5
  rw [hr4_0, hr4_1, hr4_2, hr4_3, hr4_4, hr4_5, hr4_6, hx14_5] at hred5
  have hred5' : 2 ^ 64 * (((Limbs6.mk r5_0 r5_1 r5_2 r5_3 r5_4 r5_5).toNat + 2 ^ 384 * r5_6.toNat : ℕ) : ℤ) =
      (((Limbs6.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5).toNat + 2 ^ 384 * r4_6.toNat : ℕ) : ℤ) + ((r4_0 * nK_bv).toNat : ℤ) * (n : ℤ) := by
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hred5
    dsimp only [Limbs6.toNat] at hred5 ⊢; push_cast at hred5 ⊢; linear_combination hred5
  have hS5_lt : (Limbs6.mk r5_0 r5_1 r5_2 r5_3 r5_4 r5_5).toNat + 2 ^ 384 * r5_6.toNat < 2 ^ 384 :=
    ord_red_out_lt_R _ hS4_lt hred5'
  have hr5_6z : r5_6 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
  let m5 := r4_0 * nK_bv
  let M : Limbs6 := ⟨m0, m1, m2, m3, m4, m5⟩
  -- Add upper half `x16..x22` into `x4,x5,x10,x11,x12,x13,x14` (offsets 227..233)
  have hpres6 : ∀ r : XReg, r ∈ [.X0, .X2, .X16, .X17, .X19, .X20, .X21, .X22, .X25, .X26, .X27, .X28, .X29, .X30] →
      g6.getXReg r = g0.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [ho6 _ (by simp), ho5 _ (by simp), ho4 _ (by simp),
           ho3 _ (by simp), ho2 _ (by simp), ho1 _ (by simp)]; simp_xreg_fast)
  refine step_adds_rr (k := 227) rfl fun u0 ca0 sta0 _ hsta0 hu0 => ?_
  refine step_adcs_rr (k := 228) rfl fun u1 ca1 sta1 hsta1 hu1 => ?_
  refine step_adcs_rr (k := 229) rfl fun u2 ca2 sta2 hsta2 hu2 => ?_
  refine step_adcs_rr (k := 230) rfl fun u3 ca3 sta3 hsta3 hu3 => ?_
  refine step_adcs_rr (k := 231) rfl fun u4 ca4 sta4 hsta4 hu4 => ?_
  refine step_adcs_rr (k := 232) rfl fun u5 ca5 sta5 hsta5 hu5 => ?_
  refine step_adc_rr (k := 233) rfl fun u6 _ hu6 _ => ?_
  simp_xreg_fast at hu0 hu1 hu2 hu3 hu4 hu5 hu6
  rw [hr5_0, hpres6 .X16 (by simp)] at hu0
  rw [hr5_1, hpres6 .X17 (by simp), hsta0] at hu1
  rw [hr5_2, hpres6 .X19 (by simp), hsta1] at hu2
  rw [hr5_3, hpres6 .X20 (by simp), hsta2] at hu3
  rw [hr5_4, hpres6 .X21 (by simp), hsta3] at hu4
  rw [hr5_5, hpres6 .X22 (by simp), hsta4] at hu5
  rw [hr5_6, hr5_6z, hsta5] at hu6
  dsimp only [Reg64s.getXReg] at hu0 hu1 hu2 hu3 hu4 hu5
  rw [hs6] at hu0; rw [hs7] at hu1; rw [hs8] at hu2; rw [hs9] at hu3; rw [hs10] at hu4; rw [hs11] at hu5
  have hu6_eq : u6 = BitVec.ofNat 64 ca5.toNat := by rw [hu6]; simp
  let S_fin : ℕ := (Limbs6.mk u0 u1 u2 u3 u4 u5).toNat + 2 ^ 384 * u6.toNat
  have hmont_all : 2 ^ 384 * (S_fin : ℤ) = ((a.toNat * a.toNat : ℕ) : ℤ) + (M.toNat : ℤ) * (n : ℤ) := by
    have htel := add6_telescope (a := ⟨r5_0, r5_1, r5_2, r5_3, r5_4, r5_5⟩) (b := ⟨s6, s7, s8, s9, s10, s11⟩)
      (s := ⟨u0, u1, u2, u3, u4, u5⟩) hu0 hu1 hu2 hu3 hu4 hu5
    have hsq' : ((Limbs6.mk s0 s1 s2 s3 s4 s5).toNat : ℤ) +
        2 ^ 384 * ((Limbs6.mk s6 s7 s8 s9 s10 s11).toNat : ℤ) = ((a.toNat * a.toNat : ℕ) : ℤ) := by
      rw [hsq]; push_cast; ring
    have hu6n : (u6.toNat : ℤ) = if ca5 then 1 else 0 := by rw [hu6_eq]; cases ca5 <;> decide
    have hr5_6n : (r5_6.toNat : ℤ) = 0 := by rw [hr5_6z]; rfl
    have htel' : ((Limbs6.mk u0 u1 u2 u3 u4 u5).toNat : ℤ) + 2 ^ 384 * (if ca5 then (1 : ℤ) else 0) =
        ((Limbs6.mk r5_0 r5_1 r5_2 r5_3 r5_4 r5_5).toNat : ℤ) + ((Limbs6.mk s6 s7 s8 s9 s10 s11).toNat : ℤ) := by
      cases ca5 <;> simpa only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one] using htel
    have hred5'' : 2 ^ 64 * ((Limbs6.mk r5_0 r5_1 r5_2 r5_3 r5_4 r5_5).toNat : ℤ) =
        (((Limbs6.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5).toNat + 2 ^ 384 * r4_6.toNat : ℕ) : ℤ) + ((r4_0 * nK_bv).toNat : ℤ) * (n : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hr5_6n, mul_zero, add_zero] using hred5'
    have hcomb := ord_sqr_mont6_combine ((a.toNat * a.toNat : ℕ) : ℤ)
      ((Limbs6.mk s0 s1 s2 s3 s4 s5).toNat : ℤ) ((Limbs6.mk s6 s7 s8 s9 s10 s11).toNat : ℤ)
      (((Limbs6.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5).toNat + 2 ^ 384 * r0_6.toNat : ℕ) : ℤ)
      (((Limbs6.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5).toNat + 2 ^ 384 * r1_6.toNat : ℕ) : ℤ)
      (((Limbs6.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5).toNat + 2 ^ 384 * r2_6.toNat : ℕ) : ℤ)
      (((Limbs6.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5).toNat + 2 ^ 384 * r3_6.toNat : ℕ) : ℤ)
      (((Limbs6.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5).toNat + 2 ^ 384 * r4_6.toNat : ℕ) : ℤ)
      ((Limbs6.mk r5_0 r5_1 r5_2 r5_3 r5_4 r5_5).toNat : ℤ)
      ((Limbs6.mk u0 u1 u2 u3 u4 u5).toNat : ℤ)
      m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat m5.toNat (n : ℤ) ca5
      hsq' hred0' hred1' hred2' hred3' hred4' hred5'' htel'
    simpa only [S_fin, M, Limbs6.toNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hu6n] using hcomb
  have hS_lt : S_fin < 2 * n := ord_final_lt_two_n (ord_mul_lt_n_mul_R ha ha) M.toNat_lt hmont_all
  -- Conditional add `nC` (offsets 234..246)
  refine step_ord_cond_add_nC (k := 234)
    (u0 := .X4) (u1 := .X5) (u2 := .X10) (u3 := .X11) (u4 := .X12) (u5 := .X13) (u6 := .X14)
    (t0 := .X6) (t1 := .X7) (t2 := .X8) (t3 := .X9) (t4 := .X23) (t5 := .X24)
    (d0 := .X4) (d1 := .X5) (d2 := .X6) (d3 := .X7) (d4 := .X8) (d5 := .X9)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (by simp_xreg_fast; change (g6.getXReg .X25).toBitVec = nC0; rw [hpres6 .X25 (by simp)]; exact hg0_25)
    (by simp_xreg_fast; change (g6.getXReg .X26).toBitVec = nC1; rw [hpres6 .X26 (by simp)]; exact hg0_26)
    (by simp_xreg_fast; change (g6.getXReg .X27).toBitVec = nC2; rw [hpres6 .X27 (by simp)]; exact hg0_27)
    (by simp_xreg_fast; exact hS_lt)
    fun res lo g7 st7 hcan hres hd0 hd1 hd2 hd3 hd4 hd5 hsp7 ho7 => ?_
  simp_xreg_fast at hres hsp7
  try dsimp only at ho7
  refine hk res g7 st7 hcan (ord_mont_toFqMont hmont_all hres)
    (by dsimp only [ArgLimbs]; dsimp only [Reg64s.getXReg] at hd0 hd1 hd2 hd3 hd4 hd5; rw [hd0, hd1, hd2, hd3, hd4, hd5])
    (by change (g7.getXReg .X2).toBitVec = s.regs.X2.toBitVec - 1#64
        rw [ho7 .X2 (by simp)]; simp_xreg_fast; rw [hpres6 .X2 (by simp), hp0 .X2 (by simp)]
        simp_xreg_fast; rfl)
    (by change g7.getXReg .X0 = s.regs.X0
        rw [ho7 .X0 (by simp)]; simp_xreg_fast; rw [hpres6 .X0 (by simp), hp0 .X0 (by simp)]; simp_xreg_fast; rfl)
    (by rw [hsp7, hsp6, hsp5, hsp4, hsp3, hsp2, hsp1, hsp0]; simp_xreg_fast)
    (by change g7.getXReg .X30 = s.regs.X30
        rw [ho7 .X30 (by simp)]; simp_xreg_fast; rw [hpres6 .X30 (by simp), hp0 .X30 (by simp)]; simp_xreg_fast; rfl)
    (by change g7.getXReg .X25 = s.regs.X25
        rw [ho7 .X25 (by simp)]; simp_xreg_fast; rw [hpres6 .X25 (by simp), hp0 .X25 (by simp)]; simp_xreg_fast; rfl)
    (by change g7.getXReg .X26 = s.regs.X26
        rw [ho7 .X26 (by simp)]; simp_xreg_fast; rw [hpres6 .X26 (by simp), hp0 .X26 (by simp)]; simp_xreg_fast; rfl)
    (by change g7.getXReg .X27 = s.regs.X27
        rw [ho7 .X27 (by simp)]; simp_xreg_fast; rw [hpres6 .X27 (by simp), hp0 .X27 (by simp)]; simp_xreg_fast; rfl)
    (by change g7.getXReg .X28 = s.regs.X28
        rw [ho7 .X28 (by simp)]; simp_xreg_fast; rw [hpres6 .X28 (by simp), hp0 .X28 (by simp)]; simp_xreg_fast; rfl)

/-! ### Loop induction over `rep = k + 1` iterations -/

private theorem ord_sqr_loop {L : Labels} [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    (hL : Asm.ecp_nistz384_ord_sqr_mont.toExecutable.labels ⊆ L)
    {post : @Post MachineState} :
    ∀ (k : ℕ) (a : Limbs6) (s : MachineData),
      k + 1 < 2 ^ 64 →
      a.CanonicalOrd →
      ArgLimbs s.regs = a →
      s.regs.X2.toBitVec = BitVec.ofNat 64 (k + 1) →
      s.regs.X25.toBitVec = nC0 → s.regs.X26.toBitVec = nC1 →
      s.regs.X27.toBitVec = nC2 → s.regs.X28.toBitVec = nK_bv →
      (∀ (res : Limbs6) (g : Reg64s) (st : StatusFlags),
        res.CanonicalOrd →
        res.toFqMont = a.toFqMont ^ (2 ^ (k + 1)) →
        ArgLimbs g = res →
        g.X0 = s.regs.X0 → g.SP = s.regs.SP → g.X30 = s.regs.X30 →
        Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
          ⟨{ s with regs := g, status := st }, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 248⟩) →
      Eventually (step1 Asm.ecp_nistz384_ord_sqr_mont.toExecutable L) post
        ⟨s, Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 16⟩ := by
  intro k
  induction k with
  | zero =>
    intro a s _ ha harg hx2 h25 h26 h27 h28 hcont
    refine step_label (k := 16) rfl ?_
    refine ord_sqr_one_iter ha harg h25 h26 h27 h28
      fun res g st hcan hsq harg' hx2' hx0 hsp h30 _ _ _ _ => ?_
    have hloop : L.label? ".Loop_ord_sqr" = some (Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 16) :=
      hL _ _ (Kraken.label?_eq_some_addrOf (p := Asm.ecp_nistz384_ord_sqr_mont) (k := 16) (lbl := ".Loop_ord_sqr") rfl)
    refine step_cbnz_label (k := 247) rfl hloop ?_ ?_
    · intro hne; exfalso; apply hne; dsimp only [Reg64s.getXReg]; rw [hx2', hx2]; decide
    · intro _
      refine hcont res g st hcan (by rw [hsq]; ring) harg' hx0 hsp h30
  | succ k' ih =>
    intro a s hlt ha harg hx2 h25 h26 h27 h28 hcont
    refine step_label (k := 16) rfl ?_
    refine ord_sqr_one_iter ha harg h25 h26 h27 h28
      fun a' g st hcan' hsq' harg' hx2' hx0 hsp h30 h25' h26' h27' h28' => ?_
    have hloop : L.label? ".Loop_ord_sqr" = some (Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 16) :=
      hL _ _ (Kraken.label?_eq_some_addrOf (p := Asm.ecp_nistz384_ord_sqr_mont) (k := 16) (lbl := ".Loop_ord_sqr") rfl)
    have hx2_eq : g.X2.toBitVec = BitVec.ofNat 64 (k' + 1) := by
      rw [hx2', hx2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
      omega
    have hx2_ne : g.X2.toBitVec ≠ 0#64 := by
      rw [hx2_eq]; intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at this
      omega
    refine step_cbnz_label (k := 247) rfl hloop ?_ ?_
    · intro _
      refine ih a' _ (by omega) hcan' harg' hx2_eq
        (by rw [h25']; exact h25) (by rw [h26']; exact h26)
        (by rw [h27']; exact h27) (by rw [h28']; exact h28) ?_
      intro res gf stf hcanf hpow hargf hx0f hspf h30f
      refine hcont res gf stf hcanf ?_ hargf (hx0f.trans hx0) (hspf.trans hsp) (h30f.trans h30)
      rw [hpow, ord_pow2_step (k' + 1) hsq']
    · intro h0; exact absurd h0 hx2_ne

/-! ### Full specification of `ecp_nistz384_ord_sqr_mont` (258 directives, 96B stack) -/

theorem ecp_nistz384_ord_sqr_mont_spec_general (L : Labels)
    [WellFormedLayout Asm.ecp_nistz384_ord_sqr_mont]
    (hL : Asm.ecp_nistz384_ord_sqr_mont.toExecutable.labels ⊆ L)
    (a old : Limbs6) (rep : ℕ) (lordc ra : Int64) (P R_a R_out : DataMem → Prop)
    (hlordc : L.label? ".LordC" = some lordc) :
    CallSpec Asm.ecp_nistz384_ord_sqr_mont ra
      (fun t => a.CanonicalOrd ∧ 1 ≤ rep ∧ rep < 2 ^ 64 ∧
        t.regs.X2.toBitVec = BitVec.ofNat 64 rep ∧
        AAPCS64.Call 96 (OrdConstsAt lordc.toBitVec ⋆ P) ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        FullRet 96 (OrdConstsAt lordc.toBitVec ⋆ Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      "ecp_nistz384_ord_sqr_mont" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨ha, hrep1, hrep_lt, hx2, ⟨hsp, hlr, hmem⟩, hPa, hPout⟩
  obtain ⟨k, rfl⟩ : ∃ k, rep = k + 1 := ⟨rep - 1, by omega⟩
  refine step_label (k := 0) rfl ?_
  kfrag (save96Prologue_spec L (OrdConstsAt lordc.toBitVec ⋆ P)) ⟨hsp, hmem⟩
  rintro s1 ⟨hr1, hv1, hm1⟩
  let Ssave := Save96At (t.regs.SP.toBitVec - 96#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
      t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec t.regs.X26.toBitVec
      t.regs.X27.toBitVec t.regs.X28.toBitVec
  have hm1_a : s1.dmem =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ (Ssave ⋆ OrdConstsAt lordc.toBitVec ⋆ R_a) := by
    have h1 := sep_lift (fun _ h => hPa _ h) (by ecancel using hm1); dsimp only [Ssave]; ecancel using h1
  have hm1_c : s1.dmem =⋆ Word64At lordc.toBitVec nC0 ⋆ Word64At (lordc.toBitVec + 8#64) nC1 ⋆
      Word64At (lordc.toBitVec + 16#64) nC2 ⋆ Word64At (lordc.toBitVec + 24#64) nK_bv ⋆ (Ssave ⋆ P) := by
    dsimp only [OrdConstsAt, LordCAt, LordKAt, Ssave] at hm1 ⊢; ecancel using hm1
  refine step_adrp (k := 8) rfl hlordc ?_
  refine step_add_lo12 (k := 9) rfl hlordc ?_
  refine step_ldp6_reg (k := 10) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (x := a)
    (by try dsimp only
        rw [hr1]; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact hm1_a) ?_
  refine step_ldp_reg (k := 13) rfl (v1 := nC0) (v2 := nC1)
    (by try dsimp only
        simp_xreg_fast; rw [adrp_add_lo12, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        ecancel using hm1_c) ?_
  refine step_ldp_reg (k := 14) rfl (v1 := nC2) (v2 := nK_bv)
    (by try dsimp only
        simp_xreg_fast; rw [adrp_add_lo12, show (16 : Int64).toBitVec = 16#64 from rfl]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hm1_c) ?_
  have hloop : L.label? ".Loop_ord_sqr" = some (Asm.ecp_nistz384_ord_sqr_mont.toExecutable.addrOf 16) :=
    hL _ _ (Kraken.label?_eq_some_addrOf (p := Asm.ecp_nistz384_ord_sqr_mont) (k := 16) (lbl := ".Loop_ord_sqr") rfl)
  refine step_b_label (k := 15) rfl hloop ?_
  refine ord_sqr_loop hL k a _ hrep_lt ha
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by try dsimp only
        rw [hr1]; simp_xreg_fast; exact hx2)
    (by simp_xreg_fast) (by simp_xreg_fast) (by simp_xreg_fast) (by simp_xreg_fast) ?_
  intro res gf _ hcan hpow hargf hx0f hspf h30f
  have hx0_eq : gf.X0 = t.regs.X0 := by rw [hx0f]; simp_xreg_fast; rw [hr1]; simp_xreg_fast
  have h30_eq : gf.X30 = t.regs.X30 := by rw [h30f]; simp_xreg_fast; rw [hr1]; simp_xreg_fast
  have hsp_eq : gf.SP.toBitVec = t.regs.SP.toBitVec - 96#64 := by rw [hspf]; simp_xreg_fast; rw [hr1]; simp_xreg_fast
  have hm1_out : s1.dmem =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ (Ssave ⋆ OrdConstsAt lordc.toBitVec ⋆ R_out) := by
    have h1 := sep_lift (fun _ h => hPout _ h) (by ecancel using hm1); dsimp only [Ssave]; ecancel using h1
  refine step_stp6_reg (k := 248) rfl rfl rfl (old := old)
    (by dsimp only [Reg64s.getXReg]; rw [hx0_eq, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact hm1_out)
    fun m_fin hm_fin => ?_
  dsimp only [Reg64s.getXReg] at hm_fin
  rw [hx0_eq, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm_fin
  change m_fin =⋆ Limbs6At t.regs.X0.toBitVec (ArgLimbs gf) ⋆ (Ssave ⋆ OrdConstsAt lordc.toBitVec ⋆ R_out) at hm_fin
  rw [hargf] at hm_fin
  kret (restore96EpilogueOrd_spec L ra t.regs.X29.toBitVec t.regs.X30.toBitVec
    t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
    t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec t.regs.X26.toBitVec
    t.regs.X27.toBitVec t.regs.X28.toBitVec
    (OrdConstsAt lordc.toBitVec ⋆ Limbs6At t.regs.X0.toBitVec res ⋆ R_out))
    (by refine ⟨by dsimp only [EntryAligned]; rw [hsp_eq]; exact aligned16_sub hsp (by decide),
          by rw [h30_eq]; exact hlr, ?_⟩
        rw [hsp_eq]; dsimp only [Ssave] at hm_fin; ecancel using hm_fin)
  rintro s_end ⟨hsp_e, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hv_e, hm_e⟩
  refine ⟨rfl, res, hcan, hpow,
    ⟨⟨by rw [hsp_e, hsp_eq]; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       UInt64.eq_of_toBitVec_eq h25, UInt64.eq_of_toBitVec_eq h26,
       UInt64.eq_of_toBitVec_eq h27, UInt64.eq_of_toBitVec_eq h28,
       UInt64.eq_of_toBitVec_eq h29⟩,
      by rw [hsp_eq] at hm_e; dsimp only [Reserve]; ecancel using hm_e⟩,
     by dsimp only [SavedVRegs]; rw [hv_e, hv1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

end P384.OrdSqrMont
