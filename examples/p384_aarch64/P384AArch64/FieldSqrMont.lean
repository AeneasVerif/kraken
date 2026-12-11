import P384AArch64.MontRed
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
open P384.MontRed
open P384.FieldAddSub (step_bl_callSpec slice_getElem? slice_of_slice callSpec_eq_of_getElem?)

namespace P384.FieldSqrMont

/-! ### Part 1: 384×384 squaring `a * a` into 12 limbs `(x10..x22)` (offsets `1..93`) -/

private theorem step_sqr_offdiag_row0 {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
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
      (∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 16⟩) :
    Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 1⟩ := by
  have ha0 : s.regs.X4.toBitVec = a.l0 := by rw [← ha]; rfl
  have ha1 : s.regs.X5.toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 1) rfl ?_; refine step_umulh (k := 2) rfl ?_
  refine step_mul (k := 3) rfl ?_; refine step_umulh (k := 4) rfl ?_
  refine step_adds_rr (k := 5) rfl fun r2 c0 st0 _ hst0 hr2 => ?_
  refine step_mul (k := 6) rfl ?_; refine step_umulh (k := 7) rfl ?_
  refine step_adcs_rr (k := 8) rfl fun r3 c1 st1 hst1 hr3 => ?_
  refine step_mul (k := 9) rfl ?_; refine step_umulh (k := 10) rfl ?_
  refine step_adcs_rr (k := 11) rfl fun r4 c2 st2 hst2 hr4 => ?_
  refine step_mul (k := 12) rfl ?_; refine step_umulh (k := 13) rfl ?_
  refine step_adcs_rr (k := 14) rfl fun r5 c3 st3 hst3 hr5 => ?_
  refine step_adc_rr (k := 15) rfl fun r6 c4 _ hr6 => ?_
  simp_xreg_fast at hr2 hr3 hr4 hr5 hr6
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
  have hrow0_c : ((a.l0 * a.l1).toNat : ℤ) + 2 ^ 64 * (r2.toNat : ℤ) + 2 ^ 128 * (r3.toNat : ℤ) +
      2 ^ 192 * (r4.toNat : ℤ) + 2 ^ 256 * (r5.toNat : ℤ) + 2 ^ 320 * (r6.toNat : ℤ) +
      2 ^ 384 * (if c4 then (1 : ℤ) else 0) =
      (a.l0.toNat : ℤ) * ((a.l1.toNat : ℤ) + 2 ^ 64 * (a.l2.toNat : ℤ) +
        2 ^ 128 * (a.l3.toNat : ℤ) + 2 ^ 192 * (a.l4.toNat : ℤ) + 2 ^ 256 * (a.l5.toNat : ℤ)) := by
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hr6
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [hcin c0] at hr2; rw [hcin c1] at hr3; rw [hcin c2] at hr4; rw [hcin c3] at hr5; rw [hcin c4] at hr6
    linear_combination hm1 + 2 ^ 64 * hm2 + 2 ^ 128 * hm3 + 2 ^ 192 * hm4 + 2 ^ 256 * hm5 +
      2 ^ 64 * hr2 + 2 ^ 128 * hr3 + 2 ^ 192 * hr4 + 2 ^ 256 * hr5 + 2 ^ 320 * hr6
  have hc4 : c4 = false := by
    cases c4
    · rfl
    · simp only [↓reduceIte, mul_one] at hrow0_c
      have hltZ : (a.l0.toNat : ℤ) * ((a.l1.toNat : ℤ) + 2 ^ 64 * (a.l2.toNat : ℤ) +
          2 ^ 128 * (a.l3.toNat : ℤ) + 2 ^ 192 * (a.l4.toNat : ℤ) + 2 ^ 256 * (a.l5.toNat : ℤ)) < 2 ^ 384 := by
        exact_mod_cast hlt
      linarith [Int.natCast_nonneg (a.l0 * a.l1).toNat, Int.natCast_nonneg r2.toNat,
        Int.natCast_nonneg r3.toNat, Int.natCast_nonneg r4.toNat, Int.natCast_nonneg r5.toNat,
        Int.natCast_nonneg r6.toNat]
  have hrow0 : ((a.l0 * a.l1).toNat : ℤ) + 2 ^ 64 * (r2.toNat : ℤ) + 2 ^ 128 * (r3.toNat : ℤ) +
      2 ^ 192 * (r4.toNat : ℤ) + 2 ^ 256 * (r5.toNat : ℤ) + 2 ^ 320 * (r6.toNat : ℤ) =
      (a.l0.toNat : ℤ) * ((a.l1.toNat : ℤ) + 2 ^ 64 * (a.l2.toNat : ℤ) +
        2 ^ 128 * (a.l3.toNat : ℤ) + 2 ^ 192 * (a.l4.toNat : ℤ) + 2 ^ 256 * (a.l5.toNat : ℤ)) := by
    simpa only [hc4, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] using hrow0_c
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

private theorem step_sqr_offdiag_row1 {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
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
      (∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 33⟩) :
    Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 16⟩ := by
  have ha1 : s.regs.X5.toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 16) rfl ?_
  refine step_adds_rr (k := 17) rfl fun p3 c10 st10 _ hst10 hp3 => ?_
  refine step_umulh (k := 18) rfl ?_; refine step_mul (k := 19) rfl ?_
  refine step_adcs_rr (k := 20) rfl fun p4 c11 st11 hst11 hp4 => ?_
  refine step_umulh (k := 21) rfl ?_; refine step_mul (k := 22) rfl ?_
  refine step_adcs_rr (k := 23) rfl fun p5 c12 st12 hst12 hp5 => ?_
  refine step_umulh (k := 24) rfl ?_; refine step_mul (k := 25) rfl ?_
  refine step_adcs_rr (k := 26) rfl fun p6 c13 st13 hst13 hp6 => ?_
  refine step_umulh (k := 27) rfl ?_
  refine step_adc_rr (k := 28) rfl fun p7 _ hp7 _ => ?_
  refine step_adds_rr (k := 29) rfl fun q4 d10 st14 _ hst14 hq4 => ?_
  refine step_adcs_rr (k := 30) rfl fun q5 d11 st15 hst15 hq5 => ?_
  refine step_adcs_rr (k := 31) rfl fun q6 d12 st16 hst16 hq6 => ?_
  refine step_adcs_rr (k := 32) rfl fun q7 d13 st17 hst17 hq7 => ?_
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

private theorem step_sqr_offdiag_row2 {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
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
      (∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 46⟩) :
    Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 33⟩ := by
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 33) rfl ?_
  refine step_adds_rr (k := 34) rfl fun r5 c20 st20 _ hst20 hr5 => ?_
  refine step_umulh (k := 35) rfl ?_; refine step_mul (k := 36) rfl ?_
  refine step_adcs_rr (k := 37) rfl fun r6 c21 st21 hst21 hr6 => ?_
  refine step_umulh (k := 38) rfl ?_; refine step_mul (k := 39) rfl ?_
  refine step_adcs_rr (k := 40) rfl fun r7 c22 st22 hst22 hr7 => ?_
  refine step_umulh (k := 41) rfl ?_
  refine step_adc_rr (k := 42) rfl fun r8 _ hr8 _ => ?_
  refine step_adds_rr (k := 43) rfl fun s6 d20 st23 _ hst23 hs6 => ?_
  refine step_adcs_rr (k := 44) rfl fun s7 d21 st24 hst24 hs7 => ?_
  refine step_adcs_rr (k := 45) rfl fun s8 d22 st25 hst25 hs8 => ?_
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

private theorem step_sqr_offdiag_row3 {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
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
      (∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 55⟩) :
    Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 46⟩ := by
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 46) rfl ?_
  refine step_adds_rr (k := 47) rfl fun u7 c30 st30 _ hst30 hu7 => ?_
  refine step_umulh (k := 48) rfl ?_; refine step_mul (k := 49) rfl ?_
  refine step_adcs_rr (k := 50) rfl fun u8 c31 st31 hst31 hu8 => ?_
  refine step_umulh (k := 51) rfl ?_
  refine step_adc_rr (k := 52) rfl fun u9 _ hu9 _ => ?_
  refine step_adds_rr (k := 53) rfl fun v8 d30 st32 _ hst32 hv8 => ?_
  refine step_adcs_rr (k := 54) rfl fun v9 d31 st33 hst33 hv9 => ?_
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

private theorem step_sqr_offdiag_row4 {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
    {s : MachineData} {a : Limbs6} {v9 : BitVec 64} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hv9 : s.regs.X20.toBitVec = v9)
    (hk : ∀ (w9 w10 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      (w9.toNat : ℤ) + 2 ^ 64 * (w10.toNat : ℤ) = (v9.toNat : ℤ) + (a.l4.toNat : ℤ) * (a.l5.toNat : ℤ) →
      g.X20.toBitVec = w9 → g.X21.toBitVec = w10 →
      g.X11 = s.regs.X11 → g.X12 = s.regs.X12 → g.X13 = s.regs.X13 → g.X14 = s.regs.X14 →
      g.X15 = s.regs.X15 → g.X16 = s.regs.X16 → g.X17 = s.regs.X17 → g.X19 = s.regs.X19 →
      ArgLimbs g = a →
      (∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 60⟩) :
    Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 55⟩ := by
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 55) rfl ?_
  refine step_adds_rr (k := 56) rfl fun w9 c40 st40 _ hst40 hw9 => ?_
  refine step_umulh (k := 57) rfl ?_
  refine step_adc_rr (k := 58) rfl fun w10a _ hw10a _ => ?_
  refine step_adds_rr (k := 59) rfl fun w10 c41 st41 _ hst41 hw10 => ?_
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

/-- Double `x11..x21` into `x11..x22` (offsets `60..70`). -/
private theorem step_sqr_double {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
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
      (∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 71⟩) :
    Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 60⟩ := by
  refine step_adds_rr (k := 60) rfl fun d1 c0 st0 _ hst0 hd1 => ?_
  refine step_adcs_rr (k := 61) rfl fun d2 c1 st1 hst1 hd2 => ?_
  refine step_adcs_rr (k := 62) rfl fun d3 c2 st2 hst2 hd3 => ?_
  refine step_adcs_rr (k := 63) rfl fun d4 c3 st3 hst3 hd4 => ?_
  refine step_adcs_rr (k := 64) rfl fun d5 c4 st4 hst4 hd5 => ?_
  refine step_adcs_rr (k := 65) rfl fun d6 c5 st5 hst5 hd6 => ?_
  refine step_adcs_rr (k := 66) rfl fun d7 c6 st6 hst6 hd7 => ?_
  refine step_adcs_rr (k := 67) rfl fun d8 c7 st7 hst7 hd8 => ?_
  refine step_adcs_rr (k := 68) rfl fun d9 c8 st8 hst8 hd9 => ?_
  refine step_adcs_rr (k := 69) rfl fun d10 c9 st9 hst9 hd10 => ?_
  refine step_adc_rr (k := 70) rfl fun d11 _ hd11 _ => ?_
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

/-- Add low diagonal squares `a0^2, a1^2, a2^2` into `x10..x15` (offsets `71..81`). -/
private theorem step_sqr_diag_lo {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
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
      (∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 82⟩) :
    Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 71⟩ := by
  have ha0 : s.regs.X4.toBitVec = a.l0 := by rw [← ha]; rfl
  have ha1 : s.regs.X5.toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  refine step_mul (k := 71) rfl ?_; refine step_umulh (k := 72) rfl ?_
  refine step_adds_rr (k := 73) rfl fun s1 e0 ste0 _ hste0 hs1 => ?_
  refine step_mul (k := 74) rfl ?_; refine step_umulh (k := 75) rfl ?_
  refine step_adcs_rr (k := 76) rfl fun s2 e1 ste1 hste1 hs2 => ?_
  refine step_adcs_rr (k := 77) rfl fun s3 e2 ste2 hste2 hs3 => ?_
  refine step_mul (k := 78) rfl ?_; refine step_umulh (k := 79) rfl ?_
  refine step_adcs_rr (k := 80) rfl fun s4 e3 ste3 hste3 hs4 => ?_
  refine step_adcs_rr (k := 81) rfl fun s5 e4 ste4 hste4 hs5 => ?_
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

/-- Add high diagonal squares `a3^2, a4^2, a5^2` into `x16..x22` (offsets `82..93`). -/
private theorem step_sqr_diag_hi {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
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
      (∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 94⟩) :
    Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 82⟩ := by
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_mul (k := 82) rfl ?_; refine step_umulh (k := 83) rfl ?_
  refine step_adcs_rr (k := 84) rfl fun s6 e5 ste5 hste5 hs6 => ?_
  refine step_adcs_rr (k := 85) rfl fun s7 e6 ste6 hste6 hs7 => ?_
  refine step_mul (k := 86) rfl ?_; refine step_umulh (k := 87) rfl ?_
  refine step_adcs_rr (k := 88) rfl fun s8 e7 ste7 hste7 hs8 => ?_
  refine step_adcs_rr (k := 89) rfl fun s9 e8 ste8 hste8 hs9 => ?_
  refine step_mul (k := 90) rfl ?_; refine step_umulh (k := 91) rfl ?_
  refine step_adcs_rr (k := 92) rfl fun s10 e9 ste9 hste9 hs10 => ?_
  refine step_adcs_rr (k := 93) rfl fun s11 e10 ste10 hste10 hs11 => ?_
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

private theorem sqr_schoolbook_combine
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

private theorem sqr_drop_e10 {lo hi a : ℕ} {e10 : Bool} (ha : a < 2 ^ 384)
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

/-- Full 384×384 schoolbook squaring `a * a` into 12 limbs `x10..x22` (offsets `1..93`). -/
private theorem step_sqr_schoolbook {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
    {s : MachineData} {a : Limbs6} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hk : ∀ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      ((Limbs6.mk s0 s1 s2 s3 s4 s5).toNat : ℤ) +
        2 ^ 384 * ((Limbs6.mk s6 s7 s8 s9 s10 s11).toNat : ℤ) = (a.toNat : ℤ) ^ 2 →
      g.X10.toBitVec = s0 → g.X11.toBitVec = s1 → g.X12.toBitVec = s2 →
      g.X13.toBitVec = s3 → g.X14.toBitVec = s4 → g.X15.toBitVec = s5 →
      g.X16.toBitVec = s6 → g.X17.toBitVec = s7 → g.X19.toBitVec = s8 →
      g.X20.toBitVec = s9 → g.X21.toBitVec = s10 → g.X22.toBitVec = s11 →
      (∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] → g.getXReg r = s.regs.getXReg r) →
      g.SP = s.regs.SP →
      Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st }, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 94⟩) :
    Eventually (step1 Asm.__ecp_nistz384_sqr_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_sqr_mont.toExecutable.addrOf 1⟩ := by
  refine step_sqr_offdiag_row0 ha
    fun t1 t2 t3 t4 t5 t6 g0 _ hrow0 ht1 ht2 ht3 ht4 ht5 ht6 harg0 hpres0 hsp0 => ?_
  refine step_sqr_offdiag_row1 harg0 ht3 ht4 ht5 ht6
    fun p3 q4 q5 q6 q7 g1 _ hrow1 hp3 hq4 hq5 hq6 hq7 hg1_11 hg1_12 harg1 hpres1 hsp1 => ?_
  try dsimp only at hg1_11 hg1_12 hpres1 hsp1
  refine step_sqr_offdiag_row2 harg1 hq5 hq6 hq7
    fun r5 s6' s7' s8' g2 _ hrow2 hr5 hs6' hs7' hs8' hg2_11 hg2_12 hg2_13 hg2_14 harg2 hpres2 hsp2 => ?_
  try dsimp only at hg2_11 hg2_12 hg2_13 hg2_14 hpres2 hsp2
  refine step_sqr_offdiag_row3 harg2 hs7' hs8'
    fun u7 v8 v9 g3 _ hrow3 hu7 hv8 hv9 hg3_11 hg3_12 hg3_13 hg3_14 hg3_15 hg3_16 harg3 hpres3 hsp3 => ?_
  try dsimp only at hg3_11 hg3_12 hg3_13 hg3_14 hg3_15 hg3_16 hpres3 hsp3
  refine step_sqr_offdiag_row4 harg3 hv9
    fun w9 w10 g4 _ hrow4 hw9 hw10 hg4_11 hg4_12 hg4_13 hg4_14 hg4_15 hg4_16 hg4_17 hg4_19 harg4 hpres4 hsp4 => ?_
  try dsimp only at hg4_11 hg4_12 hg4_13 hg4_14 hg4_15 hg4_16 hg4_17 hg4_19 hpres4 hsp4
  refine step_sqr_double (w1 := t1) (w2 := t2) (w3 := p3) (w4 := q4) (w5 := r5) (w6 := s6') (w7 := u7) (w8 := v8) harg4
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
  refine step_sqr_diag_lo harg5 hd1 hd2 hd3 hd4 hd5
    fun s1 s2 s3 s4 s5 e4 g6 _ hcf6 hdiag_lo hs0 hs1 hs2 hs3 hs4 hs5
      hg6_16 hg6_17 hg6_19 hg6_20 hg6_21 hg6_22 harg6 hpres6 hsp6 => ?_
  try dsimp only at hg6_16 hg6_17 hg6_19 hg6_20 hg6_21 hg6_22 hpres6 hsp6
  refine step_sqr_diag_hi (d6 := d6) (d7 := d7) (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) harg6 hcf6
    (by rw [hg6_16]; exact hd6) (by rw [hg6_17]; exact hd7) (by rw [hg6_19]; exact hd8)
    (by rw [hg6_20]; exact hd9) (by rw [hg6_21]; exact hd10) (by rw [hg6_22]; exact hd11)
    fun s6 s7 s8 s9 s10 s11 e10 g7 st7 hdiag_hi
      hg7_10 hg7_11 hg7_12 hg7_13 hg7_14 hg7_15 hs6 hs7 hs8 hs9 hs10 hs11 hpres7 hsp7 => ?_
  try dsimp only at hg7_10 hg7_11 hg7_12 hg7_13 hg7_14 hg7_15 hpres7 hsp7
  have hsq : ((Limbs6.mk (a.l0 * a.l0) s1 s2 s3 s4 s5).toNat : ℤ) +
      2 ^ 384 * ((Limbs6.mk s6 s7 s8 s9 s10 s11).toNat : ℤ) = (a.toNat : ℤ) ^ 2 := by
    have hcomb := sqr_schoolbook_combine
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
    exact sqr_drop_e10 a.toNat_lt hcomb'
  exact hk (a.l0 * a.l0) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 g7 st7 hsq
    (by rw [hg7_10]; exact hs0) (by rw [hg7_11]; exact hs1) (by rw [hg7_12]; exact hs2)
    (by rw [hg7_13]; exact hs3) (by rw [hg7_14]; exact hs4) (by rw [hg7_15]; exact hs5)
    hs6 hs7 hs8 hs9 hs10 hs11
    (fun r hr => (hpres7 r hr).trans ((hpres6 r hr).trans ((hpres5 r hr).trans
      ((hpres4 r hr).trans ((hpres3 r hr).trans ((hpres2 r hr).trans ((hpres1 r hr).trans (hpres0 r hr))))))))
    (hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans (hsp1.trans hsp0)))))))

/-! ### Full specification of `__ecp_nistz384_sqr_mont` (196 directives, 0B stack) -/

private theorem sqr_mont6_combine
    (T s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      u1 u2 u3 v2 v3 v4 w3 w4 w5 x4 x5 x6 y5 y6 y7 z6 z7 z8 q9 q10 q11
      m0 m1 m2 m3 m4 m5 P : ℤ)
    (rb0 rb1 rb2 rb3 rb4 rb5 bf : Bool)
    (hsq : (s0 + 2 ^ 64 * s1 + 2 ^ 128 * s2 + 2 ^ 192 * s3 + 2 ^ 256 * s4 + 2 ^ 320 * s5) +
      2 ^ 384 * (s6 + 2 ^ 64 * s7 + 2 ^ 128 * s8 + 2 ^ 192 * s9 + 2 ^ 256 * s10 + 2 ^ 320 * s11) = T)
    (h0 : (s0 + 2 ^ 64 * s1 + 2 ^ 128 * s2 + 2 ^ 192 * s3 - 0) + m0 * P =
      2 ^ 64 * (u1 + 2 ^ 64 * u2 + 2 ^ 128 * u3 - if rb0 then 2 ^ 192 else 0) + m0 * 2 ^ 384)
    (h1 : (u1 + 2 ^ 64 * u2 + 2 ^ 128 * u3 + 2 ^ 192 * s4 - if rb0 then 2 ^ 192 else 0) + m1 * P =
      2 ^ 64 * (v2 + 2 ^ 64 * v3 + 2 ^ 128 * v4 - if rb1 then 2 ^ 192 else 0) + m1 * 2 ^ 384)
    (h2 : (v2 + 2 ^ 64 * v3 + 2 ^ 128 * v4 + 2 ^ 192 * s5 - if rb1 then 2 ^ 192 else 0) + m2 * P =
      2 ^ 64 * (w3 + 2 ^ 64 * w4 + 2 ^ 128 * w5 - if rb2 then 2 ^ 192 else 0) + m2 * 2 ^ 384)
    (h3 : (w3 + 2 ^ 64 * w4 + 2 ^ 128 * w5 + 2 ^ 192 * s6 - if rb2 then 2 ^ 192 else 0) + m3 * P =
      2 ^ 64 * (x4 + 2 ^ 64 * x5 + 2 ^ 128 * x6 - if rb3 then 2 ^ 192 else 0) + m3 * 2 ^ 384)
    (h4 : (x4 + 2 ^ 64 * x5 + 2 ^ 128 * x6 + 2 ^ 192 * s7 - if rb3 then 2 ^ 192 else 0) + m4 * P =
      2 ^ 64 * (y5 + 2 ^ 64 * y6 + 2 ^ 128 * y7 - if rb4 then 2 ^ 192 else 0) + m4 * 2 ^ 384)
    (h5 : (y5 + 2 ^ 64 * y6 + 2 ^ 128 * y7 + 2 ^ 192 * s8 - if rb4 then 2 ^ 192 else 0) + m5 * P =
      2 ^ 64 * (z6 + 2 ^ 64 * z7 + 2 ^ 128 * z8 - if rb5 then 2 ^ 192 else 0) + m5 * 2 ^ 384)
    (hp : q9 + 2 ^ 64 * q10 + 2 ^ 128 * q11 - (if bf then 2 ^ 192 else 0) =
      s9 + 2 ^ 64 * s10 + 2 ^ 128 * s11 - (if rb5 then 1 else 0)) :
    T + (m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2 + 2 ^ 192 * m3 + 2 ^ 256 * m4 + 2 ^ 320 * m5) * P =
    2 ^ 384 * ((m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2 + 2 ^ 192 * m3 + 2 ^ 256 * m4 + 2 ^ 320 * m5) +
      (z6 + 2 ^ 64 * z7 + 2 ^ 128 * z8 + 2 ^ 192 * q9 + 2 ^ 256 * q10 + 2 ^ 320 * q11) -
      (if bf then 2 ^ 384 else 0)) := by
  have hrb5 : (if rb5 then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if rb5 then (1 : ℤ) else 0) := by cases rb5 <;> norm_num
  have hbf : (if bf then (2 ^ 384 : ℤ) else 0) = 2 ^ 192 * (if bf then (2 ^ 192 : ℤ) else 0) := by cases bf <;> norm_num
  have hB2 : ((2 : ℤ) ^ 64) ^ 2 = 2 ^ 128 := by norm_num
  have hB3 : ((2 : ℤ) ^ 64) ^ 3 = 2 ^ 192 := by norm_num
  have hB4 : ((2 : ℤ) ^ 64) ^ 4 = 2 ^ 256 := by norm_num
  have hB5 : ((2 : ℤ) ^ 64) ^ 5 = 2 ^ 320 := by norm_num
  have hB6 : ((2 : ℤ) ^ 64) ^ 6 = 2 ^ 384 := by norm_num
  rw [hrb5] at h5
  rw [hbf]
  have hstep : ∀ B : ℤ,
      (s0 + B * s1 + B ^ 2 * s2 + B ^ 3 * s3 + B ^ 4 * s4 + B ^ 5 * s5) +
        B ^ 6 * (s6 + B * s7 + B ^ 2 * s8 + B ^ 3 * s9 + B ^ 4 * s10 + B ^ 5 * s11) = T →
      (s0 + B * s1 + B ^ 2 * s2 + B ^ 3 * s3 - 0) + m0 * P =
        B * (u1 + B * u2 + B ^ 2 * u3 - if rb0 then B ^ 3 else 0) + m0 * B ^ 6 →
      (u1 + B * u2 + B ^ 2 * u3 + B ^ 3 * s4 - if rb0 then B ^ 3 else 0) + m1 * P =
        B * (v2 + B * v3 + B ^ 2 * v4 - if rb1 then B ^ 3 else 0) + m1 * B ^ 6 →
      (v2 + B * v3 + B ^ 2 * v4 + B ^ 3 * s5 - if rb1 then B ^ 3 else 0) + m2 * P =
        B * (w3 + B * w4 + B ^ 2 * w5 - if rb2 then B ^ 3 else 0) + m2 * B ^ 6 →
      (w3 + B * w4 + B ^ 2 * w5 + B ^ 3 * s6 - if rb2 then B ^ 3 else 0) + m3 * P =
        B * (x4 + B * x5 + B ^ 2 * x6 - if rb3 then B ^ 3 else 0) + m3 * B ^ 6 →
      (x4 + B * x5 + B ^ 2 * x6 + B ^ 3 * s7 - if rb3 then B ^ 3 else 0) + m4 * P =
        B * (y5 + B * y6 + B ^ 2 * y7 - if rb4 then B ^ 3 else 0) + m4 * B ^ 6 →
      (y5 + B * y6 + B ^ 2 * y7 + B ^ 3 * s8 - if rb4 then B ^ 3 else 0) + m5 * P =
        B * (z6 + B * z7 + B ^ 2 * z8 - B ^ 3 * (if rb5 then 1 else 0)) + m5 * B ^ 6 →
      q9 + B * q10 + B ^ 2 * q11 - (if bf then B ^ 3 else 0) =
        s9 + B * s10 + B ^ 2 * s11 - (if rb5 then 1 else 0) →
      T + (m0 + B * m1 + B ^ 2 * m2 + B ^ 3 * m3 + B ^ 4 * m4 + B ^ 5 * m5) * P =
      B ^ 6 * ((m0 + B * m1 + B ^ 2 * m2 + B ^ 3 * m3 + B ^ 4 * m4 + B ^ 5 * m5) +
        (z6 + B * z7 + B ^ 2 * z8 + B ^ 3 * q9 + B ^ 4 * q10 + B ^ 5 * q11) -
        B ^ 3 * (if bf then B ^ 3 else 0)) := by
    intro B ksq k0 k1 k2 k3 k4 k5 kp
    linear_combination -ksq + k0 + B * k1 + B ^ 2 * k2 + B ^ 3 * k3 + B ^ 4 * k4 + B ^ 5 * k5 - B ^ 9 * kp
  have hres := hstep (2 ^ 64)
      (by simpa only [hB2, hB3, hB4, hB5, hB6] using hsq)
      (by simpa only [hB2, hB3, hB6] using h0)
      (by simpa only [hB2, hB3, hB6] using h1)
      (by simpa only [hB2, hB3, hB6] using h2)
      (by simpa only [hB2, hB3, hB6] using h3)
      (by simpa only [hB2, hB3, hB6] using h4)
      (by simpa only [hB2, hB3, hB6] using h5)
      (by simpa only [hB2, hB3] using hp)
  simp only [hB2, hB3, hB4, hB5, hB6] at hres
  exact hres

theorem __ecp_nistz384_sqr_mont_spec (L : Labels) [WellFormedLayout Asm.__ecp_nistz384_sqr_mont]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_sqr_mont ra
      (fun s => a.Canonical ∧
        ArgLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFpMont = a.toFpMont * a.toFpMont ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedSqr s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      "__ecp_nistz384_sqr_mont" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro s ⟨ha, harg, hlr, hmem⟩
  refine step_label (k := 0) rfl ?_
  -- Step A: Square `a * a` into 12 limbs (offsets 1..93)
  refine step_sqr_schoolbook harg
    fun s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 g2 _ hsq
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hpres2 hsp2 => ?_
  -- Step B: 6 consecutive P-384 Montgomery word reductions (offsets 94..165)
  refine step_mont_word_red (k := 94) (rx := .X10) (r1 := .X11) (r2 := .X12) (r3 := .X13)
    (rt0 := .X4) (rt1 := .X5) (rt2 := .X6) (rb_src := .XZR)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (rb := false) rfl
    fun u1 u2 u3 rb0 g3 _ hred0 hm0 hu1 hu2 hu3 hx1_0 hsp3 _ ho3 => ?_
  try dsimp only at hsp3 ho3
  dsimp only [Reg64s.getXReg] at hred0 hm0
  rw [hs0] at hm0; rw [hs0, hs1, hs2, hs3] at hred0
  let m0 := s0 + (s0 <<< 32)
  refine step_mont_word_red (k := 106) (rx := .X11) (r1 := .X12) (r2 := .X13) (r3 := .X14)
    (rt0 := .X4) (rt1 := .X5) (rt2 := .X6) (rb_src := .reg .X1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (rb := rb0) hx1_0
    fun v2 v3 v4 rb1 g4 _ hred1 hm1 hv2 hv3 hv4 hx1_1 hsp4 _ ho4 => ?_
  try dsimp only at hred1 hm1 hsp4 ho4
  have hg3_14 : (g3.getXReg .X14).toBitVec = s4 := by rw [ho3 .X14 (by simp)]; exact hs4
  rw [hu1] at hm1; rw [hu1, hu2, hu3, hg3_14] at hred1
  let m1 := u1 + (u1 <<< 32)
  refine step_mont_word_red (k := 118) (rx := .X12) (r1 := .X13) (r2 := .X14) (r3 := .X15)
    (rt0 := .X4) (rt1 := .X5) (rt2 := .X6) (rb_src := .reg .X1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (rb := rb1) hx1_1
    fun w3 w4 w5 rb2 g5 _ hred2 hm2 hw3' hw4' hw5' hx1_2 hsp5 _ ho5 => ?_
  try dsimp only at hred2 hm2 hsp5 ho5
  have hg4_15 : (g4.getXReg .X15).toBitVec = s5 := by rw [ho4 .X15 (by simp), ho3 .X15 (by simp)]; exact hs5
  rw [hv2] at hm2; rw [hv2, hv3, hv4, hg4_15] at hred2
  let m2 := v2 + (v2 <<< 32)
  refine step_mont_word_red (k := 130) (rx := .X13) (r1 := .X14) (r2 := .X15) (r3 := .X16)
    (rt0 := .X4) (rt1 := .X5) (rt2 := .X6) (rb_src := .reg .X1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (rb := rb2) hx1_2
    fun x4 x5 x6 rb3 g6 _ hred3 hm3 hx4 hx5 hx6 hx1_3 hsp6 _ ho6 => ?_
  try dsimp only at hred3 hm3 hsp6 ho6
  have hg5_16 : (g5.getXReg .X16).toBitVec = s6 := by
    rw [ho5 .X16 (by simp), ho4 .X16 (by simp), ho3 .X16 (by simp)]; exact hs6
  rw [hw3'] at hm3; rw [hw3', hw4', hw5', hg5_16] at hred3
  let m3 := w3 + (w3 <<< 32)
  refine step_mont_word_red (k := 142) (rx := .X14) (r1 := .X15) (r2 := .X16) (r3 := .X17)
    (rt0 := .X4) (rt1 := .X5) (rt2 := .X6) (rb_src := .reg .X1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (rb := rb3) hx1_3
    fun y5 y6 y7 rb4 g7 _ hred4 hm4 hy5 hy6 hy7 hx1_4 hsp7 _ ho7 => ?_
  try dsimp only at hred4 hm4 hsp7 ho7
  have hg6_17 : (g6.getXReg .X17).toBitVec = s7 := by
    rw [ho6 .X17 (by simp), ho5 .X17 (by simp), ho4 .X17 (by simp), ho3 .X17 (by simp)]; exact hs7
  rw [hx4] at hm4; rw [hx4, hx5, hx6, hg6_17] at hred4
  let m4 := x4 + (x4 <<< 32)
  refine step_mont_word_red (k := 154) (rx := .X15) (r1 := .X16) (r2 := .X17) (r3 := .X19)
    (rt0 := .X4) (rt1 := .X5) (rt2 := .X6) (rb_src := .reg .X1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (rb := rb4) hx1_4
    fun z6 z7 z8 rb5 g8 _ hred5 hm5 hz6 hz7 hz8 _ hsp8 hcf8 ho8 => ?_
  try dsimp only at hred5 hm5 hsp8 ho8
  have hg7_19 : (g7.getXReg .X19).toBitVec = s8 := by
    rw [ho7 .X19 (by simp), ho6 .X19 (by simp), ho5 .X19 (by simp),
        ho4 .X19 (by simp), ho3 .X19 (by simp)]; exact hs8
  rw [hy5] at hm5; rw [hy5, hy6, hy7, hg7_19] at hred5
  let m5 := y5 + (y5 <<< 32)
  -- Step C: Final borrow propagation (offsets 166..169)
  refine step_mont_borrow_prop3 (k := 166) (r3 := .X20) (r4 := .X21) (r5 := .X22) (ctop := .X7)
    rfl rfl rfl rfl (by simp) hcf8
    fun q9 q10 q11 bf g9 _ hprop hq9 hq10 hq11 hctop9 hsp9 ho9 => ?_
  try dsimp only at hprop hsp9 ho9
  have hg8_20 : (g8.getXReg .X20).toBitVec = s9 := by
    rw [ho8 .X20 (by simp), ho7 .X20 (by simp), ho6 .X20 (by simp),
        ho5 .X20 (by simp), ho4 .X20 (by simp), ho3 .X20 (by simp)]; exact hs9
  have hg8_21 : (g8.getXReg .X21).toBitVec = s10 := by
    rw [ho8 .X21 (by simp), ho7 .X21 (by simp), ho6 .X21 (by simp),
        ho5 .X21 (by simp), ho4 .X21 (by simp), ho3 .X21 (by simp)]; exact hs10
  have hg8_22 : (g8.getXReg .X22).toBitVec = s11 := by
    rw [ho8 .X22 (by simp), ho7 .X22 (by simp), ho6 .X22 (by simp),
        ho5 .X22 (by simp), ho4 .X22 (by simp), ho3 .X22 (by simp)]; exact hs11
  rw [hg8_20, hg8_21, hg8_22] at hprop
  let mAll : Limbs6 := ⟨m0, m1, m2, m3, m4, m5⟩
  have hmont_all :
      ((a.toNat * a.toNat : ℕ) : ℤ) + (mAll.toNat : ℤ) * (p : ℤ) =
        2 ^ 384 * ((mAll.toNat : ℤ) + ((Limbs6.mk z6 z7 z8 q9 q10 q11).toNat : ℤ) -
          (if bf then (2 ^ 384 : ℤ) else 0)) := by
    have hsq' : ((Limbs6.mk s0 s1 s2 s3 s4 s5).toNat : ℤ) +
        2 ^ 384 * ((Limbs6.mk s6 s7 s8 s9 s10 s11).toNat : ℤ) = ((a.toNat * a.toNat : ℕ) : ℤ) := by
      rw [hsq]; push_cast; ring
    have hsq_u : (s0.toNat : ℤ) + 2 ^ 64 * (s1.toNat : ℤ) + 2 ^ 128 * (s2.toNat : ℤ) +
        2 ^ 192 * (s3.toNat : ℤ) + 2 ^ 256 * (s4.toNat : ℤ) + 2 ^ 320 * (s5.toNat : ℤ) +
        2 ^ 384 * ((s6.toNat : ℤ) + 2 ^ 64 * (s7.toNat : ℤ) + 2 ^ 128 * (s8.toNat : ℤ) +
          2 ^ 192 * (s9.toNat : ℤ) + 2 ^ 256 * (s10.toNat : ℤ) + 2 ^ 320 * (s11.toNat : ℤ)) =
        ((a.toNat * a.toNat : ℕ) : ℤ) := by
      simpa only [Limbs6.toNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsq'
    have hred0' : ((s0.toNat : ℤ) + 2 ^ 64 * (s1.toNat : ℤ) + 2 ^ 128 * (s2.toNat : ℤ) + 2 ^ 192 * (s3.toNat : ℤ) - 0) +
        (m0.toNat : ℤ) * (p : ℤ) =
        2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) - if rb0 then 2 ^ 192 else 0) +
        (m0.toNat : ℤ) * 2 ^ 384 := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using hred0
    have hcomb := sqr_mont6_combine ((a.toNat * a.toNat : ℕ) : ℤ)
      s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat
      s6.toNat s7.toNat s8.toNat s9.toNat s10.toNat s11.toNat
      u1.toNat u2.toNat u3.toNat v2.toNat v3.toNat v4.toNat
      w3.toNat w4.toNat w5.toNat x4.toNat x5.toNat x6.toNat
      y5.toNat y6.toNat y7.toNat z6.toNat z7.toNat z8.toNat q9.toNat q10.toNat q11.toNat
      m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat m5.toNat (p : ℤ)
      rb0 rb1 rb2 rb3 rb4 rb5 bf hsq_u hred0' hred1 hred2 hred3 hred4 hred5 hprop
    simpa only [Limbs6.toNat, mAll, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcomb
  have hpres9 : ∀ r : XReg, r ∈ [.X0, .X24, .X25, .X26, .X27, .X28, .X29, .X30] →
      g9.getXReg r = s.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [ho9 _ (by simp), ho8 _ (by simp), ho7 _ (by simp), ho6 _ (by simp),
          ho5 _ (by simp), ho4 _ (by simp), ho3 _ (by simp),
          hpres2 _ (by simp)]
  have hsp9_s : g9.SP = s.regs.SP :=
    hsp9.trans (hsp8.trans (hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans hsp2))))))
  have halt9 : AltLimbs g9 = mAll := by
    dsimp only [AltLimbs, mAll]
    have h10 : g9.X10.toBitVec = m0 := by
      change (g9.getXReg .X10).toBitVec = m0
      rw [ho9 .X10 (by simp), ho8 .X10 (by simp), ho7 .X10 (by simp),
          ho6 .X10 (by simp), ho5 .X10 (by simp), ho4 .X10 (by simp)]; exact hm0
    have h11 : g9.X11.toBitVec = m1 := by
      change (g9.getXReg .X11).toBitVec = m1
      rw [ho9 .X11 (by simp), ho8 .X11 (by simp), ho7 .X11 (by simp),
          ho6 .X11 (by simp), ho5 .X11 (by simp)]; exact hm1
    have h12 : g9.X12.toBitVec = m2 := by
      change (g9.getXReg .X12).toBitVec = m2
      rw [ho9 .X12 (by simp), ho8 .X12 (by simp), ho7 .X12 (by simp),
          ho6 .X12 (by simp)]; exact hm2
    have h13 : g9.X13.toBitVec = m3 := by
      change (g9.getXReg .X13).toBitVec = m3
      rw [ho9 .X13 (by simp), ho8 .X13 (by simp), ho7 .X13 (by simp)]; exact hm3
    have h14 : g9.X14.toBitVec = m4 := by
      change (g9.getXReg .X14).toBitVec = m4
      rw [ho9 .X14 (by simp), ho8 .X14 (by simp)]; exact hm4
    have h15 : g9.X15.toBitVec = m5 := by
      change (g9.getXReg .X15).toBitVec = m5
      rw [ho9 .X15 (by simp)]; exact hm5
    rw [h10, h11, h12, h13, h14, h15]
  -- Step D: Final `acc + m`, conditional sub `p`, store `[x0]`, `ret` (offsets 170..195)
  refine step_mont_add_m_finish (k := 170)
    (s0 := .X16) (s1 := .X17) (s2 := .X19) (s3 := .X20) (s4 := .X21) (s5 := .X22)
    (ctop := .X7) (k1r := .X23)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (by simp)
    (T := a.toNat * a.toNat) (bf := bf) (old := old) (ra := ra) (R := R)
    (mul_lt_p_mul_R ha ha) hctop9
    (by rw [halt9, ho9 .X16 (by simp), hz6, ho9 .X17 (by simp), hz7,
            ho9 .X19 (by simp), hz8, hq9, hq10, hq11]; exact hmont_all)
    (by have := hpres9 .X30 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this]; exact hlr)
    (by have := hpres9 .X0 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this]; exact hmem) ?_
  intro res s' hcan hfp hreg hbase _ hm_fin
  rcases hbase with ⟨hx0', hsp', h24', h25', h26', h27', h28', h29', h30', hv'⟩
  try dsimp only at hx0' hsp' h24' h25' h26' h27' h28' h29' h30' hv'
  have hx0_9 := hpres9 .X0 (by simp)
  refine ⟨rfl, res, hcan, mul_canonical_toFpMont hfp, hreg,
    ⟨hx0'.trans hx0_9, hsp'.trans hsp9_s,
     h24'.trans (hpres9 .X24 (by simp)), h25'.trans (hpres9 .X25 (by simp)),
     h26'.trans (hpres9 .X26 (by simp)), h27'.trans (hpres9 .X27 (by simp)),
     h28'.trans (hpres9 .X28 (by simp)), h29'.trans (hpres9 .X29 (by simp)),
     h30'.trans (hpres9 .X30 (by simp)), hv'⟩,
    by dsimp only [Reg64s.getXReg] at hx0_9; rw [hx0_9] at hm_fin; exact hm_fin⟩

/-! ### Exported wrapper `ecp_nistz384_sqr_mont` (15 directives, 64B stack) -/

theorem ecp_nistz384_sqr_mont_spec_general {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_sqr_mont.length = Asm.ecp_nistz384_sqr_mont)
    {hmem_entry : "ecp_nistz384_sqr_mont" ∈ Kraken.Program.labels prog}
    {hmem_callee : "__ecp_nistz384_sqr_mont" ∈ Kraken.Program.labels prog}
    (hlbl_callee : L.label? "__ecp_nistz384_sqr_mont" = prog.toExecutable.labels.label? "__ecp_nistz384_sqr_mont")
    (hcallee : ∀ (a old : Limbs6) (ra' : Int64) (R' : DataMem → Prop),
      CallSpec prog ra'
        (fun s => a.Canonical ∧ ArgLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra'.toBitVec ∧
          s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R')
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFpMont = a.toFpMont * a.toFpMont ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedSqr s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R')
        "__ecp_nistz384_sqr_mont" (L := L))
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec prog ra
      (fun t => a.Canonical ∧
        AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFpMont = a.toFpMont * a.toFpMont ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      "ecp_nistz384_sqr_mont" (L := L) := by
  rw [callSpec_eq_of_getElem? (slice_getElem? hk (i := 0) rfl)]
  rintro t ⟨ha, ⟨hsp, hlr, hmem⟩, hPa, hPout⟩
  refine step_label (slice_getElem? hk (i := 0) rfl) ?_
  refine step_fragment_slice (k := k + 1) (k' := k + 6)
    (save64Prologue_spec L P) ⟨hsp, hmem⟩ ?_ rfl
    (slice_of_slice hk (off := 1) (sub := save64Prologue) rfl (by decide))
  rintro s1 ⟨hr1, hv1, hm1⟩
  let Ssave := Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
      t.regs.X23.toBitVec t.regs.X24.toBitVec
  have hm1_a : s1.dmem =⋆ Limbs6At (s1.regs.getXReg .X1).toBitVec a ⋆ (Ssave ⋆ R_a) := by
    have := sep_lift (fun _ h => hPa _ h) hm1
    rw [hr1]; simp_xreg_fast; dsimp only [Reg64s.getXReg, Ssave]; ecancel using this
  refine step_ldp6_reg (k := k + 6)
    (slice_getElem? hk (i := 6) rfl) (slice_getElem? hk (i := 7) rfl) (slice_getElem? hk (i := 8) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := a)
    (by simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hm1_a) ?_
  have hm1_out : s1.dmem =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ (Ssave ⋆ R_out) := by
    have := sep_lift (fun _ h => hPout _ h) hm1; dsimp only [Ssave]; ecancel using this
  refine step_bl_callSpec (k := k + 9) (slice_getElem? hk (i := 9) rfl) hlbl_callee
    (hcallee a old (prog.toExecutable.addrOf (k + 10)) (Ssave ⋆ R_out))
    (by refine ⟨ha, by dsimp only [ArgLimbs]; simp_xreg_fast, by simp_xreg_fast, ?_⟩
        dsimp only; rw [hr1]; simp_xreg_fast; exact hm1_out) ?_
  rintro s2 ⟨res, hcan, hfm, _, ⟨_, hsp2, _, h25, h26, h27, h28, _, _, hv2⟩, hm2⟩
  dsimp only at hsp2 h25 h26 h27 h28 hv2 hm2
  rw [hr1] at hsp2 h25 h26 h27 h28 hm2
  simp_xreg_fast at hsp2 h25 h26 h27 h28 hm2
  have hsp2_bv : s2.regs.SP.toBitVec = t.regs.SP.toBitVec - 64#64 := by rw [hsp2]
  refine step_call_slice (k := k + 10)
    (restore64Epilogue_spec L ra t.regs.X29.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec
      t.regs.X22.toBitVec t.regs.X23.toBitVec t.regs.X24.toBitVec
      (Limbs6At t.regs.X0.toBitVec res ⋆ R_out))
    (by refine ⟨by dsimp only [EntryAligned]; rw [hsp2_bv]; exact aligned16_sub hsp (by decide), ?_⟩
        rw [hsp2_bv, ← hlr]; try dsimp only [Ssave] at hm2; ecancel using hm2) ?_
    (slice_of_slice hk (off := 10) (sub := restore64Epilogue) rfl (by decide))
  rintro s3 ⟨hsp3, h19, h20, h21, h22, h23, h24, h25', h26', h27', h28', h29', hv3, hm3⟩
  refine ⟨rfl, res, hcan, hfm,
    ⟨⟨by rw [hsp3, hsp2_bv]; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       h25'.trans h25, h26'.trans h26, h27'.trans h27, h28'.trans h28,
       UInt64.eq_of_toBitVec_eq h29'⟩,
      by rw [hsp2_bv] at hm3; dsimp only [Reserve]; ecancel using hm3⟩,
     by dsimp only [SavedVRegs]; rw [hv3, hv2, hv1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

end P384.FieldSqrMont
