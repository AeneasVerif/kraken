import P384AArch64.OrdSpec
import P384AArch64.CommonFrags

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack
open P384.FragTactics
open P384.InstrRules
open P384.CommonFrags
open P384.OrdSpec

namespace P384.OrdRed

/-! ### 1. Parameterized 19-instruction order-`n` Montgomery word reduction
    Shared across ALL 6 rounds of `ecp_nistz384_ord_mul_mont` AND ALL 6 rounds of `ecp_nistz384_ord_sqr_mont`! -/

private theorem step_ord_word_red_q {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx t0 t1 t2 t3 t4 : XReg}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .MADD (.low (.reg .X1) .W64) (.low (.reg rx) .W64) (.low (.reg .X28) .W64) (.low .XZR .W64)⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .UMULH (.low (.reg t0) .W64) (.low (.reg .X1) .W64) (.low (.reg .X25) .W64)⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .MADD (.low (.reg t3) .W64) (.low (.reg .X1) .W64) (.low (.reg .X26) .W64) (.low .XZR .W64)⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .UMULH (.low (.reg t1) .W64) (.low (.reg .X1) .W64) (.low (.reg .X26) .W64)⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .MADD (.low (.reg t4) .W64) (.low (.reg .X1) .W64) (.low (.reg .X27) .W64) (.low .XZR .W64)⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .UMULH (.low (.reg t2) .W64) (.low (.reg .X1) .W64) (.low (.reg .X27) .W64)⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .ADDS_s (.low (.reg t0) .W64) (.low (.reg t0) .W64) ⟨.low (.reg t3) .W64, 0, .LSL⟩⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .ADCS (.low (.reg t1) .W64) (.low (.reg t1) .W64) (.low (.reg t4) .W64)⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .ADC (.low (.reg t2) .W64) (.low (.reg t2) .W64) (.low .XZR .W64)⟩))
    (hdisj : [rx, t0, t1, t2, t3, t4, .X1, .X25, .X26, .X27, .X28].Nodup)
    {s : MachineData} {post : @Post MachineState}
    (h25 : s.regs.X25.toBitVec = nC0) (h26 : s.regs.X26.toBitVec = nC1)
    (h27 : s.regs.X27.toBitVec = nC2) (h28 : s.regs.X28.toBitVec = nK_bv)
    (hk : ∀ (q0 q1 q2 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      let x := (s.regs.getXReg rx).toBitVec
      let m := x * nK_bv
      (q0.toNat : ℤ) + 2 ^ 64 * (q1.toNat : ℤ) + 2 ^ 128 * (q2.toNat : ℤ) =
        (((m.toNat * nC0.toNat) / 2 ^ 64 : ℕ) : ℤ) +
        (m.toNat : ℤ) * (nC1.toNat : ℤ) + 2 ^ 64 * ((m.toNat : ℤ) * (nC2.toNat : ℤ)) →
      (g.getXReg t0).toBitVec = q0 → (g.getXReg t1).toBitVec = q1 → (g.getXReg t2).toBitVec = q2 →
      (g.getXReg .X1).toBitVec = m →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [t0, t1, t2, t3, t4, .X1] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 9)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩, _⟩
  have h25' : (s.regs.getXReg .X25).toBitVec = nC0 := h25
  have h26' : (s.regs.getXReg .X26).toBitVec = nC1 := h26
  have h27' : (s.regs.getXReg .X27).toBitVec = nC2 := h27
  have h28' : (s.regs.getXReg .X28).toBitVec = nK_bv := h28
  let x := (s.regs.getXReg rx).toBitVec
  let m := x * nK_bv
  refine step_mul h0 ?_; refine step_umulh h1 ?_; refine step_mul h2 ?_
  refine step_umulh h3 ?_; refine step_mul h4 ?_; refine step_umulh h5 ?_
  refine step_adds_rr h6 fun q0 cq0 stq0 _ hstq0 hq0 => ?_
  refine step_adcs_rr h7 fun q1 cq1 stq1 hstq1 hq1 => ?_
  refine step_adc_rr h8 fun q2 cq2 _ hq2 => ?_
  simp_xreg_fast at hq0 hq1 hq2
  simp only [h25', h26', h27', h28'] at hq0 hq1 hq2
  rw [hstq0] at hq1; rw [hstq1] at hq2
  have hq_exact : (q0.toNat : ℤ) + 2 ^ 64 * (q1.toNat : ℤ) + 2 ^ 128 * (q2.toNat : ℤ) =
      (((m.toNat * nC0.toNat) / 2 ^ 64 : ℕ) : ℤ) +
      (m.toNat : ℤ) * (nC1.toNat : ℤ) + 2 ^ 64 * ((m.toNat : ℤ) * (nC2.toNat : ℤ)) := by
    have hm0 := mul64_umulh_eq m nC0
    have hm1 := mul64_umulh_eq m nC1
    have hm2 := mul64_umulh_eq m nC2
    have hum0 : (((BitVec.ofInt 128 (m.unsigned * nC0.unsigned)).extractLsb' 64 64).toNat : ℤ) =
        (((m.toNat * nC0.toNat) / 2 ^ 64 : ℕ) : ℤ) := by
      have : (m * nC0).toNat = (m.toNat * nC0.toNat) % 2 ^ 64 := BitVec.toNat_mul m nC0
      omega
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hq2
    rw [hcin cq0] at hq0; rw [hcin cq1] at hq1; rw [hcin cq2] at hq2
    have hsum : (q0.toNat : ℤ) + 2 ^ 64 * (q1.toNat : ℤ) + 2 ^ 128 * (q2.toNat : ℤ) +
        2 ^ 192 * (if cq2 then (1 : ℤ) else 0) =
        (((m.toNat * nC0.toNat) / 2 ^ 64 : ℕ) : ℤ) +
        (m.toNat : ℤ) * (nC1.toNat : ℤ) + 2 ^ 64 * ((m.toNat : ℤ) * (nC2.toNat : ℤ)) := by
      linear_combination hq0 + 2 ^ 64 * hq1 + 2 ^ 128 * hq2 + hum0 + hm1 + 2 ^ 64 * hm2
    have hlt : (m.toNat * nC0.toNat) / 2 ^ 64 + m.toNat * nC1.toNat + 2 ^ 64 * (m.toNat * nC2.toNat) < 2 ^ 192 := by
      have hnC2_lt : nC2.toNat < 2 ^ 62 := by unfold nC2; decide
      have hdiv : (m.toNat * nC0.toNat) / 2 ^ 64 < 2 ^ 64 := by
        have := m.isLt; have := nC0.isLt
        have hmul : m.toNat * nC0.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' m.isLt nC0.isLt
        omega
      have h1 : m.toNat * nC1.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' m.isLt nC1.isLt
      have h2 : m.toNat * nC2.toNat < 2 ^ 64 * 2 ^ 62 := Nat.mul_lt_mul'' m.isLt hnC2_lt
      omega
    cases cq2
    · simpa only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] using hsum
    · simp only [↓reduceIte, mul_one] at hsum
      have hltZ : (((m.toNat * nC0.toNat) / 2 ^ 64 : ℕ) : ℤ) +
          (m.toNat : ℤ) * (nC1.toNat : ℤ) + 2 ^ 64 * ((m.toNat : ℤ) * (nC2.toNat : ℤ)) < 2 ^ 192 := by
        exact_mod_cast hlt
      linarith [Int.natCast_nonneg q0.toNat, Int.natCast_nonneg q1.toNat, Int.natCast_nonneg q2.toNat]
  refine hk q0 q1 q2 _ stq1 hq_exact
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast; rw [h28'])
    (by simp only [setRegOrZr64_reg, setXReg_SP])
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨ht0, ht1, ht2, ht3, ht4, hx1⟩
        simp only [setRegOrZr64_reg,
          getXReg_setXReg_ne _ (Ne.symm ht2), getXReg_setXReg_ne _ (Ne.symm ht1),
          getXReg_setXReg_ne _ (Ne.symm ht0), getXReg_setXReg_ne _ (Ne.symm ht4),
          getXReg_setXReg_ne _ (Ne.symm ht3), getXReg_setXReg_ne _ (Ne.symm hx1)])

theorem step_ord_word_red {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx a1 a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 : XReg}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .MADD (.low (.reg .X1) .W64) (.low (.reg rx) .W64) (.low (.reg .X28) .W64) (.low .XZR .W64)⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .UMULH (.low (.reg t0) .W64) (.low (.reg .X1) .W64) (.low (.reg .X25) .W64)⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .MADD (.low (.reg t3) .W64) (.low (.reg .X1) .W64) (.low (.reg .X26) .W64) (.low .XZR .W64)⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .UMULH (.low (.reg t1) .W64) (.low (.reg .X1) .W64) (.low (.reg .X26) .W64)⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .MADD (.low (.reg t4) .W64) (.low (.reg .X1) .W64) (.low (.reg .X27) .W64) (.low .XZR .W64)⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .UMULH (.low (.reg t2) .W64) (.low (.reg .X1) .W64) (.low (.reg .X27) .W64)⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .ADDS_s (.low (.reg t0) .W64) (.low (.reg t0) .W64) ⟨.low (.reg t3) .W64, 0, .LSL⟩⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .ADCS (.low (.reg t1) .W64) (.low (.reg t1) .W64) (.low (.reg t4) .W64)⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .ADC (.low (.reg t2) .W64) (.low (.reg t2) .W64) (.low .XZR .W64)⟩))
    (h9  : prog[k + 9]?  = some (.instr ⟨.W64, .SUBS_s (.low (.reg a1) .W64) (.low (.reg a1) .W64) ⟨.low (.reg t0) .W64, 0, .LSL⟩⟩))
    (h10 : prog[k + 10]? = some (.instr ⟨.W64, .SBCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg t1) .W64)⟩))
    (h11 : prog[k + 11]? = some (.instr ⟨.W64, .SBCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg t2) .W64)⟩))
    (h12 : prog[k + 12]? = some (.instr ⟨.W64, .SBCS (.low (.reg a4) .W64) (.low (.reg a4) .W64) (.low .XZR .W64)⟩))
    (h13 : prog[k + 13]? = some (.instr ⟨.W64, .SBCS (.low (.reg a5) .W64) (.low (.reg a5) .W64) (.low .XZR .W64)⟩))
    (h14 : prog[k + 14]? = some (.instr ⟨.W64, .SBCS (.low (.reg a6) .W64) (.low (.reg a6) .W64) (.low .XZR .W64)⟩))
    (h15 : prog[k + 15]? = some (.instr ⟨.W64, .SBC (.low (.reg a7) .W64) (.low (.reg a7) .W64) (.low .XZR .W64)⟩))
    (h16 : prog[k + 16]? = some (.instr ⟨.W64, .ADDS_s (.low (.reg a6) .W64) (.low (.reg a6) .W64) ⟨.low (.reg .X1) .W64, 0, .LSL⟩⟩))
    (h17 : prog[k + 17]? = some (.instr ⟨.W64, .ADC (.low (.reg a7) .W64) (.low (.reg a7) .W64) (.low .XZR .W64)⟩))
    (h18 : prog[k + 18]? = some (.instr ⟨.W64, .ORR_s (.low (.reg rx) .W64) (.low .XZR .W64) ⟨.low .XZR .W64, 0, .LSL⟩⟩))
    (hdisj : [rx, a1, a2, a3, a4, a5, a6, a7, t0, t1, t2, t3, t4, .X1, .X25, .X26, .X27, .X28].Nodup := by simp)
    {s : MachineData} {post : @Post MachineState}
    (h25 : s.regs.X25.toBitVec = nC0) (h26 : s.regs.X26.toBitVec = nC1)
    (h27 : s.regs.X27.toBitVec = nC2) (h28 : s.regs.X28.toBitVec = nK_bv)
    (hbound :
      let x := (s.regs.getXReg rx).toBitVec
      let S := (Limbs6.mk (s.regs.getXReg a1).toBitVec (s.regs.getXReg a2).toBitVec
        (s.regs.getXReg a3).toBitVec (s.regs.getXReg a4).toBitVec
        (s.regs.getXReg a5).toBitVec (s.regs.getXReg a6).toBitVec).toNat +
        2 ^ 384 * (s.regs.getXReg a7).toBitVec.toNat
      x.toNat + 2 ^ 64 * S + (x * nK_bv).toNat * n < 2 ^ 512)
    (hk : ∀ (n1 n2 n3 n4 n5 n6 n7 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      let x := (s.regs.getXReg rx).toBitVec
      let m := x * nK_bv
      let S : ℕ := (Limbs6.mk (s.regs.getXReg a1).toBitVec (s.regs.getXReg a2).toBitVec
        (s.regs.getXReg a3).toBitVec (s.regs.getXReg a4).toBitVec
        (s.regs.getXReg a5).toBitVec (s.regs.getXReg a6).toBitVec).toNat +
        2 ^ 384 * (s.regs.getXReg a7).toBitVec.toNat
      let S' : ℕ := (Limbs6.mk n1 n2 n3 n4 n5 n6).toNat + 2 ^ 384 * n7.toNat
      2 ^ 64 * (S' : ℤ) = (x.toNat : ℤ) + 2 ^ 64 * (S : ℤ) + (m.toNat : ℤ) * (n : ℤ) →
      (g.getXReg a1).toBitVec = n1 → (g.getXReg a2).toBitVec = n2 → (g.getXReg a3).toBitVec = n3 →
      (g.getXReg a4).toBitVec = n4 → (g.getXReg a5).toBitVec = n5 → (g.getXReg a6).toBitVec = n6 →
      (g.getXReg a7).toBitVec = n7 → (g.getXReg rx).toBitVec = 0#64 →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [rx, a1, a2, a3, a4, a5, a6, a7, t0, t1, t2, t3, t4, .X1] →
        g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 19)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hdisj_q : [rx, t0, t1, t2, t3, t4, .X1, .X25, .X26, .X27, .X28].Nodup :=
    hdisj.sublist (.cons₂ _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ .slnil))))))))))))))))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _⟩,
    ⟨_, _, _, _, _⟩,
    ⟨_, _, _, _⟩, _⟩
  let x := (s.regs.getXReg rx).toBitVec
  let m := x * nK_bv
  refine step_ord_word_red_q h0 h1 h2 h3 h4 h5 h6 h7 h8 hdisj_q h25 h26 h27 h28
    fun q0 q1 q2 gq _ hq_exact hgq_t0 hgq_t1 hgq_t2 hgq_x1 hgq_sp hgq_o => ?_
  have hgq_a1 : gq.getXReg a1 = s.regs.getXReg a1 := hgq_o a1 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  have hgq_a2 : gq.getXReg a2 = s.regs.getXReg a2 := hgq_o a2 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  have hgq_a3 : gq.getXReg a3 = s.regs.getXReg a3 := hgq_o a3 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  have hgq_a4 : gq.getXReg a4 = s.regs.getXReg a4 := hgq_o a4 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  have hgq_a5 : gq.getXReg a5 = s.regs.getXReg a5 := hgq_o a5 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  have hgq_a6 : gq.getXReg a6 = s.regs.getXReg a6 := hgq_o a6 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  have hgq_a7 : gq.getXReg a7 = s.regs.getXReg a7 := hgq_o a7 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  refine step_subs_rr h9 fun d1 b1 stb1 hstb1 hd1 => ?_
  refine step_sbcs_rr h10 fun d2 b2 stb2 hstb2 _ hd2 => ?_
  refine step_sbcs_rr h11 fun d3 b3 stb3 hstb3 _ hd3 => ?_
  refine step_sbcs_rr h12 fun d4 b4 stb4 hstb4 _ hd4 => ?_
  refine step_sbcs_rr h13 fun d5 b5 stb5 hstb5 _ hd5 => ?_
  refine step_sbcs_rr h14 fun d6 b6 stb6 hstb6 _ hd6 => ?_
  refine step_sbc_rr h15 fun d7 b7 _ hd7 => ?_
  refine step_adds_rr h16 fun n6 ca0 sta0 _ hsta0 hn6 => ?_
  refine step_adc_rr h17 fun n7 ca1 _ hn7 => ?_
  refine step_orr_rr h18 ?_
  simp_xreg_fast at hd1 hd2 hd3 hd4 hd5 hd6 hd7 hn6 hn7
  rw [hgq_a1, hgq_t0] at hd1; rw [hgq_a2, hgq_t1, hstb1] at hd2; rw [hgq_a3, hgq_t2, hstb2] at hd3
  rw [hgq_a4, hstb3] at hd4; rw [hgq_a5, hstb4] at hd5; rw [hgq_a6, hstb5] at hd6; rw [hgq_a7, hstb6] at hd7
  rw [hgq_x1] at hn6; rw [hsta0] at hn7
  have hword := ord_word_red_aarch64 (x := x) (m := m) (q0 := q0) (q1 := q1) (q2 := q2) rfl hq_exact
  let q_hi : ℕ := q0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat
  let S : ℕ := (Limbs6.mk (s.regs.getXReg a1).toBitVec (s.regs.getXReg a2).toBitVec
      (s.regs.getXReg a3).toBitVec (s.regs.getXReg a4).toBitVec
      (s.regs.getXReg a5).toBitVec (s.regs.getXReg a6).toBitVec).toNat +
      2 ^ 384 * (s.regs.getXReg a7).toBitVec.toNat
  let S' : ℕ := (Limbs6.mk d1 d2 d3 d4 d5 d6).toNat + 2 ^ 384 * d7.toNat
  let S'' : ℕ := (Limbs6.mk d1 d2 d3 d4 d5 n6).toNat + 2 ^ 384 * n7.toNat
  have hsub : (S' : ℤ) - (if !b7 then (2 ^ 448 : ℤ) else 0) = (S : ℤ) - (q_hi : ℤ) := by
    have hbn : ∀ b : Bool, (if !b then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if !b then (1 : ℤ) else 0) :=
      fun b => by cases b <;> norm_num
    have hb448 : (if !b7 then (2 ^ 448 : ℤ) else 0) = 2 ^ 448 * (if !b7 then (1 : ℤ) else 0) := by
      cases b7 <;> norm_num
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hd4 hd5 hd6 hd7
    rw [hbn b1] at hd1; rw [hbn b2] at hd2; rw [hbn b3] at hd3; rw [hbn b4] at hd4
    rw [hbn b5] at hd5; rw [hbn b6] at hd6; rw [hbn b7] at hd7
    rw [hb448]; dsimp only [S', S, q_hi, Limbs6.toNat]; push_cast
    linear_combination hd1 + 2 ^ 64 * hd2 + 2 ^ 128 * hd3 + 2 ^ 192 * hd4 +
      2 ^ 256 * hd5 + 2 ^ 320 * hd6 + 2 ^ 384 * hd7
  have hadd : (S'' : ℤ) + (if ca1 then (2 ^ 448 : ℤ) else 0) =
      (S' : ℤ) + (m.toNat : ℤ) * (2 ^ 320 : ℤ) := by
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    have hc448 : (if ca1 then (2 ^ 448 : ℤ) else 0) = 2 ^ 448 * (if ca1 then (1 : ℤ) else 0) := by
      cases ca1 <;> norm_num
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hn7
    rw [hcin ca0] at hn6; rw [hcin ca1] at hn7
    rw [hc448]; dsimp only [S'', S', Limbs6.toNat]; push_cast
    linear_combination 2 ^ 320 * hn6 + 2 ^ 384 * hn7
  have hS''_lt : S'' < 2 ^ 448 := by
    dsimp only [S'']
    have := (Limbs6.mk d1 d2 d3 d4 d5 n6).toNat_lt
    have := n7.isLt
    omega
  have hexact := ord_red_step_exact hS''_lt hbound (by exact hword) hsub hadd
  refine hk d1 d2 d3 d4 d5 n6 n7 _ sta0 hexact
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast; rfl)
    (by simp only [setRegOrZr64_reg, setXReg_SP]; exact hgq_sp)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨hrx, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ht0, ht1, ht2, ht3, ht4, hx1⟩
        simp only [setRegOrZr64_reg,
          getXReg_setXReg_ne _ (Ne.symm hrx), getXReg_setXReg_ne _ (Ne.symm ha7),
          getXReg_setXReg_ne _ (Ne.symm ha6), getXReg_setXReg_ne _ (Ne.symm ha5),
          getXReg_setXReg_ne _ (Ne.symm ha4), getXReg_setXReg_ne _ (Ne.symm ha3),
          getXReg_setXReg_ne _ (Ne.symm ha2), getXReg_setXReg_ne _ (Ne.symm ha1)]
        exact hgq_o r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ht0, ht1, ht2, ht3, ht4, hx1⟩))

/-! ### 2. Parameterized 28-instruction order-`n` mul-acc round (`ldr x3` + 7-limb mul-acc)
    Shared across rounds 1..5 of `ecp_nistz384_ord_mul_mont`! -/

private theorem step_ord_mulacc7_p1a {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {a0 a1 a2 a3 : XReg} {bOff : Int64}
    (hldr : prog[k]?      = some (.instr ⟨.W64, .LDR (.low (.reg .X3) .W64) (.addr ⟨.low (.reg .X2) .W64, .imm ⟨.int64 bOff, none⟩⟩)⟩))
    (h0   : prog[k + 1]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h1   : prog[k + 2]?  = some (.instr ⟨.W64, .ADDS_s (.low (.reg a0) .W64) (.low (.reg a0) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (h2   : prog[k + 3]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) (.low (.reg .X3) .W64)⟩))
    (h3   : prog[k + 4]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X11) .W64) (.low (.reg .X5) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h4   : prog[k + 5]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a1) .W64) (.low (.reg a1) .W64) (.low (.reg .X11) .W64)⟩))
    (h5   : prog[k + 6]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X11) .W64) (.low (.reg .X5) .W64) (.low (.reg .X3) .W64)⟩))
    (h6   : prog[k + 7]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h7   : prog[k + 8]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg .X12) .W64)⟩))
    (h8   : prog[k + 9]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) (.low (.reg .X3) .W64)⟩))
    (h9   : prog[k + 10]? = some (.instr ⟨.W64, .MADD (.low (.reg .X13) .W64) (.low (.reg .X7) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h10  : prog[k + 11]? = some (.instr ⟨.W64, .ADCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg .X13) .W64)⟩))
    (h11  : prog[k + 12]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X13) .W64) (.low (.reg .X7) .W64) (.low (.reg .X3) .W64)⟩))
    (hdisj : [a0, a1, a2, a3, .X2, .X3, .X4, .X5, .X6, .X7, .X10, .X11, .X12, .X13].Nodup)
    {s : MachineData} {a : Limbs6} {bj : BitVec 64} {R_b : DataMem → Prop} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hmb : s.dmem =⋆ Word64At (s.regs.X2.toBitVec + bOff.toBitVec) bj ⋆ R_b)
    (hk : ∀ (u0 u1 u2 u3 : BitVec 64) (c3 : Bool) (g : Reg64s) (st : StatusFlags),
      st.c = c3 →
      (u0.toNat : ℤ) + 2 ^ 64 * (u1.toNat : ℤ) + 2 ^ 128 * (u2.toNat : ℤ) + 2 ^ 192 * (u3.toNat : ℤ) +
        2 ^ 256 * (if c3 then (1 : ℤ) else 0) =
        ((s.regs.getXReg a0).toBitVec.toNat : ℤ) + 2 ^ 64 * ((s.regs.getXReg a1).toBitVec.toNat : ℤ) +
        2 ^ 128 * ((s.regs.getXReg a2).toBitVec.toNat : ℤ) + 2 ^ 192 * ((s.regs.getXReg a3).toBitVec.toNat : ℤ) +
        ((a.l0 * bj).toNat : ℤ) + 2 ^ 64 * ((a.l1 * bj).toNat : ℤ) +
        2 ^ 128 * ((a.l2 * bj).toNat : ℤ) + 2 ^ 192 * ((a.l3 * bj).toNat : ℤ) →
      (g.getXReg a0).toBitVec = u0 → (g.getXReg a1).toBitVec = u1 →
      (g.getXReg a2).toBitVec = u2 → (g.getXReg a3).toBitVec = u3 →
      (g.getXReg .X3).toBitVec = bj →
      (g.getXReg .X10).toBitVec = (BitVec.ofInt 128 (a.l0.unsigned * bj.unsigned)).extractLsb' 64 64 →
      (g.getXReg .X11).toBitVec = (BitVec.ofInt 128 (a.l1.unsigned * bj.unsigned)).extractLsb' 64 64 →
      (g.getXReg .X12).toBitVec = (BitVec.ofInt 128 (a.l2.unsigned * bj.unsigned)).extractLsb' 64 64 →
      (g.getXReg .X13).toBitVec = (BitVec.ofInt 128 (a.l3.unsigned * bj.unsigned)).extractLsb' 64 64 →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [a0, a1, a2, a3, .X3, .X10, .X11, .X12, .X13] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 13)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  have ha0 : (s.regs.getXReg .X4).toBitVec = a.l0 := by rw [← ha]; rfl
  have ha1 : (s.regs.getXReg .X5).toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : (s.regs.getXReg .X6).toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : (s.regs.getXReg .X7).toBitVec = a.l3 := by rw [← ha]; rfl
  refine step_ldr_reg hldr (val := bj) hmb ?_
  refine step_mul h0 ?_; refine step_adds_rr h1 fun u0 c0 st0 _ hst0 hu0 => ?_; refine step_umulh h2 ?_
  refine step_mul h3 ?_; refine step_adcs_rr h4 fun u1 c1 st1 hst1 hu1 => ?_; refine step_umulh h5 ?_
  refine step_mul h6 ?_; refine step_adcs_rr h7 fun u2 c2 st2 hst2 hu2 => ?_; refine step_umulh h8 ?_
  refine step_mul h9 ?_; refine step_adcs_rr h10 fun u3 c3 st3 hst3 hu3 => ?_; refine step_umulh h11 ?_
  simp_xreg_fast at hu0 hu1 hu2 hu3
  simp only [ha0, ha1, ha2, ha3] at hu0 hu1 hu2 hu3
  rw [hst0] at hu1; rw [hst1] at hu2; rw [hst2] at hu3
  have heq : (u0.toNat : ℤ) + 2 ^ 64 * (u1.toNat : ℤ) + 2 ^ 128 * (u2.toNat : ℤ) + 2 ^ 192 * (u3.toNat : ℤ) +
      2 ^ 256 * (if c3 then (1 : ℤ) else 0) =
      ((s.regs.getXReg a0).toBitVec.toNat : ℤ) + 2 ^ 64 * ((s.regs.getXReg a1).toBitVec.toNat : ℤ) +
      2 ^ 128 * ((s.regs.getXReg a2).toBitVec.toNat : ℤ) + 2 ^ 192 * ((s.regs.getXReg a3).toBitVec.toNat : ℤ) +
      ((a.l0 * bj).toNat : ℤ) + 2 ^ 64 * ((a.l1 * bj).toNat : ℤ) +
      2 ^ 128 * ((a.l2 * bj).toNat : ℤ) + 2 ^ 192 * ((a.l3 * bj).toNat : ℤ) := by
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [hcin c0] at hu0; rw [hcin c1] at hu1; rw [hcin c2] at hu2; rw [hcin c3] at hu3
    linear_combination hu0 + 2 ^ 64 * hu1 + 2 ^ 128 * hu2 + 2 ^ 192 * hu3
  refine hk u0 u1 u2 u3 c3 _ st3 hst3 heq
    (by simp_xreg_fast) (by simp_xreg_fast) (by simp_xreg_fast) (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast; rw [ha0])
    (by simp_xreg_fast; rw [ha1])
    (by simp_xreg_fast; rw [ha2])
    (by simp_xreg_fast; rw [ha3])
    (by simp only [setRegOrZr64_reg, setXReg_SP])
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨ha0', ha1', ha2', ha3', hx3, hx10, hx11, hx12, hx13⟩
        simp only [setRegOrZr64_reg,
          getXReg_setXReg_ne _ (Ne.symm hx13), getXReg_setXReg_ne _ (Ne.symm ha3'),
          getXReg_setXReg_ne _ (Ne.symm hx12), getXReg_setXReg_ne _ (Ne.symm ha2'),
          getXReg_setXReg_ne _ (Ne.symm hx11), getXReg_setXReg_ne _ (Ne.symm ha1'),
          getXReg_setXReg_ne _ (Ne.symm hx10), getXReg_setXReg_ne _ (Ne.symm ha0'),
          getXReg_setXReg_ne _ (Ne.symm hx3)])

private theorem step_ord_mulacc7_p1b {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {a4 a5 a6 a7 : XReg}
    (h12  : prog[k]?      = some (.instr ⟨.W64, .MADD (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h13  : prog[k + 1]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a4) .W64) (.low (.reg a4) .W64) (.low (.reg .X14) .W64)⟩))
    (h14  : prog[k + 2]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) (.low (.reg .X3) .W64)⟩))
    (h15  : prog[k + 3]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X15) .W64) (.low (.reg .X9) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h16  : prog[k + 4]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a5) .W64) (.low (.reg a5) .W64) (.low (.reg .X15) .W64)⟩))
    (h17  : prog[k + 5]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X15) .W64) (.low (.reg .X9) .W64) (.low (.reg .X3) .W64)⟩))
    (h18  : prog[k + 6]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a6) .W64) (.low (.reg a6) .W64) (.low .XZR .W64)⟩))
    (h19  : prog[k + 7]?  = some (.instr ⟨.W64, .ADC (.low (.reg a7) .W64) (.low (.reg a7) .W64) (.low .XZR .W64)⟩))
    (hdisj : [a4, a5, a6, a7, .X3, .X8, .X9, .X14, .X15].Nodup)
    {s : MachineData} {a4v a5v bj : BitVec 64} {c3 : Bool} {post : @Post MachineState}
    (ha4 : (s.regs.getXReg .X8).toBitVec = a4v)
    (ha5 : (s.regs.getXReg .X9).toBitVec = a5v)
    (hbj : (s.regs.getXReg .X3).toBitVec = bj)
    (ha7 : (s.regs.getXReg a7).toBitVec = 0#64)
    (hcf : s.status.c = c3)
    (hk : ∀ (u4 u5 u6 u7 : BitVec 64) (c7 : Bool) (g : Reg64s) (st : StatusFlags),
      (u4.toNat : ℤ) + 2 ^ 64 * (u5.toNat : ℤ) + 2 ^ 128 * (u6.toNat : ℤ) + 2 ^ 192 * (u7.toNat : ℤ) +
        2 ^ 256 * (if c7 then (1 : ℤ) else 0) =
        ((s.regs.getXReg a4).toBitVec.toNat : ℤ) + 2 ^ 64 * ((s.regs.getXReg a5).toBitVec.toNat : ℤ) +
        2 ^ 128 * ((s.regs.getXReg a6).toBitVec.toNat : ℤ) +
        ((a4v * bj).toNat : ℤ) + 2 ^ 64 * ((a5v * bj).toNat : ℤ) + (if c3 then (1 : ℤ) else 0) →
      (g.getXReg a4).toBitVec = u4 → (g.getXReg a5).toBitVec = u5 →
      (g.getXReg a6).toBitVec = u6 → (g.getXReg a7).toBitVec = u7 →
      (g.getXReg .X14).toBitVec = (BitVec.ofInt 128 (a4v.unsigned * bj.unsigned)).extractLsb' 64 64 →
      (g.getXReg .X15).toBitVec = (BitVec.ofInt 128 (a5v.unsigned * bj.unsigned)).extractLsb' 64 64 →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [a4, a5, a6, a7, .X14, .X15] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 8)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _⟩, _⟩
  refine step_mul h12 ?_; refine step_adcs_rr h13 fun u4 c4 st4 hst4 hu4 => ?_; refine step_umulh h14 ?_
  refine step_mul h15 ?_; refine step_adcs_rr h16 fun u5 c5 st5 hst5 hu5 => ?_; refine step_umulh h17 ?_
  refine step_adcs_rr h18 fun u6 c6 st6 hst6 hu6 => ?_
  refine step_adc_rr h19 fun u7 c7 _ hu7 => ?_
  simp_xreg_fast at hu4 hu5 hu6 hu7
  rw [ha4, hbj, hcf] at hu4; rw [ha5, hbj, hst4] at hu5; rw [hst5] at hu6; rw [ha7, hst6] at hu7
  have heq : (u4.toNat : ℤ) + 2 ^ 64 * (u5.toNat : ℤ) + 2 ^ 128 * (u6.toNat : ℤ) + 2 ^ 192 * (u7.toNat : ℤ) +
      2 ^ 256 * (if c7 then (1 : ℤ) else 0) =
      ((s.regs.getXReg a4).toBitVec.toNat : ℤ) + 2 ^ 64 * ((s.regs.getXReg a5).toBitVec.toNat : ℤ) +
      2 ^ 128 * ((s.regs.getXReg a6).toBitVec.toNat : ℤ) +
      ((a4v * bj).toNat : ℤ) + 2 ^ 64 * ((a5v * bj).toNat : ℤ) + (if c3 then (1 : ℤ) else 0) := by
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hu6 hu7
    rw [hcin c4] at hu4; rw [hcin c5] at hu5; rw [hcin c6] at hu6; rw [hcin c7] at hu7
    linear_combination hu4 + 2 ^ 64 * hu5 + 2 ^ 128 * hu6 + 2 ^ 192 * hu7
  refine hk u4 u5 u6 u7 c7 _ st6 heq
    (by simp_xreg_fast) (by simp_xreg_fast) (by simp_xreg_fast) (by simp_xreg_fast)
    (by simp_xreg_fast; rw [ha4, hbj])
    (by simp_xreg_fast; rw [ha5, hbj])
    (by simp only [setRegOrZr64_reg, setXReg_SP])
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨ha4', ha5', ha6', ha7', hx14, hx15⟩
        simp only [setRegOrZr64_reg,
          getXReg_setXReg_ne _ (Ne.symm ha7'), getXReg_setXReg_ne _ (Ne.symm ha6'),
          getXReg_setXReg_ne _ (Ne.symm hx15), getXReg_setXReg_ne _ (Ne.symm ha5'),
          getXReg_setXReg_ne _ (Ne.symm hx14), getXReg_setXReg_ne _ (Ne.symm ha4')])

private theorem step_ord_mulacc7_p2 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {a1 a2 a3 a4 a5 a6 a7 : XReg}
    (h20  : prog[k]?      = some (.instr ⟨.W64, .ADDS_s (.low (.reg a1) .W64) (.low (.reg a1) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (h21  : prog[k + 1]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg .X11) .W64)⟩))
    (h22  : prog[k + 2]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg .X12) .W64)⟩))
    (h23  : prog[k + 3]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a4) .W64) (.low (.reg a4) .W64) (.low (.reg .X13) .W64)⟩))
    (h24  : prog[k + 4]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a5) .W64) (.low (.reg a5) .W64) (.low (.reg .X14) .W64)⟩))
    (h25  : prog[k + 5]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a6) .W64) (.low (.reg a6) .W64) (.low (.reg .X15) .W64)⟩))
    (h26  : prog[k + 6]?  = some (.instr ⟨.W64, .ADC (.low (.reg a7) .W64) (.low (.reg a7) .W64) (.low .XZR .W64)⟩))
    (hdisj : [a1, a2, a3, a4, a5, a6, a7, .X10, .X11, .X12, .X13, .X14, .X15].Nodup)
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (d6 : Bool) (g : Reg64s) (st : StatusFlags),
      (((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat + 2 ^ 384 * w7.toNat : ℕ) : ℤ) +
        2 ^ 448 * (if d6 then (1 : ℤ) else 0) =
        (((Limbs6.mk (s.regs.getXReg a1).toBitVec (s.regs.getXReg a2).toBitVec
          (s.regs.getXReg a3).toBitVec (s.regs.getXReg a4).toBitVec
          (s.regs.getXReg a5).toBitVec (s.regs.getXReg a6).toBitVec).toNat +
          2 ^ 384 * (s.regs.getXReg a7).toBitVec.toNat : ℕ) : ℤ) +
        ((Limbs6.mk (s.regs.getXReg .X10).toBitVec (s.regs.getXReg .X11).toBitVec
          (s.regs.getXReg .X12).toBitVec (s.regs.getXReg .X13).toBitVec
          (s.regs.getXReg .X14).toBitVec (s.regs.getXReg .X15).toBitVec).toNat : ℤ) →
      (g.getXReg a1).toBitVec = w1 → (g.getXReg a2).toBitVec = w2 → (g.getXReg a3).toBitVec = w3 →
      (g.getXReg a4).toBitVec = w4 → (g.getXReg a5).toBitVec = w5 → (g.getXReg a6).toBitVec = w6 →
      (g.getXReg a7).toBitVec = w7 →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [a1, a2, a3, a4, a5, a6, a7] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 7)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, _⟩
  refine step_adds_rr h20 fun w1 d0 std0 _ hstd0 hw1 => ?_
  refine step_adcs_rr h21 fun w2 d1 std1 hstd1 hw2 => ?_
  refine step_adcs_rr h22 fun w3 d2 std2 hstd2 hw3 => ?_
  refine step_adcs_rr h23 fun w4 d3 std3 hstd3 hw4 => ?_
  refine step_adcs_rr h24 fun w5 d4 std4 hstd4 hw5 => ?_
  refine step_adcs_rr h25 fun w6 d5 std5 hstd5 hw6 => ?_
  refine step_adc_rr h26 fun w7 d6 _ hw7 => ?_
  simp_xreg_fast at hw1 hw2 hw3 hw4 hw5 hw6 hw7
  rw [hstd0] at hw2; rw [hstd1] at hw3; rw [hstd2] at hw4; rw [hstd3] at hw5; rw [hstd4] at hw6; rw [hstd5] at hw7
  have heq : (((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat + 2 ^ 384 * w7.toNat : ℕ) : ℤ) +
      2 ^ 448 * (if d6 then (1 : ℤ) else 0) =
      (((Limbs6.mk (s.regs.getXReg a1).toBitVec (s.regs.getXReg a2).toBitVec
        (s.regs.getXReg a3).toBitVec (s.regs.getXReg a4).toBitVec
        (s.regs.getXReg a5).toBitVec (s.regs.getXReg a6).toBitVec).toNat +
        2 ^ 384 * (s.regs.getXReg a7).toBitVec.toNat : ℕ) : ℤ) +
      ((Limbs6.mk (s.regs.getXReg .X10).toBitVec (s.regs.getXReg .X11).toBitVec
        (s.regs.getXReg .X12).toBitVec (s.regs.getXReg .X13).toBitVec
        (s.regs.getXReg .X14).toBitVec (s.regs.getXReg .X15).toBitVec).toNat : ℤ) := by
    have hcin : ∀ c : Bool, (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
      fun c => by cases c <;> norm_num
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hw7
    rw [hcin d0] at hw1; rw [hcin d1] at hw2; rw [hcin d2] at hw3; rw [hcin d3] at hw4
    rw [hcin d4] at hw5; rw [hcin d5] at hw6; rw [hcin d6] at hw7
    dsimp only [Limbs6.toNat]; push_cast
    linear_combination hw1 + 2 ^ 64 * hw2 + 2 ^ 128 * hw3 + 2 ^ 192 * hw4 +
      2 ^ 256 * hw5 + 2 ^ 320 * hw6 + 2 ^ 384 * hw7
  refine hk w1 w2 w3 w4 w5 w6 w7 d6 _ std5 heq
    (by simp_xreg_fast) (by simp_xreg_fast) (by simp_xreg_fast) (by simp_xreg_fast)
    (by simp_xreg_fast) (by simp_xreg_fast) (by simp_xreg_fast)
    (by simp only [setRegOrZr64_reg, setXReg_SP])
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨ha1', ha2', ha3', ha4', ha5', ha6', ha7'⟩
        simp only [setRegOrZr64_reg,
          getXReg_setXReg_ne _ (Ne.symm ha7'), getXReg_setXReg_ne _ (Ne.symm ha6'),
          getXReg_setXReg_ne _ (Ne.symm ha5'), getXReg_setXReg_ne _ (Ne.symm ha4'),
          getXReg_setXReg_ne _ (Ne.symm ha3'), getXReg_setXReg_ne _ (Ne.symm ha2'),
          getXReg_setXReg_ne _ (Ne.symm ha1')])

theorem step_ord_mulacc7 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {a0 a1 a2 a3 a4 a5 a6 a7 : XReg} {bOff : Int64}
    (hldr : prog[k]?      = some (.instr ⟨.W64, .LDR (.low (.reg .X3) .W64) (.addr ⟨.low (.reg .X2) .W64, .imm ⟨.int64 bOff, none⟩⟩)⟩))
    (h0   : prog[k + 1]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h1   : prog[k + 2]?  = some (.instr ⟨.W64, .ADDS_s (.low (.reg a0) .W64) (.low (.reg a0) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (h2   : prog[k + 3]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) (.low (.reg .X3) .W64)⟩))
    (h3   : prog[k + 4]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X11) .W64) (.low (.reg .X5) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h4   : prog[k + 5]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a1) .W64) (.low (.reg a1) .W64) (.low (.reg .X11) .W64)⟩))
    (h5   : prog[k + 6]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X11) .W64) (.low (.reg .X5) .W64) (.low (.reg .X3) .W64)⟩))
    (h6   : prog[k + 7]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h7   : prog[k + 8]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg .X12) .W64)⟩))
    (h8   : prog[k + 9]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) (.low (.reg .X3) .W64)⟩))
    (h9   : prog[k + 10]? = some (.instr ⟨.W64, .MADD (.low (.reg .X13) .W64) (.low (.reg .X7) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h10  : prog[k + 11]? = some (.instr ⟨.W64, .ADCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg .X13) .W64)⟩))
    (h11  : prog[k + 12]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X13) .W64) (.low (.reg .X7) .W64) (.low (.reg .X3) .W64)⟩))
    (h12  : prog[k + 13]? = some (.instr ⟨.W64, .MADD (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h13  : prog[k + 14]? = some (.instr ⟨.W64, .ADCS (.low (.reg a4) .W64) (.low (.reg a4) .W64) (.low (.reg .X14) .W64)⟩))
    (h14  : prog[k + 15]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) (.low (.reg .X3) .W64)⟩))
    (h15  : prog[k + 16]? = some (.instr ⟨.W64, .MADD (.low (.reg .X15) .W64) (.low (.reg .X9) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h16  : prog[k + 17]? = some (.instr ⟨.W64, .ADCS (.low (.reg a5) .W64) (.low (.reg a5) .W64) (.low (.reg .X15) .W64)⟩))
    (h17  : prog[k + 18]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X15) .W64) (.low (.reg .X9) .W64) (.low (.reg .X3) .W64)⟩))
    (h18  : prog[k + 19]? = some (.instr ⟨.W64, .ADCS (.low (.reg a6) .W64) (.low (.reg a6) .W64) (.low .XZR .W64)⟩))
    (h19  : prog[k + 20]? = some (.instr ⟨.W64, .ADC (.low (.reg a7) .W64) (.low (.reg a7) .W64) (.low .XZR .W64)⟩))
    (h20  : prog[k + 21]? = some (.instr ⟨.W64, .ADDS_s (.low (.reg a1) .W64) (.low (.reg a1) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (h21  : prog[k + 22]? = some (.instr ⟨.W64, .ADCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg .X11) .W64)⟩))
    (h22  : prog[k + 23]? = some (.instr ⟨.W64, .ADCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg .X12) .W64)⟩))
    (h23  : prog[k + 24]? = some (.instr ⟨.W64, .ADCS (.low (.reg a4) .W64) (.low (.reg a4) .W64) (.low (.reg .X13) .W64)⟩))
    (h24  : prog[k + 25]? = some (.instr ⟨.W64, .ADCS (.low (.reg a5) .W64) (.low (.reg a5) .W64) (.low (.reg .X14) .W64)⟩))
    (h25  : prog[k + 26]? = some (.instr ⟨.W64, .ADCS (.low (.reg a6) .W64) (.low (.reg a6) .W64) (.low (.reg .X15) .W64)⟩))
    (h26  : prog[k + 27]? = some (.instr ⟨.W64, .ADC (.low (.reg a7) .W64) (.low (.reg a7) .W64) (.low .XZR .W64)⟩))
    (hdisj : [a0, a1, a2, a3, a4, a5, a6, a7, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9,
              .X10, .X11, .X12, .X13, .X14, .X15].Nodup := by simp)
    {s : MachineData} {a : Limbs6} {bj : BitVec 64} {R_b : DataMem → Prop} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (ha7 : (s.regs.getXReg a7).toBitVec = 0#64)
    (hS : (Limbs6.mk (s.regs.getXReg a0).toBitVec (s.regs.getXReg a1).toBitVec
      (s.regs.getXReg a2).toBitVec (s.regs.getXReg a3).toBitVec
      (s.regs.getXReg a4).toBitVec (s.regs.getXReg a5).toBitVec).toNat +
      2 ^ 384 * (s.regs.getXReg a6).toBitVec.toNat < 2 * 2 ^ 384)
    (hmb : s.dmem =⋆ Word64At (s.regs.X2.toBitVec + bOff.toBitVec) bj ⋆ R_b)
    (hk : ∀ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (g : Reg64s) (st : StatusFlags),
      let S_in : ℕ := (Limbs6.mk (s.regs.getXReg a0).toBitVec (s.regs.getXReg a1).toBitVec
        (s.regs.getXReg a2).toBitVec (s.regs.getXReg a3).toBitVec
        (s.regs.getXReg a4).toBitVec (s.regs.getXReg a5).toBitVec).toNat +
        2 ^ 384 * (s.regs.getXReg a6).toBitVec.toNat
      let S_hi : ℕ := (Limbs6.mk w1 w2 w3 w4 w5 w6).toNat + 2 ^ 384 * w7.toNat
      (w0.toNat : ℤ) + 2 ^ 64 * (S_hi : ℤ) = (S_in : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) →
      (g.getXReg a0).toBitVec = w0 → (g.getXReg a1).toBitVec = w1 → (g.getXReg a2).toBitVec = w2 →
      (g.getXReg a3).toBitVec = w3 → (g.getXReg a4).toBitVec = w4 → (g.getXReg a5).toBitVec = w5 →
      (g.getXReg a6).toBitVec = w6 → (g.getXReg a7).toBitVec = w7 →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [a0, a1, a2, a3, a4, a5, a6, a7, .X3, .X10, .X11, .X12, .X13, .X14, .X15] →
        g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 28)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hdisj1a : [a0, a1, a2, a3, .X2, .X3, .X4, .X5, .X6, .X7, .X10, .X11, .X12, .X13].Nodup :=
    hdisj.sublist (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons _ (.cons _
        (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons _ (.cons _ .slnil))))))))))))))))))))))
  have hdisj1b : [a4, a5, a6, a7, .X3, .X8, .X9, .X14, .X15].Nodup :=
    hdisj.sublist (.cons _ (.cons _ (.cons _ (.cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _
      (.cons _ (.cons₂ _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons₂ _ (.cons₂ _
        (.cons _ (.cons _ (.cons _ (.cons _ (.cons₂ _ (.cons₂ _ .slnil))))))))))))))))))))))
  have hdisj2 : [a1, a2, a3, a4, a5, a6, a7, .X10, .X11, .X12, .X13, .X14, .X15].Nodup :=
    hdisj.sublist (.cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _
      (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
        (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ .slnil))))))))))))))))))))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩
  have ha4_s : (s.regs.getXReg .X8).toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5_s : (s.regs.getXReg .X9).toBitVec = a.l5 := by rw [← ha]; rfl
  refine step_ord_mulacc7_p1a hldr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hdisj1a ha hmb
    fun u0 u1 u2 u3 c3 g1 _ hcf1 heq1a hg1_0 hg1_1 hg1_2 hg1_3 hg1_3r hg1_10 hg1_11 hg1_12 hg1_13 hg1_sp hg1_o => ?_
  have hg1_x8 : (g1.getXReg .X8).toBitVec = a.l4 := by
    rw [hg1_o .X8 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by decide, by decide, by decide, by decide, by decide⟩)]; exact ha4_s
  have hg1_x9 : (g1.getXReg .X9).toBitVec = a.l5 := by
    rw [hg1_o .X9 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by decide, by decide, by decide, by decide, by decide⟩)]; exact ha5_s
  have hg1_a4 : g1.getXReg a4 = s.regs.getXReg a4 :=
    hg1_o a4 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  have hg1_a5 : g1.getXReg a5 = s.regs.getXReg a5 :=
    hg1_o a5 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  have hg1_a6 : g1.getXReg a6 = s.regs.getXReg a6 :=
    hg1_o a6 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  have hg1_a7 : g1.getXReg a7 = s.regs.getXReg a7 :=
    hg1_o a7 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by assumption, by assumption, by assumption, by assumption, by assumption⟩)
  refine step_ord_mulacc7_p1b (k := k + 13) h12 h13 h14 h15 h16 h17 h18 h19 hdisj1b
    hg1_x8 hg1_x9 hg1_3r (by rw [hg1_a7]; exact ha7) hcf1
    fun u4 u5 u6 u7 c7 g2 _ heq1b hg2_4 hg2_5 hg2_6 hg2_7 hg2_14 hg2_15 hg2_sp hg2_o => ?_
  try dsimp only at heq1b hg2_sp hg2_o
  rw [hg1_a4, hg1_a5, hg1_a6] at heq1b
  have hg2_0 : (g2.getXReg a0).toBitVec = u0 := by
    rw [hg2_o a0 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)]; exact hg1_0
  have hg2_1 : (g2.getXReg a1).toBitVec = u1 := by
    rw [hg2_o a1 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)]; exact hg1_1
  have hg2_2 : (g2.getXReg a2).toBitVec = u2 := by
    rw [hg2_o a2 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)]; exact hg1_2
  have hg2_3 : (g2.getXReg a3).toBitVec = u3 := by
    rw [hg2_o a3 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)]; exact hg1_3
  have hg2_10 : (g2.getXReg .X10).toBitVec = (BitVec.ofInt 128 (a.l0.unsigned * bj.unsigned)).extractLsb' 64 64 := by
    rw [hg2_o .X10 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by decide, by decide⟩)]; exact hg1_10
  have hg2_11 : (g2.getXReg .X11).toBitVec = (BitVec.ofInt 128 (a.l1.unsigned * bj.unsigned)).extractLsb' 64 64 := by
    rw [hg2_o .X11 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by decide, by decide⟩)]; exact hg1_11
  have hg2_12 : (g2.getXReg .X12).toBitVec = (BitVec.ofInt 128 (a.l2.unsigned * bj.unsigned)).extractLsb' 64 64 := by
    rw [hg2_o .X12 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by decide, by decide⟩)]; exact hg1_12
  have hg2_13 : (g2.getXReg .X13).toBitVec = (BitVec.ofInt 128 (a.l3.unsigned * bj.unsigned)).extractLsb' 64 64 := by
    rw [hg2_o .X13 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), Ne.symm (by assumption), by decide, by decide⟩)]; exact hg1_13
  refine step_ord_mulacc7_p2 (k := k + 21) h20 h21 h22 h23 h24 h25 h26 hdisj2
    fun w1 w2 w3 w4 w5 w6 w7 d6 g3 st3 heq2 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hg3_sp hg3_o => ?_
  try dsimp only at heq2 hg3_sp hg3_o
  rw [hg2_1, hg2_2, hg2_3, hg2_4, hg2_5, hg2_6, hg2_7, hg2_10, hg2_11, hg2_12, hg2_13, hg2_14, hg2_15] at heq2
  have hbound := ord_mulacc7_bound a bj hS
  have hm0 := mul64_umulh_eq a.l0 bj; have hm1 := mul64_umulh_eq a.l1 bj
  have hm2 := mul64_umulh_eq a.l2 bj; have hm3 := mul64_umulh_eq a.l3 bj
  have hm4 := mul64_umulh_eq a.l4 bj; have hm5 := mul64_umulh_eq a.l5 bj
  have heq : (u0.toNat : ℤ) + 2 ^ 64 * (((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat + 2 ^ 384 * w7.toNat : ℕ) : ℤ) =
      (((Limbs6.mk (s.regs.getXReg a0).toBitVec (s.regs.getXReg a1).toBitVec
        (s.regs.getXReg a2).toBitVec (s.regs.getXReg a3).toBitVec
        (s.regs.getXReg a4).toBitVec (s.regs.getXReg a5).toBitVec).toNat +
        2 ^ 384 * (s.regs.getXReg a6).toBitVec.toNat : ℕ) : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) := by
    have hsum : (u0.toNat : ℤ) + 2 ^ 64 * (((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat + 2 ^ 384 * w7.toNat : ℕ) : ℤ) +
        2 ^ 512 * ((if c7 then (1 : ℤ) else 0) + (if d6 then (1 : ℤ) else 0)) =
        (((Limbs6.mk (s.regs.getXReg a0).toBitVec (s.regs.getXReg a1).toBitVec
          (s.regs.getXReg a2).toBitVec (s.regs.getXReg a3).toBitVec
          (s.regs.getXReg a4).toBitVec (s.regs.getXReg a5).toBitVec).toNat +
          2 ^ 384 * (s.regs.getXReg a6).toBitVec.toNat : ℕ) : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) := by
      dsimp only [Limbs6.toNat] at heq2 ⊢; push_cast at heq2 ⊢
      linear_combination heq1a + 2 ^ 256 * heq1b + 2 ^ 64 * heq2 +
        hm0 + 2 ^ 64 * hm1 + 2 ^ 128 * hm2 + 2 ^ 192 * hm3 + 2 ^ 256 * hm4 + 2 ^ 320 * hm5
    have hlt512 : (((Limbs6.mk (s.regs.getXReg a0).toBitVec (s.regs.getXReg a1).toBitVec
          (s.regs.getXReg a2).toBitVec (s.regs.getXReg a3).toBitVec
          (s.regs.getXReg a4).toBitVec (s.regs.getXReg a5).toBitVec).toNat +
          2 ^ 384 * (s.regs.getXReg a6).toBitVec.toNat : ℕ) : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) < 2 ^ 512 := by
      have : (Limbs6.mk (s.regs.getXReg a0).toBitVec (s.regs.getXReg a1).toBitVec
          (s.regs.getXReg a2).toBitVec (s.regs.getXReg a3).toBitVec
          (s.regs.getXReg a4).toBitVec (s.regs.getXReg a5).toBitVec).toNat +
          2 ^ 384 * (s.regs.getXReg a6).toBitVec.toNat + a.toNat * bj.toNat < 2 ^ 512 := by omega
      exact_mod_cast this
    cases c7 <;> cases d6
    · simpa only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero] using hsum
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, mul_one] at hsum
      linarith [Int.natCast_nonneg u0.toNat, Int.natCast_nonneg ((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat + 2 ^ 384 * w7.toNat)]
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_one] at hsum
      linarith [Int.natCast_nonneg u0.toNat, Int.natCast_nonneg ((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat + 2 ^ 384 * w7.toNat)]
    · simp only [↓reduceIte] at hsum
      linarith [Int.natCast_nonneg u0.toNat, Int.natCast_nonneg ((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat + 2 ^ 384 * w7.toNat)]
  refine hk u0 w1 w2 w3 w4 w5 w6 w7 g3 st3 heq
    (by rw [hg3_o a0 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩)]; exact hg2_0)
    hw1 hw2 hw3 hw4 hw5 hw6 hw7
    (hg3_sp.trans (hg2_sp.trans hg1_sp))
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨ha0', ha1', ha2', ha3', ha4', ha5', ha6', ha7', hx3, hx10, hx11, hx12, hx13, hx14, hx15⟩
        rw [hg3_o r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ha1', ha2', ha3', ha4', ha5', ha6', ha7'⟩),
            hg2_o r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ha4', ha5', ha6', ha7', hx14, hx15⟩),
            hg1_o r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ha0', ha1', ha2', ha3', hx3, hx10, hx11, hx12, hx13⟩)])

/-! ### 3. Parameterized 13-instruction conditional reduction mod `n` (adding `nC`)
    Shared by `ecp_nistz384_ord_mul_mont` AND `ecp_nistz384_ord_sqr_mont`! -/

theorem step_ord_cond_add_nC {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {u0 u1 u2 u3 u4 u5 u6 t0 t1 t2 t3 t4 t5 d0 d1 d2 d3 d4 d5 : XReg}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .ADDS_s (.low (.reg t0) .W64) (.low (.reg u0) .W64) ⟨.low (.reg .X25) .W64, 0, .LSL⟩⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .ADCS (.low (.reg t1) .W64) (.low (.reg u1) .W64) (.low (.reg .X26) .W64)⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .ADCS (.low (.reg t2) .W64) (.low (.reg u2) .W64) (.low (.reg .X27) .W64)⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .ADCS (.low (.reg t3) .W64) (.low (.reg u3) .W64) (.low .XZR .W64)⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .ADCS (.low (.reg t4) .W64) (.low (.reg u4) .W64) (.low .XZR .W64)⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .ADCS (.low (.reg t5) .W64) (.low (.reg u5) .W64) (.low .XZR .W64)⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .SBCS (.low .XZR .W64) (.low (.reg u6) .W64) (.low .XZR .W64)⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .CSEL (.low (.reg d0) .W64) (.low (.reg u0) .W64) (.low (.reg t0) .W64) .CC⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .CSEL (.low (.reg d1) .W64) (.low (.reg u1) .W64) (.low (.reg t1) .W64) .CC⟩))
    (h9  : prog[k + 9]?  = some (.instr ⟨.W64, .CSEL (.low (.reg d2) .W64) (.low (.reg u2) .W64) (.low (.reg t2) .W64) .CC⟩))
    (h10 : prog[k + 10]? = some (.instr ⟨.W64, .CSEL (.low (.reg d3) .W64) (.low (.reg u3) .W64) (.low (.reg t3) .W64) .CC⟩))
    (h11 : prog[k + 11]? = some (.instr ⟨.W64, .CSEL (.low (.reg d4) .W64) (.low (.reg u4) .W64) (.low (.reg t4) .W64) .CC⟩))
    (h12 : prog[k + 12]? = some (.instr ⟨.W64, .CSEL (.low (.reg d5) .W64) (.low (.reg u5) .W64) (.low (.reg t5) .W64) .CC⟩))
    (hdisj :
      [u0, u1, u2, u3, u4, u5, u6, t0, t1, t2, t3, t4, t5, .X25, .X26, .X27].Nodup ∧
      [d0, d1, d2, d3, d4, d5].Nodup ∧
      d0 ∉ [u1, u2, u3, u4, u5, t1, t2, t3, t4, t5] ∧
      d1 ∉ [u2, u3, u4, u5, t2, t3, t4, t5] ∧
      d2 ∉ [u3, u4, u5, t3, t4, t5] ∧
      d3 ∉ [u4, u5, t4, t5] ∧
      d4 ∉ [u5, t5] := by simp)
    {s : MachineData} {post : @Post MachineState}
    (h25 : s.regs.X25.toBitVec = nC0) (h26 : s.regs.X26.toBitVec = nC1)
    (h27 : s.regs.X27.toBitVec = nC2)
    (hlt :
      (Limbs6.mk (s.regs.getXReg u0).toBitVec (s.regs.getXReg u1).toBitVec
        (s.regs.getXReg u2).toBitVec (s.regs.getXReg u3).toBitVec
        (s.regs.getXReg u4).toBitVec (s.regs.getXReg u5).toBitVec).toNat +
        2 ^ 384 * (s.regs.getXReg u6).toBitVec.toNat < 2 * n)
    (hk : ∀ (res : Limbs6) (lo : Bool) (g : Reg64s) (st : StatusFlags),
      let S : ℕ := (Limbs6.mk (s.regs.getXReg u0).toBitVec (s.regs.getXReg u1).toBitVec
        (s.regs.getXReg u2).toBitVec (s.regs.getXReg u3).toBitVec
        (s.regs.getXReg u4).toBitVec (s.regs.getXReg u5).toBitVec).toNat +
        2 ^ 384 * (s.regs.getXReg u6).toBitVec.toNat
      res.CanonicalOrd →
      (res.toNat : ℤ) = (S : ℤ) - (if lo then 0 else (n : ℤ)) →
      (g.getXReg d0).toBitVec = res.l0 → (g.getXReg d1).toBitVec = res.l1 →
      (g.getXReg d2).toBitVec = res.l2 → (g.getXReg d3).toBitVec = res.l3 →
      (g.getXReg d4).toBitVec = res.l4 → (g.getXReg d5).toBitVec = res.l5 →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [t0, t1, t2, t3, t4, t5, d0, d1, d2, d3, d4, d5] →
        g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 13)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases hdisj with ⟨hnodup, hdnodup, hd0, hd1, hd2, hd3, hd4⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hnodup hdnodup hd0 hd1 hd2 hd3 hd4
  rcases hnodup with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _⟩,
    ⟨_, _, _, _, _⟩,
    ⟨_, _, _, _⟩,
    ⟨_, _, _⟩, _⟩
  rcases hdnodup with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩
  rcases hd0 with ⟨_, _, _, _, _, _, _, _, _, _⟩
  rcases hd1 with ⟨_, _, _, _, _, _, _, _⟩
  rcases hd2 with ⟨_, _, _, _, _, _⟩
  rcases hd3 with ⟨_, _, _, _⟩
  rcases hd4 with ⟨_, _⟩
  have h25' : (s.regs.getXReg .X25).toBitVec = nC0 := h25
  have h26' : (s.regs.getXReg .X26).toBitVec = nC1 := h26
  have h27' : (s.regs.getXReg .X27).toBitVec = nC2 := h27
  let u : Limbs6 :=
    ⟨(s.regs.getXReg u0).toBitVec, (s.regs.getXReg u1).toBitVec,
     (s.regs.getXReg u2).toBitVec, (s.regs.getXReg u3).toBitVec,
     (s.regs.getXReg u4).toBitVec, (s.regs.getXReg u5).toBitVec⟩
  refine step_adds_rr h0 fun v0 c0 st0 _ hst0 hv0 => ?_
  refine step_adcs_rr h1 fun v1 c1 st1 hst1 hv1 => ?_
  refine step_adcs_rr h2 fun v2 c2 st2 hst2 hv2 => ?_
  refine step_adcs_rr h3 fun v3 c3 st3 hst3 hv3 => ?_
  refine step_adcs_rr h4 fun v4 c4 st4 hst4 hv4 => ?_
  refine step_adcs_rr h5 fun v5 c5 st5 hst5 hv5 => ?_
  refine step_sbcs_rr h6 fun _ cf stf hstf hcf _ => ?_
  refine step_csel h7 ?_
  refine step_csel h8 ?_
  refine step_csel h9 ?_
  refine step_csel h10 ?_
  refine step_csel h11 ?_
  refine step_csel h12 ?_
  simp_xreg_fast at hv0 hv1 hv2 hv3 hv4 hv5 hcf
  rw [h25'] at hv0; rw [h26', hst0] at hv1; rw [h27', hst1] at hv2
  rw [hst2] at hv3; rw [hst3] at hv4; rw [hst4] at hv5; rw [hst5] at hcf
  let tv : Limbs6 := ⟨v0, v1, v2, v3, v4, v5⟩
  have hadd : (tv.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (u.toNat : ℤ) + (nC : ℤ) := by
    have htel := add6_telescope (a := u) (b := ⟨nC0, nC1, nC2, 0#64, 0#64, 0#64⟩) (s := tv)
      hv0 hv1 hv2 hv3 hv4 hv5
    have hnc := nC_limbs_int_eq
    dsimp only [Limbs6.toNat] at htel ⊢
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at htel
    push_cast at htel ⊢
    linear_combination htel + hnc
  have hspec := ord_cond_add_nC (u := u) (t := tv) (u6 := (s.regs.getXReg u6).toBitVec) (c5 := c5) hlt hadd
  let lo : Bool := !decide ((s.regs.getXReg u6).toBitVec.unsigned >= (0#64 : BitVec 64).unsigned + (if c5 then (0 : ℤ) else 1))
  have hlo : CondCode.CC.interp stf = lo := by
    dsimp only [CondCode.interp, lo]; rw [hstf, hcf]
  let res : Limbs6 := if lo then u else tv
  have hspec2 : (res.toNat : ℤ) = (u.toNat : ℤ) + 2 ^ 384 * ((s.regs.getXReg u6).toBitVec.toNat : ℤ) -
      (if lo then 0 else (n : ℤ)) := hspec.2
  refine hk res lo _ stf hspec.1 (by push_cast; exact hspec2)
    (by simp_xreg_fast; rw [hlo]; dsimp only [res]; split_ifs <;> rfl)
    (by simp_xreg_fast; rw [hlo]; dsimp only [res]; split_ifs <;> rfl)
    (by simp_xreg_fast; rw [hlo]; dsimp only [res]; split_ifs <;> rfl)
    (by simp_xreg_fast; rw [hlo]; dsimp only [res]; split_ifs <;> rfl)
    (by simp_xreg_fast; rw [hlo]; dsimp only [res]; split_ifs <;> rfl)
    (by simp_xreg_fast; rw [hlo]; dsimp only [res]; split_ifs <;> rfl)
    (by simp only [setRegOrZr64_reg, setRegOrZr64_xzr, setXReg_SP])
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨ht0, ht1, ht2, ht3, ht4, ht5, hd0', hd1', hd2', hd3', hd4', hd5'⟩
        simp only [setRegOrZr64_reg, setRegOrZr64_xzr,
          getXReg_setXReg_ne _ (Ne.symm hd5'), getXReg_setXReg_ne _ (Ne.symm hd4'),
          getXReg_setXReg_ne _ (Ne.symm hd3'), getXReg_setXReg_ne _ (Ne.symm hd2'),
          getXReg_setXReg_ne _ (Ne.symm hd1'), getXReg_setXReg_ne _ (Ne.symm hd0'),
          getXReg_setXReg_ne _ (Ne.symm ht5), getXReg_setXReg_ne _ (Ne.symm ht4),
          getXReg_setXReg_ne _ (Ne.symm ht3), getXReg_setXReg_ne _ (Ne.symm ht2),
          getXReg_setXReg_ne _ (Ne.symm ht1), getXReg_setXReg_ne _ (Ne.symm ht0)])

end P384.OrdRed
