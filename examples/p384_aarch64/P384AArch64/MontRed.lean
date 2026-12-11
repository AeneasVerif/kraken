import P384AArch64.MontSpec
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

namespace P384.MontRed

private theorem cinc_cs_eq (v : BitVec 64) (c : Bool) :
    (if !c then v else v + 1#64) = v + if c then 1#64 else 0#64 := by
  cases c <;> simp

private theorem cset_lo_eq (c : Bool) :
    (if c then (0#64 : BitVec 64) else 0#64 + 1#64) = if !c then 1#64 else 0#64 := by
  cases c <;> decide

private theorem sbc_zero_eq (v : BitVec 64) (c : Bool) :
    v - 0#64 - BitVec.ofNat 64 (!c).toNat = v - if !c then 1#64 else 0#64 := by
  cases c <;> simp

private theorem adc_zero_eq (v : BitVec 64) (c : Bool) :
    v + 0#64 + BitVec.ofNat 64 c.toNat = v + if c then 1#64 else 0#64 := by
  cases c <;> simp

/-! ### 1. Parameterized 12-instruction AArch64 P-384 word Montgomery reduction -/

theorem step_mont_word_red {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx r1 r2 r3 rt0 rt1 rt2 : XReg} {rb_src : XRegOrXzr}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .UBFM (.low (.reg rt0) .W64) (.low (.reg rx) .W64) 32 31⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .ADDS_s (.low (.reg rx) .W64) (.low (.reg rx) .W64) ⟨.low (.reg rt0) .W64, 0, .LSL⟩⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .UBFM (.low (.reg rt1) .W64) (.low (.reg rx) .W64) 32 63⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .CSINC (.low (.reg rt2) .W64) (.low (.reg rt1) .W64) (.low (.reg rt1) .W64) .CC⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .SUBS_s (.low (.reg rt0) .W64) (.low (.reg rt0) .W64) ⟨.low (.reg rt2) .W64, 0, .LSL⟩⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .SBC (.low (.reg rt1) .W64) (.low (.reg rt1) .W64) (.low .XZR .W64)⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .ADDS_s (.low (.reg rt1) .W64) (.low (.reg rt1) .W64) ⟨.low (.reg rx) .W64, 0, .LSL⟩⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .ADC (.low (.reg rt2) .W64) (.low rb_src .W64) (.low .XZR .W64)⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .SUBS_s (.low (.reg r1) .W64) (.low (.reg r1) .W64) ⟨.low (.reg rt0) .W64, 0, .LSL⟩⟩))
    (h9  : prog[k + 9]?  = some (.instr ⟨.W64, .SBCS (.low (.reg r2) .W64) (.low (.reg r2) .W64) (.low (.reg rt1) .W64)⟩))
    (h10 : prog[k + 10]? = some (.instr ⟨.W64, .SBCS (.low (.reg r3) .W64) (.low (.reg r3) .W64) (.low (.reg rt2) .W64)⟩))
    (h11 : prog[k + 11]? = some (.instr ⟨.W64, .CSINC (.low (.reg .X1) .W64) (.low .XZR .W64) (.low .XZR .W64) .CS⟩))
    (hdisj :
      [rx, r1, r2, r3, rt0, rt1, rt2, .X1].Nodup ∧
      (∀ r : XReg, rb_src = .reg r → r ∉ [rx, r1, r2, r3, rt0, rt1, rt2]) := by decide)
    {s : MachineData} {rb : Bool} {post : @Post MachineState}
    (hrb : s.regs.getRegOrZr64 rb_src = if rb then 1#64 else 0#64)
    (hk : ∀ (r1' r2' r3' : BitVec 64) (rb' : Bool) (g : Reg64s) (st : StatusFlags),
      let x := (s.regs.getXReg rx).toBitVec
      let m := x + (x <<< 32)
      let v1 := (s.regs.getXReg r1).toBitVec
      let v2 := (s.regs.getXReg r2).toBitVec
      let v3 := (s.regs.getXReg r3).toBitVec
      (x.toNat : ℤ) + 2 ^ 64 * (v1.toNat : ℤ) + 2 ^ 128 * (v2.toNat : ℤ) + 2 ^ 192 * (v3.toNat : ℤ) -
          (if rb then (2 ^ 192 : ℤ) else 0) + (m.toNat : ℤ) * (p : ℤ) =
        2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
          (if rb' then (2 ^ 192 : ℤ) else 0)) +
        (m.toNat : ℤ) * (2 ^ 384 : ℤ) →
      (g.getXReg rx).toBitVec = m →
      (g.getXReg r1).toBitVec = r1' →
      (g.getXReg r2).toBitVec = r2' →
      (g.getXReg r3).toBitVec = r3' →
      g.X1.toBitVec = (if rb' then 1#64 else 0#64) →
      g.SP = s.regs.SP →
      st.c = !rb' →
      (∀ r : XReg, r ∉ [rx, r1, r2, r3, rt0, rt1, rt2, .X1] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 12)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases hdisj with ⟨hnodup, hrb_disj⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hne_x1, hne_x2, hne_x3, hne_xt0, hne_xt1, hne_xt2, hne_xX1⟩,
    ⟨hne_12, hne_13, hne_1t0, hne_1t1, hne_1t2, hne_1X1⟩,
    ⟨hne_23, hne_2t0, hne_2t1, hne_2t2, hne_2X1⟩,
    ⟨hne_3t0, hne_3t1, hne_3t2, hne_3X1⟩,
    ⟨hne_t01, hne_t02, hne_t0X1⟩,
    ⟨hne_t12, hne_t1X1⟩,
    hne_t2X1⟩
  let x := (s.regs.getXReg rx).toBitVec
  let v1 := (s.regs.getXReg r1).toBitVec
  let v2 := (s.regs.getXReg r2).toBitVec
  let v3 := (s.regs.getXReg r3).toBitVec
  refine step_ubfm_lsl32 h0 ?_
  refine step_adds_rr h1 fun m cf0 st0 hm hst0 hcf0 => ?_
  refine step_ubfm_lsr32 h2 ?_
  refine step_csinc h3 ?_
  refine step_subs_rr h4 fun t0 c1 st1 hst1 ht0 => ?_
  refine step_sbc_rr h5 fun t1a _ ht1a _ => ?_
  refine step_adds_rr h6 fun t1 c3 st3 _ hst3 ht1 => ?_
  refine step_adc_rr h7 fun t2 _ ht2 _ => ?_
  refine step_subs_rr h8 fun r1' b1c stb1 hstb1 hr1' => ?_
  refine step_sbcs_rr h9 fun r2' b2c stb2 hstb2 _ hr2' => ?_
  refine step_sbcs_rr h10 fun r3' b3c stb3 hstb3 _ hr3' => ?_
  refine step_csinc h11 ?_
  simp_xreg_fast at hm hcf0 ht0 ht1a ht1 ht2 hr1' hr2' hr3'
  have hrb_cur : ∀ g0 : Reg64s,
      (∀ r : XReg, r ∉ [rx, r1, r2, r3, rt0, rt1, rt2] → g0.getXReg r = s.regs.getXReg r) →
      g0.getRegOrZr64 rb_src = if rb then 1#64 else 0#64 := by
    intro g0 hg0
    cases rb_src with
    | XZR => exact hrb
    | reg r =>
      dsimp only [Reg64s.getRegOrZr64]
      rw [hg0 r (hrb_disj r rfl)]
      exact hrb
  have hm_eq : m = x + (x <<< 32) := hm
  have ht0' : (t0.toNat : ℤ) - (if !c1 then (2 ^ 64 : ℤ) else 0) =
      ((x <<< 32).toNat : ℤ) - (((m >>> 32) + if cf0 then 1#64 else 0#64).toNat : ℤ) := by
    simpa only [CondCode.interp, hst0, cinc_cs_eq] using ht0
  have ht1a' : t1a = (m >>> 32) - if !c1 then 1#64 else 0#64 := by
    simpa only [hst1, sbc_zero_eq] using ht1a
  have ht1' : (t1.toNat : ℤ) + (if c3 then (2 ^ 64 : ℤ) else 0) =
      (((m >>> 32) - if !c1 then 1#64 else 0#64).toNat : ℤ) + (m.toNat : ℤ) := by
    rwa [ht1a'] at ht1
  have ht2' : t2 = (if rb then 1#64 else 0#64) + (if c3 then 1#64 else 0#64) := by
    have hrb_at :
        ((((((((s.regs.setXReg rt0 (x <<< 32)).setXReg rx m).setXReg rt1 (m >>> 32)).setXReg rt2
          (if CondCode.CC.interp st0 then m >>> 32 else (m >>> 32) + 1#64)).setXReg rt0 t0).setXReg rt1 t1a).setXReg rt1 t1)).getRegOrZr64 rb_src =
        if rb then 1#64 else 0#64 := by
      apply hrb_cur
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rcases hr with ⟨_, _, _, _, _, _, _⟩
      simp_xreg_fast
    rw [hst3, adc_zero_eq, hrb_at] at ht2
    exact ht2
  have hred := mont_word_red_aarch64_identity x rb m cf0 hm_eq hcf0 t0 c1 ht0' t1 c3 ht1' t2 ht2'
  rw [hm_eq] at hred
  have hstep := mont_step_sub3_identity (x := x) (r1 := v1) (r2 := v2) (r3 := v3)
    (r1' := r1') (r2' := r2') (r3' := r3') (t0 := t0) (t1 := t1) (t2 := t2)
    (rb := rb) (b1 := !b1c) (b2 := !b2c) (b3 := !b3c) hred hr1' (by rwa [hstb1] at hr2') (by rwa [hstb2] at hr3')
  refine hk r1' r2' r3' (!b3c) _ stb3 hstep
    (by simp_xreg_fast; exact hm_eq)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast; simp only [CondCode.interp, hstb3]; exact cset_lo_eq b3c)
    (by simp_xreg_fast)
    (by rw [hstb3]; cases b3c <;> decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨_, _, _, _, _, _, _, _⟩
        simp_xreg_fast)

/-! ### 2. Parameterized 6-limb multiply-accumulate helpers (for `__ecp_nistz384_mul_mont`) -/

/-- Part 1 (19 instructions): `mul x10..x15` with `x4..x9` and `x3`;
    `adds/umulh/adcs×5/umulh/adc acc6, xzr, xzr`.
    Leaves low products accumulated into `acc0..acc5`, carry in `acc6`, and high products in `x10..x15`. -/
theorem step_mulacc6_part1 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {a0 a1 a2 a3 a4 a5 a6 : XReg}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .MADD (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X11) .W64) (.low (.reg .X5) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X13) .W64) (.low (.reg .X7) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X15) .W64) (.low (.reg .X9) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .ADDS_s (.low (.reg a0) .W64) (.low (.reg a0) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) (.low (.reg .X3) .W64)⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a1) .W64) (.low (.reg a1) .W64) (.low (.reg .X11) .W64)⟩))
    (h9  : prog[k + 9]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X11) .W64) (.low (.reg .X5) .W64) (.low (.reg .X3) .W64)⟩))
    (h10 : prog[k + 10]? = some (.instr ⟨.W64, .ADCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg .X12) .W64)⟩))
    (h11 : prog[k + 11]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) (.low (.reg .X3) .W64)⟩))
    (h12 : prog[k + 12]? = some (.instr ⟨.W64, .ADCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg .X13) .W64)⟩))
    (h13 : prog[k + 13]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X13) .W64) (.low (.reg .X7) .W64) (.low (.reg .X3) .W64)⟩))
    (h14 : prog[k + 14]? = some (.instr ⟨.W64, .ADCS (.low (.reg a4) .W64) (.low (.reg a4) .W64) (.low (.reg .X14) .W64)⟩))
    (h15 : prog[k + 15]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) (.low (.reg .X3) .W64)⟩))
    (h16 : prog[k + 16]? = some (.instr ⟨.W64, .ADCS (.low (.reg a5) .W64) (.low (.reg a5) .W64) (.low (.reg .X15) .W64)⟩))
    (h17 : prog[k + 17]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X15) .W64) (.low (.reg .X9) .W64) (.low (.reg .X3) .W64)⟩))
    (h18 : prog[k + 18]? = some (.instr ⟨.W64, .ADC (.low (.reg a6) .W64) (.low .XZR .W64) (.low .XZR .W64)⟩))
    (hdisj : [a0, a1, a2, a3, a4, a5, a6, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15].Nodup := by decide)
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (u0 u1 u2 u3 u4 u5 : BitVec 64) (c5 : Bool) (g : Reg64s) (st : StatusFlags),
      let acc : Limbs6 :=
        ⟨(s.regs.getXReg a0).toBitVec, (s.regs.getXReg a1).toBitVec,
         (s.regs.getXReg a2).toBitVec, (s.regs.getXReg a3).toBitVec,
         (s.regs.getXReg a4).toBitVec, (s.regs.getXReg a5).toBitVec⟩
      let lo : Limbs6 :=
        ⟨s.regs.X4.toBitVec * s.regs.X3.toBitVec, s.regs.X5.toBitVec * s.regs.X3.toBitVec,
         s.regs.X6.toBitVec * s.regs.X3.toBitVec, s.regs.X7.toBitVec * s.regs.X3.toBitVec,
         s.regs.X8.toBitVec * s.regs.X3.toBitVec, s.regs.X9.toBitVec * s.regs.X3.toBitVec⟩
      let hi : Limbs6 :=
        ⟨(BitVec.ofInt 128 (s.regs.X4.toBitVec.unsigned * s.regs.X3.toBitVec.unsigned)).extractLsb' 64 64,
         (BitVec.ofInt 128 (s.regs.X5.toBitVec.unsigned * s.regs.X3.toBitVec.unsigned)).extractLsb' 64 64,
         (BitVec.ofInt 128 (s.regs.X6.toBitVec.unsigned * s.regs.X3.toBitVec.unsigned)).extractLsb' 64 64,
         (BitVec.ofInt 128 (s.regs.X7.toBitVec.unsigned * s.regs.X3.toBitVec.unsigned)).extractLsb' 64 64,
         (BitVec.ofInt 128 (s.regs.X8.toBitVec.unsigned * s.regs.X3.toBitVec.unsigned)).extractLsb' 64 64,
         (BitVec.ofInt 128 (s.regs.X9.toBitVec.unsigned * s.regs.X3.toBitVec.unsigned)).extractLsb' 64 64⟩
      ((Limbs6.mk u0 u1 u2 u3 u4 u5).toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) =
        (acc.toNat : ℤ) + (lo.toNat : ℤ) →
      (g.getXReg a0).toBitVec = u0 →
      (g.getXReg a1).toBitVec = u1 →
      (g.getXReg a2).toBitVec = u2 →
      (g.getXReg a3).toBitVec = u3 →
      (g.getXReg a4).toBitVec = u4 →
      (g.getXReg a5).toBitVec = u5 →
      (g.getXReg a6).toBitVec = BitVec.ofNat 64 c5.toNat →
      AltLimbs g = hi →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [a0, a1, a2, a3, a4, a5, a6, .X10, .X11, .X12, .X13, .X14, .X15] →
        g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 19)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hdisj
  have hnodup_all := hdisj
  rcases hdisj with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩
  refine step_mul h0 ?_; refine step_mul h1 ?_; refine step_mul h2 ?_
  refine step_mul h3 ?_; refine step_mul h4 ?_; refine step_mul h5 ?_
  refine step_adds_rr h6 fun u0 c0 st0 _ hst0 hu0 => ?_
  refine step_umulh h7 ?_
  refine step_adcs_rr h8 fun u1 c1 st1 hst1 hu1 => ?_
  refine step_umulh h9 ?_
  refine step_adcs_rr h10 fun u2 c2 st2 hst2 hu2 => ?_
  refine step_umulh h11 ?_
  refine step_adcs_rr h12 fun u3 c3 st3 hst3 hu3 => ?_
  refine step_umulh h13 ?_
  refine step_adcs_rr h14 fun u4 c4 st4 hst4 hu4 => ?_
  refine step_umulh h15 ?_
  refine step_adcs_rr h16 fun u5 c5 st5 hst5 hu5 => ?_
  refine step_umulh h17 ?_
  refine step_adc_rr h18 fun u6 _ hu6 _ => ?_
  simp_xreg_fast at hu0 hu1 hu2 hu3 hu4 hu5 hu6
  rw [hst0] at hu1; rw [hst1] at hu2; rw [hst2] at hu3; rw [hst3] at hu4; rw [hst4] at hu5
  have htel := add6_telescope
    (a := ⟨(s.regs.getXReg a0).toBitVec, (s.regs.getXReg a1).toBitVec,
           (s.regs.getXReg a2).toBitVec, (s.regs.getXReg a3).toBitVec,
           (s.regs.getXReg a4).toBitVec, (s.regs.getXReg a5).toBitVec⟩)
    (b := ⟨(s.regs.getXReg .X4).toBitVec * (s.regs.getXReg .X3).toBitVec,
           (s.regs.getXReg .X5).toBitVec * (s.regs.getXReg .X3).toBitVec,
           (s.regs.getXReg .X6).toBitVec * (s.regs.getXReg .X3).toBitVec,
           (s.regs.getXReg .X7).toBitVec * (s.regs.getXReg .X3).toBitVec,
           (s.regs.getXReg .X8).toBitVec * (s.regs.getXReg .X3).toBitVec,
           (s.regs.getXReg .X9).toBitVec * (s.regs.getXReg .X3).toBitVec⟩)
    (s := ⟨u0, u1, u2, u3, u4, u5⟩)
    hu0 hu1 hu2 hu3 hu4 hu5
  refine hk u0 u1 u2 u3 u4 u5 c5 _ st5 htel
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast; rw [hu6, hst5]; simp)
    (by dsimp only [AltLimbs]; simp_xreg_fast; rfl)
    (by simp_xreg_fast)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
        simp_xreg_fast)

/-- Part 2 (6 instructions): adds `x10..x15` (high products) into `a1..a6`, producing the exact
    448-bit sum `acc + arg * bj`! -/
theorem step_mulacc6_part2 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {a1 a2 a3 a4 a5 a6 : XReg}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .ADDS_s (.low (.reg a1) .W64) (.low (.reg a1) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .ADCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg .X11) .W64)⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .ADCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg .X12) .W64)⟩))
    (h3 : prog[k + 3]? = some (.instr ⟨.W64, .ADCS (.low (.reg a4) .W64) (.low (.reg a4) .W64) (.low (.reg .X13) .W64)⟩))
    (h4 : prog[k + 4]? = some (.instr ⟨.W64, .ADCS (.low (.reg a5) .W64) (.low (.reg a5) .W64) (.low (.reg .X14) .W64)⟩))
    (h5 : prog[k + 5]? = some (.instr ⟨.W64, .ADC (.low (.reg a6) .W64) (.low (.reg a6) .W64) (.low (.reg .X15) .W64)⟩))
    (hdisj : [a1, a2, a3, a4, a5, a6, .X10, .X11, .X12, .X13, .X14, .X15].Nodup := by simp)
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (w1 w2 w3 w4 w5 w6 : BitVec 64) (c5 : Bool) (g : Reg64s) (st : StatusFlags),
      let prev : Limbs6 :=
        ⟨(s.regs.getXReg a1).toBitVec, (s.regs.getXReg a2).toBitVec,
         (s.regs.getXReg a3).toBitVec, (s.regs.getXReg a4).toBitVec,
         (s.regs.getXReg a5).toBitVec, (s.regs.getXReg a6).toBitVec⟩
      ((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) =
        (prev.toNat : ℤ) + ((AltLimbs s.regs).toNat : ℤ) →
      (g.getXReg a1).toBitVec = w1 →
      (g.getXReg a2).toBitVec = w2 →
      (g.getXReg a3).toBitVec = w3 →
      (g.getXReg a4).toBitVec = w4 →
      (g.getXReg a5).toBitVec = w5 →
      (g.getXReg a6).toBitVec = w6 →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [a1, a2, a3, a4, a5, a6] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _⟩, _⟩
  refine step_adds_rr h0 fun w1 c0 st0 _ hst0 hw1 => ?_
  refine step_adcs_rr h1 fun w2 c1 st1 hst1 hw2 => ?_
  refine step_adcs_rr h2 fun w3 c2 st2 hst2 hw3 => ?_
  refine step_adcs_rr h3 fun w4 c3 st3 hst3 hw4 => ?_
  refine step_adcs_rr h4 fun w5 c4 st4 hst4 hw5 => ?_
  refine step_adc_rr h5 fun w6 c5 _ hw6 => ?_
  simp_xreg_fast at hw1 hw2 hw3 hw4 hw5 hw6
  rw [hst0] at hw2; rw [hst1] at hw3; rw [hst2] at hw4; rw [hst3] at hw5; rw [hst4] at hw6
  have htel := add6_telescope
    (a := ⟨(s.regs.getXReg a1).toBitVec, (s.regs.getXReg a2).toBitVec,
           (s.regs.getXReg a3).toBitVec, (s.regs.getXReg a4).toBitVec,
           (s.regs.getXReg a5).toBitVec, (s.regs.getXReg a6).toBitVec⟩)
    (b := AltLimbs s.regs)
    (s := ⟨w1, w2, w3, w4, w5, w6⟩)
    hw1 hw2 hw3 hw4 hw5 hw6
  refine hk w1 w2 w3 w4 w5 w6 c5 _ st4 htel
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨_, _, _, _, _, _⟩
        simp_xreg_fast)

/-- Arithmetic combiner: combines Part 1 + Part 2 into exact `out = acc + a * bj` (no overflow). -/
theorem mulacc6_combine {acc a : Limbs6} {bj : BitVec 64}
    {u0 u1 u2 u3 u4 u5 w1 w2 w3 w4 w5 w6 : BitVec 64} {c1 c2 : Bool}
    (h1 : ((Limbs6.mk u0 u1 u2 u3 u4 u5).toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) =
      (acc.toNat : ℤ) +
      ((Limbs6.mk (a.l0 * bj) (a.l1 * bj) (a.l2 * bj) (a.l3 * bj) (a.l4 * bj) (a.l5 * bj)).toNat : ℤ))
    (h2 : ((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat : ℤ) + (if c2 then (2 ^ 384 : ℤ) else 0) =
      ((Limbs6.mk u1 u2 u3 u4 u5 (BitVec.ofNat 64 c1.toNat)).toNat : ℤ) +
      ((Limbs6.mk
        ((BitVec.ofInt 128 (a.l0.unsigned * bj.unsigned)).extractLsb' 64 64)
        ((BitVec.ofInt 128 (a.l1.unsigned * bj.unsigned)).extractLsb' 64 64)
        ((BitVec.ofInt 128 (a.l2.unsigned * bj.unsigned)).extractLsb' 64 64)
        ((BitVec.ofInt 128 (a.l3.unsigned * bj.unsigned)).extractLsb' 64 64)
        ((BitVec.ofInt 128 (a.l4.unsigned * bj.unsigned)).extractLsb' 64 64)
        ((BitVec.ofInt 128 (a.l5.unsigned * bj.unsigned)).extractLsb' 64 64)).toNat : ℤ)) :
    (u0.toNat : ℤ) + 2 ^ 64 * ((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat : ℤ) =
      (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) := by
  have hm0 := mul64_umulh_eq a.l0 bj
  have hm1 := mul64_umulh_eq a.l1 bj
  have hm2 := mul64_umulh_eq a.l2 bj
  have hm3 := mul64_umulh_eq a.l3 bj
  have hm4 := mul64_umulh_eq a.l4 bj
  have hm5 := mul64_umulh_eq a.l5 bj
  have hc1_nat : ((BitVec.ofNat 64 c1.toNat).toNat : ℤ) = if c1 then 1 else 0 := by
    cases c1 <;> decide
  have hsum : ((u0.toNat + 2 ^ 64 * (Limbs6.mk w1 w2 w3 w4 w5 w6).toNat : ℕ) : ℤ) +
      (if c2 then (2 ^ 448 : ℤ) else 0) + (if false then (2 ^ 448 : ℤ) else 0) =
      (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) := by
    dsimp only [Limbs6.toNat] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    rw [hc1_nat] at h2
    grind
  have ⟨_, _, hres⟩ := mulacc6_no_overflow hsum
  simpa using hres

/-! ### 3. Final borrow propagation (`sbcs r3; sbcs r4; sbcs r5; sbc ctop, xzr, xzr`) -/

theorem step_mont_borrow_prop3 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {r3 r4 r5 ctop : XReg}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .SBCS (.low (.reg r3) .W64) (.low (.reg r3) .W64) (.low .XZR .W64)⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .SBCS (.low (.reg r4) .W64) (.low (.reg r4) .W64) (.low .XZR .W64)⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .SBCS (.low (.reg r5) .W64) (.low (.reg r5) .W64) (.low .XZR .W64)⟩))
    (h3 : prog[k + 3]? = some (.instr ⟨.W64, .SBC (.low (.reg ctop) .W64) (.low .XZR .W64) (.low .XZR .W64)⟩))
    (hdisj : [r3, r4, r5, ctop].Nodup := by simp)
    {s : MachineData} {rb : Bool} {post : @Post MachineState}
    (hcf : s.status.c = !rb)
    (hk : ∀ (w3 w4 w5 : BitVec 64) (bf : Bool) (g : Reg64s) (st : StatusFlags),
      let v3 := (s.regs.getXReg r3).toBitVec
      let v4 := (s.regs.getXReg r4).toBitVec
      let v5 := (s.regs.getXReg r5).toBitVec
      ((w3.toNat : ℤ) + 2 ^ 64 * (w4.toNat : ℤ) + 2 ^ 128 * (w5.toNat : ℤ) -
          (if bf then (2 ^ 192 : ℤ) else 0) =
        (v3.toNat : ℤ) + 2 ^ 64 * (v4.toNat : ℤ) + 2 ^ 128 * (v5.toNat : ℤ) -
          (if rb then 1 else 0)) →
      (g.getXReg r3).toBitVec = w3 →
      (g.getXReg r4).toBitVec = w4 →
      (g.getXReg r5).toBitVec = w5 →
      (g.getXReg ctop).toBitVec = (if bf then 0xffffffffffffffff#64 else 0#64) →
      g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [r3, r4, r5, ctop] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 4)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, _, _⟩, ⟨_, _⟩, _⟩
  refine step_sbcs_rr h0 fun w3 c0 st0 hst0 _ hw3 => ?_
  refine step_sbcs_rr h1 fun w4 c1 st1 hst1 _ hw4 => ?_
  refine step_sbcs_rr h2 fun w5 c2 st2 hst2 _ hw5 => ?_
  refine step_sbc_rr h3 fun ctopv _ hctopv _ => ?_
  simp_xreg_fast at hw3 hw4 hw5 hctopv
  rw [hcf] at hw3; rw [hst0] at hw4; rw [hst1] at hw5; rw [hst2] at hctopv
  have htel : (w3.toNat : ℤ) + 2 ^ 64 * (w4.toNat : ℤ) + 2 ^ 128 * (w5.toNat : ℤ) -
      (if !c2 then (2 ^ 192 : ℤ) else 0) =
      ((s.regs.getXReg r3).toBitVec.toNat : ℤ) + 2 ^ 64 * ((s.regs.getXReg r4).toBitVec.toNat : ℤ) +
      2 ^ 128 * ((s.regs.getXReg r5).toBitVec.toNat : ℤ) - (if rb then 1 else 0) := by
    have : (if !(!rb) then (1 : ℤ) else 0) = if rb then 1 else 0 := by cases rb <;> decide
    rw [this] at hw3
    grind
  have hctop_eq : ctopv = if !c2 then 0xffffffffffffffff#64 else 0#64 := by
    rw [hctopv]; cases c2 <;> decide
  refine hk w3 w4 w5 (!c2) _ st2 htel
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast; exact hctop_eq)
    (by simp_xreg_fast)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨_, _, _, _⟩
        simp_xreg_fast)

/-! ### 4. Final `acc + m` + conditional subtract `p` + store `[x0]` + `ret` (26 instructions) -/

theorem step_mont_add_m_finish {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {s0 s1 s2 s3 s4 s5 ctop k1r : XReg}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .ADDS_s (.low (.reg s0) .W64) (.low (.reg s0) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .ADCS (.low (.reg s1) .W64) (.low (.reg s1) .W64) (.low (.reg .X11) .W64)⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .ADCS (.low (.reg s2) .W64) (.low (.reg s2) .W64) (.low (.reg .X12) .W64)⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .ADCS (.low (.reg s3) .W64) (.low (.reg s3) .W64) (.low (.reg .X13) .W64)⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .ADCS (.low (.reg s4) .W64) (.low (.reg s4) .W64) (.low (.reg .X14) .W64)⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .ADCS (.low (.reg s5) .W64) (.low (.reg s5) .W64) (.low (.reg .X15) .W64)⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .ADC (.low (.reg ctop) .W64) (.low (.reg ctop) .W64) (.low .XZR .W64)⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .ORR_i (.low (.reg .X2) .W64) (.low .XZR .W64) (.int64 4294967295)⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .MOVZ (.low (.reg k1r) .W64) (.int64 1) .LSL0⟩))
    (h9  : prog[k + 9]?  = some (.instr ⟨.W64, .SUBS_s (.low (.reg .X10) .W64) (.low (.reg s0) .W64) ⟨.low (.reg .X2) .W64, 0, .LSL⟩⟩))
    (h10 : prog[k + 10]? = some (.instr ⟨.W64, .ADCS (.low (.reg .X11) .W64) (.low (.reg s1) .W64) (.low (.reg .X2) .W64)⟩))
    (h11 : prog[k + 11]? = some (.instr ⟨.W64, .ADCS (.low (.reg .X12) .W64) (.low (.reg s2) .W64) (.low (.reg k1r) .W64)⟩))
    (h12 : prog[k + 12]? = some (.instr ⟨.W64, .ADCS (.low (.reg .X13) .W64) (.low (.reg s3) .W64) (.low .XZR .W64)⟩))
    (h13 : prog[k + 13]? = some (.instr ⟨.W64, .ADCS (.low (.reg .X14) .W64) (.low (.reg s4) .W64) (.low .XZR .W64)⟩))
    (h14 : prog[k + 14]? = some (.instr ⟨.W64, .ADCS (.low (.reg .X15) .W64) (.low (.reg s5) .W64) (.low .XZR .W64)⟩))
    (h15 : prog[k + 15]? = some (.instr ⟨.W64, .SBCS (.low .XZR .W64) (.low (.reg ctop) .W64) (.low .XZR .W64)⟩))
    (h16 : prog[k + 16]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X22) .W64) (.low (.reg s5) .W64) (.low (.reg .X15) .W64) .CC⟩))
    (h17 : prog[k + 17]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X21) .W64) (.low (.reg s4) .W64) (.low (.reg .X14) .W64) .CC⟩))
    (h18 : prog[k + 18]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X20) .W64) (.low (.reg s3) .W64) (.low (.reg .X13) .W64) .CC⟩))
    (h19 : prog[k + 19]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X19) .W64) (.low (.reg s2) .W64) (.low (.reg .X12) .W64) .CC⟩))
    (h20 : prog[k + 20]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X17) .W64) (.low (.reg s1) .W64) (.low (.reg .X11) .W64) .CC⟩))
    (h21 : prog[k + 21]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X16) .W64) (.low (.reg s0) .W64) (.low (.reg .X10) .W64) .CC⟩))
    (h22 : prog[k + 22]? = some (.instr ⟨.W64, .STP (.low (.reg .X16) .W64) (.low (.reg .X17) .W64) ⟨.low (.reg .X0) .W64, .imm ⟨.int64 0, none⟩⟩⟩))
    (h23 : prog[k + 23]? = some (.instr ⟨.W64, .STP (.low (.reg .X19) .W64) (.low (.reg .X20) .W64) ⟨.low (.reg .X0) .W64, .imm ⟨.int64 16, none⟩⟩⟩))
    (h24 : prog[k + 24]? = some (.instr ⟨.W64, .STP (.low (.reg .X21) .W64) (.low (.reg .X22) .W64) ⟨.low (.reg .X0) .W64, .imm ⟨.int64 32, none⟩⟩⟩))
    (h25 : prog[k + 25]? = some (.instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩))
    (hdisj :
      [s0, s1, s2, s3, s4, s5, ctop, .X10, .X11, .X12, .X13, .X14, .X15, .X0, .X2, .X24, .X25, .X26, .X27, .X28, .X29, .X30].Nodup ∧
      s0 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X17, .X19, .X20, .X21, .X22] ∧
      s1 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X19, .X20, .X21, .X22] ∧
      s2 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X20, .X21, .X22] ∧
      s3 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X21, .X22] ∧
      s4 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X22] ∧
      s5 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15] ∧
      ctop ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15] ∧
      k1r ∉ [.X0, .X2, .X10, .X11, .X12, .X13, .X14, .X15, .X24, .X25, .X26, .X27, .X28, .X29, .X30] := by simp)
    {s : MachineData} {T : ℕ} {bf : Bool} {old : Limbs6} {ra : Int64} {R : DataMem → Prop}
    {post : @Post MachineState}
    (hT : T < p * 2 ^ 384)
    (hctop : (s.regs.getXReg ctop).toBitVec = if bf then 0xffffffffffffffff#64 else 0#64)
    (hmont :
      let acc : Limbs6 :=
        ⟨(s.regs.getXReg s0).toBitVec, (s.regs.getXReg s1).toBitVec,
         (s.regs.getXReg s2).toBitVec, (s.regs.getXReg s3).toBitVec,
         (s.regs.getXReg s4).toBitVec, (s.regs.getXReg s5).toBitVec⟩
      let m := AltLimbs s.regs
      (T : ℤ) + (m.toNat : ℤ) * (p : ℤ) =
        2 ^ 384 * ((m.toNat : ℤ) + (acc.toNat : ℤ) - (if bf then (2 ^ 384 : ℤ) else 0)))
    (hlr : s.regs.X30.toBitVec = ra.toBitVec)
    (hmem : s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
    (hk : ∀ (res : Limbs6) (s' : MachineData),
      res.Canonical →
      res.toFp = (T : Fp) * (R_inv_p : Fp) →
      RegLimbs s'.regs = res →
      InternalCC.SavedBase s s' →
      (∀ r : XReg, r ∈ [.X4, .X5, .X6, .X7, .X8, .X9] →
        r ∉ [s0, s1, s2, s3, s4, s5, ctop, k1r] → s'.regs.getXReg r = s.regs.getXReg r) →
      (s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R) →
      post ⟨s', ra⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases hdisj with ⟨hnodup, hdsub⟩
  have hnodup' := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩
  refine step_adds_rr h0 fun u0 c0 st0 _ hst0 hu0 => ?_
  refine step_adcs_rr h1 fun u1 c1 st1 hst1 hu1 => ?_
  refine step_adcs_rr h2 fun u2 c2 st2 hst2 hu2 => ?_
  refine step_adcs_rr h3 fun u3 c3 st3 hst3 hu3 => ?_
  refine step_adcs_rr h4 fun u4 c4 st4 hst4 hu4 => ?_
  refine step_adcs_rr h5 fun u5 c5 st5 hst5 hu5 => ?_
  refine step_adc_rr h6 fun ctop' _ hctop' _ => ?_
  simp_xreg_fast at hu0 hu1 hu2 hu3 hu4 hu5 hctop'
  rw [hst0] at hu1; rw [hst1] at hu2; rw [hst2] at hu3; rw [hst3] at hu4; rw [hst4] at hu5
  let u : Limbs6 := ⟨u0, u1, u2, u3, u4, u5⟩
  have hu_eq : (u.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) =
      ((Limbs6.mk (s.regs.getXReg s0).toBitVec (s.regs.getXReg s1).toBitVec
        (s.regs.getXReg s2).toBitVec (s.regs.getXReg s3).toBitVec
        (s.regs.getXReg s4).toBitVec (s.regs.getXReg s5).toBitVec).toNat : ℤ) +
      ((AltLimbs s.regs).toNat : ℤ) :=
    add6_telescope hu0 hu1 hu2 hu3 hu4 hu5
  have hacc := mont_final_accounting hT (AltLimbs s.regs).toNat_lt u.toNat_lt bf c5 hmont hu_eq
  rcases hacc with ⟨hctop_bv, hu_lt, hu_fp⟩
  have hctop_val : ctop' = BitVec.ofNat 64 (c5 && !bf).toNat := by
    rw [hctop', hctop, hst5, BitVec.add_zero]
    exact hctop_bv
  refine step_sub_p_cond_store_ret (k := k + 7)
    (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (ctop := ctop) (k1r := k1r)
    h7 (by simpa [Nat.add_assoc] using h8) (by simpa [Nat.add_assoc] using h9)
    (by simpa [Nat.add_assoc] using h10) (by simpa [Nat.add_assoc] using h11)
    (by simpa [Nat.add_assoc] using h12) (by simpa [Nat.add_assoc] using h13)
    (by simpa [Nat.add_assoc] using h14) (by simpa [Nat.add_assoc] using h15)
    (by simpa [Nat.add_assoc] using h16) (by simpa [Nat.add_assoc] using h17)
    (by simpa [Nat.add_assoc] using h18) (by simpa [Nat.add_assoc] using h19)
    (by simpa [Nat.add_assoc] using h20) (by simpa [Nat.add_assoc] using h21)
    (by simpa [Nat.add_assoc] using h22) (by simpa [Nat.add_assoc] using h23)
    (by simpa [Nat.add_assoc] using h24) (by simpa [Nat.add_assoc] using h25)
    hdsub (c1 := c5 && !bf) (old := old) (ra := ra) (R := R)
    (by simp_xreg_fast; exact hctop_val)
    (by simp_xreg_fast; exact hlr)
    (by simp_xreg_fast; exact hmem) ?_
  intro t cf _ m'
  dsimp only
  intro hsubp hm' s' hreg hbase h49 hm_eq
  simp_xreg_fast at hsubp hm' hreg
  have hcond := cond_sub_p_int t.toNat_lt (c5 && !bf) (!(c5 && !bf) && !cf) hu_lt
    (sub7_of_sub6 hsubp hu_lt)
  let res : Limbs6 := if (!(c5 && !bf) && !cf) then u else t
  have hres_nat : res.toNat = if (!(c5 && !bf) && !cf) then u.toNat else t.toNat := by
    dsimp only [res]; split_ifs <;> rfl
  refine hk res s' (by rw [Limbs6.Canonical, hres_nat]; exact hcond.1)
    (by rw [Limbs6.toFp, hres_nat, hcond.2, hu_fp]) hreg ?_ ?_ (by rw [hm_eq]; exact hm')
  · rcases hbase with ⟨hx0, hsp, h24, h25, h26, h27, h28, h29, h30, hv⟩
    try dsimp only at hx0 hsp h24 h25 h26 h27 h28 h29 h30 hv
    simp_xreg_fast at hx0 hsp h24 h25 h26 h27 h28 h29 h30
    exact ⟨hx0, hsp, h24, h25, h26, h27, h28, h29, h30, hv⟩
  · intro r hr hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    rcases hnot with ⟨_, _, _, _, _, _, _, hnk1⟩
    have h1 := h49 r (List.mem_cons_of_mem .X3 hr) hnk1
    simp_xreg_fast at h1
    exact h1

end P384.MontRed
