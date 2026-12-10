import P384.MontSep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.MontCommon

def montRedAdxProg (rx r1 r2 r3 rb : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low rx .W64))))),
  .instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) (.imm8 (.int64 32)))),
  .instr (.regular .W64 .W64 (.rorx (.low .rcx .W64) (.reg (.low rx .W64)) (.int64 32))),
  .instr (.regular .W64 .W32 (.add (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low rx .W32))))),
  .instr (.regular .W64 .W64 (.lea (.low rx .W64) ⟨some (.reg rx), some ⟨.rax, .W8⟩, .int64 0⟩)),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .rcx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W32 (.xor (.reg (.low .rdx .W32)) (.regOrMem (.reg (.low .rdx .W32))))),
  .instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low rx .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low rb .W64))))),
  .instr (.regular .W64 .W64 (.sub (.reg (.low r1 .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r2 .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r3 .W64)) (.regOrMem (.reg (.low .rdx .W64))))),
  .instr (.regular .W64 .W8 (.setcc .c (.reg (.low rb .W8))))
]

def montRedNohwProg (rx r1 r2 r3 rb : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low rx .W64))))),
  .instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) (.imm8 (.int64 32)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low rx .W64))))),
  .instr (.regular .W64 .W64 (.shr (.reg (.low .rcx .W64)) (.imm8 (.int64 32)))),
  .instr (.regular .W64 .W32 (.add (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low rx .W32))))),
  .instr (.regular .W64 .W64 (.lea (.low rx .W64) ⟨some (.reg rx), some ⟨.rax, .W8⟩, .int64 0⟩)),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .rcx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W32 (.xor (.reg (.low .rdx .W32)) (.regOrMem (.reg (.low .rdx .W32))))),
  .instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low rx .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low rb .W64))))),
  .instr (.regular .W64 .W64 (.sub (.reg (.low r1 .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r2 .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r3 .W64)) (.regOrMem (.reg (.low .rdx .W64))))),
  .instr (.regular .W64 .W8 (.setcc .c (.reg (.low rb .W8))))
]

private def montRedTailProg (rx r1 r2 r3 rb : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.lea (.low rx .W64) ⟨some (.reg rx), some ⟨.rax, .W8⟩, .int64 0⟩)),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .rcx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W32 (.xor (.reg (.low .rdx .W32)) (.regOrMem (.reg (.low .rdx .W32))))),
  .instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low rx .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low rb .W64))))),
  .instr (.regular .W64 .W64 (.sub (.reg (.low r1 .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r2 .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r3 .W64)) (.regOrMem (.reg (.low .rdx .W64))))),
  .instr (.regular .W64 .W8 (.setcc .c (.reg (.low rb .W8))))
]

private theorem mont_red_tail {L : Kraken.Labels} {rx r1 r2 r3 rb : Reg64}
    [WellFormedLayout (montRedTailProg rx r1 r2 r3 rb)]
    (hnodup : ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup)
    {b_in : Bool} :
    FragmentSpec (montRedTailProg rx r1 r2 r3 rb)
      (fun s =>
        ∃ (c32 : BitVec 32) (cf0 : Bool),
          s.regs.get64 .rax = s.regs.get64 rx <<< 32 ∧
          s.regs.get64 .rcx = c32.zeroExtend 64 ∧
          s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat ∧
          s.status.cf = cf0 ∧
          (c32.toNat : ℤ) + (if cf0 then (2 ^ 32 : ℤ) else 0) =
            (((s.regs.get64 rx).toNat % 2 ^ 32 : ℕ) : ℤ) +
            (((s.regs.get64 rx).toNat / 2 ^ 32 : ℕ) : ℤ))
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
          s' = { s with regs := regs', status := st' } ∧
          st'.cf = b_out ∧
          regs'.get64 rx = s.regs.get64 rx + (s.regs.get64 rx <<< 32) ∧
          regs'.get64 r1 = r1' ∧
          regs'.get64 r2 = r2' ∧
          regs'.get64 r3 = r3' ∧
          regs'.get64 rb = BitVec.ofNat 64 b_out.toNat ∧
          (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
            regs'.get64 r = s.regs.get64 r) ∧
          ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
              (if b_in then (2 ^ 192 : ℤ) else 0) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) =
            2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
              (if b_out then (2 ^ 192 : ℤ) else 0)) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ)) L := by
  refine FragmentSpec.of_addrOf_zero ?_
  rintro s ⟨c32, cf0, hrax, hrcx, hrb, hcf0, hc32⟩
  generalize hrx : s.regs.get64 rx = x at hrax hc32 ⊢
  have h_rax_rcx : Reg64.rax ≠ .rcx := by decide
  have h_rax_rdx : Reg64.rax ≠ .rdx := by decide
  have h_rcx_rdx : Reg64.rcx ≠ .rdx := by decide
  have h_rx_rax : rx ≠ .rax := ne_of_nodup hnodup (i := 3) (j := 0) (by simp) (by simp) (by decide)
  have h_rx_rcx : rx ≠ .rcx := ne_of_nodup hnodup (i := 3) (j := 1) (by simp) (by simp) (by decide)
  have h_rx_rdx : rx ≠ .rdx := ne_of_nodup hnodup (i := 3) (j := 2) (by simp) (by simp) (by decide)
  have h_r1_rax : r1 ≠ .rax := ne_of_nodup hnodup (i := 4) (j := 0) (by simp) (by simp) (by decide)
  have h_r1_rcx : r1 ≠ .rcx := ne_of_nodup hnodup (i := 4) (j := 1) (by simp) (by simp) (by decide)
  have h_r1_rdx : r1 ≠ .rdx := ne_of_nodup hnodup (i := 4) (j := 2) (by simp) (by simp) (by decide)
  have h_r1_rx  : r1 ≠ rx   := ne_of_nodup hnodup (i := 4) (j := 3) (by simp) (by simp) (by decide)
  have h_r2_rax : r2 ≠ .rax := ne_of_nodup hnodup (i := 5) (j := 0) (by simp) (by simp) (by decide)
  have h_r2_rcx : r2 ≠ .rcx := ne_of_nodup hnodup (i := 5) (j := 1) (by simp) (by simp) (by decide)
  have h_r2_rdx : r2 ≠ .rdx := ne_of_nodup hnodup (i := 5) (j := 2) (by simp) (by simp) (by decide)
  have h_r2_rx  : r2 ≠ rx   := ne_of_nodup hnodup (i := 5) (j := 3) (by simp) (by simp) (by decide)
  have h_r2_r1  : r2 ≠ r1   := ne_of_nodup hnodup (i := 5) (j := 4) (by simp) (by simp) (by decide)
  have h_r3_rax : r3 ≠ .rax := ne_of_nodup hnodup (i := 6) (j := 0) (by simp) (by simp) (by decide)
  have h_r3_rcx : r3 ≠ .rcx := ne_of_nodup hnodup (i := 6) (j := 1) (by simp) (by simp) (by decide)
  have h_r3_rdx : r3 ≠ .rdx := ne_of_nodup hnodup (i := 6) (j := 2) (by simp) (by simp) (by decide)
  have h_r3_rx  : r3 ≠ rx   := ne_of_nodup hnodup (i := 6) (j := 3) (by simp) (by simp) (by decide)
  have h_r3_r1  : r3 ≠ r1   := ne_of_nodup hnodup (i := 6) (j := 4) (by simp) (by simp) (by decide)
  have h_r3_r2  : r3 ≠ r2   := ne_of_nodup hnodup (i := 6) (j := 5) (by simp) (by simp) (by decide)
  have h_rb_rax : rb ≠ .rax := ne_of_nodup hnodup (i := 7) (j := 0) (by simp) (by simp) (by decide)
  have h_rb_rcx : rb ≠ .rcx := ne_of_nodup hnodup (i := 7) (j := 1) (by simp) (by simp) (by decide)
  have h_rb_rdx : rb ≠ .rdx := ne_of_nodup hnodup (i := 7) (j := 2) (by simp) (by simp) (by decide)
  have h_rb_rx  : rb ≠ rx   := ne_of_nodup hnodup (i := 7) (j := 3) (by simp) (by simp) (by decide)
  have h_rb_r1  : rb ≠ r1   := ne_of_nodup hnodup (i := 7) (j := 4) (by simp) (by simp) (by decide)
  have h_rb_r2  : rb ≠ r2   := ne_of_nodup hnodup (i := 7) (j := 5) (by simp) (by simp) (by decide)
  have h_rb_r3  : rb ≠ r3   := ne_of_nodup hnodup (i := 7) (j := 6) (by simp) (by simp) (by decide)
  have hc32_ze : (c32.zeroExtend 64).toNat = c32.toNat := by
    have := c32.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  have hrb_nat : ((BitVec.ofNat 64 b_in.toNat).toNat : ℤ) = if b_in then 1 else 0 := by
    cases b_in <;> decide
  refine step_lea_idx1 (k := 0) rfl ?_
  rw [hrx, hrax]
  refine step_sbb_rr (k := 1) rfl ?_
  intro rax' cf1 st1 hst1 hrax'
  rw [get64_set64_ne _ h_rx_rax, get64_set64_ne _ h_rx_rcx, hrax, hrcx, hc32_ze, hcf0] at hrax'
  refine step_sbb_ri (k := 2) rfl ?_
  intro rcx' cf2 st2 hst2 hrcx'
  rw [get64_set64_ne _ h_rax_rcx, get64_set64_ne _ h_rx_rcx, hrcx, hc32_ze, hst1] at hrcx'
  rw [show ((0 : Int64).toBitVec.toNat : ℤ) = 0 by decide, sub_zero] at hrcx'
  refine step_xorl_self (k := 3) rfl ?_
  intro st3 _ _
  refine step_add_rr (k := 4) rfl ?_
  intro rcx'' cf3 st4 hst4 hrcx''
  rw [get64_set64_ne _ h_rx_rdx.symm, get64_set64_ne _ h_rx_rcx.symm,
      get64_set64_ne _ h_rx_rax.symm, get64_set64_self,
      get64_set64_ne _ h_rcx_rdx.symm, get64_set64_self] at hrcx''
  refine step_adc_rr (k := 5) rfl ?_
  intro rdx' cf4 st5 hst5 hrdx'
  rw [get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rdx.symm,
      get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rax.symm,
      get64_set64_ne _ h_rb_rx.symm, hrb,
      get64_set64_ne _ h_rcx_rdx, get64_set64_self, hst4] at hrdx'
  rw [hrb_nat] at hrdx'
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at hrdx'
  refine step_sub_rr (k := 6) rfl ?_
  intro r1' b1 st6 hst6 hr1'
  rw [get64_set64_ne _ h_r1_rdx.symm, get64_set64_ne _ h_r1_rcx.symm,
      get64_set64_ne _ h_r1_rdx.symm, get64_set64_ne _ h_r1_rcx.symm,
      get64_set64_ne _ h_r1_rax.symm, get64_set64_ne _ h_r1_rx.symm,
      get64_set64_ne _ h_rax_rdx.symm, get64_set64_ne _ h_rax_rcx.symm,
      get64_set64_ne _ h_rax_rdx.symm, get64_set64_ne _ h_rax_rcx.symm,
      get64_set64_self] at hr1'
  refine step_sbb_rr (k := 7) rfl ?_
  intro r2' b2 st7 hst7 hr2'
  rw [get64_set64_ne _ h_r2_r1.symm, get64_set64_ne _ h_r2_rdx.symm,
      get64_set64_ne _ h_r2_rcx.symm, get64_set64_ne _ h_r2_rdx.symm,
      get64_set64_ne _ h_r2_rcx.symm, get64_set64_ne _ h_r2_rax.symm,
      get64_set64_ne _ h_r2_rx.symm,
      get64_set64_ne _ h_r1_rcx, get64_set64_ne _ h_rcx_rdx.symm,
      get64_set64_self, hst6] at hr2'
  refine step_sbb_rr (k := 8) rfl ?_
  intro r3' b3 st8 hst8 hr3'
  rw [get64_set64_ne _ h_r3_r2.symm, get64_set64_ne _ h_r3_r1.symm,
      get64_set64_ne _ h_r3_rdx.symm, get64_set64_ne _ h_r3_rcx.symm,
      get64_set64_ne _ h_r3_rdx.symm, get64_set64_ne _ h_r3_rcx.symm,
      get64_set64_ne _ h_r3_rax.symm, get64_set64_ne _ h_r3_rx.symm,
      get64_set64_ne _ h_r2_rdx, get64_set64_ne _ h_r1_rdx,
      get64_set64_self, hst7] at hr3'
  refine step_setc_low8 (k := 9) rfl ?_ ?_
  · rw [get64_set64_ne _ h_rb_r3.symm, get64_set64_ne _ h_rb_r2.symm,
        get64_set64_ne _ h_rb_r1.symm, get64_set64_ne _ h_rb_rdx.symm,
        get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rdx.symm,
        get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rax.symm,
        get64_set64_ne _ h_rb_rx.symm, hrb]
    exact drop8_of_bool_bit b_in
  have hred := mont_word_red_identity x b_in c32 cf0 hc32 rax' cf1 hrax' rcx' cf2 hrcx'
    rcx'' cf3 hrcx'' rdx' cf4 hrdx'
  have hstep := mont_step_sub3_identity hred hr1' hr2' hr3'
  refine Eventually.done _ ⟨rfl, _, st8, r1', r2', r3', b3, rfl, hst8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [get64_set64_ne _ h_rb_rx, get64_set64_ne _ h_r3_rx, get64_set64_ne _ h_r2_rx,
        get64_set64_ne _ h_r1_rx, get64_set64_ne _ h_rx_rdx.symm, get64_set64_ne _ h_rx_rcx.symm,
        get64_set64_ne _ h_rx_rdx.symm, get64_set64_ne _ h_rx_rcx.symm,
        get64_set64_ne _ h_rx_rax.symm, get64_set64_self]
  · rw [get64_set64_ne _ h_rb_r1, get64_set64_ne _ h_r3_r1, get64_set64_ne _ h_r2_r1,
        get64_set64_self]
  · rw [get64_set64_ne _ h_rb_r2, get64_set64_ne _ h_r3_r2, get64_set64_self]
  · rw [get64_set64_ne _ h_rb_r3, get64_set64_self]
  · rw [get64_set64_self, hst8]
  · intro r h0 h1 h2 h3 h4 h5 h6 h7
    rw [get64_set64_ne _ h7.symm, get64_set64_ne _ h6.symm, get64_set64_ne _ h5.symm,
        get64_set64_ne _ h4.symm, get64_set64_ne _ h2.symm, get64_set64_ne _ h1.symm,
        get64_set64_ne _ h2.symm, get64_set64_ne _ h1.symm, get64_set64_ne _ h0.symm,
        get64_set64_ne _ h3.symm]
  · exact hstep

theorem mont_red_adx_spec {L : Kraken.Labels} {rx r1 r2 r3 rb : Reg64}
    [WellFormedLayout (montRedAdxProg rx r1 r2 r3 rb)]
    (hnodup : ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup)
    {b_in : Bool} :
    FragmentSpec (montRedAdxProg rx r1 r2 r3 rb)
      (fun s => s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
          s' = { s with regs := regs', status := st' } ∧
          st'.cf = b_out ∧
          regs'.get64 rx = s.regs.get64 rx + (s.regs.get64 rx <<< 32) ∧
          regs'.get64 r1 = r1' ∧
          regs'.get64 r2 = r2' ∧
          regs'.get64 r3 = r3' ∧
          regs'.get64 rb = BitVec.ofNat 64 b_out.toNat ∧
          (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
            regs'.get64 r = s.regs.get64 r) ∧
          ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
              (if b_in then (2 ^ 192 : ℤ) else 0) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) =
            2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
              (if b_out then (2 ^ 192 : ℤ) else 0)) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ)) L := by
  refine FragmentSpec.of_addrOf_zero fun s hrb => ?_
  have h_rax_rcx : Reg64.rax ≠ .rcx := by decide
  have h_rx_rax : rx ≠ .rax := ne_of_nodup hnodup (i := 3) (j := 0) (by simp) (by simp) (by decide)
  have h_rx_rcx : rx ≠ .rcx := ne_of_nodup hnodup (i := 3) (j := 1) (by simp) (by simp) (by decide)
  have h_r1_rax : r1 ≠ .rax := ne_of_nodup hnodup (i := 4) (j := 0) (by simp) (by simp) (by decide)
  have h_r1_rcx : r1 ≠ .rcx := ne_of_nodup hnodup (i := 4) (j := 1) (by simp) (by simp) (by decide)
  have h_r2_rax : r2 ≠ .rax := ne_of_nodup hnodup (i := 5) (j := 0) (by simp) (by simp) (by decide)
  have h_r2_rcx : r2 ≠ .rcx := ne_of_nodup hnodup (i := 5) (j := 1) (by simp) (by simp) (by decide)
  have h_r3_rax : r3 ≠ .rax := ne_of_nodup hnodup (i := 6) (j := 0) (by simp) (by simp) (by decide)
  have h_r3_rcx : r3 ≠ .rcx := ne_of_nodup hnodup (i := 6) (j := 1) (by simp) (by simp) (by decide)
  have h_rb_rax : rb ≠ .rax := ne_of_nodup hnodup (i := 7) (j := 0) (by simp) (by simp) (by decide)
  have h_rb_rcx : rb ≠ .rcx := ne_of_nodup hnodup (i := 7) (j := 1) (by simp) (by simp) (by decide)
  refine step_mov_rr (k := 0) rfl ?_
  refine step_shlq_32 (k := 1) rfl ?_
  intro st_shl; rw [get64_set64_self]
  refine step_rorxq_32 (k := 2) rfl ?_
  rw [get64_set64_ne _ h_rx_rax.symm, get64_set64_ne _ h_rx_rax.symm]
  refine step_addl_rr (k := 3) rfl ?_
  intro c32 cf0 st0 hst0 hc32
  rw [get64_set64_ne _ h_rx_rcx.symm, get64_set64_ne _ h_rx_rax.symm,
      get64_set64_ne _ h_rx_rax.symm, get64_set64_self,
      rotateRight32_low32_eq_ushiftRight32_low32, low32_toNat, hi32_toNat] at hc32
  have hfr₁ : ∀ r, r ≠ .rax → r ≠ .rcx →
      ((((s.regs.set64 .rax (s.regs.get64 rx)).set64 .rax (s.regs.get64 rx <<< 32)).set64
        .rcx ((s.regs.get64 rx).rotateRight 32)).set64 .rcx (c32.zeroExtend 64)).get64 r =
      s.regs.get64 r := fun r h0 h1 => by
    rw [get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm,
        get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm]
  have hrx := hfr₁ rx h_rx_rax h_rx_rcx
  refine step_fragment_slice (k := 4) (mont_red_tail hnodup (b_in := b_in))
    ⟨c32, cf0,
      by rw [get64_set64_ne _ h_rax_rcx.symm, get64_set64_ne _ h_rax_rcx.symm, get64_set64_self, hrx],
      by rw [get64_set64_self],
      by rw [hfr₁ rb h_rb_rax h_rb_rcx, hrb],
      hst0, hrx.symm ▸ hc32⟩ ?_
  rintro _ ⟨regs', st', r1', r2', r3', b_out, rfl, hcf', hrx', hr1', hr2', hr3', hrb', hfr₂, heq⟩
  rw [hrx, hfr₁ r1 h_r1_rax h_r1_rcx, hfr₁ r2 h_r2_rax h_r2_rcx, hfr₁ r3 h_r3_rax h_r3_rcx] at heq
  rw [hrx] at hrx'
  refine Eventually.done _ ⟨rfl, regs', st', r1', r2', r3', b_out, rfl, hcf', hrx', hr1', hr2',
    hr3', hrb', fun r h0 h1 h2 h3 h4 h5 h6 h7 =>
      (hfr₂ r h0 h1 h2 h3 h4 h5 h6 h7).trans (hfr₁ r h0 h1), heq⟩

theorem mont_red_nohw_spec {L : Kraken.Labels} {rx r1 r2 r3 rb : Reg64}
    [WellFormedLayout (montRedNohwProg rx r1 r2 r3 rb)]
    (hnodup : ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup)
    {b_in : Bool} :
    FragmentSpec (montRedNohwProg rx r1 r2 r3 rb)
      (fun s => s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
          s' = { s with regs := regs', status := st' } ∧
          st'.cf = b_out ∧
          regs'.get64 rx = s.regs.get64 rx + (s.regs.get64 rx <<< 32) ∧
          regs'.get64 r1 = r1' ∧
          regs'.get64 r2 = r2' ∧
          regs'.get64 r3 = r3' ∧
          regs'.get64 rb = BitVec.ofNat 64 b_out.toNat ∧
          (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
            regs'.get64 r = s.regs.get64 r) ∧
          ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
              (if b_in then (2 ^ 192 : ℤ) else 0) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) =
            2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
              (if b_out then (2 ^ 192 : ℤ) else 0)) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ)) L := by
  refine FragmentSpec.of_addrOf_zero fun s hrb => ?_
  have h_rax_rcx : Reg64.rax ≠ .rcx := by decide
  have h_rx_rax : rx ≠ .rax := ne_of_nodup hnodup (i := 3) (j := 0) (by simp) (by simp) (by decide)
  have h_rx_rcx : rx ≠ .rcx := ne_of_nodup hnodup (i := 3) (j := 1) (by simp) (by simp) (by decide)
  have h_r1_rax : r1 ≠ .rax := ne_of_nodup hnodup (i := 4) (j := 0) (by simp) (by simp) (by decide)
  have h_r1_rcx : r1 ≠ .rcx := ne_of_nodup hnodup (i := 4) (j := 1) (by simp) (by simp) (by decide)
  have h_r2_rax : r2 ≠ .rax := ne_of_nodup hnodup (i := 5) (j := 0) (by simp) (by simp) (by decide)
  have h_r2_rcx : r2 ≠ .rcx := ne_of_nodup hnodup (i := 5) (j := 1) (by simp) (by simp) (by decide)
  have h_r3_rax : r3 ≠ .rax := ne_of_nodup hnodup (i := 6) (j := 0) (by simp) (by simp) (by decide)
  have h_r3_rcx : r3 ≠ .rcx := ne_of_nodup hnodup (i := 6) (j := 1) (by simp) (by simp) (by decide)
  have h_rb_rax : rb ≠ .rax := ne_of_nodup hnodup (i := 7) (j := 0) (by simp) (by simp) (by decide)
  have h_rb_rcx : rb ≠ .rcx := ne_of_nodup hnodup (i := 7) (j := 1) (by simp) (by simp) (by decide)
  refine step_mov_rr (k := 0) rfl ?_
  refine step_shlq_32 (k := 1) rfl ?_
  intro st_shl; rw [get64_set64_self]
  refine step_mov_rr (k := 2) rfl ?_
  rw [get64_set64_ne _ h_rx_rax.symm, get64_set64_ne _ h_rx_rax.symm]
  refine step_shrq_32 (k := 3) rfl ?_
  intro st_shr; rw [get64_set64_self]
  refine step_addl_rr (k := 4) rfl ?_
  intro c32 cf0 st0 hst0 hc32
  rw [get64_set64_ne _ h_rx_rcx.symm, get64_set64_ne _ h_rx_rcx.symm,
      get64_set64_ne _ h_rx_rax.symm, get64_set64_ne _ h_rx_rax.symm,
      get64_set64_self, low32_toNat, hi32_toNat] at hc32
  have hfr₁ : ∀ r, r ≠ .rax → r ≠ .rcx →
      (((((s.regs.set64 .rax (s.regs.get64 rx)).set64 .rax (s.regs.get64 rx <<< 32)).set64
        .rcx (s.regs.get64 rx)).set64 .rcx ((s.regs.get64 rx).ushiftRight 32)).set64
        .rcx (c32.zeroExtend 64)).get64 r = s.regs.get64 r := fun r h0 h1 => by
    rw [get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm,
        get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm]
  have hrx := hfr₁ rx h_rx_rax h_rx_rcx
  refine step_fragment_slice (k := 5) (mont_red_tail hnodup (b_in := b_in))
    ⟨c32, cf0,
      by rw [get64_set64_ne _ h_rax_rcx.symm, get64_set64_ne _ h_rax_rcx.symm,
             get64_set64_ne _ h_rax_rcx.symm, get64_set64_self, hrx],
      by rw [get64_set64_self],
      by rw [hfr₁ rb h_rb_rax h_rb_rcx, hrb],
      hst0, hrx.symm ▸ hc32⟩ ?_
  rintro _ ⟨regs', st', r1', r2', r3', b_out, rfl, hcf', hrx', hr1', hr2', hr3', hrb', hfr₂, heq⟩
  rw [hrx, hfr₁ r1 h_r1_rax h_r1_rcx, hfr₁ r2 h_r2_rax h_r2_rcx, hfr₁ r3 h_r3_rax h_r3_rcx] at heq
  rw [hrx] at hrx'
  refine Eventually.done _ ⟨rfl, regs', st', r1', r2', r3', b_out, rfl, hcf', hrx', hr1', hr2',
    hr3', hrb', fun r h0 h1 h2 h3 h4 h5 h6 h7 =>
      (hfr₂ r h0 h1 h2 h3 h4 h5 h6 h7).trans (hfr₁ r h0 h1), heq⟩

end P384.MontCommon
