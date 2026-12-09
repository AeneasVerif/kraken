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

private theorem mont_red_tail {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx r1 r2 r3 rb : Reg64}
    (hk : ((montRedAdxProg rx r1 r2 r3 rb).drop 4).IsInfixAt prog k)
    (hnodup : ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup)
    {s : MachineData} {x : BitVec 64} {b_in : Bool} {c32 : BitVec 32} {cf0 : Bool}
    {post : @Post MachineState}
    (hrx : s.regs.get64 rx = x)
    (hrax : s.regs.get64 .rax = x <<< 32)
    (hrcx : s.regs.get64 .rcx = c32.zeroExtend 64)
    (hrb : s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat)
    (hcf0 : s.status.cf = cf0)
    (hc32 : (c32.toNat : ℤ) + (if cf0 then (2 ^ 32 : ℤ) else 0) =
      ((x.toNat % 2 ^ 32 : ℕ) : ℤ) + ((x.toNat / 2 ^ 32 : ℕ) : ℤ))
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
      st'.cf = b_out →
      regs'.get64 rx = x + (x <<< 32) →
      regs'.get64 r1 = r1' →
      regs'.get64 r2 = r2' →
      regs'.get64 r3 = r3' →
      regs'.get64 rb = BitVec.ofNat 64 b_out.toNat →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
        regs'.get64 r = s.regs.get64 r) →
      (x.toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
          2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
          (if b_in then (2 ^ 192 : ℤ) else 0) + ((x + (x <<< 32)).toNat : ℤ) * (p : ℤ) =
        2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
          (if b_out then (2 ^ 192 : ℤ) else 0)) + ((x + (x <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 10)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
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
    have := c32.isLt; simp [BitVec.zeroExtend]; omega
  have hrb_nat : ((BitVec.ofNat 64 b_in.toNat).toNat : ℤ) = if b_in then 1 else 0 := by
    cases b_in <;> decide
  rw [show k = k + 0 from rfl]
  refine step_lea_idx1 (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  rw [hrx, hrax, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro rax' cf1 st1 hst1 hrax'
  rw [get64_set64_ne _ h_rx_rax, get64_set64_ne _ h_rx_rcx, hrax, hrcx, hc32_ze, hcf0] at hrax'
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro rcx' cf2 st2 hst2 hrcx'
  rw [get64_set64_ne _ h_rax_rcx, get64_set64_ne _ h_rx_rcx, hrcx, hc32_ze, hst1] at hrcx'
  rw [show ((0 : Int64).toBitVec.toNat : ℤ) = 0 by decide, sub_zero] at hrcx'
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_xorl_self (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro st3 _ _
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro rcx'' cf3 st4 hst4 hrcx''
  rw [get64_set64_ne _ h_rx_rdx.symm, get64_set64_ne _ h_rx_rcx.symm,
      get64_set64_ne _ h_rx_rax.symm, get64_set64_self,
      get64_set64_ne _ h_rcx_rdx.symm, get64_set64_self] at hrcx''
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro rdx' cf4 st5 hst5 hrdx'
  rw [get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rdx.symm,
      get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rax.symm,
      get64_set64_ne _ h_rb_rx.symm, hrb,
      get64_set64_ne _ h_rcx_rdx, get64_set64_self, hst4] at hrdx'
  rw [hrb_nat] at hrdx'
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at hrdx'
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sub_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro r1' b1 st6 hst6 hr1'
  rw [get64_set64_ne _ h_r1_rdx.symm, get64_set64_ne _ h_r1_rcx.symm,
      get64_set64_ne _ h_r1_rdx.symm, get64_set64_ne _ h_r1_rcx.symm,
      get64_set64_ne _ h_r1_rax.symm, get64_set64_ne _ h_r1_rx.symm,
      get64_set64_ne _ h_rax_rdx.symm, get64_set64_ne _ h_rax_rcx.symm,
      get64_set64_ne _ h_rax_rdx.symm, get64_set64_ne _ h_rax_rcx.symm,
      get64_set64_self] at hr1'
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro r2' b2 st7 hst7 hr2'
  rw [get64_set64_ne _ h_r2_r1.symm, get64_set64_ne _ h_r2_rdx.symm,
      get64_set64_ne _ h_r2_rcx.symm, get64_set64_ne _ h_r2_rdx.symm,
      get64_set64_ne _ h_r2_rcx.symm, get64_set64_ne _ h_r2_rax.symm,
      get64_set64_ne _ h_r2_rx.symm,
      get64_set64_ne _ h_r1_rcx, get64_set64_ne _ h_rcx_rdx.symm,
      get64_set64_self, hst6] at hr2'
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro r3' b3 st8 hst8 hr3'
  rw [get64_set64_ne _ h_r3_r2.symm, get64_set64_ne _ h_r3_r1.symm,
      get64_set64_ne _ h_r3_rdx.symm, get64_set64_ne _ h_r3_rcx.symm,
      get64_set64_ne _ h_r3_rdx.symm, get64_set64_ne _ h_r3_rcx.symm,
      get64_set64_ne _ h_r3_rax.symm, get64_set64_ne _ h_r3_rx.symm,
      get64_set64_ne _ h_r2_rdx, get64_set64_ne _ h_r1_rdx,
      get64_set64_self, hst7] at hr3'
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_setc_low8 (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_ ?_
  · rw [get64_set64_ne _ h_rb_r3.symm, get64_set64_ne _ h_rb_r2.symm,
        get64_set64_ne _ h_rb_r1.symm, get64_set64_ne _ h_rb_rdx.symm,
        get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rdx.symm,
        get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rax.symm,
        get64_set64_ne _ h_rb_rx.symm, hrb]
    exact drop8_of_bool_bit b_in
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hred := mont_word_red_identity x b_in c32 cf0 hc32 rax' cf1 hrax' rcx' cf2 hrcx'
    rcx'' cf3 hrcx'' rdx' cf4 hrdx'
  have hstep := mont_step_sub3_identity hred hr1' hr2' hr3'
  refine hcont _ st8 r1' r2' r3' b3 hst8 ?_ ?_ ?_ ?_ ?_ ?_ hstep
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

private theorem montRedNohw_drop5 (rx r1 r2 r3 rb : Reg64) :
    (montRedNohwProg rx r1 r2 r3 rb).drop 5 = (montRedAdxProg rx r1 r2 r3 rb).drop 4 := rfl

theorem step_mont_red_adx {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx r1 r2 r3 rb : Reg64}
    (hk : (montRedAdxProg rx r1 r2 r3 rb).IsInfixAt prog k)
    (hnodup : ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup)
    {s : MachineData} {b_in : Bool} {post : @Post MachineState}
    (hrb : s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
      st'.cf = b_out →
      regs'.get64 rx = s.regs.get64 rx + (s.regs.get64 rx <<< 32) →
      regs'.get64 r1 = r1' →
      regs'.get64 r2 = r2' →
      regs'.get64 r3 = r3' →
      regs'.get64 rb = BitVec.ofNat 64 b_out.toNat →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
        regs'.get64 r = s.regs.get64 r) →
      ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
          2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
          (if b_in then (2 ^ 192 : ℤ) else 0) +
          ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) =
        2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
          (if b_out then (2 ^ 192 : ℤ) else 0)) +
          ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 14)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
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
  let x := s.regs.get64 rx
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_shlq_32 (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro st_shl; rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_rorxq_32 (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  rw [get64_set64_ne _ h_rx_rax.symm, get64_set64_ne _ h_rx_rax.symm, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_addl_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro c32 cf0 st0 hst0 hc32
  rw [get64_set64_ne _ h_rx_rcx.symm, get64_set64_ne _ h_rx_rax.symm,
      get64_set64_ne _ h_rx_rax.symm, get64_set64_self,
      rotateRight32_low32_eq_ushiftRight32_low32, low32_toNat, hi32_toNat] at hc32
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have htail := isInfixAt_split_drop (m := 4) (by simp [montRedAdxProg]) hk
  refine mont_red_tail htail hnodup (x := x) (b_in := b_in) (c32 := c32) (cf0 := cf0)
    (by rw [get64_set64_ne _ h_rx_rcx.symm, get64_set64_ne _ h_rx_rcx.symm,
            get64_set64_ne _ h_rx_rax.symm, get64_set64_ne _ h_rx_rax.symm])
    (by rw [get64_set64_ne _ h_rax_rcx.symm, get64_set64_ne _ h_rax_rcx.symm, get64_set64_self])
    (by rw [get64_set64_self])
    (by rw [get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rcx.symm,
            get64_set64_ne _ h_rb_rax.symm, get64_set64_ne _ h_rb_rax.symm, hrb])
    hst0 hc32 ?_
  intro regs' st' r1' r2' r3' b_out hcf' hrx' hr1' hr2' hr3' hrb' hfr heq
  rw [get64_set64_ne _ h_r1_rcx.symm, get64_set64_ne _ h_r1_rcx.symm,
      get64_set64_ne _ h_r1_rax.symm, get64_set64_ne _ h_r1_rax.symm,
      get64_set64_ne _ h_r2_rcx.symm, get64_set64_ne _ h_r2_rcx.symm,
      get64_set64_ne _ h_r2_rax.symm, get64_set64_ne _ h_r2_rax.symm,
      get64_set64_ne _ h_r3_rcx.symm, get64_set64_ne _ h_r3_rcx.symm,
      get64_set64_ne _ h_r3_rax.symm, get64_set64_ne _ h_r3_rax.symm] at heq
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hcont regs' st' r1' r2' r3' b_out hcf' hrx' hr1' hr2' hr3' hrb' ?_ heq
  intro r h0 h1 h2 h3 h4 h5 h6 h7
  rw [hfr r h0 h1 h2 h3 h4 h5 h6 h7,
      get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm,
      get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm]

theorem step_mont_red_nohw {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx r1 r2 r3 rb : Reg64}
    (hk : (montRedNohwProg rx r1 r2 r3 rb).IsInfixAt prog k)
    (hnodup : ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup)
    {s : MachineData} {b_in : Bool} {post : @Post MachineState}
    (hrb : s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
      st'.cf = b_out →
      regs'.get64 rx = s.regs.get64 rx + (s.regs.get64 rx <<< 32) →
      regs'.get64 r1 = r1' →
      regs'.get64 r2 = r2' →
      regs'.get64 r3 = r3' →
      regs'.get64 rb = BitVec.ofNat 64 b_out.toNat →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
        regs'.get64 r = s.regs.get64 r) →
      ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
          2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
          (if b_in then (2 ^ 192 : ℤ) else 0) +
          ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) =
        2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
          (if b_out then (2 ^ 192 : ℤ) else 0)) +
          ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 15)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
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
  let x := s.regs.get64 rx
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_shlq_32 (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro st_shl; rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  rw [get64_set64_ne _ h_rx_rax.symm, get64_set64_ne _ h_rx_rax.symm, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_shrq_32 (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro st_shr; rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_addl_rr (get_step hk (by simp [montRedAdxProg, montRedNohwProg]) rfl) ?_
  intro c32 cf0 st0 hst0 hc32
  rw [get64_set64_ne _ h_rx_rcx.symm, get64_set64_ne _ h_rx_rcx.symm,
      get64_set64_ne _ h_rx_rax.symm, get64_set64_ne _ h_rx_rax.symm,
      get64_set64_self, low32_toNat, hi32_toNat] at hc32
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have htail : ((montRedAdxProg rx r1 r2 r3 rb).drop 4).IsInfixAt prog (k + 5) := by
    rw [← montRedNohw_drop5]
    exact isInfixAt_split_drop (m := 5) (by simp [montRedNohwProg]) hk
  refine mont_red_tail htail hnodup (x := x) (b_in := b_in) (c32 := c32) (cf0 := cf0)
    (by rw [get64_set64_ne _ h_rx_rcx.symm, get64_set64_ne _ h_rx_rcx.symm,
            get64_set64_ne _ h_rx_rcx.symm, get64_set64_ne _ h_rx_rax.symm,
            get64_set64_ne _ h_rx_rax.symm])
    (by rw [get64_set64_ne _ h_rax_rcx.symm, get64_set64_ne _ h_rax_rcx.symm,
            get64_set64_ne _ h_rax_rcx.symm, get64_set64_self])
    (by rw [get64_set64_self])
    (by rw [get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rcx.symm,
            get64_set64_ne _ h_rb_rcx.symm, get64_set64_ne _ h_rb_rax.symm,
            get64_set64_ne _ h_rb_rax.symm, hrb])
    hst0 hc32 ?_
  intro regs' st' r1' r2' r3' b_out hcf' hrx' hr1' hr2' hr3' hrb' hfr heq
  rw [get64_set64_ne _ h_r1_rcx.symm, get64_set64_ne _ h_r1_rcx.symm,
      get64_set64_ne _ h_r1_rcx.symm, get64_set64_ne _ h_r1_rax.symm,
      get64_set64_ne _ h_r1_rax.symm,
      get64_set64_ne _ h_r2_rcx.symm, get64_set64_ne _ h_r2_rcx.symm,
      get64_set64_ne _ h_r2_rcx.symm, get64_set64_ne _ h_r2_rax.symm,
      get64_set64_ne _ h_r2_rax.symm,
      get64_set64_ne _ h_r3_rcx.symm, get64_set64_ne _ h_r3_rcx.symm,
      get64_set64_ne _ h_r3_rcx.symm, get64_set64_ne _ h_r3_rax.symm,
      get64_set64_ne _ h_r3_rax.symm] at heq
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hcont regs' st' r1' r2' r3' b_out hcf' hrx' hr1' hr2' hr3' hrb' ?_ heq
  intro r h0 h1 h2 h3 h4 h5 h6 h7
  rw [hfr r h0 h1 h2 h3 h4 h5 h6 h7,
      get64_set64_ne _ h1.symm, get64_set64_ne _ h1.symm,
      get64_set64_ne _ h1.symm, get64_set64_ne _ h0.symm,
      get64_set64_ne _ h0.symm]

end P384.MontCommon
