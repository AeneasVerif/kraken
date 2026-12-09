import P384.MontEpilogue
import P384.MontSysV
import P384.OrdSpec
import P384.OrdInstrRules
import P384.SepAc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.OrdSpec
open P384.OrdInstrRules

namespace P384.OrdEpilogue

def ordLoadLo6Prog : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r8  .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 0⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r9  .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 16⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 24⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 32⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 40⟩)))),
  .instr (.regular .W64 .W64 (.xor (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r14 .W64))))),
  .instr (.regular .W64 .W64 (.xor (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))
]

theorem step_ord_load_lo6 {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : ordLoadLo6Prog.IsInfixAt prog k)
    {s : MachineData} {lo : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (hlo : s.dmem =⋆ Limbs6At s.regs.rsp.toBitVec lo ⋆ R)
    (hcont : ∀ (st' : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with
            regs := { s.regs with
              r8  := UInt64.ofBitVec lo.l0,
              r9  := UInt64.ofBitVec lo.l1,
              r10 := UInt64.ofBitVec lo.l2,
              r11 := UInt64.ofBitVec lo.l3,
              r12 := UInt64.ofBitVec lo.l4,
              r13 := UInt64.ofBitVec lo.l5,
              r14 := UInt64.ofBitVec 0#64,
              r15 := UInt64.ofBitVec 0#64 },
            status := st' },
         prog.toExecutable.addrOf (k + 8)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hlen : ordLoadLo6Prog.length = 8 := rfl
  rw [show k = k + 0 from rfl]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := lo.l0)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 hlo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := lo.l1)
    (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 hlo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := lo.l2)
    (by dsimp only [Reg64s.get64]; rw [norm_off16]; exact limbs6_p2 hlo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := lo.l3)
    (by dsimp only [Reg64s.get64]; rw [norm_off24]; exact limbs6_p3 hlo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := lo.l4)
    (by dsimp only [Reg64s.get64]; rw [norm_off32]; exact limbs6_p4 hlo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := lo.l5)
    (by dsimp only [Reg64s.get64]; rw [norm_off40]; exact limbs6_p5 hlo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_xor_self (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro _ _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_xor_self (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro st' _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  exact hcont st'

def ordAddHi6Prog : Program := [
  .instr (.regular .W64 .W64 (.add (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 48⟩)))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 56⟩)))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .r8  .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 64⟩)))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .r9  .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 72⟩)))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .r10 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 80⟩)))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 88⟩)))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .r12 .W64)) (.imm (.int64 0))))
]

theorem step_ord_add_hi6 {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : ordAddHi6Prog.IsInfixAt prog k)
    {s : MachineData} {acc hi : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (hreg : RegLimbs s.regs = acc)
    (hr12 : s.regs.r12.toBitVec = 0#64)
    (hhi : s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + 48#64) hi ⋆ R)
    (hcont : ∀ (sum : Limbs6) (u6 : BitVec 64) (st' : StatusFlags),
      (sum.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) = (acc.toNat : ℤ) + (hi.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with
            regs := { s.regs with
              r14 := UInt64.ofBitVec sum.l0,
              r15 := UInt64.ofBitVec sum.l1,
              r8  := UInt64.ofBitVec sum.l2,
              r9  := UInt64.ofBitVec sum.l3,
              r10 := UInt64.ofBitVec sum.l4,
              r11 := UInt64.ofBitVec sum.l5,
              r12 := UInt64.ofBitVec u6 },
            status := st' },
         prog.toExecutable.addrOf (k + 7)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have ha0 : s.regs.r14.toBitVec = acc.l0 := by rw [← hreg]; rfl
  have ha1 : s.regs.r15.toBitVec = acc.l1 := by rw [← hreg]; rfl
  have ha2 : s.regs.r8.toBitVec  = acc.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = acc.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = acc.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = acc.l5 := by rw [← hreg]; rfl
  have h56 : s.regs.rsp.toBitVec + 56#64 = s.regs.rsp.toBitVec + 48#64 + 8#64  := by rw [BitVec.add_assoc]; rfl
  have h64 : s.regs.rsp.toBitVec + 64#64 = s.regs.rsp.toBitVec + 48#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h72 : s.regs.rsp.toBitVec + 72#64 = s.regs.rsp.toBitVec + 48#64 + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h80 : s.regs.rsp.toBitVec + 80#64 = s.regs.rsp.toBitVec + 48#64 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h88 : s.regs.rsp.toBitVec + 88#64 = s.regs.rsp.toBitVec + 48#64 + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hlen : ordAddHi6Prog.length = 7 := rfl
  rw [show k = k + 0 from rfl]
  refine step_add_rm (get_step hk (by rw [hlen]; omega) rfl) (val := hi.l0)
    (by dsimp only [Reg64s.get64]; rw [norm_off48]; exact limbs6_p0 hhi) ?_
  intro s0 c0 st0 hst0 hs0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (get_step hk (by rw [hlen]; omega) rfl) (val := hi.l1)
    (by dsimp only [Reg64s.get64]; rw [norm_off56, h56]; exact limbs6_p1 hhi) ?_
  intro s1 c1 st1 hst1 hs1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (get_step hk (by rw [hlen]; omega) rfl) (val := hi.l2)
    (by dsimp only [Reg64s.get64]; rw [norm_off64, h64]; exact limbs6_p2 hhi) ?_
  intro s2 c2 st2 hst2 hs2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (get_step hk (by rw [hlen]; omega) rfl) (val := hi.l3)
    (by dsimp only [Reg64s.get64]; rw [norm_off72, h72]; exact limbs6_p3 hhi) ?_
  intro s3 c3 st3 hst3 hs3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (get_step hk (by rw [hlen]; omega) rfl) (val := hi.l4)
    (by dsimp only [Reg64s.get64]; rw [norm_off80, h80]; exact limbs6_p4 hhi) ?_
  intro s4 c4 st4 hst4 hs4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (get_step hk (by rw [hlen]; omega) rfl) (val := hi.l5)
    (by dsimp only [Reg64s.get64]; rw [norm_off88, h88]; exact limbs6_p5 hhi) ?_
  intro s5 c5 st5 hst5 hs5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_r_zero_of_zero (get_step hk (by rw [hlen]; omega) rfl)
    (by dsimp only [Reg64s.get64]; exact hr12) ?_
  intro st6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  let sum : Limbs6 := ⟨s0, s1, s2, s3, s4, s5⟩
  have hadd : (sum.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (acc.toNat : ℤ) + (hi.toNat : ℤ) := by
    apply add6_telescope
    · simpa only [Reg64s.get64, ha0] using hs0
    · simpa only [Reg64s.get64, ha1, hst0] using hs1
    · simpa only [Reg64s.get64, ha2, hst1] using hs2
    · simpa only [Reg64s.get64, ha3, hst2] using hs3
    · simpa only [Reg64s.get64, ha4, hst3] using hs4
    · simpa only [Reg64s.get64, ha5, hst4] using hs5
  have hu6_eq : 2 ^ 384 * ((BitVec.ofNat 64 st5.cf.toNat).toNat : ℤ) =
      if c5 then (2 ^ 384 : ℤ) else 0 := by
    rw [hst5]; cases c5 <;> simp
  exact hcont sum (BitVec.ofNat 64 st5.cf.toNat) st6 (by rw [hu6_eq]; exact hadd)

def ordReduceProg : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r14 .W64))))),
  .instr (.regular .W64 .W64 (.sub (.reg (.low .r14 .W64))
    (.regOrMem (.mem ⟨some .rip, none, .sub (.add (.label ".Lord") (.int64 0)) .after_current_instruction⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r15 .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .r15 .W64))
    (.regOrMem (.mem ⟨some .rip, none, .sub (.add (.label ".Lord") (.int64 8)) .after_current_instruction⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r8 .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .r8 .W64))
    (.regOrMem (.mem ⟨some .rip, none, .sub (.add (.label ".Lord") (.int64 16)) .after_current_instruction⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .r9 .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .r9 .W64)) (.imm (.int64 (-1))))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r10 .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .r10 .W64)) (.imm (.int64 (-1))))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .r11 .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .r11 .W64)) (.imm (.int64 (-1))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low .r12 .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.cmovcc .c (.low .r14 .W64) (.reg (.low .rax .W64)))),
  .instr (.regular .W64 .W64 (.cmovcc .c (.low .r15 .W64) (.reg (.low .rcx .W64)))),
  .instr (.regular .W64 .W64 (.cmovcc .c (.low .r8  .W64) (.reg (.low .rdx .W64)))),
  .instr (.regular .W64 .W64 (.cmovcc .c (.low .r9  .W64) (.reg (.low .rbx .W64)))),
  .instr (.regular .W64 .W64 (.cmovcc .c (.low .r10 .W64) (.reg (.low .rsi .W64)))),
  .instr (.regular .W64 .W64 (.cmovcc .c (.low .r11 .W64) (.reg (.low .r13 .W64))))
]

theorem step_ord_reduce {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : ordReduceProg.IsInfixAt prog k)
    {s : MachineData} {u : Limbs6} {u6 : BitVec 64} {lord : Int64} {R_ord : DataMem → Prop}
    {post : @Post MachineState}
    (hlord : prog.toExecutable.labels.label? ".Lord" = some lord)
    (hreg : RegLimbs s.regs = u)
    (hr12 : s.regs.r12.toBitVec = u6)
    (hlt : u.toNat + 2 ^ 384 * u6.toNat < 2 * n)
    (hord : s.dmem =⋆ LordAt lord.toBitVec ⋆ R_ord)
    (hcont : ∀ (res : Limbs6) (borrow : Bool) (regs' : Reg64s) (st' : StatusFlags),
      res.CanonicalOrd →
      (res.toNat : ℤ) = (u.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) -
        (if borrow then 0 else (n : ℤ)) →
      RegLimbs regs' = res →
      regs'.rdi = s.regs.rdi →
      regs'.rbp = s.regs.rbp →
      regs'.rsp = s.regs.rsp →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 19)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hu0 : s.regs.r14.toBitVec = u.l0 := by rw [← hreg]; rfl
  have hu1 : s.regs.r15.toBitVec = u.l1 := by rw [← hreg]; rfl
  have hu2 : s.regs.r8.toBitVec  = u.l2 := by rw [← hreg]; rfl
  have hu3 : s.regs.r9.toBitVec  = u.l3 := by rw [← hreg]; rfl
  have hu4 : s.regs.r10.toBitVec = u.l4 := by rw [← hreg]; rfl
  have hu5 : s.regs.r11.toBitVec = u.l5 := by rw [← hreg]; rfl
  have hlen : ordReduceProg.length = 19 := rfl
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sub_r_rip (get_step hk (by rw [hlen]; omega) rfl) hlord
    (by rw [norm_off0]; exact limbs6_p0 hord) ?_
  intro d0 b0 st0 hst0 hd0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_r_rip (get_step hk (by rw [hlen]; omega) rfl) hlord
    (by rw [norm_off8]; exact limbs6_p1 hord) ?_
  intro d1 b1 st1 hst1 hd1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_r_rip (get_step hk (by rw [hlen]; omega) rfl) hlord
    (by rw [norm_off16]; exact limbs6_p2 hord) ?_
  intro d2 b2 st2 hst2 hd2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro d3 b3 st3 hst3 hd3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro d4 b4 st4 hst4 hd4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro d5 b5 st5 hst5 hd5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro d6 b6 st6 hst6 hd6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  let d : Limbs6 := ⟨d0, d1, d2, d3, d4, d5⟩
  simp only [Reg64s.get64, hu0] at hd0
  simp only [Reg64s.get64, hu1, hst0] at hd1
  simp only [Reg64s.get64, hu2, hst1] at hd2
  simp only [Reg64s.get64, hu3, hst2, neg_int64_toBitVec] at hd3
  simp only [Reg64s.get64, hu4, hst3, neg_int64_toBitVec] at hd4
  simp only [Reg64s.get64, hu5, hst4, neg_int64_toBitVec] at hd5
  simp only [Reg64s.get64, hr12, hst5, zero_int64_toBitVec, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.cast_zero, sub_zero] at hd6
  rw [ite_pow64 b0] at hd0; rw [ite_pow64 b1] at hd1
  rw [ite_pow64 b2] at hd2; rw [ite_pow64 b3] at hd3
  rw [ite_pow64 b4] at hd4; rw [ite_pow64 b5] at hd5
  rw [ite_pow64 b6] at hd6
  have hsub7 : (d.toNat : ℤ) + 2 ^ 384 * (d6.toNat : ℤ) - (if b6 then (2 ^ 448 : ℤ) else 0) =
      (u.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) - (n : ℤ) := by
    rw [ite_pow448_ord b6]
    dsimp only [Limbs6.toNat, d]; push_cast
    rw [← Lord_limbs_int]
    linear_combination
      hd0 + 2 ^ 64 * hd1 + 2 ^ 128 * hd2 + 2 ^ 192 * hd3 +
      2 ^ 256 * hd4 + 2 ^ 320 * hd5 + 2 ^ 384 * hd6
  have ⟨hcan, hnat⟩ := ord_cond_sub_n hlt hsub7
  refine hcont (if b6 then u else d) b6 _ st6 hcan hnat ?_ rfl rfl rfl
  dsimp only [RegLimbs, d]
  simp only [hu0, hu1, hu2, hu3, hu4, hu5, hst6]
  cases b6 <;> rfl

def store6RdiProg : Program := [
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 0⟩)  (.regOrMem (.reg (.low .r14 .W64))))),
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 8⟩)  (.regOrMem (.reg (.low .r15 .W64))))),
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 16⟩) (.regOrMem (.reg (.low .r8  .W64))))),
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 24⟩) (.regOrMem (.reg (.low .r9  .W64))))),
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 32⟩) (.regOrMem (.reg (.low .r10 .W64))))),
  .instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 40⟩) (.regOrMem (.reg (.low .r11 .W64)))))
]

theorem step_store6_rdi {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : store6RdiProg.IsInfixAt prog k)
    {s : MachineData} {old : Limbs6} {F : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ F)
    (hcont : ∀ (m' : DataMem),
      (m' =⋆ Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ F) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hlen : store6RdiProg.length = 6 := rfl
  rw [show k = k + 0 from rfl]
  exact store6_rdi
    (get_step hk (by rw [hlen]; omega) rfl)
    (get_step hk (by rw [hlen]; omega) rfl)
    (get_step hk (by rw [hlen]; omega) rfl)
    (get_step hk (by rw [hlen]; omega) rfl)
    (get_step hk (by rw [hlen]; omega) rfl)
    (get_step hk (by rw [hlen]; omega) rfl)
    hmem hcont

def restore6RspAndRetProg (epilogueLabel : Label) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 0⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 16⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 24⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 32⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 40⟩)))),
  .instr (.regular .W64 .W64 (.lea (.low .rsp .W64) ⟨some (.reg .rsp), none, .int64 48⟩)),
  .label epilogueLabel,
  .instr (.regular .W64 .W64 .ret)
]

theorem step_restore6_rsp_and_ret {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label}
    (hk : (restore6RspAndRetProg lbl).IsInfixAt prog k)
    {s t0 : MachineData} {ra : Int64} {R : DataMem → Prop}
    (hrsp : s.regs.rsp.toBitVec = t0.regs.rsp.toBitVec - 48#64)
    (hdf : s.df = false)
    (hmem : s.dmem =⋆ RetCell ra t0.regs.rsp.toBitVec ⋆
      Saved6At t0.regs.rsp.toBitVec
        t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
        t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆ R) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t0 st.data ∧
        st.data.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆
          Owned 48 (t0.regs.rsp.toBitVec - 48#64) ⋆ R)
      ⟨s, prog.toExecutable.addrOf k⟩ := by
  let sp := t0.regs.rsp.toBitVec
  have h0  : sp - 48#64 + (0  : Int64).toBitVec = sp - 48#64 := by rw [norm_off0]
  have h8  : sp - 48#64 + (8  : Int64).toBitVec = sp - 40#64 := by rw [norm_off8, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have h16 : sp - 48#64 + (16 : Int64).toBitVec = sp - 32#64 := by rw [norm_off16, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have h24 : sp - 48#64 + (24 : Int64).toBitVec = sp - 24#64 := by rw [norm_off24, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have h32 : sp - 48#64 + (32 : Int64).toBitVec = sp - 16#64 := by rw [norm_off32, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have h40 : sp - 48#64 + (40 : Int64).toBitVec = sp - 8#64  := by rw [norm_off40, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have h48 : sp - 48#64 + (48 : Int64).toBitVec = sp         := by rw [norm_off48, BitVec.sub_add_cancel]
  have hlen : (restore6RspAndRetProg lbl).length = 9 := rfl
  have hf : s.dmem =⋆ RetCell ra sp ⋆
      (Word64At (sp - 48#64) t0.regs.r15.toBitVec ⋆
       Word64At (sp - 40#64) t0.regs.r14.toBitVec ⋆
       Word64At (sp - 32#64) t0.regs.r13.toBitVec ⋆
       Word64At (sp - 24#64) t0.regs.r12.toBitVec ⋆
       Word64At (sp - 16#64) t0.regs.rbx.toBitVec ⋆
       Word64At (sp - 8#64)  t0.regs.rbp.toBitVec) ⋆ R := hmem
  rw [show k = k + 0 from rfl]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := t0.regs.r15.toBitVec)
    (R := RetCell ra sp ⋆ Word64At (sp - 40#64) t0.regs.r14.toBitVec ⋆
          Word64At (sp - 32#64) t0.regs.r13.toBitVec ⋆ Word64At (sp - 24#64) t0.regs.r12.toBitVec ⋆
          Word64At (sp - 16#64) t0.regs.rbx.toBitVec ⋆ Word64At (sp - 8#64) t0.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hrsp, h0]; exact sep_mp (by sep_ac) hf) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := t0.regs.r14.toBitVec)
    (R := RetCell ra sp ⋆ Word64At (sp - 48#64) t0.regs.r15.toBitVec ⋆
          Word64At (sp - 32#64) t0.regs.r13.toBitVec ⋆ Word64At (sp - 24#64) t0.regs.r12.toBitVec ⋆
          Word64At (sp - 16#64) t0.regs.rbx.toBitVec ⋆ Word64At (sp - 8#64) t0.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hrsp, h8]; exact sep_mp (by sep_ac) hf) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := t0.regs.r13.toBitVec)
    (R := RetCell ra sp ⋆ Word64At (sp - 48#64) t0.regs.r15.toBitVec ⋆
          Word64At (sp - 40#64) t0.regs.r14.toBitVec ⋆ Word64At (sp - 24#64) t0.regs.r12.toBitVec ⋆
          Word64At (sp - 16#64) t0.regs.rbx.toBitVec ⋆ Word64At (sp - 8#64) t0.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hrsp, h16]; exact sep_mp (by sep_ac) hf) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := t0.regs.r12.toBitVec)
    (R := RetCell ra sp ⋆ Word64At (sp - 48#64) t0.regs.r15.toBitVec ⋆
          Word64At (sp - 40#64) t0.regs.r14.toBitVec ⋆ Word64At (sp - 32#64) t0.regs.r13.toBitVec ⋆
          Word64At (sp - 16#64) t0.regs.rbx.toBitVec ⋆ Word64At (sp - 8#64) t0.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hrsp, h24]; exact sep_mp (by sep_ac) hf) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := t0.regs.rbx.toBitVec)
    (R := RetCell ra sp ⋆ Word64At (sp - 48#64) t0.regs.r15.toBitVec ⋆
          Word64At (sp - 40#64) t0.regs.r14.toBitVec ⋆ Word64At (sp - 32#64) t0.regs.r13.toBitVec ⋆
          Word64At (sp - 24#64) t0.regs.r12.toBitVec ⋆ Word64At (sp - 8#64) t0.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hrsp, h32]; exact sep_mp (by sep_ac) hf) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by rw [hlen]; omega) rfl) (val := t0.regs.rbp.toBitVec)
    (R := RetCell ra sp ⋆ Word64At (sp - 48#64) t0.regs.r15.toBitVec ⋆
          Word64At (sp - 40#64) t0.regs.r14.toBitVec ⋆ Word64At (sp - 32#64) t0.regs.r13.toBitVec ⋆
          Word64At (sp - 24#64) t0.regs.r12.toBitVec ⋆ Word64At (sp - 16#64) t0.regs.rbx.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hrsp, h40]; exact sep_mp (by sep_ac) hf) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_lea_disp (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_label (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_ret (get_step hk (by rw [hlen]; omega) rfl) (ra := ra)
    (R := Saved6At sp t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
            t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hrsp, h48]; exact sep_mp (by dsimp only [RetCell, Word64At, sp]; sep_ac) hmem) ?_
  refine ⟨rfl, ?_, hdf, ?_, ?_⟩
  · simp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hrsp]
    exact congrArg (· + 8#64) h48
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Reg64s.set64, UInt64.ofBitVec_toBitVec]
  · have hret := retcell_to_owned (ra := ra) (a := sp)
      (R := Saved6At sp t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
              t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆ R)
      (sep_mp (by dsimp only [sp]; sep_ac) hmem)
    have h48' := saved6_to_owned48 (sp := sp)
      (a := t0.regs.rbp.toBitVec) (b := t0.regs.rbx.toBitVec) (c := t0.regs.r12.toBitVec)
      (d := t0.regs.r13.toBitVec) (e := t0.regs.r14.toBitVec) (f := t0.regs.r15.toBitVec)
      (R := Owned 8 sp ⋆ R) (sep_mp (by sep_ac) hret)
    exact sep_mp (by dsimp only [sp]; sep_ac) h48'

end P384.OrdEpilogue
