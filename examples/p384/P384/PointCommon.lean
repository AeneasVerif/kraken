import Kraken.SeparationTactics
import P384.AsmE
import P384.AvxRules
import P384.EccAlgebra
import P384.FieldAddSub
import P384.FieldMulMontADX
import P384.FieldMulMontNohw
import P384.FieldSqrMontADX
import P384.FieldSqrMontNohw
import P384.MontSysV
import P384.MontEpilogue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.AvxRules

namespace P384.PointCommon

theorem step_sub_ri {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sub (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst - imm.toBitVec), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  rw [get_low64, set_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  exact hk _

theorem step_add_ri {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.add (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst + imm.toBitVec), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  rw [get_low64, set_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  rw [BitVec.add_comm]
  exact hk _

theorem step_mov_rm_add {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst base : Reg64} {c1 c2 : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c1) (.int64 c2)⟩))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + (c1 + c2).toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with regs := s.regs.set64 dst val }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    simpa only [MachineData.set, MachineData.setReg, set_low64, Effects.All] using hk)

theorem step_add_r_rip {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : Reg64} {lbl : Label} {laddr off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.add (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some .rip, none,
          .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩))))))
    (hlbl : L.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (val.toNat : ℤ) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, rip_addr_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, StatusFlags.from_result]
    rw [Effects.All, get_low64, set_low64]
    have h := add64_cf_eq val (s.regs.get64 dst)
    rw [Int.add_comm (val.toNat : ℤ) ((s.regs.get64 dst).toNat : ℤ)] at h
    exact hk _ _ _ rfl h)

theorem step_adc_r_rip {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : Reg64} {lbl : Label} {laddr off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some .rip, none,
          .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩))))))
    (hlbl : L.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (val.toNat : ℤ) + (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, rip_addr_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, StatusFlags.from_result]
    rw [Effects.All, get_low64, set_low64]
    have h := adc64_cf_eq val (s.regs.get64 dst) s.status.cf
    rw [Int.add_comm (val.toNat : ℤ) ((s.regs.get64 dst).toNat : ℤ)] at h
    exact hk _ _ _ rfl h)

theorem step_adc_ri {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (imm.toBitVec.toNat : ℤ) +
          (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, set_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  have h := adc64_cf_eq imm.toBitVec (s.regs.get64 dst) s.status.cf
  rw [Int.add_comm (imm.toBitVec.toNat : ℤ) ((s.regs.get64 dst).toNat : ℤ)] at h
  exact hk _ _ _ rfl h

theorem step_test_ri {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.test (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      st.zf = ((s.regs.get64 dst &&& imm.toBitVec) == 0#64) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, StatusFlags.from_result, Effects.All]
  intro _af
  rw [get_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  exact hk _ rfl

theorem step_test_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.test (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      st.zf = ((s.regs.get64 dst &&& s.regs.get64 src) == 0#64) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    StatusFlags.from_result, Effects.All]
  intro _af
  rw [get_low64, get_low64]
  exact hk _ rfl

theorem step_cmovz_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.cmovcc .z (.low dst .W64) (.reg (.low src .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with regs := s.regs.set64 dst (if s.status.zf then s.regs.get64 src else s.regs.get64 dst) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, CondCode.interp,
    MachineData.setReg]
  rw [Effects.All, get_low64, get_low64, set_low64]
  exact hk

theorem step_or_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.or (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      st.zf = ((s.regs.get64 dst ||| s.regs.get64 src) == 0#64) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst ||| s.regs.get64 src), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  intro _af
  rw [get_low64, get_low64, set_low64]
  exact hk _ rfl

private theorem shrd1_toNat_eq (a b : BitVec 64) :
    let v : BitVec 64 := (((b.append a) >>> (1 : Nat)).take 64).setWidth 64
    2 * v.toNat + a.toNat % 2 = a.toNat + 2 ^ 64 * (b.toNat % 2) := by
  dsimp only
  have hv_nat : ((((b.append a) >>> (1 : Nat)).take 64).setWidth 64).toNat =
      a.toNat / 2 + 2 ^ 63 * (b.toNat % 2) := by
    have hshift : (b.append a).toNat = b.toNat * 2 ^ 64 + a.toNat := by
      change (b ++ a).toNat = _
      rw [BitVec.toNat_append]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [Nat.mul_comm b.toNat (2 ^ 64), Nat.testBit_two_pow_mul_add _ a.isLt]
      by_cases hi : i < 64
      · have h1 : ¬64 ≤ i := by omega
        simp [hi, h1]
      · have h1 : 64 ≤ i := by omega
        have ha0 : a.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) h1))
        simp [hi, h1, ha0]
    have hdiv : ((b.append a) >>> (1 : Nat)).toNat = b.toNat * 2 ^ 63 + a.toNat / 2 := by
      rw [show ((b.append a) >>> (1 : Nat)).toNat = (b.append a).toNat / 2 ^ 1 from
            BitVec.toNat_ushiftRight (b.append a) 1,
          hshift, show (2 : Nat) ^ 1 = 2 from rfl,
          show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from by norm_num, ← Nat.mul_assoc]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
    have htake : ((((b.append a) >>> (1 : Nat)).take 64).setWidth 64).toNat =
        ((b.append a) >>> (1 : Nat)).toNat % 2 ^ 64 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < 64
      · change ((((b.append a) >>> (1 : Nat)).take 64).setWidth 64).getLsbD i = _
        simp only [BitVec.take, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi,
          decide_true, Bool.true_and, Nat.zero_add]
        rfl
      · have hge : 64 ≤ i := by omega
        simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
          (Nat.pow_le_pow_right (by decide) hge))]
    rw [htake, hdiv]
    have hbdm := Nat.div_add_mod b.toNat 2
    have hlt : a.toNat / 2 + 2 ^ 63 * (b.toNat % 2) < 2 ^ 64 := by
      have ha := a.isLt; have hb := Nat.mod_lt b.toNat (by decide : 0 < 2); omega
    have hrew : b.toNat * 2 ^ 63 + a.toNat / 2 =
        (a.toNat / 2 + 2 ^ 63 * (b.toNat % 2)) + 2 ^ 64 * (b.toNat / 2) := by
      have h1 : b.toNat = 2 * (b.toNat / 2) + b.toNat % 2 := hbdm.symm
      conv_lhs => rw [h1]
      ring
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hv_nat]
  have hadm := Nat.div_add_mod a.toNat 2
  omega

theorem step_shrd_1 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.shrd (.reg (.low dst .W64)) (.low src .W64) (.imm8 (.int64 1))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (st : StatusFlags),
      2 * v.toNat + (s.regs.get64 dst).toNat % 2 =
        (s.regs.get64 dst).toNat + 2 ^ 64 * ((s.regs.get64 src).toNat % 2) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, Width.bits,
    MachineData.set, MachineData.setReg, Effects.All]
  have hcnt : ((1 : Int64).toBitVec.take 8).toNat &&& 0x3f = 1 := by decide
  simp only [hcnt, beq_iff_eq, ↓reduceIte, Nat.reduceGT, Nat.reduceSub]
  intro _af
  rw [get_low64, get_low64, set_low64]
  exact hk _ _ (shrd1_toNat_eq _ _)

theorem step_jz_taken {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {lbl : Label} {tgt : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.jcc .z lbl))))
    (hlbl : L.label? lbl = some tgt)
    {s : MachineData} {post : @Post MachineState}
    (hzf : s.status.zf = true)
    (hk : Eventually (step1 prog.toExecutable L) post ⟨s, tgt⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, CondCode.interp, hzf, ↓reduceIte,
    Effects.All, Kraken.Labels.label!_of_label? hlbl]
  exact hk

theorem step_jz_fallthrough {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {lbl : Label}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.jcc .z lbl))))
    {s : MachineData} {post : @Post MachineState}
    (hzf : s.status.zf = false)
    (hk : Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, CondCode.interp, hzf,
    Bool.false_eq_true, ↓reduceIte]
  rw [Effects.All]
  exact hk

theorem step_byte_0x3e {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hd : prog[k]? = some (.word 1 (.int64 0x3e)))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  change (require_exec_access _ (fun _ => .done ⟨s, prog.toExecutable.addrOf (k + 1)⟩)).All _
  exact hk

theorem step_load6_add_r {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {base : Reg64} {c : Int64}
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 0)⟩))))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 8)⟩))))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8  .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 16)⟩))))))
    (h3 : prog[k + 3]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9  .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 24)⟩))))))
    (h4 : prog[k + 4]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 32)⟩))))))
    (h5 : prog[k + 5]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 40)⟩))))))
    (hne : base ≠ .r14 ∧ base ≠ .r15 ∧ base ≠ .r8 ∧ base ≠ .r9 ∧ base ≠ .r10 ∧ base ≠ .r11)
    {s : MachineData} {x : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Limbs6At (s.regs.get64 base + c.toBitVec) x ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with regs := (((((s.regs.set64 .r14 x.l0).set64 .r15 x.l1).set64 .r8 x.l2).set64
          .r9 x.l3).set64 .r10 x.l4).set64 .r11 x.l5 },
       prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a := s.regs.get64 base + c.toBitVec
  have hadd (d : Int64) (dv : BitVec 64) (hd : d.toBitVec = dv) :
      s.regs.get64 base + (c + d).toBitVec = a + dv := by
    simp only [a, Int64.toBitVec_add, BitVec.add_assoc, hd]
  rcases hne with ⟨n0, n1, n2, n3, n4, _⟩
  refine step_mov_rm_add h0 (val := x.l0)
    (by rw [hadd 0 0#64 rfl, BitVec.add_zero]; exact limbs6_p0 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h1 (val := x.l1)
    (by dsimp only; rw [get64_set64_ne _ n0.symm, hadd 8 8#64 rfl]; exact limbs6_p1 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h2 (val := x.l2)
    (by dsimp only; rw [get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 16 16#64 rfl]; exact limbs6_p2 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h3 (val := x.l3)
    (by dsimp only; rw [get64_set64_ne _ n2.symm, get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm,
          hadd 24 24#64 rfl]; exact limbs6_p3 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h4 (val := x.l4)
    (by dsimp only; rw [get64_set64_ne _ n3.symm, get64_set64_ne _ n2.symm, get64_set64_ne _ n1.symm,
          get64_set64_ne _ n0.symm, hadd 32 32#64 rfl]; exact limbs6_p4 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h5 (val := x.l5)
    (by dsimp only; rw [get64_set64_ne _ n4.symm, get64_set64_ne _ n3.symm, get64_set64_ne _ n2.symm,
          get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 40 40#64 rfl]; exact limbs6_p5 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  exact hk

theorem step_load6_add_l {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {base : Reg64} {c : Int64}
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 0) (.int64 c)⟩))))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 8) (.int64 c)⟩))))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8  .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 16) (.int64 c)⟩))))))
    (h3 : prog[k + 3]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9  .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 24) (.int64 c)⟩))))))
    (h4 : prog[k + 4]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 32) (.int64 c)⟩))))))
    (h5 : prog[k + 5]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 40) (.int64 c)⟩))))))
    (hne : base ≠ .r14 ∧ base ≠ .r15 ∧ base ≠ .r8 ∧ base ≠ .r9 ∧ base ≠ .r10 ∧ base ≠ .r11)
    {s : MachineData} {x : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Limbs6At (s.regs.get64 base + c.toBitVec) x ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with regs := (((((s.regs.set64 .r14 x.l0).set64 .r15 x.l1).set64 .r8 x.l2).set64
          .r9 x.l3).set64 .r10 x.l4).set64 .r11 x.l5 },
       prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a := s.regs.get64 base + c.toBitVec
  have hadd (d : Int64) (dv : BitVec 64) (hd : d.toBitVec = dv) :
      s.regs.get64 base + (d + c).toBitVec = a + dv := by
    simp only [a, Int64.toBitVec_add, BitVec.add_assoc, hd, BitVec.add_comm dv c.toBitVec]
  rcases hne with ⟨n0, n1, n2, n3, n4, _⟩
  refine step_mov_rm_add h0 (val := x.l0)
    (by rw [hadd 0 0#64 rfl, BitVec.add_zero]; exact limbs6_p0 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h1 (val := x.l1)
    (by dsimp only; rw [get64_set64_ne _ n0.symm, hadd 8 8#64 rfl]; exact limbs6_p1 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h2 (val := x.l2)
    (by dsimp only; rw [get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 16 16#64 rfl]; exact limbs6_p2 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h3 (val := x.l3)
    (by dsimp only; rw [get64_set64_ne _ n2.symm, get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm,
          hadd 24 24#64 rfl]; exact limbs6_p3 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h4 (val := x.l4)
    (by dsimp only; rw [get64_set64_ne _ n3.symm, get64_set64_ne _ n2.symm, get64_set64_ne _ n1.symm,
          get64_set64_ne _ n0.symm, hadd 32 32#64 rfl]; exact limbs6_p4 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h5 (val := x.l5)
    (by dsimp only; rw [get64_set64_ne _ n4.symm, get64_set64_ne _ n3.symm, get64_set64_ne _ n2.symm,
          get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 40 40#64 rfl]; exact limbs6_p5 hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  exact hk

theorem regLimbs_set6 (regs : Reg64s) (x : Limbs6) :
    RegLimbs ((((((regs.set64 .r14 x.l0).set64 .r15 x.l1).set64 .r8 x.l2).set64
      .r9 x.l3).set64 .r10 x.l4).set64 .r11 x.l5) = x := by
  cases x; rfl

theorem step_sse_is_zero_mask {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {r : RegMm} (hr : r = .mm4 ∨ r = .mm5)
    (h0 : prog[k + 0]? = some (.instr (.avx .W64 .W128 (.pshufd (.avx (.xmm .mm3)) (.avx (.xmm r)) (.int64 0xb1)))))
    (h1 : prog[k + 1]? = some (.instr (.avx .W64 .W128 (.por (.avx (.xmm r)) (.avx (.xmm .mm3))))))
    (h2 : prog[k + 2]? = some (.instr (.avx .W64 .W128 (.pshufd (.avx (.xmm .mm3)) (.avx (.xmm r)) (.int64 0x1e)))))
    (h3 : prog[k + 3]? = some (.instr (.avx .W64 .W128 (.por (.avx (.xmm r)) (.avx (.xmm .mm3))))))
    (h4 : prog[k + 4]? = some (.instr (.avx .W64 .W128 (.pxor (.avx (.xmm .mm3)) (.avx (.xmm .mm3))))))
    (h5 : prog[k + 5]? = some (.instr (.avx .W64 .W128 (.pcmpeqd (.avx (.xmm r)) (.avx (.xmm .mm3))))))
    (h6 : prog[k + 6]? = some (.instr (.avx .W64 .W128 (.pshufd (.avx (.xmm r)) (.avx (.xmm r)) (.int64 0)))))
    {s : MachineData} {v : BitVec 128} {post : @Post MachineState}
    (hv : s.zmms.get (.xmm r) = v)
    (hk : ∀ z' : RegZmms,
      z'.get (.xmm r) = (if v == 0#128 then BitVec.allOnes 128 else 0#128) →
      (∀ r' : RegMm, r' ≠ r → r' ≠ .mm3 → z'.get (.xmm r') = s.zmms.get (.xmm r')) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 7)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  have hr3 : r ≠ .mm3 := by rcases hr with rfl | rfl <;> decide
  refine step_pshufd_ri h0 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z1 := (s.zmms.setLegacy (.xmm .mm3) _).setLegacy (.xmm r) _
  have hz1_r : z1.get (.xmm r) = v ||| BitVec.shuffleDwords v ((0xb1 : Int64).toBitVec.take 8) := by
    dsimp only [z1]
    rw [get_xmm_setLegacy_self, get_xmm_setLegacy_ne _ hr3.symm, get_xmm_setLegacy_self, hv]
  have hz1_o : ∀ r' : RegMm, r' ≠ r → r' ≠ .mm3 → z1.get (.xmm r') = s.zmms.get (.xmm r') := by
    intro r' h1' h2'; dsimp only [z1]
    rw [get_xmm_setLegacy_ne _ h1'.symm, get_xmm_setLegacy_ne _ h2'.symm]
  clear_value z1
  refine step_pshufd_ri h2 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h3 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z2 := (z1.setLegacy (.xmm .mm3) _).setLegacy (.xmm r) _
  let v1 := v ||| BitVec.shuffleDwords v ((0xb1 : Int64).toBitVec.take 8)
  have hz2_r : z2.get (.xmm r) = v1 ||| BitVec.shuffleDwords v1 ((0x1e : Int64).toBitVec.take 8) := by
    dsimp only [z2, v1]
    rw [get_xmm_setLegacy_self, get_xmm_setLegacy_ne _ hr3.symm, get_xmm_setLegacy_self, hz1_r]
  have hz2_o : ∀ r' : RegMm, r' ≠ r → r' ≠ .mm3 → z2.get (.xmm r') = s.zmms.get (.xmm r') := by
    intro r' h1' h2'; dsimp only [z2]
    rw [get_xmm_setLegacy_ne _ h1'.symm, get_xmm_setLegacy_ne _ h2'.symm, hz1_o r' h1' h2']
  clear_value z2
  refine step_pxor_self h4 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pcmpeqd_rr h5 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pshufd_ri h6 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk _ ?_ ?_
  · rw [get_xmm_setLegacy_self, get_xmm_setLegacy_self, get_xmm_setLegacy_ne _ hr3.symm,
        get_xmm_setLegacy_self, hz2_r]
    exact sse_is_zero_mask_eq v
  · intro r' h1' h2'
    rw [get_xmm_setLegacy_ne _ h1'.symm, get_xmm_setLegacy_ne _ h1'.symm,
        get_xmm_setLegacy_ne _ h2'.symm, hz2_o r' h1' h2']

local macro "xmm_rw" : tactic =>
  `(tactic| repeat (first | rw [get_xmm_setLegacy_self] | rw [get_xmm_setLegacy_ne _ (by decide)]))

theorem step_ct_select128_mem {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {d3 d2 d1 dout off : Int64}
    (h0  : prog[k + 0]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm5))))))
    (h1  : prog[k + 1]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm5))))))
    (h2  : prog[k + 2]?  = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d3) (.int64 off)⟩)))))
    (h3  : prog[k + 3]?  = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d2) (.int64 off)⟩)))))
    (h4  : prog[k + 4]?  = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h5  : prog[k + 5]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm4))))))
    (h6  : prog[k + 6]?  = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))))
    (h7  : prog[k + 7]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm4))))))
    (h8  : prog[k + 8]?  = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d1) (.int64 off)⟩)))))
    (h9  : prog[k + 9]?  = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h10 : prog[k + 10]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .add (.int64 dout) (.int64 off)⟩) (.avx (.xmm .mm1))))))
    {s : MachineData} {c1 c2 : Bool} {v3 v2 v1 old : BitVec 128}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hm5 : s.zmms.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128)
    (hm4 : s.zmms.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128)
    (ha3 : (s.regs.rsp.toBitVec + (d3 + off).toBitVec).toNat % 16 = 0)
    (ha2 : (s.regs.rsp.toBitVec + (d2 + off).toBitVec).toNat % 16 = 0)
    (ha1 : (s.regs.rsp.toBitVec + (d1 + off).toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      Word128At (s.regs.rsp.toBitVec + (d3 + off).toBitVec) v3 ⋆
      Word128At (s.regs.rsp.toBitVec + (d2 + off).toBitVec) v2 ⋆
      Word128At (s.regs.rsp.toBitVec + (d1 + off).toBitVec) v1 ⋆
      Word128At (s.regs.rdi.toBitVec + (dout + off).toBitVec) old ⋆ R)
    (hk : ∀ (z' : RegZmms) (m' : DataMem),
      z'.get (.xmm .mm5) = (if c1 then BitVec.allOnes 128 else 0#128) →
      z'.get (.xmm .mm4) = (if c2 then BitVec.allOnes 128 else 0#128) →
      (m' =⋆
        Word128At (s.regs.rsp.toBitVec + (d3 + off).toBitVec) v3 ⋆
        Word128At (s.regs.rsp.toBitVec + (d2 + off).toBitVec) v2 ⋆
        Word128At (s.regs.rsp.toBitVec + (d1 + off).toBitVec) v1 ⋆
        Word128At (s.regs.rdi.toBitVec + (dout + off).toBitVec)
          (if c2 then v1 else if c1 then v2 else v3) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with zmms := z', dmem := m' }, prog.toExecutable.addrOf (k + 11)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a3 := s.regs.rsp.toBitVec + (d3 + off).toBitVec
  let a2 := s.regs.rsp.toBitVec + (d2 + off).toBitVec
  let a1 := s.regs.rsp.toBitVec + (d1 + off).toBitVec
  let ao := s.regs.rdi.toBitVec + (dout + off).toBitVec
  refine step_movdqa_rr h0 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_rr h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pandn_rm_add h2 (val := v3) (R := Word128At a2 v2 ⋆ Word128At a1 v1 ⋆ Word128At ao old ⋆ R)
    ha3 (by dsimp only [Reg64s.get64, a2, a1, ao]; ecancel using hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pand_rm_add h3 (val := v2) (R := Word128At a3 v3 ⋆ Word128At a1 v1 ⋆ Word128At ao old ⋆ R)
    ha2 (by dsimp only [Reg64s.get64, a3, a1, ao]; ecancel using hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h4 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z1 := ((((s.zmms.setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _
  have hz1_1 : z1.get (.xmm .mm1) = (if c1 then v2 else v3) := by
    dsimp only [z1]; xmm_rw; rw [hm5, ct_select128]
  have hz1_4 : z1.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z1]; xmm_rw; exact hm4
  have hz1_5 : z1.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z1]; xmm_rw; exact hm5
  clear_value z1
  refine step_movdqa_rr h5 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pandn_rr h6 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_rr h7 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pand_rm_add h8 (val := v1) (R := Word128At a3 v3 ⋆ Word128At a2 v2 ⋆ Word128At ao old ⋆ R)
    ha1 (by dsimp only [Reg64s.get64, a3, a2, ao]; ecancel using hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h9 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z2 := ((((z1.setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _
  have hz2_1 : z2.get (.xmm .mm1) = (if c2 then v1 else if c1 then v2 else v3) := by
    dsimp only [z2]; xmm_rw; rw [hz1_4, hz1_1, ct_select128]
  have hz2_4 : z2.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z2]; xmm_rw; exact hz1_4
  have hz2_5 : z2.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z2]; xmm_rw; exact hz1_5
  clear_value z2
  refine step_movdqu_mr_add h10 (old := old)
    (R := Word128At a3 v3 ⋆ Word128At a2 v2 ⋆ Word128At a1 v1 ⋆ R)
    (by dsimp only [Reg64s.get64, a3, a2, a1]; ecancel using hmem) fun m' hm' => ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk z2 m' hz2_5 hz2_4 ?_
  dsimp only [Reg64s.get64, a3, a2, a1] at hm'
  rw [hz2_1] at hm'
  ecancel using hm'

theorem step_ct_select128_rip {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {lbl : Label} {laddr d3 d1 dout off : Int64}
    (hlbl : L.label? lbl = some laddr)
    (h0  : prog[k + 0]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm5))))))
    (h1  : prog[k + 1]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm5))))))
    (h2  : prog[k + 2]?  = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d3) (.int64 off)⟩)))))
    (h3  : prog[k + 3]?  = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩)))))
    (h4  : prog[k + 4]?  = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h5  : prog[k + 5]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm4))))))
    (h6  : prog[k + 6]?  = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))))
    (h7  : prog[k + 7]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm4))))))
    (h8  : prog[k + 8]?  = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d1) (.int64 off)⟩)))))
    (h9  : prog[k + 9]?  = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h10 : prog[k + 10]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .add (.int64 dout) (.int64 off)⟩) (.avx (.xmm .mm1))))))
    {s : MachineData} {c1 c2 : Bool} {v3 v2 v1 old : BitVec 128}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hm5 : s.zmms.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128)
    (hm4 : s.zmms.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128)
    (ha3 : (s.regs.rsp.toBitVec + (d3 + off).toBitVec).toNat % 16 = 0)
    (ha2 : (laddr.toBitVec + off.toBitVec).toNat % 16 = 0)
    (ha1 : (s.regs.rsp.toBitVec + (d1 + off).toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      Word128At (s.regs.rsp.toBitVec + (d3 + off).toBitVec) v3 ⋆
      Word128At (laddr.toBitVec + off.toBitVec) v2 ⋆
      Word128At (s.regs.rsp.toBitVec + (d1 + off).toBitVec) v1 ⋆
      Word128At (s.regs.rdi.toBitVec + (dout + off).toBitVec) old ⋆ R)
    (hk : ∀ (z' : RegZmms) (m' : DataMem),
      z'.get (.xmm .mm5) = (if c1 then BitVec.allOnes 128 else 0#128) →
      z'.get (.xmm .mm4) = (if c2 then BitVec.allOnes 128 else 0#128) →
      (m' =⋆
        Word128At (s.regs.rsp.toBitVec + (d3 + off).toBitVec) v3 ⋆
        Word128At (laddr.toBitVec + off.toBitVec) v2 ⋆
        Word128At (s.regs.rsp.toBitVec + (d1 + off).toBitVec) v1 ⋆
        Word128At (s.regs.rdi.toBitVec + (dout + off).toBitVec)
          (if c2 then v1 else if c1 then v2 else v3) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with zmms := z', dmem := m' }, prog.toExecutable.addrOf (k + 11)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a3 := s.regs.rsp.toBitVec + (d3 + off).toBitVec
  let a2 := laddr.toBitVec + off.toBitVec
  let a1 := s.regs.rsp.toBitVec + (d1 + off).toBitVec
  let ao := s.regs.rdi.toBitVec + (dout + off).toBitVec
  refine step_movdqa_rr h0 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_rr h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pandn_rm_add h2 (val := v3) (R := Word128At a2 v2 ⋆ Word128At a1 v1 ⋆ Word128At ao old ⋆ R)
    ha3 (by dsimp only [Reg64s.get64, a2, a1, ao]; ecancel using hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pand_r_rip_off h3 hlbl ha2 (val := v2) (R := Word128At a3 v3 ⋆ Word128At a1 v1 ⋆ Word128At ao old ⋆ R)
    (by dsimp only [Reg64s.get64, a3, a1, ao]; ecancel using hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h4 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z1 := ((((s.zmms.setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _
  have hz1_1 : z1.get (.xmm .mm1) = (if c1 then v2 else v3) := by
    dsimp only [z1]; xmm_rw; rw [hm5, ct_select128]
  have hz1_4 : z1.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z1]; xmm_rw; exact hm4
  have hz1_5 : z1.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z1]; xmm_rw; exact hm5
  clear_value z1
  refine step_movdqa_rr h5 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pandn_rr h6 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_rr h7 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pand_rm_add h8 (val := v1) (R := Word128At a3 v3 ⋆ Word128At a2 v2 ⋆ Word128At ao old ⋆ R)
    ha1 (by dsimp only [Reg64s.get64, a3, a2, ao]; ecancel using hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h9 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z2 := ((((z1.setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _
  have hz2_1 : z2.get (.xmm .mm1) = (if c2 then v1 else if c1 then v2 else v3) := by
    dsimp only [z2]; xmm_rw; rw [hz1_4, hz1_1, ct_select128]
  have hz2_4 : z2.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z2]; xmm_rw; exact hz1_4
  have hz2_5 : z2.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z2]; xmm_rw; exact hz1_5
  clear_value z2
  refine step_movdqu_mr_add h10 (old := old)
    (R := Word128At a3 v3 ⋆ Word128At a2 v2 ⋆ Word128At a1 v1 ⋆ R)
    (by dsimp only [Reg64s.get64, a3, a2, a1]; ecancel using hmem) fun m' hm' => ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk z2 m' hz2_5 hz2_4 ?_
  dsimp only [Reg64s.get64, a3, a2, a1] at hm'
  rw [hz2_1] at hm'
  ecancel using hm'

def inlineMulBy2Prog : Program := Asm.mul_by_2q.tail.take 27

theorem inlineMulBy2_spec {L : Labels} [WellFormedLayout inlineMulBy2Prog]
    (a : Limbs6) (lpoly : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    FragmentSpec inlineMulBy2Prog
      (fun s => a.Canonical ∧ RegLimbs s.regs = a ∧ s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = 2 * a.toFp ∧ res.toFpMont = 2 * a.toFpMont ∧
        RegLimbs s'.regs = res ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨ha, hreg, hmem⟩ => by
    have hs0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
    have hs1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
    have hs2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
    have hs3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
    have hs4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
    have hs5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
    refine step_xor_self rfl ?_; intro _ _
    refine step_add_rr rfl ?_; intro u0 c0 _ hc0 hu0; dsimp only
    refine step_adc_rr rfl ?_; intro u1 c1 _ hc1 hu1; dsimp only
    refine step_adc_rr rfl ?_; intro u2 c2 _ hc2 hu2; dsimp only
    refine step_adc_rr rfl ?_; intro u3 c3 _ hc3 hu3; dsimp only
    refine step_adc_rr rfl ?_; intro u4 c4 _ hc4 hu4; dsimp only
    refine step_adc_rr rfl ?_; intro u5 c5 _ hc5 hu5; dsimp only
    refine step_adc_r_zero_of_zero rfl rfl ?_; intro _; dsimp only
    dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hu0 hu1 hu2 hu3 hu4 hu5
    rw [hs0] at hu0; rw [hs1, hc0] at hu1; rw [hs2, hc1] at hu2
    rw [hs3, hc2] at hu3; rw [hs4, hc3] at hu4; rw [hs5, hc4] at hu5
    let u : Limbs6 := ⟨u0, u1, u2, u3, u4, u5⟩
    have hu_eq : (u.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (a.toNat : ℤ) :=
      add6_telescope hu0 hu1 hu2 hu3 hu4 hu5
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_sub_r_rip rfl hlpoly (val := Limbs6.Lpoly.l0)
      (by rw [norm_off0]; exact limbs6_p0 hmem) ?_
    intro t0 b0 _ hb0 ht0; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_sbb_r_rip rfl hlpoly (val := Limbs6.Lpoly.l1)
      (by rw [norm_off8]; exact limbs6_p1 hmem) ?_
    intro t1 b1 _ hb1 ht1; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_sbb_r_rip rfl hlpoly (val := Limbs6.Lpoly.l2)
      (by rw [norm_off16]; exact limbs6_p2 hmem) ?_
    intro t2 b2 _ hb2 ht2; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_sbb_ri rfl ?_; intro t3 b3 _ hb3 ht3; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_sbb_ri rfl ?_; intro t4 b4 _ hb4 ht4; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_sbb_ri rfl ?_; intro t5 b5 _ hb5 ht5; dsimp only
    refine step_sbb_bit_zero rfl (c1 := c5)
      (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hc5]) ?_
    intro _ stf hcf; dsimp only
    refine step_cmovc_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovc_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovc_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovc_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovc_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovc_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at ht0 ht1 ht2 ht3 ht4 ht5
    rw [hb0] at ht1; rw [hb1] at ht2; rw [hb2] at ht3; rw [hb3] at ht4; rw [hb4] at ht5
    let t : Limbs6 := ⟨t0, t1, t2, t3, t4, t5⟩
    have hpoly_val : Limbs6.Lpoly.toNat = p := Limbs6.Lpoly_toNat
    have ht_eq : (t.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = (u.toNat : ℤ) - (p : ℤ) := by
      rw [← hpoly_val]
      exact sub6_telescope ht0 ht1 ht2 ht3 ht4 ht5
    have hlt : (u.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ) := by
      have : (a.toNat : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr ha; omega
    have h7 := sub7_of_sub6 ht_eq hlt
    rw [hb5] at hcf
    let res : Limbs6 := if (!c5 && b5) then u else t
    have hres_can : res.Canonical := by
      dsimp only [res, Limbs6.Canonical]
      have ht_lt : (t.toNat : ℤ) < 2 ^ 384 := Int.ofNat_lt.mpr t.toNat_lt
      have hp_lt : (p : ℤ) < 2 ^ 384 := Int.ofNat_lt.mpr p_lt_R
      have ht_nn : (0 : ℤ) ≤ t.toNat := Int.natCast_nonneg _
      cases hbr : (!c5 && b5)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ht1 := h7; simp only [hbr, Bool.false_eq_true, ↓reduceIte, sub_zero] at ht1
        exact Int.ofNat_lt.mp (by linarith)
      · simp only [↓reduceIte]
        have ht1 := h7; simp only [hbr, ↓reduceIte] at ht1
        have hc5f : c5 = false := by revert hbr; cases c5 <;> simp
        simp only [hc5f, Bool.false_eq_true, ↓reduceIte, add_zero] at ht1
        exact Int.ofNat_lt.mp (by linarith)
    have hres_fp : res.toFp = 2 * a.toFp := by
      dsimp only [res, Limbs6.toFp]
      cases hbr : (!c5 && b5)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ht1 := h7; simp only [hbr, Bool.false_eq_true, ↓reduceIte, sub_zero] at ht1
        have hsub : (t.toNat : ℤ) - 2 * (a.toNat : ℤ) = (p : ℤ) * (-1) := by linarith [hu_eq, ht1]
        have hcast : (((t.toNat : ℤ) - 2 * (a.toNat : ℤ) : ℤ) : Fp) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ⟨-1, hsub⟩
        push_cast at hcast
        linear_combination hcast
      · simp only [↓reduceIte]
        have hc5f : c5 = false := by revert hbr; cases c5 <;> simp
        have hu2 := hu_eq; simp only [hc5f, Bool.false_eq_true, ↓reduceIte, add_zero] at hu2
        have hsub : (u.toNat : ℤ) = 2 * (a.toNat : ℤ) := by linarith [hu2]
        have hcast : ((u.toNat : ℤ) : Fp) = ((2 * (a.toNat : ℤ) : ℤ) : Fp) :=
          congrArg (fun z : ℤ => (z : Fp)) hsub
        push_cast at hcast
        exact hcast
    have hres_fm : res.toFpMont = 2 * a.toFpMont := by
      rw [Limbs6.toFpMont, Limbs6.toFpMont, hres_fp]; ring
    refine Eventually.done _ ⟨rfl, res, hres_can, hres_fp, hres_fm, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [RegLimbs, Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, res, u, t]
    rw [hcf]; cases (!c5 && b5) <;> rfl

def inlineDivBy2Prog : Program := (AsmE.point_double_nohw.drop 80).take 35

private theorem shrd6_telescope {x0 x1 x2 x3 x4 x5 v0 v1 v2 v3 v4 v5 hi : BitVec 64}
    (h0 : 2 * v0.toNat + x0.toNat % 2 = x0.toNat + 2 ^ 64 * (x1.toNat % 2))
    (h1 : 2 * v1.toNat + x1.toNat % 2 = x1.toNat + 2 ^ 64 * (x2.toNat % 2))
    (h2 : 2 * v2.toNat + x2.toNat % 2 = x2.toNat + 2 ^ 64 * (x3.toNat % 2))
    (h3 : 2 * v3.toNat + x3.toNat % 2 = x3.toNat + 2 ^ 64 * (x4.toNat % 2))
    (h4 : 2 * v4.toNat + x4.toNat % 2 = x4.toNat + 2 ^ 64 * (x5.toNat % 2))
    (h5 : 2 * v5.toNat + x5.toNat % 2 = x5.toNat + 2 ^ 64 * (hi.toNat % 2)) :
    2 * (⟨v0, v1, v2, v3, v4, v5⟩ : Limbs6).toNat + x0.toNat % 2 =
      (⟨x0, x1, x2, x3, x4, x5⟩ : Limbs6).toNat + 2 ^ 384 * (hi.toNat % 2) := by
  unfold Limbs6.toNat; linarith

theorem inlineDivBy2_spec {L : Labels} [WellFormedLayout inlineDivBy2Prog]
    (a old : Limbs6) (lpoly : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    FragmentSpec inlineDivBy2Prog
      (fun s => a.Canonical ∧ RegLimbs s.regs = a ∧
        s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ 2 * res.toFp = a.toFp ∧ 2 * res.toFpMont = a.toFpMont ∧
        RegLimbs s'.regs = res ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨ha, hreg, hmem⟩ => by
    have hs0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
    have hs1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
    have hs2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
    have hs3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
    have hs4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
    have hs5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
    have hpoly : s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ (Limbs6At s.regs.rdi.toBitVec old ⋆ R) := by
      ecancel using hmem
    refine step_xor_self rfl ?_; intro _ _
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_add_r_rip rfl hlpoly (val := Limbs6.Lpoly.l0)
      (by rw [norm_off0]; exact limbs6_p0 hpoly) ?_
    intro u0 c0 _ hc0 hu0; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_adc_r_rip rfl hlpoly (val := Limbs6.Lpoly.l1)
      (by rw [norm_off8]; exact limbs6_p1 hpoly) ?_
    intro u1 c1 _ hc1 hu1; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_adc_r_rip rfl hlpoly (val := Limbs6.Lpoly.l2)
      (by rw [norm_off16]; exact limbs6_p2 hpoly) ?_
    intro u2 c2 _ hc2 hu2; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_adc_ri rfl ?_; intro u3 c3 _ hc3 hu3; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_adc_ri rfl ?_; intro u4 c4 _ hc4 hu4; dsimp only
    refine step_mov_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_adc_ri rfl ?_; intro u5 c5 _ hc5 hu5; dsimp only
    refine step_adc_r_zero_of_zero rfl rfl ?_; intro _; dsimp only
    refine step_xorl_self rfl ?_; intro _ _ _; dsimp only
    refine step_test_ri rfl ?_; intro _ hzf; dsimp only
    refine step_cmovz_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovz_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovz_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovz_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovz_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovz_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_cmovz_rr rfl ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    refine step_shrd_1 rfl ?_; intro v0 _ hv0; dsimp only
    refine step_shrd_1 rfl ?_; intro v1 _ hv1; dsimp only
    refine step_shrd_1 rfl ?_; intro v2 _ hv2; dsimp only
    refine step_shrd_1 rfl ?_; intro v3 _ hv3; dsimp only
    refine step_shrd_1 rfl ?_; intro v4 _ hv4; dsimp only
    refine step_shrd_1 rfl ?_; intro v5 stf hv5; dsimp only
    dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hu0 hu1 hu2 hu3 hu4 hu5 hzf hv0 hv1 hv2 hv3 hv4 hv5
    rw [hs0] at hu0 hzf hv0; rw [hs1, hc0] at hu1; rw [hs2, hc1] at hu2
    rw [hs3, hc2] at hu3; rw [hs4, hc3] at hu4; rw [hs5, hc4] at hu5
    rw [hs1] at hv0 hv1; rw [hs2] at hv1 hv2; rw [hs3] at hv2 hv3
    rw [hs4] at hv3 hv4; rw [hs5] at hv4 hv5; rw [hc5] at hv5
    let u : Limbs6 := ⟨u0, u1, u2, u3, u4, u5⟩
    have hu_eq : (u.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (p : ℤ) := by
      rw [← Limbs6.Lpoly_toNat]
      exact add6_telescope hu0 hu1 hu2 hu3 hu4 hu5
    have heven_iff : ((a.l0 &&& 1#64) == 0#64) = decide (a.l0.toNat % 2 = 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      rw [show (a.l0 &&& 1#64 = 0#64) ↔ (a.l0 &&& 1#64).toNat = 0 from
        ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩]
      rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
    let res : Limbs6 := ⟨v0, v1, v2, v3, v4, v5⟩
    have hdouble : 2 * res.toNat = a.toNat + if a.l0.toNat % 2 = 0 then 0 else p := by
      rw [hzf, show (1 : Int64).toBitVec = 1#64 from rfl, heven_iff] at hv0 hv1 hv2 hv3 hv4 hv5
      by_cases he : a.l0.toNat % 2 = 0
      · have hdec : decide (a.l0.toNat % 2 = 0) = true := decide_eq_true he
        simp only [hdec, ↓reduceIte] at hv0 hv1 hv2 hv3 hv4 hv5
        simp only [he, ↓reduceIte, Nat.add_zero]
        have htel := shrd6_telescope (x0 := a.l0) (x1 := a.l1) (x2 := a.l2) (x3 := a.l3)
          (x4 := a.l4) (x5 := a.l5) (hi := 0#64) hv0 hv1 hv2 hv3 hv4 hv5
        rw [he, show (0#64).toNat % 2 = 0 from rfl, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at htel
        exact htel
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hv0 hv1 hv2 hv3 hv4 hv5
        simp only [he, ↓reduceIte]
        have hu0_even : u0.toNat % 2 = 0 := by
          clear *- hu0 he
          have hl0_odd : Limbs6.Lpoly.l0.toNat % 2 = 1 := by unfold Limbs6.Lpoly; decide
          cases c0 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hu0 <;> omega
        have hc5_mod : (BitVec.ofNat 64 c5.toNat).toNat % 2 = if c5 then 1 else 0 := by
          cases c5 <;> decide
        have htel := shrd6_telescope (x0 := u0) (x1 := u1) (x2 := u2) (x3 := u3)
          (x4 := u4) (x5 := u5) (hi := BitVec.ofNat 64 c5.toNat) hv0 hv1 hv2 hv3 hv4 hv5
        rw [hu0_even, hc5_mod, Nat.add_zero] at htel
        cases c5
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at htel
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hu_eq
          have hu_nat : u.toNat = a.toNat + p := by exact_mod_cast hu_eq
          exact htel.trans hu_nat
        · simp only [↓reduceIte, Nat.mul_one] at htel
          simp only [↓reduceIte] at hu_eq
          have hu_nat : u.toNat + 2 ^ 384 = a.toNat + p := by exact_mod_cast hu_eq
          exact htel.trans hu_nat
    have hres_can : res.Canonical := by
      unfold Limbs6.Canonical
      have ha_lt : a.toNat < p := ha
      split_ifs at hdouble <;> linarith
    have hres_fp : 2 * res.toFp = a.toFp := by
      dsimp only [Limbs6.toFp]
      have hcast : ((2 * res.toNat : ℕ) : Fp) = ((a.toNat + if a.l0.toNat % 2 = 0 then 0 else p : ℕ) : Fp) :=
        congrArg (fun n : ℕ => (n : Fp)) hdouble
      push_cast at hcast
      split_ifs at hcast
      · simpa using hcast
      · rw [ZMod.natCast_self, add_zero] at hcast; exact hcast
    have hres_fm : 2 * res.toFpMont = a.toFpMont := by
      rw [Limbs6.toFpMont, Limbs6.toFpMont, ← hres_fp]; ring
    kfrag (store6_rdi_spec (r0 := .r14) (r1 := .r15) (r2 := .r8) (r3 := .r9) (r4 := .r10) (r5 := .r11)
      (old := old) (F := LpolyAt lpoly.toBitVec ⋆ R))
      (by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; ecancel using hmem)
    rintro s' ⟨m', rfl, hm'⟩
    dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm'
    refine Eventually.done _ ⟨rfl, res, hres_can, hres_fp, hres_fm, rfl, rfl, rfl, rfl, rfl, ?_⟩
    ecancel using hm'

theorem step_zero_jac_rdi {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hpx : prog[k + 0]? = some (.instr (.avx .W64 .W128 (.pxor (.avx (.xmm .mm0)) (.avx (.xmm .mm0))))))
    (h0  : prog[k + 1]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.avx (.xmm .mm0))))))
    (h1  : prog[k + 2]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .int64 16⟩) (.avx (.xmm .mm0))))))
    (h2  : prog[k + 3]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .int64 32⟩) (.avx (.xmm .mm0))))))
    (h3  : prog[k + 4]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .int64 48⟩) (.avx (.xmm .mm0))))))
    (h4  : prog[k + 5]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .int64 64⟩) (.avx (.xmm .mm0))))))
    (h5  : prog[k + 6]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .int64 80⟩) (.avx (.xmm .mm0))))))
    (h6  : prog[k + 7]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .int64 96⟩) (.avx (.xmm .mm0))))))
    (h7  : prog[k + 8]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .int64 112⟩) (.avx (.xmm .mm0))))))
    (h8  : prog[k + 9]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .int64 128⟩) (.avx (.xmm .mm0))))))
    {s : MachineData} {old : RawJacobianPoint} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ JacAt s.regs.rdi.toBitVec old ⋆ R)
    (hk : ∀ m' : DataMem, (m' =⋆ JacAt s.regs.rdi.toBitVec .zero ⋆ R) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with zmms := s.zmms.setLegacy (.xmm .mm0) 0#128, dmem := m' }, prog.toExecutable.addrOf (k + 10)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a := s.regs.rdi.toBitVec
  rw [jacAt_eq_w128x9] at hmem
  refine step_pxor_self hpx ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hz : (s.zmms.setLegacy (.xmm .mm0) 0#128).get (.xmm .mm0) = 0#128 :=
    get_xmm_setLegacy_self _ _ _
  refine step_movdqu_mr h0 (old := old.w0)
    (R := Word128At (a + 16#64) old.w1 ⋆ Word128At (a + 32#64) old.w2 ⋆
      Word128At (a + 48#64) old.w3 ⋆ Word128At (a + 64#64) old.w4 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; ecancel using hmem) fun m0 hm0 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm0 ⊢
  rw [norm_off0, hz] at hm0
  refine step_movdqu_mr h1 (old := old.w1)
    (R := Word128At a 0#128 ⋆ Word128At (a + 32#64) old.w2 ⋆
      Word128At (a + 48#64) old.w3 ⋆ Word128At (a + 64#64) old.w4 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm0 ⊢; rw [norm_off16]; ecancel using hm0) fun m1 hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm1 ⊢
  rw [norm_off16, hz] at hm1
  refine step_movdqu_mr h2 (old := old.w2)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆
      Word128At (a + 48#64) old.w3 ⋆ Word128At (a + 64#64) old.w4 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm1 ⊢; rw [norm_off32]; ecancel using hm1) fun m2 hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm2 ⊢
  rw [norm_off32, hz] at hm2
  refine step_movdqu_mr h3 (old := old.w3)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 64#64) old.w4 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm2 ⊢; rw [norm_off48]; ecancel using hm2) fun m3 hm3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm3 ⊢
  rw [norm_off48, hz] at hm3
  refine step_movdqu_mr h4 (old := old.w4)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm3 ⊢; rw [norm_off64]; ecancel using hm3) fun m4 hm4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm4 ⊢
  rw [norm_off64, hz] at hm4
  refine step_movdqu_mr h5 (old := old.w5)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 64#64) 0#128 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm4 ⊢; rw [norm_off80]; ecancel using hm4) fun m5 hm5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm5 ⊢
  rw [norm_off80, hz] at hm5
  refine step_movdqu_mr h6 (old := old.w6)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 64#64) 0#128 ⋆ Word128At (a + 80#64) 0#128 ⋆
      Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm5 ⊢; rw [norm_off96]; ecancel using hm5) fun m6 hm6 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm6 ⊢
  rw [norm_off96, hz] at hm6
  refine step_movdqu_mr h7 (old := old.w7)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 64#64) 0#128 ⋆ Word128At (a + 80#64) 0#128 ⋆
      Word128At (a + 96#64) 0#128 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm6 ⊢; rw [show (112 : Int64).toBitVec = 112#64 from rfl]; ecancel using hm6) fun m7 hm7 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm7 ⊢
  rw [show (112 : Int64).toBitVec = 112#64 from rfl, hz] at hm7
  refine step_movdqu_mr h8 (old := old.w8)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 64#64) 0#128 ⋆ Word128At (a + 80#64) 0#128 ⋆
      Word128At (a + 96#64) 0#128 ⋆ Word128At (a + 112#64) 0#128 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm7 ⊢; rw [show (128 : Int64).toBitVec = 128#64 from rfl]; ecancel using hm7) fun m8 hm8 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm8 ⊢
  rw [show (128 : Int64).toBitVec = 128#64 from rfl, hz] at hm8
  have ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8⟩ := jac_zero_ws
  refine hk m8 ?_
  rw [jacAt_eq_w128x9, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8]
  dsimp only [a] at hm8
  ecancel using hm8

theorem owned48_to_limbs6 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Owned 48 a ⋆ R) : ∃ x : Limbs6, m =⋆ Limbs6At a x ⋆ R := by
  have h1 : m =⋆ Owned 16 a ⋆ (Owned 16 (a + 16#64) ⋆ Owned 16 (a + 32#64) ⋆ R) := by
    rw [show (48 : Nat) = 16 + 32 from rfl, Owned.split 16 32 a (by omega),
        show BitVec.ofNat 64 16 = 16#64 from rfl,
        show (32 : Nat) = 16 + 16 from rfl, Owned.split 16 16 (a + 16#64) (by omega),
        show BitVec.ofNat 64 16 = 16#64 from rfl,
        show a + 16#64 + 16#64 = a + 32#64 by rw [BitVec.add_assoc]; rfl] at h
    ecancel using h
  rcases owned16_to_word128 h1 with ⟨w0, h2⟩
  rcases owned16_to_word128 (a := a + 16#64) (R := Word128At a w0 ⋆ Owned 16 (a + 32#64) ⋆ R)
    (by ecancel using h2) with ⟨w1, h3⟩
  rcases owned16_to_word128 (a := a + 32#64) (R := Word128At a w0 ⋆ Word128At (a + 16#64) w1 ⋆ R)
    (by ecancel using h3) with ⟨w2, h4⟩
  let x : Limbs6 := ⟨w0.take 64, w0.drop 64, w1.take 64, w1.drop 64, w2.take 64, w2.drop 64⟩
  have hsplit (w : BitVec 128) : (w.drop 64 ++ w.take 64) = w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases hlt : i < 64
    · simp only [hlt, ↓reduceIte, BitVec.take, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
    · simp only [hlt, ↓reduceIte, BitVec.drop, BitVec.getLsbD_extractLsb',
        show i - 64 < 64 by omega, decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]
  refine ⟨x, ?_⟩
  rw [limbs6At_eq_word128x3]
  dsimp only [x]
  rw [hsplit w0, hsplit w1, hsplit w2]
  ecancel using h4

theorem step_ct_select48_mem {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {d3 d2 d1 dout : Int64}
    (h0  : prog[k + 0]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm5))))))
    (h1  : prog[k + 1]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm5))))))
    (h2  : prog[k + 2]?  = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d3) (.int64 0)⟩)))))
    (h3  : prog[k + 3]?  = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d2) (.int64 0)⟩)))))
    (h4  : prog[k + 4]?  = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h5  : prog[k + 5]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm4))))))
    (h6  : prog[k + 6]?  = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))))
    (h7  : prog[k + 7]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm4))))))
    (h8  : prog[k + 8]?  = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d1) (.int64 0)⟩)))))
    (h9  : prog[k + 9]?  = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h10 : prog[k + 10]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .add (.int64 dout) (.int64 0)⟩) (.avx (.xmm .mm1))))))
    (h11 : prog[k + 11]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm5))))))
    (h12 : prog[k + 12]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm5))))))
    (h13 : prog[k + 13]? = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d3) (.int64 16)⟩)))))
    (h14 : prog[k + 14]? = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d2) (.int64 16)⟩)))))
    (h15 : prog[k + 15]? = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h16 : prog[k + 16]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm4))))))
    (h17 : prog[k + 17]? = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))))
    (h18 : prog[k + 18]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm4))))))
    (h19 : prog[k + 19]? = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d1) (.int64 16)⟩)))))
    (h20 : prog[k + 20]? = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h21 : prog[k + 21]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .add (.int64 dout) (.int64 16)⟩) (.avx (.xmm .mm1))))))
    (h22 : prog[k + 22]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm5))))))
    (h23 : prog[k + 23]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm5))))))
    (h24 : prog[k + 24]? = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d3) (.int64 32)⟩)))))
    (h25 : prog[k + 25]? = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d2) (.int64 32)⟩)))))
    (h26 : prog[k + 26]? = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h27 : prog[k + 27]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm4))))))
    (h28 : prog[k + 28]? = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))))
    (h29 : prog[k + 29]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm4))))))
    (h30 : prog[k + 30]? = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d1) (.int64 32)⟩)))))
    (h31 : prog[k + 31]? = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h32 : prog[k + 32]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .add (.int64 dout) (.int64 32)⟩) (.avx (.xmm .mm1))))))
    {s : MachineData} {c1 c2 : Bool} {x3 x2 x1 old : Limbs6}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hm5 : s.zmms.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128)
    (hm4 : s.zmms.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128)
    (ha3 : (s.regs.rsp.toBitVec + d3.toBitVec).toNat % 16 = 0)
    (ha2 : (s.regs.rsp.toBitVec + d2.toBitVec).toNat % 16 = 0)
    (ha1 : (s.regs.rsp.toBitVec + d1.toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      Limbs6At (s.regs.rsp.toBitVec + d3.toBitVec) x3 ⋆
      Limbs6At (s.regs.rsp.toBitVec + d2.toBitVec) x2 ⋆
      Limbs6At (s.regs.rsp.toBitVec + d1.toBitVec) x1 ⋆
      Limbs6At (s.regs.rdi.toBitVec + dout.toBitVec) old ⋆ R)
    (hk : ∀ (z' : RegZmms) (m' : DataMem),
      z'.get (.xmm .mm5) = (if c1 then BitVec.allOnes 128 else 0#128) →
      z'.get (.xmm .mm4) = (if c2 then BitVec.allOnes 128 else 0#128) →
      (m' =⋆
        Limbs6At (s.regs.rsp.toBitVec + d3.toBitVec) x3 ⋆
        Limbs6At (s.regs.rsp.toBitVec + d2.toBitVec) x2 ⋆
        Limbs6At (s.regs.rsp.toBitVec + d1.toBitVec) x1 ⋆
        Limbs6At (s.regs.rdi.toBitVec + dout.toBitVec)
          (if c2 then x1 else if c1 then x2 else x3) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with zmms := z', dmem := m' }, prog.toExecutable.addrOf (k + 33)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a3 := s.regs.rsp.toBitVec + d3.toBitVec
  let a2 := s.regs.rsp.toBitVec + d2.toBitVec
  let a1 := s.regs.rsp.toBitVec + d1.toBitVec
  let ao := s.regs.rdi.toBitVec + dout.toBitVec
  have hadd0 (b : BitVec 64) (d : Int64) : b + (d + 0).toBitVec = b + d.toBitVec := by
    simp only [Int64.toBitVec_add, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
  have hadd16 (b : BitVec 64) (d : Int64) : b + (d + 16).toBitVec = (b + d.toBitVec) + 16#64 := by
    simp only [Int64.toBitVec_add, show (16 : Int64).toBitVec = 16#64 from rfl, BitVec.add_assoc]
  have hadd32 (b : BitVec 64) (d : Int64) : b + (d + 32).toBitVec = (b + d.toBitVec) + 32#64 := by
    simp only [Int64.toBitVec_add, show (32 : Int64).toBitVec = 32#64 from rfl, BitVec.add_assoc]
  rw [limbs6At_eq_word128x3 a3 x3, limbs6At_eq_word128x3 a2 x2,
      limbs6At_eq_word128x3 a1 x1, limbs6At_eq_word128x3 ao old] at hmem
  let sel := if c2 then x1 else if c1 then x2 else x3
  have hs0 : (if c2 then x1.l1 ++ x1.l0 else if c1 then x2.l1 ++ x2.l0 else x3.l1 ++ x3.l0) = sel.l1 ++ sel.l0 := by
    dsimp only [sel]; cases c2 <;> cases c1 <;> rfl
  have hs1 : (if c2 then x1.l3 ++ x1.l2 else if c1 then x2.l3 ++ x2.l2 else x3.l3 ++ x3.l2) = sel.l3 ++ sel.l2 := by
    dsimp only [sel]; cases c2 <;> cases c1 <;> rfl
  have hs2 : (if c2 then x1.l5 ++ x1.l4 else if c1 then x2.l5 ++ x2.l4 else x3.l5 ++ x3.l4) = sel.l5 ++ sel.l4 := by
    dsimp only [sel]; cases c2 <;> cases c1 <;> rfl
  refine step_ct_select128_mem (k := k) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    hm5 hm4 (by rw [hadd0]; exact ha3) (by rw [hadd0]; exact ha2) (by rw [hadd0]; exact ha1)
    (R := Word128At (a3 + 16#64) (x3.l3 ++ x3.l2) ⋆ Word128At (a3 + 32#64) (x3.l5 ++ x3.l4) ⋆
      Word128At (a2 + 16#64) (x2.l3 ++ x2.l2) ⋆ Word128At (a2 + 32#64) (x2.l5 ++ x2.l4) ⋆
      Word128At (a1 + 16#64) (x1.l3 ++ x1.l2) ⋆ Word128At (a1 + 32#64) (x1.l5 ++ x1.l4) ⋆
      Word128At (ao + 16#64) (old.l3 ++ old.l2) ⋆ Word128At (ao + 32#64) (old.l5 ++ old.l4) ⋆ R)
    (by rw [hadd0, hadd0, hadd0, hadd0]; dsimp only [a3, a2, a1, ao]; ecancel using hmem)
    fun z1 m1 hz1_5 hz1_4 hm1 => ?_
  rw [hadd0, hadd0, hadd0, hadd0, hs0] at hm1
  refine step_ct_select128_mem (k := k + 11)
    h11 (by rw [Nat.add_assoc]; exact h12) (by rw [Nat.add_assoc]; exact h13)
    (by rw [Nat.add_assoc]; exact h14) (by rw [Nat.add_assoc]; exact h15)
    (by rw [Nat.add_assoc]; exact h16) (by rw [Nat.add_assoc]; exact h17)
    (by rw [Nat.add_assoc]; exact h18) (by rw [Nat.add_assoc]; exact h19)
    (by rw [Nat.add_assoc]; exact h20) (by rw [Nat.add_assoc]; exact h21)
    hz1_5 hz1_4 (by rw [hadd16]; exact aligned16_add ha3 (by decide))
    (by rw [hadd16]; exact aligned16_add ha2 (by decide))
    (by rw [hadd16]; exact aligned16_add ha1 (by decide))
    (R := Word128At a3 (x3.l1 ++ x3.l0) ⋆ Word128At (a3 + 32#64) (x3.l5 ++ x3.l4) ⋆
      Word128At a2 (x2.l1 ++ x2.l0) ⋆ Word128At (a2 + 32#64) (x2.l5 ++ x2.l4) ⋆
      Word128At a1 (x1.l1 ++ x1.l0) ⋆ Word128At (a1 + 32#64) (x1.l5 ++ x1.l4) ⋆
      Word128At ao (sel.l1 ++ sel.l0) ⋆ Word128At (ao + 32#64) (old.l5 ++ old.l4) ⋆ R)
    (by rw [hadd16, hadd16, hadd16, hadd16]; dsimp only [a3, a2, a1, ao] at hm1 ⊢; ecancel using hm1)
    fun z2 m2 hz2_5 hz2_4 hm2 => ?_
  rw [hadd16, hadd16, hadd16, hadd16, hs1] at hm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_ct_select128_mem (k := k + 22)
    h22 (by rw [Nat.add_assoc]; exact h23) (by rw [Nat.add_assoc]; exact h24)
    (by rw [Nat.add_assoc]; exact h25) (by rw [Nat.add_assoc]; exact h26)
    (by rw [Nat.add_assoc]; exact h27) (by rw [Nat.add_assoc]; exact h28)
    (by rw [Nat.add_assoc]; exact h29) (by rw [Nat.add_assoc]; exact h30)
    (by rw [Nat.add_assoc]; exact h31) (by rw [Nat.add_assoc]; exact h32)
    hz2_5 hz2_4 (by rw [hadd32]; exact aligned16_add ha3 (by decide))
    (by rw [hadd32]; exact aligned16_add ha2 (by decide))
    (by rw [hadd32]; exact aligned16_add ha1 (by decide))
    (R := Word128At a3 (x3.l1 ++ x3.l0) ⋆ Word128At (a3 + 16#64) (x3.l3 ++ x3.l2) ⋆
      Word128At a2 (x2.l1 ++ x2.l0) ⋆ Word128At (a2 + 16#64) (x2.l3 ++ x2.l2) ⋆
      Word128At a1 (x1.l1 ++ x1.l0) ⋆ Word128At (a1 + 16#64) (x1.l3 ++ x1.l2) ⋆
      Word128At ao (sel.l1 ++ sel.l0) ⋆ Word128At (ao + 16#64) (sel.l3 ++ sel.l2) ⋆ R)
    (by rw [hadd32, hadd32, hadd32, hadd32]; dsimp only [a3, a2, a1, ao] at hm2 ⊢; ecancel using hm2)
    fun z3 m3 hz3_5 hz3_4 hm3 => ?_
  rw [hadd32, hadd32, hadd32, hadd32, hs2] at hm3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk z3 m3 hz3_5 hz3_4 ?_
  rw [limbs6At_eq_word128x3 a3 x3, limbs6At_eq_word128x3 a2 x2,
      limbs6At_eq_word128x3 a1 x1, limbs6At_eq_word128x3 ao sel]
  dsimp only [a3, a2, a1, ao] at hm3 ⊢
  ecancel using hm3

theorem step_ct_select48_rip {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {lbl : Label} {laddr d3 d1 dout : Int64}
    (hlbl : L.label? lbl = some laddr)
    (h0  : prog[k + 0]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm5))))))
    (h1  : prog[k + 1]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm5))))))
    (h2  : prog[k + 2]?  = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d3) (.int64 0)⟩)))))
    (h3  : prog[k + 3]?  = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .sub (.add (.label lbl) (.int64 0)) .after_current_instruction⟩)))))
    (h4  : prog[k + 4]?  = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h5  : prog[k + 5]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm4))))))
    (h6  : prog[k + 6]?  = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))))
    (h7  : prog[k + 7]?  = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm4))))))
    (h8  : prog[k + 8]?  = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d1) (.int64 0)⟩)))))
    (h9  : prog[k + 9]?  = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h10 : prog[k + 10]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .add (.int64 dout) (.int64 0)⟩) (.avx (.xmm .mm1))))))
    (h11 : prog[k + 11]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm5))))))
    (h12 : prog[k + 12]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm5))))))
    (h13 : prog[k + 13]? = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d3) (.int64 16)⟩)))))
    (h14 : prog[k + 14]? = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .sub (.add (.label lbl) (.int64 16)) .after_current_instruction⟩)))))
    (h15 : prog[k + 15]? = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h16 : prog[k + 16]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm4))))))
    (h17 : prog[k + 17]? = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))))
    (h18 : prog[k + 18]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm4))))))
    (h19 : prog[k + 19]? = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d1) (.int64 16)⟩)))))
    (h20 : prog[k + 20]? = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h21 : prog[k + 21]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .add (.int64 dout) (.int64 16)⟩) (.avx (.xmm .mm1))))))
    (h22 : prog[k + 22]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm5))))))
    (h23 : prog[k + 23]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm5))))))
    (h24 : prog[k + 24]? = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d3) (.int64 32)⟩)))))
    (h25 : prog[k + 25]? = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .sub (.add (.label lbl) (.int64 32)) .after_current_instruction⟩)))))
    (h26 : prog[k + 26]? = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h27 : prog[k + 27]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm0)) (.avx (.xmm .mm4))))))
    (h28 : prog[k + 28]? = some (.instr (.avx .W64 .W128 (.pandn (.avx (.xmm .mm0)) (.avx (.xmm .mm1))))))
    (h29 : prog[k + 29]? = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm1)) (.avx (.xmm .mm4))))))
    (h30 : prog[k + 30]? = some (.instr (.avx .W64 .W128 (.pand  (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .add (.int64 d1) (.int64 32)⟩)))))
    (h31 : prog[k + 31]? = some (.instr (.avx .W64 .W128 (.por   (.avx (.xmm .mm1)) (.avx (.xmm .mm0))))))
    (h32 : prog[k + 32]? = some (.instr (.avx .W64 .W128 (.movdqu (.mem ⟨some (.reg .rdi), none, .add (.int64 dout) (.int64 32)⟩) (.avx (.xmm .mm1))))))
    {s : MachineData} {c1 c2 : Bool} {x3 x2 x1 old : Limbs6}
    {R : DataMem → Prop} {post : @Post MachineState}
    (hm5 : s.zmms.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128)
    (hm4 : s.zmms.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128)
    (ha3 : (s.regs.rsp.toBitVec + d3.toBitVec).toNat % 16 = 0)
    (ha2 : laddr.toBitVec.toNat % 16 = 0)
    (ha1 : (s.regs.rsp.toBitVec + d1.toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      Limbs6At (s.regs.rsp.toBitVec + d3.toBitVec) x3 ⋆
      Limbs6At laddr.toBitVec x2 ⋆
      Limbs6At (s.regs.rsp.toBitVec + d1.toBitVec) x1 ⋆
      Limbs6At (s.regs.rdi.toBitVec + dout.toBitVec) old ⋆ R)
    (hk : ∀ (z' : RegZmms) (m' : DataMem),
      z'.get (.xmm .mm5) = (if c1 then BitVec.allOnes 128 else 0#128) →
      z'.get (.xmm .mm4) = (if c2 then BitVec.allOnes 128 else 0#128) →
      (m' =⋆
        Limbs6At (s.regs.rsp.toBitVec + d3.toBitVec) x3 ⋆
        Limbs6At laddr.toBitVec x2 ⋆
        Limbs6At (s.regs.rsp.toBitVec + d1.toBitVec) x1 ⋆
        Limbs6At (s.regs.rdi.toBitVec + dout.toBitVec)
          (if c2 then x1 else if c1 then x2 else x3) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with zmms := z', dmem := m' }, prog.toExecutable.addrOf (k + 33)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a3 := s.regs.rsp.toBitVec + d3.toBitVec
  let a2 := laddr.toBitVec
  let a1 := s.regs.rsp.toBitVec + d1.toBitVec
  let ao := s.regs.rdi.toBitVec + dout.toBitVec
  have hadd0 (b : BitVec 64) (d : Int64) : b + (d + 0).toBitVec = b + d.toBitVec := by
    simp only [Int64.toBitVec_add, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
  have hadd16 (b : BitVec 64) (d : Int64) : b + (d + 16).toBitVec = (b + d.toBitVec) + 16#64 := by
    simp only [Int64.toBitVec_add, show (16 : Int64).toBitVec = 16#64 from rfl, BitVec.add_assoc]
  have hadd32 (b : BitVec 64) (d : Int64) : b + (d + 32).toBitVec = (b + d.toBitVec) + 32#64 := by
    simp only [Int64.toBitVec_add, show (32 : Int64).toBitVec = 32#64 from rfl, BitVec.add_assoc]
  rw [limbs6At_eq_word128x3 a3 x3, limbs6At_eq_word128x3 a2 x2,
      limbs6At_eq_word128x3 a1 x1, limbs6At_eq_word128x3 ao old] at hmem
  let sel := if c2 then x1 else if c1 then x2 else x3
  have hs0 : (if c2 then x1.l1 ++ x1.l0 else if c1 then x2.l1 ++ x2.l0 else x3.l1 ++ x3.l0) = sel.l1 ++ sel.l0 := by
    dsimp only [sel]; cases c2 <;> cases c1 <;> rfl
  have hs1 : (if c2 then x1.l3 ++ x1.l2 else if c1 then x2.l3 ++ x2.l2 else x3.l3 ++ x3.l2) = sel.l3 ++ sel.l2 := by
    dsimp only [sel]; cases c2 <;> cases c1 <;> rfl
  have hs2 : (if c2 then x1.l5 ++ x1.l4 else if c1 then x2.l5 ++ x2.l4 else x3.l5 ++ x3.l4) = sel.l5 ++ sel.l4 := by
    dsimp only [sel]; cases c2 <;> cases c1 <;> rfl
  refine step_ct_select128_rip (k := k) hlbl h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    hm5 hm4 (by rw [hadd0]; exact ha3)
    (by rw [norm_off0]; exact ha2)
    (by rw [hadd0]; exact ha1)
    (R := Word128At (a3 + 16#64) (x3.l3 ++ x3.l2) ⋆ Word128At (a3 + 32#64) (x3.l5 ++ x3.l4) ⋆
      Word128At (a2 + 16#64) (x2.l3 ++ x2.l2) ⋆ Word128At (a2 + 32#64) (x2.l5 ++ x2.l4) ⋆
      Word128At (a1 + 16#64) (x1.l3 ++ x1.l2) ⋆ Word128At (a1 + 32#64) (x1.l5 ++ x1.l4) ⋆
      Word128At (ao + 16#64) (old.l3 ++ old.l2) ⋆ Word128At (ao + 32#64) (old.l5 ++ old.l4) ⋆ R)
    (by rw [hadd0, norm_off0, hadd0, hadd0]; dsimp only [a3, a2, a1, ao]; ecancel using hmem)
    fun z1 m1 hz1_5 hz1_4 hm1 => ?_
  rw [hadd0, norm_off0, hadd0, hadd0, hs0] at hm1
  refine step_ct_select128_rip (k := k + 11) hlbl
    h11 (by rw [Nat.add_assoc]; exact h12) (by rw [Nat.add_assoc]; exact h13)
    (by rw [Nat.add_assoc]; exact h14) (by rw [Nat.add_assoc]; exact h15)
    (by rw [Nat.add_assoc]; exact h16) (by rw [Nat.add_assoc]; exact h17)
    (by rw [Nat.add_assoc]; exact h18) (by rw [Nat.add_assoc]; exact h19)
    (by rw [Nat.add_assoc]; exact h20) (by rw [Nat.add_assoc]; exact h21)
    hz1_5 hz1_4 (by rw [hadd16]; exact aligned16_add ha3 (by decide))
    (by rw [norm_off16]; exact aligned16_add ha2 (by decide))
    (by rw [hadd16]; exact aligned16_add ha1 (by decide))
    (R := Word128At a3 (x3.l1 ++ x3.l0) ⋆ Word128At (a3 + 32#64) (x3.l5 ++ x3.l4) ⋆
      Word128At a2 (x2.l1 ++ x2.l0) ⋆ Word128At (a2 + 32#64) (x2.l5 ++ x2.l4) ⋆
      Word128At a1 (x1.l1 ++ x1.l0) ⋆ Word128At (a1 + 32#64) (x1.l5 ++ x1.l4) ⋆
      Word128At ao (sel.l1 ++ sel.l0) ⋆ Word128At (ao + 32#64) (old.l5 ++ old.l4) ⋆ R)
    (by rw [hadd16, norm_off16, hadd16, hadd16]; dsimp only [a3, a2, a1, ao] at hm1 ⊢; ecancel using hm1)
    fun z2 m2 hz2_5 hz2_4 hm2 => ?_
  rw [hadd16, norm_off16, hadd16, hadd16, hs1] at hm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_ct_select128_rip (k := k + 22) hlbl
    h22 (by rw [Nat.add_assoc]; exact h23) (by rw [Nat.add_assoc]; exact h24)
    (by rw [Nat.add_assoc]; exact h25) (by rw [Nat.add_assoc]; exact h26)
    (by rw [Nat.add_assoc]; exact h27) (by rw [Nat.add_assoc]; exact h28)
    (by rw [Nat.add_assoc]; exact h29) (by rw [Nat.add_assoc]; exact h30)
    (by rw [Nat.add_assoc]; exact h31) (by rw [Nat.add_assoc]; exact h32)
    hz2_5 hz2_4 (by rw [hadd32]; exact aligned16_add ha3 (by decide))
    (by rw [norm_off32]; exact aligned16_add ha2 (by decide))
    (by rw [hadd32]; exact aligned16_add ha1 (by decide))
    (R := Word128At a3 (x3.l1 ++ x3.l0) ⋆ Word128At (a3 + 16#64) (x3.l3 ++ x3.l2) ⋆
      Word128At a2 (x2.l1 ++ x2.l0) ⋆ Word128At (a2 + 16#64) (x2.l3 ++ x2.l2) ⋆
      Word128At a1 (x1.l1 ++ x1.l0) ⋆ Word128At (a1 + 16#64) (x1.l3 ++ x1.l2) ⋆
      Word128At ao (sel.l1 ++ sel.l0) ⋆ Word128At (ao + 16#64) (sel.l3 ++ sel.l2) ⋆ R)
    (by rw [hadd32, norm_off32, hadd32, hadd32]; dsimp only [a3, a2, a1, ao] at hm2 ⊢; ecancel using hm2)
    fun z3 m3 hz3_5 hz3_4 hm3 => ?_
  rw [hadd32, norm_off32, hadd32, hadd32, hs2] at hm3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk z3 m3 hz3_5 hz3_4 ?_
  rw [limbs6At_eq_word128x3 a3 x3, limbs6At_eq_word128x3 a2 x2,
      limbs6At_eq_word128x3 a1 x1, limbs6At_eq_word128x3 ao sel]
  dsimp only [a3, a2, a1, ao] at hm3 ⊢
  ecancel using hm3

structure FieldVariant where
  mulArgReg   : Reg64
  lblMulBy2   : Label
  lblAddTo    : Label
  lblSubFrom  : Label
  lblSub      : Label
  lblMulMont  : Label
  lblSqrMont  : Label

def variantNohw : FieldVariant :=
  { mulArgReg  := .rcx
    lblMulBy2  := "__ecp_nistz384_mul_by_2q"
    lblAddTo   := "__ecp_nistz384_add_toq"
    lblSubFrom := "__ecp_nistz384_sub_fromq"
    lblSub     := "__ecp_nistz384_subq"
    lblMulMont := "__ecp_nistz384_mul_montq"
    lblSqrMont := "__ecp_nistz384_sqr_montq" }

def variantAdx : FieldVariant :=
  { mulArgReg  := .rdx
    lblMulBy2  := "__ecp_nistz384_mul_by_2x"
    lblAddTo   := "__ecp_nistz384_add_tox"
    lblSubFrom := "__ecp_nistz384_sub_fromx"
    lblSub     := "__ecp_nistz384_subx"
    lblMulMont := "__ecp_nistz384_mul_montx"
    lblSqrMont := "__ecp_nistz384_sqr_montx" }

structure AffineFieldOps {L : Labels} {prog : Program} [WellFormedLayout prog]
    (v : FieldVariant) (lpoly llone : Int64) where
  hlpoly : L.label? ".Lpoly" = some lpoly
  hllone : L.label? ".LONE_mont" = some llone
  call_sub_from : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))))
    {s : MachineData} {a b old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → RegLimbs s.regs = a →
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont - b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.regs.rdi = s.regs.rdi → st.regs.rbp = s.regs.rbp →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_sub_from_inplace : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))))
    {s : MachineData} {a b : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → RegLimbs s.regs = a → s.regs.rdi = s.regs.rbp →
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At s.regs.rdi.toBitVec b ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont - b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.regs.rdi = s.regs.rdi → st.regs.rbp = s.regs.rbp →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At s.regs.rdi.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_sub : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label v.lblSub) .after_current_instruction))))))
    {s : MachineData} {a b old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → RegLimbs s.regs = b →
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At s.regs.rbp.toBitVec a ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont - b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.regs.rdi = s.regs.rdi → st.regs.rbp = s.regs.rbp →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At s.regs.rbp.toBitVec a ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_sub_inplace : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label v.lblSub) .after_current_instruction))))))
    {s : MachineData} {a b : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → RegLimbs s.regs = b → s.regs.rdi = s.regs.rbp →
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At s.regs.rdi.toBitVec a ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont - b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.regs.rdi = s.regs.rdi → st.regs.rbp = s.regs.rbp →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At s.regs.rdi.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_sqr_mont : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))))
    {s : MachineData} {a old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → RegLimbs s.regs = a →
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
      Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At s.regs.rdi.toBitVec old ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont * a.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.regs.rdi = s.regs.rdi → st.regs.rbp = s.regs.rbp →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
        Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At s.regs.rdi.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_mul_mont : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))))
    {s : MachineData} {a b old : Limbs6} {P R_poly R_a R_b R_write : DataMem → Prop}
    {post : @Post MachineState},
    a.Canonical → b.Canonical → s.regs.get64 v.mulArgReg = b.l0 →
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆ P) →
    (∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) →
    (∀ m0, P m0 → m0 =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R_a) →
    (∀ m0, P m0 → m0 =⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ R_b) →
    (∀ m0, P m0 → m0 =⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont * b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.regs.rdi = s.regs.rdi → st.regs.rbp = s.regs.rbp →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
        Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩

structure FieldOps {L : Labels} {prog : Program} [WellFormedLayout prog]
    (v : FieldVariant) (lpoly llone : Int64)
    extends AffineFieldOps (L := L) (prog := prog) v lpoly llone where
  call_mul_by_2 : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label v.lblMulBy2) .after_current_instruction))))))
    {s : MachineData} {a old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → RegLimbs s.regs = a →
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At s.regs.rdi.toBitVec old ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = 2 * a.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.regs.rdi = s.regs.rdi → st.regs.rbp = s.regs.rbp →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At s.regs.rdi.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_add_to : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label v.lblAddTo) .after_current_instruction))))))
    {s : MachineData} {a b old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → RegLimbs s.regs = a →
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont + b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.regs.rdi = s.regs.rdi → st.regs.rbp = s.regs.rbp →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_add_to_inplace : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label v.lblAddTo) .after_current_instruction))))))
    {s : MachineData} {a b : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → RegLimbs s.regs = a → s.regs.rdi = s.regs.rbp →
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At s.regs.rdi.toBitVec b ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont + b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.regs.rdi = s.regs.rdi → st.regs.rbp = s.regs.rbp →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At s.regs.rdi.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩

private theorem step_call_owned {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} {lbl : Label} {callee : Int64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label lbl) .after_current_instruction))))))
    (hlbl : L.label? lbl = some callee)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ R)
    (hk : ∀ m' : DataMem, (m' =⋆ RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 .rsp (s.regs.rsp.toBitVec - 8#64), dmem := m' }, callee⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases hmem with ⟨m1, m2, hu, hd', ⟨bs, hlen, rfl⟩, hm2⟩
  have hm : s.dmem =⋆ Eq (bs.At (s.regs.get64 .rsp - 8#64)) ⋆ R :=
    ⟨bs.At (s.regs.rsp.toBitVec - 8#64), m2, hu, hd', rfl, hm2⟩
  refine step_call_lbl hd hlbl hm hlen ?_
  exact hk _ (storeInt_bytes hm hlen)

private theorem rsp_cancel (sp : UInt64) {r : UInt64}
    (h : r.toBitVec = (sp.toBitVec - 8#64) + 8#64) : r = sp := by
  rw [BitVec.sub_add_cancel] at h
  exact UInt64.eq_of_toBitVec_eq h

private theorem label?_eq_some_get {L : Labels} {prog : Program} [WellFormedLayout prog]
    {entry : Label} (h : entry ∈ Kraken.Program.labels prog)
    (hlbl : L.label? entry = prog.toExecutable.labels.label? entry) :
    L.label? entry = some ((prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem h)) :=
  hlbl.trans (Option.some_get (Kraken.label?_isSome_of_mem h)).symm

theorem slice_of_slice {prog big sub : Program} {k off : Nat}
    (hk : (prog.drop k).take big.length = big)
    (hsub : (big.drop off).take sub.length = sub)
    (hbound : off + sub.length ≤ big.length) :
    (prog.drop (k + off)).take sub.length = sub := by
  have h : (((prog.drop k).take big.length).drop off).take sub.length = sub := by
    rw [hk]; exact hsub
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)] at h
  exact h

theorem getElem?_zero_of_slice {prog sub : Program} {k : Nat} {d : Directive}
    (hk : (prog.drop k).take sub.length = sub) (h0 : sub[0]? = some d) :
    prog[k]? = some d := by
  have hpos : 0 < sub.length := by
    cases sub with | nil => simp at h0 | cons _ _ => simp
  have h1 := congrArg (·[0]?) hk
  rw [List.getElem?_take_of_lt hpos, List.getElem?_drop, Nat.add_zero] at h1
  exact h1.trans h0

theorem affineFieldOpsOfSpecs {L : Labels} {prog : Program} [WellFormedLayout prog]
    (v : FieldVariant) (lpoly llone : Int64)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hllone : L.label? ".LONE_mont" = some llone)
    {hmem_sf : v.lblSubFrom ∈ Kraken.Program.labels prog}
    {hmem_sub : v.lblSub ∈ Kraken.Program.labels prog}
    {hmem_sqr : v.lblSqrMont ∈ Kraken.Program.labels prog}
    {hmem_mul : v.lblMulMont ∈ Kraken.Program.labels prog}
    (hl_sf : L.label? v.lblSubFrom = prog.toExecutable.labels.label? v.lblSubFrom)
    (hl_sub : L.label? v.lblSub = prog.toExecutable.labels.label? v.lblSub)
    (hl_sqr : L.label? v.lblSqrMont = prog.toExecutable.labels.label? v.lblSqrMont)
    (hl_mul : L.label? v.lblMulMont = prog.toExecutable.labels.label? v.lblMulMont)
    (h_sf : ∀ (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun t => b.Canonical ∧ InternalCC.Call a
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
          InternalCC.RetSub res
            (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
        v.lblSubFrom hmem_sf L)
    (h_sf_in : ∀ (a b : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
          InternalCC.RetSub res
            (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
        v.lblSubFrom hmem_sf L)
    (h_sub : ∀ (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun t => a.Canonical ∧ InternalCC.Call b
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
          InternalCC.RetSub res
            (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
        v.lblSub hmem_sub L)
    (h_sub_in : ∀ (a b : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call b
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
          InternalCC.RetSub res
            (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
        v.lblSub hmem_sub L)
    (h_sqr : ∀ (a old : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun t => InternalCC.Call a
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
              LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
        v.lblSqrMont hmem_sqr L)
    (h_mul : ∀ (a b old : Limbs6) (ra : Int64) (P R_poly R_a R_b R_write : DataMem → Prop),
      a.toNat * b.toNat < p * 2 ^ 384 →
      CallSpec prog ra
        (fun t =>
          t.regs.get64 v.mulArgReg = b.l0 ∧
          (t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ P) ∧
          (∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
          (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
          (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
          (∀ m0, P m0 → m0 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
        (fun t s =>
          ∃ res : Limbs6,
            res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
            res.toFpMont = a.toFpMont * b.toFpMont ∧
            InternalCC.RetAdd res
              (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
              ra t s)
        v.lblMulMont hmem_mul L)
    (harg_ne : v.mulArgReg ≠ .rsp := by decide) :
    AffineFieldOps (L := L) (prog := prog) v lpoly llone :=
  { hlpoly := hlpoly
    hllone := hllone
    call_sub_from := fun {k} hd {s a b old R _post} ha hb hreg hmem hk =>
      step_call_owned hd (label?_eq_some_get hmem_sf hl_sf)
        (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (by ecancel using hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (h_sf a b old (prog.toExecutable.addrOf (k + 1)) R _
            ⟨hb, ha, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; ecancel using hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, _, hfm, hc, hrl, hrsp, ⟨⟨hrdi, hrbp, hdf, hzmms⟩, _, _, _⟩, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            have hown := retcell_to_owned hm
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms (by ecancel using hown))
    call_sub_from_inplace := fun {k} hd {s a b R _post} ha hb hreg heq hmem hk =>
      step_call_owned hd (label?_eq_some_get hmem_sf hl_sf)
        (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec b ⋆ R)
        (by ecancel using hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (h_sf_in a b (prog.toExecutable.addrOf (k + 1)) R _
            ⟨hb, heq, ha, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; ecancel using hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, _, hfm, hc, hrl, hrsp, ⟨⟨hrdi, hrbp, hdf, hzmms⟩, _, _, _⟩, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            have hown := retcell_to_owned hm
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms (by ecancel using hown))
    call_sub := fun {k} hd {s a b old R _post} ha hb hreg hmem hk =>
      step_call_owned hd (label?_eq_some_get hmem_sub hl_sub)
        (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec a ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (by ecancel using hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (h_sub a b old (prog.toExecutable.addrOf (k + 1)) R _
            ⟨ha, hb, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; ecancel using hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, _, hfm, hc, hrl, hrsp, ⟨⟨hrdi, hrbp, hdf, hzmms⟩, _, _, _⟩, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            have hown := retcell_to_owned hm
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms (by ecancel using hown))
    call_sub_inplace := fun {k} hd {s a b R _post} ha hb hreg heq hmem hk =>
      step_call_owned hd (label?_eq_some_get hmem_sub hl_sub)
        (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec a ⋆ R)
        (by ecancel using hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (h_sub_in a b (prog.toExecutable.addrOf (k + 1)) R _
            ⟨ha, heq, hb, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; ecancel using hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, _, hfm, hc, hrl, hrsp, ⟨⟨hrdi, hrbp, hdf, hzmms⟩, _, _, _⟩, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            have hown := retcell_to_owned hm
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms (by ecancel using hown))
    call_sqr_mont := fun {k} hd {s a old R _post} ha hreg hmem hk =>
      step_call_owned hd (label?_eq_some_get hmem_sqr hl_sqr)
        (R := Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (by ecancel using hmem) fun _ hm' => by
        have hsp8 : (s.regs.rsp.toBitVec - 8#64) + 8#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have hsp56 : (s.regs.rsp.toBitVec - 8#64) + 56#64 = s.regs.rsp.toBitVec + 48#64 := by
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        refine eventually_trans _ _ _ _
          (h_sqr a old (prog.toExecutable.addrOf (k + 1)) R _
            ⟨ha, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hsp8, hsp56]; ecancel using hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, _, hfm, hc, hrl, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            rw [hsp8, hsp56] at hm
            subst hpc
            have hown := retcell_to_owned hm
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms (by ecancel using hown))
    call_mul_mont := fun {k} hd {s a b old P R_poly R_a R_b R_write _post}
        ha hb harg hmem hp_poly hp_a hp_b hp_write hk =>
      step_call_owned hd (label?_eq_some_get hmem_mul hl_mul) (R := Owned 48 s.regs.rsp.toBitVec ⋆ P)
        (by ecancel using hmem) fun _ hm' => by
        have hsp8 : (s.regs.rsp.toBitVec - 8#64) + 8#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have harg' : (s.regs.set64 .rsp (s.regs.rsp.toBitVec - 8#64)).get64 v.mulArgReg = b.l0 := by
          rw [get64_set64_ne _ harg_ne.symm]; exact harg
        refine eventually_trans _ _ _ _
          (h_mul a b old (prog.toExecutable.addrOf (k + 1))
            (RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ P)
            (RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R_poly)
            (RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R_a)
            (RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R_b)
            R_write (mul_lt_p_mul_R ha hb) _
            ⟨harg',
             by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hsp8]; ecancel using hm',
             fun _ h => by have h' := sep_lift_right hp_poly (sep_mp (sep_comm _ _) h); ecancel using h',
             fun _ h => by
               dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]
               have h' := sep_lift_right hp_a (sep_mp (sep_comm _ _) h); ecancel using h',
             fun _ h => by
               dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]
               have h' := sep_lift_right hp_b (sep_mp (sep_comm _ _) h); ecancel using h',
             fun _ h => by
               dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]
               have h' := sep_lift_right hp_write (sep_mp (sep_comm _ _) h); ecancel using h'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, _, hfm, hc, hrl, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            rw [hsp8] at hm
            subst hpc
            have hown := retcell_to_owned hm
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms (by ecancel using hown)) }

theorem fieldOpsOfSpecs {L : Labels} {prog : Program} [WellFormedLayout prog]
    (v : FieldVariant) (lpoly llone : Int64)
    (base : AffineFieldOps (L := L) (prog := prog) v lpoly llone)
    {hmem_m2 : v.lblMulBy2 ∈ Kraken.Program.labels prog}
    {hmem_add : v.lblAddTo ∈ Kraken.Program.labels prog}
    (hl_m2 : L.label? v.lblMulBy2 = prog.toExecutable.labels.label? v.lblMulBy2)
    (hl_add : L.label? v.lblAddTo = prog.toExecutable.labels.label? v.lblAddTo)
    (h_m2 : ∀ (a old : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun t => InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = 2 * a.toFp ∧ res.toFpMont = 2 * a.toFpMont ∧
          InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
        v.lblMulBy2 hmem_m2 L)
    (h_add : ∀ (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun t => b.Canonical ∧ InternalCC.Call a
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
          InternalCC.RetAdd res
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
        v.lblAddTo hmem_add L)
    (h_add_in : ∀ (a b : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a
          (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
          InternalCC.RetAdd res
            (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
        v.lblAddTo hmem_add L) :
    FieldOps (L := L) (prog := prog) v lpoly llone :=
  { base with
    call_mul_by_2 := fun {k} hd {s a old R _post} ha hreg hmem hk =>
      step_call_owned hd (label?_eq_some_get hmem_m2 hl_m2)
        (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (by ecancel using hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (h_m2 a old (prog.toExecutable.addrOf (k + 1)) R _
            ⟨ha, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; ecancel using hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, _, hfm, hc, hrl, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            have hown := retcell_to_owned hm
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms (by ecancel using hown))
    call_add_to := fun {k} hd {s a b old R _post} ha hb hreg hmem hk =>
      step_call_owned hd (label?_eq_some_get hmem_add hl_add)
        (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (by ecancel using hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (h_add a b old (prog.toExecutable.addrOf (k + 1)) R _
            ⟨hb, ha, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; ecancel using hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, _, hfm, hc, hrl, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            have hown := retcell_to_owned hm
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms (by ecancel using hown))
    call_add_to_inplace := fun {k} hd {s a b R _post} ha hb hreg heq hmem hk =>
      step_call_owned hd (label?_eq_some_get hmem_add hl_add)
        (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec b ⋆ R)
        (by ecancel using hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (h_add_in a b (prog.toExecutable.addrOf (k + 1)) R _
            ⟨hb, heq, ha, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; ecancel using hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, _, hfm, hc, hrl, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            have hown := retcell_to_owned hm
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms (by ecancel using hown)) }

theorem affineFieldOpsNohw {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k_sf k_sub k_mul k_sqr : Nat} {lpoly llone : Int64}
    (hk_sf  : (prog.drop k_sf).take Asm.sub_fromq.length = Asm.sub_fromq)
    (hk_sub : (prog.drop k_sub).take Asm.subq.length = Asm.subq)
    (hk_mul : (prog.drop k_mul).take AsmB.mul_montq.length = AsmB.mul_montq)
    (hk_sqr : (prog.drop k_sqr).take AsmB.sqr_montq.length = AsmB.sqr_montq)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hllone : L.label? ".LONE_mont" = some llone)
    (hl_sf  : L.label? variantNohw.lblSubFrom = prog.toExecutable.labels.label? variantNohw.lblSubFrom := by rfl)
    (hl_sub : L.label? variantNohw.lblSub     = prog.toExecutable.labels.label? variantNohw.lblSub     := by rfl)
    (hl_mul : L.label? variantNohw.lblMulMont = prog.toExecutable.labels.label? variantNohw.lblMulMont := by rfl)
    (hl_sqr : L.label? variantNohw.lblSqrMont = prog.toExecutable.labels.label? variantNohw.lblSqrMont := by rfl) :
    AffineFieldOps (L := L) (prog := prog) variantNohw lpoly llone :=
  affineFieldOpsOfSpecs variantNohw lpoly llone hlpoly hllone
    (hmem_mul := Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk_mul rfl))
    hl_sf hl_sub hl_sqr hl_mul
    (fun a b old ra R => CallSpec.of_slice hk_sf (fun _ => FieldAddSub.sub_fromq_spec L a b old llone ra R hllone))
    (fun a b ra R => CallSpec.of_slice hk_sf (fun _ => FieldAddSub.sub_fromq_inplace_spec L a b llone ra R hllone))
    (fun a b old ra R => CallSpec.of_slice hk_sub (fun _ => FieldAddSub.subq_spec L a b old llone ra R hllone))
    (fun a b ra R => CallSpec.of_slice hk_sub (fun _ => FieldAddSub.subq_inplace_spec L a b llone ra R hllone))
    (fun a old ra R => CallSpec.of_slice hk_sqr (fun _ => FieldSqrMontNohw.sqr_montq_spec L a old lpoly ra R hlpoly))
    (fun a b old ra P R_poly R_a R_b R_write hlt =>
      CallSpec.of_slice
        (h := Kraken.Program.mem_labels_of_getElem? (j := 0) rfl)
        hk_mul
        (fun _ => CallSpec.cast AsmB.mul_montq_head.symm
          (CallSpec.of_label_cons
            (FieldMulMontNohw.mul_montq_body_core L a b old lpoly ra P R_poly R_a R_b R_write hlpoly hlt))))

theorem fieldOpsNohw {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k_m2 k_add k_sf k_sub k_mul k_sqr : Nat} {lpoly llone : Int64}
    (hk_m2  : (prog.drop k_m2).take Asm.mul_by_2q.length = Asm.mul_by_2q)
    (hk_add : (prog.drop k_add).take Asm.add_toq.length = Asm.add_toq)
    (hk_sf  : (prog.drop k_sf).take Asm.sub_fromq.length = Asm.sub_fromq)
    (hk_sub : (prog.drop k_sub).take Asm.subq.length = Asm.subq)
    (hk_mul : (prog.drop k_mul).take AsmB.mul_montq.length = AsmB.mul_montq)
    (hk_sqr : (prog.drop k_sqr).take AsmB.sqr_montq.length = AsmB.sqr_montq)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hllone : L.label? ".LONE_mont" = some llone)
    (hl_m2  : L.label? variantNohw.lblMulBy2  = prog.toExecutable.labels.label? variantNohw.lblMulBy2  := by rfl)
    (hl_add : L.label? variantNohw.lblAddTo   = prog.toExecutable.labels.label? variantNohw.lblAddTo   := by rfl)
    (hl_sf  : L.label? variantNohw.lblSubFrom = prog.toExecutable.labels.label? variantNohw.lblSubFrom := by rfl)
    (hl_sub : L.label? variantNohw.lblSub     = prog.toExecutable.labels.label? variantNohw.lblSub     := by rfl)
    (hl_mul : L.label? variantNohw.lblMulMont = prog.toExecutable.labels.label? variantNohw.lblMulMont := by rfl)
    (hl_sqr : L.label? variantNohw.lblSqrMont = prog.toExecutable.labels.label? variantNohw.lblSqrMont := by rfl) :
    FieldOps (L := L) (prog := prog) variantNohw lpoly llone :=
  fieldOpsOfSpecs variantNohw lpoly llone
    (affineFieldOpsNohw hk_sf hk_sub hk_mul hk_sqr hlpoly hllone hl_sf hl_sub hl_mul hl_sqr)
    hl_m2 hl_add
    (fun a old ra R => CallSpec.of_slice hk_m2 (fun _ => FieldAddSub.mul_by_2q_spec L a old lpoly ra R hlpoly))
    (fun a b old ra R => CallSpec.of_slice hk_add (fun _ => FieldAddSub.add_toq_spec L a b old lpoly ra R hlpoly))
    (fun a b ra R => CallSpec.of_slice hk_add (fun _ => FieldAddSub.add_toq_inplace_spec L a b lpoly ra R hlpoly))

theorem affineFieldOpsAdx {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k_sf k_sub k_mul k_sqr : Nat} {lpoly llone : Int64}
    (hk_sf  : (prog.drop k_sf).take Asm.sub_fromx.length = Asm.sub_fromx)
    (hk_sub : (prog.drop k_sub).take Asm.subx.length = Asm.subx)
    (hk_mul : (prog.drop k_mul).take AsmB.mul_montx.length = AsmB.mul_montx)
    (hk_sqr : (prog.drop k_sqr).take AsmB.sqr_montx.length = AsmB.sqr_montx)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hllone : L.label? ".LONE_mont" = some llone)
    (hl_sf  : L.label? variantAdx.lblSubFrom = prog.toExecutable.labels.label? variantAdx.lblSubFrom := by rfl)
    (hl_sub : L.label? variantAdx.lblSub     = prog.toExecutable.labels.label? variantAdx.lblSub     := by rfl)
    (hl_mul : L.label? variantAdx.lblMulMont = prog.toExecutable.labels.label? variantAdx.lblMulMont := by rfl)
    (hl_sqr : L.label? variantAdx.lblSqrMont = prog.toExecutable.labels.label? variantAdx.lblSqrMont := by rfl) :
    AffineFieldOps (L := L) (prog := prog) variantAdx lpoly llone :=
  affineFieldOpsOfSpecs variantAdx lpoly llone hlpoly hllone
    (hmem_mul := Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk_mul rfl))
    hl_sf hl_sub hl_sqr hl_mul
    (fun a b old ra R => CallSpec.of_slice hk_sf (fun _ => FieldAddSub.sub_fromx_spec L a b old llone ra R hllone))
    (fun a b ra R => CallSpec.of_slice hk_sf (fun _ => FieldAddSub.sub_fromx_inplace_spec L a b llone ra R hllone))
    (fun a b old ra R => CallSpec.of_slice hk_sub (fun _ => FieldAddSub.subx_spec L a b old llone ra R hllone))
    (fun a b ra R => CallSpec.of_slice hk_sub (fun _ => FieldAddSub.subx_inplace_spec L a b llone ra R hllone))
    (fun a old ra R => CallSpec.of_slice hk_sqr (fun _ => FieldSqrMontADX.sqr_montx_spec L a old lpoly ra R hlpoly))
    (fun a b old ra P R_poly R_a R_b R_write hlt =>
      CallSpec.of_slice
        (h := Kraken.Program.mem_labels_of_getElem? (j := 0) rfl)
        hk_mul
        (fun _ => CallSpec.cast AsmB.mul_montx_head.symm
          (CallSpec.of_label_cons
            (FieldMulMontADX.mul_montx_body_core L a b old lpoly ra P R_poly R_a R_b R_write hlpoly hlt))))

theorem fieldOpsAdx {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k_m2 k_add k_sf k_sub k_mul k_sqr : Nat} {lpoly llone : Int64}
    (hk_m2  : (prog.drop k_m2).take Asm.mul_by_2x.length = Asm.mul_by_2x)
    (hk_add : (prog.drop k_add).take Asm.add_tox.length = Asm.add_tox)
    (hk_sf  : (prog.drop k_sf).take Asm.sub_fromx.length = Asm.sub_fromx)
    (hk_sub : (prog.drop k_sub).take Asm.subx.length = Asm.subx)
    (hk_mul : (prog.drop k_mul).take AsmB.mul_montx.length = AsmB.mul_montx)
    (hk_sqr : (prog.drop k_sqr).take AsmB.sqr_montx.length = AsmB.sqr_montx)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hllone : L.label? ".LONE_mont" = some llone)
    (hl_m2  : L.label? variantAdx.lblMulBy2  = prog.toExecutable.labels.label? variantAdx.lblMulBy2  := by rfl)
    (hl_add : L.label? variantAdx.lblAddTo   = prog.toExecutable.labels.label? variantAdx.lblAddTo   := by rfl)
    (hl_sf  : L.label? variantAdx.lblSubFrom = prog.toExecutable.labels.label? variantAdx.lblSubFrom := by rfl)
    (hl_sub : L.label? variantAdx.lblSub     = prog.toExecutable.labels.label? variantAdx.lblSub     := by rfl)
    (hl_mul : L.label? variantAdx.lblMulMont = prog.toExecutable.labels.label? variantAdx.lblMulMont := by rfl)
    (hl_sqr : L.label? variantAdx.lblSqrMont = prog.toExecutable.labels.label? variantAdx.lblSqrMont := by rfl) :
    FieldOps (L := L) (prog := prog) variantAdx lpoly llone :=
  fieldOpsOfSpecs variantAdx lpoly llone
    (affineFieldOpsAdx hk_sf hk_sub hk_mul hk_sqr hlpoly hllone hl_sf hl_sub hl_mul hl_sqr)
    hl_m2 hl_add
    (fun a old ra R => CallSpec.of_slice hk_m2 (fun _ => FieldAddSub.mul_by_2x_spec L a old lpoly ra R hlpoly))
    (fun a b old ra R => CallSpec.of_slice hk_add (fun _ => FieldAddSub.add_tox_spec L a b old lpoly ra R hlpoly))
    (fun a b ra R => CallSpec.of_slice hk_add (fun _ => FieldAddSub.add_tox_inplace_spec L a b lpoly ra R hlpoly))

end P384.PointCommon
