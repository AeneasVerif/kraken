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
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.AvxRules

namespace P384.PointCommon

private theorem reg_addr_add' {_ : Kraken.Labels} (base : Reg64) (c1 c2 : Int64)
    (regs : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp _ ⟨.W64⟩
      ⟨some (.reg base), none, .add (.int64 c1) (.int64 c2)⟩
      regs p = regs.get64 base + (c1 + c2).toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, bv64_toAddressSize64, BitVec.signed]
  exact bv64_ofInt_add_disp (regs.get64 base) (c1 + c2)

theorem step_sub_ri {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sub (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst - imm.toBitVec), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  rw [get_low64, set_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  exact hk _

theorem step_add_ri {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.add (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst + imm.toBitVec), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  rw [get_low64, set_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  rw [BitVec.add_comm]
  exact hk _

theorem step_mov_rm_add {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64} {c1 c2 : Int64} {val : BitVec 64}
    {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c1) (.int64 c2)⟩))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + (c1 + c2).toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst val }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_add']
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    simpa only [MachineData.set, MachineData.setReg, set_low64, Effects.All] using hk)

theorem step_add_r_rip {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64} {lbl : Label} {laddr off : Int64}
    {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.add (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some .rip, none,
          .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩))))))
    (hlbl : prog.toExecutable.labels.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (val.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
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

theorem step_adc_r_rip {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64} {lbl : Label} {laddr off : Int64}
    {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some .rip, none,
          .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩))))))
    (hlbl : prog.toExecutable.labels.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (val.toNat : ℤ) + (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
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

theorem step_adc_ri {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (imm.toBitVec.toNat : ℤ) +
          (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, set_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  have h := adc64_cf_eq imm.toBitVec (s.regs.get64 dst) s.status.cf
  rw [Int.add_comm (imm.toBitVec.toNat : ℤ) ((s.regs.get64 dst).toNat : ℤ)] at h
  exact hk _ _ _ rfl h

theorem step_test_ri {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.test (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      st.zf = ((s.regs.get64 dst &&& imm.toBitVec) == 0#64) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, StatusFlags.from_result, Effects.All]
  intro _af
  rw [get_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  exact hk _ rfl

theorem step_test_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.test (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      st.zf = ((s.regs.get64 dst &&& s.regs.get64 src) == 0#64) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    StatusFlags.from_result, Effects.All]
  intro _af
  rw [get_low64, get_low64]
  exact hk _ rfl

theorem step_cmovz_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.cmovcc .z (.low dst .W64) (.reg (.low src .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (if s.status.zf then s.regs.get64 src else s.regs.get64 dst) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, CondCode.interp,
    MachineData.setReg]
  rw [Effects.All, get_low64, get_low64, set_low64]
  exact hk

theorem step_or_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.or (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      st.zf = ((s.regs.get64 dst ||| s.regs.get64 src) == 0#64) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst ||| s.regs.get64 src), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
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

theorem step_shrd_1 {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.shrd (.reg (.low dst .W64)) (.low src .W64) (.imm8 (.int64 1))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (st : StatusFlags),
      2 * v.toNat + (s.regs.get64 dst).toNat % 2 =
        (s.regs.get64 dst).toNat + 2 ^ 64 * ((s.regs.get64 src).toNat % 2) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, Width.bits,
    MachineData.set, MachineData.setReg, Effects.All]
  have hcnt : ((1 : Int64).toBitVec.take 8).toNat &&& 0x3f = 1 := by decide
  simp only [hcnt, beq_iff_eq, ↓reduceIte, Nat.reduceGT, Nat.reduceSub]
  intro _af
  rw [get_low64, get_low64, set_low64]
  exact hk _ _ (shrd1_toNat_eq _ _)

theorem step_jz_taken {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label} {tgt : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.jcc .z lbl))))
    (hlbl : prog.toExecutable.labels.label? lbl = some tgt)
    {s : MachineData} {post : @Post MachineState}
    (hzf : s.status.zf = true)
    (hk : Eventually (step1 prog.toExecutable) post ⟨s, tgt⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, CondCode.interp, hzf, ↓reduceIte,
    Effects.All, Kraken.Labels.label!_of_label? hlbl]
  exact hk

theorem step_jz_fallthrough {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.jcc .z lbl))))
    {s : MachineData} {post : @Post MachineState}
    (hzf : s.status.zf = false)
    (hk : Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, CondCode.interp, hzf,
    Bool.false_eq_true, ↓reduceIte]
  rw [Effects.All]
  exact hk

theorem step_byte_0x3e {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hd : prog[k]? = some (.word 1 (.int64 0x3e)))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  change (require_exec_access _ (fun _ => .done ⟨s, prog.toExecutable.addrOf (k + 1)⟩)).All _
  exact hk

theorem step_nopalign {prog : Program} [WellFormedLayout prog] {k : Nat} {al : Nat} {pad : Option Nat}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.nopalign al pad))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, Operation.interp, Effects.All] using hk

theorem step_load6_add_r {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Reg64} {c : Int64}
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 0)⟩))))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 8)⟩))))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8  .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 16)⟩))))))
    (h3 : prog[k + 3]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9  .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 24)⟩))))))
    (h4 : prog[k + 4]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 32)⟩))))))
    (h5 : prog[k + 5]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c) (.int64 40)⟩))))))
    (hne : base ≠ .r14 ∧ base ≠ .r15 ∧ base ≠ .r8 ∧ base ≠ .r9 ∧ base ≠ .r10 ∧ base ≠ .r11)
    {s : MachineData} {x : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Limbs6At (s.regs.get64 base + c.toBitVec) x ⋆ R)
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := (((((s.regs.set64 .r14 x.l0).set64 .r15 x.l1).set64 .r8 x.l2).set64
          .r9 x.l3).set64 .r10 x.l4).set64 .r11 x.l5 },
       prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a := s.regs.get64 base + c.toBitVec
  have hadd (d : Int64) (dv : BitVec 64) (hd : d.toBitVec = dv) :
      s.regs.get64 base + (c + d).toBitVec = a + dv := by
    simp only [a, Int64.toBitVec_add, BitVec.add_assoc, hd]
  have hm : s.dmem =⋆ Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆ Word64At (a + 16#64) x.l2 ⋆
      Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R := by
    dsimp only [Limbs6At] at hmem; exact sep_mp (by sep_ac) hmem
  rcases hne with ⟨n0, n1, n2, n3, n4, _⟩
  refine step_mov_rm_add h0 (val := x.l0) (R := Word64At (a + 8#64) x.l1 ⋆ Word64At (a + 16#64) x.l2 ⋆
    Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by rw [hadd 0 0#64 rfl, BitVec.add_zero]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h1 (val := x.l1) (R := Word64At a x.l0 ⋆ Word64At (a + 16#64) x.l2 ⋆
    Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n0.symm, hadd 8 8#64 rfl]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h2 (val := x.l2) (R := Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
    Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 16 16#64 rfl]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h3 (val := x.l3) (R := Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
    Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n2.symm, get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 24 24#64 rfl]
        exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h4 (val := x.l4) (R := Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
    Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n3.symm, get64_set64_ne _ n2.symm, get64_set64_ne _ n1.symm,
          get64_set64_ne _ n0.symm, hadd 32 32#64 rfl]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h5 (val := x.l5) (R := Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
    Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n4.symm, get64_set64_ne _ n3.symm, get64_set64_ne _ n2.symm,
          get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 40 40#64 rfl]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  exact hk

theorem step_load6_add_l {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Reg64} {c : Int64}
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 0) (.int64 c)⟩))))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 8) (.int64 c)⟩))))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8  .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 16) (.int64 c)⟩))))))
    (h3 : prog[k + 3]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9  .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 24) (.int64 c)⟩))))))
    (h4 : prog[k + 4]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 32) (.int64 c)⟩))))))
    (h5 : prog[k + 5]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 40) (.int64 c)⟩))))))
    (hne : base ≠ .r14 ∧ base ≠ .r15 ∧ base ≠ .r8 ∧ base ≠ .r9 ∧ base ≠ .r10 ∧ base ≠ .r11)
    {s : MachineData} {x : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Limbs6At (s.regs.get64 base + c.toBitVec) x ⋆ R)
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := (((((s.regs.set64 .r14 x.l0).set64 .r15 x.l1).set64 .r8 x.l2).set64
          .r9 x.l3).set64 .r10 x.l4).set64 .r11 x.l5 },
       prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a := s.regs.get64 base + c.toBitVec
  have hadd (d : Int64) (dv : BitVec 64) (hd : d.toBitVec = dv) :
      s.regs.get64 base + (d + c).toBitVec = a + dv := by
    simp only [a, Int64.toBitVec_add, BitVec.add_assoc, hd, BitVec.add_comm dv c.toBitVec]
  have hm : s.dmem =⋆ Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆ Word64At (a + 16#64) x.l2 ⋆
      Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R := by
    dsimp only [Limbs6At] at hmem; exact sep_mp (by sep_ac) hmem
  rcases hne with ⟨n0, n1, n2, n3, n4, _⟩
  refine step_mov_rm_add h0 (val := x.l0) (R := Word64At (a + 8#64) x.l1 ⋆ Word64At (a + 16#64) x.l2 ⋆
    Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by rw [hadd 0 0#64 rfl, BitVec.add_zero]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h1 (val := x.l1) (R := Word64At a x.l0 ⋆ Word64At (a + 16#64) x.l2 ⋆
    Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n0.symm, hadd 8 8#64 rfl]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h2 (val := x.l2) (R := Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
    Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 16 16#64 rfl]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h3 (val := x.l3) (R := Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
    Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n2.symm, get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 24 24#64 rfl]
        exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h4 (val := x.l4) (R := Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
    Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 40#64) x.l5 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n3.symm, get64_set64_ne _ n2.symm, get64_set64_ne _ n1.symm,
          get64_set64_ne _ n0.symm, hadd 32 32#64 rfl]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rm_add h5 (val := x.l5) (R := Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
    Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ R)
    (by dsimp only; rw [get64_set64_ne _ n4.symm, get64_set64_ne _ n3.symm, get64_set64_ne _ n2.symm,
          get64_set64_ne _ n1.symm, get64_set64_ne _ n0.symm, hadd 40 40#64 rfl]; exact sep_mp (by sep_ac) hm) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  exact hk

theorem regLimbs_set6 (regs : Reg64s) (x : Limbs6) :
    RegLimbs ((((((regs.set64 .r14 x.l0).set64 .r15 x.l1).set64 .r8 x.l2).set64
      .r9 x.l3).set64 .r10 x.l4).set64 .r11 x.l5) = x := by
  cases x; rfl

theorem step_copy48_u_to_a {prog : Program} [WellFormedLayout prog] {k : Nat} {src : Reg64} {so db doff : Int64}
    (h0 : prog[k + 0]? = some (.instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm0)) (.mem ⟨some (.reg src), none, .int64 so⟩)))))
    (h1 : prog[k + 1]? = some (.instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm1)) (.mem ⟨some (.reg src), none, .int64 (so + 16)⟩)))))
    (h2 : prog[k + 2]? = some (.instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm2)) (.mem ⟨some (.reg src), none, .int64 (so + 32)⟩)))))
    (h3 : prog[k + 3]? = some (.instr (.avx .W64 .W128 (.movdqa (.mem ⟨some (.reg .rsp), none, .add (.int64 db) (.int64 doff)⟩) (.avx (.xmm .mm0))))))
    (h4 : prog[k + 4]? = some (.instr (.avx .W64 .W128 (.movdqa (.mem ⟨some (.reg .rsp), none, .add (.int64 db) (.int64 (doff + 16))⟩) (.avx (.xmm .mm1))))))
    (h5 : prog[k + 5]? = some (.instr (.avx .W64 .W128 (.movdqa (.mem ⟨some (.reg .rsp), none, .add (.int64 db) (.int64 (doff + 32))⟩) (.avx (.xmm .mm2))))))
    {s : MachineData} {x old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (halign : (s.regs.rsp.toBitVec + (db + doff).toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Limbs6At (s.regs.get64 src + so.toBitVec) x ⋆
      Limbs6At (s.regs.rsp.toBitVec + (db + doff).toBitVec) old ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Limbs6At (s.regs.get64 src + so.toBitVec) x ⋆
        Limbs6At (s.regs.rsp.toBitVec + (db + doff).toBitVec) x ⋆ R) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with
            zmms := ((s.zmms.setLegacy (.xmm .mm0) (x.l1 ++ x.l0)).setLegacy
              (.xmm .mm1) (x.l3 ++ x.l2)).setLegacy (.xmm .mm2) (x.l5 ++ x.l4),
            dmem := m' },
         prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let sa := s.regs.get64 src + so.toBitVec
  let da := s.regs.rsp.toBitVec + (db + doff).toBitVec
  have hsa16 : s.regs.get64 src + (so + 16).toBitVec = sa + 16#64 := by
    simp only [sa, Int64.toBitVec_add, BitVec.add_assoc]; rfl
  have hsa32 : s.regs.get64 src + (so + 32).toBitVec = sa + 32#64 := by
    simp only [sa, Int64.toBitVec_add, BitVec.add_assoc]; rfl
  have hda16 : s.regs.rsp.toBitVec + (db + (doff + 16)).toBitVec = da + 16#64 := by
    simp only [da, Int64.toBitVec_add, BitVec.add_assoc]; rfl
  have hda32 : s.regs.rsp.toBitVec + (db + (doff + 32)).toBitVec = da + 32#64 := by
    simp only [da, Int64.toBitVec_add, BitVec.add_assoc]; rfl
  rw [limbs6At_eq_word128x3 sa x, limbs6At_eq_word128x3 da old] at hmem
  let F := Word128At sa (x.l1 ++ x.l0) ⋆ Word128At (sa + 16#64) (x.l3 ++ x.l2) ⋆
           Word128At (sa + 32#64) (x.l5 ++ x.l4) ⋆ R
  refine step_movdqu_rm h0 (val := x.l1 ++ x.l0)
    (R := Word128At (sa + 16#64) (x.l3 ++ x.l2) ⋆ Word128At (sa + 32#64) (x.l5 ++ x.l4) ⋆
      Word128At da (old.l1 ++ old.l0) ⋆ Word128At (da + 16#64) (old.l3 ++ old.l2) ⋆
      Word128At (da + 32#64) (old.l5 ++ old.l4) ⋆ R)
    (sep_mp (by sep_ac) hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_rm h1 (val := x.l3 ++ x.l2)
    (R := Word128At sa (x.l1 ++ x.l0) ⋆ Word128At (sa + 32#64) (x.l5 ++ x.l4) ⋆
      Word128At da (old.l1 ++ old.l0) ⋆ Word128At (da + 16#64) (old.l3 ++ old.l2) ⋆
      Word128At (da + 32#64) (old.l5 ++ old.l4) ⋆ R)
    (by dsimp only; rw [hsa16]; exact sep_mp (by sep_ac) hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_rm h2 (val := x.l5 ++ x.l4)
    (R := Word128At sa (x.l1 ++ x.l0) ⋆ Word128At (sa + 16#64) (x.l3 ++ x.l2) ⋆
      Word128At da (old.l1 ++ old.l0) ⋆ Word128At (da + 16#64) (old.l3 ++ old.l2) ⋆
      Word128At (da + 32#64) (old.l5 ++ old.l4) ⋆ R)
    (by dsimp only; rw [hsa32]; exact sep_mp (by sep_ac) hmem) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_mr_add h3 (old := old.l1 ++ old.l0)
    (R := Word128At (da + 16#64) (old.l3 ++ old.l2) ⋆ Word128At (da + 32#64) (old.l5 ++ old.l4) ⋆ F)
    halign (by dsimp only [Reg64s.get64, F, da]; exact sep_mp (by sep_ac) hmem) fun m0 hm0 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm0 ⊢
  have hz0 : (((s.zmms.setLegacy (.xmm .mm0) (x.l1 ++ x.l0)).setLegacy
      (.xmm .mm1) (x.l3 ++ x.l2)).setLegacy (.xmm .mm2) (x.l5 ++ x.l4)).get (.xmm .mm0) =
      x.l1 ++ x.l0 := by
    dsimp only [RegZmms.get, RegZmms.setLegacy, RegZmms.set512, RegZmms.get512,
      AvxReg.base, AvxWidth.bits]; exact take128_replaceLow128 _ _
  have hz1 : (((s.zmms.setLegacy (.xmm .mm0) (x.l1 ++ x.l0)).setLegacy
      (.xmm .mm1) (x.l3 ++ x.l2)).setLegacy (.xmm .mm2) (x.l5 ++ x.l4)).get (.xmm .mm1) =
      x.l3 ++ x.l2 := by
    dsimp only [RegZmms.get, RegZmms.setLegacy, RegZmms.set512, RegZmms.get512,
      AvxReg.base, AvxWidth.bits]; exact take128_replaceLow128 _ _
  have hz2 : (((s.zmms.setLegacy (.xmm .mm0) (x.l1 ++ x.l0)).setLegacy
      (.xmm .mm1) (x.l3 ++ x.l2)).setLegacy (.xmm .mm2) (x.l5 ++ x.l4)).get (.xmm .mm2) =
      x.l5 ++ x.l4 := by
    dsimp only [RegZmms.get, RegZmms.setLegacy, RegZmms.set512, RegZmms.get512,
      AvxReg.base, AvxWidth.bits]; exact take128_replaceLow128 _ _
  rw [hz0] at hm0
  refine step_movdqa_mr_add h4 (old := old.l3 ++ old.l2)
    (R := Word128At da (x.l1 ++ x.l0) ⋆ Word128At (da + 32#64) (old.l5 ++ old.l4) ⋆ F)
    (by dsimp only [Reg64s.get64]; rw [hda16]; exact aligned16_add halign (by decide))
    (by dsimp only [Reg64s.get64]; rw [hda16]; exact sep_mp (by dsimp only [da]; sep_ac) hm0) fun m1 hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  dsimp only [Reg64s.get64] at hm1; rw [hda16, hz1] at hm1
  refine step_movdqa_mr_add h5 (old := old.l5 ++ old.l4)
    (R := Word128At da (x.l1 ++ x.l0) ⋆ Word128At (da + 16#64) (x.l3 ++ x.l2) ⋆ F)
    (by dsimp only [Reg64s.get64]; rw [hda32]; exact aligned16_add halign (by decide))
    (by dsimp only [Reg64s.get64]; rw [hda32]; exact sep_mp (by dsimp only [da]; sep_ac) hm1) fun m2 hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  dsimp only [Reg64s.get64] at hm2; rw [hda32, hz2] at hm2
  refine hk m2 ?_
  rw [limbs6At_eq_word128x3 sa x, limbs6At_eq_word128x3 da x]
  dsimp only [F] at hm2
  exact sep_mp (by sep_ac) hm2

private def regMmIdx' : RegMm → Nat
  | .mm0  => 0  | .mm1  => 1  | .mm2  => 2  | .mm3  => 3
  | .mm4  => 4  | .mm5  => 5  | .mm6  => 6  | .mm7  => 7
  | .mm8  => 8  | .mm9  => 9  | .mm10 => 10 | .mm11 => 11
  | .mm12 => 12 | .mm13 => 13 | .mm14 => 14 | .mm15 => 15
  | .mm16 => 16 | .mm17 => 17 | .mm18 => 18 | .mm19 => 19
  | .mm20 => 20 | .mm21 => 21 | .mm22 => 22 | .mm23 => 23
  | .mm24 => 24 | .mm25 => 25 | .mm26 => 26 | .mm27 => 27
  | .mm28 => 28 | .mm29 => 29 | .mm30 => 30 | .mm31 => 31

private def regMmOfIdx' : Nat → RegMm
  | 0  => .mm0  | 1  => .mm1  | 2  => .mm2  | 3  => .mm3
  | 4  => .mm4  | 5  => .mm5  | 6  => .mm6  | 7  => .mm7
  | 8  => .mm8  | 9  => .mm9  | 10 => .mm10 | 11 => .mm11
  | 12 => .mm12 | 13 => .mm13 | 14 => .mm14 | 15 => .mm15
  | 16 => .mm16 | 17 => .mm17 | 18 => .mm18 | 19 => .mm19
  | 20 => .mm20 | 21 => .mm21 | 22 => .mm22 | 23 => .mm23
  | 24 => .mm24 | 25 => .mm25 | 26 => .mm26 | 27 => .mm27
  | 28 => .mm28 | 29 => .mm29 | 30 => .mm30 | _  => .mm31

private theorem regMmOfIdx'_regMmIdx' (r : RegMm) : regMmOfIdx' (regMmIdx' r) = r := by
  cases r <;> rfl

private theorem regMmIdx'_inj {r r' : RegMm} (h : regMmIdx' r = regMmIdx' r') : r = r' := by
  have h' := congrArg regMmOfIdx' h
  rwa [regMmOfIdx'_regMmIdx', regMmOfIdx'_regMmIdx'] at h'

private def regZmmsOfFun' (f : RegMm → BitVec 512) : RegZmms :=
  ⟨f .mm0,  f .mm1,  f .mm2,  f .mm3,  f .mm4,  f .mm5,  f .mm6,  f .mm7,
   f .mm8,  f .mm9,  f .mm10, f .mm11, f .mm12, f .mm13, f .mm14, f .mm15,
   f .mm16, f .mm17, f .mm18, f .mm19, f .mm20, f .mm21, f .mm22, f .mm23,
   f .mm24, f .mm25, f .mm26, f .mm27, f .mm28, f .mm29, f .mm30, f .mm31⟩

private theorem get512_regZmmsOfFun' (f : RegMm → BitVec 512) (r : RegMm) :
    (regZmmsOfFun' f).get512 r = f r := by
  cases r <;> rfl

private theorem set512_eq_regZmmsOfFun' (z : RegZmms) (r : RegMm) (v : BitVec 512) :
    z.set512 r v = regZmmsOfFun' (fun r' => cond (Nat.beq (regMmIdx' r') (regMmIdx' r)) v (z.get512 r')) := by
  cases r <;> rfl

private theorem get512_set512_ne' (z : RegZmms) {r1 r2 : RegMm} (h : r1 ≠ r2) (v : BitVec 512) :
    (z.set512 r1 v).get512 r2 = z.get512 r2 := by
  rw [set512_eq_regZmmsOfFun', get512_regZmmsOfFun']
  have hne : Nat.beq (regMmIdx' r2) (regMmIdx' r1) = false := by
    cases hb : Nat.beq (regMmIdx' r2) (regMmIdx' r1)
    · rfl
    · exact absurd (regMmIdx'_inj (Nat.eq_of_beq_eq_true hb)).symm h
  rw [hne]
  rfl

theorem get_xmm_setLegacy_ne' (z : RegZmms) {r1 r2 : RegMm} (h : r1 ≠ r2) (v : BitVec 128) :
    (z.setLegacy (.xmm r1) v).get (.xmm r2) = z.get (.xmm r2) := by
  dsimp only [RegZmms.get, RegZmms.setLegacy, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne' _ h]

theorem step_sse_is_zero_mask {prog : Program} [WellFormedLayout prog] {k : Nat} {r : RegMm} (hr : r = .mm4 ∨ r = .mm5)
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
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 7)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  have hr3 : r ≠ .mm3 := by rcases hr with rfl | rfl <;> decide
  refine step_pshufd_ri h0 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z1 := (s.zmms.setLegacy (.xmm .mm3) _).setLegacy (.xmm r) _
  have hz1_r : z1.get (.xmm r) = v ||| BitVec.shuffleDwords v ((0xb1 : Int64).toBitVec.take 8) := by
    dsimp only [z1]
    rw [get_xmm_setLegacy_self, get_xmm_setLegacy_ne' _ hr3.symm, get_xmm_setLegacy_self, hv]
  have hz1_o : ∀ r' : RegMm, r' ≠ r → r' ≠ .mm3 → z1.get (.xmm r') = s.zmms.get (.xmm r') := by
    intro r' h1' h2'; dsimp only [z1]
    rw [get_xmm_setLegacy_ne' _ h1'.symm, get_xmm_setLegacy_ne' _ h2'.symm]
  clear_value z1
  refine step_pshufd_ri h2 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h3 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z2 := (z1.setLegacy (.xmm .mm3) _).setLegacy (.xmm r) _
  let v1 := v ||| BitVec.shuffleDwords v ((0xb1 : Int64).toBitVec.take 8)
  have hz2_r : z2.get (.xmm r) = v1 ||| BitVec.shuffleDwords v1 ((0x1e : Int64).toBitVec.take 8) := by
    dsimp only [z2, v1]
    rw [get_xmm_setLegacy_self, get_xmm_setLegacy_ne' _ hr3.symm, get_xmm_setLegacy_self, hz1_r]
  have hz2_o : ∀ r' : RegMm, r' ≠ r → r' ≠ .mm3 → z2.get (.xmm r') = s.zmms.get (.xmm r') := by
    intro r' h1' h2'; dsimp only [z2]
    rw [get_xmm_setLegacy_ne' _ h1'.symm, get_xmm_setLegacy_ne' _ h2'.symm, hz1_o r' h1' h2']
  clear_value z2
  refine step_pxor_self h4 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pcmpeqd_rr h5 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pshufd_ri h6 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk _ ?_ ?_
  · rw [get_xmm_setLegacy_self, get_xmm_setLegacy_self, get_xmm_setLegacy_ne' _ hr3.symm,
        get_xmm_setLegacy_self, hz2_r]
    exact sse_is_zero_mask_eq v
  · intro r' h1' h2'
    rw [get_xmm_setLegacy_ne' _ h1'.symm, get_xmm_setLegacy_ne' _ h1'.symm,
        get_xmm_setLegacy_ne' _ h2'.symm, hz2_o r' h1' h2']

theorem step_ct_select128_mem {prog : Program} [WellFormedLayout prog] {k : Nat}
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
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z', dmem := m' }, prog.toExecutable.addrOf (k + 11)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a3 := s.regs.rsp.toBitVec + (d3 + off).toBitVec
  let a2 := s.regs.rsp.toBitVec + (d2 + off).toBitVec
  let a1 := s.regs.rsp.toBitVec + (d1 + off).toBitVec
  let ao := s.regs.rdi.toBitVec + (dout + off).toBitVec
  refine step_movdqa_rr h0 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_rr h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pandn_rm_add h2 (val := v3) (R := Word128At a2 v2 ⋆ Word128At a1 v1 ⋆ Word128At ao old ⋆ R)
    ha3 (by dsimp only [Reg64s.get64, a2, a1, ao]; exact sep_mp (by sep_ac) hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pand_rm_add h3 (val := v2) (R := Word128At a3 v3 ⋆ Word128At a1 v1 ⋆ Word128At ao old ⋆ R)
    ha2 (by dsimp only [Reg64s.get64, a3, a1, ao]; exact sep_mp (by sep_ac) hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h4 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z1 := ((((s.zmms.setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _
  have hz1_1 : z1.get (.xmm .mm1) = (if c1 then v2 else v3) := by
    dsimp only [z1]
    rw [get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm1), get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm5),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0), get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0), get_xmm_setLegacy_self,
        hm5, ct_select128]
  have hz1_4 : z1.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z1]
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), hm4]
  have hz1_5 : z1.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z1]
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), hm5]
  clear_value z1
  refine step_movdqa_rr h5 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pandn_rr h6 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_rr h7 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pand_rm_add h8 (val := v1) (R := Word128At a3 v3 ⋆ Word128At a2 v2 ⋆ Word128At ao old ⋆ R)
    ha1 (by dsimp only [Reg64s.get64, a3, a2, ao]; exact sep_mp (by sep_ac) hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h9 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z2 := ((((z1.setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _
  have hz2_1 : z2.get (.xmm .mm1) = (if c2 then v1 else if c1 then v2 else v3) := by
    dsimp only [z2]
    rw [get_xmm_setLegacy_self, get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm4),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm4),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0),
        get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm1),
        hz1_4, hz1_1, ct_select128]
  have hz2_4 : z2.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z2]
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), hz1_4]
  have hz2_5 : z2.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z2]
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), hz1_5]
  clear_value z2
  refine step_movdqu_mr_add h10 (old := old)
    (R := Word128At a3 v3 ⋆ Word128At a2 v2 ⋆ Word128At a1 v1 ⋆ R)
    (by dsimp only [Reg64s.get64, a3, a2, a1]; exact sep_mp (by sep_ac) hmem) fun m' hm' => ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk z2 m' hz2_5 hz2_4 ?_
  dsimp only [Reg64s.get64, a3, a2, a1] at hm'
  rw [hz2_1] at hm'
  exact sep_mp (by sep_ac) hm'

theorem step_ct_select128_rip {prog : Program} [WellFormedLayout prog] {k : Nat}
    {lbl : Label} {laddr d3 d1 dout off : Int64}
    (hlbl : prog.toExecutable.labels.label? lbl = some laddr)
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
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z', dmem := m' }, prog.toExecutable.addrOf (k + 11)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a3 := s.regs.rsp.toBitVec + (d3 + off).toBitVec
  let a2 := laddr.toBitVec + off.toBitVec
  let a1 := s.regs.rsp.toBitVec + (d1 + off).toBitVec
  let ao := s.regs.rdi.toBitVec + (dout + off).toBitVec
  refine step_movdqa_rr h0 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_rr h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pandn_rm_add h2 (val := v3) (R := Word128At a2 v2 ⋆ Word128At a1 v1 ⋆ Word128At ao old ⋆ R)
    ha3 (by dsimp only [Reg64s.get64, a2, a1, ao]; exact sep_mp (by sep_ac) hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pand_r_rip_off h3 hlbl ha2 (val := v2) (R := Word128At a3 v3 ⋆ Word128At a1 v1 ⋆ Word128At ao old ⋆ R)
    (by dsimp only [Reg64s.get64, a3, a1, ao]; exact sep_mp (by sep_ac) hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h4 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z1 := ((((s.zmms.setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _
  have hz1_1 : z1.get (.xmm .mm1) = (if c1 then v2 else v3) := by
    dsimp only [z1]
    rw [get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm1), get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm5),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0), get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0), get_xmm_setLegacy_self,
        hm5, ct_select128]
  have hz1_4 : z1.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z1]
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), hm4]
  have hz1_5 : z1.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z1]
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), hm5]
  clear_value z1
  refine step_movdqa_rr h5 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pandn_rr h6 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_rr h7 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pand_rm_add h8 (val := v1) (R := Word128At a3 v3 ⋆ Word128At a2 v2 ⋆ Word128At ao old ⋆ R)
    ha1 (by dsimp only [Reg64s.get64, a3, a2, ao]; exact sep_mp (by sep_ac) hmem) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h9 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  set z2 := ((((z1.setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm0) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _).setLegacy (.xmm .mm1) _
  have hz2_1 : z2.get (.xmm .mm1) = (if c2 then v1 else if c1 then v2 else v3) := by
    dsimp only [z2]
    rw [get_xmm_setLegacy_self, get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm4),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm4),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0),
        get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm1),
        hz1_4, hz1_1, ct_select128]
  have hz2_4 : z2.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z2]
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), hz1_4]
  have hz2_5 : z2.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [z2]
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), hz1_5]
  clear_value z2
  refine step_movdqu_mr_add h10 (old := old)
    (R := Word128At a3 v3 ⋆ Word128At a2 v2 ⋆ Word128At a1 v1 ⋆ R)
    (by dsimp only [Reg64s.get64, a3, a2, a1]; exact sep_mp (by sep_ac) hmem) fun m' hm' => ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk z2 m' hz2_5 hz2_4 ?_
  dsimp only [Reg64s.get64, a3, a2, a1] at hm'
  rw [hz2_1] at hm'
  exact sep_mp (by sep_ac) hm'

def inlineMulBy2Prog : Program := Asm.mul_by_2q.tail.take 27

private theorem inlineMulBy2_len : inlineMulBy2Prog.length = 27 := rfl

theorem step_inline_mul_by_2 {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : inlineMulBy2Prog.IsInfixAt prog k)
    {lpoly : Int64} (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    {s : MachineData} {a : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (ha : a.Canonical)
    (hreg : RegLimbs s.regs = a)
    (hmem : s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R)
    (hcont : ∀ (res : Limbs6) (g : Reg64s) (st' : StatusFlags),
      res.Canonical → res.toFp = 2 * a.toFp → res.toFpMont = 2 * a.toFpMont →
      RegLimbs g = res → g.rsp = s.regs.rsp →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := g, status := st' }, prog.toExecutable.addrOf (k + 27)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hs0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have hs1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have hs2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have hs3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have hs4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have hs5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  have hstep := fun (i : Nat) (hi : i < 27) d (hd : inlineMulBy2Prog[i] = d) =>
    List.IsInfixAt.getElem?_eq hk (by rw [inlineMulBy2_len]; exact hi) hd
  have hpoly_s : s.dmem =⋆ Word64At lpoly.toBitVec Limbs6.Lpoly.l0 ⋆
      Word64At (lpoly.toBitVec + 8#64) Limbs6.Lpoly.l1 ⋆
      Word64At (lpoly.toBitVec + 16#64) Limbs6.Lpoly.l2 ⋆
      Word64At (lpoly.toBitVec + 24#64) Limbs6.Lpoly.l3 ⋆
      Word64At (lpoly.toBitVec + 32#64) Limbs6.Lpoly.l4 ⋆
      Word64At (lpoly.toBitVec + 40#64) Limbs6.Lpoly.l5 ⋆ R := by
    dsimp only [LpolyAt, Limbs6At] at hmem; exact sep_mp (by sep_ac) hmem
  refine step_xor_self (hstep 0 (by omega) _ rfl) ?_; intro _ _
  refine step_add_rr (hstep 1 (by omega) _ rfl) ?_; intro u0 c0 _ hc0 hu0; dsimp only
  refine step_adc_rr (hstep 2 (by omega) _ rfl) ?_; intro u1 c1 _ hc1 hu1; dsimp only
  refine step_adc_rr (hstep 3 (by omega) _ rfl) ?_; intro u2 c2 _ hc2 hu2; dsimp only
  refine step_adc_rr (hstep 4 (by omega) _ rfl) ?_; intro u3 c3 _ hc3 hu3; dsimp only
  refine step_adc_rr (hstep 5 (by omega) _ rfl) ?_; intro u4 c4 _ hc4 hu4; dsimp only
  refine step_adc_rr (hstep 6 (by omega) _ rfl) ?_; intro u5 c5 _ hc5 hu5; dsimp only
  refine step_adc_r_zero_of_zero (hstep 7 (by omega) _ rfl) rfl ?_; intro _; dsimp only
  dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hu0 hu1 hu2 hu3 hu4 hu5
  rw [hs0] at hu0; rw [hs1, hc0] at hu1; rw [hs2, hc1] at hu2
  rw [hs3, hc2] at hu3; rw [hs4, hc3] at hu4; rw [hs5, hc4] at hu5
  let u : Limbs6 := ⟨u0, u1, u2, u3, u4, u5⟩
  have hu_eq : (u.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (a.toNat : ℤ) :=
    add6_telescope hu0 hu1 hu2 hu3 hu4 hu5
  refine step_mov_rr (hstep 8 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_sub_r_rip (hstep 9 (by omega) _ rfl) hlpoly (val := Limbs6.Lpoly.l0)
    (R := Word64At (lpoly.toBitVec + 8#64) Limbs6.Lpoly.l1 ⋆
      Word64At (lpoly.toBitVec + 16#64) Limbs6.Lpoly.l2 ⋆
      Word64At (lpoly.toBitVec + 24#64) Limbs6.Lpoly.l3 ⋆
      Word64At (lpoly.toBitVec + 32#64) Limbs6.Lpoly.l4 ⋆
      Word64At (lpoly.toBitVec + 40#64) Limbs6.Lpoly.l5 ⋆ R)
    (by rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact sep_mp (by sep_ac) hpoly_s) ?_
  intro t0 b0 _ hb0 ht0; dsimp only
  refine step_mov_rr (hstep 10 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_sbb_r_rip (hstep 11 (by omega) _ rfl) hlpoly (val := Limbs6.Lpoly.l1)
    (R := Word64At lpoly.toBitVec Limbs6.Lpoly.l0 ⋆
      Word64At (lpoly.toBitVec + 16#64) Limbs6.Lpoly.l2 ⋆
      Word64At (lpoly.toBitVec + 24#64) Limbs6.Lpoly.l3 ⋆
      Word64At (lpoly.toBitVec + 32#64) Limbs6.Lpoly.l4 ⋆
      Word64At (lpoly.toBitVec + 40#64) Limbs6.Lpoly.l5 ⋆ R)
    (by rw [show (8 : Int64).toBitVec = 8#64 from rfl]; exact sep_mp (by sep_ac) hpoly_s) ?_
  intro t1 b1 _ hb1 ht1; dsimp only
  refine step_mov_rr (hstep 12 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_sbb_r_rip (hstep 13 (by omega) _ rfl) hlpoly (val := Limbs6.Lpoly.l2)
    (R := Word64At lpoly.toBitVec Limbs6.Lpoly.l0 ⋆
      Word64At (lpoly.toBitVec + 8#64) Limbs6.Lpoly.l1 ⋆
      Word64At (lpoly.toBitVec + 24#64) Limbs6.Lpoly.l3 ⋆
      Word64At (lpoly.toBitVec + 32#64) Limbs6.Lpoly.l4 ⋆
      Word64At (lpoly.toBitVec + 40#64) Limbs6.Lpoly.l5 ⋆ R)
    (by rw [show (16 : Int64).toBitVec = 16#64 from rfl]; exact sep_mp (by sep_ac) hpoly_s) ?_
  intro t2 b2 _ hb2 ht2; dsimp only
  refine step_mov_rr (hstep 14 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_sbb_ri (hstep 15 (by omega) _ rfl) ?_; intro t3 b3 _ hb3 ht3; dsimp only
  refine step_mov_rr (hstep 16 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_sbb_ri (hstep 17 (by omega) _ rfl) ?_; intro t4 b4 _ hb4 ht4; dsimp only
  refine step_mov_rr (hstep 18 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_sbb_ri (hstep 19 (by omega) _ rfl) ?_; intro t5 b5 _ hb5 ht5; dsimp only
  refine step_sbb_bit_zero (hstep 20 (by omega) _ rfl) (c1 := c5) (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hc5]) ?_
  intro _ stf hcf; dsimp only
  refine step_cmovc_rr (hstep 21 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovc_rr (hstep 22 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovc_rr (hstep 23 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovc_rr (hstep 24 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovc_rr (hstep 25 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovc_rr (hstep 26 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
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
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hcont res _ _ hres_can hres_fp hres_fm ?_ rfl
  dsimp only [RegLimbs, Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, res, u, t]
  rw [hcf]; cases (!c5 && b5) <;> rfl

def inlineDivBy2Prog : Program := (AsmE.point_double_nohw.drop 80).take 35

private theorem inlineDivBy2_len : inlineDivBy2Prog.length = 35 := rfl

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

theorem step_inline_div_by_2_store {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : inlineDivBy2Prog.IsInfixAt prog k)
    {lpoly : Int64} (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    {s : MachineData} {a old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (ha : a.Canonical)
    (hreg : RegLimbs s.regs = a)
    (hmem : s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
    (hcont : ∀ (res : Limbs6) (g : Reg64s) (st' : StatusFlags) (m' : DataMem),
      res.Canonical → 2 * res.toFp = a.toFp → 2 * res.toFpMont = a.toFpMont →
      RegLimbs g = res → g.rsp = s.regs.rsp → g.rdi = s.regs.rdi →
      (m' =⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := g, status := st', dmem := m' }, prog.toExecutable.addrOf (k + 35)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hs0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have hs1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have hs2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have hs3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have hs4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have hs5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  have hstep := fun (i : Nat) (hi : i < 35) d (hd : inlineDivBy2Prog[i] = d) =>
    List.IsInfixAt.getElem?_eq hk (by rw [inlineDivBy2_len]; exact hi) hd
  have hpoly_s : s.dmem =⋆ Word64At lpoly.toBitVec Limbs6.Lpoly.l0 ⋆
      Word64At (lpoly.toBitVec + 8#64) Limbs6.Lpoly.l1 ⋆
      Word64At (lpoly.toBitVec + 16#64) Limbs6.Lpoly.l2 ⋆
      Word64At (lpoly.toBitVec + 24#64) Limbs6.Lpoly.l3 ⋆
      Word64At (lpoly.toBitVec + 32#64) Limbs6.Lpoly.l4 ⋆
      Word64At (lpoly.toBitVec + 40#64) Limbs6.Lpoly.l5 ⋆
      Limbs6At s.regs.rdi.toBitVec old ⋆ R := by
    have hm' := hmem
    rw [LpolyAt, Limbs6At] at hm'
    exact sep_mp (by sep_ac) hm'
  refine step_xor_self (hstep 0 (by omega) _ rfl) ?_; intro _ _
  refine step_mov_rr (hstep 1 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_add_r_rip (hstep 2 (by omega) _ rfl) hlpoly (val := Limbs6.Lpoly.l0)
    (R := Word64At (lpoly.toBitVec + 8#64) Limbs6.Lpoly.l1 ⋆
      Word64At (lpoly.toBitVec + 16#64) Limbs6.Lpoly.l2 ⋆
      Word64At (lpoly.toBitVec + 24#64) Limbs6.Lpoly.l3 ⋆
      Word64At (lpoly.toBitVec + 32#64) Limbs6.Lpoly.l4 ⋆
      Word64At (lpoly.toBitVec + 40#64) Limbs6.Lpoly.l5 ⋆
      Limbs6At s.regs.rdi.toBitVec old ⋆ R)
    (by rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact sep_mp (by sep_ac) hpoly_s) ?_
  intro u0 c0 _ hc0 hu0; dsimp only
  refine step_mov_rr (hstep 3 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_adc_r_rip (hstep 4 (by omega) _ rfl) hlpoly (val := Limbs6.Lpoly.l1)
    (R := Word64At lpoly.toBitVec Limbs6.Lpoly.l0 ⋆
      Word64At (lpoly.toBitVec + 16#64) Limbs6.Lpoly.l2 ⋆
      Word64At (lpoly.toBitVec + 24#64) Limbs6.Lpoly.l3 ⋆
      Word64At (lpoly.toBitVec + 32#64) Limbs6.Lpoly.l4 ⋆
      Word64At (lpoly.toBitVec + 40#64) Limbs6.Lpoly.l5 ⋆
      Limbs6At s.regs.rdi.toBitVec old ⋆ R)
    (by rw [show (8 : Int64).toBitVec = 8#64 from rfl]; exact sep_mp (by sep_ac) hpoly_s) ?_
  intro u1 c1 _ hc1 hu1; dsimp only
  refine step_mov_rr (hstep 5 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_adc_r_rip (hstep 6 (by omega) _ rfl) hlpoly (val := Limbs6.Lpoly.l2)
    (R := Word64At lpoly.toBitVec Limbs6.Lpoly.l0 ⋆
      Word64At (lpoly.toBitVec + 8#64) Limbs6.Lpoly.l1 ⋆
      Word64At (lpoly.toBitVec + 24#64) Limbs6.Lpoly.l3 ⋆
      Word64At (lpoly.toBitVec + 32#64) Limbs6.Lpoly.l4 ⋆
      Word64At (lpoly.toBitVec + 40#64) Limbs6.Lpoly.l5 ⋆
      Limbs6At s.regs.rdi.toBitVec old ⋆ R)
    (by rw [show (16 : Int64).toBitVec = 16#64 from rfl]; exact sep_mp (by sep_ac) hpoly_s) ?_
  intro u2 c2 _ hc2 hu2; dsimp only
  refine step_mov_rr (hstep 7 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_adc_ri (hstep 8 (by omega) _ rfl) ?_; intro u3 c3 _ hc3 hu3; dsimp only
  refine step_mov_rr (hstep 9 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_adc_ri (hstep 10 (by omega) _ rfl) ?_; intro u4 c4 _ hc4 hu4; dsimp only
  refine step_mov_rr (hstep 11 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_adc_ri (hstep 12 (by omega) _ rfl) ?_; intro u5 c5 _ hc5 hu5; dsimp only
  refine step_adc_r_zero_of_zero (hstep 13 (by omega) _ rfl) rfl ?_; intro _; dsimp only
  refine step_xorl_self (hstep 14 (by omega) _ rfl) ?_; intro _ _ _; dsimp only
  refine step_test_ri (hstep 15 (by omega) _ rfl) ?_; intro _ hzf; dsimp only
  refine step_cmovz_rr (hstep 16 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovz_rr (hstep 17 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovz_rr (hstep 18 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovz_rr (hstep 19 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovz_rr (hstep 20 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovz_rr (hstep 21 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_cmovz_rr (hstep 22 (by omega) _ rfl) ?_; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  refine step_shrd_1 (hstep 23 (by omega) _ rfl) ?_; intro v0 _ hv0; dsimp only
  refine step_shrd_1 (hstep 24 (by omega) _ rfl) ?_; intro v1 _ hv1; dsimp only
  refine step_shrd_1 (hstep 25 (by omega) _ rfl) ?_; intro v2 _ hv2; dsimp only
  refine step_shrd_1 (hstep 26 (by omega) _ rfl) ?_; intro v3 _ hv3; dsimp only
  refine step_shrd_1 (hstep 27 (by omega) _ rfl) ?_; intro v4 _ hv4; dsimp only
  refine step_shrd_1 (hstep 28 (by omega) _ rfl) ?_; intro v5 stf hv5; dsimp only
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
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  have hst_prog := fun (j : Nat) (hj : j < 6) d (hd : inlineDivBy2Prog[29 + j]'(by rw [inlineDivBy2_len]; omega) = d) =>
    show prog[(k + 29) + j]? = some d by
      rw [Nat.add_assoc]; exact hstep (29 + j) (by omega) d hd
  refine store6_rdi (k := k + 29)
    (hst_prog 0 (by omega) _ rfl) (hst_prog 1 (by omega) _ rfl) (hst_prog 2 (by omega) _ rfl)
    (hst_prog 3 (by omega) _ rfl) (hst_prog 4 (by omega) _ rfl) (hst_prog 5 (by omega) _ rfl)
    (old := old) (F := LpolyAt lpoly.toBitVec ⋆ R)
    (by dsimp only; exact sep_mp (by sep_ac) hmem) fun m' hm' => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm'
  refine hcont res _ stf m' hres_can hres_fp hres_fm rfl rfl rfl ?_
  exact sep_mp (by sep_ac) hm'

theorem step_zero_jac_rdi {prog : Program} [WellFormedLayout prog] {k : Nat}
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
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with zmms := s.zmms.setLegacy (.xmm .mm0) 0#128, dmem := m' }, prog.toExecutable.addrOf (k + 10)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a := s.regs.rdi.toBitVec
  rw [jacAt_eq_w128x9] at hmem
  refine step_pxor_self hpx ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hz : (s.zmms.setLegacy (.xmm .mm0) 0#128).get (.xmm .mm0) = 0#128 :=
    get_xmm_setLegacy_self _ _ _
  refine step_movdqu_mr h0 (old := old.w0)
    (R := Word128At (a + 16#64) old.w1 ⋆ Word128At (a + 32#64) old.w2 ⋆
      Word128At (a + 48#64) old.w3 ⋆ Word128At (a + 64#64) old.w4 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact sep_mp (by sep_ac) hmem) fun m0 hm0 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm0 ⊢
  rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hz] at hm0
  refine step_movdqu_mr h1 (old := old.w1)
    (R := Word128At a 0#128 ⋆ Word128At (a + 32#64) old.w2 ⋆
      Word128At (a + 48#64) old.w3 ⋆ Word128At (a + 64#64) old.w4 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm0 ⊢; rw [show (16 : Int64).toBitVec = 16#64 from rfl]; exact sep_mp (by sep_ac) hm0) fun m1 hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm1 ⊢
  rw [show (16 : Int64).toBitVec = 16#64 from rfl, hz] at hm1
  refine step_movdqu_mr h2 (old := old.w2)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆
      Word128At (a + 48#64) old.w3 ⋆ Word128At (a + 64#64) old.w4 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm1 ⊢; rw [show (32 : Int64).toBitVec = 32#64 from rfl]; exact sep_mp (by sep_ac) hm1) fun m2 hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm2 ⊢
  rw [show (32 : Int64).toBitVec = 32#64 from rfl, hz] at hm2
  refine step_movdqu_mr h3 (old := old.w3)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 64#64) old.w4 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm2 ⊢; rw [show (48 : Int64).toBitVec = 48#64 from rfl]; exact sep_mp (by sep_ac) hm2) fun m3 hm3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm3 ⊢
  rw [show (48 : Int64).toBitVec = 48#64 from rfl, hz] at hm3
  refine step_movdqu_mr h4 (old := old.w4)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 80#64) old.w5 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm3 ⊢; rw [show (64 : Int64).toBitVec = 64#64 from rfl]; exact sep_mp (by sep_ac) hm3) fun m4 hm4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm4 ⊢
  rw [show (64 : Int64).toBitVec = 64#64 from rfl, hz] at hm4
  refine step_movdqu_mr h5 (old := old.w5)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 64#64) 0#128 ⋆
      Word128At (a + 96#64) old.w6 ⋆ Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm4 ⊢; rw [show (80 : Int64).toBitVec = 80#64 from rfl]; exact sep_mp (by sep_ac) hm4) fun m5 hm5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm5 ⊢
  rw [show (80 : Int64).toBitVec = 80#64 from rfl, hz] at hm5
  refine step_movdqu_mr h6 (old := old.w6)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 64#64) 0#128 ⋆ Word128At (a + 80#64) 0#128 ⋆
      Word128At (a + 112#64) old.w7 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm5 ⊢; rw [show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hm5) fun m6 hm6 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm6 ⊢
  rw [show (96 : Int64).toBitVec = 96#64 from rfl, hz] at hm6
  refine step_movdqu_mr h7 (old := old.w7)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 64#64) 0#128 ⋆ Word128At (a + 80#64) 0#128 ⋆
      Word128At (a + 96#64) 0#128 ⋆ Word128At (a + 128#64) old.w8 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm6 ⊢; rw [show (112 : Int64).toBitVec = 112#64 from rfl]; exact sep_mp (by sep_ac) hm6) fun m7 hm7 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm7 ⊢
  rw [show (112 : Int64).toBitVec = 112#64 from rfl, hz] at hm7
  refine step_movdqu_mr h8 (old := old.w8)
    (R := Word128At a 0#128 ⋆ Word128At (a + 16#64) 0#128 ⋆ Word128At (a + 32#64) 0#128 ⋆
      Word128At (a + 48#64) 0#128 ⋆ Word128At (a + 64#64) 0#128 ⋆ Word128At (a + 80#64) 0#128 ⋆
      Word128At (a + 96#64) 0#128 ⋆ Word128At (a + 112#64) 0#128 ⋆ R)
    (by dsimp only [Reg64s.get64, a] at hm7 ⊢; rw [show (128 : Int64).toBitVec = 128#64 from rfl]; exact sep_mp (by sep_ac) hm7) fun m8 hm8 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm8 ⊢
  rw [show (128 : Int64).toBitVec = 128#64 from rfl, hz] at hm8
  have ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8⟩ := jac_zero_ws
  refine hk m8 ?_
  rw [jacAt_eq_w128x9, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8]
  dsimp only [a] at hm8
  exact sep_mp (by sep_ac) hm8

theorem owned48_to_limbs6 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Owned 48 a ⋆ R) : ∃ x : Limbs6, m =⋆ Limbs6At a x ⋆ R := by
  have h1 : m =⋆ Owned 16 a ⋆ (Owned 16 (a + 16#64) ⋆ Owned 16 (a + 32#64) ⋆ R) := by
    rw [show (48 : Nat) = 16 + 32 from rfl, Owned.split 16 32 a (by omega),
        show BitVec.ofNat 64 16 = 16#64 from rfl,
        show (32 : Nat) = 16 + 16 from rfl, Owned.split 16 16 (a + 16#64) (by omega),
        show BitVec.ofNat 64 16 = 16#64 from rfl,
        show a + 16#64 + 16#64 = a + 32#64 by rw [BitVec.add_assoc]; rfl] at h
    exact sep_mp (by sep_ac) h
  rcases owned16_to_word128 h1 with ⟨w0, h2⟩
  rcases owned16_to_word128 (a := a + 16#64) (R := Word128At a w0 ⋆ Owned 16 (a + 32#64) ⋆ R)
    (sep_mp (by sep_ac) h2) with ⟨w1, h3⟩
  rcases owned16_to_word128 (a := a + 32#64) (R := Word128At a w0 ⋆ Word128At (a + 16#64) w1 ⋆ R)
    (sep_mp (by sep_ac) h3) with ⟨w2, h4⟩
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
  exact sep_mp (by sep_ac) h4

theorem step_ct_select48_mem {prog : Program} [WellFormedLayout prog] {k : Nat}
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
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z', dmem := m' }, prog.toExecutable.addrOf (k + 33)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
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
    (by rw [hadd0, hadd0, hadd0, hadd0]; exact sep_mp (by dsimp only [a3, a2, a1, ao]; sep_ac) hmem)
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
    (by rw [hadd16, hadd16, hadd16, hadd16]; dsimp only [a3, a2, a1, ao] at hm1 ⊢; exact sep_mp (by sep_ac) hm1)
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
    (by rw [hadd32, hadd32, hadd32, hadd32]; dsimp only [a3, a2, a1, ao] at hm2 ⊢; exact sep_mp (by sep_ac) hm2)
    fun z3 m3 hz3_5 hz3_4 hm3 => ?_
  rw [hadd32, hadd32, hadd32, hadd32, hs2] at hm3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk z3 m3 hz3_5 hz3_4 ?_
  rw [limbs6At_eq_word128x3 a3 x3, limbs6At_eq_word128x3 a2 x2,
      limbs6At_eq_word128x3 a1 x1, limbs6At_eq_word128x3 ao sel]
  dsimp only [a3, a2, a1, ao] at hm3 ⊢
  exact sep_mp (by sep_ac) hm3

theorem step_ct_select48_rip {prog : Program} [WellFormedLayout prog] {k : Nat}
    {lbl : Label} {laddr d3 d1 dout : Int64}
    (hlbl : prog.toExecutable.labels.label? lbl = some laddr)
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
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z', dmem := m' }, prog.toExecutable.addrOf (k + 33)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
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
    (by rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact ha2)
    (by rw [hadd0]; exact ha1)
    (R := Word128At (a3 + 16#64) (x3.l3 ++ x3.l2) ⋆ Word128At (a3 + 32#64) (x3.l5 ++ x3.l4) ⋆
      Word128At (a2 + 16#64) (x2.l3 ++ x2.l2) ⋆ Word128At (a2 + 32#64) (x2.l5 ++ x2.l4) ⋆
      Word128At (a1 + 16#64) (x1.l3 ++ x1.l2) ⋆ Word128At (a1 + 32#64) (x1.l5 ++ x1.l4) ⋆
      Word128At (ao + 16#64) (old.l3 ++ old.l2) ⋆ Word128At (ao + 32#64) (old.l5 ++ old.l4) ⋆ R)
    (by rw [hadd0, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hadd0, hadd0]
        exact sep_mp (by dsimp only [a3, a2, a1, ao]; sep_ac) hmem)
    fun z1 m1 hz1_5 hz1_4 hm1 => ?_
  rw [hadd0, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hadd0, hadd0, hs0] at hm1
  refine step_ct_select128_rip (k := k + 11) hlbl
    h11 (by rw [Nat.add_assoc]; exact h12) (by rw [Nat.add_assoc]; exact h13)
    (by rw [Nat.add_assoc]; exact h14) (by rw [Nat.add_assoc]; exact h15)
    (by rw [Nat.add_assoc]; exact h16) (by rw [Nat.add_assoc]; exact h17)
    (by rw [Nat.add_assoc]; exact h18) (by rw [Nat.add_assoc]; exact h19)
    (by rw [Nat.add_assoc]; exact h20) (by rw [Nat.add_assoc]; exact h21)
    hz1_5 hz1_4 (by rw [hadd16]; exact aligned16_add ha3 (by decide))
    (by rw [show (16 : Int64).toBitVec = 16#64 from rfl]; exact aligned16_add ha2 (by decide))
    (by rw [hadd16]; exact aligned16_add ha1 (by decide))
    (R := Word128At a3 (x3.l1 ++ x3.l0) ⋆ Word128At (a3 + 32#64) (x3.l5 ++ x3.l4) ⋆
      Word128At a2 (x2.l1 ++ x2.l0) ⋆ Word128At (a2 + 32#64) (x2.l5 ++ x2.l4) ⋆
      Word128At a1 (x1.l1 ++ x1.l0) ⋆ Word128At (a1 + 32#64) (x1.l5 ++ x1.l4) ⋆
      Word128At ao (sel.l1 ++ sel.l0) ⋆ Word128At (ao + 32#64) (old.l5 ++ old.l4) ⋆ R)
    (by rw [hadd16, show (16 : Int64).toBitVec = 16#64 from rfl, hadd16, hadd16]
        dsimp only [a3, a2, a1, ao] at hm1 ⊢; exact sep_mp (by sep_ac) hm1)
    fun z2 m2 hz2_5 hz2_4 hm2 => ?_
  rw [hadd16, show (16 : Int64).toBitVec = 16#64 from rfl, hadd16, hadd16, hs1] at hm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_ct_select128_rip (k := k + 22) hlbl
    h22 (by rw [Nat.add_assoc]; exact h23) (by rw [Nat.add_assoc]; exact h24)
    (by rw [Nat.add_assoc]; exact h25) (by rw [Nat.add_assoc]; exact h26)
    (by rw [Nat.add_assoc]; exact h27) (by rw [Nat.add_assoc]; exact h28)
    (by rw [Nat.add_assoc]; exact h29) (by rw [Nat.add_assoc]; exact h30)
    (by rw [Nat.add_assoc]; exact h31) (by rw [Nat.add_assoc]; exact h32)
    hz2_5 hz2_4 (by rw [hadd32]; exact aligned16_add ha3 (by decide))
    (by rw [show (32 : Int64).toBitVec = 32#64 from rfl]; exact aligned16_add ha2 (by decide))
    (by rw [hadd32]; exact aligned16_add ha1 (by decide))
    (R := Word128At a3 (x3.l1 ++ x3.l0) ⋆ Word128At (a3 + 16#64) (x3.l3 ++ x3.l2) ⋆
      Word128At a2 (x2.l1 ++ x2.l0) ⋆ Word128At (a2 + 16#64) (x2.l3 ++ x2.l2) ⋆
      Word128At a1 (x1.l1 ++ x1.l0) ⋆ Word128At (a1 + 16#64) (x1.l3 ++ x1.l2) ⋆
      Word128At ao (sel.l1 ++ sel.l0) ⋆ Word128At (ao + 16#64) (sel.l3 ++ sel.l2) ⋆ R)
    (by rw [hadd32, show (32 : Int64).toBitVec = 32#64 from rfl, hadd32, hadd32]
        dsimp only [a3, a2, a1, ao] at hm2 ⊢; exact sep_mp (by sep_ac) hm2)
    fun z3 m3 hz3_5 hz3_4 hm3 => ?_
  rw [hadd32, show (32 : Int64).toBitVec = 32#64 from rfl, hadd32, hadd32, hs2] at hm3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk z3 m3 hz3_5 hz3_4 ?_
  rw [limbs6At_eq_word128x3 a3 x3, limbs6At_eq_word128x3 a2 x2,
      limbs6At_eq_word128x3 a1 x1, limbs6At_eq_word128x3 ao sel]
  dsimp only [a3, a2, a1, ao] at hm3 ⊢
  exact sep_mp (by sep_ac) hm3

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

private theorem retCell_to_owned8 {m : DataMem} {ra : Int64} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ RetCell ra a ⋆ R) : m =⋆ Owned 8 a ⋆ R := by
  rcases h with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨m1, m2, hu, hd, ⟨Int.toBytes 8 ra.toBitVec.toInt, Int.toBytes_length 8 _, hm1⟩, hm2⟩

private theorem callSpec_at_label? {prog : Program} [WellFormedLayout prog]
    {entry : Label} {callee ra : Int64} {Pre : MachineData → Prop}
    {Post : MachineData → MachineData → Prop} {h : entry ∈ Kraken.Program.labels prog}
    (hspec : CallSpec prog entry ra Pre Post h)
    (hlbl : prog.toExecutable.labels.label? entry = some callee)
    {s : MachineData} (hs : Pre s) :
    Eventually (step1 prog.toExecutable) (fun st => st.pc = ra ∧ Post s st.data) ⟨s, callee⟩ := by
  have hget : (prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem h) = callee := by
    simp [hlbl]
  rw [← hget]
  exact hspec s hs

structure AffineFieldOps {prog : Program} [WellFormedLayout prog] (v : FieldVariant) (lpoly llone : Int64) where
  hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly
  hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone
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
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩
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
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩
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
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩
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
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩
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
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩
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
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩

structure FieldOps {prog : Program} [WellFormedLayout prog] (v : FieldVariant) (lpoly llone : Int64)
    extends AffineFieldOps (prog := prog) v lpoly llone where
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
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩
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
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩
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
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩

private theorem step_call_owned {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label} {callee : Int64}
    {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label lbl) .after_current_instruction))))))
    (hlbl : prog.toExecutable.labels.label? lbl = some callee)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ R)
    (hk : ∀ m' : DataMem, (m' =⋆ RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 .rsp (s.regs.rsp.toBitVec - 8#64), dmem := m' }, callee⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases hmem with ⟨m1, m2, hu, hd', ⟨bs, hlen, rfl⟩, hm2⟩
  have hm : s.dmem =⋆ Eq (bs.At (s.regs.get64 .rsp - 8#64)) ⋆ R :=
    ⟨bs.At (s.regs.rsp.toBitVec - 8#64), m2, hu, hd', rfl, hm2⟩
  refine step_call_lbl hd hlbl hm hlen ?_
  exact hk _ (storeInt_bytes hm hlen)

private theorem rsp_cancel (sp : UInt64) {r : UInt64}
    (h : r.toBitVec = (sp.toBitVec - 8#64) + 8#64) : r = sp := by
  rw [BitVec.sub_add_cancel] at h
  exact UInt64.eq_of_toBitVec_eq h

theorem affineFieldOpsNohw {prog : Program} [WellFormedLayout prog] {k_sf k_sub k_mul k_sqr : Nat} {lpoly llone : Int64}
    (hk_sf  : Asm.sub_fromq.IsInfixAt prog k_sf)
    (hk_sub : Asm.subq.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montq.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montq.IsInfixAt prog k_sqr)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    AffineFieldOps (prog := prog) variantNohw lpoly llone := by
  have hl_sf  := Kraken.label?_of_infix hk_sf  (i := 0) (by decide) rfl
  have hl_sub := Kraken.label?_of_infix hk_sub (i := 0) (by decide) rfl
  have hl_mul := Kraken.label?_of_infix (sub := .label "__ecp_nistz384_mul_montq" :: AsmB.mul_montq.tail)
    (AsmB.mul_montq_head ▸ hk_mul) (i := 0) (by simp) rfl
  have hl_sqr := Kraken.label?_of_infix (sub := .label "__ecp_nistz384_sqr_montq" :: AsmB.sqr_montq.tail)
    (AsmB.sqr_montq_head ▸ hk_sqr) (i := 0) (by simp) rfl
  exact
  { hlpoly := hlpoly
    hllone := hllone
    call_sub_from := fun {k} hd {s a b old R _post} ha hb hreg hmem hk =>
      step_call_owned hd hl_sf (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.sub_fromq_spec hk_sf a b old llone (prog.toExecutable.addrOf (k + 1)) R hllone) hl_sf
            ⟨ha, hb, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, _, hrbp, _, hrdi, _, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_sub_from_inplace := fun {k} hd {s a b R _post} ha hb hreg heq hmem hk =>
      step_call_owned hd hl_sf (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec b ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.sub_fromq_inplace_spec hk_sf a b llone (prog.toExecutable.addrOf (k + 1)) R hllone) hl_sf
            ⟨ha, hb, hreg, heq, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, _, hrbp, _, hrdi, _, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_sub := fun {k} hd {s a b old R _post} ha hb hreg hmem hk =>
      step_call_owned hd hl_sub (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec a ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.subq_spec hk_sub a b old llone (prog.toExecutable.addrOf (k + 1)) R hllone) hl_sub
            ⟨ha, hb, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, _, hrbp, _, hrdi, _, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec a ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_sub_inplace := fun {k} hd {s a b R _post} ha hb hreg heq hmem hk =>
      step_call_owned hd hl_sub (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec a ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.subq_inplace_spec hk_sub a b llone (prog.toExecutable.addrOf (k + 1)) R hllone) hl_sub
            ⟨ha, hb, hreg, heq, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, _, hrbp, _, hrdi, _, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_sqr_mont := fun {k} hd {s a old R _post} ha hreg hmem hk =>
      step_call_owned hd hl_sqr
        (R := Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' => by
        have hsp8 : (s.regs.rsp.toBitVec - 8#64) + 8#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have hsp56 : (s.regs.rsp.toBitVec - 8#64) + 56#64 = s.regs.rsp.toBitVec + 48#64 := by
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        refine eventually_trans _ _ _ _
          (callSpec_at_label? (FieldSqrMontNohw.sqr_montq_spec hk_sqr a old lpoly (prog.toExecutable.addrOf (k + 1)) R hlpoly) hl_sqr
            ⟨ha, hreg, by
              dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]
              rw [hsp8, hsp56]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            rw [hsp8, hsp56] at hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆
                  LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_mul_mont := fun {k} hd {s a b old P R_poly R_a R_b R_write _post}
        ha hb harg hmem hp_poly hp_a hp_b hp_write hk =>
      step_call_owned hd hl_mul (R := Owned 48 s.regs.rsp.toBitVec ⋆ P)
        (sep_mp (by sep_ac) hmem) fun _ hm' => by
        refine step_label_infix (AsmB.mul_montq_head ▸ hk_mul) fun htail => ?_
        have hsp8 : (s.regs.rsp.toBitVec - 8#64) + 8#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        refine eventually_trans _ _ _ _
          (FieldMulMontNohw.mul_montq_body_core htail hlpoly (mul_lt_p_mul_R ha hb) harg
            (old := old) (ra := prog.toExecutable.addrOf (k + 1))
            (P := RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ P)
            (R_poly := RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R_poly)
            (R_a := RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R_a)
            (R_b := RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R_b)
            (R_write := R_write)
            (by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hsp8]; exact sep_mp (by sep_ac) hm')
            (fun _ h => sep_mp (by sep_ac) (sep_lift_right hp_poly (sep_mp (by sep_ac) h)))
            (fun _ h => by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) (sep_lift_right hp_a (sep_mp (by sep_ac) h)))
            (fun _ h => by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) (sep_lift_right hp_b (sep_mp (by sep_ac) h)))
            (fun _ h => by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) (sep_lift_right hp_write (sep_mp (by sep_ac) h))))
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            rw [hsp8] at hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := Owned 48 s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) (sep_mp (by sep_ac) hm)))) }

theorem fieldOpsNohw {prog : Program} [WellFormedLayout prog] {k_m2 k_add k_sf k_sub k_mul k_sqr : Nat} {lpoly llone : Int64}
    (hk_m2  : Asm.mul_by_2q.IsInfixAt prog k_m2)
    (hk_add : Asm.add_toq.IsInfixAt prog k_add)
    (hk_sf  : Asm.sub_fromq.IsInfixAt prog k_sf)
    (hk_sub : Asm.subq.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montq.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montq.IsInfixAt prog k_sqr)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    FieldOps (prog := prog) variantNohw lpoly llone := by
  have hl_m2  := Kraken.label?_of_infix hk_m2  (i := 0) (by decide) rfl
  have hl_add := Kraken.label?_of_infix hk_add (i := 0) (by decide) rfl
  exact
  { affineFieldOpsNohw hk_sf hk_sub hk_mul hk_sqr hlpoly hllone with
    call_mul_by_2 := fun {k} hd {s a old R _post} ha hreg hmem hk =>
      step_call_owned hd hl_m2 (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.mul_by_2q_spec hk_m2 a old lpoly (prog.toExecutable.addrOf (k + 1)) R hlpoly) hl_m2
            ⟨ha, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_add_to := fun {k} hd {s a b old R _post} ha hb hreg hmem hk =>
      step_call_owned hd hl_add (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.add_toq_spec hk_add a b old lpoly (prog.toExecutable.addrOf (k + 1)) R hlpoly) hl_add
            ⟨ha, hb, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_add_to_inplace := fun {k} hd {s a b R _post} ha hb hreg heq hmem hk =>
      step_call_owned hd hl_add (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec b ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.add_toq_inplace_spec hk_add a b lpoly (prog.toExecutable.addrOf (k + 1)) R hlpoly) hl_add
            ⟨ha, hb, hreg, heq, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm)))) }

theorem affineFieldOpsAdx {prog : Program} [WellFormedLayout prog] {k_sf k_sub k_mul k_sqr : Nat} {lpoly llone : Int64}
    (hk_sf  : Asm.sub_fromx.IsInfixAt prog k_sf)
    (hk_sub : Asm.subx.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montx.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montx.IsInfixAt prog k_sqr)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    AffineFieldOps (prog := prog) variantAdx lpoly llone := by
  have hl_sf  := Kraken.label?_of_infix hk_sf  (i := 0) (by decide) rfl
  have hl_sub := Kraken.label?_of_infix hk_sub (i := 0) (by decide) rfl
  have hl_mul := Kraken.label?_of_infix (sub := .label "__ecp_nistz384_mul_montx" :: AsmB.mul_montx.tail)
    (AsmB.mul_montx_head ▸ hk_mul) (i := 0) (by simp) rfl
  have hl_sqr := Kraken.label?_of_infix (sub := .label "__ecp_nistz384_sqr_montx" :: AsmB.sqr_montx.tail)
    (AsmB.sqr_montx_head ▸ hk_sqr) (i := 0) (by simp) rfl
  exact
  { hlpoly := hlpoly
    hllone := hllone
    call_sub_from := fun {k} hd {s a b old R _post} ha hb hreg hmem hk =>
      step_call_owned hd hl_sf (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.sub_fromx_spec hk_sf a b old llone (prog.toExecutable.addrOf (k + 1)) R hllone) hl_sf
            ⟨ha, hb, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, _, hrbp, _, hrdi, _, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_sub_from_inplace := fun {k} hd {s a b R _post} ha hb hreg heq hmem hk =>
      step_call_owned hd hl_sf (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec b ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.sub_fromx_inplace_spec hk_sf a b llone (prog.toExecutable.addrOf (k + 1)) R hllone) hl_sf
            ⟨ha, hb, hreg, heq, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, _, hrbp, _, hrdi, _, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_sub := fun {k} hd {s a b old R _post} ha hb hreg hmem hk =>
      step_call_owned hd hl_sub (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec a ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.subx_spec hk_sub a b old llone (prog.toExecutable.addrOf (k + 1)) R hllone) hl_sub
            ⟨ha, hb, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, _, hrbp, _, hrdi, _, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec a ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_sub_inplace := fun {k} hd {s a b R _post} ha hb hreg heq hmem hk =>
      step_call_owned hd hl_sub (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec a ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.subx_inplace_spec hk_sub a b llone (prog.toExecutable.addrOf (k + 1)) R hllone) hl_sub
            ⟨ha, hb, hreg, heq, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, _, hrbp, _, hrdi, _, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LONE_montAt llone.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_sqr_mont := fun {k} hd {s a old R _post} ha hreg hmem hk =>
      step_call_owned hd hl_sqr
        (R := Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' => by
        have hsp8 : (s.regs.rsp.toBitVec - 8#64) + 8#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have hsp56 : (s.regs.rsp.toBitVec - 8#64) + 56#64 = s.regs.rsp.toBitVec + 48#64 := by
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        refine eventually_trans _ _ _ _
          (callSpec_at_label? (FieldSqrMontADX.sqr_montx_spec hk_sqr a old lpoly (prog.toExecutable.addrOf (k + 1)) R hlpoly) hl_sqr
            ⟨ha, hreg, by
              dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]
              rw [hsp8, hsp56]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            rw [hsp8, hsp56] at hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆
                  LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_mul_mont := fun {k} hd {s a b old P R_poly R_a R_b R_write _post}
        ha hb harg hmem hp_poly hp_a hp_b hp_write hk =>
      step_call_owned hd hl_mul (R := Owned 48 s.regs.rsp.toBitVec ⋆ P)
        (sep_mp (by sep_ac) hmem) fun _ hm' => by
        refine step_label_infix (AsmB.mul_montx_head ▸ hk_mul) fun htail => ?_
        have hsp8 : (s.regs.rsp.toBitVec - 8#64) + 8#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        refine eventually_trans _ _ _ _
          (FieldMulMontADX.mul_montx_body_core htail hlpoly (mul_lt_p_mul_R ha hb) harg
            (old := old) (ra := prog.toExecutable.addrOf (k + 1))
            (P := RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ P)
            (R_poly := RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R_poly)
            (R_a := RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R_a)
            (R_b := RetCell (prog.toExecutable.addrOf (k + 1)) (s.regs.rsp.toBitVec - 8#64) ⋆ R_b)
            (R_write := R_write)
            (by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hsp8]; exact sep_mp (by sep_ac) hm')
            (fun _ h => sep_mp (by sep_ac) (sep_lift_right hp_poly (sep_mp (by sep_ac) h)))
            (fun _ h => by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) (sep_lift_right hp_a (sep_mp (by sep_ac) h)))
            (fun _ h => by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) (sep_lift_right hp_b (sep_mp (by sep_ac) h)))
            (fun _ h => by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) (sep_lift_right hp_write (sep_mp (by sep_ac) h))))
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            rw [hsp8] at hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := Owned 48 s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) (sep_mp (by sep_ac) hm)))) }

theorem fieldOpsAdx {prog : Program} [WellFormedLayout prog] {k_m2 k_add k_sf k_sub k_mul k_sqr : Nat} {lpoly llone : Int64}
    (hk_m2  : Asm.mul_by_2x.IsInfixAt prog k_m2)
    (hk_add : Asm.add_tox.IsInfixAt prog k_add)
    (hk_sf  : Asm.sub_fromx.IsInfixAt prog k_sf)
    (hk_sub : Asm.subx.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montx.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montx.IsInfixAt prog k_sqr)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    FieldOps (prog := prog) variantAdx lpoly llone := by
  have hl_m2  := Kraken.label?_of_infix hk_m2  (i := 0) (by decide) rfl
  have hl_add := Kraken.label?_of_infix hk_add (i := 0) (by decide) rfl
  exact
  { affineFieldOpsAdx hk_sf hk_sub hk_mul hk_sqr hlpoly hllone with
    call_mul_by_2 := fun {k} hd {s a old R _post} ha hreg hmem hk =>
      step_call_owned hd hl_m2 (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.mul_by_2x_spec hk_m2 a old lpoly (prog.toExecutable.addrOf (k + 1)) R hlpoly) hl_m2
            ⟨ha, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_add_to := fun {k} hd {s a b old R _post} ha hb hreg hmem hk =>
      step_call_owned hd hl_add (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.add_tox_spec hk_add a b old lpoly (prog.toExecutable.addrOf (k + 1)) R hlpoly) hl_add
            ⟨ha, hb, hreg, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rbp.toBitVec b ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm))))
    call_add_to_inplace := fun {k} hd {s a b R _post} ha hb hreg heq hmem hk =>
      step_call_owned hd hl_add (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec b ⋆ R)
        (sep_mp (by sep_ac) hmem) fun _ hm' =>
        eventually_trans _ _ _ _
          (callSpec_at_label? (FieldAddSub.add_tox_inplace_spec hk_add a b lpoly (prog.toExecutable.addrOf (k + 1)) R hlpoly) hl_add
            ⟨ha, hb, hreg, heq, by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact sep_mp (by sep_ac) hm'⟩)
          (fun ⟨st, pc⟩ ⟨hpc, res, hc, _, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ => by
            dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hpc hrsp hrdi hrbp hdf hzmms hm
            subst hpc
            exact hk res st hc hfm hrl (rsp_cancel _ hrsp) hrdi hrbp hdf hzmms
              (sep_mp (by sep_ac) (retCell_to_owned8
                (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R) (sep_mp (by sep_ac) hm)))) }

end P384.PointCommon
