import P384.Mem

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Std.ExtHashMap
open Kraken (WellFormedLayout)

namespace P384

theorem rip_addr_base_interp {_ : Kraken.Labels} {lbl : Label} {laddr : Int64}
    (hlbl : Kraken.label? lbl = some laddr)
    (regs : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp _ ⟨.W64⟩
      ⟨some .rip, none, .sub (.label lbl) .after_current_instruction⟩
      regs p = laddr.toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, Kraken.Labels.label!_of_label? hlbl]
  simpa using bv64_ofInt_rip_rel0 p.upper laddr

theorem step_label {prog : Program} [WellFormedLayout prog] {k : Nat} {l : Label}
    (hd : prog[k]? = some (.label l))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_at hd hk

theorem step_mov_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 src) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, MachineData.setReg, get_low64, set_low64, Effects.All] using hk

theorem step_mov_ri {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst imm.toBitVec }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    ConstExpr.interp!, MachineData.set, MachineData.setReg, set_low64,
    BitVec.truncate, BitVec.setWidth_eq, Effects.All] using hk

theorem step_mov_rm {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64}
    {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.reg (.low dst .W64))
        (.regOrMem (.mem { base := some (.reg base), idx := none, disp := .int64 off }))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst val }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by simpa only [MachineData.set, MachineData.setReg, set_low64, Effects.All] using hk)

theorem step_mov_r_rip {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    {lbl : Label} {laddr off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some .rip, none,
          .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩))))))
    (hlbl : prog.toExecutable.labels.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst val }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, rip_addr_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by simpa only [MachineData.set, MachineData.setReg, set_low64, Effects.All] using hk)

theorem step_mov_mr {prog : Program} [WellFormedLayout prog] {k : Nat} {base src : Reg64}
    {off : Int64} {old : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg base), none, .int64 off⟩)
        (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) old ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word64At (s.regs.get64 base + off.toBitVec) (s.regs.get64 src) ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  rw [Effects.All, get_low64, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact store64_word hmem (hk _ (storeInt_word hmem))

theorem step_push_r {prog : Program} [WellFormedLayout prog] {k : Nat} {src : Reg64}
    {bs : List UInt8} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.push (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Eq (bs.At (s.regs.get64 .rsp - 8#64)) ⋆ R)
    (hlen : bs.length = 8)
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64),
          dmem := Mem.storeInt s.dmem (s.regs.get64 .rsp - 8#64) 8 (s.regs.get64 src).toInt },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, get_low64]
  exact store64_bytes hmem hlen hk

theorem step_lea_disp {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64}
    {off : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.lea (.low dst .W64) { base := some (.reg base), idx := none, disp := .int64 off }))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 base + off.toBitVec) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp]
  rw [Effects.All, reg_addr_interp]
  simpa only [BitVec.zeroExtend, BitVec.setWidth_eq, MachineData.setReg, set_low64, Effects.All] using hk

theorem step_ret {prog : Program} [WellFormedLayout prog] {k : Nat} {ra : Int64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 .ret)))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 .rsp) ra.toBitVec ⋆ R)
    (hk : post ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8#64) }, ra⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp]
  rw [Effects.All]
  exact load64_word hmem (by
    rw [Effects.All, Int64.ofBitVec_toBitVec]
    exact .done _ hk)

theorem step_xor_self {prog : Program} [WellFormedLayout prog] {k : Nat} {r : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.xor (.reg (.low r .W64)) (.regOrMem (.reg (.low r .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags), st.cf = false →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 r 0#64, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  intro _af
  rw [get_low64, set_low64, BitVec.xor_self]
  exact hk _ rfl

theorem step_or_rm {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64}
    {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.or (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some (.reg base), none, .int64 off⟩))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst ||| val), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, Effects.All]
    intro _af
    rw [get_low64, set_low64]
    exact hk _)

theorem step_and_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.and (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 src &&& s.regs.get64 dst), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, Effects.All]
  intro _af
  rw [get_low64, get_low64, set_low64, BitVec.and_comm]
  exact hk _

theorem step_and_r_rip {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    {lbl : Label} {laddr off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.and (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some .rip, none,
          .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩))))))
    (hlbl : prog.toExecutable.labels.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (val &&& s.regs.get64 dst), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, rip_addr_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, Effects.All]
    intro _af
    rw [get_low64, set_low64, BitVec.and_comm]
    exact hk _)

theorem step_neg_r {prog : Program} [WellFormedLayout prog] {k : Nat} {r : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.neg (.reg (.low r .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags), st.cf = (s.regs.get64 r != 0#64) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 r (-s.regs.get64 r), status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, set_low64]
  exact hk _ rfl

theorem step_cmovc_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.cmovcc .c (.low dst .W64) (.reg (.low src .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (if s.status.cf then s.regs.get64 src else s.regs.get64 dst) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    CondCode.interp, MachineData.setReg]
  rw [Effects.All, get_low64, get_low64, set_low64]
  exact hk

theorem step_add_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.add (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 src).toNat : ℤ) + ((s.regs.get64 dst).toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, get_low64, set_low64]
  exact hk _ _ _ rfl (add64_cf_eq _ _)

theorem step_add_rm {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64}
    {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.add (.reg (.low dst .W64))
        (.regOrMem (.mem { base := some (.reg base), idx := none, disp := .int64 off }))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (val.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, StatusFlags.from_result]
    rw [Effects.All, get_low64, set_low64]
    exact hk _ _ _ rfl (by
      have h := add64_cf_eq val (s.regs.get64 dst)
      dsimp only at h ⊢
      rw [Int.add_comm ((s.regs.get64 dst).toNat : ℤ) (val.toNat : ℤ)]
      exact h))

theorem step_adc_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 src).toNat : ℤ) + ((s.regs.get64 dst).toNat : ℤ) +
          (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, get_low64, set_low64]
  exact hk _ _ _ rfl (adc64_cf_eq _ _ _)

theorem step_adc_rm {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64}
    {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64))
        (.regOrMem (.mem { base := some (.reg base), idx := none, disp := .int64 off }))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (val.toNat : ℤ) + (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, StatusFlags.from_result]
    rw [Effects.All, get_low64, set_low64]
    exact hk _ _ _ rfl (by
      have h := adc64_cf_eq val (s.regs.get64 dst) s.status.cf
      dsimp only at h ⊢
      rw [Int.add_comm ((s.regs.get64 dst).toNat : ℤ) (val.toNat : ℤ)]
      exact h))

theorem step_adc_r_zero_of_zero {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64)) (.imm (.int64 0))))))
    {s : MachineData} {post : @Post MachineState}
    (hzero : s.regs.get64 dst = 0#64)
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (BitVec.ofNat 64 s.status.cf.toNat), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  rw [get_low64, set_low64, hzero]
  simpa [BitVec.truncate, BitVec.setWidth_eq, Int64.toBitVec_ofNat] using hk _

theorem step_sub_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sub (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) - (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) - ((s.regs.get64 src).toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, get_low64, set_low64]
  exact hk _ _ _ rfl (sub64_cf_eq _ _)

theorem step_sub_rm {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64}
    {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sub (.reg (.low dst .W64))
        (.regOrMem (.mem { base := some (.reg base), idx := none, disp := .int64 off }))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) - (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) - (val.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, StatusFlags.from_result]
    rw [Effects.All, get_low64, set_low64]
    exact hk _ _ _ rfl (sub64_cf_eq _ _))

theorem step_sub_r_rip {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    {lbl : Label} {laddr off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sub (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some .rip, none,
          .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩))))))
    (hlbl : prog.toExecutable.labels.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) - (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) - (val.toNat : ℤ) →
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
    exact hk _ _ _ rfl (sub64_cf_eq _ _))

theorem step_sbb_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sbb (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) - (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) - ((s.regs.get64 src).toNat : ℤ) -
          (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, get_low64, set_low64]
  exact hk _ _ _ rfl (sbb64_cf_eq _ _ _)

theorem step_sbb_rm {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64}
    {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sbb (.reg (.low dst .W64))
        (.regOrMem (.mem { base := some (.reg base), idx := none, disp := .int64 off }))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) - (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) - (val.toNat : ℤ) - (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, StatusFlags.from_result]
    rw [Effects.All, get_low64, set_low64]
    exact hk _ _ _ rfl (sbb64_cf_eq _ _ _))

theorem step_sbb_r_rip {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    {lbl : Label} {laddr off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sbb (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some .rip, none,
          .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩))))))
    (hlbl : prog.toExecutable.labels.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) - (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) - (val.toNat : ℤ) - (if s.status.cf then 1 else 0) →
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
    exact hk _ _ _ rfl (sbb64_cf_eq _ _ _))

theorem step_sbb_ri {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sbb (.reg (.low dst .W64)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) - (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) - (imm.toBitVec.toNat : ℤ) -
          (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, set_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  exact hk _ _ _ rfl (sbb64_cf_eq _ _ _)

theorem step_sbb_self {prog : Program} [WellFormedLayout prog] {k : Nat} {r : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sbb (.reg (.low r .W64)) (.regOrMem (.reg (.low r .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with
            regs := s.regs.set64 r (if s.status.cf then 0xffffffffffffffff#64 else 0#64),
            status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, set_low64, sbb64_self_mask]
  exact hk _

theorem step_sbb_bit_zero {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    {c1 : Bool}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sbb (.reg (.low dst .W64)) (.imm (.int64 0))))))
    {s : MachineData} {post : @Post MachineState}
    (hbit : s.regs.get64 dst = BitVec.ofNat 64 c1.toNat)
    (hk : ∀ (v : BitVec 64) (st : StatusFlags),
      st.cf = (!c1 && s.status.cf) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result]
  rw [Effects.All, get_low64, set_low64, hbit]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  exact hk _ _ (sbb64_bit_zero_cf c1 s.status.cf)

end P384
