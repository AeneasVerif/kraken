import P384.MontInstrRules

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.OrdInstrRules

theorem step_imulq_r_rip {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    {lbl : Label} {laddr : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.imul none (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some .rip, none, .sub (.label lbl) .after_current_instruction⟩))))))
    (hlbl : L.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At laddr.toBitVec val ⋆ R)
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst * val), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Kraken.Effects.All, rip_addr_base_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, Kraken.Effects.All]
    intro _sf _zf _af _pf
    rw [get_low64, set_low64]
    exact hk _)

theorem step_mulxq_r_rip {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {hi lo : Reg64}
    {lbl : Label} {laddr off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mulx (.low hi .W64) (.low lo .W64)
        (.mem ⟨some .rip, none,
          .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩)))))
    (hlbl : L.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : ∀ (vlo vhi : BitVec 64),
      (vlo.toNat : ℤ) + 2 ^ 64 * (vhi.toNat : ℤ) =
        (val.toNat : ℤ) * ((s.regs.get64 .rdx).toNat : ℤ) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := (s.regs.set64 lo vlo).set64 hi vhi }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp]
  rw [Kraken.Effects.All, rip_addr_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.setReg, Width.bits, BitVec.unsigned, Kraken.Effects.All]
    rw [get_low64, set_low64, set_low64]
    exact hk _ _ (mul64_lo_hi_eq val (s.regs.get64 .rdx)))

theorem step_mulq_rip {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label}
    {laddr off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mul (.mem ⟨some .rip, none,
        .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩)))))
    (hlbl : L.label? lbl = some laddr)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : ∀ (vlo vhi : BitVec 64) (st : StatusFlags),
      (vlo.toNat : ℤ) + 2 ^ 64 * (vhi.toNat : ℤ) =
        ((s.regs.get64 .rax).toNat : ℤ) * (val.toNat : ℤ) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := (s.regs.set64 .rax vlo).set64 .rdx vhi, status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp]
  rw [Kraken.Effects.All, rip_addr_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.setReg, Width.bits, BitVec.unsigned, beq_iff_eq,
      reduceCtorEq, ↓reduceIte, Kraken.Effects.All]
    intro _sf _zf _af _pf
    rw [get_low64, set_low64, set_low64, mul64_mul_eq_ofInt]
    exact hk _ _ _ (mul64_lo_hi_eq (s.regs.get64 .rax) val))

theorem step_dec_r {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.dec (.reg (.low dst .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      st.zf = (s.regs.get64 dst - 1#64 == 0#64) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst - 1#64), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result, Kraken.Effects.All]
  rw [get_low64, set_low64]
  exact hk _ rfl

theorem step_jmp_lbl {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label} {tgt : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label lbl) .after_current_instruction))))))
    (hlbl : L.label? lbl = some tgt)
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post ⟨s, tgt⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!]
  rw [Kraken.Effects.All, Kraken.Labels.label!_of_label? hlbl, int64_add_sub_cancel_left,
    Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  exact hk

theorem step_jnz_taken {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label}
    {tgt : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.jcc .nz lbl))))
    (hlbl : L.label? lbl = some tgt)
    {s : MachineData} {post : @Post MachineState}
    (hzf : s.status.zf = false)
    (hk : Eventually (step1 prog.toExecutable L) post ⟨s, tgt⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, CondCode.interp, hzf,
    Bool.not_false, ↓reduceIte, Kraken.Effects.All, Kraken.Labels.label!_of_label? hlbl]
  exact hk

theorem step_jnz_fallthrough {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.jcc .nz lbl))))
    {s : MachineData} {post : @Post MachineState}
    (hzf : s.status.zf = true)
    (hk : Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, CondCode.interp, hzf,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  exact hk

theorem reserve152_eq (sp : BitVec 64) :
    Reserve 152 sp =
      Owned 48 (sp - 48#64) ⋆ Owned 8 (sp - 56#64) ⋆
      Owned 48 (sp - 104#64) ⋆ Owned 48 (sp - 152#64) := by
  unfold Reserve
  have hs1 : Owned 152 (sp - 152#64) = Owned 48 (sp - 152#64) ⋆ Owned 104 (sp - 152#64 + 48#64) :=
    Owned.split 48 104 _ (by omega)
  have hs2 : Owned 104 (sp - 104#64) = Owned 48 (sp - 104#64) ⋆ Owned 56 (sp - 104#64 + 48#64) :=
    Owned.split 48 56 _ (by omega)
  have hs3 : Owned 56 (sp - 56#64) = Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 56#64 + 8#64) :=
    Owned.split 8 48 _ (by omega)
  have h1 : sp - 152#64 + 48#64 = sp - 104#64 := by bv_omega
  have h2 : sp - 104#64 + 48#64 = sp - 56#64 := by bv_omega
  have h3 : sp - 56#64 + 8#64 = sp - 48#64 := by bv_omega
  rw [show BitVec.ofNat 64 152 = 152#64 from rfl, hs1, h1, hs2, h2, hs3, h3]
  rw [sep_comm (Owned 48 (sp - 152#64)),
      sep_comm (Owned 48 (sp - 104#64)),
      sep_comm (Owned 8 (sp - 56#64))]

theorem reserve48_eq (sp : BitVec 64) :
    Reserve 48 sp = Owned 48 (sp - 48#64) := by
  unfold Reserve; rfl

end P384.OrdInstrRules
