import P384.InstrRules
import P384.MontSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout)

namespace P384

private theorem get_low32 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W32) = (regs.get64 r).extractLsb' 0 32 := by
  simp only [Reg64s.get, Reg.base, Reg.offset, Width.bits, BitVec.take, BitVec.drop]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 64 by omega]

private theorem set_low32 (regs : Reg64s) (r : Reg64) (v : BitVec 32) :
    regs.set (.low r .W32) v = regs.set64 r (v.zeroExtend 64) := rfl

theorem reg_addr_add_interp {_ : Kraken.Labels} (base : Reg64) (c1 c2 : Int64)
    (regs : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp _ ⟨.W64⟩
      ⟨some (.reg base), none, .add (.int64 c1) (.int64 c2)⟩
      regs p = regs.get64 base + (c1 + c2).toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, bv64_toAddressSize64, BitVec.signed]
  exact bv64_ofInt_add_disp (regs.get64 base) (c1 + c2)

private theorem add32_cf_eq (a b : BitVec 32) :
    let v := a + b
    let cf := (v.unsigned != a.unsigned + b.unsigned)
    (v.toNat : ℤ) + (if cf then (2 ^ 32 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.unsigned, BitVec.toNat_add, bne_iff_ne]
  split_ifs <;> omega

private theorem replaceLow8_of_hi_zero {old : BitVec 64} (h : old.drop 8 = 0#56) (b : Bool) :
    old.replaceLow (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 64 b.toNat := by
  unfold BitVec.replaceLow
  rw [h]
  cases b <;> decide

theorem drop8_of_bool_bit (b : Bool) : (BitVec.ofNat 64 b.toNat).drop 8 = 0#56 := by
  cases b <;> decide

theorem drop8_zero : (0#64).drop 8 = 0#56 := by decide

theorem step_xorl_self {prog : Program} [WellFormedLayout prog] {k : Nat} {r : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W32
      (.xor (.reg (.low r .W32)) (.regOrMem (.reg (.low r .W32)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags), st.cf = false → st.of = false →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 r 0#64, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  intro _af
  rw [get_low32, set_low32, BitVec.xor_self]
  exact hk _ rfl rfl

theorem step_movl_ri {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64} {imm : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W32
      (.mov (.reg (.low dst .W32)) (.imm (.int64 imm))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst ((imm.toBitVec.truncate 32).zeroExtend 64) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    ConstExpr.interp!, MachineData.set, MachineData.setReg, set_low32, Effects.All] using hk

theorem step_addl_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W32
      (.add (.reg (.low dst .W32)) (.regOrMem (.reg (.low src .W32)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 32) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 32 : ℤ) else 0) =
        (((s.regs.get64 src).extractLsb' 0 32).toNat : ℤ) +
        (((s.regs.get64 dst).extractLsb' 0 32).toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (v.zeroExtend 64), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  rw [get_low32, get_low32, set_low32]
  exact hk _ _ _ rfl (add32_cf_eq _ _)

theorem step_shlq_32 {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.shl (.reg (.low dst .W64)) (.imm8 (.int64 32))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst <<< 32), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, Effects.All]
  rw [get_low64]
  have hcnt : ((32 : Int64).toBitVec.take 8).toNat &&& 0x3f = 32 := by decide
  simp only [hcnt, Width.bits, beq_iff_eq, OfNat.ofNat_ne_zero, ↓reduceIte,
    Nat.reduceLT, Nat.reduceEqDiff, Effects.All]
  intro _af _of
  dsimp only [MachineData.set, MachineData.setReg, set_low64, Effects.All]
  exact hk _

theorem step_shrq_32 {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.shr (.reg (.low dst .W64)) (.imm8 (.int64 32))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst ((s.regs.get64 dst).ushiftRight 32), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, Effects.All]
  rw [get_low64]
  have hcnt : ((32 : Int64).toBitVec.take 8).toNat &&& 0x3f = 32 := by decide
  simp only [hcnt, Width.bits, beq_iff_eq, OfNat.ofNat_ne_zero, ↓reduceIte,
    Nat.reduceLT, Nat.reduceEqDiff, Effects.All]
  intro _af _of
  dsimp only [MachineData.set, MachineData.setReg, set_low64, Effects.All]
  exact hk _

theorem step_rorxq_32 {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.rorx (.low dst .W64) (.reg (.low src .W64)) (.int64 32)))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst ((s.regs.get64 src).rotateRight 32) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    ConstExpr.interp!, MachineData.setReg, Effects.All]
  rw [get_low64, set_low64]
  have hcnt : ((Int64.toBitVec 32).take 8).toNat &&& 0x3f = 32 := by decide
  rw [hcnt]
  exact hk

theorem step_lea_idx1 {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base idx : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.lea (.low dst .W64) ⟨some (.reg base), some ⟨idx, .W8⟩, .int64 0⟩))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 base + s.regs.get64 idx) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.interp,
    ConstExpr.interp!, MachineData.setReg, Width.bytes, Width.bits, Effects.All]
  rw [bv64_toAddressSize64, bv64_toAddressSize64, set_low64]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  have haddr : BitVec.ofInt 64 ((s.regs.get64 base).signed + (s.regs.get64 idx).signed * ((1 : ℕ) : ℤ) +
      (0 : Int64).toInt) = s.regs.get64 base + s.regs.get64 idx := by
    simp only [BitVec.signed, Nat.cast_one, Int.mul_one]
    change BitVec.ofInt 64 ((s.regs.get64 base).toInt + (s.regs.get64 idx).toInt + 0) = _
    rw [Int.add_zero]
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_ofInt, BitVec.toInt_add]
  rw [haddr]
  exact hk

theorem step_setc_low8 {prog : Program} [WellFormedLayout prog] {k : Nat} {r : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W8
      (.setcc .c (.reg (.low r .W8))))))
    {s : MachineData} {post : @Post MachineState}
    (hhi : (s.regs.get64 r).drop 8 = 0#56)
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with regs := s.regs.set64 r (BitVec.ofNat 64 s.status.cf.toNat) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, CondCode.interp,
    MachineData.set, MachineData.setReg, Reg64s.set, Effects.All]
  rw [replaceLow8_of_hi_zero hhi]
  exact hk

theorem step_adcxq_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adcx (.low dst .W64) (.reg (.low src .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf → st.of = s.status.of →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 src).toNat : ℤ) + ((s.regs.get64 dst).toNat : ℤ) +
          (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, Reg.interp,
    Width.bits, Effects.All]
  rw [get_low64, get_low64, set_low64]
  exact hk _ _ _ rfl rfl (adc64_cf_eq _ _ _)

theorem step_adoxq_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adox (.low dst .W64) (.reg (.low src .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (of_ : Bool) (st : StatusFlags),
      st.cf = s.status.cf → st.of = of_ →
      (v.toNat : ℤ) + (if of_ then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 src).toNat : ℤ) + ((s.regs.get64 dst).toNat : ℤ) +
          (if s.status.of then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, Reg.interp,
    Width.bits, Effects.All]
  rw [get_low64, get_low64, set_low64]
  exact hk _ _ _ rfl rfl (adc64_cf_eq _ _ _)

theorem step_mulxq_rm {prog : Program} [WellFormedLayout prog] {k : Nat} {hi lo base : Reg64}
    {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mulx (.low hi .W64) (.low lo .W64) (.mem ⟨some (.reg base), none, .int64 off⟩)))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : ∀ (vlo vhi : BitVec 64),
      (vlo.toNat : ℤ) + 2 ^ 64 * (vhi.toNat : ℤ) =
        (val.toNat : ℤ) * ((s.regs.get64 .rdx).toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := (s.regs.set64 lo vlo).set64 hi vhi }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.setReg, Width.bits, BitVec.unsigned, Effects.All]
    rw [get_low64, set_low64, set_low64]
    exact hk _ _ (mul64_lo_hi_eq val (s.regs.get64 .rdx)))

theorem step_mulxq_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {hi lo src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mulx (.low hi .W64) (.low lo .W64) (.reg (.low src .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (vlo vhi : BitVec 64),
      (vlo.toNat : ℤ) + 2 ^ 64 * (vhi.toNat : ℤ) =
        ((s.regs.get64 src).toNat : ℤ) * ((s.regs.get64 .rdx).toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := (s.regs.set64 lo vlo).set64 hi vhi }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    MachineData.setReg, Width.bits, BitVec.unsigned, Effects.All]
  rw [get_low64, get_low64, set_low64, set_low64]
  exact hk _ _ (mul64_lo_hi_eq (s.regs.get64 src) (s.regs.get64 .rdx))

theorem step_mulq_rm {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Reg64} {off : Int64}
    {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mul (.mem ⟨some (.reg base), none, .int64 off⟩)))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : ∀ (vlo vhi : BitVec 64) (st : StatusFlags),
      (vlo.toNat : ℤ) + 2 ^ 64 * (vhi.toNat : ℤ) =
        ((s.regs.get64 .rax).toNat : ℤ) * (val.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := (s.regs.set64 .rax vlo).set64 .rdx vhi, status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.setReg, Width.bits, BitVec.unsigned, beq_iff_eq,
      reduceCtorEq, ↓reduceIte, Effects.All]
    intro _sf _zf _af _pf
    rw [get_low64, set_low64, set_low64, mul64_mul_eq_ofInt]
    exact hk _ _ _ (mul64_lo_hi_eq (s.regs.get64 .rax) val))

theorem step_mulq_rr {prog : Program} [WellFormedLayout prog] {k : Nat} {src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mul (.reg (.low src .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (vlo vhi : BitVec 64) (st : StatusFlags),
      (vlo.toNat : ℤ) + 2 ^ 64 * (vhi.toNat : ℤ) =
        ((s.regs.get64 .rax).toNat : ℤ) * ((s.regs.get64 src).toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := (s.regs.set64 .rax vlo).set64 .rdx vhi, status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    MachineData.setReg, Width.bits, BitVec.unsigned, beq_iff_eq,
    reduceCtorEq, ↓reduceIte, Effects.All]
  intro _sf _zf _af _pf
  rw [get_low64, get_low64, set_low64, set_low64, mul64_mul_eq_ofInt]
  exact hk _ _ _ (mul64_lo_hi_eq (s.regs.get64 .rax) (s.regs.get64 src))

theorem step_adc_ri0 {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64)) (.imm (.int64 0))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  rw [get_low64, set_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  exact hk _ _ _ rfl (by
    have h := adc64_cf_eq (0 : Int64).toBitVec (s.regs.get64 dst) s.status.cf
    dsimp only at h ⊢
    change _ = _
    simpa [Int64.toBitVec_ofNat] using h)

theorem step_adc_ri0_bv {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64)) (.imm (.int64 0))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with
            regs := s.regs.set64 dst (s.regs.get64 dst + BitVec.ofNat 64 s.status.cf.toNat),
            status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, StatusFlags.from_result, Effects.All]
  rw [get_low64, set_low64]
  simpa [BitVec.truncate, BitVec.setWidth_eq, Int64.toBitVec_ofNat] using hk _

theorem step_mov_mr_add {prog : Program} [WellFormedLayout prog] {k : Nat} {base src : Reg64}
    {c1 c2 : Int64} {old : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg base), none, .add (.int64 c1) (.int64 c2)⟩)
        (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + (c1 + c2).toBitVec) old ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word64At (s.regs.get64 base + (c1 + c2).toBitVec) (s.regs.get64 src) ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  rw [Effects.All, get_low64, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact store64_word hmem (hk _ (storeInt_word hmem))

theorem step_add_rm_add {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64}
    {c1 c2 : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.add (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c1) (.int64 c2)⟩))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + (c1 + c2).toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (val.toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, StatusFlags.from_result]
    rw [Effects.All, get_low64, set_low64]
    exact hk _ _ _ rfl (by
      have h := add64_cf_eq val (s.regs.get64 dst)
      dsimp only at h ⊢
      rw [Int.add_comm ((s.regs.get64 dst).toNat : ℤ) (val.toNat : ℤ)]
      exact h))

theorem step_adc_rm_add {prog : Program} [WellFormedLayout prog] {k : Nat} {dst base : Reg64}
    {c1 c2 : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.reg (.low dst .W64))
        (.regOrMem (.mem ⟨some (.reg base), none, .add (.int64 c1) (.int64 c2)⟩))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + (c1 + c2).toBitVec) val ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 dst).toNat : ℤ) + (val.toNat : ℤ) + (if s.status.cf then 1 else 0) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst v, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, MachineData.setReg, RegOrMem.interp, StatusFlags.from_result]
    rw [Effects.All, get_low64, set_low64]
    exact hk _ _ _ rfl (by
      have h := adc64_cf_eq val (s.regs.get64 dst) s.status.cf
      dsimp only at h ⊢
      rw [Int.add_comm ((s.regs.get64 dst).toNat : ℤ) (val.toNat : ℤ)]
      exact h))

theorem step_add_mr {prog : Program} [WellFormedLayout prog] {k : Nat} {base src : Reg64}
    {off : Int64} {old : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.add (.mem ⟨some (.reg base), none, .int64 off⟩)
        (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) old ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags) (m' : DataMem),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 src).toNat : ℤ) + (old.toNat : ℤ) →
      (m' =⋆ Word64At (s.regs.get64 base + off.toBitVec) v ⋆ R) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with status := st, dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, get_low64, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, StatusFlags.from_result]
    rw [reg_addr_interp]
    simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
    exact store64_word hmem (hk _ _ _ _ rfl (add64_cf_eq _ _) (storeInt_word hmem)))

theorem step_adc_mr {prog : Program} [WellFormedLayout prog] {k : Nat} {base src : Reg64}
    {off : Int64} {old : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.adc (.mem ⟨some (.reg base), none, .int64 off⟩)
        (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word64At (s.regs.get64 base + off.toBitVec) old ⋆ R)
    (hk : ∀ (v : BitVec 64) (cf : Bool) (st : StatusFlags) (m' : DataMem),
      st.cf = cf →
      (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
        ((s.regs.get64 src).toNat : ℤ) + (old.toNat : ℤ) + (if s.status.cf then 1 else 0) →
      (m' =⋆ Word64At (s.regs.get64 base + off.toBitVec) v ⋆ R) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with status := st, dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [Effects.All, get_low64, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact load64_word hmem (by
    dsimp only [MachineData.set, StatusFlags.from_result]
    rw [reg_addr_interp]
    simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
    exact store64_word hmem (hk _ _ _ _ rfl (adc64_cf_eq _ _ _) (storeInt_word hmem)))

theorem step_sub_ri_add {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    {c1 c2 : Int64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.sub (.reg (.low dst .W64)) (.imm (.add (.int64 c1) (.int64 c2)))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ (st : StatusFlags),
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 dst (s.regs.get64 dst - (c1 + c2).toBitVec), status := st },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
    RegOrMem.interp, MachineData.set, MachineData.setReg, Effects.All]
  rw [get_low64, set_low64]
  simp only [BitVec.truncate, BitVec.setWidth_eq]
  exact hk _

theorem step_call_lbl {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label}
    {callee : Int64} {bs : List UInt8} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label lbl) .after_current_instruction))))))
    (hlbl : prog.toExecutable.labels.label? lbl = some callee)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Eq (bs.At (s.regs.get64 .rsp - 8#64)) ⋆ R)
    (hlen : bs.length = 8)
    (hk : Eventually (step1 prog.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64),
          dmem := Mem.storeInt s.dmem (s.regs.get64 .rsp - 8#64) 8
            (prog.toExecutable.addrOf (k + 1)).toBitVec.toInt },
       callee⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!]
  rw [Effects.All, Kraken.Labels.label!_of_label? hlbl, Int64.add_sub_cancel_left]
  exact store64_bytes hmem hlen (by
    rw [Effects.All, Int64.ofBitVec_toBitVec]
    exact hk)

end P384
