module

public import KrakenSDM.Proofs.Bmi2
public import KrakenSDM.Proofs.BitCount
import all Kraken.Mem

open Kraken.X64

/-!
# `bextr`, `bzhi`

Soundness and completeness of Kraken's BMI1 bit field extract `bextr d, src, ctl`
(`VEX.LZ.0F38.W0/W1 F7 /r`) and BMI2 `bzhi d, src, idx` (`VEX.LZ.0F38.W0/W1 F5 /r`), at 32 and 64
bits, from every register and every memory operand in scope, at either address size, with any three
registers (equal ones included). `d` is in `ModRM.reg`, `src` in `ModRM.r/m`, and the control or
index register in `VEX.vvvv`.

- `bextr`: the spec's `top := Min(start + len - 1, operand_size - 1)` and its zero-length and
  out-of-range cases are Kraken's `(src.extractLsb' start len).setWidth` (`bextr_spec`).
- `bzhi`: the spec's slice assignment clearing the bits from `start` up is Kraken's mask
  `(1 <<< start) - 1` (`bzhi_spec`).
- The flags: `bextr` clears CF and OF and sets ZF from the result, and leaves SF, AF and PF
  undefined; `bzhi` sets CF when `start ≥ operand_size`, SF and ZF from the result, clears OF, and
  leaves AF and PF undefined. Kraken chooses a whole `StatusFlags` and keeps the defined ones, so, as
  for `tzcnt` (`Proofs/BitCount.lean`), the undefined values range over `StatusFlags` on both sides
  (`DetStepAllG`, `MemStepAllG`).
- The forms raise #UD without `CPUID.BMI1` (`bextr`) or `CPUID.BMI2` (`bzhi`), which `Inv` provides
  under the instruction's features (`Bx.feat`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The values -/

/-- Kraken's `bextr` value at width `n`: `len` bits of `a` from bit `start`, the two low bytes of
the control `c`. -/
def bextrV (n : Nat) (a c : BitVec n) : BitVec n :=
  (a.extractLsb' (c.take 8).toNat (c.extractLsb' 8 8).toNat).setWidth n

/-- Kraken's `bzhi` value at width `n`: `a` with the bits from the index (the low byte of `c`) up
cleared, when the index is below `n`. -/
def bzhiV (n : Nat) (a c : BitVec n) : BitVec n :=
  if (c.take 8).toNat < n then a &&& ((1#n <<< (c.take 8).toNat) - 1) else a

theorem slice_lo8 (n : Nat) (c : BitVec n) :
    Isa.Unsigned (Sliceable.slice (⟨n, c⟩ : Bits) (0 : Int) (8 : Int)) = ((c.take 8).toNat : Int) := by
  simp [Isa.Unsigned, BitVec.take]

theorem slice_hi8 (n : Nat) (c : BitVec n) :
    Isa.Unsigned (Sliceable.slice (⟨n, c⟩ : Bits) (8 : Int) (8 : Int)) = ((c.extractLsb' 8 8).toNat : Int) := by
  simp [Isa.Unsigned]

/-- The spec's `bextr` result, `Zero` when `len` is 0 or `start` is above `top`, else
`Zero_Extend(src1[top:start])`, is Kraken's `extractLsb'`. -/
theorem bextr_spec (n : Nat) (a : BitVec n) (st ln : Nat) :
    (if Logic.or (IsaEq.eq (ln : Int) (0 : Int)) (decide ((st : Int) > Isa.Min ((st + ln : Int) - 1) ((n : Int) - 1)))
      then Isa.Zero (n : Int)
      else Isa.Zero_Extend (Sliceable.slice (⟨n, a⟩ : Bits) (st : Int)
        ((Isa.Min ((st + ln : Int) - 1) ((n : Int) - 1) - st) + 1)) (n : Int)) =
      ⟨n, (a.extractLsb' st ln).setWidth n⟩ := by
  simp only [Logic.or, IsaEq.eq, Isa.Min, Isa.Zero, Isa.Zero_Extend, Sliceable.slice, checked]
  split <;> rename_i h <;> simp only [Int.toNat_natCast, Bits.mk.injEq, heq_eq_eq, true_and] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and, Int.toNat_natCast]
  · by_cases h1 : i < ln <;> by_cases h2 : st + i < n
    · simp at h; omega
    · simp [h1, BitVec.getLsbD_of_ge a (st + i) (by omega)]
    · simp [h1]
    · simp [h1]
  · by_cases h2 : st + i < n
    · simp at h
      have : (i < (min ((st : Int) + ln - 1) ((n : Int) - 1) - st + 1).toNat) = (i < ln) := by
        apply propext; omega
      simp [this]
    · simp [BitVec.getLsbD_of_ge a (st + i) (by omega)]

/-- The mask `(1 <<< st) - 1` has exactly the bits below `st`. -/
theorem lowMask_getLsbD (n st i : Nat) (hst : st < n) :
    ((1#n <<< st) - 1).getLsbD i = (decide (i < n) && decide (i < st)) := by
  have hp : 2 ^ st < 2 ^ n := Nat.pow_lt_pow_right (by decide) hst
  have hp1 : 1 ≤ 2 ^ st := Nat.one_le_two_pow
  have h1 : (1#n <<< st).toNat = 2 ^ st := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.one_mod_eq_one.mpr (by omega), Nat.shiftLeft_eq,
      Nat.one_mul, Nat.mod_eq_of_lt hp]
  have : (1#n <<< st) - 1 = BitVec.ofNat n (2 ^ st - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, show (1 : BitVec n).toNat = 1 from by simp; omega,
      show 2 ^ n - 1 + 2 ^ st = (2 ^ st - 1) + 2 ^ n by omega, Nat.add_mod_right]
  rw [this, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

/-- The spec's `bzhi` slice assignment, `result[operand_size-1:start] := 0`, is Kraken's mask. -/
theorem bzhi_spec (n : Nat) (a : BitVec n) (st : Nat) (hst : st < n) :
    Isa.setSlice (⟨n, a⟩ : Bits) (st : Int) (((n : Int) - 1 - st) + 1) (Isa.Zero ((n : Int) - st)) =
      ⟨n, a &&& ((1#n <<< st) - 1)⟩ := by
  simp only [Isa.setSlice, Isa.Zero, checked]
  simp only [Bits.mk.injEq, heq_eq_eq, true_and]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, lowMask_getLsbD n st i hst]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < st
  · simp [h]
  · have h2 : (i - st < n) := by omega
    have h3 : ((i - st : Nat) : Int) < (n : Int) - 1 - st + 1 := by omega
    simp [h, h2, h3]

private theorem int_nat_flags :
    ((11 : Int)) = ((11 : Nat) : Int) ∧ ((7 : Int)) = ((7 : Nat) : Int) ∧ ((6 : Int)) = ((6 : Nat) : Int) ∧
      ((4 : Int)) = ((4 : Nat) : Int) ∧ ((2 : Int)) = ((2 : Nat) : Int) ∧ ((0 : Int)) = ((0 : Nat) : Int) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Instr_BEXTR_run (n : Nat) (a c : BitVec n) (σ : St) :
    (Instr_BEXTR n ⟨n, a⟩ ⟨n, c⟩).run σ =
      .choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
        .ok (⟨n, bextrV n a c⟩, { σ with
          rflags := setStatus σ.rflags false (p.getLsbD 0) (af.getLsbD 0) (bextrV n a c == 0) (s.getLsbD 0) false }) := by
  obtain ⟨h11, h7, h6, h4, h2, h0⟩ := int_nat_flags
  simp only [Instr_BEXTR, slice_lo8, slice_hi8, bextr_spec]
  simp [-Isa.setSlice_mk, bextrV, Isa.Is_Zero,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec]
  simp only [h11, h7, h6, h4, h2]
  simp only [h0, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  simp [setStatus]

theorem Instr_BZHI_run (n : Nat) (a c : BitVec n) (σ : St) :
    (Instr_BZHI n ⟨n, a⟩ ⟨n, c⟩).run σ =
      .choose 1 fun af => .choose 1 fun p =>
        .ok (⟨n, bzhiV n a c⟩, { σ with
          rflags := setStatus σ.rflags (decide ((c.take 8).toNat ≥ n)) (p.getLsbD 0) (af.getLsbD 0)
            (bzhiV n a c == 0) (bzhiV n a c).msb false }) := by
  obtain ⟨h11, h7, h6, h4, h2, h0⟩ := int_nat_flags
  by_cases hst : (c.take 8).toNat < n
  · have hs : decide (((c.take 8).toNat : Int) < (n : Int)) = true := by simp; omega
    simp only [Instr_BZHI, slice_lo8, hs, ite_true, bzhi_spec n a _ hst]
    simp [-Isa.setSlice_mk, bzhiV, hst, Isa.Is_Zero,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, Isa.unspec]
    simp only [h11, h7, h6, h4, h2]
    simp only [h0, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind]
    simp [setStatus]
  · have hs : decide (((c.take 8).toNat : Int) < (n : Int)) = false := by simp; omega
    simp only [Instr_BZHI, slice_lo8, hs, Bool.false_eq_true, ite_false]
    simp [-Isa.setSlice_mk, bzhiV, hst, Isa.Is_Zero,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, Isa.unspec]
    simp only [h11, h7, h6, h4, h2]
    simp only [h0, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind]
    simp [setStatus]

/-! ## Kraken's side -/

/-- `bextr` and `bzhi`. -/
inductive Bx
  | bextr
  | bzhi
  deriving DecidableEq

/-- The encoder's operation for each. -/
def Bx.ops : Bx → Bmi3
  | .bextr => .bextr
  | .bzhi => .bzhi

/-- Kraken's constructor for each. -/
def Bx.op : Bx → {w : Width} → Reg w → RegOrMem w → Reg w → Operation w
  | .bextr, _, d, s, c => .bextr d s c
  | .bzhi, _, d, s, c => .bzhi d s c

/-- The value written to the destination, from the source `a` and the control or index `c`. -/
def Bx.res : Bx → (w : Width) → BitVec w.bits → BitVec w.bits → BitVec w.bits
  | .bextr, w, a, c => bextrV w.bits a c
  | .bzhi, w, a, c => bzhiV w.bits a c

/-- The status flags after the operation, given the chosen values `f` of the undefined ones. -/
def Bx.fl : Bx → (w : Width) → StatusFlags → BitVec w.bits → BitVec w.bits → StatusFlags
  | .bextr, w, f, a, c => { f with cf := false, zf := bextrV w.bits a c == 0, of := false }
  | .bzhi, w, f, a, c =>
    { f with
      cf := (c.take 8).toNat ≥ w.bits, zf := bzhiV w.bits a c == 0, sf := (bzhiV w.bits a c).msb, of := false }

/-- Kraken's state after `op` into `d` of source `a` with control or index `c`. -/
def bxK (op : Bx) (w : Width) (d : Reg64) (a c : BitVec w.bits) (s : MachineData) (pc : Int64) (f : StatusFlags) :
    MachineState :=
  ⟨{ s.setReg (.low d w) (op.res w a c) with status := op.fl w f a c }, pc⟩

theorem interp_bx_rr [Labels] (op : Bx) (w : Width) (d s c : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (op.op (.low d w) (.reg (.low s w)) (.low c w))) st p).All post ↔
      ∀ f, post (bxK op w d (st.regs.get (.low s w)) (st.regs.get (.low c w)) st p.upper f) := by
  cases op <;> cases w <;>
    simp only [Bx.op, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All] <;> rfl

theorem interp_bx_rm [Labels] (op : Bx) (a w : Width) (d c : Reg64) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular a w (op.op (.low d w) (.mem m) (.low c w))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      ∀ f, post (bxK op w d (BitVec.ofInt w.bits i) (st.regs.get (.low c w)) st p.upper f) := by
  cases op <;>
  · simp only [Bx.op, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes with
    | none => simp [Kraken.Effects.All]
    | some i =>
      simp only [Option.some.injEq, exists_eq_left']
      cases w <;> rfl

/-! ## The spec's side -/

/-- The spec's computation of `op` (`Instr_BEXTR`, `Instr_BZHI`). -/
def Bx.instr : Bx → Int → Bits → Bits → M Bits
  | .bextr => Instr_BEXTR
  | .bzhi => Instr_BZHI

/-- The `CPUID` check of `op`'s forms. -/
def Bx.cond : Bx → Instruction_Context → M Bool
  | .bextr => «cond_CPUID(BMI1)»
  | .bzhi => «cond_CPUID(BMI2)»

/-- The processor feature each form checks: `CPUID.BMI1` for `bextr`, `CPUID.BMI2` for `bzhi`. -/
def Bx.feat : Bx → St → Prop
  | .bextr, σ => σ.cpuidBmi1 = true
  | .bzhi, σ => σ.cpuidBmi2 = true

/-- The checks of the forms, for a decode with `VEX.L` clear, `VEX.W` set at 64 bits and clear at 32,
and no `lock`, on a processor with the feature. -/
theorem bx_conds (op : Bx) (w : Width) (hw : w = .W32 ∨ w = .W64) (σ : St) (h : Inv σ) (hP : op.feat σ)
    (c : Instruction_Context) (hLL : c.vex_LL = Isa.bv 2 0) (hW : c.rex_w = Isa.bv 1 (w == .W64).toNat) :
    (cond_ModeRealOrVirtual c).run σ = .ok (false, σ) ∧ (op.cond c).run σ = .ok (false, σ) ∧
      (cond_VEX_L_1 c).run σ = .ok (false, σ) ∧ (bmi2WCheck w c).run σ = .ok (false, σ) := by
  refine ⟨cond_ModeRealOrVirtual_run σ h c, ?_, ?_, ?_⟩
  · cases op
    · simp only [Bx.feat] at hP; simp [Bx.cond, «cond_CPUID(BMI1)», CPUID_BMI1, hP]
    · simp only [Bx.feat] at hP; simp [Bx.cond, «cond_CPUID(BMI2)», CPUID_BMI2, hP]
  · simp only [cond_VEX_L_1]; rw [hLL]; rfl
  · rcases hw with rfl | rfl <;> simp only [bmi2WCheck, cond_VEX_W_0, cond_VEX_W_1] <;> rw [hW] <;> rfl

/-- The body of the register forms of `op` at width `w`. -/
def bxRR (op : Bx) (w : Width) (d : Decode) : M Unit := do
  let src1 := (← Read_GPR ((d.context.rex_b4 ++ d.context.rex_b3) ++ d.rm) (w.bits : Int))
  let src2 := (← Read_GPR (d.context.evex_v4 ++ d.context.vvvv) (w.bits : Int))
  if (Logic.not (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← op.cond d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  Next_IP_write d.ip
  let result := (← op.instr (w.bits : Int) src1 src2)
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result

theorem bxForm_rr (op : Bx) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (bmi3Form op.ops (w == .W64) false) d = bxRR op w d := by
  rcases hw with rfl | rfl <;> cases op <;> rfl

/-- What `op` does once its sources are read: the spec's form from `Next_IP` on, and the step's end. -/
def bxTail (op : Bx) (w : Width) (d : Reg64) (nip : BitVec 64) (src1 src2 : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let result ← op.instr (w.bits : Int) src1 src2
  Write_GPR (idx d) result
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's state after `op` into `d` of `a` with control or index `c`, ending at `nip`. -/
def bxS (op : Bx) (w : Width) (d : Reg64) (a c : BitVec w.bits) (σ : St) (nip : BitVec 64) (f : StatusFlags) : St :=
  { regPost w d (op.res w a c) σ nip with rflags := setFlags σ.rflags (op.fl w f a c) }

theorem picks3 {α} (r : StatusFlags → α) (c0 z0 o0 : Bool)
    (hr : ∀ f : StatusFlags, r f = r ⟨c0, f.pf, f.af, z0, f.sf, o0⟩) :
    (Outcome.choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
      .ok (r ⟨c0, p.getLsbD 0, af.getLsbD 0, z0, s.getLsbD 0, o0⟩)).PicksAll r := by
  intro P
  refine ⟨fun h f => ?_, fun h s af p => h _⟩
  have := h (BitVec.ofBool f.sf) (BitVec.ofBool f.af) (BitVec.ofBool f.pf)
  simp only [Outcome.All, BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at this
  rw [hr]; exact this

theorem picks2 {α} (r : StatusFlags → α) (c0 z0 s0 o0 : Bool)
    (hr : ∀ f : StatusFlags, r f = r ⟨c0, f.pf, f.af, z0, s0, o0⟩) :
    (Outcome.choose 1 fun af => .choose 1 fun p =>
      .ok (r ⟨c0, p.getLsbD 0, af.getLsbD 0, z0, s0, o0⟩)).PicksAll r := by
  intro P
  refine ⟨fun h f => ?_, fun h af p => h _⟩
  have := h (BitVec.ofBool f.af) (BitVec.ofBool f.pf)
  simp only [Outcome.All, BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at this
  rw [hr]; exact this

theorem bxTail_run (op : Bx) (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a c : BitVec w.bits) :
    ((bxTail op w d nip ⟨w.bits, a⟩ ⟨w.bits, c⟩).run (resetStep σ)).PicksAll
      (fun f => ((), bxS op w d a c σ nip f)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw v
  cases op
  · refine PicksAll.congr ?_ (picks3 _ false (bextrV w.bits a c == 0) false (fun f => rfl))
    simp only [bxTail, Bx.instr, run_bind, Outcome.bind, run_Next_IP_write, Instr_BEXTR_run, Outcome.bind_choose]
    simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
      run_Next_IP, run_RIP_write]
    rfl
  · refine PicksAll.congr ?_ (picks2 _ (decide ((c.take 8).toNat ≥ w.bits)) (bzhiV w.bits a c == 0)
      (bzhiV w.bits a c).msb false (fun f => rfl))
    simp only [bxTail, Bx.instr, run_bind, Outcome.bind, run_Next_IP_write, Instr_BZHI_run, Outcome.bind_choose]
    simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
      run_Next_IP, run_RIP_write]
    rfl

/-! ## Relating the two sides -/

theorem bx_rel (op : Bx) (w : Width) (hw : Wide w) (d : Reg64) (a c : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (f : StatusFlags) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (bxS op w d a c σ pc.toBitVec f) ∧ (bxS op w d a c σ pc.toBitVec f).fixed = σ.fixed ∧
      Rel (bxK op w d a c s pc f) (bxS op w d a c σ pc.toBitVec f) := by
  have hac : (setFlags σ.rflags (op.fl w f a c)).getLsbD 18 = σ.rflags.getLsbD 18 := by
    simp only [setFlags, setStatus_ac]
  have hfl : flagsOf (setFlags σ.rflags (op.fl w f a c)) = op.fl w f a c := by
    simp only [setFlags, flagsOf_setStatus]
  have hdf : (setFlags σ.rflags (op.fl w f a c)).getLsbD 10 = σ.rflags.getLsbD 10 := by
    simp only [setFlags, setStatus_df]
  have h2 := regPost_rel w hw d (op.res w a c) s σ pc pc' hinv hrel
  exact ⟨h2.1.congr rfl hac, rfl, { h2.2 with flags := hfl, df := hdf.trans hrel.df }⟩

/-! ## From a register -/

theorem rows_bx_op (op : Bx) (a w : Width) (d : Reg w) (src : RegOrMem w) (c : Reg w) (val : Val) :
    rows (.regular a w (op.op d src c)) val =
      if a == .W64 then bmi3Rows op.ops w d src c
      else if a == .W32 then rows32 src.mem? (bmi3Rows op.ops w d src c)
      else [] := by
  cases op <;> cases a <;> rfl

theorem bxForm_digits (op : Bx) (q m : Bool) : (bmi3Form op.ops q m).digits = [] := by
  cases op <;> cases q <;> cases m <;> rfl

theorem bxForm_vexOk (op : Bx) (q m : Bool) : (bmi3Form op.ops q m).encoding.vexOk = true := by
  cases op <;> cases q <;> cases m <;> rfl

theorem bxForm_vex (op : Bx) (q m : Bool) :
    vexFieldsOf (bmi3Form op.ops q m) = fun v => { mmmmm := 2, L := 0, pp := 0, vvvv := v } := by
  funext v; cases op <;> cases q <;> cases m <;> rfl

/-- What `encode` gives for `op` from a register: `VEX.LZ.0F38.W0/W1 F7 /r` or `F5 /r`, laid out as
`decodeForm_run_vex` needs. -/
theorem encode_bx_rr (op : Bx) (w : Width) (d s c : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (op.op (.low d w) (.reg (.low s w)) (.low c w))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = bmi3Form op.ops (w == .W64) false ∧ e.bytes.length = e.ipOffset ∧
      VexLayout e ∧ e.vexF = { mmmmm := 2, L := 0, pp := 0, vvvv := c.num } ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.rexW = (w == .W64) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_bx_op] at hr
  simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true] at hr
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [bmi3Rows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;> cases op <;>
    simp (config := {decide := true}) only [bmi3Rows, ite_true, List.mem_singleton, Place.ofReg, Place.ofRm, regNum,
      isMem, hb32, hb64] at hr <;>
    subst hr <;>
    have hl := vexRow_layout _ _ _ _ _ e hm (bxForm_vexOk _ _ _) (Reg64.num_lt c)
      (by simp [Place.ok, Reg64.num_lt]) rfl (by cases d <;> cases s <;> trivial) (fun _ => rfl) <;>
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM, bmi3Form, Bx.ops] at hm <;>
    subst hm <;>
    refine ⟨rfl, ?_, hl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp [Fields.vexBytes]

/-- The feature each form checks holds wherever the instruction may run. -/
theorem bx_feature (op : Bx) {a : Width} (w : Width) (d : Reg w) (src : RegOrMem w) (c : Reg w) :
    ∀ F : Features, (Instr.regular a w (op.op d src c)).features ≤ F → ∀ σ, Inv σ F → op.feat σ := by
  intro F hF σ h
  cases op
  · exact h.bmi1 (hF.2.2.2.2.1 rfl)
  · exact h.bmi2 (hF.2.2.2.1 rfl)

/-- The spec's `op` from a register, for a decode whose fields name `d`, `s` and the control `c`. -/
theorem BX_RR_run (op : Bx) (w : Width) (hw : w = .W32 ∨ w = .W64) (d s c : Reg64) (σ : St) (h : Inv σ)
    (hP : op.feat σ) (dc : Decode)
    (hsrc : (dc.context.rex_b4 ++ dc.context.rex_b3) ++ dc.rm = idx s)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx d)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx c) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((bmi3Form op.ops (w == .W64) false).run dc)).run σ =
      (bxTail op w d nip ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ ⟨w.bits, (σ.gpr c.fin).setWidth w.bits⟩).run
        (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hm, hbm, hl1, hwc⟩ := bx_conds op w hw (resetStep σ) (Inv_resetStep σ h) (by cases op <;> exact hP)
    dc.context hLL hW
  have hck : (Logic.not (IsaEq.eq dc.context.vex_LL (Isa.bv 2 0x0))) = false := by rw [hLL]; decide
  rw [bxForm_rr op w hw]
  simp only [step, bxRR, hsrc, hdst, hv, hip, hck, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_GPR_run (resetStep σ) hlma hcs, Outcome.bind, slice_low, cond_LockPrefix_run, hlock, hm, hbm, hl1,
    hwc, Bool.false_eq_true, ite_false, bxTail, run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]
  rfl

theorem runsAs_vex (i : Instr)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      VexLayout e) : ∀ [Labels], RunsAs Sdm.runAtV i :=
  fun p choice e he σ hσ hp hrip => Sdm.run_eq_vex e p σ hσ hp hrip (hl p choice e he)

/-- Kraken's `op` into `d` of `s` with control `c` matches Intel's spec at 32 and 64 bits, any
registers. -/
theorem bx_rr_matches (op : Bx) (w : Width) (d s c : Reg64) :
    MatchesSDM (.regular .W64 w (op.op (.low d w) (.reg (.low s w)) (.low c w))) := by
  refine matches_of_stepAllWithG Sdm.runAtV StatusFlags _ _ (bx_feature op w _ _ _)
    (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hP => ⟨?_⟩)
    (runsAs_vex _ fun p choice e he => (encode_bx_rr op w d s c choice _ e he).2.2.2.1)
  obtain ⟨hw, hf, hlen, -, hvf, hrm, hR, hB, hW⟩ := encode_bx_rr op w d s c choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, ← hrel.gpr]
  have hy : (σ.gpr c.fin).setWidth w.bits = s₀.regs.get (.low c w) := by rw [Reg64s.get_low, ← hrel.gpr]
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      (bxTail op w d p.upper.toBitVec ⟨w.bits, s₀.regs.get (.low s w)⟩ ⟨w.bits, s₀.regs.get (.low c w)⟩).run
        (resetStep σ) := by
    simp only [Sdm.runAtV, hf]
    rw [BX_RR_run op w hw d s c σ hinv hP _
      (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hB, Option.getD_some]; rfl)
      (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hR, Option.getD_some]; rfl)
      (by simp only [Enc.decodeV, ctxV, ctx0, hvf]; exact idx_vvvv c)
      (by simp only [Enc.decodeV, ctxV, hvf]) rfl
      (by simp only [Enc.decodeV, ctxV, hW]) p.upper.toBitVec (by rw [← hu]; rfl), hx, hy]
  refine ⟨fun f => bxS op w d (s₀.regs.get (.low s w)) (s₀.regs.get (.low c w)) σ p.upper.toBitVec f,
    fun f => bxK op w d (s₀.regs.get (.low s w)) (s₀.regs.get (.low c w)) s₀ p.upper f, ?_, fun f => ?_,
    interp_bx_rr op w d s c s₀ p⟩
  · rw [hrun]; exact bxTail_run op w hw' d σ hinv _ _ _
  · exact bx_rel op w hw' d _ _ s₀ σ p.upper _ f hinv hrel

/-! ### From memory -/

/-- The body of the memory forms of `op` at width `w`. -/
def bxRM (op : Bx) (w : Width) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let src2 := (← Read_GPR (d.context.evex_v4 ++ d.context.vvvv) (w.bits : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← op.cond d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  let src1 := (← Logical_Mem_Read segment effective_address (w.bits : Int))
  Next_IP_write next_ip0
  let result := (← op.instr (w.bits : Int) src1 src2)
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result

theorem bxForm_rm (op : Bx) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (bmi3Form op.ops (w == .W64) true) d = bxRM op w d := by
  rcases hw with rfl | rfl <;> cases op <;> rfl

/-- An encoding of `op` has `VEX.W` set exactly at 64 bits (`q`). -/
theorem bx_rexW (op : Bx) (e : Enc) (q m : Bool) (hf : e.form = bmi3Form op.ops q m) (hl : VexLayoutA e) :
    e.fields.rexW = q := by
  obtain ⟨_, hfits, -⟩ := hl
  obtain ⟨vf, hvf, -, hWv, -⟩ := hfits.vform
  rw [hf] at hvf
  cases op <;> cases q <;> cases m <;> simp [bmi3Form, Bx.ops, form_encoding] at hvf <;> exact hWv _ (by rw [← hvf])

/-- The rows of `op` from memory at address size `a`: those at 64 bits, with a `67` at 32 bits. -/
theorem bx_m_rowsA (op : Bx) {a : Width} (haw : AddrW a) (w : Width) (d : Reg w) (m : AddrExpr) (c : Reg w)
    (val : Val) (q : Row) (hq : q ∈ rows (.regular a w (op.op d (.mem m) c)) val) :
    q ∈ (bmi3Rows op.ops w d (.mem m) c).map (·.withAsz (a == .W32)) := by
  rw [rows_bx_op] at hq
  rcases haw with rfl | rfl
  · simp only [show (Width.W32 == Width.W64) = false from rfl, show (Width.W32 == Width.W32) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true] at hq
    unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true] at hq
    have h : (bmi3Rows op.ops w d (.mem m) c).map (·.withAsz false) = bmi3Rows op.ops w d (.mem m) c := by
      unfold bmi3Rows; split <;> rfl
    show q ∈ (bmi3Rows op.ops w d (.mem m) c).map (·.withAsz false)
    rw [h]; exact hq

theorem encode_bx_rmA (op : Bx) {a : Width} (haw : AddrW a) (w : Width) (d c : Reg64) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular a w (op.op (.low d w) (.mem m) (.low c w))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = bmi3Form op.ops (w == .W64) true ∧ VexLayoutA e ∧ e.fields.asz = (a == .W32) ∧
      e.vexF = { mmmmm := 2, L := 0, pp := 0, vvvv := c.num } ∧ e.fields.rexW = (w == .W64) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := bx_m_rowsA op haw w _ m _ val r hr
  generalize (a == .W32) = a' at hr ⊢
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [bmi3Rows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;>
    simp (config := {decide := true}) only [bmi3Rows, ite_true, List.map_cons, List.map_nil, List.mem_singleton,
      Place.ofReg, Place.ofRm, regNum, isMem, hb32, hb64] at hr <;>
    subst hr <;>
    obtain ⟨hf, hl, ha, hv, rest⟩ := encode_vex_mem_row_vvvvA val wide _ d.num (Reg64.num_lt d) c.num
      (Reg64.num_lt c) m (bxForm_digits _ _ _) (bxForm_vexOk _ _ _) (by cases op <;> rfl)
      (by cases op <;> rfl) a' e hm <;>
    exact ⟨hf, hl, ha, by rw [hv, bxForm_vex], bx_rexW op e _ _ hf hl, wide, rest⟩

/-- The spec's `op` from memory, up to the memory read, for a decode whose fields name `d` and the
control `c` and whose effective address is `addr`. -/
theorem BX_RM_step (op : Bx) (w : Width) (hw : w = .W32 ∨ w = .W64) (d c : Reg64) (σ : St) (h : Inv σ)
    (hP : op.feat σ) (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm)
    {a : Width} (has : dc.address_size = a.bits)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx d)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx c) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((bmi3Form op.ops (w == .W64) true).run dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (bxTail op w d nip r.1 ⟨w.bits, (σ.gpr c.fin).setWidth w.bits⟩).run r.2 := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hm, hbm, hl1, hwc⟩ := bx_conds op w hw (resetStep σ) (Inv_resetStep σ h) (by cases op <;> exact hP)
    dc.context hLL hW
  have hck : (Logic.not (IsaEq.eq dc.context.vex_LL (Isa.bv 2 0x0))) = false := by rw [hLL]; decide
  rw [bxForm_rm op w hw]
  simp only [step, bxRM, hmod, hrm, has, hip, hdst, hv, hck, run_bind, run_Branch_Taken_write, run_modify,
    Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_GPR_run (resetStep σ) hlma hcs, slice_low]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, hm, hbm, hl1, hwc, Bool.false_eq_true, ite_false, bxTail,
    run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]
  rfl

/-- Kraken's `op` into `d` of memory with control `c` matches Intel's spec at 32 and 64 bits, for
every memory operand in scope, at either address size. -/
theorem bx_rm_matchesA (op : Bx) {a : Width} (haw : AddrW a) (w : Width) (d c : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular a w (op.op (.low d w) (.mem m) (.low c w))) := by
  refine matches_of_memAllWithG Sdm.runAtVA StatusFlags _ _ (bx_feature op w _ _ _)
    (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hP => ⟨?_⟩)
    (runsAs_vexA _ fun p choice e he => (encode_bx_rmA op haw w d c m choice _ e he).2.2.1)
  obtain ⟨hw, hf, -, hasz, hvf, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_bx_rmA op haw w d c m choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := BX_RM_step op w hw d c σ hinv hP (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, hrm, hR, Option.getD_some]; rfl)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvf]; exact idx_vvvv c)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf]) rfl
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hW]) _ _ _ rfl hEA
  have hy : (σ.gpr c.fin).setWidth w.bits = s₀.regs.get (.low c w) := by rw [Reg64s.get_low, ← hrel.gpr]
  rw [hy] at hstep
  refine ⟨resetStep σ, w, seg, memAddrA a s₀.regs.get64 p.upper.toBitVec m dp, .Memory_Read,
    fun r => bxTail op w d p.upper.toBitVec r ⟨w.bits, s₀.regs.get (.low c w)⟩,
    fun v f => bxS op w d (BitVec.ofInt w.bits v) (s₀.regs.get (.low c w)) σ p.upper.toBitVec f,
    fun v f => bxK op w d (BitVec.ofInt w.bits v) (s₀.regs.get (.low c w)) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtVA, hf]; exact hstep, interp_bx_rm op a w d c m s₀ p dp hdp,
    fun v _ => ⟨bxTail_run op w hw' d σ hinv _ _ _, fun f => ?_⟩⟩
  exact bx_rel op w hw' d _ _ s₀ σ p.upper _ f hinv hrel

/-! ## Coverage -/

theorem bx_placeable (op : Bx) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg w) (src : RegOrMem w)
    (c : Reg w) : Placeable (.regular .W64 w (op.op d src c)) :=
  placeable_of_one_row _ (vexRow (bmi3Form op.ops (w == .W64) (isMem src)) (regNum c).1 [.ofReg d, .ofRm src])
    fun val => by rw [rows_bx_op]; rcases hw with rfl | rfl <;> rfl

/-- Every `op` at 32 or 64 bits, from a register or an in-scope memory operand, has `MatchesSDM` and
`Placeable`. -/
theorem bx_proved (op : Bx) (w : Width) (d : Reg w) (src : RegOrMem w) (c : Reg w)
    (h : (w == .W32 || w == .W64) = true) :
    MatchesSDM (.regular .W64 w (op.op d src c)) ∧ Placeable (.regular .W64 w (op.op d src c)) := by
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  refine ⟨?_, bx_placeable op w hw d src c⟩
  cases d with
  | low d _ =>
    cases c with
    | low c _ =>
      rcases src with s | m
      · cases s with
        | low s _ => exact bx_rr_matches op w d s c
        | _ => exact absurd hw' id
      · exact bx_rm_matchesA op (.inr rfl) w d c m
    | _ => exact absurd hw' id
  | _ => exact absurd hw' id

/-- Every `op` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory operand in
scope there (`memInScope32`), at 32 or 64 bits, it has the row at 64 bits with a `67` before the VEX
prefix, and otherwise none. -/
theorem bx32_proved (op : Bx) (w : Width) (d : Reg w) (src : RegOrMem w) (c : Reg w) :
    MatchesSDM (.regular .W32 w (op.op d src c)) ∧ Placeable (.regular .W32 w (op.op d src c)) := by
  have hrows : ∀ val, rows (.regular .W32 w (op.op d src c)) val = rows32 src.mem? (bmi3Rows op.ops w d src c) :=
    fun val => by rw [rows_bx_op]; rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with s | m
    · cases h
    · by_cases hw : w = .W32 ∨ w = .W64
      · have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
        cases d with
        | low d _ =>
          cases c with
          | low c _ =>
            refine ⟨bx_rm_matchesA op (.inl rfl) w d c m, ?_⟩
            rcases hw with rfl | rfl <;>
              exact placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
          | _ => exact absurd hw' id
        | _ => exact absurd hw' id
      · exact matches_of_no_rows _ fun val => by
          rw [hrows]; unfold rows32; rw [h]
          cases w <;> first | exact absurd (.inl rfl) hw | exact absurd (.inr rfl) hw | rfl

end KrakenSDM.Spec
