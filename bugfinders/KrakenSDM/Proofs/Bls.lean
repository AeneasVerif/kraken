module

public import KrakenSDM.Proofs.Bmi2
public import KrakenSDM.Proofs.BitCount
import all Kraken.Mem

open Kraken.X64

/-!
# `blsi`, `blsmsk`, `blsr`

Soundness and completeness of Kraken's BMI1 operations on the lowest set bit, `blsi d, src`
(`VEX.LZ.0F38.W0/W1 F3 /3`), `blsmsk` (`/2`) and `blsr` (`/1`), at 32 and 64 bits, from every register
and every memory operand in scope, at either address size, with any destination (`VEX.vvvv`), the
source register included.

- The spec finds the lowest set bit with `Count_Trailing_Zero_Bits` and writes a single bit or a range
  (`result[i] := 1`, `result[i:0] := All_Ones(i+1)`, `result[i] := 0`), with a zero source a separate
  case; Kraken computes `(-a) &&& a`, `(a - 1) ^^^ a` and `(a - 1) &&& a`. `getLsbD_neg_ctz` and
  `getLsbD_sub_one_ctz` give the bits of `-a` and `a - 1` around the lowest set bit at any width, from
  which `blsi_val`, `blsmsk_val` and `blsr_val` follow; a zero source gives the same values on both
  sides (`Bls.instr_run`).
- CF as each instruction defines it, ZF from the result (`blsmsk` clears it), SF the result's top bit,
  OF clear on both sides; AF and PF are `UNSPECIFIED` in the spec and undefined in Kraken, which
  chooses a whole `StatusFlags` and keeps the defined ones, so the undefined values range over
  `StatusFlags` on both sides (`picks2`, as `Proofs/BitCount.lean`).
- The forms raise #UD without `CPUID.BMI1`, which `Inv` provides under the instruction's feature
  (`bmi1`), and check none of the AVX state. The proofs use the VEX glue with the undefined values
  ranging over `StatusFlags` (`matches_of_stepAllWithG`, `matches_of_memAllWithG`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The bit identities -/

/-- Bit `i` of `-a` is bit `i` of `a`, flipped above the lowest set bit. -/
theorem getLsbD_neg_ctz {n : Nat} (a : BitVec n) (i : Nat) (hi : i < n) :
    (-a).getLsbD i = (a.getLsbD i ^^ decide (a.ctz.toNat < i)) := by
  rw [BitVec.getLsbD_neg]
  simp only [hi, decide_true, Bool.true_and]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, hj, hb⟩
    refine Nat.lt_of_not_le fun hc => ?_
    rw [BitVec.getLsbD_false_of_lt_ctz (by omega)] at hb
    exact Bool.false_ne_true hb
  · intro hk
    have h0 : a ≠ 0#n := by
      intro h0; subst h0; simp [BitVec.toNat_ctz] at hk; omega
    exact ⟨_, hk, BitVec.getLsbD_true_ctz_of_ne_zero h0⟩

/-- Bit `i` of `a - 1` is bit `i` of `a`, flipped up to the lowest set bit. -/
theorem getLsbD_sub_one_ctz {n : Nat} (a : BitVec n) (i : Nat) (hi : i < n) :
    (a - 1#n).getLsbD i = !(a.getLsbD i ^^ decide (a.ctz.toNat < i)) := by
  rw [show a - 1#n = ~~~(-a) by rw [BitVec.not_eq_neg_add, BitVec.neg_neg]]
  simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and, getLsbD_neg_ctz a i hi]

theorem ctz_of_zero {n : Nat} : (0#n).ctz.toNat = n := by simp [BitVec.toNat_ctz]

theorem ctz_lt {n : Nat} (a : BitVec n) (h : a ≠ 0#n) : a.ctz.toNat < n :=
  BitVec.lt_of_getLsbD (BitVec.getLsbD_true_ctz_of_ne_zero h)

theorem zero_mk (n : Nat) : Isa.Zero (n : Int) = ⟨n, 0#n⟩ := by simp [Isa.Zero]

theorem blsi_val {n : Nat} (a : BitVec n) (h0 : a ≠ 0#n) :
    Isa.setSlice (Isa.Zero (n : Int)) ((a.ctz.toNat : Nat) : Int) 1 (Isa.bv 1 1) = ⟨n, (-a) &&& a⟩ := by
  have hk := ctz_lt a h0
  have ht := BitVec.getLsbD_true_ctz_of_ne_zero h0
  rw [zero_mk, Isa.setSlice_mk]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Isa.bv, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, getLsbD_neg_ctz a i hi, hi,
    Int.toNat_natCast, Int.toNat_one]
  rcases Nat.lt_trichotomy i a.ctz.toNat with h | h | h
  · simp [BitVec.getLsbD_false_of_lt_ctz h, h, Nat.not_le_of_lt h]
  · subst h; simp only [ht]; simp [show 0 < n by omega]
  · have : ¬ i - a.ctz.toNat < 1 := by omega
    simp [h, this, Nat.le_of_lt h]

theorem blsmsk_val {n : Nat} (a : BitVec n) (h0 : a ≠ 0#n) :
    Isa.setSlice (Isa.Zero (n : Int)) 0 ((a.ctz.toNat : Int) + 1) (Isa.All_Ones ((a.ctz.toNat : Int) + 1)) =
      ⟨n, (a - 1#n) ^^^ a⟩ := by
  have hk := ctz_lt a h0
  have ht := BitVec.getLsbD_true_ctz_of_ne_zero h0
  rw [zero_mk, Isa.setSlice_mk]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Isa.All_Ones, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, BitVec.getLsbD_xor,
    getLsbD_sub_one_ctz a i hi, hi, show ((a.ctz.toNat : Int) + 1).toNat = a.ctz.toNat + 1 by omega,
    Int.toNat_zero]
  rcases Nat.lt_trichotomy i a.ctz.toNat with h | h | h
  · simp [BitVec.getLsbD_false_of_lt_ctz h, h, Nat.not_le_of_lt h, show i < a.ctz.toNat + 1 by omega, hi,
      show ¬ a.ctz.toNat < i by omega]
  · subst h; simp [ht, hi]
  · have : ¬ i < a.ctz.toNat + 1 := by omega
    simp [h, this]

theorem blsr_val {n : Nat} (a : BitVec n) (h0 : a ≠ 0#n) :
    Isa.setSlice (⟨n, a⟩ : Bits) ((a.ctz.toNat : Nat) : Int) 1 (Isa.bv 1 0) = ⟨n, (a - 1#n) &&& a⟩ := by
  have hk := ctz_lt a h0
  have ht := BitVec.getLsbD_true_ctz_of_ne_zero h0
  rw [Isa.setSlice_mk]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Isa.bv, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, getLsbD_sub_one_ctz a i hi, hi,
    Int.toNat_natCast, Int.toNat_one]
  rcases Nat.lt_trichotomy i a.ctz.toNat with h | h | h
  · simp [BitVec.getLsbD_false_of_lt_ctz h, h, Nat.not_le_of_lt h]
  · subst h; simp [ht, show 0 < n by omega]
  · have : ¬ i - a.ctz.toNat < 1 := by omega
    simp [h, this, Nat.le_of_lt h]

/-! ## The operations -/

/-- Kraken's constructor for each operation on the lowest set bit (`Bls`, `Encode.lean`). -/
def Bls.op : Bls → {w : Width} → Reg w → RegOrMem w → Operation w
  | .blsi => .blsi
  | .blsmsk => .blsmsk
  | .blsr => .blsr

/-- What each operation computes from `a`, as Kraken writes it. -/
def Bls.bv {n : Nat} : Bls → BitVec n → BitVec n
  | .blsi, a => (-a) &&& a
  | .blsmsk, a => (a - 1) ^^^ a
  | .blsr, a => (a - 1) &&& a

/-- The carry flag each operation sets from `a`. -/
def Bls.cf {n : Nat} : Bls → BitVec n → Bool
  | .blsi, a => a != 0
  | .blsmsk, a => a == 0
  | .blsr, a => a == 0

/-- The zero flag each operation sets from `a` (`blsmsk` always clears it). -/
def Bls.zf {n : Nat} : Bls → BitVec n → Bool
  | .blsi, a => (-a) &&& a == 0
  | .blsmsk, _ => false
  | .blsr, a => (a - 1) &&& a == 0

/-- The status flags after operation `op` on `a`, given the chosen values `f` of AF and PF. -/
def Bls.fl {n : Nat} (op : Bls) (f : StatusFlags) (a : BitVec n) : StatusFlags :=
  { f with cf := op.cf a, zf := op.zf a, sf := (op.bv a).msb, of := false }

/-- The spec's computation of each operation (`Instr_BLSI`, `Instr_BLSMSK`, `Instr_BLSR`). -/
def Bls.instr : Bls → Int → Bits → M Bits
  | .blsi => Instr_BLSI
  | .blsmsk => Instr_BLSMSK
  | .blsr => Instr_BLSR

theorem is_zero_mk {n : Nat} (x : BitVec n) : Isa.Is_Zero (⟨n, x⟩ : Bits) = (x == 0#n) := rfl

theorem all_ones_mk (n : Nat) : Isa.All_Ones (n : Int) = ⟨n, -1#n⟩ := by
  simp [Isa.All_Ones, BitVec.neg_one_eq_allOnes]

theorem isa_bit (b : Bool) : Isa.Bit b = ⟨1, BitVec.ofBool b⟩ := by cases b <;> rfl

theorem slice_msb {n : Nat} (hn : 0 < n) (x : BitVec n) :
    Sliceable.slice (⟨n, x⟩ : Bits) ((n : Int) - 1) 1 = ⟨1, BitVec.ofBool x.msb⟩ := by
  rw [show ((n : Int) - 1) = ((n - 1 : Nat) : Int) by omega, slice_bit, BitVec.msb_eq_getLsbD_last]

/-- The spec's operation `op` on `a`: Kraken's value, CF and ZF as Kraken sets them, SF the result's
top bit, OF clear, and AF and PF `UNSPECIFIED`. -/
theorem Bls.instr_run (op : Bls) (n : Nat) (hn : 0 < n) (a : BitVec n) (σ : St) :
    (op.instr n ⟨n, a⟩).run σ =
      .choose 1 fun af => .choose 1 fun p =>
        .ok (⟨n, op.bv a⟩, { σ with
          rflags := setStatus σ.rflags (op.cf a) (p.getLsbD 0) (af.getLsbD 0) (op.zf a) (op.bv a).msb false }) := by
  by_cases h0 : a = 0#n
  · subst h0
    cases op <;>
    simp [-Isa.setSlice_mk, Bls.instr, Instr_BLSI, Instr_BLSMSK, Instr_BLSR, zero_mk, all_ones_mk, slice_msb hn,
      is_zero_mk, isa_bit, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF,
      RFLAGS_Type.set_PF, RFLAGS_Type.set_CF, Isa.unspec, Bls.bv, Bls.cf, Bls.zf] <;>
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl] <;>
    simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind] <;>
    simp only [setStatus, setFlag_comm 11 0 (by decide) (by decide) (by decide),
      setFlag_comm 7 0 (by decide) (by decide) (by decide), setFlag_comm 6 0 (by decide) (by decide) (by decide),
      setFlag_comm 4 0 (by decide) (by decide) (by decide), setFlag_comm 2 0 (by decide) (by decide) (by decide)] <;>
    simp
  · have hb : (a != 0#n) = true := bne_iff_ne.mpr h0
    have hb' : (a == 0#n) = false := beq_eq_false_iff_ne.mpr h0
    cases op <;>
    simp [-Isa.setSlice_mk, Bls.instr, Instr_BLSI, Instr_BLSMSK, Instr_BLSR, Count_Trailing_Zero_Bits_eq a hn, h0,
      blsi_val a h0, blsmsk_val a h0, blsr_val a h0, slice_msb hn, is_zero_mk, isa_bit,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, Isa.unspec, Bls.bv, Bls.cf, Bls.zf] <;>
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl] <;>
    simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind] <;>
    simp only [setStatus, setFlag_comm 11 0 (by decide) (by decide) (by decide),
      setFlag_comm 7 0 (by decide) (by decide) (by decide), setFlag_comm 6 0 (by decide) (by decide) (by decide),
      setFlag_comm 4 0 (by decide) (by decide) (by decide), setFlag_comm 2 0 (by decide) (by decide) (by decide)] <;>
    simp [hb, hb']

/-! ## Kraken's side -/

/-- Kraken's state after operation `op` on `a` into `d`, with `f` the chosen values of AF and PF. -/
def blsK (op : Bls) (w : Width) (d : Reg64) (a : BitVec w.bits) (s : MachineData) (pc : Int64) (f : StatusFlags) :
    MachineState :=
  ⟨{ s.setReg (.low d w) (op.bv a) with status := op.fl f a }, pc⟩

theorem interp_bls_rr [Labels] (op : Bls) (w : Width) (d r : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (op.op (.low d w) (.reg (.low r w)))) st p).All post ↔
      ∀ f, post (blsK op w d (st.regs.get (.low r w)) st p.upper f) := by
  cases op <;>
    simp only [Bls.op, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All] <;>
    exact Iff.rfl

theorem interp_bls_rm [Labels] (op : Bls) (aw w : Width) (d : Reg64) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (op.op (.low d w) (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      ∀ f, post (blsK op w d (BitVec.ofInt w.bits i) st p.upper f) := by
  cases op <;>
  · simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load, Bls.op,
      Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
    | none => simp [Kraken.Effects.All]
    | some i =>
      simp only [Option.some.injEq, exists_eq_left']
      exact Iff.rfl

/-! ## The spec's tail -/

/-- What `op` does once its source is read: the spec's form from `Next_IP` on, and the step's end. -/
def blsTail (op : Bls) (w : Width) (d : Reg64) (nip : BitVec 64) (a : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← op.instr (w.bits : Int) a
  Write_GPR (idx d) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's state after operation `op` on `a` into `d`, ending at `nip`. -/
def blsS (op : Bls) (w : Width) (d : Reg64) (a : BitVec w.bits) (σ : St) (nip : BitVec 64) (f : StatusFlags) : St :=
  { regPost w d (op.bv a) σ nip with rflags := setFlags σ.rflags (op.fl f a) }

/-- The spec's two `UNSPECIFIED` flags, AF and PF, range over `StatusFlags` (`picks4`). -/
theorem picks2 {α} (r : StatusFlags → α) (c0 z0 s0 : Bool)
    (hr : ∀ f : StatusFlags, r f = r ⟨c0, f.pf, f.af, z0, s0, false⟩) :
    (Outcome.choose 1 fun af => .choose 1 fun p =>
      .ok (r ⟨c0, p.getLsbD 0, af.getLsbD 0, z0, s0, false⟩)).PicksAll r := by
  intro P
  refine ⟨fun h f => ?_, fun h af p => h _⟩
  have := h (BitVec.ofBool f.af) (BitVec.ofBool f.pf)
  simp only [Outcome.All, BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at this
  rw [hr]; exact this

theorem blsTail_run (op : Bls) (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a : BitVec w.bits) :
    ((blsTail op w d nip ⟨w.bits, a⟩).run (resetStep σ)).PicksAll (fun f => ((), blsS op w d a σ nip f)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw v
  refine PicksAll.congr ?_ (picks2 _ (op.cf a) (op.zf a) (op.bv a).msb (fun f => rfl))
  simp only [blsTail, run_bind, Outcome.bind, run_Next_IP_write, op.instr_run w.bits hw.pos, Outcome.bind_choose]
  simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
    run_Next_IP, run_RIP_write]
  rfl

theorem bls_rel (op : Bls) (w : Width) (hw : Wide w) (d : Reg64) (a : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (f : StatusFlags) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (blsS op w d a σ pc.toBitVec f) ∧ (blsS op w d a σ pc.toBitVec f).fixed = σ.fixed ∧
      Rel (blsK op w d a s pc f) (blsS op w d a σ pc.toBitVec f) := by
  have hac : (setFlags σ.rflags (op.fl f a)).getLsbD 18 = σ.rflags.getLsbD 18 := by
    simp only [setFlags, setStatus_ac]
  have hfl : flagsOf (setFlags σ.rflags (op.fl f a)) = op.fl f a := by
    simp only [setFlags, flagsOf_setStatus]
  have hdf : (setFlags σ.rflags (op.fl f a)).getLsbD 10 = σ.rflags.getLsbD 10 := by
    simp only [setFlags, setStatus_df]
  have h2 := regPost_rel w hw d (op.bv a) s σ pc pc' hinv hrel
  exact ⟨h2.1.congr rfl hac, rfl, { h2.2 with flags := hfl, df := hdf.trans hrel.df }⟩

/-! ## The spec's forms -/

/-- The checks of the BMI1 forms, for a decode with `VEX.L` clear, `VEX.W` set at 64 bits and clear at 32,
on a processor with BMI1 (`bmi2_conds`). -/
theorem bmi1_conds (w : Width) (hw : w = .W32 ∨ w = .W64) (σ : St) (h : Inv σ) (hb : σ.cpuidBmi1 = true)
    (c : Instruction_Context) (hLL : c.vex_LL = Isa.bv 2 0) (hW : c.rex_w = Isa.bv 1 (w == .W64).toNat) :
    (cond_ModeRealOrVirtual c).run σ = .ok (false, σ) ∧ («cond_CPUID(BMI1)» c).run σ = .ok (false, σ) ∧
      (cond_VEX_L_1 c).run σ = .ok (false, σ) ∧ (bmi2WCheck w c).run σ = .ok (false, σ) := by
  refine ⟨cond_ModeRealOrVirtual_run σ h c, by simp [«cond_CPUID(BMI1)», CPUID_BMI1, hb], ?_, ?_⟩
  · simp only [cond_VEX_L_1]; rw [hLL]; rfl
  · rcases hw with rfl | rfl <;> simp only [bmi2WCheck, cond_VEX_W_0, cond_VEX_W_1] <;> rw [hW] <;> rfl

/-- The spec's opcode check of the BMI1 forms: `VEX.pp` and `VEX.L` are 0. -/
theorem bls_check (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 0) (hLL : c.vex_LL = Isa.bv 2 0) :
    (Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x0)) (IsaEq.eq c.vex_LL (Isa.bv 2 0x0)))) = false := by
  rw [hpp, hLL]; decide

/-- The body of the register forms of operation `op` at width `w`. -/
def blsRR (op : Bls) (w : Width) (d : Decode) : M Unit := do
  let src := (← Read_GPR ((d.context.rex_b4 ++ d.context.rex_b3) ++ d.rm) (w.bits : Int))
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x0)) (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← «cond_CPUID(BMI1)» d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  Next_IP_write d.ip
  let result := (← op.instr (w.bits : Int) src)
  Write_GPR (d.context.evex_v4 ++ d.context.vvvv) result

theorem blsForm_rr (op : Bls) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (blsForm op (w == .W64) false) d = blsRR op w d := by
  rcases hw with rfl | rfl <;> cases op <;> rfl

/-- The spec's operation `op` from a register, for a decode whose fields name the source `s` and the
destination `d`. -/
theorem BLS_RR_run (op : Bls) (w : Width) (hw : w = .W32 ∨ w = .W64) (d s : Reg64) (σ : St) (h : Inv σ)
    (hb : σ.cpuidBmi1 = true) (dc : Decode)
    (hsrc : (dc.context.rex_b4 ++ dc.context.rex_b3) ++ dc.rm = idx s)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx d) (hpp : dc.context.vex_pp = Isa.bv 2 0)
    (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((blsForm op (w == .W64) false).run dc)).run σ =
      (blsTail op w d nip ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hm, hbm, hl1, hwc⟩ := bmi1_conds w hw (resetStep σ) (Inv_resetStep σ h) hb dc.context hLL hW
  have hck := bls_check dc.context hpp hLL
  rw [blsForm_rr op w hw]
  simp only [step, blsRR, hsrc, hv, hip, hck, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_GPR_run (resetStep σ) hlma hcs, Outcome.bind, slice_low, cond_LockPrefix_run, hlock, hm, hbm, hl1,
    hwc, Bool.false_eq_true, ite_false, blsTail, run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]
  rfl

/-- The opcode extension (`/digit`) of each operation. -/
def Bls.digit : Bls → Nat | .blsi => 3 | .blsmsk => 2 | .blsr => 1

theorem blsForm_digit (op : Bls) (q m : Bool) : (blsForm op q m).digits = [.digit op.digit] := by
  cases op <;> cases q <;> cases m <;> rfl

theorem blsForm_modrm (op : Bls) (q m : Bool) : (blsForm op q m).encoding.modrm = some (some op.digit) := by
  cases op <;> cases q <;> cases m <;> rfl

theorem blsForm_vexOk (op : Bls) (q m : Bool) : (blsForm op q m).encoding.vexOk = true := by
  cases op <;> cases q <;> cases m <;> rfl

theorem blsForm_vex (op : Bls) (q m : Bool) :
    vexFieldsOf (blsForm op q m) = fun v => { mmmmm := 2, L := 0, pp := 0, vvvv := v } := by
  funext v; cases op <;> cases q <;> cases m <;> rfl

theorem rows_bls_op (op : Bls) (a w : Width) (d : Reg w) (src : RegOrMem w) (val : Val) :
    rows (.regular a w (op.op d src)) val =
      if a == .W64 then blsRows op w d src else if a == .W32 then rows32 src.mem? (blsRows op w d src)
      else [] := by
  cases op <;> cases a <;> rfl

/-- What `encode` gives for operation `op` from a register: `VEX.LZ.0F38.W0/W1 F3 /digit`, laid out as
`decodeForm_run_vex` needs. -/
theorem encode_bls_rr (op : Bls) (w : Width) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (op.op (.low d w) (.reg (.low s w)))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = blsForm op (w == .W64) false ∧ e.bytes.length = e.ipOffset ∧
      VexLayout e ∧ e.vexF = { mmmmm := 2, L := 0, pp := 0, vvvv := d.num } ∧
      e.fields.modrm = some (3, op.digit, s.num % 8) ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.rexW = (w == .W64) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_bls_op] at hr
  simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true] at hr
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [blsRows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;> cases op <;>
    simp (config := {decide := true}) only [blsRows, ite_true, List.mem_singleton, Place.ofReg, Place.ofRm, regNum,
      isMem, hb32, hb64] at hr <;>
    subst hr <;>
    have hl := vexRow_layout _ _ _ _ _ e hm (blsForm_vexOk _ _ _) (Reg64.num_lt d)
      (by simp [Place.ok, Reg64.num_lt]) rfl (by rw [blsForm_modrm, blsForm_digit]; simp [Place.shape, Covers])
      (fun _ => rfl) <;>
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM, blsForm] at hm <;>
    subst hm <;>
    refine ⟨rfl, ?_, hl, rfl, rfl, rfl, rfl⟩ <;>
    simp [Fields.vexBytes]

/-- `CPUID.BMI1` holds wherever a BMI1 operation may run. -/
theorem bls_feature (op : Bls) {a : Width} (w : Width) (d : Reg w) (src : RegOrMem w) :
    ∀ F : Features, (Instr.regular a w (op.op d src)).features ≤ F → ∀ σ, Inv σ F → σ.cpuidBmi1 = true :=
  fun _ hF _ h => h.bmi1 (hF.2.2.2.2.1 (by cases op <;> rfl))

theorem runsAs_vex (i : Instr)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      VexLayout e) : ∀ [Labels], RunsAs Sdm.runAtV i :=
  fun p choice e he σ hσ hp hrip => Sdm.run_eq_vex e p σ hσ hp hrip (hl p choice e he)

/-- Kraken's operation `op` into `d` of `s` matches Intel's spec at 32 and 64 bits, any registers. -/
theorem bls_rr_matches (op : Bls) (w : Width) (d s : Reg64) :
    MatchesSDM (.regular .W64 w (op.op (.low d w) (.reg (.low s w)))) := by
  refine matches_of_stepAllWithG Sdm.runAtV StatusFlags _ _ (bls_feature op w _ _)
    (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hb => ⟨?_⟩)
    (runsAs_vex _ fun p choice e he => (encode_bls_rr op w d s choice _ e he).2.2.2.1)
  obtain ⟨hw, hf, hlen, -, hvf, hrm, hB, hW⟩ := encode_bls_rr op w d s choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, ← hrel.gpr]
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      (blsTail op w d p.upper.toBitVec ⟨w.bits, s₀.regs.get (.low s w)⟩).run (resetStep σ) := by
    simp only [Sdm.runAtV, hf]
    rw [BLS_RR_run op w hw d s σ hinv hb _
      (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hB, Option.getD_some]; rfl)
      (by simp only [Enc.decodeV, ctxV, ctx0, hvf]; exact idx_vvvv d)
      (by simp only [Enc.decodeV, ctxV, hvf]) (by simp only [Enc.decodeV, ctxV, hvf]) rfl
      (by simp only [Enc.decodeV, ctxV, hW]) p.upper.toBitVec (by rw [← hu]; rfl), hx]
  refine ⟨fun f => blsS op w d (s₀.regs.get (.low s w)) σ p.upper.toBitVec f,
    fun f => blsK op w d (s₀.regs.get (.low s w)) s₀ p.upper f, ?_, fun f => ?_, interp_bls_rr op w d s s₀ p⟩
  · rw [hrun]; exact blsTail_run op w hw' d σ hinv _ _
  · exact bls_rel op w hw' d _ s₀ σ p.upper _ f hinv hrel

/-! ### From memory -/

/-- The body of the memory forms of operation `op` at width `w`. -/
def blsRM (op : Bls) (w : Width) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x0)) (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← «cond_CPUID(BMI1)» d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  let src := (← Logical_Mem_Read segment effective_address (w.bits : Int))
  Next_IP_write next_ip0
  let result := (← op.instr (w.bits : Int) src)
  Write_GPR (d.context.evex_v4 ++ d.context.vvvv) result

theorem blsForm_rm (op : Bls) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (blsForm op (w == .W64) true) d = blsRM op w d := by
  rcases hw with rfl | rfl <;> cases op <;> rfl

/-- An encoding of operation `op` has `VEX.W` set exactly at 64 bits (`q`). -/
theorem bls_rexW (op : Bls) (e : Enc) (q m : Bool) (hf : e.form = blsForm op q m) (hl : VexLayoutA e) :
    e.fields.rexW = q := by
  obtain ⟨_, hfits, -⟩ := hl
  obtain ⟨vf, hvf, -, hWv, -⟩ := hfits.vform
  rw [hf] at hvf
  cases op <;> cases q <;> cases m <;> simp [blsForm, form_encoding] at hvf <;> exact hWv _ (by rw [← hvf])

/-- The rows of operation `op` from memory at address size `a`: those at 64 bits, with a `67` at 32 bits. -/
theorem bls_m_rowsA (op : Bls) {a : Width} (haw : AddrW a) (w : Width) (d : Reg w) (m : AddrExpr) (val : Val)
    (q : Row) (hq : q ∈ rows (.regular a w (op.op d (.mem m))) val) :
    q ∈ (blsRows op w d (.mem m)).map (·.withAsz (a == .W32)) := by
  rw [rows_bls_op] at hq
  rcases haw with rfl | rfl
  · simp only [show (Width.W32 == Width.W64) = false from rfl, show (Width.W32 == Width.W32) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true] at hq
    unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true] at hq
    have h : (blsRows op w d (.mem m)).map (·.withAsz false) = blsRows op w d (.mem m) := by
      unfold blsRows; split <;> rfl
    show q ∈ (blsRows op w d (.mem m)).map (·.withAsz false)
    rw [h]; exact hq

/-- `encode_vex_mem_row_vvvvA` for a form with a `/digit` and no `ModRM.reg` operand. -/
theorem encode_vex_mem_row_digitA (val : Val) (wide : Bool) (f : FormName) (k : Nat) (vvvv : Nat)
    (hvv : vvvv < 16) (m : AddrExpr) (hdig : f.digits = [.digit k]) (hok : f.encoding.vexOk = true)
    (hmod : f.encoding.modrm = some (some k)) (hmem : f.encoding.memory = true) (a : Bool) (e : Enc)
    (he : ((vexRow f vvvv [.rmMem m]).withAsz a).encode val wide = some e) :
    e.form = f ∧ VexLayoutA e ∧ e.fields.asz = a ∧ e.vexF = vexFieldsOf f vvvv ∧
    ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, k, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨hl, ha⟩ := vexRow_layoutA _ _ _ _ _ a e he hok hvv (by simp [Place.ok]) rfl
    (by simp [hdig, hmod, Place.shape, Covers]) (fun _ => by simp [Place.kind, hmem])
  simp only [Row.encode, Row.withAsz, vexRow, hdig, List.cons_append, List.nil_append] at he
  cases hm : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hm] at he
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    have ht := (memFields_tail val wide m md rm b x tail hm).1
    simp only [List.foldlM, Place.apply, hm, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?] at he
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at he
    cases he
    refine ⟨rfl, hl, ha, rfl, md, rm, b, x, tail, rfl, rfl, rfl, rfl, _, rfl, by simp, ?_⟩
    unfold Fields.vexBytes Fields.aszBytes
    split <;> split <;> simp <;> omega

theorem encode_bls_rmA (op : Bls) {a : Width} (haw : AddrW a) (w : Width) (d : Reg64) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular a w (op.op (.low d w) (.mem m))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = blsForm op (w == .W64) true ∧ VexLayoutA e ∧ e.fields.asz = (a == .W32) ∧
      e.vexF = { mmmmm := 2, L := 0, pp := 0, vvvv := d.num } ∧ e.fields.rexW = (w == .W64) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, op.digit, rm) ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := bls_m_rowsA op haw w _ m val r hr
  generalize (a == .W32) = a' at hr ⊢
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [blsRows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;>
    simp (config := {decide := true}) only [blsRows, ite_true, List.map_cons, List.map_nil, List.mem_singleton,
      Place.ofReg, Place.ofRm, regNum, isMem, hb32, hb64] at hr <;>
    subst hr <;>
    obtain ⟨hf, hl, ha, hv, rest⟩ := encode_vex_mem_row_digitA val wide _ op.digit d.num
      (Reg64.num_lt d) m (blsForm_digit _ _ _) (blsForm_vexOk _ _ _) (blsForm_modrm _ _ _)
      (by cases op <;> rfl) a' e hm <;>
    exact ⟨hf, hl, ha, by rw [hv, blsForm_vex], bls_rexW op e _ _ hf hl, wide, rest⟩

/-- The spec's operation `op` from memory, up to the memory read, for a decode whose fields name the
destination `d` and whose effective address is `addr`. -/
theorem BLS_RM_step (op : Bls) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg64) (σ : St) (h : Inv σ)
    (hb : σ.cpuidBmi1 = true) (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm)
    {a : Width} (has : dc.address_size = a.bits)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx d) (hpp : dc.context.vex_pp = Isa.bv 2 0)
    (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((blsForm op (w == .W64) true).run dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (blsTail op w d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hm, hbm, hl1, hwc⟩ := bmi1_conds w hw (resetStep σ) (Inv_resetStep σ h) hb dc.context hLL hW
  have hck := bls_check dc.context hpp hLL
  rw [blsForm_rm op w hw]
  simp only [step, blsRM, hmod, hrm, has, hip, hv, hck, run_bind, run_Branch_Taken_write, run_modify,
    Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, hm, hbm, hl1, hwc, Bool.false_eq_true, ite_false, blsTail,
    run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]

/-- Kraken's operation `op` into `d` of memory matches Intel's spec at 32 and 64 bits, for every memory
operand in scope, at either address size. -/
theorem bls_rm_matchesA (op : Bls) {a : Width} (haw : AddrW a) (w : Width) (d : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular a w (op.op (.low d w) (.mem m))) := by
  refine matches_of_memAllWithG Sdm.runAtVA StatusFlags _ _ (bls_feature op w _ _)
    (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hb => ⟨?_⟩)
    (runsAs_vexA _ fun p choice e he => (encode_bls_rmA op haw w d m choice _ e he).2.2.1)
  obtain ⟨hw, hf, -, hasz, hvf, hW, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_bls_rmA op haw w d m choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a
    haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := BLS_RM_step op w hw d σ hinv hb (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvf]; exact idx_vvvv d)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf]) (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf]) rfl
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hW]) _ _ _ rfl hEA
  refine ⟨resetStep σ, w, seg, memAddrA a s₀.regs.get64 p.upper.toBitVec m dp, .Memory_Read,
    blsTail op w d p.upper.toBitVec,
    fun v f => blsS op w d (BitVec.ofInt w.bits v) σ p.upper.toBitVec f,
    fun v f => blsK op w d (BitVec.ofInt w.bits v) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtVA, hf]; exact hstep, interp_bls_rm op a w d m s₀ p dp hdp,
    fun v _ => ⟨blsTail_run op w hw' d σ hinv _ _, fun f => ?_⟩⟩
  exact bls_rel op w hw' d _ s₀ σ p.upper _ f hinv hrel

/-! ## Every encodable operation -/

theorem bls_placeable (op : Bls) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg w) (src : RegOrMem w) :
    Placeable (.regular .W64 w (op.op d src)) :=
  placeable_of_one_row _ (vexRow (blsForm op (w == .W64) (isMem src)) (regNum d).1 [.ofRm src])
    fun val => by rw [rows_bls_op]; rcases hw with rfl | rfl <;> rfl

/-- Every `blsi`, `blsmsk` and `blsr` at 32 or 64 bits, from a register or an in-scope memory operand, has
`MatchesSDM` and `Placeable`. -/
theorem bls_proved (op : Bls) (w : Width) (d : Reg w) (src : RegOrMem w) (h : (w == .W32 || w == .W64) = true) :
    MatchesSDM (.regular .W64 w (op.op d src)) ∧ Placeable (.regular .W64 w (op.op d src)) := by
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  refine ⟨?_, bls_placeable op w hw d src⟩
  cases d with
  | low d _ =>
    rcases src with s | m
    · cases s with
      | low s _ => exact bls_rr_matches op w d s
      | _ => exact absurd hw' id
    · exact bls_rm_matchesA op (.inr rfl) w d m
  | _ => exact absurd hw' id

/-- Every `blsi`, `blsmsk` and `blsr` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a
memory operand in scope there (`memInScope32`), at 32 or 64 bits, it has the row at 64 bits with a `67`
before the VEX prefix, and otherwise none. -/
theorem bls32_proved (op : Bls) (w : Width) (d : Reg w) (src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (op.op d src)) ∧ Placeable (.regular .W32 w (op.op d src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (op.op d src)) val = rows32 src.mem? (blsRows op w d src) :=
    fun val => by rw [rows_bls_op]; rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with s | m
    · cases h
    · by_cases hw : w = .W32 ∨ w = .W64
      · have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
        cases d with
        | low d _ =>
          refine ⟨bls_rm_matchesA op (.inl rfl) w d m, ?_⟩
          rcases hw with rfl | rfl <;>
            exact placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
        | _ => exact absurd hw' id
      · exact matches_of_no_rows _ fun val => by
          rw [hrows]; unfold rows32; rw [h]
          cases w <;> first | exact absurd (.inl rfl) hw | exact absurd (.inr rfl) hw | rfl

end KrakenSDM.Spec
