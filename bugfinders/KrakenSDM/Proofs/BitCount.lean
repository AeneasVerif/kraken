module

public import KrakenSDM.Proofs.Adx
public import KrakenSDM.Proofs.Cmov
import all Kraken.Mem

open Kraken.X64

/-!
# `tzcnt`, `lzcnt`, `popcnt`, `bsr`, `bsf`

Soundness and completeness of Kraken's bit counts (`F3 0F BC /r`, `F3 0F BD /r`, `F3 0F B8 /r`,
`0F BD /r`, `0F BC /r`) at 16, 32 and 64 bits, from every register and every memory operand in scope, at
either address size.

- The spec's counts (`Count_Trailing_Zero_Bits`, `Count_Leading_Zero_Bits`, `Count_Set_Bits`) are
  Lean's `BitVec.ctz`, `clz` and `cpop` (`Count_Trailing_Zero_Bits_eq`, ...).
- `tzcnt` and `lzcnt` leave OF, SF, AF and PF undefined on both sides, `bsr` and `bsf` also CF; `popcnt`
  clears them. Kraken chooses a whole `StatusFlags` and keeps the defined ones, so the undefined
  values range over `StatusFlags` on both sides (`DetStepAll`).
- `bsr` and `bsf` with a zero source write no register on either side (not even the upper half at 32
  bits).
- The spec's `tzcnt` and `lzcnt` forms raise #UD without `CPUID.BMI1`/`CPUID.LZCNT`, which `Inv`
  provides when the instruction's features are assumed (`Cnt.feat`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The counts -/

/-- `clzAuxRec x n` is the number of leading zeros from bit `n` down, plus the bits above it. -/
theorem clzAuxRec_toNat {w : Nat} (x : BitVec w) (n : Nat) (hn : n < w) :
    (BitVec.clzAuxRec x n).toNat =
      (w - 1 - n) + ((List.range (n + 1)).reverse.takeWhile (fun i => !x.getLsbD i)).length := by
  have hlt : ∀ k, k ≤ w → k < 2 ^ w := fun k hk => Nat.lt_of_le_of_lt hk (Nat.lt_two_pow_self)
  induction n with
  | zero =>
    simp only [BitVec.clzAuxRec]
    by_cases h : x.getLsbD 0
    · simp [h, Nat.mod_eq_of_lt (hlt (w - 1) (by omega))]
    · simp [h, Nat.mod_eq_of_lt (hlt w (Nat.le_refl _))]; omega
  | succ n ih =>
    rw [BitVec.clzAuxRec, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.takeWhile_cons]
    by_cases h : x.getLsbD (n + 1)
    · simp [h, Nat.mod_eq_of_lt (hlt (w - 1 - (n + 1)) (by omega))]
    · simp only [h, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.length_cons]
      rw [ih (by omega)]; omega

theorem clz_toNat {w : Nat} (x : BitVec w) (hw : 0 < w) :
    x.clz.toNat = ((List.range w).reverse.takeWhile (fun i => !x.getLsbD i)).length := by
  rw [BitVec.clz_eq_clzAuxRec, clzAuxRec_toNat x (w - 1) (by omega), show w - 1 + 1 = w by omega]
  omega

/-- The spec's leading-zero count is `BitVec.clz`. -/
theorem Count_Leading_Zero_Bits_eq {w : Nat} (x : BitVec w) (hw : 0 < w) :
    Isa.Count_Leading_Zero_Bits ⟨w, x⟩ = (x.clz.toNat : Int) := by
  rw [clz_toNat x hw]; rfl

theorem takeWhile_congr' {α} {p q : α → Bool} : ∀ (l : List α), (∀ a ∈ l, p a = q a) →
    l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons, List.takeWhile_cons, h a (by simp),
      takeWhile_congr' l (fun b hb => h b (by simp [hb]))]

theorem ctz_toNat {w : Nat} (x : BitVec w) (hw : 0 < w) :
    x.ctz.toNat = ((List.range w).takeWhile (fun i => !x.getLsbD i)).length := by
  rw [BitVec.ctz_eq_reverse_clz, clz_toNat _ hw]
  have hm : (List.range w).reverse = (List.range w).map (fun i => w - 1 - i) := by
    apply List.ext_getElem <;> simp
  rw [hm, List.takeWhile_map, List.length_map]
  congr 1
  apply takeWhile_congr'
  intro i hi
  simp only [List.mem_range] at hi
  simp only [Function.comp, BitVec.getLsbD_reverse, BitVec.getMsbD]
  simp [show w - 1 - i < w by omega, show w - 1 - (w - 1 - i) = i by omega]

/-- The spec's trailing-zero count is `BitVec.ctz`. -/
theorem Count_Trailing_Zero_Bits_eq {w : Nat} (x : BitVec w) (hw : 0 < w) :
    Isa.Count_Trailing_Zero_Bits ⟨w, x⟩ = (x.ctz.toNat : Int) := by
  rw [ctz_toNat x hw]; rfl

theorem cpopNatRec_countP {w : Nat} (x : BitVec w) (n acc : Nat) :
    x.cpopNatRec n acc = acc + (List.range n).countP (x.getLsbD ·) := by
  induction n generalizing acc with
  | zero => simp [BitVec.cpopNatRec]
  | succ n ih =>
    rw [BitVec.cpopNatRec, ih, List.range_succ, List.countP_append]
    cases h : x.getLsbD n <;> simp [h] <;> omega

theorem countP_lt {w : Nat} (x : BitVec w) : (List.range w).countP (x.getLsbD ·) < 2 ^ w :=
  Nat.lt_of_le_of_lt (Nat.le_trans (List.countP_le_length) (by simp)) Nat.lt_two_pow_self

/-- The spec's population count is `BitVec.cpop`. -/
theorem Count_Set_Bits_eq {w : Nat} (x : BitVec w) :
    Isa.Count_Set_Bits ⟨w, x⟩ = (x.cpop.toNat : Int) := by
  simp only [Isa.Count_Set_Bits, BitVec.cpop, cpopNatRec_countP, Nat.zero_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (countP_lt x)]

theorem cpop_eq_zero_iff {w : Nat} (x : BitVec w) : (x.cpop == 0) = (x == 0) := by
  have h1 : x.cpop.toNat = (List.range w).countP (x.getLsbD ·) := by
    simp only [BitVec.cpop, cpopNatRec_countP, Nat.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (countP_lt x)]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have h0 : (List.range w).countP (x.getLsbD ·) = 0 := by rw [← h1, h]; rfl
    rw [List.countP_eq_zero] at h0
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using h0 i (List.mem_range.mpr hi)
  · intro h; subst h; exact BitVec.cpop_zero

theorem cpop_eq_zero_iff' {w : Nat} (x : BitVec w) : (x.cpop == 0#w) = (x == 0#w) := cpop_eq_zero_iff x

theorem ofInt_natCast_sub_toNat (n : Nat) (c : BitVec n) (x : Nat) :
    BitVec.ofInt n ((x : Int) - (c.toNat : Int)) = BitVec.ofNat n x - c := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]

theorem ofInt_natCast_toNat {w : Nat} (x : BitVec w) : BitVec.ofInt w (x.toNat : Int) = x := by
  simp

/-- `Isa.Bits_Align_Down`, the spec's `Std::Bits::Align_Down`, on an example: the offset `-9`
aligned to 4 is `-12`. -/
example : Isa.Bits_Align_Down ⟨64, BitVec.ofInt 64 (-9)⟩ 4 = ⟨64, BitVec.ofInt 64 (-12)⟩ := by decide

/-! ## Kraken's side -/

/-- The five bit counts. -/
inductive Cnt
  | tz
  | lz
  | pop
  | bsr
  | bsf
  deriving DecidableEq

/-- Kraken's constructor for each count. -/
def Cnt.op : Cnt → {w : Width} → Reg w → RegOrMem w → Operation w
  | .tz => .tzcnt
  | .lz => .lzcnt
  | .pop => .popcnt
  | .bsr => .bsr
  | .bsf => .bsf

@[op_legacy] theorem Cnt.op_vex (c : Cnt) {w : Width} (d : Reg w) (s : RegOrMem w) : (c.op d s).vex = false := by
  cases c <;> rfl

/-- The encoder's forms for each count. -/
def Cnt.ops : Cnt → CntOp
  | .tz => .tzcnt
  | .lz => .lzcnt
  | .pop => .popcnt
  | .bsr => .bsr
  | .bsf => .bsf

/-- The value written to the destination, if any (`bsr` or `bsf` of zero writes nothing). -/
def Cnt.res {n : Nat} : Cnt → BitVec n → Option (BitVec n)
  | .tz, a => some a.ctz
  | .lz, a => some a.clz
  | .pop, a => some a.cpop
  | .bsr, a => if a == 0 then none else some (BitVec.ofNat n (n - 1) - a.clz)
  | .bsf, a => if a == 0 then none else some a.ctz

/-- The status flags after the count, given the chosen values `f` of the undefined ones. -/
def Cnt.fl {n : Nat} : Cnt → StatusFlags → BitVec n → StatusFlags
  | .tz, f, a => { f with cf := a == 0, zf := a.ctz == 0 }
  | .lz, f, a => { f with cf := a == 0, zf := a.clz == 0 }
  | .pop, _, a => { cf := false, pf := false, af := false, zf := a == 0, sf := false, of := false }
  | .bsr, f, a => { f with zf := a == 0 }
  | .bsf, f, a => { f with zf := a == 0 }

/-- Kraken's state after count `c` of `a` into `d`. -/
def cntK (c : Cnt) (w : Width) (d : Reg64) (a : BitVec w.bits) (s : MachineData) (pc : Int64) (f : StatusFlags) :
    MachineState :=
  ⟨{ (match c.res a with | some v => s.setReg (.low d w) v | none => s) with status := c.fl f a }, pc⟩

/-- Kraken's count of `a`, once read, into `d`. -/
theorem cnt_K [Labels] (c : Cnt) (w : Width) (d : Reg64) (a : BitVec w.bits) (s : MachineData) (pc : Int64)
    (post : MachineState → Prop) (k : (MachineData → Effects)) (hk : ∀ s', k s' = .done ⟨s', pc⟩) :
    (match c with
      | .tz => undefined (fun (status : StatusFlags) =>
          k { (s.setReg (.low d w) a.ctz) with status := { status with cf := a == 0, zf := a.ctz == 0 } })
      | .lz => undefined (fun (status : StatusFlags) =>
          k { (s.setReg (.low d w) a.clz) with status := { status with cf := a == 0, zf := a.clz == 0 } })
      | .pop => k { (s.setReg (.low d w) a.cpop) with
          status := { cf := false, pf := false, af := false, zf := a == 0, sf := false, of := false } }
      | .bsr => undefined (fun (status : StatusFlags) =>
          k { (if a == 0 then s else s.setReg (.low d w) (BitVec.ofNat w.bits (w.bits - 1) - a.clz)) with
            status := { status with zf := a == 0 } })
      | .bsf => undefined (fun (status : StatusFlags) =>
          k { (if a == 0 then s else s.setReg (.low d w) a.ctz) with
            status := { status with zf := a == 0 } })).All post ↔
    ∀ f, post (cntK c w d a s pc f) := by
  cases c <;> simp only [Kraken.Effects.All, hk, cntK, Cnt.res, Cnt.fl]
  · exact ⟨fun h _ => h, fun h => h ⟨false, false, false, false, false, false⟩⟩
  · cases a == 0 <;> rfl
  · cases a == 0 <;> rfl

theorem interp_cnt_rr [Labels] (c : Cnt) (w : Width) (d r : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (c.op (.low d w) (.reg (.low r w)))) st p).All post ↔
      ∀ f, post (cntK c w d (st.regs.get (.low r w)) st p.upper f) := by
  rw [← cnt_K c w d _ st p.upper post (fun s' => .done ⟨s', p.upper⟩) (fun _ => rfl)]
  cases c <;> rfl

theorem interp_cnt_rm [Labels] (c : Cnt) (aw w : Width) (d : Reg64) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (c.op (.low d w) (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      ∀ f, post (cntK c w d (BitVec.ofInt w.bits i) st p.upper f) := by
  have hK := fun (a : BitVec w.bits) =>
    cnt_K c w d a st p.upper post (fun s' => .done ⟨s', p.upper⟩) (fun _ => rfl)
  cases c <;>
  · simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq, Cnt.op, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
    | none => simp [Kraken.Effects.All]
    | some i =>
      simp only [Option.some.injEq, exists_eq_left']
      exact hK _

/-! ## The spec's side -/

theorem setFlag_comm (i j : Nat) (hi : i < 64) (hj : j < 64) (hij : i ≠ j) (a b : Bool) (r : BitVec 64) :
    setFlag i a (setFlag j b r) = setFlag j b (setFlag i a r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [setFlag_getLsbD _ _ _ _ hi, setFlag_getLsbD _ _ _ _ hj, setFlag_getLsbD _ _ _ _ hj, setFlag_getLsbD _ _ _ _ hi]
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all

/-- The spec's counts once the source is read, from `Next_IP` on. -/
def cntTail : Cnt → Width → Reg64 → BitVec 64 → Bits → M Unit
  | .tz, w, d, nip, a => do
    Next_IP_write ⟨64, nip⟩
    let r ← Instr_TZCNT (w.bits : Int) a
    Write_GPR (idx d) r
    unless (← Branch_Taken) do RIP_write (← Next_IP)
  | .lz, w, d, nip, a => do
    Next_IP_write ⟨64, nip⟩
    let r ← Instr_LZCNT (w.bits : Int) a
    Write_GPR (idx d) r
    unless (← Branch_Taken) do RIP_write (← Next_IP)
  | .pop, w, d, nip, a => do
    Next_IP_write ⟨64, nip⟩
    let r ← Instr_POPCNT (w.bits : Int) a
    Write_GPR (idx d) r
    unless (← Branch_Taken) do RIP_write (← Next_IP)
  | .bsr, w, d, nip, a => do
    Next_IP_write ⟨64, nip⟩
    (do
      let (r, wr) := (← Instr_BSR (w.bits : Int) a)
      if wr then Write_GPR (idx d) r else pure ())
    unless (← Branch_Taken) do RIP_write (← Next_IP)
  | .bsf, w, d, nip, a => do
    Next_IP_write ⟨64, nip⟩
    (do
      let (r, wr) := (← Instr_BSF (w.bits : Int) a)
      if wr then Write_GPR (idx d) r else pure ())
    unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The state after an instruction that writes no register and ends at `nip`. -/
def ipPost (σ : St) (nip : BitVec 64) : St :=
  { σ with rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- `RFLAGS` with the status flags `f`. -/
def setFlags (r : BitVec 64) (f : StatusFlags) : BitVec 64 := setStatus r f.cf f.pf f.af f.zf f.sf f.of

/-- The spec's state after count `c` of `a` into `d`, ending at `nip`. -/
def cntS (c : Cnt) (w : Width) (d : Reg64) (a : BitVec w.bits) (σ : St) (nip : BitVec 64) (f : StatusFlags) : St :=
  { (match c.res a with | some v => regPost w d v σ nip | none => ipPost σ nip) with
    rflags := setFlags σ.rflags (c.fl f a) }

theorem Instr_TZCNT_run (n : Nat) (hn : 0 < n) (a : BitVec n) (σ : St) :
    (Instr_TZCNT n ⟨n, a⟩).run σ =
      .choose 1 fun o => .choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
        .ok (⟨n, a.ctz⟩, { σ with
          rflags := setStatus σ.rflags (a == 0) (p.getLsbD 0) (af.getLsbD 0) (a.ctz == 0) (s.getLsbD 0) (o.getLsbD 0) }) := by
  simp [-Isa.setSlice_mk, Instr_TZCNT, Count_Trailing_Zero_Bits_eq a hn,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec]
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  simp [setStatus]

theorem Instr_LZCNT_run (n : Nat) (hn : 0 < n) (a : BitVec n) (σ : St) :
    (Instr_LZCNT n ⟨n, a⟩).run σ =
      .choose 1 fun o => .choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
        .ok (⟨n, a.clz⟩, { σ with
          rflags := setStatus σ.rflags (a == 0) (p.getLsbD 0) (af.getLsbD 0) (a.clz == 0) (s.getLsbD 0) (o.getLsbD 0) }) := by
  simp [-Isa.setSlice_mk, Instr_LZCNT, Count_Leading_Zero_Bits_eq a hn,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec]
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  simp [setStatus]

theorem Instr_POPCNT_run (n : Nat) (a : BitVec n) (σ : St) :
    (Instr_POPCNT n ⟨n, a⟩).run σ =
      .ok (⟨n, a.cpop⟩, { σ with rflags := setStatus σ.rflags false false false (a == 0) false false }) := by
  simp [-Isa.setSlice_mk, Instr_POPCNT, Count_Set_Bits_eq a,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF]
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  simp [setStatus]
  rw [cpop_eq_zero_iff']

theorem Instr_BSR_run (n : Nat) (hn : 0 < n) (a : BitVec n) (σ : St) :
    (Instr_BSR n ⟨n, a⟩).run σ =
      if a == 0 then
        .choose n fun x => .choose 1 fun o => .choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
          .choose 1 fun cf => .ok ((⟨n, x⟩, false), { σ with
            rflags := setStatus σ.rflags (cf.getLsbD 0) (p.getLsbD 0) (af.getLsbD 0) true (s.getLsbD 0) (o.getLsbD 0) })
      else
        .choose 1 fun o => .choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
          .choose 1 fun cf => .ok ((⟨n, BitVec.ofNat n (n - 1) - a.clz⟩, true), { σ with
            rflags := setStatus σ.rflags (cf.getLsbD 0) (p.getLsbD 0) (af.getLsbD 0) false (s.getLsbD 0) (o.getLsbD 0) }) := by
  have hc : ∀ (o s af p c z : Bool) (r : BitVec 64),
      setFlag 0 c (setFlag 2 p (setFlag 4 af (setFlag 7 s (setFlag 11 o (setFlag 6 z r))))) =
        setStatus r c p af z s o := by
    intro o s af p c z r
    simp only [setStatus]
    rw [setFlag_comm 11 6 (by decide) (by decide) (by decide), setFlag_comm 7 6 (by decide) (by decide) (by decide)]
  by_cases h : a = 0
  · subst h
    simp [-Isa.setSlice_mk, Instr_BSR, Isa.Is_Zero,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, Isa.unspec]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
    simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind]
    simp [hc]
  · have hres : BitVec.ofInt n ((n : Int) - 1 - (a.clz.toNat : Int)) = BitVec.ofNat n (n - 1) - a.clz := by
      rw [show (n : Int) - 1 - (a.clz.toNat : Int) = ((n - 1 : Nat) : Int) - (a.clz.toNat : Int) by omega]
      exact ofInt_natCast_sub_toNat n a.clz (n - 1)
    have h0 : ¬ a = 0#n := h
    simp [-Isa.setSlice_mk, Instr_BSR, Isa.Is_Zero, h0, Count_Leading_Zero_Bits_eq a hn, hres,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, Isa.unspec]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
    simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind]
    simp [hc]


theorem Instr_BSF_run (n : Nat) (hn : 0 < n) (a : BitVec n) (σ : St) :
    (Instr_BSF n ⟨n, a⟩).run σ =
      if a == 0 then
        .choose n fun x => .choose 1 fun o => .choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
          .choose 1 fun cf => .ok ((⟨n, x⟩, false), { σ with
            rflags := setStatus σ.rflags (cf.getLsbD 0) (p.getLsbD 0) (af.getLsbD 0) true (s.getLsbD 0) (o.getLsbD 0) })
      else
        .choose 1 fun o => .choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
          .choose 1 fun cf => .ok ((⟨n, a.ctz⟩, true), { σ with
            rflags := setStatus σ.rflags (cf.getLsbD 0) (p.getLsbD 0) (af.getLsbD 0) false (s.getLsbD 0) (o.getLsbD 0) }) := by
  have hc : ∀ (o s af p c z : Bool) (r : BitVec 64),
      setFlag 0 c (setFlag 2 p (setFlag 4 af (setFlag 7 s (setFlag 11 o (setFlag 6 z r))))) =
        setStatus r c p af z s o := by
    intro o s af p c z r
    simp only [setStatus]
    rw [setFlag_comm 11 6 (by decide) (by decide) (by decide), setFlag_comm 7 6 (by decide) (by decide) (by decide)]
  by_cases h : a = 0
  · subst h
    simp [-Isa.setSlice_mk, Instr_BSF, Isa.Is_Zero,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, Isa.unspec]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
    simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind]
    simp [hc]
  · have h0 : ¬ a = 0#n := h
    simp [-Isa.setSlice_mk, Instr_BSF, Isa.Is_Zero, h0, Count_Trailing_Zero_Bits_eq a hn,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, Isa.unspec]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
    simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind]
    simp [hc]

/-! ## The undefined flags range over `StatusFlags` -/

theorem picks0 {α} (r : StatusFlags → α) (f0 : StatusFlags) (hr : ∀ f, r f = r f0) :
    (Outcome.ok (r f0)).PicksAll r := by
  intro P; exact ⟨fun h f => hr f ▸ h, fun h => h f0⟩

theorem picks4 {α} (r : StatusFlags → α) (c0 z0 : Bool)
    (hr : ∀ f : StatusFlags, r f = r ⟨c0, f.pf, f.af, z0, f.sf, f.of⟩) :
    (Outcome.choose 1 fun o => .choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
      .ok (r ⟨c0, p.getLsbD 0, af.getLsbD 0, z0, s.getLsbD 0, o.getLsbD 0⟩)).PicksAll r := by
  intro P
  refine ⟨fun h f => ?_, fun h o s af p => h _⟩
  have := h (BitVec.ofBool f.of) (BitVec.ofBool f.sf) (BitVec.ofBool f.af) (BitVec.ofBool f.pf)
  simp only [Outcome.All, BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at this
  rw [hr]; exact this

theorem picks5 {α} (r : StatusFlags → α) (z0 : Bool)
    (hr : ∀ f : StatusFlags, r f = r ⟨f.cf, f.pf, f.af, z0, f.sf, f.of⟩) :
    (Outcome.choose 1 fun o => .choose 1 fun s => .choose 1 fun af => .choose 1 fun p => .choose 1 fun cf =>
      .ok (r ⟨cf.getLsbD 0, p.getLsbD 0, af.getLsbD 0, z0, s.getLsbD 0, o.getLsbD 0⟩)).PicksAll r := by
  intro P
  refine ⟨fun h f => ?_, fun h o s af p cf => h _⟩
  have := h (BitVec.ofBool f.of) (BitVec.ofBool f.sf) (BitVec.ofBool f.af) (BitVec.ofBool f.pf) (BitVec.ofBool f.cf)
  simp only [Outcome.All, BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at this
  rw [hr]; exact this

theorem picks_choose {α} (n : Nat) {x : Outcome α} {r : StatusFlags → α} (h : x.PicksAll r) :
    (Outcome.choose n fun _ => x).PicksAll r := by
  intro P; exact ⟨fun hx => (h P).mp (hx 0), fun hp _ => (h P).mpr hp⟩

theorem PicksAll.congr {α} {x y : Outcome α} {r : StatusFlags → α} (e : x = y) (h : y.PicksAll r) :
    x.PicksAll r := e ▸ h

/-! ## The spec's tail -/

theorem Wide.pos {w : Width} (hw : Wide w) : 0 < w.bits := by cases w <;> first | exact absurd hw id | decide

theorem cntTail_run_tz (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a : BitVec w.bits) :
    ((cntTail .tz w d nip ⟨w.bits, a⟩).run (resetStep σ)).PicksAll (fun f => ((), cntS .tz w d a σ nip f)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw v
  refine PicksAll.congr ?_ (picks4 _ (a == 0) (a.ctz == 0) (fun f => rfl))
  simp only [cntTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_TZCNT_run w.bits hw.pos, Outcome.bind_choose]
  simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
    run_Next_IP, run_RIP_write]
  rfl

theorem cntTail_run_lz (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a : BitVec w.bits) :
    ((cntTail .lz w d nip ⟨w.bits, a⟩).run (resetStep σ)).PicksAll (fun f => ((), cntS .lz w d a σ nip f)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw v
  refine PicksAll.congr ?_ (picks4 _ (a == 0) (a.clz == 0) (fun f => rfl))
  simp only [cntTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_LZCNT_run w.bits hw.pos, Outcome.bind_choose]
  simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
    run_Next_IP, run_RIP_write]
  rfl

theorem cntTail_run_pop (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a : BitVec w.bits) :
    ((cntTail .pop w d nip ⟨w.bits, a⟩).run (resetStep σ)).PicksAll (fun f => ((), cntS .pop w d a σ nip f)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw v
  refine PicksAll.congr ?_ (picks0 _ ⟨false, false, false, false, false, false⟩ (fun f => rfl))
  simp only [cntTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_POPCNT_run]
  simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
    run_Next_IP, run_RIP_write]
  rfl

theorem cntTail_run_bsr (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a : BitVec w.bits) :
    ((cntTail .bsr w d nip ⟨w.bits, a⟩).run (resetStep σ)).PicksAll (fun f => ((), cntS .bsr w d a σ nip f)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw v
  by_cases h0 : (a == 0) = true
  · refine PicksAll.congr ?_ (picks_choose w.bits (picks5 _ (a == 0) (fun f => rfl)))
    simp only [cntTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_BSR_run w.bits hw.pos, h0, ite_true,
      Outcome.bind_choose]
    simp only [Outcome.bind, run_pure, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
      run_Next_IP, run_RIP_write]
    simp only [cntS, Cnt.res, Cnt.fl, h0, ite_true, ipPost, setFlags]
  · refine PicksAll.congr ?_ (picks5 _ (a == 0) (fun f => rfl))
    simp only [cntTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_BSR_run w.bits hw.pos, h0, ite_false,
      Bool.false_eq_true, Outcome.bind_choose]
    simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, ite_true, run_bind,
      run_Next_IP, run_RIP_write, Outcome.bind_assoc]
    simp only [cntS, Cnt.res, Cnt.fl, h0, Bool.false_eq_true, ite_false, regPost, setFlags]


theorem cntTail_run_bsf (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a : BitVec w.bits) :
    ((cntTail .bsf w d nip ⟨w.bits, a⟩).run (resetStep σ)).PicksAll (fun f => ((), cntS .bsf w d a σ nip f)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw v
  by_cases h0 : (a == 0) = true
  · refine PicksAll.congr ?_ (picks_choose w.bits (picks5 _ (a == 0) (fun f => rfl)))
    simp only [cntTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_BSF_run w.bits hw.pos, h0, ite_true,
      Outcome.bind_choose]
    simp only [Outcome.bind, run_pure, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
      run_Next_IP, run_RIP_write]
    simp only [cntS, Cnt.res, Cnt.fl, h0, ite_true, ipPost, setFlags]
  · refine PicksAll.congr ?_ (picks5 _ (a == 0) (fun f => rfl))
    simp only [cntTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_BSF_run w.bits hw.pos, h0, ite_false,
      Bool.false_eq_true, Outcome.bind_choose]
    simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, ite_true, run_bind,
      run_Next_IP, run_RIP_write, Outcome.bind_assoc]
    simp only [cntS, Cnt.res, Cnt.fl, h0, Bool.false_eq_true, ite_false, regPost, setFlags]

theorem cntTail_run (c : Cnt) (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a : BitVec w.bits) :
    ((cntTail c w d nip ⟨w.bits, a⟩).run (resetStep σ)).PicksAll (fun f => ((), cntS c w d a σ nip f)) := by
  cases c
  · exact cntTail_run_tz w hw d σ h nip a
  · exact cntTail_run_lz w hw d σ h nip a
  · exact cntTail_run_pop w hw d σ h nip a
  · exact cntTail_run_bsr w hw d σ h nip a
  · exact cntTail_run_bsf w hw d σ h nip a

/-! ## Relating the two sides -/

theorem cnt_rel (c : Cnt) (w : Width) (hw : Wide w) (d : Reg64) (a : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (f : StatusFlags) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (cntS c w d a σ pc.toBitVec f) ∧ (cntS c w d a σ pc.toBitVec f).fixed = σ.fixed ∧
      Rel (cntK c w d a s pc f) (cntS c w d a σ pc.toBitVec f) := by
  have hac : (setFlags σ.rflags (c.fl f a)).getLsbD 18 = σ.rflags.getLsbD 18 := by
    simp only [setFlags, setStatus_ac]
  have hfl : flagsOf (setFlags σ.rflags (c.fl f a)) = c.fl f a := by
    simp only [setFlags, flagsOf_setStatus]
  have hdf : (setFlags σ.rflags (c.fl f a)).getLsbD 10 = σ.rflags.getLsbD 10 := by
    simp only [setFlags, setStatus_df]
  cases hr : c.res a with
  | some v =>
    have h2 := regPost_rel w hw d v s σ pc pc' hinv hrel
    simp only [cntS, cntK, hr]
    refine ⟨h2.1.congr rfl hac, rfl, { h2.2 with flags := hfl, df := hdf.trans hrel.df }⟩
  | none =>
    simp only [cntS, cntK, hr]
    refine ⟨hinv.congr rfl hac, rfl, { hrel with flags := hfl, df := hdf.trans hrel.df, pc := rfl }⟩

/-! ## The spec's forms -/

/-- The processor feature each count's form checks: `CPUID.BMI1` for `tzcnt`, `CPUID.LZCNT` for
`lzcnt`, none for `popcnt`, `bsr` and `bsf`. -/
def Cnt.feat : Cnt → St → Prop
  | .tz, σ => σ.cpuidBmi1 = true
  | .lz, σ => σ.cpuidLzcnt = true
  | .pop, _ => True
  | .bsr, _ => True
  | .bsf, _ => True

/-- The `F2`/`F3` prefix of each count's encodings. -/
def Cnt.rep : Cnt → Option RepPrefix
  | .bsr => none
  | .bsf => none
  | _ => some .f3

theorem run_CPUID_BMI1 (τ : St) : CPUID_BMI1.run τ = .ok (τ.cpuidBmi1, τ) := rfl
theorem run_CPUID_LZCNT (τ : St) : CPUID_LZCNT.run τ = .ok (τ.cpuidLzcnt, τ) := rfl
theorem resetStep_cpuidBmi1 (σ : St) : (resetStep σ).cpuidBmi1 = σ.cpuidBmi1 := rfl
theorem resetStep_cpuidLzcnt (σ : St) : (resetStep σ).cpuidLzcnt = σ.cpuidLzcnt := rfl
theorem logic_not_true : Logic.not true = false := rfl
theorem resetStep_gpr (σ : St) : (resetStep σ).gpr = σ.gpr := rfl
theorem popcnt_rep_ok : Logic.not (IsaEq.eq ((RepPrefix.f3.byte.toNat : Nat) : Int) (Isa.Unsigned (Isa.bv 8 0xf3))) = false :=
  rfl

/-- The spec's count `c`, register form. -/
theorem CNT_RR_run (c : Cnt) (w : Width) (d s : Reg64) (σ : St) (h : Inv σ) (hP : c.feat σ) (pc : BitVec 64)
    (e : Enc) (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits) (hrep : e.fields.rep = c.rep) :
    (step (c.ops.r.run (e.decode pc σ.ds))).run σ =
      (cntTail c w d (pc + BitVec.ofNat 64 e.ipOffset) ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hrp : (e.decode pc σ.ds).context.rep_prefix = c.rep.elim 0 (fun r => (r.byte.toNat : Int)) := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep]; cases c.rep <;> rfl
  cases c <;>
    simp only [Cnt.ops, CntOp.tzcnt, CntOp.lzcnt, CntOp.popcnt, CntOp.bsr, CntOp.bsf, FormName.run_TZCNT_GPRv_GPRv,
      FormName.run_LZCNT_GPRv_GPRv, FormName.run_POPCNT_GPRv_GPRv, FormName.run_BSR_GPRv_GPRv_0,
      FormName.run_BSF_GPRv_GPRv_0] <;>
    simp only [step, Form.TZCNT_GPRv_GPRv, Form.LZCNT_GPRv_GPRv, Form.POPCNT_GPRv_GPRv, Form.BSR_GPRv_GPRv_0, Form.BSF_GPRv_GPRv_0,
      hdr, hsr, hos, hip] <;>
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind] <;>
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl] <;>
    rw [Read_GPR_run (resetStep σ) hlma hcs] <;>
    simp only [Outcome.bind, slice_low, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, cntTail,
      run_bind] <;>
    (try simp only [Cnt.feat] at hP) <;>
    (try simp only [run_CPUID_BMI1, run_CPUID_LZCNT, resetStep_cpuidBmi1, resetStep_cpuidLzcnt, hP, Outcome.bind,
      logic_not_true, Bool.false_eq_true, ite_false, hrp]) <;>
    simp only [run_bind, Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, resetStep_gpr,
      Outcome.bind_assoc] <;>
    rfl

/-- The spec's count `c` from memory, up to the memory read, at address size `aw`. -/
theorem CNT_RM_step (c : Cnt) (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (hP : c.feat σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) (hrep : e.fields.rep = c.rep)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (c.ops.m.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (cntTail c w d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++
      (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hrp : (e.decodeA pc σ.ds).context.rep_prefix = c.rep.elim 0 (fun r => (r.byte.toNat : Int)) := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep]; cases c.rep <;> rfl
  cases c <;>
    simp only [Cnt.ops, CntOp.tzcnt, CntOp.lzcnt, CntOp.popcnt, CntOp.bsr, CntOp.bsf, FormName.run_TZCNT_GPRv_MEMv,
      FormName.run_LZCNT_GPRv_MEMv, FormName.run_POPCNT_GPRv_MEMv, FormName.run_BSR_GPRv_MEMv_0,
      FormName.run_BSF_GPRv_MEMv_0] <;>
    simp only [step, Form.TZCNT_GPRv_MEMv, Form.LZCNT_GPRv_MEMv, Form.POPCNT_GPRv_MEMv, Form.BSR_GPRv_MEMv_0, Form.BSF_GPRv_MEMv_0,
      hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg] <;>
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind] <;>
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE] <;>
    simp only [Outcome.bind, hH] <;>
    (try simp only [Cnt.feat] at hP) <;>
    (try simp only [run_CPUID_BMI1, run_CPUID_LZCNT, resetStep_cpuidBmi1, resetStep_cpuidLzcnt, hP, Outcome.bind,
      logic_not_true, Bool.false_eq_true, ite_false, hrp, run_bind, Cnt.rep, Option.elim, popcnt_rep_ok]) <;>
    simp only [run_bind, Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false,
      Outcome.bind_assoc, cntTail] <;>
    rfl

/-! ## Encodings -/

theorem rows_cnt (c : Cnt) (w : Width) (d : Reg w) (s : RegOrMem w) (val : Val) :
    rows (.regular .W64 w (c.op d s)) val = cntRows c.ops w d s := by
  cases c <;> rfl

theorem rows_cnt32 (c : Cnt) (w : Width) (d : Reg w) (s : RegOrMem w) (val : Val) :
    rows (.regular .W32 w (c.op d s)) val = rows32 s.mem? (cntRows c.ops w d s) := by
  cases c <;> rfl

theorem encode_cnt_rr (c : Cnt) (w : Width) (d r : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (c.op (.low d w) (.reg (.low r w)))) choice val = some e) :
    Wide w ∧ e.form = c.ops.r ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, r.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = r.num / 8 ∧
      e.fields.rep = c.rep := by
  obtain ⟨row', hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_cnt] at hr
  cases c <;> cases w <;> simp (config := {decide := true}) only [cntRows, Cnt.ops, CntOp.tzcnt, CntOp.lzcnt,
    CntOp.popcnt, CntOp.bsr, CntOp.bsf, isMem, ite_true, ite_false, List.not_mem_nil, List.mem_singleton,
    Bool.false_eq_true] at hr
  all_goals
    subst hr
    simp [Row.encode, Row.withRep, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, Fields.pre,
      List.foldlM] at hm
    subst hm
    simp (config := {decide := true}) [Cnt.ops, Cnt.rep, CntOp.tzcnt, CntOp.lzcnt, CntOp.popcnt, CntOp.bsr, CntOp.bsf]
    all_goals first | trivial | exact ⟨trivial, by omega⟩ | omega

theorem cntRows_withAsz_false (c : Cnt) (w : Width) (d : Reg w) (src : RegOrMem w) :
    (cntRows c.ops w d src).map (·.withAsz false) = cntRows c.ops w d src := by
  cases c <;> cases w <;> cases src <;> rfl

theorem cnt_m_rows (c : Cnt) {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg w) (m : AddrExpr) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (c.op d (.mem m))) val) :
    r ∈ (cntRows c.ops w d (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [rows_cnt32] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [rows_cnt, ← cntRows_withAsz_false] at hr
    exact hr

theorem encode_cnt_rm (c : Cnt) {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr) (choice : Nat)
    (val : Val) (e : Enc) (he : encode (.regular aw w (c.op (.low d w) (.mem m))) choice val = some e) :
    Wide w ∧ e.form = c.ops.m ∧ e.operandSize = w.bits ∧ e.fields.rep = c.rep ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := cnt_m_rows c haw w (.low d w) m val r hr
  generalize (aw == .W32) = a at hr ⊢
  have hw : Wide w := by
    cases w <;> first | trivial | (cases c <;> simp [cntRows] at hr)
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  have hos : ∀ f : FormName, (f.encoding.mandatoryPrefix == some 0x66) = false → f.encoding.operandSize = none →
      f.encoding.default64 = false → ∀ ps, (row w f ps).operandSize = w.bits := by
    intro f h1 h2 h3 ps
    simp only [row, formRow, FormEncoding.sizeFor, h1, h2, h3, Option.getD_none, Bool.or_false]
    cases w <;> first | exact absurd hw id | rfl
  have hosR : ∀ f : FormName, (f.encoding.mandatoryPrefix == some 0x66) = false → f.encoding.operandSize = none →
      f.encoding.default64 = false → ∀ ps r a, (((row w f ps).withRep r).withAsz a).operandSize = w.bits :=
    fun f h1 h2 h3 ps _ _ => hos f h1 h2 h3 ps
  have hosA : ∀ f : FormName, (f.encoding.mandatoryPrefix == some 0x66) = false → f.encoding.operandSize = none →
      f.encoding.default64 = false → ∀ ps a, ((row w f ps).withAsz a).operandSize = w.bits :=
    fun f h1 h2 h3 ps _ => hos f h1 h2 h3 ps
  have hb2 : ∀ x y : Bool, x.toNat + y.toNat + ([] : List UInt8).length ≤ 4 := by decide
  cases c <;>
  simp only [cntRows, isMem, h8, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.map_nil,
    List.mem_singleton, Cnt.ops, CntOp.tzcnt, CntOp.lzcnt, CntOp.popcnt, CntOp.bsr, CntOp.bsf] at hr <;>
  subst hr
  case bsr | bsf =>
    obtain ⟨hform, ho, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d w)) m []
        (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩)
        e hm
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    exact ⟨hw, hform, by rw [ho]; exact hosA _ (by decide) (by decide) (by decide) _ _, by simp [hfl, Cnt.rep], by simp [hfl], wide, md, rm, b,
      x, tail, hmf, by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  all_goals
    obtain ⟨hform, ho, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_row_repA val wide _ _ _ _ a _ rfl (FormName.opcodeBytes_length _) _
        (Place.ofReg_inReg (Reg.low d w)) m [] (hb2 _ _)
        (Or.inl ⟨by simp [Row.withAsz, Row.withRep, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩)
        e hm
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    exact ⟨hw, hform, by rw [ho]; exact hosR _ (by decide) (by decide) (by decide) _ _ _, by simp [hfl, Cnt.rep], by simp [hfl], wide, md, rm, b,
      x, tail, hmf, by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-! ## Matches -/

/-- The feature each count's form checks holds wherever the instruction may run. -/
theorem cnt_feature (c : Cnt) {aw : Width} (w : Width) (d : Reg w) (src : RegOrMem w) :
    ∀ F : Features, (Instr.regular aw w (c.op d src)).features ≤ F → ∀ σ, Inv σ F → c.feat σ := by
  intro F hF σ h
  cases c
  · exact h.bmi1 (hF.2.2.2.2.1 rfl)
  · exact h.lzcnt (hF.2.2.2.2.2 rfl)
  · trivial
  · trivial
  · trivial

/-- Kraken's `tzcnt`, `lzcnt`, `popcnt`, `bsr` and `bsf` between registers match Intel's spec at 16, 32
and 64 bits. -/
theorem cnt_rr_matches (c : Cnt) (w : Width) (d r : Reg64) :
    MatchesSDM (.regular .W64 w (c.op (.low d w) (.reg (.low r w)))) := by
  refine matches_of_stepAllWith StatusFlags _ _ (cnt_feature c w _ _)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hP => ⟨?_⟩
  obtain ⟨hw, hf, ho, hlen, hrm, hR, hB, hrep⟩ := encode_cnt_rr c w d r choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : (σ.gpr r.fin).setWidth w.bits = s₀.regs.get (.low r w) := by rw [Reg64s.get_low, hrel.gpr]
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      (cntTail c w d p.upper.toBitVec ⟨w.bits, s₀.regs.get (.low r w)⟩).run (resetStep σ) := by
    simp only [Sdm.runAt, hf, ← hu, ← hx]
    exact CNT_RR_run c w d r σ hinv hP _ e hrm hR hB ho hrep
  refine ⟨fun f => cntS c w d (s₀.regs.get (.low r w)) σ p.upper.toBitVec f,
    fun f => cntK c w d (s₀.regs.get (.low r w)) s₀ p.upper f, ?_, fun f => ?_, interp_cnt_rr c w d r s₀ p⟩
  · rw [hrun]; exact cntTail_run c w hw d σ hinv _ _
  · exact cnt_rel c w hw d _ s₀ σ p.upper _ f hinv hrel

/-- Kraken's `tzcnt`, `lzcnt`, `popcnt`, `bsr` and `bsf` from memory match Intel's spec at 16, 32 and 64
bits, for every memory operand in scope, at either address size. -/
theorem cnt_rm_matches (c : Cnt) {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (c.op (.low d w) (.mem m))) := by
  refine matches_of_memAllWithA StatusFlags _ _ (cnt_feature c w _ _)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hP => ⟨?_⟩
  obtain ⟨hw, hform, ho, hrep, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_cnt_rm c haw w d m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := CNT_RM_step c w d σ hinv hP p.lower.toBitVec e md rm hrm hR ho hrep haw hasz _ _ hEA
  refine ⟨resetStep σ, w, seg, memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp, .Memory_Read,
    cntTail c w d p.upper.toBitVec,
    fun v f => cntS c w d (BitVec.ofInt w.bits v) σ p.upper.toBitVec f,
    fun v f => cntK c w d (BitVec.ofInt w.bits v) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform]; exact hstep, interp_cnt_rm c aw w d m s₀ p dp hd,
    fun v _ => ⟨cntTail_run c w hw d σ hinv _ _, fun f => ?_⟩⟩
  exact cnt_rel c w hw d _ s₀ σ p.upper _ f hinv hrel

/-! ## Every encodable count -/

theorem cnt_placeable (c : Cnt) (w : Width) (hw : w ≠ .W8) (d : Reg w) (src : RegOrMem w) :
    Placeable (.regular .W64 w (c.op d src)) := by
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd rfl hw | rfl
  exact placeable_of_one_row _
    (if c.ops.f3 then (row w (if isMem src then c.ops.m else c.ops.r) [.ofReg d, .ofRm src]).withRep .f3
     else row w (if isMem src then c.ops.m else c.ops.r) [.ofReg d, .ofRm src])
    fun val => by rw [rows_cnt]; simp only [cntRows, h8, Bool.false_eq_true, ite_false]

/-- Every `tzcnt`, `lzcnt`, `popcnt`, `bsr` and `bsf` at 16, 32 or 64 bits, from a register or an in-scope
memory operand, has `MatchesSDM` and `Placeable`. -/
theorem cnt_proved (c : Cnt) (w : Width) (d : Reg w) (src : RegOrMem w) (hw : w ≠ .W8) :
    MatchesSDM (.regular .W64 w (c.op d src)) ∧ Placeable (.regular .W64 w (c.op d src)) := by
  have hw' : Wide w := by cases w <;> first | trivial | exact absurd rfl hw
  refine ⟨?_, cnt_placeable c w hw d src⟩
  cases d with
  | low d _ =>
    rcases src with s | m
    · cases s with
      | low s _ => exact cnt_rr_matches c w d s
      | _ => exact absurd hw' id
    · exact cnt_rm_matches c (.inr rfl) w d m
  | _ => exact absurd hw' id

/-- Every count at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory operand in
scope there, at 16, 32 or 64 bits, it has the row at 64 bits with a `67`, and otherwise none. -/
theorem cnt32_proved (c : Cnt) (w : Width) (d : Reg w) (src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (c.op d src)) ∧ Placeable (.regular .W32 w (c.op d src)) := by
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [rows_cnt32]; unfold rows32; rw [h]; rfl
  · rcases src with s | m
    · cases h
    · by_cases hw : w = .W8
      · subst hw
        exact matches_of_no_rows _ fun val => by
          rw [rows_cnt32]; unfold rows32; rw [h]; cases c <;> rfl
      · have hw' : Wide w := by cases w <;> first | trivial | exact absurd rfl hw
        have h8 : (w == .W8) = false := by cases w <;> first | exact absurd rfl hw | rfl
        cases d with
        | low d _ =>
          refine ⟨cnt_rm_matches c (.inl rfl) w d m, ?_⟩
          exact placeable_of_one_row _ _ fun val => by
            rw [rows_cnt32]; unfold rows32; rw [h]; simp only [cntRows, h8, Bool.false_eq_true, ite_false]; rfl
        | _ => exact absurd hw' id

end KrakenSDM.Spec
