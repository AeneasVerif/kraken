module

public import KrakenSDM.Proofs.Pop
public import KrakenSDM.Proofs.Alu
public import KrakenSDM.Proofs.AddImm
public import KrakenSDM.Proofs.AddMem
public import KrakenSDM.Proofs.Add8
import all Kraken.Mem
open KrakenSDM KrakenSDM.Spec
@[expose] public section
namespace KrakenSDM.Spec

theorem getLsbD_setFlag (i j : Nat) (hi : i < 64) (c : Bool) (r : BitVec 64) :
    (setFlag i c r).getLsbD j = if j = i then c else r.getLsbD j := by
  simp only [setFlag, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofBool]
  by_cases h : j = i
  · subst h; cases c <;> simp [hi]
  · by_cases hj : j < 64
    · by_cases hji : j < i
      · simp [h, hj, hji]
      · have h1 : j - i ≠ 0 := by omega
        have h2 : j - i < 64 := by omega
        simp [h, hj, hji, h1, h2]
    · simp [h, hj, BitVec.getLsbD_of_ge r j (by omega)]

theorem run_forIn_pure {β} (l : List Int) (b : β) (g : β → β) (σ : St) :
    (forIn l b (fun _ s => (pure (ForInStep.yield (g s)) : M (ForInStep β)))).run σ =
      .ok (l.foldl (fun s _ => g s) b, σ) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons, List.foldl_cons]; exact ih (g b)

theorem shift_intRange_length (c : Int) (_h : 0 ≤ c) : (Isa.intRange 0 (c - 1)).length = c.toNat := by
  simp [Isa.intRange]

/-- A loop of single-bit left shifts: `l.length` of them, CF the last bit shifted out. -/
theorem shl_loop (n : Nat) (g : Bits × Bits → Bits × Bits)
    (hg : ∀ (y : BitVec n) cf, g (⟨n, y⟩, cf) = (⟨n, y <<< 1⟩, ⟨1, BitVec.ofBool y.msb⟩))
    (l : List Int) (y : BitVec n) (cf : Bits) :
    l.foldl (fun s _ => g s) ((⟨n, y⟩ : Bits), cf) =
      (⟨n, y <<< l.length⟩, if l = [] then cf else ⟨1, BitVec.ofBool (y <<< (l.length - 1)).msb⟩) := by
  induction l generalizing y cf with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, hg, ih]
    simp only [List.length_cons, reduceCtorEq, ite_false, ← BitVec.shiftLeft_add]
    cases l with
    | nil => simp
    | cons b l => simp [Nat.add_comm]

/-- How a shift or rotate leaves a status flag: unchanged, set to a value, or undefined. -/
inductive FlagOut
  | keep
  | set (b : Bool)
  | undef

/-- The flag's new value, from its old value and the value chosen if it is undefined. -/
def FlagOut.val : FlagOut → Bool → Bool → Bool
  | .keep, old, _ => old
  | .set b, _, _ => b
  | .undef, _, c => c

/-- A choice of every value a shift or rotate can leave undefined. -/
structure Choice (n : Nat) where
  res : BitVec n
  of : Bool
  sf : Bool
  zf : Bool
  af : Bool
  pf : Bool
  cf : Bool

/-- What a shift or rotate does: its result (`none`: undefined) and each status flag. -/
structure ShiftOut (n : Nat) where
  res : Option (BitVec n)
  cf : FlagOut
  pf : FlagOut
  af : FlagOut
  zf : FlagOut
  sf : FlagOut
  of : FlagOut

namespace ShiftOut

def value {n} (o : ShiftOut n) (c : Choice n) : BitVec n := o.res.getD c.res

/-- `RFLAGS` `r` after `o`, with the undefined values `c`. -/
def rflags {n} (o : ShiftOut n) (r : BitVec 64) (c : Choice n) : BitVec 64 :=
  setStatus r (o.cf.val (r.getLsbD 0) c.cf) (o.pf.val (r.getLsbD 2) c.pf) (o.af.val (r.getLsbD 4) c.af)
    (o.zf.val (r.getLsbD 6) c.zf) (o.sf.val (r.getLsbD 7) c.sf) (o.of.val (r.getLsbD 11) c.of)

/-- Kraken's status flags `f` after `o`, with the undefined values `c`. -/
def status {n} (o : ShiftOut n) (f : StatusFlags) (c : Choice n) : StatusFlags :=
  ⟨o.cf.val f.cf c.cf, o.pf.val f.pf c.pf, o.af.val f.af c.af, o.zf.val f.zf c.zf, o.sf.val f.sf c.sf,
    o.of.val f.of c.of⟩

/-- Nothing changes: a zero count. -/
def keepAll {n} (x : BitVec n) : ShiftOut n := ⟨some x, .keep, .keep, .keep, .keep, .keep, .keep⟩

/-- A shift's result `v`: PF, ZF and SF from `v`, AF undefined. -/
def ofResult {n} (v : BitVec n) (cf of : FlagOut) : ShiftOut n :=
  ⟨some v, cf, .set ((v.take 8).cpop % 2 == BitVec.zero _), .undef, .set (v == BitVec.zero _), .set v.msb, of⟩

theorem flagsOf_rflags {n} (o : ShiftOut n) (r : BitVec 64) (c : Choice n) :
    flagsOf (o.rflags r c) = o.status (flagsOf r) c := by
  rw [rflags, flagsOf_setStatus]; rfl

instance {n} : Nonempty (Choice n) := ⟨⟨0, false, false, false, false, false, false⟩⟩

theorem forall_iff {n} (p : Choice n → Prop) :
    (∀ c, p c) ↔ ∀ res of sf zf af pf cf, p ⟨res, of, sf, zf, af, pf, cf⟩ :=
  ⟨fun h _ _ _ _ _ _ _ => h _, fun h c => h _ _ _ _ _ _ _⟩

theorem setStatus_self (r : BitVec 64) :
    setStatus r (r.getLsbD 0) (r.getLsbD 2) (r.getLsbD 4) (r.getLsbD 6) (r.getLsbD 7) (r.getLsbD 11) = r := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  simp only [setStatus, getLsbD_setFlag 0 j (by decide), getLsbD_setFlag 2 j (by decide),
    getLsbD_setFlag 4 j (by decide), getLsbD_setFlag 6 j (by decide), getLsbD_setFlag 7 j (by decide),
    getLsbD_setFlag 11 j (by decide)]
  repeat' split
  all_goals first | (subst_vars; rfl) | rfl

theorem rflags_keepAll {n} (x : BitVec n) (r : BitVec 64) (c : Choice n) : (keepAll x).rflags r c = r :=
  setStatus_self r

end ShiftOut

theorem forall_bv1 (p : BitVec 1 → Prop) : (∀ x, p x) ↔ ∀ b, p (BitVec.ofBool b) :=
  ⟨fun h _ => h _, fun h x => by have := h (x.getLsbD 0); rwa [← setWidth_one, BitVec.setWidth_eq] at this⟩

theorem bit_eq (b : Bool) : Isa.Bit b = ⟨1, BitVec.ofBool b⟩ := by cases b <;> rfl

theorem run_lift_unspec1 (σ : St) :
    (monadLift (Outcome.choose (Int.toNat 1) fun x => Outcome.ok (⟨Int.toNat 1, x⟩ : Bits)) : M Bits).run σ =
      Outcome.choose 1 (fun x => .ok (⟨1, x⟩, σ)) := rfl

theorem parity_slice {n} (x : BitVec n) :
    Isa.Is_Parity_Even (Sliceable.slice (⟨n, x⟩ : Bits) 0 8) = ((x.take 8).cpop % 2 == BitVec.zero _) := by
  show Isa.Is_Parity_Even ⟨8, (x >>> 0).setWidth 8⟩ = _
  rw [parity8, BitVec.ushiftRight_zero]
  simp [BitVec.take, extractLsb'_zero]

/-- Kraken's masked count. -/
def maskCount (w : Width) (cnt : BitVec 8) : Nat := cnt.toNat &&& match w with | .W64 => 0x3f | _ => 0x1f

/-- Kraken's `shl`. -/
def shlOut (w : Width) (a : BitVec w.bits) (count : Nat) : ShiftOut w.bits :=
  if count == 0 then .keepAll a else
  .ofResult (a <<< count) (if count < w.bits then .set (a <<< (count - 1)).msb else .undef)
    (if count == 1 then .set ((a <<< count).msb != a.msb) else .undef)

/-- The spec's `shl`: CF is the last bit shifted out, whatever the count. -/
def shlSpecOut (w : Width) (a : BitVec w.bits) (count : Nat) : ShiftOut w.bits :=
  if count == 0 then .keepAll a else
  .ofResult (a <<< count) (.set (a <<< (count - 1)).msb)
    (if count == 1 then .set ((a <<< count).msb != a.msb) else .undef)

/-- The spec's masked count is Kraken's. -/
theorem count_eq (w : Width) (cnt : BitVec 8) :
    Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 (if IsaEq.eq (w.bits : Int) 64 then 6 else 5)) =
      (maskCount w cnt : Int) := by
  have h := cnt.isLt
  cases w <;> simp [Isa.Unsigned, maskCount, Width.bits, Nat.and_two_pow_sub_one_eq_mod _ 5,
    Nat.and_two_pow_sub_one_eq_mod _ 6] <;> omega

theorem Instr_SHL_run (w : Width) (x : BitVec w.bits) (cnt : BitVec 8) (σ : St)
    (P : Bits × St → Prop) :
    ((Instr_SHL w.bits ⟨w.bits, x⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (shlSpecOut w x (maskCount w cnt)).value c⟩,
        { σ with rflags := (shlSpecOut w x (maskCount w cnt)).rflags σ.rflags c }) := by
  simp only [Instr_SHL, count_eq]
  generalize hk : maskCount w cnt = k
  have hn : 0 < w.bits := by cases w <;> decide
  by_cases hk0 : k = 0
  · subst hk0
    simp only [IsaEq.eq_decide, Int.cast_ofNat_Int, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
      run_pure, Outcome.All, shlSpecOut, beq_self_eq_true, ite_true, ShiftOut.rflags_keepAll]
    exact (forall_const _).symm
  · have hk1 : ((k : Int) - 1) = ((k - 1 : Nat) : Int) := by omega
    simp only [IsaEq.eq_decide, Int.natCast_eq_zero, hk0, decide_false, Bool.not_false, ite_true, run_bind, run_RFLAGS,
      Outcome.bind, RFLAGS_Type.CF, run_forIn_pure]
    have hg : ∀ (y : BitVec w.bits) (cf : Bits),
        (Isa.Shift_Left_Logical (⟨w.bits, y⟩ : Bits) 1, Sliceable.slice (⟨w.bits, y⟩ : Bits) ((w.bits : Int) - 1) 1) =
          ((⟨w.bits, y <<< 1⟩ : Bits), (⟨1, BitVec.ofBool y.msb⟩ : Bits)) := by
      intro y _
      rw [show ((w.bits : Int) - 1) = ((w.bits - 1 : Nat) : Int) by omega, slice_bit, BitVec.msb_eq_getLsbD_last]
      rfl
    have hL : (Isa.intRange 0 ((k : Int) - 1)).length = k := by rw [shift_intRange_length _ (by omega)]; simp
    have hL0 : Isa.intRange 0 ((k : Int) - 1) ≠ [] := by intro h; rw [h] at hL; simp at hL; omega
    rw [shl_loop w.bits _ hg, hL]
    simp only [hL0, ite_false]
    have hw1 : ((w.bits : Int) - 1) = ((w.bits - 1 : Nat) : Int) := by omega
    simp only [hw1, slice_bit]
    have hc : decide ((k : Int) = 1) = decide (k = 1) := by simp only [decide_eq_decide]; omega
    simp only [hc, Isa.unspec, bit_eq, Isa.Is_Zero, Logic.xor, Bits.xor, Bits.same, checked,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, parity_slice]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
    by_cases h1 : k = 1
    · subst h1
      simp only [decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, run_bind, run_RFLAGS,
        Outcome.bind, run_lift_ok, run_pure, liftM, run_lift_unspec1, setSlice_bit, run_RFLAGS_write, Outcome.All,
        BitVec.getLsbD_ofBool, BitVec.getLsbD_xor, setWidth_one, Bool.true_and]
      simp only [ShiftOut.forall_iff, forall_bv1, shlSpecOut, ShiftOut.value, ShiftOut.rflags, ShiftOut.ofResult,
        FlagOut.val, Option.getD, hk0, ite_true, ite_false, beq_iff_eq, Nat.sub_self, BitVec.shiftLeft_zero]
      simp [setStatus, BitVec.msb_eq_getLsbD_last, forall_const, BitVec.take, extractLsb'_zero]
    · simp only [decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, run_bind, run_RFLAGS,
        Outcome.bind, run_lift_ok, run_pure, liftM, run_lift_unspec1, setSlice_bit, run_RFLAGS_write, Outcome.All,
        BitVec.getLsbD_ofBool, BitVec.getLsbD_xor, setWidth_one, Bool.true_and, h1]
      simp only [ShiftOut.forall_iff, forall_bv1, shlSpecOut, ShiftOut.value, ShiftOut.rflags, ShiftOut.ofResult,
        FlagOut.val, Option.getD, hk0, ite_true, ite_false, beq_iff_eq, Nat.sub_self, BitVec.shiftLeft_zero, h1]
      simp [setStatus, BitVec.msb_eq_getLsbD_last, forall_const, BitVec.take, extractLsb'_zero]

/-- Kraken's `shl` after reading `a` and the masked count. -/
theorem shl_body_all [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (count : Nat) (post : MachineState → Prop) :
    (if count == 0 then s.set dst a p next else
    let v := a <<< count
    undefined (λ af =>
    (λ setcf => if count < w.bits then setcf (a <<< (count-1)).msb else undefined setcf) (λ cf =>
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next)))).All post ↔
    ∀ c, ({ s with status := (shlOut w a count).status s.status c }.set dst ((shlOut w a count).value c) p
      next).All post := by
  by_cases h0 : count = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, shlOut, ShiftOut.keepAll, ShiftOut.status, ShiftOut.value, FlagOut.val,
      Option.getD]
    exact (forall_const _).symm
  · simp only [h0, beq_iff_eq, ite_false, Effects.All, shlOut, ShiftOut.ofResult, ShiftOut.status, ShiftOut.value,
      FlagOut.val, Option.getD, ShiftOut.forall_iff, StatusFlags.from_result]
    by_cases hlt : count < w.bits <;> by_cases h1 : count = 1 <;> (try simp only [h1] at hlt ⊢) <;>
      simp only [hlt, ite_true, ite_false, Effects.All, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true] <;>
      constructor <;> intro h <;> intros <;>
      first | exact h _ | exact h _ _ | (apply h <;> exact default)


alu_form shRV1 from Form.SHL_GPRv_ONE_D1r4 over Instr_SHL
alu_form shRVcl from Form.SHL_GPRv_CL_D3r4 over Instr_SHL
alu_form shRVi from Form.SHL_GPRv_IMMb_C1r4 over Instr_SHL

structure Shift where
  op : ShiftOp
  digit : Nat
  kop : ∀ {w : Width}, Dst w → ShiftCountExpr → Operation w
  body : ∀ [Labels] [AddressSize] (w : Width), Dst w → MachineData → Std.Rco Int64 → (MachineData → Effects) →
    BitVec w.bits → Nat → Effects
  interp_eq : ∀ [Labels] [AddressSize] (w : Width) (dst : Dst w) (c : ShiftCountExpr) p s next jmp,
    Operation.interp (kop dst c) p s next jmp =
      dst.interp s p (fun a s => body w dst s p next a (c.interpMasked s p w))
  instr : Int → Bits → Bits → M Bits
  ok : Width → Prop
  out : (w : Width) → BitVec w.bits → Bool → Nat → ShiftOut w.bits
  spec : ∀ w, ok w → ∀ (x : BitVec w.bits) (cnt : BitVec 8) (σ : St) (P : Bits × St → Prop),
    ((instr w.bits ⟨w.bits, x⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (out w x (σ.rflags.getLsbD 0) (maskCount w cnt)).value c⟩,
        { σ with rflags := (out w x (σ.rflags.getLsbD 0) (maskCount w cnt)).rflags σ.rflags c })
  /-- Kraken's output: `out`, except where Kraken is less precise than the spec (`imprecise`). -/
  kout : (w : Width) → BitVec w.bits → Bool → Nat → ShiftOut w.bits
  body_all : ∀ [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (n : Nat) (post : MachineState → Prop),
    (body w dst s p next a n).All post ↔
      ∀ c, ({ s with status := (kout w a s.status.cf n).status s.status c }.set dst ((kout w a s.status.cf n).value c) p
        next).All post
  /-- Each of the spec's outcomes is one of Kraken's. -/
  krefine : ∀ (w : Width) (a : BitVec w.bits) (cf : Bool) (n : Nat) (c : Choice w.bits), ∃ c',
    (kout w a cf n).value c' = (out w a cf n).value c ∧ ∀ f, (kout w a cf n).status f c' = (out w a cf n).status f c
  /-- Unless the instruction is listed in `imprecise`, Kraken's output is the spec's. -/
  kexact : ∀ (aw w : Width) (dst : Dst w) (cnt : ShiftCountExpr) (a : BitVec w.bits) (cf : Bool) (x : BitVec 8),
    ¬ Imprecise (.regular aw w (kop dst cnt)) → kout w a cf (maskCount w x) = out w a cf (maskCount w x)
  e_rv1 : op.one.rv.encoding = aluEnc 0xD1 (some (some digit)) false false
  e_rvcl : op.cl.rv.encoding = aluEnc 0xD3 (some (some digit)) false false
  e_rvi : op.imm.rv.encoding = aluEnc 0xC1 (some (some digit)) false false
  f_rv1 : op.one.rv.run = shRV1 instr
  f_rvcl : op.cl.rv.run = shRVcl instr
  f_rvi : op.imm.rv.run = shRVi instr
  rows_eq : ∀ (w : Width) (dst : Dst w) cnt val, rows (.regular .W64 w (kop dst cnt)) val = shiftRows op val w dst cnt
  /-- At a 32-bit address size, the rows at 64 bits with a `67` (`rows32`). -/
  rows32_eq : ∀ (w : Width) (dst : Dst w) cnt val,
    rows (.regular .W32 w (kop dst cnt)) val = rows32 dst.mem? (shiftRows op val w dst cnt) := by intros; rfl
  /-- `kop` is legacy-encoded (for `addr64_tac`). -/
  kop_vex : ∀ {w : Width} (d : Dst w) (c : ShiftCountExpr), (kop d c).vex = false := by intros; rfl

attribute [op_legacy] Shift.kop_vex

/-- Kraken's masked count is below the operand size at 32 and 64 bits. -/
theorem maskCount_lt_wide (w : Width) (hw : w = .W32 ∨ w = .W64) (x : BitVec 8) : maskCount w x < w.bits := by
  have := x.isLt
  rcases hw with rfl | rfl <;> simp only [maskCount, Width.bits] <;> exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem wide_of_shl_precise {aw w : Width} {dst : Dst w} {c : ShiftCountExpr}
    (h : ¬ Imprecise (.regular aw w (.shl dst c))) : w = .W32 ∨ w = .W64 := by
  cases w <;> first | exact absurd rfl h | simp

theorem wide_of_shr_precise {aw w : Width} {dst : Dst w} {c : ShiftCountExpr}
    (h : ¬ Imprecise (.regular aw w (.shr dst c))) : w = .W32 ∨ w = .W64 := by
  cases w <;> first | exact absurd rfl h | simp

/-- Kraken's `shl` allows the spec's outcome: its CF, undefined from a count of the operand size, can
be the spec's. -/
theorem shl_refine (w : Width) (a : BitVec w.bits) (n : Nat) (c : Choice w.bits) : ∃ c',
    (shlOut w a n).value c' = (shlSpecOut w a n).value c ∧
      ∀ f, (shlOut w a n).status f c' = (shlSpecOut w a n).status f c := by
  refine ⟨{ c with cf := (a <<< (n - 1)).msb }, ?_, fun f => ?_⟩
  · simp only [shlOut, shlSpecOut]; split <;> rfl
  · simp only [shlOut, shlSpecOut]
    split
    · rfl
    · by_cases h : n < w.bits <;> simp [h, ShiftOut.status, ShiftOut.ofResult, FlagOut.val]

theorem shl_exact (w : Width) (a : BitVec w.bits) (x : BitVec 8) (hw : w = .W32 ∨ w = .W64) :
    shlOut w a (maskCount w x) = shlSpecOut w a (maskCount w x) := by
  simp only [shlOut, shlSpecOut, maskCount_lt_wide w hw x, ite_true]


def Shift.shl : Shift where
  op := .shl
  digit := 4
  kop := .shl
  body w dst s p next a count :=
    if count == 0 then s.set dst a p next else
    let v := a <<< count
    undefined (λ af =>
    (λ setcf => if count < w.bits then setcf (a <<< (count-1)).msb else undefined setcf) (λ cf =>
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next)))
  interp_eq _ _ _ _ _ _ _ := rfl
  instr := Instr_SHL
  ok _ := True
  out w a _ n := shlSpecOut w a n
  spec w _ x cnt σ P := Instr_SHL_run w x cnt σ P
  kout w a _ n := shlOut w a n
  body_all w dst s p next a n post := shl_body_all w dst s p next a n post
  krefine w a _ n c := shl_refine w a n c
  kexact _ w _ _ a _ x h := shl_exact w a x (wide_of_shl_precise h)
  e_rv1 := rfl
  e_rvcl := rfl
  e_rvi := rfl
  f_rv1 := rfl
  f_rvcl := rfl
  f_rvi := rfl
  rows_eq _ _ _ _ := rfl

namespace Shift
variable (S : Shift)

def fields (w : Width) (op : UInt8) (digit : Nat) (rm : Reg64) (imm : List UInt8) : Fields :=
  { osz := w == .W16, rexW := w == .W64, rexB := rm.num / 8, opcode := [op], modrm := some (3, digit, rm.num % 8), imm }

def post (w : Width) (d : Reg64) (o : ShiftOut w.bits) (σ : St) (nip : BitVec 64) (c : Choice w.bits) : St :=
  { σ with
    gpr := update σ.gpr d.fin (wr w (σ.gpr d.fin) (o.value c))
    rflags := o.rflags σ.rflags c
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

def K (w : Width) (d : Reg64) (o : ShiftOut w.bits) (s : MachineData) (pc : Int64) (c : Choice w.bits) :
    MachineState :=
  ⟨{ s with regs := s.regs.set (Reg.low d w) (o.value c), status := o.status s.status c }, pc⟩

theorem CL_run (σ : St) : CL.run σ = .ok (⟨8, (σ.gpr 1).setWidth 8⟩, σ) := by
  simp [CL, gprPartRead, gprRead, Sliceable.slice_mk]

/-- The output for `x` at width `w` and count `cnt`, in state `σ`. -/
abbrev O (w : Width) (x : BitVec w.bits) (σ : St) (cnt : BitVec 8) : ShiftOut w.bits :=
  S.out w x (σ.rflags.getLsbD 0) (maskCount w cnt)

theorem RVcl_all (w : Width) (hw : Wide w) (hok : S.ok w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hf : e.fields = fields w 0xD3 S.digit d []) (ho : e.operandSize = w.bits) (P : Unit × St → Prop) :
    ((step (S.op.cl.rv.run (e.decode pc σ.ds))).run σ).All P ↔
      ∀ c, P ((), post w d (S.O w ((σ.gpr d.fin).setWidth w.bits) σ ((σ.gpr 1).setWidth 8)) σ
        (pc + BitVec.ofNat 64 e.ipOffset) c) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  rw [S.f_rvcl]
  delta shRVcl
  simp only [step, Enc.decode, Enc.context, hf, fields, ho, Option.getD_some, idx_bits]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  simp only [Read_GPR_run, hlma, hcs, run_bind, Outcome.bind, CL_run, cond_LockPrefix_run,
    run_Next_IP_write, slice_low, Bool.false_eq_true, ite_false]
  simp only [Outcome.All_bind]
  rw [S.spec w hok]
  simp only [Write_GPR_run_w, hlma, hcs, hw, Outcome.bind, run_Next_IP, run_RIP_write, run_Branch_Taken,
    Bool.false_eq_true, ite_false, run_bind, Outcome.All]
  rfl

theorem RV1_all (w : Width) (hw : Wide w) (hok : S.ok w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hf : e.fields = fields w 0xD1 S.digit d []) (ho : e.operandSize = w.bits) (P : Unit × St → Prop) :
    ((step (S.op.one.rv.run (e.decode pc σ.ds))).run σ).All P ↔
      ∀ c, P ((), post w d (S.O w ((σ.gpr d.fin).setWidth w.bits) σ 1#8) σ
        (pc + BitVec.ofNat 64 e.ipOffset) c) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  rw [S.f_rv1]
  delta shRV1
  simp only [step, Enc.decode, Enc.context, hf, fields, ho, Option.getD_some, idx_bits]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  simp only [Read_GPR_run, hlma, hcs, run_bind, Outcome.bind, cond_LockPrefix_run,
    run_Next_IP_write, slice_low, Bool.false_eq_true, ite_false, Isa.bv]
  simp only [Outcome.All_bind]
  rw [S.spec w hok]
  simp only [Write_GPR_run_w, hlma, hcs, hw, Outcome.bind, run_Next_IP, run_RIP_write, run_Branch_Taken,
    Bool.false_eq_true, ite_false, run_bind, Outcome.All]
  rfl

theorem RVi_all (w : Width) (hw : Wide w) (hok : S.ok w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hf : e.fields.modrm = some (3, S.digit, d.num % 8)) (hb : e.fields.rexB = d.num / 8)
    (ho : e.operandSize = w.bits) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ))
    (P : Unit × St → Prop) :
    ((step (S.op.imm.rv.run (e.decode pc σ.ds))).run σ).All P ↔
      ∀ c, P ((), post w d (S.O w ((σ.gpr d.fin).setWidth w.bits) σ x) σ
        (pc + BitVec.ofNat 64 e.ipOffset + 1#64) c) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hf, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  rw [S.f_rvi]
  delta shRVi
  simp only [step, hd, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, slice_low]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  simp only [hlock, Bool.false_eq_true, ite_false, hip, run_bind, run_Next_IP_write, Outcome.bind]
  simp only [Outcome.All_bind]
  rw [S.spec w hok]
  simp only [Write_GPR_run_w (σ := { resetStep σ with rflags := _, nextIp := _ }) hlma hcs, hw, Outcome.bind,
    run_Next_IP, run_RIP_write, run_Branch_Taken, Bool.false_eq_true, ite_false, run_bind, Outcome.All]
  rfl

theorem interp_body [Labels] (w : Width) (d : Reg64) (cnt : ShiftCountExpr) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (S.kop (.reg (.low d w)) cnt)) s p).All post ↔
    (@S.body _ ⟨.W64⟩ w (.reg (.low d w)) s p (fun s' => .done ⟨s', p.upper⟩)
      (s.regs.get (.low d w)) (cnt.interpMasked s p w)).All post := by
  simp only [Kraken.run, Instr.interp, Effects.All]
  rw [@interp_eq S _ ⟨.W64⟩]
  rfl

theorem body_reg [Labels] (w : Width) (d : Reg64) (s : MachineData) (p : Std.Rco Int64) (n : Nat)
    (post : MachineState → Prop) :
    (@S.body _ ⟨.W64⟩ w (.reg (.low d w)) s p (fun s' => .done ⟨s', p.upper⟩) (s.regs.get (.low d w)) n).All post ↔
    ∀ c, post (K w d (S.kout w (s.regs.get (.low d w)) s.status.cf n) s p.upper c) := by
  rw [@body_all S _ ⟨.W64⟩]
  rfl

theorem interp_rcl [Labels] (w : Width) (d : Reg64) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (S.kop (.reg (.low d w)) .cl)) s p).All post ↔
    ∀ c, post (K w d (S.kout w (s.regs.get (.low d w)) s.status.cf (maskCount w (s.regs.rcx.toBitVec.take 8))) s p.upper c) := by
  rw [interp_body]
  exact S.body_reg w d s p _ post

theorem interp_ri [Labels] (w : Width) (d : Reg64) (k : ConstExpr) (s : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : k.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (S.kop (.reg (.low d w)) (.imm8 k))) s p).All post ↔
      ∀ c, post (K w d (S.kout w (s.regs.get (.low d w)) s.status.cf (maskCount w (v.toBitVec.take 8))) s p.upper c) := by
  rw [interp_body]
  simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, interp!_of_value hv]
  simp only [S.body_reg]
  rfl

theorem rel (w : Width) (hw : Wide w) (d : Reg64) (o : ShiftOut w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (c : Choice w.bits) :
    Inv (post w d o σ pc.toBitVec c) ∧ Rel (K w d o s pc c) (post w d o σ pc.toBitVec c) := by
  constructor
  · exact hinv.congr rfl (by simp only [post, ShiftOut.rflags]; rw [setStatus_ac])
  · obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
    refine { hrel with gpr := ?_, flags := ?_, df := ?_, pc := rfl }
    · intro r
      simp only [K, post, update_fin, Reg64s.set_low _ _ w hw, Reg64s.get64_set64, hg]
    · simp only [K, post, ShiftOut.flagsOf_rflags]
      rw [hfl]
    · simp only [post, ShiftOut.rflags]; rw [setStatus_df]; exact hdf

theorem rcx_take (s : MachineData) (σ : St) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) :
    s.regs.rcx.toBitVec.take 8 = (σ.gpr 1).setWidth 8 := by
  have := hrel.gpr .rcx
  simp only [Reg64.fin, Reg64.num] at this
  rw [show (1 : Fin 32) = ⟨1, by decide⟩ from rfl, this]; rfl

/-- Kraken's output for `x` at width `w` and count `cnt`, in state `σ`. -/
abbrev KO (w : Width) (x : BitVec w.bits) (σ : St) (cnt : BitVec 8) : ShiftOut w.bits :=
  S.kout w x (σ.rflags.getLsbD 0) (maskCount w cnt)

/-- For a state `F o c` built from an output's value and status, each of the spec's states is one
of Kraken's. -/
theorem kmap {α : Type} {w : Width} (F : ShiftOut w.bits → Choice w.bits → α)
    (hF : ∀ o o' c c', o.value c = o'.value c' → (∀ f, o.status f c = o'.status f c') → F o c = F o' c')
    (a : BitVec w.bits) (cf : Bool) (n : Nat) (c : Choice w.bits) :
    ∃ c', F (S.kout w a cf n) c' = F (S.out w a cf n) c := by
  obtain ⟨c', hv, hs⟩ := S.krefine w a cf n c
  exact ⟨c', hF _ _ _ _ hv hs⟩

/-- Kraken's side of a `DetStepSome`, from Kraken's exact outcomes `kk` and the spec's `ko`. -/
theorem kpair {ι α : Type} {P : Prop} (post : α → Prop) (kk ko : ι → α) (h : P ↔ ∀ c, post (kk c))
    (hmap : ∀ c, ∃ c', kk c' = ko c) (E : Prop) (heq : E → kk = ko) :
    (P → ∀ c, post (ko c)) ∧ (E → (∀ c, post (ko c)) → P) :=
  ⟨fun hp c => by obtain ⟨c', hc⟩ := hmap c; rw [← hc]; exact h.mp hp c',
   fun he hk => h.mpr (by rw [heq he]; exact hk)⟩

/-- Kraken's side of a `MemStepSome`, as `kpair`. -/
theorem kpair_mem {ι α : Type} {P : Prop} (L : Int → Prop) (post : α → Prop) (kk ko : Int → ι → α)
    (h : P ↔ ∃ i, L i ∧ ∀ c, post (kk i c)) (hmap : ∀ i c, ∃ c', kk i c' = ko i c) (E : Prop)
    (heq : E → kk = ko) :
    (P → ∃ i, L i ∧ ∀ c, post (ko i c)) ∧ (E → (∃ i, L i ∧ ∀ c, post (ko i c)) → P) :=
  ⟨fun hp => by
    obtain ⟨i, hl, hk⟩ := h.mp hp
    exact ⟨i, hl, fun c => by obtain ⟨c', hc⟩ := hmap i c; rw [← hc]; exact hk c'⟩,
   fun he hk => h.mpr (by rw [heq he]; exact hk)⟩

theorem K_congr (w : Width) (d : Reg64) (s : MachineData) (pc : Int64) :
    ∀ (o o' : ShiftOut w.bits) c c', o.value c = o'.value c' → (∀ f, o.status f c = o'.status f c') →
      K w d o s pc c = K w d o' s pc c' := by
  intro o o' c c' hv hs; simp only [K, hv, hs]

theorem encode_rcl (w : Width) (hw : Wide w) (d : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (S.kop (.reg (.low d w)) .cl)) choice val = some e) :
    e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧ e.fields = fields w 0xD3 S.digit d [] ∧
      e.form = S.op.cl.rv := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [S.rows_eq] at hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [shiftRows, h8, isMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have he := S.e_rvcl
  simp only [row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor] at hm
  rw [he] at hm
  cases w <;> try exact absurd hw id
  all_goals
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      he, aluEnc, escOf, Place.ofRm, Place.apply, regNum, Width.beq_eq,
      Fields.finish, Fields.rex?, List.foldlM] at hm
    subst hm
    simp (config := {decide := true}) [fields] <;> omega

theorem encode_ri (w : Width) (hw : Wide w) (d : Reg64) (k : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (S.kop (.reg (.low d w)) (.imm8 k))) choice val = some e) :
    ∃ v, val k = some v ∧ e.operandSize = w.bits ∧
      ((e.form = S.op.imm.rv ∧ e.fields.modrm = some (3, S.digit, d.num % 8) ∧ e.fields.rexB = d.num / 8 ∧
          e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length) ∨
       (e.form = S.op.one.rv ∧ v.toInt = 1 ∧ e.bytes.length = e.ipOffset ∧ e.fields = fields w 0xD1 S.digit d [])) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [S.rows_eq] at hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [shiftRows, h8, isMem] at hr
  cases hv : val k with
  | none => simp [hv] at hr
  | some v =>
  refine ⟨v, rfl, ?_⟩
  simp only [hv] at hr
  split at hr
  · rename_i hrange
    have hi := S.e_rvi
    have h1 := S.e_rv1
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp only [row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor] at hm
      rw [hi] at hm
      cases w <;> try exact absurd hw id
      all_goals
        simp [Row.encode, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
          aluEnc, escOf, Place.ofRm, Place.apply, regNum, Width.beq_eq,
          Fields.finish, Fields.rex?, List.foldlM] at hm
        subst hm
        refine ⟨rfl, Or.inl ?_⟩
        simp (config := {decide := true}) [leBytes]
        all_goals (repeat' split) <;> simp [leBytes]
    · split at hr
      · rename_i hv1
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hr
        subst hr
        simp only [row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor] at hm
        rw [h1] at hm
        cases w <;> try exact absurd hw id
        all_goals
          simp [Row.encode, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
            aluEnc, escOf, Place.ofRm, Place.apply, regNum, Width.beq_eq,
            Fields.finish, Fields.rex?, List.foldlM] at hm
          subst hm
          refine ⟨rfl, Or.inr ?_⟩
          simp (config := {decide := true}) [fields, hv1] <;> omega
      · simp at hr
  · simp at hr


theorem imm_byte (v : Int64) :
    BitVec.ofNat (8 * 1) ((leBytes 1 (v.toInt % 256).toNat).foldr (fun b acc => b.toNat + 256 * acc) 0) =
      v.toBitVec.take 8 := by
  rw [foldr_leBytes1]
  show BitVec.ofNat 8 ((v.toInt % 2 ^ 8).toNat % 2 ^ 8) = _
  rw [ofNat_mod_eq_ofInt, Int64.toInt, ← BitVec.signExtend, BitVec.signExtend_eq_setWidth_of_le _ (by decide)]
  rfl

theorem rcl_matches (w : Width) (hw : Wide w) (hok : S.ok w) (d : Reg64) :
    MatchesSDM (.regular .W64 w (S.kop (.reg (.low d w)) .cl)) := by
  refine matches_of_stepSome (Choice w.bits) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨ho, hlen, hf, hform⟩ := S.encode_rcl w hw d choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : s₀.regs.get (.low d w) = (σ.gpr d.fin).setWidth w.bits := by rw [Reg64s.get_low, ← hrel.gpr]
  refine ⟨post w d (S.O w ((σ.gpr d.fin).setWidth w.bits) σ ((σ.gpr 1).setWidth 8)) σ p.upper.toBitVec,
    fun c => K w d (S.O w ((σ.gpr d.fin).setWidth w.bits) σ ((σ.gpr 1).setWidth 8)) s₀ p.upper c,
    fun P => ?_, fun c => ?_, fun post => kpair post _ _
      ((S.interp_rcl w d s₀ p post).trans (by rw [hx, rcx_take s₀ σ _ hrel, ← hrel.cf]))
      (S.kmap (K w d · s₀ p.upper) (K_congr w d s₀ p.upper) _ _ _) _
      (fun hni => funext fun c => by rw [S.kexact _ w _ _ _ _ _ hni])⟩
  · rw [Sdm.runAt, hform, ← hu]
    exact S.RVcl_all w hw hok d σ hinv _ e hf ho P
  · have hr := rel w hw d (S.out w (s₀.regs.get (.low d w)) s₀.status.cf (maskCount w (s₀.regs.rcx.toBitVec.take 8))) s₀ σ
      p.upper _ hinv hrel c
    rw [hx, rcx_take s₀ σ _ hrel, ← hrel.cf] at hr
    exact ⟨hr.1, rfl, hr.2⟩

theorem rcl_placeable (w : Width) (d : Reg64) :
    Placeable (.regular .W64 w (S.kop (.reg (.low d w)) .cl)) :=
  placeable_of_one_row _ _ fun val => by rw [S.rows_eq]; rfl

theorem ri_placeable (w : Width) (hw : Wide w) (d : Reg64) (k : ConstExpr) :
    Placeable (.regular .W64 w (S.kop (.reg (.low d w)) (.imm8 k))) := by
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  refine placeable_of_row _ (row w S.op.imm.rv [.ofRm (RegOrMem.reg (.low d w)), .imm (leBytes 1 0)]) fun val hp => ?_
  obtain ⟨r, hr, -⟩ := exists_row _ val hp
  rw [S.rows_eq] at hr ⊢
  simp only [shiftRows, h8, isMem] at hr ⊢
  cases hv : val k with
  | none => simp [hv] at hr
  | some v =>
  simp only [hv] at hr ⊢
  split at hr
  · rw [if_pos ‹_›]
    refine ⟨row w S.op.imm.rv [.ofRm (RegOrMem.reg (.low d w)), .imm (leBytes 1 (v.toInt % 256).toNat)],
      List.mem_cons_self .., ⟨rfl, rfl, rfl, Places.Like.append_left
      (.cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil)) _⟩, ?_⟩
    have he := S.e_rvi
    cases w <;> try exact absurd hw id
    all_goals simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      he, aluEnc, escOf, Place.ofRm, Place.apply, regNum, Width.beq_eq, Fields.finish, Fields.rex?, List.foldlM]
  · simp at hr

theorem take_one (v : Int64) (h : v.toInt = 1) : v.toBitVec.take 8 = 1#8 := by
  have : v = 1 := Int64.toInt_inj.mp (by rw [h]; rfl)
  subst this; rfl

theorem ri_matches (w : Width) (hw : Wide w) (hok : S.ok w) (d : Reg64) (k : ConstExpr) :
    MatchesSDM (.regular .W64 w (S.kop (.reg (.low d w)) (.imm8 k))) := by
  refine matches_of_stepSome (Choice w.bits) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, ho, hcase⟩ := S.encode_ri w hw d k choice _ e he
  have hx : s₀.regs.get (.low d w) = (σ.gpr d.fin).setWidth w.bits := by rw [Reg64s.get_low, ← hrel.gpr]
  have hK : ∀ post, (Kraken.run (.regular .W64 w (S.kop (.reg (.low d w)) (.imm8 k))) s₀ p).All post ↔
      ∀ c, post (K w d (S.KO w ((σ.gpr d.fin).setWidth w.bits) σ (v.toBitVec.take 8)) s₀ p.upper c) :=
    fun post => by rw [S.interp_ri w d k s₀ p hv post, hx, ← hrel.cf]
  refine ⟨post w d (S.O w ((σ.gpr d.fin).setWidth w.bits) σ (v.toBitVec.take 8)) σ p.upper.toBitVec,
    fun c => K w d (S.O w ((σ.gpr d.fin).setWidth w.bits) σ (v.toBitVec.take 8)) s₀ p.upper c,
    fun P => ?_, fun c => ?_, fun post => kpair post _ _ (hK post)
      (S.kmap (K w d · s₀ p.upper) (K_congr w d s₀ p.upper) _ _ _) _
      (fun hni => funext fun c => by simp only [KO]; rw [S.kexact _ w _ _ _ _ _ hni])⟩
  · rcases hcase with ⟨hform, hrm, hb, hd, h15, hle⟩ | ⟨hform, hv1, hlen, hf⟩
    · have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
      have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
      have hσ := Inv_resetStep σ hinv
      obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
      have := S.RVi_all w hw hok d σ hinv _ e hrm hb ho _ hf P
      rw [imm_byte, ← hup] at this
      rw [Sdm.runAt, hform]; exact this
    · have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
      rw [Sdm.runAt, hform, ← hu, take_one v hv1]
      exact S.RV1_all w hw hok d σ hinv _ e hf ho P
  · have hr := rel w hw d (S.O w ((σ.gpr d.fin).setWidth w.bits) σ (v.toBitVec.take 8)) s₀ σ p.upper _ hinv hrel c
    exact ⟨hr.1, rfl, hr.2⟩

end Shift


/-- A loop of single-bit logical right shifts: `l.length` of them, CF the last bit shifted out. -/
theorem shr_loop (n : Nat) (g : Bits × Bits → Bits × Bits)
    (hg : ∀ (y : BitVec n) cf, g (⟨n, y⟩, cf) = (⟨n, y >>> 1⟩, ⟨1, BitVec.ofBool (y.getLsbD 0)⟩))
    (l : List Int) (y : BitVec n) (cf : Bits) :
    l.foldl (fun s _ => g s) ((⟨n, y⟩ : Bits), cf) =
      (⟨n, y >>> l.length⟩, if l = [] then cf else ⟨1, BitVec.ofBool (y.getLsbD (l.length - 1))⟩) := by
  induction l generalizing y cf with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, hg, ih]
    simp only [List.length_cons, reduceCtorEq, ite_false, ← BitVec.shiftRight_add]
    cases l with
    | nil => simp
    | cons b l => simp [BitVec.getLsbD_ushiftRight, Nat.add_comm]

/-- Kraken's `shr`. -/
def shrOut (w : Width) (a : BitVec w.bits) (count : Nat) : ShiftOut w.bits :=
  if count == 0 then .keepAll a else
  .ofResult (a >>> count) (if count < w.bits then .set (a.getLsbD (count - 1)) else .undef)
    (if count == 1 then .set a.msb else .undef)

/-- The spec's `shr`: CF is the last bit shifted out, whatever the count. -/
def shrSpecOut (w : Width) (a : BitVec w.bits) (count : Nat) : ShiftOut w.bits :=
  if count == 0 then .keepAll a else
  .ofResult (a >>> count) (.set (a.getLsbD (count - 1))) (if count == 1 then .set a.msb else .undef)

theorem Instr_SHR_run (w : Width) (x : BitVec w.bits) (cnt : BitVec 8) (σ : St)
    (P : Bits × St → Prop) :
    ((Instr_SHR w.bits ⟨w.bits, x⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (shrSpecOut w x (maskCount w cnt)).value c⟩,
        { σ with rflags := (shrSpecOut w x (maskCount w cnt)).rflags σ.rflags c }) := by
  simp only [Instr_SHR, count_eq]
  generalize hk : maskCount w cnt = k
  have hn : 0 < w.bits := by cases w <;> decide
  by_cases hk0 : k = 0
  · subst hk0
    simp only [IsaEq.eq_decide, Int.cast_ofNat_Int, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
      run_pure, Outcome.All, shrSpecOut, beq_self_eq_true, ite_true, ShiftOut.rflags_keepAll]
    exact (forall_const _).symm
  · simp only [IsaEq.eq_decide, Int.natCast_eq_zero, hk0, decide_false, Bool.not_false, ite_true, run_bind, run_RFLAGS,
      Outcome.bind, RFLAGS_Type.CF, run_forIn_pure]
    have hg : ∀ (y : BitVec w.bits) (cf : Bits),
        (Isa.Shift_Right_Logical (⟨w.bits, y⟩ : Bits) 1, Sliceable.slice (⟨w.bits, y⟩ : Bits) 0 1) =
          ((⟨w.bits, y >>> 1⟩ : Bits), (⟨1, BitVec.ofBool (y.getLsbD 0)⟩ : Bits)) := by
      intro y _
      rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, slice_bit]
      rfl
    have hL : (Isa.intRange 0 ((k : Int) - 1)).length = k := by rw [shift_intRange_length _ (by omega)]; simp
    have hL0 : Isa.intRange 0 ((k : Int) - 1) ≠ [] := by intro h; rw [h] at hL; simp at hL; omega
    rw [shr_loop w.bits _ hg, hL]
    simp only [hL0, ite_false]
    have hw1 : ((w.bits : Int) - 1) = ((w.bits - 1 : Nat) : Int) := by omega
    simp only [hw1, slice_bit]
    have hc : decide ((k : Int) = 1) = decide (k = 1) := by simp only [decide_eq_decide]; omega
    simp only [hc, Isa.unspec, bit_eq, Isa.Is_Zero, checked,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, parity_slice]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
    by_cases h1 : k = 1
    · subst h1
      simp only [decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, run_bind, run_RFLAGS,
        Outcome.bind, run_lift_ok, run_pure, liftM, run_lift_unspec1, setSlice_bit, run_RFLAGS_write, Outcome.All,
        BitVec.getLsbD_ofBool, setWidth_one, Bool.true_and]
      simp only [ShiftOut.forall_iff, forall_bv1, shrSpecOut, ShiftOut.value, ShiftOut.rflags, ShiftOut.ofResult,
        FlagOut.val, Option.getD, hk0, ite_true, ite_false, beq_iff_eq, Nat.sub_self]
      simp [setStatus, BitVec.msb_eq_getLsbD_last, forall_const, BitVec.take, extractLsb'_zero]
    · simp only [decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, run_bind, run_RFLAGS,
        Outcome.bind, run_lift_ok, run_pure, liftM, run_lift_unspec1, setSlice_bit, run_RFLAGS_write, Outcome.All,
        BitVec.getLsbD_ofBool, setWidth_one, Bool.true_and, h1]
      simp only [ShiftOut.forall_iff, forall_bv1, shrSpecOut, ShiftOut.value, ShiftOut.rflags, ShiftOut.ofResult,
        FlagOut.val, Option.getD, hk0, ite_true, ite_false, beq_iff_eq, Nat.sub_self, h1]
      simp [setStatus, BitVec.msb_eq_getLsbD_last, forall_const, BitVec.take, extractLsb'_zero]

/-- Kraken's `shr` after reading `a` and the masked count. -/
theorem shr_body_all [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (count : Nat) (post : MachineState → Prop) :
    (if count == 0 then s.set dst a p next else
    let v := a.ushiftRight count
    undefined (λ af =>
    (λ setcf => if count < w.bits then setcf (a.getLsbD (count-1)) else undefined setcf) (λ cf =>
    (λ setof => if count == 1 then setof a.msb else undefined setof) (λ of =>
    { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next)))).All post ↔
    ∀ c, ({ s with status := (shrOut w a count).status s.status c }.set dst ((shrOut w a count).value c) p
      next).All post := by
  by_cases h0 : count = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, shrOut, ShiftOut.keepAll, ShiftOut.status, ShiftOut.value, FlagOut.val,
      Option.getD]
    exact (forall_const _).symm
  · simp only [h0, beq_iff_eq, ite_false, Effects.All, shrOut, ShiftOut.ofResult, ShiftOut.status, ShiftOut.value,
      FlagOut.val, Option.getD, ShiftOut.forall_iff, StatusFlags.from_result]
    by_cases hlt : count < w.bits <;> by_cases h1 : count = 1 <;> (try simp only [h1] at hlt ⊢) <;>
      simp only [hlt, ite_true, ite_false, Effects.All, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true] <;>
      constructor <;> intro h <;> intros <;>
      first | exact h _ | exact h _ _ | (apply h <;> exact default)

theorem shr_refine (w : Width) (a : BitVec w.bits) (n : Nat) (c : Choice w.bits) : ∃ c',
    (shrOut w a n).value c' = (shrSpecOut w a n).value c ∧
      ∀ f, (shrOut w a n).status f c' = (shrSpecOut w a n).status f c := by
  refine ⟨{ c with cf := a.getLsbD (n - 1) }, ?_, fun f => ?_⟩
  · simp only [shrOut, shrSpecOut]; split <;> rfl
  · simp only [shrOut, shrSpecOut]
    split
    · rfl
    · by_cases h : n < w.bits <;> simp [h, ShiftOut.status, ShiftOut.ofResult, FlagOut.val]

theorem shr_exact (w : Width) (a : BitVec w.bits) (x : BitVec 8) (hw : w = .W32 ∨ w = .W64) :
    shrOut w a (maskCount w x) = shrSpecOut w a (maskCount w x) := by
  simp only [shrOut, shrSpecOut, maskCount_lt_wide w hw x, ite_true]

def Shift.shr : Shift where
  op := .shr
  digit := 5
  kop := .shr
  body w dst s p next a count :=
    if count == 0 then s.set dst a p next else
    let v := a.ushiftRight count
    undefined (λ af =>
    (λ setcf => if count < w.bits then setcf (a.getLsbD (count-1)) else undefined setcf) (λ cf =>
    (λ setof => if count == 1 then setof a.msb else undefined setof) (λ of =>
    { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next)))
  interp_eq _ _ _ _ _ _ _ := rfl
  instr := Instr_SHR
  ok _ := True
  out w a _ n := shrSpecOut w a n
  spec w _ x cnt σ P := Instr_SHR_run w x cnt σ P
  kout w a _ n := shrOut w a n
  body_all w dst s p next a n post := shr_body_all w dst s p next a n post
  krefine w a _ n c := shr_refine w a n c
  kexact _ w _ _ a _ x h := shr_exact w a x (wide_of_shr_precise h)
  e_rv1 := rfl
  e_rvcl := rfl
  e_rvi := rfl
  f_rv1 := rfl
  f_rvcl := rfl
  f_rvi := rfl
  rows_eq _ _ _ _ := rfl

/-- A loop of single-bit arithmetic right shifts. -/
theorem sar_loop (n : Nat) (g : Bits × Bits → Bits × Bits)
    (hg : ∀ (y : BitVec n) cf, g (⟨n, y⟩, cf) = (⟨n, y.sshiftRight 1⟩, ⟨1, BitVec.ofBool (y.getLsbD 0)⟩))
    (l : List Int) (y : BitVec n) (cf : Bits) :
    l.foldl (fun s _ => g s) ((⟨n, y⟩ : Bits), cf) =
      (⟨n, y.sshiftRight l.length⟩,
        if l = [] then cf else ⟨1, BitVec.ofBool ((y.sshiftRight (l.length - 1)).getLsbD 0)⟩) := by
  induction l generalizing y cf with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, hg, ih]
    simp only [List.length_cons, reduceCtorEq, ite_false, ← BitVec.sshiftRight_add]
    cases l with
    | nil => simp
    | cons b l => simp [Nat.add_comm]

/-- Kraken's `sar`. -/
def sarOut (w : Width) (a : BitVec w.bits) (count : Nat) : ShiftOut w.bits :=
  if count == 0 then .keepAll a else
  .ofResult (a.sshiftRight count) (.set ((a.sshiftRight (count - 1)).getLsbD 0))
    (if count == 1 then .set false else .undef)

theorem Instr_SAR_run (w : Width) (x : BitVec w.bits) (cnt : BitVec 8) (σ : St)
    (P : Bits × St → Prop) :
    ((Instr_SAR w.bits ⟨w.bits, x⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (sarOut w x (maskCount w cnt)).value c⟩,
        { σ with rflags := (sarOut w x (maskCount w cnt)).rflags σ.rflags c }) := by
  simp only [Instr_SAR, count_eq]
  generalize hk : maskCount w cnt = k
  have hn : 0 < w.bits := by cases w <;> decide
  by_cases hk0 : k = 0
  · subst hk0
    simp only [IsaEq.eq_decide, Int.cast_ofNat_Int, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
      run_pure, Outcome.All, sarOut, beq_self_eq_true, ite_true, ShiftOut.rflags_keepAll]
    exact (forall_const _).symm
  · simp only [IsaEq.eq_decide, Int.natCast_eq_zero, hk0, decide_false, Bool.not_false, ite_true, run_bind, run_RFLAGS,
      Outcome.bind, RFLAGS_Type.CF, run_forIn_pure]
    have hg : ∀ (y : BitVec w.bits) (cf : Bits),
        (Isa.Shift_Right_Arithmetic (⟨w.bits, y⟩ : Bits) 1, Sliceable.slice (⟨w.bits, y⟩ : Bits) 0 1) =
          ((⟨w.bits, y.sshiftRight 1⟩ : Bits), (⟨1, BitVec.ofBool (y.getLsbD 0)⟩ : Bits)) := by
      intro y _
      rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, slice_bit]
      rfl
    have hL : (Isa.intRange 0 ((k : Int) - 1)).length = k := by rw [shift_intRange_length _ (by omega)]; simp
    have hL0 : Isa.intRange 0 ((k : Int) - 1) ≠ [] := by intro h; rw [h] at hL; simp at hL; omega
    rw [sar_loop w.bits _ hg, hL]
    simp only [hL0, ite_false]
    have hw1 : ((w.bits : Int) - 1) = ((w.bits - 1 : Nat) : Int) := by omega
    simp only [hw1, slice_bit]
    have hc : decide ((k : Int) = 1) = decide (k = 1) := by simp only [decide_eq_decide]; omega
    simp only [hc, Isa.unspec, bit_eq, Isa.Is_Zero,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, parity_slice]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
    by_cases h1 : k = 1
    · subst h1
      simp only [decide_true, ite_true, Bool.false_eq_true, ite_false, run_bind, run_RFLAGS,
        Outcome.bind, run_lift_ok, run_pure, liftM, run_lift_unspec1, setSlice_bit, run_RFLAGS_write, Outcome.All,
        BitVec.getLsbD_ofBool, setWidth_one, Bool.true_and, Isa.bv]
      simp only [ShiftOut.forall_iff, forall_bv1, sarOut, ShiftOut.value, ShiftOut.rflags, ShiftOut.ofResult,
        FlagOut.val, Option.getD, hk0, ite_true, ite_false, beq_iff_eq, Nat.sub_self]
      simp [setStatus, BitVec.msb_eq_getLsbD_last, forall_const, BitVec.take, extractLsb'_zero]
    · simp only [decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, run_bind, run_RFLAGS,
        Outcome.bind, run_lift_ok, run_pure, liftM, run_lift_unspec1, setSlice_bit, run_RFLAGS_write, Outcome.All,
        BitVec.getLsbD_ofBool, setWidth_one, Bool.true_and, h1]
      simp only [ShiftOut.forall_iff, forall_bv1, sarOut, ShiftOut.value, ShiftOut.rflags, ShiftOut.ofResult,
        FlagOut.val, Option.getD, hk0, ite_true, ite_false, beq_iff_eq, Nat.sub_self, h1]
      simp [setStatus, BitVec.msb_eq_getLsbD_last, forall_const, BitVec.take, extractLsb'_zero]

/-- Kraken's `sar` after reading `a` and the masked count. -/
theorem sar_body_all [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (count : Nat) (post : MachineState → Prop) :
    (if count == 0 then s.set dst a p next else
    let v := a.sshiftRight count
    let cf := (a.sshiftRight (count-1)).getLsbD 0
    undefined (λ af =>
    (λ setof => if count == 1 then setof false else undefined setof) (λ of =>
    { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next))).All post ↔
    ∀ c, ({ s with status := (sarOut w a count).status s.status c }.set dst ((sarOut w a count).value c) p
      next).All post := by
  by_cases h0 : count = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, sarOut, ShiftOut.keepAll, ShiftOut.status, ShiftOut.value, FlagOut.val,
      Option.getD]
    exact (forall_const _).symm
  · simp only [h0, beq_iff_eq, ite_false, Effects.All, sarOut, ShiftOut.ofResult, ShiftOut.status, ShiftOut.value,
      FlagOut.val, Option.getD, ShiftOut.forall_iff, StatusFlags.from_result]
    by_cases h1 : count = 1 <;> (try simp only [h1]) <;>
      simp only [ite_true, ite_false, Effects.All, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true] <;>
      constructor <;> intro h <;> intros <;>
      first | exact h _ | exact h _ _ | (apply h <;> exact default)

def Shift.sar : Shift where
  op := .sar
  digit := 7
  kop := .sar
  body w dst s p next a count :=
    if count == 0 then s.set dst a p next else
    let v := a.sshiftRight count
    let cf := (a.sshiftRight (count-1)).getLsbD 0
    undefined (λ af =>
    (λ setof => if count == 1 then setof false else undefined setof) (λ of =>
    { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next))
  interp_eq _ _ _ _ _ _ _ := rfl
  instr := Instr_SAR
  ok _ := True
  out w a _ n := sarOut w a n
  spec w _ x cnt σ P := Instr_SAR_run w x cnt σ P
  kout w a _ n := sarOut w a n
  body_all w dst s p next a n post := sar_body_all w dst s p next a n post
  krefine _ _ _ _ c := ⟨c, rfl, fun _ => rfl⟩
  kexact _ _ _ _ _ _ _ _ := rfl
  e_rv1 := rfl
  e_rvcl := rfl
  e_rvi := rfl
  f_rv1 := rfl
  f_rvcl := rfl
  f_rvi := rfl
  rows_eq _ _ _ _ := rfl


theorem rotL0 {n} (x : BitVec n) : x.rotateLeft 0 = x := by
  rw [BitVec.rotateLeft_def]; simp [BitVec.ushiftRight_eq_zero]

theorem rotR0 {n} (x : BitVec n) : x.rotateRight 0 = x := by
  rw [BitVec.rotateRight_def]; simp [BitVec.shiftLeft_eq_zero]

/-- Writing OF then CF is `setStatus` with the other flags unchanged. -/
theorem setStatus_co (r : BitVec 64) (c o : Bool) :
    setStatus r c (r.getLsbD 2) (r.getLsbD 4) (r.getLsbD 6) (r.getLsbD 7) o = setFlag 0 c (setFlag 11 o r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  simp only [setStatus, getLsbD_setFlag 0 j (by decide), getLsbD_setFlag 2 j (by decide),
    getLsbD_setFlag 4 j (by decide), getLsbD_setFlag 6 j (by decide), getLsbD_setFlag 7 j (by decide),
    getLsbD_setFlag 11 j (by decide)]
  repeat' split
  all_goals first | (subst_vars; rfl) | rfl | omega

theorem rotl1_lsb {n} (x : BitVec n) (hn : 1 < n) : (x.rotateLeft 1).getLsbD 0 = x.msb := by
  rw [BitVec.getLsbD_rotateLeft, BitVec.msb_eq_getLsbD_last, Nat.mod_eq_of_lt hn]; simp

theorem rotr1_bit {n} (x : BitVec n) (hn : 1 < n) : (x.rotateRight 1).getLsbD (n - 2) = x.msb := by
  rw [BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last, Nat.mod_eq_of_lt hn]
  simp only [show n - 2 < n - 1 by omega, ite_true]; congr 1; omega

/-- Kraken's `rol`. -/
def rolOut (w : Width) (a : BitVec w.bits) (count : Nat) : ShiftOut w.bits :=
  if count == 0 then .keepAll a else
  ⟨some (a.rotateLeft count), .set ((a.rotateLeft count).getLsbD 0), .keep, .keep, .keep, .keep,
    if count == 1 then .set ((a.rotateLeft count).msb != a.msb) else .undef⟩

theorem Instr_ROL_run (w : Width) (x : BitVec w.bits) (cnt : BitVec 8) (σ : St)
    (P : Bits × St → Prop) :
    ((Instr_ROL w.bits ⟨w.bits, x⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (rolOut w x (maskCount w cnt)).value c⟩,
        { σ with rflags := (rolOut w x (maskCount w cnt)).rflags σ.rflags c }) := by
  have hc : (if decide ((w.bits : Int) = 64) = true then Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 6)
      else Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 5)) = (maskCount w cnt : Int) := by
    rw [← count_eq w cnt]; simp only [IsaEq.eq_decide]; split <;> rfl
  simp only [Instr_ROL, IsaEq.eq_decide, hc]
  generalize maskCount w cnt = k
  have hn : 0 < w.bits := by cases w <;> decide
  have hm : Isa.mod (k : Int) (w.bits : Int) = .ok ((k % w.bits : Nat) : Int) := by
    simp only [Isa.mod]; rw [ite_eq_left_iff.mpr (by omega)]; rfl
  have hr : Isa.Rotate_Left ⟨w.bits, x⟩ ((k % w.bits : Nat) : Int) = ⟨w.bits, x.rotateLeft k⟩ := by
    simp only [Isa.Rotate_Left, checked, show (0 : Int) ≤ ((k % w.bits : Nat) : Int) by omega, Int.toNat_natCast,
      BitVec.rotateLeft_mod_eq_rotateLeft]
  have hw1 : ((w.bits : Int) - 1) = ((w.bits - 1 : Nat) : Int) := by omega
  simp only [hm, hr, liftM, run_bind, run_lift_ok, Outcome.bind, hw1, slice_bit,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
  have hc1 : decide ((k : Int) = 1) = decide (k = 1) := by simp only [decide_eq_decide]; omega
  have hc0 : decide ((k : Int) = ((0 : Nat) : Int)) = decide (k = 0) := by simp only [decide_eq_decide]; omega
  simp only [hc1, hc0, Isa.unspec, Logic.xor, Bits.xor, Bits.same, RFLAGS_Type.set_OF, RFLAGS_Type.set_CF,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [show decide ((0 : Nat) = 1) = false from rfl, decide_true, Bool.not_true, Bool.false_eq_true,
      ite_false, run_pure, Outcome.All, rolOut, beq_self_eq_true, ite_true, ShiftOut.rflags_keepAll, rotL0]
    simp only [ShiftOut.value, ShiftOut.keepAll, Option.getD]
    exact (forall_const _).symm
  by_cases h1 : k = 1
  · subst h1
    simp only [checked, beq_self_eq_true, ite_true, decide_true, run_bind, run_RFLAGS, Outcome.bind, run_pure, setSlice_bit,
      run_RFLAGS_write, Outcome.All, BitVec.getLsbD_ofBool, BitVec.getLsbD_xor, setWidth_one, Bool.true_and]
    simp only [ShiftOut.forall_iff, rolOut, ShiftOut.value, ShiftOut.rflags,
      FlagOut.val, Option.getD, ite_true, ite_false, beq_iff_eq, hk0]
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit]
    simp only [setStatus_co, run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool, forall_const]
    have hn1 : 1 < w.bits := by cases w <;> decide
    rw [rotl1_lsb x hn1, ← BitVec.msb_eq_getLsbD_last]
    simp only [decide_true, Bool.true_and]
  · simp only [decide_true, decide_false, hk0, h1, ite_true, ite_false, Bool.not_false, Bool.false_eq_true,
      checked, beq_self_eq_true, run_bind, run_RFLAGS, Outcome.bind, run_pure, run_lift_unspec1, setSlice_bit,
      run_RFLAGS_write, Outcome.All, BitVec.getLsbD_ofBool, setWidth_one, Bool.true_and]
    simp only [ShiftOut.forall_iff, forall_bv1, rolOut, ShiftOut.value, ShiftOut.rflags,
      FlagOut.val, Option.getD, ite_true, ite_false, beq_iff_eq, hk0, h1]
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
    simp only [setStatus_co, setSlice_bit, run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool,
      forall_const]
    simp only [decide_true, Bool.true_and]

/-- Kraken's `ror`. -/
def rorOut (w : Width) (a : BitVec w.bits) (count : Nat) : ShiftOut w.bits :=
  if count == 0 then .keepAll a else
  ⟨some (a.rotateRight count), .set (a.rotateRight count).msb, .keep, .keep, .keep, .keep,
    if count == 1 then .set ((a.rotateRight count).msb != a.msb) else .undef⟩

theorem Instr_ROR_run (w : Width) (x : BitVec w.bits) (cnt : BitVec 8) (σ : St)
    (P : Bits × St → Prop) :
    ((Instr_ROR w.bits ⟨w.bits, x⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (rorOut w x (maskCount w cnt)).value c⟩,
        { σ with rflags := (rorOut w x (maskCount w cnt)).rflags σ.rflags c }) := by
  have hc : (if decide ((w.bits : Int) = 64) = true then Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 6)
      else Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 5)) = (maskCount w cnt : Int) := by
    rw [← count_eq w cnt]; simp only [IsaEq.eq_decide]; split <;> rfl
  simp only [Instr_ROR, IsaEq.eq_decide, hc]
  generalize maskCount w cnt = k
  have hn : 0 < w.bits := by cases w <;> decide
  have hm : Isa.mod (k : Int) (w.bits : Int) = .ok ((k % w.bits : Nat) : Int) := by
    simp only [Isa.mod]; rw [ite_eq_left_iff.mpr (by omega)]; rfl
  have hr : Isa.Rotate_Right ⟨w.bits, x⟩ ((k % w.bits : Nat) : Int) = ⟨w.bits, x.rotateRight k⟩ := by
    simp only [Isa.Rotate_Right, checked, show (0 : Int) ≤ ((k % w.bits : Nat) : Int) by omega, Int.toNat_natCast,
      BitVec.rotateRight_mod_eq_rotateRight]
  have hw1 : ((w.bits : Int) - 1) = ((w.bits - 1 : Nat) : Int) := by omega
  simp only [hm, hr, liftM, run_bind, run_lift_ok, Outcome.bind, hw1, slice_bit,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
  have hc1 : decide ((k : Int) = 1) = decide (k = 1) := by simp only [decide_eq_decide]; omega
  have hc0 : decide ((k : Int) = ((0 : Nat) : Int)) = decide (k = 0) := by simp only [decide_eq_decide]; omega
  simp only [hc1, hc0, Isa.unspec, Logic.xor, Bits.xor, Bits.same, RFLAGS_Type.set_OF, RFLAGS_Type.set_CF,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [show decide ((0 : Nat) = 1) = false from rfl, decide_true, Bool.not_true, Bool.false_eq_true,
      ite_false, run_pure, Outcome.All, rorOut, beq_self_eq_true, ite_true, ShiftOut.rflags_keepAll, rotR0]
    simp only [ShiftOut.value, ShiftOut.keepAll, Option.getD]
    exact (forall_const _).symm
  by_cases h1 : k = 1
  · subst h1
    simp only [checked, beq_self_eq_true, ite_true, decide_true, run_bind, run_RFLAGS, Outcome.bind, run_pure, setSlice_bit,
      run_RFLAGS_write, Outcome.All, BitVec.getLsbD_ofBool, BitVec.getLsbD_xor, setWidth_one, Bool.true_and]
    simp only [ShiftOut.forall_iff, rorOut, ShiftOut.value, ShiftOut.rflags,
      FlagOut.val, Option.getD, ite_true, ite_false, beq_iff_eq, hk0]
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit]
    simp only [setStatus_co, run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool, forall_const]
    have hn1 : 1 < w.bits := by cases w <;> decide
    have hw2 : ((w.bits : Int) - 2) = ((w.bits - 2 : Nat) : Int) := by omega
    rw [hw2, slice_bit, rotr1_bit x hn1, ← BitVec.msb_eq_getLsbD_last]
    simp only [decide_true, Bool.true_and, setWidth_one, BitVec.getLsbD_ofBool]
  · simp only [decide_true, decide_false, hk0, h1, ite_true, ite_false, Bool.not_false, Bool.false_eq_true,
      checked, beq_self_eq_true, run_bind, run_RFLAGS, Outcome.bind, run_pure, run_lift_unspec1, setSlice_bit,
      run_RFLAGS_write, Outcome.All, BitVec.getLsbD_ofBool, setWidth_one, Bool.true_and]
    simp only [ShiftOut.forall_iff, forall_bv1, rorOut, ShiftOut.value, ShiftOut.rflags,
      FlagOut.val, Option.getD, ite_true, ite_false, beq_iff_eq, hk0, h1]
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
    simp only [setStatus_co, setSlice_bit, run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool,
      forall_const]
    simp only [decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]

/-- Kraken's `rol` after reading `a` and the masked count. -/
theorem rol_body_all [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (count : Nat) (post : MachineState → Prop) :
    (if count == 0 then s.set dst a p next else
    let v := a.rotateLeft count
    let cf := v.getLsbD 0
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next)).All post ↔
    ∀ c, ({ s with status := (rolOut w a count).status s.status c }.set dst ((rolOut w a count).value c) p
      next).All post := by
  by_cases h0 : count = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, rolOut, ShiftOut.keepAll, ShiftOut.status, ShiftOut.value, FlagOut.val,
      Option.getD]
    exact (forall_const _).symm
  · simp only [h0, beq_iff_eq, ite_false, rolOut, ShiftOut.status, ShiftOut.value,
      FlagOut.val, Option.getD, ShiftOut.forall_iff]
    by_cases h1 : count = 1 <;> (try simp only [h1]) <;>
      simp only [ite_true, ite_false, Effects.All, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true] <;>
      constructor <;> intro h <;> intros <;>
      first | exact h _ | exact h _ _ | (apply h <;> exact default)

def Shift.rol : Shift where
  op := .rol
  digit := 0
  kop := .rol
  body w dst s p next a count :=
    if count == 0 then s.set dst a p next else
    let v := a.rotateLeft count
    let cf := v.getLsbD 0
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next)
  interp_eq _ _ _ _ _ _ _ := rfl
  instr := Instr_ROL
  ok _ := True
  out w a _ n := rolOut w a n
  spec w _ x cnt σ P := Instr_ROL_run w x cnt σ P
  kout w a _ n := rolOut w a n
  body_all w dst s p next a n post := rol_body_all w dst s p next a n post
  krefine _ _ _ _ c := ⟨c, rfl, fun _ => rfl⟩
  kexact _ _ _ _ _ _ _ _ := rfl
  e_rv1 := rfl
  e_rvcl := rfl
  e_rvi := rfl
  f_rv1 := rfl
  f_rvcl := rfl
  f_rvi := rfl
  rows_eq _ _ _ _ := rfl

/-- Kraken's `ror` after reading `a` and the masked count. -/
theorem ror_body_all [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (count : Nat) (post : MachineState → Prop) :
    (if count == 0 then s.set dst a p next else
    let v := a.rotateRight count
    let cf := v.msb
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next)).All post ↔
    ∀ c, ({ s with status := (rorOut w a count).status s.status c }.set dst ((rorOut w a count).value c) p
      next).All post := by
  by_cases h0 : count = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, rorOut, ShiftOut.keepAll, ShiftOut.status, ShiftOut.value, FlagOut.val,
      Option.getD]
    exact (forall_const _).symm
  · simp only [h0, beq_iff_eq, ite_false, rorOut, ShiftOut.status, ShiftOut.value,
      FlagOut.val, Option.getD, ShiftOut.forall_iff]
    by_cases h1 : count = 1 <;> (try simp only [h1]) <;>
      simp only [ite_true, ite_false, Effects.All, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true] <;>
      constructor <;> intro h <;> intros <;>
      first | exact h _ | exact h _ _ | (apply h <;> exact default)

def Shift.ror : Shift where
  op := .ror
  digit := 1
  kop := .ror
  body w dst s p next a count :=
    if count == 0 then s.set dst a p next else
    let v := a.rotateRight count
    let cf := v.msb
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next)
  interp_eq _ _ _ _ _ _ _ := rfl
  instr := Instr_ROR
  ok _ := True
  out w a _ n := rorOut w a n
  spec w _ x cnt σ P := Instr_ROR_run w x cnt σ P
  kout w a _ n := rorOut w a n
  body_all w dst s p next a n post := ror_body_all w dst s p next a n post
  krefine _ _ _ _ c := ⟨c, rfl, fun _ => rfl⟩
  kexact _ _ _ _ _ _ _ _ := rfl
  e_rv1 := rfl
  e_rvcl := rfl
  e_rvi := rfl
  f_rv1 := rfl
  f_rvcl := rfl
  f_rvi := rfl
  rows_eq _ _ _ _ := rfl

alu_form shMV1 from Form.SHL_MEMv_ONE_D1r4 over Instr_SHL
alu_form shMVcl from Form.SHL_MEMv_CL_D3r4 over Instr_SHL
alu_form shMVi from Form.SHL_MEMv_IMMb_C1r4 over Instr_SHL

/-- The memory forms of a `Shift`'s operation. -/
structure ShiftMem (S : Shift) : Prop where
  e_mv1 : S.op.one.mv.encoding = aluEnc 0xD1 (some (some S.digit)) true false
  e_mvcl : S.op.cl.mv.encoding = aluEnc 0xD3 (some (some S.digit)) true false
  e_mvi : S.op.imm.mv.encoding = aluEnc 0xC1 (some (some S.digit)) true false
  f_mv1 : S.op.one.mv.run = shMV1 S.instr
  f_mvcl : S.op.cl.mv.run = shMVcl S.instr
  f_mvi : S.op.imm.mv.run = shMVi S.instr
  scope_eq : ∀ (w : Width) (dst : Dst w) cnt, (Instr.regular .W64 w (S.kop dst cnt)).inScope = dst.inScope
  enc_eq : ∀ (w : Width) (dst : Dst w) cnt val, (Instr.regular .W64 w (S.kop dst cnt)).isEncodable val =
    (dst.ok val && rexOk w dst.needsRex dst.isHigh &&
      (match cnt with
        | .cl => true
        | .imm8 c => match val c with | some v => -128 ≤ v.toInt ∧ v.toInt < 256 | none => false))
  /-- At a 32-bit address size: in scope with a memory operand naming a register, and encodable as
  at 64 bits. -/
  scope32_eq : ∀ (w : Width) (dst : Dst w) cnt, (Instr.regular .W32 w (S.kop dst cnt)).inScope = memInScope32 dst.mem?
  enc32_eq : ∀ (w : Width) (dst : Dst w) cnt val,
    (Instr.regular .W32 w (S.kop dst cnt)).isEncodable val = (Instr.regular .W64 w (S.kop dst cnt)).isEncodable val

/-- `shiftRows` without a `67` is `shiftRows`. -/
theorem shiftRows_withAsz_false (op : ShiftOp) (val : Val) (w : Width) (dst : Dst w) (cnt : ShiftCountExpr) :
    (shiftRows op val w dst cnt).map (·.withAsz false) = shiftRows op val w dst cnt := by
  unfold shiftRows
  cases cnt with
  | cl => rfl
  | imm8 c =>
    dsimp only
    split
    · split
      · rw [List.map_cons]
        congr 1
        split <;> rfl
      · rfl
    · rfl

/-- `encode_mem_rowA`'s bound on the prefixes, for a row with a one-byte immediate. -/
theorem imm1_len_le (a o : Bool) (ib : List UInt8) (h : ib.length = 1) : a.toNat + o.toNat + ib.length ≤ 5 := by
  rw [h]; cases a <;> cases o <;> decide

namespace Shift
variable (S : Shift)

/-- Kraken's state after a shift of memory at `addr`. -/
def KM (w : Width) (addr : BitVec 64) (o : ShiftOut w.bits) (s : MachineData) (pc : Int64) (c : Choice w.bits) :
    MachineState :=
  ⟨{ s with dmem := Mem.storeInt s.dmem addr w.bytes (o.value c).toInt, status := o.status s.status c }, pc⟩

theorem KM_congr (w : Width) (addr : BitVec 64) (s : MachineData) (pc : Int64) :
    ∀ (o o' : ShiftOut w.bits) c c', o.value c = o'.value c' → (∀ f, o.status f c = o'.status f c') →
      KM w addr o s pc c = KM w addr o' s pc c' := by
  intro o o' c c' hv hs; simp only [KM, hv, hs]

theorem body_mem [Labels] (aw w : Width) (m : AddrExpr) (s : MachineData) (p : Std.Rco Int64) (d : Int64)
    (hd : m.disp.value p = some d) (a : BitVec w.bits) (n : Nat) (i : Int)
    (hload : Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes = some i)
    (post : MachineState → Prop) :
    (@S.body _ ⟨aw⟩ w (.mem m) s p (fun s' => .done ⟨s', p.upper⟩) a n).All post ↔
    ∀ c, post (KM w (memAddrA aw s.regs.get64 p.upper.toBitVec m d) (S.kout w a s.status.cf n) s p.upper c) := by
  rw [@body_all S _ ⟨aw⟩]
  apply forall_congr'; intro c
  simp only [MachineData.set, MachineData.store]
  simp only [interp_addrA hd, Effects.All_require_write_access, zeroExtend_memAddr,
    BitVec.truncate_eq_setWidth, hload, Effects.All]
  rfl

theorem interp_mcl [Labels] (aw w : Width) (m : AddrExpr) (s : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.value p = some d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (S.kop (.mem m) .cl)) s p).All post ↔
    ∃ i, Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      ∀ c, post (KM w (memAddrA aw s.regs.get64 p.upper.toBitVec m d)
        (S.kout w (BitVec.ofInt w.bits i) s.status.cf (maskCount w (s.regs.rcx.toBitVec.take 8))) s p.upper c) := by
  simp only [Kraken.run, Instr.interp, Effects.All]
  rw [@interp_eq S _ ⟨aw⟩]
  simp only [RegOrMem.interp, MachineData.load]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases h : Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    exact S.body_mem aw w m s p d hd _ _ i h post

theorem interp_mi [Labels] (aw w : Width) (m : AddrExpr) (k : ConstExpr) (s : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.value p = some d) {v : Int64} (hv : k.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (S.kop (.mem m) (.imm8 k))) s p).All post ↔
    ∃ i, Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      ∀ c, post (KM w (memAddrA aw s.regs.get64 p.upper.toBitVec m d)
        (S.kout w (BitVec.ofInt w.bits i) s.status.cf (maskCount w (v.toBitVec.take 8))) s p.upper c) := by
  simp only [Kraken.run, Instr.interp, Effects.All]
  rw [@interp_eq S _ ⟨aw⟩]
  simp only [RegOrMem.interp, MachineData.load]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases h : Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left', ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
      interp!_of_value hv]
    exact S.body_mem aw w m s p d hd _ _ i h post

/-- What a shift of memory does once memory has been read. -/
def memTail (w : Width) (seg : Segment) (addr nip : BitVec 64) (src2 src1 : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← S.instr (w.bits : Int) src1 src2
  Logical_Mem_Write seg ⟨64, addr⟩ r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem MVcl_step (hM : ShiftMem S) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, S.digit, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64)
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (S.op.cl.mv.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (S.memTail w seg addr nip ⟨8, (σ.gpr 1).setWidth 8⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  rw [hM.f_mvcl]
  delta shMVcl
  simp only [step, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, CL_run, hH, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false,
    Outcome.bind_assoc, memTail, run_bind]
  rfl

theorem MV1_step (hM : ShiftMem S) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, S.digit, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64)
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (S.op.one.mv.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (S.memTail w seg addr nip ⟨8, 1#8⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  rw [hM.f_mv1]
  delta shMV1
  simp only [step, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false,
    Outcome.bind_assoc, memTail, run_bind, Isa.bv]

theorem MVi_step (hM : ShiftMem S) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, S.digit, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip upper : BitVec 64)
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (S.op.imm.mv.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (S.memTail w seg addr upper ⟨8, x⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  rw [hM.f_mvi]
  delta shMVi
  simp only [step, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hip, hH, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false,
    Outcome.bind_assoc, memTail, run_bind]

/-- The spec's state after a shift of memory at `addr`. -/
def memPost (w : Width) (addr : BitVec 64) (o : ShiftOut w.bits) (σ : St) (nip : BitVec 64) (c : Choice w.bits) : St :=
  { σ with
    mem := σ.mem.storeBytes addr (wbytes w.bytes (o.value c))
    rflags := o.rflags σ.rflags c
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem memTail_run (w : Width) (hok : S.ok w) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg)
    (addr nip : BitVec 64) (cnt : BitVec 8) (i : Int) (hload : Mem.loadInt dmem addr w.bytes = some i) :
    ((S.memTail w seg addr nip ⟨8, cnt⟩ ⟨w.bits, BitVec.ofInt w.bits i⟩).run (resetStep σ)).PicksAll
      fun c => ((), memPost w addr (S.O w (BitVec.ofInt w.bits i) σ cnt) σ nip c) := by
  intro P
  have hσ := Inv_resetStep σ h
  simp only [memTail, run_bind, run_Next_IP_write, Outcome.bind, Outcome.All_bind]
  rw [S.spec w hok]
  apply forall_congr'; intro c
  refine (Outcome.Det.all (Logical_Mem_Write_det_w w _ ?_ dmem ?_ hlow seg hseg addr i hload _) _).trans ?_
  · exact hσ.congr rfl (by simp only [ShiftOut.rflags, setStatus_ac])
  · exact hm
  simp only [Outcome.bind, run_Branch_Taken, run_bind, Bool.false_eq_true, ite_false, run_Next_IP, run_RIP_write,
    Outcome.All]
  rfl

theorem mem_rel (w : Width) (addr : BitVec 64) (o : ShiftOut w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (i : Int)
    (hload : Mem.loadInt s.dmem addr w.bytes = some i) (c : Choice w.bits) :
    Inv (memPost w addr o σ pc.toBitVec c) ∧ Rel (KM w addr o s pc c) (memPost w addr o σ pc.toBitVec c) := by
  constructor
  · exact hinv.congr rfl (by simp only [memPost, ShiftOut.rflags]; rw [setStatus_ac])
  · obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
    have hmem : (memPost w addr o σ pc.toBitVec c).mem = (KM w addr o s pc c).data.dmem := by
      simp only [memPost, KM, Mem.storeInt, hm, wbytes_eq_w]
    refine { hrel with flags := ?_, df := ?_, pc := rfl, mem := hmem, memLow := ?_ }
    · simp only [KM, memPost, ShiftOut.flagsOf_rflags]
      rw [hfl]
    · simp only [memPost, ShiftOut.rflags]; rw [setStatus_df]; exact hdf
    · rw [← hmem]
      simp only [memPost]
      rw [hm]
      exact low_storeBytes s.dmem hlow addr w.bytes i hload _ (by simp [wbytes])

/-- The rows of a shift of memory at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem mem_rows {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (cnt : ShiftCountExpr) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (S.kop (.mem m) cnt)) val) :
    r ∈ (shiftRows S.op val w (.mem m) cnt).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [S.rows32_eq] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [S.rows_eq, ← shiftRows_withAsz_false] at hr; exact hr

theorem encode_mcl (hM : ShiftMem S) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc) (he : encode (.regular aw w (S.kop (.mem m) .cl)) choice val = some e) :
    e.form = S.op.cl.mv ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, S.digit, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := S.mem_rows haw w m _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [shiftRows, h8, isMem, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit S.digit) trivial m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, hM.e_mvcl, aluEnc, Place.ofRm], rfl⟩) e he
  refine ⟨by simp [hf, Row.withAsz, row, formRow], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm,
    by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id |
    simp [Row.withAsz, row, formRow, hM.e_mvcl, aluEnc, FormEncoding.sizeFor, Width.beq_eq]

theorem encode_mi (hM : ShiftMem S) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr)
    (k : ConstExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw w (S.kop (.mem m) (.imm8 k))) choice val = some e) :
    ∃ v, val k = some v ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, S.digit, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre ib : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 ∧
      ((e.form = S.op.imm.mv ∧ ib = leBytes 1 (v.toInt % 256).toNat) ∨
       (e.form = S.op.one.mv ∧ ib = [] ∧ v.toInt = 1)) := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := S.mem_rows haw w m _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [shiftRows, h8, isMem] at hr
  cases hv : val k with
  | none => simp [hv] at hr
  | some v =>
  refine ⟨v, rfl, ?_⟩
  simp only [hv] at hr
  have hos : ∀ f : FormName, ∀ op, f.encoding = aluEnc op (some (some S.digit)) true false →
      ∀ pl, ((row w f pl).withAsz a).operandSize = w.bits := by
    intro f op hf pl
    cases w <;> first | exact absurd hw id |
      simp [Row.withAsz, row, formRow, hf, aluEnc, FormEncoding.sizeFor, Width.beq_eq]
  split at hr
  · simp only [List.map_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
        encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit S.digit) trivial m
          (leBytes 1 (v.toInt % 256).toNat) (imm1_len_le _ _ _ (by simp [leBytes]))
          (Or.inr (by simp [Row.withAsz, row, formRow, FormName.digits, hM.e_mvi, aluEnc, Place.ofRm])) e he
      refine ⟨by rw [ho, hos _ _ hM.e_mvi], by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl, Place.regBits],
        by simp [hfl], by simp [hfl], pre, _, hpre, hb, h15, Or.inl ⟨by simp [hf, Row.withAsz, row, formRow], rfl⟩⟩
    · split at hr
      · rename_i hv1
        simp only [List.map_cons, List.map_nil, List.mem_singleton, List.not_mem_nil, or_false] at hr
        subst hr
        obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
          encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit S.digit) trivial m []
            (pre_len_le _ _)
            (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, hM.e_mv1, aluEnc, Place.ofRm], rfl⟩) e he
        refine ⟨by rw [ho, hos _ _ hM.e_mv1], by simp [hfl], wide, md, rm, b, x, tail, hm,
          by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, [], hpre, hb, h15,
          Or.inr ⟨by simp [hf, Row.withAsz, row, formRow], rfl, hv1⟩⟩
      · simp at hr
  · simp at hr

theorem mcl_matches (hM : ShiftMem S) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (hok : S.ok w)
    (m : AddrExpr) : MatchesSDM (.regular aw w (S.kop (.mem m) .cl)) := by
  refine matches_of_memSomeA (Choice w.bits) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    S.encode_mcl hM haw w hw m choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := S.MVcl_step hM w σ p.lower.toBitVec e md rm hrm ho haw hasz _ _ hEA
  have hcnt := rcx_take s₀ σ _ hrel
  refine ⟨_, w, seg, _, .Memory_Read_Modify_Write, _,
    fun i c => memPost w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (S.O w (BitVec.ofInt w.bits i) σ ((σ.gpr 1).setWidth 8)) σ p.upper.toBitVec c,
    fun i c => KM w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (S.O w (BitVec.ofInt w.bits i) σ ((σ.gpr 1).setWidth 8)) s₀ p.upper c,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, by simp only [Sdm.runAtA, hform]; exact hstep,
    fun post => ?_, fun i hload => ⟨S.memTail_run w hok σ hinv s₀.dmem hrel.mem
      hrel.memLow seg hseg _ _ _ i hload, fun c =>
      have hr := mem_rel w _ (S.O w (BitVec.ofInt w.bits i) σ ((σ.gpr 1).setWidth 8)) s₀ σ p.upper _ hinv hrel i hload c
      ⟨hr.1, rfl, hr.2⟩⟩⟩
  refine kpair_mem _ post _ _ ?_ (fun i => S.kmap (KM w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) · s₀ p.upper)
    (KM_congr w _ s₀ p.upper) _ _ _) _ (fun hni => funext fun i => funext fun c => by rw [S.kexact _ w _ _ _ _ _ hni])
  rw [S.interp_mcl aw w m s₀ p d hd, hcnt, ← hrel.cf]

theorem mi_matches (hM : ShiftMem S) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (hok : S.ok w)
    (m : AddrExpr) (k : ConstExpr) : MatchesSDM (.regular aw w (S.kop (.mem m) (.imm8 k))) := by
  refine matches_of_memSomeA (Choice w.bits) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, ib, hpre, hbytes, h15, hcase⟩ :=
    S.encode_mi hM haw w hw m k choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre ib hbytes h15
  rw [hpre] at hEA
  have hrip : σ.rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  have hplaced' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hhead : (pre ++ tail).length = pre.length + tail.length := List.length_append
  obtain ⟨seg, hseg, hstep⟩ : ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ (w.bits : Int)
          .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (S.memTail w seg (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) p.upper.toBitVec
            ⟨8, v.toBitVec.take 8⟩ r.1).run r.2 := by
    rcases hcase with ⟨hform, rfl⟩ | ⟨hform, rfl, hv1⟩
    · obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
      rw [hhead, hpre] at hf hup
      obtain ⟨seg, hseg, hs⟩ := S.MVi_step hM w σ _ e _ _ hrm ho haw hasz _ _ _ hEA hup.symm _ hf
      refine ⟨seg, hseg, ?_⟩
      simp only [Sdm.runAtA, hform]
      rw [hs, imm_byte]
    · have hup : p.lower.toBitVec + BitVec.ofNat 64 (e.ipOffset + tail.length) = p.upper.toBitVec := by
        rw [hplaced.len, hbytes, ← hpre]; simp
      rw [hup] at hEA
      obtain ⟨seg, hseg, hs⟩ := S.MV1_step hM w σ p.lower.toBitVec e md rm hrm ho haw hasz _ _ hEA
      refine ⟨seg, hseg, ?_⟩
      simp only [Sdm.runAtA, hform]
      rw [hs, take_one v hv1]
  refine ⟨_, w, seg, _, .Memory_Read_Modify_Write, _,
    fun i c => memPost w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (S.O w (BitVec.ofInt w.bits i) σ (v.toBitVec.take 8)) σ p.upper.toBitVec c,
    fun i c => KM w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (S.O w (BitVec.ofInt w.bits i) σ (v.toBitVec.take 8)) s₀ p.upper c,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep,
    fun post => ?_, fun i hload => ⟨S.memTail_run w hok σ hinv s₀.dmem hrel.mem
      hrel.memLow seg hseg _ _ _ i hload, fun c =>
      have hr := mem_rel w _ (S.O w (BitVec.ofInt w.bits i) σ (v.toBitVec.take 8)) s₀ σ p.upper _ hinv hrel i hload c
      ⟨hr.1, rfl, hr.2⟩⟩⟩
  refine kpair_mem _ post _ _ ?_ (fun i => S.kmap (KM w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) · s₀ p.upper)
    (KM_congr w _ s₀ p.upper) _ _ _) _ (fun hni => funext fun i => funext fun c => by rw [S.kexact _ w _ _ _ _ _ hni])
  rw [S.interp_mi aw w m k s₀ p d hd hv, ← hrel.cf]

theorem mcl_placeable (w : Width) (m : AddrExpr) :
    Placeable (.regular .W64 w (S.kop (.mem m) .cl)) :=
  placeable_of_one_row _ _ fun val => by rw [S.rows_eq]; rfl

theorem mi_placeable (hM : ShiftMem S) (w : Width) (hw : Wide w) (m : AddrExpr) (k : ConstExpr) :
    Placeable (.regular .W64 w (S.kop (.mem m) (.imm8 k))) := by
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  refine placeable_of_row _ (row w S.op.imm.mv [.ofRm (RegOrMem.mem (w := w) m), .imm (leBytes 1 0)])
    fun val hp => ?_
  obtain ⟨r, hr, hs⟩ := exists_row _ val hp
  rw [S.rows_eq] at hr ⊢
  simp only [shiftRows, h8, isMem] at hr ⊢
  cases hv : val k with
  | none => simp [hv] at hr
  | some v =>
  simp only [hv] at hr ⊢
  split at hr
  · rw [if_pos ‹_›]
    refine ⟨row w S.op.imm.mv [.ofRm (RegOrMem.mem (w := w) m), .imm (leBytes 1 (v.toInt % 256).toNat)],
      List.mem_cons_self .., ⟨rfl, rfl, rfl, Places.Like.append_left
      (.cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil)) _⟩, ?_⟩
    rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
    rw [hM.scope_eq, hM.enc_eq] at hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨hs, ⟨hmok, -⟩, -⟩ := hp
    simp [hs, hmok, RegOrMem.isHigh]
  · simp at hr

end Shift
theorem ShiftMem.shl : ShiftMem Shift.shl :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem ShiftMem.shr : ShiftMem Shift.shr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem ShiftMem.sar : ShiftMem Shift.sar :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem ShiftMem.rol : ShiftMem Shift.rol :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem ShiftMem.ror : ShiftMem Shift.ror :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ## 8-bit forms -/

alu_form sh8R1 from Form.SHL_GPR8_ONE_D0r4 over Instr_SHL
alu_form sh8Rcl from Form.SHL_GPR8_CL_D2r4 over Instr_SHL
alu_form sh8Ri from Form.SHL_GPR8_IMMb_C0r4 over Instr_SHL
alu_form sh8M1 from Form.SHL_MEMb_ONE_D0r4 over Instr_SHL
alu_form sh8Mcl from Form.SHL_MEMb_CL_D2r4 over Instr_SHL
alu_form sh8Mi from Form.SHL_MEMb_IMMb_C0r4 over Instr_SHL

/-- The 8-bit forms of a `Shift`'s operation. -/
structure Shift8 (S : Shift) : Prop where
  e_r81 : S.op.one.r8.encoding = aluEnc 0xD0 (some (some S.digit)) false true
  e_r8cl : S.op.cl.r8.encoding = aluEnc 0xD2 (some (some S.digit)) false true
  e_r8i : S.op.imm.r8.encoding = aluEnc 0xC0 (some (some S.digit)) false true
  e_m81 : S.op.one.m8.encoding = aluEnc 0xD0 (some (some S.digit)) true true
  e_m8cl : S.op.cl.m8.encoding = aluEnc 0xD2 (some (some S.digit)) true true
  e_m8i : S.op.imm.m8.encoding = aluEnc 0xC0 (some (some S.digit)) true true
  f_r81 : S.op.one.r8.run = sh8R1 S.instr
  f_r8cl : S.op.cl.r8.run = sh8Rcl S.instr
  f_r8i : S.op.imm.r8.run = sh8Ri S.instr
  f_m81 : S.op.one.m8.run = sh8M1 S.instr
  f_m8cl : S.op.cl.m8.run = sh8Mcl S.instr
  f_m8i : S.op.imm.m8.run = sh8Mi S.instr

namespace Shift
variable (S : Shift)

/-- The spec's state after an 8-bit shift of register `d`, whose value is `regs.get d`. -/
def post8 (d : Reg .W8) (o : ShiftOut 8) (regs : Reg64s) (σ : St) (nip : BitVec 64) (c : Choice 8) : St :=
  { σ with
    gpr := update σ.gpr d.base.fin ((regs.set d (o.value c)).get64 d.base)
    rflags := o.rflags σ.rflags c
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after an 8-bit shift of register `d`. -/
def K8 (d : Reg .W8) (o : ShiftOut 8) (s : MachineData) (pc : Int64) (c : Choice 8) : MachineState :=
  ⟨{ s with regs := s.regs.set d (o.value c), status := o.status s.status c }, pc⟩

theorem K8_congr (d : Reg .W8) (s : MachineData) (pc : Int64) :
    ∀ (o o' : ShiftOut 8) c c', o.value c = o'.value c' → (∀ f, o.status f c = o'.status f c') →
      K8 d o s pc c = K8 d o' s pc c' := by
  intro o o' c c' hv hs; simp only [K8, hv, hs]

theorem R8cl_all (h8 : Shift8 S) (hok : S.ok .W8) (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, S.digit, (regNum d).1 % 8)) (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false) (P : Unit × St → Prop) :
    ((step (S.op.cl.r8.run (e.decode pc σ.ds))).run σ).All P ↔
      ∀ c, P ((), post8 d (S.O .W8 (regs.get d) σ ((σ.gpr 1).setWidth 8)) regs σ
        (pc + BitVec.ofNat 64 e.ipOffset) c) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  rw [h8.f_r8cl]
  delta sh8Rcl
  simp only [step, hdr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [Outcome.bind, CL_run, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_bind, hip,
    run_Next_IP_write]
  simp only [Outcome.All_bind]
  rw [show ((8 : Int)) = ((Width.W8.bits : Nat) : Int) from rfl, S.spec .W8 hok]
  apply forall_congr'; intro c
  rw [Write_GPR8_run { resetStep σ with rflags := _, nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [run_Branch_Taken, Outcome.All]
  rfl

theorem R81_all (h8 : Shift8 S) (hok : S.ok .W8) (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, S.digit, (regNum d).1 % 8)) (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false) (P : Unit × St → Prop) :
    ((step (S.op.one.r8.run (e.decode pc σ.ds))).run σ).All P ↔
      ∀ c, P ((), post8 d (S.O .W8 (regs.get d) σ 1#8) regs σ (pc + BitVec.ofNat 64 e.ipOffset) c) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  rw [h8.f_r81]
  delta sh8R1
  simp only [step, hdr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_bind, hip,
    run_Next_IP_write, show Isa.bv 8 0x1 = ⟨8, 1#8⟩ from rfl]
  simp only [Outcome.All_bind]
  rw [show ((8 : Int)) = ((Width.W8.bits : Nat) : Int) from rfl, S.spec .W8 hok]
  apply forall_congr'; intro c
  rw [Write_GPR8_run { resetStep σ with rflags := _, nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [run_Branch_Taken, Outcome.All]
  rfl

theorem R8i_all (h8 : Shift8 S) (hok : S.ok .W8) (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, S.digit, (regNum d).1 % 8)) (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ))
    (P : Unit × St → Prop) :
    ((step (S.op.imm.r8.run (e.decode pc σ.ds))).run σ).All P ↔
      ∀ c, P ((), post8 d (S.O .W8 (regs.get d) σ x) regs σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64) c) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  rw [h8.f_r8i]
  delta sh8Ri
  simp only [step, hdr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hip, run_bind,
    run_Next_IP_write]
  simp only [Outcome.All_bind]
  rw [show ((8 : Int)) = ((Width.W8.bits : Nat) : Int) from rfl, S.spec .W8 hok]
  apply forall_congr'; intro c
  rw [Write_GPR8_run { resetStep σ with rflags := _, nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [run_Branch_Taken, Outcome.All]
  rfl

theorem rel8 (d : Reg .W8) (o : ShiftOut 8) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (c : Choice 8) :
    Inv (post8 d o s.regs σ pc.toBitVec c) ∧ Rel (K8 d o s pc c) (post8 d o s.regs σ pc.toBitVec c) := by
  constructor
  · exact hinv.congr rfl (by simp only [post8, ShiftOut.rflags]; rw [setStatus_ac])
  · obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
    refine { hrel with gpr := ?_, flags := ?_, df := ?_, pc := rfl }
    · intro r
      simp only [K8, post8, update_fin]
      split
      · subst_vars; rfl
      · rw [Reg64s.get64_set_other _ _ _ _ (by assumption)]; exact hg r
    · simp only [K8, post8, ShiftOut.flagsOf_rflags]
      rw [hfl]
    · simp only [post8, ShiftOut.rflags]; rw [setStatus_df]; exact hdf

theorem interp_body8 [Labels] (d : Reg .W8) (cnt : ShiftCountExpr) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 .W8 (S.kop (.reg d) cnt)) s p).All post ↔
    (@S.body _ ⟨.W64⟩ .W8 (.reg d) s p (fun s' => .done ⟨s', p.upper⟩)
      (s.regs.get d) (cnt.interpMasked s p .W8)).All post := by
  simp only [Kraken.run, Instr.interp, Effects.All]
  rw [@interp_eq S _ ⟨.W64⟩]
  rfl

theorem body_reg8 [Labels] (d : Reg .W8) (s : MachineData) (p : Std.Rco Int64) (n : Nat)
    (post : MachineState → Prop) :
    (@S.body _ ⟨.W64⟩ .W8 (.reg d) s p (fun s' => .done ⟨s', p.upper⟩) (s.regs.get d) n).All post ↔
    ∀ c, post (K8 d (S.kout .W8 (s.regs.get d) s.status.cf n) s p.upper c) := by
  rw [@body_all S _ ⟨.W64⟩]
  rfl

theorem interp_rcl8 [Labels] (d : Reg .W8) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 .W8 (S.kop (.reg d) .cl)) s p).All post ↔
    ∀ c, post (K8 d (S.kout .W8 (s.regs.get d) s.status.cf (maskCount .W8 (s.regs.rcx.toBitVec.take 8))) s p.upper c) := by
  rw [interp_body8]
  exact S.body_reg8 d s p _ post

theorem interp_ri8 [Labels] (d : Reg .W8) (k : ConstExpr) (s : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : k.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 .W8 (S.kop (.reg d) (.imm8 k))) s p).All post ↔
      ∀ c, post (K8 d (S.kout .W8 (s.regs.get d) s.status.cf (maskCount .W8 (v.toBitVec.take 8))) s p.upper c) := by
  rw [interp_body8]
  simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, interp!_of_value hv]
  simp only [S.body_reg8]
  rfl

theorem encode_rcl8 (h8 : Shift8 S) (d : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (S.kop (.reg d) .cl)) choice val = some e) :
    e.bytes.length = e.ipOffset ∧ e.form = S.op.cl.r8 ∧
      e.fields.modrm = some (3, S.digit, (regNum d).1 % 8) ∧ e.fields.rexB = (regNum d).1 / 8 ∧
      ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [S.rows_eq] at hr
  simp only [shiftRows, show (Width.W8 == Width.W8) = true from rfl, isMem, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  subst hr
  have he := h8.e_r8cl
  simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, he, aluEnc,
    escOf, Width.beq_eq, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
    Fields.finish, pure, decide_true, decide_false, ite_true, ite_false, Bool.false_or,
    Bool.false_and, reduceCtorEq, List.nil_append, List.cons_append, Option.getD_some, Place.apply] at hm
  split at hm
  · simp at hm
  · rename_i x hx
    simp only [Option.some.injEq] at hm
    subst hm
    obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
    simp only [Enc.rex]
    rw [hx]; simp only [Option.getD_some]
    refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩
    · intro hh; exact h1 (by simp [hh])
    · intro hh; exact h4 (by simp [hh])

theorem encode_ri8 (h8 : Shift8 S) (d : Reg .W8) (k : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (S.kop (.reg d) (.imm8 k))) choice val = some e) :
    ∃ v, val k = some v ∧ e.fields.modrm = some (3, S.digit, (regNum d).1 % 8) ∧ e.fields.rexB = (regNum d).1 / 8 ∧
      ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) ∧
      ((e.form = S.op.imm.r8 ∧ e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
          e.ipOffset ≤ e.bytes.length) ∨
       (e.form = S.op.one.r8 ∧ v.toInt = 1 ∧ e.bytes.length = e.ipOffset)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [S.rows_eq] at hr
  simp only [shiftRows, show (Width.W8 == Width.W8) = true from rfl, isMem] at hr
  cases hv : val k with
  | none => simp [hv] at hr
  | some v =>
  refine ⟨v, rfl, ?_⟩
  simp only [hv] at hr
  split at hr
  · simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · have he := h8.e_r8i
      simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, aluEnc,
          escOf, Width.beq_eq, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
          Fields.finish, pure, decide_false, ite_true, ite_false, Bool.false_or,
          Bool.false_and, reduceCtorEq, List.nil_append, List.cons_append, Option.getD_some, he] at hm
      split at hm
      · simp at hm
      · rename_i x hx
        simp only [Option.some.injEq] at hm
        subst hm
        obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
        simp only [Enc.rex]
        rw [hx]; simp only [Option.getD_some]
        refine ⟨by simp, by simp, fun hh => h1 (by simp [hh]), fun hh => h4 (by simp [hh]), Or.inl ⟨by simp, ?_, ?_, by simp⟩⟩
        · simp
        · rcases x with _ | _ <;> simp [leBytes]
    · split at hr
      · rename_i hv1
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hr
        subst hr
        have he := h8.e_r81
        simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, aluEnc,
          escOf, Width.beq_eq, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
          Fields.finish, pure, decide_false, ite_true, ite_false, Bool.false_or,
          Bool.false_and, reduceCtorEq, List.nil_append, List.cons_append, Option.getD_some, he] at hm
        split at hm
        · simp at hm
        · rename_i x hx
          simp only [Option.some.injEq] at hm
          subst hm
          obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
          simp only [Enc.rex]
          rw [hx]; simp only [Option.getD_some]
          exact ⟨by simp, by simp, fun hh => h1 (by simp [hh]), fun hh => h4 (by simp [hh]), Or.inr ⟨by simp, hv1, by simp⟩⟩
      · simp at hr
  · simp at hr

theorem rcl8_matches (h8 : Shift8 S) (hok : S.ok .W8) (d : Reg .W8) :
    MatchesSDM (.regular .W64 .W8 (S.kop (.reg d) .cl)) := by
  refine matches_of_stepSome (Choice 8) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hlen, hform, hrm, hB, hd1, hd2⟩ := S.encode_rcl8 h8 d choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  refine ⟨post8 d (S.O .W8 (s₀.regs.get d) σ ((σ.gpr 1).setWidth 8)) s₀.regs σ p.upper.toBitVec,
    fun c => K8 d (S.O .W8 (s₀.regs.get d) σ ((σ.gpr 1).setWidth 8)) s₀ p.upper c,
    fun P => ?_, fun c => ?_, fun post => kpair post _ _
      ((S.interp_rcl8 d s₀ p post).trans (by rw [rcx_take s₀ σ _ hrel, ← hrel.cf]))
      (S.kmap (w := .W8) (K8 d · s₀ p.upper) (K8_congr d s₀ p.upper) _ _ _) _
      (fun hni => funext fun c => by rw [S.kexact _ .W8 _ _ _ _ _ hni])⟩
  · rw [Sdm.runAt, hform, ← hu]
    exact S.R8cl_all h8 hok d σ hinv s₀.regs hrel.gpr _ e hrm hB hd1 hd2 P
  · have hr := rel8 d (S.out .W8 (s₀.regs.get d) s₀.status.cf (maskCount .W8 (s₀.regs.rcx.toBitVec.take 8))) s₀ σ
      p.upper _ hinv hrel c
    rw [rcx_take s₀ σ _ hrel, ← hrel.cf] at hr
    exact ⟨hr.1, rfl, hr.2⟩

theorem ri8_matches (h8 : Shift8 S) (hok : S.ok .W8) (d : Reg .W8) (k : ConstExpr) :
    MatchesSDM (.regular .W64 .W8 (S.kop (.reg d) (.imm8 k))) := by
  refine matches_of_stepSome (Choice 8) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hrm, hB, hd1, hd2, hcase⟩ := S.encode_ri8 h8 d k choice _ e he
  have hK : ∀ post, (Kraken.run (.regular .W64 .W8 (S.kop (.reg d) (.imm8 k))) s₀ p).All post ↔
      ∀ c, post (K8 d (S.KO .W8 (s₀.regs.get d) σ (v.toBitVec.take 8)) s₀ p.upper c) :=
    fun post => by rw [S.interp_ri8 d k s₀ p hv post, ← hrel.cf]
  refine ⟨post8 d (S.O .W8 (s₀.regs.get d) σ (v.toBitVec.take 8)) s₀.regs σ p.upper.toBitVec,
    fun c => K8 d (S.O .W8 (s₀.regs.get d) σ (v.toBitVec.take 8)) s₀ p.upper c,
    fun P => ?_, fun c => ?_, fun post => kpair post _ _ (hK post)
      (S.kmap (w := .W8) (K8 d · s₀ p.upper) (K8_congr d s₀ p.upper) _ _ _) _
      (fun hni => funext fun c => by simp only [KO]; rw [S.kexact _ .W8 _ _ _ _ _ hni])⟩
  · rcases hcase with ⟨hform, hd, h15, hle⟩ | ⟨hform, hv1, hlen⟩
    · have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
      have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
      have hσ := Inv_resetStep σ hinv
      obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
      have := S.R8i_all h8 hok d σ hinv s₀.regs hrel.gpr _ e hrm hB hd1 hd2 _ hf P
      rw [imm_byte, ← hup] at this
      rw [Sdm.runAt, hform]; exact this
    · have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
      rw [Sdm.runAt, hform, ← hu, take_one v hv1]
      exact S.R81_all h8 hok d σ hinv s₀.regs hrel.gpr _ e hrm hB hd1 hd2 P
  · have hr := rel8 d (S.O .W8 (s₀.regs.get d) σ (v.toBitVec.take 8)) s₀ σ p.upper _ hinv hrel c
    exact ⟨hr.1, rfl, hr.2⟩

theorem m8_run_cl (h8 : Shift8 S) (hM : ShiftMem S) (D : Decode) (ho : D.operand_size = 8) :
    S.op.cl.m8.run D = S.op.cl.mv.run D := by
  rw [h8.f_m8cl, hM.f_mvcl]; delta sh8Mcl shMVcl; simp only [ho]

theorem m8_run_one (h8 : Shift8 S) (hM : ShiftMem S) (D : Decode) (ho : D.operand_size = 8) :
    S.op.one.m8.run D = S.op.one.mv.run D := by
  rw [h8.f_m81, hM.f_mv1]; delta sh8M1 shMV1; simp only [ho]

theorem m8_run_imm (h8 : Shift8 S) (hM : ShiftMem S) (D : Decode) (ho : D.operand_size = 8) :
    S.op.imm.m8.run D = S.op.imm.mv.run D := by
  rw [h8.f_m8i, hM.f_mvi]; delta sh8Mi shMVi; simp only [ho]

theorem encode_mcl8 (h8 : Shift8 S) {aw : Width} (haw : AddrW aw) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw .W8 (S.kop (.mem m) .cl)) choice val = some e) :
    e.form = S.op.cl.m8 ∧ e.operandSize = Width.W8.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, S.digit, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := S.mem_rows haw .W8 m _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [shiftRows, show (Width.W8 == Width.W8) = true from rfl, isMem, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit S.digit) trivial m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, h8.e_m8cl, aluEnc, Place.ofRm], rfl⟩) e he
  refine ⟨by simp [hf, Row.withAsz, row, formRow], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm,
    by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; simp [Row.withAsz, row, formRow, h8.e_m8cl, aluEnc, FormEncoding.sizeFor]

theorem encode_mi8 (h8 : Shift8 S) {aw : Width} (haw : AddrW aw) (m : AddrExpr) (k : ConstExpr) (choice : Nat)
    (val : Val) (e : Enc) (he : encode (.regular aw .W8 (S.kop (.mem m) (.imm8 k))) choice val = some e) :
    ∃ v, val k = some v ∧ e.operandSize = Width.W8.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, S.digit, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre ib : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 ∧
      ((e.form = S.op.imm.m8 ∧ ib = leBytes 1 (v.toInt % 256).toNat) ∨
       (e.form = S.op.one.m8 ∧ ib = [] ∧ v.toInt = 1)) := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := S.mem_rows haw .W8 m _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [shiftRows, show (Width.W8 == Width.W8) = true from rfl, isMem] at hr
  cases hv : val k with
  | none => simp [hv] at hr
  | some v =>
  refine ⟨v, rfl, ?_⟩
  simp only [hv] at hr
  have hos : ∀ f : FormName, ∀ op, f.encoding = aluEnc op (some (some S.digit)) true true →
      ∀ pl, ((row .W8 f pl).withAsz a).operandSize = Width.W8.bits := by
    intro f op hf pl
    simp [Row.withAsz, row, formRow, hf, aluEnc, FormEncoding.sizeFor]
  split at hr
  · simp only [List.map_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
        encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit S.digit) trivial m
          (leBytes 1 (v.toInt % 256).toNat) (imm1_len_le _ _ _ (by simp [leBytes]))
          (Or.inr (by simp [Row.withAsz, row, formRow, FormName.digits, h8.e_m8i, aluEnc, Place.ofRm])) e he
      refine ⟨by rw [ho, hos _ _ h8.e_m8i], by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl, Place.regBits],
        by simp [hfl], by simp [hfl], pre, _, hpre, hb, h15, Or.inl ⟨by simp [hf, Row.withAsz, row, formRow], rfl⟩⟩
    · split at hr
      · rename_i hv1
        simp only [List.map_cons, List.map_nil, List.mem_singleton, List.not_mem_nil, or_false] at hr
        subst hr
        obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
          encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit S.digit) trivial m []
            (pre_len_le _ _)
            (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, h8.e_m81, aluEnc, Place.ofRm], rfl⟩) e he
        refine ⟨by rw [ho, hos _ _ h8.e_m81], by simp [hfl], wide, md, rm, b, x, tail, hm,
          by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, [], hpre, hb, h15,
          Or.inr ⟨by simp [hf, Row.withAsz, row, formRow], rfl, hv1⟩⟩
      · simp at hr
  · simp at hr

theorem mcl8_matches (h8 : Shift8 S) (hM : ShiftMem S) {aw : Width} (haw : AddrW aw) (hok : S.ok .W8)
    (m : AddrExpr) : MatchesSDM (.regular aw .W8 (S.kop (.mem m) .cl)) := by
  refine matches_of_memSomeA (Choice 8) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    S.encode_mcl8 h8 haw m choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := S.MVcl_step hM .W8 σ p.lower.toBitVec e md rm hrm ho haw hasz _ _ hEA
  have hcnt := rcx_take s₀ σ _ hrel
  have hos := (mi_decodeA e p.lower.toBitVec σ.ds md _ rm hrm .W8 ho haw hasz).2.1
  refine ⟨_, .W8, seg, _, .Memory_Read_Modify_Write, _,
    fun i c => memPost .W8 (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (S.O .W8 (BitVec.ofInt 8 i) σ ((σ.gpr 1).setWidth 8)) σ p.upper.toBitVec c,
    fun i c => KM .W8 (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (S.O .W8 (BitVec.ofInt 8 i) σ ((σ.gpr 1).setWidth 8)) s₀ p.upper c,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform]; rw [S.m8_run_cl h8 hM _ hos]; exact hstep,
    fun post => ?_, fun i hload => ⟨S.memTail_run .W8 hok σ hinv s₀.dmem hrel.mem
      hrel.memLow seg hseg _ _ _ i hload, fun c =>
      have hr := mem_rel .W8 _ (S.O .W8 (BitVec.ofInt 8 i) σ ((σ.gpr 1).setWidth 8)) s₀ σ p.upper _ hinv hrel i hload c
      ⟨hr.1, rfl, hr.2⟩⟩⟩
  refine kpair_mem _ post _ _ ?_ (fun i => S.kmap (KM .W8 (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) · s₀ p.upper)
    (KM_congr .W8 _ s₀ p.upper) _ _ _) _ (fun hni => funext fun i => funext fun c => by rw [S.kexact _ .W8 _ _ _ _ _ hni])
  rw [S.interp_mcl aw .W8 m s₀ p d hd, hcnt, ← hrel.cf]

theorem mi8_matches (h8 : Shift8 S) (hM : ShiftMem S) {aw : Width} (haw : AddrW aw) (hok : S.ok .W8)
    (m : AddrExpr) (k : ConstExpr) : MatchesSDM (.regular aw .W8 (S.kop (.mem m) (.imm8 k))) := by
  refine matches_of_memSomeA (Choice 8) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, ib, hpre, hbytes, h15, hcase⟩ :=
    S.encode_mi8 h8 haw m k choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre ib hbytes h15
  rw [hpre] at hEA
  have hrip : σ.rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  have hplaced' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hhead : (pre ++ tail).length = pre.length + tail.length := List.length_append
  have hos := (mi_decodeA e p.lower.toBitVec σ.ds md _ rm hrm .W8 ho haw hasz).2.1
  obtain ⟨seg, hseg, hstep⟩ : ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ ((Width.W8.bits : Nat) : Int)
          .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (S.memTail .W8 seg (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) p.upper.toBitVec
            ⟨8, v.toBitVec.take 8⟩ r.1).run r.2 := by
    rcases hcase with ⟨hform, rfl⟩ | ⟨hform, rfl, hv1⟩
    · obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
      rw [hhead, hpre] at hf hup
      obtain ⟨seg, hseg, hs⟩ := S.MVi_step hM .W8 σ _ e _ _ hrm ho haw hasz _ _ _ hEA hup.symm _ hf
      refine ⟨seg, hseg, ?_⟩
      simp only [Sdm.runAtA, hform]
      rw [S.m8_run_imm h8 hM _ hos, hs, imm_byte]
    · have hup : p.lower.toBitVec + BitVec.ofNat 64 (e.ipOffset + tail.length) = p.upper.toBitVec := by
        rw [hplaced.len, hbytes, ← hpre]; simp
      rw [hup] at hEA
      obtain ⟨seg, hseg, hs⟩ := S.MV1_step hM .W8 σ p.lower.toBitVec e md rm hrm ho haw hasz _ _ hEA
      refine ⟨seg, hseg, ?_⟩
      simp only [Sdm.runAtA, hform]
      rw [S.m8_run_one h8 hM _ hos, hs, take_one v hv1]
  refine ⟨_, .W8, seg, _, .Memory_Read_Modify_Write, _,
    fun i c => memPost .W8 (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (S.O .W8 (BitVec.ofInt 8 i) σ (v.toBitVec.take 8)) σ p.upper.toBitVec c,
    fun i c => KM .W8 (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (S.O .W8 (BitVec.ofInt 8 i) σ (v.toBitVec.take 8)) s₀ p.upper c,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep,
    fun post => ?_, fun i hload => ⟨S.memTail_run .W8 hok σ hinv s₀.dmem hrel.mem
      hrel.memLow seg hseg _ _ _ i hload, fun c =>
      have hr := mem_rel .W8 _ (S.O .W8 (BitVec.ofInt 8 i) σ (v.toBitVec.take 8)) s₀ σ p.upper _ hinv hrel i hload c
      ⟨hr.1, rfl, hr.2⟩⟩⟩
  refine kpair_mem _ post _ _ ?_ (fun i => S.kmap (KM .W8 (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) · s₀ p.upper)
    (KM_congr .W8 _ s₀ p.upper) _ _ _) _ (fun hni => funext fun i => funext fun c => by rw [S.kexact _ .W8 _ _ _ _ _ hni])
  rw [S.interp_mi aw .W8 m k s₀ p d hd hv, ← hrel.cf]

/-- The form `shiftRows` picks from `u` for `dst` at width `w`. -/
def formOf (u : UnOp) (w : Width) {w'} (dst : Dst w') : FormName :=
  match w == .W8, isMem dst with
  | true, false => u.r8 | true, true => u.m8 | false, false => u.rv | false, true => u.mv

theorem cl_placeable (w : Width) (dst : Dst w) :
    Placeable (.regular .W64 w (S.kop dst .cl)) :=
  placeable_of_one_row _ _ fun val => by rw [S.rows_eq]; rfl

/-- Whenever a shift by an immediate is encodable, one of its rows encodes and is like the one for
the immediate 0 (`placeable_of_row`). -/
theorem i_row (hM : ShiftMem S) (w : Width) (dst : Dst w) (k : ConstExpr) (val : Val)
    (hp : ((Instr.regular .W64 w (S.kop dst (.imm8 k))).inScope &&
      (Instr.regular .W64 w (S.kop dst (.imm8 k))).isEncodable val) = true) :
    ∃ r ∈ rows (.regular .W64 w (S.kop dst (.imm8 k))) val,
      r.Like (row w (formOf S.op.imm w dst) [.ofRm dst, .imm (leBytes 1 0)]) ∧ (r.encode val false).isSome := by
  obtain ⟨r, hr, hs⟩ := exists_row _ val hp
  rw [S.rows_eq] at hr ⊢
  simp only [shiftRows] at hr ⊢
  cases hv : val k with
  | none => simp [hv] at hr
  | some v =>
  simp only [hv] at hr ⊢
  split at hr
  · rw [ite_eq_left_iff.mpr (fun h => absurd ‹_› h)]
    refine ⟨_, List.mem_cons_self .., ⟨rfl, rfl, rfl, Places.Like.append_left
      (.cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil)) _⟩, ?_⟩
    rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
    rw [hM.scope_eq, hM.enc_eq] at hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨hs, ⟨hmok, hrex⟩, -⟩ := hp
    simp only [hs, hmok, Bool.true_and, ite_true]
    simp only [rexOk] at hrex
    revert hrex; cases dst.isHigh <;> cases dst.needsRex <;> cases w <;> simp
  · simp at hr

theorem i_placeable (hM : ShiftMem S) (w : Width) (dst : Dst w) (k : ConstExpr) :
    Placeable (.regular .W64 w (S.kop dst (.imm8 k))) :=
  placeable_of_row _ _ (S.i_row hM w dst k)

end Shift

theorem Shift8.sar : Shift8 Shift.sar := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Shift8.rol : Shift8 Shift.rol := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Shift8.ror : Shift8 Shift.ror := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Shift8.shl : Shift8 Shift.shl := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Shift8.shr : Shift8 Shift.shr := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `rcl` and `rcr` -/

theorem rc_dec_lt_true (a b : Nat) (h : a < b) : decide (a < b) = true := decide_eq_true h

theorem rotl_one_rotl {N : Nat} (y : BitVec N) (m : Nat) (h : m + 1 < N) :
    (y.rotateLeft 1).rotateLeft m = y.rotateLeft (m + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt (show m < N by omega), Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (show 1 < N by omega)]
  by_cases h1 : i < m <;> by_cases h2 : i < m + 1 <;> simp only [h1, h2, ite_true, ite_false, decide_true,
    Bool.true_and, hi]
  all_goals split
  all_goals first | (exfalso; omega) | skip
  all_goals (try simp (disch := omega) only [rc_dec_lt_true, Bool.true_and])
  all_goals (try simp only [Nat.sub_sub])
  all_goals (try (congr 1; omega))

theorem rotr_one_rotr {N : Nat} (y : BitVec N) (m : Nat) (h : m + 1 < N) :
    (y.rotateRight 1).rotateRight m = y.rotateRight (m + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt (show m < N by omega), Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (show 1 < N by omega)]
  by_cases h1 : i < N - m <;> by_cases h2 : i < N - (m + 1) <;> simp only [h1, h2, ite_true, ite_false, decide_true,
    Bool.true_and, hi]
  all_goals split
  all_goals first | (exfalso; omega) | skip
  all_goals (try simp (disch := omega) only [rc_dec_lt_true, Bool.true_and])
  all_goals (try simp only [Nat.sub_sub])
  all_goals (try (congr 1; omega))

theorem Bits.rc_cast_eq {a b : Nat} (h : a = b) (x : BitVec a) : (⟨a, x⟩ : Bits) = ⟨b, x.cast h⟩ := by
  subst h; rfl

/-- A loop of single-bit left rotates. -/
theorem rotl_loop (N : Nat) (g : Bits → Bits) (hg : ∀ y : BitVec N, g ⟨N, y⟩ = ⟨N, y.rotateLeft 1⟩)
    (l : List Int) (y : BitVec N) (hl : l.length < N) :
    l.foldl (fun s _ => g s) (⟨N, y⟩ : Bits) = ⟨N, y.rotateLeft l.length⟩ := by
  induction l generalizing y with
  | nil => simp [rotL0]
  | cons a l ih =>
    simp only [List.length_cons] at hl
    rw [List.foldl_cons, hg, ih _ (by omega), rotl_one_rotl _ _ (by omega)]
    simp

/-- A loop of single-bit right rotates. -/
theorem rotr_loop (N : Nat) (g : Bits → Bits) (hg : ∀ y : BitVec N, g ⟨N, y⟩ = ⟨N, y.rotateRight 1⟩)
    (l : List Int) (y : BitVec N) (hl : l.length < N) :
    l.foldl (fun s _ => g s) (⟨N, y⟩ : Bits) = ⟨N, y.rotateRight l.length⟩ := by
  induction l generalizing y with
  | nil => simp [rotR0]
  | cons a l ih =>
    simp only [List.length_cons] at hl
    rw [List.foldl_cons, hg, ih _ (by omega), rotr_one_rotr _ _ (by omega)]
    simp

theorem rcl_step (n : Nat) (hn : 0 < n) (y : BitVec (1 + n)) :
    Sliceable.slice (⟨1 + n, y⟩ : Bits) 0 (n : Int) ++ Sliceable.slice (⟨1 + n, y⟩ : Bits) (n : Int) 1 =
      (⟨1 + n, y.rotateLeft 1⟩ : Bits) := by
  show (⟨n + 1, (y >>> 0).setWidth n ++ (y >>> n).setWidth 1⟩ : Bits) = _
  rw [Bits.rc_cast_eq (Nat.add_comm n 1)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_rotateLeft]
  have h1 : 1 % (1 + n) = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [h1]
  by_cases hi1 : i < 1 <;> by_cases hin : i < n <;> simp only [hi1, hin, ite_true, ite_false, decide_true, Bool.true_and]
  all_goals (try split)
  all_goals first | (exfalso; omega) | skip
  all_goals (try simp (disch := omega) only [rc_dec_lt_true, Bool.true_and, Nat.zero_add])
  all_goals (try (congr 1; omega))

theorem rcr_step (n : Nat) (hn : 0 < n) (y : BitVec (1 + n)) :
    Sliceable.slice (⟨1 + n, y⟩ : Bits) 0 1 ++ Sliceable.slice (⟨1 + n, y⟩ : Bits) 1 (n : Int) =
      (⟨1 + n, y.rotateRight 1⟩ : Bits) := by
  show (⟨1 + n, (y >>> 0).setWidth 1 ++ (y >>> 1).setWidth n⟩ : Bits) = _
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_rotateRight]
  have h1 : 1 % (1 + n) = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [h1]
  by_cases hi1 : i < 1 <;> by_cases hin : i < n <;> simp only [hi1, hin, ite_true, ite_false, decide_true, Bool.true_and]
  all_goals (try split)
  all_goals first | (exfalso; omega) | skip
  all_goals (try simp (disch := omega) only [rc_dec_lt_true, Bool.true_and, Nat.zero_add])
  all_goals (try (congr 1; omega))

/-- Kraken's `rcl`: a rotate of `cf ++ a` (`w + 1` bits). -/
def rclOut (w : Width) (a : BitVec w.bits) (cf : Bool) (count : Nat) : ShiftOut w.bits :=
  if count == 0 then .keepAll a else
  let t := (BitVec.ofBool cf ++ a).rotateLeft count
  ⟨some (t.take w.bits), .set t.msb, .keep, .keep, .keep, .keep,
    if count == 1 then .set ((t.take w.bits).msb != a.msb) else .undef⟩

theorem rc_intRange1_length (r : Nat) : (Isa.intRange 1 (r : Int)).length = r := by
  simp [Isa.intRange]

theorem rc_maskCount_lt (w : Width) (cnt : BitVec 8) : maskCount w cnt < 64 ∧ (w ≠ .W64 → maskCount w cnt < 32) := by
  constructor
  · cases w <;> simp only [maskCount] <;> exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · intro h; cases w <;> first | exact absurd rfl h | (simp only [maskCount]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

theorem rc_cf_slice (r : BitVec 64) : RFLAGS_Type.CF ⟨64, r⟩ = ⟨1, BitVec.ofBool (r.getLsbD 0)⟩ := by
  simp [RFLAGS_Type.CF, Sliceable.slice_mk]; simpa using BitVec.setWidth_one_ushiftRight r 0

theorem rc_slice_lowN {m} (t : BitVec m) (n : Nat) : Sliceable.slice (⟨m, t⟩ : Bits) 0 (n : Int) = ⟨n, t.setWidth n⟩ := by
  show (⟨n, (t >>> 0).setWidth n⟩ : Bits) = _
  simp

theorem rcl1_cf {n} (hn : 0 < n) (c : Bool) (x : BitVec n) :
    ((BitVec.ofBool c ++ x).rotateLeft 1).getLsbD n = x.msb := by
  rw [BitVec.getLsbD_rotateLeft, BitVec.msb_eq_getLsbD_last, Nat.mod_eq_of_lt (show 1 < 1 + n by omega)]
  simp only [show ¬ n < 1 by omega, ite_false, BitVec.getLsbD_append]
  simp only [show n - 1 < n by omega, decide_true, Bool.true_and, ite_true, show n < 1 + n by omega]

theorem rc_app_top {n} (c : Bool) (x : BitVec n) : (BitVec.ofBool c ++ x).getLsbD n = c := by
  rw [BitVec.getLsbD_append]; simp

theorem rc_app_low {n} (c : Bool) (x : BitVec n) : (BitVec.ofBool c ++ x).setWidth n = x := by
  ext i hi; simp [BitVec.getLsbD_append, hi]

theorem rc_msb_top {n} (t : BitVec (1 + n)) : t.msb = t.getLsbD n := by
  rw [BitVec.msb_eq_getLsbD_last]; congr 1; omega

theorem rc_wbits_sub1 (w : Width) : ((w.bits : Int) - 1) = ((w.bits - 1 : Nat) : Int) := by
  cases w <;> rfl

theorem rc_setFlag_self (i : Nat) (hi : i < 64) (r : BitVec 64) : setFlag i (r.getLsbD i) r = r := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  rw [getLsbD_setFlag i j hi]
  split <;> simp_all

theorem rcl_fold (n : Nat) (hn : 0 < n) (cf : Bool) (x : BitVec n) (r k : Nat) (hr : r < 1 + n)
    (hk : r % (1 + n) = k % (1 + n)) :
    List.foldl (fun s _ => Sliceable.slice s 0 (n : Int) ++ Sliceable.slice s (n : Int) 1)
      ((⟨1, BitVec.ofBool cf⟩ : Bits) ++ ⟨n, x⟩) (Isa.intRange 1 (r : Int)) =
      ⟨1 + n, (BitVec.ofBool cf ++ x).rotateLeft k⟩ := by
  show List.foldl _ (⟨1 + n, BitVec.ofBool cf ++ x⟩ : Bits) _ = _
  rw [rotl_loop (1 + n) _ (fun y => rcl_step n hn y) _ _ (by rw [rc_intRange1_length]; omega), rc_intRange1_length,
    ← BitVec.rotateLeft_mod_eq_rotateLeft, hk, BitVec.rotateLeft_mod_eq_rotateLeft]

theorem rc_cf_v (r : BitVec 64) : (RFLAGS_Type.CF ⟨64, r⟩).v.getLsbD 0 = r.getLsbD 0 := by
  simp [RFLAGS_Type.CF, Sliceable.slice_mk]

theorem Instr_RCL_run (w : Width) (x : BitVec w.bits) (cnt : BitVec 8) (σ : St)
    (P : Bits × St → Prop) :
    ((Instr_RCL w.bits ⟨w.bits, x⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (rclOut w x (σ.rflags.getLsbD 0) (maskCount w cnt)).value c⟩,
        { σ with rflags := (rclOut w x (σ.rflags.getLsbD 0) (maskCount w cnt)).rflags σ.rflags c }) := by
  have hc : (if decide ((w.bits : Int) = 64) = true then Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 6)
      else Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 5)) = (maskCount w cnt : Int) := by
    rw [← count_eq w cnt]; simp only [IsaEq.eq_decide]; split <;> rfl
  have hkb := rc_maskCount_lt w cnt
  simp only [Instr_RCL, IsaEq.eq_decide, hc]
  generalize maskCount w cnt = k at hkb
  have h9 : Isa.mod (k : Int) 9 = .ok ((k % 9 : Nat) : Int) := by
    simp only [Isa.mod]; rw [ite_eq_left_iff.mpr (by omega)]; congr 1
  have h17 : Isa.mod (k : Int) 17 = .ok ((k % 17 : Nat) : Int) := by
    simp only [Isa.mod]; rw [ite_eq_left_iff.mpr (by omega)]; congr 1
  have hn : 0 < w.bits := by cases w <;> decide
  have hn1 : 1 < w.bits := by cases w <;> decide
  have hfold : ∀ r, r < 1 + w.bits → r % (1 + w.bits) = k % (1 + w.bits) → _ :=
    fun r hr hrk => rcl_fold w.bits hn (σ.rflags.getLsbD 0) x r k hr hrk
  cases w <;> simp (config := {decide := true}) only [ite_true, ite_false, Bool.false_eq_true, h9, h17, liftM,
    run_bind, run_lift_ok, Outcome.bind, run_RFLAGS, run_forIn_pure, rc_cf_slice]
  all_goals first
    | rw [hfold (k % 9) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)]
    | rw [hfold (k % 17) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)]
    | rw [hfold k (by simp only [Width.bits, ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hkb ⊢; omega) rfl]
  all_goals clear hfold h9 h17 hc
  all_goals simp only [rc_wbits_sub1, rc_slice_lowN]
  all_goals simp only [slice_bit, rc_slice_lowN, show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
  all_goals
    have hc1 : decide ((k : Int) = 1) = decide (k = 1) := by simp only [decide_eq_decide]; omega
    have hc0 : decide ((k : Int) = ((0 : Nat) : Int)) = decide (k = 0) := by simp only [decide_eq_decide]; omega
    simp only [hc1, hc0, Isa.unspec, Logic.xor, Bits.xor, Bits.same, RFLAGS_Type.set_OF, RFLAGS_Type.set_CF,
      show ((11 : Int)) = ((11 : Nat) : Int) from rfl]
  all_goals by_cases hk0 : k = 0
  all_goals try (subst hk0 <;> simp only [show decide ((0 : Nat) = 1) = false from rfl, decide_true, Bool.not_true,
      Bool.false_eq_true, ite_false, rotL0, rc_app_top, rc_app_low, run_bind, run_RFLAGS, Outcome.bind, run_pure,
      Outcome.All, rclOut, beq_self_eq_true, ite_true, ShiftOut.rflags_keepAll] <;>
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit] <;>
    simp only [run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool, decide_true, Bool.true_and,
      rc_setFlag_self 0 (by decide), ShiftOut.value, ShiftOut.keepAll, Option.getD] <;>
    exact (forall_const _).symm)
  all_goals rw [rc_wbits_sub1, slice_bit]
  all_goals by_cases h1 : k = 1
  any_goals (subst h1 <;>
    simp only [checked, beq_self_eq_true, ite_true, decide_true, run_bind, run_RFLAGS, Outcome.bind, run_pure,
      setSlice_bit, run_RFLAGS_write, Outcome.All, BitVec.getLsbD_ofBool, BitVec.getLsbD_xor, setWidth_one,
      Bool.true_and] <;>
    simp only [ShiftOut.forall_iff, rclOut, ShiftOut.value, ShiftOut.rflags,
      FlagOut.val, Option.getD, ite_true, ite_false, beq_iff_eq, hk0] <;>
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit] <;>
    simp only [setStatus_co, run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool, forall_const,
      BitVec.take, extractLsb'_zero, rc_msb_top, rcl1_cf hn, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
      BitVec.msb_eq_getLsbD_last, show 1 ≠ 0 from by decide] <;>
    simp only [show ∀ w : Width, w.bits - 1 < w.bits from fun w => by cases w <;> decide, decide_true,
      Bool.true_and] <;> exact Iff.rfl)
  all_goals simp only [decide_true, decide_false, hk0, h1, ite_true, ite_false, Bool.not_false, Bool.false_eq_true,
      checked, beq_self_eq_true, run_bind, run_RFLAGS, Outcome.bind, run_pure, run_lift_unspec1, setSlice_bit,
      run_RFLAGS_write, Outcome.All, BitVec.getLsbD_ofBool, setWidth_one, Bool.true_and]
  all_goals simp only [ShiftOut.forall_iff, forall_bv1, rclOut, ShiftOut.value, ShiftOut.rflags,
      FlagOut.val, Option.getD, ite_true, ite_false, beq_iff_eq, hk0, h1]
  all_goals rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
  all_goals simp only [setStatus_co, setSlice_bit, run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool,
      forall_const, BitVec.take, extractLsb'_zero, rc_msb_top]
  all_goals simp only [decide_true, Bool.true_and]

/-- Kraken's `rcr`: a rotate of `cf ++ a` (`w + 1` bits). -/
def rcrOut (w : Width) (a : BitVec w.bits) (cf : Bool) (count : Nat) : ShiftOut w.bits :=
  if count == 0 then .keepAll a else
  let t := (BitVec.ofBool cf ++ a).rotateRight count
  ⟨some (t.take w.bits), .set t.msb, .keep, .keep, .keep, .keep,
    if count == 1 then .set ((t.take w.bits).msb != a.msb) else .undef⟩

theorem rcr_fold (n : Nat) (hn : 0 < n) (cf : Bool) (x : BitVec n) (r k : Nat) (hr : r < 1 + n)
    (hk : r % (1 + n) = k % (1 + n)) :
    List.foldl (fun s _ => Sliceable.slice s 0 1 ++ Sliceable.slice s 1 (n : Int))
      ((⟨1, BitVec.ofBool cf⟩ : Bits) ++ ⟨n, x⟩) (Isa.intRange 1 (r : Int)) =
      ⟨1 + n, (BitVec.ofBool cf ++ x).rotateRight k⟩ := by
  show List.foldl _ (⟨1 + n, BitVec.ofBool cf ++ x⟩ : Bits) _ = _
  rw [rotr_loop (1 + n) _ (fun y => rcr_step n hn y) _ _ (by rw [rc_intRange1_length]; omega), rc_intRange1_length,
    ← BitVec.rotateRight_mod_eq_rotateRight, hk, BitVec.rotateRight_mod_eq_rotateRight]

theorem rcr1_cf {n} (hn : 0 < n) (c : Bool) (x : BitVec n) :
    ((BitVec.ofBool c ++ x).rotateRight 1).getLsbD n = x.getLsbD 0 := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt (show 1 < 1 + n by omega)]
  simp only [show ¬ n < 1 + n - 1 by omega, ite_false, BitVec.getLsbD_append]
  simp only [show n - (1 + n - 1) = 0 by omega, show 0 < n by omega, show n < 1 + n by omega, decide_true, Bool.true_and, ite_true]

theorem rcr1_top {n} (hn : 0 < n) (c : Bool) (x : BitVec n) :
    ((BitVec.ofBool c ++ x).rotateRight 1).getLsbD (n - 1) = c := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt (show 1 < 1 + n by omega)]
  simp only [show n - 1 < 1 + n - 1 by omega, ite_true, BitVec.getLsbD_append]
  rw [show 1 + (n - 1) = n by omega]
  simp

theorem Instr_RCR_run (w : Width) (x : BitVec w.bits) (cnt : BitVec 8) (σ : St)
    (P : Bits × St → Prop) :
    ((Instr_RCR w.bits ⟨w.bits, x⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (rcrOut w x (σ.rflags.getLsbD 0) (maskCount w cnt)).value c⟩,
        { σ with rflags := (rcrOut w x (σ.rflags.getLsbD 0) (maskCount w cnt)).rflags σ.rflags c }) := by
  have hc : (if decide ((w.bits : Int) = 64) = true then Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 6)
      else Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 5)) = (maskCount w cnt : Int) := by
    rw [← count_eq w cnt]; simp only [IsaEq.eq_decide]; split <;> rfl
  have hkb := rc_maskCount_lt w cnt
  simp only [Instr_RCR, IsaEq.eq_decide, hc]
  generalize maskCount w cnt = k at hkb
  have h9 : Isa.mod (k : Int) 9 = .ok ((k % 9 : Nat) : Int) := by
    simp only [Isa.mod]; rw [ite_eq_left_iff.mpr (by omega)]; congr 1
  have h17 : Isa.mod (k : Int) 17 = .ok ((k % 17 : Nat) : Int) := by
    simp only [Isa.mod]; rw [ite_eq_left_iff.mpr (by omega)]; congr 1
  have hn : 0 < w.bits := by cases w <;> decide
  have hn1 : 1 < w.bits := by cases w <;> decide
  have hfold : ∀ r, r < 1 + w.bits → r % (1 + w.bits) = k % (1 + w.bits) → _ :=
    fun r hr hrk => rcr_fold w.bits hn (σ.rflags.getLsbD 0) x r k hr hrk
  cases w <;> simp (config := {decide := true}) only [ite_true, ite_false, Bool.false_eq_true, h9, h17, liftM,
    run_bind, run_lift_ok, Outcome.bind, run_RFLAGS, run_forIn_pure, rc_cf_slice]
  all_goals first
    | rw [hfold (k % 9) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)]
    | rw [hfold (k % 17) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)]
    | rw [hfold k (by simp only [Width.bits, ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hkb ⊢; omega) rfl]
  all_goals clear hfold h9 h17 hc
  all_goals simp only [rc_wbits_sub1, rc_slice_lowN]
  all_goals simp only [slice_bit, rc_slice_lowN, show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
  all_goals
    have hc1 : decide ((k : Int) = 1) = decide (k = 1) := by simp only [decide_eq_decide]; omega
    have hc0 : decide ((k : Int) = ((0 : Nat) : Int)) = decide (k = 0) := by simp only [decide_eq_decide]; omega
    simp only [hc1, hc0, Isa.unspec, Logic.xor, Bits.xor, Bits.same, RFLAGS_Type.set_OF, RFLAGS_Type.set_CF,
      show ((11 : Int)) = ((11 : Nat) : Int) from rfl]
  all_goals by_cases hk0 : k = 0
  all_goals try (subst hk0 <;> simp only [show decide ((0 : Nat) = 1) = false from rfl, decide_true, Bool.not_true,
      Bool.false_eq_true, ite_false, rotR0, rc_app_top, rc_app_low, run_bind, run_RFLAGS, Outcome.bind, run_pure,
      Outcome.All, rcrOut, beq_self_eq_true, ite_true, ShiftOut.rflags_keepAll] <;>
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit] <;>
    simp only [run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool, decide_true, Bool.true_and,
      rc_setFlag_self 0 (by decide), ShiftOut.value, ShiftOut.keepAll, Option.getD] <;>
    exact (forall_const _).symm)
  all_goals rw [rc_wbits_sub1, slice_bit]
  all_goals by_cases h1 : k = 1
  any_goals (subst h1 <;>
    simp only [checked, beq_self_eq_true, ite_true, decide_true, run_bind, run_RFLAGS, Outcome.bind, run_pure,
      setSlice_bit, run_RFLAGS_write, Outcome.All, BitVec.getLsbD_ofBool, BitVec.getLsbD_xor, setWidth_one,
      Bool.true_and] <;>
    simp only [ShiftOut.forall_iff, rcrOut, ShiftOut.value, ShiftOut.rflags,
      FlagOut.val, Option.getD, ite_true, ite_false, beq_iff_eq, hk0] <;>
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit] <;>
    simp only [setStatus_co, run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool, forall_const,
      BitVec.take, extractLsb'_zero, rc_msb_top, rcr1_top hn, rcr1_cf hn, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
      BitVec.msb_eq_getLsbD_last, show 1 ≠ 0 from by decide] <;>
    simp only [show ∀ w : Width, w.bits - 1 < w.bits from fun w => by cases w <;> decide, decide_true,
      Bool.true_and] <;>
    simp only [rc_cf_slice, BitVec.getLsbD_ofBool, show (0 : Nat) < 1 from by decide, decide_true, Bool.true_and] <;>
    simp only [rc_cf_v] <;> rw [Bool.xor_comm] <;> exact Iff.rfl)
  all_goals simp only [decide_true, decide_false, hk0, h1, ite_true, ite_false, Bool.not_false, Bool.false_eq_true,
      checked, beq_self_eq_true, run_bind, run_RFLAGS, Outcome.bind, run_pure, run_lift_unspec1, setSlice_bit,
      run_RFLAGS_write, Outcome.All, BitVec.getLsbD_ofBool, setWidth_one, Bool.true_and]
  all_goals simp only [ShiftOut.forall_iff, forall_bv1, rcrOut, ShiftOut.value, ShiftOut.rflags,
      FlagOut.val, Option.getD, ite_true, ite_false, beq_iff_eq, hk0, h1]
  all_goals rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl]
  all_goals simp only [setStatus_co, setSlice_bit, run_RFLAGS_write, Outcome.bind, Outcome.All, BitVec.getLsbD_ofBool,
      forall_const, BitVec.take, extractLsb'_zero, rc_msb_top]
  all_goals simp only [decide_true, Bool.true_and]

/-- Kraken's `rcl` after reading `a` and the masked count. -/
theorem rcl_body_all [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (count : Nat) (post : MachineState → Prop) :
    (if count == 0 then s.set dst a p next else
    let t := (BitVec.ofBool s.status.cf ++ a).rotateLeft count
    let (cf, v) := (t.msb, t.take w.bits)
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next)).All post ↔
    ∀ c, ({ s with status := (rclOut w a s.status.cf count).status s.status c }.set dst
      ((rclOut w a s.status.cf count).value c) p next).All post := by
  by_cases h0 : count = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, rclOut, ShiftOut.keepAll, ShiftOut.status, ShiftOut.value, FlagOut.val,
      Option.getD]
    exact (forall_const _).symm
  · simp only [h0, beq_iff_eq, ite_false, rclOut, ShiftOut.status, ShiftOut.value,
      FlagOut.val, Option.getD, ShiftOut.forall_iff]
    by_cases h1 : count = 1 <;> (try simp only [h1]) <;>
      simp only [ite_true, ite_false, Effects.All, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true] <;>
      constructor <;> intro h <;> intros <;>
      first | exact h _ | exact h _ _ | (apply h <;> exact default)

/-- Kraken's `rcr` after reading `a` and the masked count. -/
theorem rcr_body_all [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (count : Nat) (post : MachineState → Prop) :
    (if count == 0 then s.set dst a p next else
    let t := (BitVec.ofBool s.status.cf ++ a).rotateRight count
    let (cf, v) := (t.msb, t.take w.bits)
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next)).All post ↔
    ∀ c, ({ s with status := (rcrOut w a s.status.cf count).status s.status c }.set dst
      ((rcrOut w a s.status.cf count).value c) p next).All post := by
  by_cases h0 : count = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, rcrOut, ShiftOut.keepAll, ShiftOut.status, ShiftOut.value, FlagOut.val,
      Option.getD]
    exact (forall_const _).symm
  · simp only [h0, beq_iff_eq, ite_false, rcrOut, ShiftOut.status, ShiftOut.value,
      FlagOut.val, Option.getD, ShiftOut.forall_iff]
    by_cases h1 : count = 1 <;> (try simp only [h1]) <;>
      simp only [ite_true, ite_false, Effects.All, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true] <;>
      constructor <;> intro h <;> intros <;>
      first | exact h _ | exact h _ _ | (apply h <;> exact default)

def Shift.rcl : Shift where
  op := .rcl
  digit := 2
  kop := .rcl
  body w dst s p next a count :=
    if count == 0 then s.set dst a p next else
    let t := (BitVec.ofBool s.status.cf ++ a).rotateLeft count
    let (cf, v) := (t.msb, t.take w.bits)
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next)
  interp_eq _ _ _ _ _ _ _ := rfl
  instr := Instr_RCL
  ok _ := True
  out w a cf n := rclOut w a cf n
  spec w _ x cnt σ P := Instr_RCL_run w x cnt σ P
  kout w a cf n := rclOut w a cf n
  body_all w dst s p next a n post := rcl_body_all w dst s p next a n post
  krefine _ _ _ _ c := ⟨c, rfl, fun _ => rfl⟩
  kexact _ _ _ _ _ _ _ _ := rfl
  e_rv1 := rfl
  e_rvcl := rfl
  e_rvi := rfl
  f_rv1 := rfl
  f_rvcl := rfl
  f_rvi := rfl
  rows_eq _ _ _ _ := rfl

def Shift.rcr : Shift where
  op := .rcr
  digit := 3
  kop := .rcr
  body w dst s p next a count :=
    if count == 0 then s.set dst a p next else
    let t := (BitVec.ofBool s.status.cf ++ a).rotateRight count
    let (cf, v) := (t.msb, t.take w.bits)
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next)
  interp_eq _ _ _ _ _ _ _ := rfl
  instr := Instr_RCR
  ok _ := True
  out w a cf n := rcrOut w a cf n
  spec w _ x cnt σ P := Instr_RCR_run w x cnt σ P
  kout w a cf n := rcrOut w a cf n
  body_all w dst s p next a n post := rcr_body_all w dst s p next a n post
  krefine _ _ _ _ c := ⟨c, rfl, fun _ => rfl⟩
  kexact _ _ _ _ _ _ _ _ := rfl
  e_rv1 := rfl
  e_rvcl := rfl
  e_rvi := rfl
  f_rv1 := rfl
  f_rvcl := rfl
  f_rvi := rfl
  rows_eq _ _ _ _ := rfl

theorem ShiftMem.rcl : ShiftMem Shift.rcl :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem ShiftMem.rcr : ShiftMem Shift.rcr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Shift8.rcl : Shift8 Shift.rcl := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Shift8.rcr : Shift8 Shift.rcr := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end KrakenSDM.Spec
