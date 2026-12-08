module

public import KrakenSDM.Proofs.Shift
import all Kraken.Mem

/-!
# `shld` and `shrd`

The double-precision shifts, at 16, 32 and 64 bits, of a register or a memory operand, with bits
from a second register, by `cl` or an immediate. Both sides mask the count to 5 bits (6 at 64
bits); a zero count changes nothing; a count above the operand size (only possible at 16 bits)
leaves the result and every status flag undefined on both sides; otherwise AF is undefined, and OF
too unless the count is 1. `DShift` abstracts the two operations, as `Shift` does the one-operand
shifts, and reuses `Shift`'s `ShiftOut`/`Choice` and its states and relations.
-/

open KrakenSDM KrakenSDM.Spec

@[expose] public section

namespace KrakenSDM.Spec

/-- The code `SHLD` and `SHRD` share, with the result `res` and the carry `cfb` abstracted. -/
def dshiftCode (res : Int → Bits → Bits → Int → Bits) (cfb : Int → Bits → Int → Bits)
    (operand_size : Int) (src1 src2 src3 : Bits) : M Bits := do
  let mut result : Bits := Isa.Zero (operand_size)
  let count := (if (IsaEq.eq operand_size (64 : Int)) then (Isa.Unsigned (Sliceable.slice src3 (0 : Int) (6 : Int)))
    else (Isa.Unsigned (Sliceable.slice src3 (0 : Int) (5 : Int))))
  if (IsaEq.eq count (0 : Int)) then
    result := src1
  else if (decide (count > operand_size)) then
    result := (← Isa.unspec operand_size)
    RFLAGS_write ((← RFLAGS).set_OF (← Isa.unspec 1))
    RFLAGS_write ((← RFLAGS).set_SF (← Isa.unspec 1))
    RFLAGS_write ((← RFLAGS).set_ZF (← Isa.unspec 1))
    RFLAGS_write ((← RFLAGS).set_AF (← Isa.unspec 1))
    RFLAGS_write ((← RFLAGS).set_PF (← Isa.unspec 1))
    RFLAGS_write ((← RFLAGS).set_CF (← Isa.unspec 1))
  else
    result := res operand_size src1 src2 count
    if (IsaEq.eq count (1 : Int)) then
      RFLAGS_write ((← RFLAGS).set_OF (Logic.xor (Sliceable.slice src1 (operand_size - (1 : Int)) (1 : Int))
        (Sliceable.slice result (operand_size - (1 : Int)) (1 : Int))))
    else
      RFLAGS_write ((← RFLAGS).set_OF (← Isa.unspec 1))
    RFLAGS_write ((← RFLAGS).set_SF (Sliceable.slice result (operand_size - (1 : Int)) (1 : Int)))
    RFLAGS_write ((← RFLAGS).set_ZF (Isa.Bit (Isa.Is_Zero result)))
    RFLAGS_write ((← RFLAGS).set_AF (← Isa.unspec 1))
    RFLAGS_write ((← RFLAGS).set_PF (Isa.Bit (Isa.Is_Parity_Even (Sliceable.slice result (0 : Int) (8 : Int)))))
    RFLAGS_write ((← RFLAGS).set_CF (cfb operand_size src1 count))
  return result

theorem Instr_SHLD_eq (os : Int) (a b c : Bits) :
    Instr_SHLD os a b c = dshiftCode (fun os a b k => Sliceable.slice (a ++ b) (os - k) os)
      (fun os a k => Sliceable.slice a (os - k) 1) os a b c := rfl

theorem Instr_SHRD_eq (os : Int) (a b c : Bits) :
    Instr_SHRD os a b c = dshiftCode (fun os a b k => Sliceable.slice (b ++ a) k os)
      (fun _ a k => Sliceable.slice a (k - 1) 1) os a b c := rfl

/-- Every value and flag undefined: a count above the operand size. -/
def ShiftOut.undefAll {n} : ShiftOut n := ⟨none, .undef, .undef, .undef, .undef, .undef, .undef⟩

/-- A double shift of `a` by the masked count `k`, with result `v k` and carry `cf k` for
`0 < k ≤` the width. -/
def dOut (w : Width) (a : BitVec w.bits) (v : Nat → BitVec w.bits) (cf : Nat → Bool) (k : Nat) :
    ShiftOut w.bits :=
  if k == 0 then .keepAll a else if w.bits < k then .undefAll else
  .ofResult (v k) (.set (cf k)) (if k == 1 then .set ((v k).msb != a.msb) else .undef)

theorem run_liftM_unspec (n : Nat) (σ : St) :
    (liftM (Outcome.choose (n : Int).toNat fun x => Outcome.ok (⟨(n : Int).toNat, x⟩ : Bits)) : M Bits).run σ =
      Outcome.choose n (fun x => .ok (⟨n, x⟩, σ)) := rfl

theorem run_liftM_unspec1 (σ : St) :
    (liftM (Outcome.choose (Int.toNat 1) fun x => Outcome.ok (⟨Int.toNat 1, x⟩ : Bits)) : M Bits).run σ =
      Outcome.choose 1 (fun x => .ok (⟨1, x⟩, σ)) := rfl

theorem dshift_run (res : Int → Bits → Bits → Int → Bits) (cfb : Int → Bits → Int → Bits)
    (w : Width) (x y : BitVec w.bits) (v : Nat → BitVec w.bits) (cf : Nat → Bool)
    (hres : ∀ k : Nat, 0 < k → k ≤ w.bits → res w.bits ⟨w.bits, x⟩ ⟨w.bits, y⟩ k = ⟨w.bits, v k⟩)
    (hcf : ∀ k : Nat, 0 < k → k ≤ w.bits → cfb w.bits ⟨w.bits, x⟩ k = ⟨1, BitVec.ofBool (cf k)⟩)
    (cnt : BitVec 8) (σ : St) (P : Bits × St → Prop) :
    ((dshiftCode res cfb w.bits ⟨w.bits, x⟩ ⟨w.bits, y⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (dOut w x v cf (maskCount w cnt)).value c⟩,
        { σ with rflags := (dOut w x v cf (maskCount w cnt)).rflags σ.rflags c }) := by
  have hc : (if IsaEq.eq (w.bits : Int) 64 then Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 6)
      else Isa.Unsigned (Sliceable.slice (⟨8, cnt⟩ : Bits) 0 5)) = (maskCount w cnt : Int) := by
    rw [← count_eq w cnt]; split <;> rfl
  simp only [dshiftCode, hc]
  generalize maskCount w cnt = k
  by_cases hk0 : k = 0
  · subst hk0
    simp only [IsaEq.eq_decide, Int.cast_ofNat_Int, decide_true, ite_true, run_pure, Outcome.All, dOut,
      beq_self_eq_true, ShiftOut.rflags_keepAll]
    exact (forall_const _).symm
  · have hk0' : IsaEq.eq (k : Int) 0 = false := by simp [IsaEq.eq_decide]; omega
    simp only [hk0', Bool.false_eq_true, ite_false]
    by_cases hgt : w.bits < k
    · have hg : decide ((k : Int) > (w.bits : Int)) = true := by simp; omega
      simp only [hg, ite_true, run_bind, Outcome.bind, run_RFLAGS, Isa.unspec, run_liftM_unspec,
        run_liftM_unspec1, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF,
        RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
        show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
        show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
        setSlice_bit, run_RFLAGS_write, run_pure, Outcome.All]
      simp only [ShiftOut.forall_iff, forall_bv1, dOut, hk0, hgt, beq_iff_eq, ite_true, ite_false,
        ShiftOut.value, ShiftOut.rflags, ShiftOut.undefAll, FlagOut.val, Option.getD, BitVec.getLsbD_ofBool,
        decide_true, Bool.true_and]
      exact Iff.rfl
    · have hg : decide ((k : Int) > (w.bits : Int)) = false := decide_eq_false (by omega)
      have hle : k ≤ w.bits := by omega
      simp only [hg, Bool.false_eq_true, ite_false, hres k (by omega) hle, hcf k (by omega) hle]
      have hn : 0 < w.bits := by cases w <;> decide
      have hw1 : ((w.bits : Int) - 1) = ((w.bits - 1 : Nat) : Int) := by omega
      have hc1 : IsaEq.eq (k : Int) 1 = decide (k = 1) := by simp only [IsaEq.eq_decide, decide_eq_decide]; omega
      simp only [hw1, slice_bit, hc1, parity_slice]
      simp only [Isa.unspec, 
        RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF,
        RFLAGS_Type.set_PF, RFLAGS_Type.set_CF, bit_eq, Isa.Is_Zero, Logic.xor, Bits.xor, Bits.same, checked,
        
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
        show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
        show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
        ]
      by_cases h1 : k = 1
      · subst h1
        simp only [decide_true, ite_true, run_RFLAGS_write, Outcome.bind, Outcome.All,
          BitVec.getLsbD_ofBool, BitVec.getLsbD_xor, setWidth_one, Bool.true_and, run_bind, run_RFLAGS, setSlice_bit,
          run_liftM_unspec1, run_pure, 
          ]
        simp only [ShiftOut.forall_iff, forall_bv1, dOut, hgt, beq_iff_eq, ite_true, ite_false,
          ShiftOut.value, ShiftOut.rflags, ShiftOut.ofResult, FlagOut.val, Option.getD, BitVec.getLsbD_ofBool,
          decide_true, Bool.true_and, show (1 : Nat) ≠ 0 from by decide]
        simp only [setStatus, BitVec.msb_eq_getLsbD_last, forall_const, BitVec.take, extractLsb'_zero]
        simp only [show BitVec.zero w.bits = 0 from rfl, Bool.xor_comm (x.getLsbD _)]
      · simp only [h1, decide_false, Bool.false_eq_true, ite_false, run_bind, run_RFLAGS, Outcome.bind,
          run_liftM_unspec1, setSlice_bit, run_RFLAGS_write, Outcome.All, BitVec.getLsbD_ofBool, setWidth_one,
          run_pure]
        simp only [ShiftOut.forall_iff, forall_bv1, dOut, hgt, hk0, h1, beq_iff_eq, ite_false,
          ShiftOut.value, ShiftOut.rflags, ShiftOut.ofResult, FlagOut.val, Option.getD, BitVec.getLsbD_ofBool,
          decide_true, Bool.true_and]
        simp only [setStatus, BitVec.msb_eq_getLsbD_last, forall_const, BitVec.take, extractLsb'_zero,
          show BitVec.zero w.bits = 0 from rfl]

theorem shld_slice (n : Nat) (x y : BitVec n) (k : Nat) (hk : k ≤ n) :
    Sliceable.slice ((⟨n, x⟩ : Bits) ++ ⟨n, y⟩) ((n : Int) - (k : Int)) (n : Int) =
      ⟨n, (((x.append y) <<< k).drop n).setWidth n⟩ := by
  show (⟨_, ((x ++ y) >>> ((n : Int) - (k : Int)).toNat).setWidth _⟩ : Bits) = _
  have : ((n : Int) - (k : Int)).toNat = n - k := by omega
  simp only [Int.toNat_natCast, this]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.drop, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_shiftLeft, BitVec.append_eq, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have h2 : ¬n + i < k := by omega
  by_cases h1 : n - k + i < n
  · simp [h1, h2, hi, show n + i - k = n - k + i by omega, BitVec.getLsbD_eq_getElem]
  · have h3 : ¬ n + i - k < n := by omega
    simp [h1, h2, h3, hi, show n + i - k - n = n - k + i - n by omega]

theorem shrd_slice (n : Nat) (x y : BitVec n) (k : Nat) :
    Sliceable.slice ((⟨n, y⟩ : Bits) ++ ⟨n, x⟩) (k : Int) (n : Int) =
      ⟨n, (((y.append x) >>> k).take n).setWidth n⟩ := by
  show (⟨_, ((y ++ x) >>> (k : Int).toNat).setWidth _⟩ : Bits) = _
  simp only [Int.toNat_natCast]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, hi]

theorem shld_cf (n : Nat) (x : BitVec n) (k : Nat) (hk0 : 0 < k) (hk : k ≤ n) :
    Sliceable.slice (⟨n, x⟩ : Bits) ((n : Int) - (k : Int)) 1 = ⟨1, BitVec.ofBool (x <<< (k - 1)).msb⟩ := by
  rw [show ((n : Int) - (k : Int)) = ((n - k : Nat) : Int) by omega, slice_bit, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_shiftLeft]
  congr 2
  simp only [show n - 1 < n by omega, decide_true, Bool.true_and, show ¬ n - 1 < k - 1 by omega,
    decide_false, Bool.not_false, show n - 1 - (k - 1) = n - k by omega]

theorem shrd_cf (n : Nat) (x : BitVec n) (k : Nat) (hk0 : 0 < k) :
    Sliceable.slice (⟨n, x⟩ : Bits) ((k : Int) - 1) 1 = ⟨1, BitVec.ofBool (x.getLsbD (k - 1))⟩ := by
  rw [show ((k : Int) - 1) = ((k - 1 : Nat) : Int) by omega, slice_bit]

/-- Kraken's `shld`/`shrd` once `a`, `b` and the masked count are read, with the result `v` and
the carry `cf` abstracted. -/
def dbody [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (v : BitVec w.bits) (cf : Bool) (count : Nat) : Effects :=
  if count == 0 then s.set dst a p next else
  (λ setstatus => if count > w.bits then undefined setstatus else
    undefined (λ af =>
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    setstatus (.from_result v { cf, af, of })))) (λ status =>
  (λ setv => if count > w.bits then undefined setv else setv v) (λ v =>
  { s with status }.set dst v p next))

theorem dbody_all [Labels] [AddressSize] (w : Width) (dst : Dst w) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (a : BitVec w.bits) (v : Nat → BitVec w.bits) (cf : Nat → Bool) (n : Nat)
    (post : MachineState → Prop) :
    (dbody w dst s p next a (v n) (cf n) n).All post ↔
      ∀ c, ({ s with status := (dOut w a v cf n).status s.status c }.set dst ((dOut w a v cf n).value c) p
        next).All post := by
  by_cases h0 : n = 0
  · subst h0
    simp only [dbody, beq_self_eq_true, ite_true, dOut, ShiftOut.keepAll, ShiftOut.status, ShiftOut.value,
      FlagOut.val, Option.getD]
    exact (forall_const _).symm
  · by_cases hgt : w.bits < n
    · simp only [dbody, h0, beq_iff_eq, ite_false, gt_iff_lt, hgt, ite_true, Effects.All, dOut, ShiftOut.undefAll,
        ShiftOut.status, ShiftOut.value, FlagOut.val, Option.getD, ShiftOut.forall_iff]
      exact ⟨fun h res of sf zf af pf cf => h ⟨cf, pf, af, zf, sf, of⟩ res,
        fun h st x => h x st.of st.sf st.zf st.af st.pf st.cf⟩
    · simp only [dbody, h0, beq_iff_eq, ite_false, gt_iff_lt, hgt, Effects.All, dOut, ShiftOut.ofResult,
        ShiftOut.status, ShiftOut.value, FlagOut.val, Option.getD, ShiftOut.forall_iff, StatusFlags.from_result]
      by_cases h1 : n = 1 <;> (try simp only [h1]) <;>
        simp only [ite_true, ite_false, Effects.All] <;>
        constructor <;> intro h <;> intros <;>
        first | exact h _ | exact h _ _ | (apply h <;> exact default)

/-- Kraken's `shld` value and carry. -/
def shldV (w : Width) (a b : BitVec w.bits) (k : Nat) : BitVec w.bits := (((a.append b) <<< k).drop w.bits).setWidth _
def shldCf (w : Width) (a : BitVec w.bits) (k : Nat) : Bool := (a <<< (k-1)).msb
/-- Kraken's `shrd` value and carry. -/
def shrdV (w : Width) (a b : BitVec w.bits) (k : Nat) : BitVec w.bits := (((b.append a) >>> k).take w.bits).setWidth _
def shrdCf (w : Width) (a : BitVec w.bits) (k : Nat) : Bool := a.getLsbD (k-1)



alu_form dRVcl from Form.SHLD_GPRv_GPRv_CL over Instr_SHLD
alu_form dRVi from Form.SHLD_GPRv_GPRv_IMMb over Instr_SHLD
alu_form dMVcl from Form.SHLD_MEMv_GPRv_CL over Instr_SHLD
alu_form dMVi from Form.SHLD_MEMv_GPRv_IMMb over Instr_SHLD

/-- The encoding string of a `shld`/`shrd` form: `0F op /r`. -/
def dEnc (opcode : Nat) (memory : Bool) : FormEncoding :=
  { mandatoryPrefix := none, map := .Map_Legacy_1, opcode, plusR := false, modrm := some none, memory,
    operandSize := none, default64 := false }

/-- `shldRows` with its forms abstracted. -/
def dRows (rvcl rvi mvcl mvi : FormName) (val : Val) (w : Width) (dst : Dst w) (src : Reg w)
    (count : ShiftCountExpr) : List Row :=
  if w == .W8 then [] else
  let mem := isMem dst
  match count with
  | .cl => [row w (if mem then mvcl else rvcl) [.ofReg src, .ofRm dst]]
  | .imm8 c =>
    match val c with
    | some v =>
      if -128 ≤ v.toInt ∧ v.toInt < 256 then
        [row w (if mem then mvi else rvi) [.ofReg src, .ofRm dst, .imm (leBytes 1 (v.toInt % 256).toNat)]]
      else []
    | none => []

/-- `dRows` without a `67` is `dRows`. -/
theorem dRows_withAsz_false (rvcl rvi mvcl mvi : FormName) (val : Val) (w : Width) (dst : Dst w) (src : Reg w)
    (cnt : ShiftCountExpr) :
    (dRows rvcl rvi mvcl mvi val w dst src cnt).map (·.withAsz false) = dRows rvcl rvi mvcl mvi val w dst src cnt := by
  unfold dRows
  split
  · rfl
  · cases cnt with
    | cl => rfl
    | imm8 c =>
      dsimp only
      split
      · split <;> rfl
      · rfl

/-- A double-precision shift (`shld`, `shrd`): Kraken's operation, the spec's, and their forms. -/
structure DShift where
  kop : ∀ {w : Width}, Dst w → Reg w → ShiftCountExpr → Operation w
  v : (w : Width) → BitVec w.bits → BitVec w.bits → Nat → BitVec w.bits
  cf : (w : Width) → BitVec w.bits → Nat → Bool
  interp_eq : ∀ [Labels] [AddressSize] (w : Width) (dst : Dst w) (src : Reg w) (c : ShiftCountExpr) p s next jmp,
    Operation.interp (kop dst src c) p s next jmp =
      dst.interp s p (fun a s => src.interp s p (fun b s => let n := c.interpMasked s p w
        dbody w dst s p next a (v w a b n) (cf w a n) n))
  instr : Int → Bits → Bits → Bits → M Bits
  spec : ∀ (w : Width) (x y : BitVec w.bits) (cnt : BitVec 8) (σ : St) (P : Bits × St → Prop),
    ((instr w.bits ⟨w.bits, x⟩ ⟨w.bits, y⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (dOut w x (v w x y) (cf w x) (maskCount w cnt)).value c⟩,
        { σ with rflags := (dOut w x (v w x y) (cf w x) (maskCount w cnt)).rflags σ.rflags c })
  rvcl : FormName
  rvi : FormName
  mvcl : FormName
  mvi : FormName
  opcl : Nat
  opi : Nat
  e_rvcl : rvcl.encoding = dEnc opcl false
  e_rvi : rvi.encoding = dEnc opi false
  e_mvcl : mvcl.encoding = dEnc opcl true
  e_mvi : mvi.encoding = dEnc opi true
  f_rvcl : rvcl.run = dRVcl instr
  f_rvi : rvi.run = dRVi instr
  f_mvcl : mvcl.run = dMVcl instr
  f_mvi : mvi.run = dMVi instr
  rows_eq : ∀ (w : Width) (dst : Dst w) src cnt val,
    rows (.regular .W64 w (kop dst src cnt)) val = dRows rvcl rvi mvcl mvi val w dst src cnt
  /-- At a 32-bit address size, the rows at 64 bits with a `67` (`rows32`). -/
  rows32_eq : ∀ (w : Width) (dst : Dst w) src cnt val,
    rows (.regular .W32 w (kop dst src cnt)) val = rows32 dst.mem? (dRows rvcl rvi mvcl mvi val w dst src cnt) := by
    intros; rfl
  /-- `kop` is legacy-encoded (for `addr64_tac`). -/
  kop_vex : ∀ {w : Width} (d : Dst w) (s : Reg w) (c : ShiftCountExpr), (kop d s c).vex = false := by intros; rfl

attribute [op_legacy] DShift.kop_vex

theorem shld_spec (w : Width) (x y : BitVec w.bits) (cnt : BitVec 8) (σ : St) (P : Bits × St → Prop) :
    ((Instr_SHLD w.bits ⟨w.bits, x⟩ ⟨w.bits, y⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (dOut w x (shldV w x y) (shldCf w x) (maskCount w cnt)).value c⟩,
        { σ with rflags := (dOut w x (shldV w x y) (shldCf w x) (maskCount w cnt)).rflags σ.rflags c }) := by
  rw [Instr_SHLD_eq]
  exact dshift_run _ _ w x y _ _ (fun k _ hk => shld_slice w.bits x y k hk)
    (fun k h0 hk => shld_cf w.bits x k h0 hk) cnt σ P

theorem shrd_spec (w : Width) (x y : BitVec w.bits) (cnt : BitVec 8) (σ : St) (P : Bits × St → Prop) :
    ((Instr_SHRD w.bits ⟨w.bits, x⟩ ⟨w.bits, y⟩ ⟨8, cnt⟩).run σ).All P ↔
      ∀ c, P (⟨w.bits, (dOut w x (shrdV w x y) (shrdCf w x) (maskCount w cnt)).value c⟩,
        { σ with rflags := (dOut w x (shrdV w x y) (shrdCf w x) (maskCount w cnt)).rflags σ.rflags c }) := by
  rw [Instr_SHRD_eq]
  exact dshift_run _ _ w x y _ _ (fun k _ _ => shrd_slice w.bits x y k)
    (fun k h0 _ => shrd_cf w.bits x k h0) cnt σ P

def DShift.shld : DShift where
  kop := .shld
  v := shldV
  cf := shldCf
  interp_eq _ _ _ _ _ _ _ _ := rfl
  instr := Instr_SHLD
  spec := shld_spec
  rvcl := .SHLD_GPRv_GPRv_CL
  rvi := .SHLD_GPRv_GPRv_IMMb
  mvcl := .SHLD_MEMv_GPRv_CL
  mvi := .SHLD_MEMv_GPRv_IMMb
  opcl := 0xA5
  opi := 0xA4
  e_rvcl := rfl
  e_rvi := rfl
  e_mvcl := rfl
  e_mvi := rfl
  f_rvcl := rfl
  f_rvi := rfl
  f_mvcl := rfl
  f_mvi := rfl
  rows_eq _ _ _ _ _ := rfl

def DShift.shrd : DShift where
  kop := .shrd
  v := shrdV
  cf := shrdCf
  interp_eq _ _ _ _ _ _ _ _ := rfl
  instr := Instr_SHRD
  spec := shrd_spec
  rvcl := .SHRD_GPRv_GPRv_CL
  rvi := .SHRD_GPRv_GPRv_IMMb
  mvcl := .SHRD_MEMv_GPRv_CL
  mvi := .SHRD_MEMv_GPRv_IMMb
  opcl := 0xAD
  opi := 0xAC
  e_rvcl := rfl
  e_rvi := rfl
  e_mvcl := rfl
  e_mvi := rfl
  f_rvcl := rfl
  f_rvi := rfl
  f_mvcl := rfl
  f_mvi := rfl
  rows_eq _ _ _ _ _ := rfl

namespace DShift
variable (D : DShift)

/-- The output for `a` and `b` at width `w` and masked count `n`. -/
abbrev O (w : Width) (a b : BitVec w.bits) (n : Nat) : ShiftOut w.bits := dOut w a (D.v w a b) (D.cf w a) n

theorem body_reg [Labels] (w : Width) (d : Reg64) (s : MachineData) (p : Std.Rco Int64) (b : BitVec w.bits)
    (n : Nat) (post : MachineState → Prop) :
    (@dbody _ ⟨.W64⟩ w (.reg (.low d w)) s p (fun s' => .done ⟨s', p.upper⟩) (s.regs.get (.low d w))
      (D.v w (s.regs.get (.low d w)) b n) (D.cf w (s.regs.get (.low d w)) n) n).All post ↔
    ∀ c, post (Shift.K w d (D.O w (s.regs.get (.low d w)) b n) s p.upper c) := by
  rw [@dbody_all _ ⟨.W64⟩]
  rfl

theorem interp_rcl [Labels] (w : Width) (d r : Reg64) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (D.kop (.reg (.low d w)) (.low r w) .cl)) s p).All post ↔
    ∀ c, post (Shift.K w d (D.O w (s.regs.get (.low d w)) (s.regs.get (.low r w))
      (maskCount w (s.regs.rcx.toBitVec.take 8))) s p.upper c) := by
  simp only [Kraken.run, Instr.interp, Effects.All]
  rw [@interp_eq D _ ⟨.W64⟩]
  exact D.body_reg w d s p _ _ post

theorem interp_ri [Labels] (w : Width) (d r : Reg64) (k : ConstExpr) (s : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : k.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (D.kop (.reg (.low d w)) (.low r w) (.imm8 k))) s p).All post ↔
      ∀ c, post (Shift.K w d (D.O w (s.regs.get (.low d w)) (s.regs.get (.low r w))
        (maskCount w (v.toBitVec.take 8))) s p.upper c) := by
  simp only [Kraken.run, Instr.interp, Effects.All]
  rw [@interp_eq D _ ⟨.W64⟩]
  simp only [RegOrMem.interp, Reg.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    interp!_of_value hv]
  simp only [D.body_reg]
  rfl

theorem RVcl_all (w : Width) (hw : Wide w) (d r : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, r.num % 8, d.num % 8)) (hR : e.fields.rexR = r.num / 8)
    (hB : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) (P : Unit × St → Prop) :
    ((step (D.rvcl.run (e.decode pc σ.ds))).run σ).All P ↔
      ∀ c, P ((), Shift.post w d (D.O w ((σ.gpr d.fin).setWidth w.bits) ((σ.gpr r.fin).setWidth w.bits)
        (maskCount w ((σ.gpr 1).setWidth 8))) σ (pc + BitVec.ofNat 64 e.ipOffset) c) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx r := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  rw [D.f_rvcl]
  delta dRVcl
  simp only [step, hdr, hsr, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Read_GPR_run, hlma, hcs, slice_low,
    Shift.CL_run, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write]
  simp only [Outcome.All_bind]
  rw [D.spec w]
  simp only [Write_GPR_run_w, hlma, hcs, hw, Outcome.bind, run_Next_IP, run_RIP_write, run_Branch_Taken,
    Bool.false_eq_true, ite_false, run_bind, Outcome.All]
  rfl

theorem RVi_all (w : Width) (hw : Wide w) (d r : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, r.num % 8, d.num % 8)) (hR : e.fields.rexR = r.num / 8)
    (hB : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ))
    (P : Unit × St → Prop) :
    ((step (D.rvi.run (e.decode pc σ.ds))).run σ).All P ↔
      ∀ c, P ((), Shift.post w d (D.O w ((σ.gpr d.fin).setWidth w.bits) ((σ.gpr r.fin).setWidth w.bits)
        (maskCount w x)) σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64) c) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx r := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  rw [D.f_rvi]
  delta dRVi
  simp only [step, hdr, hsr, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_GPR_run (resetStep σ) hlma hcs, Outcome.bind, hfetch, cond_LockPrefix_run, slice_low, hlock,
    Bool.false_eq_true, ite_false, hip, run_bind, run_Next_IP_write]
  simp only [Outcome.All_bind]
  rw [D.spec w]
  simp only [Write_GPR_run_w (σ := { resetStep σ with rflags := _, nextIp := _ }) hlma hcs, hw, 
    run_Branch_Taken, Outcome.All]
  rfl

theorem encode_rcl (w : Width) (hw : Wide w) (d r : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (D.kop (.reg (.low d w)) (.low r w) .cl)) choice val = some e) :
    e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧ e.fields.modrm = some (3, r.num % 8, d.num % 8) ∧
      e.fields.rexR = r.num / 8 ∧ e.fields.rexB = d.num / 8 ∧ e.form = D.rvcl := by
  obtain ⟨q, hq, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [D.rows_eq] at hq
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [dRows, h8, isMem, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ite_false] at hq
  subst hq
  have he := D.e_rvcl
  simp only [row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor] at hm
  rw [he] at hm
  cases w <;> try exact absurd hw id
  all_goals
    simp [Row.encode, 
      dEnc, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Width.beq_eq,
      Fields.finish, Fields.rex?, List.foldlM] at hm
    subst hm
    simp (config := {decide := true}) <;> omega

theorem encode_ri (w : Width) (hw : Wide w) (d r : Reg64) (k : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (D.kop (.reg (.low d w)) (.low r w) (.imm8 k))) choice val = some e) :
    ∃ v, val k = some v ∧ e.operandSize = w.bits ∧ e.form = D.rvi ∧
      e.fields.modrm = some (3, r.num % 8, d.num % 8) ∧ e.fields.rexR = r.num / 8 ∧ e.fields.rexB = d.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length := by
  obtain ⟨q, hq, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [D.rows_eq] at hq
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [dRows, h8, isMem, Bool.false_eq_true, ite_false] at hq
  cases hv : val k with
  | none => simp [hv] at hq
  | some v =>
  refine ⟨v, rfl, ?_⟩
  simp only [hv] at hq
  split at hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    have hi := D.e_rvi
    simp only [row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor] at hm
    rw [hi] at hm
    cases w <;> try exact absurd hw id
    all_goals
      simp [Row.encode, 
        dEnc, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Width.beq_eq,
        Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      simp (config := {decide := true}) [leBytes]
      all_goals (repeat' split) <;> simp [] <;> omega
  · simp at hq

theorem rcl_matches (w : Width) (hw : Wide w) (d r : Reg64) :
    MatchesSDM (.regular .W64 w (D.kop (.reg (.low d w)) (.low r w) .cl)) := by
  refine matches_of_stepAll (Choice w.bits) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨ho, hlen, hrm, hR, hB, hform⟩ := D.encode_rcl w hw d r choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : s₀.regs.get (.low d w) = (σ.gpr d.fin).setWidth w.bits := by rw [Reg64s.get_low, ← hrel.gpr]
  have hy : s₀.regs.get (.low r w) = (σ.gpr r.fin).setWidth w.bits := by rw [Reg64s.get_low, ← hrel.gpr]
  refine ⟨Shift.post w d (D.O w ((σ.gpr d.fin).setWidth w.bits) ((σ.gpr r.fin).setWidth w.bits)
    (maskCount w ((σ.gpr 1).setWidth 8))) σ p.upper.toBitVec, _, fun P => ?_, fun c => ?_,
    fun post => (D.interp_rcl w d r s₀ p post).trans (by rw [hx, hy, Shift.rcx_take s₀ σ _ hrel])⟩
  · rw [Sdm.runAt, hform, ← hu]
    exact D.RVcl_all w hw d r σ hinv _ e hrm hR hB ho P
  · have hr := Shift.rel w hw d (D.O w ((σ.gpr d.fin).setWidth w.bits) ((σ.gpr r.fin).setWidth w.bits)
      (maskCount w ((σ.gpr 1).setWidth 8))) s₀ σ p.upper _ hinv hrel c
    exact ⟨hr.1, rfl, hr.2⟩

theorem ri_matches (w : Width) (hw : Wide w) (d r : Reg64) (k : ConstExpr) :
    MatchesSDM (.regular .W64 w (D.kop (.reg (.low d w)) (.low r w) (.imm8 k))) := by
  refine matches_of_stepAll (Choice w.bits) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, ho, hform, hrm, hR, hB, hd, h15, hle⟩ := D.encode_ri w hw d r k choice _ e he
  have hx : s₀.regs.get (.low d w) = (σ.gpr d.fin).setWidth w.bits := by rw [Reg64s.get_low, ← hrel.gpr]
  have hy : s₀.regs.get (.low r w) = (σ.gpr r.fin).setWidth w.bits := by rw [Reg64s.get_low, ← hrel.gpr]
  have hK : ∀ post, (Kraken.run (.regular .W64 w (D.kop (.reg (.low d w)) (.low r w) (.imm8 k))) s₀ p).All post ↔
      ∀ c, post (Shift.K w d (D.O w ((σ.gpr d.fin).setWidth w.bits) ((σ.gpr r.fin).setWidth w.bits)
        (maskCount w (v.toBitVec.take 8))) s₀ p.upper c) :=
    fun post => by rw [D.interp_ri w d r k s₀ p hv post, hx, hy]
  refine ⟨Shift.post w d (D.O w ((σ.gpr d.fin).setWidth w.bits) ((σ.gpr r.fin).setWidth w.bits)
    (maskCount w (v.toBitVec.take 8))) σ p.upper.toBitVec, _, fun P => ?_, fun c => ?_, hK⟩
  · have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
    have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
    have hσ := Inv_resetStep σ hinv
    obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
    have := D.RVi_all w hw d r σ hinv _ e hrm hR hB ho _ hf P
    rw [Shift.imm_byte, ← hup] at this
    rw [Sdm.runAt, hform]; exact this
  · have hr := Shift.rel w hw d (D.O w ((σ.gpr d.fin).setWidth w.bits) ((σ.gpr r.fin).setWidth w.bits)
      (maskCount w (v.toBitVec.take 8))) s₀ σ p.upper _ hinv hrel c
    exact ⟨hr.1, rfl, hr.2⟩

theorem body_mem [Labels] (aw w : Width) (m : AddrExpr) (s : MachineData) (p : Std.Rco Int64) (d : Int64)
    (hd : m.disp.value p = some d) (a b : BitVec w.bits) (n : Nat) (i : Int)
    (hload : Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes = some i)
    (post : MachineState → Prop) :
    (@dbody _ ⟨aw⟩ w (.mem m) s p (fun s' => .done ⟨s', p.upper⟩) a (D.v w a b n) (D.cf w a n) n).All post ↔
    ∀ c, post (Shift.KM w (memAddrA aw s.regs.get64 p.upper.toBitVec m d) (D.O w a b n) s p.upper c) := by
  rw [@dbody_all _ ⟨aw⟩]
  apply forall_congr'; intro c
  simp only [MachineData.set, MachineData.store]
  simp only [interp_addrA hd, Effects.All_require_write_access, zeroExtend_memAddr,
    BitVec.truncate_eq_setWidth, hload, Effects.All]
  rfl

theorem interp_mcl [Labels] (aw w : Width) (m : AddrExpr) (r : Reg64) (s : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.value p = some d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (D.kop (.mem m) (.low r w) .cl)) s p).All post ↔
    ∃ i, Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      ∀ c, post (Shift.KM w (memAddrA aw s.regs.get64 p.upper.toBitVec m d)
        (D.O w (BitVec.ofInt w.bits i) (s.regs.get (.low r w)) (maskCount w (s.regs.rcx.toBitVec.take 8)))
        s p.upper c) := by
  simp only [Kraken.run, Instr.interp, Effects.All]
  rw [@interp_eq D _ ⟨aw⟩]
  simp only [RegOrMem.interp, MachineData.load]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases h : Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    exact D.body_mem aw w m s p d hd _ _ _ i h post

theorem interp_mi [Labels] (aw w : Width) (m : AddrExpr) (r : Reg64) (k : ConstExpr) (s : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.value p = some d) {v : Int64} (hv : k.value p = some v)
    (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (D.kop (.mem m) (.low r w) (.imm8 k))) s p).All post ↔
    ∃ i, Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      ∀ c, post (Shift.KM w (memAddrA aw s.regs.get64 p.upper.toBitVec m d)
        (D.O w (BitVec.ofInt w.bits i) (s.regs.get (.low r w)) (maskCount w (v.toBitVec.take 8))) s p.upper c) := by
  simp only [Kraken.run, Instr.interp, Effects.All]
  rw [@interp_eq D _ ⟨aw⟩]
  simp only [RegOrMem.interp, MachineData.load]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases h : Mem.loadInt s.dmem (memAddrA aw s.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left', Reg.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
      interp!_of_value hv]
    exact D.body_mem aw w m s p d hd _ _ _ i h post

/-- What a double shift of memory does once memory has been read. -/
def memTail (w : Width) (seg : Segment) (addr nip : BitVec 64) (b cnt src1 : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← D.instr (w.bits : Int) src1 b cnt
  Logical_Mem_Write seg ⟨64, addr⟩ r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem MVcl_step (w : Width) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (md rm : Nat) (r : Reg64)
    (hmodrm : e.fields.modrm = some (md, r.num % 8, rm)) (hR : e.fields.rexR = r.num / 8) (ho : e.operandSize = w.bits)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (D.mvcl.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun q =>
          (D.memTail w seg addr nip ⟨w.bits, (σ.gpr r.fin).setWidth w.bits⟩ ⟨8, (σ.gpr 1).setWidth 8⟩ q.1).run q.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      idx r := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, idx_bits]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  rw [D.f_mvcl]
  delta dMVcl
  simp only [step, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, Shift.CL_run, hH, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, slice_low,
    Outcome.bind_assoc, memTail, run_bind]
  rfl

theorem MVi_step (w : Width) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (md rm : Nat) (r : Reg64)
    (hmodrm : e.fields.modrm = some (md, r.num % 8, rm)) (hR : e.fields.rexR = r.num / 8) (ho : e.operandSize = w.bits)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip upper : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (D.mvi.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun q =>
          (D.memTail w seg addr upper ⟨w.bits, (σ.gpr r.fin).setWidth w.bits⟩ ⟨8, x⟩ q.1).run q.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      idx r := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, idx_bits]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  rw [D.f_mvi]
  delta dMVi
  simp only [step, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hfetch, hip, hH, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, slice_low,
    Outcome.bind_assoc, memTail, run_bind]
  rfl

theorem memTail_run (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg)
    (addr nip : BitVec 64) (b : BitVec w.bits) (cnt : BitVec 8) (i : Int)
    (hload : Mem.loadInt dmem addr w.bytes = some i) :
    ((D.memTail w seg addr nip ⟨w.bits, b⟩ ⟨8, cnt⟩ ⟨w.bits, BitVec.ofInt w.bits i⟩).run (resetStep σ)).PicksAll
      fun c => ((), Shift.memPost w addr (D.O w (BitVec.ofInt w.bits i) b (maskCount w cnt)) σ nip c) := by
  intro P
  have hσ := Inv_resetStep σ h
  simp only [memTail, run_bind, run_Next_IP_write, Outcome.bind, Outcome.All_bind]
  rw [D.spec w]
  apply forall_congr'; intro c
  refine (Outcome.Det.all (Logical_Mem_Write_det_w w _ ?_ dmem ?_ hlow seg hseg addr i hload _) _).trans ?_
  · exact hσ.congr rfl (by simp only [ShiftOut.rflags, setStatus_ac])
  · exact hm
  simp only [run_Branch_Taken, 
    Outcome.All]
  rfl

/-- The rows of a double shift of memory at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem mem_rows {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (src : Reg w) (cnt : ShiftCountExpr)
    (val : Val) (q : Row) (hq : q ∈ rows (.regular aw w (D.kop (.mem m) src cnt)) val) :
    q ∈ (dRows D.rvcl D.rvi D.mvcl D.mvi val w (.mem m) src cnt).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [D.rows32_eq] at hq; unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · rw [D.rows_eq, ← dRows_withAsz_false] at hq; exact hq

theorem encode_mcl {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (r : Reg64) (choice : Nat)
    (val : Val) (e : Enc) (he : encode (.regular aw w (D.kop (.mem m) (.low r w) .cl)) choice val = some e) :
    e.form = D.mvcl ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, r.num % 8, rm) ∧ e.fields.rexR = r.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨q, hq, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hq := D.mem_rows haw w m _ _ val q hq
  generalize (aw == .W32) = a at hq ⊢
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [dRows, h8, isMem, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    Bool.false_eq_true, ite_false, ite_true] at hq
  subst hq
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low r w)) m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, D.e_mvcl, dEnc, Place.ofRm], rfl⟩)
      e he
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨by simp [hf, Row.withAsz, row, formRow], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl],
    by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id |
    simp [Row.withAsz, row, formRow, D.e_mvcl, dEnc, FormEncoding.sizeFor, Width.beq_eq]

theorem encode_mi {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (r : Reg64) (k : ConstExpr)
    (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw w (D.kop (.mem m) (.low r w) (.imm8 k))) choice val = some e) :
    ∃ v, val k = some v ∧ e.form = D.mvi ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, r.num % 8, rm) ∧ e.fields.rexR = r.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧
        e.bytes.length ≤ 15 := by
  obtain ⟨q, hq, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hq := D.mem_rows haw w m _ _ val q hq
  generalize (aw == .W32) = a at hq ⊢
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [dRows, h8, isMem, Bool.false_eq_true, ite_false, ite_true] at hq
  cases hv : val k with
  | none => simp [hv] at hq
  | some v =>
  refine ⟨v, rfl, ?_⟩
  simp only [hv] at hq
  split at hq
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low r w)) m
        (leBytes 1 (v.toInt % 256).toNat) (imm1_len_le _ _ _ (by simp [leBytes]))
        (Or.inr (by simp [Row.withAsz, row, formRow, FormName.digits, D.e_mvi, dEnc, Place.ofRm])) e he
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    refine ⟨by simp [hf, Row.withAsz, row, formRow], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl],
      by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
    rw [ho]; cases w <;> first | exact absurd hw id |
      simp [Row.withAsz, row, formRow, D.e_mvi, dEnc, FormEncoding.sizeFor, Width.beq_eq]
  · simp at hq

theorem mcl_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (r : Reg64) :
    MatchesSDM (.regular aw w (D.kop (.mem m) (.low r w) .cl)) := by
  refine matches_of_memAllA (Choice w.bits) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    D.encode_mcl haw w hw m r choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := D.MVcl_step w σ hinv p.lower.toBitVec e md rm r hrm hR ho haw hasz _ _ hEA
  have hcnt := Shift.rcx_take s₀ σ _ hrel
  have hy : s₀.regs.get (.low r w) = (σ.gpr r.fin).setWidth w.bits := by rw [Reg64s.get_low, ← hrel.gpr]
  refine ⟨_, w, seg, _, .Memory_Read_Modify_Write, _,
    fun i c => Shift.memPost w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (D.O w (BitVec.ofInt w.bits i) ((σ.gpr r.fin).setWidth w.bits) (maskCount w ((σ.gpr 1).setWidth 8))) σ
      p.upper.toBitVec c,
    fun i c => Shift.KM w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (D.O w (BitVec.ofInt w.bits i) ((σ.gpr r.fin).setWidth w.bits) (maskCount w ((σ.gpr 1).setWidth 8))) s₀
      p.upper c,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, by simp only [Sdm.runAtA, hform]; exact hstep,
    fun post => ?_, fun i hload => ⟨D.memTail_run w σ hinv s₀.dmem hrel.mem
      hrel.memLow seg hseg _ _ _ _ i hload, fun c =>
      have hr := Shift.mem_rel w _ (D.O w (BitVec.ofInt w.bits i) ((σ.gpr r.fin).setWidth w.bits)
        (maskCount w ((σ.gpr 1).setWidth 8))) s₀ σ p.upper _ hinv hrel i hload c
      ⟨hr.1, rfl, hr.2⟩⟩⟩
  rw [D.interp_mcl aw w m r s₀ p d hd, hcnt, hy]

theorem mi_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (r : Reg64) (k : ConstExpr) :
    MatchesSDM (.regular aw w (D.kop (.mem m) (.low r w) (.imm8 k))) := by
  refine matches_of_memAllA (Choice w.bits) _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    D.encode_mi haw w hw m r k choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre _ hbytes h15
  rw [hpre] at hEA
  have hrip : σ.rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  have hplaced' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hhead : (pre ++ tail).length = pre.length + tail.length := List.length_append
  obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
  rw [hhead, hpre] at hf hup
  obtain ⟨seg, hseg, hs⟩ := D.MVi_step w σ hinv _ e _ _ r hrm hR ho haw hasz _ _ _ hEA hup.symm _ hf
  have hstep : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ (w.bits : Int)
        .Memory_Read_Modify_Write).run (resetStep σ)).bind fun q =>
        (D.memTail w seg (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) p.upper.toBitVec
          ⟨w.bits, (σ.gpr r.fin).setWidth w.bits⟩ ⟨8, v.toBitVec.take 8⟩ q.1).run q.2 := by
    simp only [Sdm.runAtA, hform]
    rw [hs, Shift.imm_byte]
  have hy : s₀.regs.get (.low r w) = (σ.gpr r.fin).setWidth w.bits := by rw [Reg64s.get_low, ← hrel.gpr]
  refine ⟨_, w, seg, _, .Memory_Read_Modify_Write, _,
    fun i c => Shift.memPost w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (D.O w (BitVec.ofInt w.bits i) ((σ.gpr r.fin).setWidth w.bits) (maskCount w (v.toBitVec.take 8))) σ
      p.upper.toBitVec c,
    fun i c => Shift.KM w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d)
      (D.O w (BitVec.ofInt w.bits i) ((σ.gpr r.fin).setWidth w.bits) (maskCount w (v.toBitVec.take 8))) s₀
      p.upper c,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep,
    fun post => ?_, fun i hload => ⟨D.memTail_run w σ hinv s₀.dmem hrel.mem
      hrel.memLow seg hseg _ _ _ _ i hload, fun c =>
      have hr := Shift.mem_rel w _ (D.O w (BitVec.ofInt w.bits i) ((σ.gpr r.fin).setWidth w.bits)
        (maskCount w (v.toBitVec.take 8))) s₀ σ p.upper _ hinv hrel i hload c
      ⟨hr.1, rfl, hr.2⟩⟩⟩
  rw [D.interp_mi aw w m r k s₀ p d hd hv, hy]

/-- Whenever a double shift by `cl` is encodable, one of its rows encodes and is like its one row
(`placeable_of_row`). -/
theorem cl_row (w : Width) (dst : Dst w) (src : Reg w) (val : Val)
    (hp : ((Instr.regular .W64 w (D.kop dst src .cl)).inScope &&
      (Instr.regular .W64 w (D.kop dst src .cl)).isEncodable val) = true) :
    ∃ q ∈ rows (.regular .W64 w (D.kop dst src .cl)) val,
      q.Like (row w (if isMem dst then D.mvcl else D.rvcl) [.ofReg src, .ofRm dst]) ∧ (q.encode val false).isSome := by
  obtain ⟨q, hq, hs⟩ := exists_row _ val hp
  refine ⟨q, hq, ?_, hs⟩
  rw [D.rows_eq] at hq
  simp only [dRows] at hq
  split at hq
  · simp at hq
  · simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, rfl, rfl, Places.Like.refl _⟩

theorem cl_placeable (w : Width) (dst : Dst w) (src : Reg w) :
    Placeable (.regular .W64 w (D.kop dst src .cl)) :=
  placeable_of_row _ _ (D.cl_row w dst src)

/-- Whenever a double shift by an immediate is encodable, one of its rows encodes and is like the
one for the immediate 0 (`placeable_of_row`). -/
theorem i_row (w : Width) (dst : Dst w) (src : Reg w) (k : ConstExpr) (val : Val)
    (hp : ((Instr.regular .W64 w (D.kop dst src (.imm8 k))).inScope &&
      (Instr.regular .W64 w (D.kop dst src (.imm8 k))).isEncodable val) = true) :
    ∃ q ∈ rows (.regular .W64 w (D.kop dst src (.imm8 k))) val,
      q.Like (row w (if isMem dst then D.mvi else D.rvi) [.ofReg src, .ofRm dst, .imm (leBytes 1 0)]) ∧
        (q.encode val false).isSome := by
  obtain ⟨q, hq, hs⟩ := exists_row _ val hp
  refine ⟨q, hq, ?_, hs⟩
  rw [D.rows_eq] at hq
  simp only [dRows] at hq
  split at hq
  · simp at hq
  · cases hv : val k with
    | none => simp [hv] at hq
    | some v =>
    simp only [hv] at hq
    split at hq
    · simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨rfl, rfl, rfl, Places.Like.append_left (.cons (.inl rfl) (.cons (.inl rfl)
        (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil))) _⟩
    · simp at hq

theorem i_placeable (w : Width) (dst : Dst w) (src : Reg w) (k : ConstExpr) :
    Placeable (.regular .W64 w (D.kop dst src (.imm8 k))) :=
  placeable_of_row _ _ (D.i_row w dst src k)

end DShift

end KrakenSDM.Spec
