module

public import KrakenSDM.Env

/-!
# Simplification lemmas for generated code (layer L0)

Facts about `Isa` and `Env` that let `simp` run generated code symbolically: monad plumbing,
widths of `Bits` operations, and the standard library over `BitVec`.
-/

@[expose] public section

namespace KrakenSDM

@[simp] theorem Outcome.bind_ok {α β} (a : α) (f : α → Outcome β) : (Outcome.ok a).bind f = f a := rfl
@[simp] theorem Outcome.bind_exc {α β} (v : Int) (f : α → Outcome β) : (Outcome.exc v).bind f = .exc v := rfl
@[simp] theorem Outcome.bind_fail {α β} (m : String) (f : α → Outcome β) :
    (Outcome.fail m).bind f = .fail m := rfl
@[simp] theorem Outcome.bind_choose {α β} (w : Nat) (k : BitVec w → Outcome α) (f : α → Outcome β) :
    (Outcome.choose w k).bind f = .choose w (fun x => (k x).bind f) := rfl
@[simp] theorem Outcome.bind_eq {α β} (x : Outcome α) (f : α → Outcome β) : x >>= f = x.bind f := rfl
@[simp] theorem Outcome.pure_eq {α} (a : α) : (pure a : Outcome α) = .ok a := rfl

theorem Outcome.All_bind {α β} (x : Outcome α) (f : α → Outcome β) (P : β → Prop) :
    (x.bind f).All P ↔ x.All (fun a => (f a).All P) := by
  induction x with
  | ok a => rfl
  | exc v => rfl
  | fail m => rfl
  | choose w k ih => simp only [Outcome.bind, Outcome.All, ih]

/-- Every behaviour of `x` is a normal return of `a`, whatever values its `UNSPECIFIED`s take. -/
def Outcome.Det {α} (x : Outcome α) (a : α) : Prop := x.All (· = a)

/-- A deterministic outcome satisfies `P` exactly when its value does. -/
theorem Outcome.Det.all {α} {x : Outcome α} {a : α} (h : x.Det a) (P : α → Prop) : x.All P ↔ P a := by
  induction x with
  | ok b => cases h; rfl
  | exc v => exact absurd h id
  | fail m => exact absurd h id
  | choose w k ih => exact ⟨fun hk => (ih 0 (h 0)).mp (hk 0), fun hp v => (ih v (h v)).mpr hp⟩

theorem Outcome.Det.bind {α β} {x : Outcome α} {a : α} (h : x.Det a) (f : α → Outcome β) (P : β → Prop) :
    (x.bind f).All P ↔ (f a).All P := by
  rw [Outcome.All_bind]; exact h.all _

theorem Outcome.Det.bind_det {α β} {x : Outcome α} {a : α} (h : x.Det a) {f : α → Outcome β} {b : β}
    (hf : (f a).Det b) : (x.bind f).Det b := (h.bind f _).mpr hf

theorem Outcome.det_of_eq {α} {x : Outcome α} {a : α} (h : x = .ok a) : x.Det a := by subst h; rfl

theorem Outcome.All.imp {α} {x : Outcome α} {P Q : α → Prop} (h : x.All P) (hpq : ∀ a, P a → Q a) : x.All Q := by
  induction x with
  | ok a => exact hpq a h
  | exc v => exact h
  | fail m => exact h
  | choose w k ih => exact fun v => ih v (h v)

theorem Outcome.All.bind_of {α β} {x : Outcome α} {Q : α → Prop} {f : α → Outcome β} {P : β → Prop}
    (hx : x.All Q) (hf : ∀ a, Q a → (f a).All P) : (x.bind f).All P :=
  (Outcome.All_bind _ _ _).mpr (hx.imp hf)

/-- Every normal return of `x` satisfies `P`; unlike `All`, exceptions and failures are allowed. -/
def Outcome.Ok {α} (P : α → Prop) : Outcome α → Prop
  | .ok a => P a
  | .exc _ => True
  | .fail _ => True
  | .choose _ k => ∀ x, (k x).Ok P

theorem Outcome.Ok.bind {α β} {x : Outcome α} {Q : α → Prop} {f : α → Outcome β} {P : β → Prop}
    (hx : x.Ok Q) (hf : ∀ a, Q a → (f a).Ok P) : (x.bind f).Ok P := by
  induction x with
  | ok a => exact hf a hx
  | exc v => trivial
  | fail m => trivial
  | choose w k ih => exact fun v => ih v (hx v)

theorem Outcome.All.ok {α} {x : Outcome α} {P : α → Prop} (h : x.All P) : x.Ok P := by
  induction x with
  | ok a => exact h
  | exc v => trivial
  | fail m => trivial
  | choose w k ih => exact fun v => ih v (h v)

/-- If every normal return of `x` leads to a fault, so does `x` followed by `f`. -/
theorem Outcome.Ok.not_all_bind {α β} {x : Outcome α} {Q : α → Prop} {f : α → Outcome β} {P : β → Prop}
    (hx : x.Ok Q) (hf : ∀ a, Q a → ¬ (f a).All P) : ¬ (x.bind f).All P := by
  induction x with
  | ok a => exact hf a hx
  | exc v => exact id
  | fail m => exact id
  | choose w k ih => exact fun h => ih 0 (hx 0) (h 0)

theorem Outcome.bind_assoc {α β γ} (x : Outcome α) (f : α → Outcome β) (g : β → Outcome γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by
  induction x with
  | ok a => rfl
  | exc v => rfl
  | fail m => rfl
  | choose w k ih => simp only [Outcome.bind, ih]

theorem Bits.ext' {w w' : Nat} (v : BitVec w) (v' : BitVec w') (h : w = w') (hv : v.cast h = v') :
    (⟨w, v⟩ : Bits) = ⟨w', v'⟩ := by subst h; simp_all

@[simp] theorem Bits.mk_inj {w : Nat} (v v' : BitVec w) : (⟨w, v⟩ : Bits) = ⟨w, v'⟩ ↔ v = v' := by
  constructor <;> intro h <;> cases h <;> rfl

-- Integer literals as generated code writes them

@[simp] theorem Int.toNat_lit (n : Nat) : (OfNat.ofNat n : Int).toNat = OfNat.ofNat n := rfl
@[simp] theorem Int.shiftRight_zero' (x : Int) : x >>> (0 : Nat) = x := by
  simp [Int.shiftRight_eq_div_pow]
@[simp] theorem BitVec.ushiftRight_zero' {w} (x : BitVec w) : x >>> (0 : Nat) = x := by simp

theorem BitVec.ofInt_natAdd {n} (a b : BitVec n) : BitVec.ofInt n ((a.toNat : Int) + b.toNat) = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt, BitVec.toNat_add]
  exact_mod_cast Int.toNat_natCast _

-- Equality and the checked operations

@[simp] theorem IsaEq.eq_decide {α} [DecidableEq α] (a b : α) :
    @IsaEq.eq α instIsaEqOfDecidableEq a b = decide (a = b) := rfl
@[simp] theorem IsaEq.eq_bits (a b : Bits) : IsaEq.eq a b = decide (a = b) := rfl
@[simp] theorem Bits.add_mk {n} (a b : BitVec n) : (⟨n, a⟩ : Bits) + ⟨n, b⟩ = ⟨n, a + b⟩ := by
  simp [HAdd.hAdd, Bits.same]

-- Widths

@[simp] theorem Isa.setSlice_mk {n} (x : BitVec n) (lo w : Int) (v : Bits) :
    Isa.setSlice ⟨n, x⟩ lo w v = ⟨n, (x &&& ~~~((BitVec.allOnes w.toNat).setWidth n <<< lo.toNat)) |||
      ((v.v.setWidth w.toNat).setWidth n <<< lo.toNat)⟩ := rfl
theorem Isa.setSlice_w (x : Bits) (lo w : Int) (v : Bits) : (Isa.setSlice x lo w v).w = x.w := rfl
@[simp] theorem Sliceable.slice_mk {n} (x : BitVec n) (lo w : Int) :
    Sliceable.slice (⟨n, x⟩ : Bits) lo w = ⟨w.toNat, (x >>> lo.toNat).setWidth w.toNat⟩ := rfl
@[simp] theorem Sliceable.slice_int (x : Int) (lo w : Int) :
    Sliceable.slice x lo w = ⟨w.toNat, BitVec.ofInt w.toNat (x >>> lo.toNat)⟩ := rfl
theorem Sliceable.slice_bits_w (x : Bits) (lo w : Int) : (Sliceable.slice x lo w).w = w.toNat := rfl

namespace Spec

@[simp] theorem Bits.as_mk (n : Nat) (v : BitVec n) : Bits.as n ⟨n, v⟩ = .ok v := by
  simp [Bits.as]

theorem Bits.as_of_w (n : Nat) (x : Bits) (h : x.w = n) : Bits.as n x = .ok (h ▸ x.v) := by
  simp [Bits.as, h]

/-- `RFLAGS` with bit `i` set to `c`. -/
def setFlag (i : Nat) (c : Bool) (r : BitVec 64) : BitVec 64 :=
  (r &&& ~~~((BitVec.allOnes 1).setWidth 64 <<< i)) ||| ((BitVec.ofBool c).setWidth 64 <<< i)

/-- `RFLAGS` with the six status flags replaced. -/
def setStatus (r : BitVec 64) (cf pf af zf sf of : Bool) : BitVec 64 :=
  r |> setFlag 11 of |> setFlag 7 sf |> setFlag 6 zf |> setFlag 4 af |> setFlag 2 pf |> setFlag 0 cf

-- Running the environment's accessors

@[simp] theorem run_get (σ : St) : (get : M St).run σ = .ok (σ, σ) := rfl
@[simp] theorem run_set (σ σ' : St) : (set σ' : M PUnit).run σ = .ok (⟨⟩, σ') := rfl
@[simp] theorem run_modify (σ : St) (f : St → St) : (modify f : M PUnit).run σ = .ok (⟨⟩, f σ) := rfl
@[simp] theorem run_pure {α} (σ : St) (a : α) : (pure a : M α).run σ = .ok (a, σ) := rfl
@[simp] theorem run_lift_ok {α} (σ : St) (a : α) :
    (liftM (Outcome.ok a) : M α).run σ = .ok (a, σ) := rfl
@[simp] theorem run_lift_ok' {α} (σ : St) (a : α) :
    (StateT.lift (Outcome.ok a) : M α).run σ = .ok (a, σ) := rfl
@[simp] theorem run_bind {α β} (x : M α) (f : α → M β) (σ : St) :
    (x >>= f).run σ = (x.run σ).bind (fun p => (f p.1).run p.2) := rfl

@[simp] theorem run_RFLAGS (σ : St) : RFLAGS.run σ = .ok (⟨64, σ.rflags⟩, σ) := rfl
@[simp] theorem run_RFLAGS_write (σ : St) (v : BitVec 64) :
    (RFLAGS_write ⟨64, v⟩).run σ = .ok (⟨⟩, { σ with rflags := v }) := by
  simp [RFLAGS_write, StateT.run, Bits.as_mk]; rfl

@[simp] theorem cond_LockPrefix_run (σ : St) (c : Instruction_Context) :
    (cond_LockPrefix c).run σ = .ok (c.lock_prefix_present, σ) := rfl

@[simp] theorem run_Branch_Taken_write (σ : St) (b : Bool) :
    (Branch_Taken_write b).run σ = .ok ((), { σ with branchTaken := b }) := rfl
@[simp] theorem run_Branch_Taken (σ : St) : Branch_Taken.run σ = .ok (σ.branchTaken, σ) := rfl
@[simp] theorem run_Next_IP (σ : St) : Next_IP.run σ = .ok (⟨64, σ.nextIp⟩, σ) := rfl
@[simp] theorem run_Next_IP_write (σ : St) (v : BitVec 64) :
    (Next_IP_write ⟨64, v⟩).run σ = .ok ((), { σ with nextIp := v }) := by
  simp [Next_IP_write, StateT.run, Bits.as_mk]; rfl
@[simp] theorem run_RIP_write (σ : St) (v : BitVec 64) :
    (RIP_write ⟨64, v⟩).run σ = .ok ((), { σ with rip := v }) := by
  simp [RIP_write, StateT.run, Bits.as_mk]; rfl
@[simp] theorem run_liftM_raise {α} (σ : St) (v : Int) :
    (liftM (Isa.raise v) : M α).run σ = .exc v := rfl

end Spec

-- The standard library over `BitVec`

@[simp] theorem Isa.Unsigned_mk {w} (v : BitVec w) : Isa.Unsigned ⟨w, v⟩ = v.toNat := rfl
@[simp] theorem Isa.Signed_mk {w} (v : BitVec w) : Isa.Signed ⟨w, v⟩ = v.toInt := rfl
/-- The spec reads a sign bit as `x[n-1]`. -/
@[simp] theorem BitVec.setWidth_one_ushiftRight_msb {n} (x : BitVec n) :
    (x >>> (n - 1)).setWidth 1 = BitVec.ofBool x.msb := by
  ext i hi
  have : i = 0 := by omega
  subst this
  simp [BitVec.msb_eq_getLsbD_last]

@[simp] theorem Isa.Bit_eq (c : Bool) : Isa.Bit c = ⟨1, BitVec.ofBool c⟩ := by
  cases c <;> rfl
@[simp] theorem Isa.Is_Zero_mk {w} (v : BitVec w) : Isa.Is_Zero ⟨w, v⟩ = (v == 0) := rfl

end KrakenSDM
