module

meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Constant-Time Leakage Traces & Taint Lattice (`LeanQbe.T.Native.CtTrace`)

Shared architecture-independent definitions (`0` ISA/Kraken imports, `<= std3`) used by both
`Amd64.Native.{CtSem,CtEnv,CtCheck}` and `Arm64.Native.{CtSem,CtCheck}`:

- `LeakEvent` / `LeakTrace`: exact hardware side-channel observations (instruction fetch range,
  data memory load/store `(addrLo, byteLen)`, and terminal step PC).
- `Taint`: 5-point security & pointer-provenance lattice (`pub`, `spRel`, `scrPtr`, `retAddr`,
  `sec`) with `isPub`, `toPubOrSec`, `le`, `join`, `joinVal`, and lattice lemmas.
- `TaintVal`: relational meaning of a 64-bit word under `Taint` across two executions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

@[expose] public section

/-! ## 1. Hardware Leakage Events & Trace -/

/-- Architectural side-channel leakage event extracted from Kraken `Effects`:
- `exec pcLo pcHi`: instruction fetch range from `Effects.require_exec_access`.
- `read addrLo byteLen`: data memory load range from `Effects.require_read_access`.
- `write addrLo byteLen`: data memory store range from `Effects.require_write_access`.
- `next pc'`: next-PC observation at `Effects.done`. -/
inductive LeakEvent where
  | exec  (pcLo pcHi : Int64)
  | read  (addrLo : Nat) (byteLen : Nat)
  | write (addrLo : Nat) (byteLen : Nat)
  | next  (pc' : Int64)
  deriving BEq, DecidableEq, Repr

/-- Sequence of hardware leakage events emitted during execution. -/
abbrev LeakTrace := List LeakEvent

/-! ## 2. 5-Point Security & Pointer-Provenance Taint Lattice -/

/-- 5-point abstract security & pointer-provenance taint lattice:
- `pub`: public scalar/value (identical in both executions).
- `spRel off`: exact stack address `sp₀ + off` (always public).
- `scrPtr idx off`: exact scratch-buffer address `scrBufs[idx].1 + off` (always public).
- `retAddr`: exact expected return address `curRa` of the active call (always public).
- `sec`: secret (may differ arbitrarily between the two executions). -/
inductive Taint where
  | pub
  | spRel (off : Int64)
  | scrPtr (idx : Nat) (off : Int64)
  | retAddr
  | sec
  deriving DecidableEq, Repr

namespace Taint

/-- Fast kernel-reducible structural equality for `Taint`. -/
def beq : Taint → Taint → Bool
  | .pub, .pub => true
  | .spRel a, .spRel b => a == b
  | .scrPtr i1 o1, .scrPtr i2 o2 => i1 == i2 && o1 == o2
  | .retAddr, .retAddr => true
  | .sec, .sec => true
  | _, _ => false

instance : BEq Taint := ⟨Taint.beq⟩

/-- Whether a taint value is guaranteed to be publicly equal across both executions. -/
def isPub : Taint → Bool
  | .sec => false
  | _ => true

/-- Downgrade exact pointer/return-address knowledge to plain `.pub`, preserving `.sec`. -/
def toPubOrSec : Taint → Taint
  | .sec => .sec
  | _ => .pub

/-- Lattice ordering `a ⊑ b`. -/
def le (a b : Taint) : Bool :=
  a == b || b == .sec || (a.isPub && b == .pub)

/-- Least upper bound in the taint lattice. -/
def join (a b : Taint) : Taint :=
  if a == b then a
  else if a.isPub && b.isPub then .pub
  else .sec

/-- Join followed by downgrading pointer provenance to `.pub` (for arithmetic results). -/
def joinVal (a b : Taint) : Taint :=
  if a.isPub && b.isPub then .pub else .sec

/-- Whether a `Taint` is independent of stack-frame origin `sp₀` and return address `curRa`. -/
def isFrameIndep : Taint → Bool
  | .spRel _ | .retAddr => false
  | _ => true

end Taint

end

public instance : LawfulBEq Taint where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | exact absurd h Bool.false_ne_true
      | exact congrArg Taint.spRel (beq_iff_eq.mp h)
      | (obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
         rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2])
  rfl {a} := by
    cases a with
    | pub | retAddr | sec => rfl
    | spRel o => exact beq_self_eq_true o
    | scrPtr i o => exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true i, beq_self_eq_true o⟩

/-! ## 3. Taint Lattice Lemmas -/

public theorem taint_le_join_left (a b : Taint) : Taint.le a (Taint.join a b) = true := by
  unfold Taint.join Taint.le
  by_cases h1 : a == b
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : a.isPub && b.isPub
    · simp only [h2, ↓reduceIte]; simp only [Bool.and_eq_true] at h2; simp [h2.1]
    · simp [h2]
#assert_std3 taint_le_join_left

public theorem taint_le_join_right (a b : Taint) : Taint.le b (Taint.join a b) = true := by
  unfold Taint.join Taint.le
  by_cases h1 : a == b
  · rw [beq_iff_eq.mp h1]; simp
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : a.isPub && b.isPub
    · simp only [h2, ↓reduceIte]; simp only [Bool.and_eq_true] at h2; simp [h2.2]
    · simp [h2]
#assert_std3 taint_le_join_right

public theorem taint_isPub_join_left {a b : Taint} (h : (Taint.join a b).isPub = true) :
    a.isPub = true := by
  cases a <;> cases b <;> simp_all [Taint.join, Taint.isPub]
#assert_std3 taint_isPub_join_left

public theorem taint_isPub_join_right {a b : Taint} (h : (Taint.join a b).isPub = true) :
    b.isPub = true := by
  cases a <;> cases b <;> simp_all [Taint.join, Taint.isPub]
#assert_std3 taint_isPub_join_right

public theorem joinVal_pub_iff {a b : Taint} :
    (Taint.joinVal a b).isPub = true ↔ a.isPub = true ∧ b.isPub = true := by
  cases a <;> cases b <;> simp [Taint.joinVal, Taint.isPub]
#assert_std3 joinVal_pub_iff

public theorem toPubOrSec_pub_iff {a : Taint} :
    a.toPubOrSec.isPub = true ↔ a.isPub = true := by
  cases a <;> simp [Taint.toPubOrSec, Taint.isPub]
#assert_std3 toPubOrSec_pub_iff

public theorem joinVal_eq_pub_or_sec (a b : Taint) :
    Taint.joinVal a b = .pub ∨ Taint.joinVal a b = .sec := by
  unfold Taint.joinVal; split <;> simp
#assert_std3 joinVal_eq_pub_or_sec

public theorem toPubOrSec_eq_pub_or_sec (a : Taint) :
    a.toPubOrSec = .pub ∨ a.toPubOrSec = .sec := by
  cases a <;> simp [Taint.toPubOrSec]
#assert_std3 toPubOrSec_eq_pub_or_sec

/-! ## 4. Relational 64-Bit Value Interpretation (`TaintVal`) -/

/-- Relational meaning of a single 64-bit value under `Taint`. -/
@[expose] public def TaintVal (sp₀ : BitVec 64) (scrBases : List (BitVec 64)) (curRa : Int64) :
    Taint → BitVec 64 → BitVec 64 → Prop
  | .pub, v₁, v₂ => v₁ = v₂
  | .spRel off, v₁, v₂ => v₁ = sp₀ + off.toBitVec ∧ v₂ = sp₀ + off.toBitVec
  | .scrPtr idx off, v₁, v₂ =>
      match scrBases[idx]? with
      | some base => v₁ = base + off.toBitVec ∧ v₂ = base + off.toBitVec
      | none => False
  | .retAddr, v₁, v₂ => v₁ = curRa.toBitVec ∧ v₂ = curRa.toBitVec
  | .sec, _, _ => True

public theorem TaintVal.eq_of_isPub {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {t : Taint} {v₁ v₂ : BitVec 64}
    (hp : t.isPub = true) (hv : TaintVal sp₀ scrBases curRa t v₁ v₂) : v₁ = v₂ := by
  cases t with
  | pub => exact hv
  | spRel _ => exact hv.1.trans hv.2.symm
  | scrPtr idx _ =>
    simp only [TaintVal] at hv
    cases h : scrBases[idx]? with
    | none => rw [h] at hv; exact hv.elim
    | some _ => rw [h] at hv; exact hv.1.trans hv.2.symm
  | retAddr => exact hv.1.trans hv.2.symm
  | sec => cases hp
#assert_std3 TaintVal.eq_of_isPub

public theorem TaintVal.mono {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {t₁ t₂ : Taint} {v₁ v₂ : BitVec 64}
    (hle : Taint.le t₁ t₂ = true) (hv : TaintVal sp₀ scrBases curRa t₁ v₁ v₂) :
    TaintVal sp₀ scrBases curRa t₂ v₁ v₂ := by
  unfold Taint.le at hle
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hle
  rcases hle with (rfl | rfl) | ⟨hp, rfl⟩
  · exact hv
  · trivial
  · exact hv.eq_of_isPub hp
#assert_std3 TaintVal.mono

public theorem TaintVal.toPubOrSec_of {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {t : Taint} {v₁ v₂ : BitVec 64}
    (hv : TaintVal sp₀ scrBases curRa t v₁ v₂) :
    TaintVal sp₀ scrBases curRa t.toPubOrSec v₁ v₂ := by
  cases t with
  | sec => trivial
  | _ => exact hv.eq_of_isPub rfl
#assert_std3 TaintVal.toPubOrSec_of

end LeanQbe.T.Native
