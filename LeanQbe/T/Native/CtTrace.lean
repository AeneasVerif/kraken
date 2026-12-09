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

/-! ## 3. Taint Lattice Lemmas & `[grind hom]` Pack -/

@[simp, grind =] public theorem Taint.isPub_pub : Taint.pub.isPub = true := rfl
@[simp, grind =] public theorem Taint.isPub_sec : Taint.sec.isPub = false := rfl

@[simp, grind =] public theorem Taint.le_refl (a : Taint) : Taint.le a a = true := by
  simp [Taint.le]
#assert_std3 Taint.le_refl

public theorem Taint.isPub_of_le {a b : Taint}
    (hle : Taint.le a b = true) (hp : b.isPub = true) : a.isPub = true := by
  cases a <;> cases b <;> simp_all [Taint.le, Taint.isPub]
attribute [scoped grind →] Taint.isPub_of_le
#assert_std3 Taint.isPub_of_le

@[simp, grind hom] public theorem Taint.isPub_joinVal (a b : Taint) :
    (Taint.joinVal a b).isPub = (a.isPub && b.isPub) := by
  cases a <;> cases b <;> rfl
#assert_std3 Taint.isPub_joinVal

@[simp, grind hom] public theorem Taint.isPub_join (a b : Taint) :
    (Taint.join a b).isPub = (a.isPub && b.isPub) := by
  unfold Taint.join
  by_cases h : a == b
  · rw [ite_eq_left h, beq_iff_eq.mp h]; simp
  · rw [ite_eq_right h]; split <;> simp_all [Taint.isPub]
#assert_std3 Taint.isPub_join

@[simp, grind hom] public theorem Taint.isPub_toPubOrSec (a : Taint) :
    a.toPubOrSec.isPub = a.isPub := by
  cases a <;> rfl
#assert_std3 Taint.isPub_toPubOrSec

@[simp, grind =] public theorem Taint.toPubOrSec_joinVal (a b : Taint) :
    (Taint.joinVal a b).toPubOrSec = Taint.joinVal a b := by
  unfold Taint.joinVal; split <;> rfl
#assert_std3 Taint.toPubOrSec_joinVal

public theorem taint_le_join_left (a b : Taint) : Taint.le a (Taint.join a b) = true := by
  unfold Taint.join Taint.le
  by_cases h : a == b <;> simp [h]
  split <;> simp_all
#assert_std3 taint_le_join_left

public theorem taint_le_join_right (a b : Taint) : Taint.le b (Taint.join a b) = true := by
  unfold Taint.join Taint.le
  by_cases h : a == b
  · rw [ite_eq_left h, beq_iff_eq.mp h]; simp
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; split <;> simp_all
#assert_std3 taint_le_join_right

public theorem taint_isPub_join_left {a b : Taint} (h : (Taint.join a b).isPub = true) :
    a.isPub = true := by grind
#assert_std3 taint_isPub_join_left

public theorem taint_isPub_join_right {a b : Taint} (h : (Taint.join a b).isPub = true) :
    b.isPub = true := by grind
#assert_std3 taint_isPub_join_right

@[grind =] public theorem joinVal_pub_iff {a b : Taint} :
    (Taint.joinVal a b).isPub = true ↔ a.isPub = true ∧ b.isPub = true := by simp
#assert_std3 joinVal_pub_iff

@[grind =] public theorem toPubOrSec_pub_iff {a : Taint} :
    a.toPubOrSec.isPub = true ↔ a.isPub = true := by simp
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

public theorem TaintVal.eq_of_isPub {sp₀ : BitVec 64}
    {scrBases : List (BitVec 64)} {curRa : Int64} {t : Taint} {v₁ v₂ : BitVec 64}
    (hp : t.isPub = true) (hv : TaintVal sp₀ scrBases curRa t v₁ v₂) : v₁ = v₂ := by
  cases t with
  | pub => exact hv
  | spRel _ | retAddr => exact hv.1.trans hv.2.symm
  | scrPtr idx _ =>
    simp only [TaintVal] at hv
    cases h : scrBases[idx]? <;> rw [h] at hv
    · exact hv.elim
    · exact hv.1.trans hv.2.symm
  | sec => cases hp
attribute [scoped grind →] TaintVal.eq_of_isPub
#assert_std3 TaintVal.eq_of_isPub

public theorem TaintVal.frameIndep {sp₀ sp₀' : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa curRa' : Int64} {t : Taint} {v₁ v₂ : BitVec 64}
    (hi : t.isFrameIndep = true) (hv : TaintVal sp₀ scrBases curRa t v₁ v₂) :
    TaintVal sp₀' scrBases curRa' t v₁ v₂ := by
  cases t with
  | pub | scrPtr _ _ => exact hv
  | sec => trivial
  | spRel _ | retAddr => cases hi
#assert_std3 TaintVal.frameIndep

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

/-- Advance a pointer-provenance taint by a constant 64-bit byte offset `d`. -/
@[expose] public def offsetTaint (baseT : Taint) (d : Int64) : Taint :=
  match baseT with
  | .spRel off => .spRel (off + d)
  | .scrPtr idx off => .scrPtr idx (off + d)
  | _ => .pub

public theorem offsetTaint_add_sound {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {baseT : Taint} {b₁ b₂ : BitVec 64} (d : Int64)
    (hb : TaintVal sp₀ scrBases curRa baseT b₁ b₂) (hpub : baseT.isPub = true) :
    TaintVal sp₀ scrBases curRa (offsetTaint baseT d) (b₁ + d.toBitVec) (b₂ + d.toBitVec) ∧
    b₁ + d.toBitVec = b₂ + d.toBitVec := by
  have hbEq : b₁ = b₂ := hb.eq_of_isPub hpub
  refine ⟨?_, by rw [hbEq]⟩
  cases baseT with
  | spRel off =>
    dsimp only [offsetTaint, TaintVal] at hb ⊢
    rw [hb.1, hb.2, Int64.toBitVec_add, BitVec.add_assoc]; exact ⟨rfl, rfl⟩
  | scrPtr idx off =>
    dsimp only [offsetTaint, TaintVal] at hb ⊢
    cases hsb : scrBases[idx]? with
    | none => rw [hsb] at hb; exact hb.elim
    | some base =>
      rw [hsb] at hb; dsimp only at hb ⊢
      rw [hb.1, hb.2, Int64.toBitVec_add, BitVec.add_assoc]; exact ⟨rfl, rfl⟩
  | pub | retAddr => dsimp only [offsetTaint, TaintVal]; rw [hbEq]
  | sec => cases hpub
#assert_std3 offsetTaint_add_sound

end LeanQbe.T.Native
