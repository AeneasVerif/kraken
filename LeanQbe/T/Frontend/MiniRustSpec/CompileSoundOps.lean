/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.RegSem
public import LeanQbe.T.WPLemmas

/-!
# Memory, Value & Operator Refinement (`MiniRustSpec.CompileSoundOps`)

Establishes the value and memory simulation relations between verbatim AeneasBelt `MiniRust`
(`BasicMem X86_64`) and `LeanQbe.T` (`Kraken.Mem 64`), plus core arithmetic/comparison
bridge lemmas:
- **`ValRel` / `ValsRel`**: relates `MiniRust.Value BasicProv` to flat `LeanQbe.T.Val` tuples.
- **`MemRel` / `AllocRefines` / `AllocsDisjoint`**: byte-level refinement
  between `BasicMem X86_64` and `Kraken.Mem 64`.
- **Arithmetic & Comparison Bridges**: `intToBitVec_bringInBounds`,
  `intToBitVec_add`/`sub`/`neg`/`mul`/`udiv`/`urem`, `intToBitVec_toNat_unsigned`,
  `intToBitVec_toInt_signed`, `letOp1_wp`/`letOp2_wp`, `cmp_relOp_eq`, `cmp_relOp_ptr_eq`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Arg Tup CmpOp OpCode Expr Env Cont Post XPost vals)

/-- Alias for `LeanQbe.T.Val`. -/
public abbrev QVal := LeanQbe.T.Val

@[expose] public section

/-! ## 1. Value & Memory Refinement Relations (`ValRel`, `MemRel`) -/

/-- Evaluate a PHOAS `SVal QVal s` to its concrete `Tup QVal s.flatTys`. -/
def SVal.eval {s : STy} (sv : SVal QVal s) : Tup QVal s.flatTys :=
  vals sv.toTup

/-- Value refinement between `MiniRust.Value BasicProv` and flat `LeanQbe.T.Val` tuple. -/
def ValRel : (s : STy) → Value BasicProv → Tup QVal s.flatTys → Prop
  | .unit, .Tuple [], () => True
  | .bool, .Bool b, (qb, ()) => qb = b
  | .int it _, .Int x, (qv, ()) =>
      it.canRepresent x = true ∧ qv = intToBitVec it x
  | .ptr, .Ptr p, (qp, ()) =>
      p.metadata = none ∧
      SpecInt.inBounds p.thin_pointer.addr .Unsigned (Size.fromBytesConst 8) = true ∧
      qp = BitVec.ofNat 64 p.thin_pointer.addr.toNat
  | _, _, _ => False

/-- Pointwise argument refinement. -/
def ValsRel : (tys : List STy) → List (Value BasicProv) → Tup QVal (flatTysList tys) → Prop
  | [], [], () => True
  | s :: rest, v :: vs, xs =>
      let (hd, tl) := tupSplit s.flatTys xs
      ValRel s v hd ∧ ValsRel rest vs tl
  | _, _, _ => False

/-- Single external `BasicMem` allocation refines `Kraken.Mem 64`. -/
def AllocRefines (a : Allocation Unit Unit) (km : Mem 64) : Prop :=
  a.live = true →
    0 < a.addr ∧ a.addr + Int.ofNat a.data.length < (2 : Int) ^ 64 ∧
    ∀ i (hi : i < a.data.length),
      (∃ b : UInt8, km.get? (BitVec.ofNat 64 (a.addr.toNat + i)) = some b) ∧
      (∀ b frag, a.data[i] = .Init b frag →
        km.get? (BitVec.ofNat 64 (a.addr.toNat + i)) = some b)

/-- Pairwise disjointness of live allocations in `BasicMem`. -/
def AllocsDisjoint (allocs : List (Allocation Unit Unit)) : Prop :=
  ∀ i j (hi : i < allocs.length) (hj : j < allocs.length),
    i ≠ j → allocs[i].live = true → allocs[j].live = true →
    allocs[i].addr + Int.ofNat allocs[i].data.length ≤ allocs[j].addr ∨
    allocs[j].addr + Int.ofNat allocs[j].data.length ≤ allocs[i].addr

/-- External memory refinement parameterized by the list of frame-local `AllocId`s
(which are promoted to SSA registers rather than materialized in `Kraken.Mem 64`). -/
def MemRelEx (localIds : List AllocId) (mm : BasicMem X86_64) (km : Mem 64) : Prop :=
  (∀ i (hi : i < mm.allocations.length),
    ⟨Int.ofNat i⟩ ∉ localIds → AllocRefines mm.allocations[i] km) ∧
  AllocsDisjoint mm.allocations ∧
  HasFreeAddr mm

/-- Whole-memory refinement at function boundaries (no active frame locals). -/
abbrev MemRel (mm : BasicMem X86_64) (km : Mem 64) : Prop :=
  MemRelEx [] mm km

end

/-! ## 2. Arithmetic & BitVec Bridge Lemmas -/

public section

private theorem emod_eq_mod (a b : Int) : Int.emod a b = a % b := rfl
private theorem intOfNat_eq_cast (n : Nat) : Int.ofNat n = (n : Int) := rfl

theorem intToBitVec_bringInBounds (it : IntType) (x : Int)
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8) :
    intToBitVec it (it.bringInBounds x) = intToBitVec it x := by
  unfold intToBitVec IntType.bringInBounds SpecInt.bringInBounds
  have hnz : it.size.isZero = false := by
    unfold Size.isZero; rcases hsz with h | h | h | h <;> simp [h]
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, emod_eq_mod]
  cases it.signed with
  | Unsigned => simp only [Int.emod_emod]
  | Signed =>
      dsimp only
      split
      · rw [Int.sub_emod_right, Int.emod_emod]
      · rw [Int.emod_emod]

theorem intToBitVec_add (it : IntType) (a b : Int) :
    intToBitVec it (a + b) = intToBitVec it a + intToBitVec it b := by
  unfold intToBitVec
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, emod_eq_mod, intOfNat_eq_cast]
  have hM : 0 < 2 ^ (it.size.raw * 8) := Nat.two_pow_pos _
  have hm : (0 : Int) < (2 ^ (it.size.raw * 8) : Nat) := by omega
  have h1 := Int.emod_nonneg a (Int.ne_of_gt hm)
  have h2 := Int.emod_nonneg b (Int.ne_of_gt hm)
  have h3 := Int.emod_nonneg (a + b) (Int.ne_of_gt hm)
  have hlt1 : (a % (2 ^ (it.size.raw * 8) : Nat)).toNat < 2 ^ (it.size.raw * 8) := by
    have := Int.emod_lt_of_pos a hm; omega
  have hlt2 : (b % (2 ^ (it.size.raw * 8) : Nat)).toNat < 2 ^ (it.size.raw * 8) := by
    have := Int.emod_lt_of_pos b hm; omega
  have hlt3 : ((a + b) % (2 ^ (it.size.raw * 8) : Nat)).toNat < 2 ^ (it.size.raw * 8) := by
    have := Int.emod_lt_of_pos (a + b) hm; omega
  rw [Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  apply Int.ofNat.inj
  rw [intOfNat_eq_cast, intOfNat_eq_cast, Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3, Int.add_emod]

theorem intToBitVec_sub (it : IntType) (a b : Int) :
    intToBitVec it (a - b) = intToBitVec it a - intToBitVec it b := by
  unfold intToBitVec
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, emod_eq_mod, intOfNat_eq_cast]
  have hM : 0 < 2 ^ (it.size.raw * 8) := Nat.two_pow_pos _
  have hm : (0 : Int) < (2 ^ (it.size.raw * 8) : Nat) := by omega
  have h1 := Int.emod_nonneg a (Int.ne_of_gt hm)
  have h2 := Int.emod_nonneg b (Int.ne_of_gt hm)
  have h3 := Int.emod_nonneg (a - b) (Int.ne_of_gt hm)
  have hlt1 : (a % (2 ^ (it.size.raw * 8) : Nat)).toNat < 2 ^ (it.size.raw * 8) := by
    have := Int.emod_lt_of_pos a hm; omega
  have hlt2 : (b % (2 ^ (it.size.raw * 8) : Nat)).toNat < 2 ^ (it.size.raw * 8) := by
    have := Int.emod_lt_of_pos b hm; omega
  have hlt3 : ((a - b) % (2 ^ (it.size.raw * 8) : Nat)).toNat < 2 ^ (it.size.raw * 8) := by
    have := Int.emod_lt_of_pos (a - b) hm; omega
  rw [Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  apply Int.ofNat.inj
  rw [intOfNat_eq_cast, intOfNat_eq_cast, Int.natCast_emod, Int.natCast_add,
    Int.natCast_sub (Nat.le_of_lt hlt2),
    Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3]
  have : ((2 ^ (it.size.raw * 8) : Nat) - b % (2 ^ (it.size.raw * 8) : Nat) +
      a % (2 ^ (it.size.raw * 8) : Nat)) % (2 ^ (it.size.raw * 8) : Nat) =
      (a % (2 ^ (it.size.raw * 8) : Nat) - b % (2 ^ (it.size.raw * 8) : Nat)) %
        (2 ^ (it.size.raw * 8) : Nat) := by
    have he : ((2 ^ (it.size.raw * 8) : Nat) - b % (2 ^ (it.size.raw * 8) : Nat) +
        a % (2 ^ (it.size.raw * 8) : Nat)) =
        (a % (2 ^ (it.size.raw * 8) : Nat) - b % (2 ^ (it.size.raw * 8) : Nat)) +
          (2 ^ (it.size.raw * 8) : Nat) := by omega
    rw [he, Int.add_emod_right]
  rw [this, ← Int.sub_emod]

theorem intToBitVec_neg (it : IntType) (a : Int) :
    intToBitVec it (-a) = -(intToBitVec it a) := by
  have h := intToBitVec_sub it 0 a
  have h0 : intToBitVec it 0 = 0 := by
    unfold intToBitVec; apply BitVec.eq_of_toNat_eq; simp [emod_eq_mod]
  simpa [h0] using h

theorem intToBitVec_mul (it : IntType) (a b : Int) :
    intToBitVec it (a * b) = intToBitVec it a * intToBitVec it b := by
  unfold intToBitVec
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, emod_eq_mod, intOfNat_eq_cast]
  have hM : 0 < 2 ^ (it.size.raw * 8) := Nat.two_pow_pos _
  have hm : (0 : Int) < (2 ^ (it.size.raw * 8) : Nat) := by omega
  have ha : 0 ≤ a % (2 ^ (it.size.raw * 8) : Nat) := Int.emod_nonneg a (Int.ne_of_gt hm)
  have hb : 0 ≤ b % (2 ^ (it.size.raw * 8) : Nat) := Int.emod_nonneg b (Int.ne_of_gt hm)
  have hab : 0 ≤ (a * b) % (2 ^ (it.size.raw * 8) : Nat) :=
    Int.emod_nonneg (a * b) (Int.ne_of_gt hm)
  have hlt1 : (a % (2 ^ (it.size.raw * 8) : Nat)).toNat < 2 ^ (it.size.raw * 8) := by
    have := Int.emod_lt_of_pos a hm; omega
  have hlt2 : (b % (2 ^ (it.size.raw * 8) : Nat)).toNat < 2 ^ (it.size.raw * 8) := by
    have := Int.emod_lt_of_pos b hm; omega
  have hlt3 : ((a * b) % (2 ^ (it.size.raw * 8) : Nat)).toNat < 2 ^ (it.size.raw * 8) := by
    have := Int.emod_lt_of_pos (a * b) hm; omega
  rw [Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  apply Int.ofNat.inj
  rw [intOfNat_eq_cast, intOfNat_eq_cast, Int.natCast_emod, Int.natCast_mul,
    Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, Int.toNat_of_nonneg hab, Int.mul_emod]

theorem intToBitVec_toNat_unsigned (it : IntType) (x : Int)
    (hs : it.signed = .Unsigned) (hrep : it.canRepresent x = true) :
    0 ≤ x ∧ x < (2 ^ (it.size.raw * 8) : Nat) ∧ (intToBitVec it x).toNat = x.toNat := by
  obtain ⟨hlo, hhi⟩ := canRepresent_unsigned_bounds it x hs hrep
  refine ⟨hlo, hhi, ?_⟩
  unfold intToBitVec
  simp only [BitVec.toNat_ofNat, emod_eq_mod, intOfNat_eq_cast]
  rw [Int.emod_eq_of_lt hlo hhi, Nat.mod_eq_of_lt (by omega)]

/-- `intToBitVec` on a non-negative `n < 2 ^ (it.size.raw * 8)` equals `BitVec.ofNat _ n`. -/
theorem intToBitVec_ofNat_unsigned (it : IntType) {n : Nat}
    (hlt : n < 2 ^ (it.size.raw * 8)) :
    intToBitVec it (Int.ofNat n) = BitVec.ofNat (it.size.raw * 8) n := by
  apply BitVec.eq_of_toNat_eq
  unfold intToBitVec
  simp only [BitVec.toNat_ofNat, emod_eq_mod, intOfNat_eq_cast]
  rw [← Int.natCast_emod, Nat.mod_eq_of_lt hlt]
  exact Nat.mod_eq_of_lt hlt

theorem intToBitVec_toInt_signed (it : IntType) (x : Int)
    (hs : it.signed = .Signed) (hrep : it.canRepresent x = true)
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8) :
    (intToBitVec it x).toInt = x := by
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds at hrep
  rw [hs] at hrep
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, emod_eq_mod, intOfNat_eq_cast] at hrep
  rcases hrep with ⟨hnz, hxeq⟩
  simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hxeq
  unfold intToBitVec
  rw [BitVec.toInt_eq_toNat_cond]
  have hM : 0 < 2 ^ (it.size.raw * 8) := Nat.two_pow_pos _
  have hm : (0 : Int) < (2 ^ (it.size.raw * 8) : Nat) := by omega
  have hrem_lo : 0 ≤ x % (2 ^ (it.size.raw * 8) : Nat) := Int.emod_nonneg x (Int.ne_of_gt hm)
  have hrem_hi : x % (2 ^ (it.size.raw * 8) : Nat) < (2 ^ (it.size.raw * 8) : Nat) :=
    Int.emod_lt_of_pos x hm
  have htoNat : (BitVec.ofNat (it.size.raw * 8) (x % (2 ^ (it.size.raw * 8) : Nat)).toNat).toNat =
      (x % (2 ^ (it.size.raw * 8) : Nat)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [emod_eq_mod, intOfNat_eq_cast]
  rw [htoNat]
  have hhalf : 2 * 2 ^ (it.size.raw * 8 - 1) = 2 ^ (it.size.raw * 8) := by
    rcases hsz with h | h | h | h <;> simp [h]
  split at hxeq <;> split <;> omega

/-! ## 3. Clean `letOp1` / `letOp2` WP Helpers (Zero `OpCode.wp` Simp Bombs) -/

theorem letOp1_wp {Γ : Env} {t u : QTy} {rs : List QTy} {Q : Post rs} {X : XPost}
    {c : OpCode [t] [u]} {a : Arg QVal t} {k : QVal u → Expr QVal Cont rs} {m : Mem 64}
    (h : c.wp (a.val, ()) (fun (r, ()) => LeanQbe.T.wp Γ Q X (k r) m)) :
    LeanQbe.T.wp Γ Q X (letOp1 c a k) m :=
  h

theorem letOp2_wp {Γ : Env} {t u w : QTy} {rs : List QTy} {Q : Post rs} {X : XPost}
    {c : OpCode [t, u] [w]} {a : Arg QVal t} {b : Arg QVal u}
    {k : QVal w → Expr QVal Cont rs} {m : Mem 64}
    (h : c.wp (a.val, b.val, ()) (fun (r, ()) => LeanQbe.T.wp Γ Q X (k r) m)) :
    LeanQbe.T.wp Γ Q X (letOp2 c a b k) m :=
  h

/-- Relational comparison refinement for both signed and unsigned integers (`rop ≠ .Cmp`). -/
theorem cmp_relOp_eq {it : IntType}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    {rop : RelOp} {cop : CmpOp} {b : Bool} {l r : Int}
    (hcop : relOpToCmpOp? rop it.signed = some cop)
    (hrel : evalPureRelOp rop l r = some b)
    (hl : it.canRepresent l = true) (hr : it.canRepresent r = true) :
    CmpOp.evalBits cop (intToBitVec it l) (intToBitVec it r) = b := by
  cases hs : it.signed with
  | Unsigned =>
      rw [hs] at hcop
      obtain ⟨hll, _, hln⟩ := intToBitVec_toNat_unsigned it l hs hl
      obtain ⟨hrl, _, hrn⟩ := intToBitVec_toNat_unsigned it r hs hr
      have heq : (intToBitVec it l = intToBitVec it r) ↔ (l = r) := by
        constructor
        · intro h; have := congrArg BitVec.toNat h; omega
        · intro h; subst h; rfl
      cases rop <;> simp only [relOpToCmpOp?, evalPureRelOp, Option.some.injEq] at hcop hrel
      all_goals
        cases hcop <;> (
          cases hrel
          apply Bool.eq_iff_iff.mpr
          simp [CmpOp.evalBits, BitVec.ult, BitVec.ule, hln, hrn, heq]
          try omega)
  | Signed =>
      rw [hs] at hcop
      have hli := intToBitVec_toInt_signed it l hs hl hsz
      have hri := intToBitVec_toInt_signed it r hs hr hsz
      have heq : (intToBitVec it l = intToBitVec it r) ↔ (l = r) := by
        constructor
        · intro h; rw [← hli, ← hri, h]
        · intro h; subst h; rfl
      cases rop <;> simp only [relOpToCmpOp?, evalPureRelOp, Option.some.injEq] at hcop hrel
      all_goals
        cases hcop <;> (
          cases hrel
          apply Bool.eq_iff_iff.mpr
          simp [CmpOp.evalBits, BitVec.slt, BitVec.sle, hli, hri, heq]
          try omega)

/-- Unsigned 64-bit pointer relational comparison refinement (`rop ≠ .Cmp`). -/
theorem cmp_relOp_ptr_eq {rop : RelOp} {cop : CmpOp} {b : Bool} {l r : Int}
    (hcop : relOpToCmpOp? rop .Unsigned = some cop)
    (hrel : evalPureRelOp rop l r = some b)
    (hl : SpecInt.inBounds l .Unsigned (Size.fromBytesConst 8) = true)
    (hr : SpecInt.inBounds r .Unsigned (Size.fromBytesConst 8) = true) :
    CmpOp.evalBits cop (BitVec.ofNat 64 l.toNat) (BitVec.ofNat 64 r.toNat) = b := by
  have hl' := intToBitVec_toNat_unsigned u64IntTy l rfl hl
  have hr' := intToBitVec_toNat_unsigned u64IntTy r rfl hr
  have hln : (BitVec.ofNat 64 l.toNat).toNat = l.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := hl'.2.1; simp only [Size.fromBytesConst] at this; omega)]
  have hrn : (BitVec.ofNat 64 r.toNat).toNat = r.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := hr'.2.1; simp only [Size.fromBytesConst] at this; omega)]
  have heq : (BitVec.ofNat 64 l.toNat = BitVec.ofNat 64 r.toNat) ↔ (l = r) := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; omega
    · intro h; subst h; rfl
  cases rop <;> simp only [relOpToCmpOp?, evalPureRelOp, Option.some.injEq] at hcop hrel
  all_goals
    cases hcop <;> (
      cases hrel
      apply Bool.eq_iff_iff.mpr
      simp [CmpOp.evalBits, BitVec.ult, BitVec.ule, hln, hrn, heq]
      try omega)

theorem intToBitVec_udiv (it : IntType) {l r : Int}
    (hs : it.signed = .Unsigned)
    (hl : it.canRepresent l = true) (hr : it.canRepresent r = true) (hr0 : r ≠ 0) :
    intToBitVec it r ≠ 0 ∧
      intToBitVec it (SpecInt.tdiv l r) = intToBitVec it l / intToBitVec it r := by
  obtain ⟨hll, hlh, hln⟩ := intToBitVec_toNat_unsigned it l hs hl
  obtain ⟨hrl, hrh, hrn⟩ := intToBitVec_toNat_unsigned it r hs hr
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hrn] at this
    have hz : (0 : BitVec (it.size.raw * 8)).toNat = 0 := rfl
    rw [hz] at this
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, hln, hrn]
    have htdiv : SpecInt.tdiv l r = ((l.toNat / r.toNat : Nat) : Int) := by
      unfold SpecInt.tdiv
      rw [← Int.toNat_of_nonneg hll, ← Int.toNat_of_nonneg hrl]
      rfl
    rw [htdiv]
    unfold intToBitVec
    simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
    have hq_lt : l.toNat / r.toNat < 2 ^ (it.size.raw * 8) :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hmod :
        (((l.toNat / r.toNat : Nat) : Int).emod ((2 ^ (it.size.raw * 8) : Nat) : Int)).toNat =
          l.toNat / r.toNat := by
      change (((l.toNat / r.toNat : Nat) : Int) % ((2 ^ (it.size.raw * 8) : Nat) : Int)).toNat = _
      rw [← Int.natCast_emod, Nat.mod_eq_of_lt hq_lt]
      rfl
    rw [hmod, Nat.mod_eq_of_lt hq_lt]

theorem intToBitVec_urem (it : IntType) {l r : Int}
    (hs : it.signed = .Unsigned)
    (hl : it.canRepresent l = true) (hr : it.canRepresent r = true) (hr0 : r ≠ 0) :
    intToBitVec it r ≠ 0 ∧
      intToBitVec it (SpecInt.tmod l r) = intToBitVec it l % intToBitVec it r := by
  obtain ⟨hll, hlh, hln⟩ := intToBitVec_toNat_unsigned it l hs hl
  obtain ⟨hrl, hrh, hrn⟩ := intToBitVec_toNat_unsigned it r hs hr
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hrn] at this
    have hz : (0 : BitVec (it.size.raw * 8)).toNat = 0 := rfl
    rw [hz] at this
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, hln, hrn]
    have htmod : SpecInt.tmod l r = ((l.toNat % r.toNat : Nat) : Int) := by
      unfold SpecInt.tmod
      rw [← Int.toNat_of_nonneg hll, ← Int.toNat_of_nonneg hrl]
      rfl
    rw [htmod]
    unfold intToBitVec
    simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
    have hq_lt : l.toNat % r.toNat < 2 ^ (it.size.raw * 8) :=
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    have hmod :
        (((l.toNat % r.toNat : Nat) : Int).emod ((2 ^ (it.size.raw * 8) : Nat) : Int)).toNat =
          l.toNat % r.toNat := by
      change (((l.toNat % r.toNat : Nat) : Int) % ((2 ^ (it.size.raw * 8) : Nat) : Int)).toNat = _
      rw [← Int.natCast_emod, Nat.mod_eq_of_lt hq_lt]
      rfl
    rw [hmod, Nat.mod_eq_of_lt hq_lt]

end

end LeanQbe.T.Frontend.MiniRustSpec
