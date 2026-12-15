/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19

/-!
# Width-Indexed BitVec Tuple Packing & Reset Lowering (`Quartz.Backend.BitsPack`)

Provides width-indexed heterogeneous signal tuples and bit-exact packing bijections for the
`Quartz` word-level AIGER/CEC backend (`<= std3`):
- `HVec`, `HVecRel`, `BitVecs`, `ResetSpec`, `ResetSpec.toLatchResets`, `latchResetsMatch`.
- `bitsToNat`, `bitsToBitVec`, `packBits`, `unpackBits`.
- `unpackBits_packBits`, `packBits_unpackBits`, `packBits_injective`, `unpackBits_injective`,
  `ResetSpec.toLatchResets_size`, and `ResetSpec.toLatchResets_initOk`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option compiler.reuse false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Width-Indexed Heterogeneous Signal Vectors (`HVec`, `BitVecs`, `ResetSpec`) -/

/-- Right-nested heterogeneous signal tuple indexed by bit widths. -/
abbrev HVec (V : Nat → Type) : List Nat → Type :=
  List.rec PUnit fun w _ ih => V w × ih

/-- Pointwise heterogeneous relation over two `HVec`s of matching widths. -/
def HVecRel {V₁ V₂ : Nat → Type} (R : ∀ w : Nat, V₁ w → V₂ w → Prop)
    {ws : List Nat} : HVec V₁ ws → HVec V₂ ws → Prop :=
  List.rec (motive := fun ws => HVec V₁ ws → HVec V₂ ws → Prop)
    (fun _ _ => True)
    (fun w _ ih x y => R w x.1 y.1 ∧ ih x.2 y.2) ws

/-- Concrete bitvector tuple matching signal width list `ws`. -/
abbrev BitVecs (ws : List Nat) : Type := HVec BitVec ws

/-- Per-register reset specification (`none` = unconstrained / undef,
`some v` = deterministic reset bit-pattern `v`). -/
abbrev ResetSpec (ws : List Nat) : Type := HVec (fun w => Option (BitVec w)) ws

namespace ResetSpec

/-- Predicate asserting concrete register state `s` satisfies reset specification `spec`. -/
def Matches {ws : List Nat} : ResetSpec ws → BitVecs ws → Prop :=
  List.rec (motive := fun ws => ResetSpec ws → BitVecs ws → Prop)
    (fun _ _ => True)
    (fun _ _ ih r s => Option.casesOn r.1 (ih r.2 s.2) fun v => s.1 = v ∧ ih r.2 s.2) ws

end ResetSpec

/-- Per-bit reset validity matching `AigerSeq.toSeqCircuit.initOk`. -/
def latchResetsMatch (lr : Array LatchReset) {L : Nat} (s : Bits L) : Prop :=
  ∀ i : Fin L,
    match lr.getD i.val .undef with
    | .zero => s i = false
    | .one => s i = true
    | .undef => True

/-! ## 2. Bit Packing Definitions (`BitVecs ws ↔ Bits ws.sum`) -/

/-- Pack `w` little-endian Booleans into a `Nat < 2^w`. -/
def bitsToNat : (w : Nat) → (Fin w → Bool) → Nat
  | 0, _ => 0
  | w + 1, f =>
    (if f ⟨0, Nat.zero_lt_succ w⟩ then 1 else 0) +
      2 * bitsToNat w (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
termination_by structural w => w

/-- Construct a `BitVec w` from its `w` LSB-first Boolean bits. -/
def bitsToBitVec (w : Nat) (f : Fin w → Bool) : BitVec w :=
  BitVec.ofNat w (bitsToNat w f)

/-- Pack a tuple of bitvectors `BitVecs ws` into `Bits ws.sum` (LSB-first per signal). -/
def packBits : {ws : List Nat} → BitVecs ws → Bits ws.sum
  | [], _, i => Fin.elim0 i
  | w :: ws, xs, i =>
    if h : i.val < w then xs.1.getLsbD i.val
    else packBits xs.2 ⟨i.val - w,
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (List.sum_cons (a := w) (l := ws) ▸ i.isLt)⟩
termination_by structural ws => ws

/-- Unpack `Bits ws.sum` into a tuple of bitvectors `BitVecs ws`. -/
def unpackBits {ws : List Nat} (bs : Bits ws.sum) : BitVecs ws :=
  List.casesOn (motive := fun ws => Bits ws.sum → BitVecs ws) ws
    (fun _ => ())
    (fun w ws bs =>
      (bitsToBitVec w fun i : Fin w =>
        bs ⟨i.val, List.sum_cons (a := w) (l := ws) ▸
          Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right w ws.sum)⟩,
       unpackBits fun j : Fin ws.sum =>
        bs ⟨w + j.val, List.sum_cons (a := w) (l := ws) ▸ Nat.add_lt_add_left j.isLt w⟩)) bs
termination_by structural ws

end

public section

private def hvecMapGo {V₁ V₂ : Nat → Type} (f : ∀ {w}, V₁ w → V₂ w) (ws : List Nat) :
    HVec V₁ ws → HVec V₂ ws :=
  List.casesOn (motive := fun ws => HVec V₁ ws → HVec V₂ ws) ws (fun _ => ())
    (fun _ ws xs => (f xs.1, hvecMapGo f ws xs.2))
termination_by structural ws

/-- Map a width-preserving transformation over an `HVec`. -/
def HVec.map {V₁ V₂ : Nat → Type} (f : ∀ {w}, V₁ w → V₂ w) {ws : List Nat} (xs : HVec V₁ ws) :
    HVec V₂ ws := hvecMapGo f ws xs

namespace ResetSpec

private def allZeroGo : (ws : List Nat) → ResetSpec ws
  | [] => () | w :: ws => (some 0#w, allZeroGo ws)

/-- All registers reset deterministically to zero (`0#w`). -/
def allZero (ws : List Nat) : ResetSpec ws := allZeroGo ws

private def allUndefGo : (ws : List Nat) → ResetSpec ws
  | [] => () | _ :: ws => (none, allUndefGo ws)

/-- All registers have unconstrained/undefined reset (`none`). -/
def allUndef (ws : List Nat) : ResetSpec ws := allUndefGo ws

private def toLatchResetsGo (ws : List Nat) : ResetSpec ws → Array LatchReset :=
  List.casesOn (motive := fun ws => ResetSpec ws → Array LatchReset) ws (fun _ => #[])
    (fun w ws r =>
      Option.casesOn r.1 (Array.replicate w LatchReset.undef)
        (fun v => Array.ofFn fun j : Fin w => LatchReset.ofBool (v.getLsbD j.val)) ++
      toLatchResetsGo ws r.2)
termination_by structural ws

/-- Flatten a word-level `ResetSpec ws` into per-bit `Array LatchReset` of length `ws.sum`. -/
def toLatchResets {ws : List Nat} (r : ResetSpec ws) : Array LatchReset := toLatchResetsGo ws r

end ResetSpec

/-! ## 3. Bit Packing Bijection & Reset Lowering Proofs -/

theorem HVecRel.mono {V₁ V₂ : Nat → Type} {R₁ R₂ : ∀ w, V₁ w → V₂ w → Prop}
    (himp : ∀ w x y, R₁ w x y → R₂ w x y) {ws : List Nat} {xs : HVec V₁ ws} {ys : HVec V₂ ws}
    (h : HVecRel R₁ xs ys) : HVecRel R₂ xs ys := by
  induction ws with
  | nil => trivial
  | cons w ws ih => exact ⟨himp w xs.1 ys.1 h.1, ih h.2⟩

private theorem add_two_mul_div2 (b : Bool) (n : Nat) :
    ((if b then 1 else 0) + 2 * n) / 2 = n := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact Nat.mul_div_right n Nat.zero_lt_two
  · simp only [↓reduceIte]; rw [Nat.add_comm, Nat.mul_add_div Nat.zero_lt_two]; rfl

private theorem bitsToNat_testBit (w : Nat) (f : Fin w → Bool) (i : Nat) :
    (bitsToNat w f).testBit i = if h : i < w then f ⟨i, h⟩ else false := by
  induction w generalizing i with
  | zero => simp only [Nat.not_lt_zero, ↓reduceDIte]; exact Nat.zero_testBit i
  | succ m ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceDIte]
      change ((if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
        2 * bitsToNat m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).testBit 0 = _
      rw [Nat.testBit_zero]
      cases h0 : f ⟨0, Nat.zero_lt_succ m⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_mod_right]; rfl
      · simp only [↓reduceIte, Nat.add_comm 1, Nat.mul_add_mod]; rfl
    | succ k =>
      change ((if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
        2 * bitsToNat m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).testBit (k + 1) = _
      rw [Nat.testBit_succ, add_two_mul_div2, ih _ k]
      by_cases h : k < m
      · have hs := Nat.succ_lt_succ h; simp only [h, hs, ↓reduceDIte]
      · have hs : ¬ k + 1 < m + 1 := fun h' => h (Nat.lt_of_succ_lt_succ h')
        simp only [h, hs, ↓reduceDIte]

theorem getLsbD_bitsToBitVec (w : Nat) (f : Fin w → Bool) (i : Nat) :
    (bitsToBitVec w f).getLsbD i = if h : i < w then f ⟨i, h⟩ else false := by
  unfold bitsToBitVec; rw [BitVec.getLsbD_ofNat, bitsToNat_testBit]
  by_cases h : i < w
  · simp only [h, ↓reduceDIte, decide_true, Bool.true_and]
  · simp only [h, ↓reduceDIte, decide_false, Bool.false_and]

theorem bitsToBitVec_getLsbD {w : Nat} (v : BitVec w) :
    bitsToBitVec w (fun i : Fin w => v.getLsbD i.val) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bitsToBitVec]; simp only [hi, ↓reduceDIte]

private theorem bitsToNat_lt (n : Nat) (f : Fin n → Bool) : bitsToNat n f < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    change (if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
      2 * bitsToNat m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) < 2 ^ (m + 1)
    have hm := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
    cases f ⟨0, Nat.zero_lt_succ m⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.mul_lt_mul_of_pos_left hm Nat.zero_lt_two
    · simp only [↓reduceIte]
      have h2 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hm)
      rw [Nat.mul_succ] at h2; rw [Nat.add_comm 1]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) h2

theorem bitsToNat_getLsbD {w : Nat} (v : BitVec w) :
    bitsToNat w (fun i : Fin w => v.getLsbD i.val) = v.toNat := by
  have hnat := congrArg BitVec.toNat (bitsToBitVec_getLsbD v)
  unfold bitsToBitVec at hnat
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bitsToNat_lt w _)] at hnat

private theorem not_add_lt_left (w k : Nat) : ¬ (w + k < w) :=
  Nat.not_lt_of_ge (Nat.le_add_right w k)

theorem unpackBits_packBits {ws : List Nat} (xs : BitVecs ws) :
    unpackBits (packBits xs) = xs := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases xs with ⟨v, rest⟩
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (bitsToBitVec w _).getLsbD i = v.getLsbD i
      rw [getLsbD_bitsToBitVec]; simp only [hi, ↓reduceDIte]
      change (if h : i < w then v.getLsbD i else _) = v.getLsbD i
      simp only [hi, ↓reduceDIte]
    · have htail :
          (fun j : Fin ws.sum => packBits (ws := w :: ws) (v, rest)
            ⟨w + j.val, List.sum_cons (a := w) (l := ws) ▸ Nat.add_lt_add_left j.isLt w⟩) =
          packBits rest := by
        funext j
        change (if h : w + j.val < w then _ else packBits rest ⟨w + j.val - w, _⟩) = packBits rest j
        simp only [not_add_lt_left w j.val, ↓reduceDIte]
        exact congrArg (packBits rest) (Fin.ext (Nat.add_sub_cancel_left w j.val))
      change unpackBits (fun j : Fin ws.sum => packBits (ws := w :: ws) (v, rest) _) = rest
      rw [htail]; exact ih rest

theorem packBits_unpackBits {ws : List Nat} (bs : Bits ws.sum) :
    packBits (unpackBits bs) = bs := by
  induction ws with
  | nil => funext i; exact Fin.elim0 i
  | cons w ws ih =>
    funext i
    change (if h : i.val < w then (bitsToBitVec w _).getLsbD i.val
      else packBits (unpackBits _) ⟨i.val - w, _⟩) = bs i
    by_cases h : i.val < w
    · simp only [h, ↓reduceDIte]; rw [getLsbD_bitsToBitVec]; simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hge := Nat.le_of_not_lt h
      have hiw : i.val - w < ws.sum :=
        Nat.sub_lt_left_of_lt_add hge (List.sum_cons (a := w) (l := ws) ▸ i.isLt)
      rw [congrFun (ih (fun j : Fin ws.sum =>
        bs ⟨w + j.val, List.sum_cons (a := w) (l := ws) ▸ Nat.add_lt_add_left j.isLt w⟩))
        ⟨i.val - w, hiw⟩]
      exact congrArg bs (Fin.ext (Nat.add_sub_of_le hge))

theorem packBits_injective {ws : List Nat} {x y : BitVecs ws}
    (h : packBits x = packBits y) : x = y := by
  have := congrArg unpackBits h; rw [unpackBits_packBits, unpackBits_packBits] at this; exact this

theorem unpackBits_injective {ws : List Nat} {a b : Bits ws.sum}
    (h : unpackBits a = unpackBits b) : a = b := by
  have := congrArg packBits h; rw [packBits_unpackBits, packBits_unpackBits] at this; exact this

theorem array_getD_eq_getElem {α : Type} (a : Array α) (d : α) {i : Nat} (hi : i < a.size) :
    a.getD i d = a[i]'hi := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]; rfl

theorem array_ofFn_getD_lt {α : Type} {n : Nat} (f : Fin n → α) (d : α) {j : Nat} (hj : j < n) :
    (Array.ofFn f).getD j d = f ⟨j, hj⟩ := by
  rw [array_getD_eq_getElem _ _ ((Array.size_ofFn (f := f)).symm ▸ hj), Array.getElem_ofFn]

theorem array_append_getD {α : Type} (a b : Array α) (d : α) (i : Nat) :
    (a ++ b).getD i d = if i < a.size then a.getD i d else b.getD (i - a.size) d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.size
  · have hlt : i < (a ++ b).size := (Array.size_append (xs := a) (ys := b)).symm ▸
      Nat.lt_of_lt_of_le hi (Nat.le_add_right a.size b.size)
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hi, Array.getElem_append_left hi]
    simp only [hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte]; have hge := Nat.le_of_not_lt hi
    by_cases h2 : i - a.size < b.size
    · have hlt : i < (a ++ b).size := (Array.size_append (xs := a) (ys := b)).symm ▸
        (Nat.add_sub_of_le hge ▸ Nat.add_lt_add_left h2 a.size)
      rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem h2,
        Array.getElem_append_right hge]
    · have hge2 := Nat.le_of_not_lt h2
      have hge1 : (a ++ b).size ≤ i := (Array.size_append (xs := a) (ys := b)).symm ▸
        (Nat.add_sub_of_le hge ▸ Nat.add_le_add_left hge2 a.size)
      rw [Array.getElem?_eq_none hge1, Array.getElem?_eq_none hge2]

theorem ResetSpec.toLatchResets_size {ws : List Nat} (spec : ResetSpec ws) :
    spec.toLatchResets.size = ws.sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases spec with ⟨o, rest⟩
    cases o with
    | none =>
      change (Array.replicate w LatchReset.undef ++ ResetSpec.toLatchResets rest).size = _
      rw [Array.size_append, Array.size_replicate, ih rest, List.sum_cons]
    | some v =>
      change ((Array.ofFn fun j : Fin w => LatchReset.ofBool (v.getLsbD j.val)) ++
        ResetSpec.toLatchResets rest).size = _
      rw [Array.size_append, Array.size_ofFn, ih rest, List.sum_cons]

private theorem latchResetsMatch_tail {w : Nat} {ws : List Nat}
    {hd tl : Array LatchReset} (hsz : hd.size = w) {s : Bits (w :: ws).sum} :
    (∀ i : Fin (w :: ws).sum, ¬ i.val < w →
      match (hd ++ tl).getD i.val .undef with
      | .zero => s i = false | .one => s i = true | .undef => True) ↔
    latchResetsMatch tl (fun j : Fin ws.sum =>
      s ⟨w + j.val, List.sum_cons (a := w) (l := ws) ▸ Nat.add_lt_add_left j.isLt w⟩) := by
  constructor
  · intro h j
    have h' := h ⟨w + j.val, List.sum_cons (a := w) (l := ws) ▸ Nat.add_lt_add_left j.isLt w⟩
      (not_add_lt_left w j.val)
    rw [array_append_getD, hsz] at h'
    simp only [not_add_lt_left w j.val, ↓reduceIte, Nat.add_sub_cancel_left] at h'
    exact h'
  · intro h i hnot
    have hge := Nat.le_of_not_lt hnot
    have hiw : i.val - w < ws.sum :=
      Nat.sub_lt_left_of_lt_add hge (List.sum_cons (a := w) (l := ws) ▸ i.isLt)
    have hs := congrArg s (Fin.ext (Nat.add_sub_of_le hge) :
      (⟨w + (i.val - w), Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hiw w)
        (List.sum_cons (a := w) (l := ws)).symm⟩ : Fin (w :: ws).sum) = i)
    rw [array_append_getD, hsz]; simp only [hnot, ↓reduceIte]; rw [← hs]; exact h ⟨i.val - w, hiw⟩

theorem ResetSpec.toLatchResets_initOk {ws : List Nat} (spec : ResetSpec ws) (s : Bits ws.sum) :
    latchResetsMatch spec.toLatchResets s ↔ ResetSpec.Matches spec (unpackBits s) := by
  induction ws with
  | nil => exact ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩
  | cons w ws ih =>
    rcases spec with ⟨o, rest⟩
    let sTail : Bits ws.sum := fun j =>
      s ⟨w + j.val, List.sum_cons (a := w) (l := ws) ▸ Nat.add_lt_add_left j.isLt w⟩
    have hih := ih rest sTail
    cases o with
    | none =>
      change latchResetsMatch (Array.replicate w .undef ++ ResetSpec.toLatchResets rest) s ↔
        ResetSpec.Matches rest (unpackBits sTail)
      rw [← hih, ← latchResetsMatch_tail (Array.size_replicate (n := w) (v := LatchReset.undef))]
      refine ⟨fun h i _ => h i, fun h i => ?_⟩
      by_cases hlt : i.val < w
      · rw [array_append_getD, Array.size_replicate]; simp only [hlt, ↓reduceIte]
        rw [array_getD_eq_getElem _ _
          ((Array.size_replicate (n := w) (v := LatchReset.undef)).symm ▸ hlt),
          Array.getElem_replicate]
        trivial
      · exact h i hlt
    | some v =>
      let hd := Array.ofFn fun j : Fin w => LatchReset.ofBool (v.getLsbD j.val)
      have hsz : hd.size = w := Array.size_ofFn
      change latchResetsMatch (hd ++ ResetSpec.toLatchResets rest) s ↔
        (bitsToBitVec w (fun j : Fin w => s ⟨j.val, List.sum_cons (a := w) (l := ws) ▸
          Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right w ws.sum)⟩)) = v ∧
        ResetSpec.Matches rest (unpackBits sTail)
      rw [← hih, ← latchResetsMatch_tail hsz]
      constructor
      · intro h
        refine ⟨?_, fun i _ => h i⟩
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [getLsbD_bitsToBitVec]; simp only [hj, ↓reduceDIte]
        have h' := h ⟨j, List.sum_cons (a := w) (l := ws) ▸
          Nat.lt_of_lt_of_le hj (Nat.le_add_right w ws.sum)⟩
        rw [array_append_getD, hsz] at h'; simp only [hj, ↓reduceIte] at h'
        rw [array_ofFn_getD_lt _ _ hj] at h'
        cases hv : v.getLsbD j <;> (rw [hv] at h'; exact h')
      · rintro ⟨hvEq, hrest⟩ i
        by_cases hlt : i.val < w
        · rw [array_append_getD, hsz]; simp only [hlt, ↓reduceIte]
          rw [array_ofFn_getD_lt _ _ hlt]
          have hbit : s i = v.getLsbD i.val := by
            have hc := congrArg (fun bv : BitVec w => bv.getLsbD i.val) hvEq
            rw [getLsbD_bitsToBitVec] at hc; simp only [hlt, ↓reduceDIte] at hc; exact hc
          cases hvb : v.getLsbD i.val <;> exact hbit.trans hvb
        · exact hrest i hlt

end

end LeanQbe.T.Examples.Quartz.Backend
