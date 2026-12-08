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

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Width-Indexed Heterogeneous Signal Vectors (`HVec`, `BitVecs`, `ResetSpec`) -/

/-- Right-nested heterogeneous signal tuple indexed by bit widths. -/
abbrev HVec (V : Nat → Type) : List Nat → Type
  | [] => PUnit
  | w :: ws => V w × HVec V ws

/-- Map a width-preserving transformation over an `HVec`. -/
def HVec.map {V₁ V₂ : Nat → Type} (f : ∀ {w}, V₁ w → V₂ w) :
    {ws : List Nat} → HVec V₁ ws → HVec V₂ ws
  | [], () => ()
  | _ :: _, (x, xs) => (f x, HVec.map f xs)

/-- Pointwise heterogeneous relation over two `HVec`s of matching widths. -/
def HVecRel {V₁ V₂ : Nat → Type} (R : ∀ w : Nat, V₁ w → V₂ w → Prop) :
    {ws : List Nat} → HVec V₁ ws → HVec V₂ ws → Prop
  | [], (), () => True
  | w :: _, (x₁, xs₁), (x₂, xs₂) => R w x₁ x₂ ∧ HVecRel R xs₁ xs₂

/-- Concrete bitvector tuple matching signal width list `ws`. -/
abbrev BitVecs (ws : List Nat) : Type := HVec BitVec ws

/-- Per-register reset specification (`none` = unconstrained / undef,
`some v` = deterministic reset bit-pattern `v`). -/
abbrev ResetSpec (ws : List Nat) : Type := HVec (fun w => Option (BitVec w)) ws

namespace ResetSpec

/-- All registers reset deterministically to zero (`0#w`). -/
def allZero : (ws : List Nat) → ResetSpec ws
  | [] => ()
  | w :: ws => (some 0#w, allZero ws)

/-- All registers have unconstrained/undefined reset (`none`). -/
def allUndef : (ws : List Nat) → ResetSpec ws
  | [] => ()
  | _ :: ws => (none, allUndef ws)

/-- Predicate asserting concrete register state `s` satisfies reset specification `spec`. -/
def Matches : {ws : List Nat} → ResetSpec ws → BitVecs ws → Prop
  | [], (), () => True
  | _ :: _, (none, rs), (_, xs) => Matches rs xs
  | _ :: _, (some v, rs), (x, xs) => x = v ∧ Matches rs xs

/-- Flatten a word-level `ResetSpec ws` into per-bit `Array LatchReset` of length `ws.sum`. -/
def toLatchResets : {ws : List Nat} → ResetSpec ws → Array LatchReset
  | [], () => #[]
  | w :: _, (none, rest) => Array.replicate w LatchReset.undef ++ toLatchResets rest
  | w :: _, (some v, rest) =>
    (Array.ofFn fun j : Fin w => LatchReset.ofBool (v.getLsbD j.val)) ++ toLatchResets rest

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

/-- Construct a `BitVec w` from its `w` LSB-first Boolean bits. -/
def bitsToBitVec (w : Nat) (f : Fin w → Bool) : BitVec w :=
  BitVec.ofNat w (bitsToNat w f)

/-- Pack a tuple of bitvectors `BitVecs ws` into `Bits ws.sum` (LSB-first within each signal,
concatenated in list order). -/
def packBits : {ws : List Nat} → BitVecs ws → Bits ws.sum
  | [], (), i => Fin.elim0 i
  | w :: ws, (v, rest), i =>
    if h : i.val < w then
      v.getLsbD i.val
    else
      packBits rest ⟨i.val - w, by
        have hi := i.isLt
        simp only [List.sum_cons] at hi
        omega⟩

/-- Unpack `Bits ws.sum` into a tuple of bitvectors `BitVecs ws`. -/
def unpackBits : {ws : List Nat} → Bits ws.sum → BitVecs ws
  | [], _ => ()
  | w :: ws, bs =>
    let v : BitVec w := bitsToBitVec w fun i : Fin w =>
      bs ⟨i.val, by simp only [List.sum_cons]; omega⟩
    let rest : BitVecs ws := unpackBits fun j : Fin ws.sum =>
      bs ⟨w + j.val, by simp only [List.sum_cons]; omega⟩
    (v, rest)

end

public section

/-! ## 3. Bit Packing Bijection & Reset Lowering Proofs -/

theorem HVecRel.mono {V₁ V₂ : Nat → Type} {R₁ R₂ : ∀ w, V₁ w → V₂ w → Prop}
    (himp : ∀ w x y, R₁ w x y → R₂ w x y) :
    {ws : List Nat} → {xs : HVec V₁ ws} → {ys : HVec V₂ ws} →
      HVecRel R₁ xs ys → HVecRel R₂ xs ys
  | [], (), (), _ => trivial
  | w :: _, (_, _), (_, _), ⟨hx, hxs⟩ => ⟨himp w _ _ hx, HVecRel.mono himp hxs⟩

private theorem bitsToNat_testBit :
    ∀ (w : Nat) (f : Fin w → Bool) (i : Nat),
      (bitsToNat w f).testBit i = if h : i < w then f ⟨i, h⟩ else false
  | 0, _, _ => by simp [bitsToNat]
  | w + 1, f, 0 => by
    simp only [bitsToNat, Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceDIte]
    cases f ⟨0, Nat.zero_lt_succ w⟩ <;> simp
  | w + 1, f, i + 1 => by
    simp only [bitsToNat, Nat.testBit_succ]
    have hdiv : ((if f ⟨0, Nat.zero_lt_succ w⟩ then 1 else 0) +
        2 * bitsToNat w (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) / 2 =
        bitsToNat w (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
      cases f ⟨0, Nat.zero_lt_succ w⟩ <;> simp <;> omega
    rw [hdiv, bitsToNat_testBit w _ i]
    by_cases h : i < w
    · have hs : i + 1 < w + 1 := Nat.succ_lt_succ h
      simp [h, hs]
    · have hs : ¬ (i + 1 < w + 1) := by omega
      simp [h, hs]

theorem getLsbD_bitsToBitVec (w : Nat) (f : Fin w → Bool) (i : Nat) :
    (bitsToBitVec w f).getLsbD i = if h : i < w then f ⟨i, h⟩ else false := by
  unfold bitsToBitVec
  rw [BitVec.getLsbD_ofNat, bitsToNat_testBit]
  by_cases h : i < w <;> simp [h]

theorem bitsToBitVec_getLsbD {w : Nat} (v : BitVec w) :
    bitsToBitVec w (fun i : Fin w => v.getLsbD i.val) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bitsToBitVec]; simp [hi]

theorem bitsToNat_getLsbD {w : Nat} (v : BitVec w) :
    bitsToNat w (fun i : Fin w => v.getLsbD i.val) = v.toNat := by
  have hlt : bitsToNat w (fun i : Fin w => v.getLsbD i.val) < 2 ^ w := by
    have hb : ∀ (n : Nat) (f : Fin n → Bool), bitsToNat n f < 2 ^ n := by
      intro n
      induction n with
      | zero => intro _; simp [bitsToNat]
      | succ n ih =>
        intro f; dsimp only [bitsToNat]
        have := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        rw [Nat.pow_succ]; cases f ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
    exact hb w _
  have hnat := congrArg BitVec.toNat (bitsToBitVec_getLsbD v)
  unfold bitsToBitVec at hnat
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat

theorem unpackBits_packBits : {ws : List Nat} → (xs : BitVecs ws) →
    unpackBits (packBits xs) = xs
  | [], () => rfl
  | w :: ws, (v, rest) => by
    simp only [unpackBits, Prod.mk.injEq]
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [getLsbD_bitsToBitVec]
      simp only [hi, ↓reduceDIte, packBits]
    · have htail :
          (fun j : Fin ws.sum =>
            packBits (ws := w :: ws) (v, rest) ⟨w + j.val, by simp [List.sum_cons]⟩) =
          packBits rest := by
        funext j
        simp only [packBits, show ¬ (w + j.val < w) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [htail]
      exact unpackBits_packBits rest

theorem packBits_unpackBits : {ws : List Nat} → (bs : Bits ws.sum) →
    packBits (unpackBits bs) = bs
  | [], bs => by
    funext i
    exact Fin.elim0 i
  | w :: ws, bs => by
    funext i
    simp only [unpackBits, packBits]
    split
    · next h =>
      rw [getLsbD_bitsToBitVec]
      simp only [h, ↓reduceDIte]
    · next h =>
      have ih := congrFun
        (packBits_unpackBits (ws := ws)
          (fun j : Fin ws.sum => bs ⟨w + j.val, by simp [List.sum_cons]⟩))
        ⟨i.val - w, by have hi := i.isLt; simp only [List.sum_cons] at hi; omega⟩
      rw [ih]
      congr 1
      ext
      dsimp only
      omega

theorem packBits_injective {ws : List Nat} {x y : BitVecs ws}
    (h : packBits x = packBits y) : x = y := by
  have := congrArg unpackBits h
  simpa [unpackBits_packBits] using this

theorem unpackBits_injective {ws : List Nat} {a b : Bits ws.sum}
    (h : unpackBits a = unpackBits b) : a = b := by
  have := congrArg packBits h
  simpa [packBits_unpackBits] using this

theorem array_getD_eq_getElem {α : Type} (a : Array α) (d : α) {i : Nat} (hi : i < a.size) :
    a.getD i d = a[i]'hi := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]; rfl

theorem array_ofFn_getD_lt {α : Type} {n : Nat} (f : Fin n → α) (d : α)
    {j : Nat} (hj : j < n) :
    (Array.ofFn f).getD j d = f ⟨j, hj⟩ := by
  rw [array_getD_eq_getElem _ _ (by simp [hj]), Array.getElem_ofFn]

theorem array_append_getD {α : Type} (a b : Array α) (d : α) (i : Nat) :
    (a ++ b).getD i d = if i < a.size then a.getD i d else b.getD (i - a.size) d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.size
  · have hlt : i < (a ++ b).size := by simp; omega
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hi, Array.getElem_append_left hi]
    simp [hi]
  · simp only [hi, ↓reduceIte]
    have hge : a.size ≤ i := Nat.le_of_not_lt hi
    by_cases h2 : i - a.size < b.size
    · have hlt : i < (a ++ b).size := by simp; omega
      rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem h2,
        Array.getElem_append_right hge]
    · have hge2 : b.size ≤ i - a.size := Nat.le_of_not_lt h2
      have hge1 : (a ++ b).size ≤ i := by simp; omega
      rw [Array.getElem?_eq_none hge1, Array.getElem?_eq_none hge2]

theorem ResetSpec.toLatchResets_size : {ws : List Nat} → (spec : ResetSpec ws) →
    spec.toLatchResets.size = ws.sum
  | [], () => rfl
  | w :: _, (none, rest) => by
    simp [ResetSpec.toLatchResets, ResetSpec.toLatchResets_size rest, List.sum_cons]
  | w :: _, (some _, rest) => by
    simp [ResetSpec.toLatchResets, ResetSpec.toLatchResets_size rest, List.sum_cons]

theorem ResetSpec.toLatchResets_initOk :
    ∀ {ws : List Nat} (spec : ResetSpec ws) (s : Bits ws.sum),
      latchResetsMatch spec.toLatchResets s ↔ ResetSpec.Matches spec (unpackBits s)
  | [], (), _ => ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩
  | w :: ws, (none, rest), s => by
    let sTail : Bits ws.sum := fun j => s ⟨w + j.val, by simp [List.sum_cons]⟩
    have ih := ResetSpec.toLatchResets_initOk rest sTail
    simp only [ResetSpec.Matches, unpackBits]
    rw [← ih]
    constructor
    · intro h j
      have h' := h ⟨w + j.val, by simp [List.sum_cons]⟩
      rw [ResetSpec.toLatchResets, array_append_getD, Array.size_replicate] at h'
      have hnot : ¬ (w + j.val < w) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at h'
      exact h'
    · intro h i
      rw [ResetSpec.toLatchResets, array_append_getD, Array.size_replicate]
      by_cases hlt : i.val < w
      · simp only [hlt, ↓reduceIte]
        have hrep : (Array.replicate w LatchReset.undef).getD i.val .undef = .undef := by
          simp [Array.getD_eq_getD_getElem?, hlt]
        rw [hrep]; trivial
      · simp only [hlt, ↓reduceIte]
        have hiw : i.val - w < ws.sum := by
          have := i.isLt; simp only [List.sum_cons] at this; omega
        have h' := h ⟨i.val - w, hiw⟩
        have hfin : (⟨w + (i.val - w), by simp only [List.sum_cons]; omega⟩ :
            Fin (w :: ws).sum) = i := by
          ext; dsimp only; omega
        dsimp only [sTail] at h'
        rwa [hfin] at h'
  | w :: ws, (some v, rest), s => by
    let sTail : Bits ws.sum := fun j => s ⟨w + j.val, by simp [List.sum_cons]⟩
    have ih := ResetSpec.toLatchResets_initOk rest sTail
    simp only [ResetSpec.Matches, unpackBits]
    rw [← ih]
    constructor
    · intro h
      refine ⟨?_, fun j => ?_⟩
      · apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [getLsbD_bitsToBitVec]
        simp only [hj, ↓reduceDIte]
        have h' := h ⟨j, by simp [List.sum_cons]; omega⟩
        rw [ResetSpec.toLatchResets, array_append_getD, Array.size_ofFn] at h'
        simp only [hj, ↓reduceIte, array_ofFn_getD_lt _ _ hj] at h'
        cases hv : v.getLsbD j <;> simpa [hv, LatchReset.ofBool] using h'
      · have h' := h ⟨w + j.val, by simp [List.sum_cons]⟩
        rw [ResetSpec.toLatchResets, array_append_getD, Array.size_ofFn] at h'
        have hnot : ¬ (w + j.val < w) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at h'
        exact h'
    · rintro ⟨hvEq, hrest⟩ i
      rw [ResetSpec.toLatchResets, array_append_getD, Array.size_ofFn]
      by_cases hlt : i.val < w
      · simp only [hlt, ↓reduceIte]
        rw [array_ofFn_getD_lt _ _ hlt]
        have hbit : s i = v.getLsbD i.val := by
          have := congrArg (fun bv : BitVec w => bv.getLsbD i.val) hvEq
          rw [getLsbD_bitsToBitVec] at this
          simp only [hlt, ↓reduceDIte] at this
          have hfi : (⟨i.val, by simp only [List.sum_cons]; omega⟩ : Fin (w :: ws).sum) = i := by
            ext; rfl
          rwa [hfi] at this
        cases hvb : v.getLsbD i.val <;> simp [LatchReset.ofBool, hbit, hvb]
      · simp only [hlt, ↓reduceIte]
        have hiw : i.val - w < ws.sum := by
          have := i.isLt; simp only [List.sum_cons] at this; omega
        have h' := hrest ⟨i.val - w, hiw⟩
        have hfin : (⟨w + (i.val - w), by simp only [List.sum_cons]; omega⟩ :
            Fin (w :: ws).sum) = i := by
          ext; dsimp only; omega
        dsimp only [sTail] at h'
        rwa [hfin] at h'

end

end LeanQbe.T.Examples.Quartz.Backend
