/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
public import LeanQbe.T.Std.Containers.Src.BitSet
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Region

/-!
# `C0BitSet` Specification & Pure Model (`Std/Containers/Spec/BitSet.lean`)

Provides:
- `C0BitSet` (`24` B) `c0_header_record_bytes!` view (`C0BitSet.At`, `toBytes`, `fromBytes`)
- Pure `List Bool` abstract model (`bsSet`, `bsClr`, `bsTest`, `bsCount`, `bsNextSet`,
  `bsUnion`, `bsInter`) and word-representation invariant `BitSetWordsMatch` (including the
  zero-padding invariant on unused high bits above `nbits`)
- Spatial separation predicate `BitSet.At pBs pWords bs`
- Bytecode reference model `execBitSetModel` shared across `NativeProc`, `FastInterp`, `FlatInterp`,
  and `PrintC`
- Canonical `SpecEntry` list `specs`, `XFree` lemmas, and pure correctness lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Spec.BitSet

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Std.Containers.Src.BitSet

public section

/-! ## 1. Record-Bytes View (`C0BitSet`, 24 B) -/

c0_header_record_bytes! [C0BitSet] "c0_std_bitset.h"

@[expose] def bitsetNone : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-! ## 2. Word Count, Bit-Level Model, & Zero-Padding Invariant -/

/-- Number of 64-bit words required for `nbits` bits: `⌈nbits / 64⌉`. -/
@[expose] def numWords (nbits : Nat) : Nat := (nbits + 63) / 64

/-- Number of set bits in a 64-bit word. -/
@[expose] def bitCount64 (w : BitVec 64) : Nat :=
  (List.range 64).countP (fun k => w.getLsbD k)

/-- Sum of set bits across a word list. -/
@[expose] def wordsPopcnt : List (BitVec 64) → Nat
  | [] => 0
  | w :: ws => bitCount64 w + wordsPopcnt ws

/-- Word representation invariant: `ws` encodes `bs : List Bool` (`length = nbits`) with all
unused high bits in `≥ nbits` equal to `false`. -/
@[expose] def BitSetWordsMatch (nbits : Nat) (bs : List Bool) (ws : List (BitVec 64)) : Prop :=
  bs.length = nbits ∧
  ws.length = numWords nbits ∧
  (∀ i, i < nbits → ws[i / 64]!.getLsbD (i % 64) = bs[i]!) ∧
  (∀ wi k, wi < ws.length → k < 64 → nbits ≤ wi * 64 + k → ws[wi]!.getLsbD k = false)

/-- Pure `test` on `List Bool`. -/
@[expose] def bsTest (bs : List Bool) (idx : Nat) : Bool :=
  bs.getD idx false

/-- Pure `set` on `List Bool`. -/
@[expose] def bsSet (bs : List Bool) (idx : Nat) : List Bool :=
  if idx < bs.length then bs.set idx true else bs

/-- Pure `clr` on `List Bool`. -/
@[expose] def bsClr (bs : List Bool) (idx : Nat) : List Bool :=
  if idx < bs.length then bs.set idx false else bs

/-- Pure `count` on `List Bool`. -/
@[expose] def bsCount (bs : List Bool) : Nat :=
  bs.count true

/-- Pure recursive `next_set` from `start` on `List Bool`. -/
@[expose] def bsNextSetAux (bs : List Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | idx, fuel + 1 =>
    if idx < bs.length then
      if bs[idx]! then some idx else bsNextSetAux bs (idx + 1) fuel
    else none

/-- First index `≥ start` with `bs[j] = true`, or `none`. -/
@[expose] def bsNextSet (bs : List Bool) (start : Nat) : Option Nat :=
  bsNextSetAux bs start (bs.length - start)

/-- Pure `union` of two equal-length `List Bool`s. -/
@[expose] def bsUnion : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: xs, b :: ys => (a || b) :: bsUnion xs ys
  | xs, _ => xs

/-- Pure `inter` of two equal-length `List Bool`s. -/
@[expose] def bsInter : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: xs, b :: ys => (a && b) :: bsInter xs ys
  | xs, _ => xs

/-- Spatial ownership of a valid `C0BitSet` header + 64-bit word array matching `bs : List Bool`. -/
@[expose] def BitSet.At (pBs pWords : BitVec 64) (bs : List Bool) : Mem 64 → Prop :=
  fun m =>
    bs.length < 2 ^ 58 ∧
    ∃ ws : List (BitVec 64),
      BitSetWordsMatch bs.length bs ws ∧
      (bytes pBs ({ words := pWords
                  , nbits := BitVec.ofNat 64 bs.length
                  , nwords := BitVec.ofNat 64 ws.length } : C0BitSet).toBytes ⋆
        array (t := i64) pWords ws) m

/-! ## 3. Shared Word/Bit Arithmetic & Equivalence Lemmas -/

theorem bsSet_length (bs : List Bool) (idx : Nat) : (bsSet bs idx).length = bs.length := by
  unfold bsSet; split <;> simp

theorem bsClr_length (bs : List Bool) (idx : Nat) : (bsClr bs idx).length = bs.length := by
  unfold bsClr; split <;> simp

theorem numWords_c0_eq (nbits : BitVec 64) :
    (if 0#64 < nbits then ((nbits - 1#64) >>> 6#64) + 1#64 else 0#64) =
      BitVec.ofNat 64 (numWords nbits.toNat) := by
  by_cases h0 : nbits.toNat = 0
  · have hnb : nbits = 0#64 := BitVec.eq_of_toNat_eq h0
    subst hnb
    simp [numWords]
  · have hlt : 0#64 < nbits := by simp [BitVec.lt_def]; omega
    rw [ite_eq_left hlt]
    apply BitVec.eq_of_toNat_eq
    have hsub : (nbits - 1#64).toNat = nbits.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]
      simp
    have hshr : ((nbits - 1#64) >>> 6#64).toNat = (nbits.toNat - 1) / 64 := by
      simp [hsub, Nat.shiftRight_eq_div_pow]
    have hlt64 : (nbits.toNat - 1) / 64 + 1 < 2 ^ 64 := by
      have : nbits.toNat < 2 ^ 64 := nbits.isLt
      omega
    rw [BitVec.toNat_add, hshr, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hlt64, BitVec.toNat_ofNat, numWords, Nat.mod_eq_of_lt (by omega)]
    omega

theorem wordsMatch_clear {nbits : Nat} {bs : List Bool} {ws : List (BitVec 64)}
    (hmatch : BitSetWordsMatch nbits bs ws) :
    BitSetWordsMatch nbits (List.replicate nbits false) (List.replicate ws.length 0#64) := by
  rcases hmatch with ⟨_, hws, _, _⟩
  refine ⟨by simp, by simp [hws], ?_, ?_⟩
  · intro i hi
    have hwi : i / 64 < (List.replicate ws.length 0#64).length := by
      simp [hws, numWords]; omega
    have hbi : i < (List.replicate nbits false).length := by simp [hi]
    rw [getElem!_pos (List.replicate ws.length 0#64) (i / 64) hwi,
      getElem!_pos (List.replicate nbits false) i hbi,
      List.getElem_replicate, List.getElem_replicate]
    simp
  · intro wi k hwi _ _
    rw [getElem!_pos (List.replicate ws.length 0#64) wi hwi, List.getElem_replicate]
    simp

theorem wordsMatch_init (nbits : Nat) :
    BitSetWordsMatch nbits (List.replicate nbits false) (List.replicate (numWords nbits) 0#64) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro i hi
    have hwi : i / 64 < (List.replicate (numWords nbits) 0#64).length := by
      simp [numWords]; omega
    have hbi : i < (List.replicate nbits false).length := by simp [hi]
    rw [getElem!_pos (List.replicate (numWords nbits) 0#64) (i / 64) hwi,
      getElem!_pos (List.replicate nbits false) i hbi,
      List.getElem_replicate, List.getElem_replicate]
    simp
  · intro wi k hwi _ _
    rw [getElem!_pos (List.replicate (numWords nbits) 0#64) wi hwi, List.getElem_replicate]
    simp

/-- Shared helper for updating a single bit `idx` of a `BitSetWordsMatch` state to `b`. -/
private theorem wordsMatch_updateBit {nbits : Nat} {bs : List Bool} {ws : List (BitVec 64)}
    (hmatch : BitSetWordsMatch nbits bs ws) {idx : Nat} (hidx : idx < nbits)
    (b : Bool) (wNew : BitVec 64)
    (hwSelf : wNew.getLsbD (idx % 64) = b)
    (hwOther : ∀ k, k < 64 → k ≠ idx % 64 → wNew.getLsbD k = ws[idx / 64]!.getLsbD k) :
    BitSetWordsMatch nbits (bs.set idx b) (ws.set (idx / 64) wNew) := by
  rcases hmatch with ⟨hbs, hws, hbit, hpad⟩
  have hwi : idx / 64 < ws.length := by rw [hws]; simp [numWords]; omega
  refine ⟨by simp [hbs], by simp [hws], ?_, ?_⟩
  · intro i hi
    have hiwi : i / 64 < ws.length := by rw [hws]; simp [numWords]; omega
    have h1 := hbit i hi
    rw [getElem!_pos ws (i / 64) hiwi, getElem!_pos bs i (hbs ▸ hi)] at h1
    by_cases heqw : i / 64 = idx / 64
    · have hgetW : (ws.set (idx / 64) wNew)[i / 64]! = wNew := by
        rw [heqw, getElem!_pos (ws.set (idx / 64) wNew) (idx / 64) (by simp [hwi]),
          List.getElem_set_self (by simp [hwi])]
      rw [hgetW]
      by_cases heqi : i = idx
      · subst heqi
        rw [getElem!_pos (bs.set i b) i (by simp [hbs, hidx]),
          List.getElem_set_self (by simp [hbs, hidx])]
        exact hwSelf
      · rw [getElem!_pos (bs.set idx b) i (by simp [hbs, hi]),
          List.getElem_set_ne (Ne.symm heqi)]
        rw [hwOther (i % 64) (Nat.mod_lt _ (by omega)) (by omega)]
        rw [← h1, ← heqw, getElem!_pos ws (i / 64) hiwi]
    · have hgetW : (ws.set (idx / 64) wNew)[i / 64]! = ws[i / 64] := by
        rw [getElem!_pos (ws.set (idx / 64) wNew) (i / 64) (by simp [hiwi]),
          List.getElem_set_ne (Ne.symm heqw)]
      rw [hgetW, getElem!_pos (bs.set idx b) i (by simp [hbs, hi]),
        List.getElem_set_ne (by omega)]
      exact h1
  · intro wi k hwi' hk hge
    simp only [List.length_set] at hwi'
    rw [getElem!_pos (ws.set (idx / 64) wNew) wi (by simp [hwi'])]
    by_cases heqw : wi = idx / 64
    · subst heqw
      rw [List.getElem_set_self (by simp [hwi'])]
      have hpad0 := hpad (idx / 64) k hwi' hk hge
      rw [getElem!_pos ws (idx / 64) hwi'] at hpad0
      rw [hwOther k hk (by omega), getElem!_pos ws (idx / 64) hwi']
      exact hpad0
    · rw [List.getElem_set_ne (Ne.symm heqw)]
      have hpad0 := hpad wi k hwi' hk hge
      rwa [getElem!_pos ws wi hwi'] at hpad0

theorem wordsMatch_set {nbits : Nat} {bs : List Bool} {ws : List (BitVec 64)}
    (hmatch : BitSetWordsMatch nbits bs ws) {idx : Nat} (hidx : idx < nbits) :
    let wi := idx / 64
    let sh := BitVec.ofNat 64 (idx % 64)
    let w' := ws[wi]! ||| (1#64 <<< sh)
    BitSetWordsMatch nbits (bsSet bs idx) (ws.set wi w') := by
  have hsh : (BitVec.ofNat 64 (idx % 64)).toNat = idx % 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt64 : idx % 64 < 64 := Nat.mod_lt _ (by omega)
  have hlsl : (1#64 <<< BitVec.ofNat 64 (idx % 64)) = (1#64 <<< (idx % 64)) := by
    change (1#64 <<< (BitVec.ofNat 64 (idx % 64)).toNat) = _
    rw [hsh]
  dsimp only [bsSet]
  rw [ite_eq_left (hmatch.1 ▸ hidx)]
  refine wordsMatch_updateBit hmatch hidx true _ ?_ ?_
  · rw [BitVec.getLsbD_or, hlsl, BitVec.getLsbD_shiftLeft]
    simp [hlt64]
  · intro k hk hne
    rw [BitVec.getLsbD_or, hlsl, BitVec.getLsbD_shiftLeft]
    have hif :
        (decide (k < 64) && !decide (k < idx % 64) && (1#64).getLsbD (k - idx % 64)) =
          false := by
      rw [BitVec.getLsbD_one]
      by_cases hlt : k < idx % 64
      · simp [hk, hlt]
      · have hnez : k - idx % 64 ≠ 0 := by omega
        simp [hk, hlt, hnez]
    rw [hif]
    simp

theorem wordsMatch_clr {nbits : Nat} {bs : List Bool} {ws : List (BitVec 64)}
    (hmatch : BitSetWordsMatch nbits bs ws) {idx : Nat} (hidx : idx < nbits) :
    let wi := idx / 64
    let sh := BitVec.ofNat 64 (idx % 64)
    let w' := ws[wi]! &&& (~~~(1#64 <<< sh))
    BitSetWordsMatch nbits (bsClr bs idx) (ws.set wi w') := by
  have hsh : (BitVec.ofNat 64 (idx % 64)).toNat = idx % 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt64 : idx % 64 < 64 := Nat.mod_lt _ (by omega)
  have hlsl : (1#64 <<< BitVec.ofNat 64 (idx % 64)) = (1#64 <<< (idx % 64)) := by
    change (1#64 <<< (BitVec.ofNat 64 (idx % 64)).toNat) = _
    rw [hsh]
  dsimp only [bsClr]
  rw [ite_eq_left (hmatch.1 ▸ hidx)]
  refine wordsMatch_updateBit hmatch hidx false _ ?_ ?_
  · rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hlsl, BitVec.getLsbD_shiftLeft]
    simp [hlt64]
  · intro k hk hne
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hlsl, BitVec.getLsbD_shiftLeft]
    have hif :
        (decide (k < 64) && !decide (k < idx % 64) && (1#64).getLsbD (k - idx % 64)) =
          false := by
      rw [BitVec.getLsbD_one]
      by_cases hlt : k < idx % 64
      · simp [hk, hlt]
      · have hnez : k - idx % 64 ≠ 0 := by omega
        simp [hk, hlt, hnez]
    rw [hif]
    simp [hk]

private theorem list_range_succ_shift (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : List.range (n + 2) = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := by
      rw [List.range_succ (n := n + 1), ih]; rfl
    rw [hL, ← List.map_singleton (f := (· + 1)) (a := n), ← List.map_append,
      ← List.range_succ (n := n)]

/-- Bit count over padded word range equals `bs.count true`. -/
private theorem countP_range_eq_sum (m : Nat) (f : Nat → Bool) :
    (List.range (m * 64)).countP f =
      (List.range m).foldl (fun acc wi =>
        acc + (List.range 64).countP (fun k => f (wi * 64 + k))) 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.countP_append, ih, List.range_succ (n := m),
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.countP_map]
    rfl

private theorem foldl_sum_words (ws : List (BitVec 64)) (acc0 : Nat) :
    (List.range ws.length).foldl (fun acc wi => acc + bitCount64 ws[wi]!) acc0 =
      acc0 + wordsPopcnt ws := by
  induction ws generalizing acc0 with
  | nil => simp [wordsPopcnt]
  | cons w rest ih =>
    simp only [List.length_cons, wordsPopcnt]
    rw [list_range_succ_shift rest.length, List.foldl_cons, List.foldl_map]
    simp only [List.getElem!_cons_zero]
    have hshift :
        (List.range rest.length).foldl
          (fun acc wi => acc + bitCount64 (w :: rest)[wi + 1]!) (acc0 + bitCount64 w) =
        (List.range rest.length).foldl
          (fun acc wi => acc + bitCount64 rest[wi]!) (acc0 + bitCount64 w) := rfl
    rw [hshift, ih]
    omega

private theorem countP_bs_eq_range (bs : List Bool) :
    bs.count true = (List.range bs.length).countP (fun i => bs[i]!) := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    rw [List.count_cons, List.length_cons, list_range_succ_shift rest.length,
      List.countP_cons, List.countP_map]
    simp only [Function.comp_def, List.getElem!_cons_zero]
    have htail : (List.range rest.length).countP (fun x => (b :: rest)[x + 1]!) =
        (List.range rest.length).countP (fun x => rest[x]!) := rfl
    rw [htail, ← ih]
    cases b <;> simp

theorem wordsPopcnt_eq_bsCount {nbits : Nat} {bs : List Bool} {ws : List (BitVec 64)}
    (hmatch : BitSetWordsMatch nbits bs ws) :
    wordsPopcnt ws = bsCount bs := by
  rcases hmatch with ⟨hbs, hws, hbit, hpad⟩
  unfold bsCount
  rw [countP_bs_eq_range, hbs]
  have hle : nbits ≤ ws.length * 64 := by rw [hws]; dsimp only [numWords]; omega
  let P : Nat → Bool := fun i =>
    if _ : i < ws.length * 64 then ws[i / 64]!.getLsbD (i % 64) else false
  have heq_range :
      (List.range (ws.length * 64)).countP P = (List.range nbits).countP (fun i => bs[i]!) := by
    rw [show ws.length * 64 = nbits + (ws.length * 64 - nbits) by omega, List.range_add,
      List.countP_append, List.countP_map]
    have h1 : (List.range nbits).countP P = (List.range nbits).countP (fun i => bs[i]!) := by
      refine List.countP_congr ?_
      intro i hi
      simp only [List.mem_range] at hi
      dsimp only [P]
      rw [dite_eq_left (by omega), hbit i hi]
    have h2 : (List.range (ws.length * 64 - nbits)).countP (P ∘ fun x => nbits + x) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      simp only [List.mem_range] at hx
      dsimp only [Function.comp_def, P]
      rw [dite_eq_left (by omega), Bool.not_eq_true]
      exact hpad ((nbits + x) / 64) ((nbits + x) % 64) (Nat.div_lt_of_lt_mul (by omega))
        (Nat.mod_lt _ (by omega)) (by omega)
    rw [h1, h2, Nat.add_zero]
  rw [← heq_range, countP_range_eq_sum]
  have hsum : (List.range ws.length).foldl
      (fun acc wi => acc + (List.range 64).countP (fun k => P (wi * 64 + k))) 0 =
      (List.range ws.length).foldl (fun acc wi => acc + bitCount64 ws[wi]!) 0 := by
    suffices hcon : ∀ wi, wi < ws.length →
        (List.range 64).countP (fun k => P (wi * 64 + k)) = bitCount64 ws[wi]! by
      have hstep : ∀ k ≤ ws.length, ∀ a,
          (List.range k).foldl
            (fun acc wi => acc + (List.range 64).countP (fun k => P (wi * 64 + k))) a =
          (List.range k).foldl (fun acc wi => acc + bitCount64 ws[wi]!) a := by
        intro k hk
        induction k with
        | zero => intro a; simp
        | succ k ihk =>
          intro a
          rw [List.range_succ (n := k), List.foldl_append, List.foldl_append, List.foldl_cons,
            List.foldl_nil, List.foldl_cons, List.foldl_nil, ihk (by omega), hcon k (by omega)]
      exact hstep ws.length (Nat.le_refl _) 0
    intro wi hwi
    unfold bitCount64
    refine List.countP_congr ?_
    intro k hk
    simp only [List.mem_range] at hk
    have hmul : (wi + 1) * 64 ≤ ws.length * 64 := Nat.mul_le_mul_right 64 hwi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [P]
    rw [dite_eq_left (by omega)]
    rw [show (wi * 64 + k) / 64 = wi by omega, show (wi * 64 + k) % 64 = k by omega]
  rw [hsum, foldl_sum_words]
  simp

theorem bsUnion_length {xs ys : List Bool} (h : xs.length = ys.length) :
    (bsUnion xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [bsUnion]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [bsUnion, List.length_cons]
      rw [ih (by simp_all)]

theorem bsUnion_getElem {xs ys : List Bool} (h : xs.length = ys.length) {i : Nat}
    (hi : i < xs.length) :
    (bsUnion xs ys)[i]! = (xs[i]! || ys[i]!) := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases i with
      | zero => simp [bsUnion]
      | succ i =>
        simp only [bsUnion, List.getElem!_cons_succ]
        exact ih (by simp_all) (by simp at hi; omega)

theorem bsInter_length {xs ys : List Bool} (h : xs.length = ys.length) :
    (bsInter xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [bsInter]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [bsInter, List.length_cons]
      rw [ih (by simp_all)]

theorem bsInter_getElem {xs ys : List Bool} (h : xs.length = ys.length) {i : Nat}
    (hi : i < xs.length) :
    (bsInter xs ys)[i]! = (xs[i]! && ys[i]!) := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases i with
      | zero => simp [bsInter]
      | succ i =>
        simp only [bsInter, List.getElem!_cons_succ]
        exact ih (by simp_all) (by simp at hi; omega)

theorem bsNextSetAux_spec (bs : List Bool) (start fuel : Nat)
    (hfuel : bs.length - start ≤ fuel) :
    match bsNextSetAux bs start fuel with
    | some j => start ≤ j ∧ j < bs.length ∧ bs[j]! = true ∧
        ∀ k, start ≤ k → k < j → bs[k]! = false
    | none => ∀ k, start ≤ k → k < bs.length → bs[k]! = false := by
  induction fuel generalizing start with
  | zero =>
    have hge : bs.length ≤ start := by omega
    simp only [bsNextSetAux]
    intro k hk1 hk2; omega
  | succ fuel ih =>
    unfold bsNextSetAux
    by_cases hlt : start < bs.length
    · rw [ite_eq_left hlt, getElem!_pos bs start hlt]
      by_cases hb : bs[start] = true
      · simp only [hb, ↓reduceIte]
        refine ⟨Nat.le_refl _, hlt, ?_, fun k hk1 hk2 => by omega⟩
        rw [getElem!_pos bs start hlt, hb]
      · have hbf : bs[start] = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (start + 1) (by omega)
        cases hres : bsNextSetAux bs (start + 1) fuel with
        | some j =>
          rw [hres] at hih
          refine ⟨by omega, hih.2.1, hih.2.2.1, fun k hk1 hk2 => ?_⟩
          by_cases heq : k = start
          · subst heq; rw [getElem!_pos bs k hlt, hbf]
          · exact hih.2.2.2 k (by omega) hk2
        | none =>
          rw [hres] at hih
          intro k hk1 hk2
          by_cases heq : k = start
          · subst heq; rw [getElem!_pos bs k hlt, hbf]
          · exact hih k (by omega) hk2
    · rw [ite_eq_right hlt]
      intro k hk1 hk2; omega

theorem bsNextSet_spec (bs : List Bool) (start : Nat) :
    match bsNextSet bs start with
    | some j => start ≤ j ∧ j < bs.length ∧ bs[j]! = true ∧
        ∀ k, start ≤ k → k < j → bs[k]! = false
    | none => ∀ k, start ≤ k → k < bs.length → bs[k]! = false :=
  bsNextSetAux_spec bs start (bs.length - start) (Nat.le_refl _)

/-- Single-step unfolding of `bsNextSet`. -/
theorem bsNextSet_step (bs : List Bool) (start : Nat) :
    bsNextSet bs start =
      (if start < bs.length then
        if bs[start]! then some start else bsNextSet bs (start + 1)
      else none) := by
  by_cases hlt : start < bs.length
  · have hnz : bs.length - start ≠ 0 := by omega
    obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    unfold bsNextSet
    rw [hf, bsNextSetAux, ite_eq_left hlt, ite_eq_left hlt]
    by_cases hb : bs[start]! = true
    · rw [ite_eq_left hb, ite_eq_left hb]
    · have hbf : bs[start]! = false := Bool.eq_false_iff.mpr hb
      have hf' : bs.length - (start + 1) = f := by omega
      rw [ite_eq_right (by simp [hbf]), ite_eq_right (by simp [hbf]), hf']
  · unfold bsNextSet
    have h0 : bs.length - start = 0 := by omega
    rw [h0, bsNextSetAux, ite_eq_right hlt]

/-! ## 4. Bytecode Driver Reference Model (`execBitSetModel`) -/

/-- Decode little-endian `u64` from `8` bytes at `xs.drop off`. -/
@[expose] def bytesToU64At (xs : List UInt8) (off : Nat) : BitVec 64 :=
  (List.range 8).foldl
    (fun acc i =>
      let b : BitVec 64 := BitVec.ofNat 64 (xs.getD (off + i) 0).toNat
      acc ||| (b <<< BitVec.ofNat 64 (8 * i)))
    0#64

/-- Encode a `BitVec 64` as 8 little-endian bytes (`[UInt8]`). -/
@[expose] def u64ToLeBytes (x : BitVec 64) : List UInt8 :=
  (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256))

/-- Decode 16-byte `(opcode, arg)` pairs from an input byte buffer. -/
@[expose] def decodeOpPairs (opsBytes : List UInt8) : List (BitVec 64 × BitVec 64) :=
  (List.range (opsBytes.length / 16)).map fun oi =>
    (bytesToU64At opsBytes (16 * oi), bytesToU64At opsBytes (16 * oi + 8))

/-- Single-step state transition of `c0_bitset_exec`. -/
@[expose] def bitsetExecStep (bs1 bs2 : List Bool) (code arg : BitVec 64) :
    List Bool × List Bool × BitVec 64 :=
  if code == 0#64 then
    let res := if bsTest bs1 arg.toNat then 1#64 else 0#64
    (bsSet bs1 arg.toNat, bs2, res)
  else if code == 1#64 then
    let res := if bsTest bs1 arg.toNat then 1#64 else 0#64
    (bsClr bs1 arg.toNat, bs2, res)
  else if code == 2#64 then
    let res := if bsTest bs1 arg.toNat then 1#64 else 0#64
    (bs1, bs2, res)
  else if code == 3#64 then
    (bs1, bs2, BitVec.ofNat 64 (bsCount bs1))
  else if code == 4#64 then
    let res := match bsNextSet bs1 arg.toNat with
      | some j => BitVec.ofNat 64 j
      | none => bitsetNone
    (bs1, bs2, res)
  else if code == 5#64 then
    let res := if bsTest bs2 arg.toNat then 1#64 else 0#64
    (bs1, bsSet bs2 arg.toNat, res)
  else if code == 6#64 then
    if bs1.length == bs2.length then (bsUnion bs1 bs2, bs2, 1#64)
    else (bs1, bs2, 0#64)
  else if code == 7#64 then
    if bs1.length == bs2.length then (bsInter bs1 bs2, bs2, 1#64)
    else (bs1, bs2, 0#64)
  else if code == 8#64 then
    (List.replicate bs1.length false, bs2, 1#64)
  else
    let nb := (arg &&& 255#64).toNat
    (List.replicate nb false, List.replicate nb false, BitVec.ofNat 64 (numWords nb))

/-- Complete reference loop model for `c0_bitset_exec` matching C0 opcodes `0..9`. -/
@[expose] def execBitSetLoop :
    List (BitVec 64 × BitVec 64) → Nat → BitVec 64 → List Bool → List Bool →
      BitVec 64 × List Bool × List Bool
  | [], _, acc, bs1, bs2 => (acc, bs1, bs2)
  | (code, arg) :: rest, oi, acc, bs1, bs2 =>
    let (bs1', bs2', res) := bitsetExecStep bs1 bs2 code arg
    let acc' := (acc * 1315423911#64) ^^^ (res + BitVec.ofNat 64 oi * 17#64 + 1#64)
    execBitSetLoop rest (oi + 1) acc' bs1' bs2'

/-- Reference output `(acc, final_count)` for `c0_bitset_exec`. -/
@[expose] def execBitSetModel (opsBytes : List UInt8) : BitVec 64 × BitVec 64 :=
  let (acc, bs1, _) :=
    execBitSetLoop (decodeOpPairs opsBytes) 0 0#64
      (List.replicate 256 false) (List.replicate 256 false)
  (acc, BitVec.ofNat 64 (bsCount bs1))

theorem bitsetExecStep_invariant (bs1 bs2 : List Bool) (code arg : BitVec 64)
    (hlen : bs1.length = bs2.length) (hlt : bs1.length < 2 ^ 58) :
    let r := bitsetExecStep bs1 bs2 code arg
    r.1.length = r.2.1.length ∧ r.1.length < 2 ^ 58 := by
  dsimp only [bitsetExecStep]
  by_cases h0 : (code == 0#64) = true
  · rw [ite_eq_left h0]
    exact ⟨by simpa [bsSet_length] using hlen, by simpa [bsSet_length] using hlt⟩
  · rw [ite_eq_right h0]
    by_cases h1 : (code == 1#64) = true
    · rw [ite_eq_left h1]
      exact ⟨by simpa [bsClr_length] using hlen, by simpa [bsClr_length] using hlt⟩
    · rw [ite_eq_right h1]
      by_cases h2 : (code == 2#64) = true
      · rw [ite_eq_left h2]; exact ⟨hlen, hlt⟩
      · rw [ite_eq_right h2]
        by_cases h3 : (code == 3#64) = true
        · rw [ite_eq_left h3]; exact ⟨hlen, hlt⟩
        · rw [ite_eq_right h3]
          by_cases h4 : (code == 4#64) = true
          · rw [ite_eq_left h4]; exact ⟨hlen, hlt⟩
          · rw [ite_eq_right h4]
            by_cases h5 : (code == 5#64) = true
            · rw [ite_eq_left h5]; exact ⟨by simpa [bsSet_length] using hlen, hlt⟩
            · rw [ite_eq_right h5]
              by_cases h6 : (code == 6#64) = true
              · rw [ite_eq_left h6, ite_eq_left (beq_iff_eq.mpr hlen)]
                exact ⟨by simp [bsUnion_length hlen, hlen],
                  by simpa [bsUnion_length hlen] using hlt⟩
              · rw [ite_eq_right h6]
                by_cases h7 : (code == 7#64) = true
                · rw [ite_eq_left h7, ite_eq_left (beq_iff_eq.mpr hlen)]
                  exact ⟨by simp [bsInter_length hlen, hlen],
                    by simpa [bsInter_length hlen] using hlt⟩
                · rw [ite_eq_right h7]
                  by_cases h8 : (code == 8#64) = true
                  · rw [ite_eq_left h8]; exact ⟨by simp [hlen], by simp [hlt]⟩
                  · rw [ite_eq_right h8]
                    have hlt256 : (arg &&& 255#64).toNat < 256 := by
                      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 255 from rfl]
                      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                    exact ⟨by simp, by simpa using Nat.lt_trans hlt256 (by decide)⟩

/-- `c0_bitset_exec` preserves equal lengths of `bs1` and `bs2` (`< 2^58`). -/
theorem execBitSetLoop_invariant (ops : List (BitVec 64 × BitVec 64)) (oi : Nat)
    (acc : BitVec 64) (bs1 bs2 : List Bool)
    (hlen : bs1.length = bs2.length) (hlt : bs1.length < 2 ^ 58) :
    let r := execBitSetLoop ops oi acc bs1 bs2
    r.2.1.length = r.2.2.length ∧ r.2.1.length < 2 ^ 58 := by
  induction ops generalizing oi acc bs1 bs2 with
  | nil => exact ⟨hlen, hlt⟩
  | cons p rest ih =>
    rcases p with ⟨code, arg⟩
    dsimp only [execBitSetLoop]
    have hstep := bitsetExecStep_invariant bs1 bs2 code arg hlen hlt
    exact ih (oi + 1) _ _ _ hstep.1 hstep.2

/-! ## 5. Weakest-Precondition Function Specifications -/

/-- `c0_swar_popcnt64(x) -> popcnt64(x)`. -/
@[expose] def c0SwarPopcnt64Spec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ =>
    Q (BitVec.ofNat 64 (bitCount64 x), ()) m

/-- `c0_bitset_clear(bs) -> ()`. Accepts arbitrary initial word contents `ws` of matching length
so both initialized bitsets (`BitSet.At`) and freshly written headers (`c0_bitset_init`) qualify. -/
@[expose] def c0BitSetClearSpec : Spec [i64] [] :=
  fun (pBs, ()) m Q _ =>
    ∃ (pWords : BitVec 64) (nbits : Nat) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      nbits < 2 ^ 58 ∧
      ws.length = numWords nbits ∧
      (bytes pBs ({ words := pWords
                  , nbits := BitVec.ofNat 64 nbits
                  , nwords := BitVec.ofNat 64 ws.length } : C0BitSet).toBytes ⋆
        array (t := i64) pWords ws ⋆ R) m ∧
      ∀ m', (BitSet.At pBs pWords (List.replicate nbits false) ⋆ R) m' → Q () m'

/-- `c0_bitset_init(bs, words, nbits) -> nwords`. -/
@[expose] def c0BitSetInitSpec : Spec [i64, i64, i64] [i64] :=
  fun (pBs, pWords, nbits, ()) m Q _ =>
    nbits.toNat < 2 ^ 58 ∧
    ∃ (hdr0 : List UInt8) (initWords : List (BitVec 64)) (R : Mem 64 → Prop),
      hdr0.length = C0BitSet.sizeof ∧
      initWords.length = numWords nbits.toNat ∧
      (bytes pBs hdr0 ⋆ array (t := i64) pWords initWords ⋆ R) m ∧
      ∀ m',
        (BitSet.At pBs pWords (List.replicate nbits.toNat false) ⋆ R) m' →
        Q (BitVec.ofNat 64 (numWords nbits.toNat), ()) m'

/-- `c0_bitset_test(bs, idx) -> 0|1`. -/
@[expose] def c0BitSetTestSpec : Spec [i64, i64] [i64] :=
  fun (pBs, idx, ()) m Q _ =>
    ∃ (pWords : BitVec 64) (bs : List Bool) (R : Mem 64 → Prop),
      (BitSet.At pBs pWords bs ⋆ R) m ∧
      ∀ m', (BitSet.At pBs pWords bs ⋆ R) m' →
        Q ((if bsTest bs idx.toNat then 1#64 else 0#64), ()) m'

/-- `c0_bitset_set(bs, idx) -> prev_bit`. -/
@[expose] def c0BitSetSetSpec : Spec [i64, i64] [i64] :=
  fun (pBs, idx, ()) m Q _ =>
    ∃ (pWords : BitVec 64) (bs : List Bool) (R : Mem 64 → Prop),
      (BitSet.At pBs pWords bs ⋆ R) m ∧
      ∀ m', (BitSet.At pBs pWords (bsSet bs idx.toNat) ⋆ R) m' →
        Q ((if bsTest bs idx.toNat then 1#64 else 0#64), ()) m'

/-- `c0_bitset_clr(bs, idx) -> prev_bit`. -/
@[expose] def c0BitSetClrSpec : Spec [i64, i64] [i64] :=
  fun (pBs, idx, ()) m Q _ =>
    ∃ (pWords : BitVec 64) (bs : List Bool) (R : Mem 64 → Prop),
      (BitSet.At pBs pWords bs ⋆ R) m ∧
      ∀ m', (BitSet.At pBs pWords (bsClr bs idx.toNat) ⋆ R) m' →
        Q ((if bsTest bs idx.toNat then 1#64 else 0#64), ()) m'

/-- `c0_bitset_count(bs) -> popcnt`. -/
@[expose] def c0BitSetCountSpec : Spec [i64] [i64] :=
  fun (pBs, ()) m Q _ =>
    ∃ (pWords : BitVec 64) (bs : List Bool) (R : Mem 64 → Prop),
      (BitSet.At pBs pWords bs ⋆ R) m ∧
      ∀ m', (BitSet.At pBs pWords bs ⋆ R) m' →
        Q (BitVec.ofNat 64 (bsCount bs), ()) m'

/-- `c0_bitset_next_set(bs, start) -> idx | bitsetNone`. -/
@[expose] def c0BitSetNextSetSpec : Spec [i64, i64] [i64] :=
  fun (pBs, start, ()) m Q _ =>
    ∃ (pWords : BitVec 64) (bs : List Bool) (R : Mem 64 → Prop),
      (BitSet.At pBs pWords bs ⋆ R) m ∧
      ∀ m', (BitSet.At pBs pWords bs ⋆ R) m' →
        Q ((match bsNextSet bs start.toNat with
            | some j => BitVec.ofNat 64 j
            | none => bitsetNone), ()) m'

/-- `c0_bitset_union(dst, src) -> ok`. -/
@[expose] def c0BitSetUnionSpec : Spec [i64, i64] [i64] :=
  fun (pDst, pSrc, ()) m Q _ =>
    ∃ (wDst wSrc : BitVec 64) (bsDst bsSrc : List Bool) (R : Mem 64 → Prop),
      (BitSet.At pDst wDst bsDst ⋆ BitSet.At pSrc wSrc bsSrc ⋆ R) m ∧
      ∀ m',
        let ok := bsDst.length == bsSrc.length
        let bsDst' := if ok then bsUnion bsDst bsSrc else bsDst
        (BitSet.At pDst wDst bsDst' ⋆ BitSet.At pSrc wSrc bsSrc ⋆ R) m' →
        Q ((if ok then 1#64 else 0#64), ()) m'

/-- `c0_bitset_inter(dst, src) -> ok`. -/
@[expose] def c0BitSetInterSpec : Spec [i64, i64] [i64] :=
  fun (pDst, pSrc, ()) m Q _ =>
    ∃ (wDst wSrc : BitVec 64) (bsDst bsSrc : List Bool) (R : Mem 64 → Prop),
      (BitSet.At pDst wDst bsDst ⋆ BitSet.At pSrc wSrc bsSrc ⋆ R) m ∧
      ∀ m',
        let ok := bsDst.length == bsSrc.length
        let bsDst' := if ok then bsInter bsDst bsSrc else bsDst
        (BitSet.At pDst wDst bsDst' ⋆ BitSet.At pSrc wSrc bsSrc ⋆ R) m' →
        Q ((if ok then 1#64 else 0#64), ()) m'

/-- `c0_bitset_exec(ops, ops_len, work, work_cap) -> acc`. -/
@[expose] def c0BitSetExecSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pOps, opsLen, pWork, workCap, ()) m Q _ =>
    128 ≤ workCap.toNat ∧
    workCap.toNat < 2 ^ 64 ∧
    ∃ (opsBytes : List UInt8) (workRem : Nat) (R : Mem 64 → Prop),
      opsBytes.length = opsLen.toNat ∧
      opsBytes.length < 2 ^ 64 ∧
      workRem = workCap.toNat - 16 ∧
      (byteArr pOps opsBytes ⋆ region pWork 16 ⋆
        region (pWork + 16#64) workRem ⋆ R) m ∧
      ∀ m',
        let (acc, cnt) := execBitSetModel opsBytes
        (byteArr pOps opsBytes ⋆
          byteArr pWork (u64ToLeBytes acc ++ u64ToLeBytes cnt) ⋆
          region (pWork + 16#64) workRem ⋆ R) m' →
        Q (acc, ()) m'

/-- `c0_bitset_fi6(ops, ops_len, work, work_cap, out, out_len) -> acc`. -/
@[expose] def c0BitSetFi6Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pOps, opsLen, pWork, workCap, pOut, outLen, ()) m Q _ =>
    128 ≤ workCap.toNat ∧
    workCap.toNat < 2 ^ 64 ∧
    16 ≤ outLen.toNat ∧
    outLen.toNat < 2 ^ 64 ∧
    ∃ (opsBytes : List UInt8) (workRem : Nat) (outTail : Nat) (R : Mem 64 → Prop),
      opsBytes.length = opsLen.toNat ∧
      opsBytes.length < 2 ^ 64 ∧
      workRem = workCap.toNat - 16 ∧
      outTail = outLen.toNat - 16 ∧
      (byteArr pOps opsBytes ⋆
        region pWork 16 ⋆ region (pWork + 16#64) workRem ⋆
        region pOut 16 ⋆ region (pOut + 16#64) outTail ⋆ R) m ∧
      ∀ m',
        let (acc, cnt) := execBitSetModel opsBytes
        let outBs := u64ToLeBytes acc ++ u64ToLeBytes cnt
        (byteArr pOps opsBytes ⋆
          byteArr pWork outBs ⋆ region (pWork + 16#64) workRem ⋆
          byteArr pOut outBs ⋆ region (pOut + 16#64) outTail ⋆ R) m' →
        Q (acc, ()) m'

/-! ## 6. Specification Table & `XFree` Witnesses -/

@[expose] def e_c0_swar_popcnt64 : SpecEntry :=
  { name := "c0_swar_popcnt64", as := [i64], rs := [i64], spec := c0SwarPopcnt64Spec }
@[expose] def e_c0_bitset_clear : SpecEntry :=
  { name := "c0_bitset_clear", as := [i64], rs := [], spec := c0BitSetClearSpec }
@[expose] def e_c0_bitset_init : SpecEntry :=
  { name := "c0_bitset_init", as := [i64, i64, i64], rs := [i64], spec := c0BitSetInitSpec }
@[expose] def e_c0_bitset_test : SpecEntry :=
  { name := "c0_bitset_test", as := [i64, i64], rs := [i64], spec := c0BitSetTestSpec }
@[expose] def e_c0_bitset_set : SpecEntry :=
  { name := "c0_bitset_set", as := [i64, i64], rs := [i64], spec := c0BitSetSetSpec }
@[expose] def e_c0_bitset_clr : SpecEntry :=
  { name := "c0_bitset_clr", as := [i64, i64], rs := [i64], spec := c0BitSetClrSpec }
@[expose] def e_c0_bitset_count : SpecEntry :=
  { name := "c0_bitset_count", as := [i64], rs := [i64], spec := c0BitSetCountSpec }
@[expose] def e_c0_bitset_next_set : SpecEntry :=
  { name := "c0_bitset_next_set", as := [i64, i64], rs := [i64], spec := c0BitSetNextSetSpec }
@[expose] def e_c0_bitset_union : SpecEntry :=
  { name := "c0_bitset_union", as := [i64, i64], rs := [i64], spec := c0BitSetUnionSpec }
@[expose] def e_c0_bitset_inter : SpecEntry :=
  { name := "c0_bitset_inter", as := [i64, i64], rs := [i64], spec := c0BitSetInterSpec }
@[expose] def e_c0_bitset_exec : SpecEntry :=
  { name := "c0_bitset_exec", as := [i64, i64, i64, i64], rs := [i64], spec := c0BitSetExecSpec }
@[expose] def e_c0_bitset_fi6 : SpecEntry :=
  { name := "c0_bitset_fi6", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
    spec := c0BitSetFi6Spec }

/-- Canonical specification table aligned 1-to-1 with `c0BitSetMod.fns` (`12` functions). -/
@[expose] def specs : List SpecEntry :=
  [ e_c0_swar_popcnt64, e_c0_bitset_clear, e_c0_bitset_init, e_c0_bitset_test
  , e_c0_bitset_set, e_c0_bitset_clr, e_c0_bitset_count, e_c0_bitset_next_set
  , e_c0_bitset_union, e_c0_bitset_inter, e_c0_bitset_exec, e_c0_bitset_fi6
  ]

theorem specs_sigs : specs.map SpecEntry.sig = c0BitSetMod.sigs := by decide
theorem specs_nodup : c0BitSetMod.namesNodup :=
  Module.namesNodup_of_checkNamesNodup (by decide)

theorem c0SwarPopcnt64Spec_xfree : Spec.XFree c0SwarPopcnt64Spec := fun _ _ _ _ _ h => h
theorem c0BitSetClearSpec_xfree : Spec.XFree c0BitSetClearSpec := fun _ _ _ _ _ h => h
theorem c0BitSetInitSpec_xfree : Spec.XFree c0BitSetInitSpec := fun _ _ _ _ _ h => h
theorem c0BitSetTestSpec_xfree : Spec.XFree c0BitSetTestSpec := fun _ _ _ _ _ h => h
theorem c0BitSetSetSpec_xfree : Spec.XFree c0BitSetSetSpec := fun _ _ _ _ _ h => h
theorem c0BitSetClrSpec_xfree : Spec.XFree c0BitSetClrSpec := fun _ _ _ _ _ h => h
theorem c0BitSetCountSpec_xfree : Spec.XFree c0BitSetCountSpec := fun _ _ _ _ _ h => h
theorem c0BitSetNextSetSpec_xfree : Spec.XFree c0BitSetNextSetSpec := fun _ _ _ _ _ h => h
theorem c0BitSetUnionSpec_xfree : Spec.XFree c0BitSetUnionSpec := fun _ _ _ _ _ h => h
theorem c0BitSetInterSpec_xfree : Spec.XFree c0BitSetInterSpec := fun _ _ _ _ _ h => h
theorem c0BitSetExecSpec_xfree : Spec.XFree c0BitSetExecSpec := fun _ _ _ _ _ h => h
theorem c0BitSetFi6Spec_xfree : Spec.XFree c0BitSetFi6Spec := fun _ _ _ _ _ h => h

theorem has_c0_swar_popcnt64 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_swar_popcnt64" c0SwarPopcnt64Spec :=
  h.has (e := e_c0_swar_popcnt64) (by simp [specs]) c0SwarPopcnt64Spec_xfree

theorem has_c0_bitset_clear {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_clear" c0BitSetClearSpec :=
  h.has (e := e_c0_bitset_clear) (by simp [specs]) c0BitSetClearSpec_xfree

theorem has_c0_bitset_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_init" c0BitSetInitSpec :=
  h.has (e := e_c0_bitset_init) (by simp [specs]) c0BitSetInitSpec_xfree

theorem has_c0_bitset_test {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_test" c0BitSetTestSpec :=
  h.has (e := e_c0_bitset_test) (by simp [specs]) c0BitSetTestSpec_xfree

theorem has_c0_bitset_set {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_set" c0BitSetSetSpec :=
  h.has (e := e_c0_bitset_set) (by simp [specs]) c0BitSetSetSpec_xfree

theorem has_c0_bitset_clr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_clr" c0BitSetClrSpec :=
  h.has (e := e_c0_bitset_clr) (by simp [specs]) c0BitSetClrSpec_xfree

theorem has_c0_bitset_count {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_count" c0BitSetCountSpec :=
  h.has (e := e_c0_bitset_count) (by simp [specs]) c0BitSetCountSpec_xfree

theorem has_c0_bitset_next_set {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_next_set" c0BitSetNextSetSpec :=
  h.has (e := e_c0_bitset_next_set) (by simp [specs]) c0BitSetNextSetSpec_xfree

theorem has_c0_bitset_union {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_union" c0BitSetUnionSpec :=
  h.has (e := e_c0_bitset_union) (by simp [specs]) c0BitSetUnionSpec_xfree

theorem has_c0_bitset_inter {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_inter" c0BitSetInterSpec :=
  h.has (e := e_c0_bitset_inter) (by simp [specs]) c0BitSetInterSpec_xfree

theorem has_c0_bitset_exec {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_exec" c0BitSetExecSpec :=
  h.has (e := e_c0_bitset_exec) (by simp [specs]) c0BitSetExecSpec_xfree

theorem has_c0_bitset_fi6 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bitset_fi6" c0BitSetFi6Spec :=
  h.has (e := e_c0_bitset_fi6) (by simp [specs]) c0BitSetFi6Spec_xfree

end

end LeanQbe.T.Std.Containers.Spec.BitSet
