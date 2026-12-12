module

public import Kraken.X64.SIMD

/-!
# Kraken's lane helpers

Kraken's `BitVec.packedBinOp` and `BitVec.mapLanes` (`Kraken/X64/SIMD.lean`) cut a vector into a
tuple of lanes (`Lanes`, kraken#348) and put it back together. The proofs here reason about them
lane by lane, through `BitVec.ofLanes`: `BitVec.lanesBinOp` and `BitVec.lanesMap` are the same
functions written that way (they were Kraken's own definitions before kraken#348), and
`packedBinOp_eq_lanesBinOp` and `mapLanes_eq_lanesMap` prove them equal to Kraken's for every lane
width narrower than the vector.
-/

@[expose] public section

/-- Each lane of `c` bits of `a` and `b`, combined by `op`. -/
def BitVec.lanesBinOp {w : Nat} (c : Nat) (op : BitVec c → BitVec c → BitVec c) (a b : BitVec w) : BitVec w :=
  BitVec.ofLanes w c fun i => op (a.lane c i) (b.lane c i)

/-- Each lane of `c` bits of `a`, mapped by `f`. -/
def BitVec.lanesMap {w : Nat} (c : Nat) (f : BitVec c → BitVec c) (a : BitVec w) : BitVec w :=
  BitVec.ofLanes w c fun i => f (a.lane c i)

theorem Tuple.get_ofFn {α : Type} : ∀ {n : Nat} (f : Fin n → α) (i : Fin n), Tuple.get (Tuple.ofFn f) i = f i
  | 0, _, i => i.elim0
  | 1, f, i => by
    have : i = 0 := Fin.fin_one_eq_zero i
    subst this; rfl
  | n + 2, f, ⟨0, _⟩ => rfl
  | n + 2, f, ⟨i + 1, h⟩ => by
    simp only [Tuple.ofFn, Tuple.get]
    rw [Tuple.get_ofFn]
    rfl

theorem Lanes.get_ofFn (laneW : LaneWidth) (simdW : AvxWidth) (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits)
    (h : laneW.bits < simdW.bits) (i : Fin (simdW.bits / laneW.bits)) : (Lanes.ofFn laneW simdW f h).get i = f i := by
  cases laneW <;> cases simdW <;> first | exact absurd h (by decide) | exact Tuple.get_ofFn f i

theorem List.map_val_finRange' (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem Lanes.toBitVec_eq_ofLanes {laneW : LaneWidth} {simdW : AvxWidth} (l : Lanes laneW simdW)
    (g : Nat → BitVec laneW.bits) (hg : ∀ i : Fin (simdW.bits / laneW.bits), l.get i = g i) :
    l.toBitVec = BitVec.ofLanes simdW.bits laneW.bits g := by
  unfold Lanes.toBitVec BitVec.ofLanes
  rw [Fin.foldl_eq_finRange_foldl, ← List.map_val_finRange', List.foldl_map]
  congr 1
  funext acc i
  rw [hg i]

namespace KrakenSDM.Spec

theorem packedBinOp_eq_lanesBinOp {simdW : AvxWidth} (laneW : LaneWidth) (op : BitVec laneW.bits → BitVec laneW.bits → BitVec laneW.bits)
    (a b : BitVec simdW.bits) (h : laneW.bits < simdW.bits) :
    BitVec.packedBinOp laneW op a b h = BitVec.lanesBinOp laneW.bits op a b := by
  unfold BitVec.packedBinOp BitVec.lanesBinOp
  apply Lanes.toBitVec_eq_ofLanes
  intro i
  simp only [Lanes.zipWith, BitVec.toLanes, Lanes.get_ofFn, BitVec.lane]

theorem mapLanes_eq_lanesMap {simdW : AvxWidth} (laneW : LaneWidth) (f : BitVec laneW.bits → BitVec laneW.bits)
    (a : BitVec simdW.bits) (h : laneW.bits < simdW.bits) :
    BitVec.mapLanes laneW f a h = BitVec.lanesMap laneW.bits f a := by
  unfold BitVec.mapLanes BitVec.lanesMap
  apply Lanes.toBitVec_eq_ofLanes
  intro i
  simp only [Lanes.map, BitVec.toLanes, Lanes.get_ofFn, BitVec.lane]

theorem toBitVec32x4_eq (x : BitVec 128) :
    x.toBitVec32x4 = (x.extractLsb' 0 32, x.extractLsb' 32 32, x.extractLsb' 64 32, x.extractLsb' 96 32) := rfl

theorem ofBitVec32x4_eq (a b c d : BitVec 32) : BitVec.ofBitVec32x4 (a, b, c, d) = d ++ c ++ b ++ a := by
  unfold BitVec.ofBitVec32x4 Lanes.toBitVec
  rw [Fin.foldl_eq_finRange_foldl]
  simp only [AvxWidth.bits, LaneWidth.bits, Nat.reduceDiv, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [Lanes.get, Tuple.get, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, Fin.succ, Fin.val_zero]
  have ga : ∀ j, 32 ≤ j → a.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge a j hj
  have gb : ∀ j, 32 ≤ j → b.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge b j hj
  have gc : ∀ j, 32 ≤ j → c.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge c j hj
  by_cases h0 : k < 32
  · simp [hk, h0, show k < 64 by omega, show k < 96 by omega]
  by_cases h1 : k < 64
  · simp [hk, h0, h1, show k < 96 by omega, show k - 32 < 32 by omega, show k - 32 < 128 by omega, ga k (by omega)]
  by_cases h2 : k < 96
  · simp [hk, h0, h1, h2, show ¬ k - 32 < 32 by omega, show k - 64 < 128 by omega,
      show k - 32 - 32 = k - 64 by omega, show k - 32 < 128 by omega, ga k (by omega), gb (k - 32) (by omega),
      show k - 64 < 32 by omega]
  · simp [hk, h0, h1, h2, show ¬ k - 32 < 32 by omega, show ¬ k - 32 - 32 < 32 by omega, show k - 96 < 128 by omega,
      show k - 32 - 32 - 32 = k - 96 by omega, show k - 32 < 128 by omega, show k - 64 < 128 by omega,
      ga k (by omega), gb (k - 32) (by omega), gc (k - 64) (by omega)]

end KrakenSDM.Spec

namespace KrakenSDM.Spec

/-- `packedBinOp_eq_lanesBinOp` backwards at dword lanes, for any vector width: to turn the proofs'
`lanesBinOp 32` into the term Kraken's semantics computes. -/
theorem lanesBinOp_eq_packedBinOp32 {aw : AvxWidth} (op : BitVec 32 → BitVec 32 → BitVec 32) (x y : BitVec aw.bits) :
    BitVec.lanesBinOp 32 op x y = BitVec.packedBinOp (simdW := aw) .W32 op x y (by cases aw <;> decide) :=
  (packedBinOp_eq_lanesBinOp .W32 op x y _).symm

/-- `mapLanes_eq_lanesMap` backwards at dword lanes, for any vector width. -/
theorem lanesMap_eq_mapLanes32 {aw : AvxWidth} (f : BitVec 32 → BitVec 32) (x : BitVec aw.bits) :
    BitVec.lanesMap 32 f x = BitVec.mapLanes (simdW := aw) .W32 f x (by cases aw <;> decide) :=
  (mapLanes_eq_lanesMap .W32 f x _).symm

end KrakenSDM.Spec
