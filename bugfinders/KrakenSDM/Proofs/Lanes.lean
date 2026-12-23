module

public import Kraken.X64.SIMD

open Kraken.X64

/-!
# Kraken's lane helpers

Kraken's `BitVec.packedBinOp` and `BitVec.mapLanes` (`Kraken/X64/SIMD.lean`) cut a vector into a
tuple of lanes (`Lanes`, kraken#348) and put it back together. The proofs here reason about them
lane by lane, through `BitVec.ofLaneFn`, Kraken's `BitVec.ofLanes` as it was before kraken#393: at
any widths, with the lanes indexed by `Nat` and joined by a fold (`getLsbD_laneFold`).
`ofLanes_eq_ofLaneFn` turns Kraken's `ofLanes` (a `flattenList` of `List.finRange`) into it.
`BitVec.lanesBinOp` and `BitVec.lanesMap` are Kraken's lane helpers written that way (they were
Kraken's own definitions before kraken#348), and `packedBinOp_eq_lanesBinOp` and
`mapLanes_eq_lanesMap` prove them equal to Kraken's for every lane width narrower than the vector.
-/

@[expose] public section

/-- The vector of width `w` whose lane `i` of `c` bits is `f i`: Kraken's `BitVec.ofLanes` before
kraken#393, the form the proofs reason with (`ofLanes_eq_ofLaneFn`). -/
def BitVec.ofLaneFn (w c : Nat) (f : Nat → BitVec c) : BitVec w :=
  (List.range (w / c)).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w

/-- Each lane of `c` bits of `a` and `b`, combined by `op`. -/
def BitVec.lanesBinOp {w : Nat} (c : Nat) (op : BitVec c → BitVec c → BitVec c) (a b : BitVec w) : BitVec w :=
  BitVec.ofLaneFn w c fun i => op (a.lane c i) (b.lane c i)

/-- Each lane of `c` bits of `a`, mapped by `f`. -/
def BitVec.lanesMap {w : Nat} (c : Nat) (f : BitVec c → BitVec c) (a : BitVec w) : BitVec w :=
  BitVec.ofLaneFn w c fun i => f (a.lane c i)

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

namespace KrakenSDM.Spec

theorem divmod_split (c : Nat) (hc : 0 < c) (b : Nat) : ∃ q r, r < c ∧ b = c * q + r ∧ b / c = q ∧ b % c = r :=
  ⟨b / c, b % c, Nat.mod_lt _ hc, (Nat.div_add_mod b c).symm, rfl, rfl⟩

theorem getLsbD_laneFold (w c : Nat) (hc : 0 < c) (f : Nat → BitVec c) : ∀ (n b : Nat),
    ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w).getLsbD b =
      (decide (b < w) && decide (b < c * n) && (f (b / c)).getLsbD (b % c))
  | 0, b => by simp
  | n + 1, b => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      getLsbD_laneFold w c hc f n b]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    obtain ⟨q, r, hr, rfl, hq, hm⟩ := divmod_split c hc b
    rw [hq, hm]
    rcases Nat.lt_trichotomy q n with h | rfl | h
    · have h1 : c * q + r < c * n := by
        have := Nat.mul_le_mul_left c (show q + 1 ≤ n by omega); rw [Nat.mul_add] at this; omega
      have h2 : c * q + r < c * (n + 1) := by rw [Nat.mul_add]; omega
      simp [h1, h2]
    · have h1 : ¬ c * q + r < c * q := by omega
      have h2 : c * q + r < c * (q + 1) := by rw [Nat.mul_add]; omega
      have h3 : c * q + r - c * q = r := by omega
      by_cases hw : c * q + r < w
      · simp [h1, h2, h3, hr, hw, show r < w by omega]
      · simp [hw]
    · have h0 := Nat.mul_le_mul_left c (show n + 1 ≤ q by omega)
      have h1 : ¬ c * q + r < c * n := by rw [Nat.mul_add] at h0; omega
      have h2 : ¬ c * q + r < c * (n + 1) := by omega
      have h3 : ¬ c * q + r - c * n < c := by rw [Nat.mul_add] at h0; omega
      simp only [h1, h2, decide_false, Bool.and_false, Bool.false_and, Bool.false_or]
      rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp

theorem getLsbD_ofLaneFn (w c : Nat) (hc : 0 < c) (f : Nat → BitVec c) (b : Nat) :
    (BitVec.ofLaneFn w c f).getLsbD b = (decide (b < w) && decide (b < c * (w / c)) && (f (b / c)).getLsbD (b % c)) :=
  getLsbD_laneFold w c hc f _ b

/-- Kraken's `ofLanes` is `ofLaneFn` of any function that agrees with its lanes. -/
theorem ofLanes_eq_ofLaneFn (simdW : AvxWidth) (laneW : LaneWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits ≤ simdW.bits)
    (g : Nat → BitVec laneW.bits) (hg : ∀ i, f i = g i) :
    BitVec.ofLanes simdW laneW f h = BitVec.ofLaneFn simdW.bits laneW.bits g := by
  have hc : 0 < laneW.bits := by cases laneW <;> decide
  have hmul := LaneWidth.bits_mul_div laneW simdW h
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hq : k / laneW.bits < simdW.bits / laneW.bits :=
    Nat.div_lt_of_lt_mul (by rw [hmul]; exact hk)
  rw [getLsbD_ofLaneFn _ _ hc, BitVec.ofLanes, BitVec.getLsbD_cast, BitVec.getLsbD_flattenList]
  have e : ∀ n q : Nat, q < n → n - 1 - (n - 1 - q) = q ∧ n - 1 - q < n := by omega
  obtain ⟨e1, e2⟩ := e _ _ hq
  simp only [List.length_reverse, List.length_map, List.length_finRange, hmul, hk, decide_true,
    Bool.true_and]
  rw [List.getElem?_reverse (by simp only [List.length_map, List.length_finRange]; exact e2)]
  simp only [List.length_map, List.length_finRange, e1, List.getElem?_map,
    List.getElem?_eq_getElem (show k / laneW.bits < (List.finRange _).length by simpa using hq),
    List.getElem_finRange, Option.map_some, Option.getD_some, hg]
  rfl

end KrakenSDM.Spec

theorem Lanes.toBitVec_eq_ofLanes {laneW : LaneWidth} {simdW : AvxWidth} (l : Lanes laneW simdW)
    (g : Nat → BitVec laneW.bits) (hg : ∀ i : Fin (simdW.bits / laneW.bits), l.get i = g i) :
    l.toBitVec = BitVec.ofLaneFn simdW.bits laneW.bits g :=
  KrakenSDM.Spec.ofLanes_eq_ofLaneFn _ _ _ _ g hg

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

/-- Four dwords appended, highest first, are `ofLaneFn` over them, lowest first. -/
theorem append4_eq_ofLaneFn (a b c d : BitVec 32) :
    d ++ c ++ b ++ a = BitVec.ofLaneFn 128 32 fun | 0 => a | 1 => b | 2 => c | _ => d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.ofLaneFn, getLsbD_laneFold 128 32 (by decide)]
  simp only [BitVec.getLsbD_append]
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 32 ∧ i = 32 * k + j := ⟨i / 32, i % 32, Nat.mod_lt _ (by omega), by omega⟩
  have hk : (32 * k + j) / 32 = k := by omega
  have hm : (32 * k + j) % 32 = j := by omega
  rw [hk, hm]
  obtain _|_|_|_|k := k
  all_goals try omega
  all_goals simp only [show 32 * 0 + j = j by omega, show 32 * (0 + 1) + j = j + 32 by omega,
    show 32 * (0 + 1 + 1) + j = j + 64 by omega, show 32 * (0 + 1 + 1 + 1) + j = j + 96 by omega]
  all_goals simp (config := {decide := true}) [hj, show j < 128 by omega, show j + 32 < 128 by omega,
    show j + 64 < 128 by omega, show j + 96 < 128 by omega]
  all_goals (try congr 1) <;> (try omega)

/-- Kraken's `ofBitVec32x4` is `ofLaneFn` over the four dwords, lowest first. -/
theorem ofBitVec32x4_ofLanes4 (a b c d : BitVec 32) :
    BitVec.ofBitVec32x4 (a, b, c, d) = BitVec.ofLaneFn 128 32 fun | 0 => a | 1 => b | 2 => c | _ => d :=
  Lanes.toBitVec_eq_ofLanes _ _ fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl

theorem ofBitVec32x4_eq (a b c d : BitVec 32) : BitVec.ofBitVec32x4 (a, b, c, d) = d ++ c ++ b ++ a :=
  (ofBitVec32x4_ofLanes4 a b c d).trans (append4_eq_ofLaneFn a b c d).symm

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

namespace KrakenSDM.Spec

/-! Kraken's vector operations at any lane width `n : Width` name the lanes `n.toLaneWidth`, whose
width is `n.bits` only lane width by lane width; these restate them with `n.bits`. -/

theorem packedBinOp_add_toLaneWidth (n : Width) {aw : AvxWidth} (a b : BitVec aw.bits)
    (h : n.toLaneWidth.bits < aw.bits) :
    BitVec.packedBinOp n.toLaneWidth (· + ·) a b h = BitVec.lanesBinOp n.bits (· + ·) a b := by
  cases n <;> exact packedBinOp_eq_lanesBinOp _ _ _ _ _

theorem mapLanes_shl_toLaneWidth (n : Width) (c : Nat) {aw : AvxWidth} (a : BitVec aw.bits)
    (h : n.toLaneWidth.bits < aw.bits) :
    BitVec.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0) a h =
      BitVec.lanesMap n.bits (fun x => if c < n.bits then x <<< c else 0) a := by
  cases n <;> exact mapLanes_eq_lanesMap _ _ _ _

theorem mapLanes_shr_toLaneWidth (n : Width) (c : Nat) {aw : AvxWidth} (a : BitVec aw.bits)
    (h : n.toLaneWidth.bits < aw.bits) :
    BitVec.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0) a h =
      BitVec.lanesMap n.bits (fun x => if c < n.bits then x >>> c else 0) a := by
  cases n <;> exact mapLanes_eq_lanesMap _ _ _ _

theorem mapLanes_ror_toLaneWidth (n : Width) (c : Nat) {aw : AvxWidth} (a : BitVec aw.bits)
    (h : n.toLaneWidth.bits < aw.bits) :
    BitVec.mapLanes n.toLaneWidth (·.rotateRight c) a h = BitVec.lanesMap n.bits (·.rotateRight c) a := by
  cases n <;> exact mapLanes_eq_lanesMap _ _ _ _

end KrakenSDM.Spec

namespace KrakenSDM.Spec

/-- `mapLanes_eq_lanesMap` backwards, for any lane width narrower than the vector. -/
theorem lanesMap_eq_mapLanes (laneW : LaneWidth) {aw : AvxWidth} (f : BitVec laneW.bits → BitVec laneW.bits)
    (x : BitVec aw.bits) (h : laneW.bits < aw.bits) :
    BitVec.lanesMap laneW.bits f x = BitVec.mapLanes (simdW := aw) laneW f x h :=
  (mapLanes_eq_lanesMap laneW f x h).symm

/-- Kraken's `ofBitVec128x2` is `ofLanes` over the two halves, lowest first. -/
theorem ofBitVec128x2_eq (l : Lanes .W128 .W256) :
    BitVec.ofBitVec128x2 l = BitVec.ofLaneFn 256 128 fun i => if i == 0 then l.1 else l.2 := by
  obtain ⟨x0, x1⟩ := l
  unfold BitVec.ofBitVec128x2
  apply Lanes.toBitVec_eq_ofLanes
  intro i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

end KrakenSDM.Spec

namespace KrakenSDM.Spec

/-- `mapLanes_eq_lanesMap` backwards at qword lanes, for any vector width. -/
theorem lanesMap_eq_mapLanes64 {aw : AvxWidth} (f : BitVec 64 → BitVec 64) (x : BitVec aw.bits) :
    BitVec.lanesMap 64 f x = BitVec.mapLanes (simdW := aw) .W64 f x (by cases aw <;> decide) :=
  (mapLanes_eq_lanesMap .W64 f x _).symm

end KrakenSDM.Spec

namespace KrakenSDM.Spec

/-- `packedBinOp_add_toLaneWidth` backwards: the proofs' lane-wise sum as the term Kraken's `vpadd n`
computes. -/
theorem lanesBinOp_add_eq (n : Width) {aw : AvxWidth} (a b : BitVec aw.bits) :
    BitVec.lanesBinOp n.bits (· + ·) a b =
      BitVec.packedBinOp n.toLaneWidth (· + ·) a b (Width.toLaneWidth_bits_lt n aw) :=
  (packedBinOp_add_toLaneWidth n a b _).symm

end KrakenSDM.Spec

/-! ## Kraken's lane operations at any width

kraken#393 states Kraken's lane operations over `AvxWidth` and `LaneWidth`, built with `ofLanes`.
The proofs reason about them at any width `w : Nat` (the spec's loops run over `k * 128` bits), so
these are the same operations as they were before kraken#393, written with `ofLaneFn`, and each
`…_eq_…N` lemma proves Kraken's equal to its copy. -/

/-- `BitVec.shuffleBytes` at any width. -/
def BitVec.shuffleBytesN {w : Nat} (a m : BitVec w) : BitVec w :=
  BitVec.ofLaneFn w 8 fun i =>
    let index := m.lane 8 i
    if index.msb then 0#8 else a.lane 8 (16 * (i / 16) + index.toNat % 16)

/-- `BitVec.shuffleDwords` at any width. -/
def BitVec.shuffleDwordsN {w : Nat} (a : BitVec w) (imm : BitVec 8) : BitVec w :=
  BitVec.ofLaneFn w 32 fun i => a.lane 32 (4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4)

/-- `BitVec.shuffleDwordPairs` at any width. -/
def BitVec.shuffleDwordPairsN {w : Nat} (a b : BitVec w) (imm : BitVec 8) : BitVec w :=
  BitVec.ofLaneFn w 128 fun block =>
    let a := a.lane 128 block
    let b := b.lane 128 block
    .ofBitVec32x4 (a.selectDword (imm.extractLsb' 0 2), a.selectDword (imm.extractLsb' 2 2),
                 b.selectDword (imm.extractLsb' 4 2), b.selectDword (imm.extractLsb' 6 2))

/-- `BitVec.permute2` at any width, with lanes of `c` bits. -/
def BitVec.permute2N {w : Nat} (c : Nat) (idx a b : BitVec w) : BitVec w :=
  let laneCount := w / c
  let laneMask := laneCount - 1
  let tableBit := laneCount
  BitVec.ofLaneFn w c fun j =>
    let index := (idx.lane c j).toNat
    let table := if index &&& tableBit == 0 then a else b
    table.lane c (index &&& laneMask)

/-- `BitVec.unpack` at any width, with lanes of `c` bits. -/
def BitVec.unpackN {w : Nat} (c : Nat) (high : Bool) (a b : BitVec w) : BitVec w :=
  let half := 64 / c
  BitVec.ofLaneFn w c fun i =>
    let source := if i % 2 == 0 then a else b
    source.lane c (2 * half * (i / (2 * half)) + (if high then half else 0) + i % (2 * half) / 2)

namespace KrakenSDM.Spec

theorem Width.toLaneWidth_bits' (n : Width) : n.toLaneWidth.bits = n.bits := by cases n <;> rfl

theorem shuffleBytes_eq_N {w : AvxWidth} (a m : BitVec w.bits) :
    a.shuffleBytes m = a.shuffleBytesN m :=
  ofLanes_eq_ofLaneFn _ _ _ _ _ fun ⟨_, _⟩ => rfl

theorem shuffleDwords_eq_N {w : AvxWidth} (a : BitVec w.bits) (imm : BitVec 8) :
    a.shuffleDwords imm = a.shuffleDwordsN imm :=
  ofLanes_eq_ofLaneFn _ _ _ _ _ fun ⟨_, _⟩ => rfl

theorem shuffleDwordPairs_eq_N {w : AvxWidth} (a b : BitVec w.bits) (imm : BitVec 8) :
    a.shuffleDwordPairs b imm = a.shuffleDwordPairsN b imm :=
  ofLanes_eq_ofLaneFn _ _ _ _ _ fun _ => rfl

theorem permute2_eq_N {w : AvxWidth} (laneW : LaneWidth) (idx a b : BitVec w.bits) (h : laneW.bits ≤ w.bits) :
    BitVec.permute2 laneW idx a b h = BitVec.permute2N laneW.bits idx a b :=
  ofLanes_eq_ofLaneFn _ _ _ h _ fun _ => rfl

theorem unpack_eq_N {w : AvxWidth} (laneW : LaneWidth) (high : Bool) (a b : BitVec w.bits)
    (h : laneW.bits ≤ w.bits) :
    BitVec.unpack laneW high a b h = BitVec.unpackN laneW.bits high a b :=
  ofLanes_eq_ofLaneFn _ _ _ h _ fun ⟨_, _⟩ => rfl

end KrakenSDM.Spec

namespace KrakenSDM.Spec

/-- `packedBinOp_eq_lanesBinOp` backwards on 128 bits, for a lane width given explicitly (so that
`rw` and `simp` match `lanesBinOp 8`, `lanesBinOp 16`, ... against `laneW.bits`). -/
theorem lanesBinOp_eq_packedBinOp128 (laneW : LaneWidth) (h : laneW.bits < 128 := by decide)
    (op : BitVec laneW.bits → BitVec laneW.bits → BitVec laneW.bits) (x y : BitVec 128) :
    BitVec.lanesBinOp laneW.bits op x y = BitVec.packedBinOp (simdW := .W128) laneW op x y h :=
  (packedBinOp_eq_lanesBinOp laneW op x y h).symm

end KrakenSDM.Spec
