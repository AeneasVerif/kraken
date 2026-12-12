module

public import Std.Data.ExtHashMap

/-!
# Standalone Byte-Level Partial Memory for Memory-Extended WordLoop (`WordLoopMemBase`)

Self-contained 64-bit partial byte memory (`Mem w := Std.ExtHashMap (BitVec w) UInt8`),
little-endian integer/byte encoding (`ofBytes`/`toBytes`), separating conjunction (`⋆`),
contiguous placement (`atBytes`), and domain-bound disjointness (`DomBelow`) — scoped inside
`namespace WordLoopMem` so downstream packages can import both `WordLoopMem` and `LeanQbe`/`Kraken`
with zero name collisions while sharing the exact same `Std.ExtHashMap (BitVec 64) UInt8` type.
-/

set_option autoImplicit false

@[expose] public section

namespace WordLoopMem

open Std Std.ExtHashMap

/-! ## 1. Little-Endian Byte Serialization -/

abbrev intTake (v : Int) (w : Nat) : Int := v % (2 : Int) ^ w

def ofBytes (bs : List UInt8) : Int :=
  bs.foldr (fun b acc => acc * 256 + b.toNat) 0

def toBytes (n : Nat) (v : Int) : List UInt8 :=
  match n with
  | 0 => []
  | n' + 1 => ((intTake v 8).toNat.toUInt8) :: toBytes n' (v / 256)

theorem ofBytes_cons (b : UInt8) (bs : List UInt8) :
    ofBytes (b :: bs) = ofBytes bs * 256 + b.toNat := rfl

theorem toBytes_length (n : Nat) (v : Int) : (toBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [toBytes, ih]

private theorem emod_mul_add_div (v M d : Int) (hM : M > 0) (hd : d > 0) :
    ((v / d) % M) * d + v % d = v % (M * d) := by
  have h_vd : v / d = M * ((v / d) / M) + (v / d) % M := (Int.mul_ediv_add_emod (v / d) M).symm
  have h_v : v = d * (v / d) + v % d := (Int.mul_ediv_add_emod v d).symm
  have h_re : d * (M * ((v / d) / M) + (v / d) % M) + v % d =
      ((v / d) % M) * d + v % d + (M * d) * ((v / d) / M) := by
    rw [Int.mul_add]; ac_rfl
  rw [h_vd, h_re] at h_v
  conv => rhs; rw [h_v, Int.add_mul_emod_self_left]
  have h_nn : 0 ≤ ((v / d) % M) * d + v % d :=
    Int.add_nonneg (Int.mul_nonneg (Int.emod_nonneg _ (by omega)) (by omega))
      (Int.emod_nonneg _ (by omega))
  have h_lt : ((v / d) % M) * d + v % d < M * d := by
    have h := Int.mul_le_mul_of_nonneg_right
      (show (v / d) % M ≤ M - 1 by have := Int.emod_lt_of_pos (v / d) hM; omega)
      (show 0 ≤ d by omega)
    have := Int.emod_lt_of_pos v hd
    rw [Int.sub_mul, Int.one_mul] at h
    omega
  exact (Int.emod_eq_of_lt h_nn h_lt).symm

theorem ofBytes_toBytes (n : Nat) (v : Int) : ofBytes (toBytes n v) = intTake v (8 * n) := by
  induction n generalizing v with
  | zero => simp [toBytes, ofBytes, intTake]
  | succ n ih =>
    simp only [toBytes, ofBytes_cons, ih, intTake]
    have h1 : 0 ≤ v % 256 := Int.emod_nonneg v (by decide)
    have h2 : v % 256 < 256 := Int.emod_lt_of_pos v (by decide)
    have h_mod : ((v % (2 : Int) ^ 8).toNat.toUInt8.toNat : Int) = v % 256 := by
      change (((v % 256).toNat % 256 : Nat) : Int) = v % 256
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h_mod, show (2 : Int) ^ (8 * (n + 1)) = (2 : Int) ^ (8 * n) * 256 by
      rw [show 8 * (n + 1) = 8 * n + 8 by omega, Int.pow_add]; rfl]
    exact emod_mul_add_div v ((2 : Int) ^ (8 * n)) 256 (Int.pow_pos (by decide)) (by decide)

theorem ofInt_ofBytes_toBytes (w n : Nat) (h_wn : w = 8 * n) (val : BitVec w) :
    BitVec.ofInt w (ofBytes (toBytes n val.toInt)) = val := by
  rw [ofBytes_toBytes, ← h_wn, intTake]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, show (2 : Int) ^ w = ((2 ^ w : Nat) : Int) by simp,
    Int.emod_emod, ← BitVec.toNat_ofInt, BitVec.ofInt_toInt]

theorem ofBytes_singleton (b : UInt8) : ofBytes [b] = b.toNat := by simp [ofBytes]

theorem toBytes_one_trunc (v : BitVec 64) :
    toBytes 1 (v.setWidth 8).toInt = toBytes 1 v.toInt := by
  simp only [toBytes, intTake]
  congr 2
  have h1 : (v.setWidth 8).toInt % 256 = (v.toNat % 256 : Int) := by
    have hv := (v.setWidth 8).toInt_eq_toNat_bmod
    rw [BitVec.toNat_setWidth] at hv
    have hlt : v.toNat % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
    rw [hv, Int.bmod_def]; split <;> omega
  have h2 : v.toInt % 256 = (v.toNat % 256 : Int) := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    have hlt : v.toNat < 2 ^ 64 := v.isLt
    split <;> omega
  exact congrArg Int.toNat (h1.trans h2.symm)

/-! ## 2. Partial Byte Memory and Separation Logic -/

abbrev Mem (w : Nat) := Std.ExtHashMap (BitVec w) UInt8

def sep {w : Nat} (p q : Mem w → Prop) (m : Mem w) : Prop :=
  ∃ a b, a.union b = m ∧ a.inter b = ∅ ∧ p a ∧ q b

scoped infixl:60 " ⋆ " => WordLoopMem.sep

def atBytes {w : Nat} (bs : List UInt8) (a : BitVec w) : Mem w :=
  Std.ExtHashMap.ofList (bs.mapIdx fun i b => (a + BitVec.ofNat w i, b))

def loadBytes {w : Nat} (m : Mem w) (a : BitVec w) (n : Nat) : Option (List UInt8) :=
  ((List.range n).map fun i => m.get? (a + BitVec.ofNat w i)).mapM id

def loadInt {w : Nat} (m : Mem w) (a : BitVec w) (n : Nat) : Option Int :=
  (loadBytes m a n).map ofBytes

def storeBytes {w : Nat} (m : Mem w) (a : BitVec w) (bs : List UInt8) : Mem w :=
  m.union (atBytes bs a)

def storeInt {w : Nat} (m : Mem w) (a : BitVec w) (n : Nat) (v : Int) : Mem w :=
  storeBytes m a (toBytes n v)

/-! ## 3. Core Memory Lemmas -/

theorem mem_union_assoc {w : Nat} (a b c : Mem w) :
    (a.union b).union c = a.union (b.union c) := by
  apply ExtHashMap.ext_getElem?; intro k
  simpa only [union_eq, getElem?_union] using (Option.or_assoc).symm

theorem mem_union_empty_left {w : Nat} (m : Mem w) : (∅ : Mem w).union m = m := by
  apply ExtHashMap.ext_getElem?; intro k
  simp [union_eq, getElem?_union]

theorem mem_union_comm_of_disjoint {w : Nat} {a b : Mem w} (hd : a.inter b = ∅) :
    a.union b = b.union a := by
  apply ExtHashMap.ext_getElem?; intro k
  simp only [union_eq, getElem?_union]
  have hdk := eq_empty_iff_forall_not_mem.mp hd k
  simp only [inter_eq, mem_inter_iff] at hdk
  cases h1 : a[k]? <;> cases h2 : b[k]? <;> simp
  exact absurd ⟨mem_iff_isSome_getElem?.mpr (by simp [h1]),
    mem_iff_isSome_getElem?.mpr (by simp [h2])⟩ hdk

theorem mem_atBytes_iff {w : Nat} (bs : List UInt8) (a k : BitVec w) :
    k ∈ atBytes bs a ↔ ∃ i < bs.length, k = a + BitVec.ofNat w i := by
  simp only [atBytes, mem_ofList, List.elem_iff, List.mem_map, List.mem_mapIdx,
    Prod.mk.injEq, exists_and_right, exists_eq_right, Prod.exists]
  constructor
  · rintro ⟨_, i, hi, heq, _⟩; exact ⟨i, hi, heq.symm⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨bs[i], i, hi, rfl, rfl⟩

theorem get?_atBytes {w : Nat} (bs : List UInt8) (a p : BitVec w) (hw : bs.length ≤ 2 ^ w) :
    (atBytes bs a)[p]? = bs[(p - a).toNat]? := by
  by_cases h : (p - a).toNat < bs.length
  · rw [List.getElem?_eq_getElem h, atBytes]
    have h_self : BitVec.ofNat w (p - a).toNat = p - a :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
    have hp : p = a + BitVec.ofNat w (p - a).toNat := by
      rw [h_self, BitVec.add_comm, BitVec.sub_add_cancel]
    conv => lhs; rw [hp]
    have h_mem : ⟨a + BitVec.ofNat w (p - a).toNat, bs[(p - a).toNat]⟩ ∈
        bs.mapIdx fun i b => (a + BitVec.ofNat w i, b) := by
      rw [List.mem_mapIdx]; exact ⟨_, h, rfl⟩
    apply getElem?_ofList_of_mem (k_beq := by simp) _ h_mem
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_mapIdx] at hi hj
    have hi_w : i < 2 ^ w := Nat.lt_of_lt_of_le hi hw
    have hj_w : j < 2 ^ w := Nat.lt_of_lt_of_le hj hw
    simp only [List.getElem_mapIdx, beq_eq_false_iff_ne, Ne]
    intro h_eq
    have h_cancel := congrArg (fun x => (x - a).toNat) h_eq
    simp only [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi_w, Nat.mod_eq_of_lt hj_w] at h_cancel
    omega
  · have hnot : p ∉ atBytes bs a := by
      rw [mem_atBytes_iff]
      rintro ⟨j, hj, rfl⟩
      have hj_w : j < 2 ^ w := Nat.lt_of_lt_of_le hj hw
      apply h
      simp only [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hj_w]
      exact hj
    rw [ExtHashMap.getElem?_eq_none hnot, List.getElem?_eq_none (by omega)]

theorem get?_atBytes_idx {w : Nat} (bs : List UInt8) (a : BitVec w) (i : Nat)
    (hi : i < 2 ^ w) (hw : bs.length ≤ 2 ^ w) :
    (atBytes bs a).get? (a + BitVec.ofNat w i) = bs[i]? := by
  simpa [get?_eq_getElem?, BitVec.add_comm a, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] using get?_atBytes bs a (a + BitVec.ofNat w i) hw

theorem mapM_id_map_some {α : Type} (xs : List α) : (xs.map some).mapM id = some xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.mapM_cons, ih]

theorem loadBytes_of_get? {w : Nat} {m : Mem w} {a : BitVec w} {bs : List UInt8}
    (h : ∀ i (hi : i < bs.length), m.get? (a + BitVec.ofNat w i) = some bs[i]) :
    loadBytes m a bs.length = some bs := by
  unfold loadBytes
  have hmap : (List.range bs.length).map (fun i => m.get? (a + BitVec.ofNat w i)) =
      bs.map some := by
    apply List.ext_getElem (by simp)
    intro i hi1 _
    have hi : i < bs.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    exact h i hi
  rw [hmap, mapM_id_map_some]

theorem loadBytes_atBytes {w : Nat} (bs : List UInt8) (a : BitVec w) (hw : bs.length ≤ 2 ^ w) :
    loadBytes (atBytes bs a) a bs.length = some bs :=
  loadBytes_of_get? fun i hi => by
    rw [get?_atBytes_idx bs a i (Nat.lt_of_lt_of_le hi hw) hw, List.getElem?_eq_getElem hi]

private theorem mapM_id_some_eq {α : Type} : ∀ {l : List (Option α)} {rs : List α},
    l.mapM id = some rs → l = rs.map some
  | [], _, h => by cases h; rfl
  | none :: _, _, h => by simp [List.mapM_cons] at h
  | some x :: xs, _, h => by
      simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      cases hxs : xs.mapM id with
      | none => rw [hxs] at h; cases h
      | some tl => rw [hxs] at h; cases h; simp [mapM_id_some_eq hxs]

theorem loadBytes_iff_get? {w : Nat} {m : Mem w} {a : BitVec w} {n : Nat} {bs : List UInt8} :
    loadBytes m a n = some bs ↔
      bs.length = n ∧ ∀ i (hi : i < bs.length), m.get? (a + BitVec.ofNat w i) = some bs[i] := by
  constructor
  · intro h
    have hm := mapM_id_some_eq h
    have hlen : bs.length = n := by
      have := congrArg List.length hm; simp at this; exact this.symm
    refine ⟨hlen, fun i hi => ?_⟩
    have := congrArg (fun l => l[i]?) hm
    simp only [List.getElem?_map, List.getElem?_range (hlen ▸ hi), Option.map_some,
      List.getElem?_eq_getElem hi] at this
    exact Option.some.inj this
  · rintro ⟨rfl, hget⟩
    exact loadBytes_of_get? hget

theorem loadBytes_length {w : Nat} {m : Mem w} {a : BitVec w} {n : Nat} {bs : List UInt8}
    (h : loadBytes m a n = some bs) : bs.length = n :=
  (loadBytes_iff_get?.mp h).1

theorem loadBytes_union_right {w : Nat} (m₁ m₂ : Mem w) (a : BitVec w) (n : Nat) {bs : List UInt8}
    (h : loadBytes m₂ a n = some bs) : loadBytes (m₁.union m₂) a n = some bs := by
  obtain ⟨rfl, hget⟩ := loadBytes_iff_get?.mp h
  refine loadBytes_of_get? fun i hi => ?_
  rw [get?_eq_getElem?, union_eq, getElem?_union, ← get?_eq_getElem?, hget i hi]; rfl

theorem loadBytes_union_left {w : Nat} (m₁ m₂ : Mem w) (hdisj : m₁.inter m₂ = ∅)
    (a : BitVec w) (n : Nat) {bs : List UInt8}
    (h : loadBytes m₁ a n = some bs) : loadBytes (m₁.union m₂) a n = some bs := by
  rw [mem_union_comm_of_disjoint hdisj]
  exact loadBytes_union_right m₂ m₁ a n h

theorem atBytes_append {w : Nat} (bs₁ bs₂ : List UInt8) (a : BitVec w)
    (hfit : bs₁.length + bs₂.length ≤ 2 ^ w) :
    atBytes (bs₁ ++ bs₂) a =
      (atBytes bs₁ a).union (atBytes bs₂ (a + BitVec.ofNat w bs₁.length)) := by
  have hdisj : (atBytes bs₁ a).inter (atBytes bs₂ (a + BitVec.ofNat w bs₁.length)) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    obtain ⟨i, hi, rfl⟩ := (mem_atBytes_iff bs₁ a k).mp hk.1
    obtain ⟨j, hj, heq⟩ := (mem_atBytes_iff bs₂ _ _).mp hk.2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
    have hc := congrArg (fun x => (x - a).toNat) heq
    simp only [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ w),
      Nat.mod_eq_of_lt (by omega : bs₁.length + j < 2 ^ w)] at hc
    omega
  apply ExtHashMap.ext_getElem?; intro k
  rw [get?_atBytes (bs₁ ++ bs₂) a k (by rw [List.length_append]; exact hfit),
    union_eq, getElem?_union,
    get?_atBytes bs₁ a k (by omega),
    get?_atBytes bs₂ (a + BitVec.ofNat w bs₁.length) k (by omega),
    List.getElem?_append]
  split
  · next hlt =>
    have hnot2 : k ∉ atBytes bs₂ (a + BitVec.ofNat w bs₁.length) := fun h2 =>
      eq_empty_iff_forall_not_mem.mp hdisj k (by
        rw [inter_eq, mem_inter_iff, mem_atBytes_iff]
        have hs : BitVec.ofNat w (k - a).toNat = k - a :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        exact ⟨⟨(k - a).toNat, hlt, by rw [hs, BitVec.add_comm, BitVec.sub_add_cancel]⟩, h2⟩)
    rw [(get?_atBytes bs₂ _ k (by omega)).symm.trans (ExtHashMap.getElem?_eq_none hnot2),
      Option.none_or]
  · next hge =>
    have hle : BitVec.ofNat w bs₁.length ≤ k - a := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hidx : (k - (a + BitVec.ofNat w bs₁.length)).toNat = (k - a).toNat - bs₁.length := by
      rw [← BitVec.sub_sub, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hnone1 : bs₁[(k - a).toNat]? = none := List.getElem?_eq_none (by omega)
    rw [hnone1, Option.or_none, hidx]

/-! ## 4. Contiguous Base-0 Allocation Invariant (`DomBelow`) -/

/-- Every mapped address in `m` has `toNat < bound`. -/
def DomBelow (bound : Nat) (m : Mem 64) : Prop :=
  ∀ p : BitVec 64, p ∈ m → p.toNat < bound

theorem domBelow_empty : DomBelow 0 (∅ : Mem 64) :=
  fun _ h => absurd h not_mem_empty

/-- Adjoining `bs` at `a = BitVec.ofNat 64 used` above a `DomBelow used mem` memory is
non-wrapping, disjoint from `mem`, and extends the domain bound to `used + bs.length`. -/
theorem domBelow_adjoin {used : Nat} {mem : Mem 64} (hdom : DomBelow used mem)
    (bs : List UInt8) (hfit : used + bs.length < 2 ^ 64) :
    let a := BitVec.ofNat 64 used
    a.toNat + bs.length < 2 ^ 64 ∧
    mem.inter (atBytes bs a) = ∅ ∧
    DomBelow (used + bs.length) (mem.union (atBytes bs a)) := by
  intro a
  have ha : a.toNat = used := by
    dsimp only [a]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hki : ∀ {i}, i < bs.length → (a + BitVec.ofNat 64 i).toNat = used + i := fun hi => by
    rw [BitVec.toNat_add, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, ?_, ?_⟩
  · rw [eq_empty_iff_forall_not_mem]; intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have hlt := hdom k hk.1
    obtain ⟨i, hi, rfl⟩ := (mem_atBytes_iff bs a k).mp hk.2
    have := hki hi; omega
  · intro k hk
    rw [union_eq, mem_union_iff] at hk
    rcases hk with h1 | h2
    · exact Nat.lt_of_lt_of_le (hdom k h1) (Nat.le_add_right used bs.length)
    · obtain ⟨i, hi, rfl⟩ := (mem_atBytes_iff bs a k).mp h2
      have := hki hi; omega

/-- `ByteArray` specialization of `domBelow_adjoin`. -/
theorem domBelow_adjoin_ba {used : Nat} {mem : Mem 64} (hdom : DomBelow used mem)
    (bs : ByteArray) (hfit : used + bs.size < 2 ^ 64) :
    let a := BitVec.ofNat 64 used
    a.toNat + bs.size < 2 ^ 64 ∧
    mem.inter (atBytes bs.data.toList a) = ∅ ∧
    DomBelow (used + bs.size) (mem.union (atBytes bs.data.toList a)) := by
  have hl : bs.data.toList.length = bs.size := Array.length_toList
  simpa only [hl] using domBelow_adjoin hdom bs.data.toList (by omega)

/-- Adjoin three `ByteArray`s contiguously above a `DomBelow used mem` memory. -/
theorem domBelow_adjoin3_ba {used : Nat} {mem : Mem 64} (hdom : DomBelow used mem)
    (bs₁ bs₂ bs₃ : ByteArray) (hfit : used + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64) :
    let a₁ := BitVec.ofNat 64 used
    let a₂ := BitVec.ofNat 64 (used + bs₁.size)
    let a₃ := BitVec.ofNat 64 (used + bs₁.size + bs₂.size)
    let m₁ := mem.union (atBytes bs₁.data.toList a₁)
    let m₂ := m₁.union (atBytes bs₂.data.toList a₂)
    (a₁.toNat + bs₁.size < 2 ^ 64 ∧ mem.inter (atBytes bs₁.data.toList a₁) = ∅) ∧
    (a₂.toNat + bs₂.size < 2 ^ 64 ∧ m₁.inter (atBytes bs₂.data.toList a₂) = ∅) ∧
    (a₃.toNat + bs₃.size < 2 ^ 64 ∧ m₂.inter (atBytes bs₃.data.toList a₃) = ∅) := by
  obtain ⟨hw1, hd1, hdom1⟩ := domBelow_adjoin_ba hdom bs₁ (by omega)
  obtain ⟨hw2, hd2, hdom2⟩ := domBelow_adjoin_ba hdom1 bs₂ (by omega)
  obtain ⟨hw3, hd3, _⟩ := domBelow_adjoin_ba hdom2 bs₃ (by omega)
  exact ⟨⟨hw1, hd1⟩, ⟨hw2, hd2⟩, ⟨hw3, hd3⟩⟩

/-! ## 5. Axiom Audit (`<= std3`, `0` sorry, `0` custom axioms) -/

/-- info:
'WordLoopMem.ofBytes_toBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.ofBytes_toBytes

/-- info:
'WordLoopMem.ofInt_ofBytes_toBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.ofInt_ofBytes_toBytes

/-- info:
'WordLoopMem.domBelow_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.domBelow_adjoin

/-- info:
'WordLoopMem.atBytes_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.atBytes_append

end WordLoopMem
