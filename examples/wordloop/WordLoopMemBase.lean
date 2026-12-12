module

public import Std.Data.ExtHashMap

/-!
# Standalone Byte-Level Partial Memory for Memory-Extended WordLoop (`WordLoopMemBase`)

Self-contained 64-bit partial byte memory (`Mem w := Std.ExtHashMap (BitVec w) UInt8`),
little-endian integer/byte encoding (`ofBytes`/`toBytes`), separating conjunction (`⋆`),
contiguous placement (`atBytes`), and domain-bound disjointness (`DomBelow`) — all scoped inside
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
    have h_mod : (v % (2 : Int) ^ 8).toNat.toUInt8.toNat = (v % 256).toNat := by
      have h1 : 0 ≤ v % 256 := Int.emod_nonneg v (by decide)
      have h2 : v % 256 < 256 := Int.emod_lt_of_pos v (by decide)
      change ((v % 256).toNat % 256) = (v % 256).toNat
      exact Nat.mod_eq_of_lt (by omega)
    rw [h_mod]
    have h_nn : ((v % 256).toNat : Int) = v % 256 := by
      have h1 : 0 ≤ v % 256 := Int.emod_nonneg v (by decide)
      omega
    rw [h_nn]
    have h_pow : (2 : Int) ^ (8 * (n + 1)) = (2 : Int) ^ (8 * n) * 256 := by
      rw [show 8 * (n + 1) = 8 * n + 8 by omega, Int.pow_add]; rfl
    rw [h_pow]
    exact emod_mul_add_div v ((2 : Int) ^ (8 * n)) 256 (Int.pow_pos (by decide)) (by decide)

theorem ofInt_ofBytes_toBytes (w n : Nat) (h_wn : w = 8 * n) (val : BitVec w) :
    BitVec.ofInt w (ofBytes (toBytes n val.toInt)) = val := by
  rw [ofBytes_toBytes, show 8 * n = w from h_wn.symm, intTake]
  have h_emod : BitVec.ofInt w (val.toInt % (2 : Int) ^ w) = BitVec.ofInt w val.toInt := by
    simp [BitVec.ofInt]
  rw [h_emod, BitVec.ofInt_toInt]

theorem ofBytes_singleton (b : UInt8) : ofBytes [b] = b.toNat := by
  simp [ofBytes]

theorem toBytes_one (v : Int) : toBytes 1 v = [(v % 256).toNat.toUInt8] := rfl

theorem toBytes_one_trunc (v : BitVec 64) :
    toBytes 1 (v.setWidth 8).toInt = toBytes 1 v.toInt := by
  simp only [toBytes_one]
  congr 1
  have h1 : (v.setWidth 8).toInt % 256 = (v.toNat % 256 : Int) := by
    have hv := (v.setWidth 8).toInt_eq_toNat_bmod
    rw [BitVec.toNat_setWidth] at hv
    have hlt : v.toNat % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
    rw [hv, Int.bmod_def]
    split <;> omega
  have h2 : v.toInt % 256 = (v.toNat % 256 : Int) := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    have hlt : v.toNat < 2 ^ 64 := v.isLt
    split <;> omega
  rw [h1, h2]

/-! ## 2. Partial Byte Memory and Separation Logic -/

abbrev Mem (w : Nat) := Std.ExtHashMap (BitVec w) UInt8

def sep {w : Nat} (p q : Mem w → Prop) (m : Mem w) : Prop :=
  ∃ a b, a.union b = m ∧ a.inter b = ∅ ∧ p a ∧ q b

def emp {w : Nat} : Mem w → Prop := fun m => m = ∅

scoped infixl:60 " ⋆ " => WordLoopMem.sep
scoped notation:70 m " =⋆ " P => P m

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

/-! ## 3. Memory & Separation Lemmas -/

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
  · rw [ExtHashMap.getElem?_eq_none, List.getElem?_eq_none (by omega)]
    rw [mem_atBytes_iff]
    rintro ⟨j, hj, rfl⟩
    apply h
    have hj_w : j < 2 ^ w := Nat.lt_of_lt_of_le hj hw
    simp only [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hj_w]
    exact hj

theorem get?_atBytes_idx {w : Nat} (bs : List UInt8) (a : BitVec w) (i : Nat)
    (hi : i < 2 ^ w) (hw : bs.length ≤ 2 ^ w) :
    (atBytes bs a).get? (a + BitVec.ofNat w i) = bs[i]? := by
  simpa [get?_eq_getElem?, BitVec.add_comm a, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] using get?_atBytes bs a (a + BitVec.ofNat w i) hw

theorem mapM_id_map_some {α : Type} (xs : List α) :
    (xs.map some).mapM id = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih]

theorem list_map_range_getElem {α : Type} (xs : List α) :
    (List.range xs.length).map (fun i => xs[i]?) = xs.map some := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < xs.length := by simpa using hi1
    simp [List.getElem?_eq_getElem hi]

theorem loadBytes_atBytes {w : Nat} (bs : List UInt8) (a : BitVec w) (hw : bs.length ≤ 2 ^ w) :
    loadBytes (atBytes bs a) a bs.length = some bs := by
  unfold loadBytes
  have hmap : (List.range bs.length).map (fun i => (atBytes bs a).get? (a + BitVec.ofNat w i)) =
      (List.range bs.length).map (fun i => bs[i]?) := by
    apply List.map_congr_left
    intro i hi
    have hlt : i < bs.length := List.mem_range.mp hi
    exact get?_atBytes_idx bs a i (Nat.lt_of_lt_of_le hlt hw) hw
  rw [hmap, list_map_range_getElem, mapM_id_map_some]

theorem loadBytes_length {w : Nat} {m : Mem w} {a : BitVec w} {n : Nat} {bs : List UInt8}
    (h : loadBytes m a n = some bs) : bs.length = n := by
  unfold loadBytes at h
  have haux : ∀ (l : List (Option UInt8)) (rs : List UInt8),
      l.mapM id = some rs → rs.length = l.length := by
    intro l
    induction l with
    | nil => intro rs hr; cases hr; rfl
    | cons x xs ih =>
      intro rs hr
      cases x with
      | none => simp [List.mapM_cons] at hr
      | some b =>
        simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some] at hr
        cases hxs : xs.mapM id with
        | none => rw [hxs] at hr; cases hr
        | some rest =>
          rw [hxs] at hr
          cases hr
          simp [ih rest hxs]
  simpa using haux _ bs h

theorem loadBytes_union_right {w : Nat} (m₁ m₂ : Mem w) (a : BitVec w) (n : Nat) {bs : List UInt8}
    (h : loadBytes m₂ a n = some bs) : loadBytes (m₁.union m₂) a n = some bs := by
  unfold loadBytes at h ⊢
  have haux : ∀ (ks : List (BitVec w)) (rs : List UInt8),
      (ks.map fun k => m₂.get? k).mapM id = some rs →
      (ks.map fun k => (m₁.union m₂).get? k).mapM id = some rs := by
    intro ks
    induction ks with
    | nil => intro rs hr; exact hr
    | cons k ks ih =>
      intro rs hr
      simp only [List.map_cons, List.mapM_cons, id_eq, Option.pure_def,
        Option.bind_eq_bind] at hr ⊢
      cases hk : m₂.get? k with
      | none => rw [hk] at hr; cases hr
      | some b =>
        rw [hk] at hr
        have hku : (m₁.union m₂).get? k = some b := by
          rw [get?_eq_getElem?, union_eq, getElem?_union, ← get?_eq_getElem?, hk]
          rfl
        rw [hku]
        exact hr |> fun h' => by
          cases hrest : (ks.map fun k => m₂.get? k).mapM id with
          | none => rw [hrest] at h'; cases h'
          | some tl =>
            rw [hrest] at h'
            rw [ih tl hrest]
            exact h'
  have h1 : (List.range n).map (fun i => m₂.get? (a + BitVec.ofNat w i)) =
      ((List.range n).map (fun i => a + BitVec.ofNat w i)).map (fun k => m₂.get? k) := by
    rw [List.map_map]; rfl
  have h2 : (List.range n).map (fun i => (m₁.union m₂).get? (a + BitVec.ofNat w i)) =
      ((List.range n).map (fun i => a + BitVec.ofNat w i)).map
        (fun k => (m₁.union m₂).get? k) := by
    rw [List.map_map]; rfl
  rw [h1] at h
  rw [h2]
  exact haux _ bs h

theorem loadBytes_union_left {w : Nat} (m₁ m₂ : Mem w) (hdisj : m₁.inter m₂ = ∅)
    (a : BitVec w) (n : Nat) {bs : List UInt8}
    (h : loadBytes m₁ a n = some bs) : loadBytes (m₁.union m₂) a n = some bs := by
  have hcomm : m₁.union m₂ = m₂.union m₁ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [union_eq, getElem?_union]
    have hd := eq_empty_iff_forall_not_mem.mp hdisj k
    simp only [inter_eq, mem_inter_iff] at hd
    cases h1 : m₁[k]? <;> cases h2 : m₂[k]? <;> simp
    exact absurd ⟨mem_iff_isSome_getElem?.mpr (by simp [h1]),
      mem_iff_isSome_getElem?.mpr (by simp [h2])⟩ hd
  rw [hcomm]
  exact loadBytes_union_right m₂ m₁ a n h

theorem loadBytes_sep_left {w : Nat} {P R : Mem w → Prop} {m : Mem w}
    {a : BitVec w} {bs : List UInt8} (hw : bs.length ≤ 2 ^ w)
    (hP : ∀ m₁, P m₁ → m₁ = atBytes bs a)
    (hsep : (P ⋆ R) m) : loadBytes m a bs.length = some bs := by
  obtain ⟨m₁, m₂, rfl, hdisj, hm₁, _⟩ := hsep
  rw [hP m₁ hm₁] at hdisj ⊢
  exact loadBytes_union_left _ _ hdisj a bs.length (loadBytes_atBytes bs a hw)

theorem sep_comm {w : Nat} (p q : Mem w → Prop) : p ⋆ q = q ⋆ p := by
  have h : ∀ (p q : Mem w → Prop) m, (p ⋆ q) m → (q ⋆ p) m := by
    rintro p q m ⟨a, b, hu, hd, hp, hq⟩
    have hsym : b.inter a = ∅ := by
      simpa only [eq_empty_iff_forall_not_mem, inter_eq, mem_inter_iff, and_comm] using hd
    have hcomm : a.union b = b.union a := by
      apply ExtHashMap.ext_getElem?; intro k
      simp only [union_eq, getElem?_union]
      have hdk := eq_empty_iff_forall_not_mem.mp hd k
      simp only [inter_eq, mem_inter_iff] at hdk
      cases h1 : a[k]? <;> cases h2 : b[k]? <;> simp
      exact absurd ⟨mem_iff_isSome_getElem?.mpr (by simp [h1]),
        mem_iff_isSome_getElem?.mpr (by simp [h2])⟩ hdk
    exact ⟨b, a, hcomm.symm.trans hu, hsym, hq, hp⟩
  funext m
  exact propext ⟨h p q m, h q p m⟩

theorem sep_assoc {w : Nat} (p q r : Mem w → Prop) : (p ⋆ q) ⋆ r = p ⋆ (q ⋆ r) := by
  funext m
  apply propext
  have hunion_assoc : ∀ a b c : Mem w, (a.union b).union c = a.union (b.union c) := by
    intro a b c; apply ExtHashMap.ext_getElem?; intro k
    simpa only [union_eq, getElem?_union] using (Option.or_assoc).symm
  have hdisj_l : ∀ a b c : Mem w,
      (a.union b).inter c = ∅ ↔ a.inter c = ∅ ∧ b.inter c = ∅ := by
    intro a b c
    simp only [eq_empty_iff_forall_not_mem, inter_eq, mem_inter_iff, union_eq, mem_union_iff]
    constructor
    · intro h; exact ⟨fun k ⟨ha, hc⟩ => h k ⟨Or.inl ha, hc⟩, fun k ⟨hb, hc⟩ => h k ⟨Or.inr hb, hc⟩⟩
    · rintro ⟨h1, h2⟩ k ⟨ha | hb, hc⟩
      · exact h1 k ⟨ha, hc⟩
      · exact h2 k ⟨hb, hc⟩
  have hdisj_r : ∀ a b c : Mem w,
      a.inter (b.union c) = ∅ ↔ a.inter b = ∅ ∧ a.inter c = ∅ := by
    intro a b c
    simp only [eq_empty_iff_forall_not_mem, inter_eq, mem_inter_iff, union_eq, mem_union_iff]
    constructor
    · intro h; exact ⟨fun k ⟨ha, hb⟩ => h k ⟨ha, Or.inl hb⟩, fun k ⟨ha, hc⟩ => h k ⟨ha, Or.inr hc⟩⟩
    · rintro ⟨h1, h2⟩ k ⟨ha, hb | hc⟩
      · exact h1 k ⟨ha, hb⟩
      · exact h2 k ⟨ha, hc⟩
  constructor
  · rintro ⟨ab, c, hu, hd, ⟨a, b, rfl, hab, hp, hq⟩, hr⟩
    obtain ⟨hac, hbc⟩ := (hdisj_l a b c).mp hd
    exact ⟨a, b.union c, (hunion_assoc a b c).symm.trans hu,
      (hdisj_r a b c).mpr ⟨hab, hac⟩, hp, ⟨b, c, rfl, hbc, hq, hr⟩⟩
  · rintro ⟨a, bc, hu, hd, hp, ⟨b, c, rfl, hbc, hq, hr⟩⟩
    obtain ⟨hab, hac⟩ := (hdisj_r a b c).mp hd
    exact ⟨a.union b, c, (hunion_assoc a b c).trans hu,
      (hdisj_l a b c).mpr ⟨hac, hbc⟩, ⟨a, b, rfl, hab, hp, hq⟩, hr⟩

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
  have hwrap : a.toNat + bs.length < 2 ^ 64 := by omega
  have hdisj : mem.inter (atBytes bs a) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have hlt := hdom k hk.1
    obtain ⟨i, hi, rfl⟩ := (mem_atBytes_iff bs a k).mp hk.2
    have hki : (a + BitVec.ofNat 64 i).toNat = used + i := by
      rw [BitVec.toNat_add, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hdom' : DomBelow (used + bs.length) (mem.union (atBytes bs a)) := by
    intro k hk
    rw [union_eq, mem_union_iff] at hk
    rcases hk with h1 | h2
    · exact Nat.lt_of_lt_of_le (hdom k h1) (Nat.le_add_right used bs.length)
    · obtain ⟨i, hi, rfl⟩ := (mem_atBytes_iff bs a k).mp h2
      rw [BitVec.toNat_add, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
  exact ⟨hwrap, hdisj, hdom'⟩

theorem atBytes_append_base0 {bs₁ bs₂ : List UInt8} (hfit : bs₁.length + bs₂.length ≤ 2 ^ 64) :
    atBytes (bs₁ ++ bs₂) 0#64 =
      (atBytes bs₁ 0#64).union (atBytes bs₂ (BitVec.ofNat 64 bs₁.length)) := by
  have hdisj : (atBytes bs₁ 0#64).inter (atBytes bs₂ (BitVec.ofNat 64 bs₁.length)) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    obtain ⟨i, hi, rfl⟩ := (mem_atBytes_iff bs₁ 0#64 k).mp hk.1
    obtain ⟨j, hj, heq⟩ := (mem_atBytes_iff bs₂ _ _).mp hk.2
    have h1 : (0#64 + BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h2 : (BitVec.ofNat 64 bs₁.length + BitVec.ofNat 64 j).toNat = bs₁.length + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have := congrArg BitVec.toNat heq
    omega
  apply ExtHashMap.ext_getElem?; intro k
  rw [get?_atBytes (bs₁ ++ bs₂) 0#64 k (by rw [List.length_append]; exact hfit),
    union_eq, getElem?_union,
    get?_atBytes bs₁ 0#64 k (by omega),
    get?_atBytes bs₂ (BitVec.ofNat 64 bs₁.length) k (by omega),
    BitVec.sub_zero, List.getElem?_append]
  split
  · next hlt =>
    have hnot2 : k ∉ atBytes bs₂ (BitVec.ofNat 64 bs₁.length) := by
      intro h2
      have h1 : k ∈ atBytes bs₁ 0#64 := by
        rw [mem_atBytes_iff]
        refine ⟨k.toNat, hlt, ?_⟩
        rw [BitVec.zero_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact eq_empty_iff_forall_not_mem.mp hdisj k (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩)
    have hnone : bs₂[(k - BitVec.ofNat 64 bs₁.length).toNat]? = none :=
      (get?_atBytes bs₂ _ k (by omega)).symm.trans (ExtHashMap.getElem?_eq_none hnot2)
    rw [hnone, Option.none_or]
  · next hge =>
    have hnone1 : bs₁[k.toNat]? = none := List.getElem?_eq_none (by omega)
    have hidx : (k - BitVec.ofNat 64 bs₁.length).toNat = k.toNat - bs₁.length := by
      have hle : BitVec.ofNat 64 bs₁.length ≤ k := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hnone1, Option.or_none, hidx]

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
'WordLoopMem.atBytes_append_base0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.atBytes_append_base0

end WordLoopMem
