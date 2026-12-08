module

public import LeanQbe.T.Native.CtTrace
public import LeanQbe.T.Native.Machine
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Constant-Time Memory, Stack-Slot & Arena Helpers (`LeanQbe.T.Native.CtMem`)

Shared ISA-independent (`0` `Kraken.X64`/`Kraken.AArch64` imports, `<= std3`) memory domain,
stack-slot, scratch-disjointness, and `ConformingCall` layout lemmas reused by both
`Amd64.Native.{CtSem,CtEnv,CtCheck}` and `Arm64.Native.{CtSem,CtEnv,CtCheck}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap LeanQbe.T

/-! ## 1. Memory-Domain Equivalence & Separation Helpers -/

/-- Two 64-bit byte memories have identical mapped address domains. -/
@[expose] public def MemDomEq (m₁ m₂ : Mem 64) : Prop :=
  ∀ a : BitVec 64, a ∈ m₁ ↔ a ∈ m₂

/-- Two buffer tables have identical base pointers and byte lengths (secret bytes may differ). -/
@[expose] public def SameBufLayout (b₁ b₂ : List (BitVec 64 × List UInt8)) : Prop :=
  b₁.map (fun p => (p.1, p.2.length)) = b₂.map (fun p => (p.1, p.2.length))

public theorem mem_union_iff_or {m₁ m₂ : Mem 64} {k : BitVec 64} :
    k ∈ m₁.union m₂ ↔ k ∈ m₁ ∨ k ∈ m₂ := by
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]

public theorem mem_union_left {m₁ m₂ : Mem 64} {k : BitVec 64} (h : k ∈ m₁) :
    k ∈ m₁.union m₂ :=
  mem_union_iff_or.mpr (Or.inl h)

public theorem mem_union_right {m₁ m₂ : Mem 64} {k : BitVec 64} (h : k ∈ m₂) :
    k ∈ m₁.union m₂ :=
  mem_union_iff_or.mpr (Or.inr h)

public theorem not_mem_both_of_inter_empty {m₁ m₂ : Mem 64} (hd : m₁.inter m₂ = ∅)
    {k : BitVec 64} (h₁ : k ∈ m₁) (h₂ : k ∈ m₂) : False :=
  (ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
    (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h₁, h₂⟩)

public theorem sep_domEq {P₁ P₂ Q₁ Q₂ : Mem 64 → Prop}
    (hP : ∀ m₁ m₂, P₁ m₁ → P₂ m₂ → MemDomEq m₁ m₂)
    (hQ : ∀ m₁ m₂, Q₁ m₁ → Q₂ m₂ → MemDomEq m₁ m₂)
    {m₁ m₂ : Mem 64} (h₁ : (P₁ ⋆ Q₁) m₁) (h₂ : (P₂ ⋆ Q₂) m₂) : MemDomEq m₁ m₂ := by
  obtain ⟨a₁, b₁, rfl, _, ha₁, hb₁⟩ := sep_iff.mp h₁
  obtain ⟨a₂, b₂, rfl, _, ha₂, hb₂⟩ := sep_iff.mp h₂
  intro k
  rw [mem_union_iff_or, mem_union_iff_or, hP a₁ a₂ ha₁ ha₂ k, hQ b₁ b₂ hb₁ hb₂ k]

public theorem arenaMem_mem_byte :
    ∀ (bs : List (BitVec 64 × List UInt8)) (i : Nat) (hi : i < bs.length)
      (q : Nat) (_hq : q < bs[i].2.length) (m : Mem 64),
      arenaMem bs m → bs[i].1 + BitVec.ofNat 64 q ∈ m
  | [], _, hi, _, _, _, _ => nomatch hi
  | b :: rest, i, hi, q, hq, m, hm => by
    obtain ⟨m1, m2, rfl, _, hm1, hm2⟩ := sep_iff.mp hm
    cases i with
    | zero =>
      apply mem_union_left
      have hq' : q < b.2.length := hq
      change b.1 + BitVec.ofNat 64 q ∈ m1
      rw [← hm1, mem_At_iff]; exact ⟨q, hq', rfl⟩
    | succ i' =>
      exact mem_union_right (arenaMem_mem_byte rest i' (Nat.lt_of_succ_lt_succ hi) q hq m2 hm2)

public theorem arenaMem_domEq_of_sameLayout :
    ∀ {b₁ b₂ : List (BitVec 64 × List UInt8)}, SameBufLayout b₁ b₂ →
      ∀ {m₁ m₂ : Mem 64}, arenaMem b₁ m₁ → arenaMem b₂ m₂ → MemDomEq m₁ m₂
  | [], [], _, m₁, m₂, hm₁, hm₂ => by
    rw [arenaMem, emp_iff] at hm₁ hm₂; subst hm₁; subst hm₂; intro _; exact Iff.rfl
  | _ :: _, [], h, _, _, _, _ => by simp [SameBufLayout] at h
  | [], _ :: _, h, _, _, _, _ => by simp [SameBufLayout] at h
  | (p₁, s₁) :: r₁, (p₂, s₂) :: r₂, hlay, m₁, m₂, hm₁, hm₂ => by
    simp only [SameBufLayout, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hlay
    obtain ⟨⟨rfl, hlen⟩, hrest⟩ := hlay
    refine sep_domEq (fun a₁ a₂ ha₁ ha₂ k => ?_)
      (fun c₁ c₂ hc₁ hc₂ => arenaMem_domEq_of_sameLayout hrest hc₁ hc₂) hm₁ hm₂
    rw [← ha₁, ← ha₂, mem_At_iff, mem_At_iff, hlen]

public theorem region_domEq (p : BitVec 64) (n : Nat) {m₁ m₂ : Mem 64}
    (h₁ : region p n m₁) (h₂ : region p n m₂) : MemDomEq m₁ m₂ := by
  rcases h₁ with ⟨bs₁, hlen₁, rfl⟩
  rcases h₂ with ⟨bs₂, hlen₂, rfl⟩
  intro k; rw [mem_At_iff, mem_At_iff, hlen₁, hlen₂]

/-! ## 2. `loadBytes` / `loadInt` / `storeInt` Domain & Disjointness Lemmas -/

public theorem loadBytes_isSome_iff (m : Mem 64) (a : BitVec 64) (n : Nat) :
    (Mem.loadBytes m a n).isSome = true ↔ ∀ i < n, a + BitVec.ofNat 64 i ∈ m := by
  rw [mem_loadBytes_def]
  have haux : ∀ (l : List Nat),
      ((l.map (fun i => m.get? (a + BitVec.ofNat 64 i))).mapM id).isSome = true ↔
        ∀ i ∈ l, a + BitVec.ofNat 64 i ∈ m := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.mapM_cons, id_eq, bind, Option.bind]
      cases hget : m.get? (a + BitVec.ofNat 64 x) with
      | none =>
        have hnot : a + BitVec.ofNat 64 x ∉ m := by
          rw [ExtHashMap.mem_iff_isSome_getElem?, ← ExtHashMap.get?_eq_getElem?, hget]; simp
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        exact fun hall => hnot (hall x List.mem_cons_self)
      | some _ =>
        have hmem : a + BitVec.ofNat 64 x ∈ m := by
          rw [ExtHashMap.mem_iff_isSome_getElem?, ← ExtHashMap.get?_eq_getElem?, hget]; rfl
        dsimp only
        cases hm : (xs.map (fun i => m.get? (a + BitVec.ofNat 64 i))).mapM id with
        | none =>
          have hnot : ¬ ∀ i ∈ xs, a + BitVec.ofNat 64 i ∈ m := by
            intro hall; have := ih.mpr hall; rw [hm] at this; cases this
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          exact fun hall => hnot fun i hi => hall i (List.mem_cons_of_mem _ hi)
        | some _ =>
          have hall : ∀ i ∈ xs, a + BitVec.ofNat 64 i ∈ m := ih.mp (by rw [hm]; rfl)
          refine ⟨fun _ i hi => ?_, fun _ => rfl⟩
          rcases List.mem_cons.mp hi with rfl | hxs
          · exact hmem
          · exact hall i hxs
  rw [haux]
  exact ⟨fun h i hi => h i (List.mem_range.mpr hi), fun h i hi => h i (List.mem_range.mp hi)⟩

public theorem loadInt_isSome_iff (m : Mem 64) (a : BitVec 64) (n : Nat) :
    (Mem.loadInt m a n).isSome = true ↔ ∀ i < n, a + BitVec.ofNat 64 i ∈ m := by
  rw [mem_loadInt_def, Option.isSome_map]; exact loadBytes_isSome_iff m a n

public theorem storeInt_mem_iff {m : Mem 64} {a : BitVec 64} {n : Nat} {v : Int}
    (hload : (Mem.loadInt m a n).isSome = true) (k : BitVec 64) :
    k ∈ Mem.storeInt m a n v ↔ k ∈ m := by
  have hall := (loadInt_isSome_iff m a n).mp hload
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq,
    ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.mem_iff_isSome_getElem?,
    ExtHashMap.getElem?_union]
  cases h2 : ((Int.toBytes n v).At a)[k]? with
  | none => simp
  | some _ =>
    have hmem : k ∈ (Int.toBytes n v).At a := by
      rw [ExtHashMap.mem_iff_isSome_getElem?, h2]; rfl
    rw [mem_At_iff, Int.toBytes_length] at hmem
    rcases hmem with ⟨i, hi, rfl⟩
    have hkm : a + BitVec.ofNat 64 i ∈ m := hall i hi
    rw [ExtHashMap.mem_iff_isSome_getElem?] at hkm; simp [hkm]

public theorem storeInt_domEq {m₁ m₂ : Mem 64} (hdom : MemDomEq m₁ m₂)
    {a : BitVec 64} {n : Nat} (v₁ v₂ : Int)
    (h1 : (Mem.loadInt m₁ a n).isSome = true) (h2 : (Mem.loadInt m₂ a n).isSome = true) :
    MemDomEq (Mem.storeInt m₁ a n v₁) (Mem.storeInt m₂ a n v₂) := fun k => by
  rw [storeInt_mem_iff h1, storeInt_mem_iff h2, hdom]

public theorem loadBytes_storeBytes_disj (m : Mem 64) (a b : BitVec 64)
    (n : Nat) (bs : List UInt8)
    (hdisj : ∀ i < n, ∀ j < bs.length, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    Mem.loadBytes (Mem.storeBytes m b bs) a n = Mem.loadBytes m a n := by
  rw [mem_loadBytes_def, mem_loadBytes_def]
  congr 1; apply List.map_congr_left; intro i hi
  have hi' : i < n := List.mem_range.mp hi
  rw [mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?,
    ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  have hnot : a + BitVec.ofNat 64 i ∉ bs.At b := by
    rw [mem_At_iff]; rintro ⟨j, hj, heq⟩; exact hdisj i hi' j hj heq
  rw [ExtHashMap.getElem?_eq_none hnot, Option.none_or]

public theorem loadInt_storeInt_disj (m : Mem 64) (a b : BitVec 64) (n k : Nat) (v : Int)
    (hdisj : ∀ i < n, ∀ j < k, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    Mem.loadInt (Mem.storeInt m b k v) a n = Mem.loadInt m a n := by
  rw [mem_loadInt_def, mem_loadInt_def, mem_storeInt_def]
  rw [loadBytes_storeBytes_disj m a b n (Int.toBytes k v)]
  intro i hi j hj; rw [Int.toBytes_length] at hj; exact hdisj i hi j hj

public theorem loadInt_storeInt_same (m : Mem 64) (a : BitVec 64) (v : BitVec 64) :
    Mem.loadInt (Mem.storeInt m a 8 v.toInt) a 8 = some (Int.ofBytes (Int.toBytes 8 v.toInt)) := by
  rw [mem_loadInt_def, mem_storeInt_def, mem_storeBytes_def, mem_loadBytes_def]
  have hlen : (Int.toBytes 8 v.toInt).length = 8 := Int.toBytes_length 8 v.toInt
  have hmap :
      ((List.range 8).map (fun i =>
        (m.union ((Int.toBytes 8 v.toInt).At a)).get? (a + BitVec.ofNat 64 i))).mapM id =
      some (Int.toBytes 8 v.toInt) := by
    have hidx : ∀ i ∈ List.range 8,
        (m.union ((Int.toBytes 8 v.toInt).At a)).get? (a + BitVec.ofNat 64 i) =
          (Int.toBytes 8 v.toInt)[i]? := by
      intro i hi; have hilt : i < 8 := List.mem_range.mp hi
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      have hg := get?_At_idx (Int.toBytes 8 v.toInt) a i (by omega) (by rw [hlen]; decide)
      rw [ExtHashMap.get?_eq_getElem?] at hg
      rw [hg, List.getElem?_eq_getElem (by omega), Option.some_or]
    rw [List.map_congr_left hidx]
    have haux : ∀ (bs : List UInt8),
        ((List.range bs.length).map (fun i => bs[i]?)).mapM id = some bs := by
      intro bs; induction bs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
          Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ, List.mapM_cons,
          id_eq, bind, Option.bind]
        rw [ih]; rfl
    rw [← hlen]; exact haux (Int.toBytes 8 v.toInt)
  rw [hmap]; rfl

public theorem ofInt_ofBytes_toBytes64 (v : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v := by
  rw [ofBytes_toBytes]; apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt]
  change ((v.toInt % (2 : Int) ^ 64).bmod (2 ^ 64)) = v.toInt
  have hlo : -(2 : Int) ^ 63 ≤ v.toInt := by have := v.le_toInt; omega
  have hhi : v.toInt < (2 : Int) ^ 63 := by have := v.toInt_lt; omega
  rw [Int.bmod_def]
  have hm : (v.toInt % (2 : Int) ^ 64) % ((2 ^ 64 : Nat) : Int) =
      v.toInt % ((2 ^ 64 : Nat) : Int) := by
    change (v.toInt % (2 : Int) ^ 64) % (2 : Int) ^ 64 = v.toInt % (2 : Int) ^ 64
    exact Int.emod_emod _ _
  rw [hm]; split <;> omega

/-! ## 3. Stack-Slot, Disjointness, & BitVec Address Arithmetic Helpers -/

/-- Stack-slot relational equality for an 8-byte slot at `sp₀ + off`. -/
@[expose] public def SlotEq (sp₀ : BitVec 64) (scrBases : List (BitVec 64)) (curRa : Int64)
    (m₁ m₂ : Mem 64) (off : Int64) (t : Taint) : Prop :=
  t.isPub = true →
    ∃ i₁ i₂ : Int,
      Mem.loadInt m₁ (sp₀ + off.toBitVec) 8 = some i₁ ∧
      Mem.loadInt m₂ (sp₀ + off.toBitVec) 8 = some i₂ ∧
      TaintVal sp₀ scrBases curRa t (BitVec.ofInt 64 i₁) (BitVec.ofInt 64 i₂)

/-- Every byte in every scratch buffer is disjoint from `[spTop - maxNativeStack, spTop + topHi)`
(`topHi = 8` on x86-64 including entry return cell; `topHi = 0` on AArch64). -/
@[expose] public def StackScrDisjoint (topHi : Int) (spTop : BitVec 64)
    (scrBufs : List (BitVec 64 × List UInt8)) : Prop :=
  ∀ (idx : Nat) (hi : idx < scrBufs.length) (p : Nat), p < scrBufs[idx].2.length →
    ∀ (off : Int), -(maxNativeStack : Int) ≤ off → off < topHi →
      scrBufs[idx].1 + BitVec.ofNat 64 p ≠ spTop + BitVec.ofInt 64 off

/-- Preservation of all caller stack bytes at `[depthOff, topHi)` relative to `spTop`. -/
@[expose] public def CallerStackPres (topHi : Int) (spTop : BitVec 64) (depthOff : Int)
    (m₁ m₂ m₁' m₂' : Mem 64) : Prop :=
  ∀ (k : BitVec 64) (a : Int), depthOff ≤ a → a < topHi →
    k = spTop + BitVec.ofInt 64 a → m₁'.get? k = m₁.get? k ∧ m₂'.get? k = m₂.get? k

public theorem CallerStackPres.refl (topHi : Int) (spTop : BitVec 64) (depthOff : Int)
    (m₁ m₂ : Mem 64) : CallerStackPres topHi spTop depthOff m₁ m₂ m₁ m₂ :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

public theorem callerStackPres_trans {topHi : Int} {spTop : BitVec 64} {d : Int}
    {m₁ m₂ m₁' m₂' m₁'' m₂'' : Mem 64}
    (h1 : CallerStackPres topHi spTop d m₁ m₂ m₁' m₂')
    (h2 : CallerStackPres topHi spTop d m₁' m₂' m₁'' m₂'') :
    CallerStackPres topHi spTop d m₁ m₂ m₁'' m₂'' := fun k a ha1 ha2 hk =>
  let ⟨a1, b1⟩ := h1 k a ha1 ha2 hk; let ⟨a2, b2⟩ := h2 k a ha1 ha2 hk; ⟨a2.trans a1, b2.trans b1⟩

public theorem int64_toBitVec_eq_ofInt (off : Int64) :
    off.toBitVec = BitVec.ofInt 64 off.toInt :=
  (BitVec.ofInt_toInt (x := off.toBitVec)).symm

public theorem bv64_add_sub_left (a b : BitVec 64) : (a + b) - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

public theorem bv64_add_sub_assoc (a b c : BitVec 64) : (a + b) - c = a + (b - c) := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

public theorem bv64_ofInt_add_nat_toNat {a : Int} {n : Nat}
    (hlo : 0 ≤ a + (n : Int)) (hhi : a + (n : Int) < (2 ^ 64 : Int)) :
    (BitVec.ofInt 64 a + BitVec.ofNat 64 n).toNat = (a + (n : Int)).toNat := by
  rw [← BitVec.ofInt_natCast 64 n, ← BitVec.ofInt_add, BitVec.toNat_ofInt]
  change ((a + (n : Int)) % ((2 ^ 64 : Nat) : Int)).toNat = _
  rw [Int.emod_eq_of_lt hlo (by exact_mod_cast hhi)]

public theorem bv64_int64_add (a b : Int64) : (a + b).toBitVec = a.toBitVec + b.toBitVec :=
  Int64.toBitVec_add

public theorem bv64_int64_sub (a b : Int64) : (a - b).toBitVec = a.toBitVec - b.toBitVec :=
  Int64.toBitVec_sub

public theorem find?_filter_key_eq {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (k : α) (pred : α → Bool) (p : α × β)
    (hf : (l.filter (fun q => pred q.1)).find? (fun q => q.1 == k) = some p) :
    l.find? (fun q => q.1 == k) = some p := by
  have hmemF := List.mem_of_find?_eq_some hf
  have hpk : pred p.1 = true := (List.mem_filter.mp hmemF).2
  have hpeq : p.1 = k := beq_iff_eq.mp (List.find?_some (p := fun q : α × β => q.1 == k) hf)
  have hpk' : pred k = true := hpeq ▸ hpk
  clear hmemF hpk hpeq
  induction l with
  | nil => cases hf
  | cons x xs ih =>
    simp only [List.filter_cons] at hf
    by_cases hx : x.1 == k
    · have hpx : pred x.1 = true := (beq_iff_eq.mp hx) ▸ hpk'
      rw [hpx] at hf; simp only [↓reduceIte, List.find?_cons, hx] at hf ⊢; exact hf
    · simp only [List.find?_cons, hx]
      cases hpx : pred x.1 with
      | false => rw [hpx] at hf; exact ih hf
      | true => rw [hpx] at hf; simp only [↓reduceIte, List.find?_cons, hx] at hf; exact ih hf

/-- Whether `[off₁, off₁ + len₁)` and `[off₂, off₂ + len₂)` overlap as integer intervals. -/
@[expose] public def rangesOverlap (off₁ : Int64) (len₁ : Nat) (off₂ : Int64) (len₂ : Nat) :
    Bool :=
  !(decide (off₁.toInt + (len₁ : Int) ≤ off₂.toInt) ||
    decide (off₂.toInt + (len₂ : Int) ≤ off₁.toInt))

public theorem bv64_stack_offset_ne {sp₀ : BitVec 64} {bound : Nat} (hb : bound + 8 < 2 ^ 64)
    {off₁ off₂ : Int64} {n₁ n₂ i j : Nat}
    (h1lo : -(bound : Int) ≤ off₁.toInt) (h1hi : off₁.toInt + (n₁ : Int) ≤ 8)
    (h2lo : -(bound : Int) ≤ off₂.toInt) (h2hi : off₂.toInt + (n₂ : Int) ≤ 8)
    (hi : i < n₁) (hj : j < n₂)
    (hnoov : rangesOverlap off₁ n₁ off₂ n₂ = false) :
    sp₀ + off₁.toBitVec + BitVec.ofNat 64 i ≠ sp₀ + off₂.toBitVec + BitVec.ofNat 64 j := by
  intro heq
  have h1 : off₁.toBitVec + BitVec.ofNat 64 i = off₂.toBitVec + BitVec.ofNat 64 j := by
    have := congrArg (fun x => x - sp₀) heq
    rw [BitVec.add_assoc, BitVec.add_assoc, bv64_add_sub_left, bv64_add_sub_left] at this
    exact this
  have h2 := congrArg (fun x => (x + BitVec.ofNat 64 bound).toNat) h1
  have htoNat : ∀ (off : Int64) (k : Nat),
      -(bound : Int) ≤ off.toInt → off.toInt + (k : Int) < 8 →
      (off.toBitVec + BitVec.ofNat 64 k + BitVec.ofNat 64 bound).toNat =
        (off.toInt + (k : Int) + (bound : Int)).toNat := fun off k hlo hhi => by
    rw [int64_toBitVec_eq_ofInt, ← BitVec.ofInt_natCast 64 k, ← BitVec.ofInt_add]
    exact bv64_ofInt_add_nat_toNat (by omega) (by omega)
  rw [htoNat off₁ i h1lo (by omega), htoNat off₂ j h2lo (by omega)] at h2
  unfold rangesOverlap at hnoov
  simp only [Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hnoov
  omega

public theorem callerStackPres_of_inFrame_store {topHi : Int} (htop : 0 ≤ topHi ∧ topHi ≤ 8)
    {spTop sp₀ : BitVec 64} {depthOff : Int}
    {frameBound byteLen : Nat} {off : Int64} (m₁ m₂ : Mem 64) (v₁ v₂ : Int)
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (byteLen : Int) ≤ 0) :
    CallerStackPres topHi spTop depthOff m₁ m₂
      (Mem.storeInt m₁ (sp₀ + off.toBitVec) byteLen v₁)
      (Mem.storeInt m₂ (sp₀ + off.toBitVec) byteLen v₂) := by
  have hmaxLt : maxNativeStack + 8 < 2 ^ 64 := by decide
  intro k a ha1 ha2 rfl
  have hnotAt : ∀ v : Int,
      spTop + BitVec.ofInt 64 a ∉ (Int.toBytes byteLen v).At (sp₀ + off.toBitVec) := by
    intro v hmem; rw [mem_At_iff, Int.toBytes_length] at hmem
    rcases hmem with ⟨j, hj, heq⟩; rw [hspEq] at heq
    have h1 : BitVec.ofInt 64 a =
        BitVec.ofInt 64 depthOff + off.toBitVec + BitVec.ofNat 64 j := by
      have := congrArg (fun x => x - spTop) heq
      rw [BitVec.add_assoc, BitVec.add_assoc, bv64_add_sub_left, bv64_add_sub_left,
        ← BitVec.add_assoc] at this
      exact this
    rw [int64_toBitVec_eq_ofInt, ← BitVec.ofInt_natCast 64 j, ← BitVec.ofInt_add,
      ← BitVec.ofInt_add] at h1
    have h2 := congrArg (fun x => (x + BitVec.ofNat 64 maxNativeStack).toNat) h1
    rw [bv64_ofInt_add_nat_toNat (by omega) (by omega),
        bv64_ofInt_add_nat_toNat (by omega) (by omega)] at h2
    omega
  have hunion : ∀ (m : Mem 64) (v : Int),
      (Mem.storeInt m (sp₀ + off.toBitVec) byteLen v).get? (spTop + BitVec.ofInt 64 a) =
      m.get? (spTop + BitVec.ofInt 64 a) := fun m v => by
    rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.get?_eq_getElem?,
      ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none (hnotAt v), Option.none_or]
  exact ⟨hunion m₁ v₁, hunion m₂ v₂⟩

public theorem loadInt_eq_of_callerStackPres {topHi : Int}
    {spTop sp₀ : BitVec 64} {depthOff : Int}
    {m m' : Mem 64} (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff) (hdepth : depthOff ≤ 0)
    {off : Int64} {dLo : Int} (hlo : dLo ≤ depthOff + off.toInt) (hhi : off.toInt + 8 ≤ topHi)
    (hpres : ∀ (k : BitVec 64) (a : Int), dLo ≤ a → a < topHi →
      k = spTop + BitVec.ofInt 64 a → m'.get? k = m.get? k) :
    Mem.loadInt m' (sp₀ + off.toBitVec) 8 = Mem.loadInt m (sp₀ + off.toBitVec) 8 := by
  rw [mem_loadInt_def, mem_loadInt_def, mem_loadBytes_def, mem_loadBytes_def]
  congr 2; apply List.map_congr_left; intro i hi
  have hilt : i < 8 := List.mem_range.mp hi
  apply hpres _ (depthOff + off.toInt + (i : Int)) (by omega) (by omega)
  rw [hspEq, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  rw [int64_toBitVec_eq_ofInt, ← BitVec.ofInt_natCast 64 i, ← BitVec.ofInt_add,
    ← BitVec.ofInt_add, Int.add_assoc]

/-- Canonical entry `Taint` for ABI argument `i` (`scratchPtr j ↦ .scrPtr j 0`, else `.pub`). -/
@[expose] public def nativeArgTaint (abi : NativeAbi) (i : Nat) : Taint :=
  match abi.args[i]? with
  | some (.scratchPtr j) => .scrPtr j 0
  | some _ => .pub
  | none => .sec

public theorem evalNativeArg_taintVal {sp₀ : BitVec 64} {ra : Int64} {abi : NativeAbi}
    {numInputs : Nat} {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    (hlay : SameBufLayout inBufs₁ inBufs₂)
    (hscrLen : scrBufs.length = abi.scratch.size)
    (hwf : abi.wellFormed numInputs = true)
    {i : Nat} (hi : i < abi.args.size)
    {v₁ v₂ : BitVec 64}
    (hv₁ : v₁ = evalNativeArg inBufs₁ scrBufs abi.args[i])
    (hv₂ : v₂ = evalNativeArg inBufs₂ scrBufs abi.args[i]) :
    TaintVal sp₀ (scrBufs.map Prod.fst) ra (nativeArgTaint abi i) v₁ v₂ := by
  unfold nativeArgTaint
  rw [Array.getElem?_eq_getElem hi]
  subst hv₁; subst hv₂
  have hall : ∀ a ∈ abi.args.toList,
      (match a with
       | .imm _ => true | .ptr k => decide (k < numInputs) | .len k => decide (k < numInputs)
       | .scratchPtr j => decide (j < abi.scratch.size)
       | .scratchLen j => decide (j < abi.scratch.size)) = true := by
    unfold NativeAbi.wellFormed at hwf
    simp only [Bool.and_eq_true, List.all_eq_true] at hwf
    exact hwf.2.1
  have hargOk := hall abi.args[i] (by simp [Array.getElem_mem])
  have hgetD_eq : ∀ k : Nat,
      (inBufs₁.getD k (0#64, [])).1 = (inBufs₂.getD k (0#64, [])).1 ∧
      (inBufs₁.getD k (0#64, [])).2.length = (inBufs₂.getD k (0#64, [])).2.length := by
    intro k
    have hm := congrArg (fun l => l[k]?) hlay
    simp only [List.getElem?_map, List.getD_eq_getElem?_getD] at hm ⊢
    cases h1 : inBufs₁[k]? <;> cases h2 : inBufs₂[k]? <;> simp [h1, h2] at hm ⊢
    · exact hm
  cases harg : abi.args[i] with
  | imm _ => rfl
  | ptr k => exact (hgetD_eq k).1
  | len k => exact congrArg (BitVec.ofNat 64) (hgetD_eq k).2
  | scratchLen _ => rfl
  | scratchPtr j =>
    rw [harg] at hargOk
    simp only [decide_eq_true_eq] at hargOk
    have hj : j < scrBufs.length := hscrLen ▸ hargOk
    simp only [TaintVal, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      evalNativeArg, List.getD_eq_getElem?_getD, Option.getD_some, Int64.toBitVec_zero,
      BitVec.add_zero, and_self]

end LeanQbe.T.Native
