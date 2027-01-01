module

public import LeanQbe.T.Native.CtTrace
public import LeanQbe.T.Native.Machine
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas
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
    intro a ha; have h := hwf.2.1 a ha; cases a <;> exact h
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

/-! ## 4. Arch-Parametric CT Multi-Step Trace Relations (`StepsCT`, `StepsCTN`) -/

/-- Multi-step leakage-instrumented execution stopping at the first arrival at `ra`. -/
public inductive StepsCT {S : Type} (pc : S → Int64) (stepCT : S → LeakTrace → S → Prop)
    (ra : Int64) : S → LeakTrace → S → Prop where
  | refl {st : S} (hpc : pc st = ra) : StepsCT pc stepCT ra st [] st
  | step {st st₁ st₂ : S} {tr₁ tr₂ : LeakTrace}
      (hne : pc st ≠ ra) (hstep : stepCT st tr₁ st₁)
      (hrest : StepsCT pc stepCT ra st₁ tr₂ st₂) :
      StepsCT pc stepCT ra st (tr₁ ++ tr₂) st₂

/-- Step-counted `StepsCT` for well-founded induction across nested calls and loops. -/
public inductive StepsCTN {S : Type} (pc : S → Int64) (stepCT : S → LeakTrace → S → Prop)
    (ra : Int64) : Nat → S → LeakTrace → S → Prop where
  | refl {st : S} (hpc : pc st = ra) : StepsCTN pc stepCT ra 0 st [] st
  | step {n : Nat} {st st₁ st₂ : S} {tr₁ tr₂ : LeakTrace}
      (hne : pc st ≠ ra) (hstep : stepCT st tr₁ st₁)
      (hrest : StepsCTN pc stepCT ra n st₁ tr₂ st₂) :
      StepsCTN pc stepCT ra (n + 1) st (tr₁ ++ tr₂) st₂

public theorem StepsCT.pc_eq_ra {S : Type} {pc : S → Int64} {stepCT : S → LeakTrace → S → Prop}
    {ra : Int64} {st st' : S} {tr : LeakTrace} (h : StepsCT pc stepCT ra st tr st') :
    pc st' = ra := by
  induction h with
  | refl hpc => exact hpc
  | step _ _ _ ih => exact ih
#assert_std3 StepsCT.pc_eq_ra

public theorem StepsCT.toSteps {S : Type} {pc : S → Int64} {stepCT : S → LeakTrace → S → Prop}
    {stepRel : S → S → Prop} (hproj : ∀ {s tr s'}, stepCT s tr s' → stepRel s s')
    {ra : Int64} {st st' : S} {tr : LeakTrace} (h : StepsCT pc stepCT ra st tr st') :
    Steps (fun (_ : Unit) => stepRel) () st st' := by
  induction h with
  | refl _ => exact .refl _
  | step _ hstep _ ih => exact .step (hproj hstep) ih
#assert_std3 StepsCT.toSteps

public theorem StepsCT.toN {S : Type} {pc : S → Int64} {stepCT : S → LeakTrace → S → Prop}
    {ra : Int64} {st st' : S} {tr : LeakTrace} (h : StepsCT pc stepCT ra st tr st') :
    ∃ n, StepsCTN pc stepCT ra n st tr st' := by
  induction h with
  | refl hpc => exact ⟨0, .refl hpc⟩
  | step hne hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hne hs hn⟩
#assert_std3 StepsCT.toN

public theorem StepsCT.mono {S : Type} {pc : S → Int64} {r₁ r₂ : S → LeakTrace → S → Prop}
    {ra : Int64} (himp : ∀ {st tr st'}, r₁ st tr st' → r₂ st tr st')
    {st st' : S} {tr : LeakTrace} (h : StepsCT pc r₁ ra st tr st') :
    StepsCT pc r₂ ra st tr st' := by
  induction h with
  | refl hpc => exact .refl hpc
  | step hne hs _ ih => exact .step hne (himp hs) ih
#assert_std3 StepsCT.mono

public theorem StepsCTN.mono {S : Type} {pc : S → Int64} {r₁ r₂ : S → LeakTrace → S → Prop}
    {ra : Int64} (himp : ∀ {st tr st'}, r₁ st tr st' → r₂ st tr st')
    {n : Nat} {st st' : S} {tr : LeakTrace} (h : StepsCTN pc r₁ ra n st tr st') :
    StepsCTN pc r₂ ra n st tr st' := by
  induction h with
  | refl hpc => exact .refl hpc
  | step hne hs _ ih => exact .step hne (himp hs) ih
#assert_std3 StepsCTN.mono

public theorem stepsCT_exists_of_eventually {S : Type} {pc : S → Int64}
    {step1 : S → (S → Prop) → Prop} {stepCT : S → LeakTrace → S → Prop} {ra : Int64}
    {P : S → Prop} {st₀ : S}
    (hexists : ∀ {s Q}, step1 s Q → ∃ tr s', stepCT s tr s' ∧ Q s')
    (hsoundAtRa : ∀ {s}, Eventually step1 (fun st => pc st = ra ∧ P st) s → pc s = ra → P s)
    (hev : Eventually step1 (fun st => pc st = ra ∧ P st) st₀) :
    ∃ tr st', StepsCT pc stepCT ra st₀ tr st' ∧ P st' := by
  induction hev with
  | done st hp => exact ⟨[], st, .refl hp.1, hp.2⟩
  | step st Q hs hcont ih =>
    by_cases hpc : pc st = ra
    · exact ⟨[], st, .refl hpc, hsoundAtRa (.step st Q hs hcont) hpc⟩
    · obtain ⟨tr₁, st₁, hct₁, hq⟩ := hexists hs
      obtain ⟨tr₂, st', hct₂, hp⟩ := ih st₁ hq
      exact ⟨tr₁ ++ tr₂, st', .step hpc hct₁ hct₂, hp⟩
#assert_std3 stepsCT_exists_of_eventually

/-! ## 5. Arch-Parametric `CtFnSpecGen`, `InstrStepResultGen`, & Stack-Slot Soundness -/

/-- Constant-time checking specification for a single function over abstract environment `Env`. -/
public structure CtFnSpecGen (Env : Type) where
  name : Kraken.Label
  entryEnv : Env
  postEnv : Env
  frameBound : Nat
  inv : List (Kraken.Label × Env)
  indTargets : List Kraken.Label := []

/-- Look up an internal label invariant in `fn.inv`. -/
@[expose] public def CtFnSpecGen.lookupInv {Env : Type} (fn : CtFnSpecGen Env)
    (lbl : Kraken.Label) : Option Env :=
  (fn.inv.find? (fun p => p.1 == lbl)).map Prod.snd

/-- Control-flow outcome of checking one machine instruction over abstract environment `Env`. -/
public inductive InstrStepResultGen (Env : Type) where
  | fall (env' : Env)
  | jump (tgt : Kraken.Label) (env' : Env)
  | branch (tgt : Kraken.Label) (envTaken envFall : Env)
  | call (callee : Kraken.Label) (spOff : Int64) (envBefore : Env)
  | callInd (spOff : Int64) (envBefore : Env)
  | ret (envAtRet : Env)

/-- Arch-parametric single-step lockstep postcondition sharing `.fall`, `.jump`, and `.branch`. -/
public abbrev StepPostGen {Env State Data : Type} {topHi : Int}
    (pc : State → Int64) (data : State → Data) (dmem : Data → Mem 64)
    (slots : Env → List (Int64 × Taint)) (slotInFrame : Nat → Int64 → Bool)
    (LowEq : BitVec 64 → List (BitVec 64) → Int64 → Env → Data → Data → Prop)
    (labelOf : Kraken.Label → Int64)
    (CallPost : Kraken.Label → Int64 → Env → Prop)
    (CallIndPost : Int64 → Env → Prop) (RetPost : Env → Prop)
    (spTop sp₀ : BitVec 64) (depthOff : Int) (scrBufs : List (BitVec 64 × List UInt8))
    (curRa : Int64) (frameBound : Nat) (d₁ d₂ : Data) (pUpper : Int64)
    (st₁' st₂' : State) : InstrStepResultGen Env → Prop
  | .fall env' =>
      pc st₁' = pUpper ∧ pc st₂' = pUpper ∧
      LowEq sp₀ (scrBufs.map Prod.fst) curRa env' (data st₁') (data st₂') ∧
      (∀ q ∈ slots env', slotInFrame frameBound q.1 = true) ∧
      CallerStackPres topHi spTop depthOff (dmem d₁) (dmem d₂)
        (dmem (data st₁')) (dmem (data st₂'))
  | .jump tgt env' =>
      pc st₁' = labelOf tgt ∧ pc st₂' = labelOf tgt ∧
      LowEq sp₀ (scrBufs.map Prod.fst) curRa env' (data st₁') (data st₂') ∧
      (∀ q ∈ slots env', slotInFrame frameBound q.1 = true) ∧
      CallerStackPres topHi spTop depthOff (dmem d₁) (dmem d₂)
        (dmem (data st₁')) (dmem (data st₂'))
  | .branch tgt envT envF =>
      ((pc st₁' = labelOf tgt ∧ pc st₂' = labelOf tgt ∧
        LowEq sp₀ (scrBufs.map Prod.fst) curRa envT (data st₁') (data st₂') ∧
        (∀ q ∈ slots envT, slotInFrame frameBound q.1 = true)) ∨
       (pc st₁' = pUpper ∧ pc st₂' = pUpper ∧
        LowEq sp₀ (scrBufs.map Prod.fst) curRa envF (data st₁') (data st₂') ∧
        (∀ q ∈ slots envF, slotInFrame frameBound q.1 = true))) ∧
      CallerStackPres topHi spTop depthOff (dmem d₁) (dmem d₂)
        (dmem (data st₁')) (dmem (data st₂'))
  | .call callee spOff envBefore => CallPost callee spOff envBefore
  | .callInd spOff envBefore => CallIndPost spOff envBefore
  | .ret envAtRet => RetPost envAtRet

/-- Look up the taint of an 8-byte stack slot at offset `off` in `slots`. -/
@[expose] public def lookupSlots (slots : List (Int64 × Taint)) (off : Int64) : Taint :=
  match slots.find? (fun p => p.1 == off) with | some p => p.2 | none => .sec

public theorem slotsLowEq_mono {sp₀ : BitVec 64} {scrBases : List (BitVec 64)} {curRa : Int64}
    {m₁ m₂ : Mem 64} {slots₁ slots₂ : List (Int64 × Taint)}
    (hle : ∀ p ∈ slots₂, Taint.le (lookupSlots slots₁ p.1) p.2 = true)
    (hslots : ∀ off : Int64, SlotEq sp₀ scrBases curRa m₁ m₂ off (lookupSlots slots₁ off)) :
    ∀ off : Int64, SlotEq sp₀ scrBases curRa m₁ m₂ off (lookupSlots slots₂ off) := by
  intro off hp
  unfold lookupSlots at hp ⊢
  cases hf : slots₂.find? (fun p => p.1 == off) with
  | none => rw [hf] at hp; cases hp
  | some p =>
    rw [hf] at hp; dsimp only at hp ⊢
    have hpeq : p.1 = off :=
      beq_iff_eq.mp (List.find?_some (p := fun q : Int64 × Taint => q.1 == off) hf)
    have hleP : Taint.le (lookupSlots slots₁ off) p.2 = true :=
      hpeq ▸ hle p (List.mem_of_find?_eq_some hf)
    obtain ⟨i₁, i₂, hl1, hl2, hv⟩ := hslots off (Taint.isPub_of_le hleP hp)
    exact ⟨i₁, i₂, hl1, hl2, hv.mono hleP⟩

public theorem slotEq_kept_of_filter_store_gen {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {frameBound byteLen : Nat} {off sOff : Int64} {v₁ v₂ : Int}
    {m₁ m₂ : Mem 64} {slots : List (Int64 × Taint)}
    (hboundMax : frameBound ≤ maxNativeStack)
    (hslotsIn : ∀ p ∈ slots, -(frameBound : Int) ≤ p.1.toInt ∧ p.1.toInt ≤ 0)
    (hslots : ∀ o : Int64, SlotEq sp₀ scrBases curRa m₁ m₂ o (lookupSlots slots o))
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (byteLen : Int) ≤ 0)
    (hp : (lookupSlots (slots.filter (fun p => !rangesOverlap p.1 8 off byteLen)) sOff).isPub =
      true) :
    ∃ i₁ i₂ : Int,
      Mem.loadInt (Mem.storeInt m₁ (sp₀ + off.toBitVec) byteLen v₁)
        (sp₀ + sOff.toBitVec) 8 = some i₁ ∧
      Mem.loadInt (Mem.storeInt m₂ (sp₀ + off.toBitVec) byteLen v₂)
        (sp₀ + sOff.toBitVec) 8 = some i₂ ∧
      TaintVal sp₀ scrBases curRa
        (lookupSlots (slots.filter (fun p => !rangesOverlap p.1 8 off byteLen)) sOff)
        (BitVec.ofInt 64 i₁) (BitVec.ofInt 64 i₂) := by
  have hmaxLt : maxNativeStack + 8 < 2 ^ 64 := by decide
  unfold lookupSlots at hp ⊢
  cases hf : (slots.filter (fun p => !rangesOverlap p.1 8 off byteLen)).find?
      (fun p => p.1 == sOff) with
  | none => rw [hf] at hp; cases hp
  | some p =>
    rw [hf] at hp; dsimp only at hp ⊢
    have ⟨hmemE, hnoov⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hf)
    have hpeq : p.1 = sOff :=
      beq_iff_eq.mp (List.find?_some (p := fun q : Int64 × Taint => q.1 == sOff) hf)
    have hsin := hslotsIn p hmemE
    rw [hpeq] at hsin hnoov
    have hfindE := find?_filter_key_eq slots sOff (fun a => !rangesOverlap a 8 off byteLen) p hf
    have hslotOld : SlotEq sp₀ scrBases curRa m₁ m₂ sOff p.2 := by
      have := hslots sOff; unfold lookupSlots at this; rw [hfindE] at this; exact this
    obtain ⟨i₁, i₂, hm1, hm2, htv⟩ := hslotOld hp
    have hnoovF : rangesOverlap sOff 8 off byteLen = false := by
      cases h : rangesOverlap sOff 8 off byteLen <;> simp [h] at hnoov ⊢
    have hdisj : ∀ i < 8, ∀ j < byteLen,
        sp₀ + sOff.toBitVec + BitVec.ofNat 64 i ≠ sp₀ + off.toBitVec + BitVec.ofNat 64 j :=
      fun i hi j hj => bv64_stack_offset_ne (bound := frameBound) (by omega)
        hsin.1 (by omega) hoff.1 (by omega) hi hj hnoovF
    rw [loadInt_storeInt_disj m₁ _ _ 8 byteLen v₁ hdisj,
        loadInt_storeInt_disj m₂ _ _ 8 byteLen v₂ hdisj]
    exact ⟨i₁, i₂, hm1, hm2, htv⟩

public theorem writeStackSlot_slots_sound {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {frameBound byteLen : Nat} {off : Int64} {isW64 : Bool} {slotOk : Int64 → Bool}
    {valT : Taint} {v₁ v₂ : Int} {m₁ m₂ : Mem 64} {slots : List (Int64 × Taint)}
    (hboundMax : frameBound ≤ maxNativeStack)
    (hslotsIn : ∀ p ∈ slots, -(frameBound : Int) ≤ p.1.toInt ∧ p.1.toInt ≤ 0)
    (hslots : ∀ o : Int64, SlotEq sp₀ scrBases curRa m₁ m₂ o (lookupSlots slots o))
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (byteLen : Int) ≤ 0)
    (hw64 : isW64 = true → byteLen = 8 ∧
      ∃ w₁ w₂ : BitVec 64, v₁ = w₁.toInt ∧ v₂ = w₂.toInt ∧
        TaintVal sp₀ scrBases curRa valT w₁ w₂) :
    let kept := slots.filter (fun p => !rangesOverlap p.1 8 off byteLen)
    let slots' := if isW64 && slotOk off && valT.isPub then (off, valT) :: kept else kept
    ∀ sOff : Int64, SlotEq sp₀ scrBases curRa
      (Mem.storeInt m₁ (sp₀ + off.toBitVec) byteLen v₁)
      (Mem.storeInt m₂ (sp₀ + off.toBitVec) byteLen v₂) sOff (lookupSlots slots' sOff) := by
  intro kept slots' sOff hp
  dsimp only [slots'] at hp ⊢
  by_cases hcond : (isW64 && slotOk off && valT.isPub) = true
  · simp only [hcond, ↓reduceIte] at hp ⊢
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨hbl8, w₁, w₂, rfl, rfl, htv⟩ := hw64 hcond.1.1
    subst hbl8
    unfold lookupSlots at hp ⊢; simp only [List.find?_cons] at hp ⊢
    by_cases hsame : off == sOff
    · simp only [hsame] at hp ⊢
      have heqOff := beq_iff_eq.mp hsame; subst heqOff
      refine ⟨Int.ofBytes (Int.toBytes 8 w₁.toInt), Int.ofBytes (Int.toBytes 8 w₂.toInt),
        loadInt_storeInt_same m₁ (sp₀ + off.toBitVec) w₁,
        loadInt_storeInt_same m₂ (sp₀ + off.toBitVec) w₂, ?_⟩
      rw [ofInt_ofBytes_toBytes64 w₁, ofInt_ofBytes_toBytes64 w₂]; exact htv
    · simp only [hsame] at hp ⊢
      exact slotEq_kept_of_filter_store_gen hboundMax hslotsIn hslots hoff hp
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    exact slotEq_kept_of_filter_store_gen hboundMax hslotsIn hslots hoff hp

public theorem writeStackSlot_slotsIn {slotOk : Int64 → Bool} {off : Int64} {isW64 : Bool}
    {byteLen : Nat} {valT : Taint} {slots : List (Int64 × Taint)}
    (hslotsIn : ∀ p ∈ slots, slotOk p.1 = true) :
    let kept := slots.filter (fun p => !rangesOverlap p.1 8 off byteLen)
    let slots' := if isW64 && slotOk off && valT.isPub then (off, valT) :: kept else kept
    ∀ p ∈ slots', slotOk p.1 = true := by
  intro kept slots' p hp
  dsimp only [slots'] at hp
  split at hp
  · next hcond =>
    simp only [Bool.and_eq_true] at hcond
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hcond.1.2
    · exact hslotsIn p (List.mem_filter.mp hmem).1
  · exact hslotsIn p (List.mem_filter.mp hp).1

public theorem store_scrPtr_preserves_mem {topHi : Int} {spTop sp₀ : BitVec 64} {depthOff : Int}
    {scrBufs : List (BitVec 64 × List UInt8)} {curRa : Int64} {frameBound : Nat}
    {m₁ m₂ : Mem 64} {slots : List (Int64 × Taint)}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint topHi spTop scrBufs)
    (hslotsIn : ∀ p ∈ slots, -(frameBound : Int) ≤ p.1.toInt ∧ p.1.toInt + 8 ≤ topHi)
    (hdom : MemDomEq m₁ m₂)
    (hslots : ∀ o : Int64, SlotEq sp₀ (scrBufs.map Prod.fst) curRa m₁ m₂ o (lookupSlots slots o))
    {idx : Nat} {off : Int64} {w : Nat} {v₁ v₂ : Int}
    {sz : Nat} (hsz : (scrBufs.map (fun b => b.2.length))[idx]? = some sz)
    (hoff : 0 ≤ off.toInt ∧ off.toInt + (w : Int) ≤ (sz : Int))
    {addr : BitVec 64}
    (haddr : TaintVal sp₀ (scrBufs.map Prod.fst) curRa (.scrPtr idx off) addr addr)
    (hl1 : (Mem.loadInt m₁ addr w).isSome = true)
    (hl2 : (Mem.loadInt m₂ addr w).isSome = true) :
    MemDomEq (Mem.storeInt m₁ addr w v₁) (Mem.storeInt m₂ addr w v₂) ∧
    (∀ o : Int64, SlotEq sp₀ (scrBufs.map Prod.fst) curRa
      (Mem.storeInt m₁ addr w v₁) (Mem.storeInt m₂ addr w v₂) o (lookupSlots slots o)) ∧
    CallerStackPres topHi spTop depthOff m₁ m₂
      (Mem.storeInt m₁ addr w v₁) (Mem.storeInt m₂ addr w v₂) := by
  have hltIdx : idx < scrBufs.length := by
    have := (List.getElem?_eq_some_iff.mp hsz).1; simpa using this
  have hszEq : scrBufs[idx].2.length = sz := by
    have := (List.getElem?_eq_some_iff.mp hsz).2; simpa using this
  have hbase : (scrBufs.map Prod.fst)[idx]? = some scrBufs[idx].1 := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hltIdx]; rfl
  simp only [TaintVal, hbase, and_self] at haddr
  have hbyteDisj : ∀ (j : Nat) (hj : j < w) (a : Int), -(maxNativeStack : Int) ≤ a → a < topHi →
      addr + BitVec.ofNat 64 j ≠ spTop + BitVec.ofInt 64 a := fun j hj a ha1 ha2 => by
    have hpLt : (off.toInt + (j : Int)).toNat < scrBufs[idx].2.length := by omega
    have hadd : addr + BitVec.ofNat 64 j =
        scrBufs[idx].1 + BitVec.ofNat 64 (off.toInt + (j : Int)).toNat := by
      rw [haddr, BitVec.add_assoc]; congr 1
      rw [int64_toBitVec_eq_ofInt, ← BitVec.ofInt_natCast 64 j, ← BitVec.ofInt_add,
        ← BitVec.ofInt_natCast 64]; congr 1; omega
    rw [hadd]; exact hdisjScr idx hltIdx _ hpLt a ha1 ha2
  refine ⟨storeInt_domEq hdom v₁ v₂ hl1 hl2, fun sOff hp => ?_, fun k a ha1 ha2 hk => ?_⟩
  · have hsin : -(frameBound : Int) ≤ sOff.toInt ∧ sOff.toInt + 8 ≤ topHi := by
      unfold lookupSlots at hp
      cases hf : slots.find? (fun p => p.1 == sOff) with
      | none => rw [hf] at hp; cases hp
      | some p =>
        have hpeq : p.1 = sOff :=
          beq_iff_eq.mp (List.find?_some (p := fun q : Int64 × Taint => q.1 == sOff) hf)
        rw [← hpeq]; exact hslotsIn p (List.mem_of_find?_eq_some hf)
    obtain ⟨i₁, i₂, hm1, hm2, htv⟩ := hslots sOff hp
    have hdisj : ∀ i < 8, ∀ j < w,
        sp₀ + sOff.toBitVec + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
      intro i hi j hj heq
      have hs : sp₀ + sOff.toBitVec + BitVec.ofNat 64 i =
          spTop + BitVec.ofInt 64 (depthOff + sOff.toInt + (i : Int)) := by
        rw [hspEq, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [int64_toBitVec_eq_ofInt, ← BitVec.ofInt_natCast 64 i, ← BitVec.ofInt_add,
          ← BitVec.ofInt_add, Int.add_assoc]
      exact hbyteDisj j hj (depthOff + sOff.toInt + (i : Int)) (by omega) (by omega)
        (heq.symm.trans hs)
    rw [loadInt_storeInt_disj m₁ _ _ 8 w v₁ hdisj,
        loadInt_storeInt_disj m₂ _ _ 8 w v₂ hdisj]
    exact ⟨i₁, i₂, hm1, hm2, htv⟩
  · subst hk
    have hnotAt : ∀ v : Int, spTop + BitVec.ofInt 64 a ∉ (Int.toBytes w v).At addr := by
      intro v hmem; rw [mem_At_iff, Int.toBytes_length] at hmem
      rcases hmem with ⟨j, hj, heq⟩; exact hbyteDisj j hj a (by omega) ha2 heq.symm
    have hunion : ∀ (m : Mem 64) (v : Int),
        (Mem.storeInt m addr w v).get? (spTop + BitVec.ofInt 64 a) =
        m.get? (spTop + BitVec.ofInt 64 a) := fun m v => by
      rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.get?_eq_getElem?,
        ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none (hnotAt v), Option.none_or]
    exact ⟨hunion m₁ v₁, hunion m₂ v₂⟩

/-! ## 6. Shared Conforming-Call & `StepsCT` Bridge Helpers -/

public theorem sp_add_off_eq {spTop sp₀ : BitVec 64} {depthOff : Int} (off : Int64)
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff) :
    sp₀ + off.toBitVec = spTop + BitVec.ofInt 64 (depthOff + off.toInt) := by
  rw [hspEq, BitVec.add_assoc]; congr 1; rw [int64_toBitVec_eq_ofInt, BitVec.ofInt_add]

public theorem scrSizes_eq_of_matchesScratch_gen {scrBufs : List (BitVec 64 × List UInt8)}
    {scratch : ScratchSpec} (hm : ArenaMatchesScratch scrBufs scratch) :
    scrBufs.map (fun b => b.2.length) = scratch.toList := by
  obtain ⟨hlen, hget⟩ := hm
  apply List.ext_getElem
  · simp [hlen]
  · intro i _ hi2
    simp only [List.getElem_map]
    rw [hget i (by simpa using hi2), List.length_replicate, Array.getElem_toList]
#assert_std3 scrSizes_eq_of_matchesScratch_gen

public theorem mem_stackRegion_of_neg_off {sp₀ : BitVec 64} {ms : Mem 64}
    (hm : region (sp₀ - BitVec.ofNat 64 maxNativeStack) maxNativeStack ms)
    {off : Int} (hlo : -(maxNativeStack : Int) ≤ off) (hhi : off < 0) :
    sp₀ + BitVec.ofInt 64 off ∈ ms := by
  obtain ⟨bs, hlen, rfl⟩ := hm; rw [mem_At_iff]
  refine ⟨(off + (maxNativeStack : Int)).toNat, by omega, ?_⟩
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; congr 1
  rw [← BitVec.ofInt_natCast 64, ← BitVec.ofInt_natCast 64, ← BitVec.ofInt_neg,
    ← BitVec.ofInt_add]
  congr 1; omega

public theorem stackScrDisjoint_of_arena_sep {topHi : Int} {sp₀ : BitVec 64}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {StackPred R : Mem 64 → Prop} {m : Mem 64}
    (hmem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆ StackPred ⋆ R) m)
    (hstk : ∀ ms, StackPred ms → ∀ off : Int,
      -(maxNativeStack : Int) ≤ off → off < topHi → sp₀ + BitVec.ofInt 64 off ∈ ms) :
    StackScrDisjoint topHi sp₀ scrBufs := by
  intro idx hi p hp off hoffLo hoffHi heq
  obtain ⟨mf, _, _, _, hmf, _⟩ := sep_iff.mp hmem
  obtain ⟨ma, ms, _, hdisjAS, hma, hms⟩ := sep_iff.mp hmf
  have hInMa : scrBufs[idx].1 + BitVec.ofNat 64 p ∈ ma := by
    obtain ⟨_, m2, rfl, _, _, hm2⟩ := sep_iff.mp hma
    exact mem_union_right (arenaMem_mem_byte scrBufs idx hi p hp m2 hm2)
  rw [heq] at hInMa
  exact not_mem_both_of_inter_empty hdisjAS hInMa (hstk ms hms off hoffLo hoffHi)
#assert_std3 stackScrDisjoint_of_arena_sep

public theorem conforming_arg_taintVal {M : NativeMachine} {img : CodeImage} {baseAddr ra : Int64}
    {abi : NativeAbi} {ins₁ ins₂ : NativeInputs}
    {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    {s₁ s₂ : M.abi.T.mach.MData} {R₁ R₂ : Mem 64 → Prop} {sp₀ : BitVec 64}
    (hconf₁ : ConformingCall M img baseAddr abi ins₁ inBufs₁ scrBufs s₁ ra maxNativeStack R₁)
    (hconf₂ : ConformingCall M img baseAddr abi ins₂ inBufs₂ scrBufs s₂ ra maxNativeStack R₂)
    (hlay : SameBufLayout inBufs₁ inBufs₂) (i : Nat) (h6 : i < 6) :
    TaintVal sp₀ (scrBufs.map Prod.fst) ra (nativeArgTaint abi i)
      (M.abi.argAt ⟨i, h6⟩ s₁) (M.abi.argAt ⟨i, h6⟩ s₂) := by
  by_cases hi : i < abi.args.size
  · exact evalNativeArg_taintVal hlay hconf₁.matches_scratch.1 hconf₁.abi_wf hi
      (hconf₁.args_in i hi h6) (hconf₂.args_in i hi h6)
  · have hnone : abi.args[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hi)
    dsimp only [nativeArgTaint]; rw [hnone]; trivial
#assert_std3 conforming_arg_taintVal

public theorem conforming_mem_domEq {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    {StackPred R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hlay : SameBufLayout inBufs₁ inBufs₂)
    (hstk : ∀ a b, StackPred a → StackPred b → MemDomEq a b)
    (hRdom : ∀ a b, R₁ a → R₂ b → MemDomEq a b)
    (hm₁ : ((arenaMem inBufs₁ ⋆ arenaMem scrBufs) ⋆ StackPred ⋆ R₁) m₁)
    (hm₂ : ((arenaMem inBufs₂ ⋆ arenaMem scrBufs) ⋆ StackPred ⋆ R₂) m₂) :
    MemDomEq m₁ m₂ :=
  sep_domEq
    (fun _ _ => sep_domEq
      (fun _ _ => sep_domEq
        (fun _ _ h1 h2 => arenaMem_domEq_of_sameLayout hlay h1 h2)
        (fun _ _ h1 h2 => arenaMem_domEq_of_sameLayout rfl h1 h2))
      hstk)
    hRdom hm₁ hm₂
#assert_std3 conforming_mem_domEq

public theorem stepsCT_exists_of_returnPost {M : NativeMachine}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {stepCT : CodeImage → Int64 → M.abi.T.mach.State → LeakTrace → M.abi.T.mach.State → Prop}
    {img : CodeImage} {baseAddr ra : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : M.abi.T.mach.MData} {R : Mem 64 → Prop}
    {post : NativePost} {bound off : Nat}
    (hle : bound ≤ maxNativeStack) (hM : maxNativeStack < 2 ^ 64)
    (hconf : ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R)
    (hstepEx : ∀ {st Q}, step1 img baseAddr st Q → ∃ tr st', stepCT img baseAddr st tr st' ∧ Q st')
    (hsoundAtRa : ∀ {st} {P : M.abi.T.mach.State → Prop},
      Eventually (step1 img baseAddr) (fun s' => (M.addrEq ▸ M.abi.T.mach.pc s') = ra ∧ P s') st →
      (M.addrEq ▸ M.abi.T.mach.pc st) = ra → P st)
    (hPcEq : ∀ st, M.abi.T.mach.pc st = M.toAddr ra ↔ (M.addrEq ▸ M.abi.T.mach.pc st) = ra)
    (hevOf : ∀ R', ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R' →
      Eventually (step1 img baseAddr)
        (ReturnPost M s ra bound R' scrBufs abi.outs (post ins))
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off)))) :
    ∃ tr st',
      StepsCT (fun st => M.addrEq ▸ M.abi.T.mach.pc st) (stepCT img baseAddr) ra
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) tr st' ∧
      ∃ outs : NativeOutputs,
        ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs outs ∧
        post ins ⟨M.abi.retGpr (M.abi.T.mach.data st'), outs⟩ := by
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := eventually_weaken _ _ _ _
    (fun st hr => And.intro ((hPcEq st).mp hr.1) hr.2.2.2.1) (hevOf R' hconfB)
  exact stepsCT_exists_of_eventually hstepEx hsoundAtRa hev
#assert_std3 stepsCT_exists_of_returnPost

public theorem loadInt_option_lockstep {Eff : Type _} {P₁ P₂ : Eff → Prop}
    {m₁ m₂ : Mem 64} {addr : BitVec 64} {w : Nat} {fail₁ fail₂ : Eff} {k₁ k₂ : Int → Eff}
    (h₁ : P₁ (match Mem.loadInt m₁ addr w with | some i => k₁ i | none => fail₁))
    (h₂ : P₂ (match Mem.loadInt m₂ addr w with | some i => k₂ i | none => fail₂))
    (hf₁ : ¬ P₁ fail₁) (hf₂ : ¬ P₂ fail₂) :
    ∃ i₁ i₂ : Int,
      Mem.loadInt m₁ addr w = some i₁ ∧ Mem.loadInt m₂ addr w = some i₂ ∧
      P₁ (k₁ i₁) ∧ P₂ (k₂ i₂) := by
  cases hl₁ : Mem.loadInt m₁ addr w with
  | none => rw [hl₁] at h₁; exact absurd h₁ hf₁
  | some i₁ =>
    rw [hl₁] at h₁
    cases hl₂ : Mem.loadInt m₂ addr w with
    | none => rw [hl₂] at h₂; exact absurd h₂ hf₂
    | some i₂ => rw [hl₂] at h₂; exact ⟨i₁, i₂, rfl, rfl, h₁, h₂⟩

public theorem checkWriteMem_scrPtr_gen {Env : Type} {topHi : Int} {spTop sp₀ : BitVec 64}
    {depthOff : Int} {scrBufs : List (BitVec 64 × List UInt8)} {curRa : Int64}
    {frameBound bytes idx : Nat} {off : Int64} {addr : BitVec 64} {v₁ v₂ : Int}
    {m₁ m₂ : Mem 64} {slots : List (Int64 × Taint)} {env env' : Env}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint topHi spTop scrBufs)
    (hslotsIn : ∀ p ∈ slots, -(frameBound : Int) ≤ p.1.toInt ∧ p.1.toInt + 8 ≤ topHi)
    (hdom : MemDomEq m₁ m₂)
    (hslots : ∀ o : Int64, SlotEq sp₀ (scrBufs.map Prod.fst) curRa m₁ m₂ o (lookupSlots slots o))
    (haddrTv : TaintVal sp₀ (scrBufs.map Prod.fst) curRa (.scrPtr idx off) addr addr)
    (hl1s : (Mem.loadInt m₁ addr bytes).isSome = true)
    (hl2s : (Mem.loadInt m₂ addr bytes).isSome = true)
    (hchk : (match (scrBufs.map (fun b => b.2.length))[idx]? with
      | some sz => if decide (0 ≤ off.toInt ∧ off.toInt + (bytes : Int) ≤ (sz : Int))
        then some env else none
      | none => none) = some env') :
    env' = env ∧
    MemDomEq (Mem.storeInt m₁ addr bytes v₁) (Mem.storeInt m₂ addr bytes v₂) ∧
    (∀ o : Int64, SlotEq sp₀ (scrBufs.map Prod.fst) curRa
      (Mem.storeInt m₁ addr bytes v₁) (Mem.storeInt m₂ addr bytes v₂) o (lookupSlots slots o)) ∧
    CallerStackPres topHi spTop depthOff m₁ m₂
      (Mem.storeInt m₁ addr bytes v₁) (Mem.storeInt m₂ addr bytes v₂) := by
  cases hsz : (scrBufs.map (fun b => b.2.length))[idx]? with
  | none => rw [hsz] at hchk; cases hchk
  | some sz =>
    rw [hsz] at hchk; dsimp only at hchk
    by_cases hoff : 0 ≤ off.toInt ∧ off.toInt + (bytes : Int) ≤ (sz : Int)
    · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
      subst hchk
      exact ⟨rfl, store_scrPtr_preserves_mem hspEq hdepth hdisjScr hslotsIn hdom hslots hsz hoff
        haddrTv hl1s hl2s⟩
    · rw [decide_eq_false hoff] at hchk; cases hchk

public theorem slotEq_of_call_callerStackPres {topHi : Int} {spTop sp₀ : BitVec 64}
    {depthOff dLo : Int} {scrBases : List (BitVec 64)} {curRa : Int64}
    {slots : List (Int64 × Taint)} {m₁ m₂ r₁ r₂ : Mem 64}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff) (hdHi : depthOff ≤ 0)
    (hslotsBound : ∀ q ∈ slots, dLo ≤ depthOff + q.1.toInt ∧ q.1.toInt + 8 ≤ topHi)
    (hslotOld : ∀ sOff : Int64, (∃ q ∈ slots, q.1 = sOff) →
      SlotEq sp₀ scrBases curRa m₁ m₂ sOff (lookupSlots slots sOff))
    (hretPres : CallerStackPres topHi spTop dLo m₁ m₂ r₁ r₂) :
    ∀ sOff : Int64, SlotEq sp₀ scrBases curRa r₁ r₂ sOff (lookupSlots slots sOff) := by
  intro sOff hp
  have hmem : ∃ q ∈ slots, q.1 = sOff := by
    unfold lookupSlots at hp
    cases hf : slots.find? (fun p => p.1 == sOff) with
    | none => rw [hf] at hp; cases hp
    | some q => exact ⟨q, List.mem_of_find?_eq_some hf,
        beq_iff_eq.mp (List.find?_some (p := fun z : Int64 × Taint => z.1 == sOff) hf)⟩
  obtain ⟨q, hqMem, hqEq⟩ := hmem
  have hb := hslotsBound q hqMem; rw [hqEq] at hb
  obtain ⟨j1, j2, hj1, hj2, htv⟩ := hslotOld sOff ⟨q, hqMem, hqEq⟩ hp
  rw [loadInt_eq_of_callerStackPres (topHi := topHi) hspEq hdHi (dLo := dLo) hb.1 hb.2
    (fun k a ha1 ha2 hk => (hretPres k a ha1 ha2 hk).1),
    loadInt_eq_of_callerStackPres (topHi := topHi) hspEq hdHi (dLo := dLo) hb.1 hb.2
    (fun k a ha1 ha2 hk => (hretPres k a ha1 ha2 hk).2)]
  exact ⟨j1, j2, hj1, hj2, htv⟩

/-! ## 7. Arch-Parametric Decidable Checker (`CtCheckCfg`) & Whole-Program Soundness -/

/-- Pure computable ISA configuration for the arch-parametric constant-time checker & inference. -/
public structure CtCheckCfg (Instr Const Env : Type) where
  dirClean : Kraken.Directive Instr Const → Bool
  slots : Env → List (Int64 × Taint)
  slotInFrame : Nat → Int64 → Bool
  le : Env → Env → Bool
  leRegsOnly : Env → Env → Bool
  join : Env → Env → Env
  checkInstr : List Nat → Nat → Env → Instr → Option (InstrStepResultGen Env)
  postCallEnv : Env → Env → Env
  checkCall : CtFnSpecGen Env → CtFnSpecGen Env → Int64 → Env → Bool

section CtCheck
variable {Instr Const Env : Type}

@[expose] public def isLabelDirGen (lbl : Kraken.Label) : Kraken.Directive Instr Const → Bool
  | .label l => l == lbl
  | _ => false

@[expose] public def findLabelIdxGen (prog : List (Kraken.Directive Instr Const))
    (lbl : Kraken.Label) : Option Nat := prog.findIdx? (isLabelDirGen lbl)

@[expose] public def checkWalkGen (cfg : CtCheckCfg Instr Const Env)
    (scrSizes : List Nat) (fns : List (CtFnSpecGen Env)) (fn : CtFnSpecGen Env)
    (prog : List (Kraken.Directive Instr Const)) (k : Nat) (env : Env) : Bool :=
  if _hk : k < prog.length then
    match prog[k] with
    | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => false
    | .label lbl =>
      match fn.lookupInv lbl with
      | some invEnv => cfg.le env invEnv
      | none => checkWalkGen cfg scrSizes fns fn prog (k + 1) env
    | .instr ins =>
      match cfg.checkInstr scrSizes fn.frameBound env ins with
      | none => false
      | some (.fall env') => checkWalkGen cfg scrSizes fns fn prog (k + 1) env'
      | some (.jump tgt env') =>
        match fn.lookupInv tgt with | some invEnv => cfg.le env' invEnv | none => false
      | some (.branch tgt envT envF) =>
        match fn.lookupInv tgt with
        | some invEnv => cfg.le envT invEnv && checkWalkGen cfg scrSizes fns fn prog (k + 1) envF
        | none => false
      | some (.call callee spOff envBefore) =>
        match fns.find? (fun f => f.name == callee) with
        | none => false
        | some calSpec =>
          cfg.checkCall fn calSpec spOff envBefore &&
          checkWalkGen cfg scrSizes fns fn prog (k + 1) (cfg.postCallEnv envBefore calSpec.postEnv)
      | some (.callInd spOff envBefore) =>
        match fn.indTargets with
        | [] => false
        | t0 :: ts =>
          match (t0 :: ts).mapM (fun nm => fns.find? (fun f => f.name == nm)) with
          | none => false
          | some [] => false
          | some (c0 :: cs) =>
            let postAfter := cs.foldl
              (fun acc c => cfg.join acc (cfg.postCallEnv envBefore c.postEnv))
              (cfg.postCallEnv envBefore c0.postEnv)
            (c0 :: cs).all (fun calSpec =>
              cfg.checkCall fn calSpec spOff envBefore &&
              cfg.le (cfg.postCallEnv envBefore calSpec.postEnv) postAfter) &&
            (cfg.slots postAfter).all (fun p => cfg.slotInFrame fn.frameBound p.1) &&
            checkWalkGen cfg scrSizes fns fn prog (k + 1) postAfter
      | some (.ret envAtRet) => cfg.leRegsOnly envAtRet fn.postEnv
  else false
termination_by prog.length - k
decreasing_by all_goals omega

@[expose] public def checkFnEntriesGen (cfg : CtCheckCfg Instr Const Env)
    (scrSizes : List Nat) (fns : List (CtFnSpecGen Env))
    (prog : List (Kraken.Directive Instr Const)) (fn : CtFnSpecGen Env) :
    List (Kraken.Label × Env) → Bool
  | [] => true
  | (lbl, startEnv) :: rest =>
    (match findLabelIdxGen prog lbl with
     | some k =>
       (cfg.slots startEnv).all (fun p => cfg.slotInFrame fn.frameBound p.1) &&
       checkWalkGen cfg scrSizes fns fn prog (k + 1) startEnv
     | none => false) &&
    checkFnEntriesGen cfg scrSizes fns prog fn rest

private theorem checkFnEntriesGen_eq_all (cfg : CtCheckCfg Instr Const Env)
    (scrSizes : List Nat) (fns : List (CtFnSpecGen Env))
    (prog : List (Kraken.Directive Instr Const)) (fn : CtFnSpecGen Env) :
    ∀ es, checkFnEntriesGen cfg scrSizes fns prog fn es =
      es.all (fun (lbl, startEnv) =>
        match findLabelIdxGen prog lbl with
        | some k =>
          (cfg.slots startEnv).all (fun p => cfg.slotInFrame fn.frameBound p.1) &&
          checkWalkGen cfg scrSizes fns fn prog (k + 1) startEnv
        | none => false)
  | [] => rfl
  | _ :: rest => by
    simp only [checkFnEntriesGen, List.all_cons, checkFnEntriesGen_eq_all cfg scrSizes fns prog fn]

@[expose] public def checkFnGen (cfg : CtCheckCfg Instr Const Env)
    (scrSizes : List Nat) (fns : List (CtFnSpecGen Env))
    (prog : List (Kraken.Directive Instr Const)) (fn : CtFnSpecGen Env) : Bool :=
  decide (fn.frameBound ≤ maxNativeStack) &&
  checkFnEntriesGen cfg scrSizes fns prog fn ((fn.name, fn.entryEnv) :: fn.inv)

/-- Whole-program constant-time checker permitting verified public-target indirect calls
listed in each function's `indTargets`. -/
@[expose] public def ctCheckProgIndGen (cfg : CtCheckCfg Instr Const Env)
    (scrSizes : List Nat) (fns : List (CtFnSpecGen Env))
    (prog : List (Kraken.Directive Instr Const)) : Bool :=
  prog.all cfg.dirClean && fns.all (checkFnGen cfg scrSizes fns prog)

/-- Whole-program constant-time checker for direct-call programs (`indTargets = []`). -/
@[expose] public def ctCheckProgGen (cfg : CtCheckCfg Instr Const Env)
    (scrSizes : List Nat) (fns : List (CtFnSpecGen Env))
    (prog : List (Kraken.Directive Instr Const)) : Bool :=
  fns.all (fun f => f.indTargets.isEmpty) && ctCheckProgIndGen cfg scrSizes fns prog

@[expose] public def mergeLabelEnvGen (join : Env → Env → Env)
    (inv : List (Kraken.Label × Env)) (lbl : Kraken.Label) (e : Env) :
    List (Kraken.Label × Env) :=
  match inv with
  | [] => [(lbl, e)]
  | (l, old) :: rest =>
    if l == lbl then (l, join old e) :: rest
    else (l, old) :: mergeLabelEnvGen join rest lbl e

@[expose] public def inferWalkAuxGen (cfg : CtCheckCfg Instr Const Env)
    (scrSizes : List Nat) (fns : List (CtFnSpecGen Env)) (frameBound : Nat)
    (prog : List (Kraken.Directive Instr Const)) :
    Nat → Nat → Env → List (Kraken.Label × Env) → List (Kraken.Label × Env)
  | 0, _, _, inv => inv
  | fuel + 1, k, env, inv =>
    match prog[k]? with
    | none | some (.byteArray _) | some (.word _ _)
    | some (.align _ _) | some (.nop _) | some (.nops _) => inv
    | some (.label lbl) =>
      if inv.any (fun p => p.1 == lbl) then mergeLabelEnvGen cfg.join inv lbl env
      else inferWalkAuxGen cfg scrSizes fns frameBound prog fuel (k + 1) env inv
    | some (.instr ins) =>
      match cfg.checkInstr scrSizes frameBound env ins with
      | none | some (.ret _) => inv
      | some (.fall env') => inferWalkAuxGen cfg scrSizes fns frameBound prog fuel (k + 1) env' inv
      | some (.jump tgt env') => mergeLabelEnvGen cfg.join inv tgt env'
      | some (.branch tgt envT envF) =>
        inferWalkAuxGen cfg scrSizes fns frameBound prog fuel (k + 1) envF
          (mergeLabelEnvGen cfg.join inv tgt envT)
      | some (.call callee _ envBefore) =>
        match fns.find? (fun f => f.name == callee) with
        | none => inv
        | some calSpec =>
          inferWalkAuxGen cfg scrSizes fns frameBound prog fuel (k + 1)
            (cfg.postCallEnv envBefore calSpec.postEnv) inv
      | some (.callInd _ _) => inv

@[expose] public def inferCtFnSpecGen (cfg : CtCheckCfg Instr Const Env)
    (scrSizes : List Nat) (callees : List (CtFnSpecGen Env))
    (prog : List (Kraken.Directive Instr Const)) (name : Kraken.Label) (entryEnv postEnv : Env)
    (frameBound : Nat := 256) (passes : Nat := 4) : CtFnSpecGen Env :=
  let stepPass (inv : List (Kraken.Label × Env)) :=
    ((name, entryEnv) :: inv).foldl (fun acc (lbl, startEnv) =>
      match findLabelIdxGen prog lbl with
      | some k => inferWalkAuxGen cfg scrSizes callees frameBound prog prog.length (k + 1)
          startEnv acc
      | none => acc) inv
  { name, entryEnv, postEnv, frameBound,
    inv := (List.range passes).foldl (fun acc _ => stepPass acc) [] }

public theorem prefix_getElem? {α : Type} {xs ys : List α} (h : xs <+: ys) {k : Nat} {x : α}
    (hk : xs[k]? = some x) : ys[k]? = some x := by
  rcases h with ⟨t, rfl⟩
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]

public theorem findLabelIdxGen_getElem? {prog : List (Kraken.Directive Instr Const)}
    {lbl : Kraken.Label} {j : Nat} (hf : findLabelIdxGen prog lbl = some j) :
    prog[j]? = some (.label lbl) := by
  unfold findLabelIdxGen at hf
  have ⟨hlt, hpred, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
  rw [List.getElem?_eq_getElem hlt]
  cases hd : prog[j] with
  | label l =>
    rw [hd] at hpred; dsimp only [isLabelDirGen] at hpred
    have hl := beq_iff_eq.mp hpred; subst hl; rfl
  | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => rw [hd] at hpred; cases hpred

end CtCheck

/-- Data/predicate fields for the arch-parametric CT soundness interface. Kept separate from
`CtCheckSound : Prop` so Lean emits zero `noConfusion`/`injEq`/`sizeOf` boilerplate for the proof
axioms. -/
public structure CtCheckOps (Instr Const Env State Data Host : Type) where
  pc : State → Int64
  data : State → Data
  dmem : Data → Mem 64
  mkState : Data → Int64 → State
  stepCT : CodeImage → Int64 → State → LeakTrace → State → Prop
  LowEq : BitVec 64 → List (BitVec 64) → Int64 → Env → Data → Data → Prop
  RetPost : BitVec 64 → List (BitVec 64) → Int64 → Env → Data → Data → Prop
  CodeLoaded : CodeImage → Int64 → Host → Prop
  ProgClean : CodeImage → Host → Prop
  progOf : Host → List (Kraken.Directive Instr Const)
  addrOf : Host → Nat → Int64
  labelOf : Host → Kraken.Label → Int64

/-- Single-step soundness obligation for an arch-parametric CT checker (kept as a named `def` so
`CtCheckSound`'s recursor/casesOn do not repeat the 5-arm match term). -/
@[expose] public def CtCheckStepSound {Instr Const Env State Data Host : Type} (topHi : Int)
    (cfg : CtCheckCfg Instr Const Env)
    (O : CtCheckOps Instr Const Env State Data Host) : Prop :=
  ∀ {img baseAddr} {h : Host} {k : Nat} {ins : Instr} {env : Env}
      {res : InstrStepResultGen Env} {spTop sp₀ : BitVec 64} {depthOff : Int}
      {scrBufs : List (BitVec 64 × List UInt8)} {curRa : Int64} {frameBound : Nat}
      {st₁ st₂ st₁' st₂' : State} {tr₁ tr₂ : LeakTrace},
    O.CodeLoaded img baseAddr h → O.ProgClean img h →
    (O.progOf h)[k]? = some (Kraken.Directive.instr ins) →
    O.pc st₁ = O.addrOf h k → O.pc st₂ = O.addrOf h k →
    sp₀ = spTop + BitVec.ofInt 64 depthOff →
    (-(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0) →
    StackScrDisjoint topHi spTop scrBufs →
    (∀ q ∈ cfg.slots env, cfg.slotInFrame frameBound q.1 = true) →
    O.LowEq sp₀ (scrBufs.map Prod.fst) curRa env (O.data st₁) (O.data st₂) →
    cfg.checkInstr (scrBufs.map (fun b => b.2.length)) frameBound env ins = some res →
    O.stepCT img baseAddr st₁ tr₁ st₁' → O.stepCT img baseAddr st₂ tr₂ st₂' →
    tr₁ = tr₂ ∧
    match res with
    | .fall env' =>
        O.pc st₁' = O.addrOf h (k + 1) ∧ O.pc st₂' = O.addrOf h (k + 1) ∧
        O.LowEq sp₀ (scrBufs.map Prod.fst) curRa env' (O.data st₁') (O.data st₂') ∧
        (∀ q ∈ cfg.slots env', cfg.slotInFrame frameBound q.1 = true) ∧
        CallerStackPres topHi spTop depthOff (O.dmem (O.data st₁)) (O.dmem (O.data st₂))
          (O.dmem (O.data st₁')) (O.dmem (O.data st₂'))
    | .jump tgt env' =>
        O.pc st₁' = O.labelOf h tgt ∧ O.pc st₂' = O.labelOf h tgt ∧
        O.LowEq sp₀ (scrBufs.map Prod.fst) curRa env' (O.data st₁') (O.data st₂') ∧
        (∀ q ∈ cfg.slots env', cfg.slotInFrame frameBound q.1 = true) ∧
        CallerStackPres topHi spTop depthOff (O.dmem (O.data st₁)) (O.dmem (O.data st₂))
          (O.dmem (O.data st₁')) (O.dmem (O.data st₂'))
    | .branch tgt envT envF =>
        ((O.pc st₁' = O.labelOf h tgt ∧ O.pc st₂' = O.labelOf h tgt ∧
          O.LowEq sp₀ (scrBufs.map Prod.fst) curRa envT (O.data st₁') (O.data st₂')) ∨
         (O.pc st₁' = O.addrOf h (k + 1) ∧ O.pc st₂' = O.addrOf h (k + 1) ∧
          O.LowEq sp₀ (scrBufs.map Prod.fst) curRa envF (O.data st₁') (O.data st₂') ∧
          (∀ q ∈ cfg.slots envF, cfg.slotInFrame frameBound q.1 = true))) ∧
        CallerStackPres topHi spTop depthOff (O.dmem (O.data st₁)) (O.dmem (O.data st₂))
          (O.dmem (O.data st₁')) (O.dmem (O.data st₂'))
    | .ret envAtRet =>
        O.pc st₁' = curRa ∧ O.pc st₂' = curRa ∧
        (∀ postEnv, cfg.leRegsOnly envAtRet postEnv = true →
          O.RetPost sp₀ (scrBufs.map Prod.fst) curRa postEnv (O.data st₁') (O.data st₂')) ∧
        CallerStackPres topHi spTop depthOff (O.dmem (O.data st₁)) (O.dmem (O.data st₂))
          (O.dmem (O.data st₁')) (O.dmem (O.data st₂'))
    | .call callee spOff envBefore =>
        ∀ (fn calSpec : CtFnSpecGen Env),
          cfg.checkCall fn calSpec spOff envBefore = true →
          fn.frameBound = frameBound →
          (-(maxNativeStack : Int) + (calSpec.frameBound : Int) ≤ depthOff + spOff.toInt ∧
            depthOff + spOff.toInt ≤ 0) ∧
          O.pc st₁' = O.labelOf h callee ∧ O.pc st₂' = O.labelOf h callee ∧
          O.LowEq (sp₀ + spOff.toBitVec) (scrBufs.map Prod.fst) (O.addrOf h (k + 1))
            calSpec.entryEnv (O.data st₁') (O.data st₂') ∧
          (∀ q ∈ cfg.slots (cfg.postCallEnv envBefore calSpec.postEnv),
            cfg.slotInFrame frameBound q.1 = true) ∧
          (∀ ret₁ ret₂ : Data,
            O.RetPost (sp₀ + spOff.toBitVec) (scrBufs.map Prod.fst) (O.addrOf h (k + 1))
              calSpec.postEnv ret₁ ret₂ →
            CallerStackPres topHi spTop (depthOff + spOff.toInt)
              (O.dmem (O.data st₁')) (O.dmem (O.data st₂')) (O.dmem ret₁) (O.dmem ret₂) →
            O.LowEq sp₀ (scrBufs.map Prod.fst) curRa
              (cfg.postCallEnv envBefore calSpec.postEnv) ret₁ ret₂ ∧
            CallerStackPres topHi spTop depthOff
              (O.dmem (O.data st₁)) (O.dmem (O.data st₂)) (O.dmem ret₁) (O.dmem ret₂))
    | .callInd spOff envBefore =>
        O.pc st₁' = O.pc st₂' ∧
        ∀ (fn calSpec : CtFnSpecGen Env),
          cfg.checkCall fn calSpec spOff envBefore = true →
          fn.frameBound = frameBound →
          (-(maxNativeStack : Int) + (calSpec.frameBound : Int) ≤ depthOff + spOff.toInt ∧
            depthOff + spOff.toInt ≤ 0) ∧
          O.LowEq (sp₀ + spOff.toBitVec) (scrBufs.map Prod.fst) (O.addrOf h (k + 1))
            calSpec.entryEnv (O.data st₁') (O.data st₂') ∧
          (∀ ret₁ ret₂ : Data,
            O.RetPost (sp₀ + spOff.toBitVec) (scrBufs.map Prod.fst) (O.addrOf h (k + 1))
              calSpec.postEnv ret₁ ret₂ →
            CallerStackPres topHi spTop (depthOff + spOff.toInt)
              (O.dmem (O.data st₁')) (O.dmem (O.data st₂')) (O.dmem ret₁) (O.dmem ret₂) →
            O.LowEq sp₀ (scrBufs.map Prod.fst) curRa
              (cfg.postCallEnv envBefore calSpec.postEnv) ret₁ ret₂ ∧
            CallerStackPres topHi spTop depthOff
              (O.dmem (O.data st₁)) (O.dmem (O.data st₂)) (O.dmem ret₁) (O.dmem ret₂))

/-- Proof axioms (`Prop`) bundling an architecture's single-step CT lemma and host-layout facts
for the shared multi-step strong induction `ctCheckWalk_sound_gen`. -/
public structure CtCheckSound {Instr Const Env State Data Host : Type} (topHi : Int)
    (cfg : CtCheckCfg Instr Const Env)
    (O : CtCheckOps Instr Const Env State Data Host) : Prop where
  hPcMk : ∀ d p, O.pc (O.mkState d p) = p
  hDataMk : ∀ d p, O.data (O.mkState d p) = d
  hLowEqMono : ∀ {sp₀ scrBases curRa e₁ e₂ d₁ d₂},
    cfg.le e₁ e₂ = true → O.LowEq sp₀ scrBases curRa e₁ d₁ d₂ →
    O.LowEq sp₀ scrBases curRa e₂ d₁ d₂
  hLabelsUnique : ∀ {img baseAddr} {h : Host} {i j : Nat} {lbl : Kraken.Label},
    O.CodeLoaded img baseAddr h →
    (O.progOf h)[i]? = some (Kraken.Directive.label lbl) →
    (O.progOf h)[j]? = some (Kraken.Directive.label lbl) → i = j
  hLabelAddr : ∀ {img baseAddr} {h : Host} {lbl : Kraken.Label} {j : Nat},
    O.CodeLoaded img baseAddr h → (O.progOf h)[j]? = some (Kraken.Directive.label lbl) →
    O.labelOf h lbl = O.addrOf h (j + 1)
  hAddrSuccLabel : ∀ {img baseAddr} {h : Host} {k : Nat} {lbl : Kraken.Label},
    O.CodeLoaded img baseAddr h → (O.progOf h)[k]? = some (Kraken.Directive.label lbl) →
    O.addrOf h (k + 1) = O.addrOf h k
  hAddrNeRa : ∀ {img baseAddr ra} {h : Host} {k : Nat} {ins : Instr},
    O.CodeLoaded img baseAddr h → RaOutsideImage baseAddr img.text.size ra →
    (O.progOf h)[k]? = some (Kraken.Directive.instr ins) → O.addrOf h k ≠ ra
  hEntryAddr : ∀ {img baseAddr} {h : Host} {lbl : Kraken.Label} {off k : Nat},
    O.CodeLoaded img baseAddr h → img.entry? lbl = some off →
    (O.progOf h)[k]? = some (Kraken.Directive.label lbl) →
    baseAddr + Int64.ofNat off = O.addrOf h (k + 1)
  hStep : CtCheckStepSound topHi cfg O

section CtSound
variable {Instr Const Env State Data Host : Type} {topHi : Int} {cfg : CtCheckCfg Instr Const Env}
  {O : CtCheckOps Instr Const Env State Data Host}

private theorem mapM_find?_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, _, hm => nomatch hm
  | x0 :: xs, ys, hm, x, hx => by
    simp only [List.mapM_cons, bind, Option.bind, pure] at hm
    cases hfx : f x0 with
    | none => rw [hfx] at hm; cases hm
    | some y0 =>
      rw [hfx] at hm
      cases hrest : xs.mapM f with
      | none => rw [hrest] at hm; cases hm
      | some ys' =>
        rw [hrest] at hm; cases hm
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨y0, List.mem_cons_self, hfx⟩
        · obtain ⟨y, hy, hfy⟩ := mapM_find?_mem hrest x hx'
          exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

/-- Per-step indirect-call target discipline on an actual execution step `(st, st')`: whenever `st`
is at an indirect call checked under `fn ∈ fns` (with non-empty `fn.indTargets`), the dynamic
target `O.pc st'` lands on the entry label of some `tgt ∈ fn.indTargets`. Because this predicate is
attached to each concrete step along an executed trace (`StepsCTInd`), it holds constructively on
concrete executions (unlike a universal quantification over all states at the `callInd` PC). -/
@[expose] public def IndTargetStepValid {Instr Const Env State Data Host : Type}
    (cfg : CtCheckCfg Instr Const Env)
    (O : CtCheckOps Instr Const Env State Data Host) (h : Host)
    (code : List (Kraken.Directive Instr Const)) (scrSizes : List Nat)
    (fns : List (CtFnSpecGen Env)) (st st' : State) : Prop :=
  ∀ fn ∈ fns, ∀ k ins env spOff envBefore,
    code[k]? = some (.instr ins) →
    O.pc st = O.addrOf h k →
    cfg.checkInstr scrSizes fn.frameBound env ins = some (.callInd spOff envBefore) →
    fn.indTargets ≠ [] →
    ∃ tgt ∈ fn.indTargets, O.pc st' = O.labelOf h tgt

/-- Single leakage-instrumented execution step obeying `IndTargetStepValid` on indirect calls. -/
@[expose] public def stepCTInd {Instr Const Env State Data Host : Type}
    (cfg : CtCheckCfg Instr Const Env)
    (O : CtCheckOps Instr Const Env State Data Host)
    (img : CodeImage) (baseAddr : Int64) (h : Host)
    (code : List (Kraken.Directive Instr Const)) (scrSizes : List Nat)
    (fns : List (CtFnSpecGen Env)) (st : State) (tr : LeakTrace) (st' : State) : Prop :=
  O.stepCT img baseAddr st tr st' ∧ IndTargetStepValid cfg O h code scrSizes fns st st'

/-- Multi-step leakage-instrumented execution where every dynamically executed indirect call step
lands on a declared target in `fn.indTargets`. -/
public abbrev StepsCTInd {Instr Const Env State Data Host : Type}
    (cfg : CtCheckCfg Instr Const Env)
    (O : CtCheckOps Instr Const Env State Data Host)
    (img : CodeImage) (baseAddr : Int64) (h : Host)
    (code : List (Kraken.Directive Instr Const)) (scrSizes : List Nat)
    (fns : List (CtFnSpecGen Env)) (ra : Int64) : State → LeakTrace → State → Prop :=
  StepsCT O.pc (stepCTInd cfg O img baseAddr h code scrSizes fns) ra

/-- Step-counted `StepsCTInd` for well-founded induction across nested calls and loops. -/
public abbrev StepsCTNInd {Instr Const Env State Data Host : Type}
    (cfg : CtCheckCfg Instr Const Env)
    (O : CtCheckOps Instr Const Env State Data Host)
    (img : CodeImage) (baseAddr : Int64) (h : Host)
    (code : List (Kraken.Directive Instr Const)) (scrSizes : List Nat)
    (fns : List (CtFnSpecGen Env)) (ra : Int64) : Nat → State → LeakTrace → State → Prop :=
  StepsCTN O.pc (stepCTInd cfg O img baseAddr h code scrSizes fns) ra

/-- Every `StepsCTInd` trace projects directly to a plain `StepsCT` trace on `O.stepCT`. -/
public theorem StepsCTInd.toStepsCT {Instr Const Env State Data Host : Type}
    {cfg : CtCheckCfg Instr Const Env} {O : CtCheckOps Instr Const Env State Data Host}
    {img : CodeImage} {baseAddr ra : Int64} {h : Host}
    {code : List (Kraken.Directive Instr Const)} {scrSizes : List Nat}
    {fns : List (CtFnSpecGen Env)} {st st' : State} {tr : LeakTrace}
    (hs : StepsCTInd cfg O img baseAddr h code scrSizes fns ra st tr st') :
    StepsCT O.pc (O.stepCT img baseAddr) ra st tr st' :=
  StepsCT.mono (fun hst => hst.1) hs

/-- Lift any `StepsCT` trace to `StepsCTInd` using a trace invariant `Inv` preserved by every step
that guarantees `IndTargetStepValid` on each executed step. -/
public theorem StepsCT.toStepsCTInd_of_inv {Instr Const Env State Data Host : Type}
    {cfg : CtCheckCfg Instr Const Env} {O : CtCheckOps Instr Const Env State Data Host}
    {img : CodeImage} {baseAddr ra : Int64} {h : Host}
    {code : List (Kraken.Directive Instr Const)} {scrSizes : List Nat}
    {fns : List (CtFnSpecGen Env)}
    (Inv : State → Prop)
    (hstepInv : ∀ {st tr st'}, Inv st → O.stepCT img baseAddr st tr st' →
      Inv st' ∧ IndTargetStepValid cfg O h code scrSizes fns st st')
    {st₀ st' : State} {tr : LeakTrace}
    (hinv₀ : Inv st₀)
    (hsteps : StepsCT O.pc (O.stepCT img baseAddr) ra st₀ tr st') :
    StepsCTInd cfg O img baseAddr h code scrSizes fns ra st₀ tr st' := by
  induction hsteps with
  | refl hpc => exact .refl hpc
  | step hne hs _ ih =>
    obtain ⟨hinv1, hind1⟩ := hstepInv hinv₀ hs
    exact .step hne ⟨hs, hind1⟩ (ih hinv1)
#assert_std3 StepsCT.toStepsCTInd_of_inv

/-- Arch-parametric multi-step constant-time lockstep theorem across loops, branches, direct calls,
and public-target indirect calls (strong induction on `(len, code.length - k)`). -/
public theorem ctCheckWalk_sound_ind_gen
    (A : CtCheckSound topHi cfg O)
    {img : CodeImage} {baseAddr topRa : Int64} {h : Host}
    {code : List (Kraken.Directive Instr Const)} {scrBufs : List (BitVec 64 × List UInt8)}
    {fns : List (CtFnSpecGen Env)} {spTop : BitVec 64}
    (hpref : code <+: O.progOf h) (hload : O.CodeLoaded img baseAddr h) (hclean : O.ProgClean img h)
    (hraOut : RaOutsideImage baseAddr img.text.size topRa)
    (hdisjScr : StackScrDisjoint topHi spTop scrBufs)
    (hct : ctCheckProgIndGen cfg (scrBufs.map (fun b => b.2.length)) fns code = true) :
    ∀ (len rem : Nat) (fn : CtFnSpecGen Env) (k : Nat) (env : Env)
      (sp₀ : BitVec 64) (depthOff : Int) (curRa : Int64)
      (st₁ st₂ st₁' st₂' : State) (tr₁ tr₂ : LeakTrace),
      code.length - k = rem → fn ∈ fns →
      checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns fn code k env = true →
      O.pc st₁ = O.addrOf h k → O.pc st₂ = O.addrOf h k →
      sp₀ = spTop + BitVec.ofInt 64 depthOff →
      (-(maxNativeStack : Int) + (fn.frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0) →
      (∀ q ∈ cfg.slots env, cfg.slotInFrame fn.frameBound q.1 = true) →
      O.LowEq sp₀ (scrBufs.map Prod.fst) curRa env (O.data st₁) (O.data st₂) →
      StepsCTNInd cfg O img baseAddr h code (scrBufs.map (fun b => b.2.length)) fns topRa
        len st₁ tr₁ st₁' →
      StepsCT O.pc (O.stepCT img baseAddr) topRa st₂ tr₂ st₂' →
      ∃ (m : Nat) (trPre trSuf₁ trSuf₂ : LeakTrace) (mid₁ mid₂ : State),
        m < len ∧ tr₁ = trPre ++ trSuf₁ ∧ tr₂ = trPre ++ trSuf₂ ∧
        O.pc mid₁ = curRa ∧ O.pc mid₂ = curRa ∧
        O.RetPost sp₀ (scrBufs.map Prod.fst) curRa fn.postEnv (O.data mid₁) (O.data mid₂) ∧
        CallerStackPres topHi spTop depthOff
          (O.dmem (O.data st₁)) (O.dmem (O.data st₂))
          (O.dmem (O.data mid₁)) (O.dmem (O.data mid₂)) ∧
        StepsCTNInd cfg O img baseAddr h code (scrBufs.map (fun b => b.2.length)) fns topRa
          m mid₁ trSuf₁ st₁' ∧
        StepsCT O.pc (O.stepCT img baseAddr) topRa mid₂ trSuf₂ st₂' := by
  have hfnsOk : ∀ f ∈ fns,
      checkFnGen cfg (scrBufs.map (fun b => b.2.length)) fns code f = true := by
    unfold ctCheckProgIndGen at hct; simp only [Bool.and_eq_true, List.all_eq_true] at hct
    exact hct.2
  have hInvOk : ∀ (f : CtFnSpecGen Env) (lbl : Kraken.Label) (invEnv : Env),
      f ∈ fns → f.lookupInv lbl = some invEnv →
      ∃ j, code[j]? = some (.label lbl) ∧
        (∀ p ∈ cfg.slots invEnv, cfg.slotInFrame f.frameBound p.1 = true) ∧
        checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns f code (j + 1) invEnv = true := by
    intro f lbl invEnv hf hlu
    have hcf := hfnsOk f hf; unfold checkFnGen at hcf
    rw [checkFnEntriesGen_eq_all] at hcf
    simp only [Bool.and_eq_true, List.all_eq_true] at hcf; unfold CtFnSpecGen.lookupInv at hlu
    cases hfd : f.inv.find? (fun p => p.1 == lbl) with
    | none => rw [hfd] at hlu; cases hlu
    | some p =>
      rw [hfd] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu
      have hpeq := beq_iff_eq.mp
        (List.find?_some (p := fun q : Kraken.Label × Env => q.1 == lbl) hfd)
      have hchk := hcf.2 p (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfd))
      rw [hpeq, hlu] at hchk
      cases hidx : findLabelIdxGen code lbl with
      | none => rw [hidx] at hchk; cases hchk
      | some j =>
        rw [hidx] at hchk; simp only [Bool.and_eq_true, List.all_eq_true] at hchk
        exact ⟨j, findLabelIdxGen_getElem? hidx, hchk.1, hchk.2⟩
  intro len
  induction len using Nat.strongRecOn with
  | ind len ihLen =>
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ihRem =>
      intro fn k env sp₀ depthOff curRa st₁ st₂ st₁' st₂' tr₁ tr₂
        hrem hfnMem hwalk hpc₁ hpc₂ hspEq hdepth hslotsIn hlow hsteps₁ hsteps₂
      have hwalkStep : checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns fn code k env =
          if hk : k < code.length then
            match code[k] with
            | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => false
            | .label lbl =>
              match fn.lookupInv lbl with
              | some invEnv => cfg.le env invEnv
              | none =>
                checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns fn code (k + 1) env
            | .instr ins =>
              match cfg.checkInstr (scrBufs.map (fun b => b.2.length)) fn.frameBound env ins with
              | none => false
              | some (.fall env') =>
                checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns fn code (k + 1) env'
              | some (.jump tgt env') =>
                match fn.lookupInv tgt with | some invEnv => cfg.le env' invEnv | none => false
              | some (.branch tgt envT envF) =>
                match fn.lookupInv tgt with
                | some invEnv =>
                  cfg.le envT invEnv &&
                  checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns fn code (k + 1) envF
                | none => false
              | some (.call callee spOff envBefore) =>
                match fns.find? (fun f => f.name == callee) with
                | none => false
                | some calSpec =>
                  cfg.checkCall fn calSpec spOff envBefore &&
                  checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns fn code (k + 1)
                    (cfg.postCallEnv envBefore calSpec.postEnv)
              | some (.callInd spOff envBefore) =>
                match fn.indTargets with
                | [] => false
                | t0 :: ts =>
                  match (t0 :: ts).mapM (fun nm => fns.find? (fun f => f.name == nm)) with
                  | none => false
                  | some [] => false
                  | some (c0 :: cs) =>
                    let postAfter := cs.foldl
                      (fun acc c => cfg.join acc (cfg.postCallEnv envBefore c.postEnv))
                      (cfg.postCallEnv envBefore c0.postEnv)
                    (c0 :: cs).all (fun calSpec =>
                      cfg.checkCall fn calSpec spOff envBefore &&
                      cfg.le (cfg.postCallEnv envBefore calSpec.postEnv) postAfter) &&
                    (cfg.slots postAfter).all (fun p => cfg.slotInFrame fn.frameBound p.1) &&
                    checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns fn code (k + 1)
                      postAfter
              | some (.ret envAtRet) => cfg.leRegsOnly envAtRet fn.postEnv
          else false := by
        delta checkWalkGen checkWalkGen._unary; exact WellFounded.Nat.fix_eq _ _ _
      rw [hwalkStep] at hwalk
      by_cases hklt : k < code.length
      · simp only [hklt, ↓reduceDIte] at hwalk
        cases hdk : code[k] with
        | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => rw [hdk] at hwalk; cases hwalk
        | label lbl =>
          rw [hdk] at hwalk; dsimp only at hwalk
          have hpk : code[k]? = some (.label lbl) := by rw [List.getElem?_eq_getElem hklt, hdk]
          have hpkH : (O.progOf h)[k]? = some (.label lbl) := prefix_getElem? hpref hpk
          have haddrSucc := A.hAddrSuccLabel hload hpkH
          cases hlu : fn.lookupInv lbl with
          | none =>
            rw [hlu] at hwalk
            exact ihRem (code.length - (k + 1)) (by omega) fn (k + 1) env sp₀ depthOff curRa
              st₁ st₂ st₁' st₂' tr₁ tr₂ rfl hfnMem hwalk (hpc₁.trans haddrSucc.symm)
              (hpc₂.trans haddrSucc.symm) hspEq hdepth hslotsIn hlow hsteps₁ hsteps₂
          | some invEnv =>
            rw [hlu] at hwalk
            obtain ⟨j, hpj, hinvSlots, hinvWalk⟩ := hInvOk fn lbl invEnv hfnMem hlu
            have hjk : j = k := A.hLabelsUnique hload (prefix_getElem? hpref hpj) hpkH
            subst hjk
            exact ihRem (code.length - (j + 1)) (by omega) fn (j + 1) invEnv sp₀ depthOff curRa
              st₁ st₂ st₁' st₂' tr₁ tr₂ rfl hfnMem hinvWalk (hpc₁.trans haddrSucc.symm)
              (hpc₂.trans haddrSucc.symm) hspEq hdepth hinvSlots (A.hLowEqMono hwalk hlow)
              hsteps₁ hsteps₂
        | instr ins =>
          rw [hdk] at hwalk; dsimp only at hwalk
          have hpk : code[k]? = some (.instr ins) := by rw [List.getElem?_eq_getElem hklt, hdk]
          have hpkH : (O.progOf h)[k]? = some (.instr ins) := prefix_getElem? hpref hpk
          have hneRa : O.addrOf h k ≠ topRa := A.hAddrNeRa hload hraOut hpkH
          cases hsteps₁ with
          | refl hpcEq => exact absurd (hpc₁.symm.trans hpcEq) hneRa
          | @step len' _ st₁Mid _ tr1a tr1b _ hstep1Pair hrest1 =>
            rcases hstep1Pair with ⟨hstep1, hIndStep⟩
            cases hsteps₂ with
            | refl hpcEq => exact absurd (hpc₂.symm.trans hpcEq) hneRa
            | @step _ st₂Mid _ tr2a tr2b _ hstep2 hrest2 =>
              cases hci :
                  cfg.checkInstr (scrBufs.map (fun b => b.2.length)) fn.frameBound env ins with
              | none => rw [hci] at hwalk; cases hwalk
              | some res =>
                rw [hci] at hwalk
                obtain ⟨htrEq, hpost⟩ := A.hStep hload hclean hpkH hpc₁ hpc₂ hspEq hdepth
                  hdisjScr hslotsIn hlow hci hstep1 hstep2
                subst htrEq
                have hstepRec : ∀ k' env',
                    checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns fn code k' env' =
                      true →
                    O.pc st₁Mid = O.addrOf h k' → O.pc st₂Mid = O.addrOf h k' →
                    (∀ q ∈ cfg.slots env', cfg.slotInFrame fn.frameBound q.1 = true) →
                    O.LowEq sp₀ (scrBufs.map Prod.fst) curRa env'
                      (O.data st₁Mid) (O.data st₂Mid) →
                    CallerStackPres topHi spTop depthOff
                      (O.dmem (O.data st₁)) (O.dmem (O.data st₂))
                      (O.dmem (O.data st₁Mid)) (O.dmem (O.data st₂Mid)) →
                    ∃ (m : Nat) (trPre trSuf₁ trSuf₂ : LeakTrace) (mid₁ mid₂ : State),
                      m < len' + 1 ∧
                      tr1a ++ tr1b = trPre ++ trSuf₁ ∧ tr1a ++ tr2b = trPre ++ trSuf₂ ∧
                      O.pc mid₁ = curRa ∧ O.pc mid₂ = curRa ∧
                      O.RetPost sp₀ (scrBufs.map Prod.fst) curRa fn.postEnv
                        (O.data mid₁) (O.data mid₂) ∧
                      CallerStackPres topHi spTop depthOff
                        (O.dmem (O.data st₁)) (O.dmem (O.data st₂))
                        (O.dmem (O.data mid₁)) (O.dmem (O.data mid₂)) ∧
                      StepsCTNInd cfg O img baseAddr h code (scrBufs.map (fun b => b.2.length))
                        fns topRa m mid₁ trSuf₁ st₁' ∧
                      StepsCT O.pc (O.stepCT img baseAddr) topRa mid₂ trSuf₂ st₂' :=
                  fun k' env' hw hp1 hp2 hsin hlw hpr => by
                    obtain ⟨m, trPre, trS1, trS2, m1, m2, hmlt, rfl, rfl, hm1p, hm2p, hmret,
                      hmpres, hmr1, hmr2⟩ :=
                      ihLen len' (by omega) (code.length - k') fn k' env' sp₀ depthOff curRa
                        st₁Mid st₂Mid st₁' st₂' tr1b tr2b rfl hfnMem hw hp1 hp2 hspEq hdepth hsin
                        hlw hrest1 hrest2
                    exact ⟨m, tr1a ++ trPre, trS1, trS2, m1, m2, by omega,
                      by simp [List.append_assoc], by simp [List.append_assoc], hm1p, hm2p, hmret,
                      callerStackPres_trans hpr hmpres, hmr1, hmr2⟩
                cases res with
                | fall env' =>
                  rcases hpost with ⟨hp1, hp2, hlow', hsin', hpres⟩
                  exact hstepRec (k + 1) env' hwalk hp1 hp2 hsin' hlow' hpres
                | jump tgt env' =>
                  dsimp only at hwalk
                  cases hlu : fn.lookupInv tgt with
                  | none => rw [hlu] at hwalk; cases hwalk
                  | some invEnv =>
                    rw [hlu] at hwalk
                    obtain ⟨j, hpj, hinvSlots, hinvWalk⟩ := hInvOk fn tgt invEnv hfnMem hlu
                    have htgtPc := A.hLabelAddr hload (prefix_getElem? hpref hpj)
                    rcases hpost with ⟨hp1, hp2, hlow', _, hpres⟩
                    exact hstepRec (j + 1) invEnv hinvWalk (hp1.trans htgtPc) (hp2.trans htgtPc)
                      hinvSlots (A.hLowEqMono hwalk hlow') hpres
                | branch tgt envT envF =>
                  dsimp only at hwalk
                  cases hlu : fn.lookupInv tgt with
                  | none => rw [hlu] at hwalk; cases hwalk
                  | some invEnv =>
                    rw [hlu] at hwalk; simp only [Bool.and_eq_true] at hwalk
                    obtain ⟨hleT, hwalkF⟩ := hwalk
                    rcases hpost with ⟨⟨hp1, hp2, hlowT⟩ | ⟨hp1, hp2, hlowF, hsinF⟩, hpres⟩
                    · obtain ⟨j, hpj, hinvSlots, hinvWalk⟩ := hInvOk fn tgt invEnv hfnMem hlu
                      have htgtPc := A.hLabelAddr hload (prefix_getElem? hpref hpj)
                      exact hstepRec (j + 1) invEnv hinvWalk (hp1.trans htgtPc) (hp2.trans htgtPc)
                        hinvSlots (A.hLowEqMono hleT hlowT) hpres
                    · exact hstepRec (k + 1) envF hwalkF hp1 hp2 hsinF hlowF hpres
                | ret envAtRet =>
                  rcases hpost with ⟨hp1, hp2, hretFn, hpres⟩
                  exact ⟨len', tr1a, tr1b, tr2b, st₁Mid, st₂Mid, by omega, rfl, rfl, hp1, hp2,
                    hretFn fn.postEnv hwalk, hpres, hrest1, hrest2⟩
                | call callee spOff envBefore =>
                  dsimp only at hwalk
                  cases hfd : fns.find? (fun f => f.name == callee) with
                  | none => rw [hfd] at hwalk; cases hwalk
                  | some calSpec =>
                    rw [hfd] at hwalk; simp only [Bool.and_eq_true] at hwalk
                    obtain ⟨hcallChk, hwalkCont⟩ := hwalk
                    obtain ⟨hcalDepth, hp1, hp2, hcalLow, hpostSlots, hcont⟩ :=
                      hpost fn calSpec hcallChk rfl
                    have hcalMem : calSpec ∈ fns := List.mem_of_find?_eq_some hfd
                    have hcalName : calSpec.name = callee := beq_iff_eq.mp
                      (List.find?_some (p := fun f : CtFnSpecGen Env => f.name == callee) hfd)
                    have hcfCal := hfnsOk calSpec hcalMem; unfold checkFnGen at hcfCal
                    rw [checkFnEntriesGen_eq_all] at hcfCal
                    simp only [Bool.and_eq_true, List.all_eq_true] at hcfCal
                    have hcalEntryChk :=
                      hcfCal.2 (calSpec.name, calSpec.entryEnv) List.mem_cons_self
                    cases hidx : findLabelIdxGen code calSpec.name with
                    | none => rw [hidx] at hcalEntryChk; cases hcalEntryChk
                    | some j =>
                      rw [hidx] at hcalEntryChk
                      simp only [Bool.and_eq_true, List.all_eq_true] at hcalEntryChk
                      have hcalPc : O.labelOf h callee = O.addrOf h (j + 1) := by
                        rw [← hcalName]
                        exact A.hLabelAddr hload
                          (prefix_getElem? hpref (findLabelIdxGen_getElem? hidx))
                      obtain ⟨m1, trCal, tr1c, tr2c, ret₁, ret₂, hm1lt, rfl, rfl, hretPc1, hretPc2,
                        hretPost, hretPres, hrest1c, hrest2c⟩ :=
                        ihLen len' (by omega) (code.length - (j + 1)) calSpec (j + 1)
                          calSpec.entryEnv (sp₀ + spOff.toBitVec) (depthOff + spOff.toInt)
                          (O.addrOf h (k + 1)) st₁Mid st₂Mid st₁' st₂' tr1b tr2b rfl hcalMem
                          hcalEntryChk.2 (hp1.trans hcalPc) (hp2.trans hcalPc)
                          (sp_add_off_eq spOff hspEq) hcalDepth hcalEntryChk.1 hcalLow hrest1 hrest2
                      obtain ⟨hpostLow, hpresMid⟩ :=
                        hcont (O.data ret₁) (O.data ret₂) hretPost hretPres
                      obtain ⟨m2, trRest, tr1f, tr2f, fin₁, fin₂, hm2lt, rfl, rfl, hfp1, hfp2,
                        hfret, hfpres, hfr1, hfr2⟩ :=
                        ihLen m1 (by omega) (code.length - (k + 1)) fn (k + 1)
                          (cfg.postCallEnv envBefore calSpec.postEnv) sp₀ depthOff curRa
                          ret₁ ret₂ st₁' st₂' tr1c tr2c rfl hfnMem hwalkCont hretPc1 hretPc2
                          hspEq hdepth hpostSlots hpostLow hrest1c hrest2c
                      exact ⟨m2, tr1a ++ trCal ++ trRest, tr1f, tr2f, fin₁, fin₂, by omega,
                        by simp [List.append_assoc], by simp [List.append_assoc], hfp1, hfp2, hfret,
                        callerStackPres_trans hpresMid hfpres, hfr1, hfr2⟩
                | callInd spOff envBefore =>
                  dsimp only at hwalk
                  cases htgts : fn.indTargets with
                  | nil => rw [htgts] at hwalk; cases hwalk
                  | cons t0 ts =>
                    rw [htgts] at hwalk; dsimp only at hwalk
                    cases hmap : (t0 :: ts).mapM (fun nm => fns.find? (fun f => f.name == nm)) with
                    | none => rw [hmap] at hwalk; cases hwalk
                    | some calSpecs =>
                      cases calSpecs with
                      | nil => rw [hmap] at hwalk; cases hwalk
                      | cons c0 cs =>
                        rw [hmap] at hwalk; dsimp only at hwalk
                        simp only [Bool.and_eq_true, List.all_eq_true] at hwalk
                        obtain ⟨⟨hAllOk, hPostSlots⟩, hwalkCont⟩ := hwalk
                        obtain ⟨hpcEq, hcallPost⟩ := hpost
                        obtain ⟨tgt, htgtMem, hp1⟩ :=
                          hIndStep fn hfnMem k ins env spOff envBefore hpk hpc₁ hci
                            (by simp [htgts])
                        have hp2 : O.pc st₂Mid = O.labelOf h tgt := hpcEq.symm.trans hp1
                        have htgtIn : tgt ∈ t0 :: ts := htgts ▸ htgtMem
                        obtain ⟨calSpec, hcalInCs, hfd⟩ := mapM_find?_mem hmap tgt htgtIn
                        obtain ⟨hcallChk, hlePost⟩ := hAllOk calSpec hcalInCs
                        obtain ⟨hcalDepth, hcalLow, hcont⟩ := hcallPost fn calSpec hcallChk rfl
                        have hcalMem : calSpec ∈ fns := List.mem_of_find?_eq_some hfd
                        have hcalName : calSpec.name = tgt := beq_iff_eq.mp
                          (List.find?_some (p := fun f : CtFnSpecGen Env => f.name == tgt) hfd)
                        have hcfCal := hfnsOk calSpec hcalMem; unfold checkFnGen at hcfCal
                        rw [checkFnEntriesGen_eq_all] at hcfCal
                        simp only [Bool.and_eq_true, List.all_eq_true] at hcfCal
                        have hcalEntryChk :=
                          hcfCal.2 (calSpec.name, calSpec.entryEnv) List.mem_cons_self
                        cases hidx : findLabelIdxGen code calSpec.name with
                        | none => rw [hidx] at hcalEntryChk; cases hcalEntryChk
                        | some j =>
                          rw [hidx] at hcalEntryChk
                          simp only [Bool.and_eq_true, List.all_eq_true] at hcalEntryChk
                          have hcalPc : O.labelOf h tgt = O.addrOf h (j + 1) := by
                            rw [← hcalName]
                            exact A.hLabelAddr hload
                              (prefix_getElem? hpref (findLabelIdxGen_getElem? hidx))
                          obtain ⟨m1, trCal, tr1c, tr2c, ret₁, ret₂, hm1lt, rfl, rfl, hretPc1,
                            hretPc2, hretPost, hretPres, hrest1c, hrest2c⟩ :=
                            ihLen len' (by omega) (code.length - (j + 1)) calSpec (j + 1)
                              calSpec.entryEnv (sp₀ + spOff.toBitVec) (depthOff + spOff.toInt)
                              (O.addrOf h (k + 1)) st₁Mid st₂Mid st₁' st₂' tr1b tr2b rfl hcalMem
                              hcalEntryChk.2 (hp1.trans hcalPc) (hp2.trans hcalPc)
                              (sp_add_off_eq spOff hspEq) hcalDepth hcalEntryChk.1 hcalLow
                              hrest1 hrest2
                          obtain ⟨hpostLow, hpresMid⟩ :=
                            hcont (O.data ret₁) (O.data ret₂) hretPost hretPres
                          let postAfter := cs.foldl
                            (fun acc c => cfg.join acc (cfg.postCallEnv envBefore c.postEnv))
                            (cfg.postCallEnv envBefore c0.postEnv)
                          have hpostLowW : O.LowEq sp₀ (scrBufs.map Prod.fst) curRa postAfter
                              (O.data ret₁) (O.data ret₂) :=
                            A.hLowEqMono hlePost hpostLow
                          obtain ⟨m2, trRest, tr1f, tr2f, fin₁, fin₂, hm2lt, rfl, rfl, hfp1, hfp2,
                            hfret, hfpres, hfr1, hfr2⟩ :=
                            ihLen m1 (by omega) (code.length - (k + 1)) fn (k + 1)
                              postAfter sp₀ depthOff curRa
                              ret₁ ret₂ st₁' st₂' tr1c tr2c rfl hfnMem hwalkCont hretPc1 hretPc2
                              hspEq hdepth hPostSlots hpostLowW hrest1c hrest2c
                          exact ⟨m2, tr1a ++ trCal ++ trRest, tr1f, tr2f, fin₁, fin₂, by omega,
                            by simp [List.append_assoc], by simp [List.append_assoc], hfp1, hfp2,
                            hfret, callerStackPres_trans hpresMid hfpres, hfr1, hfr2⟩
      · simp [hklt] at hwalk
#assert_std3 ctCheckWalk_sound_ind_gen

/-- Arch-parametric multi-step constant-time lockstep theorem for direct-call programs
(`ctCheckProgGen`, where `indTargets = []`). -/
public theorem ctCheckWalk_sound_gen
    (A : CtCheckSound topHi cfg O)
    {img : CodeImage} {baseAddr topRa : Int64} {h : Host}
    {code : List (Kraken.Directive Instr Const)} {scrBufs : List (BitVec 64 × List UInt8)}
    {fns : List (CtFnSpecGen Env)} {spTop : BitVec 64}
    (hpref : code <+: O.progOf h) (hload : O.CodeLoaded img baseAddr h) (hclean : O.ProgClean img h)
    (hraOut : RaOutsideImage baseAddr img.text.size topRa)
    (hdisjScr : StackScrDisjoint topHi spTop scrBufs)
    (hct : ctCheckProgGen cfg (scrBufs.map (fun b => b.2.length)) fns code = true) :
    ∀ (len rem : Nat) (fn : CtFnSpecGen Env) (k : Nat) (env : Env)
      (sp₀ : BitVec 64) (depthOff : Int) (curRa : Int64)
      (st₁ st₂ st₁' st₂' : State) (tr₁ tr₂ : LeakTrace),
      code.length - k = rem → fn ∈ fns →
      checkWalkGen cfg (scrBufs.map (fun b => b.2.length)) fns fn code k env = true →
      O.pc st₁ = O.addrOf h k → O.pc st₂ = O.addrOf h k →
      sp₀ = spTop + BitVec.ofInt 64 depthOff →
      (-(maxNativeStack : Int) + (fn.frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0) →
      (∀ q ∈ cfg.slots env, cfg.slotInFrame fn.frameBound q.1 = true) →
      O.LowEq sp₀ (scrBufs.map Prod.fst) curRa env (O.data st₁) (O.data st₂) →
      StepsCTN O.pc (O.stepCT img baseAddr) topRa len st₁ tr₁ st₁' →
      StepsCT O.pc (O.stepCT img baseAddr) topRa st₂ tr₂ st₂' →
      ∃ (m : Nat) (trPre trSuf₁ trSuf₂ : LeakTrace) (mid₁ mid₂ : State),
        m < len ∧ tr₁ = trPre ++ trSuf₁ ∧ tr₂ = trPre ++ trSuf₂ ∧
        O.pc mid₁ = curRa ∧ O.pc mid₂ = curRa ∧
        O.RetPost sp₀ (scrBufs.map Prod.fst) curRa fn.postEnv (O.data mid₁) (O.data mid₂) ∧
        CallerStackPres topHi spTop depthOff
          (O.dmem (O.data st₁)) (O.dmem (O.data st₂))
          (O.dmem (O.data mid₁)) (O.dmem (O.data mid₂)) ∧
        StepsCTN O.pc (O.stepCT img baseAddr) topRa m mid₁ trSuf₁ st₁' ∧
        StepsCT O.pc (O.stepCT img baseAddr) topRa mid₂ trSuf₂ st₂' := by
  unfold ctCheckProgGen at hct
  simp only [Bool.and_eq_true, List.all_eq_true] at hct
  intro len rem fn k env sp₀ depthOff curRa st₁ st₂ st₁' st₂' tr₁ tr₂
    hrem hfnMem hwalk hpc₁ hpc₂ hspEq hdepth hslotsIn hlow hsteps₁ hsteps₂
  have hsteps₁Ind :
      StepsCTNInd cfg O img baseAddr h code (scrBufs.map (fun b => b.2.length)) fns topRa
        len st₁ tr₁ st₁' :=
    StepsCTN.mono (fun hs =>
      ⟨hs, fun f hf _ _ _ _ _ _ _ _ hne => absurd (List.isEmpty_iff.mp (hct.1 f hf)) hne⟩)
      hsteps₁
  obtain ⟨m, trPre, trS1, trS2, m1, m2, hmlt, htr1, htr2, hp1, hp2, hret, hpres, hmr1, hmr2⟩ :=
    ctCheckWalk_sound_ind_gen A hpref hload hclean hraOut hdisjScr hct.2 len rem fn k env sp₀
      depthOff curRa st₁ st₂ st₁' st₂' tr₁ tr₂ hrem hfnMem hwalk hpc₁ hpc₂ hspEq hdepth hslotsIn
      hlow hsteps₁Ind hsteps₂
  exact ⟨m, trPre, trS1, trS2, m1, m2, hmlt, htr1, htr2, hp1, hp2, hret, hpres,
    StepsCTN.mono (fun hs => hs.1) hmr1, hmr2⟩
#assert_std3 ctCheckWalk_sound_gen

/-- Arch-parametric prefix constant-time theorem for programs with public-target indirect calls
(`ctCheckProgIndGen` + per-step trace discipline `StepsCTInd`). -/
public theorem byteSem_constantTime_of_ctCheckInd_prefix_gen
    (A : CtCheckSound topHi cfg O)
    {img : CodeImage} {baseAddr ra : Int64} {h : Host}
    {code : List (Kraken.Directive Instr Const)} {scrBufs : List (BitVec 64 × List UInt8)}
    {fns : List (CtFnSpecGen Env)} {fn : CtFnSpecGen Env} {sp₀ : BitVec 64} {off : Nat}
    (hpref : code <+: O.progOf h) (hload : O.CodeLoaded img baseAddr h) (hclean : O.ProgClean img h)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hdisjScr : StackScrDisjoint topHi sp₀ scrBufs)
    (hct : ctCheckProgIndGen cfg (scrBufs.map (fun b => b.2.length)) fns code = true)
    (hfnMem : fn ∈ fns) (hent : img.entry? fn.name = some off)
    {s₁ s₂ : Data} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : State}
    (hlow : O.LowEq sp₀ (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂)
    (hsteps₁ : StepsCTInd cfg O img baseAddr h code (scrBufs.map (fun b => b.2.length)) fns ra
      (O.mkState s₁ (baseAddr + Int64.ofNat off)) tr₁ st₁')
    (hsteps₂ : StepsCT O.pc (O.stepCT img baseAddr) ra
      (O.mkState s₂ (baseAddr + Int64.ofNat off)) tr₂ st₂') :
    tr₁ = tr₂ := by
  have hfnsOk : checkFnGen cfg (scrBufs.map (fun b => b.2.length)) fns code fn = true := by
    unfold ctCheckProgIndGen at hct; simp only [Bool.and_eq_true, List.all_eq_true] at hct
    exact hct.2 fn hfnMem
  unfold checkFnGen at hfnsOk
  rw [checkFnEntriesGen_eq_all] at hfnsOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfnsOk
  have hentChk := hfnsOk.2 (fn.name, fn.entryEnv) List.mem_cons_self
  cases hidx : findLabelIdxGen code fn.name with
  | none => rw [hidx] at hentChk; cases hentChk
  | some k =>
    rw [hidx] at hentChk; simp only [Bool.and_eq_true, List.all_eq_true] at hentChk
    have hpkH : (O.progOf h)[k]? = some (.label fn.name) :=
      prefix_getElem? hpref (findLabelIdxGen_getElem? hidx)
    have hpcEntry := A.hEntryAddr hload hent hpkH
    obtain ⟨n, hsteps₁N⟩ := StepsCT.toN hsteps₁
    obtain ⟨_, trPre, trS1, trS2, m1, m2, _, rfl, rfl, hm1p, hm2p, _, _, hmr1, hmr2⟩ :=
      ctCheckWalk_sound_ind_gen A hpref hload hclean hraOut hdisjScr hct n
        (code.length - (k + 1)) fn (k + 1) fn.entryEnv sp₀ 0 ra
        (O.mkState s₁ (baseAddr + Int64.ofNat off)) (O.mkState s₂ (baseAddr + Int64.ofNat off))
        st₁' st₂' tr₁ tr₂ rfl hfnMem hentChk.2
        ((A.hPcMk s₁ _).trans hpcEntry) ((A.hPcMk s₂ _).trans hpcEntry) (by simp) (by omega)
        hentChk.1 (by rw [A.hDataMk, A.hDataMk]; exact hlow) hsteps₁N hsteps₂
    cases hmr1 with
    | refl _ => cases hmr2 with | refl _ => rfl | step hne _ _ => exact absurd hm2p hne
    | step hne _ _ => exact absurd hm1p hne
#assert_std3 byteSem_constantTime_of_ctCheckInd_prefix_gen

/-- Arch-parametric prefix constant-time theorem (`code <+: O.progOf h`). -/
public theorem byteSem_constantTime_of_ctCheck_prefix_gen
    (A : CtCheckSound topHi cfg O)
    {img : CodeImage} {baseAddr ra : Int64} {h : Host}
    {code : List (Kraken.Directive Instr Const)} {scrBufs : List (BitVec 64 × List UInt8)}
    {fns : List (CtFnSpecGen Env)} {fn : CtFnSpecGen Env} {sp₀ : BitVec 64} {off : Nat}
    (hpref : code <+: O.progOf h) (hload : O.CodeLoaded img baseAddr h) (hclean : O.ProgClean img h)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hdisjScr : StackScrDisjoint topHi sp₀ scrBufs)
    (hct : ctCheckProgGen cfg (scrBufs.map (fun b => b.2.length)) fns code = true)
    (hfnMem : fn ∈ fns) (hent : img.entry? fn.name = some off)
    {s₁ s₂ : Data} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : State}
    (hlow : O.LowEq sp₀ (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂)
    (hsteps₁ : StepsCT O.pc (O.stepCT img baseAddr) ra
      (O.mkState s₁ (baseAddr + Int64.ofNat off)) tr₁ st₁')
    (hsteps₂ : StepsCT O.pc (O.stepCT img baseAddr) ra
      (O.mkState s₂ (baseAddr + Int64.ofNat off)) tr₂ st₂') :
    tr₁ = tr₂ := by
  unfold ctCheckProgGen at hct
  simp only [Bool.and_eq_true, List.all_eq_true] at hct
  exact byteSem_constantTime_of_ctCheckInd_prefix_gen A hpref hload hclean hraOut hdisjScr hct.2
    hfnMem hent hlow
    (StepsCT.mono (fun hs =>
      ⟨hs, fun f hf _ _ _ _ _ _ _ _ hne => absurd (List.isEmpty_iff.mp (hct.1 f hf)) hne⟩)
      hsteps₁)
    hsteps₂
#assert_std3 byteSem_constantTime_of_ctCheck_prefix_gen

end CtSound

end LeanQbe.T.Native
