/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import Kraken.Mem
import Kraken.Separation
import Init.Omega

/-!
# Reusable FrameCalc Heap, Arena, & Monotonicity Lemmas (`Flint/Proofs/PolyHeap.lean`)

Provides exact-domain/region bridges (`inRange`, `MemDom`, `WithDom`), bump-arena mark/release
and retired-buffer absorption (`arena_alloc_step`, `arena_enter_frame`, `arena_release_frame`,
`arena_absorb_*`), `ArenaState.Extends`/`Conserves` algebra, pool-extension monotonicity
(`PoolState.Extends`), `BigIntListDenotes` helpers, capacity-indexed slot/buffer/aliasing
pack/unpack lemmas, and `FlintPolyCtxAt` helpers (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Exact-Domain (`inRange`, `MemDom`, `WithDom`) & Region Bridges -/

public section

theorem inRange_zero (a k : BitVec 64) : inRange a 0 k ↔ False := by
  simp [inRange]

theorem inRange_add_iff {a k : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    inRange a (n1 + n2) k ↔ inRange a n1 k ∨ inRange (a + BitVec.ofNat 64 n1) n2 k := by
  unfold inRange
  by_cases hn2 : n2 = 0
  · subst hn2; simp
  have hn1lt : n1 < 2 ^ 64 := by omega
  have hsub : k - (a + BitVec.ofNat 64 n1) = (k - a) - BitVec.ofNat 64 n1 := by
    rw [BitVec.sub_sub]
  rw [hsub]
  have hlt1 : (BitVec.ofNat 64 n1).toNat = n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1lt]
  by_cases hx : (k - a).toNat < n1
  · constructor
    · intro _; exact Or.inl hx
    · intro _; omega
  · have hle : BitVec.ofNat 64 n1 ≤ k - a := by
      rw [BitVec.le_def, hlt1]; omega
    have hdiff : ((k - a) - BitVec.ofNat 64 n1).toNat = (k - a).toNat - n1 := by
      rw [BitVec.toNat_sub_of_le hle, hlt1]
    rw [hdiff]
    constructor
    · intro h; exact Or.inr (by omega)
    · rintro (h | h) <;> omega

theorem inRange_add_disjoint {a k : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    ¬ (inRange a n1 k ∧ inRange (a + BitVec.ofNat 64 n1) n2 k) := by
  unfold inRange
  rintro ⟨h1, h2⟩
  have hn2 : 0 < n2 := by omega
  have hn1lt : n1 < 2 ^ 64 := by omega
  have hsub : k - (a + BitVec.ofNat 64 n1) = (k - a) - BitVec.ofNat 64 n1 := by
    rw [BitVec.sub_sub]
  rw [hsub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1lt] at h2
  have hmod : (2 ^ 64 - n1 + (k - a).toNat) % 2 ^ 64 = 2 ^ 64 - n1 + (k - a).toNat := by
    apply Nat.mod_eq_of_lt; omega
  rw [hmod] at h2
  omega

theorem memDom_empty : MemDom (fun _ => False) = emp := by
  funext m; apply propext
  simp only [MemDom, emp_iff, eq_empty_iff_forall_not_mem, iff_false]

theorem memDom_congr {D1 D2 : BitVec 64 → Prop} (h : ∀ k, D1 k ↔ D2 k) :
    MemDom D1 = MemDom D2 := by
  funext m; apply propext
  exact ⟨fun hm k => (hm k).trans (h k), fun hm k => (hm k).trans (h k).symm⟩

theorem memDom_sep_merge {D1 D2 : BitVec 64 → Prop} {m : Mem 64}
    (h : (MemDom D1 ⋆ MemDom D2) m) : MemDom (fun k => D1 k ∨ D2 k) m := by
  obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp h
  intro k
  rw [union_eq, mem_union_iff, h1 k, h2 k]

theorem memDom_merge {D1 D2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (MemDom D1 ⋆ MemDom D2 ⋆ R) m) : (MemDom (fun k => D1 k ∨ D2 k) ⋆ R) m := by
  have h1 : ((MemDom D1 ⋆ MemDom D2) ⋆ R) m := by framecalc using h
  exact sep_mono (fun _ hm => memDom_sep_merge hm) h1

theorem region_to_memDom {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a n m) : MemDom (inRange a n) m := by
  obtain ⟨bs, hlen, rfl⟩ := hm
  intro k
  rw [mem_At_iff, hlen]
  unfold inRange
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact hi
  · intro hk
    refine ⟨(k - a).toNat, hk, ?_⟩
    have hself : BitVec.ofNat 64 (k - a).toNat = k - a :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]

theorem memDom_to_region {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) {m : Mem 64}
    (hm : MemDom (inRange a n) m) : region a n m := by
  let bs : List UInt8 := (List.range n).map fun i => m.getD (a + BitVec.ofNat 64 i) 0
  have hbsLen : bs.length = n := by simp [bs]
  refine ⟨bs, hbsLen, ?_⟩
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [get?_At bs a k (hbsLen ▸ hn)]
  by_cases hk : (k - a).toNat < n
  · have hmem : k ∈ m := (hm k).mpr hk
    have hself : a + BitVec.ofNat 64 (k - a).toNat = k := by
      have h1 : BitVec.ofNat 64 (k - a).toNat = k - a :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
      rw [h1, BitVec.add_comm, BitVec.sub_add_cancel]
    have hget : bs[(k - a).toNat]? = some (m.getD k 0) := by
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [bs, List.getElem_map, List.getElem_range, hself]
    rw [hget]
    cases hmK : m[k]? with
    | none => exact absurd (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem) (by simp [hmK])
    | some v => simp [Std.ExtHashMap.getD_eq_getD_getElem?, hmK]
  · have hnot : k ∉ m := fun h => hk ((hm k).mp h)
    rw [Std.ExtHashMap.getElem?_eq_none hnot, List.getElem?_eq_none (by omega)]

theorem region_eq_memDom {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) :
    region a n = MemDom (inRange a n) := by
  funext m; exact propext ⟨region_to_memDom hn, memDom_to_region hn⟩

theorem cell64_to_region {a v : BitVec 64} {m : Mem 64} (hm : cell64 a v m) :
    region a 8 m := by
  have h := bytes_to_region (a := a) (bs := Int.toBytes 8 v.toInt) hm
  simpa [Int.toBytes_length] using h

theorem array64_to_region {a : BitVec 64} :
    ∀ {xs : List (BitVec 64)} {m : Mem 64},
      8 * xs.length ≤ 2 ^ 64 → array64 a xs m → region a (8 * xs.length) m
  | [], m, _, hm => by simpa [array64, region_zero] using hm
  | x :: xs, m, hfit, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    have hr1 : region a 8 m1 := cell64_to_region h1
    have hr2 : region (a + 8#64) (8 * xs.length) m2 :=
      array64_to_region (by simp at hfit; omega) h2
    have hsum : 8 + 8 * xs.length = 8 * (x :: xs).length := by simp; omega
    rw [← region_merge_eq (a := a) hsum hfit]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hr1, hr2⟩

theorem array_bits_to_region {b : Nat} {a : BitVec 64} :
    ∀ {xs : List (BitVec (8 * b))} {m : Mem 64},
      b * xs.length ≤ 2 ^ 64 → array (t := .bits (8 * b)) a xs m → region a (b * xs.length) m
  | [], m, _, hm => by simpa [array, region_zero] using hm
  | x :: xs, m, hfit, hm => by
    have hbytes : (Ty.bits (8 * b)).bytes = b := by simp [Ty.bytes, Ty.size]; omega
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    have hr1 : region a b m1 := cell_to_region h1
    rw [hbytes] at h2
    have hsum : b + b * xs.length = b * (x :: xs).length := by
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    have hfit2 : b * xs.length ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) (hsum ▸ hfit)
    have hr2 : region (a + BitVec.ofNat 64 b) (b * xs.length) m2 :=
      array_bits_to_region hfit2 h2
    rw [← region_merge_eq (a := a) hsum hfit]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hr1, hr2⟩

theorem withDom_intro {P R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (WithDom P D ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨fun k => k ∈ m1, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨h1, fun _ => Iff.rfl⟩, h2⟩⟩

theorem withDom_elim {P R : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (h : (WithDom P D ⋆ R) m) : (P ⋆ R) m :=
  sep_mono (fun _ hp => hp.1) h

theorem withDom_toMemDom {P R : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (h : (WithDom P D ⋆ R) m) : (MemDom D ⋆ R) m :=
  sep_mono (fun _ hp => hp.2) h

theorem withDom_mono_pred {P P' R : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (himp : ∀ m1, P m1 → P' m1) (h : (WithDom P D ⋆ R) m) : (WithDom P' D ⋆ R) m :=
  sep_mono (fun _ hp => ⟨himp _ hp.1, hp.2⟩) h

theorem withDom_congr {P : Mem 64 → Prop} {D1 D2 : BitVec 64 → Prop}
    (heq : ∀ k, D1 k ↔ D2 k) : WithDom P D1 = WithDom P D2 := by
  funext m; simp [WithDom, memDom_congr heq]

theorem withDom_sep_elim {P Q : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (h : WithDom (P ⋆ Q) D m) :
    ∃ D1 D2 : BitVec 64 → Prop,
      (∀ k, D k ↔ D1 k ∨ D2 k) ∧ (WithDom P D1 ⋆ WithDom Q D2) m := by
  obtain ⟨hpq, hdom⟩ := h
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hpq
  refine ⟨fun k => k ∈ m1, fun k => k ∈ m2, ?_, ?_⟩
  · intro k; rw [← hdom k, union_eq, mem_union_iff]
  · exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨h1, fun _ => Iff.rfl⟩, ⟨h2, fun _ => Iff.rfl⟩⟩

theorem withDom_sep_elim_frame {P Q R : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (h : (WithDom (P ⋆ Q) D ⋆ R) m) :
    ∃ D1 D2 : BitVec 64 → Prop,
      (∀ k, D k ↔ D1 k ∨ D2 k) ∧ (WithDom P D1 ⋆ WithDom Q D2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  obtain ⟨D1, D2, heq, h12⟩ := withDom_sep_elim h1
  refine ⟨D1, D2, heq, ?_⟩
  have hm : ((WithDom P D1 ⋆ WithDom Q D2) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, h12, h2⟩
  framecalc using hm

theorem withDom_sep_intro {P Q : Mem 64 → Prop} {D1 D2 : BitVec 64 → Prop} {m : Mem 64}
    (h : (WithDom P D1 ⋆ WithDom Q D2) m) :
    WithDom (P ⋆ Q) (fun k => D1 k ∨ D2 k) m := by
  obtain ⟨m1, m2, rfl, hd, ⟨h1, hd1⟩, ⟨h2, hd2⟩⟩ := sep_iff.mp h
  refine ⟨sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩, fun k => ?_⟩
  rw [union_eq, mem_union_iff, hd1 k, hd2 k]

theorem cell64_sep_ne {p q v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v1 ⋆ cell64 q v2 ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp h
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp h12
  have hp1 : p ∈ m1 := by
    rw [← h1, mem_At_iff]
    exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ m2 := by
    rw [← h2, mem_At_iff]
    exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hmem := eq_empty_iff_forall_not_mem.mp hd12 p
  exact hmem (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

/-! ## 2. `ArenaState`, `FlintArenaAt`, Mark/Release, & Retirement Lemmas -/

theorem ArenaState.Extends.refl (ar : ArenaState) : ar.Extends ar :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ h => h⟩

theorem ArenaState.Extends.trans {a b c : ArenaState}
    (h1 : a.Extends b) (h2 : b.Extends c) : a.Extends c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
   fun k hk => h2.2.2.2 k (h1.2.2.2 k hk)⟩

theorem ArenaState.Wf.bump {ar : ArenaState} {n : Nat}
    (hwf : ar.Wf) (hle : n ≤ ar.cap - ar.top) (hmod : n % 8 = 0) : (ar.bump n).Wf := by
  obtain ⟨htop, hcap, htm, hpos, hfit⟩ := hwf
  exact ⟨by dsimp [ArenaState.bump]; omega, hcap, by dsimp [ArenaState.bump]; omega, hpos, hfit⟩

theorem ArenaState.Wf.retire {ar : ArenaState} {D : BitVec 64 → Prop} (hwf : ar.Wf) :
    (ar.retire D).Wf := hwf

theorem ArenaState.Wf.clearRetired {ar : ArenaState} (hwf : ar.Wf) :
    ar.clearRetired.Wf := hwf

theorem ArenaState.Extends.bump (ar : ArenaState) (n : Nat) : ar.Extends (ar.bump n) :=
  ⟨rfl, rfl, Nat.le_add_right _ _, fun _ h => h⟩

theorem ArenaState.Extends.retire (ar : ArenaState) (D : BitVec 64 → Prop) :
    ar.Extends (ar.retire D) :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ h => Or.inl h⟩

theorem ArenaState.Delta.self (ar : ArenaState) (k : BitVec 64) : ar.Delta ar k ↔ False := by
  simp [ArenaState.Delta, inRange]

theorem ArenaState.Delta.bump {ar : ArenaState} {n : Nat} (k : BitVec 64) :
    ar.Delta (ar.bump n) k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) n k := by
  simp [ArenaState.Delta, ArenaState.bump]

theorem ArenaState.Delta.trans {a b c : ArenaState}
    (h1 : a.Extends b) (h2 : b.Extends c) (hwfc : c.Wf) (k : BitVec 64) :
    a.Delta c k ↔ a.Delta b k ∨ b.Delta c k := by
  obtain ⟨hbuf1, _, hle1, _⟩ := h1
  obtain ⟨hbuf2, hcap2, hle2, _⟩ := h2
  have htopC : c.top ≤ c.cap := hwfc.1
  have hcap58 : c.cap < 2 ^ 58 := hwfc.2.1
  unfold ArenaState.Delta
  have hsum : (b.top - a.top) + (c.top - b.top) = c.top - a.top := by omega
  have hptr : a.bufPtr + BitVec.ofNat 64 a.top + BitVec.ofNat 64 (b.top - a.top) =
      b.bufPtr + BitVec.ofNat 64 b.top := by
    rw [hbuf1, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  rw [← hsum, inRange_add_iff (by omega), hptr]

theorem ArenaState.Conserves.refl (ar : ArenaState) (d : BitVec 64 → Prop) :
    ar.Conserves ar d d := by
  intro k; simp [ArenaState.Delta.self]

theorem ArenaState.Conserves.trans {a b c : ArenaState} {d0 d1 d2 : BitVec 64 → Prop}
    (h1 : a.Extends b) (h2 : b.Extends c) (hwfc : c.Wf)
    (hc1 : a.Conserves b d0 d1) (hc2 : b.Conserves c d1 d2) :
    a.Conserves c d0 d2 := by
  intro k
  have h1k := hc1 k
  have h2k := hc2 k
  have hd := ArenaState.Delta.trans h1 h2 hwfc k
  grind

theorem ArenaState.Conserves.or_right {a b : ArenaState} {d0 d1 dE : BitVec 64 → Prop}
    (hc : a.Conserves b d0 d1) :
    a.Conserves b (fun k => d0 k ∨ dE k) (fun k => d1 k ∨ dE k) := by
  intro k; have hk := hc k; grind

theorem ArenaState.Conserves.or_left {a b : ArenaState} {d0 d1 dE : BitVec 64 → Prop}
    (hc : a.Conserves b d0 d1) :
    a.Conserves b (fun k => dE k ∨ d0 k) (fun k => dE k ∨ d1 k) := by
  intro k; have hk := hc k; grind

theorem ArenaState.Conserves.congr {a b : ArenaState} {d0 d0' d1 d1' : BitVec 64 → Prop}
    (h0 : ∀ k, d0 k ↔ d0' k) (h1 : ∀ k, d1 k ↔ d1' k)
    (hc : a.Conserves b d0 d1) : a.Conserves b d0' d1' := by
  intro k; have hk := hc k; have e0 := h0 k; have e1 := h1 k; grind

/-- Bump-allocate `al` bytes from `FlintArenaAt arenaPtr ar`, updating `arena->top` and returning
`region (buf + top) al`. -/
theorem arena_alloc_step {arenaPtr : BitVec 64} {ar : ArenaState} {al : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : ar.Wf) (hle : al ≤ ar.cap - ar.top)
    (hm : (FlintArenaAt arenaPtr ar ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (FlintArenaAt arenaPtr (ar.bump al) ⋆ region (ar.bufPtr + BitVec.ofNat 64 ar.top) al ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (ar.top + al))) := by
  unfold FlintArenaAt at hm ⊢
  obtain ⟨htop, hcap, _, _, _⟩ := hwf
  have hsp : region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) =
      (region (ar.bufPtr + BitVec.ofNat 64 ar.top) al ⋆
       region (ar.bufPtr + BitVec.ofNat 64 (ar.top + al)) (ar.cap - (ar.top + al))) := by
    have hsum : al + (ar.cap - (ar.top + al)) = ar.cap - ar.top := by omega
    have hptr : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 al =
        ar.bufPtr + BitVec.ofNat 64 (ar.top + al) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← hsum, region_split (by omega), hptr]
  rw [hsp] at hm
  obtain ⟨hok, hm1⟩ := store_cell64 (BitVec.ofNat 64 (ar.top + al))
    (by framecalc using hm : (cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
      (cell64 arenaPtr ar.bufPtr ⋆ cell64 (arenaPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) al ⋆
       region (ar.bufPtr + BitVec.ofNat 64 (ar.top + al)) (ar.cap - (ar.top + al)) ⋆
       MemDom ar.retired ⋆ R)) m)
  refine ⟨hok, ?_⟩
  dsimp only [ArenaState.bump]
  framecalc using hm1

/-- Absorb arbitrary `MemDom D` into `FlintArenaAt`'s retired address set. -/
theorem arena_absorb_memDom {arenaPtr : BitVec 64} {D : BitVec 64 → Prop} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arenaPtr ar ⋆ MemDom D ⋆ R) m) :
    (FlintArenaAt arenaPtr (ar.retire D) ⋆ R) m := by
  unfold FlintArenaAt at hm ⊢
  dsimp only [ArenaState.retire]
  have h1 : (MemDom ar.retired ⋆ MemDom D ⋆
      (cell64 arenaPtr ar.bufPtr ⋆ cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arenaPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆ R)) m := by
    framecalc using hm
  have h2 := memDom_merge h1
  framecalc using h2

/-- Absorb an abandoned `region a n` (e.g. alignment padding or un-reclaimed scratch) into
`FlintArenaAt`. -/
theorem arena_absorb_region {arenaPtr a : BitVec 64} {n : Nat} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : n ≤ 2 ^ 64)
    (hm : (FlintArenaAt arenaPtr ar ⋆ region a n ⋆ R) m) :
    (FlintArenaAt arenaPtr (ar.retire (inRange a n)) ⋆ R) m := by
  rw [region_eq_memDom hn] at hm
  exact arena_absorb_memDom hm

/-- Absorb an abandoned `array64 a ws` (e.g. old `coeffs` on `fit_length` growth) into
`FlintArenaAt`. -/
theorem arena_absorb_array64 {arenaPtr a : BitVec 64} {ws : List (BitVec 64)} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 8 * ws.length ≤ 2 ^ 64)
    (hm : (FlintArenaAt arenaPtr ar ⋆ array64 a ws ⋆ R) m) :
    (FlintArenaAt arenaPtr (ar.retire (inRange a (8 * ws.length))) ⋆ R) m := by
  have h1 : (array64 a ws ⋆ (FlintArenaAt arenaPtr ar ⋆ R)) m := by framecalc using hm
  have h2 : (region a (8 * ws.length) ⋆ (FlintArenaAt arenaPtr ar ⋆ R)) m :=
    sep_mono (fun _ ha => array64_to_region hfit ha) h1
  exact arena_absorb_region hfit (by framecalc using h2)

/-- Absorb an abandoned `array (t := i32) a es` (e.g. old `exps` in `fmpz_mpoly_fit_length`) into
`FlintArenaAt`. -/
theorem arena_absorb_array32 {arenaPtr a : BitVec 64} {es : List (BitVec 32)} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 4 * es.length ≤ 2 ^ 64)
    (hm : (FlintArenaAt arenaPtr ar ⋆ array (t := i32) a es ⋆ R) m) :
    (FlintArenaAt arenaPtr (ar.retire (inRange a (4 * es.length))) ⋆ R) m := by
  have h1 : (array (t := i32) a es ⋆ (FlintArenaAt arenaPtr ar ⋆ R)) m := by framecalc using hm
  have h2 : (region a (4 * es.length) ⋆ (FlintArenaAt arenaPtr ar ⋆ R)) m :=
    sep_mono (fun _ ha => array_bits_to_region (b := 4) hfit ha) h1
  exact arena_absorb_region hfit (by framecalc using h2)

/-- Enter a mark/release frame at `saved_top = ar.top`: frames off `MemDom ar.retired` into `R`
and starts a clean sub-arena `ar.clearRetired` with empty retired set. -/
theorem arena_enter_frame {arenaPtr : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arenaPtr ar ⋆ R) m) :
    (FlintArenaAt arenaPtr ar.clearRetired ⋆ MemDom ar.retired ⋆ R) m := by
  unfold FlintArenaAt at hm ⊢
  dsimp only [ArenaState.clearRetired]
  rw [memDom_empty]
  framecalc using hm

/-- Core release helper (`arena->top = savedTop`): reclaims `MemDom dDead ⋆ MemDom arF.retired`
covering `[buf + savedTop, buf + arF.top)` back into `region (buf + savedTop) (cap - savedTop)`,
yielding a clean `FlintArenaAt arenaPtr ⟨buf, savedTop, cap, fun _ => False⟩`. -/
theorem arena_release_to_saved {arenaPtr : BitVec 64} {arF : ArenaState} {savedTop : Nat}
    {dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (htop : savedTop ≤ arF.top)
    (hcover : ∀ k, (dDead k ∨ arF.retired k) ↔
      inRange (arF.bufPtr + BitVec.ofNat 64 savedTop) (arF.top - savedTop) k)
    (hm : (FlintArenaAt arenaPtr arF ⋆ MemDom dDead ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (FlintArenaAt arenaPtr ⟨arF.bufPtr, savedTop, arF.cap, fun _ => False⟩ ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 savedTop)) := by
  unfold FlintArenaAt at hm ⊢
  obtain ⟨htopF, hcapF, _, _, _⟩ := hwfF
  have hm1 : (MemDom dDead ⋆ MemDom arF.retired ⋆
      (cell64 arenaPtr arF.bufPtr ⋆ cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 arF.top) ⋆
       cell64 (arenaPtr + 16#64) (BitVec.ofNat 64 arF.cap) ⋆
       region (arF.bufPtr + BitVec.ofNat 64 arF.top) (arF.cap - arF.top) ⋆ R)) m := by
    framecalc using hm
  have hm2 := memDom_merge hm1
  rw [memDom_congr hcover, ← region_eq_memDom (by omega)] at hm2
  have hmerge :
      (region (arF.bufPtr + BitVec.ofNat 64 savedTop) (arF.top - savedTop) ⋆
       region (arF.bufPtr + BitVec.ofNat 64 arF.top) (arF.cap - arF.top)) =
      region (arF.bufPtr + BitVec.ofNat 64 savedTop) (arF.cap - savedTop) := by
    have hptr : arF.bufPtr + BitVec.ofNat 64 savedTop + BitVec.ofNat 64 (arF.top - savedTop) =
        arF.bufPtr + BitVec.ofNat 64 arF.top := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [← hptr]
    exact region_merge_eq (by omega) (by omega)
  have hm3 : ((region (arF.bufPtr + BitVec.ofNat 64 savedTop) (arF.top - savedTop) ⋆
       region (arF.bufPtr + BitVec.ofNat 64 arF.top) (arF.cap - arF.top)) ⋆
      (cell64 arenaPtr arF.bufPtr ⋆ cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 arF.top) ⋆
       cell64 (arenaPtr + 16#64) (BitVec.ofNat 64 arF.cap) ⋆ R)) m := by
    framecalc using hm2
  rw [hmerge] at hm3
  obtain ⟨hok, hm4⟩ := store_cell64 (BitVec.ofNat 64 savedTop)
    (by framecalc using hm3 : (cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 arF.top) ⋆
      (cell64 arenaPtr arF.bufPtr ⋆ cell64 (arenaPtr + 16#64) (BitVec.ofNat 64 arF.cap) ⋆
       region (arF.bufPtr + BitVec.ofNat 64 savedTop) (arF.cap - savedTop) ⋆ R)) m)
  refine ⟨hok, ?_⟩
  dsimp only
  rw [memDom_empty]
  framecalc using hm4

/-- Exit a mark/release frame (`arena->top = saved_top`): reclaims `dDead ∪ arF.retired` back
into `region (buf + ar0.top) (cap - ar0.top)` and re-attaches `MemDom ar0.retired`, restoring
the exact original `FlintArenaAt arenaPtr ar0`. -/
theorem arena_release_frame {arenaPtr : BitVec 64} {ar0 arF : ArenaState}
    {dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf)
    (hbuf : arF.bufPtr = ar0.bufPtr) (hcap : arF.cap = ar0.cap) (htop : ar0.top ≤ arF.top)
    (hcover : ∀ k, (dDead k ∨ arF.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) k)
    (hm : (FlintArenaAt arenaPtr arF ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (FlintArenaAt arenaPtr ar0 ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  have hcov' : ∀ k, (dDead k ∨ arF.retired k) ↔
      inRange (arF.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) k := by
    rw [hbuf]; exact hcover
  have hm' : (FlintArenaAt arenaPtr arF ⋆ MemDom dDead ⋆ (MemDom ar0.retired ⋆ R)) m := by
    framecalc using hm
  obtain ⟨hok, hm1⟩ := arena_release_to_saved (R := MemDom ar0.retired ⋆ R) hwfF htop hcov' hm'
  refine ⟨hok, ?_⟩
  unfold FlintArenaAt at hm1 ⊢
  dsimp only at hm1
  rw [hbuf, hcap, memDom_empty] at hm1
  framecalc using hm1

/-! ## 3. `BigIntListDenotes` Lemmas -/

theorem BigIntListDenotes.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      BigIntListDenotes st hs zs → BigIntListDenotes st' hs zs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, rest⟩ => ⟨BigInt.Denotes.mono hExt h, BigIntListDenotes.mono hExt rest⟩

theorem BigIntListDenotes.length_eq :
    ∀ {st : PoolState} {hs : List (BitVec 64)} {zs : List Int},
      BigIntListDenotes st hs zs → hs.length = zs.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, ⟨_, rest⟩ => by
    simp only [List.length_cons, BigIntListDenotes.length_eq rest]

theorem BigIntListDenotes.getElem {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      BigIntListDenotes st hs zs →
      ∀ (i : Nat) (h1 : i < hs.length) (h2 : i < zs.length),
        BigInt.Denotes st (hs[i]'h1) (zs[i]'h2)
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, ⟨h0, _rest⟩, 0, _, _ => h0
  | _ :: _, _ :: _, ⟨_, rest⟩, i + 1, h1, h2 =>
    BigIntListDenotes.getElem rest i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem BigIntListDenotes.take {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int} (n : Nat),
      BigIntListDenotes st hs zs → BigIntListDenotes st (hs.take n) (zs.take n)
  | [], [], _, _ => by simp [BigIntListDenotes]
  | _ :: _, _ :: _, 0, _ => trivial
  | _ :: _, _ :: _, n + 1, ⟨h, rest⟩ => ⟨h, BigIntListDenotes.take n rest⟩

theorem BigIntListDenotes.append {st : PoolState} :
    ∀ {h1 h2 : List (BitVec 64)} {z1 z2 : List Int},
      BigIntListDenotes st h1 z1 → BigIntListDenotes st h2 z2 →
      BigIntListDenotes st (h1 ++ h2) (z1 ++ z2)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, ⟨h, r⟩, h2 => ⟨h, BigIntListDenotes.append r h2⟩

theorem BigIntListDenotes.of_getElem {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      hs.length = zs.length →
      (∀ (i : Nat) (h1 : i < hs.length) (h2 : i < zs.length),
        BigInt.Denotes st (hs[i]'h1) (zs[i]'h2)) →
      BigIntListDenotes st hs zs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hl, hall =>
    ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
     BigIntListDenotes.of_getElem (Nat.succ.inj hl) fun i h1 h2 =>
       hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩

/-! ## 4. Pool-Extension Monotonicity for All FLINT Heap Predicates -/

theorem BigRatArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {qs : List Rat} {m : Mem 64},
      BigRatArrayAt st p qs m → BigRatArrayAt st' p qs m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, BigRat.At.mono hExt h1,
      BigRatArrayAt.mono hExt h2⟩

theorem FmpzPolyRawAtCap.mono {st st' : PoolState} {p : BitVec 64} {cs : FmpzPoly} {alloc : Nat}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzPolyRawAtCap st p cs alloc m) :
    FmpzPolyRawAtCap st' p cs alloc m := by
  rcases hm with ⟨cPtr, hs, tail, hlen, hal, hlt, hden, hmem⟩
  exact ⟨cPtr, hs, tail, hlen, hal, hlt, BigIntListDenotes.mono hExt hden, hmem⟩

theorem FmpzPolyAtCap.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzPolyAtCap st p P alloc m) :
    FmpzPolyAtCap st' p P alloc m :=
  ⟨hm.1, FmpzPolyRawAtCap.mono hExt hm.2⟩

theorem FmpzPolyRawAt.mono {st st' : PoolState} {p : BitVec 64} {cs : FmpzPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzPolyRawAt st p cs m) :
    FmpzPolyRawAt st' p cs m := by
  rcases hm with ⟨cPtr, hs, tail, hlen, hlt, hden, hmem⟩
  exact ⟨cPtr, hs, tail, hlen, hlt, BigIntListDenotes.mono hExt hden, hmem⟩

theorem FmpzPolyAt.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzPolyAt st p P m) :
    FmpzPolyAt st' p P m :=
  ⟨hm.1, FmpzPolyRawAt.mono hExt hm.2⟩

theorem FmpzPolyAt.mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st') (hm : (FmpzPolyAt st p P ⋆ R) m) :
    (FmpzPolyAt st' p P ⋆ R) m :=
  sep_mono (P' := FmpzPolyAt st' p P) (fun _ h => FmpzPolyAt.mono hExt h) hm

theorem FmpzPolyReads.mono {st st' : PoolState} {m : Mem 64} {p : BitVec 64} {P : FmpzPoly}
    (hExt : st.Extends st') (h : FmpzPolyReads st m p P) : FmpzPolyReads st' m p P := by
  rcases h with ⟨cPtr, hs, alloc, hnorm, hlen, hle, hlt, hden, h0, h1, h2, hall⟩
  exact ⟨cPtr, hs, alloc, hnorm, hlen, hle, hlt, BigIntListDenotes.mono hExt hden,
    h0, h1, h2, hall⟩

theorem FmpzPolyUnaryRest.mono {st st' : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzPolyUnaryRest st resPtr aPtr A m) :
    FmpzPolyUnaryRest st' resPtr aPtr A m := by
  unfold FmpzPolyUnaryRest at hm ⊢
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact FmpzPolyAt.mono hExt hm

theorem FmpzPolyBinRest.mono {st st' : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzPoly} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpzPolyBinRest st resPtr aPtr bPtr A B m) :
    FmpzPolyBinRest st' resPtr aPtr bPtr A B m := by
  unfold FmpzPolyBinRest at hm ⊢
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact hm
    · simp only [h2, ↓reduceIte] at hm ⊢; exact FmpzPolyAt.mono hExt hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢; exact FmpzPolyAt.mono hExt hm
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢; exact FmpzPolyAt.mono hExt hm
      · simp only [h3, ↓reduceIte] at hm ⊢
        have h1' := FmpzPolyAt.mono_sep hExt hm
        have h2' : (FmpzPolyAt st bPtr B ⋆ FmpzPolyAt st' aPtr A) m := by framecalc using h1'
        have h3' := FmpzPolyAt.mono_sep hExt h2'
        framecalc using h3'

theorem FmpqPolyRawAt.mono {st st' : PoolState} {p : BitVec 64} {cs : FmpzPoly} {den : Int}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpqPolyRawAt st p cs den m) :
    FmpqPolyRawAt st' p cs den m := by
  rcases hm with ⟨cPtr, hd, hs, tail, hdnz, hlen, hlt, hden, hdd, hmem⟩
  exact ⟨cPtr, hd, hs, tail, hdnz, hlen, hlt,
    BigIntListDenotes.mono hExt hden, BigInt.Denotes.mono hExt hdd, hmem⟩

theorem FmpqPolyAt.mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpqPolyAt st p P m) :
    FmpqPolyAt st' p P m := by
  rcases hm with ⟨cs, den, hdpos, hnorm, hz, hgcd, hP, hraw⟩
  exact ⟨cs, den, hdpos, hnorm, hz, hgcd, hP, FmpqPolyRawAt.mono hExt hraw⟩

theorem FmpqPolyAt.mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st') (hm : (FmpqPolyAt st p P ⋆ R) m) :
    (FmpqPolyAt st' p P ⋆ R) m :=
  sep_mono (P' := FmpqPolyAt st' p P) (fun _ h => FmpqPolyAt.mono hExt h) hm

theorem FmpqMatAt.mono {st st' : PoolState} {p : BitVec 64} {M : FmpqMat}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpqMatAt st p M m) :
    FmpqMatAt st' p M m := by
  rcases hm with ⟨ePtr, hwf, hlt, hmem⟩
  refine ⟨ePtr, hwf, hlt, ?_⟩
  have h1 : (BigRatArrayAt st ePtr M.entries ⋆
      (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 M.cols))) m := by framecalc using hmem
  have h2 := sep_mono (P' := BigRatArrayAt st' ePtr M.entries)
    (fun _ h => BigRatArrayAt.mono hExt h) h1
  framecalc using h2

theorem FmpzMpolyAt.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzMpolyAt st p P m) :
    FmpzMpolyAt st' p P m := by
  rcases hm with ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen, hlt, het, hden, hmem⟩
  exact ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen, hlt, het,
    BigIntListDenotes.mono hExt hden, hmem⟩

theorem FmpzMpolyAt.mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st') (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    (FmpzMpolyAt st' p P ⋆ R) m :=
  sep_mono (P' := FmpzMpolyAt st' p P) (fun _ h => FmpzMpolyAt.mono hExt h) hm

theorem FmpzMpolyQAt.mono {st st' : PoolState} {p : BitVec 64} {Q : FmpzMpolyQ}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzMpolyQAt st p Q m) :
    FmpzMpolyQAt st' p Q m := by
  rcases hm with ⟨hcan, hmem⟩
  refine ⟨hcan, ?_⟩
  have h1 := FmpzMpolyAt.mono_sep hExt hmem
  have h2 : (FmpzMpolyAt st (p + 40#64) Q.den ⋆ FmpzMpolyAt st' p Q.num) m := by
    framecalc using h1
  have h3 := FmpzMpolyAt.mono_sep hExt h2
  framecalc using h3

/-! ## 5. Slot/Buf/Cap Weakening, Unpack/Repack, & Aliasing Bundle Helpers -/

theorem fmpzPolyRawAtCap_to_rawAt {st : PoolState} {p : BitVec 64} {cs : FmpzPoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpzPolyRawAtCap st p cs alloc m) : FmpzPolyRawAt st p cs m := by
  rcases hm with ⟨cPtr, hs, tail, hlen, hal, hlt, hden, hmem⟩
  exact ⟨cPtr, hs, tail, hlen, by omega, hden, by simpa [hal] using hmem⟩

theorem fmpzPolyRawAt_to_rawAtCap {st : PoolState} {p : BitVec 64} {cs : FmpzPoly}
    {m : Mem 64} (hm : FmpzPolyRawAt st p cs m) : ∃ alloc, FmpzPolyRawAtCap st p cs alloc m := by
  rcases hm with ⟨cPtr, hs, tail, hlen, hlt, hden, hmem⟩
  exact ⟨hs.length + tail.length, cPtr, hs, tail, hlen, rfl, hlt, hden, hmem⟩

theorem fmpzPolyAtCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpzPolyAtCap st p P alloc m) : FmpzPolyAt st p P m :=
  ⟨hm.1, fmpzPolyRawAtCap_to_rawAt hm.2⟩

theorem fmpzPolyAt_to_atCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {m : Mem 64} (hm : FmpzPolyAt st p P m) : ∃ alloc, FmpzPolyAtCap st p P alloc m := by
  obtain ⟨alloc, hraw⟩ := fmpzPolyRawAt_to_rawAtCap hm.2
  exact ⟨alloc, hm.1, hraw⟩

theorem fmpzPolyRawAtCap_to_bufAt {st : PoolState} {p : BitVec 64} {cs : FmpzPoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpzPolyRawAtCap st p cs alloc m) :
    ∃ ws : List (BitVec 64), ws.length = alloc ∧ FmpzPolyBufAt p cs.length ws m := by
  rcases hm with ⟨cPtr, hs, tail, hlen, hal, hlt, _, hmem⟩
  refine ⟨hs ++ tail, by simp [hal], cPtr, by simp [hlen], by simp [hal, hlt], ?_⟩
  simpa [List.length_append, hal] using hmem

theorem fmpzPolyAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpzPolyAtCap st p P alloc m) : FmpzPolySlotCap p alloc m := by
  obtain ⟨ws, hlen, hbuf⟩ := fmpzPolyRawAtCap_to_bufAt hm.2
  exact ⟨P.length, ws, hlen, hbuf⟩

theorem fmpzPolyRawAt_to_slot {st : PoolState} {p : BitVec 64} {cs : FmpzPoly}
    {m : Mem 64} (hm : FmpzPolyRawAt st p cs m) : FmpzPolySlot p m := by
  obtain ⟨alloc, hcap⟩ := fmpzPolyRawAt_to_rawAtCap hm
  obtain ⟨ws, hlen, hbuf⟩ := fmpzPolyRawAtCap_to_bufAt hcap
  exact ⟨alloc, cs.length, ws, hlen, hbuf⟩

theorem fmpzPolyAt_to_slot {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {m : Mem 64} (hm : FmpzPolyAt st p P m) : FmpzPolySlot p m :=
  fmpzPolyRawAt_to_slot hm.2

theorem fmpzPolyEmptySlot_to_bufAt {p : BitVec 64} {m : Mem 64}
    (hm : FmpzPolyEmptySlot p m) : FmpzPolyBufAt p 0 [] m := by
  rcases hm with ⟨cPtr, hmem⟩
  refine ⟨cPtr, Nat.le_refl 0, by decide, ?_⟩
  have h1 : (cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆ emp) m := by
    framecalc using hmem
  simpa [array64] using h1

theorem fmpzPolyEmptySlot_to_slotCap {p : BitVec 64} {m : Mem 64}
    (hm : FmpzPolyEmptySlot p m) : FmpzPolySlotCap p 0 m :=
  ⟨0, [], rfl, fmpzPolyEmptySlot_to_bufAt hm⟩

theorem fmpzPolyEmptySlot_to_slot {p : BitVec 64} {m : Mem 64}
    (hm : FmpzPolyEmptySlot p m) : FmpzPolySlot p m :=
  ⟨0, fmpzPolyEmptySlot_to_slotCap hm⟩

theorem fmpzPolyBufAt_to_slotCap {p : BitVec 64} {n : Nat} {ws : List (BitVec 64)} {m : Mem 64}
    (hm : FmpzPolyBufAt p n ws m) : FmpzPolySlotCap p ws.length m :=
  ⟨n, ws, rfl, hm⟩

theorem fmpzPolySlotCap_to_slot {p : BitVec 64} {alloc : Nat} {m : Mem 64}
    (hm : FmpzPolySlotCap p alloc m) : FmpzPolySlot p m :=
  ⟨alloc, hm⟩

theorem fmpzPolyBufAt_unpack {p : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyBufAt p n ws ⋆ R) m) :
    ∃ cPtr : BitVec 64,
      n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨cPtr, hle, hlt, hm1⟩, hm2⟩
  refine ⟨cPtr, hle, hlt, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

theorem fmpzPolyBufAt_pack {p cPtr : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hle : n ≤ ws.length) (hlt : ws.length < 2 ^ 58)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m) :
    (FmpzPolyBufAt p n ws ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m := by
    framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨cPtr, hle, hlt, hm1⟩, hm2⟩

theorem fmpzPolySlotCap_unpack {p : BitVec 64} {alloc : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolySlotCap p alloc ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (n : Nat) (ws : List (BitVec 64)),
      n ≤ alloc ∧ ws.length = alloc ∧ alloc < 2 ^ 58 ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨n, ws, hlen, cPtr, hle, hlt, hm1⟩, hm2⟩
  refine ⟨cPtr, n, ws, by omega, hlen, by omega, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, by simpa [hlen] using hm1, hm2⟩
  framecalc using h12

theorem fmpzPolySlotCap_pack {p cPtr : BitVec 64} {n alloc : Nat} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ alloc) (hlen : ws.length = alloc) (hlt : alloc < 2 ^ 58)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m) :
    (FmpzPolySlotCap p alloc ⋆ R) m := by
  have hbuf : (FmpzPolyBufAt p n ws ⋆ R) m :=
    fmpzPolyBufAt_pack (by omega) (by omega) (by simpa [hlen] using hm)
  exact sep_mono (fun _ hb => ⟨n, ws, hlen, hb⟩) hbuf

theorem fmpzPolyAtCap_unpack {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAtCap st p P alloc ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)),
      zPolyIsNormal P ∧ hs.length = P.length ∧ hs.length + tail.length = alloc ∧
      alloc < 2 ^ 58 ∧ BigIntListDenotes st hs P ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hnorm, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩,
    hm2⟩
  refine ⟨cPtr, hs, tail, hnorm, hlen, hal, hlt, hden, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

theorem fmpzPolyAtCap_pack {st : PoolState} {p cPtr : BitVec 64} {P : FmpzPoly}
    {hs tail : List (BitVec 64)} {alloc : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnorm : zPolyIsNormal P) (hlen : hs.length = P.length)
    (hal : hs.length + tail.length = alloc) (hlt : alloc < 2 ^ 58)
    (hden : BigIntListDenotes st hs P)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (FmpzPolyAtCap st p P alloc ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m := by
    framecalc using hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hnorm, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hm2⟩

theorem fmpzPolyAtCap_reads {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAtCap st p P alloc ⋆ R) m) :
    FmpzPolyReads st m p P := by
  obtain ⟨cPtr, hs, tail, hnorm, hlen, hal, hlt, hden, hmem⟩ := fmpzPolyAtCap_unpack hm
  have h0 : (cell64 p cPtr ⋆ (cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R)) m := by
    framecalc using hmem
  have h1 : (cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆ (cell64 p cPtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R)) m := by
    framecalc using hmem
  have h2 : (cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ (cell64 p cPtr ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆ array64 cPtr (hs ++ tail) ⋆ R)) m := by
    framecalc using hmem
  have ha : (array64 cPtr (hs ++ tail) ⋆ (cell64 p cPtr ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ R)) m := by
    framecalc using hmem
  refine ⟨cPtr, hs, alloc, hnorm, hlen, by omega, hlt, hden,
    loadVal_cell64 h0, loadVal_cell64 h1, loadVal_cell64 h2, ?_⟩
  intro i hi
  have hiApp : i < (hs ++ tail).length := by simp; omega
  have hld := loadVal_array64 hiApp ha
  simpa [List.getElem_append_left hi] using hld

theorem fmpzPolyAt_reads {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    FmpzPolyReads st m p P := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hp, hr⟩
  obtain ⟨alloc, hcap⟩ := fmpzPolyAt_to_atCap hp
  exact fmpzPolyAtCap_reads (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hr⟩)

private theorem fmpzPolySlotCap_at_ne {st : PoolState} {p q : BitVec 64} {alloc : Nat}
    {Q : FmpzPoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolySlotCap p alloc ⋆ (FmpzPolyAt st q Q ⋆ R)) m) : p ≠ q := by
  obtain ⟨c1, n1, ws1, _, _, _, h1⟩ := fmpzPolySlotCap_unpack hm
  have h2 : (FmpzPolyAt st q Q ⋆ (cell64 p c1 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n1) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 c1 ws1 ⋆ R)) m := by framecalc using h1
  rcases sep_iff.mp h2 with ⟨m1, m2, hu, hd, ⟨_, c2, hs2, t2, _, _, _, hm1⟩, hm2⟩
  have h3 : ((cell64 q c2 ⋆ cell64 (q + 8#64) (BitVec.ofNat 64 Q.length) ⋆
      cell64 (q + 16#64) (BitVec.ofNat 64 (hs2.length + t2.length)) ⋆ array64 c2 (hs2 ++ t2)) ⋆
      (cell64 p c1 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n1) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 c1 ws1 ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have h4 : (cell64 p c1 ⋆ cell64 q c2 ⋆
      (cell64 (q + 8#64) (BitVec.ofNat 64 Q.length) ⋆
       cell64 (q + 16#64) (BitVec.ofNat 64 (hs2.length + t2.length)) ⋆ array64 c2 (hs2 ++ t2) ⋆
       cell64 (p + 8#64) (BitVec.ofNat 64 n1) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 c1 ws1 ⋆ R)) m := by
    framecalc using h3
  exact cell64_sep_ne h4

private theorem fmpzPolyAt_sep_ne {st : PoolState} {p q : BitVec 64} {P Q : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyAt st p P ⋆ (FmpzPolyAt st q Q ⋆ R)) m) : p ≠ q := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hp, hr⟩
  obtain ⟨alloc, hcap⟩ := fmpzPolyAt_to_atCap hp
  exact fmpzPolySlotCap_at_ne (sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyAtCap_to_slotCap hcap, hr⟩)

theorem fmpzPolyUnaryPre_disjoint {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R) m) :
    resPtr ≠ aPtr ∧ (FmpzPolyUnaryPre st resPtr aPtr A alloc dRes ⋆ R) m := by
  have hm0 : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ (FmpzPolyAt st aPtr A ⋆ R)) m := by
    framecalc using hm
  have hne : resPtr ≠ aPtr := fmpzPolySlotCap_at_ne (withDom_elim hm0)
  refine ⟨hne, ?_⟩
  unfold FmpzPolyUnaryPre
  simp only [hne, ↓reduceIte]
  framecalc using hm

theorem fmpzPolyUnaryPre_inplace {st : PoolState} {p : BitVec 64} {A : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p A alloc) dRes ⋆ R) m) :
    (FmpzPolyUnaryPre st p p A alloc dRes ⋆ R) m := by
  simpa [FmpzPolyUnaryPre] using hm

theorem fmpzPolyUnaryPost_disjoint {st : PoolState} {resPtr aPtr : BitVec 64} {A Res : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ aPtr)
    (hm : (FmpzPolyUnaryPost st resPtr aPtr A Res alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st resPtr Res alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R) m := by
  unfold FmpzPolyUnaryPost FmpzPolyUnaryRest at hm
  simp only [hne, ↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyUnaryPost_inplace {st : PoolState} {p : BitVec 64} {A Res : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryPost st p p A Res alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st p Res alloc) dRes ⋆ R) m := by
  unfold FmpzPolyUnaryPost FmpzPolyUnaryRest at hm
  simp only [↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyUnaryFail_disjoint {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ aPtr)
    (hm : (FmpzPolyUnaryFail st resPtr aPtr A alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R) m := by
  unfold FmpzPolyUnaryFail FmpzPolyUnaryRest at hm
  simp only [hne, ↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyUnaryFail_inplace {st : PoolState} {p : BitVec 64} {A : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryFail st p p A alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p alloc) dRes ⋆ R) m := by
  unfold FmpzPolyUnaryFail FmpzPolyUnaryRest at hm
  simp only [↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyUnaryPre_reads {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryPre st resPtr aPtr A alloc dRes ⋆ R) m) :
    FmpzPolyReads st m aPtr A := by
  unfold FmpzPolyUnaryPre at hm
  by_cases h : resPtr = aPtr
  · subst h; simp only [↓reduceIte] at hm
    exact fmpzPolyAtCap_reads (withDom_elim hm)
  · simp only [h, ↓reduceIte] at hm
    exact fmpzPolyAt_reads (by framecalc using hm)

theorem fmpzPolyUnaryPre_to_res {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {m : Mem 64}
    (hm : FmpzPolyUnaryPre st resPtr aPtr A alloc dRes m) :
    (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyUnaryRest st resPtr aPtr A) m := by
  unfold FmpzPolyUnaryPre at hm
  unfold FmpzPolyUnaryRest
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢
    rw [sep_emp]
    exact ⟨fmpzPolyAtCap_to_slotCap hm.1, hm.2⟩
  · simp only [h, ↓reduceIte] at hm ⊢
    exact hm

theorem fmpzPolyBinPre_disjoint {st : PoolState} {resPtr aPtr bPtr : BitVec 64} {A B : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
      FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m) :
    resPtr ≠ aPtr ∧ resPtr ≠ bPtr ∧ aPtr ≠ bPtr ∧
    (FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes ⋆ R) m := by
  have hm1 : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
      (FmpzPolyAt st aPtr A ⋆ (FmpzPolyAt st bPtr B ⋆ R))) m := by framecalc using hm
  have h1 : resPtr ≠ aPtr := fmpzPolySlotCap_at_ne (withDom_elim hm1)
  have hm2 : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
      (FmpzPolyAt st bPtr B ⋆ (FmpzPolyAt st aPtr A ⋆ R))) m := by framecalc using hm
  have h2 : resPtr ≠ bPtr := fmpzPolySlotCap_at_ne (withDom_elim hm2)
  have hm3 : (FmpzPolyAt st aPtr A ⋆ (FmpzPolyAt st bPtr B ⋆
      (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ R))) m := by framecalc using hm
  have h3 : aPtr ≠ bPtr := fmpzPolyAt_sep_ne hm3
  refine ⟨h1, h2, h3, ?_⟩
  unfold FmpzPolyBinPre
  simp only [h1, h2, h3, ↓reduceIte]
  framecalc using hm

theorem fmpzPolyBinPre_inplace_l {st : PoolState} {resPtr bPtr : BitVec 64} {A B : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st resPtr A alloc) dRes ⋆ FmpzPolyAt st bPtr B ⋆ R) m) :
    resPtr ≠ bPtr ∧ (FmpzPolyBinPre st resPtr resPtr bPtr A B alloc dRes ⋆ R) m := by
  have hm0 : (WithDom (FmpzPolyAtCap st resPtr A alloc) dRes ⋆ (FmpzPolyAt st bPtr B ⋆ R)) m := by
    framecalc using hm
  have hslot : (FmpzPolySlotCap resPtr alloc ⋆ (FmpzPolyAt st bPtr B ⋆ R)) m :=
    sep_mono (fun _ h => fmpzPolyAtCap_to_slotCap h) (withDom_elim hm0)
  have hne : resPtr ≠ bPtr := fmpzPolySlotCap_at_ne hslot
  refine ⟨hne, ?_⟩
  unfold FmpzPolyBinPre
  simp only [↓reduceIte, hne]
  framecalc using hm

theorem fmpzPolyBinPre_inplace_r {st : PoolState} {resPtr aPtr : BitVec 64} {A B : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st resPtr B alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R) m) :
    resPtr ≠ aPtr ∧ (FmpzPolyBinPre st resPtr aPtr resPtr A B alloc dRes ⋆ R) m := by
  have hm0 : (WithDom (FmpzPolyAtCap st resPtr B alloc) dRes ⋆ (FmpzPolyAt st aPtr A ⋆ R)) m := by
    framecalc using hm
  have hslot : (FmpzPolySlotCap resPtr alloc ⋆ (FmpzPolyAt st aPtr A ⋆ R)) m :=
    sep_mono (fun _ h => fmpzPolyAtCap_to_slotCap h) (withDom_elim hm0)
  have hne : resPtr ≠ aPtr := fmpzPolySlotCap_at_ne hslot
  refine ⟨hne, ?_⟩
  unfold FmpzPolyBinPre
  simp only [hne, ↓reduceIte]
  framecalc using hm

theorem fmpzPolyBinPre_same_in {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R) m) :
    resPtr ≠ aPtr ∧ (FmpzPolyBinPre st resPtr aPtr aPtr A A alloc dRes ⋆ R) m := by
  have hm0 : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ (FmpzPolyAt st aPtr A ⋆ R)) m := by
    framecalc using hm
  have hne : resPtr ≠ aPtr := fmpzPolySlotCap_at_ne (withDom_elim hm0)
  refine ⟨hne, ?_⟩
  unfold FmpzPolyBinPre
  simp only [hne, ↓reduceIte]
  have h0 : ((WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A) ⋆ R) m := by
    framecalc using hm
  exact sep_mono (fun _ hm1 => ⟨trivial, hm1⟩) h0

theorem fmpzPolyBinPre_inplace_both {st : PoolState} {p : BitVec 64} {A : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p A alloc) dRes ⋆ R) m) :
    (FmpzPolyBinPre st p p p A A alloc dRes ⋆ R) m := by
  unfold FmpzPolyBinPre
  simp only [↓reduceIte]
  exact sep_mono (fun _ hm1 => ⟨trivial, hm1⟩) hm

theorem fmpzPolyBinPost_disjoint {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B Res : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : resPtr ≠ aPtr) (h2 : resPtr ≠ bPtr) (h3 : aPtr ≠ bPtr)
    (hm : (FmpzPolyBinPost st resPtr aPtr bPtr A B Res alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st resPtr Res alloc) dRes ⋆
      FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m := by
  unfold FmpzPolyBinPost FmpzPolyBinRest at hm
  simp only [h1, h2, h3, ↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyBinPost_inplace_l {st : PoolState} {resPtr bPtr : BitVec 64}
    {A B Res : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ bPtr)
    (hm : (FmpzPolyBinPost st resPtr resPtr bPtr A B Res alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st resPtr Res alloc) dRes ⋆ FmpzPolyAt st bPtr B ⋆ R) m := by
  unfold FmpzPolyBinPost FmpzPolyBinRest at hm
  simp only [↓reduceIte, hne] at hm
  framecalc using hm

theorem fmpzPolyBinPost_inplace_r {st : PoolState} {resPtr aPtr : BitVec 64}
    {A B Res : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ aPtr)
    (hm : (FmpzPolyBinPost st resPtr aPtr resPtr A B Res alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st resPtr Res alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R) m := by
  unfold FmpzPolyBinPost FmpzPolyBinRest at hm
  simp only [hne, ↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyBinPost_same_in {st : PoolState} {resPtr aPtr : BitVec 64}
    {A Res : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ aPtr)
    (hm : (FmpzPolyBinPost st resPtr aPtr aPtr A A Res alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st resPtr Res alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R) m := by
  unfold FmpzPolyBinPost FmpzPolyBinRest at hm
  simp only [hne, ↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyBinPost_inplace_both {st : PoolState} {p : BitVec 64}
    {A Res : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinPost st p p p A A Res alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st p Res alloc) dRes ⋆ R) m := by
  unfold FmpzPolyBinPost FmpzPolyBinRest at hm
  simp only [↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyBinFail_disjoint {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : resPtr ≠ aPtr) (h2 : resPtr ≠ bPtr) (h3 : aPtr ≠ bPtr)
    (hm : (FmpzPolyBinFail st resPtr aPtr bPtr A B alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
      FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m := by
  unfold FmpzPolyBinFail FmpzPolyBinRest at hm
  simp only [h1, h2, h3, ↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyBinFail_inplace_l {st : PoolState} {resPtr bPtr : BitVec 64}
    {A B : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ bPtr)
    (hm : (FmpzPolyBinFail st resPtr resPtr bPtr A B alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st bPtr B ⋆ R) m := by
  unfold FmpzPolyBinFail FmpzPolyBinRest at hm
  simp only [↓reduceIte, hne] at hm
  framecalc using hm

theorem fmpzPolyBinFail_inplace_r {st : PoolState} {resPtr aPtr : BitVec 64}
    {A B : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ aPtr)
    (hm : (FmpzPolyBinFail st resPtr aPtr resPtr A B alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R) m := by
  unfold FmpzPolyBinFail FmpzPolyBinRest at hm
  simp only [hne, ↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyBinFail_same_in {st : PoolState} {resPtr aPtr : BitVec 64}
    {A : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ aPtr)
    (hm : (FmpzPolyBinFail st resPtr aPtr aPtr A A alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R) m := by
  unfold FmpzPolyBinFail FmpzPolyBinRest at hm
  simp only [hne, ↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyBinFail_inplace_both {st : PoolState} {p : BitVec 64}
    {A : FmpzPoly} {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinFail st p p p A A alloc dRes ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p alloc) dRes ⋆ R) m := by
  unfold FmpzPolyBinFail FmpzPolyBinRest at hm
  simp only [↓reduceIte] at hm
  framecalc using hm

theorem fmpzPolyBinPre_reads {st : PoolState} {resPtr aPtr bPtr : BitVec 64} {A B : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes ⋆ R) m) :
    FmpzPolyReads st m aPtr A ∧ FmpzPolyReads st m bPtr B := by
  unfold FmpzPolyBinPre at hm
  by_cases h1 : resPtr = aPtr
  · subst h1; simp only [↓reduceIte] at hm
    by_cases h2 : resPtr = bPtr
    · subst h2; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hres⟩, hr⟩
      subst hAB
      have hrd := fmpzPolyAtCap_reads (withDom_elim (sep_iff.mpr ⟨m1, m2, hu, hd, hres, hr⟩))
      exact ⟨hrd, hrd⟩
    · simp only [h2, ↓reduceIte] at hm
      exact ⟨fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm)),
        fmpzPolyAt_reads (by framecalc using hm)⟩
  · simp only [h1, ↓reduceIte] at hm
    by_cases h2 : resPtr = bPtr
    · subst h2; simp only [↓reduceIte] at hm
      exact ⟨fmpzPolyAt_reads (by framecalc using hm),
        fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm))⟩
    · simp only [h2, ↓reduceIte] at hm
      by_cases h3 : aPtr = bPtr
      · subst h3; simp only [↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, h12⟩, hr⟩
        subst hAB
        have hm' : ((WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, h12, hr⟩
        have hm'' : (FmpzPolyAt st aPtr A ⋆
            (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ R)) m := by framecalc using hm'
        have hrd := fmpzPolyAt_reads hm''
        exact ⟨hrd, hrd⟩
      · simp only [h3, ↓reduceIte] at hm
        have hmA : (FmpzPolyAt st aPtr A ⋆
            (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st bPtr B ⋆ R)) m := by
          framecalc using hm
        have hmB : (FmpzPolyAt st bPtr B ⋆
            (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ R)) m := by
          framecalc using hm
        exact ⟨fmpzPolyAt_reads hmA, fmpzPolyAt_reads hmB⟩

theorem fmpzPolyBinPre_to_res {st : PoolState} {resPtr aPtr bPtr : BitVec 64} {A B : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {m : Mem 64}
    (hm : FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes m) :
    (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyBinRest st resPtr aPtr bPtr A B) m := by
  unfold FmpzPolyBinPre at hm
  unfold FmpzPolyBinRest
  by_cases h1 : resPtr = aPtr
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : aPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢
      rw [sep_emp]
      exact ⟨fmpzPolyAtCap_to_slotCap hm.2.1, hm.2.2⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact sep_mono (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩) hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact sep_mono (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩) hm
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact hm.2
      · simp only [h3, ↓reduceIte] at hm ⊢
        framecalc using hm

theorem flintPolyCtx_unpack {ctxPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ R) m) :
    ∃ poolPtr arenaPtr : BitVec 64,
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
       BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨poolPtr, arenaPtr, hm1⟩, hm2⟩
  refine ⟨poolPtr, arenaPtr, ?_⟩
  have h12 : ((cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

theorem flintPolyCtx_repack {ctxPtr poolPtr arenaPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ R) m) :
    (FlintPolyCtxAt ctxPtr st ar ⋆ R) m := by
  have h1 : ((cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar) ⋆ R) m := by framecalc using hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨poolPtr, arenaPtr, hm1⟩, hm2⟩

end

end LeanQbe.T.Examples.Flint.Proofs
