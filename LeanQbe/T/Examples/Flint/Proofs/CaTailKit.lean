/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# Shared Calcium Tail WP Combinator Toolkit (`Flint/Proofs/CaTailKit.lean`)

Reusable separation-logic, array, retirement, arena-allocation, `CaPolyRaw`, `CaPolyArrayAt`,
`CaMatRaw`, and canonical-zero combinators shared across `CaPoly`, `CaPolyOps`, `CaMat`,
`CaMatOps`, `CaSqrt`, `CaSqrtOps`, `CaTrans`, `CaTransOps`, and `CaDecide`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Address Arithmetic & `CaFullSlotsAt` / `CaFullArrayAt` Algebra -/

theorem bv64_mul_144_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (144 * a) + BitVec.ofNat 64 (144 * b) =
      p + BitVec.ofNat 64 (144 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [← Nat.add_mod, ← Nat.mul_add]

theorem bv64_mul_144_succ (p : BitVec 64) (n : Nat) :
    p + BitVec.ofNat 64 (144 * n) + 144#64 = p + BitVec.ofNat 64 (144 * (n + 1)) := by
  simpa only [Nat.mul_one] using bv64_mul_144_add p n 1

theorem bv64_mul_144_eq (n : Nat) :
    BitVec.ofNat 64 n * 144#64 = BitVec.ofNat 64 (144 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (144#64 : BitVec 64).toNat = 144 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_24_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (24 * a) + BitVec.ofNat 64 (24 * b) =
      p + BitVec.ofNat 64 (24 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [← Nat.add_mod, ← Nat.mul_add]

theorem bv64_mul_24_succ (p : BitVec 64) (n : Nat) :
    p + BitVec.ofNat 64 (24 * n) + 24#64 = p + BitVec.ofNat 64 (24 * (n + 1)) := by
  simpa only [Nat.mul_one] using bv64_mul_24_add p n 1

theorem bv64_mul_24_eq (n : Nat) :
    BitVec.ofNat 64 n * 24#64 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_ofNat_add_one {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat]

theorem bv64_ofNat_sub_one {n : Nat} (hpos : 1 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hn' : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn']; exact hpos), hn',
    show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem caFullSlotsAt_add {p : BitVec 64} {a b : Nat} {m : Mem 64} :
    CaFullSlotsAt p (a + b) m ↔
      (CaFullSlotsAt p a ⋆ CaFullSlotsAt (p + BitVec.ofNat 64 (144 * a)) b) m := by
  induction a generalizing p m with
  | zero => simp [CaFullSlotsAt, emp_sep]
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega]; simp only [CaFullSlotsAt]
    have haddr : p + 144#64 + BitVec.ofNat 64 (144 * k) =
        p + BitVec.ofNat 64 (144 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [← Nat.add_mod, show 144 + 144 * k = 144 * (k + 1) by omega]
    constructor
    · intro h; obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2; rw [haddr] at h2'
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩; framecalc using h0
    · intro h
      have h0 : (CaFullSlot p ⋆ (CaFullSlotsAt (p + 144#64) k ⋆
          CaFullSlotsAt (p + BitVec.ofNat 64 (144 * (k + 1))) b)) m := by framecalc using h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      rw [← haddr] at h2; exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

theorem caFullSlotsAt_add_eq {p : BitVec 64} {a b : Nat} :
    CaFullSlotsAt p (a + b) =
      (CaFullSlotsAt p a ⋆ CaFullSlotsAt (p + BitVec.ofNat 64 (144 * a)) b) :=
  funext fun _ => propext caFullSlotsAt_add

theorem caFullArrayAt_append_eq {st : PoolState} {p : BitVec 64} {xs ys : List CaElemRef} :
    CaFullArrayAt st p (xs ++ ys) =
      (CaFullArrayAt st p xs ⋆ CaFullArrayAt st (p + BitVec.ofNat 64 (144 * xs.length)) ys) :=
  funext fun _ => propext caFullArrayAt_append

theorem caFullArrayAt_to_caFullSlotsAt {st : PoolState} {p : BitVec 64} :
    ∀ {xs : List CaElemRef} {m : Mem 64},
      CaFullArrayAt st p xs m → CaFullSlotsAt p xs.length m
  | [], _, hm => hm
  | _ :: _, _, hm => by
    simp only [CaFullArrayAt, List.length_cons, CaFullSlotsAt] at hm ⊢
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, caFullAt_to_caFullSlot h1,
      caFullArrayAt_to_caFullSlotsAt h2⟩

theorem region_to_caFullSlotsAt {p : BitVec 64} :
    ∀ {n : Nat} {m : Mem 64}, 144 * n ≤ 2 ^ 64 → region p (144 * n) m → CaFullSlotsAt p n m
  | 0, _, _, hm => by simpa [region_zero, CaFullSlotsAt] using hm
  | k + 1, _, hle, hm => by
    rw [show 144 * (k + 1) = 144 + 144 * k by omega, region_split (by omega)] at hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, caHdrSlot_to_caFullSlot h1,
      region_to_caFullSlotsAt (by omega) h2⟩

theorem caFullArrayAt_split_elem {st : PoolState} {p : BitVec 64} {xs : List CaElemRef}
    {i : Nat} (hi : i < xs.length) :
    CaFullArrayAt st p xs =
      (CaFullArrayAt st p (xs.take i) ⋆
       CaFullAt st (p + BitVec.ofNat 64 (144 * i)) (xs[i]'hi) ⋆
       CaFullArrayAt st (p + BitVec.ofNat 64 (144 * (i + 1))) (xs.drop (i + 1))) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi) :: xs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i xs).symm
  funext m; apply propext
  conv => lhs; rw [hsp]
  rw [caFullArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)]
  simp only [CaFullArrayAt, bv64_mul_144_succ]
  constructor <;> (intro h; framecalc using h)

theorem caFullArrayAt_set {st : PoolState} {p : BitVec 64} {xs : List CaElemRef}
    {i : Nat} (hi : i < xs.length) (x' : CaElemRef) {m : Mem 64}
    (hm : (CaFullArrayAt st p (xs.take i) ⋆
           CaFullAt st (p + BitVec.ofNat 64 (144 * i)) x' ⋆
           CaFullArrayAt st (p + BitVec.ofNat 64 (144 * (i + 1))) (xs.drop (i + 1))) m) :
    CaFullArrayAt st p (xs.set i x') m := by
  have hsp : xs.set i x' = xs.take i ++ x' :: xs.drop (i + 1) := by
    simp only [List.set_eq_take_append_cons_drop, hi, ↓reduceIte]
  rw [hsp, caFullArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)]
  simp only [CaFullArrayAt, bv64_mul_144_succ]; framecalc using hm

/-! ## 2. Arena Allocation & Retirement Combinators -/

theorem caCtxFullAt_retire_fullSlot {L : CaCtxLayout} {ctxPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot p ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_slot har hm
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_region har1 (by decide)
    (by unfold CaHdrSlot at hm1; framecalc using hm1 :
      (CaCtxFullAt L ctxPtr st ar1 cs ⋆ region p 144 ⋆ R) m)
  exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, hm2⟩

theorem caCtxFullAt_retire_fullAt {L : CaCtxLayout} {ctxPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullAt st p x ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  have hS := sep_mono (P' := CaFullSlot p) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm : (CaFullAt st p x ⋆ (CaCtxFullAt L ctxPtr st ar cs ⋆ R)) m)
  exact caCtxFullAt_retire_fullSlot har (by framecalc using hS)

theorem caCtxFullAt_retire_slots {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {cs : CaCtxState} :
    ∀ {n : Nat} {p : BitVec 64} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64},
      ar.Wf → (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlotsAt p n ⋆ R) m →
      ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m
  | 0, _, ar, _, _, har, hm => by
    simp only [CaFullSlotsAt] at hm
    exact ⟨ar, har, ArenaState.Extends.refl ar, by framecalc using hm⟩
  | k + 1, p, ar, R, m, har, hm => by
    simp only [CaFullSlotsAt] at hm
    obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_fullSlot har
      (by framecalc using hm :
        (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot p ⋆ (CaFullSlotsAt (p + 144#64) k ⋆ R)) m)
    obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_slots har1
      (by framecalc using hm1 :
        (CaCtxFullAt L ctxPtr st ar1 cs ⋆ CaFullSlotsAt (p + 144#64) k ⋆ R) m)
    exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, hm2⟩

theorem caCtxFullAt_retire_array {L : CaCtxLayout} {ctxPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {xs : List CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullArrayAt st p xs ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  have h1 := sep_mono (P' := CaFullSlotsAt p xs.length)
    (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
    (by framecalc using hm : (CaFullArrayAt st p xs ⋆ (CaCtxFullAt L ctxPtr st ar cs ⋆ R)) m)
  exact caCtxFullAt_retire_slots har (by framecalc using h1)

theorem caCtxFullAt_retire_polySlot {L : CaCtxLayout} {ctxPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolySlot p ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  obtain ⟨mP, mO, hu, hd, ⟨cPtr, len, alloc, _, _, hP⟩, hO⟩ := sep_iff.mp
    (by framecalc using hm : (CaPolySlot p ⋆ (CaCtxFullAt L ctxPtr st ar cs ⋆ R)) m)
  have hFlat := sep_iff.mpr ⟨mP, mO, hu, hd, hP, hO⟩
  have hReg24 : (region p 24 ⋆ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlotsAt cPtr alloc ⋆ R)) m :=
    by
    have h0 := sep_mono (P' := region p 8) (fun _ h => cell64_to_region h)
      (by framecalc using hFlat : (cell64 p cPtr ⋆ (cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaCtxFullAt L ctxPtr st ar cs ⋆
        CaFullSlotsAt cPtr alloc ⋆ R)) m)
    have h1 := sep_mono (P' := region (p + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h0 : (cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
        (region p 8 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
         CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlotsAt cPtr alloc ⋆ R)) m)
    have h2 := sep_mono (P' := region (p + 16#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h1 : (cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
        (region p 8 ⋆ region (p + 8#64) 8 ⋆
         CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlotsAt cPtr alloc ⋆ R)) m)
    have hm1 := region_merge_step (p := p) (a := 8) (b := 8) (by decide)
      (by framecalc using h2 : (region p 8 ⋆ region (p + 8#64) 8 ⋆
        (region (p + 16#64) 8 ⋆ CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlotsAt cPtr alloc ⋆ R)) m)
    have hm2 := region_merge_step (p := p) (a := 16) (b := 8) (by decide)
      (by framecalc using hm1 : (region p 16 ⋆ region (p + 16#64) 8 ⋆
        (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlotsAt cPtr alloc ⋆ R)) m)
    framecalc using hm2
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_region har (by decide)
    (by framecalc using hReg24 :
      (CaCtxFullAt L ctxPtr st ar cs ⋆ region p 24 ⋆ (CaFullSlotsAt cPtr alloc ⋆ R)) m)
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_slots har1
    (by framecalc using hm1 :
      (CaCtxFullAt L ctxPtr st ar1 cs ⋆ CaFullSlotsAt cPtr alloc ⋆ R) m)
  exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, hm2⟩

/-- One-step arena allocation combinator through `CaCtxFullAt`. -/
theorem wp_ca_arena_alloc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {a1 a2 : Arg Val i64} {bytes : BitVec 64} {al : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (har : ar.Wf) (ha1 : a1.val = L.arenaPtr) (ha2 : a2.val = bytes)
    (hal : ((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8 = al)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m)
    (hFail : ∀ m', (CaCtxFullAt L ctx st ar cs ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')
    (hOk : ∀ (p : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      p ≠ 0#64 → ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctx st ar' cs ⋆ region p al ⋆ R) m' → wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc" (a1, a2, ()) k) m := by
  obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena hm
  refine wp_call_spec hAlloc ?_; dsimp only [vals]; rw [ha1, ha2]
  refine ⟨ar, FA ⋆ R, har, by framecalc using hSp, fun ptr m1 hRet => ?_⟩
  rcases hRet with ⟨rfl, hm1⟩ | ⟨_, hne, _, har1, hExt1, hm1⟩
  · exact hFail m1 (hRe ar R m1 (by framecalc using hm1))
  · rw [hal] at har1 hExt1 hm1
    exact hOk ptr (ar.bump al) m1 hne har1 hExt1
      (by have h := hRe (ar.bump al) (region ptr al ⋆ R) m1 (by framecalc using hm1)
          framecalc using h)

/-! ## 3. Disjointness, `CaUnaryPre` / `CaBinPre`, & Zero-Check Combinators -/

private theorem mem_of_caFullSlot_off {p : BitVec 64} {k : Nat} (hk : k < 18) {m : Mem 64}
    (h : CaFullSlot p m) : p + BitVec.ofNat 64 (8 * k) ∈ m := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨m1, m2, rfl, _, hreg, _⟩ := sep_iff.mp hD
  unfold CaHdrSlot at hreg
  rw [show (144 : Nat) = 8 * k + (8 + (144 - 8 * k - 8)) by omega,
    region_split (by omega), region_split (by omega)] at hreg
  obtain ⟨_, mR, rfl, _, _, hR⟩ := sep_iff.mp hreg
  obtain ⟨mA, _, rfl, _, hA, _⟩ := sep_iff.mp hR
  obtain ⟨w, hw⟩ := region8_to_cell64 hA
  have hp : p + BitVec.ofNat 64 (8 * k) ∈ mA := by
    rw [← hw, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  simp only [union_eq, mem_union_iff]; exact Or.inl (Or.inr (Or.inl hp))

private theorem mem_of_caFullSlot {p : BitVec 64} {m : Mem 64} (h : CaFullSlot p m) : p ∈ m := by
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    mem_of_caFullSlot_off (k := 0) (by decide) h

/-- Any `CaFullArrayAt` in `Mem 64` has length `≤ 128102389400760776` (so `24 * n < 2^64`). -/
theorem caFullArrayAt_length_bound {st : PoolState} {p : BitVec 64} {xs : List CaElemRef}
    {m : Mem 64} (hm : CaFullArrayAt st p xs m) : xs.length ≤ 128102389400760776 := by
  apply Classical.byContradiction; intro hgt
  have hM : 128102389400760776 < xs.length := by omega
  rw [caFullArrayAt_split_elem hM] at hm
  have htkLen : 0 < (xs.take 128102389400760776).length := by
    rw [List.length_take_of_le (Nat.le_of_lt hM)]; decide
  obtain ⟨mPre, mTail, rfl, hd, hPre, hTail⟩ := sep_iff.mp
    (by framecalc using hm :
      (CaFullArrayAt st p (xs.take 128102389400760776) ⋆
       (CaFullAt st (p + BitVec.ofNat 64 (144 * 128102389400760776))
          (xs[128102389400760776]'hM) ⋆
        CaFullArrayAt st (p + BitVec.ofNat 64 (144 * (128102389400760776 + 1)))
          (xs.drop (128102389400760776 + 1)))) m)
  rw [caFullArrayAt_split_elem htkLen] at hPre
  obtain ⟨m0, w1, rfl, _, hC0, _⟩ := sep_iff.mp
    (by framecalc using hPre :
      (CaFullAt st (p + BitVec.ofNat 64 (144 * 0)) ((xs.take 128102389400760776)[0]'htkLen) ⋆
       (CaFullArrayAt st p ((xs.take 128102389400760776).take 0) ⋆
        CaFullArrayAt st (p + BitVec.ofNat 64 (144 * (0 + 1)))
          ((xs.take 128102389400760776).drop 1))) mPre)
  obtain ⟨mM, w2, rfl, _, hCM, _⟩ := sep_iff.mp hTail
  have hmem0 : p + 128#64 ∈ m0 := by
    have h1 := mem_of_caFullSlot_off (k := 16) (by decide) (caFullAt_to_caFullSlot hC0)
    simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h1
  have hmemM : p + 128#64 ∈ mM := by
    have h1 := mem_of_caFullSlot (caFullAt_to_caFullSlot hCM)
    have heq : BitVec.ofNat 64 (144 * 128102389400760776) = 128#64 := by decide
    rwa [heq] at h1
  have h1 : p + 128#64 ∈ m0.union w1 := by simp only [union_eq, mem_union_iff]; exact Or.inl hmem0
  have h2 : p + 128#64 ∈ mM.union w2 := by simp only [union_eq, mem_union_iff]; exact Or.inl hmemM
  exact (eq_empty_iff_forall_not_mem.mp hd (p + 128#64))
    (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩)

private theorem mem_of_loadVal_i64 {p v : BitVec 64} {m : Mem 64}
    (h : loadVal m i64 p = some v) : p ∈ m := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := h
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)

private theorem caReads_load0 {st : PoolState} {m : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (h : CaReads st m p x) : ∃ v : BitVec 64, loadVal m i64 p = some v := by
  cases x with
  | rat _ => exact ⟨0#64, h.1⟩
  | nf fi _ => exact ⟨BitVec.ofNat 64 fi, h.1⟩
  | mpolyQ fi _ _ => exact ⟨BitVec.ofNat 64 fi, h.1⟩
  | special _ => exact h.1

theorem caFullSlot_caReads_to_unaryPre {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {dst src : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullSlot dst ⋆ R) m) (hRead : ∀ mR, R mR → CaReads st mR src x) :
    (CaUnaryPre L st cs dst src x R) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  have hne : dst ≠ src := by
    intro heq; subst heq
    obtain ⟨v, hv⟩ := caReads_load0 (hRead m2 h2)
    exact (eq_empty_iff_forall_not_mem.mp hd dst)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨mem_of_caFullSlot h1, mem_of_loadVal_i64 hv⟩)
  unfold CaUnaryPre; simp only [hne, ↓reduceIte]
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ⟨fun _ => Or.inl (hRead m2 h2), h2⟩⟩

theorem caFullSlot_caReads_to_binPre_disj {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res xPtr yPtr : BitVec 64} {x y : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullSlot res ⋆ R) m)
    (hRx : ∀ mR, R mR → CaReads st mR xPtr x) (hRy : ∀ mR, R mR → CaReads st mR yPtr y) :
    (CaBinPre L st cs res xPtr yPtr x y R) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  have hnx : res ≠ xPtr := by
    intro heq; subst heq; obtain ⟨v, hv⟩ := caReads_load0 (hRx m2 h2)
    exact (eq_empty_iff_forall_not_mem.mp hd res)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨mem_of_caFullSlot h1, mem_of_loadVal_i64 hv⟩)
  have hny : res ≠ yPtr := by
    intro heq; subst heq; obtain ⟨v, hv⟩ := caReads_load0 (hRy m2 h2)
    exact (eq_empty_iff_forall_not_mem.mp hd res)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨mem_of_caFullSlot h1, mem_of_loadVal_i64 hv⟩)
  unfold CaBinPre; simp only [hnx, hny, ↓reduceIte]
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1,
    ⟨fun _ => Or.inl (hRx m2 h2), fun _ => Or.inl (hRy m2 h2), h2⟩⟩

theorem caFullAt_caReads_to_binPre_self {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {acc yPtr : BitVec 64} {xa y : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st acc xa ⋆ R) m) (hRead : ∀ mR, R mR → CaReads st mR yPtr y) :
    (CaBinPre L st cs acc acc yPtr xa y R) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  have hne : acc ≠ yPtr := by
    intro heq; subst heq; obtain ⟨v, hv⟩ := caReads_load0 (hRead m2 h2)
    exact (eq_empty_iff_forall_not_mem.mp hd acc)
      (by rw [inter_eq, mem_inter_iff]
          exact ⟨mem_of_caFullSlot (caFullAt_to_caFullSlot h1), mem_of_loadVal_i64 hv⟩)
  unfold CaBinPre; simp only [↓reduceIte, hne]
  exact sep_iff.mpr
    ⟨m1, m2, rfl, hd, h1, ⟨fun h => absurd rfl h, fun _ => Or.inl (hRead m2 h2), h2⟩⟩

theorem caFullAt_caReads_to_binPre_self_right {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {acc xPtr : BitVec 64} {x ya : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st acc ya ⋆ R) m) (hRead : ∀ mR, R mR → CaReads st mR xPtr x) :
    (CaBinPre L st cs acc xPtr acc x ya R) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  have hne : acc ≠ xPtr := by
    intro heq; subst heq; obtain ⟨v, hv⟩ := caReads_load0 (hRead m2 h2)
    exact (eq_empty_iff_forall_not_mem.mp hd acc)
      (by rw [inter_eq, mem_inter_iff]
          exact ⟨mem_of_caFullSlot (caFullAt_to_caFullSlot h1), mem_of_loadVal_i64 hv⟩)
  unfold CaBinPre; simp only [hne, ↓reduceIte]
  exact sep_iff.mpr
    ⟨m1, m2, rfl, hd, h1, ⟨fun _ => Or.inl (hRead m2 h2), fun h => absurd rfl h, h2⟩⟩

theorem caFullAt_to_binPre_self_ctx {L : CaCtxLayout} {ctxPtr acc yPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xa y : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullAt st acc xa ⋆ R) m)
    (hRead : ∀ mR, R mR → CaReadable L st cs mR yPtr y) :
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaBinPre L st cs acc acc yPtr xa y R) m := by
  obtain ⟨mCtx, mAR, hu1, hd1, hCtx, hAR⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ (CaFullAt st acc xa ⋆ R)) m)
  obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hAR
  have hne : acc ≠ yPtr := by
    intro heq; subst heq
    have hmemA : acc ∈ mA := mem_of_caFullSlot (caFullAt_to_caFullSlot hA)
    rcases hRead mR hR with hr | ⟨aidx, hlt, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hld0, _⟩
    · obtain ⟨v, hv⟩ := caReads_load0 hr
      exact (eq_empty_iff_forall_not_mem.mp hd2 acc)
        (by rw [inter_eq, mem_inter_iff]; exact ⟨hmemA, mem_of_loadVal_i64 hv⟩)
    · have hmCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ emp) mCtx := by framecalc using hCtx
      obtain ⟨_, huCtx⟩ := caCtxFullAt_unpack hmCtx
      have harg := caArgArrayAt_getElem_reads (i := aidx) hlt
        (by framecalc using huCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆
          (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
           cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
           cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
           cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
           cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
           cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
           cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
           cell64 (ctxPtr + 72#64) L.argsPtr ⋆
           cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
           cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
           cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
           cell64 (ctxPtr + 112#64) cs.trigForm ⋆
           CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
             st ar ⋆
           CaExtArrayAt st L.extsPtr cs.exts ⋆
           region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
             (224 * (L.extCap - cs.exts.length)) ⋆
           CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
           region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
             (96 * (L.fieldCap - cs.fields.length)) ⋆
           region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
             (144 * (L.argCap - cs.args.length)) ⋆ emp)) mCtx)
      rw [← hp] at harg; obtain ⟨v, hv⟩ := caReads_load0 harg
      have hmemAR : acc ∈ mAR := by
        rw [← hu2]; simp only [union_eq, mem_union_iff]; exact Or.inl hmemA
      exact (eq_empty_iff_forall_not_mem.mp hd1 acc)
        (by rw [inter_eq, mem_inter_iff]; exact ⟨mem_of_loadVal_i64 hv, hmemAR⟩)
    · exact (eq_empty_iff_forall_not_mem.mp hd2 _)
        (by rw [inter_eq, mem_inter_iff]; exact ⟨hmemA, mem_of_loadVal_i64 hld0⟩)
  have hBin : CaBinPre L st cs acc acc yPtr xa y R mAR := by
    unfold CaBinPre; simp only [↓reduceIte, hne]
    exact sep_iff.mpr ⟨mA, mR, hu2, hd2, hA, ⟨fun h => absurd rfl h, fun _ => hRead mR hR, hR⟩⟩
  exact sep_iff.mpr ⟨mCtx, mAR, hu1, hd1, hCtx, hBin⟩

theorem caFullSlot_ne_readable_ctx {L : CaCtxLayout} {ctxPtr dst yPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {y : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ (CaFullSlot dst ⋆ R)) m)
    (hRead : ∀ mR, R mR → CaReadable L st cs mR yPtr y) : dst ≠ yPtr := by
  obtain ⟨mCtx, mAR, _, hd1, hCtx, hAR⟩ := sep_iff.mp hm
  obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hAR
  intro heq; subst heq
  have hmemA : dst ∈ mA := mem_of_caFullSlot hA
  rcases hRead mR hR with hr | ⟨aidx, hlt, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hld0, _⟩
  · obtain ⟨v, hv⟩ := caReads_load0 hr
    exact (eq_empty_iff_forall_not_mem.mp hd2 dst)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hmemA, mem_of_loadVal_i64 hv⟩)
  · have hmCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ emp) mCtx := by framecalc using hCtx
    obtain ⟨_, huCtx⟩ := caCtxFullAt_unpack hmCtx
    have harg := caArgArrayAt_getElem_reads (i := aidx) hlt
      (by framecalc using huCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆
        (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
         cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
         cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
         cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
         cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
         cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
         cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
         cell64 (ctxPtr + 72#64) L.argsPtr ⋆
         cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
         cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
         cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
         cell64 (ctxPtr + 112#64) cs.trigForm ⋆
         CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
           st ar ⋆
         CaExtArrayAt st L.extsPtr cs.exts ⋆
         region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
           (224 * (L.extCap - cs.exts.length)) ⋆
         CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
         region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
           (96 * (L.fieldCap - cs.fields.length)) ⋆
         region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
           (144 * (L.argCap - cs.args.length)) ⋆ emp)) mCtx)
    rw [← hp] at harg; obtain ⟨v, hv⟩ := caReads_load0 harg
    have hmemAR : dst ∈ mAR := by
      rw [← hu2]; simp only [union_eq, mem_union_iff]; exact Or.inl hmemA
    exact (eq_empty_iff_forall_not_mem.mp hd1 dst)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨mem_of_loadVal_i64 hv, hmemAR⟩)
  · exact (eq_empty_iff_forall_not_mem.mp hd2 _)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hmemA, mem_of_loadVal_i64 hld0⟩)

theorem caFullSlot_readable_to_unaryPre_ctx {L : CaCtxLayout} {ctxPtr dst xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot dst ⋆ R) m)
    (hRead : ∀ mR, R mR → CaReadable L st cs mR xPtr x) :
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs dst xPtr x R) m := by
  have hm' : (CaCtxFullAt L ctxPtr st ar cs ⋆ (CaFullSlot dst ⋆ R)) m := by framecalc using hm
  have hne : dst ≠ xPtr := caFullSlot_ne_readable_ctx hm' hRead
  obtain ⟨mCtx, mAR, hu1, hd1, hCtx, hAR⟩ := sep_iff.mp hm'
  obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hAR
  exact sep_iff.mpr ⟨mCtx, mAR, hu1, hd1, hCtx, by
    unfold CaUnaryPre; simp only [hne, ↓reduceIte]
    exact sep_iff.mpr ⟨mA, mR, hu2, hd2, hA, fun _ => hRead mR hR, hR⟩⟩

theorem caFullSlot_readable_to_binPre_ctx {L : CaCtxLayout} {ctxPtr dst xPtr yPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x y : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot dst ⋆ R) m)
    (hRx : ∀ mR, R mR → CaReadable L st cs mR xPtr x)
    (hRy : ∀ mR, R mR → CaReadable L st cs mR yPtr y) :
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaBinPre L st cs dst xPtr yPtr x y R) m := by
  have hm' : (CaCtxFullAt L ctxPtr st ar cs ⋆ (CaFullSlot dst ⋆ R)) m := by framecalc using hm
  have hneX : dst ≠ xPtr := caFullSlot_ne_readable_ctx hm' hRx
  have hneY : dst ≠ yPtr := caFullSlot_ne_readable_ctx hm' hRy
  obtain ⟨mCtx, mAR, hu1, hd1, hCtx, hAR⟩ := sep_iff.mp hm'
  obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hAR
  exact sep_iff.mpr ⟨mCtx, mAR, hu1, hd1, hCtx, by
    unfold CaBinPre; simp only [hneX, hneY, ↓reduceIte]
    exact sep_iff.mpr ⟨mA, mR, hu2, hd2, hA, fun _ => hRx mR hR, fun _ => hRy mR hR, hR⟩⟩

theorem caUnaryPre_to_binPre_ctx {L : CaCtxLayout} {ctxPtr resPtr xPtr yPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x y : CaElemRef}
    {R F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R ⋆ F) m)
    (hRy : ∀ mF, F mF → CaReads st mF yPtr y) :
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaBinPre L st cs resPtr xPtr yPtr x y (F ⋆ R)) m := by
  obtain ⟨mCtx, mU, hu0, hd0, hCtx, hUF⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctxPtr st ar cs ⋆
      (CaUnaryPre L st cs resPtr xPtr x R ⋆ F)) m)
  obtain ⟨mUn, mF, hu1, hd1, hUn, hF⟩ := sep_iff.mp hUF
  unfold CaUnaryPre at hUn
  obtain ⟨m1, mR, hu2, hd2, h1, hRx, hR⟩ := sep_iff.mp hUn
  have hdFR : mF.inter mR = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    have haU : a ∈ mUn := by rw [← hu2]; simp only [union_eq, mem_union_iff]; exact Or.inr ha.2
    exact (eq_empty_iff_forall_not_mem.mp hd1 a)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨haU, ha.1⟩)
  have hd1FR : m1.inter (mF.union mR) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at ha
    rcases ha.2 with hF' | hR'
    · have haU : a ∈ mUn := by rw [← hu2]; simp only [union_eq, mem_union_iff]; exact Or.inl ha.1
      exact (eq_empty_iff_forall_not_mem.mp hd1 a)
        (by rw [inter_eq, mem_inter_iff]; exact ⟨haU, hF'⟩)
    · exact (eq_empty_iff_forall_not_mem.mp hd2 a)
        (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, hR'⟩)
  have huAll : m1.union (mF.union mR) = mU := by
    rw [← hu1, ← hu2]; apply Std.ExtHashMap.ext_getElem?; intro k
    simp only [union_eq, getElem?_union]
    cases hm1 : m1[k]? <;> cases hmR : mR[k]? <;> cases hmF : mF[k]? <;> simp <;> (
      exfalso
      have hkR : k ∈ mR := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmR]; rfl)
      have hkF : k ∈ mF := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmF]; rfl)
      exact (eq_empty_iff_forall_not_mem.mp hdFR k)
        (by rw [inter_eq, mem_inter_iff]; exact ⟨hkF, hkR⟩))
  have hFR : (F ⋆ R) (mF.union mR) := sep_iff.mpr ⟨mF, mR, rfl, hdFR, hF, hR⟩
  have hneY : resPtr ≠ yPtr := by
    intro heq; subst heq
    have hmem1 : resPtr ∈ m1 := by
      by_cases h : resPtr = xPtr
      · rw [ite_eq_left_iff.mpr (fun h0 => absurd h h0)] at h1
        exact mem_of_caFullSlot (caFullAt_to_caFullSlot h1)
      · simp only [h, ↓reduceIte] at h1; exact mem_of_caFullSlot h1
    obtain ⟨v, hv⟩ := caReads_load0 (hRy mF hF)
    have hmemF : resPtr ∈ mF.union mR := by
      simp only [union_eq, mem_union_iff]; exact Or.inl (mem_of_loadVal_i64 hv)
    exact (eq_empty_iff_forall_not_mem.mp hd1FR resPtr)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hmem1, hmemF⟩)
  refine sep_iff.mpr ⟨mCtx, mU, hu0, hd0, hCtx, ?_⟩
  unfold CaBinPre
  by_cases h : resPtr = xPtr
  · subst h; simp only [↓reduceIte, hneY] at h1 ⊢
    exact sep_iff.mpr ⟨m1, mF.union mR, huAll, hd1FR, h1,
      fun h0 => absurd rfl h0,
      fun _ => Or.inl (CaReads.mono_mem (memSub_union_left hdFR) (hRy mF hF)), hFR⟩
  · simp only [h, hneY, ↓reduceIte] at h1 ⊢
    exact sep_iff.mpr ⟨m1, mF.union mR, huAll, hd1FR, h1,
      fun _ => CaReadable.mono_mem memSub_union_right (hRx h),
      fun _ => Or.inl (CaReads.mono_mem (memSub_union_left hdFR) (hRy mF hF)), hFR⟩

theorem caUnaryPre_mono {L : CaCtxLayout} {st st' : PoolState} {cs cs' : CaCtxState}
    {resPtr xPtr : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hSt : st.Extends st') (hCs : cs.Extends cs')
    (hm : CaUnaryPre L st cs resPtr xPtr x R m) :
    CaUnaryPre L st' cs' resPtr xPtr x R m := by
  unfold CaUnaryPre at hm ⊢
  obtain ⟨m1, m2, rfl, hd, h1, hRead, hR⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, rfl, hd, ?_, fun hne => CaReadable.mono hSt hCs (hRead hne), hR⟩
  by_cases h : resPtr = xPtr
  · simp only [h, ↓reduceIte] at h1 ⊢; exact CaFullAt.mono hSt h1
  · simp only [h, ↓reduceIte] at h1 ⊢; exact h1

theorem caUnaryPre_to_caFullSlot {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {resPtr xPtr : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaUnaryPre L st cs resPtr xPtr x R m) : (CaFullSlot resPtr ⋆ R) m := by
  unfold CaUnaryPre at hm
  obtain ⟨m1, m2, rfl, hd, h1, _, hR⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, rfl, hd, ?_, hR⟩
  by_cases h : resPtr = xPtr
  · subst h; simp only [↓reduceIte] at h1; exact caFullAt_to_caFullSlot h1
  · simp only [h, ↓reduceIte] at h1; exact h1

theorem caUnaryPre_to_readable {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {resPtr xPtr : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaUnaryPre L st cs resPtr xPtr x R m) : CaReadable L st cs m xPtr x := by
  unfold CaUnaryPre at hm
  obtain ⟨m1, m2, rfl, hd, h1, hRead, _⟩ := sep_iff.mp hm
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at h1
    exact Or.inl (caFullAt_to_caReads (R := fun _ => True)
      (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, trivial⟩))
  · exact CaReadable.mono_mem memSub_union_right (hRead heq)

theorem caFieldCompatible_of_scale_one {cs : CaCtxState} {f1 f2 : Nat}
    (h1 : caFieldScale cs f1 = 1) (h2 : caFieldScale cs f2 = 1) :
    CaFieldCompatible cs f1 f2 := Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

theorem caFieldScale_zero {L : CaCtxLayout} {cs : CaCtxState} (hwf : cs.Wf L) :
    caFieldScale cs 0 = 1 := by unfold caFieldScale; rw [hwf.2.2.2.2.1]; rfl

theorem caElemFieldIdx_lt {L : CaCtxLayout} {cs : CaCtxState} {x : CaElemRef}
    (hL : cs.Wf L) (hx : CaElemWf cs x) : caElemFieldIdx x < cs.fields.length := by
  have h0 : 0 < cs.fields.length := by
    cases h : cs.fields with
    | nil => have hq := hL.2.2.2.2.1; rw [h] at hq; cases hq
    | cons _ _ => exact Nat.zero_lt_succ _
  cases x with
  | rat _ => exact h0
  | nf _ _ => exact hx.1
  | mpolyQ fi _ _ =>
    obtain ⟨_, _, _, _, _, hget, _⟩ := hx
    cases hlt : decide (fi < cs.fields.length)
    · rw [List.getElem?_eq_none (by simpa using hlt)] at hget; cases hget
    · exact of_decide_eq_true hlt
  | special _ => exact h0

theorem caFieldScale_elem_mono {L : CaCtxLayout} {c c' : CaCtxState} {x : CaElemRef}
    (hL : c.Wf L) (hExt : c.Extends c') (hx : CaElemWf c x) :
    caFieldScale c' (caElemFieldIdx x) = caFieldScale c (caElemFieldIdx x) :=
  caFieldScale_mono_ctx hExt (caElemFieldIdx_lt hL hx)

theorem bigInt_denotes_one_eq_zero {st : PoolState} {n : Int}
    (h : BigInt.Denotes st 1#64 n) : n = 0 := by
  rcases h with ⟨hin, hv⟩ | ⟨_, _, h0, _⟩
  · unfold isInlineInt at hin; unfold encodeInline at hv
    have hti := congrArg BitVec.toInt hv
    rw [show (1#64 : BitVec 64).toInt = 1 from rfl, BitVec.toInt_ofInt,
      Int.bmod_eq_of_le (by omega) (by omega)] at hti; omega
  · exact absurd h0 (by decide)

theorem caReads_zero_check {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {m : Mem 64}
    (hL : cs.Wf L) (hx : CaElemWf cs x) (hr : CaReads st m p x) :
    ∃ (sp fi qn : BitVec 64),
      loadVal m i64 (p + 8#64) = some sp ∧ loadVal m i64 p = some fi ∧
      loadVal m i64 (p + 16#64) = some qn ∧
      (sp = 0#64 → fi = 0#64 → qn = 1#64 → (caDen cs.toRef x).getD (0, 0) = (0, 0)) := by
  cases x with
  | rat q =>
    obtain ⟨hfi, hsp, mSub, hsub, hn, hdH, hcells, hnum, _⟩ := hr
    have hldN : loadVal m i64 (p + 16#64) = some hn :=
      loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hcells))
    refine ⟨0#64, 0#64, hn, hsp, hfi, hldN, fun _ _ h1eq => ?_⟩
    subst h1eq
    have hnum0 : q.num = 0 := by simpa [BigRat.ofRat] using bigInt_denotes_one_eq_zero hnum
    have hred := q.reduced; rw [hnum0, Int.natAbs_zero] at hred
    unfold Nat.Coprime at hred; rw [Nat.gcd_zero_left] at hred
    have hq0 : q = 0 := Rat.ext hnum0 hred
    subst hq0; simp only [caDen, Option.getD_some, CReal.ofRat_zero]
  | nf fi poly =>
    obtain ⟨hfi, hsp, ⟨qn, _, hqn, _⟩, _⟩ := hr
    refine ⟨0#64, BitVec.ofNat 64 fi, qn, hsp, hfi, hqn, fun _ hfi0 _ => ?_⟩
    exfalso; have hflt : fi < cs.fields.length := hx.1
    have hfc : cs.fields.length ≤ L.fieldCap := hL.2.2.1
    have hfcap : L.fieldCap < 2 ^ 24 := hL.1.2.2.2.2.2.2.1
    have hfiEq : fi = 0 := by
      have := congrArg BitVec.toNat hfi0
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    subst hfiEq; obtain ⟨_, _, hget⟩ := hx.2.1; rw [hL.2.2.2.2.1] at hget; cases hget
  | mpolyQ fi num den =>
    obtain ⟨hfi, hsp, ⟨qn, _, hqn, _⟩, _⟩ := hr
    refine ⟨0#64, BitVec.ofNat 64 fi, qn, hsp, hfi, hqn, fun _ hfi0 _ => ?_⟩
    exfalso; have hflt : fi < cs.fields.length := caElemFieldIdx_lt hL hx
    have hfc : cs.fields.length ≤ L.fieldCap := hL.2.2.1
    have hfcap : L.fieldCap < 2 ^ 24 := hL.1.2.2.2.2.2.2.1
    have hfiEq : fi = 0 := by
      have := congrArg BitVec.toNat hfi0
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    subst hfiEq; obtain ⟨_, _, _, _, _, hget, _⟩ := hx; rw [hL.2.2.2.2.1] at hget; cases hget
  | special tag =>
    obtain ⟨⟨fIdx, hfi⟩, hsp, ⟨qn, _, hqn, _⟩⟩ := hr
    exact ⟨BitVec.ofNat 64 tag, fIdx, qn, hsp, hfi, hqn, fun _ _ _ => rfl⟩

theorem evalCaPolyD_append_zero (ctx : CaCtxRef) (cs : List CaElemRef) (c : CaElemRef)
    (hc : (caDen ctx c).getD (0, 0) = (0, 0)) (z : CComplex) :
    evalCaPolyD ctx (cs ++ [c]) z = evalCaPolyD ctx cs z := by
  induction cs with
  | nil => simp only [List.nil_append, evalCaPolyD, hc]; change (0 : CComplex) + z * 0 = 0; grind
  | cons a rest ih => simp only [List.cons_append, evalCaPolyD, ih]

theorem evalCaPolyD_eq_evalCPoly (ctx : CaCtxRef) (cs : List CaElemRef) (z : CComplex) :
    evalCaPolyD ctx cs z = evalCPoly (cs.map fun c => (caDen ctx c).getD (0, 0)) z := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp only [evalCaPolyD, List.map_cons, evalCPoly, ih]

/-! ## 4. `CaPolyRaw`, `CaPolyReads`, `CaPolyArrayAt`, & `CaMatRaw` -/

@[expose] def CaPolyRaw (st : PoolState) (p cPtr : BitVec 64) (len alloc : Nat)
    (cs : List CaElemRef) : Mem 64 → Prop :=
  cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
  cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullArrayAt st cPtr cs ⋆
  CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * cs.length)) (alloc - cs.length)

theorem CaPolyRaw.mono {st st' : PoolState} {p cPtr : BitVec 64} {len alloc : Nat}
    {cs : List CaElemRef} {m : Mem 64} (hExt : st.Extends st')
    (hm : CaPolyRaw st p cPtr len alloc cs m) : CaPolyRaw st' p cPtr len alloc cs m := by
  unfold CaPolyRaw at hm ⊢
  have h1 := sep_mono (P' := CaFullArrayAt st' cPtr cs) (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm : (CaFullArrayAt st cPtr cs ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
       CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * cs.length)) (alloc - cs.length))) m)
  framecalc using h1

theorem caPolyFullAt_to_raw {st : PoolState} {p : BitVec 64} {cs : List CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaPolyFullAt st p cs ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (alloc : Nat), cs.length ≤ alloc ∧ alloc < 2 ^ 24 ∧
      (CaPolyRaw st p cPtr cs.length alloc cs ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨cPtr, alloc, hle, hlt, h1⟩, h2⟩ := sep_iff.mp hm
  exact ⟨cPtr, alloc, hle, hlt, sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩⟩

theorem caPolyRaw_to_full {st : PoolState} {p cPtr : BitVec 64} {len alloc : Nat}
    {cs : List CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : len = cs.length) (hle : cs.length ≤ alloc) (hlt : alloc < 2 ^ 24)
    (hm : (CaPolyRaw st p cPtr len alloc cs ⋆ R) m) : (CaPolyFullAt st p cs ⋆ R) m := by
  subst hlen; exact sep_mono (P' := CaPolyFullAt st p cs) (fun _ h => ⟨cPtr, alloc, hle, hlt, h⟩) hm

theorem caPolyRaw_load_coeffs (st : PoolState) (p cPtr : BitVec 64) (len alloc : Nat)
    (cs : List CaElemRef) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaPolyRaw st p cPtr len alloc cs ⋆ R) m) : loadVal m i64 p = some cPtr := by
  unfold CaPolyRaw at hm; exact loadVal_cell64 (by framecalc using hm)

theorem caPolyRaw_load_len (st : PoolState) (p cPtr : BitVec 64) (len alloc : Nat)
    (cs : List CaElemRef) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaPolyRaw st p cPtr len alloc cs ⋆ R) m) :
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 len) := by
  unfold CaPolyRaw at hm; exact loadVal_cell64 (by framecalc using hm)

theorem caPolyRaw_getElem_reads (st : PoolState) (p cPtr : BitVec 64) (len alloc : Nat)
    (cs : List CaElemRef) {i : Nat} (hi : i < cs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaPolyRaw st p cPtr len alloc cs ⋆ R) m) :
    CaReads st m (cPtr + BitVec.ofNat 64 (144 * i)) (cs[i]'hi) := by
  unfold CaPolyRaw at hm
  exact caFullArrayAt_getElem_reads hi (by framecalc using hm : (CaFullArrayAt st cPtr cs ⋆
    (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
     CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * cs.length)) (alloc - cs.length) ⋆ R)) m)

theorem caPolyRaw_to_slots {st : PoolState} {p cPtr : BitVec 64} {len alloc : Nat}
    {cs : List CaElemRef} {R : Mem 64 → Prop} {m : Mem 64} (hle : cs.length ≤ alloc)
    (hm : (CaPolyRaw st p cPtr len alloc cs ⋆ R) m) :
    (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullSlotsAt cPtr alloc ⋆ R) m := by
  unfold CaPolyRaw at hm
  have hS := sep_mono (P' := CaFullSlotsAt cPtr cs.length)
    (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
    (by framecalc using hm : (CaFullArrayAt st cPtr cs ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
       CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * cs.length)) (alloc - cs.length) ⋆ R)) m)
  rw [show alloc = cs.length + (alloc - cs.length) by omega, caFullSlotsAt_add_eq]
  framecalc using hS

theorem caPolyFullAt_to_caPolySlot {st : PoolState} {p : BitVec 64} {cs : List CaElemRef}
    {m : Mem 64} (hm : CaPolyFullAt st p cs m) : CaPolySlot p m := by
  obtain ⟨cPtr, alloc, hle, hlt, h⟩ := hm
  have h1 := caPolyRaw_to_slots (m := m) (R := emp) hle (by unfold CaPolyRaw; framecalc using h)
  exact ⟨cPtr, cs.length, alloc, hle, hlt, by framecalc using h1⟩

@[expose] def CaPolyReads (st : PoolState) (m : Mem 64) (p : BitVec 64)
    (cs : List CaElemRef) : Prop :=
  ∃ (cPtr : BitVec 64) (alloc : Nat), cs.length ≤ alloc ∧ alloc < 2 ^ 24 ∧
    loadVal m i64 p = some cPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cs.length) ∧
    ∀ (i : Nat) (hi : i < cs.length), CaReads st m (cPtr + BitVec.ofNat 64 (144 * i)) (cs[i]'hi)

@[expose] def CaPolyArrayAt (st : PoolState) (p : BitVec 64) : List (List CaElemRef) → Mem 64 → Prop
  | [] => emp
  | cs :: rest => CaPolyFullAt st p cs ⋆ CaPolyArrayAt st (p + 24#64) rest

theorem CaPolyArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {ps : List (List CaElemRef)} {m : Mem 64},
      CaPolyArrayAt st p ps m → CaPolyArrayAt st' p ps m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm => by
    simp only [CaPolyArrayAt] at hm ⊢
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, CaPolyFullAt.mono hExt h1, CaPolyArrayAt.mono hExt h2⟩

theorem caPolyArrayAt_append {st : PoolState} {p : BitVec 64} {xs ys : List (List CaElemRef)}
    {m : Mem 64} :
    CaPolyArrayAt st p (xs ++ ys) m ↔
      (CaPolyArrayAt st p xs ⋆ CaPolyArrayAt st (p + BitVec.ofNat 64 (24 * xs.length)) ys) m := by
  induction xs generalizing p m with
  | nil => simp [CaPolyArrayAt, emp_sep]
  | cons x xt ih =>
    simp only [List.cons_append, CaPolyArrayAt, List.length_cons]
    have haddr : p + 24#64 + BitVec.ofNat 64 (24 * xt.length) =
        p + BitVec.ofNat 64 (24 * (xt.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [← Nat.add_mod, show 24 + 24 * xt.length = 24 * (xt.length + 1) by omega]
    constructor
    · intro h; obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2; rw [haddr] at h2'
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩; framecalc using h0
    · intro h
      have h0 : (CaPolyFullAt st p x ⋆ (CaPolyArrayAt st (p + 24#64) xt ⋆
          CaPolyArrayAt st (p + BitVec.ofNat 64 (24 * (xt.length + 1))) ys)) m :=
            by framecalc using h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      rw [← haddr] at h2; exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

theorem caPolyArrayAt_append_eq {st : PoolState} {p : BitVec 64} {xs ys : List (List CaElemRef)} :
    CaPolyArrayAt st p (xs ++ ys) =
      (CaPolyArrayAt st p xs ⋆ CaPolyArrayAt st (p + BitVec.ofNat 64 (24 * xs.length)) ys) :=
  funext fun _ => propext caPolyArrayAt_append

theorem caPolyArrayAt_split_elem {st : PoolState} {p : BitVec 64} {xs : List (List CaElemRef)}
    {i : Nat} (hi : i < xs.length) :
    CaPolyArrayAt st p xs =
      (CaPolyArrayAt st p (xs.take i) ⋆
       CaPolyFullAt st (p + BitVec.ofNat 64 (24 * i)) (xs[i]'hi) ⋆
       CaPolyArrayAt st (p + BitVec.ofNat 64 (24 * (i + 1))) (xs.drop (i + 1))) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi) :: xs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i xs).symm
  funext m; apply propext
  conv => lhs; rw [hsp]
  rw [caPolyArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)]
  simp only [CaPolyArrayAt, bv64_mul_24_succ]
  constructor <;> (intro h; framecalc using h)

theorem caPolyArrayAt_set {st : PoolState} {p : BitVec 64} {xs : List (List CaElemRef)}
    {i : Nat} (hi : i < xs.length) (x' : List CaElemRef) {m : Mem 64}
    (hm : (CaPolyArrayAt st p (xs.take i) ⋆
           CaPolyFullAt st (p + BitVec.ofNat 64 (24 * i)) x' ⋆
           CaPolyArrayAt st (p + BitVec.ofNat 64 (24 * (i + 1))) (xs.drop (i + 1))) m) :
    CaPolyArrayAt st p (xs.set i x') m := by
  have hsp : xs.set i x' = xs.take i ++ x' :: xs.drop (i + 1) := by
    simp only [List.set_eq_take_append_cons_drop, hi, ↓reduceIte]
  rw [hsp, caPolyArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)]
  simp only [CaPolyArrayAt, bv64_mul_24_succ]; framecalc using hm

theorem caCtxFullAt_retire_polyFull {L : CaCtxLayout} {ctxPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {pcs : List CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st p pcs ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  have hS := sep_mono (P' := CaPolySlot p) (fun _ h => caPolyFullAt_to_caPolySlot h)
    (by framecalc using hm : (CaPolyFullAt st p pcs ⋆ (CaCtxFullAt L ctxPtr st ar cs ⋆ R)) m)
  exact caCtxFullAt_retire_polySlot har (by framecalc using hS)

theorem caCtxFullAt_retire_polyArray {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {cs : CaCtxState} :
    ∀ {ps : List (List CaElemRef)} {p : BitVec 64} {ar : ArenaState} {R : Mem 64 → Prop}
      {m : Mem 64},
      ar.Wf → (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyArrayAt st p ps ⋆ R) m →
      ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m
  | [], _, ar, _, _, har, hm => by
    simp only [CaPolyArrayAt] at hm
    exact ⟨ar, har, ArenaState.Extends.refl ar, by framecalc using hm⟩
  | x :: xt, p, ar, R, m, har, hm => by
    simp only [CaPolyArrayAt] at hm
    obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_polyFull har
      (by framecalc using hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st p x ⋆
        (CaPolyArrayAt st (p + 24#64) xt ⋆ R)) m)
    obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_polyArray har1
      (by framecalc using hm1 :
        (CaCtxFullAt L ctxPtr st ar1 cs ⋆ CaPolyArrayAt st (p + 24#64) xt ⋆ R) m)
    exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, hm2⟩

/-- Compact unpacked `ca_mat_t` predicate for `CaMat` / `CaMatOps`. -/
@[expose] def CaMatRaw (st : PoolState) (p ePtr : BitVec 64) (r c : Nat) (es : List CaElemRef) :
    Mem 64 → Prop :=
  cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
  cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st ePtr es

theorem CaMatRaw.mono {st st' : PoolState} {p ePtr : BitVec 64} {r c : Nat}
    {es : List CaElemRef} {m : Mem 64} (hExt : st.Extends st')
    (hm : CaMatRaw st p ePtr r c es m) : CaMatRaw st' p ePtr r c es m := by
  unfold CaMatRaw at hm ⊢
  have h1 := sep_mono (P' := CaFullArrayAt st' ePtr es) (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm : (CaFullArrayAt st ePtr es ⋆
      (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 c))) m)
  framecalc using h1

theorem caMatFullAt_to_raw {st : PoolState} {p : BitVec 64} {r c : Nat} {es : List CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaMatFullAt st p r c es ⋆ R) m) :
    ∃ ePtr : BitVec 64, es.length = r * c ∧ r < 2 ^ 16 ∧ c < 2 ^ 16 ∧
      (CaMatRaw st p ePtr r c es ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨ePtr, hlen, hr, hc, h1⟩, h2⟩ := sep_iff.mp hm
  exact ⟨ePtr, hlen, hr, hc, sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩⟩

theorem caMatRaw_to_full {st : PoolState} {p ePtr : BitVec 64} {r c : Nat} {es : List CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : es.length = r * c) (hr : r < 2 ^ 16)
    (hc : c < 2 ^ 16) (hm : (CaMatRaw st p ePtr r c es ⋆ R) m) :
    (CaMatFullAt st p r c es ⋆ R) m :=
  sep_mono (P' := CaMatFullAt st p r c es) (fun _ h => ⟨ePtr, hlen, hr, hc, h⟩) hm

theorem caMatFullAt_to_slot {st : PoolState} {p : BitVec 64} {r c : Nat} {es : List CaElemRef}
    {m : Mem 64} (hm : CaMatFullAt st p r c es m) : CaMatFullSlot p r c m := by
  obtain ⟨ePtr, hlen, hr, hc, h⟩ := hm
  have hS := sep_mono (P' := CaFullSlotsAt ePtr es.length)
    (fun _ hx => caFullArrayAt_to_caFullSlotsAt hx)
    (by framecalc using h : (CaFullArrayAt st ePtr es ⋆
      (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 c))) m)
  rw [hlen] at hS
  exact ⟨ePtr, hr, hc, by framecalc using hS⟩

theorem caMatRaw_load_entries (st : PoolState) (p ePtr : BitVec 64) (r c : Nat)
    (es : List CaElemRef) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaMatRaw st p ePtr r c es ⋆ R) m) : loadVal m i64 p = some ePtr := by
  unfold CaMatRaw at hm; exact loadVal_cell64 (by framecalc using hm)

theorem caMatRaw_load_r (st : PoolState) (p ePtr : BitVec 64) (r c : Nat)
    (es : List CaElemRef) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaMatRaw st p ePtr r c es ⋆ R) m) :
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 r) := by
  unfold CaMatRaw at hm; exact loadVal_cell64 (by framecalc using hm)

theorem caMatRaw_load_c (st : PoolState) (p ePtr : BitVec 64) (r c : Nat)
    (es : List CaElemRef) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaMatRaw st p ePtr r c es ⋆ R) m) :
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 c) := by
  unfold CaMatRaw at hm; exact loadVal_cell64 (by framecalc using hm)

theorem caMatRaw_getElem_reads (st : PoolState) (p ePtr : BitVec 64) (r c : Nat)
    (es : List CaElemRef) {i : Nat} (hi : i < es.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaMatRaw st p ePtr r c es ⋆ R) m) :
    CaReads st m (ePtr + BitVec.ofNat 64 (144 * i)) (es[i]'hi) := by
  unfold CaMatRaw at hm
  exact caFullArrayAt_getElem_reads hi (by framecalc using hm : (CaFullArrayAt st ePtr es ⋆
    (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ R)) m)

theorem region24_to_cells64 {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  rw [show (24 : Nat) = 8 + 16 by decide, region_split (by decide)] at hm
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)] at hm
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hm
  obtain ⟨m0, m12, rfl, hd0, hr0, h12⟩ := sep_iff.mp hm
  obtain ⟨w0, hw0⟩ := region8_to_cell64 hr0
  obtain ⟨m1, m2, rfl, hd1, hr1, hr2⟩ := sep_iff.mp h12
  obtain ⟨w1, hw1⟩ := region8_to_cell64 hr1
  obtain ⟨w2, hw2⟩ := region8_to_cell64 hr2
  have h12' : (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) (m1.union m2) :=
    sep_iff.mpr ⟨m1, m2, rfl, hd1, hw1, hw2⟩
  have h012 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2))
      (m0.union (m1.union m2)) := sep_iff.mpr ⟨m0, m1.union m2, rfl, hd0, hw0, h12'⟩
  exact ⟨w0, w1, w2, by framecalc using h012⟩

theorem cell64_ptr_ne {p1 p2 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ R) m) : p1 ≠ p2 := by
  intro hEq; subst hEq
  obtain ⟨m1, m23, _, hd1, h1, h23⟩ := sep_iff.mp
    (by framecalc using hm : (cell64 p1 v1 ⋆ (cell64 p1 v2 ⋆ R)) m)
  obtain ⟨m2, m3, rfl, _, h2, _⟩ := sep_iff.mp h23
  have hp1 : p1 ∈ m1 := mem_of_loadVal_i64 (loadVal_cell64 (R := emp) (by framecalc using h1))
  have hp2 : p1 ∈ m2 := mem_of_loadVal_i64 (loadVal_cell64 (R := emp) (by framecalc using h2))
  have hU : p1 ∈ m2.union m3 := by simp only [union_eq, mem_union_iff]; exact Or.inl hp2
  exact (eq_empty_iff_forall_not_mem.mp hd1 p1) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hU⟩)

theorem caPolyFullAt_ptr_ne {st : PoolState} {p1 p2 : BitVec 64} {c1 c2 : List CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaPolyFullAt st p1 c1 ⋆ CaPolyFullAt st p2 c2 ⋆ R) m) : p1 ≠ p2 := by
  obtain ⟨e1, a1, _, _, h1⟩ := caPolyFullAt_to_raw
    (by framecalc using hm : (CaPolyFullAt st p1 c1 ⋆ (CaPolyFullAt st p2 c2 ⋆ R)) m)
  obtain ⟨e2, a2, _, _, h2⟩ := caPolyFullAt_to_raw
    (by framecalc using h1 : (CaPolyFullAt st p2 c2 ⋆ (CaPolyRaw st p1 e1 c1.length a1 c1 ⋆ R)) m)
  unfold CaPolyRaw at h2
  exact cell64_ptr_ne (by framecalc using h2 : (cell64 p1 e1 ⋆ cell64 p2 e2 ⋆ _) m)

theorem caMatFullAt_ptr_ne {st : PoolState} {p1 p2 : BitVec 64} {r1 c1 r2 c2 : Nat}
    {e1 e2 : List CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaMatFullAt st p1 r1 c1 e1 ⋆ CaMatFullAt st p2 r2 c2 e2 ⋆ R) m) : p1 ≠ p2 := by
  obtain ⟨ep1, _, _, _, h1⟩ := caMatFullAt_to_raw
    (by framecalc using hm : (CaMatFullAt st p1 r1 c1 e1 ⋆ (CaMatFullAt st p2 r2 c2 e2 ⋆ R)) m)
  obtain ⟨ep2, _, _, _, h2⟩ := caMatFullAt_to_raw
    (by framecalc using h1 : (CaMatFullAt st p2 r2 c2 e2 ⋆ (CaMatRaw st p1 ep1 r1 c1 e1 ⋆ R)) m)
  unfold CaMatRaw at h2
  exact cell64_ptr_ne (by framecalc using h2 : (cell64 p1 ep1 ⋆ cell64 p2 ep2 ⋆ _) m)

theorem caFullSlot_ptr_ne {p1 p2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullSlot p1 ⋆ CaFullSlot p2 ⋆ R) m) : p1 ≠ p2 := by
  intro hEq; subst hEq
  obtain ⟨m1, m23, _, hd1, h1, h23⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullSlot p1 ⋆ (CaFullSlot p1 ⋆ R)) m)
  obtain ⟨m2, m3, rfl, _, h2, _⟩ := sep_iff.mp h23
  have hp1 : p1 ∈ m1 := mem_of_caFullSlot h1
  have hp2 : p1 ∈ m2 := mem_of_caFullSlot h2
  have hU : p1 ∈ m2.union m3 := by simp only [union_eq, mem_union_iff]; exact Or.inl hp2
  exact (eq_empty_iff_forall_not_mem.mp hd1 p1) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hU⟩)

theorem bv64_mul_16_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (16 * a) + BitVec.ofNat 64 (16 * b) =
      p + BitVec.ofNat 64 (16 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [← Nat.add_mod, ← Nat.mul_add]

theorem bv64_mul_16_succ (p : BitVec 64) (n : Nat) :
    p + BitVec.ofNat 64 (16 * n) + 16#64 = p + BitVec.ofNat 64 (16 * (n + 1)) := by
  simpa only [Nat.mul_one] using bv64_mul_16_add p n 1

theorem bv64_mul_16_eq (n : Nat) :
    BitVec.ofNat 64 n * 16#64 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16#64 : BitVec 64).toNat = 16 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_104_eq (n : Nat) :
    BitVec.ofNat 64 n * 104#64 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (104#64 : BitVec 64).toNat = 104 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_32_eq (n : Nat) :
    BitVec.ofNat 64 n * 32#64 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (32#64 : BitVec 64).toNat = 32 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_8_eq (n : Nat) :
    BitVec.ofNat 64 n * 8#64 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem caCtxFullAt_split_qctx {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       F st ⋆ R) m ∧
      (∀ (st1 st2 : PoolState) (m0 : Mem 64), st1.Extends st2 → F st1 m0 → F st2 m0) ∧
      ∀ (st' : PoolState) (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
          st' ar' ⋆ F st' ⋆ R') m' → (CaCtxFullAt L ctxPtr st' ar' cs ⋆ R') m' := by
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  refine ⟨fun s =>
      cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
      cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
      cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
      cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
      cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
      cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
      cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
      cell64 (ctxPtr + 72#64) L.argsPtr ⋆
      cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
      cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
      cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
      cell64 (ctxPtr + 112#64) cs.trigForm ⋆
      CaExtArrayAt s L.extsPtr cs.exts ⋆
      region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
        (224 * (L.extCap - cs.exts.length)) ⋆
      CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
      region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
        (96 * (L.fieldCap - cs.fields.length)) ⋆
      CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
      region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
        (144 * (L.argCap - cs.args.length)),
    by dsimp only; framecalc using hu,
    fun s1 s2 m0 hExt h0 => by
      dsimp only at h0 ⊢
      have h1 := sep_mono (P' := CaExtArrayAt s2 L.extsPtr cs.exts)
        (fun _ h => CaExtArrayAt.mono hExt h)
        (by framecalc using h0 : (CaExtArrayAt s1 L.extsPtr cs.exts ⋆ _) m0)
      have h2 := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
        (fun _ h => CaFieldArrayAt.mono hExt h)
        (by framecalc using h1 : (CaFieldArrayAt s1 L.fieldsPtr cs.fields ⋆ _) m0)
      have h3 := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
        (fun _ h => CaArgArrayAt.mono hExt h)
        (by framecalc using h2 : (CaArgArrayAt s1 L.argsPtr cs.args cs.argSnap ⋆ _) m0)
      framecalc using h3,
    fun st' ar' R' m' hm' => by
      dsimp only at hm'; exact caCtxFullAt_pack hwf (by framecalc using hm')⟩

theorem caMatFullSlot_to_raw {p : BitVec 64} {r c : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaMatFullSlot p r c ⋆ R) m) :
    ∃ ePtr : BitVec 64, r < 2 ^ 16 ∧ c < 2 ^ 16 ∧
      (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt ePtr (r * c) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨ePtr, hr, hc, h1⟩, h2⟩ := sep_iff.mp hm
  have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨ePtr, hr, hc, by framecalc using h12⟩

theorem bigRatArrayAt_appendC {st : PoolState} {p : BitVec 64} {xs ys : List Rat} {m : Mem 64} :
    BigRatArrayAt st p (xs ++ ys) m ↔
      (BigRatArrayAt st p xs ⋆ BigRatArrayAt st (p + BitVec.ofNat 64 (16 * xs.length)) ys) m := by
  induction xs generalizing p m with
  | nil => simp [BigRatArrayAt, emp_sep]
  | cons x xt ih =>
    simp only [List.cons_append, BigRatArrayAt, List.length_cons]
    have haddr : p + 16#64 + BitVec.ofNat 64 (16 * xt.length) =
        p + BitVec.ofNat 64 (16 * (xt.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [← Nat.add_mod, show 16 + 16 * xt.length = 16 * (xt.length + 1) by omega]
    constructor
    · intro h; obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2; rw [haddr] at h2'
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩; framecalc using h0
    · intro h
      have h0 : (BigRat.AtRat st p x ⋆ (BigRatArrayAt st (p + 16#64) xt ⋆
          BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (xt.length + 1))) ys)) m := by
        framecalc using h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      rw [← haddr] at h2; exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

theorem bigRatArrayAt_append_eq {st : PoolState} {p : BitVec 64} {xs ys : List Rat} :
    BigRatArrayAt st p (xs ++ ys) =
      (BigRatArrayAt st p xs ⋆ BigRatArrayAt st (p + BitVec.ofNat 64 (16 * xs.length)) ys) :=
  funext fun _ => propext bigRatArrayAt_appendC

theorem store_region16_bigRat {st : PoolState} {p hn hd : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNum : BigInt.Denotes st hn (BigRat.ofRat q).num)
    (hDen : BigInt.Denotes st hd ((BigRat.ofRat q).den : Int))
    (hm : (region p 16 ⋆ R) m) :
    storeOk m i64 p ∧ storeOk (storeMem m i64 p hn) i64 (p + 8#64) ∧
    (BigRat.AtRat st p q ⋆ R) (storeMem (storeMem m i64 p hn) i64 (p + 8#64) hd) := by
  obtain ⟨m0, mR, rfl, hdj, hreg, hR⟩ := sep_iff.mp hm
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)] at hreg
  obtain ⟨ma, mb, rfl, hdab, hra, hrb⟩ := sep_iff.mp hreg
  obtain ⟨wa, hwa⟩ := region8_to_cell64 hra
  obtain ⟨wb, hwb⟩ := region8_to_cell64 hrb
  have h0 : (cell64 p wa ⋆ (cell64 (p + 8#64) wb ⋆ R)) ((ma.union mb).union mR) := by
    have ht :=
      sep_iff.mpr ⟨ma.union mb, mR, rfl, hdj, sep_iff.mpr ⟨ma, mb, rfl, hdab, hwa, hwb⟩, hR⟩
    framecalc using ht
  obtain ⟨hok0, h1⟩ := store_cell64 hn h0
  let m1 := storeMem ((ma.union mb).union mR) i64 p hn
  have h1' : (cell64 p hn ⋆ (cell64 (p + 8#64) wb ⋆ R)) m1 := h1
  obtain ⟨hok1, h2⟩ := store_cell64 (m := m1) hd
    (by framecalc using h1' : (cell64 (p + 8#64) wb ⋆ (cell64 p hn ⋆ R)) m1)
  let m2 := storeMem m1 i64 (p + 8#64) hd
  have h2' : (cell64 (p + 8#64) hd ⋆ (cell64 p hn ⋆ R)) m2 := h2
  refine ⟨hok0, hok1, ?_⟩
  obtain ⟨mB, mO, hu, hdO, hB, hO⟩ := sep_iff.mp
    (by framecalc using h2' : ((cell64 p hn ⋆ cell64 (p + 8#64) hd) ⋆ R) m2)
  exact sep_iff.mpr ⟨mB, mO, hu, hdO, ⟨hn, hd, hB, hNum, hDen⟩, hO⟩

theorem caInitAt_store_unit_frac {st : PoolState} {e d : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : 1 ≤ n) (hd : BigInt.Denotes st d (n : Int))
    (hm : (CaInitAt st e ⋆ R) m) :
    storeOk m i64 (e + 16#64) ∧
    storeOk (storeMem m i64 (e + 16#64) 3#64) i64 (e + 24#64) ∧
    (CaFullAt st e (.rat ((1 : Rat) / (n : Rat))) ⋆ R)
      (storeMem (storeMem m i64 (e + 16#64) 3#64) i64 (e + 24#64) d) := by
  have hRat0 := sep_mono (P' := CaFullAt st e (.rat 0)) (fun _ h => caInitAt_to_rat0 h) hm
  dsimp only [CaFullAt] at hRat0
  obtain ⟨mB, mO, hu, hdO, ⟨hn0, hd0, hB, _, _⟩, hO⟩ := sep_iff.mp
    (by framecalc using hRat0 : (BigRat.AtRat st (e + 16#64) 0 ⋆
      (cell64 e 0#64 ⋆ cell64 (e + 8#64) 0#64 ⋆ region (e + 32#64) 112 ⋆ R)) m)
  have hFlat : (cell64 (e + 16#64) hn0 ⋆ (cell64 (e + 24#64) hd0 ⋆
      cell64 e 0#64 ⋆ cell64 (e + 8#64) 0#64 ⋆ region (e + 32#64) 112 ⋆ R)) m := by
    rw [show e + 16#64 + 8#64 = e + 24#64 by rw [BitVec.add_assoc]; rfl] at hB
    have ht := sep_iff.mpr ⟨mB, mO, hu, hdO, hB, hO⟩; framecalc using ht
  obtain ⟨hok0, h1⟩ := store_cell64 3#64 hFlat
  let m1 := storeMem m i64 (e + 16#64) 3#64
  have h1' : (cell64 (e + 16#64) 3#64 ⋆ (cell64 (e + 24#64) hd0 ⋆
      cell64 e 0#64 ⋆ cell64 (e + 8#64) 0#64 ⋆ region (e + 32#64) 112 ⋆ R)) m1 := h1
  obtain ⟨hok1, h2⟩ := store_cell64 (m := m1) d
    (by framecalc using h1' : (cell64 (e + 24#64) hd0 ⋆ (cell64 (e + 16#64) 3#64 ⋆
      cell64 e 0#64 ⋆ cell64 (e + 8#64) 0#64 ⋆ region (e + 32#64) 112 ⋆ R)) m1)
  let m2 := storeMem m1 i64 (e + 24#64) d
  have h2' : (cell64 (e + 24#64) d ⋆ (cell64 (e + 16#64) 3#64 ⋆
      cell64 e 0#64 ⋆ cell64 (e + 8#64) 0#64 ⋆ region (e + 32#64) 112 ⋆ R)) m2 := h2
  refine ⟨hok0, hok1, ?_⟩
  have hqEq : ((1 : Rat) / (n : Rat)) = Rat.mk' 1 n (by omega) (by simp [Nat.Coprime]) := by
    apply Rat.ext <;> simp [Rat.div_def, Rat.inv_def, mkRat, Rat.normalize, show n ≠ 0 by omega]
  have hqNum : (BigRat.ofRat ((1 : Rat) / (n : Rat))).num = 1 := by
    rw [hqEq]; rfl
  have hqDen : (BigRat.ofRat ((1 : Rat) / (n : Rat))).den = n := by
    rw [hqEq]; rfl
  have hOneDen : BigInt.Denotes st 3#64 1 :=
    Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
  obtain ⟨mB2, mO2, hu2, hdO2, hB2, hO2⟩ := sep_iff.mp
    (by framecalc using h2' : ((cell64 (e + 16#64) 3#64 ⋆ cell64 (e + 24#64) d) ⋆
      (cell64 e 0#64 ⋆ cell64 (e + 8#64) 0#64 ⋆ region (e + 32#64) 112 ⋆ R)) m2)
  have hAtQ : BigRat.AtRat st (e + 16#64) ((1 : Rat) / (n : Rat)) mB2 := by
    refine ⟨3#64, d, ?_, by rw [hqNum]; exact hOneDen, by rw [hqDen]; exact hd⟩
    rw [show e + 16#64 + 8#64 = e + 24#64 by rw [BitVec.add_assoc]; rfl]; exact hB2
  have hTot := sep_iff.mpr ⟨mB2, mO2, hu2, hdO2, hAtQ, hO2⟩
  exact (by dsimp only [CaFullAt]; framecalc using hTot :
    (CaFullAt st e (.rat ((1 : Rat) / (n : Rat))) ⋆ R) m2)

theorem caCtxFullAt_retire_any {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {P R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ P ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  obtain ⟨D, hD0⟩ := withDom_intro (R := CaCtxFullAt L ctxPtr st ar cs ⋆ R)
    (by framecalc using hm : (P ⋆ (CaCtxFullAt L ctxPtr st ar cs ⋆ R)) m)
  have hDD := withDom_toMemDom hD0
  obtain ⟨F, hSp, hRe⟩ := caCtxFullAt_split_arena (R := MemDom D ⋆ R)
    (by framecalc using hDD : (CaCtxFullAt L ctxPtr st ar cs ⋆ (MemDom D ⋆ R)) m)
  have ha := arena_absorb_memDom
    (by framecalc using hSp : (FlintArenaAt L.arenaPtr ar ⋆ MemDom D ⋆ (F ⋆ R)) m)
  exact ⟨ar.retire D, ArenaState.Wf.retire har, ArenaState.Extends.retire ar D,
    hRe _ R m (by framecalc using ha)⟩

theorem caTail_region40_to_arbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨w0, w1, w2, hw⟩ := region24_to_cells64 h1
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨w0, w1, w2, hw⟩, region16_to_magSlot h2⟩

theorem caTail_region80_to_acbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 80 m) :
    AcbSlot p m := by
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, caTail_region40_to_arbSlot h1, caTail_region40_to_arbSlot h2⟩

theorem wp_ca_arena_alloc_opt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} {a1 a2 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (har : ar.Wf) (ha1 : a1.val = L.arenaPtr) (bytes : BitVec 64) (ha2 : a2.val = bytes)
    {al : Nat} (hal : ((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8 = al)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m)
    (hK : ∀ (p : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctx st ar' cs ⋆ (if p = 0#64 then emp else region p al) ⋆ R) m' →
      wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc" (a1, a2, ()) k) m :=
  wp_ca_arena_alloc (bytes := bytes) (al := al) hAlloc har ha1 ha2 hal hm
    (fun m1 hm1 => hK 0#64 ar m1 har (ArenaState.Extends.refl ar)
      (by simp only [↓reduceIte]; framecalc using hm1))
    (fun p ar1 m1 hpNe har1 hExt1 hm1 => hK p ar1 m1 har1 hExt1
      (by simp only [hpNe, ↓reduceIte]; framecalc using hm1))

theorem region104_to_qqbarHdrSlot {p : BitVec 64} {m : Mem 64} (hm : region p 104 m) :
    QqbarHdrSlot p m := by
  rw [show (104 : Nat) = 24 + 80 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨w0, w1, w2, hw⟩ := region24_to_cells64 h1
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨w0, w1, w2, hw⟩, caTail_region80_to_acbSlot h2⟩

theorem caTail_nat_mul_lt_pow32 {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    a * b < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by decide)

theorem caTail_bv64_mul_nat {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  have hab := caTail_nat_mul_lt_pow32 ha hb
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a * b < 2 ^ 64)]

theorem caTail_bv64_mul_add_nat {a b c : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    (hc : c < 2 ^ 16) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 c = BitVec.ofNat 64 (a * b + c) := by
  have hab := caTail_nat_mul_lt_pow32 ha hb
  rw [caTail_bv64_mul_nat ha hb]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a * b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a * b + c < 2 ^ 64)]

theorem bv64_mul_224_eq (n : Nat) :
    BitVec.ofNat 64 n * 224#64 = BitVec.ofNat 64 (224 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (224#64 : BitVec 64).toNat = 224 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bigIntListDenotes_getElem {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int}, BigIntListDenotes st hs zs →
      ∀ (i : Nat) (hi : i < hs.length) (hi' : i < zs.length),
        BigInt.Denotes st (hs[i]'hi) (zs[i]'hi')
  | _ :: _, _ :: _, ⟨h0, _⟩, 0, _, _ => h0
  | _ :: _, _ :: _, ⟨_, htl⟩, i + 1, hi, hi' =>
      bigIntListDenotes_getElem htl i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

theorem caTail_elemWf_to_isFmpq_bound {L : CaCtxLayout} {cs : CaCtxState}
    (hwf : cs.Wf L) (e : CaElemRef) (he : CaElemWf cs e) :
    match e with
    | .rat _ => True
    | .nf fi _ => 0 < fi ∧ fi < 2 ^ 64
    | .mpolyQ fi _ _ => 0 < fi ∧ fi < 2 ^ 64
    | .special tag => 0 < tag ∧ tag < 2 ^ 64 := by
  have hfl : cs.fields.length < 2 ^ 64 := by
    rcases hwf.1 with ⟨_, _, _, _, _, _, hfc, _⟩
    have := hwf.2.2.1; omega
  have hf0 := hwf.2.2.2.2.1
  revert he; cases e with
  | rat _ => intro _; trivial
  | nf fi p =>
    intro he; rcases he with ⟨hlt, ⟨e0, m0, hget⟩, _⟩
    have hpos : 0 < fi := by
      cases fi with
      | zero => rw [hf0] at hget; cases hget
      | succ _ => exact Nat.zero_lt_succ _
    exact ⟨hpos, by omega⟩
  | mpolyQ fi num den =>
    intro he; rcases he with ⟨es0, id0, iv0, sc0, vp0, hget, _⟩
    have hlt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hget).1
    have hpos : 0 < fi := by
      cases fi with
      | zero => rw [hf0] at hget; cases hget
      | succ _ => exact Nat.zero_lt_succ _
    exact ⟨hpos, by omega⟩
  | special tag => intro he; exact he

end

meta section

open Lean

private def isCaTailAuxHead (n : Name) : Bool :=
  n == ``CaPolyRaw || n == ``CaPolySlot || n == ``CaPolyArrayAt || n == ``CaMatRaw

initialize FC.registerProtectedSpatialHead isCaTailAuxHead
initialize LeanQbe.T.C0Grind.registerHeavyHead (fun n => isCaTailAuxHead n || n == ``CaPolyReads)

end

end LeanQbe.T.Examples.Flint.Proofs
