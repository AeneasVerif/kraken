/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Shared Separation-Logic Heap Algebra & Leaf WP Proofs for Stage V2 `NativeBRepVKernelAlg`
  (`BRep/Proofs/VKernelAlgWpBase.lean`)

Provides:
1. O(1) `VkAlgWordSlots` split/join/carve algebra, `VkAlgNumAt`/`VkAlgRatAt`/`VkAlgNumArrayAt`,
   `VkAlgArenaLimbsAt`/`VkAlgArenaPrefixAt`/`VkAlgArenaAt`, `VkAlgPoly1BufAt`/`VkAlgPoly2BufAt`,
   `VkAlgScratchAt`, and read-only framing lifts for all `BrepVkAlg*` structs.
2. FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP
   proofs for the `5` leaf/near-leaf functions:
   - `brep_vkalg_copy_num_wp` (fn 1)
   - `brep_vkalg_copy_rat_wp` (fn 2)
   - `brep_vkalg_bi_cmp_mag_wp` (fn 3)
   - `brep_vkalg_bi_cmp_wp` (fn 4)
   - `brep_vkalg_bi_gcd_u64_wp` (fn 9)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Basic Load/Store, BitVec, & Framing Helpers -/

public theorem vkAlg_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkAlg_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkAlg_wp_store64_imm {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkAlg_wp_load64_add {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {p a b c v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (p + a + b) = some v) (hab : a + b = c := by decide)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (p + c)) k) m := by
  rw [← hab, ← BitVec.add_assoc]; exact ⟨v, h, hk⟩

public theorem vkAlg_wp_store64_add {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v p a b c : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 (p + a + b)) (hab : a + b = c := by decide)
    (hk : wp Γ Q X k (storeMem m i64 (p + a + b) v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (p + c)) k) m := by
  rw [← hab, ← BitVec.add_assoc]; exact ⟨hok, hk⟩

public theorem vkAlg_wp_store64_imm_add {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v p a b c : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 (p + a + b)) (hab : a + b = c := by decide)
    (hk : wp Γ Q X k (storeMem m i64 (p + a + b) v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var (p + c)) k) m := by
  rw [← hab, ← BitVec.add_assoc]; exact ⟨hok, hk⟩

public theorem vkAlg_sep_eq_to_pred {P R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, h1, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, hu, hdj, h1, hRm⟩

public theorem vkAlg_bv64_mul8 (base i : BitVec 64) :
    base + i * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem vkAlg_bv64_mul32 (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem vkAlg_bv64_mul64 (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem vkAlg_bv64_idx32_0 (p : BitVec 64) : p + 0#64 * (32 : BitVec 64) = p := by simp

public theorem vkAlg_bv64_idx32_k (p k c : BitVec 64) (h : k * (32 : BitVec 64) = c := by decide) :
    p + k * (32 : BitVec 64) = p + c := by rw [h]

public theorem vkAlg_bv64_idx64_k (p k c : BitVec 64) (h : k * (64 : BitVec 64) = c := by decide) :
    p + k * (64 : BitVec 64) = p + c := by rw [h]

public theorem vkAlg_bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem vkAlg_bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  c0_grind

public theorem vkAlg_bv64_neg1_eq : (0 : BitVec 64) - (1 : BitVec 64) = BitVec.ofInt 64 (-1) := by
  decide

public theorem vkAlg_bv64_eq0_nat {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) :
    n = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [vkAlg_bv64_ofNat_toNat hn] at h1
  exact h1

public theorem vkAlg_bv64_eq1_nat {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 1#64) :
    n = 1 := by
  have h1 := congrArg BitVec.toNat h
  rw [vkAlg_bv64_ofNat_toNat hn] at h1
  exact h1

public theorem vkAlg_bv64_ne0_pos {n : Nat} (h : BitVec.ofNat 64 n ≠ 0#64) : 0 < n := by
  apply Nat.pos_of_ne_zero; intro h0; exact h (by rw [h0])

public theorem vkAlg_bv64_ne1_zero_of_le1 {n : Nat} (hle : n ≤ 1)
    (h : BitVec.ofNat 64 n ≠ 1#64) : n = 0 := by
  by_cases h1 : n = 1
  · exfalso; exact h (by rw [h1])
  · omega

public theorem vkAlg_bv64_add_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

public theorem vkAlg_array64_four_eq (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
       cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem vkAlg_array64_eight_eq (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
       cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) := by
  simp only [array64, sep_emp]; sep_perm!

/-! ## 2. O(1) `VkAlgWordSlots` Split / Join / Carve Algebra -/

public theorem vkAlgWordSlots_zero (base : BitVec 64) :
    VkAlgWordSlots base 0 = emp := by
  funext m; apply propext
  constructor
  · rintro ⟨ws, hlen, harr⟩
    cases ws with
    | nil => exact harr
    | cons _ _ => simp at hlen
  · intro hm; exact ⟨[], rfl, hm⟩

public theorem vkAlgWordSlots_split {base : BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ n)
    {m : Mem 64} (hm : VkAlgWordSlots base n m) :
    (VkAlgWordSlots base k ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (8 * k)) (n - k)) m := by
  rcases hm with ⟨ws, hlen, harr⟩
  have hEq : ws = ws.take k ++ ws.drop k := (List.take_append_drop k ws).symm
  rw [hEq, array64_append] at harr
  have htkLen : (ws.take k).length = k := by simp [hlen, hk]
  have hdrLen : (ws.drop k).length = n - k := by simp [hlen]
  rw [htkLen] at harr
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp harr
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨ws.take k, htkLen, h1⟩, ⟨ws.drop k, hdrLen, h2⟩⟩

public theorem vkAlgWordSlots_join {base : BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ n)
    {m : Mem 64}
    (hm : (VkAlgWordSlots base k ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (8 * k)) (n - k)) m) :
    VkAlgWordSlots base n m := by
  obtain ⟨m1, m2, hu, hdj, ⟨w1, hl1, ha1⟩, ⟨w2, hl2, ha2⟩⟩ := sep_iff.mp hm
  refine ⟨w1 ++ w2, by simp [hl1, hl2]; omega, ?_⟩
  rw [array64_append, hl1]
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ha1, ha2⟩

public theorem vkAlgWordSlots_split_sep {base : BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ n)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgWordSlots base n ⋆ R) m) :
    (VkAlgWordSlots base k ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (8 * k)) (n - k) ⋆ R) m := by
  have h1 : ((VkAlgWordSlots base k ⋆
      VkAlgWordSlots (base + BitVec.ofNat 64 (8 * k)) (n - k)) ⋆ R) m :=
    sep_mono (fun _ h => vkAlgWordSlots_split k hk h) hm
  exact fperm% h1

public theorem vkAlgWordSlots_join_sep {base : BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ n)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base k ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (8 * k)) (n - k) ⋆ R) m) :
    (VkAlgWordSlots base n ⋆ R) m := by
  have h1 : ((VkAlgWordSlots base k ⋆
      VkAlgWordSlots (base + BitVec.ofNat 64 (8 * k)) (n - k)) ⋆ R) m := by fperm hm
  exact sep_mono (fun _ h => vkAlgWordSlots_join k hk h) h1

public theorem vkAlgWordSlots_carve {base : BitVec 64} {n : Nat} (off len : Nat)
    (hle : off + len ≤ n) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base n ⋆ R) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (8 * off)) len ⋆
     VkAlgWordSlots base off ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (8 * (off + len))) (n - (off + len)) ⋆ R) m := by
  have h1 := vkAlgWordSlots_split_sep off (by omega) hm
  have h2 := vkAlgWordSlots_split_sep len (by omega)
    (fperm% h1 : (VkAlgWordSlots (base + BitVec.ofNat 64 (8 * off)) (n - off) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 8 * off + 8 * len = 8 * (off + len) by omega,
    show n - off - len = n - (off + len) by omega] at h2
  exact fperm% h2

public theorem vkAlgWordSlots_uncarve {base : BitVec 64} {n : Nat} (off len : Nat)
    (hle : off + len ≤ n) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (8 * off)) len ⋆
           VkAlgWordSlots base off ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (8 * (off + len))) (n - (off + len)) ⋆ R) m) :
    (VkAlgWordSlots base n ⋆ R) m := by
  have h1 : (VkAlgWordSlots (base + BitVec.ofNat 64 (8 * off)) len ⋆
      VkAlgWordSlots ((base + BitVec.ofNat 64 (8 * off)) + BitVec.ofNat 64 (8 * len))
        ((n - off) - len) ⋆ (VkAlgWordSlots base off ⋆ R)) m := by
    rw [vkAlg_bv64_add_ofNat, show 8 * off + 8 * len = 8 * (off + len) by omega,
      show n - off - len = n - (off + len) by omega]
    exact fperm% hm
  have h2 := vkAlgWordSlots_join_sep (n := n - off) len (by omega) h1
  exact vkAlgWordSlots_join_sep (n := n) off (by omega) (fperm% h2)

public theorem vkAlgRatSlot_split {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot p ⋆ R) m) :
    (VkAlgNumSlot p ⋆ VkAlgNumSlot (p + 32#64) ⋆ R) m := by
  have h := vkAlgWordSlots_split_sep (n := 8) 4 (by omega) hm
  simpa [VkAlgNumSlot] using h

public theorem vkAlgRatSlot_join {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumSlot p ⋆ VkAlgNumSlot (p + 32#64) ⋆ R) m) :
    (VkAlgRatSlot p ⋆ R) m := by
  exact vkAlgWordSlots_join_sep (n := 8) 4 (by omega) hm

/-! ## 3. `VkAlgU64ArrayAt`, `VkAlgNumAt`, `VkAlgRatAt`, & `VkAlgNumArrayAt` Lemmas -/

public theorem vkAlgU64ArrayAt_load {base : BitVec 64} {xs : List Nat} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (VkAlgU64ArrayAt base xs ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofNat 64 (xs[i]'hi)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, harr⟩, h2⟩ := sep_iff.mp hm
  have hA : (array64 base (xs.map (BitVec.ofNat 64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, harr, h2⟩
  have hld := loadVal_array64 (i := i) (by simp [hi]) hA
  rwa [List.getElem_map] at hld

public theorem vkAlgU64ArrayAt_to_ro {base : BitVec 64} {xs : List Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length < 2 ^ 60)
    (hm : (VkAlgU64ArrayAt base xs ⋆ R) m) : VkAlgU64RoArrayAt base xs m := by
  obtain ⟨_, _, _, _, ⟨hbd, _⟩, _⟩ := sep_iff.mp hm
  exact ⟨hlen, fun i hi => ⟨hbd _ (List.getElem_mem hi), vkAlgU64ArrayAt_load hi hm⟩⟩

public theorem vkAlgU64ArrayAt_store {base : BitVec 64} {xs : List Nat} {i : Nat}
    (v : Nat) (hv : v < 2 ^ 64) (hi : i < xs.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgU64ArrayAt base xs ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * i)) ∧
    (VkAlgU64ArrayAt base (xs.set i v) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hbd, harr⟩, h2⟩ := sep_iff.mp hm
  have hA : (array64 base (xs.map (BitVec.ofNat 64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, harr, h2⟩
  obtain ⟨hok, hm'⟩ := store_array64 (BitVec.ofNat 64 v) (i := i) (by simp [hi]) hA
  refine ⟨hok, ?_⟩
  rw [← List.map_set] at hm'
  obtain ⟨m1', m2', hu', hdj', harr', h2'⟩ := sep_iff.mp hm'
  refine sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨?_, harr'⟩, h2'⟩
  intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases hki : k = i
  · subst hki; rw [List.getElem_set_self]; exact hv
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact hbd _ (List.getElem_mem (by rw [List.length_set] at hk; exact hk))

public theorem vkAlgNumSlot_store {p : BitVec 64} (n : VkAlgNumModel)
    (hoff : n.off < 2 ^ 64) (hlen : n.len < 2 ^ 64)
    (hneg : n.neg < 2 ^ 64) (hpad : n.pad < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgNumSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 n.off)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 n.len)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 n.neg)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 n.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (VkAlgNumAt p n ⋆ R) m4 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [vkAlg_array64_four_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofNat 64 n.off) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofNat 64 n.len)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofNat 64 n.neg)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofNat 64 n.pad)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ?_⟩
    have hmA : (array64 p (vkAlgNumWords n) ⋆ R)
        (storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofNat 64 n.off))
          i64 (p + 8#64) (BitVec.ofNat 64 n.len))
          i64 (p + 16#64) (BitVec.ofNat 64 n.neg))
          i64 (p + 24#64) (BitVec.ofNat 64 n.pad)) := by
      unfold vkAlgNumWords; rw [vkAlg_array64_four_eq]; exact fperm% m4
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmA
    exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hoff, hlen, hneg, hpad, hA'⟩, hB'⟩

public theorem vkAlgNumAt_to_slot {p : BitVec 64} {n : VkAlgNumModel} {m : Mem 64}
    (h : VkAlgNumAt p n m) : VkAlgNumSlot p m := ⟨vkAlgNumWords n, rfl, h.2.2.2.2⟩

public theorem vkAlgNumAt_to_slot_sep {p : BitVec 64} {n : VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgNumAt p n ⋆ R) m) :
    (VkAlgNumSlot p ⋆ R) m :=
  sep_mono (fun _ => vkAlgNumAt_to_slot) hm

public theorem vkAlgNumAt_to_ro {p : BitVec 64} {n : VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgNumAt p n ⋆ R) m) :
    VkAlgNumRoAt p n m := by
  obtain ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p (vkAlgNumWords n) ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  refine ⟨h0, h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · simpa [vkAlgNumWords] using loadVal_array64 (i := 0) (by simp [vkAlgNumWords]) hA
  · simpa [vkAlgNumWords] using loadVal_array64 (i := 1) (by simp [vkAlgNumWords]) hA
  · simpa [vkAlgNumWords] using loadVal_array64 (i := 2) (by simp [vkAlgNumWords]) hA
  · simpa [vkAlgNumWords] using loadVal_array64 (i := 3) (by simp [vkAlgNumWords]) hA

public theorem vkAlgNumRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {n : VkAlgNumModel} (hm : (P ⋆ Eq mR) m) (hR : VkAlgNumRoAt p n mR) :
    VkAlgNumRoAt p n m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hR with ⟨h0, h1, h2, h3, l0, l1, l2, l3⟩
  exact ⟨h0, h1, h2, h3, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3⟩

public theorem vkAlgRatAt_to_slot {p : BitVec 64} {q : VkAlgRatModel} {m : Mem 64}
    (h : VkAlgRatAt p q m) : VkAlgRatSlot p m := by
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
  have hS : (VkAlgNumSlot p ⋆ VkAlgNumSlot (p + 32#64)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, vkAlgNumAt_to_slot h1, vkAlgNumAt_to_slot h2⟩
  exact vkAlgWordSlots_join (n := 8) 4 (by omega) hS

public theorem vkAlgRatAt_to_slot_sep {p : BitVec 64} {q : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgRatAt p q ⋆ R) m) :
    (VkAlgRatSlot p ⋆ R) m :=
  sep_mono (fun _ => vkAlgRatAt_to_slot) hm

public theorem vkAlgRatAt_to_ro {p : BitVec 64} {q : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgRatAt p q ⋆ R) m) :
    VkAlgRatRoAt p q m := by
  unfold VkAlgRatAt at hm
  exact ⟨vkAlgNumAt_to_ro (fperm% hm : (VkAlgNumAt p q.num ⋆ _) m),
    vkAlgNumAt_to_ro (fperm% hm : (VkAlgNumAt (p + 32#64) q.den ⋆ _) m)⟩

public theorem vkAlgRatRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {q : VkAlgRatModel} (hm : (P ⋆ Eq mR) m) (hR : VkAlgRatRoAt p q mR) :
    VkAlgRatRoAt p q m :=
  ⟨vkAlgNumRoAt_lift hm hR.1, vkAlgNumRoAt_lift hm hR.2⟩

public theorem vkAlgNumWords_length (n : VkAlgNumModel) : (vkAlgNumWords n).length = 4 := rfl

public theorem vkAlgNumWords_flatMap_length (xs : List VkAlgNumModel) :
    (xs.flatMap vkAlgNumWords).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [vkAlgNumWords, ih]; omega

public theorem vkAlgNumArrayAt_nil (p : BitVec 64) : VkAlgNumArrayAt p [] = emp := by
  funext m; apply propext
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨fun _ hx => by simp at hx, h⟩

public theorem vkAlgNumArrayAt_snoc {p : BitVec 64} {xs : List VkAlgNumModel} {x : VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumArrayAt p xs ⋆ VkAlgNumAt (p + BitVec.ofNat 64 (32 * xs.length)) x ⋆ R) m) :
    (VkAlgNumArrayAt p (xs ++ [x]) ⋆ R) m := by
  have hm' : ((VkAlgNumArrayAt p xs ⋆ VkAlgNumAt (p + BitVec.ofNat 64 (32 * xs.length)) x) ⋆ R) m :=
    by fperm hm
  obtain ⟨mAB, mR, hu, hdj, hAB, hR⟩ := sep_iff.mp hm'
  obtain ⟨mA, mB, hu2, hdj2, ⟨hbdA, haA⟩, ⟨h0, h1, h2, h3, haB⟩⟩ := sep_iff.mp hAB
  refine sep_iff.mpr ⟨mAB, mR, hu, hdj, ⟨?_, ?_⟩, hR⟩
  · intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hbdA y hy
    · exact ⟨h0, h1, h2, h3⟩
  · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [array64_append, vkAlgNumWords_flatMap_length,
      show 8 * (4 * xs.length) = 32 * xs.length by omega]
    exact sep_iff.mpr ⟨mA, mB, hu2, hdj2, haA, haB⟩

public theorem vkAlgNumArrayAt_to_wordSlots {p : BitVec 64} {xs : List VkAlgNumModel}
    {m : Mem 64} (hm : VkAlgNumArrayAt p xs m) :
    VkAlgWordSlots p (4 * xs.length) m :=
  ⟨xs.flatMap vkAlgNumWords, vkAlgNumWords_flatMap_length xs, hm.2⟩

public theorem vkAlgNumArrayAt_to_wordSlots_sep {p : BitVec 64} {xs : List VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgNumArrayAt p xs ⋆ R) m) :
    (VkAlgWordSlots p (4 * xs.length) ⋆ R) m :=
  sep_mono (fun _ => vkAlgNumArrayAt_to_wordSlots) hm

public theorem vkAlgNumArrayAt_split_elem {p : BitVec 64} {xs : List VkAlgNumModel} {i : Nat}
    (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumArrayAt p xs ⋆ R) m) :
    (VkAlgNumAt (p + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) ⋆
     VkAlgNumArrayAt p (xs.take i) ⋆
     VkAlgNumArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, ⟨hbd, ha⟩, hR⟩ := sep_iff.mp hm
  have hEq : xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have htl : (xs.take i).length = i := by simp [Nat.le_of_lt hi]
    by_cases h1 : k < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      simp
    · by_cases h2 : k = i
      · subst h2
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [htl]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_singleton, htl, List.getElem_drop]
        congr 1; omega
  rw [hEq] at ha
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ha
  rw [array64_append, array64_append, List.length_append,
    vkAlgNumWords_flatMap_length, vkAlgNumWords_length,
    List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
    show 8 * (4 * i) = 32 * i by omega,
    show 8 * (4 * i + 4) = 32 * (i + 1) by omega] at ha
  obtain ⟨mL, mDr, hu1, hdj1, hL, hDr⟩ := sep_iff.mp ha
  obtain ⟨mTk, mEl, hu2, hdj2, hTk, hEl⟩ := sep_iff.mp hL
  have hbdEl := hbd _ (List.getElem_mem hi)
  have hbdTk : ∀ y ∈ xs.take i, y.off < 2 ^ 64 ∧ y.len < 2 ^ 64 ∧ y.neg < 2 ^ 64 ∧ y.pad < 2 ^ 64 :=
    fun y hy => hbd y (List.mem_of_mem_take hy)
  have hbdDr : ∀ y ∈ xs.drop (i + 1),
      y.off < 2 ^ 64 ∧ y.len < 2 ^ 64 ∧ y.neg < 2 ^ 64 ∧ y.pad < 2 ^ 64 :=
    fun y hy => hbd y (List.mem_of_mem_drop hy)
  have hFull : (((VkAlgNumArrayAt p (xs.take i) ⋆
      VkAlgNumAt (p + BitVec.ofNat 64 (32 * i)) (xs[i]'hi)) ⋆
      VkAlgNumArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) ⋆ R) m :=
    sep_iff.mpr ⟨mA, mR, hu, hdj,
      sep_iff.mpr ⟨mL, mDr, hu1, hdj1,
        sep_iff.mpr ⟨mTk, mEl, hu2, hdj2, ⟨hbdTk, hTk⟩,
          ⟨hbdEl.1, hbdEl.2.1, hbdEl.2.2.1, hbdEl.2.2.2, hEl⟩⟩,
        ⟨hbdDr, hDr⟩⟩,
      hR⟩
  exact fperm% hFull

public theorem vkAlgNumArrayAt_join_elem {p : BitVec 64} {xs : List VkAlgNumModel} {i : Nat}
    (hi : i < xs.length) (x : VkAlgNumModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumAt (p + BitVec.ofNat 64 (32 * i)) x ⋆
           VkAlgNumArrayAt p (xs.take i) ⋆
           VkAlgNumArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ R) m) :
    (VkAlgNumArrayAt p (xs.set i x) ⋆ R) m := by
  have hm' : (((VkAlgNumArrayAt p (xs.take i) ⋆
      VkAlgNumAt (p + BitVec.ofNat 64 (32 * i)) x) ⋆
      VkAlgNumArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) ⋆ R) m :=
    by fperm hm
  obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp hm'
  obtain ⟨mL, mDr, hu1, hdj1, hL, ⟨hbdDr, hDr⟩⟩ := sep_iff.mp hA
  obtain ⟨mTk, mEl, hu2, hdj2, ⟨hbdTk, hTk⟩, ⟨h0, h1, h2, h3, hEl⟩⟩ := sep_iff.mp hL
  have hEq : xs.set i x = xs.take i ++ [x] ++ xs.drop (i + 1) := by
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have htl : (xs.take i).length = i := by simp [Nat.le_of_lt hi]
    by_cases h1 : k < i
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by omega)]
      simp
    · by_cases h2 : k = i
      · subst h2
        rw [List.getElem_set_self, List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by omega)]
        simp [htl]
      · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by simp; omega)]
        simp [htl, show i + 1 + (k - (i + 1)) = k by omega]
  refine sep_iff.mpr ⟨mA, mR, hu, hdj, ⟨?_, ?_⟩, hR⟩
  · intro y hy; rw [hEq] at hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | rfl) | hy
    · exact hbdTk y hy
    · exact ⟨h0, h1, h2, h3⟩
    · exact hbdDr y hy
  · rw [hEq]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [array64_append, array64_append, List.length_append,
      vkAlgNumWords_flatMap_length, vkAlgNumWords_length,
      List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
      show 8 * (4 * i) = 32 * i by omega,
      show 8 * (4 * i + 4) = 32 * (i + 1) by omega]
    exact sep_iff.mpr ⟨mL, mDr, hu1, hdj1, sep_iff.mpr ⟨mTk, mEl, hu2, hdj2, hTk, hEl⟩, hDr⟩

public theorem vkAlgNumArrayAt_to_ro {p : BitVec 64} {xs : List VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length < 2 ^ 58)
    (hm : (VkAlgNumArrayAt p xs ⋆ R) m) : VkAlgNumRoArrayAt p xs m := by
  refine ⟨hlen, fun i hi => ?_⟩
  have hSp := vkAlgNumArrayAt_split_elem hi hm
  exact vkAlgNumAt_to_ro (fperm% hSp : (VkAlgNumAt (p + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) ⋆ _) m)

/-! ## 4. Arena, Poly1, Poly2, & Scratch Framing Helpers -/

public theorem vkAlgArenaLimbsAt_open {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R) m) :
    st.Wf ∧
    (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
     VkAlgU64ArrayAt limbsPtr st.limbs ⋆ R) m := by
  obtain ⟨ma, mb, hu, hdj, ⟨hwf, hinner⟩, hmb⟩ := sep_iff.mp hm
  exact ⟨hwf, fperm% (sep_iff.mpr ⟨ma, mb, hu, hdj, hinner, hmb⟩)⟩

public theorem vkAlgArenaLimbsAt_close {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64} (hwf : st.Wf)
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           VkAlgU64ArrayAt limbsPtr st.limbs ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R) m := by
  have hm' : ((array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      VkAlgU64ArrayAt limbsPtr st.limbs) ⋆ R) m := by fperm hm
  obtain ⟨ma, mb, hu, hdj, hA, hB⟩ := sep_iff.mp hm'
  exact sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨hwf, hA⟩, hB⟩

public theorem vkAlgArenaLimbsAt_store_len {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} (newLen : Nat) (hwf' : { st with len := newLen }.Wf)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           VkAlgU64ArrayAt limbsPtr st.limbs ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr { st with len := newLen } ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 newLen)) := by
  have hmF : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ R)) m := by fperm hm
  obtain ⟨hok, hm'⟩ := store_array64 (BitVec.ofNat 64 newLen) (i := 1) (by simp) hmF
  have hm'' : (array64 arenaPtr
      [limbsPtr, BitVec.ofNat 64 newLen, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      VkAlgU64ArrayAt limbsPtr st.limbs ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 newLen)) := by
    simp only [List.set_cons_succ, List.set_cons_zero] at hm'; fperm hm'
  exact ⟨hok, vkAlgArenaLimbsAt_close hwf' hm''⟩

public theorem vkAlgArenaPrefixAt_split {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {k1 k2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st (k1 + k2) ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st k1 ⋆
     VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k1)) (4 * k2) ⋆ R) m := by
  unfold VkAlgArenaPrefixAt at hm ⊢
  have h1 := vkAlgWordSlots_split_sep (n := 4 * (k1 + k2)) (4 * k1) (by omega)
    (fperm% hm : (VkAlgWordSlots tmpPtr (4 * (k1 + k2)) ⋆ _) m)
  rw [show 8 * (4 * k1) = 32 * k1 by omega, show 4 * (k1 + k2) - 4 * k1 = 4 * k2 by omega] at h1
  exact fperm% h1

public theorem vkAlgArenaPrefixAt_join {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {k1 k2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st k1 ⋆
           VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k1)) (4 * k2) ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st (k1 + k2) ⋆ R) m := by
  unfold VkAlgArenaPrefixAt at hm ⊢
  have h1 : (VkAlgWordSlots tmpPtr (4 * k1) ⋆
      VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (8 * (4 * k1))) (4 * (k1 + k2) - 4 * k1) ⋆
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R)) m := by
    rw [show 8 * (4 * k1) = 32 * k1 by omega, show 4 * (k1 + k2) - 4 * k1 = 4 * k2 by omega]
    exact fperm% hm
  exact fperm% (vkAlgWordSlots_join_sep (n := 4 * (k1 + k2)) (4 * k1) (by omega) h1)

public theorem vkAlgArenaAt_open {arenaPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgArenaAt arenaPtr st ⋆ R) m) :
    ∃ limbsPtr tmpPtr : BitVec 64,
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m := by
  obtain ⟨ma, mb, hu, hdj, ⟨lp, tp, hA⟩, hB⟩ := sep_iff.mp hm
  exact ⟨lp, tp, sep_iff.mpr ⟨ma, mb, hu, hdj, hA, hB⟩⟩

public theorem vkAlgArenaAt_close {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    (VkAlgArenaAt arenaPtr st ⋆ R) m := by
  obtain ⟨ma, mb, hu, hdj, hA, hB⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨limbsPtr, tmpPtr, hA⟩, hB⟩

public theorem vkAlgArenaExtends_refl (st : VkAlgArenaState) : st.Extends st :=
  ⟨rfl, Nat.le_refl _, fun _ _ => rfl⟩

public theorem vkAlgArenaExtends_trans {s1 s2 s3 : VkAlgArenaState}
    (h12 : s1.Extends s2) (h23 : s2.Extends s3) : s1.Extends s3 :=
  ⟨h12.1.trans h23.1, Nat.le_trans h12.2.1 h23.2.1,
   fun i hi => (h23.2.2 i (Nat.lt_of_lt_of_le hi h12.2.1)).trans (h12.2.2 i hi)⟩

public theorem vkAlgNumInArena_extends {s1 s2 : VkAlgArenaState} {n : VkAlgNumModel}
    (hwf1 : s1.Wf) (hwf2 : s2.Wf) (hext : s1.Extends s2) (hn : VkAlgNumInArena s1 n) :
    VkAlgNumInArena s2 n ∧ vkAlgNumVal s2.limbs n = vkAlgNumVal s1.limbs n := by
  obtain ⟨hin, hwf, hval⟩ := vkAlgNumVal_extends hwf1 hwf2 hext hn.1 hn.2
  exact ⟨⟨hin, hwf⟩, hval⟩

public theorem vkAlgRatInArena_extends {s1 s2 : VkAlgArenaState} {q : VkAlgRatModel}
    (hwf1 : s1.Wf) (hwf2 : s2.Wf) (hext : s1.Extends s2) (hq : VkAlgRatInArena s1 q) :
    VkAlgRatInArena s2 q ∧ q.toRat s2.limbs = q.toRat s1.limbs := by
  obtain ⟨hn, hvn⟩ := vkAlgNumInArena_extends hwf1 hwf2 hext hq.1
  obtain ⟨hd, hvd⟩ := vkAlgNumInArena_extends hwf1 hwf2 hext hq.2.1
  exact ⟨⟨hn, hd, hq.2.2.1, hq.2.2.2⟩, by unfold VkAlgRatModel.toRat; rw [hvn, hvd]⟩

public theorem vkAlgListNumInArena_extends {s1 s2 : VkAlgArenaState} {xs : List VkAlgNumModel}
    (hwf1 : s1.Wf) (hwf2 : s2.Wf) (hext : s1.Extends s2)
    (hxs : ∀ x ∈ xs, VkAlgNumInArena s1 x) :
    (∀ x ∈ xs, VkAlgNumInArena s2 x) ∧
    xs.map (vkAlgNumVal s2.limbs) = xs.map (vkAlgNumVal s1.limbs) := by
  constructor
  · intro x hx; exact (vkAlgNumInArena_extends hwf1 hwf2 hext (hxs x hx)).1
  · apply List.map_congr_left
    intro x hx; exact (vkAlgNumInArena_extends hwf1 hwf2 hext (hxs x hx)).2

public theorem vkAlgPoly1BufAt_to_slot {p cPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {m : Mem 64}
    (hm : VkAlgPoly1BufAt p cPtr cap st cs m) :
    VkAlgPoly1BufSlot p cPtr cap m := by
  rcases hm with ⟨hlen, hcap, _, _, pad, hsep⟩
  refine ⟨hcap, BitVec.ofNat 64 cs.length, pad, ?_⟩
  have h1 := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hsep : (VkAlgNumArrayAt cPtr cs ⋆ _) m)
  have h2 : (VkAlgWordSlots cPtr (4 * cs.length) ⋆
      VkAlgWordSlots (cPtr + BitVec.ofNat 64 (8 * (4 * cs.length))) (4 * cap - 4 * cs.length) ⋆
      array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad]) m := by
    rw [show 8 * (4 * cs.length) = 32 * cs.length by omega,
      show 4 * cap - 4 * cs.length = 4 * (cap - cs.length) by omega]
    exact fperm% h1
  exact fperm% (vkAlgWordSlots_join_sep (n := 4 * cap) (4 * cs.length) (by omega) h2)

public theorem vkAlgPoly1BufAt_to_ro {p cPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ R) m) :
    ∃ pad : Nat, VkAlgPoly1RoAt p ⟨cs, cap, pad⟩ m := by
  obtain ⟨mA, mR, hu, hdj, ⟨hlen, hcap, _, _, pad, hsep⟩, hR⟩ := sep_iff.mp hm
  have hAll : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
      VkAlgNumArrayAt cPtr cs ⋆
      VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length)) ⋆ R) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hsep, hR⟩)
  have hHdr : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆ _) m :=
    fperm% hAll
  refine ⟨pad.toNat, cPtr, hlen, hcap, pad.isLt, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using loadVal_array64 (i := 0) (by simp) hHdr
  · simpa using loadVal_array64 (i := 1) (by simp) hHdr
  · simpa using loadVal_array64 (i := 2) (by simp) hHdr
  · have h3 := loadVal_array64 (i := 3) (by simp) hHdr
    simpa [BitVec.ofNat_toNat] using h3
  · exact vkAlgNumArrayAt_to_ro (by dsimp; unfold vkAlgMaxPoly1Len at hcap; omega) (fperm% hAll)

public theorem vkAlgPoly1RoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {poly : VkAlgPoly1Model} (hm : (P ⋆ Eq mR) m) (hR : VkAlgPoly1RoAt p poly mR) :
    VkAlgPoly1RoAt p poly m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hR with ⟨cPtr, h1, h2, h3, l0, l1, l2, l3, hlen, harr⟩
  exact ⟨cPtr, h1, h2, h3, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, hlen,
    fun i hi => vkAlgNumRoAt_lift hm (harr i hi)⟩

public theorem vkAlgPoly2BufAt_to_slot {p cPtr : BitVec 64} {strideU : Nat}
    {st : VkAlgArenaState} {lu lv : Nat} {m : Mem 64}
    (hm : VkAlgPoly2BufAt p cPtr strideU st lu lv m) :
    VkAlgPoly2BufSlot p cPtr strideU m := by
  rcases hm with ⟨_, hsu, hlv, grid, hglen, _, hsep⟩
  refine ⟨hsu, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, ?_⟩
  have h1 := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hsep : (VkAlgNumArrayAt cPtr grid ⋆ _) m)
  rw [hglen] at h1
  have hmul : lv * strideU ≤ vkAlgMaxBivLen * strideU := Nat.mul_le_mul_right strideU hlv
  have h2 : (VkAlgWordSlots cPtr (4 * (lv * strideU)) ⋆
      VkAlgWordSlots (cPtr + BitVec.ofNat 64 (8 * (4 * (lv * strideU))))
        (4 * (vkAlgMaxBivLen * strideU) - 4 * (lv * strideU)) ⋆
      array64 p [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 strideU]) m := by
    rw [show 8 * (4 * (lv * strideU)) = 32 * (lv * strideU) by omega,
      show 4 * (vkAlgMaxBivLen * strideU) - 4 * (lv * strideU) =
        4 * ((vkAlgMaxBivLen - lv) * strideU) by
          have : (vkAlgMaxBivLen - lv) * strideU = vkAlgMaxBivLen * strideU - lv * strideU :=
            Nat.sub_mul _ _ _
          omega]
    exact fperm% h1
  exact fperm% (vkAlgWordSlots_join_sep (n := 4 * (vkAlgMaxBivLen * strideU))
    (4 * (lv * strideU)) (by omega) h2)

public theorem vkAlgPoly2RoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {lu lv su : Nat} {grid : List VkAlgNumModel}
    (hm : (P ⋆ Eq mR) m) (hR : VkAlgPoly2RoAt p lu lv su grid mR) :
    VkAlgPoly2RoAt p lu lv su grid m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hR with ⟨cPtr, h1, h2, h3, h4, l0, l1, l2, l3, hlen, harr⟩
  exact ⟨cPtr, h1, h2, h3, h4, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, hlen,
    fun i hi => vkAlgNumRoAt_lift hm (harr i hi)⟩

public theorem vkAlgScratchHdrRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64}
    {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64} {nCap pCap bCap rCap : Nat}
    (hm : (P ⋆ Eq mR) m)
    (hR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) :
    VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hR with ⟨h1, h2, h3, h4, h5, h6, h7, h8, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7⟩

public theorem vkAlgBallRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {b : VkAlgBall} (hm : (P ⋆ Eq mR) m) (hR : VkAlgBallRoAt p b mR) :
    VkAlgBallRoAt p b m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hR with ⟨h1, h2, h3, h4, h5, l0, l1, l2⟩
  exact ⟨h1, h2, h3, h4, h5, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2⟩

public theorem vkAlgRealRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {r : VkAlgRealModel} (hm : (P ⋆ Eq mR) m) (hR : VkAlgRealRoAt p r mR) :
    VkAlgRealRoAt p r m :=
  ⟨vkAlgPoly1RoAt_lift hm hR.1, vkAlgRatRoAt_lift hm hR.2.1, vkAlgRatRoAt_lift hm hR.2.2⟩

public theorem vkAlgCurveSegRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {lu lv su : Nat} {grid : List VkAlgNumModel} {u0 u1 : VkAlgRatModel}
    (hm : (P ⋆ Eq mR) m) (hR : VkAlgCurveSegRoAt p lu lv su grid u0 u1 mR) :
    VkAlgCurveSegRoAt p lu lv su grid u0 u1 m :=
  ⟨vkAlgPoly2RoAt_lift hm hR.1, vkAlgRatRoAt_lift hm hR.2.1, vkAlgRatRoAt_lift hm hR.2.2⟩

public theorem vkAlgLinHalfRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {lin : VkAlgLinHalfModel} (hm : (P ⋆ Eq mR) m) (hR : VkAlgLinHalfRoAt p lin mR) :
    VkAlgLinHalfRoAt p lin m :=
  ⟨vkAlgNumRoAt_lift hm hR.1, vkAlgNumRoAt_lift hm hR.2.1, vkAlgNumRoAt_lift hm hR.2.2⟩

public theorem vkAlgRatRangeRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {rng : VkAlgRatRangeModel} (hm : (P ⋆ Eq mR) m) (hR : VkAlgRatRangeRoAt p rng mR) :
    VkAlgRatRangeRoAt p rng m :=
  ⟨vkAlgRatRoAt_lift hm hR.1, vkAlgRatRoAt_lift hm hR.2⟩

public theorem vkAlgU64RoArrayAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {base : BitVec 64}
    {xs : List Nat} (hm : (P ⋆ Eq mR) m) (hR : VkAlgU64RoArrayAt base xs mR) :
    VkAlgU64RoArrayAt base xs m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  exact ⟨hR.1, fun i hi => ⟨(hR.2 i hi).1, loadVal_frame hEq (hR.2 i hi).2⟩⟩

/-! ## 5. Arithmetic Sign & Limb Comparison Bridges -/

public theorem vkAlg_intSign_lt {a b : Int} (h : a < b) : vkAlgIntSign (a - b) = -1 := by
  unfold vkAlgIntSign; split <;> (try split) <;> omega

public theorem vkAlg_intSign_gt {a b : Int} (h : b < a) : vkAlgIntSign (a - b) = 1 := by
  unfold vkAlgIntSign; split <;> (try split) <;> omega

public theorem vkAlg_intSign_eq {a b : Int} (h : a = b) : vkAlgIntSign (a - b) = 0 := by
  unfold vkAlgIntSign; subst h; simp

public theorem vkAlg_slice_all_lt_base {limbs : List Nat} {n : VkAlgNumModel}
    (hwf : VkAlgNumWf limbs n) :
    ∀ w ∈ vkAlgNumSlice limbs n, w < vkAlgLimbBase := by
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have hlen := vkAlgNumSlice_length hwf.1 hwf.2.1
  have hkn : k < n.len := by rwa [hlen] at hk
  have hgd := vkAlgNumSlice_getD hwf.1 hwf.2.1 hkn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hgd
  rw [hgd]; exact hwf.2.2.2.2.1 k hkn

public theorem vkAlgLimbsVal_lt_of_len_lt {xs ys : List Nat}
    (hbx : ∀ w ∈ xs, w < vkAlgLimbBase)
    (htopy : 0 < ys.getD (ys.length - 1) 0)
    (hlt : xs.length < ys.length) :
    vkAlgLimbsVal xs < vkAlgLimbsVal ys := by
  have hxLt : vkAlgLimbsVal xs < vkAlgLimbBase ^ xs.length := vkAlgLimbsVal_lt_pow xs hbx
  have hyPos : 0 < ys.length := by omega
  have hysplit : ys = ys.take (ys.length - 1) ++ [ys[ys.length - 1]'(by omega)] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    have htl : (ys.take (ys.length - 1)).length = ys.length - 1 := by simp
    by_cases h1 : i < ys.length - 1
    · rw [List.getElem_append_left (by omega)]; simp
    · have hiEq : i = ys.length - 1 := by omega
      subst hiEq; rw [List.getElem_append_right (by omega)]; simp [htl]
  have hyLast : 0 < ys[ys.length - 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at htopy
    exact htopy
  have hyGe : vkAlgLimbBase ^ (ys.length - 1) ≤ vkAlgLimbsVal ys := by
    conv => rhs; rw [hysplit]
    rw [vkAlgLimbsVal_snoc, List.length_take, Nat.min_eq_left (by omega)]
    have h1 : vkAlgLimbBase ^ (ys.length - 1) * 1 ≤
        vkAlgLimbBase ^ (ys.length - 1) * ys[ys.length - 1]'(by omega) :=
      Nat.mul_le_mul_left _ hyLast
    omega
  have hPowLe : vkAlgLimbBase ^ xs.length ≤ vkAlgLimbBase ^ (ys.length - 1) :=
    Nat.pow_le_pow_right (by unfold vkAlgLimbBase; omega) (by omega)
  omega

/-! ## 6. Leaf WP Proofs (`copy_num`, `copy_rat`, `bi_cmp_mag`, `bi_cmp`, `bi_gcd_u64`) -/

/-- 1. `brep_vkalg_copy_num` exact descriptor copy WP. -/
public theorem brep_vkalg_copy_num_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgCopyNumSpec xs m Q X →
      Func.wp Γ brep_vkalg_copy_num.body xs m Q X := by
  dsimp [brep_vkalg_copy_num]
  rintro ⟨dstPtr, srcPtr, ⟨⟩⟩ m Q X ⟨n, R, hm0, hRoR, hQ⟩
  obtain ⟨mD, mR, hu, hdj, hD, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkAlgNumSlot dstPtr ⋆ Eq mR) m := sep_iff.mpr ⟨mD, mR, hu, hdj, hD, rfl⟩
  have hRo0 := hRoR mR hRm
  have hRoM := vkAlgNumRoAt_lift hmEq hRo0
  let n0 : VkAlgNumModel := { n with pad := 0 }
  obtain ⟨ma, mb, hu', hdj', ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hmEq
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [vkAlg_array64_four_eq] at harr
    have h0 : ((cell64 dstPtr w0 ⋆ cell64 (dstPtr + 8#64) w1 ⋆
        cell64 (dstPtr + 16#64) w2 ⋆ cell64 (dstPtr + 24#64) w3) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨ma, mb, hu', hdj', harr, hmb⟩
    obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofNat 64 n.off)
      (fperm% h0 : (cell64 dstPtr w0 ⋆ _) m)
    have hRo1 := vkAlgNumRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) _) hRo0
    obtain ⟨ok1, hm2⟩ := store_cell64 (BitVec.ofNat 64 n.len)
      (fperm% hm1 : (cell64 (dstPtr + 8#64) w1 ⋆ _) _)
    have hRo2 := vkAlgNumRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) _) hRo0
    obtain ⟨ok2, hm3⟩ := store_cell64 (BitVec.ofNat 64 n.neg)
      (fperm% hm2 : (cell64 (dstPtr + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, hm4⟩ := store_cell64 0#64
      (fperm% hm3 : (cell64 (dstPtr + 24#64) w3 ⋆ _) _)
    have hmOut : (VkAlgNumAt dstPtr n0 ⋆ Eq mR)
        (storeMem (storeMem (storeMem (storeMem m i64 dstPtr (BitVec.ofNat 64 n.off))
          i64 (dstPtr + 8#64) (BitVec.ofNat 64 n.len))
          i64 (dstPtr + 16#64) (BitVec.ofNat 64 n.neg))
          i64 (dstPtr + 24#64) 0#64) := by
      have hmA : (array64 dstPtr (vkAlgNumWords n0) ⋆ Eq mR)
          (storeMem (storeMem (storeMem (storeMem m i64 dstPtr (BitVec.ofNat 64 n.off))
            i64 (dstPtr + 8#64) (BitVec.ofNat 64 n.len))
            i64 (dstPtr + 16#64) (BitVec.ofNat 64 n.neg))
            i64 (dstPtr + 24#64) 0#64) := by
        unfold vkAlgNumWords; dsimp only [n0]; rw [vkAlg_array64_four_eq]; exact fperm% hm4
      obtain ⟨mA, mB, hu4, hdj4, hA4, hB4⟩ := sep_iff.mp hmA
      exact sep_iff.mpr ⟨mA, mB, hu4, hdj4,
        ⟨hRo0.1, hRo0.2.1, hRo0.2.2.1, by dsimp [n0]; omega, hA4⟩, hB4⟩
    clear h0 hm1 hm2 hm3 hm4
    unfold Func.wp brep_vkalg_copy_num_body
    apply vkAlg_wp_load64 hRoM.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 ok0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hRo1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 ok1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hRo2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 ok2; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm ok3
    exact hQ _ (vkAlg_sep_eq_to_pred hRm hmOut)

/-- 2. `brep_vkalg_copy_rat` exact rational descriptor copy WP. -/
public theorem brep_vkalg_copy_rat_wp (Γ : Env)
    (hCopyNum : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec) :
    ∀ xs m Q X, brepVkAlgCopyRatSpec xs m Q X →
      Func.wp Γ brep_vkalg_copy_rat.body xs m Q X := by
  dsimp [brep_vkalg_copy_rat]
  rintro ⟨dstPtr, srcPtr, ⟨⟩⟩ m Q X ⟨q, R, hm0, hRoR, hQ⟩
  obtain ⟨mD, mR, hu, hdj, hD, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkAlgRatSlot dstPtr ⋆ Eq mR) m := sep_iff.mpr ⟨mD, mR, hu, hdj, hD, rfl⟩
  have hRo0 := hRoR mR hRm
  have hSp := vkAlgRatSlot_split hmEq
  unfold Func.wp brep_vkalg_copy_rat_body
  apply wp_call_of_spec; apply hCopyNum
  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨q.num, VkAlgNumSlot (dstPtr + 32#64) ⋆ Eq mR, fperm% hSp,
    fun m1 hm1 => vkAlgNumRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) m1) hRo0.1, ?_⟩
  intro m1 hm1
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hCopyNum
  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨q.den, VkAlgNumAt dstPtr { q.num with pad := 0 } ⋆ Eq mR, fperm% hm1,
    fun m2 hm2 => vkAlgNumRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) m2) hRo0.2, ?_⟩
  intro m2 hm2
  have hmFin : (VkAlgRatAt dstPtr ⟨{ q.num with pad := 0 }, { q.den with pad := 0 }⟩ ⋆ Eq mR) m2 :=
    by unfold VkAlgRatAt; exact fperm% hm2
  exact hQ m2 (vkAlg_sep_eq_to_pred hRm hmFin)

/-- 3. `brep_vkalg_bi_cmp_mag` exact unsigned limb-slice comparator WP. -/
public theorem brep_vkalg_bi_cmp_mag_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgBiCmpMagSpec xs m Q X →
      Func.wp Γ brep_vkalg_bi_cmp_mag.body xs m Q X := by
  dsimp [brep_vkalg_bi_cmp_mag]
  rintro ⟨limbsPtr, offABv, lenABv, offBBv, lenBBv, ⟨⟩⟩ m Q X ⟨limbs, hArr, hWfA, hWfB, hQ⟩
  let na : VkAlgNumModel := ⟨offABv.toNat, lenABv.toNat, 0, 0⟩
  let nb : VkAlgNumModel := ⟨offBBv.toNat, lenBBv.toNat, 0, 0⟩
  have hLenLt := hArr.1
  have hSla : (vkAlgNumSlice limbs na).length = lenABv.toNat :=
    vkAlgNumSlice_length hWfA.1 hWfA.2.1
  have hSlb : (vkAlgNumSlice limbs nb).length = lenBBv.toNat :=
    vkAlgNumSlice_length hWfB.1 hWfB.2.1
  unfold Func.wp brep_vkalg_bi_cmp_mag_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hltLen : lenABv.toNat < lenBBv.toNat := by assumption
      have hTopB : 0 < (vkAlgNumSlice limbs nb).getD ((vkAlgNumSlice limbs nb).length - 1) 0 := by
        rw [hSlb, vkAlgNumSlice_getD hWfB.1 hWfB.2.1 (by dsimp [nb]; omega)]
        have ht := hWfB.2.2.2.2.2 (by dsimp [nb]; omega)
        rwa [show nb.off + (nb.len - 1) = nb.off + nb.len - 1 by dsimp [nb]; omega]
      have hLtVal : vkAlgLimbsVal (vkAlgNumSlice limbs na) <
          vkAlgLimbsVal (vkAlgNumSlice limbs nb) :=
        vkAlgLimbsVal_lt_of_len_lt (vkAlg_slice_all_lt_base hWfA) hTopB
          (by rw [hSla, hSlb]; exact hltLen)
      have hSgn := vkAlg_intSign_lt (Int.ofNat_lt.mpr hLtVal)
      change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) m
      rw [vkAlg_bv64_neg1_eq, ← hSgn]; exact hQ
    · ftactic =>
      have hgtLen : lenBBv.toNat < lenABv.toNat := by assumption
      have hTopA : 0 < (vkAlgNumSlice limbs na).getD ((vkAlgNumSlice limbs na).length - 1) 0 := by
        rw [hSla, vkAlgNumSlice_getD hWfA.1 hWfA.2.1 (by dsimp [na]; omega)]
        have ht := hWfA.2.2.2.2.2 (by dsimp [na]; omega)
        rwa [show na.off + (na.len - 1) = na.off + na.len - 1 by dsimp [na]; omega]
      have hLtVal : vkAlgLimbsVal (vkAlgNumSlice limbs nb) <
          vkAlgLimbsVal (vkAlgNumSlice limbs na) :=
        vkAlgLimbsVal_lt_of_len_lt (vkAlg_slice_all_lt_base hWfB) hTopA
          (by rw [hSla, hSlb]; exact hgtLen)
      have hSgn := vkAlg_intSign_gt (Int.ofNat_lt.mpr hLtVal)
      rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
    ftactic =>
    have hEqLen : lenABv.toNat = lenBBv.toNat := by omega
    floop_inv
      (inv := fun (i, ()) ml =>
        ml = m ∧ i.toNat ≤ lenABv.toNat ∧
        ∀ k, i.toNat ≤ k → k < lenABv.toNat →
          (vkAlgNumSlice limbs na).getD k 0 = (vkAlgNumSlice limbs nb).getD k 0)
      (μ := fun (i, ()) => i.toNat)
    · fjump; exact ⟨rfl, Nat.le_refl _, fun _ h1 h2 => by omega⟩
    · rename_i ih hiLe hEqHi
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hiPos : 0 < i.toNat := by omega
          have hSub := vkAlg_bv64_sub1_toNat hiPos
          let idx := i - 1#64
          have hIdxLt : idx.toNat < lenABv.toNat := by dsimp [idx]; omega
          have hAIdxLt : offABv.toNat + idx.toNat < limbs.length := by
            have := hWfA.1; have := hWfA.2.1; dsimp [na] at this; omega
          have hBIdxLt : offBBv.toNat + idx.toNat < limbs.length := by
            have := hWfB.1; have := hWfB.2.1; dsimp [nb] at this; omega
          have hOffAAdd : (offABv + idx).toNat = offABv.toNat + idx.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hOffBAdd : (offBBv + idx).toNat = offBBv.toNat + idx.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hLdA : loadVal m i64 (limbsPtr + (offABv + idx) * (8 : BitVec 64)) =
              some (BitVec.ofNat 64 (limbs[offABv.toNat + idx.toNat]'hAIdxLt)) := by
            rw [vkAlg_bv64_mul8, hOffAAdd]; exact (hArr.2 _ hAIdxLt).2
          have hLdB : loadVal m i64 (limbsPtr + (offBBv + idx) * (8 : BitVec 64)) =
              some (BitVec.ofNat 64 (limbs[offBBv.toNat + idx.toNat]'hBIdxLt)) := by
            rw [vkAlg_bv64_mul8, hOffBAdd]; exact (hArr.2 _ hBIdxLt).2
          have hLa64 := vkAlg_bv64_ofNat_toNat (hArr.2 _ hAIdxLt).1
          have hLb64 := vkAlg_bv64_ofNat_toNat (hArr.2 _ hBIdxLt).1
          have hSlAGet : (vkAlgNumSlice limbs na).getD idx.toNat 0 =
              limbs[offABv.toNat + idx.toNat]'hAIdxLt := by
            rw [vkAlgNumSlice_getD hWfA.1 hWfA.2.1 hIdxLt, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hAIdxLt]; rfl
          have hSlBGet : (vkAlgNumSlice limbs nb).getD idx.toNat 0 =
              limbs[offBBv.toNat + idx.toNat]'hBIdxLt := by
            rw [vkAlgNumSlice_getD hWfB.1 hWfB.2.1 (by dsimp [nb]; omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hBIdxLt]; rfl
          apply vkAlg_wp_load64 hLdA; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdB; sym =>
            fsteps_nogrp
            · ftactic =>
              have hLtVal : vkAlgLimbsVal (vkAlgNumSlice limbs na) <
                  vkAlgLimbsVal (vkAlgNumSlice limbs nb) :=
                vkAlgLimbsVal_cmp_hi_to_lo (idx := idx.toNat) (by rw [hSla, hSlb]; exact hEqLen)
                  (vkAlg_slice_all_lt_base hWfA) (vkAlg_slice_all_lt_base hWfB)
                  (by rw [hSla]; exact hIdxLt)
                  (fun k hk1 hk2 =>
                    hEqHi k (by dsimp [idx] at hk1; omega) (by rw [hSla] at hk2; exact hk2))
                  (by rw [hSlAGet, hSlBGet]; omega)
              have hSgn := vkAlg_intSign_lt (Int.ofNat_lt.mpr hLtVal)
              change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) m
              rw [vkAlg_bv64_neg1_eq, ← hSgn]; exact hQ
            · ftactic =>
              have hLtVal : vkAlgLimbsVal (vkAlgNumSlice limbs nb) <
                  vkAlgLimbsVal (vkAlgNumSlice limbs na) :=
                vkAlgLimbsVal_cmp_hi_to_lo (idx := idx.toNat)
                  (by rw [hSla, hSlb]; exact hEqLen.symm)
                  (vkAlg_slice_all_lt_base hWfB) (vkAlg_slice_all_lt_base hWfA)
                  (by rw [hSlb]; omega)
                  (fun k hk1 hk2 =>
                    (hEqHi k (by dsimp [idx] at hk1; omega) (by rw [hSlb] at hk2; omega)).symm)
                  (by rw [hSlAGet, hSlBGet]; omega)
              have hSgn := vkAlg_intSign_gt (Int.ofNat_lt.mpr hLtVal)
              rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
            · ftactic =>
              have hSub' : (i - 1).toNat = i.toNat - 1 := hSub
              omega
            · ftactic =>
              have hSub' : (i - 1).toNat = i.toNat - 1 := hSub
              have hIdxEq2 : idx.toNat = i.toNat - 1 := hSub
              refine ⟨rfl, by omega, fun k hk1 hk2 => ?_⟩
              by_cases hki : k = idx.toNat
              · subst hki; rw [hSlAGet, hSlBGet]; omega
              · exact hEqHi k (by omega) hk2
        · ftactic =>
          have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
          have hi0 : i.toNat = 0 := by omega
          have hSlEq : vkAlgNumSlice limbs na = vkAlgNumSlice limbs nb := by
            apply List.ext_getElem (by rw [hSla, hSlb]; exact hEqLen)
            intro k hka hkb
            have heq := hEqHi k (by omega) (by rw [hSla] at hka; exact hka)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb] at heq
            simpa using heq
          rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide,
            ← vkAlg_intSign_eq (congrArg (fun l => (vkAlgLimbsVal l : Int)) hSlEq)]
          exact hQ

/-- 4. `brep_vkalg_bi_cmp` exact signed comparator WP. -/
public theorem brep_vkalg_bi_cmp_wp (Γ : Env)
    (hMag : Γ.Has "brep_vkalg_bi_cmp_mag" brepVkAlgBiCmpMagSpec) :
    ∀ xs m Q X, brepVkAlgBiCmpSpec xs m Q X →
      Func.wp Γ brep_vkalg_bi_cmp.body xs m Q X := by
  dsimp [brep_vkalg_bi_cmp]
  rintro ⟨limbsPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨limbs, a, b, hArr, hARo, hBRo, hWfA, hWfB, hQ⟩
  rcases hARo with ⟨haO, haL, haN, _, laO, laL, laN, _⟩
  rcases hBRo with ⟨hbO, hbL, hbN, _, lbO, lbL, lbN, _⟩
  have haL64 := vkAlg_bv64_ofNat_toNat haL; have hbL64 := vkAlg_bv64_ofNat_toNat hbL
  have haN64 := vkAlg_bv64_ofNat_toNat haN; have hbN64 := vkAlg_bv64_ofNat_toNat hbN
  have haO64 := vkAlg_bv64_ofNat_toNat haO; have hbO64 := vkAlg_bv64_ofNat_toNat hbO
  unfold Func.wp brep_vkalg_bi_cmp_body
  apply vkAlg_wp_load64 laL; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 lbL; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := []) (P := fun () ml => ml = m ∧ ¬ (a.len = 0 ∧ b.len = 0))
  · rintro _J ⟨⟩ ml ⟨rfl, hNotBoth0⟩
    apply vkAlg_wp_load64 laN; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 lbN; sym =>
      fsteps_nogrp
      · ftactic =>
        have ha0 := vkAlg_bv64_eq0_nat haL (by assumption)
        have hva := (vkAlgNumVal_eq_zero_iff hWfA).mpr ha0
        have hvb := (vkAlgNumVal_lt_zero_iff hWfB).mpr
          ⟨Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨ha0, h⟩,
           vkAlg_bv64_eq1_nat hbN (by assumption)⟩
        have hSgn := vkAlg_intSign_gt (by omega : vkAlgNumVal limbs b < vkAlgNumVal limbs a)
        rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
      · ftactic =>
        have ha0 := vkAlg_bv64_eq0_nat haL (by assumption)
        have hva := (vkAlgNumVal_eq_zero_iff hWfA).mpr ha0
        have hvb := (vkAlgNumVal_gt_zero_iff hWfB).mpr
          ⟨Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨ha0, h⟩,
           vkAlg_bv64_ne1_zero_of_le1 hWfB.2.2.1 (by assumption)⟩
        have hSgn := vkAlg_intSign_lt (by omega : vkAlgNumVal limbs a < vkAlgNumVal limbs b)
        change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) ml
        rw [vkAlg_bv64_neg1_eq, ← hSgn]; exact hQ
      · ftactic =>
        have hb0 := vkAlg_bv64_eq0_nat hbL (by assumption)
        have hvb := (vkAlgNumVal_eq_zero_iff hWfB).mpr hb0
        have hva := (vkAlgNumVal_lt_zero_iff hWfA).mpr
          ⟨Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨h, hb0⟩,
           vkAlg_bv64_eq1_nat haN (by assumption)⟩
        have hSgn := vkAlg_intSign_lt (by omega : vkAlgNumVal limbs a < vkAlgNumVal limbs b)
        change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) ml
        rw [vkAlg_bv64_neg1_eq, ← hSgn]; exact hQ
      · ftactic =>
        have hb0 := vkAlg_bv64_eq0_nat hbL (by assumption)
        have hvb := (vkAlgNumVal_eq_zero_iff hWfB).mpr hb0
        have hva := (vkAlgNumVal_gt_zero_iff hWfA).mpr
          ⟨Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨h, hb0⟩,
           vkAlg_bv64_ne1_zero_of_le1 hWfA.2.2.1 (by assumption)⟩
        have hSgn := vkAlg_intSign_gt (by omega : vkAlgNumVal limbs b < vkAlgNumVal limbs a)
        rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
      · ftactic =>
        have haNeg1 := vkAlg_bv64_eq1_nat haN (by assumption)
        have hbNeg0 : b.neg = 0 := Classical.byContradiction fun h0 => by
          have hne : BitVec.ofNat 64 a.neg ≠ BitVec.ofNat 64 b.neg := by assumption
          have : b.neg = 1 := by have := hWfB.2.2.1; omega
          exact hne (by rw [haNeg1, this])
        have hva := (vkAlgNumVal_lt_zero_iff hWfA).mpr ⟨vkAlg_bv64_ne0_pos (by assumption), haNeg1⟩
        have hvb := (vkAlgNumVal_gt_zero_iff hWfB).mpr ⟨vkAlg_bv64_ne0_pos (by assumption), hbNeg0⟩
        have hSgn := vkAlg_intSign_lt (by omega : vkAlgNumVal limbs a < vkAlgNumVal limbs b)
        change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) ml
        rw [vkAlg_bv64_neg1_eq, ← hSgn]; exact hQ
      · ftactic =>
        have haNeg0 := vkAlg_bv64_ne1_zero_of_le1 hWfA.2.2.1 (by assumption)
        have hbNeg1 : b.neg = 1 := Classical.byContradiction fun h1 => by
          have hne : BitVec.ofNat 64 a.neg ≠ BitVec.ofNat 64 b.neg := by assumption
          have : b.neg = 0 := by have := hWfB.2.2.1; omega
          exact hne (by rw [haNeg0, this])
        have hva := (vkAlgNumVal_gt_zero_iff hWfA).mpr ⟨vkAlg_bv64_ne0_pos (by assumption), haNeg0⟩
        have hvb := (vkAlgNumVal_lt_zero_iff hWfB).mpr ⟨vkAlg_bv64_ne0_pos (by assumption), hbNeg1⟩
        have hSgn := vkAlg_intSign_gt (by omega : vkAlgNumVal limbs b < vkAlgNumVal limbs a)
        rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
      ftactic =>
      have hNegEq : a.neg = b.neg := by
        have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 a.neg =
          BitVec.ofNat 64 b.neg)
        rwa [haN64, hbN64] at this
      apply vkAlg_wp_load64 laO; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 lbO; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMag
      dsimp only [vals, Arg.val, brepVkAlgBiCmpMagSpec]
      refine ⟨limbs, hArr, ?_, ?_, ?_⟩
      · rw [haO64, haL64]; exact ⟨hWfA.1, hWfA.2.1, Nat.zero_le _, fun _ => rfl,
          hWfA.2.2.2.2.1, hWfA.2.2.2.2.2⟩
      · rw [hbO64, hbL64]; exact ⟨hWfB.1, hWfB.2.1, Nat.zero_le _, fun _ => rfl,
          hWfB.2.2.2.2.1, hWfB.2.2.2.2.2⟩
      · simp only [haO64, haL64, hbO64, hbL64]
        change wp _ _ _ _ _
        sym =>
          fsteps_nogrp
          · ftactic =>
            have haNeg1 := vkAlg_bv64_eq1_nat haN (by assumption)
            have hbNeg1 : b.neg = 1 := hNegEq.symm.trans haNeg1
            have hSgn : vkAlgIntSign (vkAlgNumVal limbs a - vkAlgNumVal limbs b) =
                -vkAlgIntSign ((vkAlgLimbsVal (vkAlgNumSlice limbs a) : Int) -
                  (vkAlgLimbsVal (vkAlgNumSlice limbs b) : Int)) := by
              unfold vkAlgNumVal vkAlgIntSign; dsimp only; simp only [haNeg1, hbNeg1, ↓reduceIte]
              split <;> (try split) <;> (try split) <;> omega
            have hNegBv : (0 : BitVec 64) -
                BitVec.ofInt 64 (vkAlgIntSign ((vkAlgLimbsVal (vkAlgNumSlice limbs a) : Int) -
                  (vkAlgLimbsVal (vkAlgNumSlice limbs b) : Int))) =
                BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal limbs a - vkAlgNumVal limbs b)) := by
              rw [hSgn]; unfold vkAlgIntSign; split <;> (try split) <;> decide
            change Q ((0 : BitVec 64) - BitVec.ofInt 64 (vkAlgIntSign
              ((vkAlgLimbsVal (vkAlgNumSlice limbs a) : Int) -
                (vkAlgLimbsVal (vkAlgNumSlice limbs b) : Int))), ()) ml
            rw [hNegBv]; exact hQ
          · ftactic =>
            have haNeg0 := vkAlg_bv64_ne1_zero_of_le1 hWfA.2.2.1 (by assumption)
            have hbNeg0 : b.neg = 0 := hNegEq.symm.trans haNeg0
            have hSgn : vkAlgIntSign (vkAlgNumVal limbs a - vkAlgNumVal limbs b) =
                vkAlgIntSign ((vkAlgLimbsVal (vkAlgNumSlice limbs a) : Int) -
                  (vkAlgLimbsVal (vkAlgNumSlice limbs b) : Int)) := by
              unfold vkAlgNumVal
              simp only [haNeg0, hbNeg0, show (0 = 1) = False by decide, ↓reduceIte]
            change Q (BitVec.ofInt 64 (vkAlgIntSign
              ((vkAlgLimbsVal (vkAlgNumSlice limbs a) : Int) -
                (vkAlgLimbsVal (vkAlgNumSlice limbs b) : Int))), ()) ml
            rw [← hSgn]; exact hQ
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hva := (vkAlgNumVal_eq_zero_iff hWfA).mpr (vkAlg_bv64_eq0_nat haL (by assumption))
        have hvb := (vkAlgNumVal_eq_zero_iff hWfB).mpr (vkAlg_bv64_eq0_nat hbL (by assumption))
        rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide,
          ← vkAlg_intSign_eq (hva.trans hvb.symm)]
        exact hQ
      · ftactic => exact ⟨rfl, fun ⟨_, hb0⟩ =>
          (by assumption : BitVec.ofNat 64 b.len ≠ 0#64) (by rw [hb0])⟩
      · ftactic => exact ⟨rfl, fun ⟨ha0, _⟩ =>
          (by assumption : BitVec.ofNat 64 a.len ≠ 0#64) (by rw [ha0])⟩

/-- 5. `brep_vkalg_bi_gcd_u64` exact 64-bit Euclidean GCD WP. -/
public theorem brep_vkalg_bi_gcd_u64_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgBiGcdU64Spec xs m Q X →
      Func.wp Γ brep_vkalg_bi_gcd_u64.body xs m Q X := by
  dsimp [brep_vkalg_bi_gcd_u64]
  rintro ⟨aBv, bBv, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_vkalg_bi_gcd_u64_body
  floop_inv
    (inv := fun (a, b, ()) ml =>
      ml = m ∧ Nat.gcd a.toNat b.toNat = Nat.gcd aBv.toNat bBv.toNat)
    (μ := fun (_, b, ()) => b.toNat)
  · fjump; exact ⟨rfl, rfl⟩
  · rename_i ih hEqG
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hbNe : b ≠ 0#64 := by assumption
        have hbPos : 0 < b.toNat := Nat.pos_of_ne_zero fun h0 => hbNe (BitVec.eq_of_toNat_eq h0)
        have hModLt : (a % b).toNat < b.toNat := by
          rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hbPos
        exact hModLt
      · ftactic =>
        have hbNe : b ≠ 0#64 := by assumption
        have hbPos : 0 < b.toNat := Nat.pos_of_ne_zero fun h0 => hbNe (BitVec.eq_of_toNat_eq h0)
        refine ⟨rfl, ?_⟩
        rw [BitVec.toNat_umod, Nat.gcd_comm b.toNat (a.toNat % b.toNat),
          ← Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm, hEqG]
      · ftactic =>
        have hb0 : b = 0#64 := by assumption
        have hb0Nat : b.toNat = 0 := by rw [hb0]; rfl
        rw [hb0Nat, Nat.gcd_zero_right] at hEqG
        have hEqA : a = BitVec.ofNat 64 (Nat.gcd aBv.toNat bBv.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [← hEqG, vkAlg_bv64_ofNat_toNat a.isLt]
        rw [hEqA]; exact hQ

#assert_std3 vkAlg_wp_load64
#assert_std3 vkAlg_wp_store64
#assert_std3 vkAlg_wp_store64_imm
#assert_std3 vkAlg_wp_load64_add
#assert_std3 vkAlg_wp_store64_add
#assert_std3 vkAlg_wp_store64_imm_add
#assert_std3 vkAlg_sep_eq_to_pred
#assert_std3 vkAlg_bv64_mul8
#assert_std3 vkAlg_bv64_mul32
#assert_std3 vkAlg_bv64_mul64
#assert_std3 vkAlg_bv64_idx32_0
#assert_std3 vkAlg_bv64_idx32_k
#assert_std3 vkAlg_bv64_idx64_k
#assert_std3 vkAlg_bv64_ofNat_toNat
#assert_std3 vkAlg_bv64_sub1_toNat
#assert_std3 vkAlg_bv64_neg1_eq
#assert_std3 vkAlg_bv64_eq0_nat
#assert_std3 vkAlg_bv64_eq1_nat
#assert_std3 vkAlg_bv64_ne0_pos
#assert_std3 vkAlg_bv64_ne1_zero_of_le1
#assert_std3 vkAlg_bv64_add_ofNat
#assert_std3 vkAlg_array64_four_eq
#assert_std3 vkAlg_array64_eight_eq
#assert_std3 vkAlgWordSlots_zero
#assert_std3 vkAlgWordSlots_split
#assert_std3 vkAlgWordSlots_join
#assert_std3 vkAlgWordSlots_split_sep
#assert_std3 vkAlgWordSlots_join_sep
#assert_std3 vkAlgWordSlots_carve
#assert_std3 vkAlgWordSlots_uncarve
#assert_std3 vkAlgRatSlot_split
#assert_std3 vkAlgRatSlot_join
#assert_std3 vkAlgU64ArrayAt_load
#assert_std3 vkAlgU64ArrayAt_to_ro
#assert_std3 vkAlgU64ArrayAt_store
#assert_std3 vkAlgNumSlot_store
#assert_std3 vkAlgNumAt_to_slot
#assert_std3 vkAlgNumAt_to_slot_sep
#assert_std3 vkAlgNumAt_to_ro
#assert_std3 vkAlgNumRoAt_lift
#assert_std3 vkAlgRatAt_to_slot
#assert_std3 vkAlgRatAt_to_slot_sep
#assert_std3 vkAlgRatAt_to_ro
#assert_std3 vkAlgRatRoAt_lift
#assert_std3 vkAlgNumWords_length
#assert_std3 vkAlgNumWords_flatMap_length
#assert_std3 vkAlgNumArrayAt_nil
#assert_std3 vkAlgNumArrayAt_snoc
#assert_std3 vkAlgNumArrayAt_to_wordSlots
#assert_std3 vkAlgNumArrayAt_to_wordSlots_sep
#assert_std3 vkAlgNumArrayAt_split_elem
#assert_std3 vkAlgNumArrayAt_join_elem
#assert_std3 vkAlgNumArrayAt_to_ro
#assert_std3 vkAlgArenaLimbsAt_open
#assert_std3 vkAlgArenaLimbsAt_close
#assert_std3 vkAlgArenaLimbsAt_store_len
#assert_std3 vkAlgArenaPrefixAt_split
#assert_std3 vkAlgArenaPrefixAt_join
#assert_std3 vkAlgArenaAt_open
#assert_std3 vkAlgArenaAt_close
#assert_std3 vkAlgArenaExtends_refl
#assert_std3 vkAlgArenaExtends_trans
#assert_std3 vkAlgNumInArena_extends
#assert_std3 vkAlgRatInArena_extends
#assert_std3 vkAlgListNumInArena_extends
#assert_std3 vkAlgPoly1BufAt_to_slot
#assert_std3 vkAlgPoly1BufAt_to_ro
#assert_std3 vkAlgPoly1RoAt_lift
#assert_std3 vkAlgPoly2BufAt_to_slot
#assert_std3 vkAlgPoly2RoAt_lift
#assert_std3 vkAlgScratchHdrRoAt_lift
#assert_std3 vkAlgBallRoAt_lift
#assert_std3 vkAlgRealRoAt_lift
#assert_std3 vkAlgCurveSegRoAt_lift
#assert_std3 vkAlgLinHalfRoAt_lift
#assert_std3 vkAlgRatRangeRoAt_lift
#assert_std3 vkAlgU64RoArrayAt_lift
#assert_std3 vkAlg_intSign_lt
#assert_std3 vkAlg_intSign_gt
#assert_std3 vkAlg_intSign_eq
#assert_std3 vkAlg_slice_all_lt_base
#assert_std3 vkAlgLimbsVal_lt_of_len_lt
#assert_std3 brep_vkalg_copy_num_wp
#assert_std3 brep_vkalg_copy_rat_wp
#assert_std3 brep_vkalg_bi_cmp_mag_wp
#assert_std3 brep_vkalg_bi_cmp_wp
#assert_std3 brep_vkalg_bi_gcd_u64_wp

end LeanQbe.T.Examples.BRep.Proofs
