/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# `Environment` Lookup, Destruction, & Erasure WP Proofs (`Env/ProofsEnv.lean`)

Zero-`sorry`, `0`-`Accel/`-import, `Γ`-parametric, `XPost := False`, `<= std3` FrameCalc WP
certificates covering `10` of the `14` remaining `Env/Environment.lean` functions (with the
remaining `4` mutation/rehash functions in `Env/ProofsEnvMut.lean`):
- Lookup family (`8` fns): `lk_env_find` (local linear-probe + `upstream_env` fallback),
  `lk_env_contains`, `lk_env_find_kind`, `lk_env_find_defn`, `lk_env_find_delta`,
  `lk_env_find_ctor`, `lk_env_find_induct`, `lk_env_find_rec`.
- Lifecycle & erase (`2` fns): `lk_env_destroy`, `lk_env_erase`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
open scoped LeanQbe.T.FC

/-! ## 1. Slot Array Layout, BitVec/Pow2 Arithmetic, & Pure Table Operations -/

public section

theorem bv_add_assoc_eq' (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

theorem bv64_mul32_eq (i : BitVec 64) (hi : i.toNat * 32 < 2 ^ 64) :
    i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

theorem bv64_shl5_eq (n : BitVec 64) (hn : n.toNat * 32 < 2 ^ 64) :
    (n <<< (5 : BitVec 64)).toNat = n.toNat * 32 := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (5 : BitVec 64).toNat = 5 from rfl,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 5 = 32 from rfl, Nat.mod_eq_of_lt hn]

theorem bv64_ofNat_add_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem cell64_to_region {p v : BitVec 64} {m : Mem 64} (h : cell64 p v m) :
    region p 8 m :=
  ⟨Int.toBytes 8 v.toInt, Int.toBytes_length _ _, h.symm⟩

theorem region_split_at' {p : BitVec 64} {a b : Nat} (hle : a ≤ b) (hfit : b ≤ 2 ^ 64) :
    region p b = (region p a ⋆ region (p + BitVec.ofNat 64 a) (b - a)) :=
  (region_merge_eq (by omega : a + (b - a) = b) hfit).symm

theorem region32_to_cells64 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 32 ⋆ F) m) :
    ∃ v0 v1 v2 v3 : BitVec 64,
      (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
       cell64 (p + 24#64) v3 ⋆ F) m := by
  have hsp : region p 32 = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) 8) := by
    rw [region_split_at' (a := 8) (by decide) (by decide),
      region_split_at' (p := p + 8#64) (a := 8) (by decide) (by decide),
      bv_add_assoc_eq' p 8#64 8#64 16#64 (by decide),
      region_split_at' (p := p + 16#64) (a := 8) (by decide) (by decide),
      bv_add_assoc_eq' p 16#64 8#64 24#64 (by decide)]
    ac_rfl
  rw [hsp] at h
  obtain ⟨v0, h0⟩ := sep_ex_l.mp (sep_mono (P := region p 8)
    (fun _ hx => region_to_cell_bits (b := 8) hx)
    (show (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) 8 ⋆ F)) m by framecalc using h))
  obtain ⟨v1, h1⟩ := sep_ex_l.mp (sep_mono (P := region (p + 8#64) 8)
    (fun _ hx => region_to_cell_bits (b := 8) hx)
    (show (region (p + 8#64) 8 ⋆ (cell64 p v0 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) 8 ⋆ F)) m by framecalc using h0))
  obtain ⟨v2, h2⟩ := sep_ex_l.mp (sep_mono (P := region (p + 16#64) 8)
    (fun _ hx => region_to_cell_bits (b := 8) hx)
    (show (region (p + 16#64) 8 ⋆ (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆
      region (p + 24#64) 8 ⋆ F)) m by framecalc using h1))
  obtain ⟨v3, h3⟩ := sep_ex_l.mp (sep_mono (P := region (p + 24#64) 8)
    (fun _ hx => region_to_cell_bits (b := 8) hx)
    (show (region (p + 24#64) 8 ⋆ (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆
      cell64 (p + 16#64) v2 ⋆ F)) m by framecalc using h2))
  exact ⟨v0, v1, v2, v3, by framecalc using h3⟩

theorem nat_pow2_of_and_sub_one_eq_zero :
    ∀ n : Nat, 0 < n → (n &&& (n - 1)) = 0 → ∃ k, n = 2 ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos hand
    by_cases h1 : n = 1
    · exact ⟨0, by omega⟩
    · by_cases hev : n % 2 = 0
      · have hm_pos : 0 < n / 2 := by omega
        have hm_and : ((n / 2) &&& (n / 2 - 1)) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          have hbit := congrArg (fun x => x.testBit (k + 1)) hand
          simp only [Nat.testBit_and, Nat.zero_testBit] at hbit ⊢
          have hdiv1 : n.testBit (k + 1) = (n / 2).testBit k := Nat.testBit_succ n k
          have hdiv2 : (n - 1).testBit (k + 1) = (n / 2 - 1).testBit k := by
            rw [Nat.testBit_succ, show (n - 1) / 2 = n / 2 - 1 by omega]
          rw [← hdiv1, ← hdiv2]; exact hbit
        obtain ⟨k, hk⟩ := ih (n / 2) (by omega) hm_pos hm_and
        exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩
      · have hne : (n &&& (n - 1)) = n - 1 := by
          apply Nat.eq_of_testBit_eq; intro k
          cases k with
          | zero =>
            rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]
            have h0 : (n - 1) % 2 = 0 := by omega
            simp [h0]
          | succ j =>
            rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
            have hdiv : n / 2 = (n - 1) / 2 := by omega
            rw [hdiv, Bool.and_self]
        rw [hne] at hand; omega

theorem bv64_and_mask_eq_mod {x n : BitVec 64} (hn0 : n ≠ 0#64)
    (hpow : (n &&& (n - 1#64)) = 0#64) :
    (x &&& (n - 1#64)).toNat = x.toNat % n.toNat := by
  have hpos : 0 < n.toNat := by
    cases h : n.toNat with
    | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn0
    | succ _ => exact Nat.succ_pos _
  have hsub : (n - 1#64).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  have handN : (n.toNat &&& (n.toNat - 1)) = 0 := by
    have ht := congrArg BitVec.toNat hpow
    rwa [BitVec.toNat_and, hsub, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
  obtain ⟨k, hk⟩ := nat_pow2_of_and_sub_one_eq_zero n.toNat hpos handN
  rw [BitVec.toNat_and, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]

theorem bv64_and_mask_lt {x n : BitVec 64} (hn0 : n ≠ 0#64)
    (hpow : (n &&& (n - 1#64)) = 0#64) :
    (x &&& (n - 1#64)).toNat < n.toNat := by
  rw [bv64_and_mask_eq_mod hn0 hpow]
  have hpos : 0 < n.toNat := by
    cases h : n.toNat with
    | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn0
    | succ _ => exact Nat.succ_pos _
  exact Nat.mod_lt _ hpos

theorem bv64_next_mod_eq {idx n : BitVec 64} (hn0 : n ≠ 0#64)
    (hpow : (n &&& (n - 1#64)) = 0#64) (hlt : idx.toNat < n.toNat) (_hnlt : n.toNat < 2 ^ 64) :
    ((idx + 1#64) &&& (n - 1#64)).toNat = (idx.toNat + 1) % n.toNat := by
  have h1 : (idx + 1#64).toNat = idx.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [bv64_and_mask_eq_mod hn0 hpow, h1]

/-- Abstract model of a single `32`-byte `LkEnvEntry` slot. -/
structure LkEnvSlot where
  name  : BitVec 64
  hash  : BitVec 64
  cinfo : BitVec 64
  state : BitVec 64
  deriving DecidableEq, Repr, Inhabited

@[expose] def LkEnvSlot.empty : LkEnvSlot := ⟨0#64, 0#64, 0#64, 0#64⟩
@[expose] def LkEnvSlot.tomb : LkEnvSlot := ⟨0#64, 0#64, 0#64, 2#64⟩

/-- Spatial representation of one `LkEnvEntry` (`32` B). -/
@[expose] def LkEnvSlot.atPtr (p : BitVec 64) (s : LkEnvSlot) : Mem 64 → Prop :=
  cell64 p s.name ⋆ cell64 (p + 8#64) s.hash ⋆ cell64 (p + 16#64) s.cinfo ⋆
    cell64 (p + 24#64) s.state

/-- Contiguous array of `LkEnvEntry` slots starting at `base`. -/
@[expose] def lkEnvSlots (base : BitVec 64) : List LkEnvSlot → Mem 64 → Prop
  | [] => emp
  | s :: ss => s.atPtr base ⋆ lkEnvSlots (base + 32#64) ss

/-- Full `64`-byte `LkEnv` struct layout. -/
@[expose] def lkEnvFullMem (p es cap len tombs : BitVec 64) (qi tl : BitVec 32)
    (ver upEnv upGen : BitVec 64) : Mem 64 → Prop :=
  lkEnvStructMem p es cap len tombs qi tl ⋆
  cell64 (p + 40#64) ver ⋆ cell64 (p + 48#64) upEnv ⋆ cell64 (p + 56#64) upGen

theorem lkEnvSlot_to_region {p : BitVec 64} {s : LkEnvSlot} {m : Mem 64}
    (h : s.atPtr p m) : region p 32 m := by
  unfold LkEnvSlot.atPtr at h
  have a0 := sep_mono (P := cell64 p s.name) (P' := region p 8) (fun _ hx => cell64_to_region hx)
    (show (cell64 p s.name ⋆ (cell64 (p + 8#64) s.hash ⋆ cell64 (p + 16#64) s.cinfo ⋆
      cell64 (p + 24#64) s.state)) m by framecalc using h)
  have a1 := sep_mono (P := cell64 (p + 8#64) s.hash) (P' := region (p + 8#64) 8)
    (fun _ hx => cell64_to_region hx)
    (show (cell64 (p + 8#64) s.hash ⋆ (region p 8 ⋆ cell64 (p + 16#64) s.cinfo ⋆
      cell64 (p + 24#64) s.state)) m by framecalc using a0)
  have a2 := sep_mono (P := cell64 (p + 16#64) s.cinfo) (P' := region (p + 16#64) 8)
    (fun _ hx => cell64_to_region hx)
    (show (cell64 (p + 16#64) s.cinfo ⋆ (region p 8 ⋆ region (p + 8#64) 8 ⋆
      cell64 (p + 24#64) s.state)) m by framecalc using a1)
  have a3 := sep_mono (P := cell64 (p + 24#64) s.state) (P' := region (p + 24#64) 8)
    (fun _ hx => cell64_to_region hx)
    (show (cell64 (p + 24#64) s.state ⋆ (region p 8 ⋆ region (p + 8#64) 8 ⋆
      region (p + 16#64) 8)) m by framecalc using a2)
  have hsp : region p 32 = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) 8) := by
    rw [region_split_at' (a := 8) (by decide) (by decide),
      region_split_at' (p := p + 8#64) (a := 8) (by decide) (by decide),
      bv_add_assoc_eq' p 8#64 8#64 16#64 (by decide),
      region_split_at' (p := p + 16#64) (a := 8) (by decide) (by decide),
      bv_add_assoc_eq' p 16#64 8#64 24#64 (by decide)]
    ac_rfl
  rw [hsp]; framecalc using a3

theorem lkEnvSlots_append (base : BitVec 64) (xs ys : List LkEnvSlot) :
    lkEnvSlots base (xs ++ ys) =
      (lkEnvSlots base xs ⋆ lkEnvSlots (base + BitVec.ofNat 64 (xs.length * 32)) ys) := by
  induction xs generalizing base with
  | nil => simp [lkEnvSlots, emp_sep]
  | cons x xs' ih =>
    simp only [List.cons_append, lkEnvSlots, List.length_cons]
    rw [ih (base + 32#64), BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      bv64_ofNat_add_eq, show 32 + xs'.length * 32 = (xs'.length + 1) * 32 by omega]
    ac_rfl

theorem lkEnvSlots_split (base : BitVec 64) (xs : List LkEnvSlot) (i : Nat) (hi : i < xs.length) :
    lkEnvSlots base xs =
      (xs[i].atPtr (base + BitVec.ofNat 64 (i * 32)) ⋆
       lkEnvSlots base (xs.take i) ⋆
       lkEnvSlots (base + BitVec.ofNat 64 ((i + 1) * 32)) (xs.drop (i + 1))) := by
  have heq : xs = xs.take i ++ (xs[i] :: xs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i xs).symm
    have h2 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1
  conv => lhs; rw [heq]
  rw [lkEnvSlots_append, List.length_take_of_le (by omega)]
  simp only [lkEnvSlots]
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
    bv64_ofNat_add_eq, show i * 32 + 32 = (i + 1) * 32 by omega]
  ac_rfl

theorem lkEnvSlots_set (base : BitVec 64) (xs : List LkEnvSlot) (i : Nat) (hi : i < xs.length)
    (s' : LkEnvSlot) :
    lkEnvSlots base (xs.set i s') =
      (s'.atPtr (base + BitVec.ofNat 64 (i * 32)) ⋆
       lkEnvSlots base (xs.take i) ⋆
       lkEnvSlots (base + BitVec.ofNat 64 ((i + 1) * 32)) (xs.drop (i + 1))) := by
  have hlen : (xs.set i s').length = xs.length := List.length_set
  rw [lkEnvSlots_split base (xs.set i s') i (by omega), List.getElem_set_self]
  have ht : (xs.set i s').take i = xs.take i := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_take, List.getElem_set_ne (by simp at hj1; omega : i ≠ j)]
  have hd : (xs.set i s').drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ i + 1 + j)]
  rw [ht, hd]

theorem lkEnvSlots_to_region (base : BitVec 64) (xs : List LkEnvSlot)
    (hfit : xs.length * 32 ≤ 2 ^ 64) {m : Mem 64} (h : lkEnvSlots base xs m) :
    region base (xs.length * 32) m := by
  induction xs generalizing base m with
  | nil => simpa [lkEnvSlots, region_zero] using h
  | cons x xs' ih =>
    simp only [lkEnvSlots, List.length_cons] at h hfit ⊢
    rw [region_split_at' (a := 32) (by omega) hfit,
      show (xs'.length + 1) * 32 - 32 = xs'.length * 32 by omega]
    exact sep_mono2 (fun _ hx => lkEnvSlot_to_region hx)
      (fun _ hxs => ih (base + 32#64) (by omega) hxs) m h

/-- Sharing-safe read-only name realization for all `USED` slots in a local `LkEnv` table. -/
@[expose] def LkEnvSlotsMeta (m : Mem 64) (slots : List LkEnvSlot)
    (kns : Nat → Option LkName) : Prop :=
  ∀ i (hi : i < slots.length),
    (slots[i].state &&& 3#64) = 1#64 →
      ∃ nm : LkName, kns i = some nm ∧ slots[i].name ≠ 0#64 ∧ UpNameAt m slots[i].name nm

/-- Pure linear-probe lookup matching `lk_env_find`, `lk_env_erase`, and `lk_env_insert_core`. -/
@[expose] def lkEnvFindSlot (slots : List LkEnvSlot) (kns : Nat → Option LkName)
    (h : BitVec 64) (qnm : LkName) (mask idx : BitVec 64) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    match slots[idx.toNat]? with
    | none => none
    | some s =>
      if (s.state &&& 3#64) = 0#64 then none
      else if (s.state &&& 3#64) = 1#64 ∧ s.hash = h ∧ kns idx.toNat = some qnm then some idx.toNat
      else lkEnvFindSlot slots kns h qnm mask ((idx + 1#64) &&& mask) fuel

theorem lkNameHashSpec_of_upName {m : Mem 64} {p : BitVec 64} {nm : LkName}
    (h : UpNameAt m p nm) {Q : Post [i64]} {X : XPost} (hQ : Q (nm.hash, ()) m) :
    lkNameHashSpec (p, ()) m Q X := by
  dsimp only [lkNameHashSpec]
  cases nm with
  | anonymous => rw [h]; rw [ite_eq_left (by decide)]; exact hQ
  | str _ _ =>
    rcases h with ⟨_, hns, _, _, _, _, _, ⟨Fh, hch⟩, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]; exact ⟨_, Fh, hch, hQ⟩
  | num _ _ =>
    rcases h with ⟨_, hns, _, _, _, _, _, ⟨Fh, hch⟩, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]; exact ⟨_, Fh, hch, hQ⟩

theorem lkCinfoKindSpec_mono {xs : Tup Val [i64]} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkCinfoKindSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCinfoKindSpec xs m Q2 X2 := by
  rcases xs with ⟨o, ⟨⟩⟩
  dsimp only [lkCinfoKindSpec, lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, himp _ _ hq⟩

theorem lkDecCoreSpec_mono_env {rt o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkDecCoreSpec (rt, o, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') : lkDecCoreSpec (rt, o, ()) m Q2 X2 := by
  rcases h with (h1 | h2) | h3
  · left; left
    rcases h1 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hp, hq⟩ | ⟨hcond, hq⟩ | ⟨eo, Hh', ms, he, hlast, hdrop, hcap, hq⟩
    · exact Or.inl ⟨po, hp, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hd hm' => himp _ _ (hq m' hd hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, Hh', ms, he, hlast, hdrop, hcap,
        fun m' hd hm' => himp _ _ (hq m' hd hm')⟩)
  · left; right
    rcases h2 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hp, hq⟩ | ⟨hcond, hq⟩ | ⟨eo, st, Ph, he, hlast, hdrop, hq⟩
    · exact Or.inl ⟨po, hp, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hm' => himp _ _ (hq m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, Ph, he, hlast, hdrop,
        fun H' m' hp' hm' => himp _ _ (hq H' m' hp' hm')⟩)
  · right
    dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hb : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hb] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hb] at h3 ⊢
      rcases h3 with ⟨hdr, R, hnl, hm, hq⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hq m' hm')⟩

/-! ## 2. Lookup Family (`lk_env_find`, `contains`, `find_kind`, `find_{defn..rec}`) -/

@[expose] def lkEnvFindRawSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, name, ()) m Q _ =>
    if env = 0#64 ∨ name = 0#64 then Q (0#64, ()) m
    else
      ∃ (es cap upEnv : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ cell64 (env + 48#64) upEnv ⋆ R1) m ∧
        if cap ≠ 0#64 ∧ es ≠ 0#64 then
          ∃ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (qnm : LkName)
            (Rs : Mem 64 → Prop),
            (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
            slots.length = cap.toNat ∧
            (lkEnvSlots es slots ⋆ Rs) m ∧
            UpNameAt m name qnm ∧ LkEnvSlotsMeta m slots kns ∧
            match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
                (qnm.hash &&& (cap - 1#64)) cap.toNat with
            | some j => Q ((slots[j]!).cinfo, ()) m
            | none =>
              if upEnv = 0#64 then Q (0#64, ()) m
              else lkUpEnvFindSpec (0#64, upEnv, name, ()) m Q (fun _ _ _ _ => False)
        else
          if upEnv = 0#64 then Q (0#64, ()) m
          else lkUpEnvFindSpec (0#64, upEnv, name, ()) m Q (fun _ _ _ _ => False)

theorem lk_env_find_raw_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hUp : Γ.Has "lk_up_env_find" lkUpEnvFindSpec) :
    ∀ xs m Q X, lkEnvFindRawSpec xs m Q X → Func.wp Γ lk_env_find_raw.body xs m Q X := by
  dsimp [lk_env_find_raw]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_find_raw_body; dsimp only [lkEnvFindRawSpec] at hspec
  by_cases hbad : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases he0 : env = 0#64
      · subst he0; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨he0, hn0⟩ := not_or.mp hbad
    rcases hspec with ⟨es, cap, upEnv, R1, hm1, hbr⟩
    by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hloc] at hbr
      rcases hbr with ⟨slots, kns, qnm, Rs, hpow, hclt, hslen, hms, hQnm, hMeta, hRes⟩
      have hcap0 := hloc.1; have hes0 := hloc.2
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
          refine lkNameHashSpec_of_upName hQnm ?_
          let mask := cap - 1#64
          let h0 := qnm.hash
          have hFall :
              (if upEnv = 0#64 then Q (0#64, ()) m
               else lkUpEnvFindSpec (0#64, upEnv, name, ()) m Q (fun _ _ _ _ => False)) →
              _J () m := by
            intro hF; apply hJ
            by_cases hu0 : upEnv = 0#64
            · rw [ite_eq_left hu0] at hF; subst hu0; sym => fsteps
            · rw [ite_eq_right hu0] at hF
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hUp; exact hF
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jbr, ⟨⟩⟩ ⟨hJbr, _⟩; dsimp only [Blocks.get] at hJbr
            have hBreak : ∀ a b,
                (if upEnv = 0#64 then Q (0#64, ()) m
                 else lkUpEnvFindSpec (0#64, upEnv, name, ()) m Q (fun _ _ _ _ => False)) →
                _Jbr (a, b, ()) m :=
              fun a b hF => hJbr (a, b, ()) m (hFall hF)
            refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
              (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
              (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
                lkEnvFindSlot slots kns h0 qnm mask s.1 (cap.toNat - s.2.toNat) =
                  lkEnvFindSlot slots kns h0 qnm mask (h0 &&& mask) cap.toNat)
              (fun _ => Eq m) emp
              (fun _L hL => by
                dsimp only [wp, vals, Arg.val]
                exact hL (h0 &&& mask, 0#64) m
                  ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
              fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle, hpr⟩ hm1 ih => ?_
            rw [sep_emp] at hm1; subst hm1
            dsimp only [Blocks.get] at hilt hsle hpr ⊢
            by_cases hslt : step.toNat < cap.toNat
            · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
              have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
              have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hm32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) :=
                bv64_mul32_eq idx (by omega)
              have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
              have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
                  (lkEnvSlots es (slots.take idx.toNat) ⋆
                   lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                     (slots.drop (idx.toNat + 1)) ⋆ Rs)) m := by
                rw [hm32]; rw [hsp] at hms; framecalc using hms
              unfold LkEnvSlot.atPtr at hmSlot
              have hst0' : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 0#64 ∨
                  ((slots[idx.toNat]'(by omega)).state &&& 3#64) ≠ 0#64 := Classical.em _
              rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
              rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
              rcases hst0' with hst0 | hst0
              · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes
                have hgo := hBreak idx step hRes; clear ih hBreak hFall hJ hJbr; sym => fsteps
              · rw [ite_eq_right hst0] at hpr
                by_cases hst1 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64 ∧
                    (slots[idx.toNat]'(by omega)).hash = h0
                · rcases hst1 with ⟨hs1eq, hheq⟩
                  obtain ⟨knm, hknSome, _, hKnAt⟩ := hMeta idx.toNat (by omega) hs1eq
                  by_cases hptrEq : (slots[idx.toNat]'(by omega)).name = name
                  · have hnmEq : knm = qnm := upNameAt_det (hptrEq ▸ hKnAt) hQnm
                    subst hnmEq
                    rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                    simp only [List.getElem!_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                      Option.getD_some] at hRes
                    clear ih hBreak hFall hJ hJbr; sym => fsteps
                  · clear hBreak hFall hJ hJbr
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
                      refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
                      by_cases hnmEq : knm = qnm
                      · subst hnmEq; simp only [↓reduceIte]
                        rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                        simp only [List.getElem!_eq_getElem?_getD,
                          List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                          Option.getD_some] at hRes
                        clear ih; sym => fsteps
                      · rw [ite_eq_right hnmEq]
                        have hneS : ¬ (((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64 ∧
                            (slots[idx.toNat]'(by omega)).hash = h0 ∧
                            kns idx.toNat = some qnm) := by
                          rintro ⟨_, _, hs⟩; rw [hknSome] at hs
                          exact hnmEq (Option.some.inj hs)
                        rw [ite_eq_right hneS] at hpr
                        have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
                          (by dsimp only; rw [hs1]; omega)
                          ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                           by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                        clear ih; sym => fsteps
                · have hneS : ¬ (((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64 ∧
                      (slots[idx.toNat]'(by omega)).hash = h0 ∧
                      kns idx.toNat = some qnm) :=
                    fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
                  rw [ite_eq_right hneS] at hpr
                  have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
                    (by dsimp only; rw [hs1]; omega)
                    ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                     by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                  clear ih hBreak hFall hJ hJbr
                  by_cases hs1eq : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64
                  · have hhn : (slots[idx.toNat]'(by omega)).hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩
                    sym => fsteps
                  · sym => fsteps
            · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
              have hz : cap.toNat - step.toNat = 0 := by omega
              rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
              rw [← hpr] at hRes; dsimp only at hRes
              have hgo := hBreak idx step hRes; clear ih hBreak hFall hJ hJbr; sym => fsteps
    · rw [ite_eq_right hloc] at hbr
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
        have hgo : _J () m := by
          apply hJ
          by_cases hu0 : upEnv = 0#64
          · rw [ite_eq_left hu0] at hbr; subst hu0; sym => fsteps
          · rw [ite_eq_right hu0] at hbr
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hUp; exact hbr
        clear hJ
        by_cases hc0 : cap = 0#64
        · subst hc0; sym => fsteps
        · have hes0 : es = 0#64 := Classical.byContradiction fun hne => hloc ⟨hc0, hne⟩
          subst hes0; sym => fsteps

theorem lkEnvFindRawSpec_mono {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkEnvFindRawSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkEnvFindRawSpec xs m Q2 X2 := by
  rcases xs with ⟨pool, env, name, ⟨⟩⟩
  dsimp only [lkEnvFindRawSpec] at h ⊢
  by_cases hbad : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨es, cap, upEnv, R1, hm1, hbr⟩
    refine ⟨es, cap, upEnv, R1, hm1, ?_⟩
    by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hloc] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, hpow, hclt, hslen, hms, hQnm, hMeta, hRes⟩
      refine ⟨slots, kns, qnm, Rs, hpow, hclt, hslen, hms, hQnm, hMeta, ?_⟩
      cases hpr : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat with
      | some j => rw [hpr] at hRes; exact himp _ _ hRes
      | none =>
        rw [hpr] at hRes
        by_cases hu0 : upEnv = 0#64
        · rw [ite_eq_left hu0] at hRes ⊢; exact himp _ _ hRes
        · rw [ite_eq_right hu0] at hRes ⊢
          dsimp only [lkUpEnvFindSpec] at hRes ⊢
          by_cases hub : upEnv = 0#64 ∨ isTaggedScalar upEnv = true ∨ name = 0#64
          · rw [ite_eq_left hub] at hRes ⊢; exact himp _ _ hRes
          · rw [ite_eq_right hub] at hRes ⊢
            rcases hRes with ⟨uenv, nm, hUe, hNm, hdl, hMode, hq⟩
            exact ⟨uenv, nm, hUe, hNm, hdl, hMode, himp _ _ hq⟩
    · rw [ite_eq_right hloc] at hbr ⊢
      by_cases hu0 : upEnv = 0#64
      · rw [ite_eq_left hu0] at hbr ⊢; exact himp _ _ hbr
      · rw [ite_eq_right hu0] at hbr ⊢
        dsimp only [lkUpEnvFindSpec] at hbr ⊢
        by_cases hub : upEnv = 0#64 ∨ isTaggedScalar upEnv = true ∨ name = 0#64
        · rw [ite_eq_left hub] at hbr ⊢; exact himp _ _ hbr
        · rw [ite_eq_right hub] at hbr ⊢
          rcases hbr with ⟨uenv, nm, hUe, hNm, hdl, hMode, hq⟩
          exact ⟨uenv, nm, hUe, hNm, hdl, hMode, himp _ _ hq⟩

@[expose] def lkEnvFindSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, env, name, ()) m Q _ =>
    lkEnvFindRawSpec (pool, env, name, ()) m
      (fun (r, ()) m' => Q (if r = 2#64 then 0#64 else r, ()) m')
      (fun _ _ _ _ => False)

theorem lk_env_find_wp (Γ : Env) (hRaw : Γ.Has "lk_env_find_raw" lkEnvFindRawSpec) :
    ∀ xs m Q X, lkEnvFindSpec xs m Q X → Func.wp Γ lk_env_find.body xs m Q X := by
  dsimp [lk_env_find]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_find_body; dsimp only [lkEnvFindSpec] at hspec
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hRaw; dsimp only [vals, Arg.val]
    refine lkEnvFindRawSpec_mono hspec fun ⟨r, ⟨⟩⟩ m' hQ => ?_
    by_cases h2 : r = 2#64
    · subst h2; simp only [↓reduceIte] at hQ; sym => fsteps
    · rw [ite_eq_right h2] at hQ; sym => fsteps

private theorem lkEnvFindSpec_mono {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkEnvFindSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkEnvFindSpec xs m Q2 X2 :=
  lkEnvFindRawSpec_mono (X1 := fun _ _ _ _ => False) (X2 := fun _ _ _ _ => False) h
    fun _ _ hq => himp _ _ hq

@[expose] def lkEnvContainsSpec : Spec [i64, i64, i64] [i32] :=
  fun (pool, env, name, ()) m Q _ =>
    lkEnvFindRawSpec (pool, env, name, ()) m
      (fun (ci, ()) m' => Q (if ci ≠ 0#64 then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

theorem lk_env_contains_wp (Γ : Env) (hRaw : Γ.Has "lk_env_find_raw" lkEnvFindRawSpec) :
    ∀ xs m Q X, lkEnvContainsSpec xs m Q X → Func.wp Γ lk_env_contains.body xs m Q X := by
  dsimp [lk_env_contains]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_contains_body; dsimp only [lkEnvContainsSpec] at hspec
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hRaw; dsimp only [vals, Arg.val]
    refine lkEnvFindRawSpec_mono hspec fun ⟨ci, ⟨⟩⟩ m' hQ => ?_
    by_cases h0 : ci = 0#64
    · subst h0; simp only [not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
    · rw [ite_eq_left h0] at hQ; sym => fsteps

@[expose] def lkEnvFindKindSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (pool, env, name, expTag, ()) m Q _ =>
    lkEnvFindSpec (pool, env, name, ()) m
      (fun (ci, ()) m' =>
        if ci = 0#64 then Q (0#64, ()) m'
        else
          lkCinfoKindSpec (ci, ()) m'
            (fun (k, ()) m'' => Q (if k = expTag then ci else 0#64, ()) m'')
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

theorem lk_env_find_kind_wp (Γ : Env)
    (hFind : Γ.Has "lk_env_find" lkEnvFindSpec)
    (hKind : Γ.Has "lk_cinfo_kind" lkCinfoKindSpec) :
    ∀ xs m Q X, lkEnvFindKindSpec xs m Q X → Func.wp Γ lk_env_find_kind.body xs m Q X := by
  dsimp [lk_env_find_kind]; rintro ⟨pool, env, name, expTag, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_find_kind_body; dsimp only [lkEnvFindKindSpec] at hspec
  apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
  refine lkEnvFindSpec_mono hspec fun ⟨ci, ⟨⟩⟩ m' hbr => ?_
  by_cases h0 : ci = 0#64
  · rw [ite_eq_left h0] at hbr; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at hbr
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hKind; dsimp only [vals, Arg.val]
      refine lkCinfoKindSpec_mono hbr fun ⟨k, ⟨⟩⟩ m'' hQ => ?_
      by_cases hk : k = expTag
      · rw [ite_eq_left hk] at hQ; subst hk; sym => fsteps
      · rw [ite_eq_right hk] at hQ; sym => fsteps

@[expose] def lkEnvFindTagSpec (tag : BitVec 32) : Spec [i64, i64, i64] [i64] :=
  fun (pool, env, name, ()) m Q X => lkEnvFindKindSpec (pool, env, name, tag, ()) m Q X

theorem lk_env_find_defn_wp (Γ : Env) (hFK : Γ.Has "lk_env_find_kind" lkEnvFindKindSpec) :
    ∀ xs m Q X, lkEnvFindTagSpec 1#32 xs m Q X → Func.wp Γ lk_env_find_defn.body xs m Q X := by
  dsimp [lk_env_find_defn]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_find_defn_body
  apply wp_call_of_spec; apply hFK; exact hspec

theorem lk_env_find_ctor_wp (Γ : Env) (hFK : Γ.Has "lk_env_find_kind" lkEnvFindKindSpec) :
    ∀ xs m Q X, lkEnvFindTagSpec 6#32 xs m Q X → Func.wp Γ lk_env_find_ctor.body xs m Q X := by
  dsimp [lk_env_find_ctor]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_find_ctor_body
  apply wp_call_of_spec; apply hFK; exact hspec

theorem lk_env_find_induct_wp (Γ : Env) (hFK : Γ.Has "lk_env_find_kind" lkEnvFindKindSpec) :
    ∀ xs m Q X, lkEnvFindTagSpec 5#32 xs m Q X → Func.wp Γ lk_env_find_induct.body xs m Q X := by
  dsimp [lk_env_find_induct]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_find_induct_body
  apply wp_call_of_spec; apply hFK; exact hspec

theorem lk_env_find_rec_wp (Γ : Env) (hFK : Γ.Has "lk_env_find_kind" lkEnvFindKindSpec) :
    ∀ xs m Q X, lkEnvFindTagSpec 7#32 xs m Q X → Func.wp Γ lk_env_find_rec.body xs m Q X := by
  dsimp [lk_env_find_rec]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_find_rec_body
  apply wp_call_of_spec; apply hFK; exact hspec

@[expose] def lkEnvFindDeltaSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, env, name, ()) m Q _ =>
    lkEnvFindSpec (pool, env, name, ()) m
      (fun (ci, ()) m' =>
        if ci = 0#64 then Q (0#64, ()) m'
        else
          lkCinfoKindSpec (ci, ()) m'
            (fun (k, ()) m'' => Q (if k = 1#32 then ci else 0#64, ()) m'')
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

theorem lk_env_find_delta_wp (Γ : Env)
    (hFind : Γ.Has "lk_env_find" lkEnvFindSpec)
    (hKind : Γ.Has "lk_cinfo_kind" lkCinfoKindSpec) :
    ∀ xs m Q X, lkEnvFindDeltaSpec xs m Q X → Func.wp Γ lk_env_find_delta.body xs m Q X := by
  dsimp [lk_env_find_delta]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_find_delta_body; dsimp only [lkEnvFindDeltaSpec] at hspec
  apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
  refine lkEnvFindSpec_mono hspec fun ⟨ci, ⟨⟩⟩ m' hbr => ?_
  by_cases h0 : ci = 0#64
  · rw [ite_eq_left h0] at hbr; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at hbr
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hKind; dsimp only [vals, Arg.val]
      refine lkCinfoKindSpec_mono hbr fun ⟨k, ⟨⟩⟩ m'' hQ => ?_
      by_cases h1 : k = 1#32
      · subst h1; simp only [↓reduceIte] at hQ; sym => fsteps
      · rw [ite_eq_right h1] at hQ; sym => fsteps

/-! ## 3. Destruction & Erasure (`lk_env_destroy`, `lk_env_erase`) -/

/-- Chained `lk_dec` contract for all `USED` slots remaining in `lk_env_destroy`. -/
@[expose] def lkEnvDestroySlotsSpec (rt : BitVec 64) (Keep : Mem 64 → Prop) :
    List LkEnvSlot → Mem 64 → (Mem 64 → Prop) → Prop
  | [], m, K => Keep m ∧ K m
  | s :: ss, m, K =>
    Keep m ∧
    if (s.state &&& 3#64) = 1#64 then
      lkDecCoreSpec (rt, s.name, ()) m
        (fun _ m1 =>
          Keep m1 ∧
          lkDecCoreSpec (rt, s.cinfo, ()) m1
            (fun _ m2 => lkEnvDestroySlotsSpec rt Keep ss m2 K)
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)
    else
      lkEnvDestroySlotsSpec rt Keep ss m K

@[expose] def lkEnvDestroySpec : Spec [i64, i64] [] :=
  fun (rt, env, ()) m Q _ =>
    ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
      (R : Mem 64 → Prop),
      if es = 0#64 then
        (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m ∧
        ∀ m', (lkEnvFullMem env 0#64 0#64 0#64 0#64 0#32 tl (ver + 1#64) 0#64 0#64 ⋆ R) m' →
          Q () m'
      else
        ∃ (slots : List LkEnvSlot) (allocSz : Nat),
          slots.length = cap.toNat ∧ cap.toNat * 32 ≤ allocSz ∧ allocSz ≤ 2 ^ 64 ∧
          let Keep : Mem 64 → Prop := fun m' =>
            ∃ Rk : Mem 64 → Prop,
              (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
               lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆ Rk) m'
          lkEnvDestroySlotsSpec rt Keep slots m fun m1 =>
            ∃ (regs : List RegionEntry) (live : AllocMap) (R1 : Mem 64 → Prop),
              live es = some allocSz ∧
              (MultiHeapInv rt regs live ⋆
               lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
               lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆ R1) m1 ∧
              ∀ regs' m2, SameRegionsGeom regs regs' →
                (MultiHeapInv rt regs' (live.erase es) ⋆
                 lkEnvFullMem env 0#64 0#64 0#64 0#64 0#32 tl (ver + 1#64) 0#64 0#64 ⋆ R1) m2 →
                Q () m2

theorem lk_env_destroy_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkEnvDestroySpec xs m Q X → Func.wp Γ lk_env_destroy.body xs m Q X := by
  dsimp [lk_env_destroy]
  rintro ⟨rt, env, ⟨⟩⟩ m Q X ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
  unfold Func.wp lk_env_destroy_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; rcases hbr with ⟨hm, hQ⟩
    subst hes; unfold lkEnvFullMem lkEnvStructMem at hm hQ
    sym => fsteps; tactic => rename_i hm'; framecalc using hm'
  · rw [ite_eq_right hes] at hbr
    rcases hbr with ⟨slots, allocSz, hslen, hale, hafit, hChain⟩
    have hKeep0 : ∃ Rk : Mem 64 → Prop,
        (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
         lkEnvSlots es slots ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆ Rk) m := by
      cases slots with
      | nil => exact hChain.1
      | cons _ _ => exact hChain.1
    rcases hKeep0 with ⟨Rk0, hm0⟩
    unfold lkEnvFullMem lkEnvStructMem at hm0
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => cap.toNat - i.toNat)
          (fun i => i.toNat ≤ cap.toNat)
          (fun i m1 =>
            lkEnvDestroySlotsSpec rt
              (fun m' => ∃ Rk, (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆ Rk) m')
              (slots.drop i.toNat) m1 fun m2 =>
                ∃ regs live R1, live es = some allocSz ∧
                  (MultiHeapInv rt regs live ⋆
                   lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                   lkEnvSlots es slots ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocSz - cap.toNat * 32) ⋆ R1) m2 ∧
                  ∀ regs' m3, SameRegionsGeom regs regs' →
                    (MultiHeapInv rt regs' (live.erase es) ⋆
                     lkEnvFullMem env 0#64 0#64 0#64 0#64 0#32 tl (ver + 1#64) 0#64 0#64 ⋆ R1) m3 →
                    Q () m3)
          emp
          (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hChain))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv
        dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdrop : slots.drop i.toNat =
              (slots[i.toNat]'(by omega)) :: slots.drop (i.toNat + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hdrop] at hInv; unfold lkEnvDestroySlotsSpec at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := bv64_mul32_eq i (by omega)
          have hsp := lkEnvSlots_split es slots i.toNat (by omega)
          have hmSlot : ((slots[i.toNat]'(by omega)).atPtr (es + i * 32#64) ⋆
              (lkEnvSlots es (slots.take i.toNat) ⋆
               lkEnvSlots (es + BitVec.ofNat 64 ((i.toNat + 1) * 32))
                 (slots.drop (i.toNat + 1)) ⋆
               lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆
               Rk)) m1 := by
            rw [hm32]; rw [hsp] at hmK; framecalc using hmK
          unfold LkEnvSlot.atPtr at hmSlot
          let curS := slots[i.toNat]'(by omega)
          by_cases h1 : (curS.state &&& 3#64) = 1#64
          · rw [ite_eq_left h1] at hStep
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono_env hStep fun _ m2 ⟨⟨Rk2, hmK2⟩, hStep2⟩ => ?_
              have hmSlot2 : (curS.atPtr (es + i * 32#64) ⋆
                  (lkEnvSlots es (slots.take i.toNat) ⋆
                   lkEnvSlots (es + BitVec.ofNat 64 ((i.toNat + 1) * 32))
                     (slots.drop (i.toNat + 1)) ⋆
                   lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocSz - cap.toNat * 32) ⋆ Rk2)) m2 := by
                rw [hm32]; rw [hsp] at hmK2; framecalc using hmK2
              unfold LkEnvSlot.atPtr at hmSlot2
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecCoreSpec_mono_env hStep2 fun _ m3 hNext => ?_
                have hgo := ih (i + 1#64) m3 (by rw [hi1]; omega) (by rw [hi1]; omega)
                  (by rw [sep_emp, hi1]; exact hNext)
                clear ih; sym => fsteps
          · rw [ite_eq_right h1] at hStep
            have hgo := ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hStep)
            clear ih; sym => fsteps
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          have hdnil : slots.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdnil] at hInv
          rcases hInv with ⟨_, regs, live, R1, hlive, hm1, hPost⟩
          have hsReg := sep_mono (P := lkEnvSlots es slots) (P' := region es (slots.length * 32))
            (fun _ hs => lkEnvSlots_to_region es slots (by omega) hs)
            (show (lkEnvSlots es slots ⋆
              (region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆
               MultiHeapInv rt regs live ⋆
               lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R1)) m1 by
              framecalc using hm1)
          rw [hslen] at hsReg
          have hmerge : (region es (cap.toNat * 32) ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32)) =
              region es allocSz :=
            (region_split_at' (p := es) (a := cap.toNat * 32) (b := allocSz) hale hafit).symm
          have hreg : (MultiHeapInv rt regs live ⋆ region es allocSz ⋆
              (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R1)) m1 := by
            have hreg2 : ((region es (cap.toNat * 32) ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32)) ⋆
                (MultiHeapInv rt regs live ⋆
                 lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R1)) m1 := by
              framecalc using hsReg
            rw [hmerge] at hreg2; framecalc using hreg2
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
            refine ⟨regs, live, lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R1, ?_⟩
            rw [ite_eq_right hes]
            refine ⟨allocSz, hlive, hreg, fun regs' m2 hgeom hm2 => ?_⟩
            have hgo : _J () m2 := by
              apply hJ; unfold lkEnvFullMem lkEnvStructMem at hm2 hPost
              sym => fsteps; tactic =>
                rename_i m3 hm3
                apply hPost regs' m3 hgeom; framecalc using hm3
            clear hJ; sym => fsteps

@[expose] def lkEnvEraseSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, env, name, ()) m Q _ =>
    if env = 0#64 ∨ name = 0#64 then Q (0#32, ()) m
    else
      ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
        (R : Mem 64 → Prop),
        if cap = 0#64 ∨ es = 0#64 then
          (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m ∧ Q (0#32, ()) m
        else
          ∃ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (qnm : LkName),
            (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
            slots.length = cap.toNat ∧
            (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
             lkEnvSlots es slots ⋆ R) m ∧
            UpNameAt m name qnm ∧ LkEnvSlotsMeta m slots kns ∧
            match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
                (qnm.hash &&& (cap - 1#64)) cap.toNat with
            | none => Q (0#32, ()) m
            | some j =>
              let qi' :=
                if ((slots[j]!).state &&& 0x0000000100000000#64) ≠ 0#64 then qi &&& 1#32
                else qi &&& 0x101#32
              ∀ m1,
                (lkEnvFullMem env es cap (len - 1#64) (tombs + 1#64) qi' tl (ver + 1#64)
                  upEnv upGen ⋆ lkEnvSlots es (slots.set j LkEnvSlot.tomb) ⋆ R) m1 →
                lkDecCoreSpec (rt, (slots[j]!).name, ()) m1
                  (fun _ m2 =>
                    lkDecCoreSpec (rt, (slots[j]!).cinfo, ()) m2
                      (fun _ m3 => Q (1#32, ()) m3) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)

theorem lk_env_erase_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkEnvEraseSpec xs m Q X → Func.wp Γ lk_env_erase.body xs m Q X := by
  dsimp [lk_env_erase]; rintro ⟨rt, pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_erase_body; dsimp only [lkEnvEraseSpec] at hspec
  by_cases hbad : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases he0 : env = 0#64
      · subst he0; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨he0, hn0⟩ := not_or.mp hbad
    clear hbad
    rcases hspec with ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
    by_cases hemp : cap = 0#64 ∨ es = 0#64
    · rw [ite_eq_left hemp] at hbr; rcases hbr with ⟨hm, hQ⟩
      unfold lkEnvFullMem lkEnvStructMem at hm
      rcases hemp with rfl | rfl
      · sym => fsteps
      · by_cases hc0 : cap = 0#64
        · subst hc0; sym => fsteps
        · sym => fsteps
    · rw [ite_eq_right hemp] at hbr
      have ⟨hcap0, hes0⟩ := not_or.mp hemp
      clear hemp
      rcases hbr with ⟨slots, kns, qnm, hpow, hclt, hslen, hm, hQnm, hMeta, hRes⟩
      have hmUnf := hm; unfold lkEnvFullMem lkEnvStructMem at hmUnf
      sym => fsteps_nogrp; ftactic =>
        clear hmUnf he0 hn0
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine lkNameHashSpec_of_upName hQnm ?_
        let mask := cap - 1#64
        let h0 := qnm.hash
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
            (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
            (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
              lkEnvFindSlot slots kns h0 qnm mask s.1 (cap.toNat - s.2.toNat) =
                lkEnvFindSlot slots kns h0 qnm mask (h0 &&& mask) cap.toNat)
            (fun _ => Eq m) emp
            (fun _L hL => hL (h0 &&& mask, 0#64) m
              ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
            fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle, hpr⟩ hm1 ih => ?_
          rw [sep_emp] at hm1; subst hm1
          dsimp only [Blocks.get] at hilt hsle hpr ⊢
          by_cases hslt : step.toNat < cap.toNat
          · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
            have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
            have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hm32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) :=
              bv64_mul32_eq idx (by omega)
            have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
            have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
                lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                (lkEnvSlots es (slots.take idx.toNat) ⋆
                 lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                   (slots.drop (idx.toNat + 1)) ⋆ R)) m := by
              rw [hm32]; rw [hsp] at hm; framecalc using hm
            clear hsp
            unfold LkEnvSlot.atPtr lkEnvFullMem lkEnvStructMem at hmSlot
            let curS := slots[idx.toNat]'(by omega)
            rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
            rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
            by_cases hst0 : (curS.state &&& 3#64) = 0#64
            · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes
              clear ih; sym => fsteps
            · rw [ite_eq_right hst0] at hpr
              by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
              · rcases hst1 with ⟨hs1eq, hheq⟩
                obtain ⟨knm, hknSome, _, hKnAt⟩ := hMeta idx.toNat (by omega) hs1eq
                by_cases hptrEq : curS.name = name
                · have hnmEq : knm = qnm := upNameAt_det (hptrEq ▸ hKnAt) hQnm
                  subst hnmEq
                  rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                  simp only [List.getElem!_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                    Option.getD_some] at hRes
                  by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
                  · rw [ite_eq_left hcl] at hRes
                    sym => fsteps; ftactic =>
                      rename_i m2 hm2
                      have hdec1 := hRes m2 (by
                        rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                        unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                        rw [← hm32]; framecalc using hm2)
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecCoreSpec_mono_env hdec1 fun _ m3 hdec2 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecCoreSpec_mono_env hdec2 fun _ m4 hq => ?_
                        clear ih; sym => fsteps
                  · rw [ite_eq_right hcl] at hRes
                    have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 :=
                      Classical.not_not.mp hcl
                    sym => fsteps; ftactic =>
                      rename_i m2 hm2
                      have hdec1 := hRes m2 (by
                        rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                        unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                        rw [← hm32]; framecalc using hm2)
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecCoreSpec_mono_env hdec1 fun _ m3 hdec2 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecCoreSpec_mono_env hdec2 fun _ m4 hq => ?_
                        clear ih; sym => fsteps
                · sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
                    refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
                    by_cases hnmEq : knm = qnm
                    · subst hnmEq; simp only [↓reduceIte]
                      rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                      simp only [List.getElem!_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                        Option.getD_some] at hRes
                      by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
                      · rw [ite_eq_left hcl] at hRes
                        sym => fsteps; ftactic =>
                          rename_i m2 hm2
                          have hdec1 := hRes m2 (by
                            rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                            unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                            rw [← hm32]; framecalc using hm2)
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecCoreSpec_mono_env hdec1 fun _ m3 hdec2 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine lkDecCoreSpec_mono_env hdec2 fun _ m4 hq => ?_
                            clear ih; sym => fsteps
                      · rw [ite_eq_right hcl] at hRes
                        have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 :=
                          Classical.not_not.mp hcl
                        sym => fsteps; ftactic =>
                          rename_i m2 hm2
                          have hdec1 := hRes m2 (by
                            rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                            unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                            rw [← hm32]; framecalc using hm2)
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecCoreSpec_mono_env hdec1 fun _ m3 hdec2 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine lkDecCoreSpec_mono_env hdec2 fun _ m4 hq => ?_
                            clear ih; sym => fsteps
                    · rw [ite_eq_right hnmEq]
                      have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                          kns idx.toNat = some qnm) := by
                        rintro ⟨_, _, hs⟩; rw [hknSome] at hs
                        exact hnmEq (Option.some.inj hs)
                      rw [ite_eq_right hneS] at hpr
                      have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
                        (by dsimp only; rw [hs1]; omega)
                        ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                         by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                      clear ih; sym => fsteps
              · have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                    kns idx.toNat = some qnm) :=
                  fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
                rw [ite_eq_right hneS] at hpr
                have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
                  (by dsimp only; rw [hs1]; omega)
                  ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                   by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                clear ih
                by_cases hs1eq : (curS.state &&& 3#64) = 1#64
                · have hhn : curS.hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩
                  sym => fsteps
                · sym => fsteps
          · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
            have hz : cap.toNat - step.toNat = 0 := by omega
            rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
            rw [← hpr] at hRes; dsimp only at hRes; clear ih; sym => fsteps

end

end LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
